import CakeML.Compiler.Bootstrap.Translation.Generated.DecodeProg1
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

/- HOL4: ast_op_dec'_v =
  Closure (merge_env decodeProg_env_65 (merge_env inferProg_env_104 init_env)) «v3»
    (Mat (Var (Short «v3»))
       [(Pcon (SOME (Short «Tree»)) [Pvar «v2»; Pvar «v1»],
         If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 0)])
           (Con (SOME (Long «Ast» (Short «Arith»)))
              [App Opapp
                 [Var (Short «ast_arith_dec'»);
                  App Opapp [App Opapp [Var (Short «nth_2»); Lit (IntLit 0)]; Var (Short «v1»)]];
               App Opapp
                 [Var (Short «ast_prim_type_dec'»);
                  App Opapp [App Opapp [Var (Short «nth_2»); Lit (IntLit 1)]; Var (Short «v1»)]]])
           (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 1)])
              (Con (SOME (Long «Ast» (Short «Unsafeindexarith»)))
                 [App Opapp
                    [Var (Short «ast_arith_dec'»);
                     App Opapp [App Opapp [Var (Short «nth_2»); Lit (IntLit 0)]; Var (Short «v1»)]]])
              (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 2)])
                 (Con (SOME (Long «Ast» (Short «Unsafeindextest»)))
                    [App Opapp
                       [Var (Short «ast_test_dec'»);
                        App Opapp [App Opapp [Var (Short «nth_2»); Lit (IntLit 0)]; Var (Short «v1»)]]])
                 (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 3)])
                    (Con (SOME (Long «Ast» (Short «Fromto»)))
                       [App Opapp
                          [Var (Short «ast_prim_type_dec'»);
                           App Opapp [App Opapp [Var (Short «nth_2»); Lit (IntLit 0)]; Var (Short «v1»)]];
                        App Opapp
                          [Var (Short «ast_prim_type_dec'»);
                           App Opapp [App Opapp [Var (Short «nth_2»); Lit (IntLit 1)]; Var (Short «v1»)]]])
                    (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 4)])
                       (Con (SOME (Long «Ast» (Short «Equality»))) [])
                       (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 5)])
                          (Con (SOME (Long «Ast» (Short «Polycompare»))) [])
                          (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 6)])
                             (Con (SOME (Long «Ast» (Short «Ptreq»))) [])
                             (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 7)])
                                (Con (SOME (Long «Ast» (Short «Test»)))
                                   [App Opapp
                                      [Var (Short «ast_test_dec'»);
                                       App Opapp [App Opapp [Var (Short «nth_2»); Lit (IntLit 0)]; Var (Short «v1»)]];
                                    App Opapp
                                      [Var (Short «ast_prim_type_dec'»);
                                       App Opapp [App Opapp [Var (Short «nth_2»); Lit (IntLit 1)]; Var (Short «v1»)]]])
                                (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 8)])
                                   (Con (SOME (Long «Ast» (Short «Opapp»))) [])
                                   (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 9)])
                                      (Con (SOME (Long «Ast» (Short «Opassign»))) [])
                                      (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 10)])
                                         (Con (SOME (Long «Ast» (Short «Opref»))) [])
                                         (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 11)])
                                            (Con (SOME (Long «Ast» (Short «Opderef»))) [])
                                            (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 12)])
                                               (Con (SOME (Long «Ast» (Short «Aw8alloc»))) [])
                                               (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 13)])
                                                  (Con (SOME (Long «Ast» (Short «Aw8sub»))) [])
                                                  (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 14)])
                                                     (Con (SOME (Long «Ast» (Short «Aw8length»))) [])
                                                     (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 15)])
                                                        (Con (SOME (Long «Ast» (Short «Aw8scaneq»))) [])
                                                        (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 16)])
                                                           (Con (SOME (Long «Ast» (Short «Aw8scanneq»))) [])
                                                           (If
                                                              (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 17)])
                                                              (Con (SOME (Long «Ast» (Short «Aw8update»))) [])
                                                              (If
                                                                 (App (Test Equal IntT)
                                                                    [Var (Short «v2»); Lit (IntLit 18)])
                                                                 (Con (SOME (Long «Ast» (Short «Aw8subbit»))) [])
                                                                 (If
                                                                    (App (Test Equal IntT)
                                                                       [Var (Short «v2»); Lit (IntLit 19)])
                                                                    (Con (SOME (Long «Ast» (Short «Aw8updatebit»))) [])
                                                                    (If
                                                                       (App (Test Equal IntT)
                                                                          [Var (Short «v2»); Lit (IntLit 20)])
                                                                       (Con (SOME (Long «Ast» (Short «Copystrstr»))) [])
                                                                       (If
                                                                          (App (Test Equal IntT)
                                                                             [Var (Short «v2»); Lit (IntLit 21)])
                                                                          (Con (SOME (Long «Ast» (Short «Copystraw8»)))
                                                                             [])
                                                                          (If
                                                                             (App (Test Equal IntT)
                                                                                [Var (Short «v2»); Lit (IntLit 22)])
                                                                             (Con
                                                                                (SOME (Long «Ast» (Short «Copyaw8str»)))
                                                                                [])
                                                                             (If
                                                                                (App (Test Equal IntT)
                                                                                   [Var (Short «v2»); Lit (IntLit 23)])
                                                                                (Con
                                                                                   (SOME
                                                                                      (Long «Ast» (Short «Copyaw8aw8»)))
                                                                                   [])
                                                                                (If
                                                                                   (App (Test Equal IntT)
                                                                                      [Var (Short «v2»);
                                                                                       Lit (IntLit 24)])
                                                                                   (Con
                                                                                      (SOME
                                                                                         (Long «Ast»
                                                                                            (Short «Copyvecvec»))) [])
                                                                                   (If
                                                                                      (App (Test Equal IntT)
                                                                                         [Var (Short «v2»);
                                                                                          Lit (IntLit 25)])
                                                                                      (Con
                                                                                         (SOME
                                                                                            (Long «Ast»
                                                                                               (Short «Copyvecarr»))) [])
                                                                                      (If
                                                                                         (App (Test Equal IntT)
                                                                                            [Var (Short «v2»);
                                                                                             Lit (IntLit 26)])
                                                                                         (Con
                                                                                            (SOME
                                                                                               (Long «Ast»
                                                                                                  (Short «Copyarrvec»)))
                                                                                            [])
                                                                                         (If
                                                                                            (App (Test Equal IntT)
                                                                                               [Var (Short «v2»);
                                                                                                Lit (IntLit 27)])
                                                                                            (Con
                                                                                               (SOME
                                                                                                  (Long «Ast»
                                                                                                     (Short «Copyarrarr»)))
                                                                                               [])
                                                                                            (If
                                                                                               (App (Test Equal IntT)
                                                                                                  [Var (Short «v2»);
                                                                                                   Lit (IntLit 28)])
                                                                                               (Con
                                                                                                  (SOME
                                                                                                     (Long «Ast»
                                                                                                        (Short
                                                                                                           «Xoraw8str_unsafe»)))
                                                                                                  [])
                                                                                               (If
                                                                                                  (App (Test Equal IntT)
                                                                                                     [Var (Short «v2»);
                                                                                                      Lit (IntLit 29)])
                                                                                                  (Con
                                                                                                     (SOME
                                                                                                        (Long «Ast»
                                                                                                           (Short
                                                                                                              «Implode»)))
                                                                                                     [])
                                                                                                  (If
                                                                                                     (App
                                                                                                        (Test Equal IntT)
                                                                                                        [Var
                                                                                                           (Short «v2»);
                                                                                                         Lit (IntLit 30)])
                                                                                                     (Con
                                                                                                        (SOME
                                                                                                           (Long «Ast»
                                                                                                              (Short
                                                                                                                 «Explode»)))
                                                                                                        [])
                                                                                                     (If
                                                                                                        (App
                                                                                                           (Test Equal
                                                                                                              IntT)
                                                                                                           [Var
                                                                                                              (Short
                                                                                                                 «v2»);
                                                                                                            Lit
                                                                                                              (IntLit 31)])
                                                                                                        (Con
                                                                                                           (SOME
                                                                                                              (Long
                                                                                                                 «Ast»
                                                                                                                 (Short
                                                                                                                    «Strsub»)))
                                                                                                           [])
                                                                                                        (If
                                                                                                           (App
                                                                                                              (Test
                                                                                                                 Equal
                                                                                                                 IntT)
                                                                                                              [Var
                                                                                                                 (Short
                                                                                                                    «v2»);
                                                                                                               Lit
                                                                                                                 (IntLit
                                                                                                                    32)])
                                                                                                           (Con
                                                                                                              (SOME
                                                                                                                 (Long
                                                                                                                    «Ast»
                                                                                                                    (Short
                                                                                                                       «Strlen»)))
                                                                                                              [])
                                                                                                           (If
                                                                                                              (App
                                                                                                                 (Test
                                                                                                                    Equal
                                                                                                                    IntT)
                                                                                                                 [Var
                                                                                                                    (Short
                                                                                                                       «v2»);
                                                                                                                  Lit
                                                                                                                    (IntLit
                                                                                                                       33)])
                                                                                                              (Con
                                                                                                                 (SOME
                                                                                                                    (Long
                                                                                                                       «Ast»
                                                                                                                       (Short
                                                                                                                          «Strscaneq»)))
                                                                                                                 [])
                                                                                                              (If
                                                                                                                 (App
                                                                                                                    (Test
                                                                                                                       Equal
                                                                                                                       IntT)
                                                                                                                    [Var
                                                                                                                       (Short
                                                                                                                          «v2»);
                                                                                                                     Lit
                                                                                                                       (IntLit
                                                                                                                          34)])
                                                                                                                 (Con
                                                                                                                    (SOME
                                                                                                                       (Long
                                                                                                                          «Ast»
                                                                                                                          (Short
                                                                                                                             «Strscanneq»)))
                                                                                                                    [])
                                                                                                                 (If
                                                                                                                    (App
                                                                                                                       (Test
                                                                                                                          Equal
                                                                                                                          IntT)
                                                                                                                       [Var
                                                                                                                          (Short
                                                                                                                             «v2»);
                                                                                                                        Lit
                                                                                                                          (IntLit
                                                                                                                             35)])
                                                                                                                    (Con
                                                                                                                       (SOME
                                                                                                                          (Long
                                                                                                                             «Ast»
                                                                                                                             (Short
                                                                                                                                «Strcat»)))
                                                                                                                       [])
                                                                                                                    (If
                                                                                                                       (App
                                                                                                                          (Test
                                                                                                                             Equal
                                                                                                                             IntT)
                                                                                                                          [Var
                                                                                                                             (Short
                                                                                                                                «v2»);
                                                                                                                           Lit
                                                                                                                             (IntLit
                                                                                                                                36)])
                                                                                                                       (Con
                                                                                                                          (SOME
                                                                                                                             (Long
                                                                                                                                «Ast»
                                                                                                                                (Short
                                                                                                                                   «Vfromlist»)))
                                                                                                                          [])
                                                                                                                       (If
                                                                                                                          (App
                                                                                                                             (Test
                                                                                                                                Equal
                                                                                                                                IntT)
                                                                                                                             [Var
                                                                                                                                (Short
                                                                                                                                   «v2»);
                                                                                                                              Lit
                                                                                                                                (IntLit
                                                                                                                                   37)])
                                                                                                                          (Con
                                                                                                                             (SOME
                                                                                                                                (Long
                                                                                                                                   «Ast»
                                                                                                                                   (Short
                                                                                                                                      «Vsub»)))
                                                                                                                             [])
                                                                                                                          (If
                                                                                                                             (App
                                                                                                                                (Test
                                                                                                                                   Equal
                                                                                                                                   IntT)
                                                                                                                                [Var
                                                                                                                                   (Short
                                                                                                                                      «v2»);
                                                                                                                                 Lit
                                                                                                                                   (IntLit
                                                                                                                                      38)])
                                                                                                                             (Con
                                                                                                                                (SOME
                                                                                                                                   (Long
                                                                                                                                      «Ast»
                                                                                                                                      (Short
                                                                                                                                         «Vlength»)))
                                                                                                                                [])
                                                                                                                             (If
                                                                                                                                (App
                                                                                                                                   (Test
                                                                                                                                      Equal
                                                                                                                                      IntT)
                                                                                                                                   [Var
                                                                                                                                      (Short
                                                                                                                                         «v2»);
                                                                                                                                    Lit
                                                                                                                                      (IntLit
                                                                                                                                         39)])
                                                                                                                                (Con
                                                                                                                                   (SOME
                                                                                                                                      (Long
                                                                                                                                         «Ast»
                                                                                                                                         (Short
                                                                                                                                            «Aalloc»)))
                                                                                                                                   [])
                                                                                                                                (If
                                                                                                                                   (App
                                                                                                                                      (Test
                                                                                                                                         Equal
                                                                                                                                         IntT)
                                                                                                                                      [Var
                                                                                                                                         (Short
                                                                                                                                            «v2»);
                                                                                                                                       Lit
                                                                                                                                         (IntLit
                                                                                                                                            40)])
                                                                                                                                   (Con
                                                                                                                                      (SOME
                                                                                                                                         (Long
                                                                                                                                            «Ast»
                                                                                                                                            (Short
                                                                                                                                               «Aallocempty»)))
                                                                                                                                      [])
                                                                                                                                   (If
                                                                                                                                      (App
                                                                                                                                         (Test
                                                                                                                                            Equal
                                                                                                                                            IntT)
                                                                                                                                         [Var
                                                                                                                                            (Short
                                                                                                                                               «v2»);
                                                                                                                                          Lit
                                                                                                                                            (IntLit
                                                                                                                                               41)])
                                                                                                                                      (Con
                                                                                                                                         (SOME
                                                                                                                                            (Long
                                                                                                                                               «Ast»
                                                                                                                                               (Short
                                                                                                                                                  «Aallocfixed»)))
                                                                                                                                         [])
                                                                                                                                      (If
                                                                                                                                         (App
                                                                                                                                            (Test
                                                                                                                                               Equal
                                                                                                                                               IntT)
                                                                                                                                            [Var
                                                                                                                                               (Short
                                                                                                                                                  «v2»);
                                                                                                                                             Lit
                                                                                                                                               (IntLit
                                                                                                                                                  42)])
                                                                                                                                         (Con
                                                                                                                                            (SOME
                                                                                                                                               (Long
                                                                                                                                                  «Ast»
                                                                                                                                                  (Short
                                                                                                                                                     «Asub»)))
                                                                                                                                            [])
                                                                                                                                         (If
                                                                                                                                            (App
                                                                                                                                               (Test
                                                                                                                                                  Equal
                                                                                                                                                  IntT)
                                                                                                                                               [Var
                                                                                                                                                  (Short
                                                                                                                                                     «v2»);
                                                                                                                                                Lit
                                                                                                                                                  (IntLit
                                                                                                                                                     43)])
                                                                                                                                            (Con
                                                                                                                                               (SOME
                                                                                                                                                  (Long
                                                                                                                                                     «Ast»
                                                                                                                                                     (Short
                                                                                                                                                        «Alength»)))
                                                                                                                                               [])
                                                                                                                                            (If
                                                                                                                                               (App
                                                                                                                                                  (Test
                                                                                                                                                     Equal
                                                                                                                                                     IntT)
                                                                                                                                                  [Var
                                                                                                                                                     (Short
                                                                                                                                                        «v2»);
                                                                                                                                                   Lit
                                                                                                                                                     (IntLit
                                                                                                                                                        44)])
                                                                                                                                               (Con
                                                                                                                                                  (SOME
                                                                                                                                                     (Long
                                                                                                                                                        «Ast»
                                                                                                                                                        (Short
                                                                                                                                                           «Aupdate»)))
                                                                                                                                                  [])
                                                                                                                                               (If
                                                                                                                                                  (App
                                                                                                                                                     (Test
                                                                                                                                                        Equal
                                                                                                                                                        IntT)
                                                                                                                                                     [Var
                                                                                                                                                        (Short
                                                                                                                                                           «v2»);
                                                                                                                                                      Lit
                                                                                                                                                        (IntLit
                                                                                                                                                           45)])
                                                                                                                                                  (Con
                                                                                                                                                     (SOME
                                                                                                                                                        (Long
                                                                                                                                                           «Ast»
                                                                                                                                                           (Short
                                                                                                                                                              «Strsub_unsafe»)))
                                                                                                                                                     [])
                                                                                                                                                  (If
                                                                                                                                                     (App
                                                                                                                                                        (Test
                                                                                                                                                           Equal
                                                                                                                                                           IntT)
                                                                                                                                                        [Var
                                                                                                                                                           (Short
                                                                                                                                                              «v2»);
                                                                                                                                                         Lit
                                                                                                                                                           (IntLit
                                                                                                                                                              46)])
                                                                                                                                                     (Con
                                                                                                                                                        (SOME
                                                                                                                                                           (Long
                                                                                                                                                              «Ast»
                                                                                                                                                              (Short
                                                                                                                                                                 «Vsub_unsafe»)))
                                                                                                                                                        [])
                                                                                                                                                     (If
                                                                                                                                                        (App
                                                                                                                                                           (Test
                                                                                                                                                              Equal
                                                                                                                                                              IntT)
                                                                                                                                                           [Var
                                                                                                                                                              (Short
                                                                                                                                                                 «v2»);
                                                                                                                                                            Lit
                                                                                                                                                              (IntLit
                                                                                                                                                                 47)])
                                                                                                                                                        (Con
                                                                                                                                                           (SOME
                                                                                                                                                              (Long
                                                                                                                                                                 «Ast»
                                                                                                                                                                 (Short
                                                                                                                                                                    «Asub_unsafe»)))
                                                                                                                                                           [])
                                                                                                                                                        (If
                                                                                                                                                           (App
                                                                                                                                                              (Test
                                                                                                                                                                 Equal
                                                                                                                                                                 IntT)
                                                                                                                                                              [Var
                                                                                                                                                                 (Short
                                                                                                                                                                    «v2»);
                                                                                                                                                               Lit
                                                                                                                                                                 (IntLit
                                                                                                                                                                    48)])
                                                                                                                                                           (Con
                                                                                                                                                              (SOME
                                                                                                                                                                 (Long
                                                                                                                                                                    «Ast»
                                                                                                                                                                    (Short
                                                                                                                                                                       «Aupdate_unsafe»)))
                                                                                                                                                              [])
                                                                                                                                                           (If
                                                                                                                                                              (App
                                                                                                                                                                 (Test
                                                                                                                                                                    Equal
                                                                                                                                                                    IntT)
                                                                                                                                                                 [Var
                                                                                                                                                                    (Short
                                                                                                                                                                       «v2»);
                                                                                                                                                                  Lit
                                                                                                                                                                    (IntLit
                                                                                                                                                                       49)])
                                                                                                                                                              (Con
                                                                                                                                                                 (SOME
                                                                                                                                                                    (Long
                                                                                                                                                                       «Ast»
                                                                                                                                                                       (Short
                                                                                                                                                                          «Aw8sub_unsafe»)))
                                                                                                                                                                 [])
                                                                                                                                                              (If
                                                                                                                                                                 (App
                                                                                                                                                                    (Test
                                                                                                                                                                       Equal
                                                                                                                                                                       IntT)
                                                                                                                                                                    [Var
                                                                                                                                                                       (Short
                                                                                                                                                                          «v2»);
                                                                                                                                                                     Lit
                                                                                                                                                                       (IntLit
                                                                                                                                                                          50)])
                                                                                                                                                                 (Con
                                                                                                                                                                    (SOME
                                                                                                                                                                       (Long
                                                                                                                                                                          «Ast»
                                                                                                                                                                          (Short
                                                                                                                                                                             «Aw8update_unsafe»)))
                                                                                                                                                                    [])
                                                                                                                                                                 (If
                                                                                                                                                                    (App
                                                                                                                                                                       (Test
                                                                                                                                                                          Equal
                                                                                                                                                                          IntT)
                                                                                                                                                                       [Var
                                                                                                                                                                          (Short
                                                                                                                                                                             «v2»);
                                                                                                                                                                        Lit
                                                                                                                                                                          (IntLit
                                                                                                                                                                             51)])
                                                                                                                                                                    (Con
                                                                                                                                                                       (SOME
                                                                                                                                                                          (Long
                                                                                                                                                                             «Ast»
                                                                                                                                                                             (Short
                                                                                                                                                                                «Aw8subbit_unsafe»)))
                                                                                                                                                                       [])
                                                                                                                                                                    (If
                                                                                                                                                                       (App
                                                                                                                                                                          (Test
                                                                                                                                                                             Equal
                                                                                                                                                                             IntT)
                                                                                                                                                                          [Var
                                                                                                                                                                             (Short
                                                                                                                                                                                «v2»);
                                                                                                                                                                           Lit
                                                                                                                                                                             (IntLit
                                                                                                                                                                                52)])
                                                                                                                                                                       (Con
                                                                                                                                                                          (SOME
                                                                                                                                                                             (Long
                                                                                                                                                                                «Ast»
                                                                                                                                                                                (Short
                                                                                                                                                                                   «Aw8updatebit_unsafe»)))
                                                                                                                                                                          [])
                                                                                                                                                                       (If
                                                                                                                                                                          (App
                                                                                                                                                                             (Test
                                                                                                                                                                                Equal
                                                                                                                                                                                IntT)
                                                                                                                                                                             [Var
                                                                                                                                                                                (Short
                                                                                                                                                                                   «v2»);
                                                                                                                                                                              Lit
                                                                                                                                                                                (IntLit
                                                                                                                                                                                   53)])
                                                                                                                                                                          (Con
                                                                                                                                                                             (SOME
                                                                                                                                                                                (Long
                                                                                                                                                                                   «Ast»
                                                                                                                                                                                   (Short
                                                                                                                                                                                      «Thunkop»)))
                                                                                                                                                                             [App
                                                                                                                                                                                Opapp
                                                                                                                                                                                [Var
                                                                                                                                                                                   (Short
                                                                                                                                                                                      «ast_thunk_op_dec'»);
                                                                                                                                                                                 App
                                                                                                                                                                                   Opapp
                                                                                                                                                                                   [App
                                                                                                                                                                                      Opapp
                                                                                                                                                                                      [Var
                                                                                                                                                                                         (Short
                                                                                                                                                                                            «nth_2»);
                                                                                                                                                                                       Lit
                                                                                                                                                                                         (IntLit
                                                                                                                                                                                            0)];
                                                                                                                                                                                    Var
                                                                                                                                                                                      (Short
                                                                                                                                                                                         «v1»)]]])
                                                                                                                                                                          (If
                                                                                                                                                                             (App
                                                                                                                                                                                (Test
                                                                                                                                                                                   Equal
                                                                                                                                                                                   IntT)
                                                                                                                                                                                [Var
                                                                                                                                                                                   (Short
                                                                                                                                                                                      «v2»);
                                                                                                                                                                                 Lit
                                                                                                                                                                                   (IntLit
                                                                                                                                                                                      54)])
                                                                                                                                                                             (Con
                                                                                                                                                                                (SOME
                                                                                                                                                                                   (Long
                                                                                                                                                                                      «Ast»
                                                                                                                                                                                      (Short
                                                                                                                                                                                         «Listappend»)))
                                                                                                                                                                                [])
                                                                                                                                                                             (If
                                                                                                                                                                                (App
                                                                                                                                                                                   (Test
                                                                                                                                                                                      Equal
                                                                                                                                                                                      IntT)
                                                                                                                                                                                   [Var
                                                                                                                                                                                      (Short
                                                                                                                                                                                         «v2»);
                                                                                                                                                                                    Lit
                                                                                                                                                                                      (IntLit
                                                                                                                                                                                         55)])
                                                                                                                                                                                (Con
                                                                                                                                                                                   (SOME
                                                                                                                                                                                      (Long
                                                                                                                                                                                         «Ast»
                                                                                                                                                                                         (Short
                                                                                                                                                                                            «Configgc»)))
                                                                                                                                                                                   [])
                                                                                                                                                                                (If
                                                                                                                                                                                   (App
                                                                                                                                                                                      (Test
                                                                                                                                                                                         Equal
                                                                                                                                                                                         IntT)
                                                                                                                                                                                      [Var
                                                                                                                                                                                         (Short
                                                                                                                                                                                            «v2»);
                                                                                                                                                                                       Lit
                                                                                                                                                                                         (IntLit
                                                                                                                                                                                            56)])
                                                                                                                                                                                   (Con
                                                                                                                                                                                      (SOME
                                                                                                                                                                                         (Long
                                                                                                                                                                                            «Ast»
                                                                                                                                                                                            (Short
                                                                                                                                                                                               «Ffi»)))
                                                                                                                                                                                      [App
                                                                                                                                                                                         Opapp
                                                                                                                                                                                         [Var
                                                                                                                                                                                            (Short
                                                                                                                                                                                               «mlstring_dec'»);
                                                                                                                                                                                          App
                                                                                                                                                                                            Opapp
                                                                                                                                                                                            [App
                                                                                                                                                                                               Opapp
                                                                                                                                                                                               [Var
                                                                                                                                                                                                  (Short
                                                                                                                                                                                                     «nth_2»);
                                                                                                                                                                                                Lit
                                                                                                                                                                                                  (IntLit
                                                                                                                                                                                                     0)];
                                                                                                                                                                                             Var
                                                                                                                                                                                               (Short
                                                                                                                                                                                                  «v1»)]]])
                                                                                                                                                                                   (If
                                                                                                                                                                                      (App
                                                                                                                                                                                         (Test
                                                                                                                                                                                            Equal
                                                                                                                                                                                            IntT)
                                                                                                                                                                                         [Var
                                                                                                                                                                                            (Short
                                                                                                                                                                                               «v2»);
                                                                                                                                                                                          Lit
                                                                                                                                                                                            (IntLit
                                                                                                                                                                                               57)])
                                                                                                                                                                                      (Con
                                                                                                                                                                                         (SOME
                                                                                                                                                                                            (Long
                                                                                                                                                                                               «Ast»
                                                                                                                                                                                               (Short
                                                                                                                                                                                                  «Eval»)))
                                                                                                                                                                                         [])
                                                                                                                                                                                      (Con
                                                                                                                                                                                         (SOME
                                                                                                                                                                                            (Long
                                                                                                                                                                                               «Ast»
                                                                                                                                                                                               (Short
                                                                                                                                                                                                  «Env_id»)))
                                                                                                                                                                                         [])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))]) -/
def ast_op_dec'_v : v :=
  Closure (merge_env decodeProg_env_65 (merge_env inferProg_env_104 init_env)) (implode (lit "v3"))
    (Mat (Ident («namespace».Short (implode (lit "v3"))))
      [(Pcon (some («namespace».Short (implode (lit "Tree")))) [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          If (App (Test ast.Equal IntT) [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 0))])
            (Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Arith")))))
              [App Opapp
                  [Ident («namespace».Short (implode (lit "ast_arith_dec'"))),
                    App Opapp
                      [App Opapp [Ident («namespace».Short (implode (lit "nth_2"))), Lit (IntLit (int_of_num 0))],
                        Ident («namespace».Short (implode (lit "v1")))]],
                App Opapp
                  [Ident («namespace».Short (implode (lit "ast_prim_type_dec'"))),
                    App Opapp
                      [App Opapp [Ident («namespace».Short (implode (lit "nth_2"))), Lit (IntLit (int_of_num 1))],
                        Ident («namespace».Short (implode (lit "v1")))]]])
            (If
              (App (Test ast.Equal IntT) [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 1))])
              (Con
                (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Unsafeindexarith")))))
                [App Opapp
                    [Ident («namespace».Short (implode (lit "ast_arith_dec'"))),
                      App Opapp
                        [App Opapp [Ident («namespace».Short (implode (lit "nth_2"))), Lit (IntLit (int_of_num 0))],
                          Ident («namespace».Short (implode (lit "v1")))]]])
              (If
                (App (Test ast.Equal IntT)
                  [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 2))])
                (Con
                  (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Unsafeindextest")))))
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "ast_test_dec'"))),
                        App Opapp
                          [App Opapp [Ident («namespace».Short (implode (lit "nth_2"))), Lit (IntLit (int_of_num 0))],
                            Ident («namespace».Short (implode (lit "v1")))]]])
                (If
                  (App (Test ast.Equal IntT)
                    [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 3))])
                  (Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Fromto")))))
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "ast_prim_type_dec'"))),
                          App Opapp
                            [App Opapp [Ident («namespace».Short (implode (lit "nth_2"))), Lit (IntLit (int_of_num 0))],
                              Ident («namespace».Short (implode (lit "v1")))]],
                      App Opapp
                        [Ident («namespace».Short (implode (lit "ast_prim_type_dec'"))),
                          App Opapp
                            [App Opapp [Ident («namespace».Short (implode (lit "nth_2"))), Lit (IntLit (int_of_num 1))],
                              Ident («namespace».Short (implode (lit "v1")))]]])
                  (If
                    (App (Test ast.Equal IntT)
                      [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 4))])
                    (Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Equality")))))
                      [])
                    (If
                      (App (Test ast.Equal IntT)
                        [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 5))])
                      (Con
                        (some
                          («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Polycompare")))))
                        [])
                      (If
                        (App (Test ast.Equal IntT)
                          [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 6))])
                        (Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ptreq")))))
                          [])
                        (If
                          (App (Test ast.Equal IntT)
                            [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 7))])
                          (Con
                            (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Test")))))
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "ast_test_dec'"))),
                                  App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "nth_2"))),
                                          Lit (IntLit (int_of_num 0))],
                                      Ident («namespace».Short (implode (lit "v1")))]],
                              App Opapp
                                [Ident («namespace».Short (implode (lit "ast_prim_type_dec'"))),
                                  App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "nth_2"))),
                                          Lit (IntLit (int_of_num 1))],
                                      Ident («namespace».Short (implode (lit "v1")))]]])
                          (If
                            (App (Test ast.Equal IntT)
                              [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 8))])
                            (Con
                              (some
                                («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Opapp")))))
                              [])
                            (If
                              (App (Test ast.Equal IntT)
                                [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 9))])
                              (Con
                                (some
                                  («namespace».Long (implode (lit "Ast"))
                                    («namespace».Short (implode (lit "Opassign")))))
                                [])
                              (If
                                (App (Test ast.Equal IntT)
                                  [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 10))])
                                (Con
                                  (some
                                    («namespace».Long (implode (lit "Ast"))
                                      («namespace».Short (implode (lit "Opref")))))
                                  [])
                                (If
                                  (App (Test ast.Equal IntT)
                                    [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 11))])
                                  (Con
                                    (some
                                      («namespace».Long (implode (lit "Ast"))
                                        («namespace».Short (implode (lit "Opderef")))))
                                    [])
                                  (If
                                    (App (Test ast.Equal IntT)
                                      [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 12))])
                                    (Con
                                      (some
                                        («namespace».Long (implode (lit "Ast"))
                                          («namespace».Short (implode (lit "Aw8alloc")))))
                                      [])
                                    (If
                                      (App (Test ast.Equal IntT)
                                        [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 13))])
                                      (Con
                                        (some
                                          («namespace».Long (implode (lit "Ast"))
                                            («namespace».Short (implode (lit "Aw8sub")))))
                                        [])
                                      (If
                                        (App (Test ast.Equal IntT)
                                          [Ident («namespace».Short (implode (lit "v2"))),
                                            Lit (IntLit (int_of_num 14))])
                                        (Con
                                          (some
                                            («namespace».Long (implode (lit "Ast"))
                                              («namespace».Short (implode (lit "Aw8length")))))
                                          [])
                                        (If
                                          (App (Test ast.Equal IntT)
                                            [Ident («namespace».Short (implode (lit "v2"))),
                                              Lit (IntLit (int_of_num 15))])
                                          (Con
                                            (some
                                              («namespace».Long (implode (lit "Ast"))
                                                («namespace».Short (implode (lit "Aw8scaneq")))))
                                            [])
                                          (If
                                            (App (Test ast.Equal IntT)
                                              [Ident («namespace».Short (implode (lit "v2"))),
                                                Lit (IntLit (int_of_num 16))])
                                            (Con
                                              (some
                                                («namespace».Long (implode (lit "Ast"))
                                                  («namespace».Short (implode (lit "Aw8scanneq")))))
                                              [])
                                            (If
                                              (App (Test ast.Equal IntT)
                                                [Ident («namespace».Short (implode (lit "v2"))),
                                                  Lit (IntLit (int_of_num 17))])
                                              (Con
                                                (some
                                                  («namespace».Long (implode (lit "Ast"))
                                                    («namespace».Short (implode (lit "Aw8update")))))
                                                [])
                                              (If
                                                (App (Test ast.Equal IntT)
                                                  [Ident («namespace».Short (implode (lit "v2"))),
                                                    Lit (IntLit (int_of_num 18))])
                                                (Con
                                                  (some
                                                    («namespace».Long (implode (lit "Ast"))
                                                      («namespace».Short (implode (lit "Aw8subbit")))))
                                                  [])
                                                (If
                                                  (App (Test ast.Equal IntT)
                                                    [Ident («namespace».Short (implode (lit "v2"))),
                                                      Lit (IntLit (int_of_num 19))])
                                                  (Con
                                                    (some
                                                      («namespace».Long (implode (lit "Ast"))
                                                        («namespace».Short (implode (lit "Aw8updatebit")))))
                                                    [])
                                                  (If
                                                    (App (Test ast.Equal IntT)
                                                      [Ident («namespace».Short (implode (lit "v2"))),
                                                        Lit (IntLit (int_of_num 20))])
                                                    (Con
                                                      (some
                                                        («namespace».Long (implode (lit "Ast"))
                                                          («namespace».Short (implode (lit "Copystrstr")))))
                                                      [])
                                                    (If
                                                      (App (Test ast.Equal IntT)
                                                        [Ident («namespace».Short (implode (lit "v2"))),
                                                          Lit (IntLit (int_of_num 21))])
                                                      (Con
                                                        (some
                                                          («namespace».Long (implode (lit "Ast"))
                                                            («namespace».Short (implode (lit "Copystraw8")))))
                                                        [])
                                                      (If
                                                        (App (Test ast.Equal IntT)
                                                          [Ident («namespace».Short (implode (lit "v2"))),
                                                            Lit (IntLit (int_of_num 22))])
                                                        (Con
                                                          (some
                                                            («namespace».Long (implode (lit "Ast"))
                                                              («namespace».Short (implode (lit "Copyaw8str")))))
                                                          [])
                                                        (If
                                                          (App (Test ast.Equal IntT)
                                                            [Ident («namespace».Short (implode (lit "v2"))),
                                                              Lit (IntLit (int_of_num 23))])
                                                          (Con
                                                            (some
                                                              («namespace».Long (implode (lit "Ast"))
                                                                («namespace».Short (implode (lit "Copyaw8aw8")))))
                                                            [])
                                                          (If
                                                            (App (Test ast.Equal IntT)
                                                              [Ident («namespace».Short (implode (lit "v2"))),
                                                                Lit (IntLit (int_of_num 24))])
                                                            (Con
                                                              (some
                                                                («namespace».Long (implode (lit "Ast"))
                                                                  («namespace».Short (implode (lit "Copyvecvec")))))
                                                              [])
                                                            (If
                                                              (App (Test ast.Equal IntT)
                                                                [Ident («namespace».Short (implode (lit "v2"))),
                                                                  Lit (IntLit (int_of_num 25))])
                                                              (Con
                                                                (some
                                                                  («namespace».Long (implode (lit "Ast"))
                                                                    («namespace».Short (implode (lit "Copyvecarr")))))
                                                                [])
                                                              (If
                                                                (App (Test ast.Equal IntT)
                                                                  [Ident («namespace».Short (implode (lit "v2"))),
                                                                    Lit (IntLit (int_of_num 26))])
                                                                (Con
                                                                  (some
                                                                    («namespace».Long (implode (lit "Ast"))
                                                                      («namespace».Short (implode (lit "Copyarrvec")))))
                                                                  [])
                                                                (If
                                                                  (App (Test ast.Equal IntT)
                                                                    [Ident («namespace».Short (implode (lit "v2"))),
                                                                      Lit (IntLit (int_of_num 27))])
                                                                  (Con
                                                                    (some
                                                                      («namespace».Long (implode (lit "Ast"))
                                                                        («namespace».Short
                                                                          (implode (lit "Copyarrarr")))))
                                                                    [])
                                                                  (If
                                                                    (App (Test ast.Equal IntT)
                                                                      [Ident («namespace».Short (implode (lit "v2"))),
                                                                        Lit (IntLit (int_of_num 28))])
                                                                    (Con
                                                                      (some
                                                                        («namespace».Long (implode (lit "Ast"))
                                                                          («namespace».Short
                                                                            (implode (lit "Xoraw8str_unsafe")))))
                                                                      [])
                                                                    (If
                                                                      (App (Test ast.Equal IntT)
                                                                        [Ident («namespace».Short (implode (lit "v2"))),
                                                                          Lit (IntLit (int_of_num 29))])
                                                                      (Con
                                                                        (some
                                                                          («namespace».Long (implode (lit "Ast"))
                                                                            («namespace».Short
                                                                              (implode (lit "Implode")))))
                                                                        [])
                                                                      (If
                                                                        (App (Test ast.Equal IntT)
                                                                          [Ident
                                                                              («namespace».Short (implode (lit "v2"))),
                                                                            Lit (IntLit (int_of_num 30))])
                                                                        (Con
                                                                          (some
                                                                            («namespace».Long (implode (lit "Ast"))
                                                                              («namespace».Short
                                                                                (implode (lit "Explode")))))
                                                                          [])
                                                                        (If
                                                                          (App (Test ast.Equal IntT)
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v2"))),
                                                                              Lit (IntLit (int_of_num 31))])
                                                                          (Con
                                                                            (some
                                                                              («namespace».Long (implode (lit "Ast"))
                                                                                («namespace».Short
                                                                                  (implode (lit "Strsub")))))
                                                                            [])
                                                                          (If
                                                                            (App (Test ast.Equal IntT)
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v2"))),
                                                                                Lit (IntLit (int_of_num 32))])
                                                                            (Con
                                                                              (some
                                                                                («namespace».Long (implode (lit "Ast"))
                                                                                  («namespace».Short
                                                                                    (implode (lit "Strlen")))))
                                                                              [])
                                                                            (If
                                                                              (App (Test ast.Equal IntT)
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v2"))),
                                                                                  Lit (IntLit (int_of_num 33))])
                                                                              (Con
                                                                                (some
                                                                                  («namespace».Long
                                                                                    (implode (lit "Ast"))
                                                                                    («namespace».Short
                                                                                      (implode (lit "Strscaneq")))))
                                                                                [])
                                                                              (If
                                                                                (App (Test ast.Equal IntT)
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v2"))),
                                                                                    Lit (IntLit (int_of_num 34))])
                                                                                (Con
                                                                                  (some
                                                                                    («namespace».Long
                                                                                      (implode (lit "Ast"))
                                                                                      («namespace».Short
                                                                                        (implode (lit "Strscanneq")))))
                                                                                  [])
                                                                                (If
                                                                                  (App (Test ast.Equal IntT)
                                                                                    [Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "v2"))),
                                                                                      Lit (IntLit (int_of_num 35))])
                                                                                  (Con
                                                                                    (some
                                                                                      («namespace».Long
                                                                                        (implode (lit "Ast"))
                                                                                        («namespace».Short
                                                                                          (implode (lit "Strcat")))))
                                                                                    [])
                                                                                  (If
                                                                                    (App (Test ast.Equal IntT)
                                                                                      [Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "v2"))),
                                                                                        Lit (IntLit (int_of_num 36))])
                                                                                    (Con
                                                                                      (some
                                                                                        («namespace».Long
                                                                                          (implode (lit "Ast"))
                                                                                          («namespace».Short
                                                                                            (implode
                                                                                              (lit "Vfromlist")))))
                                                                                      [])
                                                                                    (If
                                                                                      (App (Test ast.Equal IntT)
                                                                                        [Ident
                                                                                            («namespace».Short
                                                                                              (implode (lit "v2"))),
                                                                                          Lit (IntLit (int_of_num 37))])
                                                                                      (Con
                                                                                        (some
                                                                                          («namespace».Long
                                                                                            (implode (lit "Ast"))
                                                                                            («namespace».Short
                                                                                              (implode (lit "Vsub")))))
                                                                                        [])
                                                                                      (If
                                                                                        (App (Test ast.Equal IntT)
                                                                                          [Ident
                                                                                              («namespace».Short
                                                                                                (implode (lit "v2"))),
                                                                                            Lit
                                                                                              (IntLit (int_of_num 38))])
                                                                                        (Con
                                                                                          (some
                                                                                            («namespace».Long
                                                                                              (implode (lit "Ast"))
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit "Vlength")))))
                                                                                          [])
                                                                                        (If
                                                                                          (App (Test ast.Equal IntT)
                                                                                            [Ident
                                                                                                («namespace».Short
                                                                                                  (implode (lit "v2"))),
                                                                                              Lit
                                                                                                (IntLit
                                                                                                  (int_of_num 39))])
                                                                                          (Con
                                                                                            (some
                                                                                              («namespace».Long
                                                                                                (implode (lit "Ast"))
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "Aalloc")))))
                                                                                            [])
                                                                                          (If
                                                                                            (App (Test ast.Equal IntT)
                                                                                              [Ident
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "v2"))),
                                                                                                Lit
                                                                                                  (IntLit
                                                                                                    (int_of_num 40))])
                                                                                            (Con
                                                                                              (some
                                                                                                («namespace».Long
                                                                                                  (implode (lit "Ast"))
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit
                                                                                                        "Aallocempty")))))
                                                                                              [])
                                                                                            (If
                                                                                              (App (Test ast.Equal IntT)
                                                                                                [Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "v2"))),
                                                                                                  Lit
                                                                                                    (IntLit
                                                                                                      (int_of_num 41))])
                                                                                              (Con
                                                                                                (some
                                                                                                  («namespace».Long
                                                                                                    (implode
                                                                                                      (lit "Ast"))
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit
                                                                                                          "Aallocfixed")))))
                                                                                                [])
                                                                                              (If
                                                                                                (App
                                                                                                  (Test ast.Equal IntT)
                                                                                                  [Ident
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit "v2"))),
                                                                                                    Lit
                                                                                                      (IntLit
                                                                                                        (int_of_num
                                                                                                          42))])
                                                                                                (Con
                                                                                                  (some
                                                                                                    («namespace».Long
                                                                                                      (implode
                                                                                                        (lit "Ast"))
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit
                                                                                                            "Asub")))))
                                                                                                  [])
                                                                                                (If
                                                                                                  (App
                                                                                                    (Test ast.Equal
                                                                                                      IntT)
                                                                                                    [Ident
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "v2"))),
                                                                                                      Lit
                                                                                                        (IntLit
                                                                                                          (int_of_num
                                                                                                            43))])
                                                                                                  (Con
                                                                                                    (some
                                                                                                      («namespace».Long
                                                                                                        (implode
                                                                                                          (lit "Ast"))
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "Alength")))))
                                                                                                    [])
                                                                                                  (If
                                                                                                    (App
                                                                                                      (Test ast.Equal
                                                                                                        IntT)
                                                                                                      [Ident
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "v2"))),
                                                                                                        Lit
                                                                                                          (IntLit
                                                                                                            (int_of_num
                                                                                                              44))])
                                                                                                    (Con
                                                                                                      (some
                                                                                                        («namespace».Long
                                                                                                          (implode
                                                                                                            (lit "Ast"))
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "Aupdate")))))
                                                                                                      [])
                                                                                                    (If
                                                                                                      (App
                                                                                                        (Test ast.Equal
                                                                                                          IntT)
                                                                                                        [Ident
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "v2"))),
                                                                                                          Lit
                                                                                                            (IntLit
                                                                                                              (int_of_num
                                                                                                                45))])
                                                                                                      (Con
                                                                                                        (some
                                                                                                          («namespace».Long
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "Ast"))
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "Strsub_unsafe")))))
                                                                                                        [])
                                                                                                      (If
                                                                                                        (App
                                                                                                          (Test
                                                                                                            ast.Equal
                                                                                                            IntT)
                                                                                                          [Ident
                                                                                                              («namespace».Short
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "v2"))),
                                                                                                            Lit
                                                                                                              (IntLit
                                                                                                                (int_of_num
                                                                                                                  46))])
                                                                                                        (Con
                                                                                                          (some
                                                                                                            («namespace».Long
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "Ast"))
                                                                                                              («namespace».Short
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "Vsub_unsafe")))))
                                                                                                          [])
                                                                                                        (If
                                                                                                          (App
                                                                                                            (Test
                                                                                                              ast.Equal
                                                                                                              IntT)
                                                                                                            [Ident
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "v2"))),
                                                                                                              Lit
                                                                                                                (IntLit
                                                                                                                  (int_of_num
                                                                                                                    47))])
                                                                                                          (Con
                                                                                                            (some
                                                                                                              («namespace».Long
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "Ast"))
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "Asub_unsafe")))))
                                                                                                            [])
                                                                                                          (If
                                                                                                            (App
                                                                                                              (Test
                                                                                                                ast.Equal
                                                                                                                IntT)
                                                                                                              [Ident
                                                                                                                  («namespace».Short
                                                                                                                    (implode
                                                                                                                      (lit
                                                                                                                        "v2"))),
                                                                                                                Lit
                                                                                                                  (IntLit
                                                                                                                    (int_of_num
                                                                                                                      48))])
                                                                                                            (Con
                                                                                                              (some
                                                                                                                («namespace».Long
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "Ast"))
                                                                                                                  («namespace».Short
                                                                                                                    (implode
                                                                                                                      (lit
                                                                                                                        "Aupdate_unsafe")))))
                                                                                                              [])
                                                                                                            (If
                                                                                                              (App
                                                                                                                (Test
                                                                                                                  ast.Equal
                                                                                                                  IntT)
                                                                                                                [Ident
                                                                                                                    («namespace».Short
                                                                                                                      (implode
                                                                                                                        (lit
                                                                                                                          "v2"))),
                                                                                                                  Lit
                                                                                                                    (IntLit
                                                                                                                      (int_of_num
                                                                                                                        49))])
                                                                                                              (Con
                                                                                                                (some
                                                                                                                  («namespace».Long
                                                                                                                    (implode
                                                                                                                      (lit
                                                                                                                        "Ast"))
                                                                                                                    («namespace».Short
                                                                                                                      (implode
                                                                                                                        (lit
                                                                                                                          "Aw8sub_unsafe")))))
                                                                                                                [])
                                                                                                              (If
                                                                                                                (App
                                                                                                                  (Test
                                                                                                                    ast.Equal
                                                                                                                    IntT)
                                                                                                                  [Ident
                                                                                                                      («namespace».Short
                                                                                                                        (implode
                                                                                                                          (lit
                                                                                                                            "v2"))),
                                                                                                                    Lit
                                                                                                                      (IntLit
                                                                                                                        (int_of_num
                                                                                                                          50))])
                                                                                                                (Con
                                                                                                                  (some
                                                                                                                    («namespace».Long
                                                                                                                      (implode
                                                                                                                        (lit
                                                                                                                          "Ast"))
                                                                                                                      («namespace».Short
                                                                                                                        (implode
                                                                                                                          (lit
                                                                                                                            "Aw8update_unsafe")))))
                                                                                                                  [])
                                                                                                                (If
                                                                                                                  (App
                                                                                                                    (Test
                                                                                                                      ast.Equal
                                                                                                                      IntT)
                                                                                                                    [Ident
                                                                                                                        («namespace».Short
                                                                                                                          (implode
                                                                                                                            (lit
                                                                                                                              "v2"))),
                                                                                                                      Lit
                                                                                                                        (IntLit
                                                                                                                          (int_of_num
                                                                                                                            51))])
                                                                                                                  (Con
                                                                                                                    (some
                                                                                                                      («namespace».Long
                                                                                                                        (implode
                                                                                                                          (lit
                                                                                                                            "Ast"))
                                                                                                                        («namespace».Short
                                                                                                                          (implode
                                                                                                                            (lit
                                                                                                                              "Aw8subbit_unsafe")))))
                                                                                                                    [])
                                                                                                                  (If
                                                                                                                    (App
                                                                                                                      (Test
                                                                                                                        ast.Equal
                                                                                                                        IntT)
                                                                                                                      [Ident
                                                                                                                          («namespace».Short
                                                                                                                            (implode
                                                                                                                              (lit
                                                                                                                                "v2"))),
                                                                                                                        Lit
                                                                                                                          (IntLit
                                                                                                                            (int_of_num
                                                                                                                              52))])
                                                                                                                    (Con
                                                                                                                      (some
                                                                                                                        («namespace».Long
                                                                                                                          (implode
                                                                                                                            (lit
                                                                                                                              "Ast"))
                                                                                                                          («namespace».Short
                                                                                                                            (implode
                                                                                                                              (lit
                                                                                                                                "Aw8updatebit_unsafe")))))
                                                                                                                      [])
                                                                                                                    (If
                                                                                                                      (App
                                                                                                                        (Test
                                                                                                                          ast.Equal
                                                                                                                          IntT)
                                                                                                                        [Ident
                                                                                                                            («namespace».Short
                                                                                                                              (implode
                                                                                                                                (lit
                                                                                                                                  "v2"))),
                                                                                                                          Lit
                                                                                                                            (IntLit
                                                                                                                              (int_of_num
                                                                                                                                53))])
                                                                                                                      (Con
                                                                                                                        (some
                                                                                                                          («namespace».Long
                                                                                                                            (implode
                                                                                                                              (lit
                                                                                                                                "Ast"))
                                                                                                                            («namespace».Short
                                                                                                                              (implode
                                                                                                                                (lit
                                                                                                                                  "Thunkop")))))
                                                                                                                        [App
                                                                                                                            Opapp
                                                                                                                            [Ident
                                                                                                                                («namespace».Short
                                                                                                                                  (implode
                                                                                                                                    (lit
                                                                                                                                      "ast_thunk_op_dec'"))),
                                                                                                                              App
                                                                                                                                Opapp
                                                                                                                                [App
                                                                                                                                    Opapp
                                                                                                                                    [Ident
                                                                                                                                        («namespace».Short
                                                                                                                                          (implode
                                                                                                                                            (lit
                                                                                                                                              "nth_2"))),
                                                                                                                                      Lit
                                                                                                                                        (IntLit
                                                                                                                                          (int_of_num
                                                                                                                                            0))],
                                                                                                                                  Ident
                                                                                                                                    («namespace».Short
                                                                                                                                      (implode
                                                                                                                                        (lit
                                                                                                                                          "v1")))]]])
                                                                                                                      (If
                                                                                                                        (App
                                                                                                                          (Test
                                                                                                                            ast.Equal
                                                                                                                            IntT)
                                                                                                                          [Ident
                                                                                                                              («namespace».Short
                                                                                                                                (implode
                                                                                                                                  (lit
                                                                                                                                    "v2"))),
                                                                                                                            Lit
                                                                                                                              (IntLit
                                                                                                                                (int_of_num
                                                                                                                                  54))])
                                                                                                                        (Con
                                                                                                                          (some
                                                                                                                            («namespace».Long
                                                                                                                              (implode
                                                                                                                                (lit
                                                                                                                                  "Ast"))
                                                                                                                              («namespace».Short
                                                                                                                                (implode
                                                                                                                                  (lit
                                                                                                                                    "Listappend")))))
                                                                                                                          [])
                                                                                                                        (If
                                                                                                                          (App
                                                                                                                            (Test
                                                                                                                              ast.Equal
                                                                                                                              IntT)
                                                                                                                            [Ident
                                                                                                                                («namespace».Short
                                                                                                                                  (implode
                                                                                                                                    (lit
                                                                                                                                      "v2"))),
                                                                                                                              Lit
                                                                                                                                (IntLit
                                                                                                                                  (int_of_num
                                                                                                                                    55))])
                                                                                                                          (Con
                                                                                                                            (some
                                                                                                                              («namespace».Long
                                                                                                                                (implode
                                                                                                                                  (lit
                                                                                                                                    "Ast"))
                                                                                                                                («namespace».Short
                                                                                                                                  (implode
                                                                                                                                    (lit
                                                                                                                                      "Configgc")))))
                                                                                                                            [])
                                                                                                                          (If
                                                                                                                            (App
                                                                                                                              (Test
                                                                                                                                ast.Equal
                                                                                                                                IntT)
                                                                                                                              [Ident
                                                                                                                                  («namespace».Short
                                                                                                                                    (implode
                                                                                                                                      (lit
                                                                                                                                        "v2"))),
                                                                                                                                Lit
                                                                                                                                  (IntLit
                                                                                                                                    (int_of_num
                                                                                                                                      56))])
                                                                                                                            (Con
                                                                                                                              (some
                                                                                                                                («namespace».Long
                                                                                                                                  (implode
                                                                                                                                    (lit
                                                                                                                                      "Ast"))
                                                                                                                                  («namespace».Short
                                                                                                                                    (implode
                                                                                                                                      (lit
                                                                                                                                        "Ffi")))))
                                                                                                                              [App
                                                                                                                                  Opapp
                                                                                                                                  [Ident
                                                                                                                                      («namespace».Short
                                                                                                                                        (implode
                                                                                                                                          (lit
                                                                                                                                            "mlstring_dec'"))),
                                                                                                                                    App
                                                                                                                                      Opapp
                                                                                                                                      [App
                                                                                                                                          Opapp
                                                                                                                                          [Ident
                                                                                                                                              («namespace».Short
                                                                                                                                                (implode
                                                                                                                                                  (lit
                                                                                                                                                    "nth_2"))),
                                                                                                                                            Lit
                                                                                                                                              (IntLit
                                                                                                                                                (int_of_num
                                                                                                                                                  0))],
                                                                                                                                        Ident
                                                                                                                                          («namespace».Short
                                                                                                                                            (implode
                                                                                                                                              (lit
                                                                                                                                                "v1")))]]])
                                                                                                                            (If
                                                                                                                              (App
                                                                                                                                (Test
                                                                                                                                  ast.Equal
                                                                                                                                  IntT)
                                                                                                                                [Ident
                                                                                                                                    («namespace».Short
                                                                                                                                      (implode
                                                                                                                                        (lit
                                                                                                                                          "v2"))),
                                                                                                                                  Lit
                                                                                                                                    (IntLit
                                                                                                                                      (int_of_num
                                                                                                                                        57))])
                                                                                                                              (Con
                                                                                                                                (some
                                                                                                                                  («namespace».Long
                                                                                                                                    (implode
                                                                                                                                      (lit
                                                                                                                                        "Ast"))
                                                                                                                                    («namespace».Short
                                                                                                                                      (implode
                                                                                                                                        (lit
                                                                                                                                          "Eval")))))
                                                                                                                                [])
                                                                                                                              (Con
                                                                                                                                (some
                                                                                                                                  («namespace».Long
                                                                                                                                    (implode
                                                                                                                                      (lit
                                                                                                                                        "Ast"))
                                                                                                                                    («namespace».Short
                                                                                                                                      (implode
                                                                                                                                        (lit
                                                                                                                                          "Env_id")))))
                                                                                                                                [])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))])

/- HOL4: decodeProg_env_66 = write «ast_op_dec'» ast_op_dec'_v decodeProg_env_65 -/
def decodeProg_env_66 : sem_env v := write (implode (lit "ast_op_dec'")) ast_op_dec'_v decodeProg_env_65

/- HOL4: source_to_flat_glob_info_dec'_v =
  Closure (merge_env decodeProg_env_66 (merge_env inferProg_env_104 init_env)) «v3»
    (Mat (Var (Short «v3»))
       [(Pcon (SOME (Short «Tree»)) [Pvar «v2»; Pvar «v1»],
         If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 0)])
           (Con (SOME (Long «from_labProg» (Short «Noinfo»))) [])
           (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 1)])
              (Con (SOME (Long «from_labProg» (Short «Infolit»)))
                 [App Opapp
                    [Var (Short «ast_lit_dec'»);
                     App Opapp [App Opapp [Var (Short «nth_2»); Lit (IntLit 0)]; Var (Short «v1»)]]])
              (Con (SOME (Long «from_labProg» (Short «Infoprim»)))
                 [App Opapp
                    [Var (Short «num_dec'»);
                     App Opapp [App Opapp [Var (Short «nth_2»); Lit (IntLit 0)]; Var (Short «v1»)]];
                  App Opapp
                    [Var (Short «ast_op_dec'»);
                     App Opapp [App Opapp [Var (Short «nth_2»); Lit (IntLit 1)]; Var (Short «v1»)]]])))]) -/
def source_to_flat_glob_info_dec'_v : v :=
  Closure (merge_env decodeProg_env_66 (merge_env inferProg_env_104 init_env)) (implode (lit "v3"))
    (Mat (Ident («namespace».Short (implode (lit "v3"))))
      [(Pcon (some («namespace».Short (implode (lit "Tree")))) [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          If (App (Test ast.Equal IntT) [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 0))])
            (Con (some («namespace».Long (implode (lit "from_labProg")) («namespace».Short (implode (lit "Noinfo")))))
              [])
            (If
              (App (Test ast.Equal IntT) [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 1))])
              (Con
                (some («namespace».Long (implode (lit "from_labProg")) («namespace».Short (implode (lit "Infolit")))))
                [App Opapp
                    [Ident («namespace».Short (implode (lit "ast_lit_dec'"))),
                      App Opapp
                        [App Opapp [Ident («namespace».Short (implode (lit "nth_2"))), Lit (IntLit (int_of_num 0))],
                          Ident («namespace».Short (implode (lit "v1")))]]])
              (Con
                (some («namespace».Long (implode (lit "from_labProg")) («namespace».Short (implode (lit "Infoprim")))))
                [App Opapp
                    [Ident («namespace».Short (implode (lit "num_dec'"))),
                      App Opapp
                        [App Opapp [Ident («namespace».Short (implode (lit "nth_2"))), Lit (IntLit (int_of_num 0))],
                          Ident («namespace».Short (implode (lit "v1")))]],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "ast_op_dec'"))),
                      App Opapp
                        [App Opapp [Ident («namespace».Short (implode (lit "nth_2"))), Lit (IntLit (int_of_num 1))],
                          Ident («namespace».Short (implode (lit "v1")))]]])))])

/- HOL4: decodeProg_env_67 = write «source_to_flat_glob_info_dec'» source_to_flat_glob_info_dec'_v decodeProg_env_66 -/
def decodeProg_env_67 : sem_env v :=
  write (implode (lit "source_to_flat_glob_info_dec'")) source_to_flat_glob_info_dec'_v decodeProg_env_66

/- HOL4: source_to_flat_var_name_dec'_v =
  Closure (merge_env decodeProg_env_67 (merge_env inferProg_env_104 init_env)) «v3»
    (Mat (Var (Short «v3»))
       [(Pcon (SOME (Short «Tree»)) [Pvar «v2»; Pvar «v1»],
         If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 0)])
           (Con (SOME (Long «from_labProg» (Short «Glob»)))
              [App Opapp
                 [Var (Short «backend_common_tra_dec'»);
                  App Opapp [App Opapp [Var (Short «nth_2»); Lit (IntLit 0)]; Var (Short «v1»)]];
               App Opapp
                 [Var (Short «num_dec'»); App Opapp [App Opapp [Var (Short «nth_2»); Lit (IntLit 1)]; Var (Short «v1»)]];
               App Opapp
                 [Var (Short «source_to_flat_glob_info_dec'»);
                  App Opapp [App Opapp [Var (Short «nth_2»); Lit (IntLit 2)]; Var (Short «v1»)]]])
           (Con (SOME (Long «from_labProg» (Short «Local»)))
              [App Opapp
                 [Var (Short «backend_common_tra_dec'»);
                  App Opapp [App Opapp [Var (Short «nth_2»); Lit (IntLit 0)]; Var (Short «v1»)]];
               App Opapp
                 [Var (Short «mlstring_dec'»);
                  App Opapp [App Opapp [Var (Short «nth_2»); Lit (IntLit 1)]; Var (Short «v1»)]]]))]) -/
def source_to_flat_var_name_dec'_v : v :=
  Closure (merge_env decodeProg_env_67 (merge_env inferProg_env_104 init_env)) (implode (lit "v3"))
    (Mat (Ident («namespace».Short (implode (lit "v3"))))
      [(Pcon (some («namespace».Short (implode (lit "Tree")))) [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          If (App (Test ast.Equal IntT) [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 0))])
            (Con (some («namespace».Long (implode (lit "from_labProg")) («namespace».Short (implode (lit "Glob")))))
              [App Opapp
                  [Ident («namespace».Short (implode (lit "backend_common_tra_dec'"))),
                    App Opapp
                      [App Opapp [Ident («namespace».Short (implode (lit "nth_2"))), Lit (IntLit (int_of_num 0))],
                        Ident («namespace».Short (implode (lit "v1")))]],
                App Opapp
                  [Ident («namespace».Short (implode (lit "num_dec'"))),
                    App Opapp
                      [App Opapp [Ident («namespace».Short (implode (lit "nth_2"))), Lit (IntLit (int_of_num 1))],
                        Ident («namespace».Short (implode (lit "v1")))]],
                App Opapp
                  [Ident («namespace».Short (implode (lit "source_to_flat_glob_info_dec'"))),
                    App Opapp
                      [App Opapp [Ident («namespace».Short (implode (lit "nth_2"))), Lit (IntLit (int_of_num 2))],
                        Ident («namespace».Short (implode (lit "v1")))]]])
            (Con (some («namespace».Long (implode (lit "from_labProg")) («namespace».Short (implode (lit "Local")))))
              [App Opapp
                  [Ident («namespace».Short (implode (lit "backend_common_tra_dec'"))),
                    App Opapp
                      [App Opapp [Ident («namespace».Short (implode (lit "nth_2"))), Lit (IntLit (int_of_num 0))],
                        Ident («namespace».Short (implode (lit "v1")))]],
                App Opapp
                  [Ident («namespace».Short (implode (lit "mlstring_dec'"))),
                    App Opapp
                      [App Opapp [Ident («namespace».Short (implode (lit "nth_2"))), Lit (IntLit (int_of_num 1))],
                        Ident («namespace».Short (implode (lit "v1")))]]]))])

/- HOL4: decodeProg_env_68 = write «source_to_flat_var_name_dec'» source_to_flat_var_name_dec'_v decodeProg_env_67 -/
def decodeProg_env_68 : sem_env v :=
  write (implode (lit "source_to_flat_var_name_dec'")) source_to_flat_var_name_dec'_v decodeProg_env_67

/- HOL4: source_to_flat_var_name_dec_v =
  Closure (merge_env decodeProg_env_68 (merge_env inferProg_env_104 init_env)) «v1_x_»
    (App Opapp
       [App Opapp
          [App Opapp
             [Var (Short «o»);
              App Opapp [App Opapp [Var (Short «pair_»); Var (Short «source_to_flat_var_name_dec'»)]; Var (Short «id»)]];
           Var (Short «num_tree_dec_1»)]; Var (Short «v1_x_»)]) -/
def source_to_flat_var_name_dec_v : v :=
  Closure (merge_env decodeProg_env_68 (merge_env inferProg_env_104 init_env)) (implode (lit "v1_x_"))
    (App Opapp
      [App Opapp
          [App Opapp
              [Ident («namespace».Short (implode (lit "o"))),
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "pair_"))),
                        Ident («namespace».Short (implode (lit "source_to_flat_var_name_dec'")))],
                    Ident («namespace».Short (implode (lit "id")))]],
            Ident («namespace».Short (implode (lit "num_tree_dec_1")))],
        Ident («namespace».Short (implode (lit "v1_x_")))])

/- HOL4: decodeProg_env_69 = write «source_to_flat_var_name_dec» source_to_flat_var_name_dec_v decodeProg_env_68 -/
def decodeProg_env_69 : sem_env v :=
  write (implode (lit "source_to_flat_var_name_dec")) source_to_flat_var_name_dec_v decodeProg_env_68

/- HOL4: source_to_flat_environment_dec_v =
  Closure (merge_env decodeProg_env_69 (merge_env inferProg_env_104 init_env)) «v4»
    (App Opapp
       [App Opapp
          [App Opapp
             [Var (Short «pair_»);
              Fun «v3»
                (Mat (Var (Short «v3»))
                   [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                     Con (SOME (Long «from_labProg» (Short «Recordtypeenvironment»)))
                       [Var (Short «v2»); Var (Short «v1»)])])]; Var (Short «id»)];
        App Opapp
          [App Opapp
             [App Opapp
                [Var (Short «prod_dec»);
                 App Opapp
                   [Var (Short «namespace_dec_1»);
                    App Opapp
                      [App Opapp [Var (Short «prod_dec»); Var (Short «num_dec_1»)];
                       App Opapp
                         [Var (Short «option_dec»);
                          App Opapp
                            [App Opapp [Var (Short «prod_dec»); Var (Short «num_dec_1»)];
                             App Opapp
                               [Var (Short «list_dec_1»);
                                App Opapp
                                  [App Opapp [Var (Short «prod_dec»); Var (Short «num_dec_1»)]; Var (Short «num_dec_1»)]]]]]]];
              App Opapp [Var (Short «namespace_dec_1»); Var (Short «source_to_flat_var_name_dec»)]]; Var (Short «v4»)]]) -/
def source_to_flat_environment_dec_v : v :=
  Closure (merge_env decodeProg_env_69 (merge_env inferProg_env_104 init_env)) (implode (lit "v4"))
    (App Opapp
      [App Opapp
          [App Opapp
              [Ident («namespace».Short (implode (lit "pair_"))),
                Fun (implode (lit "v3"))
                  (Mat (Ident («namespace».Short (implode (lit "v3"))))
                    [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                        Con
                          (some
                            («namespace».Long (implode (lit "from_labProg"))
                              («namespace».Short (implode (lit "Recordtypeenvironment")))))
                          [Ident («namespace».Short (implode (lit "v2"))),
                            Ident («namespace».Short (implode (lit "v1")))])])],
            Ident («namespace».Short (implode (lit "id")))],
        App Opapp
          [App Opapp
              [App Opapp
                  [Ident («namespace».Short (implode (lit "prod_dec"))),
                    App Opapp
                      [Ident («namespace».Short (implode (lit "namespace_dec_1"))),
                        App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "prod_dec"))),
                                Ident («namespace».Short (implode (lit "num_dec_1")))],
                            App Opapp
                              [Ident («namespace».Short (implode (lit "option_dec"))),
                                App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "prod_dec"))),
                                        Ident («namespace».Short (implode (lit "num_dec_1")))],
                                    App Opapp
                                      [Ident («namespace».Short (implode (lit "list_dec_1"))),
                                        App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "prod_dec"))),
                                                Ident («namespace».Short (implode (lit "num_dec_1")))],
                                            Ident («namespace».Short (implode (lit "num_dec_1")))]]]]]]],
                App Opapp
                  [Ident («namespace».Short (implode (lit "namespace_dec_1"))),
                    Ident («namespace».Short (implode (lit "source_to_flat_var_name_dec")))]],
            Ident («namespace».Short (implode (lit "v4")))]])

/- HOL4: decodeProg_env_70 = write «source_to_flat_environment_dec» source_to_flat_environment_dec_v decodeProg_env_69 -/
def decodeProg_env_70 : sem_env v :=
  write (implode (lit "source_to_flat_environment_dec")) source_to_flat_environment_dec_v decodeProg_env_69

/- HOL4: source_to_flat_environment_store_dec_v =
  Closure (merge_env decodeProg_env_70 (merge_env inferProg_env_104 init_env)) «v4»
    (App Opapp
       [App Opapp
          [App Opapp
             [Var (Short «pair_»);
              Fun «v3»
                (Mat (Var (Short «v3»))
                   [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                     Con (SOME (Long «from_labProg» (Short «Recordtypeenvironment_store»)))
                       [Var (Short «v2»); Var (Short «v1»)])])]; Var (Short «id»)];
        App Opapp
          [App Opapp
             [App Opapp [Var (Short «prod_dec»); Var (Short «num_dec_1»)];
              App Opapp
                [Var (Short «spt_dec»); App Opapp [Var (Short «spt_dec»); Var (Short «source_to_flat_environment_dec»)]]];
           Var (Short «v4»)]]) -/
def source_to_flat_environment_store_dec_v : v :=
  Closure (merge_env decodeProg_env_70 (merge_env inferProg_env_104 init_env)) (implode (lit "v4"))
    (App Opapp
      [App Opapp
          [App Opapp
              [Ident («namespace».Short (implode (lit "pair_"))),
                Fun (implode (lit "v3"))
                  (Mat (Ident («namespace».Short (implode (lit "v3"))))
                    [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                        Con
                          (some
                            («namespace».Long (implode (lit "from_labProg"))
                              («namespace».Short (implode (lit "Recordtypeenvironment_store")))))
                          [Ident («namespace».Short (implode (lit "v2"))),
                            Ident («namespace».Short (implode (lit "v1")))])])],
            Ident («namespace».Short (implode (lit "id")))],
        App Opapp
          [App Opapp
              [App Opapp
                  [Ident («namespace».Short (implode (lit "prod_dec"))),
                    Ident («namespace».Short (implode (lit "num_dec_1")))],
                App Opapp
                  [Ident («namespace».Short (implode (lit "spt_dec"))),
                    App Opapp
                      [Ident («namespace».Short (implode (lit "spt_dec"))),
                        Ident («namespace».Short (implode (lit "source_to_flat_environment_dec")))]]],
            Ident («namespace».Short (implode (lit "v4")))]])

/- HOL4: decodeProg_env_71 =
  write «source_to_flat_environment_store_dec» source_to_flat_environment_store_dec_v decodeProg_env_70 -/
def decodeProg_env_71 : sem_env v :=
  write (implode (lit "source_to_flat_environment_store_dec")) source_to_flat_environment_store_dec_v decodeProg_env_70

/- HOL4: source_to_flat_config_dec_v =
  Closure (merge_env decodeProg_env_71 (merge_env inferProg_env_104 init_env)) «v8»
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
                             Con (SOME (Long «from_labProg» (Short «Recordtypeconfig_2»)))
                               [Var (Short «v6»); Var (Short «v4»); Var (Short «v2»); Var (Short «v1»)])])])])];
           Var (Short «id»)];
        App Opapp
          [App Opapp
             [App Opapp [Var (Short «prod_dec»); Var (Short «source_to_flat_next_indices_dec»)];
              App Opapp
                [App Opapp [Var (Short «prod_dec»); Var (Short «source_to_flat_environment_dec»)];
                 App Opapp
                   [App Opapp [Var (Short «prod_dec»); Var (Short «flat_pattern_config_dec»)];
                    Var (Short «source_to_flat_environment_store_dec»)]]]; Var (Short «v8»)]]) -/
def source_to_flat_config_dec_v : v :=
  Closure (merge_env decodeProg_env_71 (merge_env inferProg_env_104 init_env)) (implode (lit "v8"))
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
                                          («namespace».Short (implode (lit "Recordtypeconfig_2")))))
                                      [Ident («namespace».Short (implode (lit "v6"))),
                                        Ident («namespace».Short (implode (lit "v4"))),
                                        Ident («namespace».Short (implode (lit "v2"))),
                                        Ident («namespace».Short (implode (lit "v1")))])])])])],
            Ident («namespace».Short (implode (lit "id")))],
        App Opapp
          [App Opapp
              [App Opapp
                  [Ident («namespace».Short (implode (lit "prod_dec"))),
                    Ident («namespace».Short (implode (lit "source_to_flat_next_indices_dec")))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "prod_dec"))),
                        Ident («namespace».Short (implode (lit "source_to_flat_environment_dec")))],
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "prod_dec"))),
                            Ident («namespace».Short (implode (lit "flat_pattern_config_dec")))],
                        Ident («namespace».Short (implode (lit "source_to_flat_environment_store_dec")))]]],
            Ident («namespace».Short (implode (lit "v8")))]])

/- HOL4: decodeProg_env_72 = write «source_to_flat_config_dec» source_to_flat_config_dec_v decodeProg_env_71 -/
def decodeProg_env_72 : sem_env v :=
  write (implode (lit "source_to_flat_config_dec")) source_to_flat_config_dec_v decodeProg_env_71

/- HOL4: asm_arch_width_dec'_v =
  Closure (merge_env decodeProg_env_72 (merge_env inferProg_env_104 init_env)) «v3»
    (Mat (Var (Short «v3»))
       [(Pcon (SOME (Short «Tree»)) [Pvar «v2»; Pvar «v1»],
         If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 0)])
           (Con (SOME (Long «from_labProg» (Short «Arch32»))) []) (Con (SOME (Long «from_labProg» (Short «Arch64»))) []))]) -/
def asm_arch_width_dec'_v : v :=
  Closure (merge_env decodeProg_env_72 (merge_env inferProg_env_104 init_env)) (implode (lit "v3"))
    (Mat (Ident («namespace».Short (implode (lit "v3"))))
      [(Pcon (some («namespace».Short (implode (lit "Tree")))) [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          If (App (Test ast.Equal IntT) [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 0))])
            (Con (some («namespace».Long (implode (lit "from_labProg")) («namespace».Short (implode (lit "Arch32")))))
              [])
            (Con (some («namespace».Long (implode (lit "from_labProg")) («namespace».Short (implode (lit "Arch64")))))
              []))])

/- HOL4: decodeProg_env_73 = write «asm_arch_width_dec'» asm_arch_width_dec'_v decodeProg_env_72 -/
def decodeProg_env_73 : sem_env v :=
  write (implode (lit "asm_arch_width_dec'")) asm_arch_width_dec'_v decodeProg_env_72

/- HOL4: asm_arch_width_dec_v =
  Closure (merge_env decodeProg_env_73 (merge_env inferProg_env_104 init_env)) «v1_x_»
    (App Opapp
       [App Opapp
          [App Opapp
             [Var (Short «o»);
              App Opapp [App Opapp [Var (Short «pair_»); Var (Short «asm_arch_width_dec'»)]; Var (Short «id»)]];
           Var (Short «num_tree_dec_1»)]; Var (Short «v1_x_»)]) -/
def asm_arch_width_dec_v : v :=
  Closure (merge_env decodeProg_env_73 (merge_env inferProg_env_104 init_env)) (implode (lit "v1_x_"))
    (App Opapp
      [App Opapp
          [App Opapp
              [Ident («namespace».Short (implode (lit "o"))),
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "pair_"))),
                        Ident («namespace».Short (implode (lit "asm_arch_width_dec'")))],
                    Ident («namespace».Short (implode (lit "id")))]],
            Ident («namespace».Short (implode (lit "num_tree_dec_1")))],
        Ident («namespace».Short (implode (lit "v1_x_")))])

/- HOL4: decodeProg_env_74 = write «asm_arch_width_dec» asm_arch_width_dec_v decodeProg_env_73 -/
def decodeProg_env_74 : sem_env v :=
  write (implode (lit "asm_arch_width_dec")) asm_arch_width_dec_v decodeProg_env_73

/- HOL4: data_to_word_gc_kind_dec'_v =
  Closure (merge_env decodeProg_env_74 (merge_env inferProg_env_104 init_env)) «v3»
    (Mat (Var (Short «v3»))
       [(Pcon (SOME (Short «Tree»)) [Pvar «v2»; Pvar «v1»],
         If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 0)])
           (Con (SOME (Long «from_labProg» (Short «None_1»))) [])
           (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 1)])
              (Con (SOME (Long «from_labProg» (Short «Simple»))) [])
              (Con (SOME (Long «from_labProg» (Short «Generational»)))
                 [App Opapp
                    [App Opapp [Var (Short «list_dec'_3»); Var (Short «num_dec'»)];
                     App Opapp [App Opapp [Var (Short «nth_2»); Lit (IntLit 0)]; Var (Short «v1»)]]])))]) -/
def data_to_word_gc_kind_dec'_v : v :=
  Closure (merge_env decodeProg_env_74 (merge_env inferProg_env_104 init_env)) (implode (lit "v3"))
    (Mat (Ident («namespace».Short (implode (lit "v3"))))
      [(Pcon (some («namespace».Short (implode (lit "Tree")))) [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          If (App (Test ast.Equal IntT) [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 0))])
            (Con (some («namespace».Long (implode (lit "from_labProg")) («namespace».Short (implode (lit "None_1")))))
              [])
            (If
              (App (Test ast.Equal IntT) [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 1))])
              (Con (some («namespace».Long (implode (lit "from_labProg")) («namespace».Short (implode (lit "Simple")))))
                [])
              (Con
                (some
                  («namespace».Long (implode (lit "from_labProg")) («namespace».Short (implode (lit "Generational")))))
                [App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "list_dec'_3"))),
                          Ident («namespace».Short (implode (lit "num_dec'")))],
                      App Opapp
                        [App Opapp [Ident («namespace».Short (implode (lit "nth_2"))), Lit (IntLit (int_of_num 0))],
                          Ident («namespace».Short (implode (lit "v1")))]]])))])

/- HOL4: decodeProg_env_75 = write «data_to_word_gc_kind_dec'» data_to_word_gc_kind_dec'_v decodeProg_env_74 -/
def decodeProg_env_75 : sem_env v :=
  write (implode (lit "data_to_word_gc_kind_dec'")) data_to_word_gc_kind_dec'_v decodeProg_env_74

/- HOL4: data_to_word_gc_kind_dec_v =
  Closure (merge_env decodeProg_env_75 (merge_env inferProg_env_104 init_env)) «v1_x_»
    (App Opapp
       [App Opapp
          [App Opapp
             [Var (Short «o»);
              App Opapp [App Opapp [Var (Short «pair_»); Var (Short «data_to_word_gc_kind_dec'»)]; Var (Short «id»)]];
           Var (Short «num_tree_dec_1»)]; Var (Short «v1_x_»)]) -/
def data_to_word_gc_kind_dec_v : v :=
  Closure (merge_env decodeProg_env_75 (merge_env inferProg_env_104 init_env)) (implode (lit "v1_x_"))
    (App Opapp
      [App Opapp
          [App Opapp
              [Ident («namespace».Short (implode (lit "o"))),
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "pair_"))),
                        Ident («namespace».Short (implode (lit "data_to_word_gc_kind_dec'")))],
                    Ident («namespace».Short (implode (lit "id")))]],
            Ident («namespace».Short (implode (lit "num_tree_dec_1")))],
        Ident («namespace».Short (implode (lit "v1_x_")))])

/- HOL4: decodeProg_env_76 = write «data_to_word_gc_kind_dec» data_to_word_gc_kind_dec_v decodeProg_env_75 -/
def decodeProg_env_76 : sem_env v :=
  write (implode (lit "data_to_word_gc_kind_dec")) data_to_word_gc_kind_dec_v decodeProg_env_75

/- HOL4: data_to_word_config_dec_v =
  Closure (merge_env decodeProg_env_76 (merge_env inferProg_env_104 init_env)) «v28»
    (App Opapp
       [App Opapp
          [App Opapp
             [Var (Short «pair_»);
              Fun «v27»
                (Mat (Var (Short «v27»))
                   [(Pcon NONE [Pvar «v26»; Pvar «v25»],
                     Mat (Var (Short «v25»))
                       [(Pcon NONE [Pvar «v24»; Pvar «v23»],
                         Mat (Var (Short «v23»))
                           [(Pcon NONE [Pvar «v22»; Pvar «v21»],
                             Mat (Var (Short «v21»))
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
                                                                     Con
                                                                       (SOME
                                                                          (Long «from_labProg»
                                                                             (Short «Recordtypeconfig_6»)))
                                                                       [Var (Short «v26»); Var (Short «v24»);
                                                                        Var (Short «v22»); Var (Short «v20»);
                                                                        Var (Short «v18»); Var (Short «v16»);
                                                                        Var (Short «v14»); Var (Short «v12»);
                                                                        Var (Short «v10»); Var (Short «v8»);
                                                                        Var (Short «v6»); Var (Short «v4»);
                                                                        Var (Short «v2»); Var (Short «v1»)])])])])])])])])])])])])])])];
           Var (Short «id»)];
        App Opapp
          [App Opapp
             [App Opapp [Var (Short «prod_dec»); Var (Short «num_dec_1»)];
              App Opapp
                [App Opapp [Var (Short «prod_dec»); Var (Short «num_dec_1»)];
                 App Opapp
                   [App Opapp [Var (Short «prod_dec»); Var (Short «num_dec_1»)];
                    App Opapp
                      [App Opapp [Var (Short «prod_dec»); Var (Short «num_dec_1»)];
                       App Opapp
                         [App Opapp [Var (Short «prod_dec»); Var (Short «asm_arch_width_dec»)];
                          App Opapp
                            [App Opapp [Var (Short «prod_dec»); Var (Short «bool_dec»)];
                             App Opapp
                               [App Opapp [Var (Short «prod_dec»); Var (Short «bool_dec»)];
                                App Opapp
                                  [App Opapp [Var (Short «prod_dec»); Var (Short «bool_dec»)];
                                   App Opapp
                                     [App Opapp [Var (Short «prod_dec»); Var (Short «bool_dec»)];
                                      App Opapp
                                        [App Opapp [Var (Short «prod_dec»); Var (Short «bool_dec»)];
                                         App Opapp
                                           [App Opapp [Var (Short «prod_dec»); Var (Short «bool_dec»)];
                                            App Opapp
                                              [App Opapp [Var (Short «prod_dec»); Var (Short «bool_dec»)];
                                               App Opapp
                                                 [App Opapp [Var (Short «prod_dec»); Var (Short «bool_dec»)];
                                                  Var (Short «data_to_word_gc_kind_dec»)]]]]]]]]]]]]];
           Var (Short «v28»)]]) -/
def data_to_word_config_dec_v : v :=
  Closure (merge_env decodeProg_env_76 (merge_env inferProg_env_104 init_env)) (implode (lit "v28"))
    (App Opapp
      [App Opapp
          [App Opapp
              [Ident («namespace».Short (implode (lit "pair_"))),
                Fun (implode (lit "v27"))
                  (Mat (Ident («namespace».Short (implode (lit "v27"))))
                    [(Pcon none [Pvar (implode (lit "v26")), Pvar (implode (lit "v25"))],
                        Mat (Ident («namespace».Short (implode (lit "v25"))))
                          [(Pcon none [Pvar (implode (lit "v24")), Pvar (implode (lit "v23"))],
                              Mat (Ident («namespace».Short (implode (lit "v23"))))
                                [(Pcon none [Pvar (implode (lit "v22")), Pvar (implode (lit "v21"))],
                                    Mat (Ident («namespace».Short (implode (lit "v21"))))
                                      [(Pcon none [Pvar (implode (lit "v20")), Pvar (implode (lit "v19"))],
                                          Mat (Ident («namespace».Short (implode (lit "v19"))))
                                            [(Pcon none [Pvar (implode (lit "v18")), Pvar (implode (lit "v17"))],
                                                Mat (Ident («namespace».Short (implode (lit "v17"))))
                                                  [(Pcon none [Pvar (implode (lit "v16")), Pvar (implode (lit "v15"))],
                                                      Mat (Ident («namespace».Short (implode (lit "v15"))))
                                                        [(Pcon none
                                                              [Pvar (implode (lit "v14")), Pvar (implode (lit "v13"))],
                                                            Mat (Ident («namespace».Short (implode (lit "v13"))))
                                                              [(Pcon none
                                                                    [Pvar (implode (lit "v12")),
                                                                      Pvar (implode (lit "v11"))],
                                                                  Mat (Ident («namespace».Short (implode (lit "v11"))))
                                                                    [(Pcon none
                                                                          [Pvar (implode (lit "v10")),
                                                                            Pvar (implode (lit "v9"))],
                                                                        Mat
                                                                          (Ident
                                                                            («namespace».Short (implode (lit "v9"))))
                                                                          [(Pcon none
                                                                                [Pvar (implode (lit "v8")),
                                                                                  Pvar (implode (lit "v7"))],
                                                                              Mat
                                                                                (Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v7"))))
                                                                                [(Pcon none
                                                                                      [Pvar (implode (lit "v6")),
                                                                                        Pvar (implode (lit "v5"))],
                                                                                    Mat
                                                                                      (Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "v5"))))
                                                                                      [(Pcon none
                                                                                            [Pvar (implode (lit "v4")),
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
                                                                                                Con
                                                                                                  (some
                                                                                                    («namespace».Long
                                                                                                      (implode
                                                                                                        (lit
                                                                                                          "from_labProg"))
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit
                                                                                                            "Recordtypeconfig_6")))))
                                                                                                  [Ident
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit "v26"))),
                                                                                                    Ident
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit "v24"))),
                                                                                                    Ident
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit "v22"))),
                                                                                                    Ident
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit "v20"))),
                                                                                                    Ident
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit "v18"))),
                                                                                                    Ident
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit "v16"))),
                                                                                                    Ident
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit "v14"))),
                                                                                                    Ident
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit "v12"))),
                                                                                                    Ident
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit "v10"))),
                                                                                                    Ident
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit "v8"))),
                                                                                                    Ident
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit "v6"))),
                                                                                                    Ident
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit "v4"))),
                                                                                                    Ident
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit "v2"))),
                                                                                                    Ident
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit
                                                                                                            "v1")))])])])])])])])])])])])])])])],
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
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "prod_dec"))),
                                Ident («namespace».Short (implode (lit "num_dec_1")))],
                            App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "prod_dec"))),
                                    Ident («namespace».Short (implode (lit "asm_arch_width_dec")))],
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
                                                Ident («namespace».Short (implode (lit "bool_dec")))],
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
                                                            Ident («namespace».Short (implode (lit "bool_dec")))],
                                                        App Opapp
                                                          [App Opapp
                                                              [Ident («namespace».Short (implode (lit "prod_dec"))),
                                                                Ident («namespace».Short (implode (lit "bool_dec")))],
                                                            App Opapp
                                                              [App Opapp
                                                                  [Ident («namespace».Short (implode (lit "prod_dec"))),
                                                                    Ident
                                                                      («namespace».Short (implode (lit "bool_dec")))],
                                                                Ident
                                                                  («namespace».Short
                                                                    (implode
                                                                      (lit "data_to_word_gc_kind_dec")))]]]]]]]]]]]]],
            Ident («namespace».Short (implode (lit "v28")))]])

/- HOL4: decodeProg_env_77 = write «data_to_word_config_dec» data_to_word_config_dec_v decodeProg_env_76 -/
def decodeProg_env_77 : sem_env v :=
  write (implode (lit "data_to_word_config_dec")) data_to_word_config_dec_v decodeProg_env_76

/- HOL4: word_to_word_config_dec_v =
  Closure (merge_env decodeProg_env_77 (merge_env inferProg_env_104 init_env)) «v4»
    (App Opapp
       [App Opapp
          [App Opapp
             [Var (Short «pair_»);
              Fun «v3»
                (Mat (Var (Short «v3»))
                   [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                     Con (SOME (Long «from_labProg» (Short «Recordtypeconfig_7»))) [Var (Short «v2»); Var (Short «v1»)])])];
           Var (Short «id»)];
        App Opapp
          [App Opapp
             [App Opapp [Var (Short «prod_dec»); Var (Short «num_dec_1»)];
              App Opapp
                [Var (Short «list_dec_1»);
                 App Opapp [Var (Short «option_dec»); App Opapp [Var (Short «spt_dec»); Var (Short «num_dec_1»)]]]];
           Var (Short «v4»)]]) -/
def word_to_word_config_dec_v : v :=
  Closure (merge_env decodeProg_env_77 (merge_env inferProg_env_104 init_env)) (implode (lit "v4"))
    (App Opapp
      [App Opapp
          [App Opapp
              [Ident («namespace».Short (implode (lit "pair_"))),
                Fun (implode (lit "v3"))
                  (Mat (Ident («namespace».Short (implode (lit "v3"))))
                    [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                        Con
                          (some
                            («namespace».Long (implode (lit "from_labProg"))
                              («namespace».Short (implode (lit "Recordtypeconfig_7")))))
                          [Ident («namespace».Short (implode (lit "v2"))),
                            Ident («namespace».Short (implode (lit "v1")))])])],
            Ident («namespace».Short (implode (lit "id")))],
        App Opapp
          [App Opapp
              [App Opapp
                  [Ident («namespace».Short (implode (lit "prod_dec"))),
                    Ident («namespace».Short (implode (lit "num_dec_1")))],
                App Opapp
                  [Ident («namespace».Short (implode (lit "list_dec_1"))),
                    App Opapp
                      [Ident («namespace».Short (implode (lit "option_dec"))),
                        App Opapp
                          [Ident («namespace».Short (implode (lit "spt_dec"))),
                            Ident («namespace».Short (implode (lit "num_dec_1")))]]]],
            Ident («namespace».Short (implode (lit "v4")))]])

/- HOL4: decodeProg_env_78 = write «word_to_word_config_dec» word_to_word_config_dec_v decodeProg_env_77 -/
def decodeProg_env_78 : sem_env v :=
  write (implode (lit "word_to_word_config_dec")) word_to_word_config_dec_v decodeProg_env_77

/- HOL4: word_to_stack_config_dec_v =
  Closure (merge_env decodeProg_env_78 (merge_env inferProg_env_104 init_env)) «v4»
    (App Opapp
       [App Opapp
          [App Opapp
             [Var (Short «pair_»);
              Fun «v3»
                (Mat (Var (Short «v3»))
                   [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                     Con (SOME (Long «from_labProg» (Short «Recordtypeconfig_8»))) [Var (Short «v2»); Var (Short «v1»)])])];
           Var (Short «id»)];
        App Opapp
          [App Opapp
             [App Opapp [Var (Short «prod_dec»); Var (Short «num_dec_1»)];
              App Opapp [Var (Short «spt_dec»); Var (Short «num_dec_1»)]]; Var (Short «v4»)]]) -/
def word_to_stack_config_dec_v : v :=
  Closure (merge_env decodeProg_env_78 (merge_env inferProg_env_104 init_env)) (implode (lit "v4"))
    (App Opapp
      [App Opapp
          [App Opapp
              [Ident («namespace».Short (implode (lit "pair_"))),
                Fun (implode (lit "v3"))
                  (Mat (Ident («namespace».Short (implode (lit "v3"))))
                    [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                        Con
                          (some
                            («namespace».Long (implode (lit "from_labProg"))
                              («namespace».Short (implode (lit "Recordtypeconfig_8")))))
                          [Ident («namespace».Short (implode (lit "v2"))),
                            Ident («namespace».Short (implode (lit "v1")))])])],
            Ident («namespace».Short (implode (lit "id")))],
        App Opapp
          [App Opapp
              [App Opapp
                  [Ident («namespace».Short (implode (lit "prod_dec"))),
                    Ident («namespace».Short (implode (lit "num_dec_1")))],
                App Opapp
                  [Ident («namespace».Short (implode (lit "spt_dec"))),
                    Ident («namespace».Short (implode (lit "num_dec_1")))]],
            Ident («namespace».Short (implode (lit "v4")))]])

/- HOL4: decodeProg_env_79 = write «word_to_stack_config_dec» word_to_stack_config_dec_v decodeProg_env_78 -/
def decodeProg_env_79 : sem_env v :=
  write (implode (lit "word_to_stack_config_dec")) word_to_stack_config_dec_v decodeProg_env_78

/- HOL4: stack_to_lab_config_dec_v =
  Closure (merge_env decodeProg_env_79 (merge_env inferProg_env_104 init_env)) «v6»
    (App Opapp
       [App Opapp
          [App Opapp
             [Var (Short «pair_»);
              Fun «v5»
                (Mat (Var (Short «v5»))
                   [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                     Mat (Var (Short «v3»))
                       [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                         Con (SOME (Long «from_labProg» (Short «Recordtypeconfig_9»)))
                           [Var (Short «v4»); Var (Short «v2»); Var (Short «v1»)])])])]; Var (Short «id»)];
        App Opapp
          [App Opapp
             [App Opapp [Var (Short «prod_dec»); App Opapp [Var (Short «spt_dec»); Var (Short «num_dec_1»)]];
              App Opapp [App Opapp [Var (Short «prod_dec»); Var (Short «bool_dec»)]; Var (Short «bool_dec»)]];
           Var (Short «v6»)]]) -/
def stack_to_lab_config_dec_v : v :=
  Closure (merge_env decodeProg_env_79 (merge_env inferProg_env_104 init_env)) (implode (lit "v6"))
    (App Opapp
      [App Opapp
          [App Opapp
              [Ident («namespace».Short (implode (lit "pair_"))),
                Fun (implode (lit "v5"))
                  (Mat (Ident («namespace».Short (implode (lit "v5"))))
                    [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                        Mat (Ident («namespace».Short (implode (lit "v3"))))
                          [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                              Con
                                (some
                                  («namespace».Long (implode (lit "from_labProg"))
                                    («namespace».Short (implode (lit "Recordtypeconfig_9")))))
                                [Ident («namespace».Short (implode (lit "v4"))),
                                  Ident («namespace».Short (implode (lit "v2"))),
                                  Ident («namespace».Short (implode (lit "v1")))])])])],
            Ident («namespace».Short (implode (lit "id")))],
        App Opapp
          [App Opapp
              [App Opapp
                  [Ident («namespace».Short (implode (lit "prod_dec"))),
                    App Opapp
                      [Ident («namespace».Short (implode (lit "spt_dec"))),
                        Ident («namespace».Short (implode (lit "num_dec_1")))]],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "prod_dec"))),
                        Ident («namespace».Short (implode (lit "bool_dec")))],
                    Ident («namespace».Short (implode (lit "bool_dec")))]],
            Ident («namespace».Short (implode (lit "v6")))]])

/- HOL4: decodeProg_env_80 = write «stack_to_lab_config_dec» stack_to_lab_config_dec_v decodeProg_env_79 -/
def decodeProg_env_80 : sem_env v :=
  write (implode (lit "stack_to_lab_config_dec")) stack_to_lab_config_dec_v decodeProg_env_79

/- HOL4: preslang_tap_config_dec'_v =
  Closure (merge_env decodeProg_env_80 (merge_env inferProg_env_104 init_env)) «v3»
    (Mat (Var (Short «v3»))
       [(Pcon (SOME (Short «Tree»)) [Pvar «v2»; Pvar «v1»],
         Con (SOME (Long «from_labProg» (Short «Recordtypetap_config»)))
           [App Opapp
              [Var (Short «bool_dec'»); App Opapp [App Opapp [Var (Short «nth_2»); Lit (IntLit 0)]; Var (Short «v1»)]]])]) -/
def preslang_tap_config_dec'_v : v :=
  Closure (merge_env decodeProg_env_80 (merge_env inferProg_env_104 init_env)) (implode (lit "v3"))
    (Mat (Ident («namespace».Short (implode (lit "v3"))))
      [(Pcon (some («namespace».Short (implode (lit "Tree")))) [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          Con
            (some
              («namespace».Long (implode (lit "from_labProg"))
                («namespace».Short (implode (lit "Recordtypetap_config")))))
            [App Opapp
                [Ident («namespace».Short (implode (lit "bool_dec'"))),
                  App Opapp
                    [App Opapp [Ident («namespace».Short (implode (lit "nth_2"))), Lit (IntLit (int_of_num 0))],
                      Ident («namespace».Short (implode (lit "v1")))]]])])

/- HOL4: decodeProg_env_81 = write «preslang_tap_config_dec'» preslang_tap_config_dec'_v decodeProg_env_80 -/
def decodeProg_env_81 : sem_env v :=
  write (implode (lit "preslang_tap_config_dec'")) preslang_tap_config_dec'_v decodeProg_env_80

/- HOL4: preslang_tap_config_dec_v =
  Closure (merge_env decodeProg_env_81 (merge_env inferProg_env_104 init_env)) «v1_x_»
    (App Opapp
       [App Opapp
          [App Opapp
             [Var (Short «o»);
              App Opapp [App Opapp [Var (Short «pair_»); Var (Short «preslang_tap_config_dec'»)]; Var (Short «id»)]];
           Var (Short «num_tree_dec_1»)]; Var (Short «v1_x_»)]) -/
def preslang_tap_config_dec_v : v :=
  Closure (merge_env decodeProg_env_81 (merge_env inferProg_env_104 init_env)) (implode (lit "v1_x_"))
    (App Opapp
      [App Opapp
          [App Opapp
              [Ident («namespace».Short (implode (lit "o"))),
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "pair_"))),
                        Ident («namespace».Short (implode (lit "preslang_tap_config_dec'")))],
                    Ident («namespace».Short (implode (lit "id")))]],
            Ident («namespace».Short (implode (lit "num_tree_dec_1")))],
        Ident («namespace».Short (implode (lit "v1_x_")))])

/- HOL4: decodeProg_env_82 = write «preslang_tap_config_dec» preslang_tap_config_dec_v decodeProg_env_81 -/
def decodeProg_env_82 : sem_env v :=
  write (implode (lit "preslang_tap_config_dec")) preslang_tap_config_dec_v decodeProg_env_81

/- HOL4: backend_common_smallnum_op_dec'_v =
  Closure (merge_env decodeProg_env_82 (merge_env inferProg_env_104 init_env)) «v3»
    (Mat (Var (Short «v3»))
       [(Pcon (SOME (Short «Tree»)) [Pvar «v2»; Pvar «v1»],
         If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 0)])
           (Con (SOME (Long «explorerProg» (Short «Smalladd»))) [])
           (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 1)])
              (Con (SOME (Long «explorerProg» (Short «Smallsub»))) [])
              (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 2)])
                 (Con (SOME (Long «explorerProg» (Short «Smallmult»))) [])
                 (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 3)])
                    (Con (SOME (Long «explorerProg» (Short «Smalldiv»))) [])
                    (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 4)])
                       (Con (SOME (Long «explorerProg» (Short «Smallmod»))) [])
                       (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 5)])
                          (Con (SOME (Long «explorerProg» (Short «Smallless»))) [])
                          (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 6)])
                             (Con (SOME (Long «explorerProg» (Short «Smalllesseq»))) [])
                             (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 7)])
                                (Con (SOME (Long «explorerProg» (Short «Smallgreater»))) [])
                                (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 8)])
                                   (Con (SOME (Long «explorerProg» (Short «Smallgreatereq»))) [])
                                   (Con (SOME (Long «explorerProg» (Short «Smallequal»))) []))))))))))]) -/
def backend_common_smallnum_op_dec'_v : v :=
  Closure (merge_env decodeProg_env_82 (merge_env inferProg_env_104 init_env)) (implode (lit "v3"))
    (Mat (Ident («namespace».Short (implode (lit "v3"))))
      [(Pcon (some («namespace».Short (implode (lit "Tree")))) [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          If (App (Test ast.Equal IntT) [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 0))])
            (Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Smalladd")))))
              [])
            (If
              (App (Test ast.Equal IntT) [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 1))])
              (Con
                (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Smallsub")))))
                [])
              (If
                (App (Test ast.Equal IntT)
                  [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 2))])
                (Con
                  (some
                    («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Smallmult")))))
                  [])
                (If
                  (App (Test ast.Equal IntT)
                    [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 3))])
                  (Con
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Smalldiv")))))
                    [])
                  (If
                    (App (Test ast.Equal IntT)
                      [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 4))])
                    (Con
                      (some
                        («namespace».Long (implode (lit "explorerProg"))
                          («namespace».Short (implode (lit "Smallmod")))))
                      [])
                    (If
                      (App (Test ast.Equal IntT)
                        [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 5))])
                      (Con
                        (some
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "Smallless")))))
                        [])
                      (If
                        (App (Test ast.Equal IntT)
                          [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 6))])
                        (Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Smalllesseq")))))
                          [])
                        (If
                          (App (Test ast.Equal IntT)
                            [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 7))])
                          (Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Smallgreater")))))
                            [])
                          (If
                            (App (Test ast.Equal IntT)
                              [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 8))])
                            (Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Smallgreatereq")))))
                              [])
                            (Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Smallequal")))))
                              []))))))))))])

/- HOL4: decodeProg_env_83 = write «backend_common_smallnum_op_dec'» backend_common_smallnum_op_dec'_v decodeProg_env_82 -/
def decodeProg_env_83 : sem_env v :=
  write (implode (lit "backend_common_smallnum_op_dec'")) backend_common_smallnum_op_dec'_v decodeProg_env_82

/- HOL4: closlang_int_op_dec'_v =
  Closure (merge_env decodeProg_env_83 (merge_env inferProg_env_104 init_env)) «v3»
    (Mat (Var (Short «v3»))
       [(Pcon (SOME (Short «Tree»)) [Pvar «v2»; Pvar «v1»],
         If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 0)])
           (Con (SOME (Long «explorerProg» (Short «Const_2»)))
              [App Opapp
                 [Var (Short «int_dec'_1»);
                  App Opapp [App Opapp [Var (Short «nth_2»); Lit (IntLit 0)]; Var (Short «v1»)]]])
           (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 1)])
              (Con (SOME (Long «explorerProg» (Short «Add_2»))) [])
              (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 2)])
                 (Con (SOME (Long «explorerProg» (Short «Sub_2»))) [])
                 (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 3)])
                    (Con (SOME (Long «explorerProg» (Short «Mult»))) [])
                    (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 4)])
                       (Con (SOME (Long «explorerProg» (Short «Div_2»))) [])
                       (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 5)])
                          (Con (SOME (Long «explorerProg» (Short «Mod»))) [])
                          (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 6)])
                             (Con (SOME (Long «explorerProg» (Short «Less_2»))) [])
                             (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 7)])
                                (Con (SOME (Long «explorerProg» (Short «Lesseq»))) [])
                                (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 8)])
                                   (Con (SOME (Long «explorerProg» (Short «Greater_1»))) [])
                                   (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 9)])
                                      (Con (SOME (Long «explorerProg» (Short «Greatereq»))) [])
                                      (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 10)])
                                         (Con (SOME (Long «explorerProg» (Short «Issmallnum»)))
                                            [App Opapp
                                               [Var (Short «bool_dec'»);
                                                App Opapp
                                                  [App Opapp [Var (Short «nth_2»); Lit (IntLit 0)]; Var (Short «v1»)]]])
                                         (Con (SOME (Long «explorerProg» (Short «Smallnum»)))
                                            [App Opapp
                                               [Var (Short «backend_common_smallnum_op_dec'»);
                                                App Opapp
                                                  [App Opapp [Var (Short «nth_2»); Lit (IntLit 0)]; Var (Short «v1»)]]]))))))))))))]) -/
def closlang_int_op_dec'_v : v :=
  Closure (merge_env decodeProg_env_83 (merge_env inferProg_env_104 init_env)) (implode (lit "v3"))
    (Mat (Ident («namespace».Short (implode (lit "v3"))))
      [(Pcon (some («namespace».Short (implode (lit "Tree")))) [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          If (App (Test ast.Equal IntT) [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 0))])
            (Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Const_2")))))
              [App Opapp
                  [Ident («namespace».Short (implode (lit "int_dec'_1"))),
                    App Opapp
                      [App Opapp [Ident («namespace».Short (implode (lit "nth_2"))), Lit (IntLit (int_of_num 0))],
                        Ident («namespace».Short (implode (lit "v1")))]]])
            (If
              (App (Test ast.Equal IntT) [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 1))])
              (Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Add_2")))))
                [])
              (If
                (App (Test ast.Equal IntT)
                  [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 2))])
                (Con
                  (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Sub_2")))))
                  [])
                (If
                  (App (Test ast.Equal IntT)
                    [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 3))])
                  (Con
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Mult")))))
                    [])
                  (If
                    (App (Test ast.Equal IntT)
                      [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 4))])
                    (Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Div_2")))))
                      [])
                    (If
                      (App (Test ast.Equal IntT)
                        [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 5))])
                      (Con
                        (some
                          («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Mod")))))
                        [])
                      (If
                        (App (Test ast.Equal IntT)
                          [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 6))])
                        (Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Less_2")))))
                          [])
                        (If
                          (App (Test ast.Equal IntT)
                            [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 7))])
                          (Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Lesseq")))))
                            [])
                          (If
                            (App (Test ast.Equal IntT)
                              [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 8))])
                            (Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Greater_1")))))
                              [])
                            (If
                              (App (Test ast.Equal IntT)
                                [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 9))])
                              (Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Greatereq")))))
                                [])
                              (If
                                (App (Test ast.Equal IntT)
                                  [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 10))])
                                (Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Issmallnum")))))
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "bool_dec'"))),
                                        App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "nth_2"))),
                                                Lit (IntLit (int_of_num 0))],
                                            Ident («namespace».Short (implode (lit "v1")))]]])
                                (Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Smallnum")))))
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "backend_common_smallnum_op_dec'"))),
                                        App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "nth_2"))),
                                                Lit (IntLit (int_of_num 0))],
                                            Ident («namespace».Short (implode (lit "v1")))]]]))))))))))))])

/- HOL4: decodeProg_env_84 = write «closlang_int_op_dec'» closlang_int_op_dec'_v decodeProg_env_83 -/
def decodeProg_env_84 : sem_env v :=
  write (implode (lit "closlang_int_op_dec'")) closlang_int_op_dec'_v decodeProg_env_83

/- HOL4: backend_common_opw_dec'_v =
  Closure (merge_env decodeProg_env_84 (merge_env inferProg_env_104 init_env)) «v3»
    (Mat (Var (Short «v3»))
       [(Pcon (SOME (Short «Tree»)) [Pvar «v2»; Pvar «v1»],
         If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 0)])
           (Con (SOME (Long «explorerProg» (Short «Andw»))) [])
           (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 1)])
              (Con (SOME (Long «explorerProg» (Short «Orw»))) [])
              (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 2)])
                 (Con (SOME (Long «explorerProg» (Short «Xor_1»))) [])
                 (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 3)])
                    (Con (SOME (Long «explorerProg» (Short «Add_1»))) [])
                    (Con (SOME (Long «explorerProg» (Short «Sub_1»))) [])))))]) -/
def backend_common_opw_dec'_v : v :=
  Closure (merge_env decodeProg_env_84 (merge_env inferProg_env_104 init_env)) (implode (lit "v3"))
    (Mat (Ident («namespace».Short (implode (lit "v3"))))
      [(Pcon (some («namespace».Short (implode (lit "Tree")))) [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          If (App (Test ast.Equal IntT) [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 0))])
            (Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Andw"))))) [])
            (If
              (App (Test ast.Equal IntT) [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 1))])
              (Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Orw")))))
                [])
              (If
                (App (Test ast.Equal IntT)
                  [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 2))])
                (Con
                  (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Xor_1")))))
                  [])
                (If
                  (App (Test ast.Equal IntT)
                    [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 3))])
                  (Con
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Add_1")))))
                    [])
                  (Con
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Sub_1")))))
                    [])))))])

/- HOL4: decodeProg_env_85 = write «backend_common_opw_dec'» backend_common_opw_dec'_v decodeProg_env_84 -/
def decodeProg_env_85 : sem_env v :=
  write (implode (lit "backend_common_opw_dec'")) backend_common_opw_dec'_v decodeProg_env_84

/- HOL4: fpsem_fp_cmp_dec'_v =
  Closure (merge_env decodeProg_env_85 (merge_env inferProg_env_104 init_env)) «v3»
    (Mat (Var (Short «v3»))
       [(Pcon (SOME (Short «Tree»)) [Pvar «v2»; Pvar «v1»],
         If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 0)])
           (Con (SOME (Long «explorerProg» (Short «Fp_less»))) [])
           (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 1)])
              (Con (SOME (Long «explorerProg» (Short «Fp_lessequal»))) [])
              (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 2)])
                 (Con (SOME (Long «explorerProg» (Short «Fp_greater»))) [])
                 (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 3)])
                    (Con (SOME (Long «explorerProg» (Short «Fp_greaterequal»))) [])
                    (Con (SOME (Long «explorerProg» (Short «Fp_equal»))) [])))))]) -/
def fpsem_fp_cmp_dec'_v : v :=
  Closure (merge_env decodeProg_env_85 (merge_env inferProg_env_104 init_env)) (implode (lit "v3"))
    (Mat (Ident («namespace».Short (implode (lit "v3"))))
      [(Pcon (some («namespace».Short (implode (lit "Tree")))) [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          If (App (Test ast.Equal IntT) [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 0))])
            (Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Fp_less")))))
              [])
            (If
              (App (Test ast.Equal IntT) [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 1))])
              (Con
                (some
                  («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Fp_lessequal")))))
                [])
              (If
                (App (Test ast.Equal IntT)
                  [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 2))])
                (Con
                  (some
                    («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Fp_greater")))))
                  [])
                (If
                  (App (Test ast.Equal IntT)
                    [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 3))])
                  (Con
                    (some
                      («namespace».Long (implode (lit "explorerProg"))
                        («namespace».Short (implode (lit "Fp_greaterequal")))))
                    [])
                  (Con
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Fp_equal")))))
                    [])))))])

/- HOL4: decodeProg_env_86 = write «fpsem_fp_cmp_dec'» fpsem_fp_cmp_dec'_v decodeProg_env_85 -/
def decodeProg_env_86 : sem_env v :=
  write (implode (lit "fpsem_fp_cmp_dec'")) fpsem_fp_cmp_dec'_v decodeProg_env_85

/- HOL4: fpsem_fp_uop_dec'_v =
  Closure (merge_env decodeProg_env_86 (merge_env inferProg_env_104 init_env)) «v3»
    (Mat (Var (Short «v3»))
       [(Pcon (SOME (Short «Tree»)) [Pvar «v2»; Pvar «v1»],
         If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 0)])
           (Con (SOME (Long «explorerProg» (Short «Fp_abs»))) [])
           (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 1)])
              (Con (SOME (Long «explorerProg» (Short «Fp_neg»))) [])
              (Con (SOME (Long «explorerProg» (Short «Fp_sqrt»))) [])))]) -/
def fpsem_fp_uop_dec'_v : v :=
  Closure (merge_env decodeProg_env_86 (merge_env inferProg_env_104 init_env)) (implode (lit "v3"))
    (Mat (Ident («namespace».Short (implode (lit "v3"))))
      [(Pcon (some («namespace».Short (implode (lit "Tree")))) [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          If (App (Test ast.Equal IntT) [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 0))])
            (Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Fp_abs")))))
              [])
            (If
              (App (Test ast.Equal IntT) [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 1))])
              (Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Fp_neg")))))
                [])
              (Con
                (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Fp_sqrt")))))
                [])))])

/- HOL4: decodeProg_env_87 = write «fpsem_fp_uop_dec'» fpsem_fp_uop_dec'_v decodeProg_env_86 -/
def decodeProg_env_87 : sem_env v :=
  write (implode (lit "fpsem_fp_uop_dec'")) fpsem_fp_uop_dec'_v decodeProg_env_86

/- HOL4: fpsem_fp_bop_dec'_v =
  Closure (merge_env decodeProg_env_87 (merge_env inferProg_env_104 init_env)) «v3»
    (Mat (Var (Short «v3»))
       [(Pcon (SOME (Short «Tree»)) [Pvar «v2»; Pvar «v1»],
         If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 0)])
           (Con (SOME (Long «explorerProg» (Short «Fp_add»))) [])
           (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 1)])
              (Con (SOME (Long «explorerProg» (Short «Fp_sub»))) [])
              (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 2)])
                 (Con (SOME (Long «explorerProg» (Short «Fp_mul»))) [])
                 (Con (SOME (Long «explorerProg» (Short «Fp_div»))) []))))]) -/
def fpsem_fp_bop_dec'_v : v :=
  Closure (merge_env decodeProg_env_87 (merge_env inferProg_env_104 init_env)) (implode (lit "v3"))
    (Mat (Ident («namespace».Short (implode (lit "v3"))))
      [(Pcon (some («namespace».Short (implode (lit "Tree")))) [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          If (App (Test ast.Equal IntT) [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 0))])
            (Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Fp_add")))))
              [])
            (If
              (App (Test ast.Equal IntT) [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 1))])
              (Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Fp_sub")))))
                [])
              (If
                (App (Test ast.Equal IntT)
                  [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 2))])
                (Con
                  (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Fp_mul")))))
                  [])
                (Con
                  (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Fp_div")))))
                  []))))])

/- HOL4: decodeProg_env_88 = write «fpsem_fp_bop_dec'» fpsem_fp_bop_dec'_v decodeProg_env_87 -/
def decodeProg_env_88 : sem_env v :=
  write (implode (lit "fpsem_fp_bop_dec'")) fpsem_fp_bop_dec'_v decodeProg_env_87

/- HOL4: fpsem_fp_top_dec'_v =
  Closure (merge_env decodeProg_env_88 (merge_env inferProg_env_104 init_env)) «v1»
    (Con (SOME (Long «explorerProg» (Short «Fp_fma»))) []) -/
def fpsem_fp_top_dec'_v : v :=
  Closure (merge_env decodeProg_env_88 (merge_env inferProg_env_104 init_env)) (implode (lit "v1"))
    (Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Fp_fma"))))) [])

/- HOL4: decodeProg_env_89 = write «fpsem_fp_top_dec'» fpsem_fp_top_dec'_v decodeProg_env_88 -/
def decodeProg_env_89 : sem_env v :=
  write (implode (lit "fpsem_fp_top_dec'")) fpsem_fp_top_dec'_v decodeProg_env_88

/- HOL4: closlang_word_op_dec'_v =
  Closure (merge_env decodeProg_env_89 (merge_env inferProg_env_104 init_env)) «v3»
    (Mat (Var (Short «v3»))
       [(Pcon (SOME (Short «Tree»)) [Pvar «v2»; Pvar «v1»],
         If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 0)])
           (Con (SOME (Long «explorerProg» (Short «Wordopw»)))
              [App Opapp
                 [Var (Short «ast_word_size_dec'»);
                  App Opapp [App Opapp [Var (Short «nth_2»); Lit (IntLit 0)]; Var (Short «v1»)]];
               App Opapp
                 [Var (Short «backend_common_opw_dec'»);
                  App Opapp [App Opapp [Var (Short «nth_2»); Lit (IntLit 1)]; Var (Short «v1»)]]])
           (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 1)])
              (Con (SOME (Long «explorerProg» (Short «Wordshift»)))
                 [App Opapp
                    [Var (Short «ast_word_size_dec'»);
                     App Opapp [App Opapp [Var (Short «nth_2»); Lit (IntLit 0)]; Var (Short «v1»)]];
                  App Opapp
                    [Var (Short «ast_shift_dec'»);
                     App Opapp [App Opapp [Var (Short «nth_2»); Lit (IntLit 1)]; Var (Short «v1»)]];
                  App Opapp
                    [Var (Short «num_dec'»);
                     App Opapp [App Opapp [Var (Short «nth_2»); Lit (IntLit 2)]; Var (Short «v1»)]]])
              (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 2)])
                 (Con (SOME (Long «explorerProg» (Short «Wordshiftvar»)))
                    [App Opapp
                       [Var (Short «ast_word_size_dec'»);
                        App Opapp [App Opapp [Var (Short «nth_2»); Lit (IntLit 0)]; Var (Short «v1»)]];
                     App Opapp
                       [Var (Short «ast_shift_dec'»);
                        App Opapp [App Opapp [Var (Short «nth_2»); Lit (IntLit 1)]; Var (Short «v1»)]]])
                 (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 3)])
                    (Con (SOME (Long «explorerProg» (Short «Wordtest»)))
                       [App Opapp
                          [Var (Short «ast_word_size_dec'»);
                           App Opapp [App Opapp [Var (Short «nth_2»); Lit (IntLit 0)]; Var (Short «v1»)]];
                        App Opapp
                          [Var (Short «ast_test_dec'»);
                           App Opapp [App Opapp [Var (Short «nth_2»); Lit (IntLit 1)]; Var (Short «v1»)]]])
                    (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 4)])
                       (Con (SOME (Long «explorerProg» (Short «Wordfromint»))) [])
                       (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 5)])
                          (Con (SOME (Long «explorerProg» (Short «Wordtoint»))) [])
                          (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 6)])
                             (Con (SOME (Long «explorerProg» (Short «Wordfromword»)))
                                [App Opapp
                                   [Var (Short «bool_dec'»);
                                    App Opapp [App Opapp [Var (Short «nth_2»); Lit (IntLit 0)]; Var (Short «v1»)]]])
                             (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 7)])
                                (Con (SOME (Long «explorerProg» (Short «Fp_cmp»)))
                                   [App Opapp
                                      [Var (Short «fpsem_fp_cmp_dec'»);
                                       App Opapp [App Opapp [Var (Short «nth_2»); Lit (IntLit 0)]; Var (Short «v1»)]]])
                                (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 8)])
                                   (Con (SOME (Long «explorerProg» (Short «Fp_uop»)))
                                      [App Opapp
                                         [Var (Short «fpsem_fp_uop_dec'»);
                                          App Opapp [App Opapp [Var (Short «nth_2»); Lit (IntLit 0)]; Var (Short «v1»)]]])
                                   (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 9)])
                                      (Con (SOME (Long «explorerProg» (Short «Fp_bop»)))
                                         [App Opapp
                                            [Var (Short «fpsem_fp_bop_dec'»);
                                             App Opapp
                                               [App Opapp [Var (Short «nth_2»); Lit (IntLit 0)]; Var (Short «v1»)]]])
                                      (Con (SOME (Long «explorerProg» (Short «Fp_top»)))
                                         [App Opapp
                                            [Var (Short «fpsem_fp_top_dec'»);
                                             App Opapp
                                               [App Opapp [Var (Short «nth_2»); Lit (IntLit 0)]; Var (Short «v1»)]]])))))))))))]) -/
def closlang_word_op_dec'_v : v :=
  Closure (merge_env decodeProg_env_89 (merge_env inferProg_env_104 init_env)) (implode (lit "v3"))
    (Mat (Ident («namespace».Short (implode (lit "v3"))))
      [(Pcon (some («namespace».Short (implode (lit "Tree")))) [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          If (App (Test ast.Equal IntT) [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 0))])
            (Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Wordopw")))))
              [App Opapp
                  [Ident («namespace».Short (implode (lit "ast_word_size_dec'"))),
                    App Opapp
                      [App Opapp [Ident («namespace».Short (implode (lit "nth_2"))), Lit (IntLit (int_of_num 0))],
                        Ident («namespace».Short (implode (lit "v1")))]],
                App Opapp
                  [Ident («namespace».Short (implode (lit "backend_common_opw_dec'"))),
                    App Opapp
                      [App Opapp [Ident («namespace».Short (implode (lit "nth_2"))), Lit (IntLit (int_of_num 1))],
                        Ident («namespace».Short (implode (lit "v1")))]]])
            (If
              (App (Test ast.Equal IntT) [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 1))])
              (Con
                (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Wordshift")))))
                [App Opapp
                    [Ident («namespace».Short (implode (lit "ast_word_size_dec'"))),
                      App Opapp
                        [App Opapp [Ident («namespace».Short (implode (lit "nth_2"))), Lit (IntLit (int_of_num 0))],
                          Ident («namespace».Short (implode (lit "v1")))]],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "ast_shift_dec'"))),
                      App Opapp
                        [App Opapp [Ident («namespace».Short (implode (lit "nth_2"))), Lit (IntLit (int_of_num 1))],
                          Ident («namespace».Short (implode (lit "v1")))]],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "num_dec'"))),
                      App Opapp
                        [App Opapp [Ident («namespace».Short (implode (lit "nth_2"))), Lit (IntLit (int_of_num 2))],
                          Ident («namespace».Short (implode (lit "v1")))]]])
              (If
                (App (Test ast.Equal IntT)
                  [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 2))])
                (Con
                  (some
                    («namespace».Long (implode (lit "explorerProg"))
                      («namespace».Short (implode (lit "Wordshiftvar")))))
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "ast_word_size_dec'"))),
                        App Opapp
                          [App Opapp [Ident («namespace».Short (implode (lit "nth_2"))), Lit (IntLit (int_of_num 0))],
                            Ident («namespace».Short (implode (lit "v1")))]],
                    App Opapp
                      [Ident («namespace».Short (implode (lit "ast_shift_dec'"))),
                        App Opapp
                          [App Opapp [Ident («namespace».Short (implode (lit "nth_2"))), Lit (IntLit (int_of_num 1))],
                            Ident («namespace».Short (implode (lit "v1")))]]])
                (If
                  (App (Test ast.Equal IntT)
                    [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 3))])
                  (Con
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Wordtest")))))
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "ast_word_size_dec'"))),
                          App Opapp
                            [App Opapp [Ident («namespace».Short (implode (lit "nth_2"))), Lit (IntLit (int_of_num 0))],
                              Ident («namespace».Short (implode (lit "v1")))]],
                      App Opapp
                        [Ident («namespace».Short (implode (lit "ast_test_dec'"))),
                          App Opapp
                            [App Opapp [Ident («namespace».Short (implode (lit "nth_2"))), Lit (IntLit (int_of_num 1))],
                              Ident («namespace».Short (implode (lit "v1")))]]])
                  (If
                    (App (Test ast.Equal IntT)
                      [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 4))])
                    (Con
                      (some
                        («namespace».Long (implode (lit "explorerProg"))
                          («namespace».Short (implode (lit "Wordfromint")))))
                      [])
                    (If
                      (App (Test ast.Equal IntT)
                        [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 5))])
                      (Con
                        (some
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "Wordtoint")))))
                        [])
                      (If
                        (App (Test ast.Equal IntT)
                          [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 6))])
                        (Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Wordfromword")))))
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "bool_dec'"))),
                                App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "nth_2"))), Lit (IntLit (int_of_num 0))],
                                    Ident («namespace».Short (implode (lit "v1")))]]])
                        (If
                          (App (Test ast.Equal IntT)
                            [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 7))])
                          (Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Fp_cmp")))))
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "fpsem_fp_cmp_dec'"))),
                                  App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "nth_2"))),
                                          Lit (IntLit (int_of_num 0))],
                                      Ident («namespace».Short (implode (lit "v1")))]]])
                          (If
                            (App (Test ast.Equal IntT)
                              [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 8))])
                            (Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Fp_uop")))))
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "fpsem_fp_uop_dec'"))),
                                    App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "nth_2"))),
                                            Lit (IntLit (int_of_num 0))],
                                        Ident («namespace».Short (implode (lit "v1")))]]])
                            (If
                              (App (Test ast.Equal IntT)
                                [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 9))])
                              (Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Fp_bop")))))
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "fpsem_fp_bop_dec'"))),
                                      App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "nth_2"))),
                                              Lit (IntLit (int_of_num 0))],
                                          Ident («namespace».Short (implode (lit "v1")))]]])
                              (Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Fp_top")))))
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "fpsem_fp_top_dec'"))),
                                      App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "nth_2"))),
                                              Lit (IntLit (int_of_num 0))],
                                          Ident («namespace».Short (implode (lit "v1")))]]])))))))))))])

/- HOL4: decodeProg_env_90 = write «closlang_word_op_dec'» closlang_word_op_dec'_v decodeProg_env_89 -/
def decodeProg_env_90 : sem_env v :=
  write (implode (lit "closlang_word_op_dec'")) closlang_word_op_dec'_v decodeProg_env_89

/- HOL4: closlang_const_part_dec'_v =
  Closure (merge_env decodeProg_env_90 (merge_env inferProg_env_104 init_env)) «v3»
    (Mat (Var (Short «v3»))
       [(Pcon (SOME (Short «Tree»)) [Pvar «v2»; Pvar «v1»],
         If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 0)])
           (Con (SOME (Long «explorerProg» (Short «Con_1»)))
              [App Opapp
                 [Var (Short «num_dec'»); App Opapp [App Opapp [Var (Short «nth_2»); Lit (IntLit 0)]; Var (Short «v1»)]];
               App Opapp
                 [App Opapp [Var (Short «list_dec'_3»); Var (Short «num_dec'»)];
                  App Opapp [App Opapp [Var (Short «nth_2»); Lit (IntLit 1)]; Var (Short «v1»)]]])
           (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 1)])
              (Con (SOME (Long «explorerProg» (Short «Int_1»)))
                 [App Opapp
                    [Var (Short «int_dec'_1»);
                     App Opapp [App Opapp [Var (Short «nth_2»); Lit (IntLit 0)]; Var (Short «v1»)]]])
              (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 2)])
                 (Con (SOME (Long «explorerProg» (Short «Str»)))
                    [App Opapp
                       [Var (Short «mlstring_dec'»);
                        App Opapp [App Opapp [Var (Short «nth_2»); Lit (IntLit 0)]; Var (Short «v1»)]]])
                 (Con (SOME (Long «explorerProg» (Short «W64»)))
                    [App Opapp
                       [Var (Short «word64_dec'»);
                        App Opapp [App Opapp [Var (Short «nth_2»); Lit (IntLit 0)]; Var (Short «v1»)]]]))))]) -/
def closlang_const_part_dec'_v : v :=
  Closure (merge_env decodeProg_env_90 (merge_env inferProg_env_104 init_env)) (implode (lit "v3"))
    (Mat (Ident («namespace».Short (implode (lit "v3"))))
      [(Pcon (some («namespace».Short (implode (lit "Tree")))) [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          If (App (Test ast.Equal IntT) [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 0))])
            (Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Con_1")))))
              [App Opapp
                  [Ident («namespace».Short (implode (lit "num_dec'"))),
                    App Opapp
                      [App Opapp [Ident («namespace».Short (implode (lit "nth_2"))), Lit (IntLit (int_of_num 0))],
                        Ident («namespace».Short (implode (lit "v1")))]],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "list_dec'_3"))),
                        Ident («namespace».Short (implode (lit "num_dec'")))],
                    App Opapp
                      [App Opapp [Ident («namespace».Short (implode (lit "nth_2"))), Lit (IntLit (int_of_num 1))],
                        Ident («namespace».Short (implode (lit "v1")))]]])
            (If
              (App (Test ast.Equal IntT) [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 1))])
              (Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Int_1")))))
                [App Opapp
                    [Ident («namespace».Short (implode (lit "int_dec'_1"))),
                      App Opapp
                        [App Opapp [Ident («namespace».Short (implode (lit "nth_2"))), Lit (IntLit (int_of_num 0))],
                          Ident («namespace».Short (implode (lit "v1")))]]])
              (If
                (App (Test ast.Equal IntT)
                  [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 2))])
                (Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Str")))))
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "mlstring_dec'"))),
                        App Opapp
                          [App Opapp [Ident («namespace».Short (implode (lit "nth_2"))), Lit (IntLit (int_of_num 0))],
                            Ident («namespace».Short (implode (lit "v1")))]]])
                (Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "W64")))))
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "word64_dec'"))),
                        App Opapp
                          [App Opapp [Ident («namespace».Short (implode (lit "nth_2"))), Lit (IntLit (int_of_num 0))],
                            Ident («namespace».Short (implode (lit "v1")))]]]))))])

/- HOL4: decodeProg_env_91 = write «closlang_const_part_dec'» closlang_const_part_dec'_v decodeProg_env_90 -/
def decodeProg_env_91 : sem_env v :=
  write (implode (lit "closlang_const_part_dec'")) closlang_const_part_dec'_v decodeProg_env_90

/- HOL4: closlang_block_op_dec'_v =
  Closure (merge_env decodeProg_env_91 (merge_env inferProg_env_104 init_env)) «v3»
    (Mat (Var (Short «v3»))
       [(Pcon (SOME (Short «Tree»)) [Pvar «v2»; Pvar «v1»],
         If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 0)])
           (Con (SOME (Long «explorerProg» (Short «Cons_1»)))
              [App Opapp
                 [Var (Short «num_dec'»); App Opapp [App Opapp [Var (Short «nth_2»); Lit (IntLit 0)]; Var (Short «v1»)]]])
           (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 1)])
              (Con (SOME (Long «explorerProg» (Short «Elemat»)))
                 [App Opapp
                    [Var (Short «num_dec'»);
                     App Opapp [App Opapp [Var (Short «nth_2»); Lit (IntLit 0)]; Var (Short «v1»)]]])
              (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 2)])
                 (Con (SOME (Long «explorerProg» (Short «Tagleneq_1»)))
                    [App Opapp
                       [Var (Short «num_dec'»);
                        App Opapp [App Opapp [Var (Short «nth_2»); Lit (IntLit 0)]; Var (Short «v1»)]];
                     App Opapp
                       [Var (Short «num_dec'»);
                        App Opapp [App Opapp [Var (Short «nth_2»); Lit (IntLit 1)]; Var (Short «v1»)]]])
                 (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 3)])
                    (Con (SOME (Long «explorerProg» (Short «Leneq_1»)))
                       [App Opapp
                          [Var (Short «num_dec'»);
                           App Opapp [App Opapp [Var (Short «nth_2»); Lit (IntLit 0)]; Var (Short «v1»)]]])
                    (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 4)])
                       (Con (SOME (Long «explorerProg» (Short «Tageq»)))
                          [App Opapp
                             [Var (Short «num_dec'»);
                              App Opapp [App Opapp [Var (Short «nth_2»); Lit (IntLit 0)]; Var (Short «v1»)]]])
                       (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 5)])
                          (Con (SOME (Long «explorerProg» (Short «Lengthblock»))) [])
                          (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 6)])
                             (Con (SOME (Long «explorerProg» (Short «Booltest»)))
                                [App Opapp
                                   [Var (Short «ast_test_dec'»);
                                    App Opapp [App Opapp [Var (Short «nth_2»); Lit (IntLit 0)]; Var (Short «v1»)]]])
                             (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 7)])
                                (Con (SOME (Long «explorerProg» (Short «Boolnot»))) [])
                                (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 8)])
                                   (Con (SOME (Long «explorerProg» (Short «Boundscheckblock»))) [])
                                   (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 9)])
                                      (Con (SOME (Long «explorerProg» (Short «Consextend»)))
                                         [App Opapp
                                            [Var (Short «num_dec'»);
                                             App Opapp
                                               [App Opapp [Var (Short «nth_2»); Lit (IntLit 0)]; Var (Short «v1»)]]])
                                      (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 10)])
                                         (Con (SOME (Long «explorerProg» (Short «Fromlist»)))
                                            [App Opapp
                                               [Var (Short «num_dec'»);
                                                App Opapp
                                                  [App Opapp [Var (Short «nth_2»); Lit (IntLit 0)]; Var (Short «v1»)]]])
                                         (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 11)])
                                            (Con (SOME (Long «explorerProg» (Short «Listappend»))) [])
                                            (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 12)])
                                               (Con (SOME (Long «explorerProg» (Short «Constant»)))
                                                  [App Opapp
                                                     [Var (Short «closlang_const_dec'»);
                                                      App Opapp
                                                        [App Opapp [Var (Short «nth_2»); Lit (IntLit 0)];
                                                         Var (Short «v1»)]]])
                                               (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 13)])
                                                  (Con (SOME (Long «explorerProg» (Short «Equal_2»))) [])
                                                  (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 14)])
                                                     (Con (SOME (Long «explorerProg» (Short «Polycompare»))) [])
                                                     (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 15)])
                                                        (Con (SOME (Long «explorerProg» (Short «Ptrequal»))) [])
                                                        (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 16)])
                                                           (Con (SOME (Long «explorerProg» (Short «Equalconst»)))
                                                              [App Opapp
                                                                 [Var (Short «closlang_const_part_dec'»);
                                                                  App Opapp
                                                                    [App Opapp [Var (Short «nth_2»); Lit (IntLit 0)];
                                                                     Var (Short «v1»)]]])
                                                           (Con (SOME (Long «explorerProg» (Short «Build»)))
                                                              [App Opapp
                                                                 [App Opapp
                                                                    [Var (Short «list_dec'_3»);
                                                                     Var (Short «closlang_const_part_dec'»)];
                                                                  App Opapp
                                                                    [App Opapp [Var (Short «nth_2»); Lit (IntLit 0)];
                                                                     Var (Short «v1»)]]]))))))))))))))))))]) -/
def closlang_block_op_dec'_v : v :=
  Closure (merge_env decodeProg_env_91 (merge_env inferProg_env_104 init_env)) (implode (lit "v3"))
    (Mat (Ident («namespace».Short (implode (lit "v3"))))
      [(Pcon (some («namespace».Short (implode (lit "Tree")))) [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          If (App (Test ast.Equal IntT) [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 0))])
            (Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Cons_1")))))
              [App Opapp
                  [Ident («namespace».Short (implode (lit "num_dec'"))),
                    App Opapp
                      [App Opapp [Ident («namespace».Short (implode (lit "nth_2"))), Lit (IntLit (int_of_num 0))],
                        Ident («namespace».Short (implode (lit "v1")))]]])
            (If
              (App (Test ast.Equal IntT) [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 1))])
              (Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Elemat")))))
                [App Opapp
                    [Ident («namespace».Short (implode (lit "num_dec'"))),
                      App Opapp
                        [App Opapp [Ident («namespace».Short (implode (lit "nth_2"))), Lit (IntLit (int_of_num 0))],
                          Ident («namespace».Short (implode (lit "v1")))]]])
              (If
                (App (Test ast.Equal IntT)
                  [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 2))])
                (Con
                  (some
                    («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Tagleneq_1")))))
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "num_dec'"))),
                        App Opapp
                          [App Opapp [Ident («namespace».Short (implode (lit "nth_2"))), Lit (IntLit (int_of_num 0))],
                            Ident («namespace».Short (implode (lit "v1")))]],
                    App Opapp
                      [Ident («namespace».Short (implode (lit "num_dec'"))),
                        App Opapp
                          [App Opapp [Ident («namespace».Short (implode (lit "nth_2"))), Lit (IntLit (int_of_num 1))],
                            Ident («namespace».Short (implode (lit "v1")))]]])
                (If
                  (App (Test ast.Equal IntT)
                    [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 3))])
                  (Con
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Leneq_1")))))
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "num_dec'"))),
                          App Opapp
                            [App Opapp [Ident («namespace».Short (implode (lit "nth_2"))), Lit (IntLit (int_of_num 0))],
                              Ident («namespace».Short (implode (lit "v1")))]]])
                  (If
                    (App (Test ast.Equal IntT)
                      [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 4))])
                    (Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Tageq")))))
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "num_dec'"))),
                            App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "nth_2"))), Lit (IntLit (int_of_num 0))],
                                Ident («namespace».Short (implode (lit "v1")))]]])
                    (If
                      (App (Test ast.Equal IntT)
                        [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 5))])
                      (Con
                        (some
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "Lengthblock")))))
                        [])
                      (If
                        (App (Test ast.Equal IntT)
                          [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 6))])
                        (Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Booltest")))))
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "ast_test_dec'"))),
                                App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "nth_2"))), Lit (IntLit (int_of_num 0))],
                                    Ident («namespace».Short (implode (lit "v1")))]]])
                        (If
                          (App (Test ast.Equal IntT)
                            [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 7))])
                          (Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Boolnot")))))
                            [])
                          (If
                            (App (Test ast.Equal IntT)
                              [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 8))])
                            (Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Boundscheckblock")))))
                              [])
                            (If
                              (App (Test ast.Equal IntT)
                                [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 9))])
                              (Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Consextend")))))
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "num_dec'"))),
                                      App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "nth_2"))),
                                              Lit (IntLit (int_of_num 0))],
                                          Ident («namespace».Short (implode (lit "v1")))]]])
                              (If
                                (App (Test ast.Equal IntT)
                                  [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 10))])
                                (Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Fromlist")))))
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "num_dec'"))),
                                        App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "nth_2"))),
                                                Lit (IntLit (int_of_num 0))],
                                            Ident («namespace».Short (implode (lit "v1")))]]])
                                (If
                                  (App (Test ast.Equal IntT)
                                    [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 11))])
                                  (Con
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "Listappend")))))
                                    [])
                                  (If
                                    (App (Test ast.Equal IntT)
                                      [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 12))])
                                    (Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Constant")))))
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "closlang_const_dec'"))),
                                            App Opapp
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "nth_2"))),
                                                    Lit (IntLit (int_of_num 0))],
                                                Ident («namespace».Short (implode (lit "v1")))]]])
                                    (If
                                      (App (Test ast.Equal IntT)
                                        [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 13))])
                                      (Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "Equal_2")))))
                                        [])
                                      (If
                                        (App (Test ast.Equal IntT)
                                          [Ident («namespace».Short (implode (lit "v2"))),
                                            Lit (IntLit (int_of_num 14))])
                                        (Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Polycompare")))))
                                          [])
                                        (If
                                          (App (Test ast.Equal IntT)
                                            [Ident («namespace».Short (implode (lit "v2"))),
                                              Lit (IntLit (int_of_num 15))])
                                          (Con
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "Ptrequal")))))
                                            [])
                                          (If
                                            (App (Test ast.Equal IntT)
                                              [Ident («namespace».Short (implode (lit "v2"))),
                                                Lit (IntLit (int_of_num 16))])
                                            (Con
                                              (some
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "Equalconst")))))
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "closlang_const_part_dec'"))),
                                                    App Opapp
                                                      [App Opapp
                                                          [Ident («namespace».Short (implode (lit "nth_2"))),
                                                            Lit (IntLit (int_of_num 0))],
                                                        Ident («namespace».Short (implode (lit "v1")))]]])
                                            (Con
                                              (some
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "Build")))))
                                              [App Opapp
                                                  [App Opapp
                                                      [Ident («namespace».Short (implode (lit "list_dec'_3"))),
                                                        Ident
                                                          («namespace».Short
                                                            (implode (lit "closlang_const_part_dec'")))],
                                                    App Opapp
                                                      [App Opapp
                                                          [Ident («namespace».Short (implode (lit "nth_2"))),
                                                            Lit (IntLit (int_of_num 0))],
                                                        Ident
                                                          («namespace».Short
                                                            (implode (lit "v1")))]]]))))))))))))))))))])

/- HOL4: decodeProg_env_92 = write «closlang_block_op_dec'» closlang_block_op_dec'_v decodeProg_env_91 -/
def decodeProg_env_92 : sem_env v :=
  write (implode (lit "closlang_block_op_dec'")) closlang_block_op_dec'_v decodeProg_env_91

/- HOL4: closlang_glob_op_dec'_v =
  Closure (merge_env decodeProg_env_92 (merge_env inferProg_env_104 init_env)) «v3»
    (Mat (Var (Short «v3»))
       [(Pcon (SOME (Short «Tree»)) [Pvar «v2»; Pvar «v1»],
         If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 0)])
           (Con (SOME (Long «explorerProg» (Short «Global»)))
              [App Opapp
                 [Var (Short «num_dec'»); App Opapp [App Opapp [Var (Short «nth_2»); Lit (IntLit 0)]; Var (Short «v1»)]]])
           (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 1)])
              (Con (SOME (Long «explorerProg» (Short «Setglobal»)))
                 [App Opapp
                    [Var (Short «num_dec'»);
                     App Opapp [App Opapp [Var (Short «nth_2»); Lit (IntLit 0)]; Var (Short «v1»)]]])
              (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 2)])
                 (Con (SOME (Long «explorerProg» (Short «Allocglobal»))) [])
                 (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 3)])
                    (Con (SOME (Long «explorerProg» (Short «Globalsptr»))) [])
                    (Con (SOME (Long «explorerProg» (Short «Setglobalsptr»))) [])))))]) -/
def closlang_glob_op_dec'_v : v :=
  Closure (merge_env decodeProg_env_92 (merge_env inferProg_env_104 init_env)) (implode (lit "v3"))
    (Mat (Ident («namespace».Short (implode (lit "v3"))))
      [(Pcon (some («namespace».Short (implode (lit "Tree")))) [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          If (App (Test ast.Equal IntT) [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 0))])
            (Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Global")))))
              [App Opapp
                  [Ident («namespace».Short (implode (lit "num_dec'"))),
                    App Opapp
                      [App Opapp [Ident («namespace».Short (implode (lit "nth_2"))), Lit (IntLit (int_of_num 0))],
                        Ident («namespace».Short (implode (lit "v1")))]]])
            (If
              (App (Test ast.Equal IntT) [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 1))])
              (Con
                (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Setglobal")))))
                [App Opapp
                    [Ident («namespace».Short (implode (lit "num_dec'"))),
                      App Opapp
                        [App Opapp [Ident («namespace».Short (implode (lit "nth_2"))), Lit (IntLit (int_of_num 0))],
                          Ident («namespace».Short (implode (lit "v1")))]]])
              (If
                (App (Test ast.Equal IntT)
                  [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 2))])
                (Con
                  (some
                    («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Allocglobal")))))
                  [])
                (If
                  (App (Test ast.Equal IntT)
                    [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 3))])
                  (Con
                    (some
                      («namespace».Long (implode (lit "explorerProg"))
                        («namespace».Short (implode (lit "Globalsptr")))))
                    [])
                  (Con
                    (some
                      («namespace».Long (implode (lit "explorerProg"))
                        («namespace».Short (implode (lit "Setglobalsptr")))))
                    [])))))])

/- HOL4: decodeProg_env_93 = write «closlang_glob_op_dec'» closlang_glob_op_dec'_v decodeProg_env_92 -/
def decodeProg_env_93 : sem_env v :=
  write (implode (lit "closlang_glob_op_dec'")) closlang_glob_op_dec'_v decodeProg_env_92

/- HOL4: closlang_mem_op_dec'_v =
  Closure (merge_env decodeProg_env_93 (merge_env inferProg_env_104 init_env)) «v3»
    (Mat (Var (Short «v3»))
       [(Pcon (SOME (Short «Tree»)) [Pvar «v2»; Pvar «v1»],
         If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 0)])
           (Con (SOME (Long «explorerProg» (Short «Ref»))) [])
           (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 1)])
              (Con (SOME (Long «explorerProg» (Short «Update»))) [])
              (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 2)])
                 (Con (SOME (Long «explorerProg» (Short «El_1»))) [])
                 (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 3)])
                    (Con (SOME (Long «explorerProg» (Short «Length»))) [])
                    (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 4)])
                       (Con (SOME (Long «explorerProg» (Short «Lengthbyte»))) [])
                       (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 5)])
                          (Con (SOME (Long «explorerProg» (Short «Refbyte»)))
                             [App Opapp
                                [Var (Short «bool_dec'»);
                                 App Opapp [App Opapp [Var (Short «nth_2»); Lit (IntLit 0)]; Var (Short «v1»)]]])
                          (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 6)])
                             (Con (SOME (Long «explorerProg» (Short «Refarray»))) [])
                             (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 7)])
                                (Con (SOME (Long «explorerProg» (Short «Scanbyte»)))
                                   [App Opapp
                                      [Var (Short «bool_dec'»);
                                       App Opapp [App Opapp [Var (Short «nth_2»); Lit (IntLit 0)]; Var (Short «v1»)]]])
                                (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 8)])
                                   (Con (SOME (Long «explorerProg» (Short «Derefbyte»))) [])
                                   (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 9)])
                                      (Con (SOME (Long «explorerProg» (Short «Updatebyte»))) [])
                                      (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 10)])
                                         (Con (SOME (Long «explorerProg» (Short «Derefbit»))) [])
                                         (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 11)])
                                            (Con (SOME (Long «explorerProg» (Short «Updatebit»))) [])
                                            (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 12)])
                                               (Con (SOME (Long «explorerProg» (Short «Concatbytevec»))) [])
                                               (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 13)])
                                                  (Con (SOME (Long «explorerProg» (Short «Copyword»)))
                                                     [App Opapp
                                                        [Var (Short «bool_dec'»);
                                                         App Opapp
                                                           [App Opapp [Var (Short «nth_2»); Lit (IntLit 0)];
                                                            Var (Short «v1»)]]])
                                                  (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 14)])
                                                     (Con (SOME (Long «explorerProg» (Short «Copybyte»)))
                                                        [App Opapp
                                                           [Var (Short «bool_dec'»);
                                                            App Opapp
                                                              [App Opapp [Var (Short «nth_2»); Lit (IntLit 0)];
                                                               Var (Short «v1»)]]])
                                                     (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 15)])
                                                        (Con (SOME (Long «explorerProg» (Short «Fromlistbyte»))) [])
                                                        (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 16)])
                                                           (Con (SOME (Long «explorerProg» (Short «Tolistbyte»))) [])
                                                           (If
                                                              (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 17)])
                                                              (Con (SOME (Long «explorerProg» (Short «Lengthbytevec»)))
                                                                 [])
                                                              (If
                                                                 (App (Test Equal IntT)
                                                                    [Var (Short «v2»); Lit (IntLit 18)])
                                                                 (Con
                                                                    (SOME (Long «explorerProg» (Short «Derefbytevec»)))
                                                                    [])
                                                                 (If
                                                                    (App (Test Equal IntT)
                                                                       [Var (Short «v2»); Lit (IntLit 19)])
                                                                    (Con
                                                                       (SOME (Long «explorerProg» (Short «Stringcmp»)))
                                                                       [App Opapp
                                                                          [Var (Short «bool_dec'»);
                                                                           App Opapp
                                                                             [App Opapp
                                                                                [Var (Short «nth_2»); Lit (IntLit 0)];
                                                                              Var (Short «v1»)]];
                                                                        App Opapp
                                                                          [Var (Short «ast_opb_dec'»);
                                                                           App Opapp
                                                                             [App Opapp
                                                                                [Var (Short «nth_2»); Lit (IntLit 1)];
                                                                              Var (Short «v1»)]]])
                                                                    (If
                                                                       (App (Test Equal IntT)
                                                                          [Var (Short «v2»); Lit (IntLit 20)])
                                                                       (Con
                                                                          (SOME (Long «explorerProg» (Short «Xorbyte»)))
                                                                          [])
                                                                       (If
                                                                          (App (Test Equal IntT)
                                                                             [Var (Short «v2»); Lit (IntLit 21)])
                                                                          (Con
                                                                             (SOME
                                                                                (Long «explorerProg»
                                                                                   (Short «Boundscheckarray»))) [])
                                                                          (If
                                                                             (App (Test Equal IntT)
                                                                                [Var (Short «v2»); Lit (IntLit 22)])
                                                                             (Con
                                                                                (SOME
                                                                                   (Long «explorerProg»
                                                                                      (Short «Boundscheckbit»))) [])
                                                                             (If
                                                                                (App (Test Equal IntT)
                                                                                   [Var (Short «v2»); Lit (IntLit 23)])
                                                                                (Con
                                                                                   (SOME
                                                                                      (Long «explorerProg»
                                                                                         (Short «Boundscheckbyte»)))
                                                                                   [App Opapp
                                                                                      [Var (Short «bool_dec'»);
                                                                                       App Opapp
                                                                                         [App Opapp
                                                                                            [Var (Short «nth_2»);
                                                                                             Lit (IntLit 0)];
                                                                                          Var (Short «v1»)]]])
                                                                                (If
                                                                                   (App (Test Equal IntT)
                                                                                      [Var (Short «v2»);
                                                                                       Lit (IntLit 24)])
                                                                                   (Con
                                                                                      (SOME
                                                                                         (Long «explorerProg»
                                                                                            (Short «Mutcons»)))
                                                                                      [App Opapp
                                                                                         [Var (Short «num_dec'»);
                                                                                          App Opapp
                                                                                            [App Opapp
                                                                                               [Var (Short «nth_2»);
                                                                                                Lit (IntLit 0)];
                                                                                             Var (Short «v1»)]];
                                                                                       App Opapp
                                                                                         [Var (Short «num_dec'»);
                                                                                          App Opapp
                                                                                            [App Opapp
                                                                                               [Var (Short «nth_2»);
                                                                                                Lit (IntLit 1)];
                                                                                             Var (Short «v1»)]]])
                                                                                   (If
                                                                                      (App (Test Equal IntT)
                                                                                         [Var (Short «v2»);
                                                                                          Lit (IntLit 25)])
                                                                                      (Con
                                                                                         (SOME
                                                                                            (Long «explorerProg»
                                                                                               (Short «Updatecons»))) [])
                                                                                      (If
                                                                                         (App (Test Equal IntT)
                                                                                            [Var (Short «v2»);
                                                                                             Lit (IntLit 26)])
                                                                                         (Con
                                                                                            (SOME
                                                                                               (Long «explorerProg»
                                                                                                  (Short «Finalisecons»)))
                                                                                            [])
                                                                                         (Con
                                                                                            (SOME
                                                                                               (Long «explorerProg»
                                                                                                  (Short «Configgc»)))
                                                                                            []))))))))))))))))))))))))))))]) -/
def closlang_mem_op_dec'_v : v :=
  Closure (merge_env decodeProg_env_93 (merge_env inferProg_env_104 init_env)) (implode (lit "v3"))
    (Mat (Ident («namespace».Short (implode (lit "v3"))))
      [(Pcon (some («namespace».Short (implode (lit "Tree")))) [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          If (App (Test ast.Equal IntT) [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 0))])
            (Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Ref"))))) [])
            (If
              (App (Test ast.Equal IntT) [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 1))])
              (Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Update")))))
                [])
              (If
                (App (Test ast.Equal IntT)
                  [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 2))])
                (Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "El_1")))))
                  [])
                (If
                  (App (Test ast.Equal IntT)
                    [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 3))])
                  (Con
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Length")))))
                    [])
                  (If
                    (App (Test ast.Equal IntT)
                      [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 4))])
                    (Con
                      (some
                        («namespace».Long (implode (lit "explorerProg"))
                          («namespace».Short (implode (lit "Lengthbyte")))))
                      [])
                    (If
                      (App (Test ast.Equal IntT)
                        [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 5))])
                      (Con
                        (some
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "Refbyte")))))
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "bool_dec'"))),
                              App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "nth_2"))), Lit (IntLit (int_of_num 0))],
                                  Ident («namespace».Short (implode (lit "v1")))]]])
                      (If
                        (App (Test ast.Equal IntT)
                          [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 6))])
                        (Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Refarray")))))
                          [])
                        (If
                          (App (Test ast.Equal IntT)
                            [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 7))])
                          (Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Scanbyte")))))
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "bool_dec'"))),
                                  App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "nth_2"))),
                                          Lit (IntLit (int_of_num 0))],
                                      Ident («namespace».Short (implode (lit "v1")))]]])
                          (If
                            (App (Test ast.Equal IntT)
                              [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 8))])
                            (Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Derefbyte")))))
                              [])
                            (If
                              (App (Test ast.Equal IntT)
                                [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 9))])
                              (Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Updatebyte")))))
                                [])
                              (If
                                (App (Test ast.Equal IntT)
                                  [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 10))])
                                (Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Derefbit")))))
                                  [])
                                (If
                                  (App (Test ast.Equal IntT)
                                    [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 11))])
                                  (Con
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "Updatebit")))))
                                    [])
                                  (If
                                    (App (Test ast.Equal IntT)
                                      [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 12))])
                                    (Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Concatbytevec")))))
                                      [])
                                    (If
                                      (App (Test ast.Equal IntT)
                                        [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 13))])
                                      (Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "Copyword")))))
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "bool_dec'"))),
                                              App Opapp
                                                [App Opapp
                                                    [Ident («namespace».Short (implode (lit "nth_2"))),
                                                      Lit (IntLit (int_of_num 0))],
                                                  Ident («namespace».Short (implode (lit "v1")))]]])
                                      (If
                                        (App (Test ast.Equal IntT)
                                          [Ident («namespace».Short (implode (lit "v2"))),
                                            Lit (IntLit (int_of_num 14))])
                                        (Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Copybyte")))))
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "bool_dec'"))),
                                                App Opapp
                                                  [App Opapp
                                                      [Ident («namespace».Short (implode (lit "nth_2"))),
                                                        Lit (IntLit (int_of_num 0))],
                                                    Ident («namespace».Short (implode (lit "v1")))]]])
                                        (If
                                          (App (Test ast.Equal IntT)
                                            [Ident («namespace».Short (implode (lit "v2"))),
                                              Lit (IntLit (int_of_num 15))])
                                          (Con
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "Fromlistbyte")))))
                                            [])
                                          (If
                                            (App (Test ast.Equal IntT)
                                              [Ident («namespace».Short (implode (lit "v2"))),
                                                Lit (IntLit (int_of_num 16))])
                                            (Con
                                              (some
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "Tolistbyte")))))
                                              [])
                                            (If
                                              (App (Test ast.Equal IntT)
                                                [Ident («namespace».Short (implode (lit "v2"))),
                                                  Lit (IntLit (int_of_num 17))])
                                              (Con
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "Lengthbytevec")))))
                                                [])
                                              (If
                                                (App (Test ast.Equal IntT)
                                                  [Ident («namespace».Short (implode (lit "v2"))),
                                                    Lit (IntLit (int_of_num 18))])
                                                (Con
                                                  (some
                                                    («namespace».Long (implode (lit "explorerProg"))
                                                      («namespace».Short (implode (lit "Derefbytevec")))))
                                                  [])
                                                (If
                                                  (App (Test ast.Equal IntT)
                                                    [Ident («namespace».Short (implode (lit "v2"))),
                                                      Lit (IntLit (int_of_num 19))])
                                                  (Con
                                                    (some
                                                      («namespace».Long (implode (lit "explorerProg"))
                                                        («namespace».Short (implode (lit "Stringcmp")))))
                                                    [App Opapp
                                                        [Ident («namespace».Short (implode (lit "bool_dec'"))),
                                                          App Opapp
                                                            [App Opapp
                                                                [Ident («namespace».Short (implode (lit "nth_2"))),
                                                                  Lit (IntLit (int_of_num 0))],
                                                              Ident («namespace».Short (implode (lit "v1")))]],
                                                      App Opapp
                                                        [Ident («namespace».Short (implode (lit "ast_opb_dec'"))),
                                                          App Opapp
                                                            [App Opapp
                                                                [Ident («namespace».Short (implode (lit "nth_2"))),
                                                                  Lit (IntLit (int_of_num 1))],
                                                              Ident («namespace».Short (implode (lit "v1")))]]])
                                                  (If
                                                    (App (Test ast.Equal IntT)
                                                      [Ident («namespace».Short (implode (lit "v2"))),
                                                        Lit (IntLit (int_of_num 20))])
                                                    (Con
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "Xorbyte")))))
                                                      [])
                                                    (If
                                                      (App (Test ast.Equal IntT)
                                                        [Ident («namespace».Short (implode (lit "v2"))),
                                                          Lit (IntLit (int_of_num 21))])
                                                      (Con
                                                        (some
                                                          («namespace».Long (implode (lit "explorerProg"))
                                                            («namespace».Short (implode (lit "Boundscheckarray")))))
                                                        [])
                                                      (If
                                                        (App (Test ast.Equal IntT)
                                                          [Ident («namespace».Short (implode (lit "v2"))),
                                                            Lit (IntLit (int_of_num 22))])
                                                        (Con
                                                          (some
                                                            («namespace».Long (implode (lit "explorerProg"))
                                                              («namespace».Short (implode (lit "Boundscheckbit")))))
                                                          [])
                                                        (If
                                                          (App (Test ast.Equal IntT)
                                                            [Ident («namespace».Short (implode (lit "v2"))),
                                                              Lit (IntLit (int_of_num 23))])
                                                          (Con
                                                            (some
                                                              («namespace».Long (implode (lit "explorerProg"))
                                                                («namespace».Short (implode (lit "Boundscheckbyte")))))
                                                            [App Opapp
                                                                [Ident («namespace».Short (implode (lit "bool_dec'"))),
                                                                  App Opapp
                                                                    [App Opapp
                                                                        [Ident
                                                                            («namespace».Short (implode (lit "nth_2"))),
                                                                          Lit (IntLit (int_of_num 0))],
                                                                      Ident («namespace».Short (implode (lit "v1")))]]])
                                                          (If
                                                            (App (Test ast.Equal IntT)
                                                              [Ident («namespace».Short (implode (lit "v2"))),
                                                                Lit (IntLit (int_of_num 24))])
                                                            (Con
                                                              (some
                                                                («namespace».Long (implode (lit "explorerProg"))
                                                                  («namespace».Short (implode (lit "Mutcons")))))
                                                              [App Opapp
                                                                  [Ident («namespace».Short (implode (lit "num_dec'"))),
                                                                    App Opapp
                                                                      [App Opapp
                                                                          [Ident
                                                                              («namespace».Short
                                                                                (implode (lit "nth_2"))),
                                                                            Lit (IntLit (int_of_num 0))],
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v1")))]],
                                                                App Opapp
                                                                  [Ident («namespace».Short (implode (lit "num_dec'"))),
                                                                    App Opapp
                                                                      [App Opapp
                                                                          [Ident
                                                                              («namespace».Short
                                                                                (implode (lit "nth_2"))),
                                                                            Lit (IntLit (int_of_num 1))],
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v1")))]]])
                                                            (If
                                                              (App (Test ast.Equal IntT)
                                                                [Ident («namespace».Short (implode (lit "v2"))),
                                                                  Lit (IntLit (int_of_num 25))])
                                                              (Con
                                                                (some
                                                                  («namespace».Long (implode (lit "explorerProg"))
                                                                    («namespace».Short (implode (lit "Updatecons")))))
                                                                [])
                                                              (If
                                                                (App (Test ast.Equal IntT)
                                                                  [Ident («namespace».Short (implode (lit "v2"))),
                                                                    Lit (IntLit (int_of_num 26))])
                                                                (Con
                                                                  (some
                                                                    («namespace».Long (implode (lit "explorerProg"))
                                                                      («namespace».Short
                                                                        (implode (lit "Finalisecons")))))
                                                                  [])
                                                                (Con
                                                                  (some
                                                                    («namespace».Long (implode (lit "explorerProg"))
                                                                      («namespace».Short (implode (lit "Configgc")))))
                                                                  []))))))))))))))))))))))))))))])

/- HOL4: decodeProg_env_94 = write «closlang_mem_op_dec'» closlang_mem_op_dec'_v decodeProg_env_93 -/
def decodeProg_env_94 : sem_env v :=
  write (implode (lit "closlang_mem_op_dec'")) closlang_mem_op_dec'_v decodeProg_env_93

/- HOL4: closlang_op_dec'_v =
  Closure (merge_env decodeProg_env_94 (merge_env inferProg_env_104 init_env)) «v3»
    (Mat (Var (Short «v3»))
       [(Pcon (SOME (Short «Tree»)) [Pvar «v2»; Pvar «v1»],
         If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 0)])
           (Con (SOME (Long «explorerProg» (Short «Label»)))
              [App Opapp
                 [Var (Short «num_dec'»); App Opapp [App Opapp [Var (Short «nth_2»); Lit (IntLit 0)]; Var (Short «v1»)]]])
           (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 1)])
              (Con (SOME (Long «explorerProg» (Short «Ffi»)))
                 [App Opapp
                    [Var (Short «mlstring_dec'»);
                     App Opapp [App Opapp [Var (Short «nth_2»); Lit (IntLit 0)]; Var (Short «v1»)]]])
              (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 2)])
                 (Con (SOME (Long «explorerProg» (Short «Intop»)))
                    [App Opapp
                       [Var (Short «closlang_int_op_dec'»);
                        App Opapp [App Opapp [Var (Short «nth_2»); Lit (IntLit 0)]; Var (Short «v1»)]]])
                 (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 3)])
                    (Con (SOME (Long «explorerProg» (Short «Wordop»)))
                       [App Opapp
                          [Var (Short «closlang_word_op_dec'»);
                           App Opapp [App Opapp [Var (Short «nth_2»); Lit (IntLit 0)]; Var (Short «v1»)]]])
                    (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 4)])
                       (Con (SOME (Long «explorerProg» (Short «Blockop»)))
                          [App Opapp
                             [Var (Short «closlang_block_op_dec'»);
                              App Opapp [App Opapp [Var (Short «nth_2»); Lit (IntLit 0)]; Var (Short «v1»)]]])
                       (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 5)])
                          (Con (SOME (Long «explorerProg» (Short «Globop»)))
                             [App Opapp
                                [Var (Short «closlang_glob_op_dec'»);
                                 App Opapp [App Opapp [Var (Short «nth_2»); Lit (IntLit 0)]; Var (Short «v1»)]]])
                          (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 6)])
                             (Con (SOME (Long «explorerProg» (Short «Memop»)))
                                [App Opapp
                                   [Var (Short «closlang_mem_op_dec'»);
                                    App Opapp [App Opapp [Var (Short «nth_2»); Lit (IntLit 0)]; Var (Short «v1»)]]])
                             (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 7)])
                                (Con (SOME (Long «explorerProg» (Short «Install»))) [])
                                (Con (SOME (Long «explorerProg» (Short «Thunkop»)))
                                   [App Opapp
                                      [Var (Short «ast_thunk_op_dec'»);
                                       App Opapp [App Opapp [Var (Short «nth_2»); Lit (IntLit 0)]; Var (Short «v1»)]]])))))))))]) -/
def closlang_op_dec'_v : v :=
  Closure (merge_env decodeProg_env_94 (merge_env inferProg_env_104 init_env)) (implode (lit "v3"))
    (Mat (Ident («namespace».Short (implode (lit "v3"))))
      [(Pcon (some («namespace».Short (implode (lit "Tree")))) [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          If (App (Test ast.Equal IntT) [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 0))])
            (Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Label")))))
              [App Opapp
                  [Ident («namespace».Short (implode (lit "num_dec'"))),
                    App Opapp
                      [App Opapp [Ident («namespace».Short (implode (lit "nth_2"))), Lit (IntLit (int_of_num 0))],
                        Ident («namespace».Short (implode (lit "v1")))]]])
            (If
              (App (Test ast.Equal IntT) [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 1))])
              (Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Ffi")))))
                [App Opapp
                    [Ident («namespace».Short (implode (lit "mlstring_dec'"))),
                      App Opapp
                        [App Opapp [Ident («namespace».Short (implode (lit "nth_2"))), Lit (IntLit (int_of_num 0))],
                          Ident («namespace».Short (implode (lit "v1")))]]])
              (If
                (App (Test ast.Equal IntT)
                  [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 2))])
                (Con
                  (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Intop")))))
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "closlang_int_op_dec'"))),
                        App Opapp
                          [App Opapp [Ident («namespace».Short (implode (lit "nth_2"))), Lit (IntLit (int_of_num 0))],
                            Ident («namespace».Short (implode (lit "v1")))]]])
                (If
                  (App (Test ast.Equal IntT)
                    [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 3))])
                  (Con
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Wordop")))))
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "closlang_word_op_dec'"))),
                          App Opapp
                            [App Opapp [Ident («namespace».Short (implode (lit "nth_2"))), Lit (IntLit (int_of_num 0))],
                              Ident («namespace».Short (implode (lit "v1")))]]])
                  (If
                    (App (Test ast.Equal IntT)
                      [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 4))])
                    (Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Blockop")))))
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "closlang_block_op_dec'"))),
                            App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "nth_2"))), Lit (IntLit (int_of_num 0))],
                                Ident («namespace».Short (implode (lit "v1")))]]])
                    (If
                      (App (Test ast.Equal IntT)
                        [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 5))])
                      (Con
                        (some
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "Globop")))))
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "closlang_glob_op_dec'"))),
                              App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "nth_2"))), Lit (IntLit (int_of_num 0))],
                                  Ident («namespace».Short (implode (lit "v1")))]]])
                      (If
                        (App (Test ast.Equal IntT)
                          [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 6))])
                        (Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Memop")))))
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "closlang_mem_op_dec'"))),
                                App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "nth_2"))), Lit (IntLit (int_of_num 0))],
                                    Ident («namespace».Short (implode (lit "v1")))]]])
                        (If
                          (App (Test ast.Equal IntT)
                            [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 7))])
                          (Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Install")))))
                            [])
                          (Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Thunkop")))))
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "ast_thunk_op_dec'"))),
                                  App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "nth_2"))),
                                          Lit (IntLit (int_of_num 0))],
                                      Ident («namespace».Short (implode (lit "v1")))]]])))))))))])

/- HOL4: decodeProg_env_95 = write «closlang_op_dec'» closlang_op_dec'_v decodeProg_env_94 -/
def decodeProg_env_95 : sem_env v :=
  write (implode (lit "closlang_op_dec'")) closlang_op_dec'_v decodeProg_env_94

/- HOL4: bvl_exp_dec'_v =
  Recclosure (merge_env decodeProg_env_95 (merge_env inferProg_env_104 init_env))
    [(«bvl_exp_dec'»,«v6»,
      Mat (Var (Short «v6»))
        [(Pcon (SOME (Short «Tree»)) [Pvar «v5»; Pvar «v4»],
          If (App (Test Equal IntT) [Var (Short «v5»); Lit (IntLit 0)])
            (Con (SOME (Long «explorerProg» (Short «Var_1»)))
               [App Opapp
                  [Var (Short «num_dec'»);
                   App Opapp [App Opapp [Var (Short «nth_2»); Lit (IntLit 0)]; Var (Short «v4»)]]])
            (If (App (Test Equal IntT) [Var (Short «v5»); Lit (IntLit 1)])
               (Con (SOME (Long «explorerProg» (Short «If_2»)))
                  [App Opapp
                     [Var (Short «bvl_exp_dec'»);
                      App Opapp [App Opapp [Var (Short «nth_2»); Lit (IntLit 0)]; Var (Short «v4»)]];
                   App Opapp
                     [Var (Short «bvl_exp_dec'»);
                      App Opapp [App Opapp [Var (Short «nth_2»); Lit (IntLit 1)]; Var (Short «v4»)]];
                   App Opapp
                     [Var (Short «bvl_exp_dec'»);
                      App Opapp [App Opapp [Var (Short «nth_2»); Lit (IntLit 2)]; Var (Short «v4»)]]])
               (If (App (Test Equal IntT) [Var (Short «v5»); Lit (IntLit 2)])
                  (Con (SOME (Long «explorerProg» (Short «Let_1»)))
                     [App Opapp
                        [App Opapp
                           [Var (Long «List» (Short «map»));
                            Fun «v1» (App Opapp [Var (Short «bvl_exp_dec'»); Var (Short «v1»)])];
                         App Opapp
                           [App Opapp [Var (Short «list_dec'_3»); Var (Short «id»)];
                            App Opapp [App Opapp [Var (Short «nth_2»); Lit (IntLit 0)]; Var (Short «v4»)]]];
                      App Opapp
                        [Var (Short «bvl_exp_dec'»);
                         App Opapp [App Opapp [Var (Short «nth_2»); Lit (IntLit 1)]; Var (Short «v4»)]]])
                  (If (App (Test Equal IntT) [Var (Short «v5»); Lit (IntLit 3)])
                     (Con (SOME (Long «explorerProg» (Short «Raise_2»)))
                        [App Opapp
                           [Var (Short «bvl_exp_dec'»);
                            App Opapp [App Opapp [Var (Short «nth_2»); Lit (IntLit 0)]; Var (Short «v4»)]]])
                     (If (App (Test Equal IntT) [Var (Short «v5»); Lit (IntLit 4)])
                        (Con (SOME (Long «explorerProg» (Short «Handle_1»)))
                           [App Opapp
                              [Var (Short «bvl_exp_dec'»);
                               App Opapp [App Opapp [Var (Short «nth_2»); Lit (IntLit 0)]; Var (Short «v4»)]];
                            App Opapp
                              [Var (Short «bvl_exp_dec'»);
                               App Opapp [App Opapp [Var (Short «nth_2»); Lit (IntLit 1)]; Var (Short «v4»)]]])
                        (If (App (Test Equal IntT) [Var (Short «v5»); Lit (IntLit 5)])
                           (Con (SOME (Long «explorerProg» (Short «Tick_2»)))
                              [App Opapp
                                 [Var (Short «bvl_exp_dec'»);
                                  App Opapp [App Opapp [Var (Short «nth_2»); Lit (IntLit 0)]; Var (Short «v4»)]]])
                           (If (App (Test Equal IntT) [Var (Short «v5»); Lit (IntLit 6)])
                              (Con (SOME (Long «explorerProg» (Short «Call_2»)))
                                 [App Opapp
                                    [Var (Short «num_dec'»);
                                     App Opapp [App Opapp [Var (Short «nth_2»); Lit (IntLit 0)]; Var (Short «v4»)]];
                                  App Opapp
                                    [App Opapp [Var (Short «option_dec'»); Var (Short «num_dec'»)];
                                     App Opapp [App Opapp [Var (Short «nth_2»); Lit (IntLit 1)]; Var (Short «v4»)]];
                                  App Opapp
                                    [App Opapp
                                       [Var (Long «List» (Short «map»));
                                        Fun «v2» (App Opapp [Var (Short «bvl_exp_dec'»); Var (Short «v2»)])];
                                     App Opapp
                                       [App Opapp [Var (Short «list_dec'_3»); Var (Short «id»)];
                                        App Opapp [App Opapp [Var (Short «nth_2»); Lit (IntLit 2)]; Var (Short «v4»)]]]])
                              (If (App (Test Equal IntT) [Var (Short «v5»); Lit (IntLit 7)])
                                 (Con (SOME (Long «explorerProg» (Short «Force_1»)))
                                    [App Opapp
                                       [Var (Short «num_dec'»);
                                        App Opapp [App Opapp [Var (Short «nth_2»); Lit (IntLit 0)]; Var (Short «v4»)]];
                                     App Opapp
                                       [Var (Short «num_dec'»);
                                        App Opapp [App Opapp [Var (Short «nth_2»); Lit (IntLit 1)]; Var (Short «v4»)]]])
                                 (Con (SOME (Long «explorerProg» (Short «Op»)))
                                    [App Opapp
                                       [Var (Short «closlang_op_dec'»);
                                        App Opapp [App Opapp [Var (Short «nth_2»); Lit (IntLit 0)]; Var (Short «v4»)]];
                                     App Opapp
                                       [App Opapp
                                          [Var (Long «List» (Short «map»));
                                           Fun «v3» (App Opapp [Var (Short «bvl_exp_dec'»); Var (Short «v3»)])];
                                        App Opapp
                                          [App Opapp [Var (Short «list_dec'_3»); Var (Short «id»)];
                                           App Opapp [App Opapp [Var (Short «nth_2»); Lit (IntLit 1)]; Var (Short «v4»)]]]])))))))))])]
    «bvl_exp_dec'» -/
def bvl_exp_dec'_v : v :=
  Recclosure (merge_env decodeProg_env_95 (merge_env inferProg_env_104 init_env))
    [(implode (lit "bvl_exp_dec'"), implode (lit "v6"),
        Mat (Ident («namespace».Short (implode (lit "v6"))))
          [(Pcon (some («namespace».Short (implode (lit "Tree"))))
                [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
              If
                (App (Test ast.Equal IntT)
                  [Ident («namespace».Short (implode (lit "v5"))), Lit (IntLit (int_of_num 0))])
                (Con
                  (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Var_1")))))
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "num_dec'"))),
                        App Opapp
                          [App Opapp [Ident («namespace».Short (implode (lit "nth_2"))), Lit (IntLit (int_of_num 0))],
                            Ident («namespace».Short (implode (lit "v4")))]]])
                (If
                  (App (Test ast.Equal IntT)
                    [Ident («namespace».Short (implode (lit "v5"))), Lit (IntLit (int_of_num 1))])
                  (Con
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "If_2")))))
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "bvl_exp_dec'"))),
                          App Opapp
                            [App Opapp [Ident («namespace».Short (implode (lit "nth_2"))), Lit (IntLit (int_of_num 0))],
                              Ident («namespace».Short (implode (lit "v4")))]],
                      App Opapp
                        [Ident («namespace».Short (implode (lit "bvl_exp_dec'"))),
                          App Opapp
                            [App Opapp [Ident («namespace».Short (implode (lit "nth_2"))), Lit (IntLit (int_of_num 1))],
                              Ident («namespace».Short (implode (lit "v4")))]],
                      App Opapp
                        [Ident («namespace».Short (implode (lit "bvl_exp_dec'"))),
                          App Opapp
                            [App Opapp [Ident («namespace».Short (implode (lit "nth_2"))), Lit (IntLit (int_of_num 2))],
                              Ident («namespace».Short (implode (lit "v4")))]]])
                  (If
                    (App (Test ast.Equal IntT)
                      [Ident («namespace».Short (implode (lit "v5"))), Lit (IntLit (int_of_num 2))])
                    (Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_1")))))
                      [App Opapp
                          [App Opapp
                              [Ident
                                  («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                                Fun (implode (lit "v1"))
                                  (App Opapp
                                    [Ident («namespace».Short (implode (lit "bvl_exp_dec'"))),
                                      Ident («namespace».Short (implode (lit "v1")))])],
                            App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "list_dec'_3"))),
                                    Ident («namespace».Short (implode (lit "id")))],
                                App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "nth_2"))), Lit (IntLit (int_of_num 0))],
                                    Ident («namespace».Short (implode (lit "v4")))]]],
                        App Opapp
                          [Ident («namespace».Short (implode (lit "bvl_exp_dec'"))),
                            App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "nth_2"))), Lit (IntLit (int_of_num 1))],
                                Ident («namespace».Short (implode (lit "v4")))]]])
                    (If
                      (App (Test ast.Equal IntT)
                        [Ident («namespace».Short (implode (lit "v5"))), Lit (IntLit (int_of_num 3))])
                      (Con
                        (some
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "Raise_2")))))
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "bvl_exp_dec'"))),
                              App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "nth_2"))), Lit (IntLit (int_of_num 0))],
                                  Ident («namespace».Short (implode (lit "v4")))]]])
                      (If
                        (App (Test ast.Equal IntT)
                          [Ident («namespace».Short (implode (lit "v5"))), Lit (IntLit (int_of_num 4))])
                        (Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Handle_1")))))
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "bvl_exp_dec'"))),
                                App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "nth_2"))), Lit (IntLit (int_of_num 0))],
                                    Ident («namespace».Short (implode (lit "v4")))]],
                            App Opapp
                              [Ident («namespace».Short (implode (lit "bvl_exp_dec'"))),
                                App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "nth_2"))), Lit (IntLit (int_of_num 1))],
                                    Ident («namespace».Short (implode (lit "v4")))]]])
                        (If
                          (App (Test ast.Equal IntT)
                            [Ident («namespace».Short (implode (lit "v5"))), Lit (IntLit (int_of_num 5))])
                          (Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Tick_2")))))
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "bvl_exp_dec'"))),
                                  App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "nth_2"))),
                                          Lit (IntLit (int_of_num 0))],
                                      Ident («namespace».Short (implode (lit "v4")))]]])
                          (If
                            (App (Test ast.Equal IntT)
                              [Ident («namespace».Short (implode (lit "v5"))), Lit (IntLit (int_of_num 6))])
                            (Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Call_2")))))
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "num_dec'"))),
                                    App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "nth_2"))),
                                            Lit (IntLit (int_of_num 0))],
                                        Ident («namespace».Short (implode (lit "v4")))]],
                                App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "option_dec'"))),
                                        Ident («namespace».Short (implode (lit "num_dec'")))],
                                    App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "nth_2"))),
                                            Lit (IntLit (int_of_num 1))],
                                        Ident («namespace».Short (implode (lit "v4")))]],
                                App Opapp
                                  [App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "List"))
                                            («namespace».Short (implode (lit "map")))),
                                        Fun (implode (lit "v2"))
                                          (App Opapp
                                            [Ident («namespace».Short (implode (lit "bvl_exp_dec'"))),
                                              Ident («namespace».Short (implode (lit "v2")))])],
                                    App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "list_dec'_3"))),
                                            Ident («namespace».Short (implode (lit "id")))],
                                        App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "nth_2"))),
                                                Lit (IntLit (int_of_num 2))],
                                            Ident («namespace».Short (implode (lit "v4")))]]]])
                            (If
                              (App (Test ast.Equal IntT)
                                [Ident («namespace».Short (implode (lit "v5"))), Lit (IntLit (int_of_num 7))])
                              (Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Force_1")))))
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "num_dec'"))),
                                      App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "nth_2"))),
                                              Lit (IntLit (int_of_num 0))],
                                          Ident («namespace».Short (implode (lit "v4")))]],
                                  App Opapp
                                    [Ident («namespace».Short (implode (lit "num_dec'"))),
                                      App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "nth_2"))),
                                              Lit (IntLit (int_of_num 1))],
                                          Ident («namespace».Short (implode (lit "v4")))]]])
                              (Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Op")))))
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "closlang_op_dec'"))),
                                      App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "nth_2"))),
                                              Lit (IntLit (int_of_num 0))],
                                          Ident («namespace».Short (implode (lit "v4")))]],
                                  App Opapp
                                    [App Opapp
                                        [Ident
                                            («namespace».Long (implode (lit "List"))
                                              («namespace».Short (implode (lit "map")))),
                                          Fun (implode (lit "v3"))
                                            (App Opapp
                                              [Ident («namespace».Short (implode (lit "bvl_exp_dec'"))),
                                                Ident («namespace».Short (implode (lit "v3")))])],
                                      App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "list_dec'_3"))),
                                              Ident («namespace».Short (implode (lit "id")))],
                                          App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "nth_2"))),
                                                  Lit (IntLit (int_of_num 1))],
                                              Ident («namespace».Short (implode (lit "v4")))]]]])))))))))])]
    (implode (lit "bvl_exp_dec'"))

/- HOL4: decodeProg_env_96 = write «bvl_exp_dec'» bvl_exp_dec'_v decodeProg_env_95 -/
def decodeProg_env_96 : sem_env v := write (implode (lit "bvl_exp_dec'")) bvl_exp_dec'_v decodeProg_env_95

end decodeProg
