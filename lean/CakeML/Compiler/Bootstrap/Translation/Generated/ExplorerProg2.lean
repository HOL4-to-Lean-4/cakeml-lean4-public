import CakeML.Compiler.Bootstrap.Translation.Generated.ExplorerProg1
noncomputable section
open Classical
set_option linter.unusedVariables false

namespace explorerProg
open HOL
open AstProg (LIT_TYPE OP_TYPE)
open ast (Andalso Arith BoolT CharT Compare Equality Explode FromTo Geq Ident Implode IntLit IntT Leq ListAppend Log Lt Opapp RoundDown StrLit Strcat Test W64 W8 WordT arith div_round lop opb prim_type test word_size)
open backend_common (BVI_Worker Metadata MustInline Stub annotation metadata tra)
open dataLang (Assign Call Force MakeSpace Move Return Skip prog)
open decProg (decProg_env_4)
open displayLang (Item Tuple sExp)
open flatLang (El GlobalVarAlloc GlobalVarInit GlobalVarLookup Handle LenEq Letrec Pany Pas Plit Pref Src TagLenEq Var_local)
open hol_baseProg (SPTREE_SPT_TYPE)
open jsonLang (Null Object obj)
open ml_prog (empty_env init_env merge_env write write_cons write_mod)
open ml_translator (BOOL INT LIST_TYPE NUM PAIR_TYPE STRING_TYPE UNIT_TYPE)
open mlstring (implode mlstring)
open semanticPrimitives (Closure Conv Recclosure TypeStamp sem_env stamp v)
open std_prelude (OPTION_TYPE)

/- HOL4: data_to_strs_v =
  Closure (merge_env explorerProg_env_85 (merge_env decProg_env_4 init_env)) «v11»
    (Let (SOME «v1»)
       (App Opapp
          [Var (Short «sptree_fromalist»);
           App Opapp
             [App Opapp
                [Var (Long «List» (Short «map»));
                 Fun «v10»
                   (Mat (Var (Short «v10»))
                      [(Pcon NONE [Pvar «v9»; Pvar «v8»],
                        Mat (Var (Short «v8»))
                          [(Pcon NONE [Pvar «v7»; Pvar «v6»],
                            Mat (Var (Short «v6»))
                              [(Pcon NONE [Pvar «v5»; Pvar «v4»],
                                Con NONE
                                  [Var (Short «v9»);
                                   Mat (Var (Short «v4»))
                                     [(Pcon (SOME (Short «Metadata»)) [Pvar «v3»; Pvar «v2»],Var (Short «v3»))]])])])])];
              Var (Short «v11»)]])
       (App Opapp
          [App Opapp
             [Var (Short «map_to_append»);
              App Opapp
                [App Opapp
                   [Var (Short «o»); App Opapp [Var (Long «Sexp» (Short «str_tree_to_strings»)); Lit (StrLit «\n\n»)]];
                 App Opapp
                   [App Opapp [Var (Short «o»); Var (Short «display_to_str_tree»)];
                    App Opapp [Var (Short «data_fun_to_display»); Var (Short «v1»)]]]]; Var (Short «v11»)])) -/
def data_to_strs_v : v :=
  Closure (merge_env explorerProg_env_85 (merge_env decProg_env_4 init_env)) (implode (lit "v11"))
    (ast.Let (some (implode (lit "v1")))
      (ast.App Opapp
        [Ident («namespace».Short (implode (lit "sptree_fromalist"))),
          ast.App Opapp
            [ast.App Opapp
                [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                  ast.Fun (implode (lit "v10"))
                    (ast.Mat (Ident («namespace».Short (implode (lit "v10"))))
                      [(ast.Pcon none [ast.Pvar (implode (lit "v9")), ast.Pvar (implode (lit "v8"))],
                          ast.Mat (Ident («namespace».Short (implode (lit "v8"))))
                            [(ast.Pcon none [ast.Pvar (implode (lit "v7")), ast.Pvar (implode (lit "v6"))],
                                ast.Mat (Ident («namespace».Short (implode (lit "v6"))))
                                  [(ast.Pcon none [ast.Pvar (implode (lit "v5")), ast.Pvar (implode (lit "v4"))],
                                      ast.Con none
                                        [Ident («namespace».Short (implode (lit "v9"))),
                                          ast.Mat (Ident («namespace».Short (implode (lit "v4"))))
                                            [(ast.Pcon (some («namespace».Short (implode (lit "Metadata"))))
                                                  [ast.Pvar (implode (lit "v3")), ast.Pvar (implode (lit "v2"))],
                                                Ident («namespace».Short (implode (lit "v3"))))]])])])])],
              Ident («namespace».Short (implode (lit "v11")))]])
      (ast.App Opapp
        [ast.App Opapp
            [Ident («namespace».Short (implode (lit "map_to_append"))),
              ast.App Opapp
                [ast.App Opapp
                    [Ident («namespace».Short (implode (lit "o"))),
                      ast.App Opapp
                        [Ident
                            («namespace».Long (implode (lit "Sexp"))
                              («namespace».Short (implode (lit "str_tree_to_strings")))),
                          ast.Lit (StrLit (implode (lit "\n\n")))]],
                  ast.App Opapp
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "o"))),
                          Ident («namespace».Short (implode (lit "display_to_str_tree")))],
                      ast.App Opapp
                        [Ident («namespace».Short (implode (lit "data_fun_to_display"))),
                          Ident («namespace».Short (implode (lit "v1")))]]]],
          Ident («namespace».Short (implode (lit "v11")))]))

/- HOL4: explorerProg_env_86 = write «data_to_strs» data_to_strs_v explorerProg_env_85 -/
def explorerProg_env_86 : sem_env v := write (implode (lit "data_to_strs")) data_to_strs_v explorerProg_env_85

/- HOL4: explorerProg_env_87 =
  write_cons «Op» (2,TypeStamp «Op» 98 8)
    (write_cons «Force_1» (2,TypeStamp «Force_1» 98 7)
       (write_cons «Call_2» (3,TypeStamp «Call_2» 98 6)
          (write_cons «Tick_2» (1,TypeStamp «Tick_2» 98 5)
             (write_cons «Handle_1» (2,TypeStamp «Handle_1» 98 4)
                (write_cons «Raise_2» (1,TypeStamp «Raise_2» 98 3)
                   (write_cons «Let_1» (2,TypeStamp «Let_1» 98 2)
                      (write_cons «If_2» (3,TypeStamp «If_2» 98 1)
                         (write_cons «Var_1» (1,TypeStamp «Var_1» 98 0) explorerProg_env_86)))))))) -/
def explorerProg_env_87 : sem_env v :=
  write_cons (implode (lit "Op")) (2, TypeStamp (implode (lit "Op")) 98 8)
    (write_cons (implode (lit "Force_1")) (2, TypeStamp (implode (lit "Force_1")) 98 7)
      (write_cons (implode (lit "Call_2")) (3, TypeStamp (implode (lit "Call_2")) 98 6)
        (write_cons (implode (lit "Tick_2")) (1, TypeStamp (implode (lit "Tick_2")) 98 5)
          (write_cons (implode (lit "Handle_1")) (2, TypeStamp (implode (lit "Handle_1")) 98 4)
            (write_cons (implode (lit "Raise_2")) (1, TypeStamp (implode (lit "Raise_2")) 98 3)
              (write_cons (implode (lit "Let_1")) (2, TypeStamp (implode (lit "Let_1")) 98 2)
                (write_cons (implode (lit "If_2")) (3, TypeStamp (implode (lit "If_2")) 98 1)
                  (write_cons (implode (lit "Var_1")) (1, TypeStamp (implode (lit "Var_1")) 98 0)
                    explorerProg_env_86))))))))

/- HOL4: bvl_to_display_lets_v =
  Recclosure (merge_env explorerProg_env_87 (merge_env decProg_env_4 init_env))
    [(«bvl_to_display»,«v18»,
      Fun «v19»
        (Fun «v20»
           (Mat (Var (Short «v20»))
              [(Pcon (SOME (Short «Var_1»)) [Pvar «v1»],
                Con (SOME (Short «Item»))
                  [Con (SOME (Short «None»)) []; Lit (StrLit «var»);
                   Con (SOME (Short «::»))
                     [App Opapp
                        [Var (Short «display_num_as_varn»);
                         Let (SOME «k»)
                           (App (Arith Sub IntT)
                              [Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v19»); Var (Short «v1»)])
                                 (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                                    (Var (Short «k»))); Lit (IntLit 1)])
                           (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                              (Var (Short «k»)))]; Con (SOME (Short «[]»)) []]]);
               (Pcon (SOME (Short «If_2»)) [Pvar «v4»; Pvar «v3»; Pvar «v2»],
                Con (SOME (Short «Item»))
                  [Con (SOME (Short «None»)) []; Lit (StrLit «if»);
                   Con (SOME (Short «::»))
                     [App Opapp
                        [App Opapp [App Opapp [Var (Short «bvl_to_display»); Var (Short «v18»)]; Var (Short «v19»)];
                         Var (Short «v4»)];
                      Con (SOME (Short «::»))
                        [App Opapp
                           [App Opapp [App Opapp [Var (Short «bvl_to_display»); Var (Short «v18»)]; Var (Short «v19»)];
                            Var (Short «v3»)];
                         Con (SOME (Short «::»))
                           [App Opapp
                              [App Opapp
                                 [App Opapp [Var (Short «bvl_to_display»); Var (Short «v18»)]; Var (Short «v19»)];
                               Var (Short «v2»)]; Con (SOME (Short «[]»)) []]]]]);
               (Pcon (SOME (Short «Let_1»)) [Pvar «v6»; Pvar «v5»],
                App Opapp
                  [App Opapp [Var (Short «separate_lines»); Lit (StrLit «let»)];
                   App ListAppend
                     [App Opapp
                        [App Opapp
                           [App Opapp
                              [App Opapp [Var (Short «bvl_to_display_lets»); Var (Short «v18»)]; Var (Short «v19»)];
                            Let (SOME «k»)
                              (App (Arith Sub IntT)
                                 [App Opapp [Var (Long «List» (Short «length»)); Var (Short «v6»)]; Lit (IntLit 1)])
                              (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                                 (Var (Short «k»)))]; Var (Short «v6»)];
                      Con (SOME (Short «::»))
                        [App Opapp
                           [App Opapp
                              [App Opapp [Var (Short «bvl_to_display»); Var (Short «v18»)];
                               App (Arith Add IntT)
                                 [Var (Short «v19»); App Opapp [Var (Long «List» (Short «length»)); Var (Short «v6»)]]];
                            Var (Short «v5»)]; Con (SOME (Short «[]»)) []]]]);
               (Pcon (SOME (Short «Raise_2»)) [Pvar «v7»],
                Con (SOME (Short «Item»))
                  [Con (SOME (Short «None»)) []; Lit (StrLit «raise»);
                   Con (SOME (Short «::»))
                     [App Opapp
                        [App Opapp [App Opapp [Var (Short «bvl_to_display»); Var (Short «v18»)]; Var (Short «v19»)];
                         Var (Short «v7»)]; Con (SOME (Short «[]»)) []]]);
               (Pcon (SOME (Short «Handle_1»)) [Pvar «v9»; Pvar «v8»],
                Con (SOME (Short «Item»))
                  [Con (SOME (Short «None»)) []; Lit (StrLit «handle»);
                   Con (SOME (Short «::»))
                     [App Opapp
                        [App Opapp [App Opapp [Var (Short «bvl_to_display»); Var (Short «v18»)]; Var (Short «v19»)];
                         Var (Short «v9»)];
                      Con (SOME (Short «::»))
                        [App Opapp [Var (Short «display_num_as_varn»); Var (Short «v19»)];
                         Con (SOME (Short «::»))
                           [App Opapp
                              [App Opapp
                                 [App Opapp [Var (Short «bvl_to_display»); Var (Short «v18»)];
                                  App (Arith Add IntT) [Var (Short «v19»); Lit (IntLit 1)]]; Var (Short «v8»)];
                            Con (SOME (Short «[]»)) []]]]]);
               (Pcon (SOME (Short «Tick_2»)) [Pvar «v10»],
                Con (SOME (Short «Item»))
                  [Con (SOME (Short «None»)) []; Lit (StrLit «tick»);
                   Con (SOME (Short «::»))
                     [App Opapp
                        [App Opapp [App Opapp [Var (Short «bvl_to_display»); Var (Short «v18»)]; Var (Short «v19»)];
                         Var (Short «v10»)]; Con (SOME (Short «[]»)) []]]);
               (Pcon (SOME (Short «Call_2»)) [Pvar «v13»; Pvar «v12»; Pvar «v11»],
                Con (SOME (Short «Item»))
                  [Con (SOME (Short «None»)) []; Lit (StrLit «call»);
                   Con (SOME (Short «::»))
                     [Con (SOME (Short «String_1»))
                        [App Opapp [App Opapp [Var (Short «attach_name»); Var (Short «v18»)]; Var (Short «v12»)]];
                      App Opapp
                        [App Opapp [App Opapp [Var (Short «bvl_to_display_list»); Var (Short «v18»)]; Var (Short «v19»)];
                         Var (Short «v11»)]]]);
               (Pcon (SOME (Short «Force_1»)) [Pvar «v15»; Pvar «v14»],
                Con (SOME (Short «Item»))
                  [Con (SOME (Short «None»)) []; Lit (StrLit «force»);
                   Con (SOME (Short «::»))
                     [App Opapp
                        [Var (Short «display_num_as_varn»);
                         Let (SOME «k»)
                           (App (Arith Sub IntT)
                              [Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v19»); Var (Short «v14»)])
                                 (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                                    (Var (Short «k»))); Lit (IntLit 1)])
                           (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                              (Var (Short «k»)))];
                      Con (SOME (Short «::»))
                        [Con (SOME (Short «String_1»))
                           [App Opapp
                              [App Opapp [Var (Short «attach_name»); Var (Short «v18»)];
                               Con (SOME (Short «Some»)) [Var (Short «v15»)]]]; Con (SOME (Short «[]»)) []]]]);
               (Pcon (SOME (Short «Op»)) [Pvar «v17»; Pvar «v16»],
                Con (SOME (Short «Item»))
                  [Con (SOME (Short «None»)) []; Lit (StrLit «op»);
                   Con (SOME (Short «::»))
                     [App Opapp [App Opapp [Var (Short «clos_op_to_display»); Var (Short «v18»)]; Var (Short «v17»)];
                      App Opapp
                        [App Opapp [App Opapp [Var (Short «bvl_to_display_list»); Var (Short «v18»)]; Var (Short «v19»)];
                         Var (Short «v16»)]]])])));
     («bvl_to_display_list»,«v3»,
      Fun «v4»
        (Fun «v5»
           (Mat (Var (Short «v5»))
              [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
               (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
                Con (SOME (Short «::»))
                  [App Opapp
                     [App Opapp [App Opapp [Var (Short «bvl_to_display»); Var (Short «v3»)]; Var (Short «v4»)];
                      Var (Short «v2»)];
                   App Opapp
                     [App Opapp [App Opapp [Var (Short «bvl_to_display_list»); Var (Short «v3»)]; Var (Short «v4»)];
                      Var (Short «v1»)]])])));
     («bvl_to_display_lets»,«v3»,
      Fun «v4»
        (Fun «v5»
           (Fun «v6»
              (Mat (Var (Short «v6»))
                 [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
                  (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
                   Con (SOME (Short «::»))
                     [Con (SOME (Short «Tuple»))
                        [Con (SOME (Short «::»))
                           [App Opapp
                              [Var (Short «display_num_as_varn»);
                               App (Arith Add IntT) [Var (Short «v4»); Var (Short «v5»)]];
                            Con (SOME (Short «::»))
                              [Con (SOME (Short «String_1»)) [Lit (StrLit «<-»)];
                               Con (SOME (Short «::»))
                                 [App Opapp
                                    [App Opapp
                                       [App Opapp [Var (Short «bvl_to_display»); Var (Short «v3»)]; Var (Short «v4»)];
                                     Var (Short «v2»)]; Con (SOME (Short «[]»)) []]]]];
                      App Opapp
                        [App Opapp
                           [App Opapp
                              [App Opapp [Var (Short «bvl_to_display_lets»); Var (Short «v3»)]; Var (Short «v4»)];
                            Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v5»); Lit (IntLit 1)])
                              (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                                 (Var (Short «k»)))]; Var (Short «v1»)]])]))))] «bvl_to_display_lets» -/
def bvl_to_display_lets_v : v :=
  Recclosure (merge_env explorerProg_env_87 (merge_env decProg_env_4 init_env))
    [(implode (lit "bvl_to_display"), implode (lit "v18"),
        ast.Fun (implode (lit "v19"))
          (ast.Fun (implode (lit "v20"))
            (ast.Mat (Ident («namespace».Short (implode (lit "v20"))))
              [(ast.Pcon (some («namespace».Short (implode (lit "Var_1")))) [ast.Pvar (implode (lit "v1"))],
                  ast.Con (some («namespace».Short (implode (lit "Item"))))
                    [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                      ast.Lit (StrLit (implode (lit "var"))),
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.App Opapp
                            [Ident («namespace».Short (implode (lit "display_num_as_varn"))),
                              ast.Let (some (implode (lit "k")))
                                (ast.App (Arith ast.Sub IntT)
                                  [ast.Let (some (implode (lit "k")))
                                      (ast.App (Arith ast.Sub IntT)
                                        [Ident («namespace».Short (implode (lit "v19"))),
                                          Ident («namespace».Short (implode (lit "v1")))])
                                      (ast.If
                                        (ast.App (Test (Compare Lt) IntT)
                                          [Ident («namespace».Short (implode (lit "k"))),
                                            ast.Lit (IntLit (int_of_num 0))])
                                        (ast.Lit (IntLit (int_of_num 0)))
                                        (Ident («namespace».Short (implode (lit "k"))))),
                                    ast.Lit (IntLit (int_of_num 1))])
                                (ast.If
                                  (ast.App (Test (Compare Lt) IntT)
                                    [Ident («namespace».Short (implode (lit "k"))), ast.Lit (IntLit (int_of_num 0))])
                                  (ast.Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k")))))],
                          ast.Con (some («namespace».Short (implode (lit "[]")))) []]]),
                (ast.Pcon (some («namespace».Short (implode (lit "If_2"))))
                    [ast.Pvar (implode (lit "v4")), ast.Pvar (implode (lit "v3")), ast.Pvar (implode (lit "v2"))],
                  ast.Con (some («namespace».Short (implode (lit "Item"))))
                    [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                      ast.Lit (StrLit (implode (lit "if"))),
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.App Opapp
                            [ast.App Opapp
                                [ast.App Opapp
                                    [Ident («namespace».Short (implode (lit "bvl_to_display"))),
                                      Ident («namespace».Short (implode (lit "v18")))],
                                  Ident («namespace».Short (implode (lit "v19")))],
                              Ident («namespace».Short (implode (lit "v4")))],
                          ast.Con (some («namespace».Short (implode (lit "::"))))
                            [ast.App Opapp
                                [ast.App Opapp
                                    [ast.App Opapp
                                        [Ident («namespace».Short (implode (lit "bvl_to_display"))),
                                          Ident («namespace».Short (implode (lit "v18")))],
                                      Ident («namespace».Short (implode (lit "v19")))],
                                  Ident («namespace».Short (implode (lit "v3")))],
                              ast.Con (some («namespace».Short (implode (lit "::"))))
                                [ast.App Opapp
                                    [ast.App Opapp
                                        [ast.App Opapp
                                            [Ident («namespace».Short (implode (lit "bvl_to_display"))),
                                              Ident («namespace».Short (implode (lit "v18")))],
                                          Ident («namespace».Short (implode (lit "v19")))],
                                      Ident («namespace».Short (implode (lit "v2")))],
                                  ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
                (ast.Pcon (some («namespace».Short (implode (lit "Let_1"))))
                    [ast.Pvar (implode (lit "v6")), ast.Pvar (implode (lit "v5"))],
                  ast.App Opapp
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "separate_lines"))),
                          ast.Lit (StrLit (implode (lit "let")))],
                      ast.App ListAppend
                        [ast.App Opapp
                            [ast.App Opapp
                                [ast.App Opapp
                                    [ast.App Opapp
                                        [Ident («namespace».Short (implode (lit "bvl_to_display_lets"))),
                                          Ident («namespace».Short (implode (lit "v18")))],
                                      Ident («namespace».Short (implode (lit "v19")))],
                                  ast.Let (some (implode (lit "k")))
                                    (ast.App (Arith ast.Sub IntT)
                                      [ast.App Opapp
                                          [Ident
                                              («namespace».Long (implode (lit "List"))
                                                («namespace».Short (implode (lit "length")))),
                                            Ident («namespace».Short (implode (lit "v6")))],
                                        ast.Lit (IntLit (int_of_num 1))])
                                    (ast.If
                                      (ast.App (Test (Compare Lt) IntT)
                                        [Ident («namespace».Short (implode (lit "k"))),
                                          ast.Lit (IntLit (int_of_num 0))])
                                      (ast.Lit (IntLit (int_of_num 0)))
                                      (Ident («namespace».Short (implode (lit "k")))))],
                              Ident («namespace».Short (implode (lit "v6")))],
                          ast.Con (some («namespace».Short (implode (lit "::"))))
                            [ast.App Opapp
                                [ast.App Opapp
                                    [ast.App Opapp
                                        [Ident («namespace».Short (implode (lit "bvl_to_display"))),
                                          Ident («namespace».Short (implode (lit "v18")))],
                                      ast.App (Arith ast.Add IntT)
                                        [Ident («namespace».Short (implode (lit "v19"))),
                                          ast.App Opapp
                                            [Ident
                                                («namespace».Long (implode (lit "List"))
                                                  («namespace».Short (implode (lit "length")))),
                                              Ident («namespace».Short (implode (lit "v6")))]]],
                                  Ident («namespace».Short (implode (lit "v5")))],
                              ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]),
                (ast.Pcon (some («namespace».Short (implode (lit "Raise_2")))) [ast.Pvar (implode (lit "v7"))],
                  ast.Con (some («namespace».Short (implode (lit "Item"))))
                    [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                      ast.Lit (StrLit (implode (lit "raise"))),
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.App Opapp
                            [ast.App Opapp
                                [ast.App Opapp
                                    [Ident («namespace».Short (implode (lit "bvl_to_display"))),
                                      Ident («namespace».Short (implode (lit "v18")))],
                                  Ident («namespace».Short (implode (lit "v19")))],
                              Ident («namespace».Short (implode (lit "v7")))],
                          ast.Con (some («namespace».Short (implode (lit "[]")))) []]]),
                (ast.Pcon (some («namespace».Short (implode (lit "Handle_1"))))
                    [ast.Pvar (implode (lit "v9")), ast.Pvar (implode (lit "v8"))],
                  ast.Con (some («namespace».Short (implode (lit "Item"))))
                    [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                      ast.Lit (StrLit (implode (lit "handle"))),
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.App Opapp
                            [ast.App Opapp
                                [ast.App Opapp
                                    [Ident («namespace».Short (implode (lit "bvl_to_display"))),
                                      Ident («namespace».Short (implode (lit "v18")))],
                                  Ident («namespace».Short (implode (lit "v19")))],
                              Ident («namespace».Short (implode (lit "v9")))],
                          ast.Con (some («namespace».Short (implode (lit "::"))))
                            [ast.App Opapp
                                [Ident («namespace».Short (implode (lit "display_num_as_varn"))),
                                  Ident («namespace».Short (implode (lit "v19")))],
                              ast.Con (some («namespace».Short (implode (lit "::"))))
                                [ast.App Opapp
                                    [ast.App Opapp
                                        [ast.App Opapp
                                            [Ident («namespace».Short (implode (lit "bvl_to_display"))),
                                              Ident («namespace».Short (implode (lit "v18")))],
                                          ast.App (Arith ast.Add IntT)
                                            [Ident («namespace».Short (implode (lit "v19"))),
                                              ast.Lit (IntLit (int_of_num 1))]],
                                      Ident («namespace».Short (implode (lit "v8")))],
                                  ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
                (ast.Pcon (some («namespace».Short (implode (lit "Tick_2")))) [ast.Pvar (implode (lit "v10"))],
                  ast.Con (some («namespace».Short (implode (lit "Item"))))
                    [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                      ast.Lit (StrLit (implode (lit "tick"))),
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.App Opapp
                            [ast.App Opapp
                                [ast.App Opapp
                                    [Ident («namespace».Short (implode (lit "bvl_to_display"))),
                                      Ident («namespace».Short (implode (lit "v18")))],
                                  Ident («namespace».Short (implode (lit "v19")))],
                              Ident («namespace».Short (implode (lit "v10")))],
                          ast.Con (some («namespace».Short (implode (lit "[]")))) []]]),
                (ast.Pcon (some («namespace».Short (implode (lit "Call_2"))))
                    [ast.Pvar (implode (lit "v13")), ast.Pvar (implode (lit "v12")), ast.Pvar (implode (lit "v11"))],
                  ast.Con (some («namespace».Short (implode (lit "Item"))))
                    [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                      ast.Lit (StrLit (implode (lit "call"))),
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.Con (some («namespace».Short (implode (lit "String_1"))))
                            [ast.App Opapp
                                [ast.App Opapp
                                    [Ident («namespace».Short (implode (lit "attach_name"))),
                                      Ident («namespace».Short (implode (lit "v18")))],
                                  Ident («namespace».Short (implode (lit "v12")))]],
                          ast.App Opapp
                            [ast.App Opapp
                                [ast.App Opapp
                                    [Ident («namespace».Short (implode (lit "bvl_to_display_list"))),
                                      Ident («namespace».Short (implode (lit "v18")))],
                                  Ident («namespace».Short (implode (lit "v19")))],
                              Ident («namespace».Short (implode (lit "v11")))]]]),
                (ast.Pcon (some («namespace».Short (implode (lit "Force_1"))))
                    [ast.Pvar (implode (lit "v15")), ast.Pvar (implode (lit "v14"))],
                  ast.Con (some («namespace».Short (implode (lit "Item"))))
                    [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                      ast.Lit (StrLit (implode (lit "force"))),
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.App Opapp
                            [Ident («namespace».Short (implode (lit "display_num_as_varn"))),
                              ast.Let (some (implode (lit "k")))
                                (ast.App (Arith ast.Sub IntT)
                                  [ast.Let (some (implode (lit "k")))
                                      (ast.App (Arith ast.Sub IntT)
                                        [Ident («namespace».Short (implode (lit "v19"))),
                                          Ident («namespace».Short (implode (lit "v14")))])
                                      (ast.If
                                        (ast.App (Test (Compare Lt) IntT)
                                          [Ident («namespace».Short (implode (lit "k"))),
                                            ast.Lit (IntLit (int_of_num 0))])
                                        (ast.Lit (IntLit (int_of_num 0)))
                                        (Ident («namespace».Short (implode (lit "k"))))),
                                    ast.Lit (IntLit (int_of_num 1))])
                                (ast.If
                                  (ast.App (Test (Compare Lt) IntT)
                                    [Ident («namespace».Short (implode (lit "k"))), ast.Lit (IntLit (int_of_num 0))])
                                  (ast.Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k")))))],
                          ast.Con (some («namespace».Short (implode (lit "::"))))
                            [ast.Con (some («namespace».Short (implode (lit "String_1"))))
                                [ast.App Opapp
                                    [ast.App Opapp
                                        [Ident («namespace».Short (implode (lit "attach_name"))),
                                          Ident («namespace».Short (implode (lit "v18")))],
                                      ast.Con (some («namespace».Short (implode (lit "Some"))))
                                        [Ident («namespace».Short (implode (lit "v15")))]]],
                              ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]),
                (ast.Pcon (some («namespace».Short (implode (lit "Op"))))
                    [ast.Pvar (implode (lit "v17")), ast.Pvar (implode (lit "v16"))],
                  ast.Con (some («namespace».Short (implode (lit "Item"))))
                    [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                      ast.Lit (StrLit (implode (lit "op"))),
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.App Opapp
                            [ast.App Opapp
                                [Ident («namespace».Short (implode (lit "clos_op_to_display"))),
                                  Ident («namespace».Short (implode (lit "v18")))],
                              Ident («namespace».Short (implode (lit "v17")))],
                          ast.App Opapp
                            [ast.App Opapp
                                [ast.App Opapp
                                    [Ident («namespace».Short (implode (lit "bvl_to_display_list"))),
                                      Ident («namespace».Short (implode (lit "v18")))],
                                  Ident («namespace».Short (implode (lit "v19")))],
                              Ident («namespace».Short (implode (lit "v16")))]]])]))),
      (implode (lit "bvl_to_display_list"), implode (lit "v3"),
        ast.Fun (implode (lit "v4"))
          (ast.Fun (implode (lit "v5"))
            (ast.Mat (Ident («namespace».Short (implode (lit "v5"))))
              [(ast.Pcon (some («namespace».Short (implode (lit "[]")))) [],
                  ast.Con (some («namespace».Short (implode (lit "[]")))) []),
                (ast.Pcon (some («namespace».Short (implode (lit "::"))))
                    [ast.Pvar (implode (lit "v2")), ast.Pvar (implode (lit "v1"))],
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.App Opapp
                        [ast.App Opapp
                            [ast.App Opapp
                                [Ident («namespace».Short (implode (lit "bvl_to_display"))),
                                  Ident («namespace».Short (implode (lit "v3")))],
                              Ident («namespace».Short (implode (lit "v4")))],
                          Ident («namespace».Short (implode (lit "v2")))],
                      ast.App Opapp
                        [ast.App Opapp
                            [ast.App Opapp
                                [Ident («namespace».Short (implode (lit "bvl_to_display_list"))),
                                  Ident («namespace».Short (implode (lit "v3")))],
                              Ident («namespace».Short (implode (lit "v4")))],
                          Ident («namespace».Short (implode (lit "v1")))]])]))),
      (implode (lit "bvl_to_display_lets"), implode (lit "v3"),
        ast.Fun (implode (lit "v4"))
          (ast.Fun (implode (lit "v5"))
            (ast.Fun (implode (lit "v6"))
              (ast.Mat (Ident («namespace».Short (implode (lit "v6"))))
                [(ast.Pcon (some («namespace».Short (implode (lit "[]")))) [],
                    ast.Con (some («namespace».Short (implode (lit "[]")))) []),
                  (ast.Pcon (some («namespace».Short (implode (lit "::"))))
                      [ast.Pvar (implode (lit "v2")), ast.Pvar (implode (lit "v1"))],
                    ast.Con (some («namespace».Short (implode (lit "::"))))
                      [ast.Con (some («namespace».Short (implode (lit "Tuple"))))
                          [ast.Con (some («namespace».Short (implode (lit "::"))))
                              [ast.App Opapp
                                  [Ident («namespace».Short (implode (lit "display_num_as_varn"))),
                                    ast.App (Arith ast.Add IntT)
                                      [Ident («namespace».Short (implode (lit "v4"))),
                                        Ident («namespace».Short (implode (lit "v5")))]],
                                ast.Con (some («namespace».Short (implode (lit "::"))))
                                  [ast.Con (some («namespace».Short (implode (lit "String_1"))))
                                      [ast.Lit (StrLit (implode (lit "<-")))],
                                    ast.Con (some («namespace».Short (implode (lit "::"))))
                                      [ast.App Opapp
                                          [ast.App Opapp
                                              [ast.App Opapp
                                                  [Ident («namespace».Short (implode (lit "bvl_to_display"))),
                                                    Ident («namespace».Short (implode (lit "v3")))],
                                                Ident («namespace».Short (implode (lit "v4")))],
                                            Ident («namespace».Short (implode (lit "v2")))],
                                        ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                        ast.App Opapp
                          [ast.App Opapp
                              [ast.App Opapp
                                  [ast.App Opapp
                                      [Ident («namespace».Short (implode (lit "bvl_to_display_lets"))),
                                        Ident («namespace».Short (implode (lit "v3")))],
                                    Ident («namespace».Short (implode (lit "v4")))],
                                ast.Let (some (implode (lit "k")))
                                  (ast.App (Arith ast.Sub IntT)
                                    [Ident («namespace».Short (implode (lit "v5"))), ast.Lit (IntLit (int_of_num 1))])
                                  (ast.If
                                    (ast.App (Test (Compare Lt) IntT)
                                      [Ident («namespace».Short (implode (lit "k"))), ast.Lit (IntLit (int_of_num 0))])
                                    (ast.Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k")))))],
                            Ident («namespace».Short (implode (lit "v1")))]])]))))]
    (implode (lit "bvl_to_display_lets"))

/- HOL4: bvl_to_display_list_v =
  Recclosure (merge_env explorerProg_env_87 (merge_env decProg_env_4 init_env))
    [(«bvl_to_display»,«v18»,
      Fun «v19»
        (Fun «v20»
           (Mat (Var (Short «v20»))
              [(Pcon (SOME (Short «Var_1»)) [Pvar «v1»],
                Con (SOME (Short «Item»))
                  [Con (SOME (Short «None»)) []; Lit (StrLit «var»);
                   Con (SOME (Short «::»))
                     [App Opapp
                        [Var (Short «display_num_as_varn»);
                         Let (SOME «k»)
                           (App (Arith Sub IntT)
                              [Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v19»); Var (Short «v1»)])
                                 (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                                    (Var (Short «k»))); Lit (IntLit 1)])
                           (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                              (Var (Short «k»)))]; Con (SOME (Short «[]»)) []]]);
               (Pcon (SOME (Short «If_2»)) [Pvar «v4»; Pvar «v3»; Pvar «v2»],
                Con (SOME (Short «Item»))
                  [Con (SOME (Short «None»)) []; Lit (StrLit «if»);
                   Con (SOME (Short «::»))
                     [App Opapp
                        [App Opapp [App Opapp [Var (Short «bvl_to_display»); Var (Short «v18»)]; Var (Short «v19»)];
                         Var (Short «v4»)];
                      Con (SOME (Short «::»))
                        [App Opapp
                           [App Opapp [App Opapp [Var (Short «bvl_to_display»); Var (Short «v18»)]; Var (Short «v19»)];
                            Var (Short «v3»)];
                         Con (SOME (Short «::»))
                           [App Opapp
                              [App Opapp
                                 [App Opapp [Var (Short «bvl_to_display»); Var (Short «v18»)]; Var (Short «v19»)];
                               Var (Short «v2»)]; Con (SOME (Short «[]»)) []]]]]);
               (Pcon (SOME (Short «Let_1»)) [Pvar «v6»; Pvar «v5»],
                App Opapp
                  [App Opapp [Var (Short «separate_lines»); Lit (StrLit «let»)];
                   App ListAppend
                     [App Opapp
                        [App Opapp
                           [App Opapp
                              [App Opapp [Var (Short «bvl_to_display_lets»); Var (Short «v18»)]; Var (Short «v19»)];
                            Let (SOME «k»)
                              (App (Arith Sub IntT)
                                 [App Opapp [Var (Long «List» (Short «length»)); Var (Short «v6»)]; Lit (IntLit 1)])
                              (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                                 (Var (Short «k»)))]; Var (Short «v6»)];
                      Con (SOME (Short «::»))
                        [App Opapp
                           [App Opapp
                              [App Opapp [Var (Short «bvl_to_display»); Var (Short «v18»)];
                               App (Arith Add IntT)
                                 [Var (Short «v19»); App Opapp [Var (Long «List» (Short «length»)); Var (Short «v6»)]]];
                            Var (Short «v5»)]; Con (SOME (Short «[]»)) []]]]);
               (Pcon (SOME (Short «Raise_2»)) [Pvar «v7»],
                Con (SOME (Short «Item»))
                  [Con (SOME (Short «None»)) []; Lit (StrLit «raise»);
                   Con (SOME (Short «::»))
                     [App Opapp
                        [App Opapp [App Opapp [Var (Short «bvl_to_display»); Var (Short «v18»)]; Var (Short «v19»)];
                         Var (Short «v7»)]; Con (SOME (Short «[]»)) []]]);
               (Pcon (SOME (Short «Handle_1»)) [Pvar «v9»; Pvar «v8»],
                Con (SOME (Short «Item»))
                  [Con (SOME (Short «None»)) []; Lit (StrLit «handle»);
                   Con (SOME (Short «::»))
                     [App Opapp
                        [App Opapp [App Opapp [Var (Short «bvl_to_display»); Var (Short «v18»)]; Var (Short «v19»)];
                         Var (Short «v9»)];
                      Con (SOME (Short «::»))
                        [App Opapp [Var (Short «display_num_as_varn»); Var (Short «v19»)];
                         Con (SOME (Short «::»))
                           [App Opapp
                              [App Opapp
                                 [App Opapp [Var (Short «bvl_to_display»); Var (Short «v18»)];
                                  App (Arith Add IntT) [Var (Short «v19»); Lit (IntLit 1)]]; Var (Short «v8»)];
                            Con (SOME (Short «[]»)) []]]]]);
               (Pcon (SOME (Short «Tick_2»)) [Pvar «v10»],
                Con (SOME (Short «Item»))
                  [Con (SOME (Short «None»)) []; Lit (StrLit «tick»);
                   Con (SOME (Short «::»))
                     [App Opapp
                        [App Opapp [App Opapp [Var (Short «bvl_to_display»); Var (Short «v18»)]; Var (Short «v19»)];
                         Var (Short «v10»)]; Con (SOME (Short «[]»)) []]]);
               (Pcon (SOME (Short «Call_2»)) [Pvar «v13»; Pvar «v12»; Pvar «v11»],
                Con (SOME (Short «Item»))
                  [Con (SOME (Short «None»)) []; Lit (StrLit «call»);
                   Con (SOME (Short «::»))
                     [Con (SOME (Short «String_1»))
                        [App Opapp [App Opapp [Var (Short «attach_name»); Var (Short «v18»)]; Var (Short «v12»)]];
                      App Opapp
                        [App Opapp [App Opapp [Var (Short «bvl_to_display_list»); Var (Short «v18»)]; Var (Short «v19»)];
                         Var (Short «v11»)]]]);
               (Pcon (SOME (Short «Force_1»)) [Pvar «v15»; Pvar «v14»],
                Con (SOME (Short «Item»))
                  [Con (SOME (Short «None»)) []; Lit (StrLit «force»);
                   Con (SOME (Short «::»))
                     [App Opapp
                        [Var (Short «display_num_as_varn»);
                         Let (SOME «k»)
                           (App (Arith Sub IntT)
                              [Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v19»); Var (Short «v14»)])
                                 (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                                    (Var (Short «k»))); Lit (IntLit 1)])
                           (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                              (Var (Short «k»)))];
                      Con (SOME (Short «::»))
                        [Con (SOME (Short «String_1»))
                           [App Opapp
                              [App Opapp [Var (Short «attach_name»); Var (Short «v18»)];
                               Con (SOME (Short «Some»)) [Var (Short «v15»)]]]; Con (SOME (Short «[]»)) []]]]);
               (Pcon (SOME (Short «Op»)) [Pvar «v17»; Pvar «v16»],
                Con (SOME (Short «Item»))
                  [Con (SOME (Short «None»)) []; Lit (StrLit «op»);
                   Con (SOME (Short «::»))
                     [App Opapp [App Opapp [Var (Short «clos_op_to_display»); Var (Short «v18»)]; Var (Short «v17»)];
                      App Opapp
                        [App Opapp [App Opapp [Var (Short «bvl_to_display_list»); Var (Short «v18»)]; Var (Short «v19»)];
                         Var (Short «v16»)]]])])));
     («bvl_to_display_list»,«v3»,
      Fun «v4»
        (Fun «v5»
           (Mat (Var (Short «v5»))
              [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
               (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
                Con (SOME (Short «::»))
                  [App Opapp
                     [App Opapp [App Opapp [Var (Short «bvl_to_display»); Var (Short «v3»)]; Var (Short «v4»)];
                      Var (Short «v2»)];
                   App Opapp
                     [App Opapp [App Opapp [Var (Short «bvl_to_display_list»); Var (Short «v3»)]; Var (Short «v4»)];
                      Var (Short «v1»)]])])));
     («bvl_to_display_lets»,«v3»,
      Fun «v4»
        (Fun «v5»
           (Fun «v6»
              (Mat (Var (Short «v6»))
                 [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
                  (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
                   Con (SOME (Short «::»))
                     [Con (SOME (Short «Tuple»))
                        [Con (SOME (Short «::»))
                           [App Opapp
                              [Var (Short «display_num_as_varn»);
                               App (Arith Add IntT) [Var (Short «v4»); Var (Short «v5»)]];
                            Con (SOME (Short «::»))
                              [Con (SOME (Short «String_1»)) [Lit (StrLit «<-»)];
                               Con (SOME (Short «::»))
                                 [App Opapp
                                    [App Opapp
                                       [App Opapp [Var (Short «bvl_to_display»); Var (Short «v3»)]; Var (Short «v4»)];
                                     Var (Short «v2»)]; Con (SOME (Short «[]»)) []]]]];
                      App Opapp
                        [App Opapp
                           [App Opapp
                              [App Opapp [Var (Short «bvl_to_display_lets»); Var (Short «v3»)]; Var (Short «v4»)];
                            Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v5»); Lit (IntLit 1)])
                              (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                                 (Var (Short «k»)))]; Var (Short «v1»)]])]))))] «bvl_to_display_list» -/
def bvl_to_display_list_v : v :=
  Recclosure (merge_env explorerProg_env_87 (merge_env decProg_env_4 init_env))
    [(implode (lit "bvl_to_display"), implode (lit "v18"),
        ast.Fun (implode (lit "v19"))
          (ast.Fun (implode (lit "v20"))
            (ast.Mat (Ident («namespace».Short (implode (lit "v20"))))
              [(ast.Pcon (some («namespace».Short (implode (lit "Var_1")))) [ast.Pvar (implode (lit "v1"))],
                  ast.Con (some («namespace».Short (implode (lit "Item"))))
                    [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                      ast.Lit (StrLit (implode (lit "var"))),
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.App Opapp
                            [Ident («namespace».Short (implode (lit "display_num_as_varn"))),
                              ast.Let (some (implode (lit "k")))
                                (ast.App (Arith ast.Sub IntT)
                                  [ast.Let (some (implode (lit "k")))
                                      (ast.App (Arith ast.Sub IntT)
                                        [Ident («namespace».Short (implode (lit "v19"))),
                                          Ident («namespace».Short (implode (lit "v1")))])
                                      (ast.If
                                        (ast.App (Test (Compare Lt) IntT)
                                          [Ident («namespace».Short (implode (lit "k"))),
                                            ast.Lit (IntLit (int_of_num 0))])
                                        (ast.Lit (IntLit (int_of_num 0)))
                                        (Ident («namespace».Short (implode (lit "k"))))),
                                    ast.Lit (IntLit (int_of_num 1))])
                                (ast.If
                                  (ast.App (Test (Compare Lt) IntT)
                                    [Ident («namespace».Short (implode (lit "k"))), ast.Lit (IntLit (int_of_num 0))])
                                  (ast.Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k")))))],
                          ast.Con (some («namespace».Short (implode (lit "[]")))) []]]),
                (ast.Pcon (some («namespace».Short (implode (lit "If_2"))))
                    [ast.Pvar (implode (lit "v4")), ast.Pvar (implode (lit "v3")), ast.Pvar (implode (lit "v2"))],
                  ast.Con (some («namespace».Short (implode (lit "Item"))))
                    [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                      ast.Lit (StrLit (implode (lit "if"))),
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.App Opapp
                            [ast.App Opapp
                                [ast.App Opapp
                                    [Ident («namespace».Short (implode (lit "bvl_to_display"))),
                                      Ident («namespace».Short (implode (lit "v18")))],
                                  Ident («namespace».Short (implode (lit "v19")))],
                              Ident («namespace».Short (implode (lit "v4")))],
                          ast.Con (some («namespace».Short (implode (lit "::"))))
                            [ast.App Opapp
                                [ast.App Opapp
                                    [ast.App Opapp
                                        [Ident («namespace».Short (implode (lit "bvl_to_display"))),
                                          Ident («namespace».Short (implode (lit "v18")))],
                                      Ident («namespace».Short (implode (lit "v19")))],
                                  Ident («namespace».Short (implode (lit "v3")))],
                              ast.Con (some («namespace».Short (implode (lit "::"))))
                                [ast.App Opapp
                                    [ast.App Opapp
                                        [ast.App Opapp
                                            [Ident («namespace».Short (implode (lit "bvl_to_display"))),
                                              Ident («namespace».Short (implode (lit "v18")))],
                                          Ident («namespace».Short (implode (lit "v19")))],
                                      Ident («namespace».Short (implode (lit "v2")))],
                                  ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
                (ast.Pcon (some («namespace».Short (implode (lit "Let_1"))))
                    [ast.Pvar (implode (lit "v6")), ast.Pvar (implode (lit "v5"))],
                  ast.App Opapp
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "separate_lines"))),
                          ast.Lit (StrLit (implode (lit "let")))],
                      ast.App ListAppend
                        [ast.App Opapp
                            [ast.App Opapp
                                [ast.App Opapp
                                    [ast.App Opapp
                                        [Ident («namespace».Short (implode (lit "bvl_to_display_lets"))),
                                          Ident («namespace».Short (implode (lit "v18")))],
                                      Ident («namespace».Short (implode (lit "v19")))],
                                  ast.Let (some (implode (lit "k")))
                                    (ast.App (Arith ast.Sub IntT)
                                      [ast.App Opapp
                                          [Ident
                                              («namespace».Long (implode (lit "List"))
                                                («namespace».Short (implode (lit "length")))),
                                            Ident («namespace».Short (implode (lit "v6")))],
                                        ast.Lit (IntLit (int_of_num 1))])
                                    (ast.If
                                      (ast.App (Test (Compare Lt) IntT)
                                        [Ident («namespace».Short (implode (lit "k"))),
                                          ast.Lit (IntLit (int_of_num 0))])
                                      (ast.Lit (IntLit (int_of_num 0)))
                                      (Ident («namespace».Short (implode (lit "k")))))],
                              Ident («namespace».Short (implode (lit "v6")))],
                          ast.Con (some («namespace».Short (implode (lit "::"))))
                            [ast.App Opapp
                                [ast.App Opapp
                                    [ast.App Opapp
                                        [Ident («namespace».Short (implode (lit "bvl_to_display"))),
                                          Ident («namespace».Short (implode (lit "v18")))],
                                      ast.App (Arith ast.Add IntT)
                                        [Ident («namespace».Short (implode (lit "v19"))),
                                          ast.App Opapp
                                            [Ident
                                                («namespace».Long (implode (lit "List"))
                                                  («namespace».Short (implode (lit "length")))),
                                              Ident («namespace».Short (implode (lit "v6")))]]],
                                  Ident («namespace».Short (implode (lit "v5")))],
                              ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]),
                (ast.Pcon (some («namespace».Short (implode (lit "Raise_2")))) [ast.Pvar (implode (lit "v7"))],
                  ast.Con (some («namespace».Short (implode (lit "Item"))))
                    [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                      ast.Lit (StrLit (implode (lit "raise"))),
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.App Opapp
                            [ast.App Opapp
                                [ast.App Opapp
                                    [Ident («namespace».Short (implode (lit "bvl_to_display"))),
                                      Ident («namespace».Short (implode (lit "v18")))],
                                  Ident («namespace».Short (implode (lit "v19")))],
                              Ident («namespace».Short (implode (lit "v7")))],
                          ast.Con (some («namespace».Short (implode (lit "[]")))) []]]),
                (ast.Pcon (some («namespace».Short (implode (lit "Handle_1"))))
                    [ast.Pvar (implode (lit "v9")), ast.Pvar (implode (lit "v8"))],
                  ast.Con (some («namespace».Short (implode (lit "Item"))))
                    [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                      ast.Lit (StrLit (implode (lit "handle"))),
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.App Opapp
                            [ast.App Opapp
                                [ast.App Opapp
                                    [Ident («namespace».Short (implode (lit "bvl_to_display"))),
                                      Ident («namespace».Short (implode (lit "v18")))],
                                  Ident («namespace».Short (implode (lit "v19")))],
                              Ident («namespace».Short (implode (lit "v9")))],
                          ast.Con (some («namespace».Short (implode (lit "::"))))
                            [ast.App Opapp
                                [Ident («namespace».Short (implode (lit "display_num_as_varn"))),
                                  Ident («namespace».Short (implode (lit "v19")))],
                              ast.Con (some («namespace».Short (implode (lit "::"))))
                                [ast.App Opapp
                                    [ast.App Opapp
                                        [ast.App Opapp
                                            [Ident («namespace».Short (implode (lit "bvl_to_display"))),
                                              Ident («namespace».Short (implode (lit "v18")))],
                                          ast.App (Arith ast.Add IntT)
                                            [Ident («namespace».Short (implode (lit "v19"))),
                                              ast.Lit (IntLit (int_of_num 1))]],
                                      Ident («namespace».Short (implode (lit "v8")))],
                                  ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
                (ast.Pcon (some («namespace».Short (implode (lit "Tick_2")))) [ast.Pvar (implode (lit "v10"))],
                  ast.Con (some («namespace».Short (implode (lit "Item"))))
                    [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                      ast.Lit (StrLit (implode (lit "tick"))),
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.App Opapp
                            [ast.App Opapp
                                [ast.App Opapp
                                    [Ident («namespace».Short (implode (lit "bvl_to_display"))),
                                      Ident («namespace».Short (implode (lit "v18")))],
                                  Ident («namespace».Short (implode (lit "v19")))],
                              Ident («namespace».Short (implode (lit "v10")))],
                          ast.Con (some («namespace».Short (implode (lit "[]")))) []]]),
                (ast.Pcon (some («namespace».Short (implode (lit "Call_2"))))
                    [ast.Pvar (implode (lit "v13")), ast.Pvar (implode (lit "v12")), ast.Pvar (implode (lit "v11"))],
                  ast.Con (some («namespace».Short (implode (lit "Item"))))
                    [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                      ast.Lit (StrLit (implode (lit "call"))),
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.Con (some («namespace».Short (implode (lit "String_1"))))
                            [ast.App Opapp
                                [ast.App Opapp
                                    [Ident («namespace».Short (implode (lit "attach_name"))),
                                      Ident («namespace».Short (implode (lit "v18")))],
                                  Ident («namespace».Short (implode (lit "v12")))]],
                          ast.App Opapp
                            [ast.App Opapp
                                [ast.App Opapp
                                    [Ident («namespace».Short (implode (lit "bvl_to_display_list"))),
                                      Ident («namespace».Short (implode (lit "v18")))],
                                  Ident («namespace».Short (implode (lit "v19")))],
                              Ident («namespace».Short (implode (lit "v11")))]]]),
                (ast.Pcon (some («namespace».Short (implode (lit "Force_1"))))
                    [ast.Pvar (implode (lit "v15")), ast.Pvar (implode (lit "v14"))],
                  ast.Con (some («namespace».Short (implode (lit "Item"))))
                    [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                      ast.Lit (StrLit (implode (lit "force"))),
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.App Opapp
                            [Ident («namespace».Short (implode (lit "display_num_as_varn"))),
                              ast.Let (some (implode (lit "k")))
                                (ast.App (Arith ast.Sub IntT)
                                  [ast.Let (some (implode (lit "k")))
                                      (ast.App (Arith ast.Sub IntT)
                                        [Ident («namespace».Short (implode (lit "v19"))),
                                          Ident («namespace».Short (implode (lit "v14")))])
                                      (ast.If
                                        (ast.App (Test (Compare Lt) IntT)
                                          [Ident («namespace».Short (implode (lit "k"))),
                                            ast.Lit (IntLit (int_of_num 0))])
                                        (ast.Lit (IntLit (int_of_num 0)))
                                        (Ident («namespace».Short (implode (lit "k"))))),
                                    ast.Lit (IntLit (int_of_num 1))])
                                (ast.If
                                  (ast.App (Test (Compare Lt) IntT)
                                    [Ident («namespace».Short (implode (lit "k"))), ast.Lit (IntLit (int_of_num 0))])
                                  (ast.Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k")))))],
                          ast.Con (some («namespace».Short (implode (lit "::"))))
                            [ast.Con (some («namespace».Short (implode (lit "String_1"))))
                                [ast.App Opapp
                                    [ast.App Opapp
                                        [Ident («namespace».Short (implode (lit "attach_name"))),
                                          Ident («namespace».Short (implode (lit "v18")))],
                                      ast.Con (some («namespace».Short (implode (lit "Some"))))
                                        [Ident («namespace».Short (implode (lit "v15")))]]],
                              ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]),
                (ast.Pcon (some («namespace».Short (implode (lit "Op"))))
                    [ast.Pvar (implode (lit "v17")), ast.Pvar (implode (lit "v16"))],
                  ast.Con (some («namespace».Short (implode (lit "Item"))))
                    [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                      ast.Lit (StrLit (implode (lit "op"))),
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.App Opapp
                            [ast.App Opapp
                                [Ident («namespace».Short (implode (lit "clos_op_to_display"))),
                                  Ident («namespace».Short (implode (lit "v18")))],
                              Ident («namespace».Short (implode (lit "v17")))],
                          ast.App Opapp
                            [ast.App Opapp
                                [ast.App Opapp
                                    [Ident («namespace».Short (implode (lit "bvl_to_display_list"))),
                                      Ident («namespace».Short (implode (lit "v18")))],
                                  Ident («namespace».Short (implode (lit "v19")))],
                              Ident («namespace».Short (implode (lit "v16")))]]])]))),
      (implode (lit "bvl_to_display_list"), implode (lit "v3"),
        ast.Fun (implode (lit "v4"))
          (ast.Fun (implode (lit "v5"))
            (ast.Mat (Ident («namespace».Short (implode (lit "v5"))))
              [(ast.Pcon (some («namespace».Short (implode (lit "[]")))) [],
                  ast.Con (some («namespace».Short (implode (lit "[]")))) []),
                (ast.Pcon (some («namespace».Short (implode (lit "::"))))
                    [ast.Pvar (implode (lit "v2")), ast.Pvar (implode (lit "v1"))],
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.App Opapp
                        [ast.App Opapp
                            [ast.App Opapp
                                [Ident («namespace».Short (implode (lit "bvl_to_display"))),
                                  Ident («namespace».Short (implode (lit "v3")))],
                              Ident («namespace».Short (implode (lit "v4")))],
                          Ident («namespace».Short (implode (lit "v2")))],
                      ast.App Opapp
                        [ast.App Opapp
                            [ast.App Opapp
                                [Ident («namespace».Short (implode (lit "bvl_to_display_list"))),
                                  Ident («namespace».Short (implode (lit "v3")))],
                              Ident («namespace».Short (implode (lit "v4")))],
                          Ident («namespace».Short (implode (lit "v1")))]])]))),
      (implode (lit "bvl_to_display_lets"), implode (lit "v3"),
        ast.Fun (implode (lit "v4"))
          (ast.Fun (implode (lit "v5"))
            (ast.Fun (implode (lit "v6"))
              (ast.Mat (Ident («namespace».Short (implode (lit "v6"))))
                [(ast.Pcon (some («namespace».Short (implode (lit "[]")))) [],
                    ast.Con (some («namespace».Short (implode (lit "[]")))) []),
                  (ast.Pcon (some («namespace».Short (implode (lit "::"))))
                      [ast.Pvar (implode (lit "v2")), ast.Pvar (implode (lit "v1"))],
                    ast.Con (some («namespace».Short (implode (lit "::"))))
                      [ast.Con (some («namespace».Short (implode (lit "Tuple"))))
                          [ast.Con (some («namespace».Short (implode (lit "::"))))
                              [ast.App Opapp
                                  [Ident («namespace».Short (implode (lit "display_num_as_varn"))),
                                    ast.App (Arith ast.Add IntT)
                                      [Ident («namespace».Short (implode (lit "v4"))),
                                        Ident («namespace».Short (implode (lit "v5")))]],
                                ast.Con (some («namespace».Short (implode (lit "::"))))
                                  [ast.Con (some («namespace».Short (implode (lit "String_1"))))
                                      [ast.Lit (StrLit (implode (lit "<-")))],
                                    ast.Con (some («namespace».Short (implode (lit "::"))))
                                      [ast.App Opapp
                                          [ast.App Opapp
                                              [ast.App Opapp
                                                  [Ident («namespace».Short (implode (lit "bvl_to_display"))),
                                                    Ident («namespace».Short (implode (lit "v3")))],
                                                Ident («namespace».Short (implode (lit "v4")))],
                                            Ident («namespace».Short (implode (lit "v2")))],
                                        ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                        ast.App Opapp
                          [ast.App Opapp
                              [ast.App Opapp
                                  [ast.App Opapp
                                      [Ident («namespace».Short (implode (lit "bvl_to_display_lets"))),
                                        Ident («namespace».Short (implode (lit "v3")))],
                                    Ident («namespace».Short (implode (lit "v4")))],
                                ast.Let (some (implode (lit "k")))
                                  (ast.App (Arith ast.Sub IntT)
                                    [Ident («namespace».Short (implode (lit "v5"))), ast.Lit (IntLit (int_of_num 1))])
                                  (ast.If
                                    (ast.App (Test (Compare Lt) IntT)
                                      [Ident («namespace».Short (implode (lit "k"))), ast.Lit (IntLit (int_of_num 0))])
                                    (ast.Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k")))))],
                            Ident («namespace».Short (implode (lit "v1")))]])]))))]
    (implode (lit "bvl_to_display_list"))

/- HOL4: bvl_to_display_v =
  Recclosure (merge_env explorerProg_env_87 (merge_env decProg_env_4 init_env))
    [(«bvl_to_display»,«v18»,
      Fun «v19»
        (Fun «v20»
           (Mat (Var (Short «v20»))
              [(Pcon (SOME (Short «Var_1»)) [Pvar «v1»],
                Con (SOME (Short «Item»))
                  [Con (SOME (Short «None»)) []; Lit (StrLit «var»);
                   Con (SOME (Short «::»))
                     [App Opapp
                        [Var (Short «display_num_as_varn»);
                         Let (SOME «k»)
                           (App (Arith Sub IntT)
                              [Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v19»); Var (Short «v1»)])
                                 (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                                    (Var (Short «k»))); Lit (IntLit 1)])
                           (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                              (Var (Short «k»)))]; Con (SOME (Short «[]»)) []]]);
               (Pcon (SOME (Short «If_2»)) [Pvar «v4»; Pvar «v3»; Pvar «v2»],
                Con (SOME (Short «Item»))
                  [Con (SOME (Short «None»)) []; Lit (StrLit «if»);
                   Con (SOME (Short «::»))
                     [App Opapp
                        [App Opapp [App Opapp [Var (Short «bvl_to_display»); Var (Short «v18»)]; Var (Short «v19»)];
                         Var (Short «v4»)];
                      Con (SOME (Short «::»))
                        [App Opapp
                           [App Opapp [App Opapp [Var (Short «bvl_to_display»); Var (Short «v18»)]; Var (Short «v19»)];
                            Var (Short «v3»)];
                         Con (SOME (Short «::»))
                           [App Opapp
                              [App Opapp
                                 [App Opapp [Var (Short «bvl_to_display»); Var (Short «v18»)]; Var (Short «v19»)];
                               Var (Short «v2»)]; Con (SOME (Short «[]»)) []]]]]);
               (Pcon (SOME (Short «Let_1»)) [Pvar «v6»; Pvar «v5»],
                App Opapp
                  [App Opapp [Var (Short «separate_lines»); Lit (StrLit «let»)];
                   App ListAppend
                     [App Opapp
                        [App Opapp
                           [App Opapp
                              [App Opapp [Var (Short «bvl_to_display_lets»); Var (Short «v18»)]; Var (Short «v19»)];
                            Let (SOME «k»)
                              (App (Arith Sub IntT)
                                 [App Opapp [Var (Long «List» (Short «length»)); Var (Short «v6»)]; Lit (IntLit 1)])
                              (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                                 (Var (Short «k»)))]; Var (Short «v6»)];
                      Con (SOME (Short «::»))
                        [App Opapp
                           [App Opapp
                              [App Opapp [Var (Short «bvl_to_display»); Var (Short «v18»)];
                               App (Arith Add IntT)
                                 [Var (Short «v19»); App Opapp [Var (Long «List» (Short «length»)); Var (Short «v6»)]]];
                            Var (Short «v5»)]; Con (SOME (Short «[]»)) []]]]);
               (Pcon (SOME (Short «Raise_2»)) [Pvar «v7»],
                Con (SOME (Short «Item»))
                  [Con (SOME (Short «None»)) []; Lit (StrLit «raise»);
                   Con (SOME (Short «::»))
                     [App Opapp
                        [App Opapp [App Opapp [Var (Short «bvl_to_display»); Var (Short «v18»)]; Var (Short «v19»)];
                         Var (Short «v7»)]; Con (SOME (Short «[]»)) []]]);
               (Pcon (SOME (Short «Handle_1»)) [Pvar «v9»; Pvar «v8»],
                Con (SOME (Short «Item»))
                  [Con (SOME (Short «None»)) []; Lit (StrLit «handle»);
                   Con (SOME (Short «::»))
                     [App Opapp
                        [App Opapp [App Opapp [Var (Short «bvl_to_display»); Var (Short «v18»)]; Var (Short «v19»)];
                         Var (Short «v9»)];
                      Con (SOME (Short «::»))
                        [App Opapp [Var (Short «display_num_as_varn»); Var (Short «v19»)];
                         Con (SOME (Short «::»))
                           [App Opapp
                              [App Opapp
                                 [App Opapp [Var (Short «bvl_to_display»); Var (Short «v18»)];
                                  App (Arith Add IntT) [Var (Short «v19»); Lit (IntLit 1)]]; Var (Short «v8»)];
                            Con (SOME (Short «[]»)) []]]]]);
               (Pcon (SOME (Short «Tick_2»)) [Pvar «v10»],
                Con (SOME (Short «Item»))
                  [Con (SOME (Short «None»)) []; Lit (StrLit «tick»);
                   Con (SOME (Short «::»))
                     [App Opapp
                        [App Opapp [App Opapp [Var (Short «bvl_to_display»); Var (Short «v18»)]; Var (Short «v19»)];
                         Var (Short «v10»)]; Con (SOME (Short «[]»)) []]]);
               (Pcon (SOME (Short «Call_2»)) [Pvar «v13»; Pvar «v12»; Pvar «v11»],
                Con (SOME (Short «Item»))
                  [Con (SOME (Short «None»)) []; Lit (StrLit «call»);
                   Con (SOME (Short «::»))
                     [Con (SOME (Short «String_1»))
                        [App Opapp [App Opapp [Var (Short «attach_name»); Var (Short «v18»)]; Var (Short «v12»)]];
                      App Opapp
                        [App Opapp [App Opapp [Var (Short «bvl_to_display_list»); Var (Short «v18»)]; Var (Short «v19»)];
                         Var (Short «v11»)]]]);
               (Pcon (SOME (Short «Force_1»)) [Pvar «v15»; Pvar «v14»],
                Con (SOME (Short «Item»))
                  [Con (SOME (Short «None»)) []; Lit (StrLit «force»);
                   Con (SOME (Short «::»))
                     [App Opapp
                        [Var (Short «display_num_as_varn»);
                         Let (SOME «k»)
                           (App (Arith Sub IntT)
                              [Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v19»); Var (Short «v14»)])
                                 (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                                    (Var (Short «k»))); Lit (IntLit 1)])
                           (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                              (Var (Short «k»)))];
                      Con (SOME (Short «::»))
                        [Con (SOME (Short «String_1»))
                           [App Opapp
                              [App Opapp [Var (Short «attach_name»); Var (Short «v18»)];
                               Con (SOME (Short «Some»)) [Var (Short «v15»)]]]; Con (SOME (Short «[]»)) []]]]);
               (Pcon (SOME (Short «Op»)) [Pvar «v17»; Pvar «v16»],
                Con (SOME (Short «Item»))
                  [Con (SOME (Short «None»)) []; Lit (StrLit «op»);
                   Con (SOME (Short «::»))
                     [App Opapp [App Opapp [Var (Short «clos_op_to_display»); Var (Short «v18»)]; Var (Short «v17»)];
                      App Opapp
                        [App Opapp [App Opapp [Var (Short «bvl_to_display_list»); Var (Short «v18»)]; Var (Short «v19»)];
                         Var (Short «v16»)]]])])));
     («bvl_to_display_list»,«v3»,
      Fun «v4»
        (Fun «v5»
           (Mat (Var (Short «v5»))
              [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
               (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
                Con (SOME (Short «::»))
                  [App Opapp
                     [App Opapp [App Opapp [Var (Short «bvl_to_display»); Var (Short «v3»)]; Var (Short «v4»)];
                      Var (Short «v2»)];
                   App Opapp
                     [App Opapp [App Opapp [Var (Short «bvl_to_display_list»); Var (Short «v3»)]; Var (Short «v4»)];
                      Var (Short «v1»)]])])));
     («bvl_to_display_lets»,«v3»,
      Fun «v4»
        (Fun «v5»
           (Fun «v6»
              (Mat (Var (Short «v6»))
                 [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
                  (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
                   Con (SOME (Short «::»))
                     [Con (SOME (Short «Tuple»))
                        [Con (SOME (Short «::»))
                           [App Opapp
                              [Var (Short «display_num_as_varn»);
                               App (Arith Add IntT) [Var (Short «v4»); Var (Short «v5»)]];
                            Con (SOME (Short «::»))
                              [Con (SOME (Short «String_1»)) [Lit (StrLit «<-»)];
                               Con (SOME (Short «::»))
                                 [App Opapp
                                    [App Opapp
                                       [App Opapp [Var (Short «bvl_to_display»); Var (Short «v3»)]; Var (Short «v4»)];
                                     Var (Short «v2»)]; Con (SOME (Short «[]»)) []]]]];
                      App Opapp
                        [App Opapp
                           [App Opapp
                              [App Opapp [Var (Short «bvl_to_display_lets»); Var (Short «v3»)]; Var (Short «v4»)];
                            Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v5»); Lit (IntLit 1)])
                              (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                                 (Var (Short «k»)))]; Var (Short «v1»)]])]))))] «bvl_to_display» -/
def bvl_to_display_v : v :=
  Recclosure (merge_env explorerProg_env_87 (merge_env decProg_env_4 init_env))
    [(implode (lit "bvl_to_display"), implode (lit "v18"),
        ast.Fun (implode (lit "v19"))
          (ast.Fun (implode (lit "v20"))
            (ast.Mat (Ident («namespace».Short (implode (lit "v20"))))
              [(ast.Pcon (some («namespace».Short (implode (lit "Var_1")))) [ast.Pvar (implode (lit "v1"))],
                  ast.Con (some («namespace».Short (implode (lit "Item"))))
                    [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                      ast.Lit (StrLit (implode (lit "var"))),
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.App Opapp
                            [Ident («namespace».Short (implode (lit "display_num_as_varn"))),
                              ast.Let (some (implode (lit "k")))
                                (ast.App (Arith ast.Sub IntT)
                                  [ast.Let (some (implode (lit "k")))
                                      (ast.App (Arith ast.Sub IntT)
                                        [Ident («namespace».Short (implode (lit "v19"))),
                                          Ident («namespace».Short (implode (lit "v1")))])
                                      (ast.If
                                        (ast.App (Test (Compare Lt) IntT)
                                          [Ident («namespace».Short (implode (lit "k"))),
                                            ast.Lit (IntLit (int_of_num 0))])
                                        (ast.Lit (IntLit (int_of_num 0)))
                                        (Ident («namespace».Short (implode (lit "k"))))),
                                    ast.Lit (IntLit (int_of_num 1))])
                                (ast.If
                                  (ast.App (Test (Compare Lt) IntT)
                                    [Ident («namespace».Short (implode (lit "k"))), ast.Lit (IntLit (int_of_num 0))])
                                  (ast.Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k")))))],
                          ast.Con (some («namespace».Short (implode (lit "[]")))) []]]),
                (ast.Pcon (some («namespace».Short (implode (lit "If_2"))))
                    [ast.Pvar (implode (lit "v4")), ast.Pvar (implode (lit "v3")), ast.Pvar (implode (lit "v2"))],
                  ast.Con (some («namespace».Short (implode (lit "Item"))))
                    [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                      ast.Lit (StrLit (implode (lit "if"))),
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.App Opapp
                            [ast.App Opapp
                                [ast.App Opapp
                                    [Ident («namespace».Short (implode (lit "bvl_to_display"))),
                                      Ident («namespace».Short (implode (lit "v18")))],
                                  Ident («namespace».Short (implode (lit "v19")))],
                              Ident («namespace».Short (implode (lit "v4")))],
                          ast.Con (some («namespace».Short (implode (lit "::"))))
                            [ast.App Opapp
                                [ast.App Opapp
                                    [ast.App Opapp
                                        [Ident («namespace».Short (implode (lit "bvl_to_display"))),
                                          Ident («namespace».Short (implode (lit "v18")))],
                                      Ident («namespace».Short (implode (lit "v19")))],
                                  Ident («namespace».Short (implode (lit "v3")))],
                              ast.Con (some («namespace».Short (implode (lit "::"))))
                                [ast.App Opapp
                                    [ast.App Opapp
                                        [ast.App Opapp
                                            [Ident («namespace».Short (implode (lit "bvl_to_display"))),
                                              Ident («namespace».Short (implode (lit "v18")))],
                                          Ident («namespace».Short (implode (lit "v19")))],
                                      Ident («namespace».Short (implode (lit "v2")))],
                                  ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
                (ast.Pcon (some («namespace».Short (implode (lit "Let_1"))))
                    [ast.Pvar (implode (lit "v6")), ast.Pvar (implode (lit "v5"))],
                  ast.App Opapp
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "separate_lines"))),
                          ast.Lit (StrLit (implode (lit "let")))],
                      ast.App ListAppend
                        [ast.App Opapp
                            [ast.App Opapp
                                [ast.App Opapp
                                    [ast.App Opapp
                                        [Ident («namespace».Short (implode (lit "bvl_to_display_lets"))),
                                          Ident («namespace».Short (implode (lit "v18")))],
                                      Ident («namespace».Short (implode (lit "v19")))],
                                  ast.Let (some (implode (lit "k")))
                                    (ast.App (Arith ast.Sub IntT)
                                      [ast.App Opapp
                                          [Ident
                                              («namespace».Long (implode (lit "List"))
                                                («namespace».Short (implode (lit "length")))),
                                            Ident («namespace».Short (implode (lit "v6")))],
                                        ast.Lit (IntLit (int_of_num 1))])
                                    (ast.If
                                      (ast.App (Test (Compare Lt) IntT)
                                        [Ident («namespace».Short (implode (lit "k"))),
                                          ast.Lit (IntLit (int_of_num 0))])
                                      (ast.Lit (IntLit (int_of_num 0)))
                                      (Ident («namespace».Short (implode (lit "k")))))],
                              Ident («namespace».Short (implode (lit "v6")))],
                          ast.Con (some («namespace».Short (implode (lit "::"))))
                            [ast.App Opapp
                                [ast.App Opapp
                                    [ast.App Opapp
                                        [Ident («namespace».Short (implode (lit "bvl_to_display"))),
                                          Ident («namespace».Short (implode (lit "v18")))],
                                      ast.App (Arith ast.Add IntT)
                                        [Ident («namespace».Short (implode (lit "v19"))),
                                          ast.App Opapp
                                            [Ident
                                                («namespace».Long (implode (lit "List"))
                                                  («namespace».Short (implode (lit "length")))),
                                              Ident («namespace».Short (implode (lit "v6")))]]],
                                  Ident («namespace».Short (implode (lit "v5")))],
                              ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]),
                (ast.Pcon (some («namespace».Short (implode (lit "Raise_2")))) [ast.Pvar (implode (lit "v7"))],
                  ast.Con (some («namespace».Short (implode (lit "Item"))))
                    [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                      ast.Lit (StrLit (implode (lit "raise"))),
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.App Opapp
                            [ast.App Opapp
                                [ast.App Opapp
                                    [Ident («namespace».Short (implode (lit "bvl_to_display"))),
                                      Ident («namespace».Short (implode (lit "v18")))],
                                  Ident («namespace».Short (implode (lit "v19")))],
                              Ident («namespace».Short (implode (lit "v7")))],
                          ast.Con (some («namespace».Short (implode (lit "[]")))) []]]),
                (ast.Pcon (some («namespace».Short (implode (lit "Handle_1"))))
                    [ast.Pvar (implode (lit "v9")), ast.Pvar (implode (lit "v8"))],
                  ast.Con (some («namespace».Short (implode (lit "Item"))))
                    [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                      ast.Lit (StrLit (implode (lit "handle"))),
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.App Opapp
                            [ast.App Opapp
                                [ast.App Opapp
                                    [Ident («namespace».Short (implode (lit "bvl_to_display"))),
                                      Ident («namespace».Short (implode (lit "v18")))],
                                  Ident («namespace».Short (implode (lit "v19")))],
                              Ident («namespace».Short (implode (lit "v9")))],
                          ast.Con (some («namespace».Short (implode (lit "::"))))
                            [ast.App Opapp
                                [Ident («namespace».Short (implode (lit "display_num_as_varn"))),
                                  Ident («namespace».Short (implode (lit "v19")))],
                              ast.Con (some («namespace».Short (implode (lit "::"))))
                                [ast.App Opapp
                                    [ast.App Opapp
                                        [ast.App Opapp
                                            [Ident («namespace».Short (implode (lit "bvl_to_display"))),
                                              Ident («namespace».Short (implode (lit "v18")))],
                                          ast.App (Arith ast.Add IntT)
                                            [Ident («namespace».Short (implode (lit "v19"))),
                                              ast.Lit (IntLit (int_of_num 1))]],
                                      Ident («namespace».Short (implode (lit "v8")))],
                                  ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
                (ast.Pcon (some («namespace».Short (implode (lit "Tick_2")))) [ast.Pvar (implode (lit "v10"))],
                  ast.Con (some («namespace».Short (implode (lit "Item"))))
                    [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                      ast.Lit (StrLit (implode (lit "tick"))),
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.App Opapp
                            [ast.App Opapp
                                [ast.App Opapp
                                    [Ident («namespace».Short (implode (lit "bvl_to_display"))),
                                      Ident («namespace».Short (implode (lit "v18")))],
                                  Ident («namespace».Short (implode (lit "v19")))],
                              Ident («namespace».Short (implode (lit "v10")))],
                          ast.Con (some («namespace».Short (implode (lit "[]")))) []]]),
                (ast.Pcon (some («namespace».Short (implode (lit "Call_2"))))
                    [ast.Pvar (implode (lit "v13")), ast.Pvar (implode (lit "v12")), ast.Pvar (implode (lit "v11"))],
                  ast.Con (some («namespace».Short (implode (lit "Item"))))
                    [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                      ast.Lit (StrLit (implode (lit "call"))),
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.Con (some («namespace».Short (implode (lit "String_1"))))
                            [ast.App Opapp
                                [ast.App Opapp
                                    [Ident («namespace».Short (implode (lit "attach_name"))),
                                      Ident («namespace».Short (implode (lit "v18")))],
                                  Ident («namespace».Short (implode (lit "v12")))]],
                          ast.App Opapp
                            [ast.App Opapp
                                [ast.App Opapp
                                    [Ident («namespace».Short (implode (lit "bvl_to_display_list"))),
                                      Ident («namespace».Short (implode (lit "v18")))],
                                  Ident («namespace».Short (implode (lit "v19")))],
                              Ident («namespace».Short (implode (lit "v11")))]]]),
                (ast.Pcon (some («namespace».Short (implode (lit "Force_1"))))
                    [ast.Pvar (implode (lit "v15")), ast.Pvar (implode (lit "v14"))],
                  ast.Con (some («namespace».Short (implode (lit "Item"))))
                    [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                      ast.Lit (StrLit (implode (lit "force"))),
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.App Opapp
                            [Ident («namespace».Short (implode (lit "display_num_as_varn"))),
                              ast.Let (some (implode (lit "k")))
                                (ast.App (Arith ast.Sub IntT)
                                  [ast.Let (some (implode (lit "k")))
                                      (ast.App (Arith ast.Sub IntT)
                                        [Ident («namespace».Short (implode (lit "v19"))),
                                          Ident («namespace».Short (implode (lit "v14")))])
                                      (ast.If
                                        (ast.App (Test (Compare Lt) IntT)
                                          [Ident («namespace».Short (implode (lit "k"))),
                                            ast.Lit (IntLit (int_of_num 0))])
                                        (ast.Lit (IntLit (int_of_num 0)))
                                        (Ident («namespace».Short (implode (lit "k"))))),
                                    ast.Lit (IntLit (int_of_num 1))])
                                (ast.If
                                  (ast.App (Test (Compare Lt) IntT)
                                    [Ident («namespace».Short (implode (lit "k"))), ast.Lit (IntLit (int_of_num 0))])
                                  (ast.Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k")))))],
                          ast.Con (some («namespace».Short (implode (lit "::"))))
                            [ast.Con (some («namespace».Short (implode (lit "String_1"))))
                                [ast.App Opapp
                                    [ast.App Opapp
                                        [Ident («namespace».Short (implode (lit "attach_name"))),
                                          Ident («namespace».Short (implode (lit "v18")))],
                                      ast.Con (some («namespace».Short (implode (lit "Some"))))
                                        [Ident («namespace».Short (implode (lit "v15")))]]],
                              ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]),
                (ast.Pcon (some («namespace».Short (implode (lit "Op"))))
                    [ast.Pvar (implode (lit "v17")), ast.Pvar (implode (lit "v16"))],
                  ast.Con (some («namespace».Short (implode (lit "Item"))))
                    [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                      ast.Lit (StrLit (implode (lit "op"))),
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.App Opapp
                            [ast.App Opapp
                                [Ident («namespace».Short (implode (lit "clos_op_to_display"))),
                                  Ident («namespace».Short (implode (lit "v18")))],
                              Ident («namespace».Short (implode (lit "v17")))],
                          ast.App Opapp
                            [ast.App Opapp
                                [ast.App Opapp
                                    [Ident («namespace».Short (implode (lit "bvl_to_display_list"))),
                                      Ident («namespace».Short (implode (lit "v18")))],
                                  Ident («namespace».Short (implode (lit "v19")))],
                              Ident («namespace».Short (implode (lit "v16")))]]])]))),
      (implode (lit "bvl_to_display_list"), implode (lit "v3"),
        ast.Fun (implode (lit "v4"))
          (ast.Fun (implode (lit "v5"))
            (ast.Mat (Ident («namespace».Short (implode (lit "v5"))))
              [(ast.Pcon (some («namespace».Short (implode (lit "[]")))) [],
                  ast.Con (some («namespace».Short (implode (lit "[]")))) []),
                (ast.Pcon (some («namespace».Short (implode (lit "::"))))
                    [ast.Pvar (implode (lit "v2")), ast.Pvar (implode (lit "v1"))],
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.App Opapp
                        [ast.App Opapp
                            [ast.App Opapp
                                [Ident («namespace».Short (implode (lit "bvl_to_display"))),
                                  Ident («namespace».Short (implode (lit "v3")))],
                              Ident («namespace».Short (implode (lit "v4")))],
                          Ident («namespace».Short (implode (lit "v2")))],
                      ast.App Opapp
                        [ast.App Opapp
                            [ast.App Opapp
                                [Ident («namespace».Short (implode (lit "bvl_to_display_list"))),
                                  Ident («namespace».Short (implode (lit "v3")))],
                              Ident («namespace».Short (implode (lit "v4")))],
                          Ident («namespace».Short (implode (lit "v1")))]])]))),
      (implode (lit "bvl_to_display_lets"), implode (lit "v3"),
        ast.Fun (implode (lit "v4"))
          (ast.Fun (implode (lit "v5"))
            (ast.Fun (implode (lit "v6"))
              (ast.Mat (Ident («namespace».Short (implode (lit "v6"))))
                [(ast.Pcon (some («namespace».Short (implode (lit "[]")))) [],
                    ast.Con (some («namespace».Short (implode (lit "[]")))) []),
                  (ast.Pcon (some («namespace».Short (implode (lit "::"))))
                      [ast.Pvar (implode (lit "v2")), ast.Pvar (implode (lit "v1"))],
                    ast.Con (some («namespace».Short (implode (lit "::"))))
                      [ast.Con (some («namespace».Short (implode (lit "Tuple"))))
                          [ast.Con (some («namespace».Short (implode (lit "::"))))
                              [ast.App Opapp
                                  [Ident («namespace».Short (implode (lit "display_num_as_varn"))),
                                    ast.App (Arith ast.Add IntT)
                                      [Ident («namespace».Short (implode (lit "v4"))),
                                        Ident («namespace».Short (implode (lit "v5")))]],
                                ast.Con (some («namespace».Short (implode (lit "::"))))
                                  [ast.Con (some («namespace».Short (implode (lit "String_1"))))
                                      [ast.Lit (StrLit (implode (lit "<-")))],
                                    ast.Con (some («namespace».Short (implode (lit "::"))))
                                      [ast.App Opapp
                                          [ast.App Opapp
                                              [ast.App Opapp
                                                  [Ident («namespace».Short (implode (lit "bvl_to_display"))),
                                                    Ident («namespace».Short (implode (lit "v3")))],
                                                Ident («namespace».Short (implode (lit "v4")))],
                                            Ident («namespace».Short (implode (lit "v2")))],
                                        ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                        ast.App Opapp
                          [ast.App Opapp
                              [ast.App Opapp
                                  [ast.App Opapp
                                      [Ident («namespace».Short (implode (lit "bvl_to_display_lets"))),
                                        Ident («namespace».Short (implode (lit "v3")))],
                                    Ident («namespace».Short (implode (lit "v4")))],
                                ast.Let (some (implode (lit "k")))
                                  (ast.App (Arith ast.Sub IntT)
                                    [Ident («namespace».Short (implode (lit "v5"))), ast.Lit (IntLit (int_of_num 1))])
                                  (ast.If
                                    (ast.App (Test (Compare Lt) IntT)
                                      [Ident («namespace».Short (implode (lit "k"))), ast.Lit (IntLit (int_of_num 0))])
                                    (ast.Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k")))))],
                            Ident («namespace».Short (implode (lit "v1")))]])]))))]
    (implode (lit "bvl_to_display"))

/- HOL4: explorerProg_env_88 =
  write «bvl_to_display» bvl_to_display_v
    (write «bvl_to_display_list» bvl_to_display_list_v
       (write «bvl_to_display_lets» bvl_to_display_lets_v explorerProg_env_87)) -/
def explorerProg_env_88 : sem_env v :=
  write (implode (lit "bvl_to_display")) bvl_to_display_v
    (write (implode (lit "bvl_to_display_list")) bvl_to_display_list_v
      (write (implode (lit "bvl_to_display_lets")) bvl_to_display_lets_v explorerProg_env_87))

/- HOL4: bvl_fun_to_display_v =
  Closure (merge_env explorerProg_env_88 (merge_env decProg_env_4 init_env)) «v7»
    (Fun «v8»
       (Mat (Var (Short «v8»))
          [(Pcon NONE [Pvar «v6»; Pvar «v5»],
            Mat (Var (Short «v5»))
              [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                Mat (Var (Short «v3»))
                  [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                    Con (SOME (Short «Tuple»))
                      [Con (SOME (Short «::»))
                         [Con (SOME (Short «String_1»)) [Lit (StrLit «func»)];
                          Con (SOME (Short «::»))
                            [Con (SOME (Short «String_1»))
                               [App Opapp
                                  [App Opapp [Var (Short «attach_name»); Var (Short «v7»)];
                                   Con (SOME (Short «Some»)) [Var (Short «v6»)]]];
                             Con (SOME (Short «::»))
                               [Con (SOME (Short «Tuple»))
                                  [App Opapp
                                     [Var (Long «List» (Short «rev»));
                                      App Opapp
                                        [App Opapp
                                           [Var (Long «List» (Short «genlist»)); Var (Short «display_num_as_varn»)];
                                         Var (Short «v4»)]]];
                                Con (SOME (Short «::»))
                                  [App Opapp
                                     [App Opapp
                                        [App Opapp [Var (Short «bvl_to_display»); Var (Short «v7»)]; Var (Short «v4»)];
                                      Var (Short «v2»)]; Con (SOME (Short «[]»)) []]]]]])])])])) -/
def bvl_fun_to_display_v : v :=
  Closure (merge_env explorerProg_env_88 (merge_env decProg_env_4 init_env)) (implode (lit "v7"))
    (ast.Fun (implode (lit "v8"))
      (ast.Mat (Ident («namespace».Short (implode (lit "v8"))))
        [(ast.Pcon none [ast.Pvar (implode (lit "v6")), ast.Pvar (implode (lit "v5"))],
            ast.Mat (Ident («namespace».Short (implode (lit "v5"))))
              [(ast.Pcon none [ast.Pvar (implode (lit "v4")), ast.Pvar (implode (lit "v3"))],
                  ast.Mat (Ident («namespace».Short (implode (lit "v3"))))
                    [(ast.Pcon none [ast.Pvar (implode (lit "v2")), ast.Pvar (implode (lit "v1"))],
                        ast.Con (some («namespace».Short (implode (lit "Tuple"))))
                          [ast.Con (some («namespace».Short (implode (lit "::"))))
                              [ast.Con (some («namespace».Short (implode (lit "String_1"))))
                                  [ast.Lit (StrLit (implode (lit "func")))],
                                ast.Con (some («namespace».Short (implode (lit "::"))))
                                  [ast.Con (some («namespace».Short (implode (lit "String_1"))))
                                      [ast.App Opapp
                                          [ast.App Opapp
                                              [Ident («namespace».Short (implode (lit "attach_name"))),
                                                Ident («namespace».Short (implode (lit "v7")))],
                                            ast.Con (some («namespace».Short (implode (lit "Some"))))
                                              [Ident («namespace».Short (implode (lit "v6")))]]],
                                    ast.Con (some («namespace».Short (implode (lit "::"))))
                                      [ast.Con (some («namespace».Short (implode (lit "Tuple"))))
                                          [ast.App Opapp
                                              [Ident
                                                  («namespace».Long (implode (lit "List"))
                                                    («namespace».Short (implode (lit "rev")))),
                                                ast.App Opapp
                                                  [ast.App Opapp
                                                      [Ident
                                                          («namespace».Long (implode (lit "List"))
                                                            («namespace».Short (implode (lit "genlist")))),
                                                        Ident
                                                          («namespace».Short (implode (lit "display_num_as_varn")))],
                                                    Ident («namespace».Short (implode (lit "v4")))]]],
                                        ast.Con (some («namespace».Short (implode (lit "::"))))
                                          [ast.App Opapp
                                              [ast.App Opapp
                                                  [ast.App Opapp
                                                      [Ident («namespace».Short (implode (lit "bvl_to_display"))),
                                                        Ident («namespace».Short (implode (lit "v7")))],
                                                    Ident («namespace».Short (implode (lit "v4")))],
                                                Ident («namespace».Short (implode (lit "v2")))],
                                            ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]]])])])]))

/- HOL4: explorerProg_env_89 = write «bvl_fun_to_display» bvl_fun_to_display_v explorerProg_env_88 -/
def explorerProg_env_89 : sem_env v :=
  write (implode (lit "bvl_fun_to_display")) bvl_fun_to_display_v explorerProg_env_88

/- HOL4: bvl_to_strs_v =
  Closure (merge_env explorerProg_env_89 (merge_env decProg_env_4 init_env)) «v11»
    (Let (SOME «v1»)
       (App Opapp
          [Var (Short «sptree_fromalist»);
           App Opapp
             [App Opapp
                [Var (Long «List» (Short «map»));
                 Fun «v10»
                   (Mat (Var (Short «v10»))
                      [(Pcon NONE [Pvar «v9»; Pvar «v8»],
                        Mat (Var (Short «v8»))
                          [(Pcon NONE [Pvar «v7»; Pvar «v6»],
                            Mat (Var (Short «v6»))
                              [(Pcon NONE [Pvar «v5»; Pvar «v4»],
                                Con NONE
                                  [Var (Short «v9»);
                                   Mat (Var (Short «v4»))
                                     [(Pcon (SOME (Short «Metadata»)) [Pvar «v3»; Pvar «v2»],Var (Short «v3»))]])])])])];
              Var (Short «v11»)]])
       (App Opapp
          [App Opapp
             [Var (Short «map_to_append»);
              App Opapp
                [App Opapp
                   [Var (Short «o»); App Opapp [Var (Long «Sexp» (Short «str_tree_to_strings»)); Lit (StrLit «\n\n»)]];
                 App Opapp
                   [App Opapp [Var (Short «o»); Var (Short «display_to_str_tree»)];
                    App Opapp [Var (Short «bvl_fun_to_display»); Var (Short «v1»)]]]]; Var (Short «v11»)])) -/
def bvl_to_strs_v : v :=
  Closure (merge_env explorerProg_env_89 (merge_env decProg_env_4 init_env)) (implode (lit "v11"))
    (ast.Let (some (implode (lit "v1")))
      (ast.App Opapp
        [Ident («namespace».Short (implode (lit "sptree_fromalist"))),
          ast.App Opapp
            [ast.App Opapp
                [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                  ast.Fun (implode (lit "v10"))
                    (ast.Mat (Ident («namespace».Short (implode (lit "v10"))))
                      [(ast.Pcon none [ast.Pvar (implode (lit "v9")), ast.Pvar (implode (lit "v8"))],
                          ast.Mat (Ident («namespace».Short (implode (lit "v8"))))
                            [(ast.Pcon none [ast.Pvar (implode (lit "v7")), ast.Pvar (implode (lit "v6"))],
                                ast.Mat (Ident («namespace».Short (implode (lit "v6"))))
                                  [(ast.Pcon none [ast.Pvar (implode (lit "v5")), ast.Pvar (implode (lit "v4"))],
                                      ast.Con none
                                        [Ident («namespace».Short (implode (lit "v9"))),
                                          ast.Mat (Ident («namespace».Short (implode (lit "v4"))))
                                            [(ast.Pcon (some («namespace».Short (implode (lit "Metadata"))))
                                                  [ast.Pvar (implode (lit "v3")), ast.Pvar (implode (lit "v2"))],
                                                Ident («namespace».Short (implode (lit "v3"))))]])])])])],
              Ident («namespace».Short (implode (lit "v11")))]])
      (ast.App Opapp
        [ast.App Opapp
            [Ident («namespace».Short (implode (lit "map_to_append"))),
              ast.App Opapp
                [ast.App Opapp
                    [Ident («namespace».Short (implode (lit "o"))),
                      ast.App Opapp
                        [Ident
                            («namespace».Long (implode (lit "Sexp"))
                              («namespace».Short (implode (lit "str_tree_to_strings")))),
                          ast.Lit (StrLit (implode (lit "\n\n")))]],
                  ast.App Opapp
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "o"))),
                          Ident («namespace».Short (implode (lit "display_to_str_tree")))],
                      ast.App Opapp
                        [Ident («namespace».Short (implode (lit "bvl_fun_to_display"))),
                          Ident («namespace».Short (implode (lit "v1")))]]]],
          Ident («namespace».Short (implode (lit "v11")))]))

/- HOL4: explorerProg_env_90 = write «bvl_to_strs» bvl_to_strs_v explorerProg_env_89 -/
def explorerProg_env_90 : sem_env v := write (implode (lit "bvl_to_strs")) bvl_to_strs_v explorerProg_env_89

/- HOL4: explorerProg_env_91 =
  write_cons «Return_2» (1,TypeStamp «Return_2» 99 9)
    (write_cons «Letcall» (5,TypeStamp «Letcall» 99 8)
       (write_cons «Op_1» (2,TypeStamp «Op_1» 99 7)
          (write_cons «Force_2» (2,TypeStamp «Force_2» 99 6)
             (write_cons «Call_3» (4,TypeStamp «Call_3» 99 5)
                (write_cons «Tick_3» (1,TypeStamp «Tick_3» 99 4)
                   (write_cons «Raise_3» (1,TypeStamp «Raise_3» 99 3)
                      (write_cons «Let_2» (2,TypeStamp «Let_2» 99 2)
                         (write_cons «If_3» (3,TypeStamp «If_3» 99 1)
                            (write_cons «Var_2» (1,TypeStamp «Var_2» 99 0) explorerProg_env_90))))))))) -/
def explorerProg_env_91 : sem_env v :=
  write_cons (implode (lit "Return_2")) (1, TypeStamp (implode (lit "Return_2")) 99 9)
    (write_cons (implode (lit "Letcall")) (5, TypeStamp (implode (lit "Letcall")) 99 8)
      (write_cons (implode (lit "Op_1")) (2, TypeStamp (implode (lit "Op_1")) 99 7)
        (write_cons (implode (lit "Force_2")) (2, TypeStamp (implode (lit "Force_2")) 99 6)
          (write_cons (implode (lit "Call_3")) (4, TypeStamp (implode (lit "Call_3")) 99 5)
            (write_cons (implode (lit "Tick_3")) (1, TypeStamp (implode (lit "Tick_3")) 99 4)
              (write_cons (implode (lit "Raise_3")) (1, TypeStamp (implode (lit "Raise_3")) 99 3)
                (write_cons (implode (lit "Let_2")) (2, TypeStamp (implode (lit "Let_2")) 99 2)
                  (write_cons (implode (lit "If_3")) (3, TypeStamp (implode (lit "If_3")) 99 1)
                    (write_cons (implode (lit "Var_2")) (1, TypeStamp (implode (lit "Var_2")) 99 0)
                      explorerProg_env_90)))))))))

/- HOL4: bvi_to_display_lets_v =
  Recclosure (merge_env explorerProg_env_91 (merge_env decProg_env_4 init_env))
    [(«bvi_to_display»,«v25»,
      Fun «v26»
        (Fun «v27»
           (Mat (Var (Short «v27»))
              [(Pcon (SOME (Short «Var_2»)) [Pvar «v1»],
                Con (SOME (Short «Item»))
                  [Con (SOME (Short «None»)) []; Lit (StrLit «var»);
                   Con (SOME (Short «::»))
                     [App Opapp
                        [Var (Short «display_num_as_varn»);
                         Let (SOME «k»)
                           (App (Arith Sub IntT)
                              [Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v26»); Var (Short «v1»)])
                                 (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                                    (Var (Short «k»))); Lit (IntLit 1)])
                           (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                              (Var (Short «k»)))]; Con (SOME (Short «[]»)) []]]);
               (Pcon (SOME (Short «If_3»)) [Pvar «v4»; Pvar «v3»; Pvar «v2»],
                Con (SOME (Short «Item»))
                  [Con (SOME (Short «None»)) []; Lit (StrLit «if»);
                   Con (SOME (Short «::»))
                     [App Opapp
                        [App Opapp [App Opapp [Var (Short «bvi_to_display»); Var (Short «v25»)]; Var (Short «v26»)];
                         Var (Short «v4»)];
                      Con (SOME (Short «::»))
                        [App Opapp
                           [App Opapp [App Opapp [Var (Short «bvi_to_display»); Var (Short «v25»)]; Var (Short «v26»)];
                            Var (Short «v3»)];
                         Con (SOME (Short «::»))
                           [App Opapp
                              [App Opapp
                                 [App Opapp [Var (Short «bvi_to_display»); Var (Short «v25»)]; Var (Short «v26»)];
                               Var (Short «v2»)]; Con (SOME (Short «[]»)) []]]]]);
               (Pcon (SOME (Short «Let_2»)) [Pvar «v6»; Pvar «v5»],
                App Opapp
                  [App Opapp [Var (Short «separate_lines»); Lit (StrLit «let»)];
                   App ListAppend
                     [App Opapp
                        [App Opapp
                           [App Opapp
                              [App Opapp [Var (Short «bvi_to_display_lets»); Var (Short «v25»)]; Var (Short «v26»)];
                            Let (SOME «k»)
                              (App (Arith Sub IntT)
                                 [App Opapp [Var (Long «List» (Short «length»)); Var (Short «v6»)]; Lit (IntLit 1)])
                              (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                                 (Var (Short «k»)))]; Var (Short «v6»)];
                      Con (SOME (Short «::»))
                        [App Opapp
                           [App Opapp
                              [App Opapp [Var (Short «bvi_to_display»); Var (Short «v25»)];
                               App (Arith Add IntT)
                                 [Var (Short «v26»); App Opapp [Var (Long «List» (Short «length»)); Var (Short «v6»)]]];
                            Var (Short «v5»)]; Con (SOME (Short «[]»)) []]]]);
               (Pcon (SOME (Short «Raise_3»)) [Pvar «v7»],
                Con (SOME (Short «Item»))
                  [Con (SOME (Short «None»)) []; Lit (StrLit «raise»);
                   Con (SOME (Short «::»))
                     [App Opapp
                        [App Opapp [App Opapp [Var (Short «bvi_to_display»); Var (Short «v25»)]; Var (Short «v26»)];
                         Var (Short «v7»)]; Con (SOME (Short «[]»)) []]]);
               (Pcon (SOME (Short «Tick_3»)) [Pvar «v8»],
                Con (SOME (Short «Item»))
                  [Con (SOME (Short «None»)) []; Lit (StrLit «tick»);
                   Con (SOME (Short «::»))
                     [App Opapp
                        [App Opapp [App Opapp [Var (Short «bvi_to_display»); Var (Short «v25»)]; Var (Short «v26»)];
                         Var (Short «v8»)]; Con (SOME (Short «[]»)) []]]);
               (Pcon (SOME (Short «Call_3»)) [Pvar «v13»; Pvar «v12»; Pvar «v11»; Pvar «v10»],
                Con (SOME (Short «Item»))
                  [Con (SOME (Short «None»)) []; Lit (StrLit «call»);
                   App ListAppend
                     [Con (SOME (Short «::»))
                        [Con (SOME (Short «String_1»))
                           [App Opapp [App Opapp [Var (Short «attach_name»); Var (Short «v25»)]; Var (Short «v12»)]];
                         App Opapp
                           [App Opapp
                              [App Opapp [Var (Short «bvi_to_display_list»); Var (Short «v25»)]; Var (Short «v26»)];
                            Var (Short «v11»)]];
                      Mat (Var (Short «v10»))
                        [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «[]»)) []);
                         (Pcon (SOME (Short «Some»)) [Pvar «v9»],
                          Con (SOME (Short «::»))
                            [Con (SOME (Short «Item»))
                               [Con (SOME (Short «None»)) []; Lit (StrLit «handler»);
                                Con (SOME (Short «::»))
                                  [App Opapp [Var (Short «display_num_as_varn»); Var (Short «v26»)];
                                   Con (SOME (Short «::»))
                                     [App Opapp [Var (Short «empty_item»); Lit (StrLit «->»)];
                                      Con (SOME (Short «::»))
                                        [App Opapp
                                           [App Opapp
                                              [App Opapp [Var (Short «bvi_to_display»); Var (Short «v25»)];
                                               App (Arith Add IntT) [Var (Short «v26»); Lit (IntLit 1)]];
                                            Var (Short «v9»)]; Con (SOME (Short «[]»)) []]]]];
                             Con (SOME (Short «[]»)) []])]]]);
               (Pcon (SOME (Short «Force_2»)) [Pvar «v15»; Pvar «v14»],
                Con (SOME (Short «Item»))
                  [Con (SOME (Short «None»)) []; Lit (StrLit «force»);
                   Con (SOME (Short «::»))
                     [App Opapp
                        [Var (Short «display_num_as_varn»);
                         Let (SOME «k»)
                           (App (Arith Sub IntT)
                              [Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v26»); Var (Short «v14»)])
                                 (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                                    (Var (Short «k»))); Lit (IntLit 1)])
                           (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                              (Var (Short «k»)))];
                      Con (SOME (Short «::»))
                        [Con (SOME (Short «String_1»))
                           [App Opapp
                              [App Opapp [Var (Short «attach_name»); Var (Short «v25»)];
                               Con (SOME (Short «Some»)) [Var (Short «v15»)]]]; Con (SOME (Short «[]»)) []]]]);
               (Pcon (SOME (Short «Op_1»)) [Pvar «v17»; Pvar «v16»],
                Con (SOME (Short «Item»))
                  [Con (SOME (Short «None»)) []; Lit (StrLit «op»);
                   Con (SOME (Short «::»))
                     [App Opapp [App Opapp [Var (Short «clos_op_to_display»); Var (Short «v25»)]; Var (Short «v17»)];
                      App Opapp
                        [App Opapp [App Opapp [Var (Short «bvi_to_display_list»); Var (Short «v25»)]; Var (Short «v26»)];
                         Var (Short «v16»)]]]);
               (Pcon (SOME (Short «Letcall»)) [Pvar «v23»; Pvar «v22»; Pvar «v21»; Pvar «v20»; Pvar «v19»],
                App Opapp
                  [App Opapp [Var (Short «separate_lines»); Lit (StrLit «letcall»)];
                   Con (SOME (Short «::»))
                     [Con (SOME (Short «Item»))
                        [Con (SOME (Short «None»)) []; Lit (StrLit «call»);
                         Con (SOME (Short «::»))
                           [Con (SOME (Short «String_1»))
                              [App Opapp
                                 [App Opapp [Var (Short «attach_name»); Var (Short «v25»)];
                                  Con (SOME (Short «Some»)) [Var (Short «v21»)]]];
                            App Opapp
                              [App Opapp
                                 [App Opapp [Var (Short «bvi_to_display_list»); Var (Short «v25»)]; Var (Short «v26»)];
                               Var (Short «v20»)]]];
                      Con (SOME (Short «::»))
                        [Con (SOME (Short «Tuple»))
                           [App Opapp
                              [Var (Long «List» (Short «rev»));
                               App Opapp
                                 [App Opapp
                                    [Var (Long «List» (Short «genlist»));
                                     Fun «v18»
                                       (App Opapp
                                          [Var (Short «display_num_as_varn»);
                                           App (Arith Add IntT) [Var (Short «v26»); Var (Short «v18»)]])];
                                  Var (Short «v23»)]]];
                         Con (SOME (Short «::»))
                           [App Opapp
                              [App Opapp
                                 [App Opapp [Var (Short «bvi_to_display»); Var (Short «v25»)];
                                  App (Arith Add IntT) [Var (Short «v26»); Var (Short «v23»)]]; Var (Short «v19»)];
                            Con (SOME (Short «[]»)) []]]]]);
               (Pcon (SOME (Short «Return_2»)) [Pvar «v24»],
                Con (SOME (Short «Item»))
                  [Con (SOME (Short «None»)) []; Lit (StrLit «return»);
                   App Opapp
                     [App Opapp [App Opapp [Var (Short «bvi_to_display_list»); Var (Short «v25»)]; Var (Short «v26»)];
                      Var (Short «v24»)]])])));
     («bvi_to_display_list»,«v3»,
      Fun «v4»
        (Fun «v5»
           (Mat (Var (Short «v5»))
              [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
               (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
                Con (SOME (Short «::»))
                  [App Opapp
                     [App Opapp [App Opapp [Var (Short «bvi_to_display»); Var (Short «v3»)]; Var (Short «v4»)];
                      Var (Short «v2»)];
                   App Opapp
                     [App Opapp [App Opapp [Var (Short «bvi_to_display_list»); Var (Short «v3»)]; Var (Short «v4»)];
                      Var (Short «v1»)]])])));
     («bvi_to_display_lets»,«v3»,
      Fun «v4»
        (Fun «v5»
           (Fun «v6»
              (Mat (Var (Short «v6»))
                 [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
                  (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
                   Con (SOME (Short «::»))
                     [Con (SOME (Short «Tuple»))
                        [Con (SOME (Short «::»))
                           [App Opapp
                              [Var (Short «display_num_as_varn»);
                               App (Arith Add IntT) [Var (Short «v4»); Var (Short «v5»)]];
                            Con (SOME (Short «::»))
                              [Con (SOME (Short «String_1»)) [Lit (StrLit «<-»)];
                               Con (SOME (Short «::»))
                                 [App Opapp
                                    [App Opapp
                                       [App Opapp [Var (Short «bvi_to_display»); Var (Short «v3»)]; Var (Short «v4»)];
                                     Var (Short «v2»)]; Con (SOME (Short «[]»)) []]]]];
                      App Opapp
                        [App Opapp
                           [App Opapp
                              [App Opapp [Var (Short «bvi_to_display_lets»); Var (Short «v3»)]; Var (Short «v4»)];
                            Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v5»); Lit (IntLit 1)])
                              (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                                 (Var (Short «k»)))]; Var (Short «v1»)]])]))))] «bvi_to_display_lets» -/
def bvi_to_display_lets_v : v :=
  Recclosure (merge_env explorerProg_env_91 (merge_env decProg_env_4 init_env))
    [(implode (lit "bvi_to_display"), implode (lit "v25"),
        ast.Fun (implode (lit "v26"))
          (ast.Fun (implode (lit "v27"))
            (ast.Mat (Ident («namespace».Short (implode (lit "v27"))))
              [(ast.Pcon (some («namespace».Short (implode (lit "Var_2")))) [ast.Pvar (implode (lit "v1"))],
                  ast.Con (some («namespace».Short (implode (lit "Item"))))
                    [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                      ast.Lit (StrLit (implode (lit "var"))),
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.App Opapp
                            [Ident («namespace».Short (implode (lit "display_num_as_varn"))),
                              ast.Let (some (implode (lit "k")))
                                (ast.App (Arith ast.Sub IntT)
                                  [ast.Let (some (implode (lit "k")))
                                      (ast.App (Arith ast.Sub IntT)
                                        [Ident («namespace».Short (implode (lit "v26"))),
                                          Ident («namespace».Short (implode (lit "v1")))])
                                      (ast.If
                                        (ast.App (Test (Compare Lt) IntT)
                                          [Ident («namespace».Short (implode (lit "k"))),
                                            ast.Lit (IntLit (int_of_num 0))])
                                        (ast.Lit (IntLit (int_of_num 0)))
                                        (Ident («namespace».Short (implode (lit "k"))))),
                                    ast.Lit (IntLit (int_of_num 1))])
                                (ast.If
                                  (ast.App (Test (Compare Lt) IntT)
                                    [Ident («namespace».Short (implode (lit "k"))), ast.Lit (IntLit (int_of_num 0))])
                                  (ast.Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k")))))],
                          ast.Con (some («namespace».Short (implode (lit "[]")))) []]]),
                (ast.Pcon (some («namespace».Short (implode (lit "If_3"))))
                    [ast.Pvar (implode (lit "v4")), ast.Pvar (implode (lit "v3")), ast.Pvar (implode (lit "v2"))],
                  ast.Con (some («namespace».Short (implode (lit "Item"))))
                    [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                      ast.Lit (StrLit (implode (lit "if"))),
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.App Opapp
                            [ast.App Opapp
                                [ast.App Opapp
                                    [Ident («namespace».Short (implode (lit "bvi_to_display"))),
                                      Ident («namespace».Short (implode (lit "v25")))],
                                  Ident («namespace».Short (implode (lit "v26")))],
                              Ident («namespace».Short (implode (lit "v4")))],
                          ast.Con (some («namespace».Short (implode (lit "::"))))
                            [ast.App Opapp
                                [ast.App Opapp
                                    [ast.App Opapp
                                        [Ident («namespace».Short (implode (lit "bvi_to_display"))),
                                          Ident («namespace».Short (implode (lit "v25")))],
                                      Ident («namespace».Short (implode (lit "v26")))],
                                  Ident («namespace».Short (implode (lit "v3")))],
                              ast.Con (some («namespace».Short (implode (lit "::"))))
                                [ast.App Opapp
                                    [ast.App Opapp
                                        [ast.App Opapp
                                            [Ident («namespace».Short (implode (lit "bvi_to_display"))),
                                              Ident («namespace».Short (implode (lit "v25")))],
                                          Ident («namespace».Short (implode (lit "v26")))],
                                      Ident («namespace».Short (implode (lit "v2")))],
                                  ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
                (ast.Pcon (some («namespace».Short (implode (lit "Let_2"))))
                    [ast.Pvar (implode (lit "v6")), ast.Pvar (implode (lit "v5"))],
                  ast.App Opapp
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "separate_lines"))),
                          ast.Lit (StrLit (implode (lit "let")))],
                      ast.App ListAppend
                        [ast.App Opapp
                            [ast.App Opapp
                                [ast.App Opapp
                                    [ast.App Opapp
                                        [Ident («namespace».Short (implode (lit "bvi_to_display_lets"))),
                                          Ident («namespace».Short (implode (lit "v25")))],
                                      Ident («namespace».Short (implode (lit "v26")))],
                                  ast.Let (some (implode (lit "k")))
                                    (ast.App (Arith ast.Sub IntT)
                                      [ast.App Opapp
                                          [Ident
                                              («namespace».Long (implode (lit "List"))
                                                («namespace».Short (implode (lit "length")))),
                                            Ident («namespace».Short (implode (lit "v6")))],
                                        ast.Lit (IntLit (int_of_num 1))])
                                    (ast.If
                                      (ast.App (Test (Compare Lt) IntT)
                                        [Ident («namespace».Short (implode (lit "k"))),
                                          ast.Lit (IntLit (int_of_num 0))])
                                      (ast.Lit (IntLit (int_of_num 0)))
                                      (Ident («namespace».Short (implode (lit "k")))))],
                              Ident («namespace».Short (implode (lit "v6")))],
                          ast.Con (some («namespace».Short (implode (lit "::"))))
                            [ast.App Opapp
                                [ast.App Opapp
                                    [ast.App Opapp
                                        [Ident («namespace».Short (implode (lit "bvi_to_display"))),
                                          Ident («namespace».Short (implode (lit "v25")))],
                                      ast.App (Arith ast.Add IntT)
                                        [Ident («namespace».Short (implode (lit "v26"))),
                                          ast.App Opapp
                                            [Ident
                                                («namespace».Long (implode (lit "List"))
                                                  («namespace».Short (implode (lit "length")))),
                                              Ident («namespace».Short (implode (lit "v6")))]]],
                                  Ident («namespace».Short (implode (lit "v5")))],
                              ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]),
                (ast.Pcon (some («namespace».Short (implode (lit "Raise_3")))) [ast.Pvar (implode (lit "v7"))],
                  ast.Con (some («namespace».Short (implode (lit "Item"))))
                    [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                      ast.Lit (StrLit (implode (lit "raise"))),
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.App Opapp
                            [ast.App Opapp
                                [ast.App Opapp
                                    [Ident («namespace».Short (implode (lit "bvi_to_display"))),
                                      Ident («namespace».Short (implode (lit "v25")))],
                                  Ident («namespace».Short (implode (lit "v26")))],
                              Ident («namespace».Short (implode (lit "v7")))],
                          ast.Con (some («namespace».Short (implode (lit "[]")))) []]]),
                (ast.Pcon (some («namespace».Short (implode (lit "Tick_3")))) [ast.Pvar (implode (lit "v8"))],
                  ast.Con (some («namespace».Short (implode (lit "Item"))))
                    [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                      ast.Lit (StrLit (implode (lit "tick"))),
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.App Opapp
                            [ast.App Opapp
                                [ast.App Opapp
                                    [Ident («namespace».Short (implode (lit "bvi_to_display"))),
                                      Ident («namespace».Short (implode (lit "v25")))],
                                  Ident («namespace».Short (implode (lit "v26")))],
                              Ident («namespace».Short (implode (lit "v8")))],
                          ast.Con (some («namespace».Short (implode (lit "[]")))) []]]),
                (ast.Pcon (some («namespace».Short (implode (lit "Call_3"))))
                    [ast.Pvar (implode (lit "v13")), ast.Pvar (implode (lit "v12")), ast.Pvar (implode (lit "v11")),
                      ast.Pvar (implode (lit "v10"))],
                  ast.Con (some («namespace».Short (implode (lit "Item"))))
                    [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                      ast.Lit (StrLit (implode (lit "call"))),
                      ast.App ListAppend
                        [ast.Con (some («namespace».Short (implode (lit "::"))))
                            [ast.Con (some («namespace».Short (implode (lit "String_1"))))
                                [ast.App Opapp
                                    [ast.App Opapp
                                        [Ident («namespace».Short (implode (lit "attach_name"))),
                                          Ident («namespace».Short (implode (lit "v25")))],
                                      Ident («namespace».Short (implode (lit "v12")))]],
                              ast.App Opapp
                                [ast.App Opapp
                                    [ast.App Opapp
                                        [Ident («namespace».Short (implode (lit "bvi_to_display_list"))),
                                          Ident («namespace».Short (implode (lit "v25")))],
                                      Ident («namespace».Short (implode (lit "v26")))],
                                  Ident («namespace».Short (implode (lit "v11")))]],
                          ast.Mat (Ident («namespace».Short (implode (lit "v10"))))
                            [(ast.Pcon (some («namespace».Short (implode (lit "None")))) [],
                                ast.Con (some («namespace».Short (implode (lit "[]")))) []),
                              (ast.Pcon (some («namespace».Short (implode (lit "Some"))))
                                  [ast.Pvar (implode (lit "v9"))],
                                ast.Con (some («namespace».Short (implode (lit "::"))))
                                  [ast.Con (some («namespace».Short (implode (lit "Item"))))
                                      [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                                        ast.Lit (StrLit (implode (lit "handler"))),
                                        ast.Con (some («namespace».Short (implode (lit "::"))))
                                          [ast.App Opapp
                                              [Ident («namespace».Short (implode (lit "display_num_as_varn"))),
                                                Ident («namespace».Short (implode (lit "v26")))],
                                            ast.Con (some («namespace».Short (implode (lit "::"))))
                                              [ast.App Opapp
                                                  [Ident («namespace».Short (implode (lit "empty_item"))),
                                                    ast.Lit (StrLit (implode (lit "->")))],
                                                ast.Con (some («namespace».Short (implode (lit "::"))))
                                                  [ast.App Opapp
                                                      [ast.App Opapp
                                                          [ast.App Opapp
                                                              [Ident
                                                                  («namespace».Short (implode (lit "bvi_to_display"))),
                                                                Ident («namespace».Short (implode (lit "v25")))],
                                                            ast.App (Arith ast.Add IntT)
                                                              [Ident («namespace».Short (implode (lit "v26"))),
                                                                ast.Lit (IntLit (int_of_num 1))]],
                                                        Ident («namespace».Short (implode (lit "v9")))],
                                                    ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                                    ast.Con (some («namespace».Short (implode (lit "[]")))) []])]]]),
                (ast.Pcon (some («namespace».Short (implode (lit "Force_2"))))
                    [ast.Pvar (implode (lit "v15")), ast.Pvar (implode (lit "v14"))],
                  ast.Con (some («namespace».Short (implode (lit "Item"))))
                    [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                      ast.Lit (StrLit (implode (lit "force"))),
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.App Opapp
                            [Ident («namespace».Short (implode (lit "display_num_as_varn"))),
                              ast.Let (some (implode (lit "k")))
                                (ast.App (Arith ast.Sub IntT)
                                  [ast.Let (some (implode (lit "k")))
                                      (ast.App (Arith ast.Sub IntT)
                                        [Ident («namespace».Short (implode (lit "v26"))),
                                          Ident («namespace».Short (implode (lit "v14")))])
                                      (ast.If
                                        (ast.App (Test (Compare Lt) IntT)
                                          [Ident («namespace».Short (implode (lit "k"))),
                                            ast.Lit (IntLit (int_of_num 0))])
                                        (ast.Lit (IntLit (int_of_num 0)))
                                        (Ident («namespace».Short (implode (lit "k"))))),
                                    ast.Lit (IntLit (int_of_num 1))])
                                (ast.If
                                  (ast.App (Test (Compare Lt) IntT)
                                    [Ident («namespace».Short (implode (lit "k"))), ast.Lit (IntLit (int_of_num 0))])
                                  (ast.Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k")))))],
                          ast.Con (some («namespace».Short (implode (lit "::"))))
                            [ast.Con (some («namespace».Short (implode (lit "String_1"))))
                                [ast.App Opapp
                                    [ast.App Opapp
                                        [Ident («namespace».Short (implode (lit "attach_name"))),
                                          Ident («namespace».Short (implode (lit "v25")))],
                                      ast.Con (some («namespace».Short (implode (lit "Some"))))
                                        [Ident («namespace».Short (implode (lit "v15")))]]],
                              ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]),
                (ast.Pcon (some («namespace».Short (implode (lit "Op_1"))))
                    [ast.Pvar (implode (lit "v17")), ast.Pvar (implode (lit "v16"))],
                  ast.Con (some («namespace».Short (implode (lit "Item"))))
                    [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                      ast.Lit (StrLit (implode (lit "op"))),
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.App Opapp
                            [ast.App Opapp
                                [Ident («namespace».Short (implode (lit "clos_op_to_display"))),
                                  Ident («namespace».Short (implode (lit "v25")))],
                              Ident («namespace».Short (implode (lit "v17")))],
                          ast.App Opapp
                            [ast.App Opapp
                                [ast.App Opapp
                                    [Ident («namespace».Short (implode (lit "bvi_to_display_list"))),
                                      Ident («namespace».Short (implode (lit "v25")))],
                                  Ident («namespace».Short (implode (lit "v26")))],
                              Ident («namespace».Short (implode (lit "v16")))]]]),
                (ast.Pcon (some («namespace».Short (implode (lit "Letcall"))))
                    [ast.Pvar (implode (lit "v23")), ast.Pvar (implode (lit "v22")), ast.Pvar (implode (lit "v21")),
                      ast.Pvar (implode (lit "v20")), ast.Pvar (implode (lit "v19"))],
                  ast.App Opapp
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "separate_lines"))),
                          ast.Lit (StrLit (implode (lit "letcall")))],
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.Con (some («namespace».Short (implode (lit "Item"))))
                            [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                              ast.Lit (StrLit (implode (lit "call"))),
                              ast.Con (some («namespace».Short (implode (lit "::"))))
                                [ast.Con (some («namespace».Short (implode (lit "String_1"))))
                                    [ast.App Opapp
                                        [ast.App Opapp
                                            [Ident («namespace».Short (implode (lit "attach_name"))),
                                              Ident («namespace».Short (implode (lit "v25")))],
                                          ast.Con (some («namespace».Short (implode (lit "Some"))))
                                            [Ident («namespace».Short (implode (lit "v21")))]]],
                                  ast.App Opapp
                                    [ast.App Opapp
                                        [ast.App Opapp
                                            [Ident («namespace».Short (implode (lit "bvi_to_display_list"))),
                                              Ident («namespace».Short (implode (lit "v25")))],
                                          Ident («namespace».Short (implode (lit "v26")))],
                                      Ident («namespace».Short (implode (lit "v20")))]]],
                          ast.Con (some («namespace».Short (implode (lit "::"))))
                            [ast.Con (some («namespace».Short (implode (lit "Tuple"))))
                                [ast.App Opapp
                                    [Ident
                                        («namespace».Long (implode (lit "List"))
                                          («namespace».Short (implode (lit "rev")))),
                                      ast.App Opapp
                                        [ast.App Opapp
                                            [Ident
                                                («namespace».Long (implode (lit "List"))
                                                  («namespace».Short (implode (lit "genlist")))),
                                              ast.Fun (implode (lit "v18"))
                                                (ast.App Opapp
                                                  [Ident («namespace».Short (implode (lit "display_num_as_varn"))),
                                                    ast.App (Arith ast.Add IntT)
                                                      [Ident («namespace».Short (implode (lit "v26"))),
                                                        Ident («namespace».Short (implode (lit "v18")))]])],
                                          Ident («namespace».Short (implode (lit "v23")))]]],
                              ast.Con (some («namespace».Short (implode (lit "::"))))
                                [ast.App Opapp
                                    [ast.App Opapp
                                        [ast.App Opapp
                                            [Ident («namespace».Short (implode (lit "bvi_to_display"))),
                                              Ident («namespace».Short (implode (lit "v25")))],
                                          ast.App (Arith ast.Add IntT)
                                            [Ident («namespace».Short (implode (lit "v26"))),
                                              Ident («namespace».Short (implode (lit "v23")))]],
                                      Ident («namespace».Short (implode (lit "v19")))],
                                  ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
                (ast.Pcon (some («namespace».Short (implode (lit "Return_2")))) [ast.Pvar (implode (lit "v24"))],
                  ast.Con (some («namespace».Short (implode (lit "Item"))))
                    [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                      ast.Lit (StrLit (implode (lit "return"))),
                      ast.App Opapp
                        [ast.App Opapp
                            [ast.App Opapp
                                [Ident («namespace».Short (implode (lit "bvi_to_display_list"))),
                                  Ident («namespace».Short (implode (lit "v25")))],
                              Ident («namespace».Short (implode (lit "v26")))],
                          Ident («namespace».Short (implode (lit "v24")))]])]))),
      (implode (lit "bvi_to_display_list"), implode (lit "v3"),
        ast.Fun (implode (lit "v4"))
          (ast.Fun (implode (lit "v5"))
            (ast.Mat (Ident («namespace».Short (implode (lit "v5"))))
              [(ast.Pcon (some («namespace».Short (implode (lit "[]")))) [],
                  ast.Con (some («namespace».Short (implode (lit "[]")))) []),
                (ast.Pcon (some («namespace».Short (implode (lit "::"))))
                    [ast.Pvar (implode (lit "v2")), ast.Pvar (implode (lit "v1"))],
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.App Opapp
                        [ast.App Opapp
                            [ast.App Opapp
                                [Ident («namespace».Short (implode (lit "bvi_to_display"))),
                                  Ident («namespace».Short (implode (lit "v3")))],
                              Ident («namespace».Short (implode (lit "v4")))],
                          Ident («namespace».Short (implode (lit "v2")))],
                      ast.App Opapp
                        [ast.App Opapp
                            [ast.App Opapp
                                [Ident («namespace».Short (implode (lit "bvi_to_display_list"))),
                                  Ident («namespace».Short (implode (lit "v3")))],
                              Ident («namespace».Short (implode (lit "v4")))],
                          Ident («namespace».Short (implode (lit "v1")))]])]))),
      (implode (lit "bvi_to_display_lets"), implode (lit "v3"),
        ast.Fun (implode (lit "v4"))
          (ast.Fun (implode (lit "v5"))
            (ast.Fun (implode (lit "v6"))
              (ast.Mat (Ident («namespace».Short (implode (lit "v6"))))
                [(ast.Pcon (some («namespace».Short (implode (lit "[]")))) [],
                    ast.Con (some («namespace».Short (implode (lit "[]")))) []),
                  (ast.Pcon (some («namespace».Short (implode (lit "::"))))
                      [ast.Pvar (implode (lit "v2")), ast.Pvar (implode (lit "v1"))],
                    ast.Con (some («namespace».Short (implode (lit "::"))))
                      [ast.Con (some («namespace».Short (implode (lit "Tuple"))))
                          [ast.Con (some («namespace».Short (implode (lit "::"))))
                              [ast.App Opapp
                                  [Ident («namespace».Short (implode (lit "display_num_as_varn"))),
                                    ast.App (Arith ast.Add IntT)
                                      [Ident («namespace».Short (implode (lit "v4"))),
                                        Ident («namespace».Short (implode (lit "v5")))]],
                                ast.Con (some («namespace».Short (implode (lit "::"))))
                                  [ast.Con (some («namespace».Short (implode (lit "String_1"))))
                                      [ast.Lit (StrLit (implode (lit "<-")))],
                                    ast.Con (some («namespace».Short (implode (lit "::"))))
                                      [ast.App Opapp
                                          [ast.App Opapp
                                              [ast.App Opapp
                                                  [Ident («namespace».Short (implode (lit "bvi_to_display"))),
                                                    Ident («namespace».Short (implode (lit "v3")))],
                                                Ident («namespace».Short (implode (lit "v4")))],
                                            Ident («namespace».Short (implode (lit "v2")))],
                                        ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                        ast.App Opapp
                          [ast.App Opapp
                              [ast.App Opapp
                                  [ast.App Opapp
                                      [Ident («namespace».Short (implode (lit "bvi_to_display_lets"))),
                                        Ident («namespace».Short (implode (lit "v3")))],
                                    Ident («namespace».Short (implode (lit "v4")))],
                                ast.Let (some (implode (lit "k")))
                                  (ast.App (Arith ast.Sub IntT)
                                    [Ident («namespace».Short (implode (lit "v5"))), ast.Lit (IntLit (int_of_num 1))])
                                  (ast.If
                                    (ast.App (Test (Compare Lt) IntT)
                                      [Ident («namespace».Short (implode (lit "k"))), ast.Lit (IntLit (int_of_num 0))])
                                    (ast.Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k")))))],
                            Ident («namespace».Short (implode (lit "v1")))]])]))))]
    (implode (lit "bvi_to_display_lets"))

/- HOL4: bvi_to_display_list_v =
  Recclosure (merge_env explorerProg_env_91 (merge_env decProg_env_4 init_env))
    [(«bvi_to_display»,«v25»,
      Fun «v26»
        (Fun «v27»
           (Mat (Var (Short «v27»))
              [(Pcon (SOME (Short «Var_2»)) [Pvar «v1»],
                Con (SOME (Short «Item»))
                  [Con (SOME (Short «None»)) []; Lit (StrLit «var»);
                   Con (SOME (Short «::»))
                     [App Opapp
                        [Var (Short «display_num_as_varn»);
                         Let (SOME «k»)
                           (App (Arith Sub IntT)
                              [Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v26»); Var (Short «v1»)])
                                 (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                                    (Var (Short «k»))); Lit (IntLit 1)])
                           (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                              (Var (Short «k»)))]; Con (SOME (Short «[]»)) []]]);
               (Pcon (SOME (Short «If_3»)) [Pvar «v4»; Pvar «v3»; Pvar «v2»],
                Con (SOME (Short «Item»))
                  [Con (SOME (Short «None»)) []; Lit (StrLit «if»);
                   Con (SOME (Short «::»))
                     [App Opapp
                        [App Opapp [App Opapp [Var (Short «bvi_to_display»); Var (Short «v25»)]; Var (Short «v26»)];
                         Var (Short «v4»)];
                      Con (SOME (Short «::»))
                        [App Opapp
                           [App Opapp [App Opapp [Var (Short «bvi_to_display»); Var (Short «v25»)]; Var (Short «v26»)];
                            Var (Short «v3»)];
                         Con (SOME (Short «::»))
                           [App Opapp
                              [App Opapp
                                 [App Opapp [Var (Short «bvi_to_display»); Var (Short «v25»)]; Var (Short «v26»)];
                               Var (Short «v2»)]; Con (SOME (Short «[]»)) []]]]]);
               (Pcon (SOME (Short «Let_2»)) [Pvar «v6»; Pvar «v5»],
                App Opapp
                  [App Opapp [Var (Short «separate_lines»); Lit (StrLit «let»)];
                   App ListAppend
                     [App Opapp
                        [App Opapp
                           [App Opapp
                              [App Opapp [Var (Short «bvi_to_display_lets»); Var (Short «v25»)]; Var (Short «v26»)];
                            Let (SOME «k»)
                              (App (Arith Sub IntT)
                                 [App Opapp [Var (Long «List» (Short «length»)); Var (Short «v6»)]; Lit (IntLit 1)])
                              (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                                 (Var (Short «k»)))]; Var (Short «v6»)];
                      Con (SOME (Short «::»))
                        [App Opapp
                           [App Opapp
                              [App Opapp [Var (Short «bvi_to_display»); Var (Short «v25»)];
                               App (Arith Add IntT)
                                 [Var (Short «v26»); App Opapp [Var (Long «List» (Short «length»)); Var (Short «v6»)]]];
                            Var (Short «v5»)]; Con (SOME (Short «[]»)) []]]]);
               (Pcon (SOME (Short «Raise_3»)) [Pvar «v7»],
                Con (SOME (Short «Item»))
                  [Con (SOME (Short «None»)) []; Lit (StrLit «raise»);
                   Con (SOME (Short «::»))
                     [App Opapp
                        [App Opapp [App Opapp [Var (Short «bvi_to_display»); Var (Short «v25»)]; Var (Short «v26»)];
                         Var (Short «v7»)]; Con (SOME (Short «[]»)) []]]);
               (Pcon (SOME (Short «Tick_3»)) [Pvar «v8»],
                Con (SOME (Short «Item»))
                  [Con (SOME (Short «None»)) []; Lit (StrLit «tick»);
                   Con (SOME (Short «::»))
                     [App Opapp
                        [App Opapp [App Opapp [Var (Short «bvi_to_display»); Var (Short «v25»)]; Var (Short «v26»)];
                         Var (Short «v8»)]; Con (SOME (Short «[]»)) []]]);
               (Pcon (SOME (Short «Call_3»)) [Pvar «v13»; Pvar «v12»; Pvar «v11»; Pvar «v10»],
                Con (SOME (Short «Item»))
                  [Con (SOME (Short «None»)) []; Lit (StrLit «call»);
                   App ListAppend
                     [Con (SOME (Short «::»))
                        [Con (SOME (Short «String_1»))
                           [App Opapp [App Opapp [Var (Short «attach_name»); Var (Short «v25»)]; Var (Short «v12»)]];
                         App Opapp
                           [App Opapp
                              [App Opapp [Var (Short «bvi_to_display_list»); Var (Short «v25»)]; Var (Short «v26»)];
                            Var (Short «v11»)]];
                      Mat (Var (Short «v10»))
                        [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «[]»)) []);
                         (Pcon (SOME (Short «Some»)) [Pvar «v9»],
                          Con (SOME (Short «::»))
                            [Con (SOME (Short «Item»))
                               [Con (SOME (Short «None»)) []; Lit (StrLit «handler»);
                                Con (SOME (Short «::»))
                                  [App Opapp [Var (Short «display_num_as_varn»); Var (Short «v26»)];
                                   Con (SOME (Short «::»))
                                     [App Opapp [Var (Short «empty_item»); Lit (StrLit «->»)];
                                      Con (SOME (Short «::»))
                                        [App Opapp
                                           [App Opapp
                                              [App Opapp [Var (Short «bvi_to_display»); Var (Short «v25»)];
                                               App (Arith Add IntT) [Var (Short «v26»); Lit (IntLit 1)]];
                                            Var (Short «v9»)]; Con (SOME (Short «[]»)) []]]]];
                             Con (SOME (Short «[]»)) []])]]]);
               (Pcon (SOME (Short «Force_2»)) [Pvar «v15»; Pvar «v14»],
                Con (SOME (Short «Item»))
                  [Con (SOME (Short «None»)) []; Lit (StrLit «force»);
                   Con (SOME (Short «::»))
                     [App Opapp
                        [Var (Short «display_num_as_varn»);
                         Let (SOME «k»)
                           (App (Arith Sub IntT)
                              [Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v26»); Var (Short «v14»)])
                                 (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                                    (Var (Short «k»))); Lit (IntLit 1)])
                           (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                              (Var (Short «k»)))];
                      Con (SOME (Short «::»))
                        [Con (SOME (Short «String_1»))
                           [App Opapp
                              [App Opapp [Var (Short «attach_name»); Var (Short «v25»)];
                               Con (SOME (Short «Some»)) [Var (Short «v15»)]]]; Con (SOME (Short «[]»)) []]]]);
               (Pcon (SOME (Short «Op_1»)) [Pvar «v17»; Pvar «v16»],
                Con (SOME (Short «Item»))
                  [Con (SOME (Short «None»)) []; Lit (StrLit «op»);
                   Con (SOME (Short «::»))
                     [App Opapp [App Opapp [Var (Short «clos_op_to_display»); Var (Short «v25»)]; Var (Short «v17»)];
                      App Opapp
                        [App Opapp [App Opapp [Var (Short «bvi_to_display_list»); Var (Short «v25»)]; Var (Short «v26»)];
                         Var (Short «v16»)]]]);
               (Pcon (SOME (Short «Letcall»)) [Pvar «v23»; Pvar «v22»; Pvar «v21»; Pvar «v20»; Pvar «v19»],
                App Opapp
                  [App Opapp [Var (Short «separate_lines»); Lit (StrLit «letcall»)];
                   Con (SOME (Short «::»))
                     [Con (SOME (Short «Item»))
                        [Con (SOME (Short «None»)) []; Lit (StrLit «call»);
                         Con (SOME (Short «::»))
                           [Con (SOME (Short «String_1»))
                              [App Opapp
                                 [App Opapp [Var (Short «attach_name»); Var (Short «v25»)];
                                  Con (SOME (Short «Some»)) [Var (Short «v21»)]]];
                            App Opapp
                              [App Opapp
                                 [App Opapp [Var (Short «bvi_to_display_list»); Var (Short «v25»)]; Var (Short «v26»)];
                               Var (Short «v20»)]]];
                      Con (SOME (Short «::»))
                        [Con (SOME (Short «Tuple»))
                           [App Opapp
                              [Var (Long «List» (Short «rev»));
                               App Opapp
                                 [App Opapp
                                    [Var (Long «List» (Short «genlist»));
                                     Fun «v18»
                                       (App Opapp
                                          [Var (Short «display_num_as_varn»);
                                           App (Arith Add IntT) [Var (Short «v26»); Var (Short «v18»)]])];
                                  Var (Short «v23»)]]];
                         Con (SOME (Short «::»))
                           [App Opapp
                              [App Opapp
                                 [App Opapp [Var (Short «bvi_to_display»); Var (Short «v25»)];
                                  App (Arith Add IntT) [Var (Short «v26»); Var (Short «v23»)]]; Var (Short «v19»)];
                            Con (SOME (Short «[]»)) []]]]]);
               (Pcon (SOME (Short «Return_2»)) [Pvar «v24»],
                Con (SOME (Short «Item»))
                  [Con (SOME (Short «None»)) []; Lit (StrLit «return»);
                   App Opapp
                     [App Opapp [App Opapp [Var (Short «bvi_to_display_list»); Var (Short «v25»)]; Var (Short «v26»)];
                      Var (Short «v24»)]])])));
     («bvi_to_display_list»,«v3»,
      Fun «v4»
        (Fun «v5»
           (Mat (Var (Short «v5»))
              [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
               (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
                Con (SOME (Short «::»))
                  [App Opapp
                     [App Opapp [App Opapp [Var (Short «bvi_to_display»); Var (Short «v3»)]; Var (Short «v4»)];
                      Var (Short «v2»)];
                   App Opapp
                     [App Opapp [App Opapp [Var (Short «bvi_to_display_list»); Var (Short «v3»)]; Var (Short «v4»)];
                      Var (Short «v1»)]])])));
     («bvi_to_display_lets»,«v3»,
      Fun «v4»
        (Fun «v5»
           (Fun «v6»
              (Mat (Var (Short «v6»))
                 [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
                  (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
                   Con (SOME (Short «::»))
                     [Con (SOME (Short «Tuple»))
                        [Con (SOME (Short «::»))
                           [App Opapp
                              [Var (Short «display_num_as_varn»);
                               App (Arith Add IntT) [Var (Short «v4»); Var (Short «v5»)]];
                            Con (SOME (Short «::»))
                              [Con (SOME (Short «String_1»)) [Lit (StrLit «<-»)];
                               Con (SOME (Short «::»))
                                 [App Opapp
                                    [App Opapp
                                       [App Opapp [Var (Short «bvi_to_display»); Var (Short «v3»)]; Var (Short «v4»)];
                                     Var (Short «v2»)]; Con (SOME (Short «[]»)) []]]]];
                      App Opapp
                        [App Opapp
                           [App Opapp
                              [App Opapp [Var (Short «bvi_to_display_lets»); Var (Short «v3»)]; Var (Short «v4»)];
                            Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v5»); Lit (IntLit 1)])
                              (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                                 (Var (Short «k»)))]; Var (Short «v1»)]])]))))] «bvi_to_display_list» -/
def bvi_to_display_list_v : v :=
  Recclosure (merge_env explorerProg_env_91 (merge_env decProg_env_4 init_env))
    [(implode (lit "bvi_to_display"), implode (lit "v25"),
        ast.Fun (implode (lit "v26"))
          (ast.Fun (implode (lit "v27"))
            (ast.Mat (Ident («namespace».Short (implode (lit "v27"))))
              [(ast.Pcon (some («namespace».Short (implode (lit "Var_2")))) [ast.Pvar (implode (lit "v1"))],
                  ast.Con (some («namespace».Short (implode (lit "Item"))))
                    [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                      ast.Lit (StrLit (implode (lit "var"))),
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.App Opapp
                            [Ident («namespace».Short (implode (lit "display_num_as_varn"))),
                              ast.Let (some (implode (lit "k")))
                                (ast.App (Arith ast.Sub IntT)
                                  [ast.Let (some (implode (lit "k")))
                                      (ast.App (Arith ast.Sub IntT)
                                        [Ident («namespace».Short (implode (lit "v26"))),
                                          Ident («namespace».Short (implode (lit "v1")))])
                                      (ast.If
                                        (ast.App (Test (Compare Lt) IntT)
                                          [Ident («namespace».Short (implode (lit "k"))),
                                            ast.Lit (IntLit (int_of_num 0))])
                                        (ast.Lit (IntLit (int_of_num 0)))
                                        (Ident («namespace».Short (implode (lit "k"))))),
                                    ast.Lit (IntLit (int_of_num 1))])
                                (ast.If
                                  (ast.App (Test (Compare Lt) IntT)
                                    [Ident («namespace».Short (implode (lit "k"))), ast.Lit (IntLit (int_of_num 0))])
                                  (ast.Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k")))))],
                          ast.Con (some («namespace».Short (implode (lit "[]")))) []]]),
                (ast.Pcon (some («namespace».Short (implode (lit "If_3"))))
                    [ast.Pvar (implode (lit "v4")), ast.Pvar (implode (lit "v3")), ast.Pvar (implode (lit "v2"))],
                  ast.Con (some («namespace».Short (implode (lit "Item"))))
                    [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                      ast.Lit (StrLit (implode (lit "if"))),
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.App Opapp
                            [ast.App Opapp
                                [ast.App Opapp
                                    [Ident («namespace».Short (implode (lit "bvi_to_display"))),
                                      Ident («namespace».Short (implode (lit "v25")))],
                                  Ident («namespace».Short (implode (lit "v26")))],
                              Ident («namespace».Short (implode (lit "v4")))],
                          ast.Con (some («namespace».Short (implode (lit "::"))))
                            [ast.App Opapp
                                [ast.App Opapp
                                    [ast.App Opapp
                                        [Ident («namespace».Short (implode (lit "bvi_to_display"))),
                                          Ident («namespace».Short (implode (lit "v25")))],
                                      Ident («namespace».Short (implode (lit "v26")))],
                                  Ident («namespace».Short (implode (lit "v3")))],
                              ast.Con (some («namespace».Short (implode (lit "::"))))
                                [ast.App Opapp
                                    [ast.App Opapp
                                        [ast.App Opapp
                                            [Ident («namespace».Short (implode (lit "bvi_to_display"))),
                                              Ident («namespace».Short (implode (lit "v25")))],
                                          Ident («namespace».Short (implode (lit "v26")))],
                                      Ident («namespace».Short (implode (lit "v2")))],
                                  ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
                (ast.Pcon (some («namespace».Short (implode (lit "Let_2"))))
                    [ast.Pvar (implode (lit "v6")), ast.Pvar (implode (lit "v5"))],
                  ast.App Opapp
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "separate_lines"))),
                          ast.Lit (StrLit (implode (lit "let")))],
                      ast.App ListAppend
                        [ast.App Opapp
                            [ast.App Opapp
                                [ast.App Opapp
                                    [ast.App Opapp
                                        [Ident («namespace».Short (implode (lit "bvi_to_display_lets"))),
                                          Ident («namespace».Short (implode (lit "v25")))],
                                      Ident («namespace».Short (implode (lit "v26")))],
                                  ast.Let (some (implode (lit "k")))
                                    (ast.App (Arith ast.Sub IntT)
                                      [ast.App Opapp
                                          [Ident
                                              («namespace».Long (implode (lit "List"))
                                                («namespace».Short (implode (lit "length")))),
                                            Ident («namespace».Short (implode (lit "v6")))],
                                        ast.Lit (IntLit (int_of_num 1))])
                                    (ast.If
                                      (ast.App (Test (Compare Lt) IntT)
                                        [Ident («namespace».Short (implode (lit "k"))),
                                          ast.Lit (IntLit (int_of_num 0))])
                                      (ast.Lit (IntLit (int_of_num 0)))
                                      (Ident («namespace».Short (implode (lit "k")))))],
                              Ident («namespace».Short (implode (lit "v6")))],
                          ast.Con (some («namespace».Short (implode (lit "::"))))
                            [ast.App Opapp
                                [ast.App Opapp
                                    [ast.App Opapp
                                        [Ident («namespace».Short (implode (lit "bvi_to_display"))),
                                          Ident («namespace».Short (implode (lit "v25")))],
                                      ast.App (Arith ast.Add IntT)
                                        [Ident («namespace».Short (implode (lit "v26"))),
                                          ast.App Opapp
                                            [Ident
                                                («namespace».Long (implode (lit "List"))
                                                  («namespace».Short (implode (lit "length")))),
                                              Ident («namespace».Short (implode (lit "v6")))]]],
                                  Ident («namespace».Short (implode (lit "v5")))],
                              ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]),
                (ast.Pcon (some («namespace».Short (implode (lit "Raise_3")))) [ast.Pvar (implode (lit "v7"))],
                  ast.Con (some («namespace».Short (implode (lit "Item"))))
                    [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                      ast.Lit (StrLit (implode (lit "raise"))),
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.App Opapp
                            [ast.App Opapp
                                [ast.App Opapp
                                    [Ident («namespace».Short (implode (lit "bvi_to_display"))),
                                      Ident («namespace».Short (implode (lit "v25")))],
                                  Ident («namespace».Short (implode (lit "v26")))],
                              Ident («namespace».Short (implode (lit "v7")))],
                          ast.Con (some («namespace».Short (implode (lit "[]")))) []]]),
                (ast.Pcon (some («namespace».Short (implode (lit "Tick_3")))) [ast.Pvar (implode (lit "v8"))],
                  ast.Con (some («namespace».Short (implode (lit "Item"))))
                    [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                      ast.Lit (StrLit (implode (lit "tick"))),
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.App Opapp
                            [ast.App Opapp
                                [ast.App Opapp
                                    [Ident («namespace».Short (implode (lit "bvi_to_display"))),
                                      Ident («namespace».Short (implode (lit "v25")))],
                                  Ident («namespace».Short (implode (lit "v26")))],
                              Ident («namespace».Short (implode (lit "v8")))],
                          ast.Con (some («namespace».Short (implode (lit "[]")))) []]]),
                (ast.Pcon (some («namespace».Short (implode (lit "Call_3"))))
                    [ast.Pvar (implode (lit "v13")), ast.Pvar (implode (lit "v12")), ast.Pvar (implode (lit "v11")),
                      ast.Pvar (implode (lit "v10"))],
                  ast.Con (some («namespace».Short (implode (lit "Item"))))
                    [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                      ast.Lit (StrLit (implode (lit "call"))),
                      ast.App ListAppend
                        [ast.Con (some («namespace».Short (implode (lit "::"))))
                            [ast.Con (some («namespace».Short (implode (lit "String_1"))))
                                [ast.App Opapp
                                    [ast.App Opapp
                                        [Ident («namespace».Short (implode (lit "attach_name"))),
                                          Ident («namespace».Short (implode (lit "v25")))],
                                      Ident («namespace».Short (implode (lit "v12")))]],
                              ast.App Opapp
                                [ast.App Opapp
                                    [ast.App Opapp
                                        [Ident («namespace».Short (implode (lit "bvi_to_display_list"))),
                                          Ident («namespace».Short (implode (lit "v25")))],
                                      Ident («namespace».Short (implode (lit "v26")))],
                                  Ident («namespace».Short (implode (lit "v11")))]],
                          ast.Mat (Ident («namespace».Short (implode (lit "v10"))))
                            [(ast.Pcon (some («namespace».Short (implode (lit "None")))) [],
                                ast.Con (some («namespace».Short (implode (lit "[]")))) []),
                              (ast.Pcon (some («namespace».Short (implode (lit "Some"))))
                                  [ast.Pvar (implode (lit "v9"))],
                                ast.Con (some («namespace».Short (implode (lit "::"))))
                                  [ast.Con (some («namespace».Short (implode (lit "Item"))))
                                      [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                                        ast.Lit (StrLit (implode (lit "handler"))),
                                        ast.Con (some («namespace».Short (implode (lit "::"))))
                                          [ast.App Opapp
                                              [Ident («namespace».Short (implode (lit "display_num_as_varn"))),
                                                Ident («namespace».Short (implode (lit "v26")))],
                                            ast.Con (some («namespace».Short (implode (lit "::"))))
                                              [ast.App Opapp
                                                  [Ident («namespace».Short (implode (lit "empty_item"))),
                                                    ast.Lit (StrLit (implode (lit "->")))],
                                                ast.Con (some («namespace».Short (implode (lit "::"))))
                                                  [ast.App Opapp
                                                      [ast.App Opapp
                                                          [ast.App Opapp
                                                              [Ident
                                                                  («namespace».Short (implode (lit "bvi_to_display"))),
                                                                Ident («namespace».Short (implode (lit "v25")))],
                                                            ast.App (Arith ast.Add IntT)
                                                              [Ident («namespace».Short (implode (lit "v26"))),
                                                                ast.Lit (IntLit (int_of_num 1))]],
                                                        Ident («namespace».Short (implode (lit "v9")))],
                                                    ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                                    ast.Con (some («namespace».Short (implode (lit "[]")))) []])]]]),
                (ast.Pcon (some («namespace».Short (implode (lit "Force_2"))))
                    [ast.Pvar (implode (lit "v15")), ast.Pvar (implode (lit "v14"))],
                  ast.Con (some («namespace».Short (implode (lit "Item"))))
                    [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                      ast.Lit (StrLit (implode (lit "force"))),
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.App Opapp
                            [Ident («namespace».Short (implode (lit "display_num_as_varn"))),
                              ast.Let (some (implode (lit "k")))
                                (ast.App (Arith ast.Sub IntT)
                                  [ast.Let (some (implode (lit "k")))
                                      (ast.App (Arith ast.Sub IntT)
                                        [Ident («namespace».Short (implode (lit "v26"))),
                                          Ident («namespace».Short (implode (lit "v14")))])
                                      (ast.If
                                        (ast.App (Test (Compare Lt) IntT)
                                          [Ident («namespace».Short (implode (lit "k"))),
                                            ast.Lit (IntLit (int_of_num 0))])
                                        (ast.Lit (IntLit (int_of_num 0)))
                                        (Ident («namespace».Short (implode (lit "k"))))),
                                    ast.Lit (IntLit (int_of_num 1))])
                                (ast.If
                                  (ast.App (Test (Compare Lt) IntT)
                                    [Ident («namespace».Short (implode (lit "k"))), ast.Lit (IntLit (int_of_num 0))])
                                  (ast.Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k")))))],
                          ast.Con (some («namespace».Short (implode (lit "::"))))
                            [ast.Con (some («namespace».Short (implode (lit "String_1"))))
                                [ast.App Opapp
                                    [ast.App Opapp
                                        [Ident («namespace».Short (implode (lit "attach_name"))),
                                          Ident («namespace».Short (implode (lit "v25")))],
                                      ast.Con (some («namespace».Short (implode (lit "Some"))))
                                        [Ident («namespace».Short (implode (lit "v15")))]]],
                              ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]),
                (ast.Pcon (some («namespace».Short (implode (lit "Op_1"))))
                    [ast.Pvar (implode (lit "v17")), ast.Pvar (implode (lit "v16"))],
                  ast.Con (some («namespace».Short (implode (lit "Item"))))
                    [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                      ast.Lit (StrLit (implode (lit "op"))),
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.App Opapp
                            [ast.App Opapp
                                [Ident («namespace».Short (implode (lit "clos_op_to_display"))),
                                  Ident («namespace».Short (implode (lit "v25")))],
                              Ident («namespace».Short (implode (lit "v17")))],
                          ast.App Opapp
                            [ast.App Opapp
                                [ast.App Opapp
                                    [Ident («namespace».Short (implode (lit "bvi_to_display_list"))),
                                      Ident («namespace».Short (implode (lit "v25")))],
                                  Ident («namespace».Short (implode (lit "v26")))],
                              Ident («namespace».Short (implode (lit "v16")))]]]),
                (ast.Pcon (some («namespace».Short (implode (lit "Letcall"))))
                    [ast.Pvar (implode (lit "v23")), ast.Pvar (implode (lit "v22")), ast.Pvar (implode (lit "v21")),
                      ast.Pvar (implode (lit "v20")), ast.Pvar (implode (lit "v19"))],
                  ast.App Opapp
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "separate_lines"))),
                          ast.Lit (StrLit (implode (lit "letcall")))],
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.Con (some («namespace».Short (implode (lit "Item"))))
                            [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                              ast.Lit (StrLit (implode (lit "call"))),
                              ast.Con (some («namespace».Short (implode (lit "::"))))
                                [ast.Con (some («namespace».Short (implode (lit "String_1"))))
                                    [ast.App Opapp
                                        [ast.App Opapp
                                            [Ident («namespace».Short (implode (lit "attach_name"))),
                                              Ident («namespace».Short (implode (lit "v25")))],
                                          ast.Con (some («namespace».Short (implode (lit "Some"))))
                                            [Ident («namespace».Short (implode (lit "v21")))]]],
                                  ast.App Opapp
                                    [ast.App Opapp
                                        [ast.App Opapp
                                            [Ident («namespace».Short (implode (lit "bvi_to_display_list"))),
                                              Ident («namespace».Short (implode (lit "v25")))],
                                          Ident («namespace».Short (implode (lit "v26")))],
                                      Ident («namespace».Short (implode (lit "v20")))]]],
                          ast.Con (some («namespace».Short (implode (lit "::"))))
                            [ast.Con (some («namespace».Short (implode (lit "Tuple"))))
                                [ast.App Opapp
                                    [Ident
                                        («namespace».Long (implode (lit "List"))
                                          («namespace».Short (implode (lit "rev")))),
                                      ast.App Opapp
                                        [ast.App Opapp
                                            [Ident
                                                («namespace».Long (implode (lit "List"))
                                                  («namespace».Short (implode (lit "genlist")))),
                                              ast.Fun (implode (lit "v18"))
                                                (ast.App Opapp
                                                  [Ident («namespace».Short (implode (lit "display_num_as_varn"))),
                                                    ast.App (Arith ast.Add IntT)
                                                      [Ident («namespace».Short (implode (lit "v26"))),
                                                        Ident («namespace».Short (implode (lit "v18")))]])],
                                          Ident («namespace».Short (implode (lit "v23")))]]],
                              ast.Con (some («namespace».Short (implode (lit "::"))))
                                [ast.App Opapp
                                    [ast.App Opapp
                                        [ast.App Opapp
                                            [Ident («namespace».Short (implode (lit "bvi_to_display"))),
                                              Ident («namespace».Short (implode (lit "v25")))],
                                          ast.App (Arith ast.Add IntT)
                                            [Ident («namespace».Short (implode (lit "v26"))),
                                              Ident («namespace».Short (implode (lit "v23")))]],
                                      Ident («namespace».Short (implode (lit "v19")))],
                                  ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
                (ast.Pcon (some («namespace».Short (implode (lit "Return_2")))) [ast.Pvar (implode (lit "v24"))],
                  ast.Con (some («namespace».Short (implode (lit "Item"))))
                    [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                      ast.Lit (StrLit (implode (lit "return"))),
                      ast.App Opapp
                        [ast.App Opapp
                            [ast.App Opapp
                                [Ident («namespace».Short (implode (lit "bvi_to_display_list"))),
                                  Ident («namespace».Short (implode (lit "v25")))],
                              Ident («namespace».Short (implode (lit "v26")))],
                          Ident («namespace».Short (implode (lit "v24")))]])]))),
      (implode (lit "bvi_to_display_list"), implode (lit "v3"),
        ast.Fun (implode (lit "v4"))
          (ast.Fun (implode (lit "v5"))
            (ast.Mat (Ident («namespace».Short (implode (lit "v5"))))
              [(ast.Pcon (some («namespace».Short (implode (lit "[]")))) [],
                  ast.Con (some («namespace».Short (implode (lit "[]")))) []),
                (ast.Pcon (some («namespace».Short (implode (lit "::"))))
                    [ast.Pvar (implode (lit "v2")), ast.Pvar (implode (lit "v1"))],
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.App Opapp
                        [ast.App Opapp
                            [ast.App Opapp
                                [Ident («namespace».Short (implode (lit "bvi_to_display"))),
                                  Ident («namespace».Short (implode (lit "v3")))],
                              Ident («namespace».Short (implode (lit "v4")))],
                          Ident («namespace».Short (implode (lit "v2")))],
                      ast.App Opapp
                        [ast.App Opapp
                            [ast.App Opapp
                                [Ident («namespace».Short (implode (lit "bvi_to_display_list"))),
                                  Ident («namespace».Short (implode (lit "v3")))],
                              Ident («namespace».Short (implode (lit "v4")))],
                          Ident («namespace».Short (implode (lit "v1")))]])]))),
      (implode (lit "bvi_to_display_lets"), implode (lit "v3"),
        ast.Fun (implode (lit "v4"))
          (ast.Fun (implode (lit "v5"))
            (ast.Fun (implode (lit "v6"))
              (ast.Mat (Ident («namespace».Short (implode (lit "v6"))))
                [(ast.Pcon (some («namespace».Short (implode (lit "[]")))) [],
                    ast.Con (some («namespace».Short (implode (lit "[]")))) []),
                  (ast.Pcon (some («namespace».Short (implode (lit "::"))))
                      [ast.Pvar (implode (lit "v2")), ast.Pvar (implode (lit "v1"))],
                    ast.Con (some («namespace».Short (implode (lit "::"))))
                      [ast.Con (some («namespace».Short (implode (lit "Tuple"))))
                          [ast.Con (some («namespace».Short (implode (lit "::"))))
                              [ast.App Opapp
                                  [Ident («namespace».Short (implode (lit "display_num_as_varn"))),
                                    ast.App (Arith ast.Add IntT)
                                      [Ident («namespace».Short (implode (lit "v4"))),
                                        Ident («namespace».Short (implode (lit "v5")))]],
                                ast.Con (some («namespace».Short (implode (lit "::"))))
                                  [ast.Con (some («namespace».Short (implode (lit "String_1"))))
                                      [ast.Lit (StrLit (implode (lit "<-")))],
                                    ast.Con (some («namespace».Short (implode (lit "::"))))
                                      [ast.App Opapp
                                          [ast.App Opapp
                                              [ast.App Opapp
                                                  [Ident («namespace».Short (implode (lit "bvi_to_display"))),
                                                    Ident («namespace».Short (implode (lit "v3")))],
                                                Ident («namespace».Short (implode (lit "v4")))],
                                            Ident («namespace».Short (implode (lit "v2")))],
                                        ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                        ast.App Opapp
                          [ast.App Opapp
                              [ast.App Opapp
                                  [ast.App Opapp
                                      [Ident («namespace».Short (implode (lit "bvi_to_display_lets"))),
                                        Ident («namespace».Short (implode (lit "v3")))],
                                    Ident («namespace».Short (implode (lit "v4")))],
                                ast.Let (some (implode (lit "k")))
                                  (ast.App (Arith ast.Sub IntT)
                                    [Ident («namespace».Short (implode (lit "v5"))), ast.Lit (IntLit (int_of_num 1))])
                                  (ast.If
                                    (ast.App (Test (Compare Lt) IntT)
                                      [Ident («namespace».Short (implode (lit "k"))), ast.Lit (IntLit (int_of_num 0))])
                                    (ast.Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k")))))],
                            Ident («namespace».Short (implode (lit "v1")))]])]))))]
    (implode (lit "bvi_to_display_list"))

/- HOL4: bvi_to_display_v =
  Recclosure (merge_env explorerProg_env_91 (merge_env decProg_env_4 init_env))
    [(«bvi_to_display»,«v25»,
      Fun «v26»
        (Fun «v27»
           (Mat (Var (Short «v27»))
              [(Pcon (SOME (Short «Var_2»)) [Pvar «v1»],
                Con (SOME (Short «Item»))
                  [Con (SOME (Short «None»)) []; Lit (StrLit «var»);
                   Con (SOME (Short «::»))
                     [App Opapp
                        [Var (Short «display_num_as_varn»);
                         Let (SOME «k»)
                           (App (Arith Sub IntT)
                              [Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v26»); Var (Short «v1»)])
                                 (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                                    (Var (Short «k»))); Lit (IntLit 1)])
                           (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                              (Var (Short «k»)))]; Con (SOME (Short «[]»)) []]]);
               (Pcon (SOME (Short «If_3»)) [Pvar «v4»; Pvar «v3»; Pvar «v2»],
                Con (SOME (Short «Item»))
                  [Con (SOME (Short «None»)) []; Lit (StrLit «if»);
                   Con (SOME (Short «::»))
                     [App Opapp
                        [App Opapp [App Opapp [Var (Short «bvi_to_display»); Var (Short «v25»)]; Var (Short «v26»)];
                         Var (Short «v4»)];
                      Con (SOME (Short «::»))
                        [App Opapp
                           [App Opapp [App Opapp [Var (Short «bvi_to_display»); Var (Short «v25»)]; Var (Short «v26»)];
                            Var (Short «v3»)];
                         Con (SOME (Short «::»))
                           [App Opapp
                              [App Opapp
                                 [App Opapp [Var (Short «bvi_to_display»); Var (Short «v25»)]; Var (Short «v26»)];
                               Var (Short «v2»)]; Con (SOME (Short «[]»)) []]]]]);
               (Pcon (SOME (Short «Let_2»)) [Pvar «v6»; Pvar «v5»],
                App Opapp
                  [App Opapp [Var (Short «separate_lines»); Lit (StrLit «let»)];
                   App ListAppend
                     [App Opapp
                        [App Opapp
                           [App Opapp
                              [App Opapp [Var (Short «bvi_to_display_lets»); Var (Short «v25»)]; Var (Short «v26»)];
                            Let (SOME «k»)
                              (App (Arith Sub IntT)
                                 [App Opapp [Var (Long «List» (Short «length»)); Var (Short «v6»)]; Lit (IntLit 1)])
                              (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                                 (Var (Short «k»)))]; Var (Short «v6»)];
                      Con (SOME (Short «::»))
                        [App Opapp
                           [App Opapp
                              [App Opapp [Var (Short «bvi_to_display»); Var (Short «v25»)];
                               App (Arith Add IntT)
                                 [Var (Short «v26»); App Opapp [Var (Long «List» (Short «length»)); Var (Short «v6»)]]];
                            Var (Short «v5»)]; Con (SOME (Short «[]»)) []]]]);
               (Pcon (SOME (Short «Raise_3»)) [Pvar «v7»],
                Con (SOME (Short «Item»))
                  [Con (SOME (Short «None»)) []; Lit (StrLit «raise»);
                   Con (SOME (Short «::»))
                     [App Opapp
                        [App Opapp [App Opapp [Var (Short «bvi_to_display»); Var (Short «v25»)]; Var (Short «v26»)];
                         Var (Short «v7»)]; Con (SOME (Short «[]»)) []]]);
               (Pcon (SOME (Short «Tick_3»)) [Pvar «v8»],
                Con (SOME (Short «Item»))
                  [Con (SOME (Short «None»)) []; Lit (StrLit «tick»);
                   Con (SOME (Short «::»))
                     [App Opapp
                        [App Opapp [App Opapp [Var (Short «bvi_to_display»); Var (Short «v25»)]; Var (Short «v26»)];
                         Var (Short «v8»)]; Con (SOME (Short «[]»)) []]]);
               (Pcon (SOME (Short «Call_3»)) [Pvar «v13»; Pvar «v12»; Pvar «v11»; Pvar «v10»],
                Con (SOME (Short «Item»))
                  [Con (SOME (Short «None»)) []; Lit (StrLit «call»);
                   App ListAppend
                     [Con (SOME (Short «::»))
                        [Con (SOME (Short «String_1»))
                           [App Opapp [App Opapp [Var (Short «attach_name»); Var (Short «v25»)]; Var (Short «v12»)]];
                         App Opapp
                           [App Opapp
                              [App Opapp [Var (Short «bvi_to_display_list»); Var (Short «v25»)]; Var (Short «v26»)];
                            Var (Short «v11»)]];
                      Mat (Var (Short «v10»))
                        [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «[]»)) []);
                         (Pcon (SOME (Short «Some»)) [Pvar «v9»],
                          Con (SOME (Short «::»))
                            [Con (SOME (Short «Item»))
                               [Con (SOME (Short «None»)) []; Lit (StrLit «handler»);
                                Con (SOME (Short «::»))
                                  [App Opapp [Var (Short «display_num_as_varn»); Var (Short «v26»)];
                                   Con (SOME (Short «::»))
                                     [App Opapp [Var (Short «empty_item»); Lit (StrLit «->»)];
                                      Con (SOME (Short «::»))
                                        [App Opapp
                                           [App Opapp
                                              [App Opapp [Var (Short «bvi_to_display»); Var (Short «v25»)];
                                               App (Arith Add IntT) [Var (Short «v26»); Lit (IntLit 1)]];
                                            Var (Short «v9»)]; Con (SOME (Short «[]»)) []]]]];
                             Con (SOME (Short «[]»)) []])]]]);
               (Pcon (SOME (Short «Force_2»)) [Pvar «v15»; Pvar «v14»],
                Con (SOME (Short «Item»))
                  [Con (SOME (Short «None»)) []; Lit (StrLit «force»);
                   Con (SOME (Short «::»))
                     [App Opapp
                        [Var (Short «display_num_as_varn»);
                         Let (SOME «k»)
                           (App (Arith Sub IntT)
                              [Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v26»); Var (Short «v14»)])
                                 (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                                    (Var (Short «k»))); Lit (IntLit 1)])
                           (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                              (Var (Short «k»)))];
                      Con (SOME (Short «::»))
                        [Con (SOME (Short «String_1»))
                           [App Opapp
                              [App Opapp [Var (Short «attach_name»); Var (Short «v25»)];
                               Con (SOME (Short «Some»)) [Var (Short «v15»)]]]; Con (SOME (Short «[]»)) []]]]);
               (Pcon (SOME (Short «Op_1»)) [Pvar «v17»; Pvar «v16»],
                Con (SOME (Short «Item»))
                  [Con (SOME (Short «None»)) []; Lit (StrLit «op»);
                   Con (SOME (Short «::»))
                     [App Opapp [App Opapp [Var (Short «clos_op_to_display»); Var (Short «v25»)]; Var (Short «v17»)];
                      App Opapp
                        [App Opapp [App Opapp [Var (Short «bvi_to_display_list»); Var (Short «v25»)]; Var (Short «v26»)];
                         Var (Short «v16»)]]]);
               (Pcon (SOME (Short «Letcall»)) [Pvar «v23»; Pvar «v22»; Pvar «v21»; Pvar «v20»; Pvar «v19»],
                App Opapp
                  [App Opapp [Var (Short «separate_lines»); Lit (StrLit «letcall»)];
                   Con (SOME (Short «::»))
                     [Con (SOME (Short «Item»))
                        [Con (SOME (Short «None»)) []; Lit (StrLit «call»);
                         Con (SOME (Short «::»))
                           [Con (SOME (Short «String_1»))
                              [App Opapp
                                 [App Opapp [Var (Short «attach_name»); Var (Short «v25»)];
                                  Con (SOME (Short «Some»)) [Var (Short «v21»)]]];
                            App Opapp
                              [App Opapp
                                 [App Opapp [Var (Short «bvi_to_display_list»); Var (Short «v25»)]; Var (Short «v26»)];
                               Var (Short «v20»)]]];
                      Con (SOME (Short «::»))
                        [Con (SOME (Short «Tuple»))
                           [App Opapp
                              [Var (Long «List» (Short «rev»));
                               App Opapp
                                 [App Opapp
                                    [Var (Long «List» (Short «genlist»));
                                     Fun «v18»
                                       (App Opapp
                                          [Var (Short «display_num_as_varn»);
                                           App (Arith Add IntT) [Var (Short «v26»); Var (Short «v18»)]])];
                                  Var (Short «v23»)]]];
                         Con (SOME (Short «::»))
                           [App Opapp
                              [App Opapp
                                 [App Opapp [Var (Short «bvi_to_display»); Var (Short «v25»)];
                                  App (Arith Add IntT) [Var (Short «v26»); Var (Short «v23»)]]; Var (Short «v19»)];
                            Con (SOME (Short «[]»)) []]]]]);
               (Pcon (SOME (Short «Return_2»)) [Pvar «v24»],
                Con (SOME (Short «Item»))
                  [Con (SOME (Short «None»)) []; Lit (StrLit «return»);
                   App Opapp
                     [App Opapp [App Opapp [Var (Short «bvi_to_display_list»); Var (Short «v25»)]; Var (Short «v26»)];
                      Var (Short «v24»)]])])));
     («bvi_to_display_list»,«v3»,
      Fun «v4»
        (Fun «v5»
           (Mat (Var (Short «v5»))
              [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
               (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
                Con (SOME (Short «::»))
                  [App Opapp
                     [App Opapp [App Opapp [Var (Short «bvi_to_display»); Var (Short «v3»)]; Var (Short «v4»)];
                      Var (Short «v2»)];
                   App Opapp
                     [App Opapp [App Opapp [Var (Short «bvi_to_display_list»); Var (Short «v3»)]; Var (Short «v4»)];
                      Var (Short «v1»)]])])));
     («bvi_to_display_lets»,«v3»,
      Fun «v4»
        (Fun «v5»
           (Fun «v6»
              (Mat (Var (Short «v6»))
                 [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
                  (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
                   Con (SOME (Short «::»))
                     [Con (SOME (Short «Tuple»))
                        [Con (SOME (Short «::»))
                           [App Opapp
                              [Var (Short «display_num_as_varn»);
                               App (Arith Add IntT) [Var (Short «v4»); Var (Short «v5»)]];
                            Con (SOME (Short «::»))
                              [Con (SOME (Short «String_1»)) [Lit (StrLit «<-»)];
                               Con (SOME (Short «::»))
                                 [App Opapp
                                    [App Opapp
                                       [App Opapp [Var (Short «bvi_to_display»); Var (Short «v3»)]; Var (Short «v4»)];
                                     Var (Short «v2»)]; Con (SOME (Short «[]»)) []]]]];
                      App Opapp
                        [App Opapp
                           [App Opapp
                              [App Opapp [Var (Short «bvi_to_display_lets»); Var (Short «v3»)]; Var (Short «v4»)];
                            Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v5»); Lit (IntLit 1)])
                              (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                                 (Var (Short «k»)))]; Var (Short «v1»)]])]))))] «bvi_to_display» -/
def bvi_to_display_v : v :=
  Recclosure (merge_env explorerProg_env_91 (merge_env decProg_env_4 init_env))
    [(implode (lit "bvi_to_display"), implode (lit "v25"),
        ast.Fun (implode (lit "v26"))
          (ast.Fun (implode (lit "v27"))
            (ast.Mat (Ident («namespace».Short (implode (lit "v27"))))
              [(ast.Pcon (some («namespace».Short (implode (lit "Var_2")))) [ast.Pvar (implode (lit "v1"))],
                  ast.Con (some («namespace».Short (implode (lit "Item"))))
                    [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                      ast.Lit (StrLit (implode (lit "var"))),
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.App Opapp
                            [Ident («namespace».Short (implode (lit "display_num_as_varn"))),
                              ast.Let (some (implode (lit "k")))
                                (ast.App (Arith ast.Sub IntT)
                                  [ast.Let (some (implode (lit "k")))
                                      (ast.App (Arith ast.Sub IntT)
                                        [Ident («namespace».Short (implode (lit "v26"))),
                                          Ident («namespace».Short (implode (lit "v1")))])
                                      (ast.If
                                        (ast.App (Test (Compare Lt) IntT)
                                          [Ident («namespace».Short (implode (lit "k"))),
                                            ast.Lit (IntLit (int_of_num 0))])
                                        (ast.Lit (IntLit (int_of_num 0)))
                                        (Ident («namespace».Short (implode (lit "k"))))),
                                    ast.Lit (IntLit (int_of_num 1))])
                                (ast.If
                                  (ast.App (Test (Compare Lt) IntT)
                                    [Ident («namespace».Short (implode (lit "k"))), ast.Lit (IntLit (int_of_num 0))])
                                  (ast.Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k")))))],
                          ast.Con (some («namespace».Short (implode (lit "[]")))) []]]),
                (ast.Pcon (some («namespace».Short (implode (lit "If_3"))))
                    [ast.Pvar (implode (lit "v4")), ast.Pvar (implode (lit "v3")), ast.Pvar (implode (lit "v2"))],
                  ast.Con (some («namespace».Short (implode (lit "Item"))))
                    [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                      ast.Lit (StrLit (implode (lit "if"))),
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.App Opapp
                            [ast.App Opapp
                                [ast.App Opapp
                                    [Ident («namespace».Short (implode (lit "bvi_to_display"))),
                                      Ident («namespace».Short (implode (lit "v25")))],
                                  Ident («namespace».Short (implode (lit "v26")))],
                              Ident («namespace».Short (implode (lit "v4")))],
                          ast.Con (some («namespace».Short (implode (lit "::"))))
                            [ast.App Opapp
                                [ast.App Opapp
                                    [ast.App Opapp
                                        [Ident («namespace».Short (implode (lit "bvi_to_display"))),
                                          Ident («namespace».Short (implode (lit "v25")))],
                                      Ident («namespace».Short (implode (lit "v26")))],
                                  Ident («namespace».Short (implode (lit "v3")))],
                              ast.Con (some («namespace».Short (implode (lit "::"))))
                                [ast.App Opapp
                                    [ast.App Opapp
                                        [ast.App Opapp
                                            [Ident («namespace».Short (implode (lit "bvi_to_display"))),
                                              Ident («namespace».Short (implode (lit "v25")))],
                                          Ident («namespace».Short (implode (lit "v26")))],
                                      Ident («namespace».Short (implode (lit "v2")))],
                                  ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
                (ast.Pcon (some («namespace».Short (implode (lit "Let_2"))))
                    [ast.Pvar (implode (lit "v6")), ast.Pvar (implode (lit "v5"))],
                  ast.App Opapp
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "separate_lines"))),
                          ast.Lit (StrLit (implode (lit "let")))],
                      ast.App ListAppend
                        [ast.App Opapp
                            [ast.App Opapp
                                [ast.App Opapp
                                    [ast.App Opapp
                                        [Ident («namespace».Short (implode (lit "bvi_to_display_lets"))),
                                          Ident («namespace».Short (implode (lit "v25")))],
                                      Ident («namespace».Short (implode (lit "v26")))],
                                  ast.Let (some (implode (lit "k")))
                                    (ast.App (Arith ast.Sub IntT)
                                      [ast.App Opapp
                                          [Ident
                                              («namespace».Long (implode (lit "List"))
                                                («namespace».Short (implode (lit "length")))),
                                            Ident («namespace».Short (implode (lit "v6")))],
                                        ast.Lit (IntLit (int_of_num 1))])
                                    (ast.If
                                      (ast.App (Test (Compare Lt) IntT)
                                        [Ident («namespace».Short (implode (lit "k"))),
                                          ast.Lit (IntLit (int_of_num 0))])
                                      (ast.Lit (IntLit (int_of_num 0)))
                                      (Ident («namespace».Short (implode (lit "k")))))],
                              Ident («namespace».Short (implode (lit "v6")))],
                          ast.Con (some («namespace».Short (implode (lit "::"))))
                            [ast.App Opapp
                                [ast.App Opapp
                                    [ast.App Opapp
                                        [Ident («namespace».Short (implode (lit "bvi_to_display"))),
                                          Ident («namespace».Short (implode (lit "v25")))],
                                      ast.App (Arith ast.Add IntT)
                                        [Ident («namespace».Short (implode (lit "v26"))),
                                          ast.App Opapp
                                            [Ident
                                                («namespace».Long (implode (lit "List"))
                                                  («namespace».Short (implode (lit "length")))),
                                              Ident («namespace».Short (implode (lit "v6")))]]],
                                  Ident («namespace».Short (implode (lit "v5")))],
                              ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]),
                (ast.Pcon (some («namespace».Short (implode (lit "Raise_3")))) [ast.Pvar (implode (lit "v7"))],
                  ast.Con (some («namespace».Short (implode (lit "Item"))))
                    [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                      ast.Lit (StrLit (implode (lit "raise"))),
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.App Opapp
                            [ast.App Opapp
                                [ast.App Opapp
                                    [Ident («namespace».Short (implode (lit "bvi_to_display"))),
                                      Ident («namespace».Short (implode (lit "v25")))],
                                  Ident («namespace».Short (implode (lit "v26")))],
                              Ident («namespace».Short (implode (lit "v7")))],
                          ast.Con (some («namespace».Short (implode (lit "[]")))) []]]),
                (ast.Pcon (some («namespace».Short (implode (lit "Tick_3")))) [ast.Pvar (implode (lit "v8"))],
                  ast.Con (some («namespace».Short (implode (lit "Item"))))
                    [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                      ast.Lit (StrLit (implode (lit "tick"))),
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.App Opapp
                            [ast.App Opapp
                                [ast.App Opapp
                                    [Ident («namespace».Short (implode (lit "bvi_to_display"))),
                                      Ident («namespace».Short (implode (lit "v25")))],
                                  Ident («namespace».Short (implode (lit "v26")))],
                              Ident («namespace».Short (implode (lit "v8")))],
                          ast.Con (some («namespace».Short (implode (lit "[]")))) []]]),
                (ast.Pcon (some («namespace».Short (implode (lit "Call_3"))))
                    [ast.Pvar (implode (lit "v13")), ast.Pvar (implode (lit "v12")), ast.Pvar (implode (lit "v11")),
                      ast.Pvar (implode (lit "v10"))],
                  ast.Con (some («namespace».Short (implode (lit "Item"))))
                    [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                      ast.Lit (StrLit (implode (lit "call"))),
                      ast.App ListAppend
                        [ast.Con (some («namespace».Short (implode (lit "::"))))
                            [ast.Con (some («namespace».Short (implode (lit "String_1"))))
                                [ast.App Opapp
                                    [ast.App Opapp
                                        [Ident («namespace».Short (implode (lit "attach_name"))),
                                          Ident («namespace».Short (implode (lit "v25")))],
                                      Ident («namespace».Short (implode (lit "v12")))]],
                              ast.App Opapp
                                [ast.App Opapp
                                    [ast.App Opapp
                                        [Ident («namespace».Short (implode (lit "bvi_to_display_list"))),
                                          Ident («namespace».Short (implode (lit "v25")))],
                                      Ident («namespace».Short (implode (lit "v26")))],
                                  Ident («namespace».Short (implode (lit "v11")))]],
                          ast.Mat (Ident («namespace».Short (implode (lit "v10"))))
                            [(ast.Pcon (some («namespace».Short (implode (lit "None")))) [],
                                ast.Con (some («namespace».Short (implode (lit "[]")))) []),
                              (ast.Pcon (some («namespace».Short (implode (lit "Some"))))
                                  [ast.Pvar (implode (lit "v9"))],
                                ast.Con (some («namespace».Short (implode (lit "::"))))
                                  [ast.Con (some («namespace».Short (implode (lit "Item"))))
                                      [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                                        ast.Lit (StrLit (implode (lit "handler"))),
                                        ast.Con (some («namespace».Short (implode (lit "::"))))
                                          [ast.App Opapp
                                              [Ident («namespace».Short (implode (lit "display_num_as_varn"))),
                                                Ident («namespace».Short (implode (lit "v26")))],
                                            ast.Con (some («namespace».Short (implode (lit "::"))))
                                              [ast.App Opapp
                                                  [Ident («namespace».Short (implode (lit "empty_item"))),
                                                    ast.Lit (StrLit (implode (lit "->")))],
                                                ast.Con (some («namespace».Short (implode (lit "::"))))
                                                  [ast.App Opapp
                                                      [ast.App Opapp
                                                          [ast.App Opapp
                                                              [Ident
                                                                  («namespace».Short (implode (lit "bvi_to_display"))),
                                                                Ident («namespace».Short (implode (lit "v25")))],
                                                            ast.App (Arith ast.Add IntT)
                                                              [Ident («namespace».Short (implode (lit "v26"))),
                                                                ast.Lit (IntLit (int_of_num 1))]],
                                                        Ident («namespace».Short (implode (lit "v9")))],
                                                    ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                                    ast.Con (some («namespace».Short (implode (lit "[]")))) []])]]]),
                (ast.Pcon (some («namespace».Short (implode (lit "Force_2"))))
                    [ast.Pvar (implode (lit "v15")), ast.Pvar (implode (lit "v14"))],
                  ast.Con (some («namespace».Short (implode (lit "Item"))))
                    [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                      ast.Lit (StrLit (implode (lit "force"))),
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.App Opapp
                            [Ident («namespace».Short (implode (lit "display_num_as_varn"))),
                              ast.Let (some (implode (lit "k")))
                                (ast.App (Arith ast.Sub IntT)
                                  [ast.Let (some (implode (lit "k")))
                                      (ast.App (Arith ast.Sub IntT)
                                        [Ident («namespace».Short (implode (lit "v26"))),
                                          Ident («namespace».Short (implode (lit "v14")))])
                                      (ast.If
                                        (ast.App (Test (Compare Lt) IntT)
                                          [Ident («namespace».Short (implode (lit "k"))),
                                            ast.Lit (IntLit (int_of_num 0))])
                                        (ast.Lit (IntLit (int_of_num 0)))
                                        (Ident («namespace».Short (implode (lit "k"))))),
                                    ast.Lit (IntLit (int_of_num 1))])
                                (ast.If
                                  (ast.App (Test (Compare Lt) IntT)
                                    [Ident («namespace».Short (implode (lit "k"))), ast.Lit (IntLit (int_of_num 0))])
                                  (ast.Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k")))))],
                          ast.Con (some («namespace».Short (implode (lit "::"))))
                            [ast.Con (some («namespace».Short (implode (lit "String_1"))))
                                [ast.App Opapp
                                    [ast.App Opapp
                                        [Ident («namespace».Short (implode (lit "attach_name"))),
                                          Ident («namespace».Short (implode (lit "v25")))],
                                      ast.Con (some («namespace».Short (implode (lit "Some"))))
                                        [Ident («namespace».Short (implode (lit "v15")))]]],
                              ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]),
                (ast.Pcon (some («namespace».Short (implode (lit "Op_1"))))
                    [ast.Pvar (implode (lit "v17")), ast.Pvar (implode (lit "v16"))],
                  ast.Con (some («namespace».Short (implode (lit "Item"))))
                    [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                      ast.Lit (StrLit (implode (lit "op"))),
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.App Opapp
                            [ast.App Opapp
                                [Ident («namespace».Short (implode (lit "clos_op_to_display"))),
                                  Ident («namespace».Short (implode (lit "v25")))],
                              Ident («namespace».Short (implode (lit "v17")))],
                          ast.App Opapp
                            [ast.App Opapp
                                [ast.App Opapp
                                    [Ident («namespace».Short (implode (lit "bvi_to_display_list"))),
                                      Ident («namespace».Short (implode (lit "v25")))],
                                  Ident («namespace».Short (implode (lit "v26")))],
                              Ident («namespace».Short (implode (lit "v16")))]]]),
                (ast.Pcon (some («namespace».Short (implode (lit "Letcall"))))
                    [ast.Pvar (implode (lit "v23")), ast.Pvar (implode (lit "v22")), ast.Pvar (implode (lit "v21")),
                      ast.Pvar (implode (lit "v20")), ast.Pvar (implode (lit "v19"))],
                  ast.App Opapp
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "separate_lines"))),
                          ast.Lit (StrLit (implode (lit "letcall")))],
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.Con (some («namespace».Short (implode (lit "Item"))))
                            [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                              ast.Lit (StrLit (implode (lit "call"))),
                              ast.Con (some («namespace».Short (implode (lit "::"))))
                                [ast.Con (some («namespace».Short (implode (lit "String_1"))))
                                    [ast.App Opapp
                                        [ast.App Opapp
                                            [Ident («namespace».Short (implode (lit "attach_name"))),
                                              Ident («namespace».Short (implode (lit "v25")))],
                                          ast.Con (some («namespace».Short (implode (lit "Some"))))
                                            [Ident («namespace».Short (implode (lit "v21")))]]],
                                  ast.App Opapp
                                    [ast.App Opapp
                                        [ast.App Opapp
                                            [Ident («namespace».Short (implode (lit "bvi_to_display_list"))),
                                              Ident («namespace».Short (implode (lit "v25")))],
                                          Ident («namespace».Short (implode (lit "v26")))],
                                      Ident («namespace».Short (implode (lit "v20")))]]],
                          ast.Con (some («namespace».Short (implode (lit "::"))))
                            [ast.Con (some («namespace».Short (implode (lit "Tuple"))))
                                [ast.App Opapp
                                    [Ident
                                        («namespace».Long (implode (lit "List"))
                                          («namespace».Short (implode (lit "rev")))),
                                      ast.App Opapp
                                        [ast.App Opapp
                                            [Ident
                                                («namespace».Long (implode (lit "List"))
                                                  («namespace».Short (implode (lit "genlist")))),
                                              ast.Fun (implode (lit "v18"))
                                                (ast.App Opapp
                                                  [Ident («namespace».Short (implode (lit "display_num_as_varn"))),
                                                    ast.App (Arith ast.Add IntT)
                                                      [Ident («namespace».Short (implode (lit "v26"))),
                                                        Ident («namespace».Short (implode (lit "v18")))]])],
                                          Ident («namespace».Short (implode (lit "v23")))]]],
                              ast.Con (some («namespace».Short (implode (lit "::"))))
                                [ast.App Opapp
                                    [ast.App Opapp
                                        [ast.App Opapp
                                            [Ident («namespace».Short (implode (lit "bvi_to_display"))),
                                              Ident («namespace».Short (implode (lit "v25")))],
                                          ast.App (Arith ast.Add IntT)
                                            [Ident («namespace».Short (implode (lit "v26"))),
                                              Ident («namespace».Short (implode (lit "v23")))]],
                                      Ident («namespace».Short (implode (lit "v19")))],
                                  ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
                (ast.Pcon (some («namespace».Short (implode (lit "Return_2")))) [ast.Pvar (implode (lit "v24"))],
                  ast.Con (some («namespace».Short (implode (lit "Item"))))
                    [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                      ast.Lit (StrLit (implode (lit "return"))),
                      ast.App Opapp
                        [ast.App Opapp
                            [ast.App Opapp
                                [Ident («namespace».Short (implode (lit "bvi_to_display_list"))),
                                  Ident («namespace».Short (implode (lit "v25")))],
                              Ident («namespace».Short (implode (lit "v26")))],
                          Ident («namespace».Short (implode (lit "v24")))]])]))),
      (implode (lit "bvi_to_display_list"), implode (lit "v3"),
        ast.Fun (implode (lit "v4"))
          (ast.Fun (implode (lit "v5"))
            (ast.Mat (Ident («namespace».Short (implode (lit "v5"))))
              [(ast.Pcon (some («namespace».Short (implode (lit "[]")))) [],
                  ast.Con (some («namespace».Short (implode (lit "[]")))) []),
                (ast.Pcon (some («namespace».Short (implode (lit "::"))))
                    [ast.Pvar (implode (lit "v2")), ast.Pvar (implode (lit "v1"))],
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.App Opapp
                        [ast.App Opapp
                            [ast.App Opapp
                                [Ident («namespace».Short (implode (lit "bvi_to_display"))),
                                  Ident («namespace».Short (implode (lit "v3")))],
                              Ident («namespace».Short (implode (lit "v4")))],
                          Ident («namespace».Short (implode (lit "v2")))],
                      ast.App Opapp
                        [ast.App Opapp
                            [ast.App Opapp
                                [Ident («namespace».Short (implode (lit "bvi_to_display_list"))),
                                  Ident («namespace».Short (implode (lit "v3")))],
                              Ident («namespace».Short (implode (lit "v4")))],
                          Ident («namespace».Short (implode (lit "v1")))]])]))),
      (implode (lit "bvi_to_display_lets"), implode (lit "v3"),
        ast.Fun (implode (lit "v4"))
          (ast.Fun (implode (lit "v5"))
            (ast.Fun (implode (lit "v6"))
              (ast.Mat (Ident («namespace».Short (implode (lit "v6"))))
                [(ast.Pcon (some («namespace».Short (implode (lit "[]")))) [],
                    ast.Con (some («namespace».Short (implode (lit "[]")))) []),
                  (ast.Pcon (some («namespace».Short (implode (lit "::"))))
                      [ast.Pvar (implode (lit "v2")), ast.Pvar (implode (lit "v1"))],
                    ast.Con (some («namespace».Short (implode (lit "::"))))
                      [ast.Con (some («namespace».Short (implode (lit "Tuple"))))
                          [ast.Con (some («namespace».Short (implode (lit "::"))))
                              [ast.App Opapp
                                  [Ident («namespace».Short (implode (lit "display_num_as_varn"))),
                                    ast.App (Arith ast.Add IntT)
                                      [Ident («namespace».Short (implode (lit "v4"))),
                                        Ident («namespace».Short (implode (lit "v5")))]],
                                ast.Con (some («namespace».Short (implode (lit "::"))))
                                  [ast.Con (some («namespace».Short (implode (lit "String_1"))))
                                      [ast.Lit (StrLit (implode (lit "<-")))],
                                    ast.Con (some («namespace».Short (implode (lit "::"))))
                                      [ast.App Opapp
                                          [ast.App Opapp
                                              [ast.App Opapp
                                                  [Ident («namespace».Short (implode (lit "bvi_to_display"))),
                                                    Ident («namespace».Short (implode (lit "v3")))],
                                                Ident («namespace».Short (implode (lit "v4")))],
                                            Ident («namespace».Short (implode (lit "v2")))],
                                        ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                        ast.App Opapp
                          [ast.App Opapp
                              [ast.App Opapp
                                  [ast.App Opapp
                                      [Ident («namespace».Short (implode (lit "bvi_to_display_lets"))),
                                        Ident («namespace».Short (implode (lit "v3")))],
                                    Ident («namespace».Short (implode (lit "v4")))],
                                ast.Let (some (implode (lit "k")))
                                  (ast.App (Arith ast.Sub IntT)
                                    [Ident («namespace».Short (implode (lit "v5"))), ast.Lit (IntLit (int_of_num 1))])
                                  (ast.If
                                    (ast.App (Test (Compare Lt) IntT)
                                      [Ident («namespace».Short (implode (lit "k"))), ast.Lit (IntLit (int_of_num 0))])
                                    (ast.Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k")))))],
                            Ident («namespace».Short (implode (lit "v1")))]])]))))]
    (implode (lit "bvi_to_display"))

/- HOL4: explorerProg_env_92 =
  write «bvi_to_display» bvi_to_display_v
    (write «bvi_to_display_list» bvi_to_display_list_v
       (write «bvi_to_display_lets» bvi_to_display_lets_v explorerProg_env_91)) -/
def explorerProg_env_92 : sem_env v :=
  write (implode (lit "bvi_to_display")) bvi_to_display_v
    (write (implode (lit "bvi_to_display_list")) bvi_to_display_list_v
      (write (implode (lit "bvi_to_display_lets")) bvi_to_display_lets_v explorerProg_env_91))

/- HOL4: bvi_fun_to_display_v =
  Closure (merge_env explorerProg_env_92 (merge_env decProg_env_4 init_env)) «v7»
    (Fun «v8»
       (Mat (Var (Short «v8»))
          [(Pcon NONE [Pvar «v6»; Pvar «v5»],
            Mat (Var (Short «v5»))
              [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                Mat (Var (Short «v3»))
                  [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                    Con (SOME (Short «Tuple»))
                      [Con (SOME (Short «::»))
                         [Con (SOME (Short «String_1»)) [Lit (StrLit «func»)];
                          Con (SOME (Short «::»))
                            [Con (SOME (Short «String_1»))
                               [App Opapp
                                  [App Opapp [Var (Short «attach_name»); Var (Short «v7»)];
                                   Con (SOME (Short «Some»)) [Var (Short «v6»)]]];
                             Con (SOME (Short «::»))
                               [Con (SOME (Short «Tuple»))
                                  [App Opapp
                                     [Var (Long «List» (Short «rev»));
                                      App Opapp
                                        [App Opapp
                                           [Var (Long «List» (Short «genlist»)); Var (Short «display_num_as_varn»)];
                                         Var (Short «v4»)]]];
                                Con (SOME (Short «::»))
                                  [App Opapp
                                     [App Opapp
                                        [App Opapp [Var (Short «bvi_to_display»); Var (Short «v7»)]; Var (Short «v4»)];
                                      Var (Short «v2»)]; Con (SOME (Short «[]»)) []]]]]])])])])) -/
def bvi_fun_to_display_v : v :=
  Closure (merge_env explorerProg_env_92 (merge_env decProg_env_4 init_env)) (implode (lit "v7"))
    (ast.Fun (implode (lit "v8"))
      (ast.Mat (Ident («namespace».Short (implode (lit "v8"))))
        [(ast.Pcon none [ast.Pvar (implode (lit "v6")), ast.Pvar (implode (lit "v5"))],
            ast.Mat (Ident («namespace».Short (implode (lit "v5"))))
              [(ast.Pcon none [ast.Pvar (implode (lit "v4")), ast.Pvar (implode (lit "v3"))],
                  ast.Mat (Ident («namespace».Short (implode (lit "v3"))))
                    [(ast.Pcon none [ast.Pvar (implode (lit "v2")), ast.Pvar (implode (lit "v1"))],
                        ast.Con (some («namespace».Short (implode (lit "Tuple"))))
                          [ast.Con (some («namespace».Short (implode (lit "::"))))
                              [ast.Con (some («namespace».Short (implode (lit "String_1"))))
                                  [ast.Lit (StrLit (implode (lit "func")))],
                                ast.Con (some («namespace».Short (implode (lit "::"))))
                                  [ast.Con (some («namespace».Short (implode (lit "String_1"))))
                                      [ast.App Opapp
                                          [ast.App Opapp
                                              [Ident («namespace».Short (implode (lit "attach_name"))),
                                                Ident («namespace».Short (implode (lit "v7")))],
                                            ast.Con (some («namespace».Short (implode (lit "Some"))))
                                              [Ident («namespace».Short (implode (lit "v6")))]]],
                                    ast.Con (some («namespace».Short (implode (lit "::"))))
                                      [ast.Con (some («namespace».Short (implode (lit "Tuple"))))
                                          [ast.App Opapp
                                              [Ident
                                                  («namespace».Long (implode (lit "List"))
                                                    («namespace».Short (implode (lit "rev")))),
                                                ast.App Opapp
                                                  [ast.App Opapp
                                                      [Ident
                                                          («namespace».Long (implode (lit "List"))
                                                            («namespace».Short (implode (lit "genlist")))),
                                                        Ident
                                                          («namespace».Short (implode (lit "display_num_as_varn")))],
                                                    Ident («namespace».Short (implode (lit "v4")))]]],
                                        ast.Con (some («namespace».Short (implode (lit "::"))))
                                          [ast.App Opapp
                                              [ast.App Opapp
                                                  [ast.App Opapp
                                                      [Ident («namespace».Short (implode (lit "bvi_to_display"))),
                                                        Ident («namespace».Short (implode (lit "v7")))],
                                                    Ident («namespace».Short (implode (lit "v4")))],
                                                Ident («namespace».Short (implode (lit "v2")))],
                                            ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]]])])])]))

/- HOL4: explorerProg_env_93 = write «bvi_fun_to_display» bvi_fun_to_display_v explorerProg_env_92 -/
def explorerProg_env_93 : sem_env v :=
  write (implode (lit "bvi_fun_to_display")) bvi_fun_to_display_v explorerProg_env_92

/- HOL4: bvi_to_strs_v =
  Closure (merge_env explorerProg_env_93 (merge_env decProg_env_4 init_env)) «v11»
    (Let (SOME «v1»)
       (App Opapp
          [Var (Short «sptree_fromalist»);
           App Opapp
             [App Opapp
                [Var (Long «List» (Short «map»));
                 Fun «v10»
                   (Mat (Var (Short «v10»))
                      [(Pcon NONE [Pvar «v9»; Pvar «v8»],
                        Mat (Var (Short «v8»))
                          [(Pcon NONE [Pvar «v7»; Pvar «v6»],
                            Mat (Var (Short «v6»))
                              [(Pcon NONE [Pvar «v5»; Pvar «v4»],
                                Con NONE
                                  [Var (Short «v9»);
                                   Mat (Var (Short «v4»))
                                     [(Pcon (SOME (Short «Metadata»)) [Pvar «v3»; Pvar «v2»],Var (Short «v3»))]])])])])];
              Var (Short «v11»)]])
       (App Opapp
          [App Opapp
             [Var (Short «map_to_append»);
              App Opapp
                [App Opapp
                   [Var (Short «o»); App Opapp [Var (Long «Sexp» (Short «str_tree_to_strings»)); Lit (StrLit «\n\n»)]];
                 App Opapp
                   [App Opapp [Var (Short «o»); Var (Short «display_to_str_tree»)];
                    App Opapp [Var (Short «bvi_fun_to_display»); Var (Short «v1»)]]]]; Var (Short «v11»)])) -/
def bvi_to_strs_v : v :=
  Closure (merge_env explorerProg_env_93 (merge_env decProg_env_4 init_env)) (implode (lit "v11"))
    (ast.Let (some (implode (lit "v1")))
      (ast.App Opapp
        [Ident («namespace».Short (implode (lit "sptree_fromalist"))),
          ast.App Opapp
            [ast.App Opapp
                [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                  ast.Fun (implode (lit "v10"))
                    (ast.Mat (Ident («namespace».Short (implode (lit "v10"))))
                      [(ast.Pcon none [ast.Pvar (implode (lit "v9")), ast.Pvar (implode (lit "v8"))],
                          ast.Mat (Ident («namespace».Short (implode (lit "v8"))))
                            [(ast.Pcon none [ast.Pvar (implode (lit "v7")), ast.Pvar (implode (lit "v6"))],
                                ast.Mat (Ident («namespace».Short (implode (lit "v6"))))
                                  [(ast.Pcon none [ast.Pvar (implode (lit "v5")), ast.Pvar (implode (lit "v4"))],
                                      ast.Con none
                                        [Ident («namespace».Short (implode (lit "v9"))),
                                          ast.Mat (Ident («namespace».Short (implode (lit "v4"))))
                                            [(ast.Pcon (some («namespace».Short (implode (lit "Metadata"))))
                                                  [ast.Pvar (implode (lit "v3")), ast.Pvar (implode (lit "v2"))],
                                                Ident («namespace».Short (implode (lit "v3"))))]])])])])],
              Ident («namespace».Short (implode (lit "v11")))]])
      (ast.App Opapp
        [ast.App Opapp
            [Ident («namespace».Short (implode (lit "map_to_append"))),
              ast.App Opapp
                [ast.App Opapp
                    [Ident («namespace».Short (implode (lit "o"))),
                      ast.App Opapp
                        [Ident
                            («namespace».Long (implode (lit "Sexp"))
                              («namespace».Short (implode (lit "str_tree_to_strings")))),
                          ast.Lit (StrLit (implode (lit "\n\n")))]],
                  ast.App Opapp
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "o"))),
                          Ident («namespace».Short (implode (lit "display_to_str_tree")))],
                      ast.App Opapp
                        [Ident («namespace».Short (implode (lit "bvi_fun_to_display"))),
                          Ident («namespace».Short (implode (lit "v1")))]]]],
          Ident («namespace».Short (implode (lit "v11")))]))

/- HOL4: explorerProg_env_94 = write «bvi_to_strs» bvi_to_strs_v explorerProg_env_93 -/
def explorerProg_env_94 : sem_env v := write (implode (lit "bvi_to_strs")) bvi_to_strs_v explorerProg_env_93

/- HOL4: explorerProg_env_95 =
  write_cons «Op_2» (3,TypeStamp «Op_2» 100 10)
    (write_cons «Letrec_1» (5,TypeStamp «Letrec_1» 100 9)
       (write_cons «Fn» (5,TypeStamp «Fn» 100 8)
          (write_cons «App_1» (4,TypeStamp «App_1» 100 7)
             (write_cons «Call_4» (4,TypeStamp «Call_4» 100 6)
                (write_cons «Tick_4» (2,TypeStamp «Tick_4» 100 5)
                   (write_cons «Handle_2» (3,TypeStamp «Handle_2» 100 4)
                      (write_cons «Raise_4» (2,TypeStamp «Raise_4» 100 3)
                         (write_cons «Let_3» (3,TypeStamp «Let_3» 100 2)
                            (write_cons «If_4» (4,TypeStamp «If_4» 100 1)
                               (write_cons «Var_3» (2,TypeStamp «Var_3» 100 0) explorerProg_env_94)))))))))) -/
def explorerProg_env_95 : sem_env v :=
  write_cons (implode (lit "Op_2")) (3, TypeStamp (implode (lit "Op_2")) 100 10)
    (write_cons (implode (lit "Letrec_1")) (5, TypeStamp (implode (lit "Letrec_1")) 100 9)
      (write_cons (implode (lit "Fn")) (5, TypeStamp (implode (lit "Fn")) 100 8)
        (write_cons (implode (lit "App_1")) (4, TypeStamp (implode (lit "App_1")) 100 7)
          (write_cons (implode (lit "Call_4")) (4, TypeStamp (implode (lit "Call_4")) 100 6)
            (write_cons (implode (lit "Tick_4")) (2, TypeStamp (implode (lit "Tick_4")) 100 5)
              (write_cons (implode (lit "Handle_2")) (3, TypeStamp (implode (lit "Handle_2")) 100 4)
                (write_cons (implode (lit "Raise_4")) (2, TypeStamp (implode (lit "Raise_4")) 100 3)
                  (write_cons (implode (lit "Let_3")) (3, TypeStamp (implode (lit "Let_3")) 100 2)
                    (write_cons (implode (lit "If_4")) (4, TypeStamp (implode (lit "If_4")) 100 1)
                      (write_cons (implode (lit "Var_3")) (2, TypeStamp (implode (lit "Var_3")) 100 0)
                        explorerProg_env_94))))))))))

/- HOL4: num_to_varn_list_v =
  Recclosure (merge_env explorerProg_env_95 (merge_env decProg_env_4 init_env))
    [(«num_to_varn_list»,«v1»,
      Fun «v2»
        (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 0)]) (Con (SOME (Short «[]»)) [])
           (Con (SOME (Short «::»))
              [App Opapp [Var (Short «num_to_varn»); App (Arith Add IntT) [Var (Short «v1»); Var (Short «v2»)]];
               App Opapp
                 [App Opapp [Var (Short «num_to_varn_list»); Var (Short «v1»)];
                  Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v2»); Lit (IntLit 1)])
                    (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                       (Var (Short «k»)))]])))] «num_to_varn_list» -/
def num_to_varn_list_v : v :=
  Recclosure (merge_env explorerProg_env_95 (merge_env decProg_env_4 init_env))
    [(implode (lit "num_to_varn_list"), implode (lit "v1"),
        ast.Fun (implode (lit "v2"))
          (ast.If
            (ast.App (Test ast.Equal IntT)
              [Ident («namespace».Short (implode (lit "v2"))), ast.Lit (IntLit (int_of_num 0))])
            (ast.Con (some («namespace».Short (implode (lit "[]")))) [])
            (ast.Con (some («namespace».Short (implode (lit "::"))))
              [ast.App Opapp
                  [Ident («namespace».Short (implode (lit "num_to_varn"))),
                    ast.App (Arith ast.Add IntT)
                      [Ident («namespace».Short (implode (lit "v1"))), Ident («namespace».Short (implode (lit "v2")))]],
                ast.App Opapp
                  [ast.App Opapp
                      [Ident («namespace».Short (implode (lit "num_to_varn_list"))),
                        Ident («namespace».Short (implode (lit "v1")))],
                    ast.Let (some (implode (lit "k")))
                      (ast.App (Arith ast.Sub IntT)
                        [Ident («namespace».Short (implode (lit "v2"))), ast.Lit (IntLit (int_of_num 1))])
                      (ast.If
                        (ast.App (Test (Compare Lt) IntT)
                          [Ident («namespace».Short (implode (lit "k"))), ast.Lit (IntLit (int_of_num 0))])
                        (ast.Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k")))))]])))]
    (implode (lit "num_to_varn_list"))

/- HOL4: explorerProg_env_96 = write «num_to_varn_list» num_to_varn_list_v explorerProg_env_95 -/
def explorerProg_env_96 : sem_env v :=
  write (implode (lit "num_to_varn_list")) num_to_varn_list_v explorerProg_env_95

/- HOL4: clos_to_display_letrecs_v =
  Recclosure (merge_env explorerProg_env_96 (merge_env decProg_env_4 init_env))
    [(«clos_to_display»,«v44»,
      Fun «v45»
        (Fun «v46»
           (Mat (Var (Short «v46»))
              [(Pcon (SOME (Short «Var_3»)) [Pvar «v2»; Pvar «v1»],
                Con (SOME (Short «Item»))
                  [Con (SOME (Short «Some»)) [Var (Short «v2»)]; Lit (StrLit «var»);
                   Con (SOME (Short «::»))
                     [App Opapp
                        [Var (Short «display_num_as_varn»);
                         Let (SOME «k»)
                           (App (Arith Sub IntT)
                              [Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v45»); Var (Short «v1»)])
                                 (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                                    (Var (Short «k»))); Lit (IntLit 1)])
                           (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                              (Var (Short «k»)))]; Con (SOME (Short «[]»)) []]]);
               (Pcon (SOME (Short «If_4»)) [Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»],
                Con (SOME (Short «Item»))
                  [Con (SOME (Short «Some»)) [Var (Short «v6»)]; Lit (StrLit «if»);
                   Con (SOME (Short «::»))
                     [App Opapp
                        [App Opapp [App Opapp [Var (Short «clos_to_display»); Var (Short «v44»)]; Var (Short «v45»)];
                         Var (Short «v5»)];
                      Con (SOME (Short «::»))
                        [App Opapp
                           [App Opapp [App Opapp [Var (Short «clos_to_display»); Var (Short «v44»)]; Var (Short «v45»)];
                            Var (Short «v4»)];
                         Con (SOME (Short «::»))
                           [App Opapp
                              [App Opapp
                                 [App Opapp [Var (Short «clos_to_display»); Var (Short «v44»)]; Var (Short «v45»)];
                               Var (Short «v3»)]; Con (SOME (Short «[]»)) []]]]]);
               (Pcon (SOME (Short «Let_3»)) [Pvar «v9»; Pvar «v8»; Pvar «v7»],
                App Opapp
                  [App Opapp [Var (Short «separate_lines»); Lit (StrLit «let»)];
                   Con (SOME (Short «::»))
                     [Con (SOME (Short «Tuple»))
                        [App Opapp
                           [App Opapp
                              [App Opapp
                                 [App Opapp [Var (Short «clos_to_display_lets»); Var (Short «v44»)]; Var (Short «v45»)];
                               Let (SOME «k»)
                                 (App (Arith Sub IntT)
                                    [App Opapp [Var (Long «List» (Short «length»)); Var (Short «v8»)]; Lit (IntLit 1)])
                                 (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                                    (Var (Short «k»)))]; Var (Short «v8»)]];
                      Con (SOME (Short «::»))
                        [App Opapp
                           [App Opapp
                              [App Opapp [Var (Short «clos_to_display»); Var (Short «v44»)];
                               App (Arith Add IntT)
                                 [Var (Short «v45»); App Opapp [Var (Long «List» (Short «length»)); Var (Short «v8»)]]];
                            Var (Short «v7»)]; Con (SOME (Short «[]»)) []]]]);
               (Pcon (SOME (Short «Raise_4»)) [Pvar «v11»; Pvar «v10»],
                Con (SOME (Short «Item»))
                  [Con (SOME (Short «Some»)) [Var (Short «v11»)]; Lit (StrLit «raise»);
                   Con (SOME (Short «::»))
                     [App Opapp
                        [App Opapp [App Opapp [Var (Short «clos_to_display»); Var (Short «v44»)]; Var (Short «v45»)];
                         Var (Short «v10»)]; Con (SOME (Short «[]»)) []]]);
               (Pcon (SOME (Short «Handle_2»)) [Pvar «v14»; Pvar «v13»; Pvar «v12»],
                Con (SOME (Short «Item»))
                  [Con (SOME (Short «Some»)) [Var (Short «v14»)]; Lit (StrLit «handle»);
                   Con (SOME (Short «::»))
                     [App Opapp
                        [App Opapp [App Opapp [Var (Short «clos_to_display»); Var (Short «v44»)]; Var (Short «v45»)];
                         Var (Short «v13»)];
                      Con (SOME (Short «::»))
                        [App Opapp [Var (Short «display_num_as_varn»); Var (Short «v45»)];
                         Con (SOME (Short «::»))
                           [App Opapp
                              [App Opapp
                                 [App Opapp [Var (Short «clos_to_display»); Var (Short «v44»)];
                                  App (Arith Add IntT) [Var (Short «v45»); Lit (IntLit 1)]]; Var (Short «v12»)];
                            Con (SOME (Short «[]»)) []]]]]);
               (Pcon (SOME (Short «Tick_4»)) [Pvar «v16»; Pvar «v15»],
                Con (SOME (Short «Item»))
                  [Con (SOME (Short «Some»)) [Var (Short «v16»)]; Lit (StrLit «tick»);
                   Con (SOME (Short «::»))
                     [App Opapp
                        [App Opapp [App Opapp [Var (Short «clos_to_display»); Var (Short «v44»)]; Var (Short «v45»)];
                         Var (Short «v15»)]; Con (SOME (Short «[]»)) []]]);
               (Pcon (SOME (Short «Call_4»)) [Pvar «v20»; Pvar «v19»; Pvar «v18»; Pvar «v17»],
                Con (SOME (Short «Item»))
                  [Con (SOME (Short «Some»)) [Var (Short «v20»)]; Lit (StrLit «call»);
                   App ListAppend
                     [Con (SOME (Short «::»))
                        [App Opapp [Var (Short «num_to_display»); Var (Short «v19»)];
                         Con (SOME (Short «::»))
                           [Con (SOME (Short «String_1»))
                              [App Opapp
                                 [App Opapp [Var (Short «attach_name»); Var (Short «v44»)];
                                  Con (SOME (Short «Some»)) [Var (Short «v18»)]]]; Con (SOME (Short «[]»)) []]];
                      App Opapp
                        [App Opapp
                           [App Opapp [Var (Short «clos_to_display_list»); Var (Short «v44»)]; Var (Short «v45»)];
                         Var (Short «v17»)]]]);
               (Pcon (SOME (Short «App_1»)) [Pvar «v25»; Pvar «v24»; Pvar «v23»; Pvar «v22»],
                Con (SOME (Short «Item»))
                  [Con (SOME (Short «Some»)) [Var (Short «v25»)]; Lit (StrLit «app»);
                   App ListAppend
                     [Con (SOME (Short «::»))
                        [Mat (Var (Short «v24»))
                           [(Pcon (SOME (Short «None»)) [],App Opapp [Var (Short «empty_item»); Lit (StrLit «none»)]);
                            (Pcon (SOME (Short «Some»)) [Pvar «v21»],
                             Con (SOME (Short «Item»))
                               [Con (SOME (Short «None»)) []; Lit (StrLit «some»);
                                Con (SOME (Short «::»))
                                  [App Opapp [Var (Short «num_to_display»); Var (Short «v21»)];
                                   Con (SOME (Short «[]»)) []]])];
                         Con (SOME (Short «::»))
                           [App Opapp
                              [App Opapp
                                 [App Opapp [Var (Short «clos_to_display»); Var (Short «v44»)]; Var (Short «v45»)];
                               Var (Short «v23»)]; Con (SOME (Short «[]»)) []]];
                      App Opapp
                        [App Opapp
                           [App Opapp [Var (Short «clos_to_display_list»); Var (Short «v44»)]; Var (Short «v45»)];
                         Var (Short «v22»)]]]);
               (Pcon (SOME (Short «Fn»)) [Pvar «v33»; Pvar «v32»; Pvar «v31»; Pvar «v30»; Pvar «v29»],
                Con (SOME (Short «Item»))
                  [Con (SOME (Short «Some»)) [Con (SOME (Short «None_1»)) []];
                   App Opapp [App Opapp [Var (Short «add_name_hint»); Lit (StrLit «fn»)]; Var (Short «v33»)];
                   Con (SOME (Short «::»))
                     [Mat (Var (Short «v32»))
                        [(Pcon (SOME (Short «None»)) [],App Opapp [Var (Short «empty_item»); Lit (StrLit «none»)]);
                         (Pcon (SOME (Short «Some»)) [Pvar «v26»],
                          Con (SOME (Short «Item»))
                            [Con (SOME (Short «None»)) []; Lit (StrLit «some»);
                             Con (SOME (Short «::»))
                               [App Opapp [Var (Short «num_to_display»); Var (Short «v26»)]; Con (SOME (Short «[]»)) []]])];
                      Con (SOME (Short «::»))
                        [Mat (Var (Short «v31»))
                           [(Pcon (SOME (Short «None»)) [],App Opapp [Var (Short «empty_item»); Lit (StrLit «none»)]);
                            (Pcon (SOME (Short «Some»)) [Pvar «v27»],
                             Con (SOME (Short «Item»))
                               [Con (SOME (Short «None»)) []; Lit (StrLit «some»);
                                Con (SOME (Short «::»))
                                  [Con (SOME (Short «Tuple»))
                                     [App Opapp
                                        [App Opapp [Var (Long «List» (Short «map»)); Var (Short «num_to_display»)];
                                         Var (Short «v27»)]]; Con (SOME (Short «[]»)) []]])];
                         Con (SOME (Short «::»))
                           [Con (SOME (Short «Tuple»))
                              [App Opapp
                                 [App Opapp
                                    [Var (Long «List» (Short «map»));
                                     Fun «v28» (Con (SOME (Short «String_1»)) [Var (Short «v28»)])];
                                  App Opapp
                                    [App Opapp [Var (Short «num_to_varn_list»); Var (Short «v45»)]; Var (Short «v30»)]]];
                            Con (SOME (Short «::»))
                              [App Opapp
                                 [App Opapp
                                    [App Opapp [Var (Short «clos_to_display»); Var (Short «v44»)]; Var (Short «v45»)];
                                  Var (Short «v29»)]; Con (SOME (Short «[]»)) []]]]]]);
               (Pcon (SOME (Short «Letrec_1»)) [Pvar «v40»; Pvar «v39»; Pvar «v38»; Pvar «v37»; Pvar «v36»],
                Con (SOME (Short «Item»))
                  [Con (SOME (Short «Some»)) [Con (SOME (Short «None_1»)) []];
                   App Opapp
                     [App Opapp [Var (Short «add_name_hint»); Lit (StrLit «letrec»)];
                      App Opapp [Var (Short «commas»); Var (Short «v40»)]];
                   Con (SOME (Short «::»))
                     [Mat (Var (Short «v39»))
                        [(Pcon (SOME (Short «None»)) [],App Opapp [Var (Short «empty_item»); Lit (StrLit «none»)]);
                         (Pcon (SOME (Short «Some»)) [Pvar «v34»],
                          Con (SOME (Short «Item»))
                            [Con (SOME (Short «None»)) []; Lit (StrLit «some»);
                             Con (SOME (Short «::»))
                               [App Opapp [Var (Short «num_to_display»); Var (Short «v34»)]; Con (SOME (Short «[]»)) []]])];
                      Con (SOME (Short «::»))
                        [Mat (Var (Short «v38»))
                           [(Pcon (SOME (Short «None»)) [],App Opapp [Var (Short «empty_item»); Lit (StrLit «none»)]);
                            (Pcon (SOME (Short «Some»)) [Pvar «v35»],
                             Con (SOME (Short «Item»))
                               [Con (SOME (Short «None»)) []; Lit (StrLit «some»);
                                Con (SOME (Short «::»))
                                  [Con (SOME (Short «Tuple»))
                                     [App Opapp
                                        [App Opapp [Var (Long «List» (Short «map»)); Var (Short «num_to_display»)];
                                         Var (Short «v35»)]]; Con (SOME (Short «[]»)) []]])];
                         Con (SOME (Short «::»))
                           [Con (SOME (Short «Tuple»))
                              [App Opapp
                                 [App Opapp
                                    [App Opapp
                                       [App Opapp
                                          [App Opapp [Var (Short «clos_to_display_letrecs»); Var (Short «v44»)];
                                           Var (Short «v45»)];
                                        Let (SOME «k»)
                                          (App (Arith Sub IntT)
                                             [App Opapp [Var (Long «List» (Short «length»)); Var (Short «v37»)];
                                              Lit (IntLit 1)])
                                          (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                             (Lit (IntLit 0)) (Var (Short «k»)))];
                                     App Opapp [Var (Long «List» (Short «length»)); Var (Short «v37»)]];
                                  Var (Short «v37»)]];
                            Con (SOME (Short «::»))
                              [App Opapp
                                 [App Opapp
                                    [App Opapp [Var (Short «clos_to_display»); Var (Short «v44»)]; Var (Short «v45»)];
                                  Var (Short «v36»)]; Con (SOME (Short «[]»)) []]]]]]);
               (Pcon (SOME (Short «Op_2»)) [Pvar «v43»; Pvar «v42»; Pvar «v41»],
                Con (SOME (Short «Item»))
                  [Con (SOME (Short «Some»)) [Var (Short «v43»)]; Lit (StrLit «op»);
                   Con (SOME (Short «::»))
                     [App Opapp
                        [App Opapp [Var (Short «clos_op_to_display»); Con (SOME (Short «Ln»)) []]; Var (Short «v42»)];
                      App Opapp
                        [App Opapp
                           [App Opapp [Var (Short «clos_to_display_list»); Var (Short «v44»)]; Var (Short «v45»)];
                         Var (Short «v41»)]]])])));
     («clos_to_display_list»,«v3»,
      Fun «v4»
        (Fun «v5»
           (Mat (Var (Short «v5»))
              [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
               (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
                Con (SOME (Short «::»))
                  [App Opapp
                     [App Opapp [App Opapp [Var (Short «clos_to_display»); Var (Short «v3»)]; Var (Short «v4»)];
                      Var (Short «v2»)];
                   App Opapp
                     [App Opapp [App Opapp [Var (Short «clos_to_display_list»); Var (Short «v3»)]; Var (Short «v4»)];
                      Var (Short «v1»)]])])));
     («clos_to_display_lets»,«v3»,
      Fun «v4»
        (Fun «v5»
           (Fun «v6»
              (Mat (Var (Short «v6»))
                 [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
                  (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
                   Con (SOME (Short «::»))
                     [Con (SOME (Short «Tuple»))
                        [Con (SOME (Short «::»))
                           [App Opapp
                              [Var (Short «display_num_as_varn»);
                               App (Arith Add IntT) [Var (Short «v4»); Var (Short «v5»)]];
                            Con (SOME (Short «::»))
                              [Con (SOME (Short «String_1»)) [Lit (StrLit «<-»)];
                               Con (SOME (Short «::»))
                                 [App Opapp
                                    [App Opapp
                                       [App Opapp [Var (Short «clos_to_display»); Var (Short «v3»)]; Var (Short «v4»)];
                                     Var (Short «v2»)]; Con (SOME (Short «[]»)) []]]]];
                      App Opapp
                        [App Opapp
                           [App Opapp
                              [App Opapp [Var (Short «clos_to_display_lets»); Var (Short «v3»)]; Var (Short «v4»)];
                            Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v5»); Lit (IntLit 1)])
                              (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                                 (Var (Short «k»)))]; Var (Short «v1»)]])]))));
     («clos_to_display_letrecs»,«v7»,
      Fun «v8»
        (Fun «v9»
           (Fun «v10»
              (Fun «v6»
                 (Mat (Var (Short «v6»))
                    [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
                     (Pcon (SOME (Short «::»)) [Pvar «v5»; Pvar «v4»],
                      Mat (Var (Short «v5»))
                        [(Pcon NONE [Pvar «v3»; Pvar «v2»],
                          Con (SOME (Short «::»))
                            [Con (SOME (Short «Tuple»))
                               [Con (SOME (Short «::»))
                                  [App Opapp
                                     [Var (Short «display_num_as_varn»);
                                      App (Arith Add IntT) [Var (Short «v8»); Var (Short «v9»)]];
                                   Con (SOME (Short «::»))
                                     [Con (SOME (Short «Tuple»))
                                        [App Opapp
                                           [App Opapp
                                              [Var (Long «List» (Short «map»));
                                               Fun «v1» (Con (SOME (Short «String_1»)) [Var (Short «v1»)])];
                                            App Opapp
                                              [App Opapp
                                                 [Var (Short «num_to_varn_list»);
                                                  Let (SOME «k»)
                                                    (App (Arith Sub IntT)
                                                       [App (Arith Add IntT) [Var (Short «v8»); Var (Short «v10»)];
                                                        Lit (IntLit 1)])
                                                    (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                                       (Lit (IntLit 0)) (Var (Short «k»)))]; Var (Short «v3»)]]];
                                      Con (SOME (Short «::»))
                                        [App Opapp
                                           [App Opapp
                                              [App Opapp [Var (Short «clos_to_display»); Var (Short «v7»)];
                                               App (Arith Add IntT)
                                                 [App (Arith Add IntT) [Var (Short «v8»); Var (Short «v10»)];
                                                  Var (Short «v3»)]]; Var (Short «v2»)]; Con (SOME (Short «[]»)) []]]]];
                             App Opapp
                               [App Opapp
                                  [App Opapp
                                     [App Opapp
                                        [App Opapp [Var (Short «clos_to_display_letrecs»); Var (Short «v7»)];
                                         Var (Short «v8»)];
                                      Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v9»); Lit (IntLit 1)])
                                        (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                           (Lit (IntLit 0)) (Var (Short «k»)))]; Var (Short «v10»)]; Var (Short «v4»)]])])])))))]
    «clos_to_display_letrecs» -/
def clos_to_display_letrecs_v : v :=
  Recclosure (merge_env explorerProg_env_96 (merge_env decProg_env_4 init_env))
    [(implode (lit "clos_to_display"), implode (lit "v44"),
        ast.Fun (implode (lit "v45"))
          (ast.Fun (implode (lit "v46"))
            (ast.Mat (Ident («namespace».Short (implode (lit "v46"))))
              [(ast.Pcon (some («namespace».Short (implode (lit "Var_3"))))
                    [ast.Pvar (implode (lit "v2")), ast.Pvar (implode (lit "v1"))],
                  ast.Con (some («namespace».Short (implode (lit "Item"))))
                    [ast.Con (some («namespace».Short (implode (lit "Some"))))
                        [Ident («namespace».Short (implode (lit "v2")))],
                      ast.Lit (StrLit (implode (lit "var"))),
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.App Opapp
                            [Ident («namespace».Short (implode (lit "display_num_as_varn"))),
                              ast.Let (some (implode (lit "k")))
                                (ast.App (Arith ast.Sub IntT)
                                  [ast.Let (some (implode (lit "k")))
                                      (ast.App (Arith ast.Sub IntT)
                                        [Ident («namespace».Short (implode (lit "v45"))),
                                          Ident («namespace».Short (implode (lit "v1")))])
                                      (ast.If
                                        (ast.App (Test (Compare Lt) IntT)
                                          [Ident («namespace».Short (implode (lit "k"))),
                                            ast.Lit (IntLit (int_of_num 0))])
                                        (ast.Lit (IntLit (int_of_num 0)))
                                        (Ident («namespace».Short (implode (lit "k"))))),
                                    ast.Lit (IntLit (int_of_num 1))])
                                (ast.If
                                  (ast.App (Test (Compare Lt) IntT)
                                    [Ident («namespace».Short (implode (lit "k"))), ast.Lit (IntLit (int_of_num 0))])
                                  (ast.Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k")))))],
                          ast.Con (some («namespace».Short (implode (lit "[]")))) []]]),
                (ast.Pcon (some («namespace».Short (implode (lit "If_4"))))
                    [ast.Pvar (implode (lit "v6")), ast.Pvar (implode (lit "v5")), ast.Pvar (implode (lit "v4")),
                      ast.Pvar (implode (lit "v3"))],
                  ast.Con (some («namespace».Short (implode (lit "Item"))))
                    [ast.Con (some («namespace».Short (implode (lit "Some"))))
                        [Ident («namespace».Short (implode (lit "v6")))],
                      ast.Lit (StrLit (implode (lit "if"))),
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.App Opapp
                            [ast.App Opapp
                                [ast.App Opapp
                                    [Ident («namespace».Short (implode (lit "clos_to_display"))),
                                      Ident («namespace».Short (implode (lit "v44")))],
                                  Ident («namespace».Short (implode (lit "v45")))],
                              Ident («namespace».Short (implode (lit "v5")))],
                          ast.Con (some («namespace».Short (implode (lit "::"))))
                            [ast.App Opapp
                                [ast.App Opapp
                                    [ast.App Opapp
                                        [Ident («namespace».Short (implode (lit "clos_to_display"))),
                                          Ident («namespace».Short (implode (lit "v44")))],
                                      Ident («namespace».Short (implode (lit "v45")))],
                                  Ident («namespace».Short (implode (lit "v4")))],
                              ast.Con (some («namespace».Short (implode (lit "::"))))
                                [ast.App Opapp
                                    [ast.App Opapp
                                        [ast.App Opapp
                                            [Ident («namespace».Short (implode (lit "clos_to_display"))),
                                              Ident («namespace».Short (implode (lit "v44")))],
                                          Ident («namespace».Short (implode (lit "v45")))],
                                      Ident («namespace».Short (implode (lit "v3")))],
                                  ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
                (ast.Pcon (some («namespace».Short (implode (lit "Let_3"))))
                    [ast.Pvar (implode (lit "v9")), ast.Pvar (implode (lit "v8")), ast.Pvar (implode (lit "v7"))],
                  ast.App Opapp
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "separate_lines"))),
                          ast.Lit (StrLit (implode (lit "let")))],
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.Con (some («namespace».Short (implode (lit "Tuple"))))
                            [ast.App Opapp
                                [ast.App Opapp
                                    [ast.App Opapp
                                        [ast.App Opapp
                                            [Ident («namespace».Short (implode (lit "clos_to_display_lets"))),
                                              Ident («namespace».Short (implode (lit "v44")))],
                                          Ident («namespace».Short (implode (lit "v45")))],
                                      ast.Let (some (implode (lit "k")))
                                        (ast.App (Arith ast.Sub IntT)
                                          [ast.App Opapp
                                              [Ident
                                                  («namespace».Long (implode (lit "List"))
                                                    («namespace».Short (implode (lit "length")))),
                                                Ident («namespace».Short (implode (lit "v8")))],
                                            ast.Lit (IntLit (int_of_num 1))])
                                        (ast.If
                                          (ast.App (Test (Compare Lt) IntT)
                                            [Ident («namespace».Short (implode (lit "k"))),
                                              ast.Lit (IntLit (int_of_num 0))])
                                          (ast.Lit (IntLit (int_of_num 0)))
                                          (Ident («namespace».Short (implode (lit "k")))))],
                                  Ident («namespace».Short (implode (lit "v8")))]],
                          ast.Con (some («namespace».Short (implode (lit "::"))))
                            [ast.App Opapp
                                [ast.App Opapp
                                    [ast.App Opapp
                                        [Ident («namespace».Short (implode (lit "clos_to_display"))),
                                          Ident («namespace».Short (implode (lit "v44")))],
                                      ast.App (Arith ast.Add IntT)
                                        [Ident («namespace».Short (implode (lit "v45"))),
                                          ast.App Opapp
                                            [Ident
                                                («namespace».Long (implode (lit "List"))
                                                  («namespace».Short (implode (lit "length")))),
                                              Ident («namespace».Short (implode (lit "v8")))]]],
                                  Ident («namespace».Short (implode (lit "v7")))],
                              ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]),
                (ast.Pcon (some («namespace».Short (implode (lit "Raise_4"))))
                    [ast.Pvar (implode (lit "v11")), ast.Pvar (implode (lit "v10"))],
                  ast.Con (some («namespace».Short (implode (lit "Item"))))
                    [ast.Con (some («namespace».Short (implode (lit "Some"))))
                        [Ident («namespace».Short (implode (lit "v11")))],
                      ast.Lit (StrLit (implode (lit "raise"))),
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.App Opapp
                            [ast.App Opapp
                                [ast.App Opapp
                                    [Ident («namespace».Short (implode (lit "clos_to_display"))),
                                      Ident («namespace».Short (implode (lit "v44")))],
                                  Ident («namespace».Short (implode (lit "v45")))],
                              Ident («namespace».Short (implode (lit "v10")))],
                          ast.Con (some («namespace».Short (implode (lit "[]")))) []]]),
                (ast.Pcon (some («namespace».Short (implode (lit "Handle_2"))))
                    [ast.Pvar (implode (lit "v14")), ast.Pvar (implode (lit "v13")), ast.Pvar (implode (lit "v12"))],
                  ast.Con (some («namespace».Short (implode (lit "Item"))))
                    [ast.Con (some («namespace».Short (implode (lit "Some"))))
                        [Ident («namespace».Short (implode (lit "v14")))],
                      ast.Lit (StrLit (implode (lit "handle"))),
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.App Opapp
                            [ast.App Opapp
                                [ast.App Opapp
                                    [Ident («namespace».Short (implode (lit "clos_to_display"))),
                                      Ident («namespace».Short (implode (lit "v44")))],
                                  Ident («namespace».Short (implode (lit "v45")))],
                              Ident («namespace».Short (implode (lit "v13")))],
                          ast.Con (some («namespace».Short (implode (lit "::"))))
                            [ast.App Opapp
                                [Ident («namespace».Short (implode (lit "display_num_as_varn"))),
                                  Ident («namespace».Short (implode (lit "v45")))],
                              ast.Con (some («namespace».Short (implode (lit "::"))))
                                [ast.App Opapp
                                    [ast.App Opapp
                                        [ast.App Opapp
                                            [Ident («namespace».Short (implode (lit "clos_to_display"))),
                                              Ident («namespace».Short (implode (lit "v44")))],
                                          ast.App (Arith ast.Add IntT)
                                            [Ident («namespace».Short (implode (lit "v45"))),
                                              ast.Lit (IntLit (int_of_num 1))]],
                                      Ident («namespace».Short (implode (lit "v12")))],
                                  ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
                (ast.Pcon (some («namespace».Short (implode (lit "Tick_4"))))
                    [ast.Pvar (implode (lit "v16")), ast.Pvar (implode (lit "v15"))],
                  ast.Con (some («namespace».Short (implode (lit "Item"))))
                    [ast.Con (some («namespace».Short (implode (lit "Some"))))
                        [Ident («namespace».Short (implode (lit "v16")))],
                      ast.Lit (StrLit (implode (lit "tick"))),
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.App Opapp
                            [ast.App Opapp
                                [ast.App Opapp
                                    [Ident («namespace».Short (implode (lit "clos_to_display"))),
                                      Ident («namespace».Short (implode (lit "v44")))],
                                  Ident («namespace».Short (implode (lit "v45")))],
                              Ident («namespace».Short (implode (lit "v15")))],
                          ast.Con (some («namespace».Short (implode (lit "[]")))) []]]),
                (ast.Pcon (some («namespace».Short (implode (lit "Call_4"))))
                    [ast.Pvar (implode (lit "v20")), ast.Pvar (implode (lit "v19")), ast.Pvar (implode (lit "v18")),
                      ast.Pvar (implode (lit "v17"))],
                  ast.Con (some («namespace».Short (implode (lit "Item"))))
                    [ast.Con (some («namespace».Short (implode (lit "Some"))))
                        [Ident («namespace».Short (implode (lit "v20")))],
                      ast.Lit (StrLit (implode (lit "call"))),
                      ast.App ListAppend
                        [ast.Con (some («namespace».Short (implode (lit "::"))))
                            [ast.App Opapp
                                [Ident («namespace».Short (implode (lit "num_to_display"))),
                                  Ident («namespace».Short (implode (lit "v19")))],
                              ast.Con (some («namespace».Short (implode (lit "::"))))
                                [ast.Con (some («namespace».Short (implode (lit "String_1"))))
                                    [ast.App Opapp
                                        [ast.App Opapp
                                            [Ident («namespace».Short (implode (lit "attach_name"))),
                                              Ident («namespace».Short (implode (lit "v44")))],
                                          ast.Con (some («namespace».Short (implode (lit "Some"))))
                                            [Ident («namespace».Short (implode (lit "v18")))]]],
                                  ast.Con (some («namespace».Short (implode (lit "[]")))) []]],
                          ast.App Opapp
                            [ast.App Opapp
                                [ast.App Opapp
                                    [Ident («namespace».Short (implode (lit "clos_to_display_list"))),
                                      Ident («namespace».Short (implode (lit "v44")))],
                                  Ident («namespace».Short (implode (lit "v45")))],
                              Ident («namespace».Short (implode (lit "v17")))]]]),
                (ast.Pcon (some («namespace».Short (implode (lit "App_1"))))
                    [ast.Pvar (implode (lit "v25")), ast.Pvar (implode (lit "v24")), ast.Pvar (implode (lit "v23")),
                      ast.Pvar (implode (lit "v22"))],
                  ast.Con (some («namespace».Short (implode (lit "Item"))))
                    [ast.Con (some («namespace».Short (implode (lit "Some"))))
                        [Ident («namespace».Short (implode (lit "v25")))],
                      ast.Lit (StrLit (implode (lit "app"))),
                      ast.App ListAppend
                        [ast.Con (some («namespace».Short (implode (lit "::"))))
                            [ast.Mat (Ident («namespace».Short (implode (lit "v24"))))
                                [(ast.Pcon (some («namespace».Short (implode (lit "None")))) [],
                                    ast.App Opapp
                                      [Ident («namespace».Short (implode (lit "empty_item"))),
                                        ast.Lit (StrLit (implode (lit "none")))]),
                                  (ast.Pcon (some («namespace».Short (implode (lit "Some"))))
                                      [ast.Pvar (implode (lit "v21"))],
                                    ast.Con (some («namespace».Short (implode (lit "Item"))))
                                      [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                                        ast.Lit (StrLit (implode (lit "some"))),
                                        ast.Con (some («namespace».Short (implode (lit "::"))))
                                          [ast.App Opapp
                                              [Ident («namespace».Short (implode (lit "num_to_display"))),
                                                Ident («namespace».Short (implode (lit "v21")))],
                                            ast.Con (some («namespace».Short (implode (lit "[]")))) []]])],
                              ast.Con (some («namespace».Short (implode (lit "::"))))
                                [ast.App Opapp
                                    [ast.App Opapp
                                        [ast.App Opapp
                                            [Ident («namespace».Short (implode (lit "clos_to_display"))),
                                              Ident («namespace».Short (implode (lit "v44")))],
                                          Ident («namespace».Short (implode (lit "v45")))],
                                      Ident («namespace».Short (implode (lit "v23")))],
                                  ast.Con (some («namespace».Short (implode (lit "[]")))) []]],
                          ast.App Opapp
                            [ast.App Opapp
                                [ast.App Opapp
                                    [Ident («namespace».Short (implode (lit "clos_to_display_list"))),
                                      Ident («namespace».Short (implode (lit "v44")))],
                                  Ident («namespace».Short (implode (lit "v45")))],
                              Ident («namespace».Short (implode (lit "v22")))]]]),
                (ast.Pcon (some («namespace».Short (implode (lit "Fn"))))
                    [ast.Pvar (implode (lit "v33")), ast.Pvar (implode (lit "v32")), ast.Pvar (implode (lit "v31")),
                      ast.Pvar (implode (lit "v30")), ast.Pvar (implode (lit "v29"))],
                  ast.Con (some («namespace».Short (implode (lit "Item"))))
                    [ast.Con (some («namespace».Short (implode (lit "Some"))))
                        [ast.Con (some («namespace».Short (implode (lit "None_1")))) []],
                      ast.App Opapp
                        [ast.App Opapp
                            [Ident («namespace».Short (implode (lit "add_name_hint"))),
                              ast.Lit (StrLit (implode (lit "fn")))],
                          Ident («namespace».Short (implode (lit "v33")))],
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.Mat (Ident («namespace».Short (implode (lit "v32"))))
                            [(ast.Pcon (some («namespace».Short (implode (lit "None")))) [],
                                ast.App Opapp
                                  [Ident («namespace».Short (implode (lit "empty_item"))),
                                    ast.Lit (StrLit (implode (lit "none")))]),
                              (ast.Pcon (some («namespace».Short (implode (lit "Some"))))
                                  [ast.Pvar (implode (lit "v26"))],
                                ast.Con (some («namespace».Short (implode (lit "Item"))))
                                  [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                                    ast.Lit (StrLit (implode (lit "some"))),
                                    ast.Con (some («namespace».Short (implode (lit "::"))))
                                      [ast.App Opapp
                                          [Ident («namespace».Short (implode (lit "num_to_display"))),
                                            Ident («namespace».Short (implode (lit "v26")))],
                                        ast.Con (some («namespace».Short (implode (lit "[]")))) []]])],
                          ast.Con (some («namespace».Short (implode (lit "::"))))
                            [ast.Mat (Ident («namespace».Short (implode (lit "v31"))))
                                [(ast.Pcon (some («namespace».Short (implode (lit "None")))) [],
                                    ast.App Opapp
                                      [Ident («namespace».Short (implode (lit "empty_item"))),
                                        ast.Lit (StrLit (implode (lit "none")))]),
                                  (ast.Pcon (some («namespace».Short (implode (lit "Some"))))
                                      [ast.Pvar (implode (lit "v27"))],
                                    ast.Con (some («namespace».Short (implode (lit "Item"))))
                                      [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                                        ast.Lit (StrLit (implode (lit "some"))),
                                        ast.Con (some («namespace».Short (implode (lit "::"))))
                                          [ast.Con (some («namespace».Short (implode (lit "Tuple"))))
                                              [ast.App Opapp
                                                  [ast.App Opapp
                                                      [Ident
                                                          («namespace».Long (implode (lit "List"))
                                                            («namespace».Short (implode (lit "map")))),
                                                        Ident («namespace».Short (implode (lit "num_to_display")))],
                                                    Ident («namespace».Short (implode (lit "v27")))]],
                                            ast.Con (some («namespace».Short (implode (lit "[]")))) []]])],
                              ast.Con (some («namespace».Short (implode (lit "::"))))
                                [ast.Con (some («namespace».Short (implode (lit "Tuple"))))
                                    [ast.App Opapp
                                        [ast.App Opapp
                                            [Ident
                                                («namespace».Long (implode (lit "List"))
                                                  («namespace».Short (implode (lit "map")))),
                                              ast.Fun (implode (lit "v28"))
                                                (ast.Con (some («namespace».Short (implode (lit "String_1"))))
                                                  [Ident («namespace».Short (implode (lit "v28")))])],
                                          ast.App Opapp
                                            [ast.App Opapp
                                                [Ident («namespace».Short (implode (lit "num_to_varn_list"))),
                                                  Ident («namespace».Short (implode (lit "v45")))],
                                              Ident («namespace».Short (implode (lit "v30")))]]],
                                  ast.Con (some («namespace».Short (implode (lit "::"))))
                                    [ast.App Opapp
                                        [ast.App Opapp
                                            [ast.App Opapp
                                                [Ident («namespace».Short (implode (lit "clos_to_display"))),
                                                  Ident («namespace».Short (implode (lit "v44")))],
                                              Ident («namespace».Short (implode (lit "v45")))],
                                          Ident («namespace».Short (implode (lit "v29")))],
                                      ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]]]),
                (ast.Pcon (some («namespace».Short (implode (lit "Letrec_1"))))
                    [ast.Pvar (implode (lit "v40")), ast.Pvar (implode (lit "v39")), ast.Pvar (implode (lit "v38")),
                      ast.Pvar (implode (lit "v37")), ast.Pvar (implode (lit "v36"))],
                  ast.Con (some («namespace».Short (implode (lit "Item"))))
                    [ast.Con (some («namespace».Short (implode (lit "Some"))))
                        [ast.Con (some («namespace».Short (implode (lit "None_1")))) []],
                      ast.App Opapp
                        [ast.App Opapp
                            [Ident («namespace».Short (implode (lit "add_name_hint"))),
                              ast.Lit (StrLit (implode (lit "letrec")))],
                          ast.App Opapp
                            [Ident («namespace».Short (implode (lit "commas"))),
                              Ident («namespace».Short (implode (lit "v40")))]],
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.Mat (Ident («namespace».Short (implode (lit "v39"))))
                            [(ast.Pcon (some («namespace».Short (implode (lit "None")))) [],
                                ast.App Opapp
                                  [Ident («namespace».Short (implode (lit "empty_item"))),
                                    ast.Lit (StrLit (implode (lit "none")))]),
                              (ast.Pcon (some («namespace».Short (implode (lit "Some"))))
                                  [ast.Pvar (implode (lit "v34"))],
                                ast.Con (some («namespace».Short (implode (lit "Item"))))
                                  [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                                    ast.Lit (StrLit (implode (lit "some"))),
                                    ast.Con (some («namespace».Short (implode (lit "::"))))
                                      [ast.App Opapp
                                          [Ident («namespace».Short (implode (lit "num_to_display"))),
                                            Ident («namespace».Short (implode (lit "v34")))],
                                        ast.Con (some («namespace».Short (implode (lit "[]")))) []]])],
                          ast.Con (some («namespace».Short (implode (lit "::"))))
                            [ast.Mat (Ident («namespace».Short (implode (lit "v38"))))
                                [(ast.Pcon (some («namespace».Short (implode (lit "None")))) [],
                                    ast.App Opapp
                                      [Ident («namespace».Short (implode (lit "empty_item"))),
                                        ast.Lit (StrLit (implode (lit "none")))]),
                                  (ast.Pcon (some («namespace».Short (implode (lit "Some"))))
                                      [ast.Pvar (implode (lit "v35"))],
                                    ast.Con (some («namespace».Short (implode (lit "Item"))))
                                      [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                                        ast.Lit (StrLit (implode (lit "some"))),
                                        ast.Con (some («namespace».Short (implode (lit "::"))))
                                          [ast.Con (some («namespace».Short (implode (lit "Tuple"))))
                                              [ast.App Opapp
                                                  [ast.App Opapp
                                                      [Ident
                                                          («namespace».Long (implode (lit "List"))
                                                            («namespace».Short (implode (lit "map")))),
                                                        Ident («namespace».Short (implode (lit "num_to_display")))],
                                                    Ident («namespace».Short (implode (lit "v35")))]],
                                            ast.Con (some («namespace».Short (implode (lit "[]")))) []]])],
                              ast.Con (some («namespace».Short (implode (lit "::"))))
                                [ast.Con (some («namespace».Short (implode (lit "Tuple"))))
                                    [ast.App Opapp
                                        [ast.App Opapp
                                            [ast.App Opapp
                                                [ast.App Opapp
                                                    [ast.App Opapp
                                                        [Ident
                                                            («namespace».Short
                                                              (implode (lit "clos_to_display_letrecs"))),
                                                          Ident («namespace».Short (implode (lit "v44")))],
                                                      Ident («namespace».Short (implode (lit "v45")))],
                                                  ast.Let (some (implode (lit "k")))
                                                    (ast.App (Arith ast.Sub IntT)
                                                      [ast.App Opapp
                                                          [Ident
                                                              («namespace».Long (implode (lit "List"))
                                                                («namespace».Short (implode (lit "length")))),
                                                            Ident («namespace».Short (implode (lit "v37")))],
                                                        ast.Lit (IntLit (int_of_num 1))])
                                                    (ast.If
                                                      (ast.App (Test (Compare Lt) IntT)
                                                        [Ident («namespace».Short (implode (lit "k"))),
                                                          ast.Lit (IntLit (int_of_num 0))])
                                                      (ast.Lit (IntLit (int_of_num 0)))
                                                      (Ident («namespace».Short (implode (lit "k")))))],
                                              ast.App Opapp
                                                [Ident
                                                    («namespace».Long (implode (lit "List"))
                                                      («namespace».Short (implode (lit "length")))),
                                                  Ident («namespace».Short (implode (lit "v37")))]],
                                          Ident («namespace».Short (implode (lit "v37")))]],
                                  ast.Con (some («namespace».Short (implode (lit "::"))))
                                    [ast.App Opapp
                                        [ast.App Opapp
                                            [ast.App Opapp
                                                [Ident («namespace».Short (implode (lit "clos_to_display"))),
                                                  Ident («namespace».Short (implode (lit "v44")))],
                                              Ident («namespace».Short (implode (lit "v45")))],
                                          Ident («namespace».Short (implode (lit "v36")))],
                                      ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]]]),
                (ast.Pcon (some («namespace».Short (implode (lit "Op_2"))))
                    [ast.Pvar (implode (lit "v43")), ast.Pvar (implode (lit "v42")), ast.Pvar (implode (lit "v41"))],
                  ast.Con (some («namespace».Short (implode (lit "Item"))))
                    [ast.Con (some («namespace».Short (implode (lit "Some"))))
                        [Ident («namespace».Short (implode (lit "v43")))],
                      ast.Lit (StrLit (implode (lit "op"))),
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.App Opapp
                            [ast.App Opapp
                                [Ident («namespace».Short (implode (lit "clos_op_to_display"))),
                                  ast.Con (some («namespace».Short (implode (lit "Ln")))) []],
                              Ident («namespace».Short (implode (lit "v42")))],
                          ast.App Opapp
                            [ast.App Opapp
                                [ast.App Opapp
                                    [Ident («namespace».Short (implode (lit "clos_to_display_list"))),
                                      Ident («namespace».Short (implode (lit "v44")))],
                                  Ident («namespace».Short (implode (lit "v45")))],
                              Ident («namespace».Short (implode (lit "v41")))]]])]))),
      (implode (lit "clos_to_display_list"), implode (lit "v3"),
        ast.Fun (implode (lit "v4"))
          (ast.Fun (implode (lit "v5"))
            (ast.Mat (Ident («namespace».Short (implode (lit "v5"))))
              [(ast.Pcon (some («namespace».Short (implode (lit "[]")))) [],
                  ast.Con (some («namespace».Short (implode (lit "[]")))) []),
                (ast.Pcon (some («namespace».Short (implode (lit "::"))))
                    [ast.Pvar (implode (lit "v2")), ast.Pvar (implode (lit "v1"))],
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.App Opapp
                        [ast.App Opapp
                            [ast.App Opapp
                                [Ident («namespace».Short (implode (lit "clos_to_display"))),
                                  Ident («namespace».Short (implode (lit "v3")))],
                              Ident («namespace».Short (implode (lit "v4")))],
                          Ident («namespace».Short (implode (lit "v2")))],
                      ast.App Opapp
                        [ast.App Opapp
                            [ast.App Opapp
                                [Ident («namespace».Short (implode (lit "clos_to_display_list"))),
                                  Ident («namespace».Short (implode (lit "v3")))],
                              Ident («namespace».Short (implode (lit "v4")))],
                          Ident («namespace».Short (implode (lit "v1")))]])]))),
      (implode (lit "clos_to_display_lets"), implode (lit "v3"),
        ast.Fun (implode (lit "v4"))
          (ast.Fun (implode (lit "v5"))
            (ast.Fun (implode (lit "v6"))
              (ast.Mat (Ident («namespace».Short (implode (lit "v6"))))
                [(ast.Pcon (some («namespace».Short (implode (lit "[]")))) [],
                    ast.Con (some («namespace».Short (implode (lit "[]")))) []),
                  (ast.Pcon (some («namespace».Short (implode (lit "::"))))
                      [ast.Pvar (implode (lit "v2")), ast.Pvar (implode (lit "v1"))],
                    ast.Con (some («namespace».Short (implode (lit "::"))))
                      [ast.Con (some («namespace».Short (implode (lit "Tuple"))))
                          [ast.Con (some («namespace».Short (implode (lit "::"))))
                              [ast.App Opapp
                                  [Ident («namespace».Short (implode (lit "display_num_as_varn"))),
                                    ast.App (Arith ast.Add IntT)
                                      [Ident («namespace».Short (implode (lit "v4"))),
                                        Ident («namespace».Short (implode (lit "v5")))]],
                                ast.Con (some («namespace».Short (implode (lit "::"))))
                                  [ast.Con (some («namespace».Short (implode (lit "String_1"))))
                                      [ast.Lit (StrLit (implode (lit "<-")))],
                                    ast.Con (some («namespace».Short (implode (lit "::"))))
                                      [ast.App Opapp
                                          [ast.App Opapp
                                              [ast.App Opapp
                                                  [Ident («namespace».Short (implode (lit "clos_to_display"))),
                                                    Ident («namespace».Short (implode (lit "v3")))],
                                                Ident («namespace».Short (implode (lit "v4")))],
                                            Ident («namespace».Short (implode (lit "v2")))],
                                        ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                        ast.App Opapp
                          [ast.App Opapp
                              [ast.App Opapp
                                  [ast.App Opapp
                                      [Ident («namespace».Short (implode (lit "clos_to_display_lets"))),
                                        Ident («namespace».Short (implode (lit "v3")))],
                                    Ident («namespace».Short (implode (lit "v4")))],
                                ast.Let (some (implode (lit "k")))
                                  (ast.App (Arith ast.Sub IntT)
                                    [Ident («namespace».Short (implode (lit "v5"))), ast.Lit (IntLit (int_of_num 1))])
                                  (ast.If
                                    (ast.App (Test (Compare Lt) IntT)
                                      [Ident («namespace».Short (implode (lit "k"))), ast.Lit (IntLit (int_of_num 0))])
                                    (ast.Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k")))))],
                            Ident («namespace».Short (implode (lit "v1")))]])])))),
      (implode (lit "clos_to_display_letrecs"), implode (lit "v7"),
        ast.Fun (implode (lit "v8"))
          (ast.Fun (implode (lit "v9"))
            (ast.Fun (implode (lit "v10"))
              (ast.Fun (implode (lit "v6"))
                (ast.Mat (Ident («namespace».Short (implode (lit "v6"))))
                  [(ast.Pcon (some («namespace».Short (implode (lit "[]")))) [],
                      ast.Con (some («namespace».Short (implode (lit "[]")))) []),
                    (ast.Pcon (some («namespace».Short (implode (lit "::"))))
                        [ast.Pvar (implode (lit "v5")), ast.Pvar (implode (lit "v4"))],
                      ast.Mat (Ident («namespace».Short (implode (lit "v5"))))
                        [(ast.Pcon none [ast.Pvar (implode (lit "v3")), ast.Pvar (implode (lit "v2"))],
                            ast.Con (some («namespace».Short (implode (lit "::"))))
                              [ast.Con (some («namespace».Short (implode (lit "Tuple"))))
                                  [ast.Con (some («namespace».Short (implode (lit "::"))))
                                      [ast.App Opapp
                                          [Ident («namespace».Short (implode (lit "display_num_as_varn"))),
                                            ast.App (Arith ast.Add IntT)
                                              [Ident («namespace».Short (implode (lit "v8"))),
                                                Ident («namespace».Short (implode (lit "v9")))]],
                                        ast.Con (some («namespace».Short (implode (lit "::"))))
                                          [ast.Con (some («namespace».Short (implode (lit "Tuple"))))
                                              [ast.App Opapp
                                                  [ast.App Opapp
                                                      [Ident
                                                          («namespace».Long (implode (lit "List"))
                                                            («namespace».Short (implode (lit "map")))),
                                                        ast.Fun (implode (lit "v1"))
                                                          (ast.Con (some («namespace».Short (implode (lit "String_1"))))
                                                            [Ident («namespace».Short (implode (lit "v1")))])],
                                                    ast.App Opapp
                                                      [ast.App Opapp
                                                          [Ident («namespace».Short (implode (lit "num_to_varn_list"))),
                                                            ast.Let (some (implode (lit "k")))
                                                              (ast.App (Arith ast.Sub IntT)
                                                                [ast.App (Arith ast.Add IntT)
                                                                    [Ident («namespace».Short (implode (lit "v8"))),
                                                                      Ident («namespace».Short (implode (lit "v10")))],
                                                                  ast.Lit (IntLit (int_of_num 1))])
                                                              (ast.If
                                                                (ast.App (Test (Compare Lt) IntT)
                                                                  [Ident («namespace».Short (implode (lit "k"))),
                                                                    ast.Lit (IntLit (int_of_num 0))])
                                                                (ast.Lit (IntLit (int_of_num 0)))
                                                                (Ident («namespace».Short (implode (lit "k")))))],
                                                        Ident («namespace».Short (implode (lit "v3")))]]],
                                            ast.Con (some («namespace».Short (implode (lit "::"))))
                                              [ast.App Opapp
                                                  [ast.App Opapp
                                                      [ast.App Opapp
                                                          [Ident («namespace».Short (implode (lit "clos_to_display"))),
                                                            Ident («namespace».Short (implode (lit "v7")))],
                                                        ast.App (Arith ast.Add IntT)
                                                          [ast.App (Arith ast.Add IntT)
                                                              [Ident («namespace».Short (implode (lit "v8"))),
                                                                Ident («namespace».Short (implode (lit "v10")))],
                                                            Ident («namespace».Short (implode (lit "v3")))]],
                                                    Ident («namespace».Short (implode (lit "v2")))],
                                                ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                                ast.App Opapp
                                  [ast.App Opapp
                                      [ast.App Opapp
                                          [ast.App Opapp
                                              [ast.App Opapp
                                                  [Ident («namespace».Short (implode (lit "clos_to_display_letrecs"))),
                                                    Ident («namespace».Short (implode (lit "v7")))],
                                                Ident («namespace».Short (implode (lit "v8")))],
                                            ast.Let (some (implode (lit "k")))
                                              (ast.App (Arith ast.Sub IntT)
                                                [Ident («namespace».Short (implode (lit "v9"))),
                                                  ast.Lit (IntLit (int_of_num 1))])
                                              (ast.If
                                                (ast.App (Test (Compare Lt) IntT)
                                                  [Ident («namespace».Short (implode (lit "k"))),
                                                    ast.Lit (IntLit (int_of_num 0))])
                                                (ast.Lit (IntLit (int_of_num 0)))
                                                (Ident («namespace».Short (implode (lit "k")))))],
                                        Ident («namespace».Short (implode (lit "v10")))],
                                    Ident («namespace».Short (implode (lit "v4")))]])])])))))]
    (implode (lit "clos_to_display_letrecs"))

/- HOL4: clos_to_display_lets_v =
  Recclosure (merge_env explorerProg_env_96 (merge_env decProg_env_4 init_env))
    [(«clos_to_display»,«v44»,
      Fun «v45»
        (Fun «v46»
           (Mat (Var (Short «v46»))
              [(Pcon (SOME (Short «Var_3»)) [Pvar «v2»; Pvar «v1»],
                Con (SOME (Short «Item»))
                  [Con (SOME (Short «Some»)) [Var (Short «v2»)]; Lit (StrLit «var»);
                   Con (SOME (Short «::»))
                     [App Opapp
                        [Var (Short «display_num_as_varn»);
                         Let (SOME «k»)
                           (App (Arith Sub IntT)
                              [Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v45»); Var (Short «v1»)])
                                 (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                                    (Var (Short «k»))); Lit (IntLit 1)])
                           (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                              (Var (Short «k»)))]; Con (SOME (Short «[]»)) []]]);
               (Pcon (SOME (Short «If_4»)) [Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»],
                Con (SOME (Short «Item»))
                  [Con (SOME (Short «Some»)) [Var (Short «v6»)]; Lit (StrLit «if»);
                   Con (SOME (Short «::»))
                     [App Opapp
                        [App Opapp [App Opapp [Var (Short «clos_to_display»); Var (Short «v44»)]; Var (Short «v45»)];
                         Var (Short «v5»)];
                      Con (SOME (Short «::»))
                        [App Opapp
                           [App Opapp [App Opapp [Var (Short «clos_to_display»); Var (Short «v44»)]; Var (Short «v45»)];
                            Var (Short «v4»)];
                         Con (SOME (Short «::»))
                           [App Opapp
                              [App Opapp
                                 [App Opapp [Var (Short «clos_to_display»); Var (Short «v44»)]; Var (Short «v45»)];
                               Var (Short «v3»)]; Con (SOME (Short «[]»)) []]]]]);
               (Pcon (SOME (Short «Let_3»)) [Pvar «v9»; Pvar «v8»; Pvar «v7»],
                App Opapp
                  [App Opapp [Var (Short «separate_lines»); Lit (StrLit «let»)];
                   Con (SOME (Short «::»))
                     [Con (SOME (Short «Tuple»))
                        [App Opapp
                           [App Opapp
                              [App Opapp
                                 [App Opapp [Var (Short «clos_to_display_lets»); Var (Short «v44»)]; Var (Short «v45»)];
                               Let (SOME «k»)
                                 (App (Arith Sub IntT)
                                    [App Opapp [Var (Long «List» (Short «length»)); Var (Short «v8»)]; Lit (IntLit 1)])
                                 (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                                    (Var (Short «k»)))]; Var (Short «v8»)]];
                      Con (SOME (Short «::»))
                        [App Opapp
                           [App Opapp
                              [App Opapp [Var (Short «clos_to_display»); Var (Short «v44»)];
                               App (Arith Add IntT)
                                 [Var (Short «v45»); App Opapp [Var (Long «List» (Short «length»)); Var (Short «v8»)]]];
                            Var (Short «v7»)]; Con (SOME (Short «[]»)) []]]]);
               (Pcon (SOME (Short «Raise_4»)) [Pvar «v11»; Pvar «v10»],
                Con (SOME (Short «Item»))
                  [Con (SOME (Short «Some»)) [Var (Short «v11»)]; Lit (StrLit «raise»);
                   Con (SOME (Short «::»))
                     [App Opapp
                        [App Opapp [App Opapp [Var (Short «clos_to_display»); Var (Short «v44»)]; Var (Short «v45»)];
                         Var (Short «v10»)]; Con (SOME (Short «[]»)) []]]);
               (Pcon (SOME (Short «Handle_2»)) [Pvar «v14»; Pvar «v13»; Pvar «v12»],
                Con (SOME (Short «Item»))
                  [Con (SOME (Short «Some»)) [Var (Short «v14»)]; Lit (StrLit «handle»);
                   Con (SOME (Short «::»))
                     [App Opapp
                        [App Opapp [App Opapp [Var (Short «clos_to_display»); Var (Short «v44»)]; Var (Short «v45»)];
                         Var (Short «v13»)];
                      Con (SOME (Short «::»))
                        [App Opapp [Var (Short «display_num_as_varn»); Var (Short «v45»)];
                         Con (SOME (Short «::»))
                           [App Opapp
                              [App Opapp
                                 [App Opapp [Var (Short «clos_to_display»); Var (Short «v44»)];
                                  App (Arith Add IntT) [Var (Short «v45»); Lit (IntLit 1)]]; Var (Short «v12»)];
                            Con (SOME (Short «[]»)) []]]]]);
               (Pcon (SOME (Short «Tick_4»)) [Pvar «v16»; Pvar «v15»],
                Con (SOME (Short «Item»))
                  [Con (SOME (Short «Some»)) [Var (Short «v16»)]; Lit (StrLit «tick»);
                   Con (SOME (Short «::»))
                     [App Opapp
                        [App Opapp [App Opapp [Var (Short «clos_to_display»); Var (Short «v44»)]; Var (Short «v45»)];
                         Var (Short «v15»)]; Con (SOME (Short «[]»)) []]]);
               (Pcon (SOME (Short «Call_4»)) [Pvar «v20»; Pvar «v19»; Pvar «v18»; Pvar «v17»],
                Con (SOME (Short «Item»))
                  [Con (SOME (Short «Some»)) [Var (Short «v20»)]; Lit (StrLit «call»);
                   App ListAppend
                     [Con (SOME (Short «::»))
                        [App Opapp [Var (Short «num_to_display»); Var (Short «v19»)];
                         Con (SOME (Short «::»))
                           [Con (SOME (Short «String_1»))
                              [App Opapp
                                 [App Opapp [Var (Short «attach_name»); Var (Short «v44»)];
                                  Con (SOME (Short «Some»)) [Var (Short «v18»)]]]; Con (SOME (Short «[]»)) []]];
                      App Opapp
                        [App Opapp
                           [App Opapp [Var (Short «clos_to_display_list»); Var (Short «v44»)]; Var (Short «v45»)];
                         Var (Short «v17»)]]]);
               (Pcon (SOME (Short «App_1»)) [Pvar «v25»; Pvar «v24»; Pvar «v23»; Pvar «v22»],
                Con (SOME (Short «Item»))
                  [Con (SOME (Short «Some»)) [Var (Short «v25»)]; Lit (StrLit «app»);
                   App ListAppend
                     [Con (SOME (Short «::»))
                        [Mat (Var (Short «v24»))
                           [(Pcon (SOME (Short «None»)) [],App Opapp [Var (Short «empty_item»); Lit (StrLit «none»)]);
                            (Pcon (SOME (Short «Some»)) [Pvar «v21»],
                             Con (SOME (Short «Item»))
                               [Con (SOME (Short «None»)) []; Lit (StrLit «some»);
                                Con (SOME (Short «::»))
                                  [App Opapp [Var (Short «num_to_display»); Var (Short «v21»)];
                                   Con (SOME (Short «[]»)) []]])];
                         Con (SOME (Short «::»))
                           [App Opapp
                              [App Opapp
                                 [App Opapp [Var (Short «clos_to_display»); Var (Short «v44»)]; Var (Short «v45»)];
                               Var (Short «v23»)]; Con (SOME (Short «[]»)) []]];
                      App Opapp
                        [App Opapp
                           [App Opapp [Var (Short «clos_to_display_list»); Var (Short «v44»)]; Var (Short «v45»)];
                         Var (Short «v22»)]]]);
               (Pcon (SOME (Short «Fn»)) [Pvar «v33»; Pvar «v32»; Pvar «v31»; Pvar «v30»; Pvar «v29»],
                Con (SOME (Short «Item»))
                  [Con (SOME (Short «Some»)) [Con (SOME (Short «None_1»)) []];
                   App Opapp [App Opapp [Var (Short «add_name_hint»); Lit (StrLit «fn»)]; Var (Short «v33»)];
                   Con (SOME (Short «::»))
                     [Mat (Var (Short «v32»))
                        [(Pcon (SOME (Short «None»)) [],App Opapp [Var (Short «empty_item»); Lit (StrLit «none»)]);
                         (Pcon (SOME (Short «Some»)) [Pvar «v26»],
                          Con (SOME (Short «Item»))
                            [Con (SOME (Short «None»)) []; Lit (StrLit «some»);
                             Con (SOME (Short «::»))
                               [App Opapp [Var (Short «num_to_display»); Var (Short «v26»)]; Con (SOME (Short «[]»)) []]])];
                      Con (SOME (Short «::»))
                        [Mat (Var (Short «v31»))
                           [(Pcon (SOME (Short «None»)) [],App Opapp [Var (Short «empty_item»); Lit (StrLit «none»)]);
                            (Pcon (SOME (Short «Some»)) [Pvar «v27»],
                             Con (SOME (Short «Item»))
                               [Con (SOME (Short «None»)) []; Lit (StrLit «some»);
                                Con (SOME (Short «::»))
                                  [Con (SOME (Short «Tuple»))
                                     [App Opapp
                                        [App Opapp [Var (Long «List» (Short «map»)); Var (Short «num_to_display»)];
                                         Var (Short «v27»)]]; Con (SOME (Short «[]»)) []]])];
                         Con (SOME (Short «::»))
                           [Con (SOME (Short «Tuple»))
                              [App Opapp
                                 [App Opapp
                                    [Var (Long «List» (Short «map»));
                                     Fun «v28» (Con (SOME (Short «String_1»)) [Var (Short «v28»)])];
                                  App Opapp
                                    [App Opapp [Var (Short «num_to_varn_list»); Var (Short «v45»)]; Var (Short «v30»)]]];
                            Con (SOME (Short «::»))
                              [App Opapp
                                 [App Opapp
                                    [App Opapp [Var (Short «clos_to_display»); Var (Short «v44»)]; Var (Short «v45»)];
                                  Var (Short «v29»)]; Con (SOME (Short «[]»)) []]]]]]);
               (Pcon (SOME (Short «Letrec_1»)) [Pvar «v40»; Pvar «v39»; Pvar «v38»; Pvar «v37»; Pvar «v36»],
                Con (SOME (Short «Item»))
                  [Con (SOME (Short «Some»)) [Con (SOME (Short «None_1»)) []];
                   App Opapp
                     [App Opapp [Var (Short «add_name_hint»); Lit (StrLit «letrec»)];
                      App Opapp [Var (Short «commas»); Var (Short «v40»)]];
                   Con (SOME (Short «::»))
                     [Mat (Var (Short «v39»))
                        [(Pcon (SOME (Short «None»)) [],App Opapp [Var (Short «empty_item»); Lit (StrLit «none»)]);
                         (Pcon (SOME (Short «Some»)) [Pvar «v34»],
                          Con (SOME (Short «Item»))
                            [Con (SOME (Short «None»)) []; Lit (StrLit «some»);
                             Con (SOME (Short «::»))
                               [App Opapp [Var (Short «num_to_display»); Var (Short «v34»)]; Con (SOME (Short «[]»)) []]])];
                      Con (SOME (Short «::»))
                        [Mat (Var (Short «v38»))
                           [(Pcon (SOME (Short «None»)) [],App Opapp [Var (Short «empty_item»); Lit (StrLit «none»)]);
                            (Pcon (SOME (Short «Some»)) [Pvar «v35»],
                             Con (SOME (Short «Item»))
                               [Con (SOME (Short «None»)) []; Lit (StrLit «some»);
                                Con (SOME (Short «::»))
                                  [Con (SOME (Short «Tuple»))
                                     [App Opapp
                                        [App Opapp [Var (Long «List» (Short «map»)); Var (Short «num_to_display»)];
                                         Var (Short «v35»)]]; Con (SOME (Short «[]»)) []]])];
                         Con (SOME (Short «::»))
                           [Con (SOME (Short «Tuple»))
                              [App Opapp
                                 [App Opapp
                                    [App Opapp
                                       [App Opapp
                                          [App Opapp [Var (Short «clos_to_display_letrecs»); Var (Short «v44»)];
                                           Var (Short «v45»)];
                                        Let (SOME «k»)
                                          (App (Arith Sub IntT)
                                             [App Opapp [Var (Long «List» (Short «length»)); Var (Short «v37»)];
                                              Lit (IntLit 1)])
                                          (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                             (Lit (IntLit 0)) (Var (Short «k»)))];
                                     App Opapp [Var (Long «List» (Short «length»)); Var (Short «v37»)]];
                                  Var (Short «v37»)]];
                            Con (SOME (Short «::»))
                              [App Opapp
                                 [App Opapp
                                    [App Opapp [Var (Short «clos_to_display»); Var (Short «v44»)]; Var (Short «v45»)];
                                  Var (Short «v36»)]; Con (SOME (Short «[]»)) []]]]]]);
               (Pcon (SOME (Short «Op_2»)) [Pvar «v43»; Pvar «v42»; Pvar «v41»],
                Con (SOME (Short «Item»))
                  [Con (SOME (Short «Some»)) [Var (Short «v43»)]; Lit (StrLit «op»);
                   Con (SOME (Short «::»))
                     [App Opapp
                        [App Opapp [Var (Short «clos_op_to_display»); Con (SOME (Short «Ln»)) []]; Var (Short «v42»)];
                      App Opapp
                        [App Opapp
                           [App Opapp [Var (Short «clos_to_display_list»); Var (Short «v44»)]; Var (Short «v45»)];
                         Var (Short «v41»)]]])])));
     («clos_to_display_list»,«v3»,
      Fun «v4»
        (Fun «v5»
           (Mat (Var (Short «v5»))
              [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
               (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
                Con (SOME (Short «::»))
                  [App Opapp
                     [App Opapp [App Opapp [Var (Short «clos_to_display»); Var (Short «v3»)]; Var (Short «v4»)];
                      Var (Short «v2»)];
                   App Opapp
                     [App Opapp [App Opapp [Var (Short «clos_to_display_list»); Var (Short «v3»)]; Var (Short «v4»)];
                      Var (Short «v1»)]])])));
     («clos_to_display_lets»,«v3»,
      Fun «v4»
        (Fun «v5»
           (Fun «v6»
              (Mat (Var (Short «v6»))
                 [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
                  (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
                   Con (SOME (Short «::»))
                     [Con (SOME (Short «Tuple»))
                        [Con (SOME (Short «::»))
                           [App Opapp
                              [Var (Short «display_num_as_varn»);
                               App (Arith Add IntT) [Var (Short «v4»); Var (Short «v5»)]];
                            Con (SOME (Short «::»))
                              [Con (SOME (Short «String_1»)) [Lit (StrLit «<-»)];
                               Con (SOME (Short «::»))
                                 [App Opapp
                                    [App Opapp
                                       [App Opapp [Var (Short «clos_to_display»); Var (Short «v3»)]; Var (Short «v4»)];
                                     Var (Short «v2»)]; Con (SOME (Short «[]»)) []]]]];
                      App Opapp
                        [App Opapp
                           [App Opapp
                              [App Opapp [Var (Short «clos_to_display_lets»); Var (Short «v3»)]; Var (Short «v4»)];
                            Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v5»); Lit (IntLit 1)])
                              (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                                 (Var (Short «k»)))]; Var (Short «v1»)]])]))));
     («clos_to_display_letrecs»,«v7»,
      Fun «v8»
        (Fun «v9»
           (Fun «v10»
              (Fun «v6»
                 (Mat (Var (Short «v6»))
                    [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
                     (Pcon (SOME (Short «::»)) [Pvar «v5»; Pvar «v4»],
                      Mat (Var (Short «v5»))
                        [(Pcon NONE [Pvar «v3»; Pvar «v2»],
                          Con (SOME (Short «::»))
                            [Con (SOME (Short «Tuple»))
                               [Con (SOME (Short «::»))
                                  [App Opapp
                                     [Var (Short «display_num_as_varn»);
                                      App (Arith Add IntT) [Var (Short «v8»); Var (Short «v9»)]];
                                   Con (SOME (Short «::»))
                                     [Con (SOME (Short «Tuple»))
                                        [App Opapp
                                           [App Opapp
                                              [Var (Long «List» (Short «map»));
                                               Fun «v1» (Con (SOME (Short «String_1»)) [Var (Short «v1»)])];
                                            App Opapp
                                              [App Opapp
                                                 [Var (Short «num_to_varn_list»);
                                                  Let (SOME «k»)
                                                    (App (Arith Sub IntT)
                                                       [App (Arith Add IntT) [Var (Short «v8»); Var (Short «v10»)];
                                                        Lit (IntLit 1)])
                                                    (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                                       (Lit (IntLit 0)) (Var (Short «k»)))]; Var (Short «v3»)]]];
                                      Con (SOME (Short «::»))
                                        [App Opapp
                                           [App Opapp
                                              [App Opapp [Var (Short «clos_to_display»); Var (Short «v7»)];
                                               App (Arith Add IntT)
                                                 [App (Arith Add IntT) [Var (Short «v8»); Var (Short «v10»)];
                                                  Var (Short «v3»)]]; Var (Short «v2»)]; Con (SOME (Short «[]»)) []]]]];
                             App Opapp
                               [App Opapp
                                  [App Opapp
                                     [App Opapp
                                        [App Opapp [Var (Short «clos_to_display_letrecs»); Var (Short «v7»)];
                                         Var (Short «v8»)];
                                      Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v9»); Lit (IntLit 1)])
                                        (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                           (Lit (IntLit 0)) (Var (Short «k»)))]; Var (Short «v10»)]; Var (Short «v4»)]])])])))))]
    «clos_to_display_lets» -/
def clos_to_display_lets_v : v :=
  Recclosure (merge_env explorerProg_env_96 (merge_env decProg_env_4 init_env))
    [(implode (lit "clos_to_display"), implode (lit "v44"),
        ast.Fun (implode (lit "v45"))
          (ast.Fun (implode (lit "v46"))
            (ast.Mat (Ident («namespace».Short (implode (lit "v46"))))
              [(ast.Pcon (some («namespace».Short (implode (lit "Var_3"))))
                    [ast.Pvar (implode (lit "v2")), ast.Pvar (implode (lit "v1"))],
                  ast.Con (some («namespace».Short (implode (lit "Item"))))
                    [ast.Con (some («namespace».Short (implode (lit "Some"))))
                        [Ident («namespace».Short (implode (lit "v2")))],
                      ast.Lit (StrLit (implode (lit "var"))),
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.App Opapp
                            [Ident («namespace».Short (implode (lit "display_num_as_varn"))),
                              ast.Let (some (implode (lit "k")))
                                (ast.App (Arith ast.Sub IntT)
                                  [ast.Let (some (implode (lit "k")))
                                      (ast.App (Arith ast.Sub IntT)
                                        [Ident («namespace».Short (implode (lit "v45"))),
                                          Ident («namespace».Short (implode (lit "v1")))])
                                      (ast.If
                                        (ast.App (Test (Compare Lt) IntT)
                                          [Ident («namespace».Short (implode (lit "k"))),
                                            ast.Lit (IntLit (int_of_num 0))])
                                        (ast.Lit (IntLit (int_of_num 0)))
                                        (Ident («namespace».Short (implode (lit "k"))))),
                                    ast.Lit (IntLit (int_of_num 1))])
                                (ast.If
                                  (ast.App (Test (Compare Lt) IntT)
                                    [Ident («namespace».Short (implode (lit "k"))), ast.Lit (IntLit (int_of_num 0))])
                                  (ast.Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k")))))],
                          ast.Con (some («namespace».Short (implode (lit "[]")))) []]]),
                (ast.Pcon (some («namespace».Short (implode (lit "If_4"))))
                    [ast.Pvar (implode (lit "v6")), ast.Pvar (implode (lit "v5")), ast.Pvar (implode (lit "v4")),
                      ast.Pvar (implode (lit "v3"))],
                  ast.Con (some («namespace».Short (implode (lit "Item"))))
                    [ast.Con (some («namespace».Short (implode (lit "Some"))))
                        [Ident («namespace».Short (implode (lit "v6")))],
                      ast.Lit (StrLit (implode (lit "if"))),
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.App Opapp
                            [ast.App Opapp
                                [ast.App Opapp
                                    [Ident («namespace».Short (implode (lit "clos_to_display"))),
                                      Ident («namespace».Short (implode (lit "v44")))],
                                  Ident («namespace».Short (implode (lit "v45")))],
                              Ident («namespace».Short (implode (lit "v5")))],
                          ast.Con (some («namespace».Short (implode (lit "::"))))
                            [ast.App Opapp
                                [ast.App Opapp
                                    [ast.App Opapp
                                        [Ident («namespace».Short (implode (lit "clos_to_display"))),
                                          Ident («namespace».Short (implode (lit "v44")))],
                                      Ident («namespace».Short (implode (lit "v45")))],
                                  Ident («namespace».Short (implode (lit "v4")))],
                              ast.Con (some («namespace».Short (implode (lit "::"))))
                                [ast.App Opapp
                                    [ast.App Opapp
                                        [ast.App Opapp
                                            [Ident («namespace».Short (implode (lit "clos_to_display"))),
                                              Ident («namespace».Short (implode (lit "v44")))],
                                          Ident («namespace».Short (implode (lit "v45")))],
                                      Ident («namespace».Short (implode (lit "v3")))],
                                  ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
                (ast.Pcon (some («namespace».Short (implode (lit "Let_3"))))
                    [ast.Pvar (implode (lit "v9")), ast.Pvar (implode (lit "v8")), ast.Pvar (implode (lit "v7"))],
                  ast.App Opapp
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "separate_lines"))),
                          ast.Lit (StrLit (implode (lit "let")))],
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.Con (some («namespace».Short (implode (lit "Tuple"))))
                            [ast.App Opapp
                                [ast.App Opapp
                                    [ast.App Opapp
                                        [ast.App Opapp
                                            [Ident («namespace».Short (implode (lit "clos_to_display_lets"))),
                                              Ident («namespace».Short (implode (lit "v44")))],
                                          Ident («namespace».Short (implode (lit "v45")))],
                                      ast.Let (some (implode (lit "k")))
                                        (ast.App (Arith ast.Sub IntT)
                                          [ast.App Opapp
                                              [Ident
                                                  («namespace».Long (implode (lit "List"))
                                                    («namespace».Short (implode (lit "length")))),
                                                Ident («namespace».Short (implode (lit "v8")))],
                                            ast.Lit (IntLit (int_of_num 1))])
                                        (ast.If
                                          (ast.App (Test (Compare Lt) IntT)
                                            [Ident («namespace».Short (implode (lit "k"))),
                                              ast.Lit (IntLit (int_of_num 0))])
                                          (ast.Lit (IntLit (int_of_num 0)))
                                          (Ident («namespace».Short (implode (lit "k")))))],
                                  Ident («namespace».Short (implode (lit "v8")))]],
                          ast.Con (some («namespace».Short (implode (lit "::"))))
                            [ast.App Opapp
                                [ast.App Opapp
                                    [ast.App Opapp
                                        [Ident («namespace».Short (implode (lit "clos_to_display"))),
                                          Ident («namespace».Short (implode (lit "v44")))],
                                      ast.App (Arith ast.Add IntT)
                                        [Ident («namespace».Short (implode (lit "v45"))),
                                          ast.App Opapp
                                            [Ident
                                                («namespace».Long (implode (lit "List"))
                                                  («namespace».Short (implode (lit "length")))),
                                              Ident («namespace».Short (implode (lit "v8")))]]],
                                  Ident («namespace».Short (implode (lit "v7")))],
                              ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]),
                (ast.Pcon (some («namespace».Short (implode (lit "Raise_4"))))
                    [ast.Pvar (implode (lit "v11")), ast.Pvar (implode (lit "v10"))],
                  ast.Con (some («namespace».Short (implode (lit "Item"))))
                    [ast.Con (some («namespace».Short (implode (lit "Some"))))
                        [Ident («namespace».Short (implode (lit "v11")))],
                      ast.Lit (StrLit (implode (lit "raise"))),
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.App Opapp
                            [ast.App Opapp
                                [ast.App Opapp
                                    [Ident («namespace».Short (implode (lit "clos_to_display"))),
                                      Ident («namespace».Short (implode (lit "v44")))],
                                  Ident («namespace».Short (implode (lit "v45")))],
                              Ident («namespace».Short (implode (lit "v10")))],
                          ast.Con (some («namespace».Short (implode (lit "[]")))) []]]),
                (ast.Pcon (some («namespace».Short (implode (lit "Handle_2"))))
                    [ast.Pvar (implode (lit "v14")), ast.Pvar (implode (lit "v13")), ast.Pvar (implode (lit "v12"))],
                  ast.Con (some («namespace».Short (implode (lit "Item"))))
                    [ast.Con (some («namespace».Short (implode (lit "Some"))))
                        [Ident («namespace».Short (implode (lit "v14")))],
                      ast.Lit (StrLit (implode (lit "handle"))),
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.App Opapp
                            [ast.App Opapp
                                [ast.App Opapp
                                    [Ident («namespace».Short (implode (lit "clos_to_display"))),
                                      Ident («namespace».Short (implode (lit "v44")))],
                                  Ident («namespace».Short (implode (lit "v45")))],
                              Ident («namespace».Short (implode (lit "v13")))],
                          ast.Con (some («namespace».Short (implode (lit "::"))))
                            [ast.App Opapp
                                [Ident («namespace».Short (implode (lit "display_num_as_varn"))),
                                  Ident («namespace».Short (implode (lit "v45")))],
                              ast.Con (some («namespace».Short (implode (lit "::"))))
                                [ast.App Opapp
                                    [ast.App Opapp
                                        [ast.App Opapp
                                            [Ident («namespace».Short (implode (lit "clos_to_display"))),
                                              Ident («namespace».Short (implode (lit "v44")))],
                                          ast.App (Arith ast.Add IntT)
                                            [Ident («namespace».Short (implode (lit "v45"))),
                                              ast.Lit (IntLit (int_of_num 1))]],
                                      Ident («namespace».Short (implode (lit "v12")))],
                                  ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
                (ast.Pcon (some («namespace».Short (implode (lit "Tick_4"))))
                    [ast.Pvar (implode (lit "v16")), ast.Pvar (implode (lit "v15"))],
                  ast.Con (some («namespace».Short (implode (lit "Item"))))
                    [ast.Con (some («namespace».Short (implode (lit "Some"))))
                        [Ident («namespace».Short (implode (lit "v16")))],
                      ast.Lit (StrLit (implode (lit "tick"))),
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.App Opapp
                            [ast.App Opapp
                                [ast.App Opapp
                                    [Ident («namespace».Short (implode (lit "clos_to_display"))),
                                      Ident («namespace».Short (implode (lit "v44")))],
                                  Ident («namespace».Short (implode (lit "v45")))],
                              Ident («namespace».Short (implode (lit "v15")))],
                          ast.Con (some («namespace».Short (implode (lit "[]")))) []]]),
                (ast.Pcon (some («namespace».Short (implode (lit "Call_4"))))
                    [ast.Pvar (implode (lit "v20")), ast.Pvar (implode (lit "v19")), ast.Pvar (implode (lit "v18")),
                      ast.Pvar (implode (lit "v17"))],
                  ast.Con (some («namespace».Short (implode (lit "Item"))))
                    [ast.Con (some («namespace».Short (implode (lit "Some"))))
                        [Ident («namespace».Short (implode (lit "v20")))],
                      ast.Lit (StrLit (implode (lit "call"))),
                      ast.App ListAppend
                        [ast.Con (some («namespace».Short (implode (lit "::"))))
                            [ast.App Opapp
                                [Ident («namespace».Short (implode (lit "num_to_display"))),
                                  Ident («namespace».Short (implode (lit "v19")))],
                              ast.Con (some («namespace».Short (implode (lit "::"))))
                                [ast.Con (some («namespace».Short (implode (lit "String_1"))))
                                    [ast.App Opapp
                                        [ast.App Opapp
                                            [Ident («namespace».Short (implode (lit "attach_name"))),
                                              Ident («namespace».Short (implode (lit "v44")))],
                                          ast.Con (some («namespace».Short (implode (lit "Some"))))
                                            [Ident («namespace».Short (implode (lit "v18")))]]],
                                  ast.Con (some («namespace».Short (implode (lit "[]")))) []]],
                          ast.App Opapp
                            [ast.App Opapp
                                [ast.App Opapp
                                    [Ident («namespace».Short (implode (lit "clos_to_display_list"))),
                                      Ident («namespace».Short (implode (lit "v44")))],
                                  Ident («namespace».Short (implode (lit "v45")))],
                              Ident («namespace».Short (implode (lit "v17")))]]]),
                (ast.Pcon (some («namespace».Short (implode (lit "App_1"))))
                    [ast.Pvar (implode (lit "v25")), ast.Pvar (implode (lit "v24")), ast.Pvar (implode (lit "v23")),
                      ast.Pvar (implode (lit "v22"))],
                  ast.Con (some («namespace».Short (implode (lit "Item"))))
                    [ast.Con (some («namespace».Short (implode (lit "Some"))))
                        [Ident («namespace».Short (implode (lit "v25")))],
                      ast.Lit (StrLit (implode (lit "app"))),
                      ast.App ListAppend
                        [ast.Con (some («namespace».Short (implode (lit "::"))))
                            [ast.Mat (Ident («namespace».Short (implode (lit "v24"))))
                                [(ast.Pcon (some («namespace».Short (implode (lit "None")))) [],
                                    ast.App Opapp
                                      [Ident («namespace».Short (implode (lit "empty_item"))),
                                        ast.Lit (StrLit (implode (lit "none")))]),
                                  (ast.Pcon (some («namespace».Short (implode (lit "Some"))))
                                      [ast.Pvar (implode (lit "v21"))],
                                    ast.Con (some («namespace».Short (implode (lit "Item"))))
                                      [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                                        ast.Lit (StrLit (implode (lit "some"))),
                                        ast.Con (some («namespace».Short (implode (lit "::"))))
                                          [ast.App Opapp
                                              [Ident («namespace».Short (implode (lit "num_to_display"))),
                                                Ident («namespace».Short (implode (lit "v21")))],
                                            ast.Con (some («namespace».Short (implode (lit "[]")))) []]])],
                              ast.Con (some («namespace».Short (implode (lit "::"))))
                                [ast.App Opapp
                                    [ast.App Opapp
                                        [ast.App Opapp
                                            [Ident («namespace».Short (implode (lit "clos_to_display"))),
                                              Ident («namespace».Short (implode (lit "v44")))],
                                          Ident («namespace».Short (implode (lit "v45")))],
                                      Ident («namespace».Short (implode (lit "v23")))],
                                  ast.Con (some («namespace».Short (implode (lit "[]")))) []]],
                          ast.App Opapp
                            [ast.App Opapp
                                [ast.App Opapp
                                    [Ident («namespace».Short (implode (lit "clos_to_display_list"))),
                                      Ident («namespace».Short (implode (lit "v44")))],
                                  Ident («namespace».Short (implode (lit "v45")))],
                              Ident («namespace».Short (implode (lit "v22")))]]]),
                (ast.Pcon (some («namespace».Short (implode (lit "Fn"))))
                    [ast.Pvar (implode (lit "v33")), ast.Pvar (implode (lit "v32")), ast.Pvar (implode (lit "v31")),
                      ast.Pvar (implode (lit "v30")), ast.Pvar (implode (lit "v29"))],
                  ast.Con (some («namespace».Short (implode (lit "Item"))))
                    [ast.Con (some («namespace».Short (implode (lit "Some"))))
                        [ast.Con (some («namespace».Short (implode (lit "None_1")))) []],
                      ast.App Opapp
                        [ast.App Opapp
                            [Ident («namespace».Short (implode (lit "add_name_hint"))),
                              ast.Lit (StrLit (implode (lit "fn")))],
                          Ident («namespace».Short (implode (lit "v33")))],
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.Mat (Ident («namespace».Short (implode (lit "v32"))))
                            [(ast.Pcon (some («namespace».Short (implode (lit "None")))) [],
                                ast.App Opapp
                                  [Ident («namespace».Short (implode (lit "empty_item"))),
                                    ast.Lit (StrLit (implode (lit "none")))]),
                              (ast.Pcon (some («namespace».Short (implode (lit "Some"))))
                                  [ast.Pvar (implode (lit "v26"))],
                                ast.Con (some («namespace».Short (implode (lit "Item"))))
                                  [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                                    ast.Lit (StrLit (implode (lit "some"))),
                                    ast.Con (some («namespace».Short (implode (lit "::"))))
                                      [ast.App Opapp
                                          [Ident («namespace».Short (implode (lit "num_to_display"))),
                                            Ident («namespace».Short (implode (lit "v26")))],
                                        ast.Con (some («namespace».Short (implode (lit "[]")))) []]])],
                          ast.Con (some («namespace».Short (implode (lit "::"))))
                            [ast.Mat (Ident («namespace».Short (implode (lit "v31"))))
                                [(ast.Pcon (some («namespace».Short (implode (lit "None")))) [],
                                    ast.App Opapp
                                      [Ident («namespace».Short (implode (lit "empty_item"))),
                                        ast.Lit (StrLit (implode (lit "none")))]),
                                  (ast.Pcon (some («namespace».Short (implode (lit "Some"))))
                                      [ast.Pvar (implode (lit "v27"))],
                                    ast.Con (some («namespace».Short (implode (lit "Item"))))
                                      [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                                        ast.Lit (StrLit (implode (lit "some"))),
                                        ast.Con (some («namespace».Short (implode (lit "::"))))
                                          [ast.Con (some («namespace».Short (implode (lit "Tuple"))))
                                              [ast.App Opapp
                                                  [ast.App Opapp
                                                      [Ident
                                                          («namespace».Long (implode (lit "List"))
                                                            («namespace».Short (implode (lit "map")))),
                                                        Ident («namespace».Short (implode (lit "num_to_display")))],
                                                    Ident («namespace».Short (implode (lit "v27")))]],
                                            ast.Con (some («namespace».Short (implode (lit "[]")))) []]])],
                              ast.Con (some («namespace».Short (implode (lit "::"))))
                                [ast.Con (some («namespace».Short (implode (lit "Tuple"))))
                                    [ast.App Opapp
                                        [ast.App Opapp
                                            [Ident
                                                («namespace».Long (implode (lit "List"))
                                                  («namespace».Short (implode (lit "map")))),
                                              ast.Fun (implode (lit "v28"))
                                                (ast.Con (some («namespace».Short (implode (lit "String_1"))))
                                                  [Ident («namespace».Short (implode (lit "v28")))])],
                                          ast.App Opapp
                                            [ast.App Opapp
                                                [Ident («namespace».Short (implode (lit "num_to_varn_list"))),
                                                  Ident («namespace».Short (implode (lit "v45")))],
                                              Ident («namespace».Short (implode (lit "v30")))]]],
                                  ast.Con (some («namespace».Short (implode (lit "::"))))
                                    [ast.App Opapp
                                        [ast.App Opapp
                                            [ast.App Opapp
                                                [Ident («namespace».Short (implode (lit "clos_to_display"))),
                                                  Ident («namespace».Short (implode (lit "v44")))],
                                              Ident («namespace».Short (implode (lit "v45")))],
                                          Ident («namespace».Short (implode (lit "v29")))],
                                      ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]]]),
                (ast.Pcon (some («namespace».Short (implode (lit "Letrec_1"))))
                    [ast.Pvar (implode (lit "v40")), ast.Pvar (implode (lit "v39")), ast.Pvar (implode (lit "v38")),
                      ast.Pvar (implode (lit "v37")), ast.Pvar (implode (lit "v36"))],
                  ast.Con (some («namespace».Short (implode (lit "Item"))))
                    [ast.Con (some («namespace».Short (implode (lit "Some"))))
                        [ast.Con (some («namespace».Short (implode (lit "None_1")))) []],
                      ast.App Opapp
                        [ast.App Opapp
                            [Ident («namespace».Short (implode (lit "add_name_hint"))),
                              ast.Lit (StrLit (implode (lit "letrec")))],
                          ast.App Opapp
                            [Ident («namespace».Short (implode (lit "commas"))),
                              Ident («namespace».Short (implode (lit "v40")))]],
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.Mat (Ident («namespace».Short (implode (lit "v39"))))
                            [(ast.Pcon (some («namespace».Short (implode (lit "None")))) [],
                                ast.App Opapp
                                  [Ident («namespace».Short (implode (lit "empty_item"))),
                                    ast.Lit (StrLit (implode (lit "none")))]),
                              (ast.Pcon (some («namespace».Short (implode (lit "Some"))))
                                  [ast.Pvar (implode (lit "v34"))],
                                ast.Con (some («namespace».Short (implode (lit "Item"))))
                                  [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                                    ast.Lit (StrLit (implode (lit "some"))),
                                    ast.Con (some («namespace».Short (implode (lit "::"))))
                                      [ast.App Opapp
                                          [Ident («namespace».Short (implode (lit "num_to_display"))),
                                            Ident («namespace».Short (implode (lit "v34")))],
                                        ast.Con (some («namespace».Short (implode (lit "[]")))) []]])],
                          ast.Con (some («namespace».Short (implode (lit "::"))))
                            [ast.Mat (Ident («namespace».Short (implode (lit "v38"))))
                                [(ast.Pcon (some («namespace».Short (implode (lit "None")))) [],
                                    ast.App Opapp
                                      [Ident («namespace».Short (implode (lit "empty_item"))),
                                        ast.Lit (StrLit (implode (lit "none")))]),
                                  (ast.Pcon (some («namespace».Short (implode (lit "Some"))))
                                      [ast.Pvar (implode (lit "v35"))],
                                    ast.Con (some («namespace».Short (implode (lit "Item"))))
                                      [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                                        ast.Lit (StrLit (implode (lit "some"))),
                                        ast.Con (some («namespace».Short (implode (lit "::"))))
                                          [ast.Con (some («namespace».Short (implode (lit "Tuple"))))
                                              [ast.App Opapp
                                                  [ast.App Opapp
                                                      [Ident
                                                          («namespace».Long (implode (lit "List"))
                                                            («namespace».Short (implode (lit "map")))),
                                                        Ident («namespace».Short (implode (lit "num_to_display")))],
                                                    Ident («namespace».Short (implode (lit "v35")))]],
                                            ast.Con (some («namespace».Short (implode (lit "[]")))) []]])],
                              ast.Con (some («namespace».Short (implode (lit "::"))))
                                [ast.Con (some («namespace».Short (implode (lit "Tuple"))))
                                    [ast.App Opapp
                                        [ast.App Opapp
                                            [ast.App Opapp
                                                [ast.App Opapp
                                                    [ast.App Opapp
                                                        [Ident
                                                            («namespace».Short
                                                              (implode (lit "clos_to_display_letrecs"))),
                                                          Ident («namespace».Short (implode (lit "v44")))],
                                                      Ident («namespace».Short (implode (lit "v45")))],
                                                  ast.Let (some (implode (lit "k")))
                                                    (ast.App (Arith ast.Sub IntT)
                                                      [ast.App Opapp
                                                          [Ident
                                                              («namespace».Long (implode (lit "List"))
                                                                («namespace».Short (implode (lit "length")))),
                                                            Ident («namespace».Short (implode (lit "v37")))],
                                                        ast.Lit (IntLit (int_of_num 1))])
                                                    (ast.If
                                                      (ast.App (Test (Compare Lt) IntT)
                                                        [Ident («namespace».Short (implode (lit "k"))),
                                                          ast.Lit (IntLit (int_of_num 0))])
                                                      (ast.Lit (IntLit (int_of_num 0)))
                                                      (Ident («namespace».Short (implode (lit "k")))))],
                                              ast.App Opapp
                                                [Ident
                                                    («namespace».Long (implode (lit "List"))
                                                      («namespace».Short (implode (lit "length")))),
                                                  Ident («namespace».Short (implode (lit "v37")))]],
                                          Ident («namespace».Short (implode (lit "v37")))]],
                                  ast.Con (some («namespace».Short (implode (lit "::"))))
                                    [ast.App Opapp
                                        [ast.App Opapp
                                            [ast.App Opapp
                                                [Ident («namespace».Short (implode (lit "clos_to_display"))),
                                                  Ident («namespace».Short (implode (lit "v44")))],
                                              Ident («namespace».Short (implode (lit "v45")))],
                                          Ident («namespace».Short (implode (lit "v36")))],
                                      ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]]]),
                (ast.Pcon (some («namespace».Short (implode (lit "Op_2"))))
                    [ast.Pvar (implode (lit "v43")), ast.Pvar (implode (lit "v42")), ast.Pvar (implode (lit "v41"))],
                  ast.Con (some («namespace».Short (implode (lit "Item"))))
                    [ast.Con (some («namespace».Short (implode (lit "Some"))))
                        [Ident («namespace».Short (implode (lit "v43")))],
                      ast.Lit (StrLit (implode (lit "op"))),
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.App Opapp
                            [ast.App Opapp
                                [Ident («namespace».Short (implode (lit "clos_op_to_display"))),
                                  ast.Con (some («namespace».Short (implode (lit "Ln")))) []],
                              Ident («namespace».Short (implode (lit "v42")))],
                          ast.App Opapp
                            [ast.App Opapp
                                [ast.App Opapp
                                    [Ident («namespace».Short (implode (lit "clos_to_display_list"))),
                                      Ident («namespace».Short (implode (lit "v44")))],
                                  Ident («namespace».Short (implode (lit "v45")))],
                              Ident («namespace».Short (implode (lit "v41")))]]])]))),
      (implode (lit "clos_to_display_list"), implode (lit "v3"),
        ast.Fun (implode (lit "v4"))
          (ast.Fun (implode (lit "v5"))
            (ast.Mat (Ident («namespace».Short (implode (lit "v5"))))
              [(ast.Pcon (some («namespace».Short (implode (lit "[]")))) [],
                  ast.Con (some («namespace».Short (implode (lit "[]")))) []),
                (ast.Pcon (some («namespace».Short (implode (lit "::"))))
                    [ast.Pvar (implode (lit "v2")), ast.Pvar (implode (lit "v1"))],
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.App Opapp
                        [ast.App Opapp
                            [ast.App Opapp
                                [Ident («namespace».Short (implode (lit "clos_to_display"))),
                                  Ident («namespace».Short (implode (lit "v3")))],
                              Ident («namespace».Short (implode (lit "v4")))],
                          Ident («namespace».Short (implode (lit "v2")))],
                      ast.App Opapp
                        [ast.App Opapp
                            [ast.App Opapp
                                [Ident («namespace».Short (implode (lit "clos_to_display_list"))),
                                  Ident («namespace».Short (implode (lit "v3")))],
                              Ident («namespace».Short (implode (lit "v4")))],
                          Ident («namespace».Short (implode (lit "v1")))]])]))),
      (implode (lit "clos_to_display_lets"), implode (lit "v3"),
        ast.Fun (implode (lit "v4"))
          (ast.Fun (implode (lit "v5"))
            (ast.Fun (implode (lit "v6"))
              (ast.Mat (Ident («namespace».Short (implode (lit "v6"))))
                [(ast.Pcon (some («namespace».Short (implode (lit "[]")))) [],
                    ast.Con (some («namespace».Short (implode (lit "[]")))) []),
                  (ast.Pcon (some («namespace».Short (implode (lit "::"))))
                      [ast.Pvar (implode (lit "v2")), ast.Pvar (implode (lit "v1"))],
                    ast.Con (some («namespace».Short (implode (lit "::"))))
                      [ast.Con (some («namespace».Short (implode (lit "Tuple"))))
                          [ast.Con (some («namespace».Short (implode (lit "::"))))
                              [ast.App Opapp
                                  [Ident («namespace».Short (implode (lit "display_num_as_varn"))),
                                    ast.App (Arith ast.Add IntT)
                                      [Ident («namespace».Short (implode (lit "v4"))),
                                        Ident («namespace».Short (implode (lit "v5")))]],
                                ast.Con (some («namespace».Short (implode (lit "::"))))
                                  [ast.Con (some («namespace».Short (implode (lit "String_1"))))
                                      [ast.Lit (StrLit (implode (lit "<-")))],
                                    ast.Con (some («namespace».Short (implode (lit "::"))))
                                      [ast.App Opapp
                                          [ast.App Opapp
                                              [ast.App Opapp
                                                  [Ident («namespace».Short (implode (lit "clos_to_display"))),
                                                    Ident («namespace».Short (implode (lit "v3")))],
                                                Ident («namespace».Short (implode (lit "v4")))],
                                            Ident («namespace».Short (implode (lit "v2")))],
                                        ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                        ast.App Opapp
                          [ast.App Opapp
                              [ast.App Opapp
                                  [ast.App Opapp
                                      [Ident («namespace».Short (implode (lit "clos_to_display_lets"))),
                                        Ident («namespace».Short (implode (lit "v3")))],
                                    Ident («namespace».Short (implode (lit "v4")))],
                                ast.Let (some (implode (lit "k")))
                                  (ast.App (Arith ast.Sub IntT)
                                    [Ident («namespace».Short (implode (lit "v5"))), ast.Lit (IntLit (int_of_num 1))])
                                  (ast.If
                                    (ast.App (Test (Compare Lt) IntT)
                                      [Ident («namespace».Short (implode (lit "k"))), ast.Lit (IntLit (int_of_num 0))])
                                    (ast.Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k")))))],
                            Ident («namespace».Short (implode (lit "v1")))]])])))),
      (implode (lit "clos_to_display_letrecs"), implode (lit "v7"),
        ast.Fun (implode (lit "v8"))
          (ast.Fun (implode (lit "v9"))
            (ast.Fun (implode (lit "v10"))
              (ast.Fun (implode (lit "v6"))
                (ast.Mat (Ident («namespace».Short (implode (lit "v6"))))
                  [(ast.Pcon (some («namespace».Short (implode (lit "[]")))) [],
                      ast.Con (some («namespace».Short (implode (lit "[]")))) []),
                    (ast.Pcon (some («namespace».Short (implode (lit "::"))))
                        [ast.Pvar (implode (lit "v5")), ast.Pvar (implode (lit "v4"))],
                      ast.Mat (Ident («namespace».Short (implode (lit "v5"))))
                        [(ast.Pcon none [ast.Pvar (implode (lit "v3")), ast.Pvar (implode (lit "v2"))],
                            ast.Con (some («namespace».Short (implode (lit "::"))))
                              [ast.Con (some («namespace».Short (implode (lit "Tuple"))))
                                  [ast.Con (some («namespace».Short (implode (lit "::"))))
                                      [ast.App Opapp
                                          [Ident («namespace».Short (implode (lit "display_num_as_varn"))),
                                            ast.App (Arith ast.Add IntT)
                                              [Ident («namespace».Short (implode (lit "v8"))),
                                                Ident («namespace».Short (implode (lit "v9")))]],
                                        ast.Con (some («namespace».Short (implode (lit "::"))))
                                          [ast.Con (some («namespace».Short (implode (lit "Tuple"))))
                                              [ast.App Opapp
                                                  [ast.App Opapp
                                                      [Ident
                                                          («namespace».Long (implode (lit "List"))
                                                            («namespace».Short (implode (lit "map")))),
                                                        ast.Fun (implode (lit "v1"))
                                                          (ast.Con (some («namespace».Short (implode (lit "String_1"))))
                                                            [Ident («namespace».Short (implode (lit "v1")))])],
                                                    ast.App Opapp
                                                      [ast.App Opapp
                                                          [Ident («namespace».Short (implode (lit "num_to_varn_list"))),
                                                            ast.Let (some (implode (lit "k")))
                                                              (ast.App (Arith ast.Sub IntT)
                                                                [ast.App (Arith ast.Add IntT)
                                                                    [Ident («namespace».Short (implode (lit "v8"))),
                                                                      Ident («namespace».Short (implode (lit "v10")))],
                                                                  ast.Lit (IntLit (int_of_num 1))])
                                                              (ast.If
                                                                (ast.App (Test (Compare Lt) IntT)
                                                                  [Ident («namespace».Short (implode (lit "k"))),
                                                                    ast.Lit (IntLit (int_of_num 0))])
                                                                (ast.Lit (IntLit (int_of_num 0)))
                                                                (Ident («namespace».Short (implode (lit "k")))))],
                                                        Ident («namespace».Short (implode (lit "v3")))]]],
                                            ast.Con (some («namespace».Short (implode (lit "::"))))
                                              [ast.App Opapp
                                                  [ast.App Opapp
                                                      [ast.App Opapp
                                                          [Ident («namespace».Short (implode (lit "clos_to_display"))),
                                                            Ident («namespace».Short (implode (lit "v7")))],
                                                        ast.App (Arith ast.Add IntT)
                                                          [ast.App (Arith ast.Add IntT)
                                                              [Ident («namespace».Short (implode (lit "v8"))),
                                                                Ident («namespace».Short (implode (lit "v10")))],
                                                            Ident («namespace».Short (implode (lit "v3")))]],
                                                    Ident («namespace».Short (implode (lit "v2")))],
                                                ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                                ast.App Opapp
                                  [ast.App Opapp
                                      [ast.App Opapp
                                          [ast.App Opapp
                                              [ast.App Opapp
                                                  [Ident («namespace».Short (implode (lit "clos_to_display_letrecs"))),
                                                    Ident («namespace».Short (implode (lit "v7")))],
                                                Ident («namespace».Short (implode (lit "v8")))],
                                            ast.Let (some (implode (lit "k")))
                                              (ast.App (Arith ast.Sub IntT)
                                                [Ident («namespace».Short (implode (lit "v9"))),
                                                  ast.Lit (IntLit (int_of_num 1))])
                                              (ast.If
                                                (ast.App (Test (Compare Lt) IntT)
                                                  [Ident («namespace».Short (implode (lit "k"))),
                                                    ast.Lit (IntLit (int_of_num 0))])
                                                (ast.Lit (IntLit (int_of_num 0)))
                                                (Ident («namespace».Short (implode (lit "k")))))],
                                        Ident («namespace».Short (implode (lit "v10")))],
                                    Ident («namespace».Short (implode (lit "v4")))]])])])))))]
    (implode (lit "clos_to_display_lets"))

/- HOL4: clos_to_display_list_v =
  Recclosure (merge_env explorerProg_env_96 (merge_env decProg_env_4 init_env))
    [(«clos_to_display»,«v44»,
      Fun «v45»
        (Fun «v46»
           (Mat (Var (Short «v46»))
              [(Pcon (SOME (Short «Var_3»)) [Pvar «v2»; Pvar «v1»],
                Con (SOME (Short «Item»))
                  [Con (SOME (Short «Some»)) [Var (Short «v2»)]; Lit (StrLit «var»);
                   Con (SOME (Short «::»))
                     [App Opapp
                        [Var (Short «display_num_as_varn»);
                         Let (SOME «k»)
                           (App (Arith Sub IntT)
                              [Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v45»); Var (Short «v1»)])
                                 (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                                    (Var (Short «k»))); Lit (IntLit 1)])
                           (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                              (Var (Short «k»)))]; Con (SOME (Short «[]»)) []]]);
               (Pcon (SOME (Short «If_4»)) [Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»],
                Con (SOME (Short «Item»))
                  [Con (SOME (Short «Some»)) [Var (Short «v6»)]; Lit (StrLit «if»);
                   Con (SOME (Short «::»))
                     [App Opapp
                        [App Opapp [App Opapp [Var (Short «clos_to_display»); Var (Short «v44»)]; Var (Short «v45»)];
                         Var (Short «v5»)];
                      Con (SOME (Short «::»))
                        [App Opapp
                           [App Opapp [App Opapp [Var (Short «clos_to_display»); Var (Short «v44»)]; Var (Short «v45»)];
                            Var (Short «v4»)];
                         Con (SOME (Short «::»))
                           [App Opapp
                              [App Opapp
                                 [App Opapp [Var (Short «clos_to_display»); Var (Short «v44»)]; Var (Short «v45»)];
                               Var (Short «v3»)]; Con (SOME (Short «[]»)) []]]]]);
               (Pcon (SOME (Short «Let_3»)) [Pvar «v9»; Pvar «v8»; Pvar «v7»],
                App Opapp
                  [App Opapp [Var (Short «separate_lines»); Lit (StrLit «let»)];
                   Con (SOME (Short «::»))
                     [Con (SOME (Short «Tuple»))
                        [App Opapp
                           [App Opapp
                              [App Opapp
                                 [App Opapp [Var (Short «clos_to_display_lets»); Var (Short «v44»)]; Var (Short «v45»)];
                               Let (SOME «k»)
                                 (App (Arith Sub IntT)
                                    [App Opapp [Var (Long «List» (Short «length»)); Var (Short «v8»)]; Lit (IntLit 1)])
                                 (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                                    (Var (Short «k»)))]; Var (Short «v8»)]];
                      Con (SOME (Short «::»))
                        [App Opapp
                           [App Opapp
                              [App Opapp [Var (Short «clos_to_display»); Var (Short «v44»)];
                               App (Arith Add IntT)
                                 [Var (Short «v45»); App Opapp [Var (Long «List» (Short «length»)); Var (Short «v8»)]]];
                            Var (Short «v7»)]; Con (SOME (Short «[]»)) []]]]);
               (Pcon (SOME (Short «Raise_4»)) [Pvar «v11»; Pvar «v10»],
                Con (SOME (Short «Item»))
                  [Con (SOME (Short «Some»)) [Var (Short «v11»)]; Lit (StrLit «raise»);
                   Con (SOME (Short «::»))
                     [App Opapp
                        [App Opapp [App Opapp [Var (Short «clos_to_display»); Var (Short «v44»)]; Var (Short «v45»)];
                         Var (Short «v10»)]; Con (SOME (Short «[]»)) []]]);
               (Pcon (SOME (Short «Handle_2»)) [Pvar «v14»; Pvar «v13»; Pvar «v12»],
                Con (SOME (Short «Item»))
                  [Con (SOME (Short «Some»)) [Var (Short «v14»)]; Lit (StrLit «handle»);
                   Con (SOME (Short «::»))
                     [App Opapp
                        [App Opapp [App Opapp [Var (Short «clos_to_display»); Var (Short «v44»)]; Var (Short «v45»)];
                         Var (Short «v13»)];
                      Con (SOME (Short «::»))
                        [App Opapp [Var (Short «display_num_as_varn»); Var (Short «v45»)];
                         Con (SOME (Short «::»))
                           [App Opapp
                              [App Opapp
                                 [App Opapp [Var (Short «clos_to_display»); Var (Short «v44»)];
                                  App (Arith Add IntT) [Var (Short «v45»); Lit (IntLit 1)]]; Var (Short «v12»)];
                            Con (SOME (Short «[]»)) []]]]]);
               (Pcon (SOME (Short «Tick_4»)) [Pvar «v16»; Pvar «v15»],
                Con (SOME (Short «Item»))
                  [Con (SOME (Short «Some»)) [Var (Short «v16»)]; Lit (StrLit «tick»);
                   Con (SOME (Short «::»))
                     [App Opapp
                        [App Opapp [App Opapp [Var (Short «clos_to_display»); Var (Short «v44»)]; Var (Short «v45»)];
                         Var (Short «v15»)]; Con (SOME (Short «[]»)) []]]);
               (Pcon (SOME (Short «Call_4»)) [Pvar «v20»; Pvar «v19»; Pvar «v18»; Pvar «v17»],
                Con (SOME (Short «Item»))
                  [Con (SOME (Short «Some»)) [Var (Short «v20»)]; Lit (StrLit «call»);
                   App ListAppend
                     [Con (SOME (Short «::»))
                        [App Opapp [Var (Short «num_to_display»); Var (Short «v19»)];
                         Con (SOME (Short «::»))
                           [Con (SOME (Short «String_1»))
                              [App Opapp
                                 [App Opapp [Var (Short «attach_name»); Var (Short «v44»)];
                                  Con (SOME (Short «Some»)) [Var (Short «v18»)]]]; Con (SOME (Short «[]»)) []]];
                      App Opapp
                        [App Opapp
                           [App Opapp [Var (Short «clos_to_display_list»); Var (Short «v44»)]; Var (Short «v45»)];
                         Var (Short «v17»)]]]);
               (Pcon (SOME (Short «App_1»)) [Pvar «v25»; Pvar «v24»; Pvar «v23»; Pvar «v22»],
                Con (SOME (Short «Item»))
                  [Con (SOME (Short «Some»)) [Var (Short «v25»)]; Lit (StrLit «app»);
                   App ListAppend
                     [Con (SOME (Short «::»))
                        [Mat (Var (Short «v24»))
                           [(Pcon (SOME (Short «None»)) [],App Opapp [Var (Short «empty_item»); Lit (StrLit «none»)]);
                            (Pcon (SOME (Short «Some»)) [Pvar «v21»],
                             Con (SOME (Short «Item»))
                               [Con (SOME (Short «None»)) []; Lit (StrLit «some»);
                                Con (SOME (Short «::»))
                                  [App Opapp [Var (Short «num_to_display»); Var (Short «v21»)];
                                   Con (SOME (Short «[]»)) []]])];
                         Con (SOME (Short «::»))
                           [App Opapp
                              [App Opapp
                                 [App Opapp [Var (Short «clos_to_display»); Var (Short «v44»)]; Var (Short «v45»)];
                               Var (Short «v23»)]; Con (SOME (Short «[]»)) []]];
                      App Opapp
                        [App Opapp
                           [App Opapp [Var (Short «clos_to_display_list»); Var (Short «v44»)]; Var (Short «v45»)];
                         Var (Short «v22»)]]]);
               (Pcon (SOME (Short «Fn»)) [Pvar «v33»; Pvar «v32»; Pvar «v31»; Pvar «v30»; Pvar «v29»],
                Con (SOME (Short «Item»))
                  [Con (SOME (Short «Some»)) [Con (SOME (Short «None_1»)) []];
                   App Opapp [App Opapp [Var (Short «add_name_hint»); Lit (StrLit «fn»)]; Var (Short «v33»)];
                   Con (SOME (Short «::»))
                     [Mat (Var (Short «v32»))
                        [(Pcon (SOME (Short «None»)) [],App Opapp [Var (Short «empty_item»); Lit (StrLit «none»)]);
                         (Pcon (SOME (Short «Some»)) [Pvar «v26»],
                          Con (SOME (Short «Item»))
                            [Con (SOME (Short «None»)) []; Lit (StrLit «some»);
                             Con (SOME (Short «::»))
                               [App Opapp [Var (Short «num_to_display»); Var (Short «v26»)]; Con (SOME (Short «[]»)) []]])];
                      Con (SOME (Short «::»))
                        [Mat (Var (Short «v31»))
                           [(Pcon (SOME (Short «None»)) [],App Opapp [Var (Short «empty_item»); Lit (StrLit «none»)]);
                            (Pcon (SOME (Short «Some»)) [Pvar «v27»],
                             Con (SOME (Short «Item»))
                               [Con (SOME (Short «None»)) []; Lit (StrLit «some»);
                                Con (SOME (Short «::»))
                                  [Con (SOME (Short «Tuple»))
                                     [App Opapp
                                        [App Opapp [Var (Long «List» (Short «map»)); Var (Short «num_to_display»)];
                                         Var (Short «v27»)]]; Con (SOME (Short «[]»)) []]])];
                         Con (SOME (Short «::»))
                           [Con (SOME (Short «Tuple»))
                              [App Opapp
                                 [App Opapp
                                    [Var (Long «List» (Short «map»));
                                     Fun «v28» (Con (SOME (Short «String_1»)) [Var (Short «v28»)])];
                                  App Opapp
                                    [App Opapp [Var (Short «num_to_varn_list»); Var (Short «v45»)]; Var (Short «v30»)]]];
                            Con (SOME (Short «::»))
                              [App Opapp
                                 [App Opapp
                                    [App Opapp [Var (Short «clos_to_display»); Var (Short «v44»)]; Var (Short «v45»)];
                                  Var (Short «v29»)]; Con (SOME (Short «[]»)) []]]]]]);
               (Pcon (SOME (Short «Letrec_1»)) [Pvar «v40»; Pvar «v39»; Pvar «v38»; Pvar «v37»; Pvar «v36»],
                Con (SOME (Short «Item»))
                  [Con (SOME (Short «Some»)) [Con (SOME (Short «None_1»)) []];
                   App Opapp
                     [App Opapp [Var (Short «add_name_hint»); Lit (StrLit «letrec»)];
                      App Opapp [Var (Short «commas»); Var (Short «v40»)]];
                   Con (SOME (Short «::»))
                     [Mat (Var (Short «v39»))
                        [(Pcon (SOME (Short «None»)) [],App Opapp [Var (Short «empty_item»); Lit (StrLit «none»)]);
                         (Pcon (SOME (Short «Some»)) [Pvar «v34»],
                          Con (SOME (Short «Item»))
                            [Con (SOME (Short «None»)) []; Lit (StrLit «some»);
                             Con (SOME (Short «::»))
                               [App Opapp [Var (Short «num_to_display»); Var (Short «v34»)]; Con (SOME (Short «[]»)) []]])];
                      Con (SOME (Short «::»))
                        [Mat (Var (Short «v38»))
                           [(Pcon (SOME (Short «None»)) [],App Opapp [Var (Short «empty_item»); Lit (StrLit «none»)]);
                            (Pcon (SOME (Short «Some»)) [Pvar «v35»],
                             Con (SOME (Short «Item»))
                               [Con (SOME (Short «None»)) []; Lit (StrLit «some»);
                                Con (SOME (Short «::»))
                                  [Con (SOME (Short «Tuple»))
                                     [App Opapp
                                        [App Opapp [Var (Long «List» (Short «map»)); Var (Short «num_to_display»)];
                                         Var (Short «v35»)]]; Con (SOME (Short «[]»)) []]])];
                         Con (SOME (Short «::»))
                           [Con (SOME (Short «Tuple»))
                              [App Opapp
                                 [App Opapp
                                    [App Opapp
                                       [App Opapp
                                          [App Opapp [Var (Short «clos_to_display_letrecs»); Var (Short «v44»)];
                                           Var (Short «v45»)];
                                        Let (SOME «k»)
                                          (App (Arith Sub IntT)
                                             [App Opapp [Var (Long «List» (Short «length»)); Var (Short «v37»)];
                                              Lit (IntLit 1)])
                                          (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                             (Lit (IntLit 0)) (Var (Short «k»)))];
                                     App Opapp [Var (Long «List» (Short «length»)); Var (Short «v37»)]];
                                  Var (Short «v37»)]];
                            Con (SOME (Short «::»))
                              [App Opapp
                                 [App Opapp
                                    [App Opapp [Var (Short «clos_to_display»); Var (Short «v44»)]; Var (Short «v45»)];
                                  Var (Short «v36»)]; Con (SOME (Short «[]»)) []]]]]]);
               (Pcon (SOME (Short «Op_2»)) [Pvar «v43»; Pvar «v42»; Pvar «v41»],
                Con (SOME (Short «Item»))
                  [Con (SOME (Short «Some»)) [Var (Short «v43»)]; Lit (StrLit «op»);
                   Con (SOME (Short «::»))
                     [App Opapp
                        [App Opapp [Var (Short «clos_op_to_display»); Con (SOME (Short «Ln»)) []]; Var (Short «v42»)];
                      App Opapp
                        [App Opapp
                           [App Opapp [Var (Short «clos_to_display_list»); Var (Short «v44»)]; Var (Short «v45»)];
                         Var (Short «v41»)]]])])));
     («clos_to_display_list»,«v3»,
      Fun «v4»
        (Fun «v5»
           (Mat (Var (Short «v5»))
              [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
               (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
                Con (SOME (Short «::»))
                  [App Opapp
                     [App Opapp [App Opapp [Var (Short «clos_to_display»); Var (Short «v3»)]; Var (Short «v4»)];
                      Var (Short «v2»)];
                   App Opapp
                     [App Opapp [App Opapp [Var (Short «clos_to_display_list»); Var (Short «v3»)]; Var (Short «v4»)];
                      Var (Short «v1»)]])])));
     («clos_to_display_lets»,«v3»,
      Fun «v4»
        (Fun «v5»
           (Fun «v6»
              (Mat (Var (Short «v6»))
                 [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
                  (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
                   Con (SOME (Short «::»))
                     [Con (SOME (Short «Tuple»))
                        [Con (SOME (Short «::»))
                           [App Opapp
                              [Var (Short «display_num_as_varn»);
                               App (Arith Add IntT) [Var (Short «v4»); Var (Short «v5»)]];
                            Con (SOME (Short «::»))
                              [Con (SOME (Short «String_1»)) [Lit (StrLit «<-»)];
                               Con (SOME (Short «::»))
                                 [App Opapp
                                    [App Opapp
                                       [App Opapp [Var (Short «clos_to_display»); Var (Short «v3»)]; Var (Short «v4»)];
                                     Var (Short «v2»)]; Con (SOME (Short «[]»)) []]]]];
                      App Opapp
                        [App Opapp
                           [App Opapp
                              [App Opapp [Var (Short «clos_to_display_lets»); Var (Short «v3»)]; Var (Short «v4»)];
                            Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v5»); Lit (IntLit 1)])
                              (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                                 (Var (Short «k»)))]; Var (Short «v1»)]])]))));
     («clos_to_display_letrecs»,«v7»,
      Fun «v8»
        (Fun «v9»
           (Fun «v10»
              (Fun «v6»
                 (Mat (Var (Short «v6»))
                    [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
                     (Pcon (SOME (Short «::»)) [Pvar «v5»; Pvar «v4»],
                      Mat (Var (Short «v5»))
                        [(Pcon NONE [Pvar «v3»; Pvar «v2»],
                          Con (SOME (Short «::»))
                            [Con (SOME (Short «Tuple»))
                               [Con (SOME (Short «::»))
                                  [App Opapp
                                     [Var (Short «display_num_as_varn»);
                                      App (Arith Add IntT) [Var (Short «v8»); Var (Short «v9»)]];
                                   Con (SOME (Short «::»))
                                     [Con (SOME (Short «Tuple»))
                                        [App Opapp
                                           [App Opapp
                                              [Var (Long «List» (Short «map»));
                                               Fun «v1» (Con (SOME (Short «String_1»)) [Var (Short «v1»)])];
                                            App Opapp
                                              [App Opapp
                                                 [Var (Short «num_to_varn_list»);
                                                  Let (SOME «k»)
                                                    (App (Arith Sub IntT)
                                                       [App (Arith Add IntT) [Var (Short «v8»); Var (Short «v10»)];
                                                        Lit (IntLit 1)])
                                                    (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                                       (Lit (IntLit 0)) (Var (Short «k»)))]; Var (Short «v3»)]]];
                                      Con (SOME (Short «::»))
                                        [App Opapp
                                           [App Opapp
                                              [App Opapp [Var (Short «clos_to_display»); Var (Short «v7»)];
                                               App (Arith Add IntT)
                                                 [App (Arith Add IntT) [Var (Short «v8»); Var (Short «v10»)];
                                                  Var (Short «v3»)]]; Var (Short «v2»)]; Con (SOME (Short «[]»)) []]]]];
                             App Opapp
                               [App Opapp
                                  [App Opapp
                                     [App Opapp
                                        [App Opapp [Var (Short «clos_to_display_letrecs»); Var (Short «v7»)];
                                         Var (Short «v8»)];
                                      Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v9»); Lit (IntLit 1)])
                                        (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                           (Lit (IntLit 0)) (Var (Short «k»)))]; Var (Short «v10»)]; Var (Short «v4»)]])])])))))]
    «clos_to_display_list» -/
def clos_to_display_list_v : v :=
  Recclosure (merge_env explorerProg_env_96 (merge_env decProg_env_4 init_env))
    [(implode (lit "clos_to_display"), implode (lit "v44"),
        ast.Fun (implode (lit "v45"))
          (ast.Fun (implode (lit "v46"))
            (ast.Mat (Ident («namespace».Short (implode (lit "v46"))))
              [(ast.Pcon (some («namespace».Short (implode (lit "Var_3"))))
                    [ast.Pvar (implode (lit "v2")), ast.Pvar (implode (lit "v1"))],
                  ast.Con (some («namespace».Short (implode (lit "Item"))))
                    [ast.Con (some («namespace».Short (implode (lit "Some"))))
                        [Ident («namespace».Short (implode (lit "v2")))],
                      ast.Lit (StrLit (implode (lit "var"))),
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.App Opapp
                            [Ident («namespace».Short (implode (lit "display_num_as_varn"))),
                              ast.Let (some (implode (lit "k")))
                                (ast.App (Arith ast.Sub IntT)
                                  [ast.Let (some (implode (lit "k")))
                                      (ast.App (Arith ast.Sub IntT)
                                        [Ident («namespace».Short (implode (lit "v45"))),
                                          Ident («namespace».Short (implode (lit "v1")))])
                                      (ast.If
                                        (ast.App (Test (Compare Lt) IntT)
                                          [Ident («namespace».Short (implode (lit "k"))),
                                            ast.Lit (IntLit (int_of_num 0))])
                                        (ast.Lit (IntLit (int_of_num 0)))
                                        (Ident («namespace».Short (implode (lit "k"))))),
                                    ast.Lit (IntLit (int_of_num 1))])
                                (ast.If
                                  (ast.App (Test (Compare Lt) IntT)
                                    [Ident («namespace».Short (implode (lit "k"))), ast.Lit (IntLit (int_of_num 0))])
                                  (ast.Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k")))))],
                          ast.Con (some («namespace».Short (implode (lit "[]")))) []]]),
                (ast.Pcon (some («namespace».Short (implode (lit "If_4"))))
                    [ast.Pvar (implode (lit "v6")), ast.Pvar (implode (lit "v5")), ast.Pvar (implode (lit "v4")),
                      ast.Pvar (implode (lit "v3"))],
                  ast.Con (some («namespace».Short (implode (lit "Item"))))
                    [ast.Con (some («namespace».Short (implode (lit "Some"))))
                        [Ident («namespace».Short (implode (lit "v6")))],
                      ast.Lit (StrLit (implode (lit "if"))),
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.App Opapp
                            [ast.App Opapp
                                [ast.App Opapp
                                    [Ident («namespace».Short (implode (lit "clos_to_display"))),
                                      Ident («namespace».Short (implode (lit "v44")))],
                                  Ident («namespace».Short (implode (lit "v45")))],
                              Ident («namespace».Short (implode (lit "v5")))],
                          ast.Con (some («namespace».Short (implode (lit "::"))))
                            [ast.App Opapp
                                [ast.App Opapp
                                    [ast.App Opapp
                                        [Ident («namespace».Short (implode (lit "clos_to_display"))),
                                          Ident («namespace».Short (implode (lit "v44")))],
                                      Ident («namespace».Short (implode (lit "v45")))],
                                  Ident («namespace».Short (implode (lit "v4")))],
                              ast.Con (some («namespace».Short (implode (lit "::"))))
                                [ast.App Opapp
                                    [ast.App Opapp
                                        [ast.App Opapp
                                            [Ident («namespace».Short (implode (lit "clos_to_display"))),
                                              Ident («namespace».Short (implode (lit "v44")))],
                                          Ident («namespace».Short (implode (lit "v45")))],
                                      Ident («namespace».Short (implode (lit "v3")))],
                                  ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
                (ast.Pcon (some («namespace».Short (implode (lit "Let_3"))))
                    [ast.Pvar (implode (lit "v9")), ast.Pvar (implode (lit "v8")), ast.Pvar (implode (lit "v7"))],
                  ast.App Opapp
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "separate_lines"))),
                          ast.Lit (StrLit (implode (lit "let")))],
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.Con (some («namespace».Short (implode (lit "Tuple"))))
                            [ast.App Opapp
                                [ast.App Opapp
                                    [ast.App Opapp
                                        [ast.App Opapp
                                            [Ident («namespace».Short (implode (lit "clos_to_display_lets"))),
                                              Ident («namespace».Short (implode (lit "v44")))],
                                          Ident («namespace».Short (implode (lit "v45")))],
                                      ast.Let (some (implode (lit "k")))
                                        (ast.App (Arith ast.Sub IntT)
                                          [ast.App Opapp
                                              [Ident
                                                  («namespace».Long (implode (lit "List"))
                                                    («namespace».Short (implode (lit "length")))),
                                                Ident («namespace».Short (implode (lit "v8")))],
                                            ast.Lit (IntLit (int_of_num 1))])
                                        (ast.If
                                          (ast.App (Test (Compare Lt) IntT)
                                            [Ident («namespace».Short (implode (lit "k"))),
                                              ast.Lit (IntLit (int_of_num 0))])
                                          (ast.Lit (IntLit (int_of_num 0)))
                                          (Ident («namespace».Short (implode (lit "k")))))],
                                  Ident («namespace».Short (implode (lit "v8")))]],
                          ast.Con (some («namespace».Short (implode (lit "::"))))
                            [ast.App Opapp
                                [ast.App Opapp
                                    [ast.App Opapp
                                        [Ident («namespace».Short (implode (lit "clos_to_display"))),
                                          Ident («namespace».Short (implode (lit "v44")))],
                                      ast.App (Arith ast.Add IntT)
                                        [Ident («namespace».Short (implode (lit "v45"))),
                                          ast.App Opapp
                                            [Ident
                                                («namespace».Long (implode (lit "List"))
                                                  («namespace».Short (implode (lit "length")))),
                                              Ident («namespace».Short (implode (lit "v8")))]]],
                                  Ident («namespace».Short (implode (lit "v7")))],
                              ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]),
                (ast.Pcon (some («namespace».Short (implode (lit "Raise_4"))))
                    [ast.Pvar (implode (lit "v11")), ast.Pvar (implode (lit "v10"))],
                  ast.Con (some («namespace».Short (implode (lit "Item"))))
                    [ast.Con (some («namespace».Short (implode (lit "Some"))))
                        [Ident («namespace».Short (implode (lit "v11")))],
                      ast.Lit (StrLit (implode (lit "raise"))),
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.App Opapp
                            [ast.App Opapp
                                [ast.App Opapp
                                    [Ident («namespace».Short (implode (lit "clos_to_display"))),
                                      Ident («namespace».Short (implode (lit "v44")))],
                                  Ident («namespace».Short (implode (lit "v45")))],
                              Ident («namespace».Short (implode (lit "v10")))],
                          ast.Con (some («namespace».Short (implode (lit "[]")))) []]]),
                (ast.Pcon (some («namespace».Short (implode (lit "Handle_2"))))
                    [ast.Pvar (implode (lit "v14")), ast.Pvar (implode (lit "v13")), ast.Pvar (implode (lit "v12"))],
                  ast.Con (some («namespace».Short (implode (lit "Item"))))
                    [ast.Con (some («namespace».Short (implode (lit "Some"))))
                        [Ident («namespace».Short (implode (lit "v14")))],
                      ast.Lit (StrLit (implode (lit "handle"))),
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.App Opapp
                            [ast.App Opapp
                                [ast.App Opapp
                                    [Ident («namespace».Short (implode (lit "clos_to_display"))),
                                      Ident («namespace».Short (implode (lit "v44")))],
                                  Ident («namespace».Short (implode (lit "v45")))],
                              Ident («namespace».Short (implode (lit "v13")))],
                          ast.Con (some («namespace».Short (implode (lit "::"))))
                            [ast.App Opapp
                                [Ident («namespace».Short (implode (lit "display_num_as_varn"))),
                                  Ident («namespace».Short (implode (lit "v45")))],
                              ast.Con (some («namespace».Short (implode (lit "::"))))
                                [ast.App Opapp
                                    [ast.App Opapp
                                        [ast.App Opapp
                                            [Ident («namespace».Short (implode (lit "clos_to_display"))),
                                              Ident («namespace».Short (implode (lit "v44")))],
                                          ast.App (Arith ast.Add IntT)
                                            [Ident («namespace».Short (implode (lit "v45"))),
                                              ast.Lit (IntLit (int_of_num 1))]],
                                      Ident («namespace».Short (implode (lit "v12")))],
                                  ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
                (ast.Pcon (some («namespace».Short (implode (lit "Tick_4"))))
                    [ast.Pvar (implode (lit "v16")), ast.Pvar (implode (lit "v15"))],
                  ast.Con (some («namespace».Short (implode (lit "Item"))))
                    [ast.Con (some («namespace».Short (implode (lit "Some"))))
                        [Ident («namespace».Short (implode (lit "v16")))],
                      ast.Lit (StrLit (implode (lit "tick"))),
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.App Opapp
                            [ast.App Opapp
                                [ast.App Opapp
                                    [Ident («namespace».Short (implode (lit "clos_to_display"))),
                                      Ident («namespace».Short (implode (lit "v44")))],
                                  Ident («namespace».Short (implode (lit "v45")))],
                              Ident («namespace».Short (implode (lit "v15")))],
                          ast.Con (some («namespace».Short (implode (lit "[]")))) []]]),
                (ast.Pcon (some («namespace».Short (implode (lit "Call_4"))))
                    [ast.Pvar (implode (lit "v20")), ast.Pvar (implode (lit "v19")), ast.Pvar (implode (lit "v18")),
                      ast.Pvar (implode (lit "v17"))],
                  ast.Con (some («namespace».Short (implode (lit "Item"))))
                    [ast.Con (some («namespace».Short (implode (lit "Some"))))
                        [Ident («namespace».Short (implode (lit "v20")))],
                      ast.Lit (StrLit (implode (lit "call"))),
                      ast.App ListAppend
                        [ast.Con (some («namespace».Short (implode (lit "::"))))
                            [ast.App Opapp
                                [Ident («namespace».Short (implode (lit "num_to_display"))),
                                  Ident («namespace».Short (implode (lit "v19")))],
                              ast.Con (some («namespace».Short (implode (lit "::"))))
                                [ast.Con (some («namespace».Short (implode (lit "String_1"))))
                                    [ast.App Opapp
                                        [ast.App Opapp
                                            [Ident («namespace».Short (implode (lit "attach_name"))),
                                              Ident («namespace».Short (implode (lit "v44")))],
                                          ast.Con (some («namespace».Short (implode (lit "Some"))))
                                            [Ident («namespace».Short (implode (lit "v18")))]]],
                                  ast.Con (some («namespace».Short (implode (lit "[]")))) []]],
                          ast.App Opapp
                            [ast.App Opapp
                                [ast.App Opapp
                                    [Ident («namespace».Short (implode (lit "clos_to_display_list"))),
                                      Ident («namespace».Short (implode (lit "v44")))],
                                  Ident («namespace».Short (implode (lit "v45")))],
                              Ident («namespace».Short (implode (lit "v17")))]]]),
                (ast.Pcon (some («namespace».Short (implode (lit "App_1"))))
                    [ast.Pvar (implode (lit "v25")), ast.Pvar (implode (lit "v24")), ast.Pvar (implode (lit "v23")),
                      ast.Pvar (implode (lit "v22"))],
                  ast.Con (some («namespace».Short (implode (lit "Item"))))
                    [ast.Con (some («namespace».Short (implode (lit "Some"))))
                        [Ident («namespace».Short (implode (lit "v25")))],
                      ast.Lit (StrLit (implode (lit "app"))),
                      ast.App ListAppend
                        [ast.Con (some («namespace».Short (implode (lit "::"))))
                            [ast.Mat (Ident («namespace».Short (implode (lit "v24"))))
                                [(ast.Pcon (some («namespace».Short (implode (lit "None")))) [],
                                    ast.App Opapp
                                      [Ident («namespace».Short (implode (lit "empty_item"))),
                                        ast.Lit (StrLit (implode (lit "none")))]),
                                  (ast.Pcon (some («namespace».Short (implode (lit "Some"))))
                                      [ast.Pvar (implode (lit "v21"))],
                                    ast.Con (some («namespace».Short (implode (lit "Item"))))
                                      [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                                        ast.Lit (StrLit (implode (lit "some"))),
                                        ast.Con (some («namespace».Short (implode (lit "::"))))
                                          [ast.App Opapp
                                              [Ident («namespace».Short (implode (lit "num_to_display"))),
                                                Ident («namespace».Short (implode (lit "v21")))],
                                            ast.Con (some («namespace».Short (implode (lit "[]")))) []]])],
                              ast.Con (some («namespace».Short (implode (lit "::"))))
                                [ast.App Opapp
                                    [ast.App Opapp
                                        [ast.App Opapp
                                            [Ident («namespace».Short (implode (lit "clos_to_display"))),
                                              Ident («namespace».Short (implode (lit "v44")))],
                                          Ident («namespace».Short (implode (lit "v45")))],
                                      Ident («namespace».Short (implode (lit "v23")))],
                                  ast.Con (some («namespace».Short (implode (lit "[]")))) []]],
                          ast.App Opapp
                            [ast.App Opapp
                                [ast.App Opapp
                                    [Ident («namespace».Short (implode (lit "clos_to_display_list"))),
                                      Ident («namespace».Short (implode (lit "v44")))],
                                  Ident («namespace».Short (implode (lit "v45")))],
                              Ident («namespace».Short (implode (lit "v22")))]]]),
                (ast.Pcon (some («namespace».Short (implode (lit "Fn"))))
                    [ast.Pvar (implode (lit "v33")), ast.Pvar (implode (lit "v32")), ast.Pvar (implode (lit "v31")),
                      ast.Pvar (implode (lit "v30")), ast.Pvar (implode (lit "v29"))],
                  ast.Con (some («namespace».Short (implode (lit "Item"))))
                    [ast.Con (some («namespace».Short (implode (lit "Some"))))
                        [ast.Con (some («namespace».Short (implode (lit "None_1")))) []],
                      ast.App Opapp
                        [ast.App Opapp
                            [Ident («namespace».Short (implode (lit "add_name_hint"))),
                              ast.Lit (StrLit (implode (lit "fn")))],
                          Ident («namespace».Short (implode (lit "v33")))],
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.Mat (Ident («namespace».Short (implode (lit "v32"))))
                            [(ast.Pcon (some («namespace».Short (implode (lit "None")))) [],
                                ast.App Opapp
                                  [Ident («namespace».Short (implode (lit "empty_item"))),
                                    ast.Lit (StrLit (implode (lit "none")))]),
                              (ast.Pcon (some («namespace».Short (implode (lit "Some"))))
                                  [ast.Pvar (implode (lit "v26"))],
                                ast.Con (some («namespace».Short (implode (lit "Item"))))
                                  [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                                    ast.Lit (StrLit (implode (lit "some"))),
                                    ast.Con (some («namespace».Short (implode (lit "::"))))
                                      [ast.App Opapp
                                          [Ident («namespace».Short (implode (lit "num_to_display"))),
                                            Ident («namespace».Short (implode (lit "v26")))],
                                        ast.Con (some («namespace».Short (implode (lit "[]")))) []]])],
                          ast.Con (some («namespace».Short (implode (lit "::"))))
                            [ast.Mat (Ident («namespace».Short (implode (lit "v31"))))
                                [(ast.Pcon (some («namespace».Short (implode (lit "None")))) [],
                                    ast.App Opapp
                                      [Ident («namespace».Short (implode (lit "empty_item"))),
                                        ast.Lit (StrLit (implode (lit "none")))]),
                                  (ast.Pcon (some («namespace».Short (implode (lit "Some"))))
                                      [ast.Pvar (implode (lit "v27"))],
                                    ast.Con (some («namespace».Short (implode (lit "Item"))))
                                      [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                                        ast.Lit (StrLit (implode (lit "some"))),
                                        ast.Con (some («namespace».Short (implode (lit "::"))))
                                          [ast.Con (some («namespace».Short (implode (lit "Tuple"))))
                                              [ast.App Opapp
                                                  [ast.App Opapp
                                                      [Ident
                                                          («namespace».Long (implode (lit "List"))
                                                            («namespace».Short (implode (lit "map")))),
                                                        Ident («namespace».Short (implode (lit "num_to_display")))],
                                                    Ident («namespace».Short (implode (lit "v27")))]],
                                            ast.Con (some («namespace».Short (implode (lit "[]")))) []]])],
                              ast.Con (some («namespace».Short (implode (lit "::"))))
                                [ast.Con (some («namespace».Short (implode (lit "Tuple"))))
                                    [ast.App Opapp
                                        [ast.App Opapp
                                            [Ident
                                                («namespace».Long (implode (lit "List"))
                                                  («namespace».Short (implode (lit "map")))),
                                              ast.Fun (implode (lit "v28"))
                                                (ast.Con (some («namespace».Short (implode (lit "String_1"))))
                                                  [Ident («namespace».Short (implode (lit "v28")))])],
                                          ast.App Opapp
                                            [ast.App Opapp
                                                [Ident («namespace».Short (implode (lit "num_to_varn_list"))),
                                                  Ident («namespace».Short (implode (lit "v45")))],
                                              Ident («namespace».Short (implode (lit "v30")))]]],
                                  ast.Con (some («namespace».Short (implode (lit "::"))))
                                    [ast.App Opapp
                                        [ast.App Opapp
                                            [ast.App Opapp
                                                [Ident («namespace».Short (implode (lit "clos_to_display"))),
                                                  Ident («namespace».Short (implode (lit "v44")))],
                                              Ident («namespace».Short (implode (lit "v45")))],
                                          Ident («namespace».Short (implode (lit "v29")))],
                                      ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]]]),
                (ast.Pcon (some («namespace».Short (implode (lit "Letrec_1"))))
                    [ast.Pvar (implode (lit "v40")), ast.Pvar (implode (lit "v39")), ast.Pvar (implode (lit "v38")),
                      ast.Pvar (implode (lit "v37")), ast.Pvar (implode (lit "v36"))],
                  ast.Con (some («namespace».Short (implode (lit "Item"))))
                    [ast.Con (some («namespace».Short (implode (lit "Some"))))
                        [ast.Con (some («namespace».Short (implode (lit "None_1")))) []],
                      ast.App Opapp
                        [ast.App Opapp
                            [Ident («namespace».Short (implode (lit "add_name_hint"))),
                              ast.Lit (StrLit (implode (lit "letrec")))],
                          ast.App Opapp
                            [Ident («namespace».Short (implode (lit "commas"))),
                              Ident («namespace».Short (implode (lit "v40")))]],
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.Mat (Ident («namespace».Short (implode (lit "v39"))))
                            [(ast.Pcon (some («namespace».Short (implode (lit "None")))) [],
                                ast.App Opapp
                                  [Ident («namespace».Short (implode (lit "empty_item"))),
                                    ast.Lit (StrLit (implode (lit "none")))]),
                              (ast.Pcon (some («namespace».Short (implode (lit "Some"))))
                                  [ast.Pvar (implode (lit "v34"))],
                                ast.Con (some («namespace».Short (implode (lit "Item"))))
                                  [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                                    ast.Lit (StrLit (implode (lit "some"))),
                                    ast.Con (some («namespace».Short (implode (lit "::"))))
                                      [ast.App Opapp
                                          [Ident («namespace».Short (implode (lit "num_to_display"))),
                                            Ident («namespace».Short (implode (lit "v34")))],
                                        ast.Con (some («namespace».Short (implode (lit "[]")))) []]])],
                          ast.Con (some («namespace».Short (implode (lit "::"))))
                            [ast.Mat (Ident («namespace».Short (implode (lit "v38"))))
                                [(ast.Pcon (some («namespace».Short (implode (lit "None")))) [],
                                    ast.App Opapp
                                      [Ident («namespace».Short (implode (lit "empty_item"))),
                                        ast.Lit (StrLit (implode (lit "none")))]),
                                  (ast.Pcon (some («namespace».Short (implode (lit "Some"))))
                                      [ast.Pvar (implode (lit "v35"))],
                                    ast.Con (some («namespace».Short (implode (lit "Item"))))
                                      [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                                        ast.Lit (StrLit (implode (lit "some"))),
                                        ast.Con (some («namespace».Short (implode (lit "::"))))
                                          [ast.Con (some («namespace».Short (implode (lit "Tuple"))))
                                              [ast.App Opapp
                                                  [ast.App Opapp
                                                      [Ident
                                                          («namespace».Long (implode (lit "List"))
                                                            («namespace».Short (implode (lit "map")))),
                                                        Ident («namespace».Short (implode (lit "num_to_display")))],
                                                    Ident («namespace».Short (implode (lit "v35")))]],
                                            ast.Con (some («namespace».Short (implode (lit "[]")))) []]])],
                              ast.Con (some («namespace».Short (implode (lit "::"))))
                                [ast.Con (some («namespace».Short (implode (lit "Tuple"))))
                                    [ast.App Opapp
                                        [ast.App Opapp
                                            [ast.App Opapp
                                                [ast.App Opapp
                                                    [ast.App Opapp
                                                        [Ident
                                                            («namespace».Short
                                                              (implode (lit "clos_to_display_letrecs"))),
                                                          Ident («namespace».Short (implode (lit "v44")))],
                                                      Ident («namespace».Short (implode (lit "v45")))],
                                                  ast.Let (some (implode (lit "k")))
                                                    (ast.App (Arith ast.Sub IntT)
                                                      [ast.App Opapp
                                                          [Ident
                                                              («namespace».Long (implode (lit "List"))
                                                                («namespace».Short (implode (lit "length")))),
                                                            Ident («namespace».Short (implode (lit "v37")))],
                                                        ast.Lit (IntLit (int_of_num 1))])
                                                    (ast.If
                                                      (ast.App (Test (Compare Lt) IntT)
                                                        [Ident («namespace».Short (implode (lit "k"))),
                                                          ast.Lit (IntLit (int_of_num 0))])
                                                      (ast.Lit (IntLit (int_of_num 0)))
                                                      (Ident («namespace».Short (implode (lit "k")))))],
                                              ast.App Opapp
                                                [Ident
                                                    («namespace».Long (implode (lit "List"))
                                                      («namespace».Short (implode (lit "length")))),
                                                  Ident («namespace».Short (implode (lit "v37")))]],
                                          Ident («namespace».Short (implode (lit "v37")))]],
                                  ast.Con (some («namespace».Short (implode (lit "::"))))
                                    [ast.App Opapp
                                        [ast.App Opapp
                                            [ast.App Opapp
                                                [Ident («namespace».Short (implode (lit "clos_to_display"))),
                                                  Ident («namespace».Short (implode (lit "v44")))],
                                              Ident («namespace».Short (implode (lit "v45")))],
                                          Ident («namespace».Short (implode (lit "v36")))],
                                      ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]]]),
                (ast.Pcon (some («namespace».Short (implode (lit "Op_2"))))
                    [ast.Pvar (implode (lit "v43")), ast.Pvar (implode (lit "v42")), ast.Pvar (implode (lit "v41"))],
                  ast.Con (some («namespace».Short (implode (lit "Item"))))
                    [ast.Con (some («namespace».Short (implode (lit "Some"))))
                        [Ident («namespace».Short (implode (lit "v43")))],
                      ast.Lit (StrLit (implode (lit "op"))),
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.App Opapp
                            [ast.App Opapp
                                [Ident («namespace».Short (implode (lit "clos_op_to_display"))),
                                  ast.Con (some («namespace».Short (implode (lit "Ln")))) []],
                              Ident («namespace».Short (implode (lit "v42")))],
                          ast.App Opapp
                            [ast.App Opapp
                                [ast.App Opapp
                                    [Ident («namespace».Short (implode (lit "clos_to_display_list"))),
                                      Ident («namespace».Short (implode (lit "v44")))],
                                  Ident («namespace».Short (implode (lit "v45")))],
                              Ident («namespace».Short (implode (lit "v41")))]]])]))),
      (implode (lit "clos_to_display_list"), implode (lit "v3"),
        ast.Fun (implode (lit "v4"))
          (ast.Fun (implode (lit "v5"))
            (ast.Mat (Ident («namespace».Short (implode (lit "v5"))))
              [(ast.Pcon (some («namespace».Short (implode (lit "[]")))) [],
                  ast.Con (some («namespace».Short (implode (lit "[]")))) []),
                (ast.Pcon (some («namespace».Short (implode (lit "::"))))
                    [ast.Pvar (implode (lit "v2")), ast.Pvar (implode (lit "v1"))],
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.App Opapp
                        [ast.App Opapp
                            [ast.App Opapp
                                [Ident («namespace».Short (implode (lit "clos_to_display"))),
                                  Ident («namespace».Short (implode (lit "v3")))],
                              Ident («namespace».Short (implode (lit "v4")))],
                          Ident («namespace».Short (implode (lit "v2")))],
                      ast.App Opapp
                        [ast.App Opapp
                            [ast.App Opapp
                                [Ident («namespace».Short (implode (lit "clos_to_display_list"))),
                                  Ident («namespace».Short (implode (lit "v3")))],
                              Ident («namespace».Short (implode (lit "v4")))],
                          Ident («namespace».Short (implode (lit "v1")))]])]))),
      (implode (lit "clos_to_display_lets"), implode (lit "v3"),
        ast.Fun (implode (lit "v4"))
          (ast.Fun (implode (lit "v5"))
            (ast.Fun (implode (lit "v6"))
              (ast.Mat (Ident («namespace».Short (implode (lit "v6"))))
                [(ast.Pcon (some («namespace».Short (implode (lit "[]")))) [],
                    ast.Con (some («namespace».Short (implode (lit "[]")))) []),
                  (ast.Pcon (some («namespace».Short (implode (lit "::"))))
                      [ast.Pvar (implode (lit "v2")), ast.Pvar (implode (lit "v1"))],
                    ast.Con (some («namespace».Short (implode (lit "::"))))
                      [ast.Con (some («namespace».Short (implode (lit "Tuple"))))
                          [ast.Con (some («namespace».Short (implode (lit "::"))))
                              [ast.App Opapp
                                  [Ident («namespace».Short (implode (lit "display_num_as_varn"))),
                                    ast.App (Arith ast.Add IntT)
                                      [Ident («namespace».Short (implode (lit "v4"))),
                                        Ident («namespace».Short (implode (lit "v5")))]],
                                ast.Con (some («namespace».Short (implode (lit "::"))))
                                  [ast.Con (some («namespace».Short (implode (lit "String_1"))))
                                      [ast.Lit (StrLit (implode (lit "<-")))],
                                    ast.Con (some («namespace».Short (implode (lit "::"))))
                                      [ast.App Opapp
                                          [ast.App Opapp
                                              [ast.App Opapp
                                                  [Ident («namespace».Short (implode (lit "clos_to_display"))),
                                                    Ident («namespace».Short (implode (lit "v3")))],
                                                Ident («namespace».Short (implode (lit "v4")))],
                                            Ident («namespace».Short (implode (lit "v2")))],
                                        ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                        ast.App Opapp
                          [ast.App Opapp
                              [ast.App Opapp
                                  [ast.App Opapp
                                      [Ident («namespace».Short (implode (lit "clos_to_display_lets"))),
                                        Ident («namespace».Short (implode (lit "v3")))],
                                    Ident («namespace».Short (implode (lit "v4")))],
                                ast.Let (some (implode (lit "k")))
                                  (ast.App (Arith ast.Sub IntT)
                                    [Ident («namespace».Short (implode (lit "v5"))), ast.Lit (IntLit (int_of_num 1))])
                                  (ast.If
                                    (ast.App (Test (Compare Lt) IntT)
                                      [Ident («namespace».Short (implode (lit "k"))), ast.Lit (IntLit (int_of_num 0))])
                                    (ast.Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k")))))],
                            Ident («namespace».Short (implode (lit "v1")))]])])))),
      (implode (lit "clos_to_display_letrecs"), implode (lit "v7"),
        ast.Fun (implode (lit "v8"))
          (ast.Fun (implode (lit "v9"))
            (ast.Fun (implode (lit "v10"))
              (ast.Fun (implode (lit "v6"))
                (ast.Mat (Ident («namespace».Short (implode (lit "v6"))))
                  [(ast.Pcon (some («namespace».Short (implode (lit "[]")))) [],
                      ast.Con (some («namespace».Short (implode (lit "[]")))) []),
                    (ast.Pcon (some («namespace».Short (implode (lit "::"))))
                        [ast.Pvar (implode (lit "v5")), ast.Pvar (implode (lit "v4"))],
                      ast.Mat (Ident («namespace».Short (implode (lit "v5"))))
                        [(ast.Pcon none [ast.Pvar (implode (lit "v3")), ast.Pvar (implode (lit "v2"))],
                            ast.Con (some («namespace».Short (implode (lit "::"))))
                              [ast.Con (some («namespace».Short (implode (lit "Tuple"))))
                                  [ast.Con (some («namespace».Short (implode (lit "::"))))
                                      [ast.App Opapp
                                          [Ident («namespace».Short (implode (lit "display_num_as_varn"))),
                                            ast.App (Arith ast.Add IntT)
                                              [Ident («namespace».Short (implode (lit "v8"))),
                                                Ident («namespace».Short (implode (lit "v9")))]],
                                        ast.Con (some («namespace».Short (implode (lit "::"))))
                                          [ast.Con (some («namespace».Short (implode (lit "Tuple"))))
                                              [ast.App Opapp
                                                  [ast.App Opapp
                                                      [Ident
                                                          («namespace».Long (implode (lit "List"))
                                                            («namespace».Short (implode (lit "map")))),
                                                        ast.Fun (implode (lit "v1"))
                                                          (ast.Con (some («namespace».Short (implode (lit "String_1"))))
                                                            [Ident («namespace».Short (implode (lit "v1")))])],
                                                    ast.App Opapp
                                                      [ast.App Opapp
                                                          [Ident («namespace».Short (implode (lit "num_to_varn_list"))),
                                                            ast.Let (some (implode (lit "k")))
                                                              (ast.App (Arith ast.Sub IntT)
                                                                [ast.App (Arith ast.Add IntT)
                                                                    [Ident («namespace».Short (implode (lit "v8"))),
                                                                      Ident («namespace».Short (implode (lit "v10")))],
                                                                  ast.Lit (IntLit (int_of_num 1))])
                                                              (ast.If
                                                                (ast.App (Test (Compare Lt) IntT)
                                                                  [Ident («namespace».Short (implode (lit "k"))),
                                                                    ast.Lit (IntLit (int_of_num 0))])
                                                                (ast.Lit (IntLit (int_of_num 0)))
                                                                (Ident («namespace».Short (implode (lit "k")))))],
                                                        Ident («namespace».Short (implode (lit "v3")))]]],
                                            ast.Con (some («namespace».Short (implode (lit "::"))))
                                              [ast.App Opapp
                                                  [ast.App Opapp
                                                      [ast.App Opapp
                                                          [Ident («namespace».Short (implode (lit "clos_to_display"))),
                                                            Ident («namespace».Short (implode (lit "v7")))],
                                                        ast.App (Arith ast.Add IntT)
                                                          [ast.App (Arith ast.Add IntT)
                                                              [Ident («namespace».Short (implode (lit "v8"))),
                                                                Ident («namespace».Short (implode (lit "v10")))],
                                                            Ident («namespace».Short (implode (lit "v3")))]],
                                                    Ident («namespace».Short (implode (lit "v2")))],
                                                ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                                ast.App Opapp
                                  [ast.App Opapp
                                      [ast.App Opapp
                                          [ast.App Opapp
                                              [ast.App Opapp
                                                  [Ident («namespace».Short (implode (lit "clos_to_display_letrecs"))),
                                                    Ident («namespace».Short (implode (lit "v7")))],
                                                Ident («namespace».Short (implode (lit "v8")))],
                                            ast.Let (some (implode (lit "k")))
                                              (ast.App (Arith ast.Sub IntT)
                                                [Ident («namespace».Short (implode (lit "v9"))),
                                                  ast.Lit (IntLit (int_of_num 1))])
                                              (ast.If
                                                (ast.App (Test (Compare Lt) IntT)
                                                  [Ident («namespace».Short (implode (lit "k"))),
                                                    ast.Lit (IntLit (int_of_num 0))])
                                                (ast.Lit (IntLit (int_of_num 0)))
                                                (Ident («namespace».Short (implode (lit "k")))))],
                                        Ident («namespace».Short (implode (lit "v10")))],
                                    Ident («namespace».Short (implode (lit "v4")))]])])])))))]
    (implode (lit "clos_to_display_list"))

/- HOL4: clos_to_display_v =
  Recclosure (merge_env explorerProg_env_96 (merge_env decProg_env_4 init_env))
    [(«clos_to_display»,«v44»,
      Fun «v45»
        (Fun «v46»
           (Mat (Var (Short «v46»))
              [(Pcon (SOME (Short «Var_3»)) [Pvar «v2»; Pvar «v1»],
                Con (SOME (Short «Item»))
                  [Con (SOME (Short «Some»)) [Var (Short «v2»)]; Lit (StrLit «var»);
                   Con (SOME (Short «::»))
                     [App Opapp
                        [Var (Short «display_num_as_varn»);
                         Let (SOME «k»)
                           (App (Arith Sub IntT)
                              [Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v45»); Var (Short «v1»)])
                                 (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                                    (Var (Short «k»))); Lit (IntLit 1)])
                           (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                              (Var (Short «k»)))]; Con (SOME (Short «[]»)) []]]);
               (Pcon (SOME (Short «If_4»)) [Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»],
                Con (SOME (Short «Item»))
                  [Con (SOME (Short «Some»)) [Var (Short «v6»)]; Lit (StrLit «if»);
                   Con (SOME (Short «::»))
                     [App Opapp
                        [App Opapp [App Opapp [Var (Short «clos_to_display»); Var (Short «v44»)]; Var (Short «v45»)];
                         Var (Short «v5»)];
                      Con (SOME (Short «::»))
                        [App Opapp
                           [App Opapp [App Opapp [Var (Short «clos_to_display»); Var (Short «v44»)]; Var (Short «v45»)];
                            Var (Short «v4»)];
                         Con (SOME (Short «::»))
                           [App Opapp
                              [App Opapp
                                 [App Opapp [Var (Short «clos_to_display»); Var (Short «v44»)]; Var (Short «v45»)];
                               Var (Short «v3»)]; Con (SOME (Short «[]»)) []]]]]);
               (Pcon (SOME (Short «Let_3»)) [Pvar «v9»; Pvar «v8»; Pvar «v7»],
                App Opapp
                  [App Opapp [Var (Short «separate_lines»); Lit (StrLit «let»)];
                   Con (SOME (Short «::»))
                     [Con (SOME (Short «Tuple»))
                        [App Opapp
                           [App Opapp
                              [App Opapp
                                 [App Opapp [Var (Short «clos_to_display_lets»); Var (Short «v44»)]; Var (Short «v45»)];
                               Let (SOME «k»)
                                 (App (Arith Sub IntT)
                                    [App Opapp [Var (Long «List» (Short «length»)); Var (Short «v8»)]; Lit (IntLit 1)])
                                 (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                                    (Var (Short «k»)))]; Var (Short «v8»)]];
                      Con (SOME (Short «::»))
                        [App Opapp
                           [App Opapp
                              [App Opapp [Var (Short «clos_to_display»); Var (Short «v44»)];
                               App (Arith Add IntT)
                                 [Var (Short «v45»); App Opapp [Var (Long «List» (Short «length»)); Var (Short «v8»)]]];
                            Var (Short «v7»)]; Con (SOME (Short «[]»)) []]]]);
               (Pcon (SOME (Short «Raise_4»)) [Pvar «v11»; Pvar «v10»],
                Con (SOME (Short «Item»))
                  [Con (SOME (Short «Some»)) [Var (Short «v11»)]; Lit (StrLit «raise»);
                   Con (SOME (Short «::»))
                     [App Opapp
                        [App Opapp [App Opapp [Var (Short «clos_to_display»); Var (Short «v44»)]; Var (Short «v45»)];
                         Var (Short «v10»)]; Con (SOME (Short «[]»)) []]]);
               (Pcon (SOME (Short «Handle_2»)) [Pvar «v14»; Pvar «v13»; Pvar «v12»],
                Con (SOME (Short «Item»))
                  [Con (SOME (Short «Some»)) [Var (Short «v14»)]; Lit (StrLit «handle»);
                   Con (SOME (Short «::»))
                     [App Opapp
                        [App Opapp [App Opapp [Var (Short «clos_to_display»); Var (Short «v44»)]; Var (Short «v45»)];
                         Var (Short «v13»)];
                      Con (SOME (Short «::»))
                        [App Opapp [Var (Short «display_num_as_varn»); Var (Short «v45»)];
                         Con (SOME (Short «::»))
                           [App Opapp
                              [App Opapp
                                 [App Opapp [Var (Short «clos_to_display»); Var (Short «v44»)];
                                  App (Arith Add IntT) [Var (Short «v45»); Lit (IntLit 1)]]; Var (Short «v12»)];
                            Con (SOME (Short «[]»)) []]]]]);
               (Pcon (SOME (Short «Tick_4»)) [Pvar «v16»; Pvar «v15»],
                Con (SOME (Short «Item»))
                  [Con (SOME (Short «Some»)) [Var (Short «v16»)]; Lit (StrLit «tick»);
                   Con (SOME (Short «::»))
                     [App Opapp
                        [App Opapp [App Opapp [Var (Short «clos_to_display»); Var (Short «v44»)]; Var (Short «v45»)];
                         Var (Short «v15»)]; Con (SOME (Short «[]»)) []]]);
               (Pcon (SOME (Short «Call_4»)) [Pvar «v20»; Pvar «v19»; Pvar «v18»; Pvar «v17»],
                Con (SOME (Short «Item»))
                  [Con (SOME (Short «Some»)) [Var (Short «v20»)]; Lit (StrLit «call»);
                   App ListAppend
                     [Con (SOME (Short «::»))
                        [App Opapp [Var (Short «num_to_display»); Var (Short «v19»)];
                         Con (SOME (Short «::»))
                           [Con (SOME (Short «String_1»))
                              [App Opapp
                                 [App Opapp [Var (Short «attach_name»); Var (Short «v44»)];
                                  Con (SOME (Short «Some»)) [Var (Short «v18»)]]]; Con (SOME (Short «[]»)) []]];
                      App Opapp
                        [App Opapp
                           [App Opapp [Var (Short «clos_to_display_list»); Var (Short «v44»)]; Var (Short «v45»)];
                         Var (Short «v17»)]]]);
               (Pcon (SOME (Short «App_1»)) [Pvar «v25»; Pvar «v24»; Pvar «v23»; Pvar «v22»],
                Con (SOME (Short «Item»))
                  [Con (SOME (Short «Some»)) [Var (Short «v25»)]; Lit (StrLit «app»);
                   App ListAppend
                     [Con (SOME (Short «::»))
                        [Mat (Var (Short «v24»))
                           [(Pcon (SOME (Short «None»)) [],App Opapp [Var (Short «empty_item»); Lit (StrLit «none»)]);
                            (Pcon (SOME (Short «Some»)) [Pvar «v21»],
                             Con (SOME (Short «Item»))
                               [Con (SOME (Short «None»)) []; Lit (StrLit «some»);
                                Con (SOME (Short «::»))
                                  [App Opapp [Var (Short «num_to_display»); Var (Short «v21»)];
                                   Con (SOME (Short «[]»)) []]])];
                         Con (SOME (Short «::»))
                           [App Opapp
                              [App Opapp
                                 [App Opapp [Var (Short «clos_to_display»); Var (Short «v44»)]; Var (Short «v45»)];
                               Var (Short «v23»)]; Con (SOME (Short «[]»)) []]];
                      App Opapp
                        [App Opapp
                           [App Opapp [Var (Short «clos_to_display_list»); Var (Short «v44»)]; Var (Short «v45»)];
                         Var (Short «v22»)]]]);
               (Pcon (SOME (Short «Fn»)) [Pvar «v33»; Pvar «v32»; Pvar «v31»; Pvar «v30»; Pvar «v29»],
                Con (SOME (Short «Item»))
                  [Con (SOME (Short «Some»)) [Con (SOME (Short «None_1»)) []];
                   App Opapp [App Opapp [Var (Short «add_name_hint»); Lit (StrLit «fn»)]; Var (Short «v33»)];
                   Con (SOME (Short «::»))
                     [Mat (Var (Short «v32»))
                        [(Pcon (SOME (Short «None»)) [],App Opapp [Var (Short «empty_item»); Lit (StrLit «none»)]);
                         (Pcon (SOME (Short «Some»)) [Pvar «v26»],
                          Con (SOME (Short «Item»))
                            [Con (SOME (Short «None»)) []; Lit (StrLit «some»);
                             Con (SOME (Short «::»))
                               [App Opapp [Var (Short «num_to_display»); Var (Short «v26»)]; Con (SOME (Short «[]»)) []]])];
                      Con (SOME (Short «::»))
                        [Mat (Var (Short «v31»))
                           [(Pcon (SOME (Short «None»)) [],App Opapp [Var (Short «empty_item»); Lit (StrLit «none»)]);
                            (Pcon (SOME (Short «Some»)) [Pvar «v27»],
                             Con (SOME (Short «Item»))
                               [Con (SOME (Short «None»)) []; Lit (StrLit «some»);
                                Con (SOME (Short «::»))
                                  [Con (SOME (Short «Tuple»))
                                     [App Opapp
                                        [App Opapp [Var (Long «List» (Short «map»)); Var (Short «num_to_display»)];
                                         Var (Short «v27»)]]; Con (SOME (Short «[]»)) []]])];
                         Con (SOME (Short «::»))
                           [Con (SOME (Short «Tuple»))
                              [App Opapp
                                 [App Opapp
                                    [Var (Long «List» (Short «map»));
                                     Fun «v28» (Con (SOME (Short «String_1»)) [Var (Short «v28»)])];
                                  App Opapp
                                    [App Opapp [Var (Short «num_to_varn_list»); Var (Short «v45»)]; Var (Short «v30»)]]];
                            Con (SOME (Short «::»))
                              [App Opapp
                                 [App Opapp
                                    [App Opapp [Var (Short «clos_to_display»); Var (Short «v44»)]; Var (Short «v45»)];
                                  Var (Short «v29»)]; Con (SOME (Short «[]»)) []]]]]]);
               (Pcon (SOME (Short «Letrec_1»)) [Pvar «v40»; Pvar «v39»; Pvar «v38»; Pvar «v37»; Pvar «v36»],
                Con (SOME (Short «Item»))
                  [Con (SOME (Short «Some»)) [Con (SOME (Short «None_1»)) []];
                   App Opapp
                     [App Opapp [Var (Short «add_name_hint»); Lit (StrLit «letrec»)];
                      App Opapp [Var (Short «commas»); Var (Short «v40»)]];
                   Con (SOME (Short «::»))
                     [Mat (Var (Short «v39»))
                        [(Pcon (SOME (Short «None»)) [],App Opapp [Var (Short «empty_item»); Lit (StrLit «none»)]);
                         (Pcon (SOME (Short «Some»)) [Pvar «v34»],
                          Con (SOME (Short «Item»))
                            [Con (SOME (Short «None»)) []; Lit (StrLit «some»);
                             Con (SOME (Short «::»))
                               [App Opapp [Var (Short «num_to_display»); Var (Short «v34»)]; Con (SOME (Short «[]»)) []]])];
                      Con (SOME (Short «::»))
                        [Mat (Var (Short «v38»))
                           [(Pcon (SOME (Short «None»)) [],App Opapp [Var (Short «empty_item»); Lit (StrLit «none»)]);
                            (Pcon (SOME (Short «Some»)) [Pvar «v35»],
                             Con (SOME (Short «Item»))
                               [Con (SOME (Short «None»)) []; Lit (StrLit «some»);
                                Con (SOME (Short «::»))
                                  [Con (SOME (Short «Tuple»))
                                     [App Opapp
                                        [App Opapp [Var (Long «List» (Short «map»)); Var (Short «num_to_display»)];
                                         Var (Short «v35»)]]; Con (SOME (Short «[]»)) []]])];
                         Con (SOME (Short «::»))
                           [Con (SOME (Short «Tuple»))
                              [App Opapp
                                 [App Opapp
                                    [App Opapp
                                       [App Opapp
                                          [App Opapp [Var (Short «clos_to_display_letrecs»); Var (Short «v44»)];
                                           Var (Short «v45»)];
                                        Let (SOME «k»)
                                          (App (Arith Sub IntT)
                                             [App Opapp [Var (Long «List» (Short «length»)); Var (Short «v37»)];
                                              Lit (IntLit 1)])
                                          (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                             (Lit (IntLit 0)) (Var (Short «k»)))];
                                     App Opapp [Var (Long «List» (Short «length»)); Var (Short «v37»)]];
                                  Var (Short «v37»)]];
                            Con (SOME (Short «::»))
                              [App Opapp
                                 [App Opapp
                                    [App Opapp [Var (Short «clos_to_display»); Var (Short «v44»)]; Var (Short «v45»)];
                                  Var (Short «v36»)]; Con (SOME (Short «[]»)) []]]]]]);
               (Pcon (SOME (Short «Op_2»)) [Pvar «v43»; Pvar «v42»; Pvar «v41»],
                Con (SOME (Short «Item»))
                  [Con (SOME (Short «Some»)) [Var (Short «v43»)]; Lit (StrLit «op»);
                   Con (SOME (Short «::»))
                     [App Opapp
                        [App Opapp [Var (Short «clos_op_to_display»); Con (SOME (Short «Ln»)) []]; Var (Short «v42»)];
                      App Opapp
                        [App Opapp
                           [App Opapp [Var (Short «clos_to_display_list»); Var (Short «v44»)]; Var (Short «v45»)];
                         Var (Short «v41»)]]])])));
     («clos_to_display_list»,«v3»,
      Fun «v4»
        (Fun «v5»
           (Mat (Var (Short «v5»))
              [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
               (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
                Con (SOME (Short «::»))
                  [App Opapp
                     [App Opapp [App Opapp [Var (Short «clos_to_display»); Var (Short «v3»)]; Var (Short «v4»)];
                      Var (Short «v2»)];
                   App Opapp
                     [App Opapp [App Opapp [Var (Short «clos_to_display_list»); Var (Short «v3»)]; Var (Short «v4»)];
                      Var (Short «v1»)]])])));
     («clos_to_display_lets»,«v3»,
      Fun «v4»
        (Fun «v5»
           (Fun «v6»
              (Mat (Var (Short «v6»))
                 [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
                  (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
                   Con (SOME (Short «::»))
                     [Con (SOME (Short «Tuple»))
                        [Con (SOME (Short «::»))
                           [App Opapp
                              [Var (Short «display_num_as_varn»);
                               App (Arith Add IntT) [Var (Short «v4»); Var (Short «v5»)]];
                            Con (SOME (Short «::»))
                              [Con (SOME (Short «String_1»)) [Lit (StrLit «<-»)];
                               Con (SOME (Short «::»))
                                 [App Opapp
                                    [App Opapp
                                       [App Opapp [Var (Short «clos_to_display»); Var (Short «v3»)]; Var (Short «v4»)];
                                     Var (Short «v2»)]; Con (SOME (Short «[]»)) []]]]];
                      App Opapp
                        [App Opapp
                           [App Opapp
                              [App Opapp [Var (Short «clos_to_display_lets»); Var (Short «v3»)]; Var (Short «v4»)];
                            Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v5»); Lit (IntLit 1)])
                              (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                                 (Var (Short «k»)))]; Var (Short «v1»)]])]))));
     («clos_to_display_letrecs»,«v7»,
      Fun «v8»
        (Fun «v9»
           (Fun «v10»
              (Fun «v6»
                 (Mat (Var (Short «v6»))
                    [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
                     (Pcon (SOME (Short «::»)) [Pvar «v5»; Pvar «v4»],
                      Mat (Var (Short «v5»))
                        [(Pcon NONE [Pvar «v3»; Pvar «v2»],
                          Con (SOME (Short «::»))
                            [Con (SOME (Short «Tuple»))
                               [Con (SOME (Short «::»))
                                  [App Opapp
                                     [Var (Short «display_num_as_varn»);
                                      App (Arith Add IntT) [Var (Short «v8»); Var (Short «v9»)]];
                                   Con (SOME (Short «::»))
                                     [Con (SOME (Short «Tuple»))
                                        [App Opapp
                                           [App Opapp
                                              [Var (Long «List» (Short «map»));
                                               Fun «v1» (Con (SOME (Short «String_1»)) [Var (Short «v1»)])];
                                            App Opapp
                                              [App Opapp
                                                 [Var (Short «num_to_varn_list»);
                                                  Let (SOME «k»)
                                                    (App (Arith Sub IntT)
                                                       [App (Arith Add IntT) [Var (Short «v8»); Var (Short «v10»)];
                                                        Lit (IntLit 1)])
                                                    (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                                       (Lit (IntLit 0)) (Var (Short «k»)))]; Var (Short «v3»)]]];
                                      Con (SOME (Short «::»))
                                        [App Opapp
                                           [App Opapp
                                              [App Opapp [Var (Short «clos_to_display»); Var (Short «v7»)];
                                               App (Arith Add IntT)
                                                 [App (Arith Add IntT) [Var (Short «v8»); Var (Short «v10»)];
                                                  Var (Short «v3»)]]; Var (Short «v2»)]; Con (SOME (Short «[]»)) []]]]];
                             App Opapp
                               [App Opapp
                                  [App Opapp
                                     [App Opapp
                                        [App Opapp [Var (Short «clos_to_display_letrecs»); Var (Short «v7»)];
                                         Var (Short «v8»)];
                                      Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v9»); Lit (IntLit 1)])
                                        (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                           (Lit (IntLit 0)) (Var (Short «k»)))]; Var (Short «v10»)]; Var (Short «v4»)]])])])))))]
    «clos_to_display» -/
def clos_to_display_v : v :=
  Recclosure (merge_env explorerProg_env_96 (merge_env decProg_env_4 init_env))
    [(implode (lit "clos_to_display"), implode (lit "v44"),
        ast.Fun (implode (lit "v45"))
          (ast.Fun (implode (lit "v46"))
            (ast.Mat (Ident («namespace».Short (implode (lit "v46"))))
              [(ast.Pcon (some («namespace».Short (implode (lit "Var_3"))))
                    [ast.Pvar (implode (lit "v2")), ast.Pvar (implode (lit "v1"))],
                  ast.Con (some («namespace».Short (implode (lit "Item"))))
                    [ast.Con (some («namespace».Short (implode (lit "Some"))))
                        [Ident («namespace».Short (implode (lit "v2")))],
                      ast.Lit (StrLit (implode (lit "var"))),
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.App Opapp
                            [Ident («namespace».Short (implode (lit "display_num_as_varn"))),
                              ast.Let (some (implode (lit "k")))
                                (ast.App (Arith ast.Sub IntT)
                                  [ast.Let (some (implode (lit "k")))
                                      (ast.App (Arith ast.Sub IntT)
                                        [Ident («namespace».Short (implode (lit "v45"))),
                                          Ident («namespace».Short (implode (lit "v1")))])
                                      (ast.If
                                        (ast.App (Test (Compare Lt) IntT)
                                          [Ident («namespace».Short (implode (lit "k"))),
                                            ast.Lit (IntLit (int_of_num 0))])
                                        (ast.Lit (IntLit (int_of_num 0)))
                                        (Ident («namespace».Short (implode (lit "k"))))),
                                    ast.Lit (IntLit (int_of_num 1))])
                                (ast.If
                                  (ast.App (Test (Compare Lt) IntT)
                                    [Ident («namespace».Short (implode (lit "k"))), ast.Lit (IntLit (int_of_num 0))])
                                  (ast.Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k")))))],
                          ast.Con (some («namespace».Short (implode (lit "[]")))) []]]),
                (ast.Pcon (some («namespace».Short (implode (lit "If_4"))))
                    [ast.Pvar (implode (lit "v6")), ast.Pvar (implode (lit "v5")), ast.Pvar (implode (lit "v4")),
                      ast.Pvar (implode (lit "v3"))],
                  ast.Con (some («namespace».Short (implode (lit "Item"))))
                    [ast.Con (some («namespace».Short (implode (lit "Some"))))
                        [Ident («namespace».Short (implode (lit "v6")))],
                      ast.Lit (StrLit (implode (lit "if"))),
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.App Opapp
                            [ast.App Opapp
                                [ast.App Opapp
                                    [Ident («namespace».Short (implode (lit "clos_to_display"))),
                                      Ident («namespace».Short (implode (lit "v44")))],
                                  Ident («namespace».Short (implode (lit "v45")))],
                              Ident («namespace».Short (implode (lit "v5")))],
                          ast.Con (some («namespace».Short (implode (lit "::"))))
                            [ast.App Opapp
                                [ast.App Opapp
                                    [ast.App Opapp
                                        [Ident («namespace».Short (implode (lit "clos_to_display"))),
                                          Ident («namespace».Short (implode (lit "v44")))],
                                      Ident («namespace».Short (implode (lit "v45")))],
                                  Ident («namespace».Short (implode (lit "v4")))],
                              ast.Con (some («namespace».Short (implode (lit "::"))))
                                [ast.App Opapp
                                    [ast.App Opapp
                                        [ast.App Opapp
                                            [Ident («namespace».Short (implode (lit "clos_to_display"))),
                                              Ident («namespace».Short (implode (lit "v44")))],
                                          Ident («namespace».Short (implode (lit "v45")))],
                                      Ident («namespace».Short (implode (lit "v3")))],
                                  ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
                (ast.Pcon (some («namespace».Short (implode (lit "Let_3"))))
                    [ast.Pvar (implode (lit "v9")), ast.Pvar (implode (lit "v8")), ast.Pvar (implode (lit "v7"))],
                  ast.App Opapp
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "separate_lines"))),
                          ast.Lit (StrLit (implode (lit "let")))],
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.Con (some («namespace».Short (implode (lit "Tuple"))))
                            [ast.App Opapp
                                [ast.App Opapp
                                    [ast.App Opapp
                                        [ast.App Opapp
                                            [Ident («namespace».Short (implode (lit "clos_to_display_lets"))),
                                              Ident («namespace».Short (implode (lit "v44")))],
                                          Ident («namespace».Short (implode (lit "v45")))],
                                      ast.Let (some (implode (lit "k")))
                                        (ast.App (Arith ast.Sub IntT)
                                          [ast.App Opapp
                                              [Ident
                                                  («namespace».Long (implode (lit "List"))
                                                    («namespace».Short (implode (lit "length")))),
                                                Ident («namespace».Short (implode (lit "v8")))],
                                            ast.Lit (IntLit (int_of_num 1))])
                                        (ast.If
                                          (ast.App (Test (Compare Lt) IntT)
                                            [Ident («namespace».Short (implode (lit "k"))),
                                              ast.Lit (IntLit (int_of_num 0))])
                                          (ast.Lit (IntLit (int_of_num 0)))
                                          (Ident («namespace».Short (implode (lit "k")))))],
                                  Ident («namespace».Short (implode (lit "v8")))]],
                          ast.Con (some («namespace».Short (implode (lit "::"))))
                            [ast.App Opapp
                                [ast.App Opapp
                                    [ast.App Opapp
                                        [Ident («namespace».Short (implode (lit "clos_to_display"))),
                                          Ident («namespace».Short (implode (lit "v44")))],
                                      ast.App (Arith ast.Add IntT)
                                        [Ident («namespace».Short (implode (lit "v45"))),
                                          ast.App Opapp
                                            [Ident
                                                («namespace».Long (implode (lit "List"))
                                                  («namespace».Short (implode (lit "length")))),
                                              Ident («namespace».Short (implode (lit "v8")))]]],
                                  Ident («namespace».Short (implode (lit "v7")))],
                              ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]),
                (ast.Pcon (some («namespace».Short (implode (lit "Raise_4"))))
                    [ast.Pvar (implode (lit "v11")), ast.Pvar (implode (lit "v10"))],
                  ast.Con (some («namespace».Short (implode (lit "Item"))))
                    [ast.Con (some («namespace».Short (implode (lit "Some"))))
                        [Ident («namespace».Short (implode (lit "v11")))],
                      ast.Lit (StrLit (implode (lit "raise"))),
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.App Opapp
                            [ast.App Opapp
                                [ast.App Opapp
                                    [Ident («namespace».Short (implode (lit "clos_to_display"))),
                                      Ident («namespace».Short (implode (lit "v44")))],
                                  Ident («namespace».Short (implode (lit "v45")))],
                              Ident («namespace».Short (implode (lit "v10")))],
                          ast.Con (some («namespace».Short (implode (lit "[]")))) []]]),
                (ast.Pcon (some («namespace».Short (implode (lit "Handle_2"))))
                    [ast.Pvar (implode (lit "v14")), ast.Pvar (implode (lit "v13")), ast.Pvar (implode (lit "v12"))],
                  ast.Con (some («namespace».Short (implode (lit "Item"))))
                    [ast.Con (some («namespace».Short (implode (lit "Some"))))
                        [Ident («namespace».Short (implode (lit "v14")))],
                      ast.Lit (StrLit (implode (lit "handle"))),
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.App Opapp
                            [ast.App Opapp
                                [ast.App Opapp
                                    [Ident («namespace».Short (implode (lit "clos_to_display"))),
                                      Ident («namespace».Short (implode (lit "v44")))],
                                  Ident («namespace».Short (implode (lit "v45")))],
                              Ident («namespace».Short (implode (lit "v13")))],
                          ast.Con (some («namespace».Short (implode (lit "::"))))
                            [ast.App Opapp
                                [Ident («namespace».Short (implode (lit "display_num_as_varn"))),
                                  Ident («namespace».Short (implode (lit "v45")))],
                              ast.Con (some («namespace».Short (implode (lit "::"))))
                                [ast.App Opapp
                                    [ast.App Opapp
                                        [ast.App Opapp
                                            [Ident («namespace».Short (implode (lit "clos_to_display"))),
                                              Ident («namespace».Short (implode (lit "v44")))],
                                          ast.App (Arith ast.Add IntT)
                                            [Ident («namespace».Short (implode (lit "v45"))),
                                              ast.Lit (IntLit (int_of_num 1))]],
                                      Ident («namespace».Short (implode (lit "v12")))],
                                  ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
                (ast.Pcon (some («namespace».Short (implode (lit "Tick_4"))))
                    [ast.Pvar (implode (lit "v16")), ast.Pvar (implode (lit "v15"))],
                  ast.Con (some («namespace».Short (implode (lit "Item"))))
                    [ast.Con (some («namespace».Short (implode (lit "Some"))))
                        [Ident («namespace».Short (implode (lit "v16")))],
                      ast.Lit (StrLit (implode (lit "tick"))),
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.App Opapp
                            [ast.App Opapp
                                [ast.App Opapp
                                    [Ident («namespace».Short (implode (lit "clos_to_display"))),
                                      Ident («namespace».Short (implode (lit "v44")))],
                                  Ident («namespace».Short (implode (lit "v45")))],
                              Ident («namespace».Short (implode (lit "v15")))],
                          ast.Con (some («namespace».Short (implode (lit "[]")))) []]]),
                (ast.Pcon (some («namespace».Short (implode (lit "Call_4"))))
                    [ast.Pvar (implode (lit "v20")), ast.Pvar (implode (lit "v19")), ast.Pvar (implode (lit "v18")),
                      ast.Pvar (implode (lit "v17"))],
                  ast.Con (some («namespace».Short (implode (lit "Item"))))
                    [ast.Con (some («namespace».Short (implode (lit "Some"))))
                        [Ident («namespace».Short (implode (lit "v20")))],
                      ast.Lit (StrLit (implode (lit "call"))),
                      ast.App ListAppend
                        [ast.Con (some («namespace».Short (implode (lit "::"))))
                            [ast.App Opapp
                                [Ident («namespace».Short (implode (lit "num_to_display"))),
                                  Ident («namespace».Short (implode (lit "v19")))],
                              ast.Con (some («namespace».Short (implode (lit "::"))))
                                [ast.Con (some («namespace».Short (implode (lit "String_1"))))
                                    [ast.App Opapp
                                        [ast.App Opapp
                                            [Ident («namespace».Short (implode (lit "attach_name"))),
                                              Ident («namespace».Short (implode (lit "v44")))],
                                          ast.Con (some («namespace».Short (implode (lit "Some"))))
                                            [Ident («namespace».Short (implode (lit "v18")))]]],
                                  ast.Con (some («namespace».Short (implode (lit "[]")))) []]],
                          ast.App Opapp
                            [ast.App Opapp
                                [ast.App Opapp
                                    [Ident («namespace».Short (implode (lit "clos_to_display_list"))),
                                      Ident («namespace».Short (implode (lit "v44")))],
                                  Ident («namespace».Short (implode (lit "v45")))],
                              Ident («namespace».Short (implode (lit "v17")))]]]),
                (ast.Pcon (some («namespace».Short (implode (lit "App_1"))))
                    [ast.Pvar (implode (lit "v25")), ast.Pvar (implode (lit "v24")), ast.Pvar (implode (lit "v23")),
                      ast.Pvar (implode (lit "v22"))],
                  ast.Con (some («namespace».Short (implode (lit "Item"))))
                    [ast.Con (some («namespace».Short (implode (lit "Some"))))
                        [Ident («namespace».Short (implode (lit "v25")))],
                      ast.Lit (StrLit (implode (lit "app"))),
                      ast.App ListAppend
                        [ast.Con (some («namespace».Short (implode (lit "::"))))
                            [ast.Mat (Ident («namespace».Short (implode (lit "v24"))))
                                [(ast.Pcon (some («namespace».Short (implode (lit "None")))) [],
                                    ast.App Opapp
                                      [Ident («namespace».Short (implode (lit "empty_item"))),
                                        ast.Lit (StrLit (implode (lit "none")))]),
                                  (ast.Pcon (some («namespace».Short (implode (lit "Some"))))
                                      [ast.Pvar (implode (lit "v21"))],
                                    ast.Con (some («namespace».Short (implode (lit "Item"))))
                                      [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                                        ast.Lit (StrLit (implode (lit "some"))),
                                        ast.Con (some («namespace».Short (implode (lit "::"))))
                                          [ast.App Opapp
                                              [Ident («namespace».Short (implode (lit "num_to_display"))),
                                                Ident («namespace».Short (implode (lit "v21")))],
                                            ast.Con (some («namespace».Short (implode (lit "[]")))) []]])],
                              ast.Con (some («namespace».Short (implode (lit "::"))))
                                [ast.App Opapp
                                    [ast.App Opapp
                                        [ast.App Opapp
                                            [Ident («namespace».Short (implode (lit "clos_to_display"))),
                                              Ident («namespace».Short (implode (lit "v44")))],
                                          Ident («namespace».Short (implode (lit "v45")))],
                                      Ident («namespace».Short (implode (lit "v23")))],
                                  ast.Con (some («namespace».Short (implode (lit "[]")))) []]],
                          ast.App Opapp
                            [ast.App Opapp
                                [ast.App Opapp
                                    [Ident («namespace».Short (implode (lit "clos_to_display_list"))),
                                      Ident («namespace».Short (implode (lit "v44")))],
                                  Ident («namespace».Short (implode (lit "v45")))],
                              Ident («namespace».Short (implode (lit "v22")))]]]),
                (ast.Pcon (some («namespace».Short (implode (lit "Fn"))))
                    [ast.Pvar (implode (lit "v33")), ast.Pvar (implode (lit "v32")), ast.Pvar (implode (lit "v31")),
                      ast.Pvar (implode (lit "v30")), ast.Pvar (implode (lit "v29"))],
                  ast.Con (some («namespace».Short (implode (lit "Item"))))
                    [ast.Con (some («namespace».Short (implode (lit "Some"))))
                        [ast.Con (some («namespace».Short (implode (lit "None_1")))) []],
                      ast.App Opapp
                        [ast.App Opapp
                            [Ident («namespace».Short (implode (lit "add_name_hint"))),
                              ast.Lit (StrLit (implode (lit "fn")))],
                          Ident («namespace».Short (implode (lit "v33")))],
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.Mat (Ident («namespace».Short (implode (lit "v32"))))
                            [(ast.Pcon (some («namespace».Short (implode (lit "None")))) [],
                                ast.App Opapp
                                  [Ident («namespace».Short (implode (lit "empty_item"))),
                                    ast.Lit (StrLit (implode (lit "none")))]),
                              (ast.Pcon (some («namespace».Short (implode (lit "Some"))))
                                  [ast.Pvar (implode (lit "v26"))],
                                ast.Con (some («namespace».Short (implode (lit "Item"))))
                                  [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                                    ast.Lit (StrLit (implode (lit "some"))),
                                    ast.Con (some («namespace».Short (implode (lit "::"))))
                                      [ast.App Opapp
                                          [Ident («namespace».Short (implode (lit "num_to_display"))),
                                            Ident («namespace».Short (implode (lit "v26")))],
                                        ast.Con (some («namespace».Short (implode (lit "[]")))) []]])],
                          ast.Con (some («namespace».Short (implode (lit "::"))))
                            [ast.Mat (Ident («namespace».Short (implode (lit "v31"))))
                                [(ast.Pcon (some («namespace».Short (implode (lit "None")))) [],
                                    ast.App Opapp
                                      [Ident («namespace».Short (implode (lit "empty_item"))),
                                        ast.Lit (StrLit (implode (lit "none")))]),
                                  (ast.Pcon (some («namespace».Short (implode (lit "Some"))))
                                      [ast.Pvar (implode (lit "v27"))],
                                    ast.Con (some («namespace».Short (implode (lit "Item"))))
                                      [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                                        ast.Lit (StrLit (implode (lit "some"))),
                                        ast.Con (some («namespace».Short (implode (lit "::"))))
                                          [ast.Con (some («namespace».Short (implode (lit "Tuple"))))
                                              [ast.App Opapp
                                                  [ast.App Opapp
                                                      [Ident
                                                          («namespace».Long (implode (lit "List"))
                                                            («namespace».Short (implode (lit "map")))),
                                                        Ident («namespace».Short (implode (lit "num_to_display")))],
                                                    Ident («namespace».Short (implode (lit "v27")))]],
                                            ast.Con (some («namespace».Short (implode (lit "[]")))) []]])],
                              ast.Con (some («namespace».Short (implode (lit "::"))))
                                [ast.Con (some («namespace».Short (implode (lit "Tuple"))))
                                    [ast.App Opapp
                                        [ast.App Opapp
                                            [Ident
                                                («namespace».Long (implode (lit "List"))
                                                  («namespace».Short (implode (lit "map")))),
                                              ast.Fun (implode (lit "v28"))
                                                (ast.Con (some («namespace».Short (implode (lit "String_1"))))
                                                  [Ident («namespace».Short (implode (lit "v28")))])],
                                          ast.App Opapp
                                            [ast.App Opapp
                                                [Ident («namespace».Short (implode (lit "num_to_varn_list"))),
                                                  Ident («namespace».Short (implode (lit "v45")))],
                                              Ident («namespace».Short (implode (lit "v30")))]]],
                                  ast.Con (some («namespace».Short (implode (lit "::"))))
                                    [ast.App Opapp
                                        [ast.App Opapp
                                            [ast.App Opapp
                                                [Ident («namespace».Short (implode (lit "clos_to_display"))),
                                                  Ident («namespace».Short (implode (lit "v44")))],
                                              Ident («namespace».Short (implode (lit "v45")))],
                                          Ident («namespace».Short (implode (lit "v29")))],
                                      ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]]]),
                (ast.Pcon (some («namespace».Short (implode (lit "Letrec_1"))))
                    [ast.Pvar (implode (lit "v40")), ast.Pvar (implode (lit "v39")), ast.Pvar (implode (lit "v38")),
                      ast.Pvar (implode (lit "v37")), ast.Pvar (implode (lit "v36"))],
                  ast.Con (some («namespace».Short (implode (lit "Item"))))
                    [ast.Con (some («namespace».Short (implode (lit "Some"))))
                        [ast.Con (some («namespace».Short (implode (lit "None_1")))) []],
                      ast.App Opapp
                        [ast.App Opapp
                            [Ident («namespace».Short (implode (lit "add_name_hint"))),
                              ast.Lit (StrLit (implode (lit "letrec")))],
                          ast.App Opapp
                            [Ident («namespace».Short (implode (lit "commas"))),
                              Ident («namespace».Short (implode (lit "v40")))]],
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.Mat (Ident («namespace».Short (implode (lit "v39"))))
                            [(ast.Pcon (some («namespace».Short (implode (lit "None")))) [],
                                ast.App Opapp
                                  [Ident («namespace».Short (implode (lit "empty_item"))),
                                    ast.Lit (StrLit (implode (lit "none")))]),
                              (ast.Pcon (some («namespace».Short (implode (lit "Some"))))
                                  [ast.Pvar (implode (lit "v34"))],
                                ast.Con (some («namespace».Short (implode (lit "Item"))))
                                  [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                                    ast.Lit (StrLit (implode (lit "some"))),
                                    ast.Con (some («namespace».Short (implode (lit "::"))))
                                      [ast.App Opapp
                                          [Ident («namespace».Short (implode (lit "num_to_display"))),
                                            Ident («namespace».Short (implode (lit "v34")))],
                                        ast.Con (some («namespace».Short (implode (lit "[]")))) []]])],
                          ast.Con (some («namespace».Short (implode (lit "::"))))
                            [ast.Mat (Ident («namespace».Short (implode (lit "v38"))))
                                [(ast.Pcon (some («namespace».Short (implode (lit "None")))) [],
                                    ast.App Opapp
                                      [Ident («namespace».Short (implode (lit "empty_item"))),
                                        ast.Lit (StrLit (implode (lit "none")))]),
                                  (ast.Pcon (some («namespace».Short (implode (lit "Some"))))
                                      [ast.Pvar (implode (lit "v35"))],
                                    ast.Con (some («namespace».Short (implode (lit "Item"))))
                                      [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                                        ast.Lit (StrLit (implode (lit "some"))),
                                        ast.Con (some («namespace».Short (implode (lit "::"))))
                                          [ast.Con (some («namespace».Short (implode (lit "Tuple"))))
                                              [ast.App Opapp
                                                  [ast.App Opapp
                                                      [Ident
                                                          («namespace».Long (implode (lit "List"))
                                                            («namespace».Short (implode (lit "map")))),
                                                        Ident («namespace».Short (implode (lit "num_to_display")))],
                                                    Ident («namespace».Short (implode (lit "v35")))]],
                                            ast.Con (some («namespace».Short (implode (lit "[]")))) []]])],
                              ast.Con (some («namespace».Short (implode (lit "::"))))
                                [ast.Con (some («namespace».Short (implode (lit "Tuple"))))
                                    [ast.App Opapp
                                        [ast.App Opapp
                                            [ast.App Opapp
                                                [ast.App Opapp
                                                    [ast.App Opapp
                                                        [Ident
                                                            («namespace».Short
                                                              (implode (lit "clos_to_display_letrecs"))),
                                                          Ident («namespace».Short (implode (lit "v44")))],
                                                      Ident («namespace».Short (implode (lit "v45")))],
                                                  ast.Let (some (implode (lit "k")))
                                                    (ast.App (Arith ast.Sub IntT)
                                                      [ast.App Opapp
                                                          [Ident
                                                              («namespace».Long (implode (lit "List"))
                                                                («namespace».Short (implode (lit "length")))),
                                                            Ident («namespace».Short (implode (lit "v37")))],
                                                        ast.Lit (IntLit (int_of_num 1))])
                                                    (ast.If
                                                      (ast.App (Test (Compare Lt) IntT)
                                                        [Ident («namespace».Short (implode (lit "k"))),
                                                          ast.Lit (IntLit (int_of_num 0))])
                                                      (ast.Lit (IntLit (int_of_num 0)))
                                                      (Ident («namespace».Short (implode (lit "k")))))],
                                              ast.App Opapp
                                                [Ident
                                                    («namespace».Long (implode (lit "List"))
                                                      («namespace».Short (implode (lit "length")))),
                                                  Ident («namespace».Short (implode (lit "v37")))]],
                                          Ident («namespace».Short (implode (lit "v37")))]],
                                  ast.Con (some («namespace».Short (implode (lit "::"))))
                                    [ast.App Opapp
                                        [ast.App Opapp
                                            [ast.App Opapp
                                                [Ident («namespace».Short (implode (lit "clos_to_display"))),
                                                  Ident («namespace».Short (implode (lit "v44")))],
                                              Ident («namespace».Short (implode (lit "v45")))],
                                          Ident («namespace».Short (implode (lit "v36")))],
                                      ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]]]),
                (ast.Pcon (some («namespace».Short (implode (lit "Op_2"))))
                    [ast.Pvar (implode (lit "v43")), ast.Pvar (implode (lit "v42")), ast.Pvar (implode (lit "v41"))],
                  ast.Con (some («namespace».Short (implode (lit "Item"))))
                    [ast.Con (some («namespace».Short (implode (lit "Some"))))
                        [Ident («namespace».Short (implode (lit "v43")))],
                      ast.Lit (StrLit (implode (lit "op"))),
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.App Opapp
                            [ast.App Opapp
                                [Ident («namespace».Short (implode (lit "clos_op_to_display"))),
                                  ast.Con (some («namespace».Short (implode (lit "Ln")))) []],
                              Ident («namespace».Short (implode (lit "v42")))],
                          ast.App Opapp
                            [ast.App Opapp
                                [ast.App Opapp
                                    [Ident («namespace».Short (implode (lit "clos_to_display_list"))),
                                      Ident («namespace».Short (implode (lit "v44")))],
                                  Ident («namespace».Short (implode (lit "v45")))],
                              Ident («namespace».Short (implode (lit "v41")))]]])]))),
      (implode (lit "clos_to_display_list"), implode (lit "v3"),
        ast.Fun (implode (lit "v4"))
          (ast.Fun (implode (lit "v5"))
            (ast.Mat (Ident («namespace».Short (implode (lit "v5"))))
              [(ast.Pcon (some («namespace».Short (implode (lit "[]")))) [],
                  ast.Con (some («namespace».Short (implode (lit "[]")))) []),
                (ast.Pcon (some («namespace».Short (implode (lit "::"))))
                    [ast.Pvar (implode (lit "v2")), ast.Pvar (implode (lit "v1"))],
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.App Opapp
                        [ast.App Opapp
                            [ast.App Opapp
                                [Ident («namespace».Short (implode (lit "clos_to_display"))),
                                  Ident («namespace».Short (implode (lit "v3")))],
                              Ident («namespace».Short (implode (lit "v4")))],
                          Ident («namespace».Short (implode (lit "v2")))],
                      ast.App Opapp
                        [ast.App Opapp
                            [ast.App Opapp
                                [Ident («namespace».Short (implode (lit "clos_to_display_list"))),
                                  Ident («namespace».Short (implode (lit "v3")))],
                              Ident («namespace».Short (implode (lit "v4")))],
                          Ident («namespace».Short (implode (lit "v1")))]])]))),
      (implode (lit "clos_to_display_lets"), implode (lit "v3"),
        ast.Fun (implode (lit "v4"))
          (ast.Fun (implode (lit "v5"))
            (ast.Fun (implode (lit "v6"))
              (ast.Mat (Ident («namespace».Short (implode (lit "v6"))))
                [(ast.Pcon (some («namespace».Short (implode (lit "[]")))) [],
                    ast.Con (some («namespace».Short (implode (lit "[]")))) []),
                  (ast.Pcon (some («namespace».Short (implode (lit "::"))))
                      [ast.Pvar (implode (lit "v2")), ast.Pvar (implode (lit "v1"))],
                    ast.Con (some («namespace».Short (implode (lit "::"))))
                      [ast.Con (some («namespace».Short (implode (lit "Tuple"))))
                          [ast.Con (some («namespace».Short (implode (lit "::"))))
                              [ast.App Opapp
                                  [Ident («namespace».Short (implode (lit "display_num_as_varn"))),
                                    ast.App (Arith ast.Add IntT)
                                      [Ident («namespace».Short (implode (lit "v4"))),
                                        Ident («namespace».Short (implode (lit "v5")))]],
                                ast.Con (some («namespace».Short (implode (lit "::"))))
                                  [ast.Con (some («namespace».Short (implode (lit "String_1"))))
                                      [ast.Lit (StrLit (implode (lit "<-")))],
                                    ast.Con (some («namespace».Short (implode (lit "::"))))
                                      [ast.App Opapp
                                          [ast.App Opapp
                                              [ast.App Opapp
                                                  [Ident («namespace».Short (implode (lit "clos_to_display"))),
                                                    Ident («namespace».Short (implode (lit "v3")))],
                                                Ident («namespace».Short (implode (lit "v4")))],
                                            Ident («namespace».Short (implode (lit "v2")))],
                                        ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                        ast.App Opapp
                          [ast.App Opapp
                              [ast.App Opapp
                                  [ast.App Opapp
                                      [Ident («namespace».Short (implode (lit "clos_to_display_lets"))),
                                        Ident («namespace».Short (implode (lit "v3")))],
                                    Ident («namespace».Short (implode (lit "v4")))],
                                ast.Let (some (implode (lit "k")))
                                  (ast.App (Arith ast.Sub IntT)
                                    [Ident («namespace».Short (implode (lit "v5"))), ast.Lit (IntLit (int_of_num 1))])
                                  (ast.If
                                    (ast.App (Test (Compare Lt) IntT)
                                      [Ident («namespace».Short (implode (lit "k"))), ast.Lit (IntLit (int_of_num 0))])
                                    (ast.Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k")))))],
                            Ident («namespace».Short (implode (lit "v1")))]])])))),
      (implode (lit "clos_to_display_letrecs"), implode (lit "v7"),
        ast.Fun (implode (lit "v8"))
          (ast.Fun (implode (lit "v9"))
            (ast.Fun (implode (lit "v10"))
              (ast.Fun (implode (lit "v6"))
                (ast.Mat (Ident («namespace».Short (implode (lit "v6"))))
                  [(ast.Pcon (some («namespace».Short (implode (lit "[]")))) [],
                      ast.Con (some («namespace».Short (implode (lit "[]")))) []),
                    (ast.Pcon (some («namespace».Short (implode (lit "::"))))
                        [ast.Pvar (implode (lit "v5")), ast.Pvar (implode (lit "v4"))],
                      ast.Mat (Ident («namespace».Short (implode (lit "v5"))))
                        [(ast.Pcon none [ast.Pvar (implode (lit "v3")), ast.Pvar (implode (lit "v2"))],
                            ast.Con (some («namespace».Short (implode (lit "::"))))
                              [ast.Con (some («namespace».Short (implode (lit "Tuple"))))
                                  [ast.Con (some («namespace».Short (implode (lit "::"))))
                                      [ast.App Opapp
                                          [Ident («namespace».Short (implode (lit "display_num_as_varn"))),
                                            ast.App (Arith ast.Add IntT)
                                              [Ident («namespace».Short (implode (lit "v8"))),
                                                Ident («namespace».Short (implode (lit "v9")))]],
                                        ast.Con (some («namespace».Short (implode (lit "::"))))
                                          [ast.Con (some («namespace».Short (implode (lit "Tuple"))))
                                              [ast.App Opapp
                                                  [ast.App Opapp
                                                      [Ident
                                                          («namespace».Long (implode (lit "List"))
                                                            («namespace».Short (implode (lit "map")))),
                                                        ast.Fun (implode (lit "v1"))
                                                          (ast.Con (some («namespace».Short (implode (lit "String_1"))))
                                                            [Ident («namespace».Short (implode (lit "v1")))])],
                                                    ast.App Opapp
                                                      [ast.App Opapp
                                                          [Ident («namespace».Short (implode (lit "num_to_varn_list"))),
                                                            ast.Let (some (implode (lit "k")))
                                                              (ast.App (Arith ast.Sub IntT)
                                                                [ast.App (Arith ast.Add IntT)
                                                                    [Ident («namespace».Short (implode (lit "v8"))),
                                                                      Ident («namespace».Short (implode (lit "v10")))],
                                                                  ast.Lit (IntLit (int_of_num 1))])
                                                              (ast.If
                                                                (ast.App (Test (Compare Lt) IntT)
                                                                  [Ident («namespace».Short (implode (lit "k"))),
                                                                    ast.Lit (IntLit (int_of_num 0))])
                                                                (ast.Lit (IntLit (int_of_num 0)))
                                                                (Ident («namespace».Short (implode (lit "k")))))],
                                                        Ident («namespace».Short (implode (lit "v3")))]]],
                                            ast.Con (some («namespace».Short (implode (lit "::"))))
                                              [ast.App Opapp
                                                  [ast.App Opapp
                                                      [ast.App Opapp
                                                          [Ident («namespace».Short (implode (lit "clos_to_display"))),
                                                            Ident («namespace».Short (implode (lit "v7")))],
                                                        ast.App (Arith ast.Add IntT)
                                                          [ast.App (Arith ast.Add IntT)
                                                              [Ident («namespace».Short (implode (lit "v8"))),
                                                                Ident («namespace».Short (implode (lit "v10")))],
                                                            Ident («namespace».Short (implode (lit "v3")))]],
                                                    Ident («namespace».Short (implode (lit "v2")))],
                                                ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                                ast.App Opapp
                                  [ast.App Opapp
                                      [ast.App Opapp
                                          [ast.App Opapp
                                              [ast.App Opapp
                                                  [Ident («namespace».Short (implode (lit "clos_to_display_letrecs"))),
                                                    Ident («namespace».Short (implode (lit "v7")))],
                                                Ident («namespace».Short (implode (lit "v8")))],
                                            ast.Let (some (implode (lit "k")))
                                              (ast.App (Arith ast.Sub IntT)
                                                [Ident («namespace».Short (implode (lit "v9"))),
                                                  ast.Lit (IntLit (int_of_num 1))])
                                              (ast.If
                                                (ast.App (Test (Compare Lt) IntT)
                                                  [Ident («namespace».Short (implode (lit "k"))),
                                                    ast.Lit (IntLit (int_of_num 0))])
                                                (ast.Lit (IntLit (int_of_num 0)))
                                                (Ident («namespace».Short (implode (lit "k")))))],
                                        Ident («namespace».Short (implode (lit "v10")))],
                                    Ident («namespace».Short (implode (lit "v4")))]])])])))))]
    (implode (lit "clos_to_display"))

/- HOL4: explorerProg_env_97 =
  write «clos_to_display» clos_to_display_v
    (write «clos_to_display_list» clos_to_display_list_v
       (write «clos_to_display_lets» clos_to_display_lets_v
          (write «clos_to_display_letrecs» clos_to_display_letrecs_v explorerProg_env_96))) -/
def explorerProg_env_97 : sem_env v :=
  write (implode (lit "clos_to_display")) clos_to_display_v
    (write (implode (lit "clos_to_display_list")) clos_to_display_list_v
      (write (implode (lit "clos_to_display_lets")) clos_to_display_lets_v
        (write (implode (lit "clos_to_display_letrecs")) clos_to_display_letrecs_v explorerProg_env_96)))

/- HOL4: clos_dec_to_display_v =
  Closure (merge_env explorerProg_env_97 (merge_env decProg_env_4 init_env)) «v2»
    (Fun «v1»
       (Con (SOME (Short «Tuple»))
          [Con (SOME (Short «::»))
             [Con (SOME (Short «String_1»)) [Lit (StrLit «dec»)];
              Con (SOME (Short «::»))
                [App Opapp
                   [App Opapp [App Opapp [Var (Short «clos_to_display»); Var (Short «v2»)]; Lit (IntLit 0)];
                    Var (Short «v1»)]; Con (SOME (Short «[]»)) []]]])) -/
def clos_dec_to_display_v : v :=
  Closure (merge_env explorerProg_env_97 (merge_env decProg_env_4 init_env)) (implode (lit "v2"))
    (ast.Fun (implode (lit "v1"))
      (ast.Con (some («namespace».Short (implode (lit "Tuple"))))
        [ast.Con (some («namespace».Short (implode (lit "::"))))
            [ast.Con (some («namespace».Short (implode (lit "String_1")))) [ast.Lit (StrLit (implode (lit "dec")))],
              ast.Con (some («namespace».Short (implode (lit "::"))))
                [ast.App Opapp
                    [ast.App Opapp
                        [ast.App Opapp
                            [Ident («namespace».Short (implode (lit "clos_to_display"))),
                              Ident («namespace».Short (implode (lit "v2")))],
                          ast.Lit (IntLit (int_of_num 0))],
                      Ident («namespace».Short (implode (lit "v1")))],
                  ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]))

/- HOL4: explorerProg_env_98 = write «clos_dec_to_display» clos_dec_to_display_v explorerProg_env_97 -/
def explorerProg_env_98 : sem_env v :=
  write (implode (lit "clos_dec_to_display")) clos_dec_to_display_v explorerProg_env_97

/- HOL4: add_src_names_v =
  Recclosure (merge_env explorerProg_env_98 (merge_env decProg_env_4 init_env))
    [(«add_src_names»,«v4»,
      Fun «v5»
        (Fun «v3»
           (Mat (Var (Short «v5»))
              [(Pcon (SOME (Short «[]»)) [],Var (Short «v3»));
               (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
                App Opapp
                  [App Opapp
                     [App Opapp [Var (Short «add_src_names»); App (Arith Add IntT) [Var (Short «v4»); Lit (IntLit 2)]];
                      Var (Short «v1»)];
                   App Opapp
                     [App Opapp
                        [App Opapp [Var (Short «sptree_insert_1»); Var (Short «v4»)];
                         App Strcat
                           [Con (SOME (Short «::»))
                              [Var (Short «v2»);
                               Con (SOME (Short «::»)) [Lit (StrLit «_clos»); Con (SOME (Short «[]»)) []]]]];
                      App Opapp
                        [App Opapp
                           [App Opapp
                              [Var (Short «sptree_insert_1»); App (Arith Add IntT) [Var (Short «v4»); Lit (IntLit 1)]];
                            Var (Short «v2»)]; Var (Short «v3»)]]])])))] «add_src_names» -/
def add_src_names_v : v :=
  Recclosure (merge_env explorerProg_env_98 (merge_env decProg_env_4 init_env))
    [(implode (lit "add_src_names"), implode (lit "v4"),
        ast.Fun (implode (lit "v5"))
          (ast.Fun (implode (lit "v3"))
            (ast.Mat (Ident («namespace».Short (implode (lit "v5"))))
              [(ast.Pcon (some («namespace».Short (implode (lit "[]")))) [],
                  Ident («namespace».Short (implode (lit "v3")))),
                (ast.Pcon (some («namespace».Short (implode (lit "::"))))
                    [ast.Pvar (implode (lit "v2")), ast.Pvar (implode (lit "v1"))],
                  ast.App Opapp
                    [ast.App Opapp
                        [ast.App Opapp
                            [Ident («namespace».Short (implode (lit "add_src_names"))),
                              ast.App (Arith ast.Add IntT)
                                [Ident («namespace».Short (implode (lit "v4"))), ast.Lit (IntLit (int_of_num 2))]],
                          Ident («namespace».Short (implode (lit "v1")))],
                      ast.App Opapp
                        [ast.App Opapp
                            [ast.App Opapp
                                [Ident («namespace».Short (implode (lit "sptree_insert_1"))),
                                  Ident («namespace».Short (implode (lit "v4")))],
                              ast.App Strcat
                                [ast.Con (some («namespace».Short (implode (lit "::"))))
                                    [Ident («namespace».Short (implode (lit "v2"))),
                                      ast.Con (some («namespace».Short (implode (lit "::"))))
                                        [ast.Lit (StrLit (implode (lit "_clos"))),
                                          ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                          ast.App Opapp
                            [ast.App Opapp
                                [ast.App Opapp
                                    [Ident («namespace».Short (implode (lit "sptree_insert_1"))),
                                      ast.App (Arith ast.Add IntT)
                                        [Ident («namespace».Short (implode (lit "v4"))),
                                          ast.Lit (IntLit (int_of_num 1))]],
                                  Ident («namespace».Short (implode (lit "v2")))],
                              Ident («namespace».Short (implode (lit "v3")))]]])])))]
    (implode (lit "add_src_names"))

/- HOL4: explorerProg_env_99 = write «add_src_names» add_src_names_v explorerProg_env_98 -/
def explorerProg_env_99 : sem_env v :=
  write (implode (lit "add_src_names")) add_src_names_v explorerProg_env_98

/- HOL4: get_src_names_v =
  Recclosure (merge_env explorerProg_env_99 (merge_env decProg_env_4 init_env))
    [(«get_src_names»,«v47»,
      Fun «v48»
        (Mat (Var (Short «v47»))
           [(Pcon (SOME (Short «[]»)) [],Var (Short «v48»));
            (Pcon (SOME (Short «::»)) [Pvar «v46»; Pvar «v45»],
             Mat (Var (Short «v45»))
               [(Pcon (SOME (Short «[]»)) [],
                 Mat (Var (Short «v46»))
                   [(Pcon (SOME (Short «Var_3»)) [Pvar «v2»; Pvar «v1»],Var (Short «v48»));
                    (Pcon (SOME (Short «If_4»)) [Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»],
                     App Opapp
                       [App Opapp
                          [Var (Short «get_src_names»);
                           Con (SOME (Short «::»)) [Var (Short «v5»); Con (SOME (Short «[]»)) []]];
                        App Opapp
                          [App Opapp
                             [Var (Short «get_src_names»);
                              Con (SOME (Short «::»)) [Var (Short «v4»); Con (SOME (Short «[]»)) []]];
                           App Opapp
                             [App Opapp
                                [Var (Short «get_src_names»);
                                 Con (SOME (Short «::»)) [Var (Short «v3»); Con (SOME (Short «[]»)) []]];
                              Var (Short «v48»)]]]);
                    (Pcon (SOME (Short «Let_3»)) [Pvar «v9»; Pvar «v8»; Pvar «v7»],
                     App Opapp
                       [App Opapp
                          [Var (Short «get_src_names»); Con (SOME (Short «::»)) [Var (Short «v7»); Var (Short «v8»)]];
                        Var (Short «v48»)]);
                    (Pcon (SOME (Short «Raise_4»)) [Pvar «v11»; Pvar «v10»],
                     App Opapp
                       [App Opapp
                          [Var (Short «get_src_names»);
                           Con (SOME (Short «::»)) [Var (Short «v10»); Con (SOME (Short «[]»)) []]]; Var (Short «v48»)]);
                    (Pcon (SOME (Short «Handle_2»)) [Pvar «v14»; Pvar «v13»; Pvar «v12»],
                     App Opapp
                       [App Opapp
                          [Var (Short «get_src_names»);
                           Con (SOME (Short «::»)) [Var (Short «v13»); Con (SOME (Short «[]»)) []]];
                        App Opapp
                          [App Opapp
                             [Var (Short «get_src_names»);
                              Con (SOME (Short «::»)) [Var (Short «v12»); Con (SOME (Short «[]»)) []]];
                           Var (Short «v48»)]]);
                    (Pcon (SOME (Short «Tick_4»)) [Pvar «v16»; Pvar «v15»],
                     App Opapp
                       [App Opapp
                          [Var (Short «get_src_names»);
                           Con (SOME (Short «::»)) [Var (Short «v15»); Con (SOME (Short «[]»)) []]]; Var (Short «v48»)]);
                    (Pcon (SOME (Short «Call_4»)) [Pvar «v20»; Pvar «v19»; Pvar «v18»; Pvar «v17»],
                     App Opapp [App Opapp [Var (Short «get_src_names»); Var (Short «v17»)]; Var (Short «v48»)]);
                    (Pcon (SOME (Short «App_1»)) [Pvar «v24»; Pvar «v23»; Pvar «v22»; Pvar «v21»],
                     App Opapp
                       [App Opapp
                          [Var (Short «get_src_names»); Con (SOME (Short «::»)) [Var (Short «v22»); Var (Short «v21»)]];
                        Var (Short «v48»)]);
                    (Pcon (SOME (Short «Fn»)) [Pvar «v31»; Pvar «v30»; Pvar «v29»; Pvar «v28»; Pvar «v27»],
                     Let (SOME «v26»)
                       (App Opapp
                          [App Opapp
                             [Var (Short «get_src_names»);
                              Con (SOME (Short «::»)) [Var (Short «v27»); Con (SOME (Short «[]»)) []]];
                           Var (Short «v48»)])
                       (Mat (Var (Short «v30»))
                          [(Pcon (SOME (Short «None»)) [],Var (Short «v26»));
                           (Pcon (SOME (Short «Some»)) [Pvar «v25»],
                            App Opapp
                              [App Opapp
                                 [App Opapp [Var (Short «add_src_names»); Var (Short «v25»)];
                                  Con (SOME (Short «::»)) [Var (Short «v31»); Con (SOME (Short «[]»)) []]];
                               Var (Short «v26»)])]));
                    (Pcon (SOME (Short «Letrec_1»)) [Pvar «v39»; Pvar «v38»; Pvar «v37»; Pvar «v36»; Pvar «v35»],
                     Let (SOME «v34»)
                       (App Opapp
                          [App Opapp
                             [Var (Short «get_src_names»);
                              App Opapp
                                [App Opapp [Var (Long «List» (Short «map»)); Var (Short «snd»)]; Var (Short «v36»)]];
                           Var (Short «v48»)])
                       (Let (SOME «v33»)
                          (App Opapp
                             [App Opapp
                                [Var (Short «get_src_names»);
                                 Con (SOME (Short «::»)) [Var (Short «v35»); Con (SOME (Short «[]»)) []]];
                              Var (Short «v34»)])
                          (Mat (Var (Short «v38»))
                             [(Pcon (SOME (Short «None»)) [],Var (Short «v33»));
                              (Pcon (SOME (Short «Some»)) [Pvar «v32»],
                               App Opapp
                                 [App Opapp
                                    [App Opapp [Var (Short «add_src_names»); Var (Short «v32»)]; Var (Short «v39»)];
                                  Var (Short «v33»)])])));
                    (Pcon (SOME (Short «Op_2»)) [Pvar «v42»; Pvar «v41»; Pvar «v40»],
                     App Opapp [App Opapp [Var (Short «get_src_names»); Var (Short «v40»)]; Var (Short «v48»)])]);
                (Pcon (SOME (Short «::»)) [Pvar «v44»; Pvar «v43»],
                 App Opapp
                   [App Opapp
                      [Var (Short «get_src_names»); Con (SOME (Short «::»)) [Var (Short «v44»); Var (Short «v43»)]];
                    App Opapp
                      [App Opapp
                         [Var (Short «get_src_names»);
                          Con (SOME (Short «::»)) [Var (Short «v46»); Con (SOME (Short «[]»)) []]]; Var (Short «v48»)]])])]))]
    «get_src_names» -/
def get_src_names_v : v :=
  Recclosure (merge_env explorerProg_env_99 (merge_env decProg_env_4 init_env))
    [(implode (lit "get_src_names"), implode (lit "v47"),
        ast.Fun (implode (lit "v48"))
          (ast.Mat (Ident («namespace».Short (implode (lit "v47"))))
            [(ast.Pcon (some («namespace».Short (implode (lit "[]")))) [],
                Ident («namespace».Short (implode (lit "v48")))),
              (ast.Pcon (some («namespace».Short (implode (lit "::"))))
                  [ast.Pvar (implode (lit "v46")), ast.Pvar (implode (lit "v45"))],
                ast.Mat (Ident («namespace».Short (implode (lit "v45"))))
                  [(ast.Pcon (some («namespace».Short (implode (lit "[]")))) [],
                      ast.Mat (Ident («namespace».Short (implode (lit "v46"))))
                        [(ast.Pcon (some («namespace».Short (implode (lit "Var_3"))))
                              [ast.Pvar (implode (lit "v2")), ast.Pvar (implode (lit "v1"))],
                            Ident («namespace».Short (implode (lit "v48")))),
                          (ast.Pcon (some («namespace».Short (implode (lit "If_4"))))
                              [ast.Pvar (implode (lit "v6")), ast.Pvar (implode (lit "v5")),
                                ast.Pvar (implode (lit "v4")), ast.Pvar (implode (lit "v3"))],
                            ast.App Opapp
                              [ast.App Opapp
                                  [Ident («namespace».Short (implode (lit "get_src_names"))),
                                    ast.Con (some («namespace».Short (implode (lit "::"))))
                                      [Ident («namespace».Short (implode (lit "v5"))),
                                        ast.Con (some («namespace».Short (implode (lit "[]")))) []]],
                                ast.App Opapp
                                  [ast.App Opapp
                                      [Ident («namespace».Short (implode (lit "get_src_names"))),
                                        ast.Con (some («namespace».Short (implode (lit "::"))))
                                          [Ident («namespace».Short (implode (lit "v4"))),
                                            ast.Con (some («namespace».Short (implode (lit "[]")))) []]],
                                    ast.App Opapp
                                      [ast.App Opapp
                                          [Ident («namespace».Short (implode (lit "get_src_names"))),
                                            ast.Con (some («namespace».Short (implode (lit "::"))))
                                              [Ident («namespace».Short (implode (lit "v3"))),
                                                ast.Con (some («namespace».Short (implode (lit "[]")))) []]],
                                        Ident («namespace».Short (implode (lit "v48")))]]]),
                          (ast.Pcon (some («namespace».Short (implode (lit "Let_3"))))
                              [ast.Pvar (implode (lit "v9")), ast.Pvar (implode (lit "v8")),
                                ast.Pvar (implode (lit "v7"))],
                            ast.App Opapp
                              [ast.App Opapp
                                  [Ident («namespace».Short (implode (lit "get_src_names"))),
                                    ast.Con (some («namespace».Short (implode (lit "::"))))
                                      [Ident («namespace».Short (implode (lit "v7"))),
                                        Ident («namespace».Short (implode (lit "v8")))]],
                                Ident («namespace».Short (implode (lit "v48")))]),
                          (ast.Pcon (some («namespace».Short (implode (lit "Raise_4"))))
                              [ast.Pvar (implode (lit "v11")), ast.Pvar (implode (lit "v10"))],
                            ast.App Opapp
                              [ast.App Opapp
                                  [Ident («namespace».Short (implode (lit "get_src_names"))),
                                    ast.Con (some («namespace».Short (implode (lit "::"))))
                                      [Ident («namespace».Short (implode (lit "v10"))),
                                        ast.Con (some («namespace».Short (implode (lit "[]")))) []]],
                                Ident («namespace».Short (implode (lit "v48")))]),
                          (ast.Pcon (some («namespace».Short (implode (lit "Handle_2"))))
                              [ast.Pvar (implode (lit "v14")), ast.Pvar (implode (lit "v13")),
                                ast.Pvar (implode (lit "v12"))],
                            ast.App Opapp
                              [ast.App Opapp
                                  [Ident («namespace».Short (implode (lit "get_src_names"))),
                                    ast.Con (some («namespace».Short (implode (lit "::"))))
                                      [Ident («namespace».Short (implode (lit "v13"))),
                                        ast.Con (some («namespace».Short (implode (lit "[]")))) []]],
                                ast.App Opapp
                                  [ast.App Opapp
                                      [Ident («namespace».Short (implode (lit "get_src_names"))),
                                        ast.Con (some («namespace».Short (implode (lit "::"))))
                                          [Ident («namespace».Short (implode (lit "v12"))),
                                            ast.Con (some («namespace».Short (implode (lit "[]")))) []]],
                                    Ident («namespace».Short (implode (lit "v48")))]]),
                          (ast.Pcon (some («namespace».Short (implode (lit "Tick_4"))))
                              [ast.Pvar (implode (lit "v16")), ast.Pvar (implode (lit "v15"))],
                            ast.App Opapp
                              [ast.App Opapp
                                  [Ident («namespace».Short (implode (lit "get_src_names"))),
                                    ast.Con (some («namespace».Short (implode (lit "::"))))
                                      [Ident («namespace».Short (implode (lit "v15"))),
                                        ast.Con (some («namespace».Short (implode (lit "[]")))) []]],
                                Ident («namespace».Short (implode (lit "v48")))]),
                          (ast.Pcon (some («namespace».Short (implode (lit "Call_4"))))
                              [ast.Pvar (implode (lit "v20")), ast.Pvar (implode (lit "v19")),
                                ast.Pvar (implode (lit "v18")), ast.Pvar (implode (lit "v17"))],
                            ast.App Opapp
                              [ast.App Opapp
                                  [Ident («namespace».Short (implode (lit "get_src_names"))),
                                    Ident («namespace».Short (implode (lit "v17")))],
                                Ident («namespace».Short (implode (lit "v48")))]),
                          (ast.Pcon (some («namespace».Short (implode (lit "App_1"))))
                              [ast.Pvar (implode (lit "v24")), ast.Pvar (implode (lit "v23")),
                                ast.Pvar (implode (lit "v22")), ast.Pvar (implode (lit "v21"))],
                            ast.App Opapp
                              [ast.App Opapp
                                  [Ident («namespace».Short (implode (lit "get_src_names"))),
                                    ast.Con (some («namespace».Short (implode (lit "::"))))
                                      [Ident («namespace».Short (implode (lit "v22"))),
                                        Ident («namespace».Short (implode (lit "v21")))]],
                                Ident («namespace».Short (implode (lit "v48")))]),
                          (ast.Pcon (some («namespace».Short (implode (lit "Fn"))))
                              [ast.Pvar (implode (lit "v31")), ast.Pvar (implode (lit "v30")),
                                ast.Pvar (implode (lit "v29")), ast.Pvar (implode (lit "v28")),
                                ast.Pvar (implode (lit "v27"))],
                            ast.Let (some (implode (lit "v26")))
                              (ast.App Opapp
                                [ast.App Opapp
                                    [Ident («namespace».Short (implode (lit "get_src_names"))),
                                      ast.Con (some («namespace».Short (implode (lit "::"))))
                                        [Ident («namespace».Short (implode (lit "v27"))),
                                          ast.Con (some («namespace».Short (implode (lit "[]")))) []]],
                                  Ident («namespace».Short (implode (lit "v48")))])
                              (ast.Mat (Ident («namespace».Short (implode (lit "v30"))))
                                [(ast.Pcon (some («namespace».Short (implode (lit "None")))) [],
                                    Ident («namespace».Short (implode (lit "v26")))),
                                  (ast.Pcon (some («namespace».Short (implode (lit "Some"))))
                                      [ast.Pvar (implode (lit "v25"))],
                                    ast.App Opapp
                                      [ast.App Opapp
                                          [ast.App Opapp
                                              [Ident («namespace».Short (implode (lit "add_src_names"))),
                                                Ident («namespace».Short (implode (lit "v25")))],
                                            ast.Con (some («namespace».Short (implode (lit "::"))))
                                              [Ident («namespace».Short (implode (lit "v31"))),
                                                ast.Con (some («namespace».Short (implode (lit "[]")))) []]],
                                        Ident («namespace».Short (implode (lit "v26")))])])),
                          (ast.Pcon (some («namespace».Short (implode (lit "Letrec_1"))))
                              [ast.Pvar (implode (lit "v39")), ast.Pvar (implode (lit "v38")),
                                ast.Pvar (implode (lit "v37")), ast.Pvar (implode (lit "v36")),
                                ast.Pvar (implode (lit "v35"))],
                            ast.Let (some (implode (lit "v34")))
                              (ast.App Opapp
                                [ast.App Opapp
                                    [Ident («namespace».Short (implode (lit "get_src_names"))),
                                      ast.App Opapp
                                        [ast.App Opapp
                                            [Ident
                                                («namespace».Long (implode (lit "List"))
                                                  («namespace».Short (implode (lit "map")))),
                                              Ident («namespace».Short (implode (lit "snd")))],
                                          Ident («namespace».Short (implode (lit "v36")))]],
                                  Ident («namespace».Short (implode (lit "v48")))])
                              (ast.Let (some (implode (lit "v33")))
                                (ast.App Opapp
                                  [ast.App Opapp
                                      [Ident («namespace».Short (implode (lit "get_src_names"))),
                                        ast.Con (some («namespace».Short (implode (lit "::"))))
                                          [Ident («namespace».Short (implode (lit "v35"))),
                                            ast.Con (some («namespace».Short (implode (lit "[]")))) []]],
                                    Ident («namespace».Short (implode (lit "v34")))])
                                (ast.Mat (Ident («namespace».Short (implode (lit "v38"))))
                                  [(ast.Pcon (some («namespace».Short (implode (lit "None")))) [],
                                      Ident («namespace».Short (implode (lit "v33")))),
                                    (ast.Pcon (some («namespace».Short (implode (lit "Some"))))
                                        [ast.Pvar (implode (lit "v32"))],
                                      ast.App Opapp
                                        [ast.App Opapp
                                            [ast.App Opapp
                                                [Ident («namespace».Short (implode (lit "add_src_names"))),
                                                  Ident («namespace».Short (implode (lit "v32")))],
                                              Ident («namespace».Short (implode (lit "v39")))],
                                          Ident («namespace».Short (implode (lit "v33")))])]))),
                          (ast.Pcon (some («namespace».Short (implode (lit "Op_2"))))
                              [ast.Pvar (implode (lit "v42")), ast.Pvar (implode (lit "v41")),
                                ast.Pvar (implode (lit "v40"))],
                            ast.App Opapp
                              [ast.App Opapp
                                  [Ident («namespace».Short (implode (lit "get_src_names"))),
                                    Ident («namespace».Short (implode (lit "v40")))],
                                Ident («namespace».Short (implode (lit "v48")))])]),
                    (ast.Pcon (some («namespace».Short (implode (lit "::"))))
                        [ast.Pvar (implode (lit "v44")), ast.Pvar (implode (lit "v43"))],
                      ast.App Opapp
                        [ast.App Opapp
                            [Ident («namespace».Short (implode (lit "get_src_names"))),
                              ast.Con (some («namespace».Short (implode (lit "::"))))
                                [Ident («namespace».Short (implode (lit "v44"))),
                                  Ident («namespace».Short (implode (lit "v43")))]],
                          ast.App Opapp
                            [ast.App Opapp
                                [Ident («namespace».Short (implode (lit "get_src_names"))),
                                  ast.Con (some («namespace».Short (implode (lit "::"))))
                                    [Ident («namespace».Short (implode (lit "v46"))),
                                      ast.Con (some («namespace».Short (implode (lit "[]")))) []]],
                              Ident («namespace».Short (implode (lit "v48")))]])])]))]
    (implode (lit "get_src_names"))

/- HOL4: explorerProg_env_100 = write «get_src_names» get_src_names_v explorerProg_env_99 -/
def explorerProg_env_100 : sem_env v :=
  write (implode (lit "get_src_names")) get_src_names_v explorerProg_env_99

/- HOL4: clos_fun_to_display_v =
  Closure (merge_env explorerProg_env_100 (merge_env decProg_env_4 init_env)) «v7»
    (Fun «v8»
       (Mat (Var (Short «v8»))
          [(Pcon NONE [Pvar «v6»; Pvar «v5»],
            Mat (Var (Short «v5»))
              [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                Mat (Var (Short «v3»))
                  [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                    Con (SOME (Short «Tuple»))
                      [Con (SOME (Short «::»))
                         [Con (SOME (Short «String_1»)) [Lit (StrLit «func»)];
                          Con (SOME (Short «::»))
                            [Con (SOME (Short «String_1»))
                               [App Opapp
                                  [App Opapp [Var (Short «attach_name»); Var (Short «v7»)];
                                   Con (SOME (Short «Some»)) [Var (Short «v6»)]]];
                             Con (SOME (Short «::»))
                               [Con (SOME (Short «Tuple»))
                                  [App Opapp
                                     [Var (Long «List» (Short «rev»));
                                      App Opapp
                                        [App Opapp
                                           [Var (Long «List» (Short «genlist»)); Var (Short «display_num_as_varn»)];
                                         Var (Short «v4»)]]];
                                Con (SOME (Short «::»))
                                  [App Opapp
                                     [App Opapp
                                        [App Opapp [Var (Short «clos_to_display»); Var (Short «v7»)]; Var (Short «v4»)];
                                      Var (Short «v2»)]; Con (SOME (Short «[]»)) []]]]]])])])])) -/
def clos_fun_to_display_v : v :=
  Closure (merge_env explorerProg_env_100 (merge_env decProg_env_4 init_env)) (implode (lit "v7"))
    (ast.Fun (implode (lit "v8"))
      (ast.Mat (Ident («namespace».Short (implode (lit "v8"))))
        [(ast.Pcon none [ast.Pvar (implode (lit "v6")), ast.Pvar (implode (lit "v5"))],
            ast.Mat (Ident («namespace».Short (implode (lit "v5"))))
              [(ast.Pcon none [ast.Pvar (implode (lit "v4")), ast.Pvar (implode (lit "v3"))],
                  ast.Mat (Ident («namespace».Short (implode (lit "v3"))))
                    [(ast.Pcon none [ast.Pvar (implode (lit "v2")), ast.Pvar (implode (lit "v1"))],
                        ast.Con (some («namespace».Short (implode (lit "Tuple"))))
                          [ast.Con (some («namespace».Short (implode (lit "::"))))
                              [ast.Con (some («namespace».Short (implode (lit "String_1"))))
                                  [ast.Lit (StrLit (implode (lit "func")))],
                                ast.Con (some («namespace».Short (implode (lit "::"))))
                                  [ast.Con (some («namespace».Short (implode (lit "String_1"))))
                                      [ast.App Opapp
                                          [ast.App Opapp
                                              [Ident («namespace».Short (implode (lit "attach_name"))),
                                                Ident («namespace».Short (implode (lit "v7")))],
                                            ast.Con (some («namespace».Short (implode (lit "Some"))))
                                              [Ident («namespace».Short (implode (lit "v6")))]]],
                                    ast.Con (some («namespace».Short (implode (lit "::"))))
                                      [ast.Con (some («namespace».Short (implode (lit "Tuple"))))
                                          [ast.App Opapp
                                              [Ident
                                                  («namespace».Long (implode (lit "List"))
                                                    («namespace».Short (implode (lit "rev")))),
                                                ast.App Opapp
                                                  [ast.App Opapp
                                                      [Ident
                                                          («namespace».Long (implode (lit "List"))
                                                            («namespace».Short (implode (lit "genlist")))),
                                                        Ident
                                                          («namespace».Short (implode (lit "display_num_as_varn")))],
                                                    Ident («namespace».Short (implode (lit "v4")))]]],
                                        ast.Con (some («namespace».Short (implode (lit "::"))))
                                          [ast.App Opapp
                                              [ast.App Opapp
                                                  [ast.App Opapp
                                                      [Ident («namespace».Short (implode (lit "clos_to_display"))),
                                                        Ident («namespace».Short (implode (lit "v7")))],
                                                    Ident («namespace».Short (implode (lit "v4")))],
                                                Ident («namespace».Short (implode (lit "v2")))],
                                            ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]]])])])]))

/- HOL4: explorerProg_env_101 = write «clos_fun_to_display» clos_fun_to_display_v explorerProg_env_100 -/
def explorerProg_env_101 : sem_env v :=
  write (implode (lit "clos_fun_to_display")) clos_fun_to_display_v explorerProg_env_100

/- HOL4: clos_to_strs_v =
  Closure (merge_env explorerProg_env_101 (merge_env decProg_env_4 init_env)) «v4»
    (Mat (Var (Short «v4»))
       [(Pcon NONE [Pvar «v3»; Pvar «v2»],
         Let (SOME «v1»)
           (App Opapp
              [App Opapp
                 [Var (Short «get_src_names»);
                  App ListAppend
                    [Var (Short «v3»);
                     App Opapp
                       [App Opapp
                          [Var (Long «List» (Short «map»));
                           App Opapp
                             [App Opapp [Var (Short «o»); Var (Short «fst»)];
                              App Opapp [App Opapp [Var (Short «o»); Var (Short «snd»)]; Var (Short «snd»)]]];
                        Var (Short «v2»)]]]; Con (SOME (Short «Ln»)) []])
           (Con (SOME (Short «Append»))
              [App Opapp
                 [App Opapp
                    [Var (Short «map_to_append»);
                     App Opapp
                       [App Opapp
                          [Var (Short «o»);
                           App Opapp [Var (Long «Sexp» (Short «str_tree_to_strings»)); Lit (StrLit «\n\n»)]];
                        App Opapp
                          [App Opapp [Var (Short «o»); Var (Short «display_to_str_tree»)];
                           App Opapp [Var (Short «clos_dec_to_display»); Var (Short «v1»)]]]]; Var (Short «v3»)];
               App Opapp
                 [App Opapp
                    [Var (Short «map_to_append»);
                     App Opapp
                       [App Opapp
                          [Var (Short «o»);
                           App Opapp [Var (Long «Sexp» (Short «str_tree_to_strings»)); Lit (StrLit «\n\n»)]];
                        App Opapp
                          [App Opapp [Var (Short «o»); Var (Short «display_to_str_tree»)];
                           App Opapp [Var (Short «clos_fun_to_display»); Var (Short «v1»)]]]]; Var (Short «v2»)]]))]) -/
def clos_to_strs_v : v :=
  Closure (merge_env explorerProg_env_101 (merge_env decProg_env_4 init_env)) (implode (lit "v4"))
    (ast.Mat (Ident («namespace».Short (implode (lit "v4"))))
      [(ast.Pcon none [ast.Pvar (implode (lit "v3")), ast.Pvar (implode (lit "v2"))],
          ast.Let (some (implode (lit "v1")))
            (ast.App Opapp
              [ast.App Opapp
                  [Ident («namespace».Short (implode (lit "get_src_names"))),
                    ast.App ListAppend
                      [Ident («namespace».Short (implode (lit "v3"))),
                        ast.App Opapp
                          [ast.App Opapp
                              [Ident
                                  («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                                ast.App Opapp
                                  [ast.App Opapp
                                      [Ident («namespace».Short (implode (lit "o"))),
                                        Ident («namespace».Short (implode (lit "fst")))],
                                    ast.App Opapp
                                      [ast.App Opapp
                                          [Ident («namespace».Short (implode (lit "o"))),
                                            Ident («namespace».Short (implode (lit "snd")))],
                                        Ident («namespace».Short (implode (lit "snd")))]]],
                            Ident («namespace».Short (implode (lit "v2")))]]],
                ast.Con (some («namespace».Short (implode (lit "Ln")))) []])
            (ast.Con (some («namespace».Short (implode (lit "Append"))))
              [ast.App Opapp
                  [ast.App Opapp
                      [Ident («namespace».Short (implode (lit "map_to_append"))),
                        ast.App Opapp
                          [ast.App Opapp
                              [Ident («namespace».Short (implode (lit "o"))),
                                ast.App Opapp
                                  [Ident
                                      («namespace».Long (implode (lit "Sexp"))
                                        («namespace».Short (implode (lit "str_tree_to_strings")))),
                                    ast.Lit (StrLit (implode (lit "\n\n")))]],
                            ast.App Opapp
                              [ast.App Opapp
                                  [Ident («namespace».Short (implode (lit "o"))),
                                    Ident («namespace».Short (implode (lit "display_to_str_tree")))],
                                ast.App Opapp
                                  [Ident («namespace».Short (implode (lit "clos_dec_to_display"))),
                                    Ident («namespace».Short (implode (lit "v1")))]]]],
                    Ident («namespace».Short (implode (lit "v3")))],
                ast.App Opapp
                  [ast.App Opapp
                      [Ident («namespace».Short (implode (lit "map_to_append"))),
                        ast.App Opapp
                          [ast.App Opapp
                              [Ident («namespace».Short (implode (lit "o"))),
                                ast.App Opapp
                                  [Ident
                                      («namespace».Long (implode (lit "Sexp"))
                                        («namespace».Short (implode (lit "str_tree_to_strings")))),
                                    ast.Lit (StrLit (implode (lit "\n\n")))]],
                            ast.App Opapp
                              [ast.App Opapp
                                  [Ident («namespace».Short (implode (lit "o"))),
                                    Ident («namespace».Short (implode (lit "display_to_str_tree")))],
                                ast.App Opapp
                                  [Ident («namespace».Short (implode (lit "clos_fun_to_display"))),
                                    Ident («namespace».Short (implode (lit "v1")))]]]],
                    Ident («namespace».Short (implode (lit "v2")))]]))])

/- HOL4: explorerProg_env_102 = write «clos_to_strs» clos_to_strs_v explorerProg_env_101 -/
def explorerProg_env_102 : sem_env v :=
  write (implode (lit "clos_to_strs")) clos_to_strs_v explorerProg_env_101

/- HOL4: (∀x_1_x1_1_ v.
     JSONLANG_OBJ_TYPE (Object x_1_x1_1_) v ⇔
     ∃v6_1.
       v = Conv (SOME (TypeStamp «Object» 75 0)) [v6_1] ∧
       LIST_TYPE (PAIR_TYPE STRING_TYPE JSONLANG_OBJ_TYPE) x_1_x1_1_ v6_1) ∧
  (∀x_2_x2_1_ v.
     JSONLANG_OBJ_TYPE (Array x_2_x2_1_) v ⇔
     ∃v5_1. v = Conv (SOME (TypeStamp «Array» 75 1)) [v5_1] ∧ LIST_TYPE JSONLANG_OBJ_TYPE x_2_x2_1_ v5_1) ∧
  (∀x_3_x3_1_ v.
     JSONLANG_OBJ_TYPE (String x_3_x3_1_) v ⇔
     ∃v4_1. v = Conv (SOME (TypeStamp «String» 75 2)) [v4_1] ∧ STRING_TYPE x_3_x3_1_ v4_1) ∧
  (∀x_4_x4_1_ v.
     JSONLANG_OBJ_TYPE (Int x_4_x4_1_) v ⇔ ∃v3_1. v = Conv (SOME (TypeStamp «Int» 75 3)) [v3_1] ∧ INT x_4_x4_1_ v3_1) ∧
  (∀x_5_x5_1_ v.
     JSONLANG_OBJ_TYPE (Bool x_5_x5_1_) v ⇔ ∃v2_1. v = Conv (SOME (TypeStamp «Bool» 75 4)) [v2_1] ∧ BOOL x_5_x5_1_ v2_1) ∧
  ∀v. JSONLANG_OBJ_TYPE Null v ⇔ v = Conv (SOME (TypeStamp «Null» 75 5)) [] -/
def JSONLANG_OBJ_TYPE : obj → semanticPrimitives.v → Prop
  | Object x_1_x1_1_, v =>
    ∃ v6_1,
      v = Conv (some (TypeStamp (implode (lit "Object")) 75 0)) [v6_1] ∧
        LIST_TYPE (PAIR_TYPE STRING_TYPE JSONLANG_OBJ_TYPE) x_1_x1_1_ v6_1
  | jsonLang.Array x_2_x2_1_, v =>
    ∃ v5_1, v = Conv (some (TypeStamp (implode (lit "Array")) 75 1)) [v5_1] ∧ LIST_TYPE JSONLANG_OBJ_TYPE x_2_x2_1_ v5_1
  | jsonLang.String x_3_x3_1_, v =>
    ∃ v4_1, v = Conv (some (TypeStamp (implode (lit "String")) 75 2)) [v4_1] ∧ STRING_TYPE x_3_x3_1_ v4_1
  | jsonLang.Int x_4_x4_1_, v =>
    ∃ v3_1, v = Conv (some (TypeStamp (implode (lit "Int")) 75 3)) [v3_1] ∧ INT x_4_x4_1_ v3_1
  | jsonLang.Bool x_5_x5_1_, v =>
    ∃ v2_1, v = Conv (some (TypeStamp (implode (lit "Bool")) 75 4)) [v2_1] ∧ BOOL x_5_x5_1_ v2_1
  | Null, v => v = Conv (some (TypeStamp (implode (lit "Null")) 75 5)) []

/- HOL4: (∀v. FLATLANG_PAT_TYPE Pany v ⇔ v = Conv (SOME (TypeStamp «Pany» 78 0)) []) ∧
  (∀x_1_x2_1_ v.
     FLATLANG_PAT_TYPE (Pvar x_1_x2_1_) v ⇔
     ∃v5_1. v = Conv (SOME (TypeStamp «Pvar» 78 1)) [v5_1] ∧ STRING_TYPE x_1_x2_1_ v5_1) ∧
  (∀x_2_x3_1_ v.
     FLATLANG_PAT_TYPE (Plit x_2_x3_1_) v ⇔
     ∃v4_1. v = Conv (SOME (TypeStamp «Plit» 78 2)) [v4_1] ∧ LIT_TYPE x_2_x3_1_ v4_1) ∧
  (∀x_4_x4_1_ x_3_x4_2_ v.
     FLATLANG_PAT_TYPE (Pcon x_4_x4_1_ x_3_x4_2_) v ⇔
     ∃v3_1 v3_2.
       v = Conv (SOME (TypeStamp «Pcon» 78 3)) [v3_1; v3_2] ∧
       OPTION_TYPE (PAIR_TYPE NUM (OPTION_TYPE (PAIR_TYPE NUM (LIST_TYPE (PAIR_TYPE NUM NUM))))) x_4_x4_1_ v3_1 ∧
       LIST_TYPE FLATLANG_PAT_TYPE x_3_x4_2_ v3_2) ∧
  (∀x_6_x5_1_ x_5_x5_2_ v.
     FLATLANG_PAT_TYPE (Pas x_6_x5_1_ x_5_x5_2_) v ⇔
     ∃v2_1 v2_2.
       v = Conv (SOME (TypeStamp «Pas» 78 4)) [v2_1; v2_2] ∧ FLATLANG_PAT_TYPE x_6_x5_1_ v2_1 ∧
       STRING_TYPE x_5_x5_2_ v2_2) ∧
  ∀x_7_x6_1_ v.
    FLATLANG_PAT_TYPE (Pref x_7_x6_1_) v ⇔
    ∃v1_1. v = Conv (SOME (TypeStamp «Pref» 78 5)) [v1_1] ∧ FLATLANG_PAT_TYPE x_7_x6_1_ v1_1 -/
def FLATLANG_PAT_TYPE : flatLang.pat → semanticPrimitives.v → Prop
  | Pany, v => v = Conv (some (TypeStamp (implode (lit "Pany")) 78 0)) []
  | flatLang.Pvar x_1_x2_1_, v =>
    ∃ v5_1, v = Conv (some (TypeStamp (implode (lit "Pvar")) 78 1)) [v5_1] ∧ STRING_TYPE x_1_x2_1_ v5_1
  | Plit x_2_x3_1_, v =>
    ∃ v4_1, v = Conv (some (TypeStamp (implode (lit "Plit")) 78 2)) [v4_1] ∧ LIT_TYPE x_2_x3_1_ v4_1
  | flatLang.Pcon x_4_x4_1_ x_3_x4_2_, v =>
    ∃ v3_1 v3_2,
      v = Conv (some (TypeStamp (implode (lit "Pcon")) 78 3)) [v3_1, v3_2] ∧
        OPTION_TYPE (PAIR_TYPE NUM (OPTION_TYPE (PAIR_TYPE NUM (LIST_TYPE (PAIR_TYPE NUM NUM))))) x_4_x4_1_ v3_1 ∧
          LIST_TYPE FLATLANG_PAT_TYPE x_3_x4_2_ v3_2
  | Pas x_6_x5_1_ x_5_x5_2_, v =>
    ∃ v2_1 v2_2,
      v = Conv (some (TypeStamp (implode (lit "Pas")) 78 4)) [v2_1, v2_2] ∧
        FLATLANG_PAT_TYPE x_6_x5_1_ v2_1 ∧ STRING_TYPE x_5_x5_2_ v2_2
  | Pref x_7_x6_1_, v =>
    ∃ v1_1, v = Conv (some (TypeStamp (implode (lit "Pref")) 78 5)) [v1_1] ∧ FLATLANG_PAT_TYPE x_7_x6_1_ v1_1

/- HOL4: (∀x_1_x1_1_ v.
     FLATLANG_OP_TYPE (Src x_1_x1_1_) v ⇔ ∃v8_1. v = Conv (SOME (TypeStamp «Src» 79 0)) [v8_1] ∧ OP_TYPE x_1_x1_1_ v8_1) ∧
  (∀x_2_x2_1_ v.
     FLATLANG_OP_TYPE (GlobalVarAlloc x_2_x2_1_) v ⇔
     ∃v7_1. v = Conv (SOME (TypeStamp «Globalvaralloc» 79 1)) [v7_1] ∧ NUM x_2_x2_1_ v7_1) ∧
  (∀x_3_x3_1_ v.
     FLATLANG_OP_TYPE (GlobalVarInit x_3_x3_1_) v ⇔
     ∃v6_1. v = Conv (SOME (TypeStamp «Globalvarinit» 79 2)) [v6_1] ∧ NUM x_3_x3_1_ v6_1) ∧
  (∀x_4_x4_1_ v.
     FLATLANG_OP_TYPE (GlobalVarLookup x_4_x4_1_) v ⇔
     ∃v5_1. v = Conv (SOME (TypeStamp «Globalvarlookup» 79 3)) [v5_1] ∧ NUM x_4_x4_1_ v5_1) ∧
  (∀x_6_x5_1_ x_5_x5_2_ v.
     FLATLANG_OP_TYPE (TagLenEq x_6_x5_1_ x_5_x5_2_) v ⇔
     ∃v4_1 v4_2. v = Conv (SOME (TypeStamp «Tagleneq» 79 4)) [v4_1; v4_2] ∧ NUM x_6_x5_1_ v4_1 ∧ NUM x_5_x5_2_ v4_2) ∧
  (∀x_7_x6_1_ v.
     FLATLANG_OP_TYPE (LenEq x_7_x6_1_) v ⇔ ∃v3_1. v = Conv (SOME (TypeStamp «Leneq» 79 5)) [v3_1] ∧ NUM x_7_x6_1_ v3_1) ∧
  (∀x_8_x7_1_ v.
     FLATLANG_OP_TYPE (El x_8_x7_1_) v ⇔ ∃v2_1. v = Conv (SOME (TypeStamp «El» 79 6)) [v2_1] ∧ NUM x_8_x7_1_ v2_1) ∧
  ∀v. FLATLANG_OP_TYPE Id v ⇔ v = Conv (SOME (TypeStamp «Id» 79 7)) [] -/
def FLATLANG_OP_TYPE : flatLang.op → semanticPrimitives.v → Prop
  | Src x_1_x1_1_, v =>
    ∃ v8_1, v = Conv (some (TypeStamp (implode (lit "Src")) 79 0)) [v8_1] ∧ OP_TYPE x_1_x1_1_ v8_1
  | GlobalVarAlloc x_2_x2_1_, v =>
    ∃ v7_1, v = Conv (some (TypeStamp (implode (lit "Globalvaralloc")) 79 1)) [v7_1] ∧ NUM x_2_x2_1_ v7_1
  | GlobalVarInit x_3_x3_1_, v =>
    ∃ v6_1, v = Conv (some (TypeStamp (implode (lit "Globalvarinit")) 79 2)) [v6_1] ∧ NUM x_3_x3_1_ v6_1
  | GlobalVarLookup x_4_x4_1_, v =>
    ∃ v5_1, v = Conv (some (TypeStamp (implode (lit "Globalvarlookup")) 79 3)) [v5_1] ∧ NUM x_4_x4_1_ v5_1
  | TagLenEq x_6_x5_1_ x_5_x5_2_, v =>
    ∃ v4_1 v4_2,
      v = Conv (some (TypeStamp (implode (lit "Tagleneq")) 79 4)) [v4_1, v4_2] ∧ NUM x_6_x5_1_ v4_1 ∧ NUM x_5_x5_2_ v4_2
  | LenEq x_7_x6_1_, v =>
    ∃ v3_1, v = Conv (some (TypeStamp (implode (lit "Leneq")) 79 5)) [v3_1] ∧ NUM x_7_x6_1_ v3_1
  | El x_8_x7_1_, v =>
    ∃ v2_1, v = Conv (some (TypeStamp (implode (lit "El")) 79 6)) [v2_1] ∧ NUM x_8_x7_1_ v2_1
  | flatLang.Id, v => v = Conv (some (TypeStamp (implode (lit "Id")) 79 7)) []

/- HOL4: (∀x_2_x1_1_ x_1_x1_2_ v.
     FLATLANG_EXP_TYPE (Raise x_2_x1_1_ x_1_x1_2_) v ⇔
     ∃v12_1 v12_2.
       v = Conv (SOME (TypeStamp «Raise» 80 0)) [v12_1; v12_2] ∧ BACKEND_COMMON_TRA_TYPE x_2_x1_1_ v12_1 ∧
       FLATLANG_EXP_TYPE x_1_x1_2_ v12_2) ∧
  (∀x_5_x2_1_ x_4_x2_2_ x_3_x2_3_ v.
     FLATLANG_EXP_TYPE (Handle x_5_x2_1_ x_4_x2_2_ x_3_x2_3_) v ⇔
     ∃v11_1 v11_2 v11_3.
       v = Conv (SOME (TypeStamp «Handle» 80 1)) [v11_1; v11_2; v11_3] ∧ BACKEND_COMMON_TRA_TYPE x_5_x2_1_ v11_1 ∧
       FLATLANG_EXP_TYPE x_4_x2_2_ v11_2 ∧ LIST_TYPE (PAIR_TYPE FLATLANG_PAT_TYPE FLATLANG_EXP_TYPE) x_3_x2_3_ v11_3) ∧
  (∀x_7_x3_1_ x_6_x3_2_ v.
     FLATLANG_EXP_TYPE (Lit x_7_x3_1_ x_6_x3_2_) v ⇔
     ∃v10_1 v10_2.
       v = Conv (SOME (TypeStamp «Lit» 80 2)) [v10_1; v10_2] ∧ BACKEND_COMMON_TRA_TYPE x_7_x3_1_ v10_1 ∧
       LIT_TYPE x_6_x3_2_ v10_2) ∧
  (∀x_9_x4_2_ x_8_x4_3_ x_10_x4_1_ v.
     FLATLANG_EXP_TYPE (Con x_10_x4_1_ x_9_x4_2_ x_8_x4_3_) v ⇔
     ∃v9_1 v9_2 v9_3.
       v = Conv (SOME (TypeStamp «Con» 80 3)) [v9_1; v9_2; v9_3] ∧ BACKEND_COMMON_TRA_TYPE x_10_x4_1_ v9_1 ∧
       OPTION_TYPE (PAIR_TYPE NUM (OPTION_TYPE NUM)) x_9_x4_2_ v9_2 ∧ LIST_TYPE FLATLANG_EXP_TYPE x_8_x4_3_ v9_3) ∧
  (∀x_12_x5_1_ x_11_x5_2_ v.
     FLATLANG_EXP_TYPE (Var_local x_12_x5_1_ x_11_x5_2_) v ⇔
     ∃v8_1 v8_2.
       v = Conv (SOME (TypeStamp «Var_local» 80 4)) [v8_1; v8_2] ∧ BACKEND_COMMON_TRA_TYPE x_12_x5_1_ v8_1 ∧
       STRING_TYPE x_11_x5_2_ v8_2) ∧
  (∀x_15_x6_1_ x_14_x6_2_ x_13_x6_3_ v.
     FLATLANG_EXP_TYPE (Fun x_15_x6_1_ x_14_x6_2_ x_13_x6_3_) v ⇔
     ∃v7_1 v7_2 v7_3.
       v = Conv (SOME (TypeStamp «Fun» 80 5)) [v7_1; v7_2; v7_3] ∧ STRING_TYPE x_15_x6_1_ v7_1 ∧
       STRING_TYPE x_14_x6_2_ v7_2 ∧ FLATLANG_EXP_TYPE x_13_x6_3_ v7_3) ∧
  (∀x_18_x7_1_ x_17_x7_2_ x_16_x7_3_ v.
     FLATLANG_EXP_TYPE (App x_18_x7_1_ x_17_x7_2_ x_16_x7_3_) v ⇔
     ∃v6_1 v6_2 v6_3.
       v = Conv (SOME (TypeStamp «App» 80 6)) [v6_1; v6_2; v6_3] ∧ BACKEND_COMMON_TRA_TYPE x_18_x7_1_ v6_1 ∧
       FLATLANG_OP_TYPE x_17_x7_2_ v6_2 ∧ LIST_TYPE FLATLANG_EXP_TYPE x_16_x7_3_ v6_3) ∧
  (∀x_22_x8_1_ x_21_x8_2_ x_20_x8_3_ x_19_x8_4_ v.
     FLATLANG_EXP_TYPE (If x_22_x8_1_ x_21_x8_2_ x_20_x8_3_ x_19_x8_4_) v ⇔
     ∃v5_1 v5_2 v5_3 v5_4.
       v = Conv (SOME (TypeStamp «If» 80 7)) [v5_1; v5_2; v5_3; v5_4] ∧ BACKEND_COMMON_TRA_TYPE x_22_x8_1_ v5_1 ∧
       FLATLANG_EXP_TYPE x_21_x8_2_ v5_2 ∧ FLATLANG_EXP_TYPE x_20_x8_3_ v5_3 ∧ FLATLANG_EXP_TYPE x_19_x8_4_ v5_4) ∧
  (∀x_25_x9_1_ x_24_x9_2_ x_23_x9_3_ v.
     FLATLANG_EXP_TYPE (Mat x_25_x9_1_ x_24_x9_2_ x_23_x9_3_) v ⇔
     ∃v4_1 v4_2 v4_3.
       v = Conv (SOME (TypeStamp «Mat» 80 8)) [v4_1; v4_2; v4_3] ∧ BACKEND_COMMON_TRA_TYPE x_25_x9_1_ v4_1 ∧
       FLATLANG_EXP_TYPE x_24_x9_2_ v4_2 ∧ LIST_TYPE (PAIR_TYPE FLATLANG_PAT_TYPE FLATLANG_EXP_TYPE) x_23_x9_3_ v4_3) ∧
  (∀x_29_x10_1_ x_28_x10_2_ x_27_x10_3_ x_26_x10_4_ v.
     FLATLANG_EXP_TYPE (Let x_29_x10_1_ x_28_x10_2_ x_27_x10_3_ x_26_x10_4_) v ⇔
     ∃v3_1 v3_2 v3_3 v3_4.
       v = Conv (SOME (TypeStamp «Let» 80 9)) [v3_1; v3_2; v3_3; v3_4] ∧ BACKEND_COMMON_TRA_TYPE x_29_x10_1_ v3_1 ∧
       OPTION_TYPE STRING_TYPE x_28_x10_2_ v3_2 ∧ FLATLANG_EXP_TYPE x_27_x10_3_ v3_3 ∧
       FLATLANG_EXP_TYPE x_26_x10_4_ v3_4) ∧
  (∀x_32_x11_1_ x_31_x11_2_ x_30_x11_3_ v.
     FLATLANG_EXP_TYPE (Letrec x_32_x11_1_ x_31_x11_2_ x_30_x11_3_) v ⇔
     ∃v2_1 v2_2 v2_3.
       v = Conv (SOME (TypeStamp «Letrec» 80 10)) [v2_1; v2_2; v2_3] ∧ STRING_TYPE x_32_x11_1_ v2_1 ∧
       LIST_TYPE (PAIR_TYPE STRING_TYPE (PAIR_TYPE STRING_TYPE FLATLANG_EXP_TYPE)) x_31_x11_2_ v2_2 ∧
       FLATLANG_EXP_TYPE x_30_x11_3_ v2_3) ∧
  ∀x_34_x12_1_ x_33_x12_2_ v.
    FLATLANG_EXP_TYPE (Tick x_34_x12_1_ x_33_x12_2_) v ⇔
    ∃v1_1 v1_2.
      v = Conv (SOME (TypeStamp «Tick» 80 11)) [v1_1; v1_2] ∧ BACKEND_COMMON_TRA_TYPE x_34_x12_1_ v1_1 ∧
      FLATLANG_EXP_TYPE x_33_x12_2_ v1_2 -/
def FLATLANG_EXP_TYPE : flatLang.exp → semanticPrimitives.v → Prop
  | flatLang.Raise x_2_x1_1_ x_1_x1_2_, v =>
    ∃ v12_1 v12_2,
      v = Conv (some (TypeStamp (implode (lit "Raise")) 80 0)) [v12_1, v12_2] ∧
        BACKEND_COMMON_TRA_TYPE x_2_x1_1_ v12_1 ∧ FLATLANG_EXP_TYPE x_1_x1_2_ v12_2
  | Handle x_5_x2_1_ x_4_x2_2_ x_3_x2_3_, v =>
    ∃ v11_1 v11_2 v11_3,
      v = Conv (some (TypeStamp (implode (lit "Handle")) 80 1)) [v11_1, v11_2, v11_3] ∧
        BACKEND_COMMON_TRA_TYPE x_5_x2_1_ v11_1 ∧
          FLATLANG_EXP_TYPE x_4_x2_2_ v11_2 ∧ LIST_TYPE (PAIR_TYPE FLATLANG_PAT_TYPE FLATLANG_EXP_TYPE) x_3_x2_3_ v11_3
  | flatLang.Lit x_7_x3_1_ x_6_x3_2_, v =>
    ∃ v10_1 v10_2,
      v = Conv (some (TypeStamp (implode (lit "Lit")) 80 2)) [v10_1, v10_2] ∧
        BACKEND_COMMON_TRA_TYPE x_7_x3_1_ v10_1 ∧ LIT_TYPE x_6_x3_2_ v10_2
  | flatLang.Con x_10_x4_1_ x_9_x4_2_ x_8_x4_3_, v =>
    ∃ v9_1 v9_2 v9_3,
      v = Conv (some (TypeStamp (implode (lit "Con")) 80 3)) [v9_1, v9_2, v9_3] ∧
        BACKEND_COMMON_TRA_TYPE x_10_x4_1_ v9_1 ∧
          OPTION_TYPE (PAIR_TYPE NUM (OPTION_TYPE NUM)) x_9_x4_2_ v9_2 ∧ LIST_TYPE FLATLANG_EXP_TYPE x_8_x4_3_ v9_3
  | Var_local x_12_x5_1_ x_11_x5_2_, v =>
    ∃ v8_1 v8_2,
      v = Conv (some (TypeStamp (implode (lit "Var_local")) 80 4)) [v8_1, v8_2] ∧
        BACKEND_COMMON_TRA_TYPE x_12_x5_1_ v8_1 ∧ STRING_TYPE x_11_x5_2_ v8_2
  | flatLang.Fun x_15_x6_1_ x_14_x6_2_ x_13_x6_3_, v =>
    ∃ v7_1 v7_2 v7_3,
      v = Conv (some (TypeStamp (implode (lit "Fun")) 80 5)) [v7_1, v7_2, v7_3] ∧
        STRING_TYPE x_15_x6_1_ v7_1 ∧ STRING_TYPE x_14_x6_2_ v7_2 ∧ FLATLANG_EXP_TYPE x_13_x6_3_ v7_3
  | flatLang.App x_18_x7_1_ x_17_x7_2_ x_16_x7_3_, v =>
    ∃ v6_1 v6_2 v6_3,
      v = Conv (some (TypeStamp (implode (lit "App")) 80 6)) [v6_1, v6_2, v6_3] ∧
        BACKEND_COMMON_TRA_TYPE x_18_x7_1_ v6_1 ∧
          FLATLANG_OP_TYPE x_17_x7_2_ v6_2 ∧ LIST_TYPE FLATLANG_EXP_TYPE x_16_x7_3_ v6_3
  | flatLang.If x_22_x8_1_ x_21_x8_2_ x_20_x8_3_ x_19_x8_4_, v =>
    ∃ v5_1 v5_2 v5_3 v5_4,
      v = Conv (some (TypeStamp (implode (lit "If")) 80 7)) [v5_1, v5_2, v5_3, v5_4] ∧
        BACKEND_COMMON_TRA_TYPE x_22_x8_1_ v5_1 ∧
          FLATLANG_EXP_TYPE x_21_x8_2_ v5_2 ∧ FLATLANG_EXP_TYPE x_20_x8_3_ v5_3 ∧ FLATLANG_EXP_TYPE x_19_x8_4_ v5_4
  | flatLang.Mat x_25_x9_1_ x_24_x9_2_ x_23_x9_3_, v =>
    ∃ v4_1 v4_2 v4_3,
      v = Conv (some (TypeStamp (implode (lit "Mat")) 80 8)) [v4_1, v4_2, v4_3] ∧
        BACKEND_COMMON_TRA_TYPE x_25_x9_1_ v4_1 ∧
          FLATLANG_EXP_TYPE x_24_x9_2_ v4_2 ∧ LIST_TYPE (PAIR_TYPE FLATLANG_PAT_TYPE FLATLANG_EXP_TYPE) x_23_x9_3_ v4_3
  | flatLang.Let x_29_x10_1_ x_28_x10_2_ x_27_x10_3_ x_26_x10_4_, v =>
    ∃ v3_1 v3_2 v3_3 v3_4,
      v = Conv (some (TypeStamp (implode (lit "Let")) 80 9)) [v3_1, v3_2, v3_3, v3_4] ∧
        BACKEND_COMMON_TRA_TYPE x_29_x10_1_ v3_1 ∧
          OPTION_TYPE STRING_TYPE x_28_x10_2_ v3_2 ∧
            FLATLANG_EXP_TYPE x_27_x10_3_ v3_3 ∧ FLATLANG_EXP_TYPE x_26_x10_4_ v3_4
  | Letrec x_32_x11_1_ x_31_x11_2_ x_30_x11_3_, v =>
    ∃ v2_1 v2_2 v2_3,
      v = Conv (some (TypeStamp (implode (lit "Letrec")) 80 10)) [v2_1, v2_2, v2_3] ∧
        STRING_TYPE x_32_x11_1_ v2_1 ∧
          LIST_TYPE (PAIR_TYPE STRING_TYPE (PAIR_TYPE STRING_TYPE FLATLANG_EXP_TYPE)) x_31_x11_2_ v2_2 ∧
            FLATLANG_EXP_TYPE x_30_x11_3_ v2_3
  | flatLang.Tick x_34_x12_1_ x_33_x12_2_, v =>
    ∃ v1_1 v1_2,
      v = Conv (some (TypeStamp (implode (lit "Tick")) 80 11)) [v1_1, v1_2] ∧
        BACKEND_COMMON_TRA_TYPE x_34_x12_1_ v1_1 ∧ FLATLANG_EXP_TYPE x_33_x12_2_ v1_2

/- HOL4: explorerProg_env_103 = write_mod «explorerProg» explorerProg_env_102 decProg_env_4 -/
def explorerProg_env_103 : sem_env v :=
  write_mod (implode (lit "explorerProg")) explorerProg_env_102 decProg_env_4

/- HOL4: (∀x_3_x1_1_ x_2_x1_2_ x_1_x1_3_ v.
     DISPLAYLANG_SEXP_TYPE (Item x_3_x1_1_ x_2_x1_2_ x_1_x1_3_) v ⇔
     ∃v4_1 v4_2 v4_3.
       v = Conv (SOME (TypeStamp «Item» 77 0)) [v4_1; v4_2; v4_3] ∧ OPTION_TYPE BACKEND_COMMON_TRA_TYPE x_3_x1_1_ v4_1 ∧
       STRING_TYPE x_2_x1_2_ v4_2 ∧ LIST_TYPE DISPLAYLANG_SEXP_TYPE x_1_x1_3_ v4_3) ∧
  (∀x_4_x2_1_ v.
     DISPLAYLANG_SEXP_TYPE (String x_4_x2_1_) v ⇔
     ∃v3_1. v = Conv (SOME (TypeStamp «String_1» 77 1)) [v3_1] ∧ STRING_TYPE x_4_x2_1_ v3_1) ∧
  (∀x_5_x3_1_ v.
     DISPLAYLANG_SEXP_TYPE (Tuple x_5_x3_1_) v ⇔
     ∃v2_1. v = Conv (SOME (TypeStamp «Tuple» 77 2)) [v2_1] ∧ LIST_TYPE DISPLAYLANG_SEXP_TYPE x_5_x3_1_ v2_1) ∧
  ∀x_6_x4_1_ v.
    DISPLAYLANG_SEXP_TYPE (List x_6_x4_1_) v ⇔
    ∃v1_1. v = Conv (SOME (TypeStamp «List_1» 77 3)) [v1_1] ∧ LIST_TYPE DISPLAYLANG_SEXP_TYPE x_6_x4_1_ v1_1 -/
def DISPLAYLANG_SEXP_TYPE : sExp → semanticPrimitives.v → Prop
  | Item x_3_x1_1_ x_2_x1_2_ x_1_x1_3_, v =>
    ∃ v4_1 v4_2 v4_3,
      v = Conv (some (TypeStamp (implode (lit "Item")) 77 0)) [v4_1, v4_2, v4_3] ∧
        OPTION_TYPE BACKEND_COMMON_TRA_TYPE x_3_x1_1_ v4_1 ∧
          STRING_TYPE x_2_x1_2_ v4_2 ∧ LIST_TYPE DISPLAYLANG_SEXP_TYPE x_1_x1_3_ v4_3
  | displayLang.String x_4_x2_1_, v =>
    ∃ v3_1, v = Conv (some (TypeStamp (implode (lit "String_1")) 77 1)) [v3_1] ∧ STRING_TYPE x_4_x2_1_ v3_1
  | Tuple x_5_x3_1_, v =>
    ∃ v2_1,
      v = Conv (some (TypeStamp (implode (lit "Tuple")) 77 2)) [v2_1] ∧ LIST_TYPE DISPLAYLANG_SEXP_TYPE x_5_x3_1_ v2_1
  | displayLang.List x_6_x4_1_, v =>
    ∃ v1_1,
      v = Conv (some (TypeStamp (implode (lit "List_1")) 77 3)) [v1_1] ∧ LIST_TYPE DISPLAYLANG_SEXP_TYPE x_6_x4_1_ v1_1

/- HOL4: (∀v. DATALANG_PROG_TYPE Skip v ⇔ v = Conv (SOME (TypeStamp «Skip_1» 95 0)) []) ∧
  (∀x_2_x2_1_ x_1_x2_2_ v.
     DATALANG_PROG_TYPE (Move x_2_x2_1_ x_1_x2_2_) v ⇔
     ∃v10_1 v10_2. v = Conv (SOME (TypeStamp «Move» 95 1)) [v10_1; v10_2] ∧ NUM x_2_x2_1_ v10_1 ∧ NUM x_1_x2_2_ v10_2) ∧
  (∀x_6_x3_1_ x_5_x3_2_ x_4_x3_3_ x_3_x3_4_ v.
     DATALANG_PROG_TYPE (Call x_6_x3_1_ x_5_x3_2_ x_4_x3_3_ x_3_x3_4_) v ⇔
     ∃v9_1 v9_2 v9_3 v9_4.
       v = Conv (SOME (TypeStamp «Call_1» 95 2)) [v9_1; v9_2; v9_3; v9_4] ∧
       OPTION_TYPE (PAIR_TYPE (LIST_TYPE NUM) (SPTREE_SPT_TYPE UNIT_TYPE)) x_6_x3_1_ v9_1 ∧
       OPTION_TYPE NUM x_5_x3_2_ v9_2 ∧ LIST_TYPE NUM x_4_x3_3_ v9_3 ∧
       OPTION_TYPE (PAIR_TYPE NUM DATALANG_PROG_TYPE) x_3_x3_4_ v9_4) ∧
  (∀x_9_x4_2_ x_8_x4_3_ x_7_x4_4_ x_10_x4_1_ v.
     DATALANG_PROG_TYPE (Assign x_10_x4_1_ x_9_x4_2_ x_8_x4_3_ x_7_x4_4_) v ⇔
     ∃v8_1 v8_2 v8_3 v8_4.
       v = Conv (SOME (TypeStamp «Assign» 95 3)) [v8_1; v8_2; v8_3; v8_4] ∧ NUM x_10_x4_1_ v8_1 ∧
       CLOSLANG_OP_TYPE x_9_x4_2_ v8_2 ∧ LIST_TYPE NUM x_8_x4_3_ v8_3 ∧
       OPTION_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) x_7_x4_4_ v8_4) ∧
  (∀x_12_x5_1_ x_11_x5_2_ v.
     DATALANG_PROG_TYPE (Seq x_12_x5_1_ x_11_x5_2_) v ⇔
     ∃v7_1 v7_2.
       v = Conv (SOME (TypeStamp «Seq» 95 4)) [v7_1; v7_2] ∧ DATALANG_PROG_TYPE x_12_x5_1_ v7_1 ∧
       DATALANG_PROG_TYPE x_11_x5_2_ v7_2) ∧
  (∀x_15_x6_1_ x_14_x6_2_ x_13_x6_3_ v.
     DATALANG_PROG_TYPE (If x_15_x6_1_ x_14_x6_2_ x_13_x6_3_) v ⇔
     ∃v6_1 v6_2 v6_3.
       v = Conv (SOME (TypeStamp «If_1» 95 5)) [v6_1; v6_2; v6_3] ∧ NUM x_15_x6_1_ v6_1 ∧
       DATALANG_PROG_TYPE x_14_x6_2_ v6_2 ∧ DATALANG_PROG_TYPE x_13_x6_3_ v6_3) ∧
  (∀x_17_x7_1_ x_16_x7_2_ v.
     DATALANG_PROG_TYPE (MakeSpace x_17_x7_1_ x_16_x7_2_) v ⇔
     ∃v5_1 v5_2.
       v = Conv (SOME (TypeStamp «Makespace» 95 6)) [v5_1; v5_2] ∧ NUM x_17_x7_1_ v5_1 ∧
       SPTREE_SPT_TYPE UNIT_TYPE x_16_x7_2_ v5_2) ∧
  (∀x_18_x8_1_ v.
     DATALANG_PROG_TYPE (Raise x_18_x8_1_) v ⇔
     ∃v4_1. v = Conv (SOME (TypeStamp «Raise_1» 95 7)) [v4_1] ∧ NUM x_18_x8_1_ v4_1) ∧
  (∀x_19_x9_1_ v.
     DATALANG_PROG_TYPE (Return x_19_x9_1_) v ⇔
     ∃v3_1. v = Conv (SOME (TypeStamp «Return_1» 95 8)) [v3_1] ∧ LIST_TYPE NUM x_19_x9_1_ v3_1) ∧
  (∀v. DATALANG_PROG_TYPE Tick v ⇔ v = Conv (SOME (TypeStamp «Tick_1» 95 9)) []) ∧
  ∀x_22_x11_1_ x_21_x11_2_ x_20_x11_3_ v.
    DATALANG_PROG_TYPE (Force x_22_x11_1_ x_21_x11_2_ x_20_x11_3_) v ⇔
    ∃v1_1 v1_2 v1_3.
      v = Conv (SOME (TypeStamp «Force» 95 10)) [v1_1; v1_2; v1_3] ∧
      OPTION_TYPE (PAIR_TYPE NUM (SPTREE_SPT_TYPE UNIT_TYPE)) x_22_x11_1_ v1_1 ∧ NUM x_21_x11_2_ v1_2 ∧
      NUM x_20_x11_3_ v1_3 -/
def DATALANG_PROG_TYPE : prog → semanticPrimitives.v → Prop
  | Skip, v => v = Conv (some (TypeStamp (implode (lit "Skip_1")) 95 0)) []
  | Move x_2_x2_1_ x_1_x2_2_, v =>
    ∃ v10_1 v10_2,
      v = Conv (some (TypeStamp (implode (lit "Move")) 95 1)) [v10_1, v10_2] ∧ NUM x_2_x2_1_ v10_1 ∧ NUM x_1_x2_2_ v10_2
  | Call x_6_x3_1_ x_5_x3_2_ x_4_x3_3_ x_3_x3_4_, v =>
    ∃ v9_1 v9_2 v9_3 v9_4,
      v = Conv (some (TypeStamp (implode (lit "Call_1")) 95 2)) [v9_1, v9_2, v9_3, v9_4] ∧
        OPTION_TYPE (PAIR_TYPE (LIST_TYPE NUM) (SPTREE_SPT_TYPE UNIT_TYPE)) x_6_x3_1_ v9_1 ∧
          OPTION_TYPE NUM x_5_x3_2_ v9_2 ∧
            LIST_TYPE NUM x_4_x3_3_ v9_3 ∧ OPTION_TYPE (PAIR_TYPE NUM DATALANG_PROG_TYPE) x_3_x3_4_ v9_4
  | Assign x_10_x4_1_ x_9_x4_2_ x_8_x4_3_ x_7_x4_4_, v =>
    ∃ v8_1 v8_2 v8_3 v8_4,
      v = Conv (some (TypeStamp (implode (lit "Assign")) 95 3)) [v8_1, v8_2, v8_3, v8_4] ∧
        NUM x_10_x4_1_ v8_1 ∧
          CLOSLANG_OP_TYPE x_9_x4_2_ v8_2 ∧
            LIST_TYPE NUM x_8_x4_3_ v8_3 ∧ OPTION_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) x_7_x4_4_ v8_4
  | dataLang.Seq x_12_x5_1_ x_11_x5_2_, v =>
    ∃ v7_1 v7_2,
      v = Conv (some (TypeStamp (implode (lit "Seq")) 95 4)) [v7_1, v7_2] ∧
        DATALANG_PROG_TYPE x_12_x5_1_ v7_1 ∧ DATALANG_PROG_TYPE x_11_x5_2_ v7_2
  | dataLang.If x_15_x6_1_ x_14_x6_2_ x_13_x6_3_, v =>
    ∃ v6_1 v6_2 v6_3,
      v = Conv (some (TypeStamp (implode (lit "If_1")) 95 5)) [v6_1, v6_2, v6_3] ∧
        NUM x_15_x6_1_ v6_1 ∧ DATALANG_PROG_TYPE x_14_x6_2_ v6_2 ∧ DATALANG_PROG_TYPE x_13_x6_3_ v6_3
  | MakeSpace x_17_x7_1_ x_16_x7_2_, v =>
    ∃ v5_1 v5_2,
      v = Conv (some (TypeStamp (implode (lit "Makespace")) 95 6)) [v5_1, v5_2] ∧
        NUM x_17_x7_1_ v5_1 ∧ SPTREE_SPT_TYPE UNIT_TYPE x_16_x7_2_ v5_2
  | dataLang.Raise x_18_x8_1_, v =>
    ∃ v4_1, v = Conv (some (TypeStamp (implode (lit "Raise_1")) 95 7)) [v4_1] ∧ NUM x_18_x8_1_ v4_1
  | Return x_19_x9_1_, v =>
    ∃ v3_1, v = Conv (some (TypeStamp (implode (lit "Return_1")) 95 8)) [v3_1] ∧ LIST_TYPE NUM x_19_x9_1_ v3_1
  | dataLang.Tick, v => v = Conv (some (TypeStamp (implode (lit "Tick_1")) 95 9)) []
  | Force x_22_x11_1_ x_21_x11_2_ x_20_x11_3_, v =>
    ∃ v1_1 v1_2 v1_3,
      v = Conv (some (TypeStamp (implode (lit "Force")) 95 10)) [v1_1, v1_2, v1_3] ∧
        OPTION_TYPE (PAIR_TYPE NUM (SPTREE_SPT_TYPE UNIT_TYPE)) x_22_x11_1_ v1_1 ∧
          NUM x_21_x11_2_ v1_2 ∧ NUM x_20_x11_3_ v1_3

/- HOL4: (∀v. BACKEND_COMMON_ANNOTATION_TYPE MustInline v ⇔ v = Conv (SOME (TypeStamp «Mustinline» 96 0)) []) ∧
  (∀v. BACKEND_COMMON_ANNOTATION_TYPE Stub v ⇔ v = Conv (SOME (TypeStamp «Stub» 96 1)) []) ∧
  ∀v. BACKEND_COMMON_ANNOTATION_TYPE BVI_Worker v ⇔ v = Conv (SOME (TypeStamp «Bvi_worker» 96 2)) [] -/
def BACKEND_COMMON_ANNOTATION_TYPE : annotation → semanticPrimitives.v → Prop
  | MustInline, v => v = Conv (some (TypeStamp (implode (lit "Mustinline")) 96 0)) []
  | Stub, v => v = Conv (some (TypeStamp (implode (lit "Stub")) 96 1)) []
  | BVI_Worker, v => v = Conv (some (TypeStamp (implode (lit "Bvi_worker")) 96 2)) []

/- HOL4: ∀x_2_x1_1_ x_1_x1_2_ v.
    BACKEND_COMMON_METADATA_TYPE (Metadata x_2_x1_1_ x_1_x1_2_) v ⇔
    ∃v1_1 v1_2.
      v = Conv (SOME (TypeStamp «Metadata» 97 0)) [v1_1; v1_2] ∧ STRING_TYPE x_2_x1_1_ v1_1 ∧
      LIST_TYPE BACKEND_COMMON_ANNOTATION_TYPE x_1_x1_2_ v1_2 -/
def BACKEND_COMMON_METADATA_TYPE : metadata → semanticPrimitives.v → Prop
  | Metadata x_2_x1_1_ x_1_x1_2_, v =>
    ∃ v1_1 v1_2,
      v = Conv (some (TypeStamp (implode (lit "Metadata")) 97 0)) [v1_1, v1_2] ∧
        STRING_TYPE x_2_x1_1_ v1_1 ∧ LIST_TYPE BACKEND_COMMON_ANNOTATION_TYPE x_1_x1_2_ v1_2

end explorerProg
