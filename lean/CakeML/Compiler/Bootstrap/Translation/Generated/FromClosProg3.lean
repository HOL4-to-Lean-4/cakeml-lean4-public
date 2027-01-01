import CakeML.Compiler.Bootstrap.Translation.Generated.FromClosProg2
noncomputable section
set_option autoImplicit false
open Classical
set_option linter.unusedVariables false

namespace from_closProg
open HOL
open ast (Andalso Arith BoolT CharT Compare Con Equality Explode FromTo Fun Ident IntLit IntT Leq ListAppend Lit Log Lt Mat Opapp Orelse Pcon Pvar RoundDown StrLit StrT Strlen Test W64 WordT arith div_round lop opb pat prim_type test word_size)
open backend_common (closure_tag empty_metadata metadata partial_app_tag tra tuple_tag)
open closLang (Call Fn Handle Letrec Op Raise Tick pure)
open clos_annotate (alt_free no_overlap)
open clos_call (free)
open clos_known (gO_Int gO_None gO_NullTuple globalOpt inlD_Annotate inlD_LetInline inlD_Nothing inliningDecision)
open clos_to_bvl (force_thunk_code num_added_globals partial_app_label_table_loc)
open db_vars (db_var_set)
open explorerProg (BACKEND_COMMON_METADATA_TYPE BVL_EXP_TYPE CLOSLANG_EXP_TYPE)
open from_bvlProg (from_bvlProg_env_167)
open ml_prog (empty_env eval_rel init_env merge_env write write_cons write_mod)
open ml_translator (INT NUM build_state no_change_refs)
open mlstring (implode mlstring)
open semanticPrimitives (Closure Conv Recclosure TypeStamp sem_env stamp state store_v v)

/- HOL4: clos_to_bvl_generate_generic_app_v =
  Closure (merge_env from_closProg_env_115 (merge_env from_bvlProg_env_167 init_env)) «v6»
    (Fun «v7»
       (Con (SOME (Long «explorerProg» (Short «Let_1»)))
          [Con (SOME (Short «::»))
             [Con (SOME (Long «explorerProg» (Short «Op»)))
                [Con (SOME (Long «explorerProg» (Short «Intop»)))
                   [Con (SOME (Long «explorerProg» (Short «Smallnum»)))
                      [Con (SOME (Long «explorerProg» (Short «Smallsub»))) []]];
                 Con (SOME (Short «::»))
                   [App Opapp
                      [Var (Short «clos_to_bvl_mk_const»); App (Arith Add IntT) [Var (Short «v7»); Lit (IntLit 1)]];
                    Con (SOME (Short «::»))
                      [Con (SOME (Long «explorerProg» (Short «Op»)))
                         [Con (SOME (Long «explorerProg» (Short «Blockop»)))
                            [Con (SOME (Long «explorerProg» (Short «Elemat»))) [Lit (IntLit 1)]];
                          Con (SOME (Short «::»))
                            [Con (SOME (Long «explorerProg» (Short «Var_1»)))
                               [App (Arith Add IntT) [Var (Short «v7»); Lit (IntLit 1)]]; Con (SOME (Short «[]»)) []]];
                       Con (SOME (Short «[]»)) []]]]; Con (SOME (Short «[]»)) []];
           Con (SOME (Long «explorerProg» (Short «If_2»)))
             [Con (SOME (Long «explorerProg» (Short «Op»)))
                [Con (SOME (Long «explorerProg» (Short «Intop»)))
                   [Con (SOME (Long «explorerProg» (Short «Smallnum»)))
                      [Con (SOME (Long «explorerProg» (Short «Smallless»))) []]];
                 Con (SOME (Short «::»))
                   [App Opapp [Var (Short «clos_to_bvl_mk_const»); Lit (IntLit 0)];
                    Con (SOME (Short «::»))
                      [Con (SOME (Long «explorerProg» (Short «Var_1»))) [Lit (IntLit 0)]; Con (SOME (Short «[]»)) []]]];
              App Opapp
                [App Opapp
                   [Var (Short «bvl_jump_jump»);
                    Con (SOME (Long «explorerProg» (Short «Op»)))
                      [Con (SOME (Long «explorerProg» (Short «Blockop»)))
                         [Con (SOME (Long «explorerProg» (Short «Elemat»))) [Lit (IntLit 1)]];
                       Con (SOME (Short «::»))
                         [Con (SOME (Long «explorerProg» (Short «Var_1»)))
                            [App (Arith Add IntT) [Var (Short «v7»); Lit (IntLit 2)]]; Con (SOME (Short «[]»)) []]]];
                 App Opapp
                   [App Opapp
                      [Var (Long «List» (Short «genlist»));
                       Fun «v3»
                         (Con (SOME (Long «explorerProg» (Short «Let_1»)))
                            [Con (SOME (Short «::»))
                               [Con (SOME (Long «explorerProg» (Short «Call_2»)))
                                  [Var (Short «v3»); Con (SOME (Short «None»)) [];
                                   App ListAppend
                                     [App ListAppend
                                        [App Opapp
                                           [App Opapp
                                              [Var (Long «List» (Short «genlist»));
                                               Fun «v1»
                                                 (Con (SOME (Long «explorerProg» (Short «Var_1»)))
                                                    [Let (SOME «k»)
                                                       (App (Arith Sub IntT)
                                                          [App (Arith Add IntT)
                                                             [App (Arith Add IntT) [Var (Short «v1»); Lit (IntLit 2)];
                                                              Var (Short «v7»)]; Var (Short «v3»)])
                                                       (If
                                                          (App (Test (Compare Lt) IntT)
                                                             [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                                                          (Var (Short «k»)))])];
                                            App (Arith Add IntT) [Var (Short «v3»); Lit (IntLit 1)]];
                                         Con (SOME (Short «::»))
                                           [Con (SOME (Long «explorerProg» (Short «Var_1»)))
                                              [App (Arith Add IntT) [Var (Short «v7»); Lit (IntLit 3)]];
                                            Con (SOME (Short «[]»)) []]];
                                      Con (SOME (Short «::»))
                                        [Con (SOME (Long «explorerProg» (Short «Op»)))
                                           [Con (SOME (Long «explorerProg» (Short «Blockop»)))
                                              [Con (SOME (Long «explorerProg» (Short «Elemat»))) [Lit (IntLit 0)]];
                                            Con (SOME (Short «::»))
                                              [Con (SOME (Long «explorerProg» (Short «Var_1»)))
                                                 [App (Arith Add IntT) [Var (Short «v7»); Lit (IntLit 3)]];
                                               Con (SOME (Short «[]»)) []]]; Con (SOME (Short «[]»)) []]]];
                                Con (SOME (Short «[]»)) []];
                             App Opapp
                               [App Opapp
                                  [Var (Short «clos_to_bvl_mk_cl_call»);
                                   Con (SOME (Long «explorerProg» (Short «Var_1»))) [Lit (IntLit 0)]];
                                App Opapp
                                  [App Opapp
                                     [Var (Long «List» (Short «genlist»));
                                      Fun «v2»
                                        (Con (SOME (Long «explorerProg» (Short «Var_1»)))
                                           [App (Arith Add IntT) [Var (Short «v2»); Lit (IntLit 3)]])];
                                   Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v7»); Var (Short «v3»)])
                                     (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                        (Lit (IntLit 0)) (Var (Short «k»)))]]])]; Var (Short «v7»)]];
              App Opapp
                [App Opapp [Var (Long «from_bvlProg» (Short «bvl_mk_tick»)); Var (Short «v7»)];
                 Con (SOME (Long «explorerProg» (Short «If_2»)))
                   [Con (SOME (Long «explorerProg» (Short «Op»)))
                      [Con (SOME (Long «explorerProg» (Short «Blockop»)))
                         [Con (SOME (Long «explorerProg» (Short «Tageq»))) [Var (Short «backend_common_closure_tag»)]];
                       Con (SOME (Short «::»))
                         [Con (SOME (Long «explorerProg» (Short «Var_1»)))
                            [App (Arith Add IntT) [Var (Short «v7»); Lit (IntLit 2)]]; Con (SOME (Short «[]»)) []]];
                    Con (SOME (Long «explorerProg» (Short «Op»)))
                      [Con (SOME (Long «explorerProg» (Short «Blockop»)))
                         [Con (SOME (Long «explorerProg» (Short «Cons_1»)))
                            [Var (Short «backend_common_partial_app_tag»)]];
                       App Opapp
                         [Var (Long «List» (Short «rev»));
                          Con (SOME (Short «::»))
                            [App Opapp
                               [App Opapp
                                  [App Opapp [Var (Short «clos_to_bvl_partial_app_fn_location_code»); Var (Short «v6»)];
                                   Con (SOME (Long «explorerProg» (Short «Op»)))
                                     [Con (SOME (Long «explorerProg» (Short «Blockop»)))
                                        [Con (SOME (Long «explorerProg» (Short «Elemat»))) [Lit (IntLit 1)]];
                                      Con (SOME (Short «::»))
                                        [Con (SOME (Long «explorerProg» (Short «Var_1»)))
                                           [App (Arith Add IntT) [Var (Short «v7»); Lit (IntLit 2)]];
                                         Con (SOME (Short «[]»)) []]]];
                                App Opapp [Var (Short «clos_to_bvl_mk_const»); Var (Short «v7»)]];
                             Con (SOME (Short «::»))
                               [Con (SOME (Long «explorerProg» (Short «Var_1»))) [Lit (IntLit 0)];
                                Con (SOME (Short «::»))
                                  [Con (SOME (Long «explorerProg» (Short «Var_1»)))
                                     [App (Arith Add IntT) [Var (Short «v7»); Lit (IntLit 2)]];
                                   App Opapp
                                     [App Opapp
                                        [Var (Long «List» (Short «genlist»));
                                         Fun «v4»
                                           (Con (SOME (Long «explorerProg» (Short «Var_1»)))
                                              [App (Arith Add IntT) [Var (Short «v4»); Lit (IntLit 1)]])];
                                      App (Arith Add IntT) [Var (Short «v7»); Lit (IntLit 1)]]]]]]];
                    Con (SOME (Long «explorerProg» (Short «Let_1»)))
                      [Con (SOME (Short «::»))
                         [Con (SOME (Long «explorerProg» (Short «Op»)))
                            [Con (SOME (Long «explorerProg» (Short «Intop»)))
                               [Con (SOME (Long «explorerProg» (Short «Smallnum»)))
                                  [Con (SOME (Long «explorerProg» (Short «Smallsub»))) []]];
                             Con (SOME (Short «::»))
                               [App Opapp [Var (Short «clos_to_bvl_mk_const»); Lit (IntLit 3)];
                                Con (SOME (Short «::»))
                                  [Con (SOME (Long «explorerProg» (Short «Op»)))
                                     [Con (SOME (Long «explorerProg» (Short «Blockop»)))
                                        [Con (SOME (Long «explorerProg» (Short «Lengthblock»))) []];
                                      Con (SOME (Short «::»))
                                        [Con (SOME (Long «explorerProg» (Short «Var_1»)))
                                           [App (Arith Add IntT) [Var (Short «v7»); Lit (IntLit 2)]];
                                         Con (SOME (Short «[]»)) []]]; Con (SOME (Short «[]»)) []]]];
                          Con (SOME (Short «[]»)) []];
                       Con (SOME (Long «explorerProg» (Short «Op»)))
                         [Con (SOME (Long «explorerProg» (Short «Blockop»)))
                            [Con (SOME (Long «explorerProg» (Short «Consextend»)))
                               [Var (Short «backend_common_partial_app_tag»)]];
                          App Opapp
                            [Var (Long «List» (Short «rev»));
                             Con (SOME (Short «::»))
                               [Con (SOME (Long «explorerProg» (Short «Var_1»)))
                                  [App (Arith Add IntT) [Var (Short «v7»); Lit (IntLit 3)]];
                                Con (SOME (Short «::»))
                                  [App Opapp [Var (Short «clos_to_bvl_mk_const»); Lit (IntLit 3)];
                                   Con (SOME (Short «::»))
                                     [Con (SOME (Long «explorerProg» (Short «Var_1»))) [Lit (IntLit 0)];
                                      Con (SOME (Short «::»))
                                        [Con (SOME (Long «explorerProg» (Short «Op»)))
                                           [Con (SOME (Long «explorerProg» (Short «Intop»)))
                                              [Con (SOME (Long «explorerProg» (Short «Smallnum»)))
                                                 [Con (SOME (Long «explorerProg» (Short «Smalladd»))) []]];
                                            Con (SOME (Short «::»))
                                              [Con (SOME (Long «explorerProg» (Short «Var_1»))) [Lit (IntLit 0)];
                                               Con (SOME (Short «::»))
                                                 [App Opapp
                                                    [Var (Short «clos_to_bvl_mk_const»);
                                                     App (Arith Add IntT) [Var (Short «v7»); Lit (IntLit 4)]];
                                                  Con (SOME (Short «[]»)) []]]];
                                         Con (SOME (Short «::»))
                                           [App Opapp
                                              [App Opapp
                                                 [App Opapp
                                                    [Var (Short «clos_to_bvl_partial_app_fn_location_code»);
                                                     Var (Short «v6»)];
                                                  Con (SOME (Long «explorerProg» (Short «Op»)))
                                                    [Con (SOME (Long «explorerProg» (Short «Intop»)))
                                                       [Con (SOME (Long «explorerProg» (Short «Smallnum»)))
                                                          [Con (SOME (Long «explorerProg» (Short «Smalladd»))) []]];
                                                     Con (SOME (Short «::»))
                                                       [Con (SOME (Long «explorerProg» (Short «Var_1»)))
                                                          [Lit (IntLit 0)];
                                                        Con (SOME (Short «::»))
                                                          [Con (SOME (Long «explorerProg» (Short «Op»)))
                                                             [Con (SOME (Long «explorerProg» (Short «Intop»)))
                                                                [Con (SOME (Long «explorerProg» (Short «Smallnum»)))
                                                                   [Con (SOME (Long «explorerProg» (Short «Smalladd»)))
                                                                      []]];
                                                              Con (SOME (Short «::»))
                                                                [App Opapp
                                                                   [Var (Short «clos_to_bvl_mk_const»);
                                                                    App (Arith Add IntT)
                                                                      [Var (Short «v7»); Lit (IntLit 1)]];
                                                                 Con (SOME (Short «::»))
                                                                   [Con (SOME (Long «explorerProg» (Short «Var_1»)))
                                                                      [Lit (IntLit 1)]; Con (SOME (Short «[]»)) []]]];
                                                           Con (SOME (Short «[]»)) []]]]];
                                               Con (SOME (Long «explorerProg» (Short «Op»)))
                                                 [Con (SOME (Long «explorerProg» (Short «Intop»)))
                                                    [Con (SOME (Long «explorerProg» (Short «Smallnum»)))
                                                       [Con (SOME (Long «explorerProg» (Short «Smalladd»))) []]];
                                                  Con (SOME (Short «::»))
                                                    [Con (SOME (Long «explorerProg» (Short «Var_1»))) [Lit (IntLit 0)];
                                                     Con (SOME (Short «::»))
                                                       [App Opapp [Var (Short «clos_to_bvl_mk_const»); Var (Short «v7»)];
                                                        Con (SOME (Short «[]»)) []]]]];
                                            Con (SOME (Short «::»))
                                              [Con (SOME (Long «explorerProg» (Short «Var_1»))) [Lit (IntLit 1)];
                                               Con (SOME (Short «::»))
                                                 [Con (SOME (Long «explorerProg» (Short «Op»)))
                                                    [Con (SOME (Long «explorerProg» (Short «Blockop»)))
                                                       [Con (SOME (Long «explorerProg» (Short «Elemat»)))
                                                          [Lit (IntLit 2)]];
                                                     Con (SOME (Short «::»))
                                                       [Con (SOME (Long «explorerProg» (Short «Var_1»)))
                                                          [App (Arith Add IntT) [Var (Short «v7»); Lit (IntLit 3)]];
                                                        Con (SOME (Short «[]»)) []]];
                                                  App Opapp
                                                    [App Opapp
                                                       [Var (Long «List» (Short «genlist»));
                                                        Fun «v5»
                                                          (Con (SOME (Long «explorerProg» (Short «Var_1»)))
                                                             [App (Arith Add IntT) [Var (Short «v5»); Lit (IntLit 2)]])];
                                                     App (Arith Add IntT) [Var (Short «v7»); Lit (IntLit 1)]]]]]]]]]]]]]]]])) -/
def clos_to_bvl_generate_generic_app_v : v :=
  Closure (merge_env from_closProg_env_115 (merge_env from_bvlProg_env_167 init_env)) (implode (lit "v6"))
    (Fun (implode (lit "v7"))
      (Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_1")))))
        [Con (some («namespace».Short (implode (lit "::"))))
            [Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op")))))
                [Con
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Intop")))))
                    [Con
                        (some
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "Smallnum")))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Smallsub")))))
                            []]],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "clos_to_bvl_mk_const"))),
                          ast.App (Arith ast.Add IntT)
                            [Ident («namespace».Short (implode (lit "v7"))), Lit (IntLit (int_of_num 1))]],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Op")))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Blockop")))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "Elemat")))))
                                    [Lit (IntLit (int_of_num 1))]],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "Var_1")))))
                                    [ast.App (Arith ast.Add IntT)
                                        [Ident («namespace».Short (implode (lit "v7"))), Lit (IntLit (int_of_num 1))]],
                                  Con (some («namespace».Short (implode (lit "[]")))) []]],
                          Con (some («namespace».Short (implode (lit "[]")))) []]]],
              Con (some («namespace».Short (implode (lit "[]")))) []],
          Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "If_2")))))
            [Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op")))))
                [Con
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Intop")))))
                    [Con
                        (some
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "Smallnum")))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Smallless")))))
                            []]],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "clos_to_bvl_mk_const"))), Lit (IntLit (int_of_num 0))],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Var_1")))))
                            [Lit (IntLit (int_of_num 0))],
                          Con (some («namespace».Short (implode (lit "[]")))) []]]],
              ast.App Opapp
                [ast.App Opapp
                    [Ident («namespace».Short (implode (lit "bvl_jump_jump"))),
                      Con
                        (some
                          («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op")))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Blockop")))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Elemat")))))
                                [Lit (IntLit (int_of_num 1))]],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Var_1")))))
                                [ast.App (Arith ast.Add IntT)
                                    [Ident («namespace».Short (implode (lit "v7"))), Lit (IntLit (int_of_num 2))]],
                              Con (some («namespace».Short (implode (lit "[]")))) []]]],
                  ast.App Opapp
                    [ast.App Opapp
                        [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "genlist")))),
                          Fun (implode (lit "v3"))
                            (Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Let_1")))))
                              [Con (some («namespace».Short (implode (lit "::"))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Call_2")))))
                                      [Ident («namespace».Short (implode (lit "v3"))),
                                        Con (some («namespace».Short (implode (lit "None")))) [],
                                        ast.App ListAppend
                                          [ast.App ListAppend
                                              [ast.App Opapp
                                                  [ast.App Opapp
                                                      [Ident
                                                          («namespace».Long (implode (lit "List"))
                                                            («namespace».Short (implode (lit "genlist")))),
                                                        Fun (implode (lit "v1"))
                                                          (Con
                                                            (some
                                                              («namespace».Long (implode (lit "explorerProg"))
                                                                («namespace».Short (implode (lit "Var_1")))))
                                                            [ast.Let (some (implode (lit "k")))
                                                                (ast.App (Arith ast.Sub IntT)
                                                                  [ast.App (Arith ast.Add IntT)
                                                                      [ast.App (Arith ast.Add IntT)
                                                                          [Ident
                                                                              («namespace».Short (implode (lit "v1"))),
                                                                            Lit (IntLit (int_of_num 2))],
                                                                        Ident («namespace».Short (implode (lit "v7")))],
                                                                    Ident («namespace».Short (implode (lit "v3")))])
                                                                (ast.If
                                                                  (ast.App (Test (Compare Lt) IntT)
                                                                    [Ident («namespace».Short (implode (lit "k"))),
                                                                      Lit (IntLit (int_of_num 0))])
                                                                  (Lit (IntLit (int_of_num 0)))
                                                                  (Ident («namespace».Short (implode (lit "k")))))])],
                                                    ast.App (Arith ast.Add IntT)
                                                      [Ident («namespace».Short (implode (lit "v3"))),
                                                        Lit (IntLit (int_of_num 1))]],
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Con
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "Var_1")))))
                                                      [ast.App (Arith ast.Add IntT)
                                                          [Ident («namespace».Short (implode (lit "v7"))),
                                                            Lit (IntLit (int_of_num 3))]],
                                                    Con (some («namespace».Short (implode (lit "[]")))) []]],
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "explorerProg"))
                                                      («namespace».Short (implode (lit "Op")))))
                                                  [Con
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "Blockop")))))
                                                      [Con
                                                          (some
                                                            («namespace».Long (implode (lit "explorerProg"))
                                                              («namespace».Short (implode (lit "Elemat")))))
                                                          [Lit (IntLit (int_of_num 0))]],
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Con
                                                          (some
                                                            («namespace».Long (implode (lit "explorerProg"))
                                                              («namespace».Short (implode (lit "Var_1")))))
                                                          [ast.App (Arith ast.Add IntT)
                                                              [Ident («namespace».Short (implode (lit "v7"))),
                                                                Lit (IntLit (int_of_num 3))]],
                                                        Con (some («namespace».Short (implode (lit "[]")))) []]],
                                                Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                    Con (some («namespace».Short (implode (lit "[]")))) []],
                                ast.App Opapp
                                  [ast.App Opapp
                                      [Ident («namespace».Short (implode (lit "clos_to_bvl_mk_cl_call"))),
                                        Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Var_1")))))
                                          [Lit (IntLit (int_of_num 0))]],
                                    ast.App Opapp
                                      [ast.App Opapp
                                          [Ident
                                              («namespace».Long (implode (lit "List"))
                                                («namespace».Short (implode (lit "genlist")))),
                                            Fun (implode (lit "v2"))
                                              (Con
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "Var_1")))))
                                                [ast.App (Arith ast.Add IntT)
                                                    [Ident («namespace».Short (implode (lit "v2"))),
                                                      Lit (IntLit (int_of_num 3))]])],
                                        ast.Let (some (implode (lit "k")))
                                          (ast.App (Arith ast.Sub IntT)
                                            [Ident («namespace».Short (implode (lit "v7"))),
                                              Ident («namespace».Short (implode (lit "v3")))])
                                          (ast.If
                                            (ast.App (Test (Compare Lt) IntT)
                                              [Ident («namespace».Short (implode (lit "k"))),
                                                Lit (IntLit (int_of_num 0))])
                                            (Lit (IntLit (int_of_num 0)))
                                            (Ident («namespace».Short (implode (lit "k")))))]]])],
                      Ident («namespace».Short (implode (lit "v7")))]],
              ast.App Opapp
                [ast.App Opapp
                    [Ident
                        («namespace».Long (implode (lit "from_bvlProg"))
                          («namespace».Short (implode (lit "bvl_mk_tick")))),
                      Ident («namespace».Short (implode (lit "v7")))],
                  Con
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "If_2")))))
                    [Con
                        (some
                          («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op")))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Blockop")))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Tageq")))))
                                [Ident («namespace».Short (implode (lit "backend_common_closure_tag")))]],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Var_1")))))
                                [ast.App (Arith ast.Add IntT)
                                    [Ident («namespace».Short (implode (lit "v7"))), Lit (IntLit (int_of_num 2))]],
                              Con (some («namespace».Short (implode (lit "[]")))) []]],
                      Con
                        (some
                          («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op")))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Blockop")))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Cons_1")))))
                                [Ident («namespace».Short (implode (lit "backend_common_partial_app_tag")))]],
                          ast.App Opapp
                            [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "rev")))),
                              Con (some («namespace».Short (implode (lit "::"))))
                                [ast.App Opapp
                                    [ast.App Opapp
                                        [ast.App Opapp
                                            [Ident
                                                («namespace».Short
                                                  (implode (lit "clos_to_bvl_partial_app_fn_location_code"))),
                                              Ident («namespace».Short (implode (lit "v6")))],
                                          Con
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "Op")))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "Blockop")))))
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "explorerProg"))
                                                        («namespace».Short (implode (lit "Elemat")))))
                                                    [Lit (IntLit (int_of_num 1))]],
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "explorerProg"))
                                                        («namespace».Short (implode (lit "Var_1")))))
                                                    [ast.App (Arith ast.Add IntT)
                                                        [Ident («namespace».Short (implode (lit "v7"))),
                                                          Lit (IntLit (int_of_num 2))]],
                                                  Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                      ast.App Opapp
                                        [Ident («namespace».Short (implode (lit "clos_to_bvl_mk_const"))),
                                          Ident («namespace».Short (implode (lit "v7")))]],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "Var_1")))))
                                        [Lit (IntLit (int_of_num 0))],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "Var_1")))))
                                            [ast.App (Arith ast.Add IntT)
                                                [Ident («namespace».Short (implode (lit "v7"))),
                                                  Lit (IntLit (int_of_num 2))]],
                                          ast.App Opapp
                                            [ast.App Opapp
                                                [Ident
                                                    («namespace».Long (implode (lit "List"))
                                                      («namespace».Short (implode (lit "genlist")))),
                                                  Fun (implode (lit "v4"))
                                                    (Con
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "Var_1")))))
                                                      [ast.App (Arith ast.Add IntT)
                                                          [Ident («namespace».Short (implode (lit "v4"))),
                                                            Lit (IntLit (int_of_num 1))]])],
                                              ast.App (Arith ast.Add IntT)
                                                [Ident («namespace».Short (implode (lit "v7"))),
                                                  Lit (IntLit (int_of_num 1))]]]]]]],
                      Con
                        (some
                          («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_1")))))
                        [Con (some («namespace».Short (implode (lit "::"))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Op")))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "Intop")))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "Smallnum")))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "Smallsub")))))
                                            []]],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [ast.App Opapp
                                        [Ident («namespace».Short (implode (lit "clos_to_bvl_mk_const"))),
                                          Lit (IntLit (int_of_num 3))],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "Op")))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "Blockop")))))
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "explorerProg"))
                                                        («namespace».Short (implode (lit "Lengthblock")))))
                                                    []],
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "explorerProg"))
                                                        («namespace».Short (implode (lit "Var_1")))))
                                                    [ast.App (Arith ast.Add IntT)
                                                        [Ident («namespace».Short (implode (lit "v7"))),
                                                          Lit (IntLit (int_of_num 2))]],
                                                  Con (some («namespace».Short (implode (lit "[]")))) []]],
                                          Con (some («namespace».Short (implode (lit "[]")))) []]]],
                              Con (some («namespace».Short (implode (lit "[]")))) []],
                          Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Op")))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Blockop")))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "Consextend")))))
                                    [Ident («namespace».Short (implode (lit "backend_common_partial_app_tag")))]],
                              ast.App Opapp
                                [Ident
                                    («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "rev")))),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "Var_1")))))
                                        [ast.App (Arith ast.Add IntT)
                                            [Ident («namespace».Short (implode (lit "v7"))),
                                              Lit (IntLit (int_of_num 3))]],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [ast.App Opapp
                                            [Ident («namespace».Short (implode (lit "clos_to_bvl_mk_const"))),
                                              Lit (IntLit (int_of_num 3))],
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "Var_1")))))
                                                [Lit (IntLit (int_of_num 0))],
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "explorerProg"))
                                                        («namespace».Short (implode (lit "Op")))))
                                                    [Con
                                                        (some
                                                          («namespace».Long (implode (lit "explorerProg"))
                                                            («namespace».Short (implode (lit "Intop")))))
                                                        [Con
                                                            (some
                                                              («namespace».Long (implode (lit "explorerProg"))
                                                                («namespace».Short (implode (lit "Smallnum")))))
                                                            [Con
                                                                (some
                                                                  («namespace».Long (implode (lit "explorerProg"))
                                                                    («namespace».Short (implode (lit "Smalladd")))))
                                                                []]],
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [Con
                                                            (some
                                                              («namespace».Long (implode (lit "explorerProg"))
                                                                («namespace».Short (implode (lit "Var_1")))))
                                                            [Lit (IntLit (int_of_num 0))],
                                                          Con (some («namespace».Short (implode (lit "::"))))
                                                            [ast.App Opapp
                                                                [Ident
                                                                    («namespace».Short
                                                                      (implode (lit "clos_to_bvl_mk_const"))),
                                                                  ast.App (Arith ast.Add IntT)
                                                                    [Ident («namespace».Short (implode (lit "v7"))),
                                                                      Lit (IntLit (int_of_num 4))]],
                                                              Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [ast.App Opapp
                                                        [ast.App Opapp
                                                            [ast.App Opapp
                                                                [Ident
                                                                    («namespace».Short
                                                                      (implode
                                                                        (lit
                                                                          "clos_to_bvl_partial_app_fn_location_code"))),
                                                                  Ident («namespace».Short (implode (lit "v6")))],
                                                              Con
                                                                (some
                                                                  («namespace».Long (implode (lit "explorerProg"))
                                                                    («namespace».Short (implode (lit "Op")))))
                                                                [Con
                                                                    (some
                                                                      («namespace».Long (implode (lit "explorerProg"))
                                                                        («namespace».Short (implode (lit "Intop")))))
                                                                    [Con
                                                                        (some
                                                                          («namespace».Long
                                                                            (implode (lit "explorerProg"))
                                                                            («namespace».Short
                                                                              (implode (lit "Smallnum")))))
                                                                        [Con
                                                                            (some
                                                                              («namespace».Long
                                                                                (implode (lit "explorerProg"))
                                                                                («namespace».Short
                                                                                  (implode (lit "Smalladd")))))
                                                                            []]],
                                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                                    [Con
                                                                        (some
                                                                          («namespace».Long
                                                                            (implode (lit "explorerProg"))
                                                                            («namespace».Short
                                                                              (implode (lit "Var_1")))))
                                                                        [Lit (IntLit (int_of_num 0))],
                                                                      Con
                                                                        (some («namespace».Short (implode (lit "::"))))
                                                                        [Con
                                                                            (some
                                                                              («namespace».Long
                                                                                (implode (lit "explorerProg"))
                                                                                («namespace».Short
                                                                                  (implode (lit "Op")))))
                                                                            [Con
                                                                                (some
                                                                                  («namespace».Long
                                                                                    (implode (lit "explorerProg"))
                                                                                    («namespace».Short
                                                                                      (implode (lit "Intop")))))
                                                                                [Con
                                                                                    (some
                                                                                      («namespace».Long
                                                                                        (implode (lit "explorerProg"))
                                                                                        («namespace».Short
                                                                                          (implode (lit "Smallnum")))))
                                                                                    [Con
                                                                                        (some
                                                                                          («namespace».Long
                                                                                            (implode
                                                                                              (lit "explorerProg"))
                                                                                            («namespace».Short
                                                                                              (implode
                                                                                                (lit "Smalladd")))))
                                                                                        []]],
                                                                              Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "::"))))
                                                                                [ast.App Opapp
                                                                                    [Ident
                                                                                        («namespace».Short
                                                                                          (implode
                                                                                            (lit
                                                                                              "clos_to_bvl_mk_const"))),
                                                                                      ast.App (Arith ast.Add IntT)
                                                                                        [Ident
                                                                                            («namespace».Short
                                                                                              (implode (lit "v7"))),
                                                                                          Lit (IntLit (int_of_num 1))]],
                                                                                  Con
                                                                                    (some
                                                                                      («namespace».Short
                                                                                        (implode (lit "::"))))
                                                                                    [Con
                                                                                        (some
                                                                                          («namespace».Long
                                                                                            (implode
                                                                                              (lit "explorerProg"))
                                                                                            («namespace».Short
                                                                                              (implode (lit "Var_1")))))
                                                                                        [Lit (IntLit (int_of_num 1))],
                                                                                      Con
                                                                                        (some
                                                                                          («namespace».Short
                                                                                            (implode (lit "[]"))))
                                                                                        []]]],
                                                                          Con
                                                                            (some
                                                                              («namespace».Short (implode (lit "[]"))))
                                                                            []]]]],
                                                          Con
                                                            (some
                                                              («namespace».Long (implode (lit "explorerProg"))
                                                                («namespace».Short (implode (lit "Op")))))
                                                            [Con
                                                                (some
                                                                  («namespace».Long (implode (lit "explorerProg"))
                                                                    («namespace».Short (implode (lit "Intop")))))
                                                                [Con
                                                                    (some
                                                                      («namespace».Long (implode (lit "explorerProg"))
                                                                        («namespace».Short (implode (lit "Smallnum")))))
                                                                    [Con
                                                                        (some
                                                                          («namespace».Long
                                                                            (implode (lit "explorerProg"))
                                                                            («namespace».Short
                                                                              (implode (lit "Smalladd")))))
                                                                        []]],
                                                              Con (some («namespace».Short (implode (lit "::"))))
                                                                [Con
                                                                    (some
                                                                      («namespace».Long (implode (lit "explorerProg"))
                                                                        («namespace».Short (implode (lit "Var_1")))))
                                                                    [Lit (IntLit (int_of_num 0))],
                                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                                    [ast.App Opapp
                                                                        [Ident
                                                                            («namespace».Short
                                                                              (implode (lit "clos_to_bvl_mk_const"))),
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v7")))],
                                                                      Con
                                                                        (some («namespace».Short (implode (lit "[]"))))
                                                                        []]]]],
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [Con
                                                            (some
                                                              («namespace».Long (implode (lit "explorerProg"))
                                                                («namespace».Short (implode (lit "Var_1")))))
                                                            [Lit (IntLit (int_of_num 1))],
                                                          Con (some («namespace».Short (implode (lit "::"))))
                                                            [Con
                                                                (some
                                                                  («namespace».Long (implode (lit "explorerProg"))
                                                                    («namespace».Short (implode (lit "Op")))))
                                                                [Con
                                                                    (some
                                                                      («namespace».Long (implode (lit "explorerProg"))
                                                                        («namespace».Short (implode (lit "Blockop")))))
                                                                    [Con
                                                                        (some
                                                                          («namespace».Long
                                                                            (implode (lit "explorerProg"))
                                                                            («namespace».Short
                                                                              (implode (lit "Elemat")))))
                                                                        [Lit (IntLit (int_of_num 2))]],
                                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                                    [Con
                                                                        (some
                                                                          («namespace».Long
                                                                            (implode (lit "explorerProg"))
                                                                            («namespace».Short
                                                                              (implode (lit "Var_1")))))
                                                                        [ast.App (Arith ast.Add IntT)
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v7"))),
                                                                              Lit (IntLit (int_of_num 3))]],
                                                                      Con
                                                                        (some («namespace».Short (implode (lit "[]"))))
                                                                        []]],
                                                              ast.App Opapp
                                                                [ast.App Opapp
                                                                    [Ident
                                                                        («namespace».Long (implode (lit "List"))
                                                                          («namespace».Short
                                                                            (implode (lit "genlist")))),
                                                                      Fun (implode (lit "v5"))
                                                                        (Con
                                                                          (some
                                                                            («namespace».Long
                                                                              (implode (lit "explorerProg"))
                                                                              («namespace».Short
                                                                                (implode (lit "Var_1")))))
                                                                          [ast.App (Arith ast.Add IntT)
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v5"))),
                                                                                Lit (IntLit (int_of_num 2))]])],
                                                                  ast.App (Arith ast.Add IntT)
                                                                    [Ident («namespace».Short (implode (lit "v7"))),
                                                                      Lit (IntLit (int_of_num 1))]]]]]]]]]]]]]]]]))

/- HOL4: from_closProg_env_116 =
  write «clos_to_bvl_generate_generic_app» clos_to_bvl_generate_generic_app_v from_closProg_env_115 -/
def from_closProg_env_116 : sem_env v :=
  write (implode (lit "clos_to_bvl_generate_generic_app")) clos_to_bvl_generate_generic_app_v from_closProg_env_115

/- HOL4: clos_to_bvl_generate_partial_app_closure_fn_v =
  Closure (merge_env from_closProg_env_116 (merge_env from_bvlProg_env_167 init_env)) «v4»
    (Fun «v3»
       (Con (SOME (Long «explorerProg» (Short «Let_1»)))
          [Con (SOME (Short «::»))
             [Con (SOME (Long «explorerProg» (Short «Op»)))
                [Con (SOME (Long «explorerProg» (Short «Blockop»)))
                   [Con (SOME (Long «explorerProg» (Short «Elemat»))) [Lit (IntLit 2)]];
                 Con (SOME (Short «::»))
                   [Con (SOME (Long «explorerProg» (Short «Var_1»)))
                      [Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v4»); Var (Short «v3»)])
                         (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                            (Var (Short «k»)))]; Con (SOME (Short «[]»)) []]]; Con (SOME (Short «[]»)) []];
           Con (SOME (Long «explorerProg» (Short «Call_2»)))
             [Lit (IntLit 0); Con (SOME (Short «None»)) [];
              App ListAppend
                [App ListAppend
                   [App ListAppend
                      [App Opapp
                         [App Opapp
                            [Var (Long «List» (Short «genlist»));
                             Fun «v1»
                               (Con (SOME (Long «explorerProg» (Short «Var_1»)))
                                  [App (Arith Add IntT) [Var (Short «v1»); Lit (IntLit 1)]])];
                          Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v4»); Var (Short «v3»)])
                            (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                               (Var (Short «k»)))];
                       App Opapp
                         [App Opapp
                            [Var (Long «List» (Short «genlist»));
                             Fun «v2»
                               (Con (SOME (Long «explorerProg» (Short «Op»)))
                                  [Con (SOME (Long «explorerProg» (Short «Blockop»)))
                                     [Con (SOME (Long «explorerProg» (Short «Elemat»)))
                                        [App (Arith Add IntT) [Var (Short «v2»); Lit (IntLit 3)]]];
                                   Con (SOME (Short «::»))
                                     [Con (SOME (Long «explorerProg» (Short «Var_1»)))
                                        [App (Arith Add IntT)
                                           [Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v4»); Var (Short «v3»)])
                                              (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                                 (Lit (IntLit 0)) (Var (Short «k»))); Lit (IntLit 1)]];
                                      Con (SOME (Short «[]»)) []]])];
                          App (Arith Add IntT) [Var (Short «v3»); Lit (IntLit 1)]]];
                    Con (SOME (Short «::»))
                      [Con (SOME (Long «explorerProg» (Short «Var_1»))) [Lit (IntLit 0)]; Con (SOME (Short «[]»)) []]];
                 Con (SOME (Short «::»))
                   [Con (SOME (Long «explorerProg» (Short «Op»)))
                      [Con (SOME (Long «explorerProg» (Short «Blockop»)))
                         [Con (SOME (Long «explorerProg» (Short «Elemat»))) [Lit (IntLit 0)]];
                       Con (SOME (Short «::»))
                         [Con (SOME (Long «explorerProg» (Short «Var_1»))) [Lit (IntLit 0)]; Con (SOME (Short «[]»)) []]];
                    Con (SOME (Short «[]»)) []]]]])) -/
def clos_to_bvl_generate_partial_app_closure_fn_v : v :=
  Closure (merge_env from_closProg_env_116 (merge_env from_bvlProg_env_167 init_env)) (implode (lit "v4"))
    (Fun (implode (lit "v3"))
      (Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_1")))))
        [Con (some («namespace».Short (implode (lit "::"))))
            [Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op")))))
                [Con
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Blockop")))))
                    [Con
                        (some
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "Elemat")))))
                        [Lit (IntLit (int_of_num 2))]],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Con
                        (some
                          («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Var_1")))))
                        [ast.Let (some (implode (lit "k")))
                            (ast.App (Arith ast.Sub IntT)
                              [Ident («namespace».Short (implode (lit "v4"))),
                                Ident («namespace».Short (implode (lit "v3")))])
                            (ast.If
                              (ast.App (Test (Compare Lt) IntT)
                                [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                              (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k")))))],
                      Con (some («namespace».Short (implode (lit "[]")))) []]],
              Con (some («namespace».Short (implode (lit "[]")))) []],
          Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Call_2")))))
            [Lit (IntLit (int_of_num 0)), Con (some («namespace».Short (implode (lit "None")))) [],
              ast.App ListAppend
                [ast.App ListAppend
                    [ast.App ListAppend
                        [ast.App Opapp
                            [ast.App Opapp
                                [Ident
                                    («namespace».Long (implode (lit "List"))
                                      («namespace».Short (implode (lit "genlist")))),
                                  Fun (implode (lit "v1"))
                                    (Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Var_1")))))
                                      [ast.App (Arith ast.Add IntT)
                                          [Ident («namespace».Short (implode (lit "v1"))),
                                            Lit (IntLit (int_of_num 1))]])],
                              ast.Let (some (implode (lit "k")))
                                (ast.App (Arith ast.Sub IntT)
                                  [Ident («namespace».Short (implode (lit "v4"))),
                                    Ident («namespace».Short (implode (lit "v3")))])
                                (ast.If
                                  (ast.App (Test (Compare Lt) IntT)
                                    [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                                  (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k")))))],
                          ast.App Opapp
                            [ast.App Opapp
                                [Ident
                                    («namespace».Long (implode (lit "List"))
                                      («namespace».Short (implode (lit "genlist")))),
                                  Fun (implode (lit "v2"))
                                    (Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Op")))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Blockop")))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "Elemat")))))
                                              [ast.App (Arith ast.Add IntT)
                                                  [Ident («namespace».Short (implode (lit "v2"))),
                                                    Lit (IntLit (int_of_num 3))]]],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "Var_1")))))
                                              [ast.App (Arith ast.Add IntT)
                                                  [ast.Let (some (implode (lit "k")))
                                                      (ast.App (Arith ast.Sub IntT)
                                                        [Ident («namespace».Short (implode (lit "v4"))),
                                                          Ident («namespace».Short (implode (lit "v3")))])
                                                      (ast.If
                                                        (ast.App (Test (Compare Lt) IntT)
                                                          [Ident («namespace».Short (implode (lit "k"))),
                                                            Lit (IntLit (int_of_num 0))])
                                                        (Lit (IntLit (int_of_num 0)))
                                                        (Ident («namespace».Short (implode (lit "k"))))),
                                                    Lit (IntLit (int_of_num 1))]],
                                            Con (some («namespace».Short (implode (lit "[]")))) []]])],
                              ast.App (Arith ast.Add IntT)
                                [Ident («namespace».Short (implode (lit "v3"))), Lit (IntLit (int_of_num 1))]]],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Var_1")))))
                            [Lit (IntLit (int_of_num 0))],
                          Con (some («namespace».Short (implode (lit "[]")))) []]],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Con
                        (some
                          («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op")))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Blockop")))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Elemat")))))
                                [Lit (IntLit (int_of_num 0))]],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Var_1")))))
                                [Lit (IntLit (int_of_num 0))],
                              Con (some («namespace».Short (implode (lit "[]")))) []]],
                      Con (some («namespace».Short (implode (lit "[]")))) []]]]]))

/- HOL4: from_closProg_env_117 =
  write «clos_to_bvl_generate_partial_app_closure_fn» clos_to_bvl_generate_partial_app_closure_fn_v
    from_closProg_env_116 -/
def from_closProg_env_117 : sem_env v :=
  write (implode (lit "clos_to_bvl_generate_partial_app_closure_fn")) clos_to_bvl_generate_partial_app_closure_fn_v
    from_closProg_env_116

/- HOL4: clos_to_bvl_mk_label_v =
  Closure (merge_env from_closProg_env_117 (merge_env from_bvlProg_env_167 init_env)) «v1»
    (Con (SOME (Long «explorerProg» (Short «Op»)))
       [Con (SOME (Long «explorerProg» (Short «Label»))) [Var (Short «v1»)]; Con (SOME (Short «[]»)) []]) -/
def clos_to_bvl_mk_label_v : v :=
  Closure (merge_env from_closProg_env_117 (merge_env from_bvlProg_env_167 init_env)) (implode (lit "v1"))
    (Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op")))))
      [Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Label")))))
          [Ident («namespace».Short (implode (lit "v1")))],
        Con (some («namespace».Short (implode (lit "[]")))) []])

/- HOL4: from_closProg_env_118 = write «clos_to_bvl_mk_label» clos_to_bvl_mk_label_v from_closProg_env_117 -/
def from_closProg_env_118 : sem_env v :=
  write (implode (lit "clos_to_bvl_mk_label")) clos_to_bvl_mk_label_v from_closProg_env_117

/- HOL4: clos_to_bvl_recc_let_v =
  Closure (merge_env from_closProg_env_118 (merge_env from_bvlProg_env_167 init_env)) «v2»
    (Fun «v3»
       (Fun «v1»
          (Con (SOME (Long «explorerProg» (Short «Let_1»)))
             [Con (SOME (Short «::»))
                [Con (SOME (Long «explorerProg» (Short «Op»)))
                   [Con (SOME (Long «explorerProg» (Short «Blockop»)))
                      [Con (SOME (Long «explorerProg» (Short «Elemat»))) [Lit (IntLit 2)]];
                    Con (SOME (Short «::»))
                      [Con (SOME (Long «explorerProg» (Short «Var_1»))) [Lit (IntLit 0)]; Con (SOME (Short «[]»)) []]];
                 Con (SOME (Short «[]»)) []];
              Con (SOME (Long «explorerProg» (Short «Let_1»)))
                [Con (SOME (Short «::»))
                   [Con (SOME (Long «explorerProg» (Short «Op»)))
                      [Con (SOME (Long «explorerProg» (Short «Blockop»)))
                         [Con (SOME (Long «explorerProg» (Short «Cons_1»))) [Var (Short «backend_common_closure_tag»)]];
                       Con (SOME (Short «::»))
                         [Con (SOME (Long «explorerProg» (Short «Var_1»))) [Lit (IntLit 0)];
                          Con (SOME (Short «::»))
                            [App Opapp
                               [Var (Short «clos_to_bvl_mk_const»);
                                Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v3»); Lit (IntLit 1)])
                                  (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                                     (Var (Short «k»)))];
                             Con (SOME (Short «::»))
                               [App Opapp [Var (Short «clos_to_bvl_mk_label»); Var (Short «v2»)];
                                Con (SOME (Short «[]»)) []]]]]; Con (SOME (Short «[]»)) []];
                 Con (SOME (Long «explorerProg» (Short «Let_1»)))
                   [Con (SOME (Short «::»))
                      [Con (SOME (Long «explorerProg» (Short «Op»)))
                         [Con (SOME (Long «explorerProg» (Short «Memop»)))
                            [Con (SOME (Long «explorerProg» (Short «Update»))) []];
                          Con (SOME (Short «::»))
                            [Con (SOME (Long «explorerProg» (Short «Var_1»))) [Lit (IntLit 0)];
                             Con (SOME (Short «::»))
                               [App Opapp [Var (Short «clos_to_bvl_mk_const»); Var (Short «v1»)];
                                Con (SOME (Short «::»))
                                  [Con (SOME (Long «explorerProg» (Short «Var_1»))) [Lit (IntLit 1)];
                                   Con (SOME (Short «[]»)) []]]]]; Con (SOME (Short «[]»)) []];
                    Con (SOME (Long «explorerProg» (Short «Var_1»))) [Lit (IntLit 1)]]]]))) -/
def clos_to_bvl_recc_let_v : v :=
  Closure (merge_env from_closProg_env_118 (merge_env from_bvlProg_env_167 init_env)) (implode (lit "v2"))
    (Fun (implode (lit "v3"))
      (Fun (implode (lit "v1"))
        (Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_1")))))
          [Con (some («namespace».Short (implode (lit "::"))))
              [Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op")))))
                  [Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Blockop")))))
                      [Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Elemat")))))
                          [Lit (IntLit (int_of_num 2))]],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Var_1")))))
                          [Lit (IntLit (int_of_num 0))],
                        Con (some («namespace».Short (implode (lit "[]")))) []]],
                Con (some («namespace».Short (implode (lit "[]")))) []],
            Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_1")))))
              [Con (some («namespace».Short (implode (lit "::"))))
                  [Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op")))))
                      [Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Blockop")))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Cons_1")))))
                              [Ident («namespace».Short (implode (lit "backend_common_closure_tag")))]],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Var_1")))))
                              [Lit (IntLit (int_of_num 0))],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [ast.App Opapp
                                  [Ident («namespace».Short (implode (lit "clos_to_bvl_mk_const"))),
                                    ast.Let (some (implode (lit "k")))
                                      (ast.App (Arith ast.Sub IntT)
                                        [Ident («namespace».Short (implode (lit "v3"))), Lit (IntLit (int_of_num 1))])
                                      (ast.If
                                        (ast.App (Test (Compare Lt) IntT)
                                          [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                                        (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k")))))],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [ast.App Opapp
                                      [Ident («namespace».Short (implode (lit "clos_to_bvl_mk_label"))),
                                        Ident («namespace».Short (implode (lit "v2")))],
                                    Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                    Con (some («namespace».Short (implode (lit "[]")))) []],
                Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_1")))))
                  [Con (some («namespace».Short (implode (lit "::"))))
                      [Con
                          (some
                            («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op")))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Memop")))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Update")))))
                                  []],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Var_1")))))
                                  [Lit (IntLit (int_of_num 0))],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [ast.App Opapp
                                      [Ident («namespace».Short (implode (lit "clos_to_bvl_mk_const"))),
                                        Ident («namespace».Short (implode (lit "v1")))],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Var_1")))))
                                          [Lit (IntLit (int_of_num 1))],
                                        Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                        Con (some («namespace».Short (implode (lit "[]")))) []],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Var_1")))))
                      [Lit (IntLit (int_of_num 1))]]]])))

/- HOL4: from_closProg_env_119 = write «clos_to_bvl_recc_let» clos_to_bvl_recc_let_v from_closProg_env_118 -/
def from_closProg_env_119 : sem_env v :=
  write (implode (lit "clos_to_bvl_recc_let")) clos_to_bvl_recc_let_v from_closProg_env_118

/- HOL4: clos_to_bvl_recc_let0_v =
  Closure (merge_env from_closProg_env_119 (merge_env from_bvlProg_env_167 init_env)) «v2»
    (Fun «v3»
       (Fun «v1»
          (Con (SOME (Long «explorerProg» (Short «Let_1»)))
             [Con (SOME (Short «::»))
                [Con (SOME (Long «explorerProg» (Short «Op»)))
                   [Con (SOME (Long «explorerProg» (Short «Blockop»)))
                      [Con (SOME (Long «explorerProg» (Short «Cons_1»))) [Var (Short «backend_common_closure_tag»)]];
                    Con (SOME (Short «::»))
                      [Con (SOME (Long «explorerProg» (Short «Var_1»))) [Lit (IntLit 0)];
                       Con (SOME (Short «::»))
                         [App Opapp
                            [Var (Short «clos_to_bvl_mk_const»);
                             Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v3»); Lit (IntLit 1)])
                               (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                                  (Var (Short «k»)))];
                          Con (SOME (Short «::»))
                            [App Opapp [Var (Short «clos_to_bvl_mk_label»); Var (Short «v2»)];
                             Con (SOME (Short «[]»)) []]]]]; Con (SOME (Short «[]»)) []];
              Con (SOME (Long «explorerProg» (Short «Let_1»)))
                [Con (SOME (Short «::»))
                   [Con (SOME (Long «explorerProg» (Short «Op»)))
                      [Con (SOME (Long «explorerProg» (Short «Memop»)))
                         [Con (SOME (Long «explorerProg» (Short «Update»))) []];
                       Con (SOME (Short «::»))
                         [Con (SOME (Long «explorerProg» (Short «Var_1»))) [Lit (IntLit 0)];
                          Con (SOME (Short «::»))
                            [App Opapp [Var (Short «clos_to_bvl_mk_const»); Var (Short «v1»)];
                             Con (SOME (Short «::»))
                               [Con (SOME (Long «explorerProg» (Short «Var_1»))) [Lit (IntLit 1)];
                                Con (SOME (Short «[]»)) []]]]]; Con (SOME (Short «[]»)) []];
                 Con (SOME (Long «explorerProg» (Short «Var_1»))) [Lit (IntLit 1)]]]))) -/
def clos_to_bvl_recc_let0_v : v :=
  Closure (merge_env from_closProg_env_119 (merge_env from_bvlProg_env_167 init_env)) (implode (lit "v2"))
    (Fun (implode (lit "v3"))
      (Fun (implode (lit "v1"))
        (Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_1")))))
          [Con (some («namespace».Short (implode (lit "::"))))
              [Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op")))))
                  [Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Blockop")))))
                      [Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Cons_1")))))
                          [Ident («namespace».Short (implode (lit "backend_common_closure_tag")))]],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Var_1")))))
                          [Lit (IntLit (int_of_num 0))],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [ast.App Opapp
                              [Ident («namespace».Short (implode (lit "clos_to_bvl_mk_const"))),
                                ast.Let (some (implode (lit "k")))
                                  (ast.App (Arith ast.Sub IntT)
                                    [Ident («namespace».Short (implode (lit "v3"))), Lit (IntLit (int_of_num 1))])
                                  (ast.If
                                    (ast.App (Test (Compare Lt) IntT)
                                      [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                                    (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k")))))],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [ast.App Opapp
                                  [Ident («namespace».Short (implode (lit "clos_to_bvl_mk_label"))),
                                    Ident («namespace».Short (implode (lit "v2")))],
                                Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                Con (some («namespace».Short (implode (lit "[]")))) []],
            Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_1")))))
              [Con (some («namespace».Short (implode (lit "::"))))
                  [Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op")))))
                      [Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Memop")))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Update")))))
                              []],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Var_1")))))
                              [Lit (IntLit (int_of_num 0))],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [ast.App Opapp
                                  [Ident («namespace».Short (implode (lit "clos_to_bvl_mk_const"))),
                                    Ident («namespace».Short (implode (lit "v1")))],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Var_1")))))
                                      [Lit (IntLit (int_of_num 1))],
                                    Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                    Con (some («namespace».Short (implode (lit "[]")))) []],
                Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Var_1")))))
                  [Lit (IntLit (int_of_num 1))]]])))

/- HOL4: from_closProg_env_120 = write «clos_to_bvl_recc_let0» clos_to_bvl_recc_let0_v from_closProg_env_119 -/
def from_closProg_env_120 : sem_env v :=
  write (implode (lit "clos_to_bvl_recc_let0")) clos_to_bvl_recc_let0_v from_closProg_env_119

/- HOL4: clos_to_bvl_num_stubs_v =
  Closure (merge_env from_closProg_env_120 (merge_env from_bvlProg_env_167 init_env)) «v1»
    (App (Arith Add IntT)
       [App (Arith Add IntT)
          [App (Arith Add IntT)
             [Var (Short «v1»);
              App (Arith (Div RoundDown) IntT)
                [App (Arith Mul IntT)
                   [Var (Short «v1»);
                    Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v1»); Lit (IntLit 1)])
                      (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                         (Var (Short «k»)))]; Lit (IntLit 2)]]; Lit (IntLit 1)]; Lit (IntLit 1)]) -/
def clos_to_bvl_num_stubs_v : v :=
  Closure (merge_env from_closProg_env_120 (merge_env from_bvlProg_env_167 init_env)) (implode (lit "v1"))
    (ast.App (Arith ast.Add IntT)
      [ast.App (Arith ast.Add IntT)
          [ast.App (Arith ast.Add IntT)
              [Ident («namespace».Short (implode (lit "v1"))),
                ast.App (Arith (ast.Div RoundDown) IntT)
                  [ast.App (Arith ast.Mul IntT)
                      [Ident («namespace».Short (implode (lit "v1"))),
                        ast.Let (some (implode (lit "k")))
                          (ast.App (Arith ast.Sub IntT)
                            [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 1))])
                          (ast.If
                            (ast.App (Test (Compare Lt) IntT)
                              [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                            (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k")))))],
                    Lit (IntLit (int_of_num 2))]],
            Lit (IntLit (int_of_num 1))],
        Lit (IntLit (int_of_num 1))])

/- HOL4: from_closProg_env_121 = write «clos_to_bvl_num_stubs» clos_to_bvl_num_stubs_v from_closProg_env_120 -/
def from_closProg_env_121 : sem_env v :=
  write (implode (lit "clos_to_bvl_num_stubs")) clos_to_bvl_num_stubs_v from_closProg_env_120

/- HOL4: clos_to_bvl_free_let_v =
  Closure (merge_env from_closProg_env_121 (merge_env from_bvlProg_env_167 init_env)) «v2»
    (Fun «v3»
       (App Opapp
          [App Opapp
             [Var (Long «List» (Short «genlist»));
              Fun «v1»
                (Con (SOME (Long «explorerProg» (Short «Op»)))
                   [Con (SOME (Long «explorerProg» (Short «Blockop»)))
                      [Con (SOME (Long «explorerProg» (Short «Elemat»)))
                         [App (Arith Add IntT) [Var (Short «v1»); Lit (IntLit 2)]]];
                    Con (SOME (Short «::»)) [Var (Short «v2»); Con (SOME (Short «[]»)) []]])]; Var (Short «v3»)])) -/
def clos_to_bvl_free_let_v : v :=
  Closure (merge_env from_closProg_env_121 (merge_env from_bvlProg_env_167 init_env)) (implode (lit "v2"))
    (Fun (implode (lit "v3"))
      (ast.App Opapp
        [ast.App Opapp
            [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "genlist")))),
              Fun (implode (lit "v1"))
                (Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op")))))
                  [Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Blockop")))))
                      [Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Elemat")))))
                          [ast.App (Arith ast.Add IntT)
                              [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 2))]]],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Ident («namespace».Short (implode (lit "v2"))),
                        Con (some («namespace».Short (implode (lit "[]")))) []]])],
          Ident («namespace».Short (implode (lit "v3")))]))

/- HOL4: from_closProg_env_122 = write «clos_to_bvl_free_let» clos_to_bvl_free_let_v from_closProg_env_121 -/
def from_closProg_env_122 : sem_env v :=
  write (implode (lit "clos_to_bvl_free_let")) clos_to_bvl_free_let_v from_closProg_env_121

/- HOL4: clos_to_bvl_code_for_recc_case_v =
  Closure (merge_env from_closProg_env_122 (merge_env from_bvlProg_env_167 init_env)) «v4»
    (Fun «v5»
       (Fun «v3»
          (Con NONE
             [App (Arith Add IntT) [Var (Short «v5»); Lit (IntLit 1)];
              Con (SOME (Long «explorerProg» (Short «Let_1»)))
                [Con (SOME (Short «::»))
                   [Con (SOME (Long «explorerProg» (Short «Op»)))
                      [Con (SOME (Long «explorerProg» (Short «Blockop»)))
                         [Con (SOME (Long «explorerProg» (Short «Elemat»))) [Lit (IntLit 2)]];
                       Con (SOME (Short «::»))
                         [Con (SOME (Long «explorerProg» (Short «Var_1»))) [Var (Short «v5»)];
                          Con (SOME (Short «[]»)) []]]; Con (SOME (Short «[]»)) []];
                 Con (SOME (Long «explorerProg» (Short «Let_1»)))
                   [App ListAppend
                      [App Opapp
                         [App Opapp
                            [Var (Long «List» (Short «genlist»));
                             Fun «v1»
                               (Con (SOME (Long «explorerProg» (Short «Var_1»)))
                                  [App (Arith Add IntT) [Var (Short «v1»); Lit (IntLit 1)]])]; Var (Short «v5»)];
                       App Opapp
                         [App Opapp
                            [Var (Long «List» (Short «genlist»));
                             Fun «v2»
                               (Con (SOME (Long «explorerProg» (Short «Op»)))
                                  [Con (SOME (Long «explorerProg» (Short «Blockop»)))
                                     [Con (SOME (Long «explorerProg» (Short «Elemat»))) [Var (Short «v2»)]];
                                   Con (SOME (Short «::»))
                                     [Con (SOME (Long «explorerProg» (Short «Var_1»))) [Lit (IntLit 0)];
                                      Con (SOME (Short «[]»)) []]])]; Var (Short «v4»)]]; Var (Short «v3»)]]]))) -/
def clos_to_bvl_code_for_recc_case_v : v :=
  Closure (merge_env from_closProg_env_122 (merge_env from_bvlProg_env_167 init_env)) (implode (lit "v4"))
    (Fun (implode (lit "v5"))
      (Fun (implode (lit "v3"))
        (Con none
          [ast.App (Arith ast.Add IntT) [Ident («namespace».Short (implode (lit "v5"))), Lit (IntLit (int_of_num 1))],
            Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_1")))))
              [Con (some («namespace».Short (implode (lit "::"))))
                  [Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op")))))
                      [Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Blockop")))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Elemat")))))
                              [Lit (IntLit (int_of_num 2))]],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Var_1")))))
                              [Ident («namespace».Short (implode (lit "v5")))],
                            Con (some («namespace».Short (implode (lit "[]")))) []]],
                    Con (some («namespace».Short (implode (lit "[]")))) []],
                Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_1")))))
                  [ast.App ListAppend
                      [ast.App Opapp
                          [ast.App Opapp
                              [Ident
                                  («namespace».Long (implode (lit "List"))
                                    («namespace».Short (implode (lit "genlist")))),
                                Fun (implode (lit "v1"))
                                  (Con
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "Var_1")))))
                                    [ast.App (Arith ast.Add IntT)
                                        [Ident («namespace».Short (implode (lit "v1"))),
                                          Lit (IntLit (int_of_num 1))]])],
                            Ident («namespace».Short (implode (lit "v5")))],
                        ast.App Opapp
                          [ast.App Opapp
                              [Ident
                                  («namespace».Long (implode (lit "List"))
                                    («namespace».Short (implode (lit "genlist")))),
                                Fun (implode (lit "v2"))
                                  (Con
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "Op")))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "Blockop")))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "Elemat")))))
                                            [Ident («namespace».Short (implode (lit "v2")))]],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "Var_1")))))
                                            [Lit (IntLit (int_of_num 0))],
                                          Con (some («namespace».Short (implode (lit "[]")))) []]])],
                            Ident («namespace».Short (implode (lit "v4")))]],
                    Ident («namespace».Short (implode (lit "v3")))]]])))

/- HOL4: from_closProg_env_123 =
  write «clos_to_bvl_code_for_recc_case» clos_to_bvl_code_for_recc_case_v from_closProg_env_122 -/
def from_closProg_env_123 : sem_env v :=
  write (implode (lit "clos_to_bvl_code_for_recc_case")) clos_to_bvl_code_for_recc_case_v from_closProg_env_122

/- HOL4: clos_to_bvl_build_aux_v =
  Recclosure (merge_env from_closProg_env_123 (merge_env from_bvlProg_env_167 init_env))
    [(«clos_to_bvl_build_aux»,«v4»,
      Fun «v5»
        (Fun «v3»
           (Mat (Var (Short «v5»))
              [(Pcon (SOME (Short «[]»)) [],Con NONE [Var (Short «v4»); Var (Short «v3»)]);
               (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
                App Opapp
                  [App Opapp
                     [App Opapp
                        [Var (Short «clos_to_bvl_build_aux»); App (Arith Add IntT) [Var (Short «v4»); Lit (IntLit 2)]];
                      Var (Short «v1»)];
                   Con (SOME (Short «::»)) [Con NONE [Var (Short «v4»); Var (Short «v2»)]; Var (Short «v3»)]])])))]
    «clos_to_bvl_build_aux» -/
def clos_to_bvl_build_aux_v : v :=
  Recclosure (merge_env from_closProg_env_123 (merge_env from_bvlProg_env_167 init_env))
    [(implode (lit "clos_to_bvl_build_aux"), implode (lit "v4"),
        Fun (implode (lit "v5"))
          (Fun (implode (lit "v3"))
            (Mat (Ident («namespace».Short (implode (lit "v5"))))
              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                  Con none
                    [Ident («namespace».Short (implode (lit "v4"))), Ident («namespace».Short (implode (lit "v3")))]),
                (Pcon (some («namespace».Short (implode (lit "::"))))
                    [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                  ast.App Opapp
                    [ast.App Opapp
                        [ast.App Opapp
                            [Ident («namespace».Short (implode (lit "clos_to_bvl_build_aux"))),
                              ast.App (Arith ast.Add IntT)
                                [Ident («namespace».Short (implode (lit "v4"))), Lit (IntLit (int_of_num 2))]],
                          Ident («namespace».Short (implode (lit "v1")))],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Con none
                            [Ident («namespace».Short (implode (lit "v4"))),
                              Ident («namespace».Short (implode (lit "v2")))],
                          Ident («namespace».Short (implode (lit "v3")))]])])))]
    (implode (lit "clos_to_bvl_build_aux"))

/- HOL4: from_closProg_env_124 = write «clos_to_bvl_build_aux» clos_to_bvl_build_aux_v from_closProg_env_123 -/
def from_closProg_env_124 : sem_env v :=
  write (implode (lit "clos_to_bvl_build_aux")) clos_to_bvl_build_aux_v from_closProg_env_123

/- HOL4: clos_to_bvl_recc_lets_v =
  Recclosure (merge_env from_closProg_env_124 (merge_env from_bvlProg_env_167 init_env))
    [(«clos_to_bvl_recc_lets»,«v3»,
      Fun «v4»
        (Fun «v2»
           (Fun «v5»
              (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 0)]) (Var (Short «v5»))
                 (Let (SOME «v1») (App (Arith Sub IntT) [Var (Short «v2»); Lit (IntLit 1)])
                    (Con (SOME (Long «explorerProg» (Short «Let_1»)))
                       [Con (SOME (Short «::»))
                          [App Opapp
                             [App Opapp
                                [App Opapp
                                   [Var (Short «clos_to_bvl_recc_let»);
                                    App (Arith Add IntT)
                                      [Var (Short «v3»); App (Arith Mul IntT) [Lit (IntLit 2); Var (Short «v1»)]]];
                                 App Opapp [Var (Long «List» (Short «hd»)); Var (Short «v4»)]]; Var (Short «v1»)];
                           Con (SOME (Short «[]»)) []];
                        App Opapp
                          [App Opapp
                             [App Opapp
                                [App Opapp [Var (Short «clos_to_bvl_recc_lets»); Var (Short «v3»)];
                                 App Opapp [Var (Long «List» (Short «tl»)); Var (Short «v4»)]]; Var (Short «v1»)];
                           Var (Short «v5»)]]))))))] «clos_to_bvl_recc_lets» -/
def clos_to_bvl_recc_lets_v : v :=
  Recclosure (merge_env from_closProg_env_124 (merge_env from_bvlProg_env_167 init_env))
    [(implode (lit "clos_to_bvl_recc_lets"), implode (lit "v3"),
        Fun (implode (lit "v4"))
          (Fun (implode (lit "v2"))
            (Fun (implode (lit "v5"))
              (ast.If
                (ast.App (Test ast.Equal IntT)
                  [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 0))])
                (Ident («namespace».Short (implode (lit "v5"))))
                (ast.Let (some (implode (lit "v1")))
                  (ast.App (Arith ast.Sub IntT)
                    [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 1))])
                  (Con
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_1")))))
                    [Con (some («namespace».Short (implode (lit "::"))))
                        [ast.App Opapp
                            [ast.App Opapp
                                [ast.App Opapp
                                    [Ident («namespace».Short (implode (lit "clos_to_bvl_recc_let"))),
                                      ast.App (Arith ast.Add IntT)
                                        [Ident («namespace».Short (implode (lit "v3"))),
                                          ast.App (Arith ast.Mul IntT)
                                            [Lit (IntLit (int_of_num 2)),
                                              Ident («namespace».Short (implode (lit "v1")))]]],
                                  ast.App Opapp
                                    [Ident
                                        («namespace».Long (implode (lit "List"))
                                          («namespace».Short (implode (lit "hd")))),
                                      Ident («namespace».Short (implode (lit "v4")))]],
                              Ident («namespace».Short (implode (lit "v1")))],
                          Con (some («namespace».Short (implode (lit "[]")))) []],
                      ast.App Opapp
                        [ast.App Opapp
                            [ast.App Opapp
                                [ast.App Opapp
                                    [Ident («namespace».Short (implode (lit "clos_to_bvl_recc_lets"))),
                                      Ident («namespace».Short (implode (lit "v3")))],
                                  ast.App Opapp
                                    [Ident
                                        («namespace».Long (implode (lit "List"))
                                          («namespace».Short (implode (lit "tl")))),
                                      Ident («namespace».Short (implode (lit "v4")))]],
                              Ident («namespace».Short (implode (lit "v1")))],
                          Ident («namespace».Short (implode (lit "v5")))]]))))))]
    (implode (lit "clos_to_bvl_recc_lets"))

/- HOL4: from_closProg_env_125 = write «clos_to_bvl_recc_lets» clos_to_bvl_recc_lets_v from_closProg_env_124 -/
def from_closProg_env_125 : sem_env v :=
  write (implode (lit "clos_to_bvl_recc_lets")) clos_to_bvl_recc_lets_v from_closProg_env_124

/- HOL4: clos_to_bvl_build_recc_lets_v =
  Closure (merge_env from_closProg_env_125 (merge_env from_bvlProg_env_167 init_env)) «v5»
    (Fun «v6»
       (Fun «v4»
          (Fun «v3»
             (Fun «v2»
                (Con (SOME (Long «explorerProg» (Short «Let_1»)))
                   [Con (SOME (Short «::»))
                      [Con (SOME (Long «explorerProg» (Short «Let_1»)))
                         [Con (SOME (Short «::»))
                            [Con (SOME (Long «explorerProg» (Short «Op»)))
                               [Con (SOME (Long «explorerProg» (Short «Memop»)))
                                  [Con (SOME (Long «explorerProg» (Short «Ref»))) []];
                                App Opapp
                                  [Var (Long «List» (Short «rev»));
                                   App ListAppend
                                     [App Opapp
                                        [App Opapp
                                           [Var (Long «List» (Short «map»));
                                            App Opapp
                                              [Var (Short «const»);
                                               App Opapp [Var (Short «clos_to_bvl_mk_const»); Lit (IntLit 0)]]];
                                         Var (Short «v5»)];
                                      App Opapp
                                        [App Opapp
                                           [Var (Long «List» (Short «map»));
                                            Fun «v1»
                                              (Con (SOME (Long «explorerProg» (Short «Var_1»))) [Var (Short «v1»)])];
                                         Var (Short «v6»)]]]]; Con (SOME (Short «[]»)) []];
                          App Opapp
                            [App Opapp
                               [App Opapp
                                  [Var (Short «clos_to_bvl_recc_let0»);
                                   App (Arith Add IntT)
                                     [Var (Short «v4»);
                                      App (Arith Mul IntT)
                                        [Lit (IntLit 2); App (Arith Sub IntT) [Var (Short «v3»); Lit (IntLit 1)]]]];
                                App Opapp
                                  [Var (Long «List» (Short «hd»));
                                   App Opapp [Var (Long «List» (Short «rev»)); Var (Short «v5»)]]];
                             App (Arith Sub IntT) [Var (Short «v3»); Lit (IntLit 1)]]]; Con (SOME (Short «[]»)) []];
                    App Opapp
                      [App Opapp
                         [App Opapp
                            [App Opapp [Var (Short «clos_to_bvl_recc_lets»); Var (Short «v4»)];
                             App Opapp
                               [Var (Long «List» (Short «tl»));
                                App Opapp [Var (Long «List» (Short «rev»)); Var (Short «v5»)]]];
                          App (Arith Sub IntT) [Var (Short «v3»); Lit (IntLit 1)]]; Var (Short «v2»)]]))))) -/
def clos_to_bvl_build_recc_lets_v : v :=
  Closure (merge_env from_closProg_env_125 (merge_env from_bvlProg_env_167 init_env)) (implode (lit "v5"))
    (Fun (implode (lit "v6"))
      (Fun (implode (lit "v4"))
        (Fun (implode (lit "v3"))
          (Fun (implode (lit "v2"))
            (Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_1")))))
              [Con (some («namespace».Short (implode (lit "::"))))
                  [Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_1")))))
                      [Con (some («namespace».Short (implode (lit "::"))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Op")))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Memop")))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Ref")))))
                                      []],
                                ast.App Opapp
                                  [Ident
                                      («namespace».Long (implode (lit "List"))
                                        («namespace».Short (implode (lit "rev")))),
                                    ast.App ListAppend
                                      [ast.App Opapp
                                          [ast.App Opapp
                                              [Ident
                                                  («namespace».Long (implode (lit "List"))
                                                    («namespace».Short (implode (lit "map")))),
                                                ast.App Opapp
                                                  [Ident («namespace».Short (implode (lit "const"))),
                                                    ast.App Opapp
                                                      [Ident («namespace».Short (implode (lit "clos_to_bvl_mk_const"))),
                                                        Lit (IntLit (int_of_num 0))]]],
                                            Ident («namespace».Short (implode (lit "v5")))],
                                        ast.App Opapp
                                          [ast.App Opapp
                                              [Ident
                                                  («namespace».Long (implode (lit "List"))
                                                    («namespace».Short (implode (lit "map")))),
                                                Fun (implode (lit "v1"))
                                                  (Con
                                                    (some
                                                      («namespace».Long (implode (lit "explorerProg"))
                                                        («namespace».Short (implode (lit "Var_1")))))
                                                    [Ident («namespace».Short (implode (lit "v1")))])],
                                            Ident («namespace».Short (implode (lit "v6")))]]]],
                            Con (some («namespace».Short (implode (lit "[]")))) []],
                        ast.App Opapp
                          [ast.App Opapp
                              [ast.App Opapp
                                  [Ident («namespace».Short (implode (lit "clos_to_bvl_recc_let0"))),
                                    ast.App (Arith ast.Add IntT)
                                      [Ident («namespace».Short (implode (lit "v4"))),
                                        ast.App (Arith ast.Mul IntT)
                                          [Lit (IntLit (int_of_num 2)),
                                            ast.App (Arith ast.Sub IntT)
                                              [Ident («namespace».Short (implode (lit "v3"))),
                                                Lit (IntLit (int_of_num 1))]]]],
                                ast.App Opapp
                                  [Ident
                                      («namespace».Long (implode (lit "List"))
                                        («namespace».Short (implode (lit "hd")))),
                                    ast.App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "List"))
                                            («namespace».Short (implode (lit "rev")))),
                                        Ident («namespace».Short (implode (lit "v5")))]]],
                            ast.App (Arith ast.Sub IntT)
                              [Ident («namespace».Short (implode (lit "v3"))), Lit (IntLit (int_of_num 1))]]],
                    Con (some («namespace».Short (implode (lit "[]")))) []],
                ast.App Opapp
                  [ast.App Opapp
                      [ast.App Opapp
                          [ast.App Opapp
                              [Ident («namespace».Short (implode (lit "clos_to_bvl_recc_lets"))),
                                Ident («namespace».Short (implode (lit "v4")))],
                            ast.App Opapp
                              [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "tl")))),
                                ast.App Opapp
                                  [Ident
                                      («namespace».Long (implode (lit "List"))
                                        («namespace».Short (implode (lit "rev")))),
                                    Ident («namespace».Short (implode (lit "v5")))]]],
                        ast.App (Arith ast.Sub IntT)
                          [Ident («namespace».Short (implode (lit "v3"))), Lit (IntLit (int_of_num 1))]],
                    Ident («namespace».Short (implode (lit "v2")))]])))))

/- HOL4: from_closProg_env_126 = write «clos_to_bvl_build_recc_lets» clos_to_bvl_build_recc_lets_v from_closProg_env_125 -/
def from_closProg_env_126 : sem_env v :=
  write (implode (lit "clos_to_bvl_build_recc_lets")) clos_to_bvl_build_recc_lets_v from_closProg_env_125

/- HOL4: clos_to_bvl_compile_exps_v =
  Recclosure (merge_env from_closProg_env_126 (merge_env from_bvlProg_env_167 init_env))
    [(«clos_to_bvl_compile_exps»,«v132»,
      Fun «v133»
        (Fun «v134»
           (Mat (Var (Short «v133»))
              [(Pcon (SOME (Short «[]»)) [],Con NONE [Con (SOME (Short «[]»)) []; Var (Short «v134»)]);
               (Pcon (SOME (Short «::»)) [Pvar «v131»; Pvar «v130»],
                Mat (Var (Short «v130»))
                  [(Pcon (SOME (Short «[]»)) [],
                    Mat (Var (Short «v131»))
                      [(Pcon (SOME (Long «explorerProg» (Short «Var_3»))) [Pvar «v2»; Pvar «v1»],
                        Con NONE
                          [Con (SOME (Short «::»))
                             [Con (SOME (Long «explorerProg» (Short «Var_1»))) [Var (Short «v1»)];
                              Con (SOME (Short «[]»)) []]; Var (Short «v134»)]);
                       (Pcon (SOME (Long «explorerProg» (Short «If_4»)))
                          [Pvar «v15»; Pvar «v14»; Pvar «v13»; Pvar «v12»],
                        Let (SOME «v11»)
                          (App Opapp
                             [App Opapp
                                [App Opapp [Var (Short «clos_to_bvl_compile_exps»); Var (Short «v132»)];
                                 Con (SOME (Short «::»)) [Var (Short «v14»); Con (SOME (Short «[]»)) []]];
                              Var (Short «v134»)])
                          (Mat (Var (Short «v11»))
                             [(Pcon NONE [Pvar «v10»; Pvar «v9»],
                               Let (SOME «v8»)
                                 (App Opapp
                                    [App Opapp
                                       [App Opapp [Var (Short «clos_to_bvl_compile_exps»); Var (Short «v132»)];
                                        Con (SOME (Short «::»)) [Var (Short «v13»); Con (SOME (Short «[]»)) []]];
                                     Var (Short «v9»)])
                                 (Mat (Var (Short «v8»))
                                    [(Pcon NONE [Pvar «v7»; Pvar «v6»],
                                      Let (SOME «v5»)
                                        (App Opapp
                                           [App Opapp
                                              [App Opapp [Var (Short «clos_to_bvl_compile_exps»); Var (Short «v132»)];
                                               Con (SOME (Short «::»)) [Var (Short «v12»); Con (SOME (Short «[]»)) []]];
                                            Var (Short «v6»)])
                                        (Mat (Var (Short «v5»))
                                           [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                                             Con NONE
                                               [Con (SOME (Short «::»))
                                                  [Con (SOME (Long «explorerProg» (Short «If_2»)))
                                                     [App Opapp [Var (Long «List» (Short «hd»)); Var (Short «v10»)];
                                                      App Opapp [Var (Long «List» (Short «hd»)); Var (Short «v7»)];
                                                      App Opapp [Var (Long «List» (Short «hd»)); Var (Short «v4»)]];
                                                   Con (SOME (Short «[]»)) []]; Var (Short «v3»)])]))]))]));
                       (Pcon (SOME (Long «explorerProg» (Short «Let_3»))) [Pvar «v24»; Pvar «v23»; Pvar «v22»],
                        Let (SOME «v21»)
                          (App Opapp
                             [App Opapp
                                [App Opapp [Var (Short «clos_to_bvl_compile_exps»); Var (Short «v132»)];
                                 Var (Short «v23»)]; Var (Short «v134»)])
                          (Mat (Var (Short «v21»))
                             [(Pcon NONE [Pvar «v20»; Pvar «v19»],
                               Let (SOME «v18»)
                                 (App Opapp
                                    [App Opapp
                                       [App Opapp [Var (Short «clos_to_bvl_compile_exps»); Var (Short «v132»)];
                                        Con (SOME (Short «::»)) [Var (Short «v22»); Con (SOME (Short «[]»)) []]];
                                     Var (Short «v19»)])
                                 (Mat (Var (Short «v18»))
                                    [(Pcon NONE [Pvar «v17»; Pvar «v16»],
                                      Con NONE
                                        [Con (SOME (Short «::»))
                                           [Con (SOME (Long «explorerProg» (Short «Let_1»)))
                                              [Var (Short «v20»);
                                               App Opapp [Var (Long «List» (Short «hd»)); Var (Short «v17»)]];
                                            Con (SOME (Short «[]»)) []]; Var (Short «v16»)])]))]));
                       (Pcon (SOME (Long «explorerProg» (Short «Raise_4»))) [Pvar «v29»; Pvar «v28»],
                        Let (SOME «v27»)
                          (App Opapp
                             [App Opapp
                                [App Opapp [Var (Short «clos_to_bvl_compile_exps»); Var (Short «v132»)];
                                 Con (SOME (Short «::»)) [Var (Short «v28»); Con (SOME (Short «[]»)) []]];
                              Var (Short «v134»)])
                          (Mat (Var (Short «v27»))
                             [(Pcon NONE [Pvar «v26»; Pvar «v25»],
                               Con NONE
                                 [Con (SOME (Short «::»))
                                    [Con (SOME (Long «explorerProg» (Short «Raise_2»)))
                                       [App Opapp [Var (Long «List» (Short «hd»)); Var (Short «v26»)]];
                                     Con (SOME (Short «[]»)) []]; Var (Short «v25»)])]));
                       (Pcon (SOME (Long «explorerProg» (Short «Handle_2»))) [Pvar «v38»; Pvar «v37»; Pvar «v36»],
                        Let (SOME «v35»)
                          (App Opapp
                             [App Opapp
                                [App Opapp [Var (Short «clos_to_bvl_compile_exps»); Var (Short «v132»)];
                                 Con (SOME (Short «::»)) [Var (Short «v37»); Con (SOME (Short «[]»)) []]];
                              Var (Short «v134»)])
                          (Mat (Var (Short «v35»))
                             [(Pcon NONE [Pvar «v34»; Pvar «v33»],
                               Let (SOME «v32»)
                                 (App Opapp
                                    [App Opapp
                                       [App Opapp [Var (Short «clos_to_bvl_compile_exps»); Var (Short «v132»)];
                                        Con (SOME (Short «::»)) [Var (Short «v36»); Con (SOME (Short «[]»)) []]];
                                     Var (Short «v33»)])
                                 (Mat (Var (Short «v32»))
                                    [(Pcon NONE [Pvar «v31»; Pvar «v30»],
                                      Con NONE
                                        [Con (SOME (Short «::»))
                                           [Con (SOME (Long «explorerProg» (Short «Handle_1»)))
                                              [App Opapp [Var (Long «List» (Short «hd»)); Var (Short «v34»)];
                                               App Opapp [Var (Long «List» (Short «hd»)); Var (Short «v31»)]];
                                            Con (SOME (Short «[]»)) []]; Var (Short «v30»)])]))]));
                       (Pcon (SOME (Long «explorerProg» (Short «Tick_4»))) [Pvar «v43»; Pvar «v42»],
                        Let (SOME «v41»)
                          (App Opapp
                             [App Opapp
                                [App Opapp [Var (Short «clos_to_bvl_compile_exps»); Var (Short «v132»)];
                                 Con (SOME (Short «::»)) [Var (Short «v42»); Con (SOME (Short «[]»)) []]];
                              Var (Short «v134»)])
                          (Mat (Var (Short «v41»))
                             [(Pcon NONE [Pvar «v40»; Pvar «v39»],
                               Con NONE
                                 [Con (SOME (Short «::»))
                                    [Con (SOME (Long «explorerProg» (Short «Tick_2»)))
                                       [App Opapp [Var (Long «List» (Short «hd»)); Var (Short «v40»)]];
                                     Con (SOME (Short «[]»)) []]; Var (Short «v39»)])]));
                       (Pcon (SOME (Long «explorerProg» (Short «Call_4»)))
                          [Pvar «v50»; Pvar «v49»; Pvar «v48»; Pvar «v47»],
                        Let (SOME «v46»)
                          (App Opapp
                             [App Opapp
                                [App Opapp [Var (Short «clos_to_bvl_compile_exps»); Var (Short «v132»)];
                                 Var (Short «v47»)]; Var (Short «v134»)])
                          (Mat (Var (Short «v46»))
                             [(Pcon NONE [Pvar «v45»; Pvar «v44»],
                               Con NONE
                                 [Con (SOME (Short «::»))
                                    [Con (SOME (Long «explorerProg» (Short «Call_2»)))
                                       [Var (Short «v49»);
                                        Con (SOME (Short «Some»))
                                          [App (Arith Add IntT)
                                             [Var (Short «v48»);
                                              App Opapp [Var (Short «clos_to_bvl_num_stubs»); Var (Short «v132»)]]];
                                        Var (Short «v45»)]; Con (SOME (Short «[]»)) []]; Var (Short «v44»)])]));
                       (Pcon (SOME (Long «explorerProg» (Short «App_1»)))
                          [Pvar «v62»; Pvar «v61»; Pvar «v60»; Pvar «v59»],
                        Let (SOME «v58»)
                          (App Opapp
                             [App Opapp
                                [App Opapp [Var (Short «clos_to_bvl_compile_exps»); Var (Short «v132»)];
                                 Con (SOME (Short «::»)) [Var (Short «v60»); Con (SOME (Short «[]»)) []]];
                              Var (Short «v134»)])
                          (Mat (Var (Short «v58»))
                             [(Pcon NONE [Pvar «v57»; Pvar «v56»],
                               Let (SOME «v55»)
                                 (App Opapp
                                    [App Opapp
                                       [App Opapp [Var (Short «clos_to_bvl_compile_exps»); Var (Short «v132»)];
                                        Var (Short «v59»)]; Var (Short «v56»)])
                                 (Mat (Var (Short «v55»))
                                    [(Pcon NONE [Pvar «v54»; Pvar «v53»],
                                      Con NONE
                                        [Con (SOME (Short «::»))
                                           [Mat (Var (Short «v61»))
                                              [(Pcon (SOME (Short «None»)) [],
                                                Con (SOME (Long «explorerProg» (Short «Let_1»)))
                                                  [App ListAppend [Var (Short «v54»); Var (Short «v57»)];
                                                   App Opapp
                                                     [App Opapp
                                                        [Var (Short «clos_to_bvl_mk_cl_call»);
                                                         Con (SOME (Long «explorerProg» (Short «Var_1»)))
                                                           [App Opapp
                                                              [Var (Long «List» (Short «length»)); Var (Short «v54»)]]];
                                                      App Opapp
                                                        [App Opapp
                                                           [Var (Long «List» (Short «genlist»));
                                                            Fun «v51»
                                                              (Con (SOME (Long «explorerProg» (Short «Var_1»)))
                                                                 [Var (Short «v51»)])];
                                                         App Opapp
                                                           [Var (Long «List» (Short «length»)); Var (Short «v54»)]]]]);
                                               (Pcon (SOME (Short «Some»)) [Pvar «v52»],
                                                Con (SOME (Long «explorerProg» (Short «Call_2»)))
                                                  [Let (SOME «k»)
                                                     (App (Arith Sub IntT)
                                                        [App Opapp
                                                           [Var (Long «List» (Short «length»)); Var (Short «v54»)];
                                                         Lit (IntLit 1)])
                                                     (If
                                                        (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                                        (Lit (IntLit 0)) (Var (Short «k»)));
                                                   Con (SOME (Short «Some»))
                                                     [App (Arith Add IntT)
                                                        [Var (Short «v52»);
                                                         App Opapp
                                                           [Var (Short «clos_to_bvl_num_stubs»); Var (Short «v132»)]]];
                                                   App ListAppend [Var (Short «v54»); Var (Short «v57»)]])];
                                            Con (SOME (Short «[]»)) []]; Var (Short «v53»)])]))]));
                       (Pcon (SOME (Long «explorerProg» (Short «Fn»)))
                          [Pvar «v77»; Pvar «v76»; Pvar «v75»; Pvar «v74»; Pvar «v73»],
                        Let (SOME «v71»)
                          (Mat (Var (Short «v76»))
                             [(Pcon (SOME (Short «None»)) [],Lit (IntLit 0));
                              (Pcon (SOME (Short «Some»)) [Pvar «v72»],Var (Short «v72»))])
                          (Let (SOME «v69»)
                             (Mat (Var (Short «v75»))
                                [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «[]»)) []);
                                 (Pcon (SOME (Short «Some»)) [Pvar «v70»],Var (Short «v70»))])
                             (Let (SOME «v68»)
                                (App Opapp
                                   [App Opapp
                                      [App Opapp [Var (Short «clos_to_bvl_compile_exps»); Var (Short «v132»)];
                                       Con (SOME (Short «::»)) [Var (Short «v73»); Con (SOME (Short «[]»)) []]];
                                    Var (Short «v134»)])
                                (Mat (Var (Short «v68»))
                                   [(Pcon NONE [Pvar «v67»; Pvar «v66»],
                                     Let (SOME «v64»)
                                       (Con (SOME (Long «explorerProg» (Short «Let_1»)))
                                          [App ListAppend
                                             [App Opapp
                                                [App Opapp
                                                   [Var (Long «List» (Short «genlist»));
                                                    Fun «v65»
                                                      (Con (SOME (Long «explorerProg» (Short «Var_1»)))
                                                         [Var (Short «v65»)])]; Var (Short «v74»)];
                                              App Opapp
                                                [App Opapp
                                                   [Var (Short «clos_to_bvl_free_let»);
                                                    Con (SOME (Long «explorerProg» (Short «Var_1»))) [Var (Short «v74»)]];
                                                 App Opapp [Var (Long «List» (Short «length»)); Var (Short «v69»)]]];
                                           App Opapp [Var (Long «List» (Short «hd»)); Var (Short «v67»)]])
                                       (Con NONE
                                          [Con (SOME (Short «::»))
                                             [Con (SOME (Long «explorerProg» (Short «Op»)))
                                                [Con (SOME (Long «explorerProg» (Short «Blockop»)))
                                                   [Con (SOME (Long «explorerProg» (Short «Cons_1»)))
                                                      [Var (Short «backend_common_closure_tag»)]];
                                                 App Opapp
                                                   [Var (Long «List» (Short «rev»));
                                                    Con (SOME (Short «::»))
                                                      [App Opapp
                                                         [Var (Short «clos_to_bvl_mk_label»);
                                                          App (Arith Add IntT)
                                                            [Var (Short «v71»);
                                                             App Opapp
                                                               [Var (Short «clos_to_bvl_num_stubs»); Var (Short «v132»)]]];
                                                       Con (SOME (Short «::»))
                                                         [App Opapp
                                                            [Var (Short «clos_to_bvl_mk_const»);
                                                             Let (SOME «k»)
                                                               (App (Arith Sub IntT) [Var (Short «v74»); Lit (IntLit 1)])
                                                               (If
                                                                  (App (Test (Compare Lt) IntT)
                                                                     [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                                                                  (Var (Short «k»)))];
                                                          App Opapp
                                                            [App Opapp
                                                               [Var (Long «List» (Short «map»));
                                                                Fun «v63»
                                                                  (Con (SOME (Long «explorerProg» (Short «Var_1»)))
                                                                     [Var (Short «v63»)])]; Var (Short «v69»)]]]]];
                                              Con (SOME (Short «[]»)) []];
                                           Con (SOME (Short «::»))
                                             [Con NONE
                                                [App (Arith Add IntT)
                                                   [Var (Short «v71»);
                                                    App Opapp [Var (Short «clos_to_bvl_num_stubs»); Var (Short «v132»)]];
                                                 Con NONE
                                                   [App (Arith Add IntT) [Var (Short «v74»); Lit (IntLit 1)];
                                                    Var (Short «v64»)]]; Var (Short «v66»)]]))]))));
                       (Pcon (SOME (Long «explorerProg» (Short «Letrec_1»)))
                          [Pvar «v115»; Pvar «v114»; Pvar «v113»; Pvar «v112»; Pvar «v111»],
                        Let (SOME «v109»)
                          (Mat (Var (Short «v114»))
                             [(Pcon (SOME (Short «None»)) [],Lit (IntLit 0));
                              (Pcon (SOME (Short «Some»)) [Pvar «v110»],Var (Short «v110»))])
                          (Let (SOME «v107»)
                             (Mat (Var (Short «v113»))
                                [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «[]»)) []);
                                 (Pcon (SOME (Short «Some»)) [Pvar «v108»],Var (Short «v108»))])
                             (Mat (Var (Short «v112»))
                                [(Pcon (SOME (Short «[]»)) [],
                                  App Opapp
                                    [App Opapp
                                       [App Opapp [Var (Short «clos_to_bvl_compile_exps»); Var (Short «v132»)];
                                        Con (SOME (Short «::»)) [Var (Short «v111»); Con (SOME (Short «[]»)) []]];
                                     Var (Short «v134»)]);
                                 (Pcon (SOME (Short «::»)) [Pvar «v106»; Pvar «v105»],
                                  Mat (Var (Short «v105»))
                                    [(Pcon (SOME (Short «[]»)) [],
                                      Mat (Var (Short «v106»))
                                        [(Pcon NONE [Pvar «v89»; Pvar «v88»],
                                          Let (SOME «v87»)
                                            (App Opapp
                                               [App Opapp
                                                  [App Opapp
                                                     [Var (Short «clos_to_bvl_compile_exps»); Var (Short «v132»)];
                                                   Con (SOME (Short «::»))
                                                     [Var (Short «v88»); Con (SOME (Short «[]»)) []]];
                                                Var (Short «v134»)])
                                            (Mat (Var (Short «v87»))
                                               [(Pcon NONE [Pvar «v86»; Pvar «v85»],
                                                 Let (SOME «v83»)
                                                   (Con (SOME (Long «explorerProg» (Short «Let_1»)))
                                                      [App ListAppend
                                                         [App ListAppend
                                                            [App Opapp
                                                               [App Opapp
                                                                  [Var (Long «List» (Short «genlist»));
                                                                   Fun «v84»
                                                                     (Con (SOME (Long «explorerProg» (Short «Var_1»)))
                                                                        [Var (Short «v84»)])]; Var (Short «v89»)];
                                                             Con (SOME (Short «::»))
                                                               [Con (SOME (Long «explorerProg» (Short «Var_1»)))
                                                                  [Var (Short «v89»)]; Con (SOME (Short «[]»)) []]];
                                                          App Opapp
                                                            [App Opapp
                                                               [Var (Short «clos_to_bvl_free_let»);
                                                                Con (SOME (Long «explorerProg» (Short «Var_1»)))
                                                                  [Var (Short «v89»)]];
                                                             App Opapp
                                                               [Var (Long «List» (Short «length»)); Var (Short «v107»)]]];
                                                       App Opapp [Var (Long «List» (Short «hd»)); Var (Short «v86»)]])
                                                   (Let (SOME «v82»)
                                                      (App Opapp
                                                         [App Opapp
                                                            [App Opapp
                                                               [Var (Short «clos_to_bvl_compile_exps»);
                                                                Var (Short «v132»)];
                                                             Con (SOME (Short «::»))
                                                               [Var (Short «v111»); Con (SOME (Short «[]»)) []]];
                                                          Con (SOME (Short «::»))
                                                            [Con NONE
                                                               [App (Arith Add IntT)
                                                                  [Var (Short «v109»);
                                                                   App Opapp
                                                                     [Var (Short «clos_to_bvl_num_stubs»);
                                                                      Var (Short «v132»)]];
                                                                Con NONE
                                                                  [App (Arith Add IntT)
                                                                     [Var (Short «v89»); Lit (IntLit 1)];
                                                                   Var (Short «v83»)]]; Var (Short «v85»)]])
                                                      (Mat (Var (Short «v82»))
                                                         [(Pcon NONE [Pvar «v81»; Pvar «v80»],
                                                           Let (SOME «v78»)
                                                             (Con (SOME (Long «explorerProg» (Short «Op»)))
                                                                [Con (SOME (Long «explorerProg» (Short «Blockop»)))
                                                                   [Con (SOME (Long «explorerProg» (Short «Cons_1»)))
                                                                      [Var (Short «backend_common_closure_tag»)]];
                                                                 App Opapp
                                                                   [Var (Long «List» (Short «rev»));
                                                                    Con (SOME (Short «::»))
                                                                      [App Opapp
                                                                         [Var (Short «clos_to_bvl_mk_label»);
                                                                          App (Arith Add IntT)
                                                                            [Var (Short «v109»);
                                                                             App Opapp
                                                                               [Var (Short «clos_to_bvl_num_stubs»);
                                                                                Var (Short «v132»)]]];
                                                                       Con (SOME (Short «::»))
                                                                         [App Opapp
                                                                            [Var (Short «clos_to_bvl_mk_const»);
                                                                             Let (SOME «k»)
                                                                               (App (Arith Sub IntT)
                                                                                  [Var (Short «v89»); Lit (IntLit 1)])
                                                                               (If
                                                                                  (App (Test (Compare Lt) IntT)
                                                                                     [Var (Short «k»); Lit (IntLit 0)])
                                                                                  (Lit (IntLit 0)) (Var (Short «k»)))];
                                                                          App Opapp
                                                                            [App Opapp
                                                                               [Var (Long «List» (Short «map»));
                                                                                Fun «v79»
                                                                                  (Con
                                                                                     (SOME
                                                                                        (Long «explorerProg»
                                                                                           (Short «Var_1»)))
                                                                                     [Var (Short «v79»)])];
                                                                             Var (Short «v107»)]]]]])
                                                             (Con NONE
                                                                [Con (SOME (Short «::»))
                                                                   [Con (SOME (Long «explorerProg» (Short «Let_1»)))
                                                                      [Con (SOME (Short «::»))
                                                                         [Var (Short «v78»); Con (SOME (Short «[]»)) []];
                                                                       App Opapp
                                                                         [Var (Long «List» (Short «hd»));
                                                                          Var (Short «v81»)]];
                                                                    Con (SOME (Short «[]»)) []]; Var (Short «v80»)]))])))]))]);
                                     (Pcon (SOME (Short «::»)) [Pvar «v104»; Pvar «v103»],
                                      Let (SOME «v102»)
                                        (App Opapp [Var (Long «List» (Short «length»)); Var (Short «v112»)])
                                        (Let (SOME «v101»)
                                           (App (Arith Add IntT)
                                              [Var (Short «v102»);
                                               App Opapp [Var (Long «List» (Short «length»)); Var (Short «v107»)]])
                                           (Let (SOME «v100»)
                                              (App Opapp
                                                 [App Opapp
                                                    [App Opapp
                                                       [Var (Short «clos_to_bvl_compile_exps»); Var (Short «v132»)];
                                                     App Opapp
                                                       [App Opapp [Var (Long «List» (Short «map»)); Var (Short «snd»)];
                                                        Var (Short «v112»)]]; Var (Short «v134»)])
                                              (Mat (Var (Short «v100»))
                                                 [(Pcon NONE [Pvar «v99»; Pvar «v98»],
                                                   Let (SOME «v97»)
                                                     (App Opapp
                                                        [App Opapp
                                                           [App Opapp
                                                              [Var (Long «from_bvlProg» (Short «list_map2_2»));
                                                               App Opapp
                                                                 [Var (Short «clos_to_bvl_code_for_recc_case»);
                                                                  Var (Short «v101»)]];
                                                            App Opapp
                                                              [App Opapp
                                                                 [Var (Long «List» (Short «map»)); Var (Short «fst»)];
                                                               Var (Short «v112»)]]; Var (Short «v99»)])
                                                     (Let (SOME «v96»)
                                                        (App Opapp
                                                           [App Opapp
                                                              [App Opapp
                                                                 [Var (Short «clos_to_bvl_build_aux»);
                                                                  App (Arith Add IntT)
                                                                    [Var (Short «v109»);
                                                                     App Opapp
                                                                       [Var (Short «clos_to_bvl_num_stubs»);
                                                                        Var (Short «v132»)]]]; Var (Short «v97»)];
                                                            Var (Short «v98»)])
                                                        (Mat (Var (Short «v96»))
                                                           [(Pcon NONE [Pvar «v95»; Pvar «v94»],
                                                             Let (SOME «v93»)
                                                               (App Opapp
                                                                  [App Opapp
                                                                     [App Opapp
                                                                        [Var (Short «clos_to_bvl_compile_exps»);
                                                                         Var (Short «v132»)];
                                                                      Con (SOME (Short «::»))
                                                                        [Var (Short «v111»); Con (SOME (Short «[]»)) []]];
                                                                   Var (Short «v94»)])
                                                               (Mat (Var (Short «v93»))
                                                                  [(Pcon NONE [Pvar «v92»; Pvar «v91»],
                                                                    Let (SOME «v90»)
                                                                      (App Opapp
                                                                         [App Opapp
                                                                            [App Opapp
                                                                               [App Opapp
                                                                                  [App Opapp
                                                                                     [Var
                                                                                        (Short
                                                                                           «clos_to_bvl_build_recc_lets»);
                                                                                      App Opapp
                                                                                        [App Opapp
                                                                                           [Var
                                                                                              (Long «List» (Short «map»));
                                                                                            Var (Short «fst»)];
                                                                                         Var (Short «v112»)]];
                                                                                   Var (Short «v107»)];
                                                                                App (Arith Add IntT)
                                                                                  [Var (Short «v109»);
                                                                                   App Opapp
                                                                                     [Var
                                                                                        (Short «clos_to_bvl_num_stubs»);
                                                                                      Var (Short «v132»)]]];
                                                                             Var (Short «v102»)];
                                                                          App Opapp
                                                                            [Var (Long «List» (Short «hd»));
                                                                             Var (Short «v92»)]])
                                                                      (Con NONE
                                                                         [Con (SOME (Short «::»))
                                                                            [Var (Short «v90»);
                                                                             Con (SOME (Short «[]»)) []];
                                                                          Var (Short «v91»)]))]))])))]))))])])));
                       (Pcon (SOME (Long «explorerProg» (Short «Op_2»))) [Pvar «v121»; Pvar «v120»; Pvar «v119»],
                        Let (SOME «v118»)
                          (App Opapp
                             [App Opapp
                                [App Opapp [Var (Short «clos_to_bvl_compile_exps»); Var (Short «v132»)];
                                 Var (Short «v119»)]; Var (Short «v134»)])
                          (Mat (Var (Short «v118»))
                             [(Pcon NONE [Pvar «v117»; Pvar «v116»],
                               Con NONE
                                 [Con (SOME (Short «::»))
                                    [If
                                       (App Equality
                                          [Var (Short «v120»); Con (SOME (Long «explorerProg» (Short «Install»))) []])
                                       (Con (SOME (Long «explorerProg» (Short «Call_2»)))
                                          [Lit (IntLit 0); Con (SOME (Short «None»)) [];
                                           Con (SOME (Short «::»))
                                             [Con (SOME (Long «explorerProg» (Short «Op»)))
                                                [Con (SOME (Long «explorerProg» (Short «Install»))) [];
                                                 Var (Short «v117»)]; Con (SOME (Short «[]»)) []]])
                                       (If
                                          (App Equality
                                             [Var (Short «v120»);
                                              Con (SOME (Long «explorerProg» (Short «Thunkop»)))
                                                [Con (SOME (Long «Ast» (Short «Forcethunk»))) []]])
                                          (Con (SOME (Long «explorerProg» (Short «Let_1»)))
                                             [Var (Short «v117»);
                                              Con (SOME (Long «explorerProg» (Short «Force_1»)))
                                                [Let (SOME «k»)
                                                   (App (Arith Sub IntT)
                                                      [App Opapp
                                                         [Var (Short «clos_to_bvl_num_stubs»); Var (Short «v132»)];
                                                       Lit (IntLit 2)])
                                                   (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                                      (Lit (IntLit 0)) (Var (Short «k»))); Lit (IntLit 0)]])
                                          (Con (SOME (Long «explorerProg» (Short «Op»)))
                                             [App Opapp [Var (Short «clos_to_bvl_compile_op»); Var (Short «v120»)];
                                              Var (Short «v117»)])); Con (SOME (Short «[]»)) []]; Var (Short «v116»)])]))]);
                   (Pcon (SOME (Short «::»)) [Pvar «v129»; Pvar «v128»],
                    Let (SOME «v127»)
                      (App Opapp
                         [App Opapp
                            [App Opapp [Var (Short «clos_to_bvl_compile_exps»); Var (Short «v132»)];
                             Con (SOME (Short «::»)) [Var (Short «v131»); Con (SOME (Short «[]»)) []]];
                          Var (Short «v134»)])
                      (Mat (Var (Short «v127»))
                         [(Pcon NONE [Pvar «v126»; Pvar «v125»],
                           Let (SOME «v124»)
                             (App Opapp
                                [App Opapp
                                   [App Opapp [Var (Short «clos_to_bvl_compile_exps»); Var (Short «v132»)];
                                    Con (SOME (Short «::»)) [Var (Short «v129»); Var (Short «v128»)]];
                                 Var (Short «v125»)])
                             (Mat (Var (Short «v124»))
                                [(Pcon NONE [Pvar «v123»; Pvar «v122»],
                                  Con NONE [App ListAppend [Var (Short «v126»); Var (Short «v123»)]; Var (Short «v122»)])]))]))])])))]
    «clos_to_bvl_compile_exps» -/
def clos_to_bvl_compile_exps_v : v :=
  Recclosure (merge_env from_closProg_env_126 (merge_env from_bvlProg_env_167 init_env))
    [(implode (lit "clos_to_bvl_compile_exps"), implode (lit "v132"),
        Fun (implode (lit "v133"))
          (Fun (implode (lit "v134"))
            (Mat (Ident («namespace».Short (implode (lit "v133"))))
              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                  Con none
                    [Con (some («namespace».Short (implode (lit "[]")))) [],
                      Ident («namespace».Short (implode (lit "v134")))]),
                (Pcon (some («namespace».Short (implode (lit "::"))))
                    [Pvar (implode (lit "v131")), Pvar (implode (lit "v130"))],
                  Mat (Ident («namespace».Short (implode (lit "v130"))))
                    [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                        Mat (Ident («namespace».Short (implode (lit "v131"))))
                          [(Pcon
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Var_3")))))
                                [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                              Con none
                                [Con (some («namespace».Short (implode (lit "::"))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "Var_1")))))
                                        [Ident («namespace».Short (implode (lit "v1")))],
                                      Con (some («namespace».Short (implode (lit "[]")))) []],
                                  Ident («namespace».Short (implode (lit "v134")))]),
                            (Pcon
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "If_4")))))
                                [Pvar (implode (lit "v15")), Pvar (implode (lit "v14")), Pvar (implode (lit "v13")),
                                  Pvar (implode (lit "v12"))],
                              ast.Let (some (implode (lit "v11")))
                                (ast.App Opapp
                                  [ast.App Opapp
                                      [ast.App Opapp
                                          [Ident («namespace».Short (implode (lit "clos_to_bvl_compile_exps"))),
                                            Ident («namespace».Short (implode (lit "v132")))],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Ident («namespace».Short (implode (lit "v14"))),
                                            Con (some («namespace».Short (implode (lit "[]")))) []]],
                                    Ident («namespace».Short (implode (lit "v134")))])
                                (Mat (Ident («namespace».Short (implode (lit "v11"))))
                                  [(Pcon none [Pvar (implode (lit "v10")), Pvar (implode (lit "v9"))],
                                      ast.Let (some (implode (lit "v8")))
                                        (ast.App Opapp
                                          [ast.App Opapp
                                              [ast.App Opapp
                                                  [Ident («namespace».Short (implode (lit "clos_to_bvl_compile_exps"))),
                                                    Ident («namespace».Short (implode (lit "v132")))],
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Ident («namespace».Short (implode (lit "v13"))),
                                                    Con (some («namespace».Short (implode (lit "[]")))) []]],
                                            Ident («namespace».Short (implode (lit "v9")))])
                                        (Mat (Ident («namespace».Short (implode (lit "v8"))))
                                          [(Pcon none [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
                                              ast.Let (some (implode (lit "v5")))
                                                (ast.App Opapp
                                                  [ast.App Opapp
                                                      [ast.App Opapp
                                                          [Ident
                                                              («namespace».Short
                                                                (implode (lit "clos_to_bvl_compile_exps"))),
                                                            Ident («namespace».Short (implode (lit "v132")))],
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [Ident («namespace».Short (implode (lit "v12"))),
                                                            Con (some («namespace».Short (implode (lit "[]")))) []]],
                                                    Ident («namespace».Short (implode (lit "v6")))])
                                                (Mat (Ident («namespace».Short (implode (lit "v5"))))
                                                  [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                                                      Con none
                                                        [Con (some («namespace».Short (implode (lit "::"))))
                                                            [Con
                                                                (some
                                                                  («namespace».Long (implode (lit "explorerProg"))
                                                                    («namespace».Short (implode (lit "If_2")))))
                                                                [ast.App Opapp
                                                                    [Ident
                                                                        («namespace».Long (implode (lit "List"))
                                                                          («namespace».Short (implode (lit "hd")))),
                                                                      Ident («namespace».Short (implode (lit "v10")))],
                                                                  ast.App Opapp
                                                                    [Ident
                                                                        («namespace».Long (implode (lit "List"))
                                                                          («namespace».Short (implode (lit "hd")))),
                                                                      Ident («namespace».Short (implode (lit "v7")))],
                                                                  ast.App Opapp
                                                                    [Ident
                                                                        («namespace».Long (implode (lit "List"))
                                                                          («namespace».Short (implode (lit "hd")))),
                                                                      Ident («namespace».Short (implode (lit "v4")))]],
                                                              Con (some («namespace».Short (implode (lit "[]")))) []],
                                                          Ident («namespace».Short (implode (lit "v3")))])]))]))])),
                            (Pcon
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Let_3")))))
                                [Pvar (implode (lit "v24")), Pvar (implode (lit "v23")), Pvar (implode (lit "v22"))],
                              ast.Let (some (implode (lit "v21")))
                                (ast.App Opapp
                                  [ast.App Opapp
                                      [ast.App Opapp
                                          [Ident («namespace».Short (implode (lit "clos_to_bvl_compile_exps"))),
                                            Ident («namespace».Short (implode (lit "v132")))],
                                        Ident («namespace».Short (implode (lit "v23")))],
                                    Ident («namespace».Short (implode (lit "v134")))])
                                (Mat (Ident («namespace».Short (implode (lit "v21"))))
                                  [(Pcon none [Pvar (implode (lit "v20")), Pvar (implode (lit "v19"))],
                                      ast.Let (some (implode (lit "v18")))
                                        (ast.App Opapp
                                          [ast.App Opapp
                                              [ast.App Opapp
                                                  [Ident («namespace».Short (implode (lit "clos_to_bvl_compile_exps"))),
                                                    Ident («namespace».Short (implode (lit "v132")))],
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Ident («namespace».Short (implode (lit "v22"))),
                                                    Con (some («namespace».Short (implode (lit "[]")))) []]],
                                            Ident («namespace».Short (implode (lit "v19")))])
                                        (Mat (Ident («namespace».Short (implode (lit "v18"))))
                                          [(Pcon none [Pvar (implode (lit "v17")), Pvar (implode (lit "v16"))],
                                              Con none
                                                [Con (some («namespace».Short (implode (lit "::"))))
                                                    [Con
                                                        (some
                                                          («namespace».Long (implode (lit "explorerProg"))
                                                            («namespace».Short (implode (lit "Let_1")))))
                                                        [Ident («namespace».Short (implode (lit "v20"))),
                                                          ast.App Opapp
                                                            [Ident
                                                                («namespace».Long (implode (lit "List"))
                                                                  («namespace».Short (implode (lit "hd")))),
                                                              Ident («namespace».Short (implode (lit "v17")))]],
                                                      Con (some («namespace».Short (implode (lit "[]")))) []],
                                                  Ident («namespace».Short (implode (lit "v16")))])]))])),
                            (Pcon
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Raise_4")))))
                                [Pvar (implode (lit "v29")), Pvar (implode (lit "v28"))],
                              ast.Let (some (implode (lit "v27")))
                                (ast.App Opapp
                                  [ast.App Opapp
                                      [ast.App Opapp
                                          [Ident («namespace».Short (implode (lit "clos_to_bvl_compile_exps"))),
                                            Ident («namespace».Short (implode (lit "v132")))],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Ident («namespace».Short (implode (lit "v28"))),
                                            Con (some («namespace».Short (implode (lit "[]")))) []]],
                                    Ident («namespace».Short (implode (lit "v134")))])
                                (Mat (Ident («namespace».Short (implode (lit "v27"))))
                                  [(Pcon none [Pvar (implode (lit "v26")), Pvar (implode (lit "v25"))],
                                      Con none
                                        [Con (some («namespace».Short (implode (lit "::"))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "Raise_2")))))
                                                [ast.App Opapp
                                                    [Ident
                                                        («namespace».Long (implode (lit "List"))
                                                          («namespace».Short (implode (lit "hd")))),
                                                      Ident («namespace».Short (implode (lit "v26")))]],
                                              Con (some («namespace».Short (implode (lit "[]")))) []],
                                          Ident («namespace».Short (implode (lit "v25")))])])),
                            (Pcon
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Handle_2")))))
                                [Pvar (implode (lit "v38")), Pvar (implode (lit "v37")), Pvar (implode (lit "v36"))],
                              ast.Let (some (implode (lit "v35")))
                                (ast.App Opapp
                                  [ast.App Opapp
                                      [ast.App Opapp
                                          [Ident («namespace».Short (implode (lit "clos_to_bvl_compile_exps"))),
                                            Ident («namespace».Short (implode (lit "v132")))],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Ident («namespace».Short (implode (lit "v37"))),
                                            Con (some («namespace».Short (implode (lit "[]")))) []]],
                                    Ident («namespace».Short (implode (lit "v134")))])
                                (Mat (Ident («namespace».Short (implode (lit "v35"))))
                                  [(Pcon none [Pvar (implode (lit "v34")), Pvar (implode (lit "v33"))],
                                      ast.Let (some (implode (lit "v32")))
                                        (ast.App Opapp
                                          [ast.App Opapp
                                              [ast.App Opapp
                                                  [Ident («namespace».Short (implode (lit "clos_to_bvl_compile_exps"))),
                                                    Ident («namespace».Short (implode (lit "v132")))],
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Ident («namespace».Short (implode (lit "v36"))),
                                                    Con (some («namespace».Short (implode (lit "[]")))) []]],
                                            Ident («namespace».Short (implode (lit "v33")))])
                                        (Mat (Ident («namespace».Short (implode (lit "v32"))))
                                          [(Pcon none [Pvar (implode (lit "v31")), Pvar (implode (lit "v30"))],
                                              Con none
                                                [Con (some («namespace».Short (implode (lit "::"))))
                                                    [Con
                                                        (some
                                                          («namespace».Long (implode (lit "explorerProg"))
                                                            («namespace».Short (implode (lit "Handle_1")))))
                                                        [ast.App Opapp
                                                            [Ident
                                                                («namespace».Long (implode (lit "List"))
                                                                  («namespace».Short (implode (lit "hd")))),
                                                              Ident («namespace».Short (implode (lit "v34")))],
                                                          ast.App Opapp
                                                            [Ident
                                                                («namespace».Long (implode (lit "List"))
                                                                  («namespace».Short (implode (lit "hd")))),
                                                              Ident («namespace».Short (implode (lit "v31")))]],
                                                      Con (some («namespace».Short (implode (lit "[]")))) []],
                                                  Ident («namespace».Short (implode (lit "v30")))])]))])),
                            (Pcon
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Tick_4")))))
                                [Pvar (implode (lit "v43")), Pvar (implode (lit "v42"))],
                              ast.Let (some (implode (lit "v41")))
                                (ast.App Opapp
                                  [ast.App Opapp
                                      [ast.App Opapp
                                          [Ident («namespace».Short (implode (lit "clos_to_bvl_compile_exps"))),
                                            Ident («namespace».Short (implode (lit "v132")))],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Ident («namespace».Short (implode (lit "v42"))),
                                            Con (some («namespace».Short (implode (lit "[]")))) []]],
                                    Ident («namespace».Short (implode (lit "v134")))])
                                (Mat (Ident («namespace».Short (implode (lit "v41"))))
                                  [(Pcon none [Pvar (implode (lit "v40")), Pvar (implode (lit "v39"))],
                                      Con none
                                        [Con (some («namespace».Short (implode (lit "::"))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "Tick_2")))))
                                                [ast.App Opapp
                                                    [Ident
                                                        («namespace».Long (implode (lit "List"))
                                                          («namespace».Short (implode (lit "hd")))),
                                                      Ident («namespace».Short (implode (lit "v40")))]],
                                              Con (some («namespace».Short (implode (lit "[]")))) []],
                                          Ident («namespace».Short (implode (lit "v39")))])])),
                            (Pcon
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Call_4")))))
                                [Pvar (implode (lit "v50")), Pvar (implode (lit "v49")), Pvar (implode (lit "v48")),
                                  Pvar (implode (lit "v47"))],
                              ast.Let (some (implode (lit "v46")))
                                (ast.App Opapp
                                  [ast.App Opapp
                                      [ast.App Opapp
                                          [Ident («namespace».Short (implode (lit "clos_to_bvl_compile_exps"))),
                                            Ident («namespace».Short (implode (lit "v132")))],
                                        Ident («namespace».Short (implode (lit "v47")))],
                                    Ident («namespace».Short (implode (lit "v134")))])
                                (Mat (Ident («namespace».Short (implode (lit "v46"))))
                                  [(Pcon none [Pvar (implode (lit "v45")), Pvar (implode (lit "v44"))],
                                      Con none
                                        [Con (some («namespace».Short (implode (lit "::"))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "Call_2")))))
                                                [Ident («namespace».Short (implode (lit "v49"))),
                                                  Con (some («namespace».Short (implode (lit "Some"))))
                                                    [ast.App (Arith ast.Add IntT)
                                                        [Ident («namespace».Short (implode (lit "v48"))),
                                                          ast.App Opapp
                                                            [Ident
                                                                («namespace».Short
                                                                  (implode (lit "clos_to_bvl_num_stubs"))),
                                                              Ident («namespace».Short (implode (lit "v132")))]]],
                                                  Ident («namespace».Short (implode (lit "v45")))],
                                              Con (some («namespace».Short (implode (lit "[]")))) []],
                                          Ident («namespace».Short (implode (lit "v44")))])])),
                            (Pcon
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "App_1")))))
                                [Pvar (implode (lit "v62")), Pvar (implode (lit "v61")), Pvar (implode (lit "v60")),
                                  Pvar (implode (lit "v59"))],
                              ast.Let (some (implode (lit "v58")))
                                (ast.App Opapp
                                  [ast.App Opapp
                                      [ast.App Opapp
                                          [Ident («namespace».Short (implode (lit "clos_to_bvl_compile_exps"))),
                                            Ident («namespace».Short (implode (lit "v132")))],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Ident («namespace».Short (implode (lit "v60"))),
                                            Con (some («namespace».Short (implode (lit "[]")))) []]],
                                    Ident («namespace».Short (implode (lit "v134")))])
                                (Mat (Ident («namespace».Short (implode (lit "v58"))))
                                  [(Pcon none [Pvar (implode (lit "v57")), Pvar (implode (lit "v56"))],
                                      ast.Let (some (implode (lit "v55")))
                                        (ast.App Opapp
                                          [ast.App Opapp
                                              [ast.App Opapp
                                                  [Ident («namespace».Short (implode (lit "clos_to_bvl_compile_exps"))),
                                                    Ident («namespace».Short (implode (lit "v132")))],
                                                Ident («namespace».Short (implode (lit "v59")))],
                                            Ident («namespace».Short (implode (lit "v56")))])
                                        (Mat (Ident («namespace».Short (implode (lit "v55"))))
                                          [(Pcon none [Pvar (implode (lit "v54")), Pvar (implode (lit "v53"))],
                                              Con none
                                                [Con (some («namespace».Short (implode (lit "::"))))
                                                    [Mat (Ident («namespace».Short (implode (lit "v61"))))
                                                        [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                                            Con
                                                              (some
                                                                («namespace».Long (implode (lit "explorerProg"))
                                                                  («namespace».Short (implode (lit "Let_1")))))
                                                              [ast.App ListAppend
                                                                  [Ident («namespace».Short (implode (lit "v54"))),
                                                                    Ident («namespace».Short (implode (lit "v57")))],
                                                                ast.App Opapp
                                                                  [ast.App Opapp
                                                                      [Ident
                                                                          («namespace».Short
                                                                            (implode (lit "clos_to_bvl_mk_cl_call"))),
                                                                        Con
                                                                          (some
                                                                            («namespace».Long
                                                                              (implode (lit "explorerProg"))
                                                                              («namespace».Short
                                                                                (implode (lit "Var_1")))))
                                                                          [ast.App Opapp
                                                                              [Ident
                                                                                  («namespace».Long
                                                                                    (implode (lit "List"))
                                                                                    («namespace».Short
                                                                                      (implode (lit "length")))),
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v54")))]]],
                                                                    ast.App Opapp
                                                                      [ast.App Opapp
                                                                          [Ident
                                                                              («namespace».Long (implode (lit "List"))
                                                                                («namespace».Short
                                                                                  (implode (lit "genlist")))),
                                                                            Fun (implode (lit "v51"))
                                                                              (Con
                                                                                (some
                                                                                  («namespace».Long
                                                                                    (implode (lit "explorerProg"))
                                                                                    («namespace».Short
                                                                                      (implode (lit "Var_1")))))
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v51")))])],
                                                                        ast.App Opapp
                                                                          [Ident
                                                                              («namespace».Long (implode (lit "List"))
                                                                                («namespace».Short
                                                                                  (implode (lit "length")))),
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v54")))]]]]),
                                                          (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                              [Pvar (implode (lit "v52"))],
                                                            Con
                                                              (some
                                                                («namespace».Long (implode (lit "explorerProg"))
                                                                  («namespace».Short (implode (lit "Call_2")))))
                                                              [ast.Let (some (implode (lit "k")))
                                                                  (ast.App (Arith ast.Sub IntT)
                                                                    [ast.App Opapp
                                                                        [Ident
                                                                            («namespace».Long (implode (lit "List"))
                                                                              («namespace».Short
                                                                                (implode (lit "length")))),
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v54")))],
                                                                      Lit (IntLit (int_of_num 1))])
                                                                  (ast.If
                                                                    (ast.App (Test (Compare Lt) IntT)
                                                                      [Ident («namespace».Short (implode (lit "k"))),
                                                                        Lit (IntLit (int_of_num 0))])
                                                                    (Lit (IntLit (int_of_num 0)))
                                                                    (Ident («namespace».Short (implode (lit "k"))))),
                                                                Con (some («namespace».Short (implode (lit "Some"))))
                                                                  [ast.App (Arith ast.Add IntT)
                                                                      [Ident («namespace».Short (implode (lit "v52"))),
                                                                        ast.App Opapp
                                                                          [Ident
                                                                              («namespace».Short
                                                                                (implode
                                                                                  (lit "clos_to_bvl_num_stubs"))),
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v132")))]]],
                                                                ast.App ListAppend
                                                                  [Ident («namespace».Short (implode (lit "v54"))),
                                                                    Ident («namespace».Short (implode (lit "v57")))]])],
                                                      Con (some («namespace».Short (implode (lit "[]")))) []],
                                                  Ident («namespace».Short (implode (lit "v53")))])]))])),
                            (Pcon
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Fn")))))
                                [Pvar (implode (lit "v77")), Pvar (implode (lit "v76")), Pvar (implode (lit "v75")),
                                  Pvar (implode (lit "v74")), Pvar (implode (lit "v73"))],
                              ast.Let (some (implode (lit "v71")))
                                (Mat (Ident («namespace».Short (implode (lit "v76"))))
                                  [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                      Lit (IntLit (int_of_num 0))),
                                    (Pcon (some («namespace».Short (implode (lit "Some"))))
                                        [Pvar (implode (lit "v72"))],
                                      Ident («namespace».Short (implode (lit "v72"))))])
                                (ast.Let (some (implode (lit "v69")))
                                  (Mat (Ident («namespace».Short (implode (lit "v75"))))
                                    [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                        Con (some («namespace».Short (implode (lit "[]")))) []),
                                      (Pcon (some («namespace».Short (implode (lit "Some"))))
                                          [Pvar (implode (lit "v70"))],
                                        Ident («namespace».Short (implode (lit "v70"))))])
                                  (ast.Let (some (implode (lit "v68")))
                                    (ast.App Opapp
                                      [ast.App Opapp
                                          [ast.App Opapp
                                              [Ident («namespace».Short (implode (lit "clos_to_bvl_compile_exps"))),
                                                Ident («namespace».Short (implode (lit "v132")))],
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Ident («namespace».Short (implode (lit "v73"))),
                                                Con (some («namespace».Short (implode (lit "[]")))) []]],
                                        Ident («namespace».Short (implode (lit "v134")))])
                                    (Mat (Ident («namespace».Short (implode (lit "v68"))))
                                      [(Pcon none [Pvar (implode (lit "v67")), Pvar (implode (lit "v66"))],
                                          ast.Let (some (implode (lit "v64")))
                                            (Con
                                              (some
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "Let_1")))))
                                              [ast.App ListAppend
                                                  [ast.App Opapp
                                                      [ast.App Opapp
                                                          [Ident
                                                              («namespace».Long (implode (lit "List"))
                                                                («namespace».Short (implode (lit "genlist")))),
                                                            Fun (implode (lit "v65"))
                                                              (Con
                                                                (some
                                                                  («namespace».Long (implode (lit "explorerProg"))
                                                                    («namespace».Short (implode (lit "Var_1")))))
                                                                [Ident («namespace».Short (implode (lit "v65")))])],
                                                        Ident («namespace».Short (implode (lit "v74")))],
                                                    ast.App Opapp
                                                      [ast.App Opapp
                                                          [Ident
                                                              («namespace».Short
                                                                (implode (lit "clos_to_bvl_free_let"))),
                                                            Con
                                                              (some
                                                                («namespace».Long (implode (lit "explorerProg"))
                                                                  («namespace».Short (implode (lit "Var_1")))))
                                                              [Ident («namespace».Short (implode (lit "v74")))]],
                                                        ast.App Opapp
                                                          [Ident
                                                              («namespace».Long (implode (lit "List"))
                                                                («namespace».Short (implode (lit "length")))),
                                                            Ident («namespace».Short (implode (lit "v69")))]]],
                                                ast.App Opapp
                                                  [Ident
                                                      («namespace».Long (implode (lit "List"))
                                                        («namespace».Short (implode (lit "hd")))),
                                                    Ident («namespace».Short (implode (lit "v67")))]])
                                            (Con none
                                              [Con (some («namespace».Short (implode (lit "::"))))
                                                  [Con
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "Op")))))
                                                      [Con
                                                          (some
                                                            («namespace».Long (implode (lit "explorerProg"))
                                                              («namespace».Short (implode (lit "Blockop")))))
                                                          [Con
                                                              (some
                                                                («namespace».Long (implode (lit "explorerProg"))
                                                                  («namespace».Short (implode (lit "Cons_1")))))
                                                              [Ident
                                                                  («namespace».Short
                                                                    (implode (lit "backend_common_closure_tag")))]],
                                                        ast.App Opapp
                                                          [Ident
                                                              («namespace».Long (implode (lit "List"))
                                                                («namespace».Short (implode (lit "rev")))),
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [ast.App Opapp
                                                                  [Ident
                                                                      («namespace».Short
                                                                        (implode (lit "clos_to_bvl_mk_label"))),
                                                                    ast.App (Arith ast.Add IntT)
                                                                      [Ident («namespace».Short (implode (lit "v71"))),
                                                                        ast.App Opapp
                                                                          [Ident
                                                                              («namespace».Short
                                                                                (implode
                                                                                  (lit "clos_to_bvl_num_stubs"))),
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v132")))]]],
                                                                Con (some («namespace».Short (implode (lit "::"))))
                                                                  [ast.App Opapp
                                                                      [Ident
                                                                          («namespace».Short
                                                                            (implode (lit "clos_to_bvl_mk_const"))),
                                                                        ast.Let (some (implode (lit "k")))
                                                                          (ast.App (Arith ast.Sub IntT)
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v74"))),
                                                                              Lit (IntLit (int_of_num 1))])
                                                                          (ast.If
                                                                            (ast.App (Test (Compare Lt) IntT)
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "k"))),
                                                                                Lit (IntLit (int_of_num 0))])
                                                                            (Lit (IntLit (int_of_num 0)))
                                                                            (Ident
                                                                              («namespace».Short
                                                                                (implode (lit "k")))))],
                                                                    ast.App Opapp
                                                                      [ast.App Opapp
                                                                          [Ident
                                                                              («namespace».Long (implode (lit "List"))
                                                                                («namespace».Short
                                                                                  (implode (lit "map")))),
                                                                            Fun (implode (lit "v63"))
                                                                              (Con
                                                                                (some
                                                                                  («namespace».Long
                                                                                    (implode (lit "explorerProg"))
                                                                                    («namespace».Short
                                                                                      (implode (lit "Var_1")))))
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v63")))])],
                                                                        Ident
                                                                          («namespace».Short
                                                                            (implode (lit "v69")))]]]]],
                                                    Con (some («namespace».Short (implode (lit "[]")))) []],
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Con none
                                                      [ast.App (Arith ast.Add IntT)
                                                          [Ident («namespace».Short (implode (lit "v71"))),
                                                            ast.App Opapp
                                                              [Ident
                                                                  («namespace».Short
                                                                    (implode (lit "clos_to_bvl_num_stubs"))),
                                                                Ident («namespace».Short (implode (lit "v132")))]],
                                                        Con none
                                                          [ast.App (Arith ast.Add IntT)
                                                              [Ident («namespace».Short (implode (lit "v74"))),
                                                                Lit (IntLit (int_of_num 1))],
                                                            Ident («namespace».Short (implode (lit "v64")))]],
                                                    Ident («namespace».Short (implode (lit "v66")))]]))])))),
                            (Pcon
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Letrec_1")))))
                                [Pvar (implode (lit "v115")), Pvar (implode (lit "v114")), Pvar (implode (lit "v113")),
                                  Pvar (implode (lit "v112")), Pvar (implode (lit "v111"))],
                              ast.Let (some (implode (lit "v109")))
                                (Mat (Ident («namespace».Short (implode (lit "v114"))))
                                  [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                      Lit (IntLit (int_of_num 0))),
                                    (Pcon (some («namespace».Short (implode (lit "Some"))))
                                        [Pvar (implode (lit "v110"))],
                                      Ident («namespace».Short (implode (lit "v110"))))])
                                (ast.Let (some (implode (lit "v107")))
                                  (Mat (Ident («namespace».Short (implode (lit "v113"))))
                                    [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                        Con (some («namespace».Short (implode (lit "[]")))) []),
                                      (Pcon (some («namespace».Short (implode (lit "Some"))))
                                          [Pvar (implode (lit "v108"))],
                                        Ident («namespace».Short (implode (lit "v108"))))])
                                  (Mat (Ident («namespace».Short (implode (lit "v112"))))
                                    [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                        ast.App Opapp
                                          [ast.App Opapp
                                              [ast.App Opapp
                                                  [Ident («namespace».Short (implode (lit "clos_to_bvl_compile_exps"))),
                                                    Ident («namespace».Short (implode (lit "v132")))],
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Ident («namespace».Short (implode (lit "v111"))),
                                                    Con (some («namespace».Short (implode (lit "[]")))) []]],
                                            Ident («namespace».Short (implode (lit "v134")))]),
                                      (Pcon (some («namespace».Short (implode (lit "::"))))
                                          [Pvar (implode (lit "v106")), Pvar (implode (lit "v105"))],
                                        Mat (Ident («namespace».Short (implode (lit "v105"))))
                                          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                              Mat (Ident («namespace».Short (implode (lit "v106"))))
                                                [(Pcon none [Pvar (implode (lit "v89")), Pvar (implode (lit "v88"))],
                                                    ast.Let (some (implode (lit "v87")))
                                                      (ast.App Opapp
                                                        [ast.App Opapp
                                                            [ast.App Opapp
                                                                [Ident
                                                                    («namespace».Short
                                                                      (implode (lit "clos_to_bvl_compile_exps"))),
                                                                  Ident («namespace».Short (implode (lit "v132")))],
                                                              Con (some («namespace».Short (implode (lit "::"))))
                                                                [Ident («namespace».Short (implode (lit "v88"))),
                                                                  Con (some («namespace».Short (implode (lit "[]"))))
                                                                    []]],
                                                          Ident («namespace».Short (implode (lit "v134")))])
                                                      (Mat (Ident («namespace».Short (implode (lit "v87"))))
                                                        [(Pcon none
                                                              [Pvar (implode (lit "v86")), Pvar (implode (lit "v85"))],
                                                            ast.Let (some (implode (lit "v83")))
                                                              (Con
                                                                (some
                                                                  («namespace».Long (implode (lit "explorerProg"))
                                                                    («namespace».Short (implode (lit "Let_1")))))
                                                                [ast.App ListAppend
                                                                    [ast.App ListAppend
                                                                        [ast.App Opapp
                                                                            [ast.App Opapp
                                                                                [Ident
                                                                                    («namespace».Long
                                                                                      (implode (lit "List"))
                                                                                      («namespace».Short
                                                                                        (implode (lit "genlist")))),
                                                                                  Fun (implode (lit "v84"))
                                                                                    (Con
                                                                                      (some
                                                                                        («namespace».Long
                                                                                          (implode (lit "explorerProg"))
                                                                                          («namespace».Short
                                                                                            (implode (lit "Var_1")))))
                                                                                      [Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "v84")))])],
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v89")))],
                                                                          Con
                                                                            (some
                                                                              («namespace».Short (implode (lit "::"))))
                                                                            [Con
                                                                                (some
                                                                                  («namespace».Long
                                                                                    (implode (lit "explorerProg"))
                                                                                    («namespace».Short
                                                                                      (implode (lit "Var_1")))))
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v89")))],
                                                                              Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "[]"))))
                                                                                []]],
                                                                      ast.App Opapp
                                                                        [ast.App Opapp
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode
                                                                                    (lit "clos_to_bvl_free_let"))),
                                                                              Con
                                                                                (some
                                                                                  («namespace».Long
                                                                                    (implode (lit "explorerProg"))
                                                                                    («namespace».Short
                                                                                      (implode (lit "Var_1")))))
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v89")))]],
                                                                          ast.App Opapp
                                                                            [Ident
                                                                                («namespace».Long (implode (lit "List"))
                                                                                  («namespace».Short
                                                                                    (implode (lit "length")))),
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v107")))]]],
                                                                  ast.App Opapp
                                                                    [Ident
                                                                        («namespace».Long (implode (lit "List"))
                                                                          («namespace».Short (implode (lit "hd")))),
                                                                      Ident («namespace».Short (implode (lit "v86")))]])
                                                              (ast.Let (some (implode (lit "v82")))
                                                                (ast.App Opapp
                                                                  [ast.App Opapp
                                                                      [ast.App Opapp
                                                                          [Ident
                                                                              («namespace».Short
                                                                                (implode
                                                                                  (lit "clos_to_bvl_compile_exps"))),
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v132")))],
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "::"))))
                                                                          [Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v111"))),
                                                                            Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "[]"))))
                                                                              []]],
                                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                                      [Con none
                                                                          [ast.App (Arith ast.Add IntT)
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v109"))),
                                                                                ast.App Opapp
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode
                                                                                          (lit
                                                                                            "clos_to_bvl_num_stubs"))),
                                                                                    Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v132")))]],
                                                                            Con none
                                                                              [ast.App (Arith ast.Add IntT)
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v89"))),
                                                                                    Lit (IntLit (int_of_num 1))],
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v83")))]],
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v85")))]])
                                                                (Mat (Ident («namespace».Short (implode (lit "v82"))))
                                                                  [(Pcon none
                                                                        [Pvar (implode (lit "v81")),
                                                                          Pvar (implode (lit "v80"))],
                                                                      ast.Let (some (implode (lit "v78")))
                                                                        (Con
                                                                          (some
                                                                            («namespace».Long
                                                                              (implode (lit "explorerProg"))
                                                                              («namespace».Short (implode (lit "Op")))))
                                                                          [Con
                                                                              (some
                                                                                («namespace».Long
                                                                                  (implode (lit "explorerProg"))
                                                                                  («namespace».Short
                                                                                    (implode (lit "Blockop")))))
                                                                              [Con
                                                                                  (some
                                                                                    («namespace».Long
                                                                                      (implode (lit "explorerProg"))
                                                                                      («namespace».Short
                                                                                        (implode (lit "Cons_1")))))
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode
                                                                                          (lit
                                                                                            "backend_common_closure_tag")))]],
                                                                            ast.App Opapp
                                                                              [Ident
                                                                                  («namespace».Long
                                                                                    (implode (lit "List"))
                                                                                    («namespace».Short
                                                                                      (implode (lit "rev")))),
                                                                                Con
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "::"))))
                                                                                  [ast.App Opapp
                                                                                      [Ident
                                                                                          («namespace».Short
                                                                                            (implode
                                                                                              (lit
                                                                                                "clos_to_bvl_mk_label"))),
                                                                                        ast.App (Arith ast.Add IntT)
                                                                                          [Ident
                                                                                              («namespace».Short
                                                                                                (implode (lit "v109"))),
                                                                                            ast.App Opapp
                                                                                              [Ident
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit
                                                                                                        "clos_to_bvl_num_stubs"))),
                                                                                                Ident
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "v132")))]]],
                                                                                    Con
                                                                                      (some
                                                                                        («namespace».Short
                                                                                          (implode (lit "::"))))
                                                                                      [ast.App Opapp
                                                                                          [Ident
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit
                                                                                                    "clos_to_bvl_mk_const"))),
                                                                                            ast.Let
                                                                                              (some (implode (lit "k")))
                                                                                              (ast.App
                                                                                                (Arith ast.Sub IntT)
                                                                                                [Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "v89"))),
                                                                                                  Lit
                                                                                                    (IntLit
                                                                                                      (int_of_num 1))])
                                                                                              (ast.If
                                                                                                (ast.App
                                                                                                  (Test (Compare Lt)
                                                                                                    IntT)
                                                                                                  [Ident
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit "k"))),
                                                                                                    Lit
                                                                                                      (IntLit
                                                                                                        (int_of_num
                                                                                                          0))])
                                                                                                (Lit
                                                                                                  (IntLit
                                                                                                    (int_of_num 0)))
                                                                                                (Ident
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "k")))))],
                                                                                        ast.App Opapp
                                                                                          [ast.App Opapp
                                                                                              [Ident
                                                                                                  («namespace».Long
                                                                                                    (implode
                                                                                                      (lit "List"))
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "map")))),
                                                                                                Fun
                                                                                                  (implode (lit "v79"))
                                                                                                  (Con
                                                                                                    (some
                                                                                                      («namespace».Long
                                                                                                        (implode
                                                                                                          (lit
                                                                                                            "explorerProg"))
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "Var_1")))))
                                                                                                    [Ident
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "v79")))])],
                                                                                            Ident
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit "v107")))]]]]])
                                                                        (Con none
                                                                          [Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "::"))))
                                                                              [Con
                                                                                  (some
                                                                                    («namespace».Long
                                                                                      (implode (lit "explorerProg"))
                                                                                      («namespace».Short
                                                                                        (implode (lit "Let_1")))))
                                                                                  [Con
                                                                                      (some
                                                                                        («namespace».Short
                                                                                          (implode (lit "::"))))
                                                                                      [Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "v78"))),
                                                                                        Con
                                                                                          (some
                                                                                            («namespace».Short
                                                                                              (implode (lit "[]"))))
                                                                                          []],
                                                                                    ast.App Opapp
                                                                                      [Ident
                                                                                          («namespace».Long
                                                                                            (implode (lit "List"))
                                                                                            («namespace».Short
                                                                                              (implode (lit "hd")))),
                                                                                        Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "v81")))]],
                                                                                Con
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "[]"))))
                                                                                  []],
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v80")))]))])))]))]),
                                            (Pcon (some («namespace».Short (implode (lit "::"))))
                                                [Pvar (implode (lit "v104")), Pvar (implode (lit "v103"))],
                                              ast.Let (some (implode (lit "v102")))
                                                (ast.App Opapp
                                                  [Ident
                                                      («namespace».Long (implode (lit "List"))
                                                        («namespace».Short (implode (lit "length")))),
                                                    Ident («namespace».Short (implode (lit "v112")))])
                                                (ast.Let (some (implode (lit "v101")))
                                                  (ast.App (Arith ast.Add IntT)
                                                    [Ident («namespace».Short (implode (lit "v102"))),
                                                      ast.App Opapp
                                                        [Ident
                                                            («namespace».Long (implode (lit "List"))
                                                              («namespace».Short (implode (lit "length")))),
                                                          Ident («namespace».Short (implode (lit "v107")))]])
                                                  (ast.Let (some (implode (lit "v100")))
                                                    (ast.App Opapp
                                                      [ast.App Opapp
                                                          [ast.App Opapp
                                                              [Ident
                                                                  («namespace».Short
                                                                    (implode (lit "clos_to_bvl_compile_exps"))),
                                                                Ident («namespace».Short (implode (lit "v132")))],
                                                            ast.App Opapp
                                                              [ast.App Opapp
                                                                  [Ident
                                                                      («namespace».Long (implode (lit "List"))
                                                                        («namespace».Short (implode (lit "map")))),
                                                                    Ident («namespace».Short (implode (lit "snd")))],
                                                                Ident («namespace».Short (implode (lit "v112")))]],
                                                        Ident («namespace».Short (implode (lit "v134")))])
                                                    (Mat (Ident («namespace».Short (implode (lit "v100"))))
                                                      [(Pcon none
                                                            [Pvar (implode (lit "v99")), Pvar (implode (lit "v98"))],
                                                          ast.Let (some (implode (lit "v97")))
                                                            (ast.App Opapp
                                                              [ast.App Opapp
                                                                  [ast.App Opapp
                                                                      [Ident
                                                                          («namespace».Long
                                                                            (implode (lit "from_bvlProg"))
                                                                            («namespace».Short
                                                                              (implode (lit "list_map2_2")))),
                                                                        ast.App Opapp
                                                                          [Ident
                                                                              («namespace».Short
                                                                                (implode
                                                                                  (lit
                                                                                    "clos_to_bvl_code_for_recc_case"))),
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v101")))]],
                                                                    ast.App Opapp
                                                                      [ast.App Opapp
                                                                          [Ident
                                                                              («namespace».Long (implode (lit "List"))
                                                                                («namespace».Short
                                                                                  (implode (lit "map")))),
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "fst")))],
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v112")))]],
                                                                Ident («namespace».Short (implode (lit "v99")))])
                                                            (ast.Let (some (implode (lit "v96")))
                                                              (ast.App Opapp
                                                                [ast.App Opapp
                                                                    [ast.App Opapp
                                                                        [Ident
                                                                            («namespace».Short
                                                                              (implode (lit "clos_to_bvl_build_aux"))),
                                                                          ast.App (Arith ast.Add IntT)
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v109"))),
                                                                              ast.App Opapp
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode
                                                                                        (lit "clos_to_bvl_num_stubs"))),
                                                                                  Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v132")))]]],
                                                                      Ident («namespace».Short (implode (lit "v97")))],
                                                                  Ident («namespace».Short (implode (lit "v98")))])
                                                              (Mat (Ident («namespace».Short (implode (lit "v96"))))
                                                                [(Pcon none
                                                                      [Pvar (implode (lit "v95")),
                                                                        Pvar (implode (lit "v94"))],
                                                                    ast.Let (some (implode (lit "v93")))
                                                                      (ast.App Opapp
                                                                        [ast.App Opapp
                                                                            [ast.App Opapp
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode
                                                                                        (lit
                                                                                          "clos_to_bvl_compile_exps"))),
                                                                                  Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v132")))],
                                                                              Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "::"))))
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v111"))),
                                                                                  Con
                                                                                    (some
                                                                                      («namespace».Short
                                                                                        (implode (lit "[]"))))
                                                                                    []]],
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v94")))])
                                                                      (Mat
                                                                        (Ident
                                                                          («namespace».Short (implode (lit "v93"))))
                                                                        [(Pcon none
                                                                              [Pvar (implode (lit "v92")),
                                                                                Pvar (implode (lit "v91"))],
                                                                            ast.Let (some (implode (lit "v90")))
                                                                              (ast.App Opapp
                                                                                [ast.App Opapp
                                                                                    [ast.App Opapp
                                                                                        [ast.App Opapp
                                                                                            [ast.App Opapp
                                                                                                [Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit
                                                                                                          "clos_to_bvl_build_recc_lets"))),
                                                                                                  ast.App Opapp
                                                                                                    [ast.App Opapp
                                                                                                        [Ident
                                                                                                            («namespace».Long
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "List"))
                                                                                                              («namespace».Short
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "map")))),
                                                                                                          Ident
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "fst")))],
                                                                                                      Ident
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "v112")))]],
                                                                                              Ident
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "v107")))],
                                                                                          ast.App (Arith ast.Add IntT)
                                                                                            [Ident
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "v109"))),
                                                                                              ast.App Opapp
                                                                                                [Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit
                                                                                                          "clos_to_bvl_num_stubs"))),
                                                                                                  Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit
                                                                                                          "v132")))]]],
                                                                                      Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "v102")))],
                                                                                  ast.App Opapp
                                                                                    [Ident
                                                                                        («namespace».Long
                                                                                          (implode (lit "List"))
                                                                                          («namespace».Short
                                                                                            (implode (lit "hd")))),
                                                                                      Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "v92")))]])
                                                                              (Con none
                                                                                [Con
                                                                                    (some
                                                                                      («namespace».Short
                                                                                        (implode (lit "::"))))
                                                                                    [Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "v90"))),
                                                                                      Con
                                                                                        (some
                                                                                          («namespace».Short
                                                                                            (implode (lit "[]"))))
                                                                                        []],
                                                                                  Ident
                                                                                    («namespace».Short
                                                                                      (implode
                                                                                        (lit
                                                                                          "v91")))]))]))])))]))))])]))),
                            (Pcon
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Op_2")))))
                                [Pvar (implode (lit "v121")), Pvar (implode (lit "v120")), Pvar (implode (lit "v119"))],
                              ast.Let (some (implode (lit "v118")))
                                (ast.App Opapp
                                  [ast.App Opapp
                                      [ast.App Opapp
                                          [Ident («namespace».Short (implode (lit "clos_to_bvl_compile_exps"))),
                                            Ident («namespace».Short (implode (lit "v132")))],
                                        Ident («namespace».Short (implode (lit "v119")))],
                                    Ident («namespace».Short (implode (lit "v134")))])
                                (Mat (Ident («namespace».Short (implode (lit "v118"))))
                                  [(Pcon none [Pvar (implode (lit "v117")), Pvar (implode (lit "v116"))],
                                      Con none
                                        [Con (some («namespace».Short (implode (lit "::"))))
                                            [ast.If
                                                (ast.App Equality
                                                  [Ident («namespace».Short (implode (lit "v120"))),
                                                    Con
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "Install")))))
                                                      []])
                                                (Con
                                                  (some
                                                    («namespace».Long (implode (lit "explorerProg"))
                                                      («namespace».Short (implode (lit "Call_2")))))
                                                  [Lit (IntLit (int_of_num 0)),
                                                    Con (some («namespace».Short (implode (lit "None")))) [],
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Con
                                                          (some
                                                            («namespace».Long (implode (lit "explorerProg"))
                                                              («namespace».Short (implode (lit "Op")))))
                                                          [Con
                                                              (some
                                                                («namespace».Long (implode (lit "explorerProg"))
                                                                  («namespace».Short (implode (lit "Install")))))
                                                              [],
                                                            Ident («namespace».Short (implode (lit "v117")))],
                                                        Con (some («namespace».Short (implode (lit "[]")))) []]])
                                                (ast.If
                                                  (ast.App Equality
                                                    [Ident («namespace».Short (implode (lit "v120"))),
                                                      Con
                                                        (some
                                                          («namespace».Long (implode (lit "explorerProg"))
                                                            («namespace».Short (implode (lit "Thunkop")))))
                                                        [Con
                                                            (some
                                                              («namespace».Long (implode (lit "Ast"))
                                                                («namespace».Short (implode (lit "Forcethunk")))))
                                                            []]])
                                                  (Con
                                                    (some
                                                      («namespace».Long (implode (lit "explorerProg"))
                                                        («namespace».Short (implode (lit "Let_1")))))
                                                    [Ident («namespace».Short (implode (lit "v117"))),
                                                      Con
                                                        (some
                                                          («namespace».Long (implode (lit "explorerProg"))
                                                            («namespace».Short (implode (lit "Force_1")))))
                                                        [ast.Let (some (implode (lit "k")))
                                                            (ast.App (Arith ast.Sub IntT)
                                                              [ast.App Opapp
                                                                  [Ident
                                                                      («namespace».Short
                                                                        (implode (lit "clos_to_bvl_num_stubs"))),
                                                                    Ident («namespace».Short (implode (lit "v132")))],
                                                                Lit (IntLit (int_of_num 2))])
                                                            (ast.If
                                                              (ast.App (Test (Compare Lt) IntT)
                                                                [Ident («namespace».Short (implode (lit "k"))),
                                                                  Lit (IntLit (int_of_num 0))])
                                                              (Lit (IntLit (int_of_num 0)))
                                                              (Ident («namespace».Short (implode (lit "k"))))),
                                                          Lit (IntLit (int_of_num 0))]])
                                                  (Con
                                                    (some
                                                      («namespace».Long (implode (lit "explorerProg"))
                                                        («namespace».Short (implode (lit "Op")))))
                                                    [ast.App Opapp
                                                        [Ident
                                                            («namespace».Short
                                                              (implode (lit "clos_to_bvl_compile_op"))),
                                                          Ident («namespace».Short (implode (lit "v120")))],
                                                      Ident («namespace».Short (implode (lit "v117")))])),
                                              Con (some («namespace».Short (implode (lit "[]")))) []],
                                          Ident («namespace».Short (implode (lit "v116")))])]))]),
                      (Pcon (some («namespace».Short (implode (lit "::"))))
                          [Pvar (implode (lit "v129")), Pvar (implode (lit "v128"))],
                        ast.Let (some (implode (lit "v127")))
                          (ast.App Opapp
                            [ast.App Opapp
                                [ast.App Opapp
                                    [Ident («namespace».Short (implode (lit "clos_to_bvl_compile_exps"))),
                                      Ident («namespace».Short (implode (lit "v132")))],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Ident («namespace».Short (implode (lit "v131"))),
                                      Con (some («namespace».Short (implode (lit "[]")))) []]],
                              Ident («namespace».Short (implode (lit "v134")))])
                          (Mat (Ident («namespace».Short (implode (lit "v127"))))
                            [(Pcon none [Pvar (implode (lit "v126")), Pvar (implode (lit "v125"))],
                                ast.Let (some (implode (lit "v124")))
                                  (ast.App Opapp
                                    [ast.App Opapp
                                        [ast.App Opapp
                                            [Ident («namespace».Short (implode (lit "clos_to_bvl_compile_exps"))),
                                              Ident («namespace».Short (implode (lit "v132")))],
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Ident («namespace».Short (implode (lit "v129"))),
                                              Ident («namespace».Short (implode (lit "v128")))]],
                                      Ident («namespace».Short (implode (lit "v125")))])
                                  (Mat (Ident («namespace».Short (implode (lit "v124"))))
                                    [(Pcon none [Pvar (implode (lit "v123")), Pvar (implode (lit "v122"))],
                                        Con none
                                          [ast.App ListAppend
                                              [Ident («namespace».Short (implode (lit "v126"))),
                                                Ident («namespace».Short (implode (lit "v123")))],
                                            Ident («namespace».Short (implode (lit "v122")))])]))]))])])))]
    (implode (lit "clos_to_bvl_compile_exps"))

/- HOL4: from_closProg_env_127 = write «clos_to_bvl_compile_exps» clos_to_bvl_compile_exps_v from_closProg_env_126 -/
def from_closProg_env_127 : sem_env v :=
  write (implode (lit "clos_to_bvl_compile_exps")) clos_to_bvl_compile_exps_v from_closProg_env_126

/- HOL4: clos_mti_compile_v =
  Closure (merge_env from_closProg_env_127 (merge_env from_bvlProg_env_167 init_env)) «v1»
    (Fun «v3»
       (Fun «v2»
          (If (Var (Short «v1»))
             (App Opapp [App Opapp [Var (Short «clos_mti_intro_multi»); Var (Short «v3»)]; Var (Short «v2»)])
             (Var (Short «v2»))))) -/
def clos_mti_compile_v : v :=
  Closure (merge_env from_closProg_env_127 (merge_env from_bvlProg_env_167 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v3"))
      (Fun (implode (lit "v2"))
        (ast.If (Ident («namespace».Short (implode (lit "v1"))))
          (ast.App Opapp
            [ast.App Opapp
                [Ident («namespace».Short (implode (lit "clos_mti_intro_multi"))),
                  Ident («namespace».Short (implode (lit "v3")))],
              Ident («namespace».Short (implode (lit "v2")))])
          (Ident («namespace».Short (implode (lit "v2")))))))

/- HOL4: from_closProg_env_128 = write «clos_mti_compile» clos_mti_compile_v from_closProg_env_127 -/
def from_closProg_env_128 : sem_env v :=
  write (implode (lit "clos_mti_compile")) clos_mti_compile_v from_closProg_env_127

/- HOL4: clos_to_bvl_chain_exps_v =
  Recclosure (merge_env from_closProg_env_128 (merge_env from_bvlProg_env_167 init_env))
    [(«clos_to_bvl_chain_exps»,«v5»,
      Fun «v6»
        (Mat (Var (Short «v6»))
           [(Pcon (SOME (Short «[]»)) [],
             Con (SOME (Short «::»))
               [Con NONE
                  [Var (Short «v5»);
                   Con NONE
                     [Lit (IntLit 0);
                      Con NONE
                        [Con (SOME (Long «explorerProg» (Short «Op_2»)))
                           [Con (SOME (Long «explorerProg» (Short «None_1»))) [];
                            Con (SOME (Long «explorerProg» (Short «Intop»)))
                              [Con (SOME (Long «explorerProg» (Short «Const_2»))) [Lit (IntLit 0)]];
                            Con (SOME (Short «[]»)) []];
                         Con (SOME (Long «explorerProg» (Short «Metadata»)))
                           [Lit (StrLit «dec»); Con (SOME (Short «[]»)) []]]]]; Con (SOME (Short «[]»)) []]);
            (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
             Mat (Var (Short «v3»))
               [(Pcon (SOME (Short «[]»)) [],
                 Con (SOME (Short «::»))
                   [Con NONE
                      [Var (Short «v5»);
                       Con NONE
                         [Lit (IntLit 0);
                          Con NONE
                            [Var (Short «v4»);
                             Con (SOME (Long «explorerProg» (Short «Metadata»)))
                               [Lit (StrLit «dec»); Con (SOME (Short «[]»)) []]]]]; Con (SOME (Short «[]»)) []]);
                (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
                 Con (SOME (Short «::»))
                   [Con NONE
                      [Var (Short «v5»);
                       Con NONE
                         [Lit (IntLit 0);
                          Con NONE
                            [Con (SOME (Long «explorerProg» (Short «Let_3»)))
                               [Con (SOME (Long «explorerProg» (Short «None_1»))) [];
                                Con (SOME (Short «::»)) [Var (Short «v4»); Con (SOME (Short «[]»)) []];
                                Con (SOME (Long «explorerProg» (Short «Call_4»)))
                                  [Con (SOME (Long «explorerProg» (Short «None_1»))) []; Lit (IntLit 0);
                                   App (Arith Add IntT) [Var (Short «v5»); Lit (IntLit 1)]; Con (SOME (Short «[]»)) []]];
                             Con (SOME (Long «explorerProg» (Short «Metadata»)))
                               [Lit (StrLit «dec»); Con (SOME (Short «[]»)) []]]]];
                    App Opapp
                      [App Opapp
                         [Var (Short «clos_to_bvl_chain_exps»); App (Arith Add IntT) [Var (Short «v5»); Lit (IntLit 1)]];
                       Con (SOME (Short «::»)) [Var (Short «v2»); Var (Short «v1»)]]])])]))] «clos_to_bvl_chain_exps» -/
def clos_to_bvl_chain_exps_v : v :=
  Recclosure (merge_env from_closProg_env_128 (merge_env from_bvlProg_env_167 init_env))
    [(implode (lit "clos_to_bvl_chain_exps"), implode (lit "v5"),
        Fun (implode (lit "v6"))
          (Mat (Ident («namespace».Short (implode (lit "v6"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                Con (some («namespace».Short (implode (lit "::"))))
                  [Con none
                      [Ident («namespace».Short (implode (lit "v5"))),
                        Con none
                          [Lit (IntLit (int_of_num 0)),
                            Con none
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Op_2")))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "None_1")))))
                                      [],
                                    Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Intop")))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Const_2")))))
                                          [Lit (IntLit (int_of_num 0))]],
                                    Con (some («namespace».Short (implode (lit "[]")))) []],
                                Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Metadata")))))
                                  [Lit (StrLit (implode (lit "dec"))),
                                    Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                    Con (some («namespace».Short (implode (lit "[]")))) []]),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                Mat (Ident («namespace».Short (implode (lit "v3"))))
                  [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Con none
                            [Ident («namespace».Short (implode (lit "v5"))),
                              Con none
                                [Lit (IntLit (int_of_num 0)),
                                  Con none
                                    [Ident («namespace».Short (implode (lit "v4"))),
                                      Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "Metadata")))))
                                        [Lit (StrLit (implode (lit "dec"))),
                                          Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                          Con (some («namespace».Short (implode (lit "[]")))) []]),
                    (Pcon (some («namespace».Short (implode (lit "::"))))
                        [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Con none
                            [Ident («namespace».Short (implode (lit "v5"))),
                              Con none
                                [Lit (IntLit (int_of_num 0)),
                                  Con none
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "Let_3")))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "None_1")))))
                                            [],
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Ident («namespace».Short (implode (lit "v4"))),
                                              Con (some («namespace».Short (implode (lit "[]")))) []],
                                          Con
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "Call_4")))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "None_1")))))
                                                [],
                                              Lit (IntLit (int_of_num 0)),
                                              ast.App (Arith ast.Add IntT)
                                                [Ident («namespace».Short (implode (lit "v5"))),
                                                  Lit (IntLit (int_of_num 1))],
                                              Con (some («namespace».Short (implode (lit "[]")))) []]],
                                      Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "Metadata")))))
                                        [Lit (StrLit (implode (lit "dec"))),
                                          Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                          ast.App Opapp
                            [ast.App Opapp
                                [Ident («namespace».Short (implode (lit "clos_to_bvl_chain_exps"))),
                                  ast.App (Arith ast.Add IntT)
                                    [Ident («namespace».Short (implode (lit "v5"))), Lit (IntLit (int_of_num 1))]],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Ident («namespace».Short (implode (lit "v2"))),
                                  Ident («namespace».Short (implode (lit "v1")))]]])])]))]
    (implode (lit "clos_to_bvl_chain_exps"))

/- HOL4: from_closProg_env_129 = write «clos_to_bvl_chain_exps» clos_to_bvl_chain_exps_v from_closProg_env_128 -/
def from_closProg_env_129 : sem_env v :=
  write (implode (lit "clos_to_bvl_chain_exps")) clos_to_bvl_chain_exps_v from_closProg_env_128

/- HOL4: clos_to_bvl_compile_common_v =
  Closure (merge_env from_closProg_env_129 (merge_env from_bvlProg_env_167 init_env)) «v17»
    (Fun «v18»
       (Let (SOME «v16»)
          (App Opapp
             [App Opapp
                [App Opapp
                   [Var (Short «clos_mti_compile»);
                    App Opapp
                      [Var (Long «from_labProg» (Short «clos_to_bvl_recordtypeconfigseldefdo_mti»)); Var (Short «v17»)]];
                 App Opapp
                   [Var (Long «from_labProg» (Short «clos_to_bvl_recordtypeconfigseldefmax_app»)); Var (Short «v17»)]];
              Var (Short «v18»)])
          (Let (SOME «v15»)
             (App (Arith Add IntT)
                [App Opapp
                   [Var (Long «from_labProg» (Short «clos_to_bvl_recordtypeconfigseldefnext_loc»)); Var (Short «v17»)];
                 App Opapp
                   [App Opapp [Var (Short «max»); Lit (IntLit 1)];
                    App Opapp [Var (Long «List» (Short «length»)); Var (Short «v16»)]]])
             (Let (SOME «v14»)
                (If
                   (App (Test Equal IntT)
                      [App (Arith (Mod RoundDown) IntT) [Var (Short «v15»); Lit (IntLit 2)]; Lit (IntLit 0)])
                   (Var (Short «v15»)) (App (Arith Add IntT) [Var (Short «v15»); Lit (IntLit 1)]))
                (Let (SOME «v13»)
                   (App Opapp
                      [App Opapp [Var (Short «clos_number_renumber_code_locs_list»); Var (Short «v14»)];
                       Var (Short «v16»)])
                   (Mat (Var (Short «v13»))
                      [(Pcon NONE [Pvar «v12»; Pvar «v11»],
                        Let (SOME «v10»)
                          (App Opapp
                             [App Opapp
                                [Var (Short «clos_known_compile»);
                                 App Opapp
                                   [Var (Long «from_labProg» (Short «clos_to_bvl_recordtypeconfigseldefknown_conf»));
                                    Var (Short «v17»)]]; Var (Short «v11»)])
                          (Mat (Var (Short «v10»))
                             [(Pcon NONE [Pvar «v9»; Pvar «v8»],
                               Let (SOME «v7»)
                                 (App Opapp
                                    [App Opapp
                                       [Var (Short «clos_call_compile»);
                                        App Opapp
                                          [Var (Long «from_labProg» (Short «clos_to_bvl_recordtypeconfigseldefdo_call»));
                                           Var (Short «v17»)]]; Var (Short «v8»)])
                                 (Mat (Var (Short «v7»))
                                    [(Pcon NONE [Pvar «v6»; Pvar «v5»],
                                      Mat (Var (Short «v5»))
                                        [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                                          Let (SOME «v2»)
                                            (App ListAppend
                                               [App Opapp
                                                  [App Opapp
                                                     [Var (Short «clos_to_bvl_chain_exps»);
                                                      App Opapp
                                                        [Var
                                                           (Long «from_labProg»
                                                              (Short «clos_to_bvl_recordtypeconfigseldefnext_loc»));
                                                         Var (Short «v17»)]]; Var (Short «v6»)];
                                                App Opapp
                                                  [App Opapp
                                                     [Var (Long «from_bvlProg» (Short «backend_common_add_metadata»));
                                                      Var (Short «backend_common_empty_metadata»)]; Var (Short «v3»)]])
                                            (Let (SOME «v1»)
                                               (App Opapp [Var (Short «clos_annotate_compile»); Var (Short «v2»)])
                                               (Con NONE
                                                  [App Opapp
                                                     [App Opapp
                                                        [Var
                                                           (Long «from_labProg»
                                                              (Short «clos_to_bvl_recordtypeconfigseldefnext_loc_fupd»));
                                                         App Opapp [Var (Short «const»); Var (Short «v12»)]];
                                                      App Opapp
                                                        [App Opapp
                                                           [Var
                                                              (Long «from_labProg»
                                                                 (Short «clos_to_bvl_recordtypeconfigseldefstart_fupd»));
                                                            App Opapp
                                                              [Var (Short «const»);
                                                               App Opapp
                                                                 [Var
                                                                    (Long «from_labProg»
                                                                       (Short
                                                                          «clos_to_bvl_recordtypeconfigseldefnext_loc»));
                                                                  Var (Short «v17»)]]];
                                                         App Opapp
                                                           [App Opapp
                                                              [Var
                                                                 (Long «from_labProg»
                                                                    (Short
                                                                       «clos_to_bvl_recordtypeconfigseldefknown_conf_fupd»));
                                                               App Opapp [Var (Short «const»); Var (Short «v9»)]];
                                                            App Opapp
                                                              [App Opapp
                                                                 [Var
                                                                    (Long «from_labProg»
                                                                       (Short
                                                                          «clos_to_bvl_recordtypeconfigseldefcall_state_fupd»));
                                                                  App Opapp
                                                                    [Var (Short «const»);
                                                                     Con NONE [Var (Short «v4»); Var (Short «v3»)]]];
                                                               Var (Short «v17»)]]]]; Var (Short «v1»)])))])]))]))])))))) -/
def clos_to_bvl_compile_common_v : v :=
  Closure (merge_env from_closProg_env_129 (merge_env from_bvlProg_env_167 init_env)) (implode (lit "v17"))
    (Fun (implode (lit "v18"))
      (ast.Let (some (implode (lit "v16")))
        (ast.App Opapp
          [ast.App Opapp
              [ast.App Opapp
                  [Ident («namespace».Short (implode (lit "clos_mti_compile"))),
                    ast.App Opapp
                      [Ident
                          («namespace».Long (implode (lit "from_labProg"))
                            («namespace».Short (implode (lit "clos_to_bvl_recordtypeconfigseldefdo_mti")))),
                        Ident («namespace».Short (implode (lit "v17")))]],
                ast.App Opapp
                  [Ident
                      («namespace».Long (implode (lit "from_labProg"))
                        («namespace».Short (implode (lit "clos_to_bvl_recordtypeconfigseldefmax_app")))),
                    Ident («namespace».Short (implode (lit "v17")))]],
            Ident («namespace».Short (implode (lit "v18")))])
        (ast.Let (some (implode (lit "v15")))
          (ast.App (Arith ast.Add IntT)
            [ast.App Opapp
                [Ident
                    («namespace».Long (implode (lit "from_labProg"))
                      («namespace».Short (implode (lit "clos_to_bvl_recordtypeconfigseldefnext_loc")))),
                  Ident («namespace».Short (implode (lit "v17")))],
              ast.App Opapp
                [ast.App Opapp [Ident («namespace».Short (implode (lit "max"))), Lit (IntLit (int_of_num 1))],
                  ast.App Opapp
                    [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "length")))),
                      Ident («namespace».Short (implode (lit "v16")))]]])
          (ast.Let (some (implode (lit "v14")))
            (ast.If
              (ast.App (Test ast.Equal IntT)
                [ast.App (Arith (ast.Mod RoundDown) IntT)
                    [Ident («namespace».Short (implode (lit "v15"))), Lit (IntLit (int_of_num 2))],
                  Lit (IntLit (int_of_num 0))])
              (Ident («namespace».Short (implode (lit "v15"))))
              (ast.App (Arith ast.Add IntT)
                [Ident («namespace».Short (implode (lit "v15"))), Lit (IntLit (int_of_num 1))]))
            (ast.Let (some (implode (lit "v13")))
              (ast.App Opapp
                [ast.App Opapp
                    [Ident («namespace».Short (implode (lit "clos_number_renumber_code_locs_list"))),
                      Ident («namespace».Short (implode (lit "v14")))],
                  Ident («namespace».Short (implode (lit "v16")))])
              (Mat (Ident («namespace».Short (implode (lit "v13"))))
                [(Pcon none [Pvar (implode (lit "v12")), Pvar (implode (lit "v11"))],
                    ast.Let (some (implode (lit "v10")))
                      (ast.App Opapp
                        [ast.App Opapp
                            [Ident («namespace».Short (implode (lit "clos_known_compile"))),
                              ast.App Opapp
                                [Ident
                                    («namespace».Long (implode (lit "from_labProg"))
                                      («namespace».Short
                                        (implode (lit "clos_to_bvl_recordtypeconfigseldefknown_conf")))),
                                  Ident («namespace».Short (implode (lit "v17")))]],
                          Ident («namespace».Short (implode (lit "v11")))])
                      (Mat (Ident («namespace».Short (implode (lit "v10"))))
                        [(Pcon none [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
                            ast.Let (some (implode (lit "v7")))
                              (ast.App Opapp
                                [ast.App Opapp
                                    [Ident («namespace».Short (implode (lit "clos_call_compile"))),
                                      ast.App Opapp
                                        [Ident
                                            («namespace».Long (implode (lit "from_labProg"))
                                              («namespace».Short
                                                (implode (lit "clos_to_bvl_recordtypeconfigseldefdo_call")))),
                                          Ident («namespace».Short (implode (lit "v17")))]],
                                  Ident («namespace».Short (implode (lit "v8")))])
                              (Mat (Ident («namespace».Short (implode (lit "v7"))))
                                [(Pcon none [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                                    Mat (Ident («namespace».Short (implode (lit "v5"))))
                                      [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                                          ast.Let (some (implode (lit "v2")))
                                            (ast.App ListAppend
                                              [ast.App Opapp
                                                  [ast.App Opapp
                                                      [Ident
                                                          («namespace».Short (implode (lit "clos_to_bvl_chain_exps"))),
                                                        ast.App Opapp
                                                          [Ident
                                                              («namespace».Long (implode (lit "from_labProg"))
                                                                («namespace».Short
                                                                  (implode
                                                                    (lit
                                                                      "clos_to_bvl_recordtypeconfigseldefnext_loc")))),
                                                            Ident («namespace».Short (implode (lit "v17")))]],
                                                    Ident («namespace».Short (implode (lit "v6")))],
                                                ast.App Opapp
                                                  [ast.App Opapp
                                                      [Ident
                                                          («namespace».Long (implode (lit "from_bvlProg"))
                                                            («namespace».Short
                                                              (implode (lit "backend_common_add_metadata")))),
                                                        Ident
                                                          («namespace».Short
                                                            (implode (lit "backend_common_empty_metadata")))],
                                                    Ident («namespace».Short (implode (lit "v3")))]])
                                            (ast.Let (some (implode (lit "v1")))
                                              (ast.App Opapp
                                                [Ident («namespace».Short (implode (lit "clos_annotate_compile"))),
                                                  Ident («namespace».Short (implode (lit "v2")))])
                                              (Con none
                                                [ast.App Opapp
                                                    [ast.App Opapp
                                                        [Ident
                                                            («namespace».Long (implode (lit "from_labProg"))
                                                              («namespace».Short
                                                                (implode
                                                                  (lit
                                                                    "clos_to_bvl_recordtypeconfigseldefnext_loc_fupd")))),
                                                          ast.App Opapp
                                                            [Ident («namespace».Short (implode (lit "const"))),
                                                              Ident («namespace».Short (implode (lit "v12")))]],
                                                      ast.App Opapp
                                                        [ast.App Opapp
                                                            [Ident
                                                                («namespace».Long (implode (lit "from_labProg"))
                                                                  («namespace».Short
                                                                    (implode
                                                                      (lit
                                                                        "clos_to_bvl_recordtypeconfigseldefstart_fupd")))),
                                                              ast.App Opapp
                                                                [Ident («namespace».Short (implode (lit "const"))),
                                                                  ast.App Opapp
                                                                    [Ident
                                                                        («namespace».Long (implode (lit "from_labProg"))
                                                                          («namespace».Short
                                                                            (implode
                                                                              (lit
                                                                                "clos_to_bvl_recordtypeconfigseldefnext_loc")))),
                                                                      Ident
                                                                        («namespace».Short (implode (lit "v17")))]]],
                                                          ast.App Opapp
                                                            [ast.App Opapp
                                                                [Ident
                                                                    («namespace».Long (implode (lit "from_labProg"))
                                                                      («namespace».Short
                                                                        (implode
                                                                          (lit
                                                                            "clos_to_bvl_recordtypeconfigseldefknown_conf_fupd")))),
                                                                  ast.App Opapp
                                                                    [Ident («namespace».Short (implode (lit "const"))),
                                                                      Ident («namespace».Short (implode (lit "v9")))]],
                                                              ast.App Opapp
                                                                [ast.App Opapp
                                                                    [Ident
                                                                        («namespace».Long (implode (lit "from_labProg"))
                                                                          («namespace».Short
                                                                            (implode
                                                                              (lit
                                                                                "clos_to_bvl_recordtypeconfigseldefcall_state_fupd")))),
                                                                      ast.App Opapp
                                                                        [Ident
                                                                            («namespace».Short (implode (lit "const"))),
                                                                          Con none
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v4"))),
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v3")))]]],
                                                                  Ident («namespace».Short (implode (lit "v17")))]]]],
                                                  Ident («namespace».Short (implode (lit "v1")))])))])]))]))]))))))

/- HOL4: from_closProg_env_130 = write «clos_to_bvl_compile_common» clos_to_bvl_compile_common_v from_closProg_env_129 -/
def from_closProg_env_130 : sem_env v :=
  write (implode (lit "clos_to_bvl_compile_common")) clos_to_bvl_compile_common_v from_closProg_env_129

/- HOL4: sptree_fromlist_1_v =
  Closure (merge_env from_closProg_env_130 (merge_env from_bvlProg_env_167 init_env)) «v5»
    (App Opapp
       [Var (Short «snd»);
        App Opapp
          [App Opapp
             [App Opapp
                [Var (Short «foldl_1»);
                 Fun «v4»
                   (Mat (Var (Short «v4»))
                      [(Pcon NONE [Pvar «v3»; Pvar «v2»],
                        Fun «v1»
                          (Con NONE
                             [App (Arith Add IntT) [Var (Short «v3»); Lit (IntLit 1)];
                              App Opapp
                                [App Opapp
                                   [App Opapp [Var (Short «sptree_insert_1»); Var (Short «v3»)]; Var (Short «v1»)];
                                 Var (Short «v2»)]]))])]; Con NONE [Lit (IntLit 0); Con (SOME (Short «Ln»)) []]];
           Var (Short «v5»)]]) -/
def sptree_fromlist_1_v : v :=
  Closure (merge_env from_closProg_env_130 (merge_env from_bvlProg_env_167 init_env)) (implode (lit "v5"))
    (ast.App Opapp
      [Ident («namespace».Short (implode (lit "snd"))),
        ast.App Opapp
          [ast.App Opapp
              [ast.App Opapp
                  [Ident («namespace».Short (implode (lit "foldl_1"))),
                    Fun (implode (lit "v4"))
                      (Mat (Ident («namespace».Short (implode (lit "v4"))))
                        [(Pcon none [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
                            Fun (implode (lit "v1"))
                              (Con none
                                [ast.App (Arith ast.Add IntT)
                                    [Ident («namespace».Short (implode (lit "v3"))), Lit (IntLit (int_of_num 1))],
                                  ast.App Opapp
                                    [ast.App Opapp
                                        [ast.App Opapp
                                            [Ident («namespace».Short (implode (lit "sptree_insert_1"))),
                                              Ident («namespace».Short (implode (lit "v3")))],
                                          Ident («namespace».Short (implode (lit "v1")))],
                                      Ident («namespace».Short (implode (lit "v2")))]]))])],
                Con none [Lit (IntLit (int_of_num 0)), Con (some («namespace».Short (implode (lit "Ln")))) []]],
            Ident («namespace».Short (implode (lit "v5")))]])

/- HOL4: from_closProg_env_131 = write «sptree_fromlist_1» sptree_fromlist_1_v from_closProg_env_130 -/
def from_closProg_env_131 : sem_env v :=
  write (implode (lit "sptree_fromlist_1")) sptree_fromlist_1_v from_closProg_env_130

/- HOL4: clos_to_bvl_init_code_v =
  Closure (merge_env from_closProg_env_131 (merge_env from_bvlProg_env_167 init_env)) «v4»
    (App Opapp
       [Var (Short «sptree_fromlist_1»);
        App ListAppend
          [App Opapp
             [App Opapp
                [Var (Long «List» (Short «genlist»));
                 Fun «v1»
                   (Con NONE
                      [App (Arith Add IntT) [Var (Short «v1»); Lit (IntLit 2)];
                       App Opapp
                         [App Opapp [Var (Short «clos_to_bvl_generate_generic_app»); Var (Short «v4»)];
                          Var (Short «v1»)]])]; Var (Short «v4»)];
           App Opapp
             [Var (Long «List» (Short «concat»));
              App Opapp
                [App Opapp
                   [Var (Long «List» (Short «genlist»));
                    Fun «v3»
                      (App Opapp
                         [App Opapp
                            [Var (Long «List» (Short «genlist»));
                             Fun «v2»
                               (Con NONE
                                  [App (Arith Add IntT)
                                     [Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v3»); Var (Short «v2»)])
                                        (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                           (Lit (IntLit 0)) (Var (Short «k»))); Lit (IntLit 1)];
                                   App Opapp
                                     [App Opapp
                                        [Var (Short «clos_to_bvl_generate_partial_app_closure_fn»); Var (Short «v3»)];
                                      Var (Short «v2»)]])]; Var (Short «v3»)])]; Var (Short «v4»)]]]]) -/
def clos_to_bvl_init_code_v : v :=
  Closure (merge_env from_closProg_env_131 (merge_env from_bvlProg_env_167 init_env)) (implode (lit "v4"))
    (ast.App Opapp
      [Ident («namespace».Short (implode (lit "sptree_fromlist_1"))),
        ast.App ListAppend
          [ast.App Opapp
              [ast.App Opapp
                  [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "genlist")))),
                    Fun (implode (lit "v1"))
                      (Con none
                        [ast.App (Arith ast.Add IntT)
                            [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 2))],
                          ast.App Opapp
                            [ast.App Opapp
                                [Ident («namespace».Short (implode (lit "clos_to_bvl_generate_generic_app"))),
                                  Ident («namespace».Short (implode (lit "v4")))],
                              Ident («namespace».Short (implode (lit "v1")))]])],
                Ident («namespace».Short (implode (lit "v4")))],
            ast.App Opapp
              [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "concat")))),
                ast.App Opapp
                  [ast.App Opapp
                      [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "genlist")))),
                        Fun (implode (lit "v3"))
                          (ast.App Opapp
                            [ast.App Opapp
                                [Ident
                                    («namespace».Long (implode (lit "List"))
                                      («namespace».Short (implode (lit "genlist")))),
                                  Fun (implode (lit "v2"))
                                    (Con none
                                      [ast.App (Arith ast.Add IntT)
                                          [ast.Let (some (implode (lit "k")))
                                              (ast.App (Arith ast.Sub IntT)
                                                [Ident («namespace».Short (implode (lit "v3"))),
                                                  Ident («namespace».Short (implode (lit "v2")))])
                                              (ast.If
                                                (ast.App (Test (Compare Lt) IntT)
                                                  [Ident («namespace».Short (implode (lit "k"))),
                                                    Lit (IntLit (int_of_num 0))])
                                                (Lit (IntLit (int_of_num 0)))
                                                (Ident («namespace».Short (implode (lit "k"))))),
                                            Lit (IntLit (int_of_num 1))],
                                        ast.App Opapp
                                          [ast.App Opapp
                                              [Ident
                                                  («namespace».Short
                                                    (implode (lit "clos_to_bvl_generate_partial_app_closure_fn"))),
                                                Ident («namespace».Short (implode (lit "v3")))],
                                            Ident («namespace».Short (implode (lit "v2")))]])],
                              Ident («namespace».Short (implode (lit "v3")))])],
                    Ident («namespace».Short (implode (lit "v4")))]]]])

/- HOL4: from_closProg_env_132 = write «clos_to_bvl_init_code» clos_to_bvl_init_code_v from_closProg_env_131 -/
def from_closProg_env_132 : sem_env v :=
  write (implode (lit "clos_to_bvl_init_code")) clos_to_bvl_init_code_v from_closProg_env_131

/- HOL4: clos_to_bvl_partial_app_fn_location_v =
  Closure (merge_env from_closProg_env_132 (merge_env from_bvlProg_env_167 init_env)) «v1»
    (Fun «v3»
       (Fun «v2»
          (App (Arith Add IntT)
             [App (Arith Add IntT)
                [Var (Short «v1»);
                 App (Arith (Div RoundDown) IntT)
                   [App (Arith Mul IntT)
                      [Var (Short «v3»);
                       Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v3»); Lit (IntLit 1)])
                         (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                            (Var (Short «k»)))]; Lit (IntLit 2)]]; Var (Short «v2»)]))) -/
def clos_to_bvl_partial_app_fn_location_v : v :=
  Closure (merge_env from_closProg_env_132 (merge_env from_bvlProg_env_167 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v3"))
      (Fun (implode (lit "v2"))
        (ast.App (Arith ast.Add IntT)
          [ast.App (Arith ast.Add IntT)
              [Ident («namespace».Short (implode (lit "v1"))),
                ast.App (Arith (ast.Div RoundDown) IntT)
                  [ast.App (Arith ast.Mul IntT)
                      [Ident («namespace».Short (implode (lit "v3"))),
                        ast.Let (some (implode (lit "k")))
                          (ast.App (Arith ast.Sub IntT)
                            [Ident («namespace».Short (implode (lit "v3"))), Lit (IntLit (int_of_num 1))])
                          (ast.If
                            (ast.App (Test (Compare Lt) IntT)
                              [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                            (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k")))))],
                    Lit (IntLit (int_of_num 2))]],
            Ident («namespace».Short (implode (lit "v2")))])))

/- HOL4: from_closProg_env_133 =
  write «clos_to_bvl_partial_app_fn_location» clos_to_bvl_partial_app_fn_location_v from_closProg_env_132 -/
def from_closProg_env_133 : sem_env v :=
  write (implode (lit "clos_to_bvl_partial_app_fn_location")) clos_to_bvl_partial_app_fn_location_v
    from_closProg_env_132

/- HOL4: clos_to_bvl_compile_prog_v =
  Closure (merge_env from_closProg_env_133 (merge_env from_bvlProg_env_167 init_env)) «v20»
    (Fun «v21»
       (Let (SOME «v19»)
          (App Opapp
             [App Opapp
                [Var (Long «explorerProg» (Short «get_src_names»));
                 App Opapp
                   [App Opapp
                      [Var (Long «List» (Short «map»));
                       App Opapp
                         [App Opapp [Var (Short «o»); Var (Short «fst»)];
                          App Opapp [App Opapp [Var (Short «o»); Var (Short «snd»)]; Var (Short «snd»)]]];
                    Var (Short «v21»)]]; Con (SOME (Short «Ln»)) []])
          (Let (SOME «v18»)
             (App Opapp
                [App Opapp
                   [App Opapp [Var (Short «clos_to_bvl_compile_exps»); Var (Short «v20»)];
                    App Opapp
                      [App Opapp
                         [Var (Long «List» (Short «map»));
                          App Opapp
                            [App Opapp [Var (Short «o»); Var (Short «fst»)];
                             App Opapp [App Opapp [Var (Short «o»); Var (Short «snd»)]; Var (Short «snd»)]]];
                       Var (Short «v21»)]]; Con (SOME (Short «[]»)) []])
             (Mat (Var (Short «v18»))
                [(Pcon NONE [Pvar «v17»; Pvar «v16»],
                  App ListAppend
                    [App Opapp
                       [App Opapp
                          [App Opapp
                             [Var (Long «from_bvlProg» (Short «list_map2_2»));
                              Fun «v10»
                                (Mat (Var (Short «v10»))
                                   [(Pcon NONE [Pvar «v9»; Pvar «v8»],
                                     Mat (Var (Short «v8»))
                                       [(Pcon NONE [Pvar «v7»; Pvar «v6»],
                                         Mat (Var (Short «v6»))
                                           [(Pcon NONE [Pvar «v5»; Pvar «v4»],
                                             Fun «v3»
                                               (Con NONE
                                                  [App (Arith Add IntT)
                                                     [Var (Short «v9»);
                                                      App Opapp [Var (Short «clos_to_bvl_num_stubs»); Var (Short «v20»)]];
                                                   Con NONE
                                                     [Var (Short «v7»);
                                                      Con NONE
                                                        [Var (Short «v3»);
                                                         Mat (Var (Short «v4»))
                                                           [(Pcon (SOME (Long «explorerProg» (Short «Metadata»)))
                                                               [Pvar «v2»; Pvar «v1»],
                                                             Con (SOME (Long «explorerProg» (Short «Metadata»)))
                                                               [If
                                                                  (App (Test Equal StrT)
                                                                     [Var (Short «v2»); Lit (StrLit «»)])
                                                                  (App Opapp
                                                                     [App Opapp
                                                                        [App Opapp
                                                                           [Var (Short «misc_lookup_any»);
                                                                            Var (Short «v9»)]; Var (Short «v19»)];
                                                                      Lit (StrLit «unknown_clos_fun»)])
                                                                  (Var (Short «v2»)); Var (Short «v1»)])]]]]))])])])];
                           Var (Short «v21»)]; Var (Short «v17»)];
                     App Opapp
                       [App Opapp
                          [Var (Long «List» (Short «map»));
                           Fun «v15»
                             (Mat (Var (Short «v15»))
                                [(Pcon NONE [Pvar «v14»; Pvar «v13»],
                                  Mat (Var (Short «v13»))
                                    [(Pcon NONE [Pvar «v12»; Pvar «v11»],
                                      Con NONE
                                        [Var (Short «v14»);
                                         Con NONE
                                           [Var (Short «v12»);
                                            Con NONE
                                              [Var (Short «v11»);
                                               Con (SOME (Long «explorerProg» (Short «Metadata»)))
                                                 [App Opapp
                                                    [App Opapp
                                                       [App Opapp
                                                          [Var (Short «misc_lookup_any»);
                                                           Let (SOME «k»)
                                                             (App (Arith Sub IntT)
                                                                [Var (Short «v14»);
                                                                 App Opapp
                                                                   [Var (Short «clos_to_bvl_num_stubs»);
                                                                    Var (Short «v20»)]])
                                                             (If
                                                                (App (Test (Compare Lt) IntT)
                                                                   [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                                                                (Var (Short «k»)))]; Var (Short «v19»)];
                                                     Lit (StrLit «unknown_clos_fun»)]; Con (SOME (Short «[]»)) []]]]])])])];
                        Var (Short «v16»)]])])))) -/
def clos_to_bvl_compile_prog_v : v :=
  Closure (merge_env from_closProg_env_133 (merge_env from_bvlProg_env_167 init_env)) (implode (lit "v20"))
    (Fun (implode (lit "v21"))
      (ast.Let (some (implode (lit "v19")))
        (ast.App Opapp
          [ast.App Opapp
              [Ident
                  («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "get_src_names")))),
                ast.App Opapp
                  [ast.App Opapp
                      [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                        ast.App Opapp
                          [ast.App Opapp
                              [Ident («namespace».Short (implode (lit "o"))),
                                Ident («namespace».Short (implode (lit "fst")))],
                            ast.App Opapp
                              [ast.App Opapp
                                  [Ident («namespace».Short (implode (lit "o"))),
                                    Ident («namespace».Short (implode (lit "snd")))],
                                Ident («namespace».Short (implode (lit "snd")))]]],
                    Ident («namespace».Short (implode (lit "v21")))]],
            Con (some («namespace».Short (implode (lit "Ln")))) []])
        (ast.Let (some (implode (lit "v18")))
          (ast.App Opapp
            [ast.App Opapp
                [ast.App Opapp
                    [Ident («namespace».Short (implode (lit "clos_to_bvl_compile_exps"))),
                      Ident («namespace».Short (implode (lit "v20")))],
                  ast.App Opapp
                    [ast.App Opapp
                        [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                          ast.App Opapp
                            [ast.App Opapp
                                [Ident («namespace».Short (implode (lit "o"))),
                                  Ident («namespace».Short (implode (lit "fst")))],
                              ast.App Opapp
                                [ast.App Opapp
                                    [Ident («namespace».Short (implode (lit "o"))),
                                      Ident («namespace».Short (implode (lit "snd")))],
                                  Ident («namespace».Short (implode (lit "snd")))]]],
                      Ident («namespace».Short (implode (lit "v21")))]],
              Con (some («namespace».Short (implode (lit "[]")))) []])
          (Mat (Ident («namespace».Short (implode (lit "v18"))))
            [(Pcon none [Pvar (implode (lit "v17")), Pvar (implode (lit "v16"))],
                ast.App ListAppend
                  [ast.App Opapp
                      [ast.App Opapp
                          [ast.App Opapp
                              [Ident
                                  («namespace».Long (implode (lit "from_bvlProg"))
                                    («namespace».Short (implode (lit "list_map2_2")))),
                                Fun (implode (lit "v10"))
                                  (Mat (Ident («namespace».Short (implode (lit "v10"))))
                                    [(Pcon none [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
                                        Mat (Ident («namespace».Short (implode (lit "v8"))))
                                          [(Pcon none [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
                                              Mat (Ident («namespace».Short (implode (lit "v6"))))
                                                [(Pcon none [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                                                    Fun (implode (lit "v3"))
                                                      (Con none
                                                        [ast.App (Arith ast.Add IntT)
                                                            [Ident («namespace».Short (implode (lit "v9"))),
                                                              ast.App Opapp
                                                                [Ident
                                                                    («namespace».Short
                                                                      (implode (lit "clos_to_bvl_num_stubs"))),
                                                                  Ident («namespace».Short (implode (lit "v20")))]],
                                                          Con none
                                                            [Ident («namespace».Short (implode (lit "v7"))),
                                                              Con none
                                                                [Ident («namespace».Short (implode (lit "v3"))),
                                                                  Mat (Ident («namespace».Short (implode (lit "v4"))))
                                                                    [(Pcon
                                                                          (some
                                                                            («namespace».Long
                                                                              (implode (lit "explorerProg"))
                                                                              («namespace».Short
                                                                                (implode (lit "Metadata")))))
                                                                          [Pvar (implode (lit "v2")),
                                                                            Pvar (implode (lit "v1"))],
                                                                        Con
                                                                          (some
                                                                            («namespace».Long
                                                                              (implode (lit "explorerProg"))
                                                                              («namespace».Short
                                                                                (implode (lit "Metadata")))))
                                                                          [ast.If
                                                                              (ast.App (Test ast.Equal StrT)
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v2"))),
                                                                                  Lit (StrLit (implode []))])
                                                                              (ast.App Opapp
                                                                                [ast.App Opapp
                                                                                    [ast.App Opapp
                                                                                        [Ident
                                                                                            («namespace».Short
                                                                                              (implode
                                                                                                (lit
                                                                                                  "misc_lookup_any"))),
                                                                                          Ident
                                                                                            («namespace».Short
                                                                                              (implode (lit "v9")))],
                                                                                      Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "v19")))],
                                                                                  Lit
                                                                                    (StrLit
                                                                                      (implode
                                                                                        (lit "unknown_clos_fun")))])
                                                                              (Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v2")))),
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v1")))])]]]]))])])])],
                            Ident («namespace».Short (implode (lit "v21")))],
                        Ident («namespace».Short (implode (lit "v17")))],
                    ast.App Opapp
                      [ast.App Opapp
                          [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                            Fun (implode (lit "v15"))
                              (Mat (Ident («namespace».Short (implode (lit "v15"))))
                                [(Pcon none [Pvar (implode (lit "v14")), Pvar (implode (lit "v13"))],
                                    Mat (Ident («namespace».Short (implode (lit "v13"))))
                                      [(Pcon none [Pvar (implode (lit "v12")), Pvar (implode (lit "v11"))],
                                          Con none
                                            [Ident («namespace».Short (implode (lit "v14"))),
                                              Con none
                                                [Ident («namespace».Short (implode (lit "v12"))),
                                                  Con none
                                                    [Ident («namespace».Short (implode (lit "v11"))),
                                                      Con
                                                        (some
                                                          («namespace».Long (implode (lit "explorerProg"))
                                                            («namespace».Short (implode (lit "Metadata")))))
                                                        [ast.App Opapp
                                                            [ast.App Opapp
                                                                [ast.App Opapp
                                                                    [Ident
                                                                        («namespace».Short
                                                                          (implode (lit "misc_lookup_any"))),
                                                                      ast.Let (some (implode (lit "k")))
                                                                        (ast.App (Arith ast.Sub IntT)
                                                                          [Ident
                                                                              («namespace».Short (implode (lit "v14"))),
                                                                            ast.App Opapp
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode
                                                                                      (lit "clos_to_bvl_num_stubs"))),
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v20")))]])
                                                                        (ast.If
                                                                          (ast.App (Test (Compare Lt) IntT)
                                                                            [Ident
                                                                                («namespace».Short (implode (lit "k"))),
                                                                              Lit (IntLit (int_of_num 0))])
                                                                          (Lit (IntLit (int_of_num 0)))
                                                                          (Ident
                                                                            («namespace».Short (implode (lit "k")))))],
                                                                  Ident («namespace».Short (implode (lit "v19")))],
                                                              Lit (StrLit (implode (lit "unknown_clos_fun")))],
                                                          Con (some («namespace».Short (implode (lit "[]"))))
                                                            []]]]])])])],
                        Ident («namespace».Short (implode (lit "v16")))]])]))))

/- HOL4: from_closProg_env_134 = write «clos_to_bvl_compile_prog» clos_to_bvl_compile_prog_v from_closProg_env_133 -/
def from_closProg_env_134 : sem_env v :=
  write (implode (lit "clos_to_bvl_compile_prog")) clos_to_bvl_compile_prog_v from_closProg_env_133

/- HOL4: NUM partial_app_label_table_loc clos_to_bvl_partial_app_label_table_loc_v ∧
  ∀refs po. ∃refs' po'.
    eval_rel (build_state refs po) (merge_env from_closProg_env_134 (merge_env from_bvlProg_env_167 init_env))
      (Lit (IntLit 0)) (build_state (refs ++ refs') po') clos_to_bvl_partial_app_label_table_loc_v ∧
    (no_change_refs (Lit (IntLit 0)) ⇒ refs' = []) -/
/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
def clos_to_bvl_partial_app_label_table_loc_v : v := (HOL.Aux.specPick fun x => NUM partial_app_label_table_loc x ∧
  ∀ (refs : List (store_v v)) (po : Nat → Nat → Prop),
    ∃ refs' po',
      eval_rel (build_state refs po) (merge_env from_closProg_env_134 (merge_env from_bvlProg_env_167 init_env))
          (Lit (IntLit (int_of_num 0))) (build_state (APPEND refs refs') po') x ∧
        (no_change_refs (Lit (IntLit (int_of_num 0))) → refs' = [])).val

/- HOL4: from_closProg_env_135 =
  write «clos_to_bvl_partial_app_label_table_loc» clos_to_bvl_partial_app_label_table_loc_v from_closProg_env_134 -/
def from_closProg_env_135 : sem_env v :=
  write (implode (lit "clos_to_bvl_partial_app_label_table_loc")) clos_to_bvl_partial_app_label_table_loc_v
    from_closProg_env_134

/- HOL4: NUM tuple_tag backend_common_tuple_tag_v ∧
  ∀refs po. ∃refs' po'.
    eval_rel (build_state refs po) (merge_env from_closProg_env_135 (merge_env from_bvlProg_env_167 init_env))
      (Lit (IntLit 0)) (build_state (refs ++ refs') po') backend_common_tuple_tag_v ∧
    (no_change_refs (Lit (IntLit 0)) ⇒ refs' = []) -/
/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
def backend_common_tuple_tag_v : v := (HOL.Aux.specPick fun x => NUM tuple_tag x ∧
  ∀ (refs : List (store_v v)) (po : Nat → Nat → Prop),
    ∃ refs' po',
      eval_rel (build_state refs po) (merge_env from_closProg_env_135 (merge_env from_bvlProg_env_167 init_env))
          (Lit (IntLit (int_of_num 0))) (build_state (APPEND refs refs') po') x ∧
        (no_change_refs (Lit (IntLit (int_of_num 0))) → refs' = [])).val

/- HOL4: from_closProg_env_136 = write «backend_common_tuple_tag» backend_common_tuple_tag_v from_closProg_env_135 -/
def from_closProg_env_136 : sem_env v :=
  write (implode (lit "backend_common_tuple_tag")) backend_common_tuple_tag_v from_closProg_env_135

/- HOL4: clos_to_bvl_init_globals_v =
  Closure (merge_env from_closProg_env_136 (merge_env from_bvlProg_env_167 init_env)) «v3»
    (Fun «v4»
       (Con (SOME (Long «explorerProg» (Short «Let_1»)))
          [Con (SOME (Short «::»))
             [Con (SOME (Long «explorerProg» (Short «Op»)))
                [Con (SOME (Long «explorerProg» (Short «Globop»)))
                   [Con (SOME (Long «explorerProg» (Short «Allocglobal»))) []];
                 Con (SOME (Short «::»))
                   [Con (SOME (Long «explorerProg» (Short «Op»)))
                      [Con (SOME (Long «explorerProg» (Short «Intop»)))
                         [Con (SOME (Long «explorerProg» (Short «Const_2»))) [Lit (IntLit 1)]];
                       Con (SOME (Short «[]»)) []]; Con (SOME (Short «[]»)) []]]; Con (SOME (Short «[]»)) []];
           Con (SOME (Long «explorerProg» (Short «Let_1»)))
             [Con (SOME (Short «::»))
                [Con (SOME (Long «explorerProg» (Short «Op»)))
                   [Con (SOME (Long «explorerProg» (Short «Globop»)))
                      [Con (SOME (Long «explorerProg» (Short «Setglobal»)))
                         [Var (Short «clos_to_bvl_partial_app_label_table_loc»)]];
                    Con (SOME (Short «::»))
                      [Con (SOME (Long «explorerProg» (Short «Op»)))
                         [Con (SOME (Long «explorerProg» (Short «Blockop»)))
                            [Con (SOME (Long «explorerProg» (Short «Cons_1»))) [Var (Short «backend_common_tuple_tag»)]];
                          App Opapp
                            [Var (Long «List» (Short «rev»));
                             App Opapp
                               [App Opapp
                                  [Var (Long «List» (Short «genlist»));
                                   Fun «v2»
                                     (Con (SOME (Long «explorerProg» (Short «Op»)))
                                        [Con (SOME (Long «explorerProg» (Short «Blockop»)))
                                           [Con (SOME (Long «explorerProg» (Short «Cons_1»)))
                                              [Var (Short «backend_common_tuple_tag»)]];
                                         App Opapp
                                           [Var (Long «List» (Short «rev»));
                                            App Opapp
                                              [App Opapp
                                                 [Var (Long «List» (Short «genlist»));
                                                  Fun «v1»
                                                    (App Opapp
                                                       [Var (Short «clos_to_bvl_mk_label»);
                                                        App Opapp
                                                          [App Opapp
                                                             [App Opapp
                                                                [Var (Short «clos_to_bvl_partial_app_fn_location»);
                                                                 Var (Short «v3»)]; Var (Short «v2»)]; Var (Short «v1»)]])];
                                               Var (Short «v2»)]]])]; Var (Short «v3»)]]]; Con (SOME (Short «[]»)) []]];
                 Con (SOME (Short «[]»)) []];
              Con (SOME (Long «explorerProg» (Short «Call_2»)))
                [Lit (IntLit 0); Con (SOME (Short «Some»)) [Var (Short «v4»)]; Con (SOME (Short «[]»)) []]]])) -/
def clos_to_bvl_init_globals_v : v :=
  Closure (merge_env from_closProg_env_136 (merge_env from_bvlProg_env_167 init_env)) (implode (lit "v3"))
    (Fun (implode (lit "v4"))
      (Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_1")))))
        [Con (some («namespace».Short (implode (lit "::"))))
            [Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op")))))
                [Con
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Globop")))))
                    [Con
                        (some
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "Allocglobal")))))
                        []],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Con
                        (some
                          («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op")))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Intop")))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Const_2")))))
                                [Lit (IntLit (int_of_num 1))]],
                          Con (some («namespace».Short (implode (lit "[]")))) []],
                      Con (some («namespace».Short (implode (lit "[]")))) []]],
              Con (some («namespace».Short (implode (lit "[]")))) []],
          Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_1")))))
            [Con (some («namespace».Short (implode (lit "::"))))
                [Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op")))))
                    [Con
                        (some
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "Globop")))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Setglobal")))))
                            [Ident («namespace».Short (implode (lit "clos_to_bvl_partial_app_label_table_loc")))]],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Op")))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Blockop")))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "Cons_1")))))
                                    [Ident («namespace».Short (implode (lit "backend_common_tuple_tag")))]],
                              ast.App Opapp
                                [Ident
                                    («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "rev")))),
                                  ast.App Opapp
                                    [ast.App Opapp
                                        [Ident
                                            («namespace».Long (implode (lit "List"))
                                              («namespace».Short (implode (lit "genlist")))),
                                          Fun (implode (lit "v2"))
                                            (Con
                                              (some
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "Op")))))
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "explorerProg"))
                                                      («namespace».Short (implode (lit "Blockop")))))
                                                  [Con
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "Cons_1")))))
                                                      [Ident
                                                          («namespace».Short
                                                            (implode (lit "backend_common_tuple_tag")))]],
                                                ast.App Opapp
                                                  [Ident
                                                      («namespace».Long (implode (lit "List"))
                                                        («namespace».Short (implode (lit "rev")))),
                                                    ast.App Opapp
                                                      [ast.App Opapp
                                                          [Ident
                                                              («namespace».Long (implode (lit "List"))
                                                                («namespace».Short (implode (lit "genlist")))),
                                                            Fun (implode (lit "v1"))
                                                              (ast.App Opapp
                                                                [Ident
                                                                    («namespace».Short
                                                                      (implode (lit "clos_to_bvl_mk_label"))),
                                                                  ast.App Opapp
                                                                    [ast.App Opapp
                                                                        [ast.App Opapp
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode
                                                                                    (lit
                                                                                      "clos_to_bvl_partial_app_fn_location"))),
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v3")))],
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v2")))],
                                                                      Ident
                                                                        («namespace».Short (implode (lit "v1")))]])],
                                                        Ident («namespace».Short (implode (lit "v2")))]]])],
                                      Ident («namespace».Short (implode (lit "v3")))]]],
                          Con (some («namespace».Short (implode (lit "[]")))) []]],
                  Con (some («namespace».Short (implode (lit "[]")))) []],
              Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Call_2")))))
                [Lit (IntLit (int_of_num 0)),
                  Con (some («namespace».Short (implode (lit "Some"))))
                    [Ident («namespace».Short (implode (lit "v4")))],
                  Con (some («namespace».Short (implode (lit "[]")))) []]]]))

/- HOL4: from_closProg_env_137 = write «clos_to_bvl_init_globals» clos_to_bvl_init_globals_v from_closProg_env_136 -/
def from_closProg_env_137 : sem_env v :=
  write (implode (lit "clos_to_bvl_init_globals")) clos_to_bvl_init_globals_v from_closProg_env_136

/- HOL4: BVL_EXP_TYPE force_thunk_code clos_to_bvl_force_thunk_code_v ∧
  ∀refs po. ∃refs' po'.
    eval_rel (build_state refs po) (merge_env from_closProg_env_137 (merge_env from_bvlProg_env_167 init_env))
      (Con (SOME (Long «explorerProg» (Short «If_2»)))
         [Con (SOME (Long «explorerProg» (Short «Op»)))
            [Con (SOME (Long «explorerProg» (Short «Blockop»)))
               [Con (SOME (Long «explorerProg» (Short «Equalconst»)))
                  [Con (SOME (Long «explorerProg» (Short «Int_1»))) [Lit (IntLit 0)]]];
             Con (SOME (Short «::»))
               [Con (SOME (Long «explorerProg» (Short «Op»)))
                  [Con (SOME (Long «explorerProg» (Short «Blockop»)))
                     [Con (SOME (Long «explorerProg» (Short «Elemat»))) [Lit (IntLit 1)]];
                   Con (SOME (Short «::»))
                     [Con (SOME (Long «explorerProg» (Short «Var_1»))) [Lit (IntLit 1)]; Con (SOME (Short «[]»)) []]];
                Con (SOME (Short «[]»)) []]];
          Con (SOME (Long «explorerProg» (Short «Let_1»)))
            [Con (SOME (Short «::»))
               [Con (SOME (Long «explorerProg» (Short «Call_2»)))
                  [Lit (IntLit 0); Con (SOME (Short «None»)) [];
                   Con (SOME (Short «::»))
                     [Con (SOME (Long «explorerProg» (Short «Op»)))
                        [Con (SOME (Long «explorerProg» (Short «Blockop»)))
                           [Con (SOME (Long «explorerProg» (Short «Cons_1»))) [Lit (IntLit 0)]];
                         Con (SOME (Short «[]»)) []];
                      Con (SOME (Short «::»))
                        [Con (SOME (Long «explorerProg» (Short «Var_1»))) [Lit (IntLit 1)];
                         Con (SOME (Short «::»))
                           [Con (SOME (Long «explorerProg» (Short «Op»)))
                              [Con (SOME (Long «explorerProg» (Short «Blockop»)))
                                 [Con (SOME (Long «explorerProg» (Short «Elemat»))) [Lit (IntLit 0)]];
                               Con (SOME (Short «::»))
                                 [Con (SOME (Long «explorerProg» (Short «Var_1»))) [Lit (IntLit 1)];
                                  Con (SOME (Short «[]»)) []]]; Con (SOME (Short «[]»)) []]]]];
                Con (SOME (Short «[]»)) []];
             Con (SOME (Long «explorerProg» (Short «Let_1»)))
               [Con (SOME (Short «::»))
                  [Con (SOME (Long «explorerProg» (Short «Op»)))
                     [Con (SOME (Long «explorerProg» (Short «Thunkop»)))
                        [Con (SOME (Long «Ast» (Short «Updatethunk»))) [Con (SOME (Long «Ast» (Short «Evaluated»))) []]];
                      Con (SOME (Short «::»))
                        [Con (SOME (Long «explorerProg» (Short «Var_1»))) [Lit (IntLit 0)];
                         Con (SOME (Short «::»))
                           [Con (SOME (Long «explorerProg» (Short «Var_1»))) [Lit (IntLit 1)];
                            Con (SOME (Short «[]»)) []]]]; Con (SOME (Short «[]»)) []];
                Con (SOME (Long «explorerProg» (Short «Var_1»))) [Lit (IntLit 1)]]];
          Con (SOME (Long «explorerProg» (Short «Let_1»)))
            [Con (SOME (Short «::»))
               [Con (SOME (Long «explorerProg» (Short «Call_2»)))
                  [Lit (IntLit 0); Con (SOME (Short «Some»)) [Lit (IntLit 0)];
                   Con (SOME (Short «::»))
                     [Con (SOME (Long «explorerProg» (Short «Op»)))
                        [Con (SOME (Long «explorerProg» (Short «Blockop»)))
                           [Con (SOME (Long «explorerProg» (Short «Cons_1»))) [Lit (IntLit 0)]];
                         Con (SOME (Short «[]»)) []];
                      Con (SOME (Short «::»))
                        [Con (SOME (Long «explorerProg» (Short «Var_1»))) [Lit (IntLit 1)]; Con (SOME (Short «[]»)) []]]];
                Con (SOME (Short «[]»)) []];
             Con (SOME (Long «explorerProg» (Short «Let_1»)))
               [Con (SOME (Short «::»))
                  [Con (SOME (Long «explorerProg» (Short «Op»)))
                     [Con (SOME (Long «explorerProg» (Short «Thunkop»)))
                        [Con (SOME (Long «Ast» (Short «Updatethunk»))) [Con (SOME (Long «Ast» (Short «Evaluated»))) []]];
                      Con (SOME (Short «::»))
                        [Con (SOME (Long «explorerProg» (Short «Var_1»))) [Lit (IntLit 0)];
                         Con (SOME (Short «::»))
                           [Con (SOME (Long «explorerProg» (Short «Var_1»))) [Lit (IntLit 1)];
                            Con (SOME (Short «[]»)) []]]]; Con (SOME (Short «[]»)) []];
                Con (SOME (Long «explorerProg» (Short «Var_1»))) [Lit (IntLit 1)]]]]) (build_state (refs ++ refs') po')
      clos_to_bvl_force_thunk_code_v ∧
    (no_change_refs
       (Con (SOME (Long «explorerProg» (Short «If_2»)))
          [Con (SOME (Long «explorerProg» (Short «Op»)))
             [Con (SOME (Long «explorerProg» (Short «Blockop»)))
                [Con (SOME (Long «explorerProg» (Short «Equalconst»)))
                   [Con (SOME (Long «explorerProg» (Short «Int_1»))) [Lit (IntLit 0)]]];
              Con (SOME (Short «::»))
                [Con (SOME (Long «explorerProg» (Short «Op»)))
                   [Con (SOME (Long «explorerProg» (Short «Blockop»)))
                      [Con (SOME (Long «explorerProg» (Short «Elemat»))) [Lit (IntLit 1)]];
                    Con (SOME (Short «::»))
                      [Con (SOME (Long «explorerProg» (Short «Var_1»))) [Lit (IntLit 1)]; Con (SOME (Short «[]»)) []]];
                 Con (SOME (Short «[]»)) []]];
           Con (SOME (Long «explorerProg» (Short «Let_1»)))
             [Con (SOME (Short «::»))
                [Con (SOME (Long «explorerProg» (Short «Call_2»)))
                   [Lit (IntLit 0); Con (SOME (Short «None»)) [];
                    Con (SOME (Short «::»))
                      [Con (SOME (Long «explorerProg» (Short «Op»)))
                         [Con (SOME (Long «explorerProg» (Short «Blockop»)))
                            [Con (SOME (Long «explorerProg» (Short «Cons_1»))) [Lit (IntLit 0)]];
                          Con (SOME (Short «[]»)) []];
                       Con (SOME (Short «::»))
                         [Con (SOME (Long «explorerProg» (Short «Var_1»))) [Lit (IntLit 1)];
                          Con (SOME (Short «::»))
                            [Con (SOME (Long «explorerProg» (Short «Op»)))
                               [Con (SOME (Long «explorerProg» (Short «Blockop»)))
                                  [Con (SOME (Long «explorerProg» (Short «Elemat»))) [Lit (IntLit 0)]];
                                Con (SOME (Short «::»))
                                  [Con (SOME (Long «explorerProg» (Short «Var_1»))) [Lit (IntLit 1)];
                                   Con (SOME (Short «[]»)) []]]; Con (SOME (Short «[]»)) []]]]];
                 Con (SOME (Short «[]»)) []];
              Con (SOME (Long «explorerProg» (Short «Let_1»)))
                [Con (SOME (Short «::»))
                   [Con (SOME (Long «explorerProg» (Short «Op»)))
                      [Con (SOME (Long «explorerProg» (Short «Thunkop»)))
                         [Con (SOME (Long «Ast» (Short «Updatethunk»))) [Con (SOME (Long «Ast» (Short «Evaluated»))) []]];
                       Con (SOME (Short «::»))
                         [Con (SOME (Long «explorerProg» (Short «Var_1»))) [Lit (IntLit 0)];
                          Con (SOME (Short «::»))
                            [Con (SOME (Long «explorerProg» (Short «Var_1»))) [Lit (IntLit 1)];
                             Con (SOME (Short «[]»)) []]]]; Con (SOME (Short «[]»)) []];
                 Con (SOME (Long «explorerProg» (Short «Var_1»))) [Lit (IntLit 1)]]];
           Con (SOME (Long «explorerProg» (Short «Let_1»)))
             [Con (SOME (Short «::»))
                [Con (SOME (Long «explorerProg» (Short «Call_2»)))
                   [Lit (IntLit 0); Con (SOME (Short «Some»)) [Lit (IntLit 0)];
                    Con (SOME (Short «::»))
                      [Con (SOME (Long «explorerProg» (Short «Op»)))
                         [Con (SOME (Long «explorerProg» (Short «Blockop»)))
                            [Con (SOME (Long «explorerProg» (Short «Cons_1»))) [Lit (IntLit 0)]];
                          Con (SOME (Short «[]»)) []];
                       Con (SOME (Short «::»))
                         [Con (SOME (Long «explorerProg» (Short «Var_1»))) [Lit (IntLit 1)]; Con (SOME (Short «[]»)) []]]];
                 Con (SOME (Short «[]»)) []];
              Con (SOME (Long «explorerProg» (Short «Let_1»)))
                [Con (SOME (Short «::»))
                   [Con (SOME (Long «explorerProg» (Short «Op»)))
                      [Con (SOME (Long «explorerProg» (Short «Thunkop»)))
                         [Con (SOME (Long «Ast» (Short «Updatethunk»))) [Con (SOME (Long «Ast» (Short «Evaluated»))) []]];
                       Con (SOME (Short «::»))
                         [Con (SOME (Long «explorerProg» (Short «Var_1»))) [Lit (IntLit 0)];
                          Con (SOME (Short «::»))
                            [Con (SOME (Long «explorerProg» (Short «Var_1»))) [Lit (IntLit 1)];
                             Con (SOME (Short «[]»)) []]]]; Con (SOME (Short «[]»)) []];
                 Con (SOME (Long «explorerProg» (Short «Var_1»))) [Lit (IntLit 1)]]]]) ⇒
     refs' = []) -/
/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
def clos_to_bvl_force_thunk_code_v : v := (HOL.Aux.specPick fun x => BVL_EXP_TYPE force_thunk_code x ∧
  ∀ (refs : List (store_v v)) (po : Nat → Nat → Prop),
    ∃ refs' po',
      eval_rel (build_state refs po) (merge_env from_closProg_env_137 (merge_env from_bvlProg_env_167 init_env))
          (Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "If_2")))))
            [Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op")))))
                [Con
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Blockop")))))
                    [Con
                        (some
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "Equalconst")))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Int_1")))))
                            [Lit (IntLit (int_of_num 0))]]],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Con
                        (some
                          («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op")))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Blockop")))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Elemat")))))
                                [Lit (IntLit (int_of_num 1))]],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Var_1")))))
                                [Lit (IntLit (int_of_num 1))],
                              Con (some («namespace».Short (implode (lit "[]")))) []]],
                      Con (some («namespace».Short (implode (lit "[]")))) []]],
              Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_1")))))
                [Con (some («namespace».Short (implode (lit "::"))))
                    [Con
                        (some
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "Call_2")))))
                        [Lit (IntLit (int_of_num 0)), Con (some («namespace».Short (implode (lit "None")))) [],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Op")))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "Blockop")))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "Cons_1")))))
                                        [Lit (IntLit (int_of_num 0))]],
                                  Con (some («namespace».Short (implode (lit "[]")))) []],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "Var_1")))))
                                    [Lit (IntLit (int_of_num 1))],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "Op")))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "Blockop")))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "Elemat")))))
                                                [Lit (IntLit (int_of_num 0))]],
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "Var_1")))))
                                                [Lit (IntLit (int_of_num 1))],
                                              Con (some («namespace».Short (implode (lit "[]")))) []]],
                                      Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                      Con (some («namespace».Short (implode (lit "[]")))) []],
                  Con
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_1")))))
                    [Con (some («namespace».Short (implode (lit "::"))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Op")))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Thunkop")))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "Ast"))
                                        («namespace».Short (implode (lit "Updatethunk")))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "Ast"))
                                            («namespace».Short (implode (lit "Evaluated")))))
                                        []]],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "Var_1")))))
                                    [Lit (IntLit (int_of_num 0))],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "Var_1")))))
                                        [Lit (IntLit (int_of_num 1))],
                                      Con (some («namespace».Short (implode (lit "[]")))) []]]],
                          Con (some («namespace».Short (implode (lit "[]")))) []],
                      Con
                        (some
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "Var_1")))))
                        [Lit (IntLit (int_of_num 1))]]],
              Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_1")))))
                [Con (some («namespace».Short (implode (lit "::"))))
                    [Con
                        (some
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "Call_2")))))
                        [Lit (IntLit (int_of_num 0)),
                          Con (some («namespace».Short (implode (lit "Some")))) [Lit (IntLit (int_of_num 0))],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Op")))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "Blockop")))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "Cons_1")))))
                                        [Lit (IntLit (int_of_num 0))]],
                                  Con (some («namespace».Short (implode (lit "[]")))) []],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "Var_1")))))
                                    [Lit (IntLit (int_of_num 1))],
                                  Con (some («namespace».Short (implode (lit "[]")))) []]]],
                      Con (some («namespace».Short (implode (lit "[]")))) []],
                  Con
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_1")))))
                    [Con (some («namespace».Short (implode (lit "::"))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Op")))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Thunkop")))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "Ast"))
                                        («namespace».Short (implode (lit "Updatethunk")))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "Ast"))
                                            («namespace».Short (implode (lit "Evaluated")))))
                                        []]],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "Var_1")))))
                                    [Lit (IntLit (int_of_num 0))],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "Var_1")))))
                                        [Lit (IntLit (int_of_num 1))],
                                      Con (some («namespace».Short (implode (lit "[]")))) []]]],
                          Con (some («namespace».Short (implode (lit "[]")))) []],
                      Con
                        (some
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "Var_1")))))
                        [Lit (IntLit (int_of_num 1))]]]])
          (build_state (APPEND refs refs') po') x ∧
        (no_change_refs
            (Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "If_2")))))
              [Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op")))))
                  [Con
                      (some
                        («namespace».Long (implode (lit "explorerProg"))
                          («namespace».Short (implode (lit "Blockop")))))
                      [Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Equalconst")))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Int_1")))))
                              [Lit (IntLit (int_of_num 0))]]],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Op")))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Blockop")))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Elemat")))))
                                  [Lit (IntLit (int_of_num 1))]],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Var_1")))))
                                  [Lit (IntLit (int_of_num 1))],
                                Con (some («namespace».Short (implode (lit "[]")))) []]],
                        Con (some («namespace».Short (implode (lit "[]")))) []]],
                Con
                  (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_1")))))
                  [Con (some («namespace».Short (implode (lit "::"))))
                      [Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Call_2")))))
                          [Lit (IntLit (int_of_num 0)), Con (some («namespace».Short (implode (lit "None")))) [],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Op")))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Blockop")))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Cons_1")))))
                                          [Lit (IntLit (int_of_num 0))]],
                                    Con (some («namespace».Short (implode (lit "[]")))) []],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Var_1")))))
                                      [Lit (IntLit (int_of_num 1))],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Op")))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "Blockop")))))
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "explorerProg"))
                                                      («namespace».Short (implode (lit "Elemat")))))
                                                  [Lit (IntLit (int_of_num 0))]],
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "explorerProg"))
                                                      («namespace».Short (implode (lit "Var_1")))))
                                                  [Lit (IntLit (int_of_num 1))],
                                                Con (some («namespace».Short (implode (lit "[]")))) []]],
                                        Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                        Con (some («namespace».Short (implode (lit "[]")))) []],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_1")))))
                      [Con (some («namespace».Short (implode (lit "::"))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Op")))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Thunkop")))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "Ast"))
                                          («namespace».Short (implode (lit "Updatethunk")))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "Ast"))
                                              («namespace».Short (implode (lit "Evaluated")))))
                                          []]],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Var_1")))))
                                      [Lit (IntLit (int_of_num 0))],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Var_1")))))
                                          [Lit (IntLit (int_of_num 1))],
                                        Con (some («namespace».Short (implode (lit "[]")))) []]]],
                            Con (some («namespace».Short (implode (lit "[]")))) []],
                        Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Var_1")))))
                          [Lit (IntLit (int_of_num 1))]]],
                Con
                  (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_1")))))
                  [Con (some («namespace».Short (implode (lit "::"))))
                      [Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Call_2")))))
                          [Lit (IntLit (int_of_num 0)),
                            Con (some («namespace».Short (implode (lit "Some")))) [Lit (IntLit (int_of_num 0))],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Op")))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Blockop")))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Cons_1")))))
                                          [Lit (IntLit (int_of_num 0))]],
                                    Con (some («namespace».Short (implode (lit "[]")))) []],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Var_1")))))
                                      [Lit (IntLit (int_of_num 1))],
                                    Con (some («namespace».Short (implode (lit "[]")))) []]]],
                        Con (some («namespace».Short (implode (lit "[]")))) []],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_1")))))
                      [Con (some («namespace».Short (implode (lit "::"))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Op")))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Thunkop")))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "Ast"))
                                          («namespace».Short (implode (lit "Updatethunk")))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "Ast"))
                                              («namespace».Short (implode (lit "Evaluated")))))
                                          []]],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Var_1")))))
                                      [Lit (IntLit (int_of_num 0))],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Var_1")))))
                                          [Lit (IntLit (int_of_num 1))],
                                        Con (some («namespace».Short (implode (lit "[]")))) []]]],
                            Con (some («namespace».Short (implode (lit "[]")))) []],
                        Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Var_1")))))
                          [Lit (IntLit (int_of_num 1))]]]]) →
          refs' = [])).val

/- HOL4: from_closProg_env_138 =
  write «clos_to_bvl_force_thunk_code» clos_to_bvl_force_thunk_code_v from_closProg_env_137 -/
def from_closProg_env_138 : sem_env v :=
  write (implode (lit "clos_to_bvl_force_thunk_code")) clos_to_bvl_force_thunk_code_v from_closProg_env_137

/- HOL4: clos_to_bvl_code_split_v =
  Recclosure (merge_env from_closProg_env_138 (merge_env from_bvlProg_env_167 init_env))
    [(«clos_to_bvl_code_split»,«v3»,
      Fun «v4»
        (Fun «v5»
           (Mat (Var (Short «v3»))
              [(Pcon (SOME (Short «[]»)) [],Con NONE [Var (Short «v4»); Var (Short «v5»)]);
               (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
                App Opapp
                  [App Opapp
                     [App Opapp [Var (Short «clos_to_bvl_code_split»); Var (Short «v1»)];
                      Con (SOME (Short «::»)) [Var (Short «v2»); Var (Short «v5»)]]; Var (Short «v4»)])])))]
    «clos_to_bvl_code_split» -/
def clos_to_bvl_code_split_v : v :=
  Recclosure (merge_env from_closProg_env_138 (merge_env from_bvlProg_env_167 init_env))
    [(implode (lit "clos_to_bvl_code_split"), implode (lit "v3"),
        Fun (implode (lit "v4"))
          (Fun (implode (lit "v5"))
            (Mat (Ident («namespace».Short (implode (lit "v3"))))
              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                  Con none
                    [Ident («namespace».Short (implode (lit "v4"))), Ident («namespace».Short (implode (lit "v5")))]),
                (Pcon (some («namespace».Short (implode (lit "::"))))
                    [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                  ast.App Opapp
                    [ast.App Opapp
                        [ast.App Opapp
                            [Ident («namespace».Short (implode (lit "clos_to_bvl_code_split"))),
                              Ident («namespace».Short (implode (lit "v1")))],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Ident («namespace».Short (implode (lit "v2"))),
                              Ident («namespace».Short (implode (lit "v5")))]],
                      Ident («namespace».Short (implode (lit "v4")))])])))]
    (implode (lit "clos_to_bvl_code_split"))

/- HOL4: from_closProg_env_139 = write «clos_to_bvl_code_split» clos_to_bvl_code_split_v from_closProg_env_138 -/
def from_closProg_env_139 : sem_env v :=
  write (implode (lit "clos_to_bvl_code_split")) clos_to_bvl_code_split_v from_closProg_env_138

/- HOL4: clos_to_bvl_code_merge_v =
  Recclosure (merge_env from_closProg_env_139 (merge_env from_bvlProg_env_167 init_env))
    [(«clos_to_bvl_code_merge»,«v7»,
      Fun «v8»
        (Mat (Var (Short «v7»))
           [(Pcon (SOME (Short «[]»)) [],
             Mat (Var (Short «v8»))
               [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
                (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],Var (Short «v8»))]);
            (Pcon (SOME (Short «::»)) [Pvar «v6»; Pvar «v5»],
             Mat (Var (Short «v8»))
               [(Pcon (SOME (Short «[]»)) [],Var (Short «v7»));
                (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
                 If
                   (App (Test (Compare Lt) IntT)
                      [App Opapp [Var (Short «fst»); Var (Short «v6»)]; App Opapp [Var (Short «fst»); Var (Short «v4»)]])
                   (Con (SOME (Short «::»))
                      [Var (Short «v6»);
                       App Opapp [App Opapp [Var (Short «clos_to_bvl_code_merge»); Var (Short «v5»)]; Var (Short «v8»)]])
                   (Con (SOME (Short «::»))
                      [Var (Short «v4»);
                       App Opapp [App Opapp [Var (Short «clos_to_bvl_code_merge»); Var (Short «v7»)]; Var (Short «v3»)]]))])]))]
    «clos_to_bvl_code_merge» -/
def clos_to_bvl_code_merge_v : v :=
  Recclosure (merge_env from_closProg_env_139 (merge_env from_bvlProg_env_167 init_env))
    [(implode (lit "clos_to_bvl_code_merge"), implode (lit "v7"),
        Fun (implode (lit "v8"))
          (Mat (Ident («namespace».Short (implode (lit "v7"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                Mat (Ident («namespace».Short (implode (lit "v8"))))
                  [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                      Con (some («namespace».Short (implode (lit "[]")))) []),
                    (Pcon (some («namespace».Short (implode (lit "::"))))
                        [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                      Ident («namespace».Short (implode (lit "v8"))))]),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                Mat (Ident («namespace».Short (implode (lit "v8"))))
                  [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                      Ident («namespace».Short (implode (lit "v7")))),
                    (Pcon (some («namespace».Short (implode (lit "::"))))
                        [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                      ast.If
                        (ast.App (Test (Compare Lt) IntT)
                          [ast.App Opapp
                              [Ident («namespace».Short (implode (lit "fst"))),
                                Ident («namespace».Short (implode (lit "v6")))],
                            ast.App Opapp
                              [Ident («namespace».Short (implode (lit "fst"))),
                                Ident («namespace».Short (implode (lit "v4")))]])
                        (Con (some («namespace».Short (implode (lit "::"))))
                          [Ident («namespace».Short (implode (lit "v6"))),
                            ast.App Opapp
                              [ast.App Opapp
                                  [Ident («namespace».Short (implode (lit "clos_to_bvl_code_merge"))),
                                    Ident («namespace».Short (implode (lit "v5")))],
                                Ident («namespace».Short (implode (lit "v8")))]])
                        (Con (some («namespace».Short (implode (lit "::"))))
                          [Ident («namespace».Short (implode (lit "v4"))),
                            ast.App Opapp
                              [ast.App Opapp
                                  [Ident («namespace».Short (implode (lit "clos_to_bvl_code_merge"))),
                                    Ident («namespace».Short (implode (lit "v7")))],
                                Ident («namespace».Short (implode (lit "v3")))]]))])]))]
    (implode (lit "clos_to_bvl_code_merge"))

/- HOL4: from_closProg_env_140 = write «clos_to_bvl_code_merge» clos_to_bvl_code_merge_v from_closProg_env_139 -/
def from_closProg_env_140 : sem_env v :=
  write (implode (lit "clos_to_bvl_code_merge")) clos_to_bvl_code_merge_v from_closProg_env_139

/- HOL4: clos_to_bvl_code_sort_v =
  Recclosure (merge_env from_closProg_env_140 (merge_env from_bvlProg_env_167 init_env))
    [(«clos_to_bvl_code_sort»,«v8»,
      Mat (Var (Short «v8»))
        [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
         (Pcon (SOME (Short «::»)) [Pvar «v7»; Pvar «v6»],
          Mat (Var (Short «v6»))
            [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «::»)) [Var (Short «v7»); Con (SOME (Short «[]»)) []]);
             (Pcon (SOME (Short «::»)) [Pvar «v5»; Pvar «v4»],
              Let (SOME «v3»)
                (App Opapp
                   [App Opapp
                      [App Opapp [Var (Short «clos_to_bvl_code_split»); Var (Short «v4»)];
                       Con (SOME (Short «::»)) [Var (Short «v7»); Con (SOME (Short «[]»)) []]];
                    Con (SOME (Short «::»)) [Var (Short «v5»); Con (SOME (Short «[]»)) []]])
                (Mat (Var (Short «v3»))
                   [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                     App Opapp
                       [App Opapp
                          [Var (Short «clos_to_bvl_code_merge»);
                           App Opapp [Var (Short «clos_to_bvl_code_sort»); Var (Short «v2»)]];
                        App Opapp [Var (Short «clos_to_bvl_code_sort»); Var (Short «v1»)]])]))])])]
    «clos_to_bvl_code_sort» -/
def clos_to_bvl_code_sort_v : v :=
  Recclosure (merge_env from_closProg_env_140 (merge_env from_bvlProg_env_167 init_env))
    [(implode (lit "clos_to_bvl_code_sort"), implode (lit "v8"),
        Mat (Ident («namespace».Short (implode (lit "v8"))))
          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
              Con (some («namespace».Short (implode (lit "[]")))) []),
            (Pcon (some («namespace».Short (implode (lit "::"))))
                [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
              Mat (Ident («namespace».Short (implode (lit "v6"))))
                [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Ident («namespace».Short (implode (lit "v7"))),
                        Con (some («namespace».Short (implode (lit "[]")))) []]),
                  (Pcon (some («namespace».Short (implode (lit "::"))))
                      [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                    ast.Let (some (implode (lit "v3")))
                      (ast.App Opapp
                        [ast.App Opapp
                            [ast.App Opapp
                                [Ident («namespace».Short (implode (lit "clos_to_bvl_code_split"))),
                                  Ident («namespace».Short (implode (lit "v4")))],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Ident («namespace».Short (implode (lit "v7"))),
                                  Con (some («namespace».Short (implode (lit "[]")))) []]],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Ident («namespace».Short (implode (lit "v5"))),
                              Con (some («namespace».Short (implode (lit "[]")))) []]])
                      (Mat (Ident («namespace».Short (implode (lit "v3"))))
                        [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                            ast.App Opapp
                              [ast.App Opapp
                                  [Ident («namespace».Short (implode (lit "clos_to_bvl_code_merge"))),
                                    ast.App Opapp
                                      [Ident («namespace».Short (implode (lit "clos_to_bvl_code_sort"))),
                                        Ident («namespace».Short (implode (lit "v2")))]],
                                ast.App Opapp
                                  [Ident («namespace».Short (implode (lit "clos_to_bvl_code_sort"))),
                                    Ident («namespace».Short (implode (lit "v1")))]])]))])])]
    (implode (lit "clos_to_bvl_code_sort"))

/- HOL4: from_closProg_env_141 = write «clos_to_bvl_code_sort» clos_to_bvl_code_sort_v from_closProg_env_140 -/
def from_closProg_env_141 : sem_env v :=
  write (implode (lit "clos_to_bvl_code_sort")) clos_to_bvl_code_sort_v from_closProg_env_140

/- HOL4: clos_to_bvl_compile_v =
  Closure (merge_env from_closProg_env_141 (merge_env from_bvlProg_env_167 init_env)) «v16»
    (Fun «v17»
       (Let (SOME «v15»)
          (App Opapp [App Opapp [Var (Short «clos_to_bvl_compile_common»); Var (Short «v16»)]; Var (Short «v17»)])
          (Mat (Var (Short «v15»))
             [(Pcon NONE [Pvar «v14»; Pvar «v13»],
               Let (SOME «v12»)
                 (App Opapp
                    [Var (Short «clos_to_bvl_num_stubs»);
                     App Opapp
                       [Var (Long «from_labProg» (Short «clos_to_bvl_recordtypeconfigseldefmax_app»));
                        Var (Short «v14»)]])
                 (Let (SOME «v6»)
                    (App Opapp
                       [App Opapp
                          [Var (Long «List» (Short «map»));
                           Fun «v11»
                             (Mat (Var (Short «v11»))
                                [(Pcon NONE [Pvar «v10»; Pvar «v9»],
                                  Mat (Var (Short «v9»))
                                    [(Pcon NONE [Pvar «v8»; Pvar «v7»],
                                      Con NONE
                                        [Var (Short «v10»);
                                         Con NONE
                                           [Var (Short «v8»);
                                            Con NONE
                                              [Var (Short «v7»);
                                               Con (SOME (Long «explorerProg» (Short «Metadata»)))
                                                 [Lit (StrLit «bvl_stub»);
                                                  Con (SOME (Short «::»))
                                                    [Con (SOME (Long «explorerProg» (Short «Stub»))) [];
                                                     Con (SOME (Short «[]»)) []]]]]])])])];
                        App Opapp
                          [Var (Short «toalist»);
                           App Opapp
                             [Var (Short «clos_to_bvl_init_code»);
                              App Opapp
                                [Var (Long «from_labProg» (Short «clos_to_bvl_recordtypeconfigseldefmax_app»));
                                 Var (Short «v14»)]]]])
                    (Let (SOME «v5»)
                       (Con (SOME (Short «::»))
                          [Con NONE
                             [App (Arith Sub IntT) [Var (Short «v12»); Lit (IntLit 1)];
                              Con NONE
                                [Lit (IntLit 0);
                                 Con NONE
                                   [App Opapp
                                      [App Opapp
                                         [Var (Short «clos_to_bvl_init_globals»);
                                          App Opapp
                                            [Var
                                               (Long «from_labProg» (Short «clos_to_bvl_recordtypeconfigseldefmax_app»));
                                             Var (Short «v14»)]];
                                       App (Arith Add IntT)
                                         [Var (Short «v12»);
                                          App Opapp
                                            [Var (Long «from_labProg» (Short «clos_to_bvl_recordtypeconfigseldefstart»));
                                             Var (Short «v14»)]]];
                                    Con (SOME (Long «explorerProg» (Short «Metadata»)))
                                      [Lit (StrLit «bvl_init»);
                                       Con (SOME (Short «::»))
                                         [Con (SOME (Long «explorerProg» (Short «Stub»))) [];
                                          Con (SOME (Short «[]»)) []]]]]]; Con (SOME (Short «[]»)) []])
                       (Let (SOME «v4»)
                          (Con (SOME (Short «::»))
                             [Con NONE
                                [App (Arith Sub IntT) [Var (Short «v12»); Lit (IntLit 2)];
                                 Con NONE
                                   [Lit (IntLit 2);
                                    Con NONE
                                      [Var (Short «clos_to_bvl_force_thunk_code»);
                                       Con (SOME (Long «explorerProg» (Short «Metadata»)))
                                         [Lit (StrLit «bvl_force»);
                                          Con (SOME (Short «::»))
                                            [Con (SOME (Long «explorerProg» (Short «Stub»))) [];
                                             Con (SOME (Short «[]»)) []]]]]]; Con (SOME (Short «[]»)) []])
                          (Let (SOME «v3»)
                             (App Opapp
                                [App Opapp
                                   [Var (Short «clos_to_bvl_compile_prog»);
                                    App Opapp
                                      [Var (Long «from_labProg» (Short «clos_to_bvl_recordtypeconfigseldefmax_app»));
                                       Var (Short «v14»)]]; Var (Short «v13»)])
                             (Let (SOME «v2»)
                                (App ListAppend
                                   [App ListAppend
                                      [App ListAppend [Var (Short «v6»); Var (Short «v4»)]; Var (Short «v5»)];
                                    Var (Short «v3»)])
                                (Let (SOME «v1»)
                                   (App Opapp
                                      [App Opapp
                                         [Var
                                            (Long «from_labProg» (Short «clos_to_bvl_recordtypeconfigseldefstart_fupd»));
                                          App Opapp
                                            [Var (Short «const»);
                                             App (Arith Sub IntT) [Var (Short «v12»); Lit (IntLit 1)]]];
                                       Var (Short «v14»)])
                                   (Con NONE
                                      [Var (Short «v1»);
                                       App Opapp [Var (Short «clos_to_bvl_code_sort»); Var (Short «v2»)]]))))))))]))) -/
def clos_to_bvl_compile_v : v :=
  Closure (merge_env from_closProg_env_141 (merge_env from_bvlProg_env_167 init_env)) (implode (lit "v16"))
    (Fun (implode (lit "v17"))
      (ast.Let (some (implode (lit "v15")))
        (ast.App Opapp
          [ast.App Opapp
              [Ident («namespace».Short (implode (lit "clos_to_bvl_compile_common"))),
                Ident («namespace».Short (implode (lit "v16")))],
            Ident («namespace».Short (implode (lit "v17")))])
        (Mat (Ident («namespace».Short (implode (lit "v15"))))
          [(Pcon none [Pvar (implode (lit "v14")), Pvar (implode (lit "v13"))],
              ast.Let (some (implode (lit "v12")))
                (ast.App Opapp
                  [Ident («namespace».Short (implode (lit "clos_to_bvl_num_stubs"))),
                    ast.App Opapp
                      [Ident
                          («namespace».Long (implode (lit "from_labProg"))
                            («namespace».Short (implode (lit "clos_to_bvl_recordtypeconfigseldefmax_app")))),
                        Ident («namespace».Short (implode (lit "v14")))]])
                (ast.Let (some (implode (lit "v6")))
                  (ast.App Opapp
                    [ast.App Opapp
                        [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                          Fun (implode (lit "v11"))
                            (Mat (Ident («namespace».Short (implode (lit "v11"))))
                              [(Pcon none [Pvar (implode (lit "v10")), Pvar (implode (lit "v9"))],
                                  Mat (Ident («namespace».Short (implode (lit "v9"))))
                                    [(Pcon none [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
                                        Con none
                                          [Ident («namespace».Short (implode (lit "v10"))),
                                            Con none
                                              [Ident («namespace».Short (implode (lit "v8"))),
                                                Con none
                                                  [Ident («namespace».Short (implode (lit "v7"))),
                                                    Con
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "Metadata")))))
                                                      [Lit (StrLit (implode (lit "bvl_stub"))),
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [Con
                                                              (some
                                                                («namespace».Long (implode (lit "explorerProg"))
                                                                  («namespace».Short (implode (lit "Stub")))))
                                                              [],
                                                            Con (some («namespace».Short (implode (lit "[]"))))
                                                              []]]]]])])])],
                      ast.App Opapp
                        [Ident («namespace».Short (implode (lit "toalist"))),
                          ast.App Opapp
                            [Ident («namespace».Short (implode (lit "clos_to_bvl_init_code"))),
                              ast.App Opapp
                                [Ident
                                    («namespace».Long (implode (lit "from_labProg"))
                                      («namespace».Short (implode (lit "clos_to_bvl_recordtypeconfigseldefmax_app")))),
                                  Ident («namespace».Short (implode (lit "v14")))]]]])
                  (ast.Let (some (implode (lit "v5")))
                    (Con (some («namespace».Short (implode (lit "::"))))
                      [Con none
                          [ast.App (Arith ast.Sub IntT)
                              [Ident («namespace».Short (implode (lit "v12"))), Lit (IntLit (int_of_num 1))],
                            Con none
                              [Lit (IntLit (int_of_num 0)),
                                Con none
                                  [ast.App Opapp
                                      [ast.App Opapp
                                          [Ident («namespace».Short (implode (lit "clos_to_bvl_init_globals"))),
                                            ast.App Opapp
                                              [Ident
                                                  («namespace».Long (implode (lit "from_labProg"))
                                                    («namespace».Short
                                                      (implode (lit "clos_to_bvl_recordtypeconfigseldefmax_app")))),
                                                Ident («namespace».Short (implode (lit "v14")))]],
                                        ast.App (Arith ast.Add IntT)
                                          [Ident («namespace».Short (implode (lit "v12"))),
                                            ast.App Opapp
                                              [Ident
                                                  («namespace».Long (implode (lit "from_labProg"))
                                                    («namespace».Short
                                                      (implode (lit "clos_to_bvl_recordtypeconfigseldefstart")))),
                                                Ident («namespace».Short (implode (lit "v14")))]]],
                                    Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Metadata")))))
                                      [Lit (StrLit (implode (lit "bvl_init"))),
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "Stub")))))
                                              [],
                                            Con (some («namespace».Short (implode (lit "[]")))) []]]]]],
                        Con (some («namespace».Short (implode (lit "[]")))) []])
                    (ast.Let (some (implode (lit "v4")))
                      (Con (some («namespace».Short (implode (lit "::"))))
                        [Con none
                            [ast.App (Arith ast.Sub IntT)
                                [Ident («namespace».Short (implode (lit "v12"))), Lit (IntLit (int_of_num 2))],
                              Con none
                                [Lit (IntLit (int_of_num 2)),
                                  Con none
                                    [Ident («namespace».Short (implode (lit "clos_to_bvl_force_thunk_code"))),
                                      Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "Metadata")))))
                                        [Lit (StrLit (implode (lit "bvl_force"))),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "Stub")))))
                                                [],
                                              Con (some («namespace».Short (implode (lit "[]")))) []]]]]],
                          Con (some («namespace».Short (implode (lit "[]")))) []])
                      (ast.Let (some (implode (lit "v3")))
                        (ast.App Opapp
                          [ast.App Opapp
                              [Ident («namespace».Short (implode (lit "clos_to_bvl_compile_prog"))),
                                ast.App Opapp
                                  [Ident
                                      («namespace».Long (implode (lit "from_labProg"))
                                        («namespace».Short
                                          (implode (lit "clos_to_bvl_recordtypeconfigseldefmax_app")))),
                                    Ident («namespace».Short (implode (lit "v14")))]],
                            Ident («namespace».Short (implode (lit "v13")))])
                        (ast.Let (some (implode (lit "v2")))
                          (ast.App ListAppend
                            [ast.App ListAppend
                                [ast.App ListAppend
                                    [Ident («namespace».Short (implode (lit "v6"))),
                                      Ident («namespace».Short (implode (lit "v4")))],
                                  Ident («namespace».Short (implode (lit "v5")))],
                              Ident («namespace».Short (implode (lit "v3")))])
                          (ast.Let (some (implode (lit "v1")))
                            (ast.App Opapp
                              [ast.App Opapp
                                  [Ident
                                      («namespace».Long (implode (lit "from_labProg"))
                                        («namespace».Short
                                          (implode (lit "clos_to_bvl_recordtypeconfigseldefstart_fupd")))),
                                    ast.App Opapp
                                      [Ident («namespace».Short (implode (lit "const"))),
                                        ast.App (Arith ast.Sub IntT)
                                          [Ident («namespace».Short (implode (lit "v12"))),
                                            Lit (IntLit (int_of_num 1))]]],
                                Ident («namespace».Short (implode (lit "v14")))])
                            (Con none
                              [Ident («namespace».Short (implode (lit "v1"))),
                                ast.App Opapp
                                  [Ident («namespace».Short (implode (lit "clos_to_bvl_code_sort"))),
                                    Ident («namespace».Short (implode (lit "v2")))]]))))))))])))

/- HOL4: from_closProg_env_142 = write «clos_to_bvl_compile» clos_to_bvl_compile_v from_closProg_env_141 -/
def from_closProg_env_142 : sem_env v :=
  write (implode (lit "clos_to_bvl_compile")) clos_to_bvl_compile_v from_closProg_env_141

/- HOL4: clos_to_bvl_extract_name_v =
  Closure (merge_env from_closProg_env_142 (merge_env from_bvlProg_env_167 init_env)) «v15»
    (Mat (Var (Short «v15»))
       [(Pcon (SOME (Short «[]»)) [],Con NONE [Lit (IntLit 0); Var (Short «v15»)]);
        (Pcon (SOME (Short «::»)) [Pvar «v14»; Pvar «v13»],
         Mat (Var (Short «v14»))
           [(Pcon (SOME (Long «explorerProg» (Short «Op_2»)))
               [Pvar «v8»;
                Pcon (SOME (Long «explorerProg» (Short «Intop»)))
                  [Pcon (SOME (Long «explorerProg» (Short «Const_2»))) [Pvar «v7»]]; Pcon (SOME (Short «[]»)) []],
             If (App (Test (Compare Lt) IntT) [Var (Short «v7»); Lit (IntLit 0)])
               (Con NONE [Lit (IntLit 0); Con (SOME (Short «::»)) [Var (Short «v14»); Var (Short «v13»)]])
               (Con NONE
                  [Let (SOME «k») (Var (Short «v7»))
                     (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                        (App (Arith Sub IntT) [Lit (IntLit 0); Var (Short «k»)]) (Var (Short «k»)));
                   If (App Equality [Var (Short «v13»); Con (SOME (Short «[]»)) []])
                     (Con (SOME (Short «::»)) [Var (Short «v14»); Con (SOME (Short «[]»)) []]) (Var (Short «v13»))]));
            (Pvar «v12»,Con NONE [Lit (IntLit 0); Con (SOME (Short «::»)) [Var (Short «v14»); Var (Short «v13»)]])])]) -/
def clos_to_bvl_extract_name_v : v :=
  Closure (merge_env from_closProg_env_142 (merge_env from_bvlProg_env_167 init_env)) (implode (lit "v15"))
    (Mat (Ident («namespace».Short (implode (lit "v15"))))
      [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
          Con none [Lit (IntLit (int_of_num 0)), Ident («namespace».Short (implode (lit "v15")))]),
        (Pcon (some («namespace».Short (implode (lit "::")))) [Pvar (implode (lit "v14")), Pvar (implode (lit "v13"))],
          Mat (Ident («namespace».Short (implode (lit "v14"))))
            [(Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
                  [Pvar (implode (lit "v8")),
                    Pcon
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Intop")))))
                      [Pcon
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Const_2")))))
                          [Pvar (implode (lit "v7"))]],
                    Pcon (some («namespace».Short (implode (lit "[]")))) []],
                ast.If
                  (ast.App (Test (Compare Lt) IntT)
                    [Ident («namespace».Short (implode (lit "v7"))), Lit (IntLit (int_of_num 0))])
                  (Con none
                    [Lit (IntLit (int_of_num 0)),
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Ident («namespace».Short (implode (lit "v14"))),
                          Ident («namespace».Short (implode (lit "v13")))]])
                  (Con none
                    [ast.Let (some (implode (lit "k"))) (Ident («namespace».Short (implode (lit "v7"))))
                        (ast.If
                          (ast.App (Test (Compare Lt) IntT)
                            [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                          (ast.App (Arith ast.Sub IntT)
                            [Lit (IntLit (int_of_num 0)), Ident («namespace».Short (implode (lit "k")))])
                          (Ident («namespace».Short (implode (lit "k"))))),
                      ast.If
                        (ast.App Equality
                          [Ident («namespace».Short (implode (lit "v13"))),
                            Con (some («namespace».Short (implode (lit "[]")))) []])
                        (Con (some («namespace».Short (implode (lit "::"))))
                          [Ident («namespace».Short (implode (lit "v14"))),
                            Con (some («namespace».Short (implode (lit "[]")))) []])
                        (Ident («namespace».Short (implode (lit "v13"))))])),
              (Pvar (implode (lit "v12")),
                Con none
                  [Lit (IntLit (int_of_num 0)),
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Ident («namespace».Short (implode (lit "v14"))),
                        Ident («namespace».Short (implode (lit "v13")))]])])])

/- HOL4: from_closProg_env_143 = write «clos_to_bvl_extract_name» clos_to_bvl_extract_name_v from_closProg_env_142 -/
def from_closProg_env_143 : sem_env v :=
  write (implode (lit "clos_to_bvl_extract_name")) clos_to_bvl_extract_name_v from_closProg_env_142

/- HOL4: clos_to_bvl_compile_inc_v =
  Closure (merge_env from_closProg_env_143 (merge_env from_bvlProg_env_167 init_env)) «v6»
    (Fun «v7»
       (Mat (Var (Short «v7»))
          [(Pcon NONE [Pvar «v5»; Pvar «v4»],
            Let (SOME «v3») (App Opapp [Var (Short «clos_to_bvl_extract_name»); Var (Short «v5»)])
              (Mat (Var (Short «v3»))
                 [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                   App Opapp
                     [App Opapp [Var (Short «clos_to_bvl_compile_prog»); Var (Short «v6»)];
                      App ListAppend
                        [App Opapp
                           [App Opapp [Var (Short «clos_to_bvl_chain_exps»); Var (Short «v2»)]; Var (Short «v1»)];
                         Var (Short «v4»)]])]))])) -/
def clos_to_bvl_compile_inc_v : v :=
  Closure (merge_env from_closProg_env_143 (merge_env from_bvlProg_env_167 init_env)) (implode (lit "v6"))
    (Fun (implode (lit "v7"))
      (Mat (Ident («namespace».Short (implode (lit "v7"))))
        [(Pcon none [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
            ast.Let (some (implode (lit "v3")))
              (ast.App Opapp
                [Ident («namespace».Short (implode (lit "clos_to_bvl_extract_name"))),
                  Ident («namespace».Short (implode (lit "v5")))])
              (Mat (Ident («namespace».Short (implode (lit "v3"))))
                [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                    ast.App Opapp
                      [ast.App Opapp
                          [Ident («namespace».Short (implode (lit "clos_to_bvl_compile_prog"))),
                            Ident («namespace».Short (implode (lit "v6")))],
                        ast.App ListAppend
                          [ast.App Opapp
                              [ast.App Opapp
                                  [Ident («namespace».Short (implode (lit "clos_to_bvl_chain_exps"))),
                                    Ident («namespace».Short (implode (lit "v2")))],
                                Ident («namespace».Short (implode (lit "v1")))],
                            Ident («namespace».Short (implode (lit "v4")))]])]))]))

/- HOL4: from_closProg_env_144 = write «clos_to_bvl_compile_inc» clos_to_bvl_compile_inc_v from_closProg_env_143 -/
def from_closProg_env_144 : sem_env v :=
  write (implode (lit "clos_to_bvl_compile_inc")) clos_to_bvl_compile_inc_v from_closProg_env_143

/- HOL4: clos_to_bvl_clos_to_bvl_compile_inc_v =
  Closure (merge_env from_closProg_env_144 (merge_env from_bvlProg_env_167 init_env)) «v17»
    (Fun «v18»
       (Let (SOME «v16»)
          (App Opapp
             [App Opapp
                [App Opapp
                   [Var (Short «clos_mti_cond_mti_compile_inc»);
                    App Opapp
                      [Var (Long «from_labProg» (Short «clos_to_bvl_recordtypeconfigseldefdo_mti»)); Var (Short «v17»)]];
                 App Opapp
                   [Var (Long «from_labProg» (Short «clos_to_bvl_recordtypeconfigseldefmax_app»)); Var (Short «v17»)]];
              Var (Short «v18»)])
          (Let (SOME «v15»)
             (App Opapp
                [App Opapp
                   [App Opapp [Var (Short «clos_number_ignore_table»); Var (Short «clos_number_compile_inc»)];
                    App Opapp
                      [Var (Long «from_labProg» (Short «clos_to_bvl_recordtypeconfigseldefnext_loc»));
                       Var (Short «v17»)]]; Var (Short «v16»)])
             (Mat (Var (Short «v15»))
                [(Pcon NONE [Pvar «v14»; Pvar «v13»],
                  Let (SOME «v12»)
                    (App Opapp
                       [App Opapp
                          [Var (Long «from_labProg» (Short «clos_to_bvl_recordtypeconfigseldefnext_loc_fupd»));
                           App Opapp [Var (Short «const»); Var (Short «v14»)]]; Var (Short «v17»)])
                    (Let (SOME «v11»)
                       (App Opapp
                          [Var (Short «clos_known_option_val_approx_spt»);
                           App Opapp
                             [Var (Long «from_labProg» (Short «clos_to_bvl_recordtypeconfigseldefknown_conf»));
                              Var (Short «v12»)]])
                       (Let (SOME «v10»)
                          (App Opapp
                             [App Opapp
                                [App Opapp
                                   [Var (Short «clos_known_known_compile_inc»);
                                    App Opapp
                                      [Var (Short «clos_known_known_static_conf»);
                                       App Opapp
                                         [Var
                                            (Long «from_labProg» (Short «clos_to_bvl_recordtypeconfigseldefknown_conf»));
                                          Var (Short «v12»)]]]; Var (Short «v11»)]; Var (Short «v13»)])
                          (Mat (Var (Short «v10»))
                             [(Pcon NONE [Pvar «v9»; Pvar «v8»],
                               Let (SOME «v7»)
                                 (App Opapp
                                    [App Opapp
                                       [Var
                                          (Long «from_labProg»
                                             (Short «clos_to_bvl_recordtypeconfigseldefknown_conf_fupd»));
                                        App Opapp
                                          [Var (Short «const»);
                                           App Opapp
                                             [App Opapp [Var (Short «clos_known_option_upd_val_spt»); Var (Short «v9»)];
                                              App Opapp
                                                [Var
                                                   (Long «from_labProg»
                                                      (Short «clos_to_bvl_recordtypeconfigseldefknown_conf»));
                                                 Var (Short «v12»)]]]]; Var (Short «v12»)])
                                 (Let (SOME «v6»)
                                    (App Opapp
                                       [App Opapp
                                          [App Opapp
                                             [Var (Short «clos_call_cond_call_compile_inc»);
                                              App Opapp
                                                [Var
                                                   (Long «from_labProg»
                                                      (Short «clos_to_bvl_recordtypeconfigseldefdo_call»));
                                                 Var (Short «v7»)]];
                                           App Opapp
                                             [Var (Short «fst»);
                                              App Opapp
                                                [Var
                                                   (Long «from_labProg»
                                                      (Short «clos_to_bvl_recordtypeconfigseldefcall_state»));
                                                 Var (Short «v7»)]]]; Var (Short «v8»)])
                                    (Mat (Var (Short «v6»))
                                       [(Pcon NONE [Pvar «v5»; Pvar «v4»],
                                         Let (SOME «v3»)
                                           (App Opapp
                                              [App Opapp
                                                 [Var
                                                    (Long «from_labProg»
                                                       (Short «clos_to_bvl_recordtypeconfigseldefcall_state_fupd»));
                                                  App Opapp
                                                    [Var (Short «const»);
                                                     Con NONE [Var (Short «v5»); Con (SOME (Short «[]»)) []]]];
                                               Var (Short «v7»)])
                                           (Let (SOME «v2»)
                                              (App Opapp [Var (Short «clos_annotate_compile_inc»); Var (Short «v4»)])
                                              (Let (SOME «v1»)
                                                 (App Opapp
                                                    [App Opapp
                                                       [Var (Short «clos_to_bvl_compile_inc»);
                                                        App Opapp
                                                          [Var
                                                             (Long «from_labProg»
                                                                (Short «clos_to_bvl_recordtypeconfigseldefmax_app»));
                                                           Var (Short «v3»)]]; Var (Short «v2»)])
                                                 (Con NONE [Var (Short «v3»); Var (Short «v1»)]))))])))]))))])))) -/
def clos_to_bvl_clos_to_bvl_compile_inc_v : v :=
  Closure (merge_env from_closProg_env_144 (merge_env from_bvlProg_env_167 init_env)) (implode (lit "v17"))
    (Fun (implode (lit "v18"))
      (ast.Let (some (implode (lit "v16")))
        (ast.App Opapp
          [ast.App Opapp
              [ast.App Opapp
                  [Ident («namespace».Short (implode (lit "clos_mti_cond_mti_compile_inc"))),
                    ast.App Opapp
                      [Ident
                          («namespace».Long (implode (lit "from_labProg"))
                            («namespace».Short (implode (lit "clos_to_bvl_recordtypeconfigseldefdo_mti")))),
                        Ident («namespace».Short (implode (lit "v17")))]],
                ast.App Opapp
                  [Ident
                      («namespace».Long (implode (lit "from_labProg"))
                        («namespace».Short (implode (lit "clos_to_bvl_recordtypeconfigseldefmax_app")))),
                    Ident («namespace».Short (implode (lit "v17")))]],
            Ident («namespace».Short (implode (lit "v18")))])
        (ast.Let (some (implode (lit "v15")))
          (ast.App Opapp
            [ast.App Opapp
                [ast.App Opapp
                    [Ident («namespace».Short (implode (lit "clos_number_ignore_table"))),
                      Ident («namespace».Short (implode (lit "clos_number_compile_inc")))],
                  ast.App Opapp
                    [Ident
                        («namespace».Long (implode (lit "from_labProg"))
                          («namespace».Short (implode (lit "clos_to_bvl_recordtypeconfigseldefnext_loc")))),
                      Ident («namespace».Short (implode (lit "v17")))]],
              Ident («namespace».Short (implode (lit "v16")))])
          (Mat (Ident («namespace».Short (implode (lit "v15"))))
            [(Pcon none [Pvar (implode (lit "v14")), Pvar (implode (lit "v13"))],
                ast.Let (some (implode (lit "v12")))
                  (ast.App Opapp
                    [ast.App Opapp
                        [Ident
                            («namespace».Long (implode (lit "from_labProg"))
                              («namespace».Short (implode (lit "clos_to_bvl_recordtypeconfigseldefnext_loc_fupd")))),
                          ast.App Opapp
                            [Ident («namespace».Short (implode (lit "const"))),
                              Ident («namespace».Short (implode (lit "v14")))]],
                      Ident («namespace».Short (implode (lit "v17")))])
                  (ast.Let (some (implode (lit "v11")))
                    (ast.App Opapp
                      [Ident («namespace».Short (implode (lit "clos_known_option_val_approx_spt"))),
                        ast.App Opapp
                          [Ident
                              («namespace».Long (implode (lit "from_labProg"))
                                («namespace».Short (implode (lit "clos_to_bvl_recordtypeconfigseldefknown_conf")))),
                            Ident («namespace».Short (implode (lit "v12")))]])
                    (ast.Let (some (implode (lit "v10")))
                      (ast.App Opapp
                        [ast.App Opapp
                            [ast.App Opapp
                                [Ident («namespace».Short (implode (lit "clos_known_known_compile_inc"))),
                                  ast.App Opapp
                                    [Ident («namespace».Short (implode (lit "clos_known_known_static_conf"))),
                                      ast.App Opapp
                                        [Ident
                                            («namespace».Long (implode (lit "from_labProg"))
                                              («namespace».Short
                                                (implode (lit "clos_to_bvl_recordtypeconfigseldefknown_conf")))),
                                          Ident («namespace».Short (implode (lit "v12")))]]],
                              Ident («namespace».Short (implode (lit "v11")))],
                          Ident («namespace».Short (implode (lit "v13")))])
                      (Mat (Ident («namespace».Short (implode (lit "v10"))))
                        [(Pcon none [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
                            ast.Let (some (implode (lit "v7")))
                              (ast.App Opapp
                                [ast.App Opapp
                                    [Ident
                                        («namespace».Long (implode (lit "from_labProg"))
                                          («namespace».Short
                                            (implode (lit "clos_to_bvl_recordtypeconfigseldefknown_conf_fupd")))),
                                      ast.App Opapp
                                        [Ident («namespace».Short (implode (lit "const"))),
                                          ast.App Opapp
                                            [ast.App Opapp
                                                [Ident
                                                    («namespace».Short (implode (lit "clos_known_option_upd_val_spt"))),
                                                  Ident («namespace».Short (implode (lit "v9")))],
                                              ast.App Opapp
                                                [Ident
                                                    («namespace».Long (implode (lit "from_labProg"))
                                                      («namespace».Short
                                                        (implode
                                                          (lit "clos_to_bvl_recordtypeconfigseldefknown_conf")))),
                                                  Ident («namespace».Short (implode (lit "v12")))]]]],
                                  Ident («namespace».Short (implode (lit "v12")))])
                              (ast.Let (some (implode (lit "v6")))
                                (ast.App Opapp
                                  [ast.App Opapp
                                      [ast.App Opapp
                                          [Ident («namespace».Short (implode (lit "clos_call_cond_call_compile_inc"))),
                                            ast.App Opapp
                                              [Ident
                                                  («namespace».Long (implode (lit "from_labProg"))
                                                    («namespace».Short
                                                      (implode (lit "clos_to_bvl_recordtypeconfigseldefdo_call")))),
                                                Ident («namespace».Short (implode (lit "v7")))]],
                                        ast.App Opapp
                                          [Ident («namespace».Short (implode (lit "fst"))),
                                            ast.App Opapp
                                              [Ident
                                                  («namespace».Long (implode (lit "from_labProg"))
                                                    («namespace».Short
                                                      (implode (lit "clos_to_bvl_recordtypeconfigseldefcall_state")))),
                                                Ident («namespace».Short (implode (lit "v7")))]]],
                                    Ident («namespace».Short (implode (lit "v8")))])
                                (Mat (Ident («namespace».Short (implode (lit "v6"))))
                                  [(Pcon none [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                                      ast.Let (some (implode (lit "v3")))
                                        (ast.App Opapp
                                          [ast.App Opapp
                                              [Ident
                                                  («namespace».Long (implode (lit "from_labProg"))
                                                    («namespace».Short
                                                      (implode
                                                        (lit "clos_to_bvl_recordtypeconfigseldefcall_state_fupd")))),
                                                ast.App Opapp
                                                  [Ident («namespace».Short (implode (lit "const"))),
                                                    Con none
                                                      [Ident («namespace».Short (implode (lit "v5"))),
                                                        Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                            Ident («namespace».Short (implode (lit "v7")))])
                                        (ast.Let (some (implode (lit "v2")))
                                          (ast.App Opapp
                                            [Ident («namespace».Short (implode (lit "clos_annotate_compile_inc"))),
                                              Ident («namespace».Short (implode (lit "v4")))])
                                          (ast.Let (some (implode (lit "v1")))
                                            (ast.App Opapp
                                              [ast.App Opapp
                                                  [Ident («namespace».Short (implode (lit "clos_to_bvl_compile_inc"))),
                                                    ast.App Opapp
                                                      [Ident
                                                          («namespace».Long (implode (lit "from_labProg"))
                                                            («namespace».Short
                                                              (implode
                                                                (lit "clos_to_bvl_recordtypeconfigseldefmax_app")))),
                                                        Ident («namespace».Short (implode (lit "v3")))]],
                                                Ident («namespace».Short (implode (lit "v2")))])
                                            (Con none
                                              [Ident («namespace».Short (implode (lit "v3"))),
                                                Ident («namespace».Short (implode (lit "v1")))]))))])))]))))]))))

/- HOL4: from_closProg_env_145 =
  write «clos_to_bvl_clos_to_bvl_compile_inc» clos_to_bvl_clos_to_bvl_compile_inc_v from_closProg_env_144 -/
def from_closProg_env_145 : sem_env v :=
  write (implode (lit "clos_to_bvl_clos_to_bvl_compile_inc")) clos_to_bvl_clos_to_bvl_compile_inc_v
    from_closProg_env_144

/- HOL4: backend_from_clos_v =
  Closure (merge_env from_closProg_env_145 (merge_env from_bvlProg_env_167 init_env)) «v5»
    (Fun «v6»
       (Fun «v7»
          (Let (SOME «v4»)
             (App Opapp
                [App Opapp
                   [Var (Short «clos_to_bvl_compile»);
                    App Opapp
                      [Var (Long «from_labProg» (Short «backend_recordtypeconfigseldefclos_conf»)); Var (Short «v6»)]];
                 Var (Short «v7»)])
             (Mat (Var (Short «v4»))
                [(Pcon NONE [Pvar «v3»; Pvar «v2»],
                  Let (SOME «v1»)
                    (App Opapp
                       [App Opapp
                          [Var (Long «from_labProg» (Short «backend_recordtypeconfigseldefclos_conf_fupd»));
                           App Opapp [Var (Short «const»); Var (Short «v3»)]]; Var (Short «v6»)])
                    (App Opapp
                       [App Opapp
                          [App Opapp [Var (Long «from_bvlProg» (Short «backend_from_bvl»)); Var (Short «v5»)];
                           Var (Short «v1»)]; Var (Short «v2»)]))])))) -/
def backend_from_clos_v : v :=
  Closure (merge_env from_closProg_env_145 (merge_env from_bvlProg_env_167 init_env)) (implode (lit "v5"))
    (Fun (implode (lit "v6"))
      (Fun (implode (lit "v7"))
        (ast.Let (some (implode (lit "v4")))
          (ast.App Opapp
            [ast.App Opapp
                [Ident («namespace».Short (implode (lit "clos_to_bvl_compile"))),
                  ast.App Opapp
                    [Ident
                        («namespace».Long (implode (lit "from_labProg"))
                          («namespace».Short (implode (lit "backend_recordtypeconfigseldefclos_conf")))),
                      Ident («namespace».Short (implode (lit "v6")))]],
              Ident («namespace».Short (implode (lit "v7")))])
          (Mat (Ident («namespace».Short (implode (lit "v4"))))
            [(Pcon none [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
                ast.Let (some (implode (lit "v1")))
                  (ast.App Opapp
                    [ast.App Opapp
                        [Ident
                            («namespace».Long (implode (lit "from_labProg"))
                              («namespace».Short (implode (lit "backend_recordtypeconfigseldefclos_conf_fupd")))),
                          ast.App Opapp
                            [Ident («namespace».Short (implode (lit "const"))),
                              Ident («namespace».Short (implode (lit "v3")))]],
                      Ident («namespace».Short (implode (lit "v6")))])
                  (ast.App Opapp
                    [ast.App Opapp
                        [ast.App Opapp
                            [Ident
                                («namespace».Long (implode (lit "from_bvlProg"))
                                  («namespace».Short (implode (lit "backend_from_bvl")))),
                              Ident («namespace».Short (implode (lit "v5")))],
                          Ident («namespace».Short (implode (lit "v1")))],
                      Ident («namespace».Short (implode (lit "v2")))]))]))))

/- HOL4: from_closProg_env_146 = write «backend_from_clos» backend_from_clos_v from_closProg_env_145 -/
def from_closProg_env_146 : sem_env v :=
  write (implode (lit "backend_from_clos")) backend_from_clos_v from_closProg_env_145

/- HOL4: from_closProg_env_147 = write_mod «from_closProg» from_closProg_env_146 from_bvlProg_env_167 -/
def from_closProg_env_147 : sem_env v :=
  write_mod (implode (lit "from_closProg")) from_closProg_env_146 from_bvlProg_env_167

/- HOL4: ∀a0 a1 a2 a3.
    clos_to_bvl_recc_lets_side a0 a1 a2 a3 ⇔
    ∀x1_n_. a2 = SUC x1_n_ ⇒ ((T ∧ clos_to_bvl_recc_lets_side a0 (TL a1) (SUC x1_n_ − 1) a3) ∧ a1 ≠ []) ∧ 1 ≤ SUC x1_n_ -/
def clos_to_bvl_recc_lets_side (a0 : Nat) (a1 : List Nat) (a2 : Nat) (a3 : bvl.exp) : Prop :=
  ∀ (x1_n_ : Nat),
    a2 = Nat.succ x1_n_ →
      ((True ∧ clos_to_bvl_recc_lets_side a0 (TL a1) (Nat.succ x1_n_ - 1) a3) ∧ ¬a1 = []) ∧ 1 ≤ Nat.succ x1_n_

/- HOL4: ∀v5 v6 v4 v3 v2.
    clos_to_bvl_build_recc_lets_side v5 v6 v4 v3 v2 ⇔
    (clos_to_bvl_recc_lets_side v4 (TL (REVERSE v5)) (v3 − 1) v2 ∧ 1 ≤ v3) ∧ v5 ≠ [] -/
def clos_to_bvl_build_recc_lets_side (v5 : List Nat) (v6 : List Nat) (v4 : Nat) (v3 : Nat) (v2 : bvl.exp) : Prop :=
  (clos_to_bvl_recc_lets_side v4 (TL (REVERSE v5)) (v3 - 1) v2 ∧ 1 ≤ v3) ∧ ¬v5 = []

/- HOL4: (∀v. CLOS_KNOWN_INLININGDECISION_TYPE inlD_Nothing v ⇔ v = Conv (SOME (TypeStamp «Inld_nothing» 156 0)) []) ∧
  (∀x_1_x2_1_ v.
     CLOS_KNOWN_INLININGDECISION_TYPE (inlD_Annotate x_1_x2_1_) v ⇔
     ∃v2_1. v = Conv (SOME (TypeStamp «Inld_annotate» 156 1)) [v2_1] ∧ NUM x_1_x2_1_ v2_1) ∧
  ∀x_2_x3_1_ v.
    CLOS_KNOWN_INLININGDECISION_TYPE (inlD_LetInline x_2_x3_1_) v ⇔
    ∃v1_1. v = Conv (SOME (TypeStamp «Inld_letinline» 156 2)) [v1_1] ∧ CLOSLANG_EXP_TYPE x_2_x3_1_ v1_1 -/
def CLOS_KNOWN_INLININGDECISION_TYPE : inliningDecision → semanticPrimitives.v → Prop
  | inlD_Nothing, v => v = Conv (some (TypeStamp (implode (lit "Inld_nothing")) 156 0)) []
  | inlD_Annotate x_1_x2_1_, v =>
    ∃ v2_1, v = Conv (some (TypeStamp (implode (lit "Inld_annotate")) 156 1)) [v2_1] ∧ NUM x_1_x2_1_ v2_1
  | inlD_LetInline x_2_x3_1_, v =>
    ∃ v1_1, v = Conv (some (TypeStamp (implode (lit "Inld_letinline")) 156 2)) [v1_1] ∧ CLOSLANG_EXP_TYPE x_2_x3_1_ v1_1

/- HOL4: (∀x_1_x1_1_ v.
     CLOS_KNOWN_GLOBALOPT_TYPE (gO_Int x_1_x1_1_) v ⇔
     ∃v3_1. v = Conv (SOME (TypeStamp «Go_int» 157 0)) [v3_1] ∧ INT x_1_x1_1_ v3_1) ∧
  (∀x_2_x2_1_ v.
     CLOS_KNOWN_GLOBALOPT_TYPE (gO_NullTuple x_2_x2_1_) v ⇔
     ∃v2_1. v = Conv (SOME (TypeStamp «Go_nulltuple» 157 1)) [v2_1] ∧ NUM x_2_x2_1_ v2_1) ∧
  ∀v. CLOS_KNOWN_GLOBALOPT_TYPE gO_None v ⇔ v = Conv (SOME (TypeStamp «Go_none» 157 2)) [] -/
def CLOS_KNOWN_GLOBALOPT_TYPE : globalOpt → semanticPrimitives.v → Prop
  | gO_Int x_1_x1_1_, v =>
    ∃ v3_1, v = Conv (some (TypeStamp (implode (lit "Go_int")) 157 0)) [v3_1] ∧ INT x_1_x1_1_ v3_1
  | gO_NullTuple x_2_x2_1_, v =>
    ∃ v2_1, v = Conv (some (TypeStamp (implode (lit "Go_nulltuple")) 157 1)) [v2_1] ∧ NUM x_2_x2_1_ v2_1
  | gO_None, v => v = Conv (some (TypeStamp (implode (lit "Go_none")) 157 2)) []

/- HOL4: ∀a0.
    clos_call_free_side a0 ⇔
    ∀x72_v103_ x71_v102_.
      a0 = x72_v103_::x71_v102_ ⇒
      ∀x70_v101_ x69_v100_.
        (x71_v102_ = [] ⇒
         ∀x66_v15_ x65_v14_ x64_v13_ x63_v12_ x62_v24_ x61_v23_ x60_v22_ x59_v29_ x58_v28_ x57_v38_ x56_v37_ x55_v36_
             x54_v43_ x53_v42_ x52_v50_ x51_v49_ x50_v48_ x49_v47_ x48_v60_ x47_v59_ x46_v58_ x45_v57_ x44_v69_ x43_v68_
             x42_v67_ x41_v66_ x40_v65_ x39_v87_ x38_v86_ x37_v85_ x36_v84_ x35_v83_ x34_v93_ x33_v92_ x32_v91_.
           (x72_v103_ = If x66_v15_ x65_v14_ x64_v13_ x63_v12_ ⇒
            (T ∧ clos_call_free_side [x65_v14_]) ∧
            ∀x6_v10_ x5_v9_.
              free [x65_v14_] = (x6_v10_,x5_v9_) ⇒
              (T ∧ clos_call_free_side [x64_v13_]) ∧
              ∀x4_v7_ x3_v6_.
                free [x64_v13_] = (x4_v7_,x3_v6_) ⇒
                (T ∧ clos_call_free_side [x63_v12_]) ∧
                ∀x2_v4_ x1_v3_. free [x63_v12_] = (x2_v4_,x1_v3_) ⇒ (x4_v7_ ≠ [] ∧ x2_v4_ ≠ []) ∧ x6_v10_ ≠ []) ∧
           (x72_v103_ = Let x62_v24_ x61_v23_ x60_v22_ ⇒
            (T ∧ clos_call_free_side x61_v23_) ∧
            ∀x10_v20_ x9_v19_.
              free x61_v23_ = (x10_v20_,x9_v19_) ⇒
              (T ∧ clos_call_free_side [x60_v22_]) ∧
              ∀x8_v17_ x7_v16_. free [x60_v22_] = (x8_v17_,x7_v16_) ⇒ x8_v17_ ≠ []) ∧
           (x72_v103_ = Raise x59_v29_ x58_v28_ ⇒
            (T ∧ clos_call_free_side [x58_v28_]) ∧
            ∀x12_v26_ x11_v25_. free [x58_v28_] = (x12_v26_,x11_v25_) ⇒ x12_v26_ ≠ []) ∧
           (x72_v103_ = Handle x57_v38_ x56_v37_ x55_v36_ ⇒
            (T ∧ clos_call_free_side [x56_v37_]) ∧
            ∀x16_v34_ x15_v33_.
              free [x56_v37_] = (x16_v34_,x15_v33_) ⇒
              (T ∧ clos_call_free_side [x55_v36_]) ∧
              ∀x14_v31_ x13_v30_. free [x55_v36_] = (x14_v31_,x13_v30_) ⇒ x16_v34_ ≠ [] ∧ x14_v31_ ≠ []) ∧
           (x72_v103_ = Tick x54_v43_ x53_v42_ ⇒
            (T ∧ clos_call_free_side [x53_v42_]) ∧
            ∀x18_v40_ x17_v39_. free [x53_v42_] = (x18_v40_,x17_v39_) ⇒ x18_v40_ ≠ []) ∧
           (x72_v103_ = Call x52_v50_ x51_v49_ x50_v48_ x49_v47_ ⇒ T ∧ clos_call_free_side x49_v47_) ∧
           (x72_v103_ = App x48_v60_ x47_v59_ x46_v58_ x45_v57_ ⇒
            (T ∧ clos_call_free_side [x46_v58_]) ∧
            ∀x22_v55_ x21_v54_.
              free [x46_v58_] = (x22_v55_,x21_v54_) ⇒
              (T ∧ clos_call_free_side x45_v57_) ∧
              ∀x20_v52_ x19_v51_. free x45_v57_ = (x20_v52_,x19_v51_) ⇒ x22_v55_ ≠ []) ∧
           (x72_v103_ = Fn x44_v69_ x43_v68_ x42_v67_ x41_v66_ x40_v65_ ⇒
            (T ∧ clos_call_free_side [x40_v65_]) ∧
            ∀x24_v63_ x23_v62_. free [x40_v65_] = (x24_v63_,x23_v62_) ⇒ x24_v63_ ≠ []) ∧
           (x72_v103_ = Letrec x39_v87_ x38_v86_ x37_v85_ x36_v84_ x35_v83_ ⇒
            ((T ∧ clos_call_free_side [x35_v83_]) ∧
             ∀x26_v71_ x25_v70_. free [x35_v83_] = (x26_v71_,x25_v70_) ⇒ x26_v71_ ≠ []) ∧
            ∀x31_v81_.
              MEM x31_v81_ x36_v84_ ⇒
              ∀x30_v80_ x29_v79_.
                x31_v81_ = (x30_v80_,x29_v79_) ⇒
                (T ∧ clos_call_free_side [x29_v79_]) ∧
                ∀x28_v77_ x27_v76_. free [x29_v79_] = (x28_v77_,x27_v76_) ⇒ x28_v77_ ≠ []) ∧
           (x72_v103_ = Op x34_v93_ x33_v92_ x32_v91_ ⇒ T ∧ clos_call_free_side x32_v91_)) ∧
        (x71_v102_ = x70_v101_::x69_v100_ ⇒
         (T ∧ clos_call_free_side [x72_v103_]) ∧
         ∀x68_v98_ x67_v97_. free [x72_v103_] = (x68_v98_,x67_v97_) ⇒ T ∧ clos_call_free_side (x70_v101_::x69_v100_)) -/
def clos_call_free_side : List closLang.exp → Prop
  | a0 =>
    ∀ (x72_v103_ : closLang.exp) (x71_v102_ : List closLang.exp),
      a0 = x72_v103_ :: x71_v102_ →
        ∀ (x70_v101_ : closLang.exp) (x69_v100_ : List closLang.exp),
          (x71_v102_ = [] →
              ∀ (x66_v15_ : tra) (x65_v14_ x64_v13_ x63_v12_ : closLang.exp) (x62_v24_ : tra)
                (x61_v23_ : List closLang.exp) (x60_v22_ : closLang.exp) (x59_v29_ : tra) (x58_v28_ : closLang.exp)
                (x57_v38_ : tra) (x56_v37_ x55_v36_ : closLang.exp) (x54_v43_ : tra) (x53_v42_ : closLang.exp)
                (x52_v50_ : tra) (x51_v49_ x50_v48_ : Nat) (x49_v47_ : List closLang.exp) (x48_v60_ : tra)
                (x47_v59_ : Option Nat) (x46_v58_ : closLang.exp) (x45_v57_ : List closLang.exp) (x44_v69_ : mlstring)
                (x43_v68_ : Option Nat) (x42_v67_ : Option (List Nat)) (x41_v66_ : Nat) (x40_v65_ : closLang.exp)
                (x39_v87_ : List mlstring) (x38_v86_ : Option Nat) (x37_v85_ : Option (List Nat))
                (x36_v84_ : List (Nat × closLang.exp)) (x35_v83_ : closLang.exp) (x34_v93_ : tra) (x33_v92_ : closLang.op)
                (x32_v91_ : List closLang.exp),
                (x72_v103_ = closLang.If x66_v15_ x65_v14_ x64_v13_ x63_v12_ →
                    (True ∧ clos_call_free_side [x65_v14_]) ∧
                      ∀ (x6_v10_ : List closLang.exp) (x5_v9_ : db_var_set),
                        free [x65_v14_] = (x6_v10_, x5_v9_) →
                          (True ∧ clos_call_free_side [x64_v13_]) ∧
                            ∀ (x4_v7_ : List closLang.exp) (x3_v6_ : db_var_set),
                              free [x64_v13_] = (x4_v7_, x3_v6_) →
                                (True ∧ clos_call_free_side [x63_v12_]) ∧
                                  ∀ (x2_v4_ : List closLang.exp) (x1_v3_ : db_var_set),
                                    free [x63_v12_] = (x2_v4_, x1_v3_) → (¬x4_v7_ = [] ∧ ¬x2_v4_ = []) ∧ ¬x6_v10_ = []) ∧
                  (x72_v103_ = closLang.Let x62_v24_ x61_v23_ x60_v22_ →
                      (True ∧ clos_call_free_side x61_v23_) ∧
                        ∀ (x10_v20_ : List closLang.exp) (x9_v19_ : db_var_set),
                          free x61_v23_ = (x10_v20_, x9_v19_) →
                            (True ∧ clos_call_free_side [x60_v22_]) ∧
                              ∀ (x8_v17_ : List closLang.exp) (x7_v16_ : db_var_set),
                                free [x60_v22_] = (x8_v17_, x7_v16_) → ¬x8_v17_ = []) ∧
                    (x72_v103_ = Raise x59_v29_ x58_v28_ →
                        (True ∧ clos_call_free_side [x58_v28_]) ∧
                          ∀ (x12_v26_ : List closLang.exp) (x11_v25_ : db_var_set),
                            free [x58_v28_] = (x12_v26_, x11_v25_) → ¬x12_v26_ = []) ∧
                      (x72_v103_ = Handle x57_v38_ x56_v37_ x55_v36_ →
                          (True ∧ clos_call_free_side [x56_v37_]) ∧
                            ∀ (x16_v34_ : List closLang.exp) (x15_v33_ : db_var_set),
                              free [x56_v37_] = (x16_v34_, x15_v33_) →
                                (True ∧ clos_call_free_side [x55_v36_]) ∧
                                  ∀ (x14_v31_ : List closLang.exp) (x13_v30_ : db_var_set),
                                    free [x55_v36_] = (x14_v31_, x13_v30_) → ¬x16_v34_ = [] ∧ ¬x14_v31_ = []) ∧
                        (x72_v103_ = Tick x54_v43_ x53_v42_ →
                            (True ∧ clos_call_free_side [x53_v42_]) ∧
                              ∀ (x18_v40_ : List closLang.exp) (x17_v39_ : db_var_set),
                                free [x53_v42_] = (x18_v40_, x17_v39_) → ¬x18_v40_ = []) ∧
                          (x72_v103_ = Call x52_v50_ x51_v49_ x50_v48_ x49_v47_ → True ∧ clos_call_free_side x49_v47_) ∧
                            (x72_v103_ = closLang.App x48_v60_ x47_v59_ x46_v58_ x45_v57_ →
                                (True ∧ clos_call_free_side [x46_v58_]) ∧
                                  ∀ (x22_v55_ : List closLang.exp) (x21_v54_ : db_var_set),
                                    free [x46_v58_] = (x22_v55_, x21_v54_) →
                                      (True ∧ clos_call_free_side x45_v57_) ∧
                                        ∀ (x20_v52_ : List closLang.exp) (x19_v51_ : db_var_set),
                                          free x45_v57_ = (x20_v52_, x19_v51_) → ¬x22_v55_ = []) ∧
                              (x72_v103_ = Fn x44_v69_ x43_v68_ x42_v67_ x41_v66_ x40_v65_ →
                                  (True ∧ clos_call_free_side [x40_v65_]) ∧
                                    ∀ (x24_v63_ : List closLang.exp) (x23_v62_ : db_var_set),
                                      free [x40_v65_] = (x24_v63_, x23_v62_) → ¬x24_v63_ = []) ∧
                                (x72_v103_ = Letrec x39_v87_ x38_v86_ x37_v85_ x36_v84_ x35_v83_ →
                                    ((True ∧ clos_call_free_side [x35_v83_]) ∧
                                        ∀ (x26_v71_ : List closLang.exp) (x25_v70_ : db_var_set),
                                          free [x35_v83_] = (x26_v71_, x25_v70_) → ¬x26_v71_ = []) ∧
                                      ∀ (x31_v81_ : Nat × closLang.exp),
                                        IN x31_v81_ (LIST_TO_SET x36_v84_) →
                                          ∀ (x30_v80_ : Nat) (x29_v79_ : closLang.exp),
                                            x31_v81_ = (x30_v80_, x29_v79_) →
                                              (True ∧ clos_call_free_side [x29_v79_]) ∧
                                                ∀ (x28_v77_ : List closLang.exp) (x27_v76_ : db_var_set),
                                                  free [x29_v79_] = (x28_v77_, x27_v76_) → ¬x28_v77_ = []) ∧
                                  (x72_v103_ = Op x34_v93_ x33_v92_ x32_v91_ → True ∧ clos_call_free_side x32_v91_)) ∧
            (x71_v102_ = x70_v101_ :: x69_v100_ →
              (True ∧ clos_call_free_side [x72_v103_]) ∧
                ∀ (x68_v98_ : List closLang.exp) (x67_v97_ : db_var_set),
                  free [x72_v103_] = (x68_v98_, x67_v97_) → True ∧ clos_call_free_side (x70_v101_ :: x69_v100_))
  termination_by x => sizeOf x
  decreasing_by all_goals hol_decreasing

/- HOL4: ∀v1. clos_call_closed_side v1 ⇔ clos_call_free_side [v1] -/
def clos_call_closed_side (v1 : closLang.exp) : Prop := clos_call_free_side [v1]

/- HOL4: ∀a0.
    clos_annotate_alt_free_side a0 ⇔
    ∀x72_v104_ x71_v103_.
      a0 = x72_v104_::x71_v103_ ⇒
      ∀x70_v102_ x69_v101_.
        (x71_v103_ = [] ⇒
         ∀x66_v15_ x65_v14_ x64_v13_ x63_v12_ x62_v25_ x61_v24_ x60_v23_ x59_v30_ x58_v29_ x57_v39_ x56_v38_ x55_v37_
             x54_v44_ x53_v43_ x52_v51_ x51_v50_ x50_v49_ x49_v48_ x48_v61_ x47_v60_ x46_v59_ x45_v58_ x44_v70_ x43_v69_
             x42_v68_ x41_v67_ x40_v66_ x39_v88_ x38_v87_ x37_v86_ x36_v85_ x35_v84_ x34_v94_ x33_v93_ x32_v92_.
           (x72_v104_ = If x66_v15_ x65_v14_ x64_v13_ x63_v12_ ⇒
            (T ∧ clos_annotate_alt_free_side [x65_v14_]) ∧
            ∀x6_v10_ x5_v9_.
              alt_free [x65_v14_] = (x6_v10_,x5_v9_) ⇒
              (T ∧ clos_annotate_alt_free_side [x64_v13_]) ∧
              ∀x4_v7_ x3_v6_.
                alt_free [x64_v13_] = (x4_v7_,x3_v6_) ⇒
                (T ∧ clos_annotate_alt_free_side [x63_v12_]) ∧
                ∀x2_v4_ x1_v3_. alt_free [x63_v12_] = (x2_v4_,x1_v3_) ⇒ (x4_v7_ ≠ [] ∧ x2_v4_ ≠ []) ∧ x6_v10_ ≠ []) ∧
           (x72_v104_ = Let x62_v25_ x61_v24_ x60_v23_ ⇒
            (T ∧ clos_annotate_alt_free_side [x60_v23_]) ∧
            ∀x10_v20_ x9_v19_.
              alt_free [x60_v23_] = (x10_v20_,x9_v19_) ⇒
              (no_overlap (LENGTH x61_v24_) x9_v19_ ∧ EVERY pure x61_v24_ ⇒ x10_v20_ ≠ []) ∧
              (¬(no_overlap (LENGTH x61_v24_) x9_v19_ ∧ EVERY pure x61_v24_) ⇒
               (T ∧ clos_annotate_alt_free_side x61_v24_) ∧
               ∀x8_v17_ x7_v16_. alt_free x61_v24_ = (x8_v17_,x7_v16_) ⇒ x10_v20_ ≠ [])) ∧
           (x72_v104_ = Raise x59_v30_ x58_v29_ ⇒
            (T ∧ clos_annotate_alt_free_side [x58_v29_]) ∧
            ∀x12_v27_ x11_v26_. alt_free [x58_v29_] = (x12_v27_,x11_v26_) ⇒ x12_v27_ ≠ []) ∧
           (x72_v104_ = Handle x57_v39_ x56_v38_ x55_v37_ ⇒
            (T ∧ clos_annotate_alt_free_side [x56_v38_]) ∧
            ∀x16_v35_ x15_v34_.
              alt_free [x56_v38_] = (x16_v35_,x15_v34_) ⇒
              (T ∧ clos_annotate_alt_free_side [x55_v37_]) ∧
              ∀x14_v32_ x13_v31_. alt_free [x55_v37_] = (x14_v32_,x13_v31_) ⇒ x16_v35_ ≠ [] ∧ x14_v32_ ≠ []) ∧
           (x72_v104_ = Tick x54_v44_ x53_v43_ ⇒
            (T ∧ clos_annotate_alt_free_side [x53_v43_]) ∧
            ∀x18_v41_ x17_v40_. alt_free [x53_v43_] = (x18_v41_,x17_v40_) ⇒ x18_v41_ ≠ []) ∧
           (x72_v104_ = Call x52_v51_ x51_v50_ x50_v49_ x49_v48_ ⇒ T ∧ clos_annotate_alt_free_side x49_v48_) ∧
           (x72_v104_ = App x48_v61_ x47_v60_ x46_v59_ x45_v58_ ⇒
            (T ∧ clos_annotate_alt_free_side [x46_v59_]) ∧
            ∀x22_v56_ x21_v55_.
              alt_free [x46_v59_] = (x22_v56_,x21_v55_) ⇒
              (T ∧ clos_annotate_alt_free_side x45_v58_) ∧
              ∀x20_v53_ x19_v52_. alt_free x45_v58_ = (x20_v53_,x19_v52_) ⇒ x22_v56_ ≠ []) ∧
           (x72_v104_ = Fn x44_v70_ x43_v69_ x42_v68_ x41_v67_ x40_v66_ ⇒
            (T ∧ clos_annotate_alt_free_side [x40_v66_]) ∧
            ∀x24_v64_ x23_v63_. alt_free [x40_v66_] = (x24_v64_,x23_v63_) ⇒ x24_v64_ ≠ []) ∧
           (x72_v104_ = Letrec x39_v88_ x38_v87_ x37_v86_ x36_v85_ x35_v84_ ⇒
            (T ∧ clos_annotate_alt_free_side [x35_v84_]) ∧
            ∀x31_v81_ x30_v80_.
              alt_free [x35_v84_] = (x31_v81_,x30_v80_) ⇒
              x31_v81_ ≠ [] ∧
              ∀x29_v79_.
                MEM x29_v79_ x36_v85_ ⇒
                ∀x28_v78_ x27_v77_.
                  x29_v79_ = (x28_v78_,x27_v77_) ⇒
                  (T ∧ clos_annotate_alt_free_side [x27_v77_]) ∧
                  ∀x26_v75_ x25_v74_. alt_free [x27_v77_] = (x26_v75_,x25_v74_) ⇒ x26_v75_ ≠ []) ∧
           (x72_v104_ = Op x34_v94_ x33_v93_ x32_v92_ ⇒ T ∧ clos_annotate_alt_free_side x32_v92_)) ∧
        (x71_v103_ = x70_v102_::x69_v101_ ⇒
         (T ∧ clos_annotate_alt_free_side [x72_v104_]) ∧
         ∀x68_v99_ x67_v98_.
           alt_free [x72_v104_] = (x68_v99_,x67_v98_) ⇒ T ∧ clos_annotate_alt_free_side (x70_v102_::x69_v101_)) -/
def clos_annotate_alt_free_side : List closLang.exp → Prop
  | a0 =>
    ∀ (x72_v104_ : closLang.exp) (x71_v103_ : List closLang.exp),
      a0 = x72_v104_ :: x71_v103_ →
        ∀ (x70_v102_ : closLang.exp) (x69_v101_ : List closLang.exp),
          (x71_v103_ = [] →
              ∀ (x66_v15_ : tra) (x65_v14_ x64_v13_ x63_v12_ : closLang.exp) (x62_v25_ : tra)
                (x61_v24_ : List closLang.exp) (x60_v23_ : closLang.exp) (x59_v30_ : tra) (x58_v29_ : closLang.exp)
                (x57_v39_ : tra) (x56_v38_ x55_v37_ : closLang.exp) (x54_v44_ : tra) (x53_v43_ : closLang.exp)
                (x52_v51_ : tra) (x51_v50_ x50_v49_ : Nat) (x49_v48_ : List closLang.exp) (x48_v61_ : tra)
                (x47_v60_ : Option Nat) (x46_v59_ : closLang.exp) (x45_v58_ : List closLang.exp) (x44_v70_ : mlstring)
                (x43_v69_ : Option Nat) (x42_v68_ : Option (List Nat)) (x41_v67_ : Nat) (x40_v66_ : closLang.exp)
                (x39_v88_ : List mlstring) (x38_v87_ : Option Nat) (x37_v86_ : Option (List Nat))
                (x36_v85_ : List (Nat × closLang.exp)) (x35_v84_ : closLang.exp) (x34_v94_ : tra) (x33_v93_ : closLang.op)
                (x32_v92_ : List closLang.exp),
                (x72_v104_ = closLang.If x66_v15_ x65_v14_ x64_v13_ x63_v12_ →
                    (True ∧ clos_annotate_alt_free_side [x65_v14_]) ∧
                      ∀ (x6_v10_ : List closLang.exp) (x5_v9_ : db_var_set),
                        alt_free [x65_v14_] = (x6_v10_, x5_v9_) →
                          (True ∧ clos_annotate_alt_free_side [x64_v13_]) ∧
                            ∀ (x4_v7_ : List closLang.exp) (x3_v6_ : db_var_set),
                              alt_free [x64_v13_] = (x4_v7_, x3_v6_) →
                                (True ∧ clos_annotate_alt_free_side [x63_v12_]) ∧
                                  ∀ (x2_v4_ : List closLang.exp) (x1_v3_ : db_var_set),
                                    alt_free [x63_v12_] = (x2_v4_, x1_v3_) →
                                      (¬x4_v7_ = [] ∧ ¬x2_v4_ = []) ∧ ¬x6_v10_ = []) ∧
                  (x72_v104_ = closLang.Let x62_v25_ x61_v24_ x60_v23_ →
                      (True ∧ clos_annotate_alt_free_side [x60_v23_]) ∧
                        ∀ (x10_v20_ : List closLang.exp) (x9_v19_ : db_var_set),
                          alt_free [x60_v23_] = (x10_v20_, x9_v19_) →
                            (no_overlap (LENGTH x61_v24_) x9_v19_ ∧ EVERY closLang.pure x61_v24_ → ¬x10_v20_ = []) ∧
                              (¬(no_overlap (LENGTH x61_v24_) x9_v19_ ∧ EVERY closLang.pure x61_v24_) →
                                (True ∧ clos_annotate_alt_free_side x61_v24_) ∧
                                  ∀ (x8_v17_ : List closLang.exp) (x7_v16_ : db_var_set),
                                    alt_free x61_v24_ = (x8_v17_, x7_v16_) → ¬x10_v20_ = [])) ∧
                    (x72_v104_ = Raise x59_v30_ x58_v29_ →
                        (True ∧ clos_annotate_alt_free_side [x58_v29_]) ∧
                          ∀ (x12_v27_ : List closLang.exp) (x11_v26_ : db_var_set),
                            alt_free [x58_v29_] = (x12_v27_, x11_v26_) → ¬x12_v27_ = []) ∧
                      (x72_v104_ = Handle x57_v39_ x56_v38_ x55_v37_ →
                          (True ∧ clos_annotate_alt_free_side [x56_v38_]) ∧
                            ∀ (x16_v35_ : List closLang.exp) (x15_v34_ : db_var_set),
                              alt_free [x56_v38_] = (x16_v35_, x15_v34_) →
                                (True ∧ clos_annotate_alt_free_side [x55_v37_]) ∧
                                  ∀ (x14_v32_ : List closLang.exp) (x13_v31_ : db_var_set),
                                    alt_free [x55_v37_] = (x14_v32_, x13_v31_) → ¬x16_v35_ = [] ∧ ¬x14_v32_ = []) ∧
                        (x72_v104_ = Tick x54_v44_ x53_v43_ →
                            (True ∧ clos_annotate_alt_free_side [x53_v43_]) ∧
                              ∀ (x18_v41_ : List closLang.exp) (x17_v40_ : db_var_set),
                                alt_free [x53_v43_] = (x18_v41_, x17_v40_) → ¬x18_v41_ = []) ∧
                          (x72_v104_ = Call x52_v51_ x51_v50_ x50_v49_ x49_v48_ →
                              True ∧ clos_annotate_alt_free_side x49_v48_) ∧
                            (x72_v104_ = closLang.App x48_v61_ x47_v60_ x46_v59_ x45_v58_ →
                                (True ∧ clos_annotate_alt_free_side [x46_v59_]) ∧
                                  ∀ (x22_v56_ : List closLang.exp) (x21_v55_ : db_var_set),
                                    alt_free [x46_v59_] = (x22_v56_, x21_v55_) →
                                      (True ∧ clos_annotate_alt_free_side x45_v58_) ∧
                                        ∀ (x20_v53_ : List closLang.exp) (x19_v52_ : db_var_set),
                                          alt_free x45_v58_ = (x20_v53_, x19_v52_) → ¬x22_v56_ = []) ∧
                              (x72_v104_ = Fn x44_v70_ x43_v69_ x42_v68_ x41_v67_ x40_v66_ →
                                  (True ∧ clos_annotate_alt_free_side [x40_v66_]) ∧
                                    ∀ (x24_v64_ : List closLang.exp) (x23_v63_ : db_var_set),
                                      alt_free [x40_v66_] = (x24_v64_, x23_v63_) → ¬x24_v64_ = []) ∧
                                (x72_v104_ = Letrec x39_v88_ x38_v87_ x37_v86_ x36_v85_ x35_v84_ →
                                    (True ∧ clos_annotate_alt_free_side [x35_v84_]) ∧
                                      ∀ (x31_v81_ : List closLang.exp) (x30_v80_ : db_var_set),
                                        alt_free [x35_v84_] = (x31_v81_, x30_v80_) →
                                          ¬x31_v81_ = [] ∧
                                            ∀ (x29_v79_ : Nat × closLang.exp),
                                              IN x29_v79_ (LIST_TO_SET x36_v85_) →
                                                ∀ (x28_v78_ : Nat) (x27_v77_ : closLang.exp),
                                                  x29_v79_ = (x28_v78_, x27_v77_) →
                                                    (True ∧ clos_annotate_alt_free_side [x27_v77_]) ∧
                                                      ∀ (x26_v75_ : List closLang.exp) (x25_v74_ : db_var_set),
                                                        alt_free [x27_v77_] = (x26_v75_, x25_v74_) → ¬x26_v75_ = []) ∧
                                  (x72_v104_ = Op x34_v94_ x33_v93_ x32_v92_ →
                                    True ∧ clos_annotate_alt_free_side x32_v92_)) ∧
            (x71_v103_ = x70_v102_ :: x69_v101_ →
              (True ∧ clos_annotate_alt_free_side [x72_v104_]) ∧
                ∀ (x68_v99_ : List closLang.exp) (x67_v98_ : db_var_set),
                  alt_free [x72_v104_] = (x68_v99_, x67_v98_) →
                    True ∧ clos_annotate_alt_free_side (x70_v102_ :: x69_v101_))
  termination_by x => sizeOf x
  decreasing_by all_goals hol_decreasing

/- HOL4: ∀v1 v2. clos_annotate_annotate_side v1 v2 ⇔ clos_annotate_alt_free_side v2 -/
def clos_annotate_annotate_side (v1 : Nat) (v2 : List closLang.exp) : Prop := clos_annotate_alt_free_side v2

end from_closProg
