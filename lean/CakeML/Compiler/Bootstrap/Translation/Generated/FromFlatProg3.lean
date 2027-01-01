import CakeML.Compiler.Bootstrap.Translation.Generated.FromFlatProg2
noncomputable section
set_option autoImplicit false
open Classical
set_option linter.unusedVariables false

namespace from_flatProg
open HOL
open ast (Andalso App Arith CharT Compare Con Equality FromTo Fun Ident If IntLit IntT Leq Let ListAppend Lit Log Lt Mat Opapp Orelse Pcon Pvar StrLit Strcat Strlen Test W64 W8 WordT arith lop op opb pat prim_type test word_size)
open backend_common (chr_tag div_tag subscript_tag)
open clos_interp (clos_interp_el clos_interp_rev clos_interpreter clos_interpreter_body)
open explorerProg (CLOSLANG_EXP_TYPE)
open from_closProg (from_closProg_env_147)
open ml_prog (empty_env eval_rel init_env merge_env write write_mod)
open ml_translator (NUM build_state no_change_refs)
open mlstring (implode mlstring)
open semanticPrimitives (Closure Recclosure sem_env state store_v v)

/- HOL4: from_flatProg_env_32 = write «clos_interp_clos_interpreter» clos_interp_clos_interpreter_v from_flatProg_env_31 -/
def from_flatProg_env_32 : sem_env v :=
  write (implode (lit "clos_interp_clos_interpreter")) clos_interp_clos_interpreter_v from_flatProg_env_31

/- HOL4: clos_interp_can_interpret_op_v =
  Closure (merge_env from_flatProg_env_32 (merge_env from_closProg_env_147 init_env)) «v17»
    (Fun «v16»
       (Mat (Var (Short «v17»))
          [(Pcon (SOME (Long «explorerProg» (Short «Blockop»)))
              [Pcon (SOME (Long «explorerProg» (Short «Cons_1»))) [Pvar «v3»]],
            Log Orelse (App (Test Equal IntT) [Var (Short «v16»); Lit (IntLit 0)])
              (App (Test (Compare Lt) IntT) [Var (Short «v3»); Lit (IntLit 3)]));
           (Pcon (SOME (Long «explorerProg» (Short «Intop»)))
              [Pcon (SOME (Long «explorerProg» (Short «Const_2»))) [Pvar «v6»]],
            App (Test Equal IntT) [Var (Short «v16»); Lit (IntLit 0)]);
           (Pcon (SOME (Long «explorerProg» (Short «Globop»)))
              [Pcon (SOME (Long «explorerProg» (Short «Global»))) [Pvar «v9»]],
            App (Test Equal IntT) [Var (Short «v16»); Lit (IntLit 0)]);
           (Pcon (SOME (Long «explorerProg» (Short «Blockop»)))
              [Pcon (SOME (Long «explorerProg» (Short «Constant»))) [Pvar «v12»]],
            App (Test Equal IntT) [Var (Short «v16»); Lit (IntLit 0)]);
           (Pvar «v15»,App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)])])) -/
def clos_interp_can_interpret_op_v : v :=
  Closure (merge_env from_flatProg_env_32 (merge_env from_closProg_env_147 init_env)) (implode (lit "v17"))
    (Fun (implode (lit "v16"))
      (Mat (Ident («namespace».Short (implode (lit "v17"))))
        [(Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Blockop")))))
              [Pcon
                  (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Cons_1")))))
                  [Pvar (implode (lit "v3"))]],
            Log Orelse
              (App (Test ast.Equal IntT) [Ident («namespace».Short (implode (lit "v16"))), Lit (IntLit (int_of_num 0))])
              (App (Test (Compare Lt) IntT)
                [Ident («namespace».Short (implode (lit "v3"))), Lit (IntLit (int_of_num 3))])),
          (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Intop")))))
              [Pcon
                  (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Const_2")))))
                  [Pvar (implode (lit "v6"))]],
            App (Test ast.Equal IntT) [Ident («namespace».Short (implode (lit "v16"))), Lit (IntLit (int_of_num 0))]),
          (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Globop")))))
              [Pcon
                  (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Global")))))
                  [Pvar (implode (lit "v9"))]],
            App (Test ast.Equal IntT) [Ident («namespace».Short (implode (lit "v16"))), Lit (IntLit (int_of_num 0))]),
          (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Blockop")))))
              [Pcon
                  (some
                    («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Constant")))))
                  [Pvar (implode (lit "v12"))]],
            App (Test ast.Equal IntT) [Ident («namespace».Short (implode (lit "v16"))), Lit (IntLit (int_of_num 0))]),
          (Pvar (implode (lit "v15")),
            App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))])]))

/- HOL4: from_flatProg_env_33 = write «clos_interp_can_interpret_op» clos_interp_can_interpret_op_v from_flatProg_env_32 -/
def from_flatProg_env_33 : sem_env v :=
  write (implode (lit "clos_interp_can_interpret_op")) clos_interp_can_interpret_op_v from_flatProg_env_32

/- HOL4: clos_interp_check_size_op_v =
  Closure (merge_env from_flatProg_env_33 (merge_env from_closProg_env_147 init_env)) «v13»
    (Fun «v15»
       (Fun «v14»
          (Mat (Var (Short «v15»))
             [(Pcon (SOME (Long «explorerProg» (Short «Blockop»)))
                 [Pcon (SOME (Long «explorerProg» (Short «Cons_1»))) [Pvar «v3»]],
               If (App (Test Equal IntT) [Var (Short «v14»); Lit (IntLit 0)]) (Var (Short «v13»))
                 (Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v13»); Lit (IntLit 1)])
                    (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                       (Var (Short «k»)))));
              (Pcon (SOME (Long «explorerProg» (Short «Intop»)))
                 [Pcon (SOME (Long «explorerProg» (Short «Const_2»))) [Pvar «v6»]],Var (Short «v13»));
              (Pcon (SOME (Long «explorerProg» (Short «Globop»)))
                 [Pcon (SOME (Long «explorerProg» (Short «Global»))) [Pvar «v9»]],Var (Short «v13»));
              (Pvar «v12»,
               Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v13»); Lit (IntLit 1)])
                 (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0)) (Var (Short «k»))))]))) -/
def clos_interp_check_size_op_v : v :=
  Closure (merge_env from_flatProg_env_33 (merge_env from_closProg_env_147 init_env)) (implode (lit "v13"))
    (Fun (implode (lit "v15"))
      (Fun (implode (lit "v14"))
        (Mat (Ident («namespace».Short (implode (lit "v15"))))
          [(Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Blockop")))))
                [Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Cons_1")))))
                    [Pvar (implode (lit "v3"))]],
              If
                (App (Test ast.Equal IntT)
                  [Ident («namespace».Short (implode (lit "v14"))), Lit (IntLit (int_of_num 0))])
                (Ident («namespace».Short (implode (lit "v13"))))
                (Let (some (implode (lit "k")))
                  (App (Arith ast.Sub IntT)
                    [Ident («namespace».Short (implode (lit "v13"))), Lit (IntLit (int_of_num 1))])
                  (If
                    (App (Test (Compare Lt) IntT)
                      [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                    (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k"))))))),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Intop")))))
                [Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Const_2")))))
                    [Pvar (implode (lit "v6"))]],
              Ident («namespace».Short (implode (lit "v13")))),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Globop")))))
                [Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Global")))))
                    [Pvar (implode (lit "v9"))]],
              Ident («namespace».Short (implode (lit "v13")))),
            (Pvar (implode (lit "v12")),
              Let (some (implode (lit "k")))
                (App (Arith ast.Sub IntT)
                  [Ident («namespace».Short (implode (lit "v13"))), Lit (IntLit (int_of_num 1))])
                (If
                  (App (Test (Compare Lt) IntT)
                    [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                  (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k"))))))])))

/- HOL4: from_flatProg_env_34 = write «clos_interp_check_size_op» clos_interp_check_size_op_v from_flatProg_env_33 -/
def from_flatProg_env_34 : sem_env v :=
  write (implode (lit "clos_interp_check_size_op")) clos_interp_check_size_op_v from_flatProg_env_33

/- HOL4: clos_interp_to_constant_op_v =
  Closure (merge_env from_flatProg_env_34 (merge_env from_closProg_env_147 init_env)) «v18»
    (Fun «v17»
       (Fun «v16»
          (Mat (Var (Short «v18»))
             [(Pcon (SOME (Long «explorerProg» (Short «Intop»)))
                 [Pcon (SOME (Long «explorerProg» (Short «Const_2»))) [Pvar «v3»]],
               Con (SOME (Long «explorerProg» (Short «Constcons»)))
                 [Lit (IntLit 1);
                  Con (SOME (Short «::»))
                    [Con (SOME (Long «explorerProg» (Short «Constint»))) [Var (Short «v3»)]; Con (SOME (Short «[]»)) []]]);
              (Pcon (SOME (Long «explorerProg» (Short «Blockop»)))
                 [Pcon (SOME (Long «explorerProg» (Short «Constant»))) [Pvar «v6»]],
               Con (SOME (Long «explorerProg» (Short «Constcons»)))
                 [Lit (IntLit 1); Con (SOME (Short «::»)) [Var (Short «v6»); Con (SOME (Short «[]»)) []]]);
              (Pcon (SOME (Long «explorerProg» (Short «Globop»)))
                 [Pcon (SOME (Long «explorerProg» (Short «Global»))) [Pvar «v9»]],
               Con (SOME (Long «explorerProg» (Short «Constcons»)))
                 [Lit (IntLit 2);
                  Con (SOME (Short «::»))
                    [Con (SOME (Long «explorerProg» (Short «Constint»))) [Var (Short «v9»)]; Con (SOME (Short «[]»)) []]]);
              (Pcon (SOME (Long «explorerProg» (Short «Blockop»)))
                 [Pcon (SOME (Long «explorerProg» (Short «Cons_1»))) [Pvar «v12»]],
               If (App (Test Equal IntT) [Var (Short «v17»); Lit (IntLit 0)])
                 (Con (SOME (Long «explorerProg» (Short «Constcons»)))
                    [Lit (IntLit 1);
                     Con (SOME (Short «::»))
                       [Con (SOME (Long «explorerProg» (Short «Constcons»)))
                          [Var (Short «v12»); Con (SOME (Short «[]»)) []]; Con (SOME (Short «[]»)) []]])
                 (Con (SOME (Long «explorerProg» (Short «Constcons»)))
                    [App (Arith Add IntT) [Var (Short «v12»); Lit (IntLit 5)];
                     Con (SOME (Short «::»)) [Var (Short «v16»); Con (SOME (Short «[]»)) []]]));
              (Pvar «v15»,Con (SOME (Long «explorerProg» (Short «Constint»))) [Lit (IntLit 0)])]))) -/
def clos_interp_to_constant_op_v : v :=
  Closure (merge_env from_flatProg_env_34 (merge_env from_closProg_env_147 init_env)) (implode (lit "v18"))
    (Fun (implode (lit "v17"))
      (Fun (implode (lit "v16"))
        (Mat (Ident («namespace».Short (implode (lit "v18"))))
          [(Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Intop")))))
                [Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Const_2")))))
                    [Pvar (implode (lit "v3"))]],
              Con
                (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Constcons")))))
                [Lit (IntLit (int_of_num 1)),
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Con
                        (some
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "Constint")))))
                        [Ident («namespace».Short (implode (lit "v3")))],
                      Con (some («namespace».Short (implode (lit "[]")))) []]]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Blockop")))))
                [Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Constant")))))
                    [Pvar (implode (lit "v6"))]],
              Con
                (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Constcons")))))
                [Lit (IntLit (int_of_num 1)),
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Ident («namespace».Short (implode (lit "v6"))),
                      Con (some («namespace».Short (implode (lit "[]")))) []]]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Globop")))))
                [Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Global")))))
                    [Pvar (implode (lit "v9"))]],
              Con
                (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Constcons")))))
                [Lit (IntLit (int_of_num 2)),
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Con
                        (some
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "Constint")))))
                        [Ident («namespace».Short (implode (lit "v9")))],
                      Con (some («namespace».Short (implode (lit "[]")))) []]]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Blockop")))))
                [Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Cons_1")))))
                    [Pvar (implode (lit "v12"))]],
              If
                (App (Test ast.Equal IntT)
                  [Ident («namespace».Short (implode (lit "v17"))), Lit (IntLit (int_of_num 0))])
                (Con
                  (some
                    («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Constcons")))))
                  [Lit (IntLit (int_of_num 1)),
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Constcons")))))
                          [Ident («namespace».Short (implode (lit "v12"))),
                            Con (some («namespace».Short (implode (lit "[]")))) []],
                        Con (some («namespace».Short (implode (lit "[]")))) []]])
                (Con
                  (some
                    («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Constcons")))))
                  [App (Arith ast.Add IntT)
                      [Ident («namespace».Short (implode (lit "v12"))), Lit (IntLit (int_of_num 5))],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Ident («namespace».Short (implode (lit "v16"))),
                        Con (some («namespace».Short (implode (lit "[]")))) []]])),
            (Pvar (implode (lit "v15")),
              Con
                (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Constint")))))
                [Lit (IntLit (int_of_num 0))])])))

/- HOL4: from_flatProg_env_35 = write «clos_interp_to_constant_op» clos_interp_to_constant_op_v from_flatProg_env_34 -/
def from_flatProg_env_35 : sem_env v :=
  write (implode (lit "clos_interp_to_constant_op")) clos_interp_to_constant_op_v from_flatProg_env_34

/- HOL4: clos_interp_check_size_list_v =
  Recclosure (merge_env from_flatProg_env_35 (merge_env from_closProg_env_147 init_env))
    [(«clos_interp_check_size»,«v44»,
      Fun «v45»
        (Mat (Var (Short «v45»))
           [(Pcon (SOME (Long «explorerProg» (Short «Var_3»))) [Pvar «v2»; Pvar «v1»],Var (Short «v44»));
            (Pcon (SOME (Long «explorerProg» (Short «If_4»))) [Pvar «v8»; Pvar «v7»; Pvar «v6»; Pvar «v5»],
             Let (SOME «v4»)
               (App Opapp [App Opapp [Var (Short «clos_interp_check_size»); Var (Short «v44»)]; Var (Short «v7»)])
               (If (App (Test Equal IntT) [Var (Short «v4»); Lit (IntLit 0)]) (Lit (IntLit 0))
                  (Let (SOME «v3»)
                     (App Opapp [App Opapp [Var (Short «clos_interp_check_size»); Var (Short «v4»)]; Var (Short «v6»)])
                     (If (App (Test Equal IntT) [Var (Short «v3»); Lit (IntLit 0)]) (Lit (IntLit 0))
                        (App Opapp
                           [App Opapp [Var (Short «clos_interp_check_size»); Var (Short «v3»)]; Var (Short «v5»)])))));
            (Pcon (SOME (Long «explorerProg» (Short «Let_3»))) [Pvar «v12»; Pvar «v11»; Pvar «v10»],
             Let (SOME «v9»)
               (App Opapp [App Opapp [Var (Short «clos_interp_check_size_list»); Var (Short «v44»)]; Var (Short «v11»)])
               (If (App (Test Equal IntT) [Var (Short «v9»); Lit (IntLit 0)]) (Lit (IntLit 0))
                  (App Opapp [App Opapp [Var (Short «clos_interp_check_size»); Var (Short «v9»)]; Var (Short «v10»)])));
            (Pcon (SOME (Long «explorerProg» (Short «Raise_4»))) [Pvar «v14»; Pvar «v13»],
             App Opapp [App Opapp [Var (Short «clos_interp_check_size»); Var (Short «v44»)]; Var (Short «v13»)]);
            (Pcon (SOME (Long «explorerProg» (Short «Handle_2»))) [Pvar «v18»; Pvar «v17»; Pvar «v16»],
             Let (SOME «v15»)
               (App Opapp [App Opapp [Var (Short «clos_interp_check_size»); Var (Short «v44»)]; Var (Short «v17»)])
               (If (App (Test Equal IntT) [Var (Short «v15»); Lit (IntLit 0)]) (Lit (IntLit 0))
                  (App Opapp [App Opapp [Var (Short «clos_interp_check_size»); Var (Short «v15»)]; Var (Short «v16»)])));
            (Pcon (SOME (Long «explorerProg» (Short «Tick_4»))) [Pvar «v20»; Pvar «v19»],
             App Opapp [App Opapp [Var (Short «clos_interp_check_size»); Var (Short «v44»)]; Var (Short «v19»)]);
            (Pcon (SOME (Long «explorerProg» (Short «Call_4»))) [Pvar «v24»; Pvar «v23»; Pvar «v22»; Pvar «v21»],
             Var (Short «v44»));
            (Pcon (SOME (Long «explorerProg» (Short «App_1»))) [Pvar «v29»; Pvar «v28»; Pvar «v27»; Pvar «v26»],
             Let (SOME «v25»)
               (App Opapp
                  [App Opapp
                     [Var (Short «clos_interp_check_size»);
                      Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v44»); Lit (IntLit 1)])
                        (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                           (Var (Short «k»)))]; Var (Short «v27»)])
               (If (App (Test Equal IntT) [Var (Short «v25»); Lit (IntLit 0)]) (Lit (IntLit 0))
                  (App Opapp
                     [App Opapp [Var (Short «clos_interp_check_size_list»); Var (Short «v25»)]; Var (Short «v26»)])));
            (Pcon (SOME (Long «explorerProg» (Short «Fn»))) [Pvar «v34»; Pvar «v33»; Pvar «v32»; Pvar «v31»; Pvar «v30»],
             Var (Short «v44»));
            (Pcon (SOME (Long «explorerProg» (Short «Letrec_1»)))
               [Pvar «v39»; Pvar «v38»; Pvar «v37»; Pvar «v36»; Pvar «v35»],Var (Short «v44»));
            (Pcon (SOME (Long «explorerProg» (Short «Op_2»))) [Pvar «v43»; Pvar «v42»; Pvar «v41»],
             Let (SOME «v40»)
               (App Opapp
                  [App Opapp [App Opapp [Var (Short «clos_interp_check_size_op»); Var (Short «v44»)]; Var (Short «v42»)];
                   App Opapp [Var (Long «List» (Short «length»)); Var (Short «v41»)]])
               (If (App (Test Equal IntT) [Var (Short «v40»); Lit (IntLit 0)]) (Lit (IntLit 0))
                  (App Opapp
                     [App Opapp [Var (Short «clos_interp_check_size_list»); Var (Short «v40»)]; Var (Short «v41»)])))]));
     («clos_interp_check_size_list»,«v4»,
      Fun «v5»
        (Mat (Var (Short «v5»))
           [(Pcon (SOME (Short «[]»)) [],Var (Short «v4»));
            (Pcon (SOME (Short «::»)) [Pvar «v3»; Pvar «v2»],
             Let (SOME «v1»)
               (App Opapp [App Opapp [Var (Short «clos_interp_check_size»); Var (Short «v4»)]; Var (Short «v3»)])
               (If (App (Test Equal IntT) [Var (Short «v1»); Lit (IntLit 0)]) (Lit (IntLit 0))
                  (App Opapp [App Opapp [Var (Short «clos_interp_check_size_list»); Var (Short «v1»)]; Var (Short «v2»)])))]))]
    «clos_interp_check_size_list» -/
def clos_interp_check_size_list_v : v :=
  Recclosure (merge_env from_flatProg_env_35 (merge_env from_closProg_env_147 init_env))
    [(implode (lit "clos_interp_check_size"), implode (lit "v44"),
        Fun (implode (lit "v45"))
          (Mat (Ident («namespace».Short (implode (lit "v45"))))
            [(Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Var_3")))))
                  [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                Ident («namespace».Short (implode (lit "v44")))),
              (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "If_4")))))
                  [Pvar (implode (lit "v8")), Pvar (implode (lit "v7")), Pvar (implode (lit "v6")),
                    Pvar (implode (lit "v5"))],
                Let (some (implode (lit "v4")))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "clos_interp_check_size"))),
                          Ident («namespace».Short (implode (lit "v44")))],
                      Ident («namespace».Short (implode (lit "v7")))])
                  (If
                    (App (Test ast.Equal IntT)
                      [Ident («namespace».Short (implode (lit "v4"))), Lit (IntLit (int_of_num 0))])
                    (Lit (IntLit (int_of_num 0)))
                    (Let (some (implode (lit "v3")))
                      (App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "clos_interp_check_size"))),
                              Ident («namespace».Short (implode (lit "v4")))],
                          Ident («namespace».Short (implode (lit "v6")))])
                      (If
                        (App (Test ast.Equal IntT)
                          [Ident («namespace».Short (implode (lit "v3"))), Lit (IntLit (int_of_num 0))])
                        (Lit (IntLit (int_of_num 0)))
                        (App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "clos_interp_check_size"))),
                                Ident («namespace».Short (implode (lit "v3")))],
                            Ident («namespace».Short (implode (lit "v5")))]))))),
              (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_3")))))
                  [Pvar (implode (lit "v12")), Pvar (implode (lit "v11")), Pvar (implode (lit "v10"))],
                Let (some (implode (lit "v9")))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "clos_interp_check_size_list"))),
                          Ident («namespace».Short (implode (lit "v44")))],
                      Ident («namespace».Short (implode (lit "v11")))])
                  (If
                    (App (Test ast.Equal IntT)
                      [Ident («namespace».Short (implode (lit "v9"))), Lit (IntLit (int_of_num 0))])
                    (Lit (IntLit (int_of_num 0)))
                    (App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "clos_interp_check_size"))),
                            Ident («namespace».Short (implode (lit "v9")))],
                        Ident («namespace».Short (implode (lit "v10")))]))),
              (Pcon
                  (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Raise_4")))))
                  [Pvar (implode (lit "v14")), Pvar (implode (lit "v13"))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "clos_interp_check_size"))),
                        Ident («namespace».Short (implode (lit "v44")))],
                    Ident («namespace».Short (implode (lit "v13")))]),
              (Pcon
                  (some
                    («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Handle_2")))))
                  [Pvar (implode (lit "v18")), Pvar (implode (lit "v17")), Pvar (implode (lit "v16"))],
                Let (some (implode (lit "v15")))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "clos_interp_check_size"))),
                          Ident («namespace».Short (implode (lit "v44")))],
                      Ident («namespace».Short (implode (lit "v17")))])
                  (If
                    (App (Test ast.Equal IntT)
                      [Ident («namespace».Short (implode (lit "v15"))), Lit (IntLit (int_of_num 0))])
                    (Lit (IntLit (int_of_num 0)))
                    (App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "clos_interp_check_size"))),
                            Ident («namespace».Short (implode (lit "v15")))],
                        Ident («namespace».Short (implode (lit "v16")))]))),
              (Pcon
                  (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Tick_4")))))
                  [Pvar (implode (lit "v20")), Pvar (implode (lit "v19"))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "clos_interp_check_size"))),
                        Ident («namespace».Short (implode (lit "v44")))],
                    Ident («namespace».Short (implode (lit "v19")))]),
              (Pcon
                  (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Call_4")))))
                  [Pvar (implode (lit "v24")), Pvar (implode (lit "v23")), Pvar (implode (lit "v22")),
                    Pvar (implode (lit "v21"))],
                Ident («namespace».Short (implode (lit "v44")))),
              (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "App_1")))))
                  [Pvar (implode (lit "v29")), Pvar (implode (lit "v28")), Pvar (implode (lit "v27")),
                    Pvar (implode (lit "v26"))],
                Let (some (implode (lit "v25")))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "clos_interp_check_size"))),
                          Let (some (implode (lit "k")))
                            (App (Arith ast.Sub IntT)
                              [Ident («namespace».Short (implode (lit "v44"))), Lit (IntLit (int_of_num 1))])
                            (If
                              (App (Test (Compare Lt) IntT)
                                [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                              (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k")))))],
                      Ident («namespace».Short (implode (lit "v27")))])
                  (If
                    (App (Test ast.Equal IntT)
                      [Ident («namespace».Short (implode (lit "v25"))), Lit (IntLit (int_of_num 0))])
                    (Lit (IntLit (int_of_num 0)))
                    (App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "clos_interp_check_size_list"))),
                            Ident («namespace».Short (implode (lit "v25")))],
                        Ident («namespace».Short (implode (lit "v26")))]))),
              (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Fn")))))
                  [Pvar (implode (lit "v34")), Pvar (implode (lit "v33")), Pvar (implode (lit "v32")),
                    Pvar (implode (lit "v31")), Pvar (implode (lit "v30"))],
                Ident («namespace».Short (implode (lit "v44")))),
              (Pcon
                  (some
                    («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Letrec_1")))))
                  [Pvar (implode (lit "v39")), Pvar (implode (lit "v38")), Pvar (implode (lit "v37")),
                    Pvar (implode (lit "v36")), Pvar (implode (lit "v35"))],
                Ident («namespace».Short (implode (lit "v44")))),
              (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
                  [Pvar (implode (lit "v43")), Pvar (implode (lit "v42")), Pvar (implode (lit "v41"))],
                Let (some (implode (lit "v40")))
                  (App Opapp
                    [App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "clos_interp_check_size_op"))),
                              Ident («namespace».Short (implode (lit "v44")))],
                          Ident («namespace».Short (implode (lit "v42")))],
                      App Opapp
                        [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "length")))),
                          Ident («namespace».Short (implode (lit "v41")))]])
                  (If
                    (App (Test ast.Equal IntT)
                      [Ident («namespace».Short (implode (lit "v40"))), Lit (IntLit (int_of_num 0))])
                    (Lit (IntLit (int_of_num 0)))
                    (App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "clos_interp_check_size_list"))),
                            Ident («namespace».Short (implode (lit "v40")))],
                        Ident («namespace».Short (implode (lit "v41")))])))])),
      (implode (lit "clos_interp_check_size_list"), implode (lit "v4"),
        Fun (implode (lit "v5"))
          (Mat (Ident («namespace».Short (implode (lit "v5"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [], Ident («namespace».Short (implode (lit "v4")))),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
                Let (some (implode (lit "v1")))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "clos_interp_check_size"))),
                          Ident («namespace».Short (implode (lit "v4")))],
                      Ident («namespace».Short (implode (lit "v3")))])
                  (If
                    (App (Test ast.Equal IntT)
                      [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 0))])
                    (Lit (IntLit (int_of_num 0)))
                    (App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "clos_interp_check_size_list"))),
                            Ident («namespace».Short (implode (lit "v1")))],
                        Ident («namespace».Short (implode (lit "v2")))])))]))]
    (implode (lit "clos_interp_check_size_list"))

/- HOL4: clos_interp_check_size_v =
  Recclosure (merge_env from_flatProg_env_35 (merge_env from_closProg_env_147 init_env))
    [(«clos_interp_check_size»,«v44»,
      Fun «v45»
        (Mat (Var (Short «v45»))
           [(Pcon (SOME (Long «explorerProg» (Short «Var_3»))) [Pvar «v2»; Pvar «v1»],Var (Short «v44»));
            (Pcon (SOME (Long «explorerProg» (Short «If_4»))) [Pvar «v8»; Pvar «v7»; Pvar «v6»; Pvar «v5»],
             Let (SOME «v4»)
               (App Opapp [App Opapp [Var (Short «clos_interp_check_size»); Var (Short «v44»)]; Var (Short «v7»)])
               (If (App (Test Equal IntT) [Var (Short «v4»); Lit (IntLit 0)]) (Lit (IntLit 0))
                  (Let (SOME «v3»)
                     (App Opapp [App Opapp [Var (Short «clos_interp_check_size»); Var (Short «v4»)]; Var (Short «v6»)])
                     (If (App (Test Equal IntT) [Var (Short «v3»); Lit (IntLit 0)]) (Lit (IntLit 0))
                        (App Opapp
                           [App Opapp [Var (Short «clos_interp_check_size»); Var (Short «v3»)]; Var (Short «v5»)])))));
            (Pcon (SOME (Long «explorerProg» (Short «Let_3»))) [Pvar «v12»; Pvar «v11»; Pvar «v10»],
             Let (SOME «v9»)
               (App Opapp [App Opapp [Var (Short «clos_interp_check_size_list»); Var (Short «v44»)]; Var (Short «v11»)])
               (If (App (Test Equal IntT) [Var (Short «v9»); Lit (IntLit 0)]) (Lit (IntLit 0))
                  (App Opapp [App Opapp [Var (Short «clos_interp_check_size»); Var (Short «v9»)]; Var (Short «v10»)])));
            (Pcon (SOME (Long «explorerProg» (Short «Raise_4»))) [Pvar «v14»; Pvar «v13»],
             App Opapp [App Opapp [Var (Short «clos_interp_check_size»); Var (Short «v44»)]; Var (Short «v13»)]);
            (Pcon (SOME (Long «explorerProg» (Short «Handle_2»))) [Pvar «v18»; Pvar «v17»; Pvar «v16»],
             Let (SOME «v15»)
               (App Opapp [App Opapp [Var (Short «clos_interp_check_size»); Var (Short «v44»)]; Var (Short «v17»)])
               (If (App (Test Equal IntT) [Var (Short «v15»); Lit (IntLit 0)]) (Lit (IntLit 0))
                  (App Opapp [App Opapp [Var (Short «clos_interp_check_size»); Var (Short «v15»)]; Var (Short «v16»)])));
            (Pcon (SOME (Long «explorerProg» (Short «Tick_4»))) [Pvar «v20»; Pvar «v19»],
             App Opapp [App Opapp [Var (Short «clos_interp_check_size»); Var (Short «v44»)]; Var (Short «v19»)]);
            (Pcon (SOME (Long «explorerProg» (Short «Call_4»))) [Pvar «v24»; Pvar «v23»; Pvar «v22»; Pvar «v21»],
             Var (Short «v44»));
            (Pcon (SOME (Long «explorerProg» (Short «App_1»))) [Pvar «v29»; Pvar «v28»; Pvar «v27»; Pvar «v26»],
             Let (SOME «v25»)
               (App Opapp
                  [App Opapp
                     [Var (Short «clos_interp_check_size»);
                      Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v44»); Lit (IntLit 1)])
                        (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                           (Var (Short «k»)))]; Var (Short «v27»)])
               (If (App (Test Equal IntT) [Var (Short «v25»); Lit (IntLit 0)]) (Lit (IntLit 0))
                  (App Opapp
                     [App Opapp [Var (Short «clos_interp_check_size_list»); Var (Short «v25»)]; Var (Short «v26»)])));
            (Pcon (SOME (Long «explorerProg» (Short «Fn»))) [Pvar «v34»; Pvar «v33»; Pvar «v32»; Pvar «v31»; Pvar «v30»],
             Var (Short «v44»));
            (Pcon (SOME (Long «explorerProg» (Short «Letrec_1»)))
               [Pvar «v39»; Pvar «v38»; Pvar «v37»; Pvar «v36»; Pvar «v35»],Var (Short «v44»));
            (Pcon (SOME (Long «explorerProg» (Short «Op_2»))) [Pvar «v43»; Pvar «v42»; Pvar «v41»],
             Let (SOME «v40»)
               (App Opapp
                  [App Opapp [App Opapp [Var (Short «clos_interp_check_size_op»); Var (Short «v44»)]; Var (Short «v42»)];
                   App Opapp [Var (Long «List» (Short «length»)); Var (Short «v41»)]])
               (If (App (Test Equal IntT) [Var (Short «v40»); Lit (IntLit 0)]) (Lit (IntLit 0))
                  (App Opapp
                     [App Opapp [Var (Short «clos_interp_check_size_list»); Var (Short «v40»)]; Var (Short «v41»)])))]));
     («clos_interp_check_size_list»,«v4»,
      Fun «v5»
        (Mat (Var (Short «v5»))
           [(Pcon (SOME (Short «[]»)) [],Var (Short «v4»));
            (Pcon (SOME (Short «::»)) [Pvar «v3»; Pvar «v2»],
             Let (SOME «v1»)
               (App Opapp [App Opapp [Var (Short «clos_interp_check_size»); Var (Short «v4»)]; Var (Short «v3»)])
               (If (App (Test Equal IntT) [Var (Short «v1»); Lit (IntLit 0)]) (Lit (IntLit 0))
                  (App Opapp [App Opapp [Var (Short «clos_interp_check_size_list»); Var (Short «v1»)]; Var (Short «v2»)])))]))]
    «clos_interp_check_size» -/
def clos_interp_check_size_v : v :=
  Recclosure (merge_env from_flatProg_env_35 (merge_env from_closProg_env_147 init_env))
    [(implode (lit "clos_interp_check_size"), implode (lit "v44"),
        Fun (implode (lit "v45"))
          (Mat (Ident («namespace».Short (implode (lit "v45"))))
            [(Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Var_3")))))
                  [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                Ident («namespace».Short (implode (lit "v44")))),
              (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "If_4")))))
                  [Pvar (implode (lit "v8")), Pvar (implode (lit "v7")), Pvar (implode (lit "v6")),
                    Pvar (implode (lit "v5"))],
                Let (some (implode (lit "v4")))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "clos_interp_check_size"))),
                          Ident («namespace».Short (implode (lit "v44")))],
                      Ident («namespace».Short (implode (lit "v7")))])
                  (If
                    (App (Test ast.Equal IntT)
                      [Ident («namespace».Short (implode (lit "v4"))), Lit (IntLit (int_of_num 0))])
                    (Lit (IntLit (int_of_num 0)))
                    (Let (some (implode (lit "v3")))
                      (App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "clos_interp_check_size"))),
                              Ident («namespace».Short (implode (lit "v4")))],
                          Ident («namespace».Short (implode (lit "v6")))])
                      (If
                        (App (Test ast.Equal IntT)
                          [Ident («namespace».Short (implode (lit "v3"))), Lit (IntLit (int_of_num 0))])
                        (Lit (IntLit (int_of_num 0)))
                        (App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "clos_interp_check_size"))),
                                Ident («namespace».Short (implode (lit "v3")))],
                            Ident («namespace».Short (implode (lit "v5")))]))))),
              (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_3")))))
                  [Pvar (implode (lit "v12")), Pvar (implode (lit "v11")), Pvar (implode (lit "v10"))],
                Let (some (implode (lit "v9")))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "clos_interp_check_size_list"))),
                          Ident («namespace».Short (implode (lit "v44")))],
                      Ident («namespace».Short (implode (lit "v11")))])
                  (If
                    (App (Test ast.Equal IntT)
                      [Ident («namespace».Short (implode (lit "v9"))), Lit (IntLit (int_of_num 0))])
                    (Lit (IntLit (int_of_num 0)))
                    (App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "clos_interp_check_size"))),
                            Ident («namespace».Short (implode (lit "v9")))],
                        Ident («namespace».Short (implode (lit "v10")))]))),
              (Pcon
                  (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Raise_4")))))
                  [Pvar (implode (lit "v14")), Pvar (implode (lit "v13"))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "clos_interp_check_size"))),
                        Ident («namespace».Short (implode (lit "v44")))],
                    Ident («namespace».Short (implode (lit "v13")))]),
              (Pcon
                  (some
                    («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Handle_2")))))
                  [Pvar (implode (lit "v18")), Pvar (implode (lit "v17")), Pvar (implode (lit "v16"))],
                Let (some (implode (lit "v15")))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "clos_interp_check_size"))),
                          Ident («namespace».Short (implode (lit "v44")))],
                      Ident («namespace».Short (implode (lit "v17")))])
                  (If
                    (App (Test ast.Equal IntT)
                      [Ident («namespace».Short (implode (lit "v15"))), Lit (IntLit (int_of_num 0))])
                    (Lit (IntLit (int_of_num 0)))
                    (App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "clos_interp_check_size"))),
                            Ident («namespace».Short (implode (lit "v15")))],
                        Ident («namespace».Short (implode (lit "v16")))]))),
              (Pcon
                  (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Tick_4")))))
                  [Pvar (implode (lit "v20")), Pvar (implode (lit "v19"))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "clos_interp_check_size"))),
                        Ident («namespace».Short (implode (lit "v44")))],
                    Ident («namespace».Short (implode (lit "v19")))]),
              (Pcon
                  (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Call_4")))))
                  [Pvar (implode (lit "v24")), Pvar (implode (lit "v23")), Pvar (implode (lit "v22")),
                    Pvar (implode (lit "v21"))],
                Ident («namespace».Short (implode (lit "v44")))),
              (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "App_1")))))
                  [Pvar (implode (lit "v29")), Pvar (implode (lit "v28")), Pvar (implode (lit "v27")),
                    Pvar (implode (lit "v26"))],
                Let (some (implode (lit "v25")))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "clos_interp_check_size"))),
                          Let (some (implode (lit "k")))
                            (App (Arith ast.Sub IntT)
                              [Ident («namespace».Short (implode (lit "v44"))), Lit (IntLit (int_of_num 1))])
                            (If
                              (App (Test (Compare Lt) IntT)
                                [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                              (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k")))))],
                      Ident («namespace».Short (implode (lit "v27")))])
                  (If
                    (App (Test ast.Equal IntT)
                      [Ident («namespace».Short (implode (lit "v25"))), Lit (IntLit (int_of_num 0))])
                    (Lit (IntLit (int_of_num 0)))
                    (App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "clos_interp_check_size_list"))),
                            Ident («namespace».Short (implode (lit "v25")))],
                        Ident («namespace».Short (implode (lit "v26")))]))),
              (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Fn")))))
                  [Pvar (implode (lit "v34")), Pvar (implode (lit "v33")), Pvar (implode (lit "v32")),
                    Pvar (implode (lit "v31")), Pvar (implode (lit "v30"))],
                Ident («namespace».Short (implode (lit "v44")))),
              (Pcon
                  (some
                    («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Letrec_1")))))
                  [Pvar (implode (lit "v39")), Pvar (implode (lit "v38")), Pvar (implode (lit "v37")),
                    Pvar (implode (lit "v36")), Pvar (implode (lit "v35"))],
                Ident («namespace».Short (implode (lit "v44")))),
              (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
                  [Pvar (implode (lit "v43")), Pvar (implode (lit "v42")), Pvar (implode (lit "v41"))],
                Let (some (implode (lit "v40")))
                  (App Opapp
                    [App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "clos_interp_check_size_op"))),
                              Ident («namespace».Short (implode (lit "v44")))],
                          Ident («namespace».Short (implode (lit "v42")))],
                      App Opapp
                        [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "length")))),
                          Ident («namespace».Short (implode (lit "v41")))]])
                  (If
                    (App (Test ast.Equal IntT)
                      [Ident («namespace».Short (implode (lit "v40"))), Lit (IntLit (int_of_num 0))])
                    (Lit (IntLit (int_of_num 0)))
                    (App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "clos_interp_check_size_list"))),
                            Ident («namespace».Short (implode (lit "v40")))],
                        Ident («namespace».Short (implode (lit "v41")))])))])),
      (implode (lit "clos_interp_check_size_list"), implode (lit "v4"),
        Fun (implode (lit "v5"))
          (Mat (Ident («namespace».Short (implode (lit "v5"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [], Ident («namespace».Short (implode (lit "v4")))),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
                Let (some (implode (lit "v1")))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "clos_interp_check_size"))),
                          Ident («namespace».Short (implode (lit "v4")))],
                      Ident («namespace».Short (implode (lit "v3")))])
                  (If
                    (App (Test ast.Equal IntT)
                      [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 0))])
                    (Lit (IntLit (int_of_num 0)))
                    (App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "clos_interp_check_size_list"))),
                            Ident («namespace».Short (implode (lit "v1")))],
                        Ident («namespace».Short (implode (lit "v2")))])))]))]
    (implode (lit "clos_interp_check_size"))

/- HOL4: from_flatProg_env_36 =
  write «clos_interp_check_size» clos_interp_check_size_v
    (write «clos_interp_check_size_list» clos_interp_check_size_list_v from_flatProg_env_35) -/
def from_flatProg_env_36 : sem_env v :=
  write (implode (lit "clos_interp_check_size")) clos_interp_check_size_v
    (write (implode (lit "clos_interp_check_size_list")) clos_interp_check_size_list_v from_flatProg_env_35)

/- HOL4: clos_interp_can_interpret_list_v =
  Recclosure (merge_env from_flatProg_env_36 (merge_env from_closProg_env_147 init_env))
    [(«clos_interp_can_interpret»,«v38»,
      Mat (Var (Short «v38»))
        [(Pcon (SOME (Long «explorerProg» (Short «Var_3»))) [Pvar «v2»; Pvar «v1»],
          App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
         (Pcon (SOME (Long «explorerProg» (Short «If_4»))) [Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»],
          Log Andalso
            (Log Andalso (App Opapp [Var (Short «clos_interp_can_interpret»); Var (Short «v5»)])
               (App Opapp [Var (Short «clos_interp_can_interpret»); Var (Short «v4»)]))
            (App Opapp [Var (Short «clos_interp_can_interpret»); Var (Short «v3»)]));
         (Pcon (SOME (Long «explorerProg» (Short «Let_3»))) [Pvar «v9»; Pvar «v8»; Pvar «v7»],
          Log Andalso (App Opapp [Var (Short «clos_interp_can_interpret»); Var (Short «v7»)])
            (App Opapp [Var (Short «clos_interp_can_interpret_list»); Var (Short «v8»)]));
         (Pcon (SOME (Long «explorerProg» (Short «Raise_4»))) [Pvar «v11»; Pvar «v10»],
          App Opapp [Var (Short «clos_interp_can_interpret»); Var (Short «v10»)]);
         (Pcon (SOME (Long «explorerProg» (Short «Handle_2»))) [Pvar «v14»; Pvar «v13»; Pvar «v12»],
          Log Andalso (App Opapp [Var (Short «clos_interp_can_interpret»); Var (Short «v13»)])
            (App Opapp [Var (Short «clos_interp_can_interpret»); Var (Short «v12»)]));
         (Pcon (SOME (Long «explorerProg» (Short «Tick_4»))) [Pvar «v16»; Pvar «v15»],
          App Opapp [Var (Short «clos_interp_can_interpret»); Var (Short «v15»)]);
         (Pcon (SOME (Long «explorerProg» (Short «Call_4»))) [Pvar «v20»; Pvar «v19»; Pvar «v18»; Pvar «v17»],
          App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
         (Pcon (SOME (Long «explorerProg» (Short «App_1»))) [Pvar «v24»; Pvar «v23»; Pvar «v22»; Pvar «v21»],
          Log Andalso
            (Log Andalso
               (Log Andalso (App Opapp [Var (Short «option_is_none»); Var (Short «v23»)])
                  (App Opapp [Var (Short «clos_interp_can_interpret»); Var (Short «v22»)]))
               (App Opapp [Var (Short «clos_interp_can_interpret_list»); Var (Short «v21»)]))
            (App (Test Equal IntT) [App Opapp [Var (Long «List» (Short «length»)); Var (Short «v21»)]; Lit (IntLit 1)]));
         (Pcon (SOME (Long «explorerProg» (Short «Fn»))) [Pvar «v29»; Pvar «v28»; Pvar «v27»; Pvar «v26»; Pvar «v25»],
          App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
         (Pcon (SOME (Long «explorerProg» (Short «Letrec_1»)))
            [Pvar «v34»; Pvar «v33»; Pvar «v32»; Pvar «v31»; Pvar «v30»],
          App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
         (Pcon (SOME (Long «explorerProg» (Short «Op_2»))) [Pvar «v37»; Pvar «v36»; Pvar «v35»],
          Log Andalso
            (App Opapp
               [App Opapp [Var (Short «clos_interp_can_interpret_op»); Var (Short «v36»)];
                App Opapp [Var (Long «List» (Short «length»)); Var (Short «v35»)]])
            (App Opapp [Var (Short «clos_interp_can_interpret_list»); Var (Short «v35»)]))]);
     («clos_interp_can_interpret_list»,«v3»,
      Mat (Var (Short «v3»))
        [(Pcon (SOME (Short «[]»)) [],App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
         (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
          Log Andalso (App Opapp [Var (Short «clos_interp_can_interpret»); Var (Short «v2»)])
            (App Opapp [Var (Short «clos_interp_can_interpret_list»); Var (Short «v1»)]))])]
    «clos_interp_can_interpret_list» -/
def clos_interp_can_interpret_list_v : v :=
  Recclosure (merge_env from_flatProg_env_36 (merge_env from_closProg_env_147 init_env))
    [(implode (lit "clos_interp_can_interpret"), implode (lit "v38"),
        Mat (Ident («namespace».Short (implode (lit "v38"))))
          [(Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Var_3")))))
                [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
              App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "If_4")))))
                [Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4")),
                  Pvar (implode (lit "v3"))],
              Log Andalso
                (Log Andalso
                  (App Opapp
                    [Ident («namespace».Short (implode (lit "clos_interp_can_interpret"))),
                      Ident («namespace».Short (implode (lit "v5")))])
                  (App Opapp
                    [Ident («namespace».Short (implode (lit "clos_interp_can_interpret"))),
                      Ident («namespace».Short (implode (lit "v4")))]))
                (App Opapp
                  [Ident («namespace».Short (implode (lit "clos_interp_can_interpret"))),
                    Ident («namespace».Short (implode (lit "v3")))])),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_3")))))
                [Pvar (implode (lit "v9")), Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
              Log Andalso
                (App Opapp
                  [Ident («namespace».Short (implode (lit "clos_interp_can_interpret"))),
                    Ident («namespace».Short (implode (lit "v7")))])
                (App Opapp
                  [Ident («namespace».Short (implode (lit "clos_interp_can_interpret_list"))),
                    Ident («namespace».Short (implode (lit "v8")))])),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Raise_4")))))
                [Pvar (implode (lit "v11")), Pvar (implode (lit "v10"))],
              App Opapp
                [Ident («namespace».Short (implode (lit "clos_interp_can_interpret"))),
                  Ident («namespace».Short (implode (lit "v10")))]),
            (Pcon
                (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Handle_2")))))
                [Pvar (implode (lit "v14")), Pvar (implode (lit "v13")), Pvar (implode (lit "v12"))],
              Log Andalso
                (App Opapp
                  [Ident («namespace».Short (implode (lit "clos_interp_can_interpret"))),
                    Ident («namespace».Short (implode (lit "v13")))])
                (App Opapp
                  [Ident («namespace».Short (implode (lit "clos_interp_can_interpret"))),
                    Ident («namespace».Short (implode (lit "v12")))])),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Tick_4")))))
                [Pvar (implode (lit "v16")), Pvar (implode (lit "v15"))],
              App Opapp
                [Ident («namespace».Short (implode (lit "clos_interp_can_interpret"))),
                  Ident («namespace».Short (implode (lit "v15")))]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Call_4")))))
                [Pvar (implode (lit "v20")), Pvar (implode (lit "v19")), Pvar (implode (lit "v18")),
                  Pvar (implode (lit "v17"))],
              App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "App_1")))))
                [Pvar (implode (lit "v24")), Pvar (implode (lit "v23")), Pvar (implode (lit "v22")),
                  Pvar (implode (lit "v21"))],
              Log Andalso
                (Log Andalso
                  (Log Andalso
                    (App Opapp
                      [Ident («namespace».Short (implode (lit "option_is_none"))),
                        Ident («namespace».Short (implode (lit "v23")))])
                    (App Opapp
                      [Ident («namespace».Short (implode (lit "clos_interp_can_interpret"))),
                        Ident («namespace».Short (implode (lit "v22")))]))
                  (App Opapp
                    [Ident («namespace».Short (implode (lit "clos_interp_can_interpret_list"))),
                      Ident («namespace».Short (implode (lit "v21")))]))
                (App (Test ast.Equal IntT)
                  [App Opapp
                      [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "length")))),
                        Ident («namespace».Short (implode (lit "v21")))],
                    Lit (IntLit (int_of_num 1))])),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Fn")))))
                [Pvar (implode (lit "v29")), Pvar (implode (lit "v28")), Pvar (implode (lit "v27")),
                  Pvar (implode (lit "v26")), Pvar (implode (lit "v25"))],
              App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
            (Pcon
                (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Letrec_1")))))
                [Pvar (implode (lit "v34")), Pvar (implode (lit "v33")), Pvar (implode (lit "v32")),
                  Pvar (implode (lit "v31")), Pvar (implode (lit "v30"))],
              App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
                [Pvar (implode (lit "v37")), Pvar (implode (lit "v36")), Pvar (implode (lit "v35"))],
              Log Andalso
                (App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "clos_interp_can_interpret_op"))),
                        Ident («namespace».Short (implode (lit "v36")))],
                    App Opapp
                      [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "length")))),
                        Ident («namespace».Short (implode (lit "v35")))]])
                (App Opapp
                  [Ident («namespace».Short (implode (lit "clos_interp_can_interpret_list"))),
                    Ident («namespace».Short (implode (lit "v35")))]))]),
      (implode (lit "clos_interp_can_interpret_list"), implode (lit "v3"),
        Mat (Ident («namespace».Short (implode (lit "v3"))))
          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
              App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
            (Pcon (some («namespace».Short (implode (lit "::"))))
                [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
              Log Andalso
                (App Opapp
                  [Ident («namespace».Short (implode (lit "clos_interp_can_interpret"))),
                    Ident («namespace».Short (implode (lit "v2")))])
                (App Opapp
                  [Ident («namespace».Short (implode (lit "clos_interp_can_interpret_list"))),
                    Ident («namespace».Short (implode (lit "v1")))]))])]
    (implode (lit "clos_interp_can_interpret_list"))

/- HOL4: clos_interp_can_interpret_v =
  Recclosure (merge_env from_flatProg_env_36 (merge_env from_closProg_env_147 init_env))
    [(«clos_interp_can_interpret»,«v38»,
      Mat (Var (Short «v38»))
        [(Pcon (SOME (Long «explorerProg» (Short «Var_3»))) [Pvar «v2»; Pvar «v1»],
          App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
         (Pcon (SOME (Long «explorerProg» (Short «If_4»))) [Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»],
          Log Andalso
            (Log Andalso (App Opapp [Var (Short «clos_interp_can_interpret»); Var (Short «v5»)])
               (App Opapp [Var (Short «clos_interp_can_interpret»); Var (Short «v4»)]))
            (App Opapp [Var (Short «clos_interp_can_interpret»); Var (Short «v3»)]));
         (Pcon (SOME (Long «explorerProg» (Short «Let_3»))) [Pvar «v9»; Pvar «v8»; Pvar «v7»],
          Log Andalso (App Opapp [Var (Short «clos_interp_can_interpret»); Var (Short «v7»)])
            (App Opapp [Var (Short «clos_interp_can_interpret_list»); Var (Short «v8»)]));
         (Pcon (SOME (Long «explorerProg» (Short «Raise_4»))) [Pvar «v11»; Pvar «v10»],
          App Opapp [Var (Short «clos_interp_can_interpret»); Var (Short «v10»)]);
         (Pcon (SOME (Long «explorerProg» (Short «Handle_2»))) [Pvar «v14»; Pvar «v13»; Pvar «v12»],
          Log Andalso (App Opapp [Var (Short «clos_interp_can_interpret»); Var (Short «v13»)])
            (App Opapp [Var (Short «clos_interp_can_interpret»); Var (Short «v12»)]));
         (Pcon (SOME (Long «explorerProg» (Short «Tick_4»))) [Pvar «v16»; Pvar «v15»],
          App Opapp [Var (Short «clos_interp_can_interpret»); Var (Short «v15»)]);
         (Pcon (SOME (Long «explorerProg» (Short «Call_4»))) [Pvar «v20»; Pvar «v19»; Pvar «v18»; Pvar «v17»],
          App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
         (Pcon (SOME (Long «explorerProg» (Short «App_1»))) [Pvar «v24»; Pvar «v23»; Pvar «v22»; Pvar «v21»],
          Log Andalso
            (Log Andalso
               (Log Andalso (App Opapp [Var (Short «option_is_none»); Var (Short «v23»)])
                  (App Opapp [Var (Short «clos_interp_can_interpret»); Var (Short «v22»)]))
               (App Opapp [Var (Short «clos_interp_can_interpret_list»); Var (Short «v21»)]))
            (App (Test Equal IntT) [App Opapp [Var (Long «List» (Short «length»)); Var (Short «v21»)]; Lit (IntLit 1)]));
         (Pcon (SOME (Long «explorerProg» (Short «Fn»))) [Pvar «v29»; Pvar «v28»; Pvar «v27»; Pvar «v26»; Pvar «v25»],
          App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
         (Pcon (SOME (Long «explorerProg» (Short «Letrec_1»)))
            [Pvar «v34»; Pvar «v33»; Pvar «v32»; Pvar «v31»; Pvar «v30»],
          App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
         (Pcon (SOME (Long «explorerProg» (Short «Op_2»))) [Pvar «v37»; Pvar «v36»; Pvar «v35»],
          Log Andalso
            (App Opapp
               [App Opapp [Var (Short «clos_interp_can_interpret_op»); Var (Short «v36»)];
                App Opapp [Var (Long «List» (Short «length»)); Var (Short «v35»)]])
            (App Opapp [Var (Short «clos_interp_can_interpret_list»); Var (Short «v35»)]))]);
     («clos_interp_can_interpret_list»,«v3»,
      Mat (Var (Short «v3»))
        [(Pcon (SOME (Short «[]»)) [],App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
         (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
          Log Andalso (App Opapp [Var (Short «clos_interp_can_interpret»); Var (Short «v2»)])
            (App Opapp [Var (Short «clos_interp_can_interpret_list»); Var (Short «v1»)]))])] «clos_interp_can_interpret» -/
def clos_interp_can_interpret_v : v :=
  Recclosure (merge_env from_flatProg_env_36 (merge_env from_closProg_env_147 init_env))
    [(implode (lit "clos_interp_can_interpret"), implode (lit "v38"),
        Mat (Ident («namespace».Short (implode (lit "v38"))))
          [(Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Var_3")))))
                [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
              App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "If_4")))))
                [Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4")),
                  Pvar (implode (lit "v3"))],
              Log Andalso
                (Log Andalso
                  (App Opapp
                    [Ident («namespace».Short (implode (lit "clos_interp_can_interpret"))),
                      Ident («namespace».Short (implode (lit "v5")))])
                  (App Opapp
                    [Ident («namespace».Short (implode (lit "clos_interp_can_interpret"))),
                      Ident («namespace».Short (implode (lit "v4")))]))
                (App Opapp
                  [Ident («namespace».Short (implode (lit "clos_interp_can_interpret"))),
                    Ident («namespace».Short (implode (lit "v3")))])),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_3")))))
                [Pvar (implode (lit "v9")), Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
              Log Andalso
                (App Opapp
                  [Ident («namespace».Short (implode (lit "clos_interp_can_interpret"))),
                    Ident («namespace».Short (implode (lit "v7")))])
                (App Opapp
                  [Ident («namespace».Short (implode (lit "clos_interp_can_interpret_list"))),
                    Ident («namespace».Short (implode (lit "v8")))])),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Raise_4")))))
                [Pvar (implode (lit "v11")), Pvar (implode (lit "v10"))],
              App Opapp
                [Ident («namespace».Short (implode (lit "clos_interp_can_interpret"))),
                  Ident («namespace».Short (implode (lit "v10")))]),
            (Pcon
                (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Handle_2")))))
                [Pvar (implode (lit "v14")), Pvar (implode (lit "v13")), Pvar (implode (lit "v12"))],
              Log Andalso
                (App Opapp
                  [Ident («namespace».Short (implode (lit "clos_interp_can_interpret"))),
                    Ident («namespace».Short (implode (lit "v13")))])
                (App Opapp
                  [Ident («namespace».Short (implode (lit "clos_interp_can_interpret"))),
                    Ident («namespace».Short (implode (lit "v12")))])),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Tick_4")))))
                [Pvar (implode (lit "v16")), Pvar (implode (lit "v15"))],
              App Opapp
                [Ident («namespace».Short (implode (lit "clos_interp_can_interpret"))),
                  Ident («namespace».Short (implode (lit "v15")))]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Call_4")))))
                [Pvar (implode (lit "v20")), Pvar (implode (lit "v19")), Pvar (implode (lit "v18")),
                  Pvar (implode (lit "v17"))],
              App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "App_1")))))
                [Pvar (implode (lit "v24")), Pvar (implode (lit "v23")), Pvar (implode (lit "v22")),
                  Pvar (implode (lit "v21"))],
              Log Andalso
                (Log Andalso
                  (Log Andalso
                    (App Opapp
                      [Ident («namespace».Short (implode (lit "option_is_none"))),
                        Ident («namespace».Short (implode (lit "v23")))])
                    (App Opapp
                      [Ident («namespace».Short (implode (lit "clos_interp_can_interpret"))),
                        Ident («namespace».Short (implode (lit "v22")))]))
                  (App Opapp
                    [Ident («namespace».Short (implode (lit "clos_interp_can_interpret_list"))),
                      Ident («namespace».Short (implode (lit "v21")))]))
                (App (Test ast.Equal IntT)
                  [App Opapp
                      [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "length")))),
                        Ident («namespace».Short (implode (lit "v21")))],
                    Lit (IntLit (int_of_num 1))])),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Fn")))))
                [Pvar (implode (lit "v29")), Pvar (implode (lit "v28")), Pvar (implode (lit "v27")),
                  Pvar (implode (lit "v26")), Pvar (implode (lit "v25"))],
              App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
            (Pcon
                (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Letrec_1")))))
                [Pvar (implode (lit "v34")), Pvar (implode (lit "v33")), Pvar (implode (lit "v32")),
                  Pvar (implode (lit "v31")), Pvar (implode (lit "v30"))],
              App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
                [Pvar (implode (lit "v37")), Pvar (implode (lit "v36")), Pvar (implode (lit "v35"))],
              Log Andalso
                (App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "clos_interp_can_interpret_op"))),
                        Ident («namespace».Short (implode (lit "v36")))],
                    App Opapp
                      [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "length")))),
                        Ident («namespace».Short (implode (lit "v35")))]])
                (App Opapp
                  [Ident («namespace».Short (implode (lit "clos_interp_can_interpret_list"))),
                    Ident («namespace».Short (implode (lit "v35")))]))]),
      (implode (lit "clos_interp_can_interpret_list"), implode (lit "v3"),
        Mat (Ident («namespace».Short (implode (lit "v3"))))
          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
              App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
            (Pcon (some («namespace».Short (implode (lit "::"))))
                [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
              Log Andalso
                (App Opapp
                  [Ident («namespace».Short (implode (lit "clos_interp_can_interpret"))),
                    Ident («namespace».Short (implode (lit "v2")))])
                (App Opapp
                  [Ident («namespace».Short (implode (lit "clos_interp_can_interpret_list"))),
                    Ident («namespace».Short (implode (lit "v1")))]))])]
    (implode (lit "clos_interp_can_interpret"))

/- HOL4: from_flatProg_env_37 =
  write «clos_interp_can_interpret» clos_interp_can_interpret_v
    (write «clos_interp_can_interpret_list» clos_interp_can_interpret_list_v from_flatProg_env_36) -/
def from_flatProg_env_37 : sem_env v :=
  write (implode (lit "clos_interp_can_interpret")) clos_interp_can_interpret_v
    (write (implode (lit "clos_interp_can_interpret_list")) clos_interp_can_interpret_list_v from_flatProg_env_36)

/- HOL4: clos_interp_nontrivial_size_v =
  Closure (merge_env from_flatProg_env_37 (merge_env from_closProg_env_147 init_env)) «v1»
    (App (Test Equal IntT)
       [App Opapp [App Opapp [Var (Short «clos_interp_check_size»); Lit (IntLit 8)]; Var (Short «v1»)]; Lit (IntLit 0)]) -/
def clos_interp_nontrivial_size_v : v :=
  Closure (merge_env from_flatProg_env_37 (merge_env from_closProg_env_147 init_env)) (implode (lit "v1"))
    (App (Test ast.Equal IntT)
      [App Opapp
          [App Opapp [Ident («namespace».Short (implode (lit "clos_interp_check_size"))), Lit (IntLit (int_of_num 8))],
            Ident («namespace».Short (implode (lit "v1")))],
        Lit (IntLit (int_of_num 0))])

/- HOL4: from_flatProg_env_38 = write «clos_interp_nontrivial_size» clos_interp_nontrivial_size_v from_flatProg_env_37 -/
def from_flatProg_env_38 : sem_env v :=
  write (implode (lit "clos_interp_nontrivial_size")) clos_interp_nontrivial_size_v from_flatProg_env_37

/- HOL4: clos_interp_to_constant_list_v =
  Recclosure (merge_env from_flatProg_env_38 (merge_env from_closProg_env_147 init_env))
    [(«clos_interp_to_constant»,«v40»,
      Mat (Var (Short «v40»))
        [(Pcon (SOME (Long «explorerProg» (Short «Var_3»))) [Pvar «v2»; Pvar «v1»],
          Con (SOME (Long «explorerProg» (Short «Constcons»)))
            [Lit (IntLit 0);
             Con (SOME (Short «::»))
               [Con (SOME (Long «explorerProg» (Short «Constint»))) [Var (Short «v1»)]; Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Long «explorerProg» (Short «If_4»))) [Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»],
          Con (SOME (Long «explorerProg» (Short «Constcons»)))
            [Lit (IntLit 0);
             Con (SOME (Short «::»))
               [App Opapp [Var (Short «clos_interp_to_constant»); Var (Short «v5»)];
                Con (SOME (Short «::»))
                  [App Opapp [Var (Short «clos_interp_to_constant»); Var (Short «v4»)];
                   Con (SOME (Short «::»))
                     [App Opapp [Var (Short «clos_interp_to_constant»); Var (Short «v3»)]; Con (SOME (Short «[]»)) []]]]]);
         (Pcon (SOME (Long «explorerProg» (Short «Let_3»))) [Pvar «v9»; Pvar «v8»; Pvar «v7»],
          Con (SOME (Long «explorerProg» (Short «Constcons»)))
            [Lit (IntLit 1);
             Con (SOME (Short «::»))
               [App Opapp [Var (Short «clos_interp_to_constant_list»); Var (Short «v8»)];
                Con (SOME (Short «::»))
                  [App Opapp [Var (Short «clos_interp_to_constant»); Var (Short «v7»)]; Con (SOME (Short «[]»)) []]]]);
         (Pcon (SOME (Long «explorerProg» (Short «Raise_4»))) [Pvar «v11»; Pvar «v10»],
          Con (SOME (Long «explorerProg» (Short «Constcons»)))
            [Lit (IntLit 3);
             Con (SOME (Short «::»))
               [App Opapp [Var (Short «clos_interp_to_constant»); Var (Short «v10»)]; Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Long «explorerProg» (Short «Handle_2»))) [Pvar «v14»; Pvar «v13»; Pvar «v12»],
          Con (SOME (Long «explorerProg» (Short «Constcons»)))
            [Lit (IntLit 2);
             Con (SOME (Short «::»))
               [App Opapp [Var (Short «clos_interp_to_constant»); Var (Short «v13»)];
                Con (SOME (Short «::»))
                  [App Opapp [Var (Short «clos_interp_to_constant»); Var (Short «v12»)]; Con (SOME (Short «[]»)) []]]]);
         (Pcon (SOME (Long «explorerProg» (Short «Tick_4»))) [Pvar «v16»; Pvar «v15»],
          Con (SOME (Long «explorerProg» (Short «Constcons»)))
            [Lit (IntLit 4);
             Con (SOME (Short «::»))
               [App Opapp [Var (Short «clos_interp_to_constant»); Var (Short «v15»)]; Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Long «explorerProg» (Short «Call_4»))) [Pvar «v20»; Pvar «v19»; Pvar «v18»; Pvar «v17»],
          Con (SOME (Long «explorerProg» (Short «Constint»))) [Lit (IntLit 0)]);
         (Pcon (SOME (Long «explorerProg» (Short «App_1»))) [Pvar «v26»; Pvar «v25»; Pvar «v24»; Pvar «v23»],
          Con (SOME (Long «explorerProg» (Short «Constcons»)))
            [Lit (IntLit 0);
             Con (SOME (Short «::»))
               [App Opapp [Var (Short «clos_interp_to_constant»); Var (Short «v24»)];
                Con (SOME (Short «::»))
                  [Mat (Var (Short «v23»))
                     [(Pcon (SOME (Short «[]»)) [],Con (SOME (Long «explorerProg» (Short «Constint»))) [Lit (IntLit 0)]);
                      (Pcon (SOME (Short «::»)) [Pvar «v22»; Pvar «v21»],
                       App Opapp [Var (Short «clos_interp_to_constant»); Var (Short «v22»)])];
                   Con (SOME (Short «[]»)) []]]]);
         (Pcon (SOME (Long «explorerProg» (Short «Fn»))) [Pvar «v31»; Pvar «v30»; Pvar «v29»; Pvar «v28»; Pvar «v27»],
          Con (SOME (Long «explorerProg» (Short «Constint»))) [Lit (IntLit 0)]);
         (Pcon (SOME (Long «explorerProg» (Short «Letrec_1»)))
            [Pvar «v36»; Pvar «v35»; Pvar «v34»; Pvar «v33»; Pvar «v32»],
          Con (SOME (Long «explorerProg» (Short «Constint»))) [Lit (IntLit 0)]);
         (Pcon (SOME (Long «explorerProg» (Short «Op_2»))) [Pvar «v39»; Pvar «v38»; Pvar «v37»],
          App Opapp
            [App Opapp
               [App Opapp [Var (Short «clos_interp_to_constant_op»); Var (Short «v38»)];
                App Opapp [Var (Long «List» (Short «length»)); Var (Short «v37»)]];
             App Opapp [Var (Short «clos_interp_to_constant_list»); Var (Short «v37»)]])]);
     («clos_interp_to_constant_list»,«v3»,
      Mat (Var (Short «v3»))
        [(Pcon (SOME (Short «[]»)) [],
          Con (SOME (Long «explorerProg» (Short «Constcons»))) [Lit (IntLit 0); Con (SOME (Short «[]»)) []]);
         (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
          Con (SOME (Long «explorerProg» (Short «Constcons»)))
            [Lit (IntLit 0);
             Con (SOME (Short «::»))
               [App Opapp [Var (Short «clos_interp_to_constant»); Var (Short «v2»)];
                Con (SOME (Short «::»))
                  [App Opapp [Var (Short «clos_interp_to_constant_list»); Var (Short «v1»)]; Con (SOME (Short «[]»)) []]]])])]
    «clos_interp_to_constant_list» -/
def clos_interp_to_constant_list_v : v :=
  Recclosure (merge_env from_flatProg_env_38 (merge_env from_closProg_env_147 init_env))
    [(implode (lit "clos_interp_to_constant"), implode (lit "v40"),
        Mat (Ident («namespace».Short (implode (lit "v40"))))
          [(Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Var_3")))))
                [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
              Con
                (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Constcons")))))
                [Lit (IntLit (int_of_num 0)),
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Con
                        (some
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "Constint")))))
                        [Ident («namespace».Short (implode (lit "v1")))],
                      Con (some («namespace».Short (implode (lit "[]")))) []]]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "If_4")))))
                [Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4")),
                  Pvar (implode (lit "v3"))],
              Con
                (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Constcons")))))
                [Lit (IntLit (int_of_num 0)),
                  Con (some («namespace».Short (implode (lit "::"))))
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "clos_interp_to_constant"))),
                          Ident («namespace».Short (implode (lit "v5")))],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "clos_interp_to_constant"))),
                              Ident («namespace».Short (implode (lit "v4")))],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "clos_interp_to_constant"))),
                                  Ident («namespace».Short (implode (lit "v3")))],
                              Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_3")))))
                [Pvar (implode (lit "v9")), Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
              Con
                (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Constcons")))))
                [Lit (IntLit (int_of_num 1)),
                  Con (some («namespace».Short (implode (lit "::"))))
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "clos_interp_to_constant_list"))),
                          Ident («namespace».Short (implode (lit "v8")))],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "clos_interp_to_constant"))),
                              Ident («namespace».Short (implode (lit "v7")))],
                          Con (some («namespace».Short (implode (lit "[]")))) []]]]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Raise_4")))))
                [Pvar (implode (lit "v11")), Pvar (implode (lit "v10"))],
              Con
                (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Constcons")))))
                [Lit (IntLit (int_of_num 3)),
                  Con (some («namespace».Short (implode (lit "::"))))
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "clos_interp_to_constant"))),
                          Ident («namespace».Short (implode (lit "v10")))],
                      Con (some («namespace».Short (implode (lit "[]")))) []]]),
            (Pcon
                (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Handle_2")))))
                [Pvar (implode (lit "v14")), Pvar (implode (lit "v13")), Pvar (implode (lit "v12"))],
              Con
                (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Constcons")))))
                [Lit (IntLit (int_of_num 2)),
                  Con (some («namespace».Short (implode (lit "::"))))
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "clos_interp_to_constant"))),
                          Ident («namespace».Short (implode (lit "v13")))],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "clos_interp_to_constant"))),
                              Ident («namespace».Short (implode (lit "v12")))],
                          Con (some («namespace».Short (implode (lit "[]")))) []]]]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Tick_4")))))
                [Pvar (implode (lit "v16")), Pvar (implode (lit "v15"))],
              Con
                (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Constcons")))))
                [Lit (IntLit (int_of_num 4)),
                  Con (some («namespace».Short (implode (lit "::"))))
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "clos_interp_to_constant"))),
                          Ident («namespace».Short (implode (lit "v15")))],
                      Con (some («namespace».Short (implode (lit "[]")))) []]]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Call_4")))))
                [Pvar (implode (lit "v20")), Pvar (implode (lit "v19")), Pvar (implode (lit "v18")),
                  Pvar (implode (lit "v17"))],
              Con
                (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Constint")))))
                [Lit (IntLit (int_of_num 0))]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "App_1")))))
                [Pvar (implode (lit "v26")), Pvar (implode (lit "v25")), Pvar (implode (lit "v24")),
                  Pvar (implode (lit "v23"))],
              Con
                (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Constcons")))))
                [Lit (IntLit (int_of_num 0)),
                  Con (some («namespace».Short (implode (lit "::"))))
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "clos_interp_to_constant"))),
                          Ident («namespace».Short (implode (lit "v24")))],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Mat (Ident («namespace».Short (implode (lit "v23"))))
                            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Constint")))))
                                  [Lit (IntLit (int_of_num 0))]),
                              (Pcon (some («namespace».Short (implode (lit "::"))))
                                  [Pvar (implode (lit "v22")), Pvar (implode (lit "v21"))],
                                App Opapp
                                  [Ident («namespace».Short (implode (lit "clos_interp_to_constant"))),
                                    Ident («namespace».Short (implode (lit "v22")))])],
                          Con (some («namespace».Short (implode (lit "[]")))) []]]]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Fn")))))
                [Pvar (implode (lit "v31")), Pvar (implode (lit "v30")), Pvar (implode (lit "v29")),
                  Pvar (implode (lit "v28")), Pvar (implode (lit "v27"))],
              Con
                (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Constint")))))
                [Lit (IntLit (int_of_num 0))]),
            (Pcon
                (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Letrec_1")))))
                [Pvar (implode (lit "v36")), Pvar (implode (lit "v35")), Pvar (implode (lit "v34")),
                  Pvar (implode (lit "v33")), Pvar (implode (lit "v32"))],
              Con
                (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Constint")))))
                [Lit (IntLit (int_of_num 0))]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
                [Pvar (implode (lit "v39")), Pvar (implode (lit "v38")), Pvar (implode (lit "v37"))],
              App Opapp
                [App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "clos_interp_to_constant_op"))),
                          Ident («namespace».Short (implode (lit "v38")))],
                      App Opapp
                        [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "length")))),
                          Ident («namespace».Short (implode (lit "v37")))]],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "clos_interp_to_constant_list"))),
                      Ident («namespace».Short (implode (lit "v37")))]])]),
      (implode (lit "clos_interp_to_constant_list"), implode (lit "v3"),
        Mat (Ident («namespace».Short (implode (lit "v3"))))
          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
              Con
                (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Constcons")))))
                [Lit (IntLit (int_of_num 0)), Con (some («namespace».Short (implode (lit "[]")))) []]),
            (Pcon (some («namespace».Short (implode (lit "::"))))
                [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
              Con
                (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Constcons")))))
                [Lit (IntLit (int_of_num 0)),
                  Con (some («namespace».Short (implode (lit "::"))))
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "clos_interp_to_constant"))),
                          Ident («namespace».Short (implode (lit "v2")))],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "clos_interp_to_constant_list"))),
                              Ident («namespace».Short (implode (lit "v1")))],
                          Con (some («namespace».Short (implode (lit "[]")))) []]]])])]
    (implode (lit "clos_interp_to_constant_list"))

/- HOL4: clos_interp_to_constant_v =
  Recclosure (merge_env from_flatProg_env_38 (merge_env from_closProg_env_147 init_env))
    [(«clos_interp_to_constant»,«v40»,
      Mat (Var (Short «v40»))
        [(Pcon (SOME (Long «explorerProg» (Short «Var_3»))) [Pvar «v2»; Pvar «v1»],
          Con (SOME (Long «explorerProg» (Short «Constcons»)))
            [Lit (IntLit 0);
             Con (SOME (Short «::»))
               [Con (SOME (Long «explorerProg» (Short «Constint»))) [Var (Short «v1»)]; Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Long «explorerProg» (Short «If_4»))) [Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»],
          Con (SOME (Long «explorerProg» (Short «Constcons»)))
            [Lit (IntLit 0);
             Con (SOME (Short «::»))
               [App Opapp [Var (Short «clos_interp_to_constant»); Var (Short «v5»)];
                Con (SOME (Short «::»))
                  [App Opapp [Var (Short «clos_interp_to_constant»); Var (Short «v4»)];
                   Con (SOME (Short «::»))
                     [App Opapp [Var (Short «clos_interp_to_constant»); Var (Short «v3»)]; Con (SOME (Short «[]»)) []]]]]);
         (Pcon (SOME (Long «explorerProg» (Short «Let_3»))) [Pvar «v9»; Pvar «v8»; Pvar «v7»],
          Con (SOME (Long «explorerProg» (Short «Constcons»)))
            [Lit (IntLit 1);
             Con (SOME (Short «::»))
               [App Opapp [Var (Short «clos_interp_to_constant_list»); Var (Short «v8»)];
                Con (SOME (Short «::»))
                  [App Opapp [Var (Short «clos_interp_to_constant»); Var (Short «v7»)]; Con (SOME (Short «[]»)) []]]]);
         (Pcon (SOME (Long «explorerProg» (Short «Raise_4»))) [Pvar «v11»; Pvar «v10»],
          Con (SOME (Long «explorerProg» (Short «Constcons»)))
            [Lit (IntLit 3);
             Con (SOME (Short «::»))
               [App Opapp [Var (Short «clos_interp_to_constant»); Var (Short «v10»)]; Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Long «explorerProg» (Short «Handle_2»))) [Pvar «v14»; Pvar «v13»; Pvar «v12»],
          Con (SOME (Long «explorerProg» (Short «Constcons»)))
            [Lit (IntLit 2);
             Con (SOME (Short «::»))
               [App Opapp [Var (Short «clos_interp_to_constant»); Var (Short «v13»)];
                Con (SOME (Short «::»))
                  [App Opapp [Var (Short «clos_interp_to_constant»); Var (Short «v12»)]; Con (SOME (Short «[]»)) []]]]);
         (Pcon (SOME (Long «explorerProg» (Short «Tick_4»))) [Pvar «v16»; Pvar «v15»],
          Con (SOME (Long «explorerProg» (Short «Constcons»)))
            [Lit (IntLit 4);
             Con (SOME (Short «::»))
               [App Opapp [Var (Short «clos_interp_to_constant»); Var (Short «v15»)]; Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Long «explorerProg» (Short «Call_4»))) [Pvar «v20»; Pvar «v19»; Pvar «v18»; Pvar «v17»],
          Con (SOME (Long «explorerProg» (Short «Constint»))) [Lit (IntLit 0)]);
         (Pcon (SOME (Long «explorerProg» (Short «App_1»))) [Pvar «v26»; Pvar «v25»; Pvar «v24»; Pvar «v23»],
          Con (SOME (Long «explorerProg» (Short «Constcons»)))
            [Lit (IntLit 0);
             Con (SOME (Short «::»))
               [App Opapp [Var (Short «clos_interp_to_constant»); Var (Short «v24»)];
                Con (SOME (Short «::»))
                  [Mat (Var (Short «v23»))
                     [(Pcon (SOME (Short «[]»)) [],Con (SOME (Long «explorerProg» (Short «Constint»))) [Lit (IntLit 0)]);
                      (Pcon (SOME (Short «::»)) [Pvar «v22»; Pvar «v21»],
                       App Opapp [Var (Short «clos_interp_to_constant»); Var (Short «v22»)])];
                   Con (SOME (Short «[]»)) []]]]);
         (Pcon (SOME (Long «explorerProg» (Short «Fn»))) [Pvar «v31»; Pvar «v30»; Pvar «v29»; Pvar «v28»; Pvar «v27»],
          Con (SOME (Long «explorerProg» (Short «Constint»))) [Lit (IntLit 0)]);
         (Pcon (SOME (Long «explorerProg» (Short «Letrec_1»)))
            [Pvar «v36»; Pvar «v35»; Pvar «v34»; Pvar «v33»; Pvar «v32»],
          Con (SOME (Long «explorerProg» (Short «Constint»))) [Lit (IntLit 0)]);
         (Pcon (SOME (Long «explorerProg» (Short «Op_2»))) [Pvar «v39»; Pvar «v38»; Pvar «v37»],
          App Opapp
            [App Opapp
               [App Opapp [Var (Short «clos_interp_to_constant_op»); Var (Short «v38»)];
                App Opapp [Var (Long «List» (Short «length»)); Var (Short «v37»)]];
             App Opapp [Var (Short «clos_interp_to_constant_list»); Var (Short «v37»)]])]);
     («clos_interp_to_constant_list»,«v3»,
      Mat (Var (Short «v3»))
        [(Pcon (SOME (Short «[]»)) [],
          Con (SOME (Long «explorerProg» (Short «Constcons»))) [Lit (IntLit 0); Con (SOME (Short «[]»)) []]);
         (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
          Con (SOME (Long «explorerProg» (Short «Constcons»)))
            [Lit (IntLit 0);
             Con (SOME (Short «::»))
               [App Opapp [Var (Short «clos_interp_to_constant»); Var (Short «v2»)];
                Con (SOME (Short «::»))
                  [App Opapp [Var (Short «clos_interp_to_constant_list»); Var (Short «v1»)]; Con (SOME (Short «[]»)) []]]])])]
    «clos_interp_to_constant» -/
def clos_interp_to_constant_v : v :=
  Recclosure (merge_env from_flatProg_env_38 (merge_env from_closProg_env_147 init_env))
    [(implode (lit "clos_interp_to_constant"), implode (lit "v40"),
        Mat (Ident («namespace».Short (implode (lit "v40"))))
          [(Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Var_3")))))
                [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
              Con
                (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Constcons")))))
                [Lit (IntLit (int_of_num 0)),
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Con
                        (some
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "Constint")))))
                        [Ident («namespace».Short (implode (lit "v1")))],
                      Con (some («namespace».Short (implode (lit "[]")))) []]]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "If_4")))))
                [Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4")),
                  Pvar (implode (lit "v3"))],
              Con
                (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Constcons")))))
                [Lit (IntLit (int_of_num 0)),
                  Con (some («namespace».Short (implode (lit "::"))))
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "clos_interp_to_constant"))),
                          Ident («namespace».Short (implode (lit "v5")))],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "clos_interp_to_constant"))),
                              Ident («namespace».Short (implode (lit "v4")))],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "clos_interp_to_constant"))),
                                  Ident («namespace».Short (implode (lit "v3")))],
                              Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_3")))))
                [Pvar (implode (lit "v9")), Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
              Con
                (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Constcons")))))
                [Lit (IntLit (int_of_num 1)),
                  Con (some («namespace».Short (implode (lit "::"))))
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "clos_interp_to_constant_list"))),
                          Ident («namespace».Short (implode (lit "v8")))],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "clos_interp_to_constant"))),
                              Ident («namespace».Short (implode (lit "v7")))],
                          Con (some («namespace».Short (implode (lit "[]")))) []]]]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Raise_4")))))
                [Pvar (implode (lit "v11")), Pvar (implode (lit "v10"))],
              Con
                (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Constcons")))))
                [Lit (IntLit (int_of_num 3)),
                  Con (some («namespace».Short (implode (lit "::"))))
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "clos_interp_to_constant"))),
                          Ident («namespace».Short (implode (lit "v10")))],
                      Con (some («namespace».Short (implode (lit "[]")))) []]]),
            (Pcon
                (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Handle_2")))))
                [Pvar (implode (lit "v14")), Pvar (implode (lit "v13")), Pvar (implode (lit "v12"))],
              Con
                (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Constcons")))))
                [Lit (IntLit (int_of_num 2)),
                  Con (some («namespace».Short (implode (lit "::"))))
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "clos_interp_to_constant"))),
                          Ident («namespace».Short (implode (lit "v13")))],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "clos_interp_to_constant"))),
                              Ident («namespace».Short (implode (lit "v12")))],
                          Con (some («namespace».Short (implode (lit "[]")))) []]]]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Tick_4")))))
                [Pvar (implode (lit "v16")), Pvar (implode (lit "v15"))],
              Con
                (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Constcons")))))
                [Lit (IntLit (int_of_num 4)),
                  Con (some («namespace».Short (implode (lit "::"))))
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "clos_interp_to_constant"))),
                          Ident («namespace».Short (implode (lit "v15")))],
                      Con (some («namespace».Short (implode (lit "[]")))) []]]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Call_4")))))
                [Pvar (implode (lit "v20")), Pvar (implode (lit "v19")), Pvar (implode (lit "v18")),
                  Pvar (implode (lit "v17"))],
              Con
                (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Constint")))))
                [Lit (IntLit (int_of_num 0))]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "App_1")))))
                [Pvar (implode (lit "v26")), Pvar (implode (lit "v25")), Pvar (implode (lit "v24")),
                  Pvar (implode (lit "v23"))],
              Con
                (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Constcons")))))
                [Lit (IntLit (int_of_num 0)),
                  Con (some («namespace».Short (implode (lit "::"))))
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "clos_interp_to_constant"))),
                          Ident («namespace».Short (implode (lit "v24")))],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Mat (Ident («namespace».Short (implode (lit "v23"))))
                            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Constint")))))
                                  [Lit (IntLit (int_of_num 0))]),
                              (Pcon (some («namespace».Short (implode (lit "::"))))
                                  [Pvar (implode (lit "v22")), Pvar (implode (lit "v21"))],
                                App Opapp
                                  [Ident («namespace».Short (implode (lit "clos_interp_to_constant"))),
                                    Ident («namespace».Short (implode (lit "v22")))])],
                          Con (some («namespace».Short (implode (lit "[]")))) []]]]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Fn")))))
                [Pvar (implode (lit "v31")), Pvar (implode (lit "v30")), Pvar (implode (lit "v29")),
                  Pvar (implode (lit "v28")), Pvar (implode (lit "v27"))],
              Con
                (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Constint")))))
                [Lit (IntLit (int_of_num 0))]),
            (Pcon
                (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Letrec_1")))))
                [Pvar (implode (lit "v36")), Pvar (implode (lit "v35")), Pvar (implode (lit "v34")),
                  Pvar (implode (lit "v33")), Pvar (implode (lit "v32"))],
              Con
                (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Constint")))))
                [Lit (IntLit (int_of_num 0))]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
                [Pvar (implode (lit "v39")), Pvar (implode (lit "v38")), Pvar (implode (lit "v37"))],
              App Opapp
                [App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "clos_interp_to_constant_op"))),
                          Ident («namespace».Short (implode (lit "v38")))],
                      App Opapp
                        [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "length")))),
                          Ident («namespace».Short (implode (lit "v37")))]],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "clos_interp_to_constant_list"))),
                      Ident («namespace».Short (implode (lit "v37")))]])]),
      (implode (lit "clos_interp_to_constant_list"), implode (lit "v3"),
        Mat (Ident («namespace».Short (implode (lit "v3"))))
          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
              Con
                (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Constcons")))))
                [Lit (IntLit (int_of_num 0)), Con (some («namespace».Short (implode (lit "[]")))) []]),
            (Pcon (some («namespace».Short (implode (lit "::"))))
                [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
              Con
                (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Constcons")))))
                [Lit (IntLit (int_of_num 0)),
                  Con (some («namespace».Short (implode (lit "::"))))
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "clos_interp_to_constant"))),
                          Ident («namespace».Short (implode (lit "v2")))],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "clos_interp_to_constant_list"))),
                              Ident («namespace».Short (implode (lit "v1")))],
                          Con (some («namespace».Short (implode (lit "[]")))) []]]])])]
    (implode (lit "clos_interp_to_constant"))

/- HOL4: from_flatProg_env_39 =
  write «clos_interp_to_constant» clos_interp_to_constant_v
    (write «clos_interp_to_constant_list» clos_interp_to_constant_list_v from_flatProg_env_38) -/
def from_flatProg_env_39 : sem_env v :=
  write (implode (lit "clos_interp_to_constant")) clos_interp_to_constant_v
    (write (implode (lit "clos_interp_to_constant_list")) clos_interp_to_constant_list_v from_flatProg_env_38)

/- HOL4: clos_interp_opt_interp_v =
  Closure (merge_env from_flatProg_env_39 (merge_env from_closProg_env_147 init_env)) «v1»
    (If
       (Log Andalso (App Opapp [Var (Short «clos_interp_can_interpret»); Var (Short «v1»)])
          (App Opapp [Var (Short «clos_interp_nontrivial_size»); Var (Short «v1»)]))
       (Con (SOME (Short «Some»))
          [Con (SOME (Long «explorerProg» (Short «App_1»)))
             [Con (SOME (Long «explorerProg» (Short «None_1»))) []; Con (SOME (Short «None»)) [];
              Con (SOME (Long «explorerProg» (Short «App_1»)))
                [Con (SOME (Long «explorerProg» (Short «None_1»))) []; Con (SOME (Short «None»)) [];
                 Con (SOME (Long «explorerProg» (Short «App_1»)))
                   [Con (SOME (Long «explorerProg» (Short «None_1»))) []; Con (SOME (Short «None»)) [];
                    Con (SOME (Long «explorerProg» (Short «Op_2»)))
                      [Con (SOME (Long «explorerProg» (Short «None_1»))) [];
                       Con (SOME (Long «explorerProg» (Short «Globop»)))
                         [Con (SOME (Long «explorerProg» (Short «Global»))) [Lit (IntLit 0)]];
                       Con (SOME (Short «[]»)) []];
                    Con (SOME (Short «::»))
                      [Con (SOME (Long «explorerProg» (Short «Op_2»)))
                         [Con (SOME (Long «explorerProg» (Short «None_1»))) [];
                          Con (SOME (Long «explorerProg» (Short «Blockop»)))
                            [Con (SOME (Long «explorerProg» (Short «Cons_1»))) [Lit (IntLit 0)]];
                          Con (SOME (Short «[]»)) []]; Con (SOME (Short «[]»)) []]];
                 Con (SOME (Short «::»))
                   [Con (SOME (Long «explorerProg» (Short «Op_2»)))
                      [Con (SOME (Long «explorerProg» (Short «None_1»))) [];
                       Con (SOME (Long «explorerProg» (Short «Blockop»)))
                         [Con (SOME (Long «explorerProg» (Short «Cons_1»))) [Lit (IntLit 0)]];
                       Con (SOME (Short «[]»)) []]; Con (SOME (Short «[]»)) []]];
              Con (SOME (Short «::»))
                [Con (SOME (Long «explorerProg» (Short «Op_2»)))
                   [Con (SOME (Long «explorerProg» (Short «None_1»))) [];
                    Con (SOME (Long «explorerProg» (Short «Blockop»)))
                      [Con (SOME (Long «explorerProg» (Short «Constant»)))
                         [App Opapp [Var (Short «clos_interp_to_constant»); Var (Short «v1»)]]];
                    Con (SOME (Short «[]»)) []]; Con (SOME (Short «[]»)) []]]]) (Con (SOME (Short «None»)) [])) -/
def clos_interp_opt_interp_v : v :=
  Closure (merge_env from_flatProg_env_39 (merge_env from_closProg_env_147 init_env)) (implode (lit "v1"))
    (If
      (Log Andalso
        (App Opapp
          [Ident («namespace».Short (implode (lit "clos_interp_can_interpret"))),
            Ident («namespace».Short (implode (lit "v1")))])
        (App Opapp
          [Ident («namespace».Short (implode (lit "clos_interp_nontrivial_size"))),
            Ident («namespace».Short (implode (lit "v1")))]))
      (Con (some («namespace».Short (implode (lit "Some"))))
        [Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "App_1")))))
            [Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "None_1")))))
                [],
              Con (some («namespace».Short (implode (lit "None")))) [],
              Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "App_1")))))
                [Con
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "None_1")))))
                    [],
                  Con (some («namespace».Short (implode (lit "None")))) [],
                  Con
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "App_1")))))
                    [Con
                        (some
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "None_1")))))
                        [],
                      Con (some («namespace».Short (implode (lit "None")))) [],
                      Con
                        (some
                          («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "None_1")))))
                            [],
                          Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Globop")))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Global")))))
                                [Lit (IntLit (int_of_num 0))]],
                          Con (some («namespace».Short (implode (lit "[]")))) []],
                      Con (some («namespace».Short (implode (lit "::"))))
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
                                    («namespace».Short (implode (lit "Blockop")))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "Cons_1")))))
                                    [Lit (IntLit (int_of_num 0))]],
                              Con (some («namespace».Short (implode (lit "[]")))) []],
                          Con (some («namespace».Short (implode (lit "[]")))) []]],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Con
                        (some
                          («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "None_1")))))
                            [],
                          Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Blockop")))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Cons_1")))))
                                [Lit (IntLit (int_of_num 0))]],
                          Con (some («namespace».Short (implode (lit "[]")))) []],
                      Con (some («namespace».Short (implode (lit "[]")))) []]],
              Con (some («namespace».Short (implode (lit "::"))))
                [Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
                    [Con
                        (some
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "None_1")))))
                        [],
                      Con
                        (some
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "Blockop")))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Constant")))))
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "clos_interp_to_constant"))),
                                  Ident («namespace».Short (implode (lit "v1")))]]],
                      Con (some («namespace».Short (implode (lit "[]")))) []],
                  Con (some («namespace».Short (implode (lit "[]")))) []]]])
      (Con (some («namespace».Short (implode (lit "None")))) []))

/- HOL4: from_flatProg_env_40 = write «clos_interp_opt_interp» clos_interp_opt_interp_v from_flatProg_env_39 -/
def from_flatProg_env_40 : sem_env v :=
  write (implode (lit "clos_interp_opt_interp")) clos_interp_opt_interp_v from_flatProg_env_39

/- HOL4: clos_interp_opt_interp1_v =
  Closure (merge_env from_flatProg_env_40 (merge_env from_closProg_env_147 init_env)) «v2»
    (Mat (App Opapp [Var (Short «clos_interp_opt_interp»); Var (Short «v2»)])
       [(Pcon (SOME (Short «None»)) [],Var (Short «v2»)); (Pcon (SOME (Short «Some»)) [Pvar «v1»],Var (Short «v1»))]) -/
def clos_interp_opt_interp1_v : v :=
  Closure (merge_env from_flatProg_env_40 (merge_env from_closProg_env_147 init_env)) (implode (lit "v2"))
    (Mat
      (App Opapp
        [Ident («namespace».Short (implode (lit "clos_interp_opt_interp"))),
          Ident («namespace».Short (implode (lit "v2")))])
      [(Pcon (some («namespace».Short (implode (lit "None")))) [], Ident («namespace».Short (implode (lit "v2")))),
        (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v1"))))])

/- HOL4: from_flatProg_env_41 = write «clos_interp_opt_interp1» clos_interp_opt_interp1_v from_flatProg_env_40 -/
def from_flatProg_env_41 : sem_env v :=
  write (implode (lit "clos_interp_opt_interp1")) clos_interp_opt_interp1_v from_flatProg_env_40

/- HOL4: clos_interp_insert_interp1_v =
  Closure (merge_env from_flatProg_env_41 (merge_env from_closProg_env_147 init_env)) «v39»
    (Mat (App Opapp [Var (Short «clos_interp_opt_interp»); Var (Short «v39»)])
       [(Pcon (SOME (Short «None»)) [],
         Mat (Var (Short «v39»))
           [(Pcon (SOME (Long «explorerProg» (Short «Var_3»))) [Pvar «v2»; Pvar «v1»],Var (Short «v39»));
            (Pcon (SOME (Long «explorerProg» (Short «If_4»))) [Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»],
             Var (Short «v39»));
            (Pcon (SOME (Long «explorerProg» (Short «Let_3»))) [Pvar «v9»; Pvar «v8»; Pvar «v7»],
             Con (SOME (Long «explorerProg» (Short «Let_3»)))
               [Con (SOME (Long «explorerProg» (Short «None_1»))) [];
                App Opapp
                  [App Opapp [Var (Long «List» (Short «map»)); Var (Short «clos_interp_opt_interp1»)]; Var (Short «v8»)];
                Var (Short «v7»)]);
            (Pcon (SOME (Long «explorerProg» (Short «Raise_4»))) [Pvar «v11»; Pvar «v10»],Var (Short «v39»));
            (Pcon (SOME (Long «explorerProg» (Short «Handle_2»))) [Pvar «v14»; Pvar «v13»; Pvar «v12»],Var (Short «v39»));
            (Pcon (SOME (Long «explorerProg» (Short «Tick_4»))) [Pvar «v16»; Pvar «v15»],Var (Short «v39»));
            (Pcon (SOME (Long «explorerProg» (Short «Call_4»))) [Pvar «v20»; Pvar «v19»; Pvar «v18»; Pvar «v17»],
             Var (Short «v39»));
            (Pcon (SOME (Long «explorerProg» (Short «App_1»))) [Pvar «v24»; Pvar «v23»; Pvar «v22»; Pvar «v21»],
             Var (Short «v39»));
            (Pcon (SOME (Long «explorerProg» (Short «Fn»))) [Pvar «v29»; Pvar «v28»; Pvar «v27»; Pvar «v26»; Pvar «v25»],
             Var (Short «v39»));
            (Pcon (SOME (Long «explorerProg» (Short «Letrec_1»)))
               [Pvar «v34»; Pvar «v33»; Pvar «v32»; Pvar «v31»; Pvar «v30»],Var (Short «v39»));
            (Pcon (SOME (Long «explorerProg» (Short «Op_2»))) [Pvar «v37»; Pvar «v36»; Pvar «v35»],Var (Short «v39»))]);
        (Pcon (SOME (Short «Some»)) [Pvar «v38»],Var (Short «v38»))]) -/
def clos_interp_insert_interp1_v : v :=
  Closure (merge_env from_flatProg_env_41 (merge_env from_closProg_env_147 init_env)) (implode (lit "v39"))
    (Mat
      (App Opapp
        [Ident («namespace».Short (implode (lit "clos_interp_opt_interp"))),
          Ident («namespace».Short (implode (lit "v39")))])
      [(Pcon (some («namespace».Short (implode (lit "None")))) [],
          Mat (Ident («namespace».Short (implode (lit "v39"))))
            [(Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Var_3")))))
                  [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                Ident («namespace».Short (implode (lit "v39")))),
              (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "If_4")))))
                  [Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4")),
                    Pvar (implode (lit "v3"))],
                Ident («namespace».Short (implode (lit "v39")))),
              (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_3")))))
                  [Pvar (implode (lit "v9")), Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
                Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_3")))))
                  [Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "None_1")))))
                      [],
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                            Ident («namespace».Short (implode (lit "clos_interp_opt_interp1")))],
                        Ident («namespace».Short (implode (lit "v8")))],
                    Ident («namespace».Short (implode (lit "v7")))]),
              (Pcon
                  (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Raise_4")))))
                  [Pvar (implode (lit "v11")), Pvar (implode (lit "v10"))],
                Ident («namespace».Short (implode (lit "v39")))),
              (Pcon
                  (some
                    («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Handle_2")))))
                  [Pvar (implode (lit "v14")), Pvar (implode (lit "v13")), Pvar (implode (lit "v12"))],
                Ident («namespace».Short (implode (lit "v39")))),
              (Pcon
                  (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Tick_4")))))
                  [Pvar (implode (lit "v16")), Pvar (implode (lit "v15"))],
                Ident («namespace».Short (implode (lit "v39")))),
              (Pcon
                  (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Call_4")))))
                  [Pvar (implode (lit "v20")), Pvar (implode (lit "v19")), Pvar (implode (lit "v18")),
                    Pvar (implode (lit "v17"))],
                Ident («namespace».Short (implode (lit "v39")))),
              (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "App_1")))))
                  [Pvar (implode (lit "v24")), Pvar (implode (lit "v23")), Pvar (implode (lit "v22")),
                    Pvar (implode (lit "v21"))],
                Ident («namespace».Short (implode (lit "v39")))),
              (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Fn")))))
                  [Pvar (implode (lit "v29")), Pvar (implode (lit "v28")), Pvar (implode (lit "v27")),
                    Pvar (implode (lit "v26")), Pvar (implode (lit "v25"))],
                Ident («namespace».Short (implode (lit "v39")))),
              (Pcon
                  (some
                    («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Letrec_1")))))
                  [Pvar (implode (lit "v34")), Pvar (implode (lit "v33")), Pvar (implode (lit "v32")),
                    Pvar (implode (lit "v31")), Pvar (implode (lit "v30"))],
                Ident («namespace».Short (implode (lit "v39")))),
              (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
                  [Pvar (implode (lit "v37")), Pvar (implode (lit "v36")), Pvar (implode (lit "v35"))],
                Ident («namespace».Short (implode (lit "v39"))))]),
        (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v38"))],
          Ident («namespace».Short (implode (lit "v38"))))])

/- HOL4: from_flatProg_env_42 = write «clos_interp_insert_interp1» clos_interp_insert_interp1_v from_flatProg_env_41 -/
def from_flatProg_env_42 : sem_env v :=
  write (implode (lit "clos_interp_insert_interp1")) clos_interp_insert_interp1_v from_flatProg_env_41

/- HOL4: clos_interp_insert_interp_v =
  Closure (merge_env from_flatProg_env_42 (merge_env from_closProg_env_147 init_env)) «v1»
    (App Opapp [App Opapp [Var (Long «List» (Short «map»)); Var (Short «clos_interp_insert_interp1»)]; Var (Short «v1»)]) -/
def clos_interp_insert_interp_v : v :=
  Closure (merge_env from_flatProg_env_42 (merge_env from_closProg_env_147 init_env)) (implode (lit "v1"))
    (App Opapp
      [App Opapp
          [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
            Ident («namespace».Short (implode (lit "clos_interp_insert_interp1")))],
        Ident («namespace».Short (implode (lit "v1")))])

/- HOL4: from_flatProg_env_43 = write «clos_interp_insert_interp» clos_interp_insert_interp_v from_flatProg_env_42 -/
def from_flatProg_env_43 : sem_env v :=
  write (implode (lit "clos_interp_insert_interp")) clos_interp_insert_interp_v from_flatProg_env_42

/- HOL4: flat_to_clos_inc_compile_decs_v =
  Closure (merge_env from_flatProg_env_43 (merge_env from_closProg_env_147 init_env)) «v2»
    (Let (SOME «v1»)
       (App ListAppend
          [App Opapp [Var (Short «flat_to_clos_compile_decs»); Var (Short «v2»)];
           App Opapp
             [Var (Short «flat_to_clos_compile_decs»);
              Con (SOME (Short «::»))
                [Con (SOME (Long «explorerProg» (Short «Con»)))
                   [Con (SOME (Long «explorerProg» (Short «None_1»))) []; Con (SOME (Short «None»)) [];
                    Con (SOME (Short «[]»)) []]; Con (SOME (Short «[]»)) []]]])
       (Con NONE [App Opapp [Var (Short «clos_interp_insert_interp»); Var (Short «v1»)]; Con (SOME (Short «[]»)) []])) -/
def flat_to_clos_inc_compile_decs_v : v :=
  Closure (merge_env from_flatProg_env_43 (merge_env from_closProg_env_147 init_env)) (implode (lit "v2"))
    (Let (some (implode (lit "v1")))
      (App ListAppend
        [App Opapp
            [Ident («namespace».Short (implode (lit "flat_to_clos_compile_decs"))),
              Ident («namespace».Short (implode (lit "v2")))],
          App Opapp
            [Ident («namespace».Short (implode (lit "flat_to_clos_compile_decs"))),
              Con (some («namespace».Short (implode (lit "::"))))
                [Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Con")))))
                    [Con
                        (some
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "None_1")))))
                        [],
                      Con (some («namespace».Short (implode (lit "None")))) [],
                      Con (some («namespace».Short (implode (lit "[]")))) []],
                  Con (some («namespace».Short (implode (lit "[]")))) []]]])
      (Con none
        [App Opapp
            [Ident («namespace».Short (implode (lit "clos_interp_insert_interp"))),
              Ident («namespace».Short (implode (lit "v1")))],
          Con (some («namespace».Short (implode (lit "[]")))) []]))

/- HOL4: from_flatProg_env_44 =
  write «flat_to_clos_inc_compile_decs» flat_to_clos_inc_compile_decs_v from_flatProg_env_43 -/
def from_flatProg_env_44 : sem_env v :=
  write (implode (lit "flat_to_clos_inc_compile_decs")) flat_to_clos_inc_compile_decs_v from_flatProg_env_43

/- HOL4: CLOSLANG_EXP_TYPE clos_interp_el clos_interp_clos_interp_el_v ∧
  ∀refs po. ∃refs' po'.
    eval_rel (build_state refs po) (merge_env from_flatProg_env_44 (merge_env from_closProg_env_147 init_env))
      (Con (SOME (Long «explorerProg» (Short «If_4»)))
         [Con (SOME (Long «explorerProg» (Short «None_1»))) [];
          Con (SOME (Long «explorerProg» (Short «Op_2»)))
            [Con (SOME (Long «explorerProg» (Short «None_1»))) [];
             Con (SOME (Long «explorerProg» (Short «Blockop»)))
               [Con (SOME (Long «explorerProg» (Short «Equalconst»)))
                  [Con (SOME (Long «explorerProg» (Short «Int_1»))) [Lit (IntLit 0)]]];
             Con (SOME (Short «::»))
               [Con (SOME (Long «explorerProg» (Short «Var_3»)))
                  [Con (SOME (Long «explorerProg» (Short «None_1»))) []; Lit (IntLit 1)]; Con (SOME (Short «[]»)) []]];
          Con (SOME (Long «explorerProg» (Short «Op_2»)))
            [Con (SOME (Long «explorerProg» (Short «None_1»))) [];
             Con (SOME (Long «explorerProg» (Short «Blockop»)))
               [Con (SOME (Long «explorerProg» (Short «Elemat»))) [Lit (IntLit 0)]];
             Con (SOME (Short «::»))
               [Con (SOME (Long «explorerProg» (Short «Var_3»)))
                  [Con (SOME (Long «explorerProg» (Short «None_1»))) []; Lit (IntLit 0)]; Con (SOME (Short «[]»)) []]];
          Con (SOME (Long «explorerProg» (Short «App_1»)))
            [Con (SOME (Long «explorerProg» (Short «None_1»))) []; Con (SOME (Short «None»)) [];
             Con (SOME (Long «explorerProg» (Short «App_1»)))
               [Con (SOME (Long «explorerProg» (Short «None_1»))) []; Con (SOME (Short «None»)) [];
                Con (SOME (Long «explorerProg» (Short «Var_3»)))
                  [Con (SOME (Long «explorerProg» (Short «None_1»))) []; Lit (IntLit 2)];
                Con (SOME (Short «::»))
                  [Con (SOME (Long «explorerProg» (Short «Op_2»)))
                     [Con (SOME (Long «explorerProg» (Short «None_1»))) [];
                      Con (SOME (Long «explorerProg» (Short «Intop»)))
                        [Con (SOME (Long «explorerProg» (Short «Sub_2»))) []];
                      Con (SOME (Short «::»))
                        [Con (SOME (Long «explorerProg» (Short «Op_2»)))
                           [Con (SOME (Long «explorerProg» (Short «None_1»))) [];
                            Con (SOME (Long «explorerProg» (Short «Intop»)))
                              [Con (SOME (Long «explorerProg» (Short «Const_2»))) [Lit (IntLit 1)]];
                            Con (SOME (Short «[]»)) []];
                         Con (SOME (Short «::»))
                           [Con (SOME (Long «explorerProg» (Short «Var_3»)))
                              [Con (SOME (Long «explorerProg» (Short «None_1»))) []; Lit (IntLit 1)];
                            Con (SOME (Short «[]»)) []]]]; Con (SOME (Short «[]»)) []]];
             Con (SOME (Short «::»))
               [Con (SOME (Long «explorerProg» (Short «Op_2»)))
                  [Con (SOME (Long «explorerProg» (Short «None_1»))) [];
                   Con (SOME (Long «explorerProg» (Short «Blockop»)))
                     [Con (SOME (Long «explorerProg» (Short «Elemat»))) [Lit (IntLit 1)]];
                   Con (SOME (Short «::»))
                     [Con (SOME (Long «explorerProg» (Short «Var_3»)))
                        [Con (SOME (Long «explorerProg» (Short «None_1»))) []; Lit (IntLit 0)];
                      Con (SOME (Short «[]»)) []]]; Con (SOME (Short «[]»)) []]]]) (build_state (refs ++ refs') po')
      clos_interp_clos_interp_el_v ∧
    (no_change_refs
       (Con (SOME (Long «explorerProg» (Short «If_4»)))
          [Con (SOME (Long «explorerProg» (Short «None_1»))) [];
           Con (SOME (Long «explorerProg» (Short «Op_2»)))
             [Con (SOME (Long «explorerProg» (Short «None_1»))) [];
              Con (SOME (Long «explorerProg» (Short «Blockop»)))
                [Con (SOME (Long «explorerProg» (Short «Equalconst»)))
                   [Con (SOME (Long «explorerProg» (Short «Int_1»))) [Lit (IntLit 0)]]];
              Con (SOME (Short «::»))
                [Con (SOME (Long «explorerProg» (Short «Var_3»)))
                   [Con (SOME (Long «explorerProg» (Short «None_1»))) []; Lit (IntLit 1)]; Con (SOME (Short «[]»)) []]];
           Con (SOME (Long «explorerProg» (Short «Op_2»)))
             [Con (SOME (Long «explorerProg» (Short «None_1»))) [];
              Con (SOME (Long «explorerProg» (Short «Blockop»)))
                [Con (SOME (Long «explorerProg» (Short «Elemat»))) [Lit (IntLit 0)]];
              Con (SOME (Short «::»))
                [Con (SOME (Long «explorerProg» (Short «Var_3»)))
                   [Con (SOME (Long «explorerProg» (Short «None_1»))) []; Lit (IntLit 0)]; Con (SOME (Short «[]»)) []]];
           Con (SOME (Long «explorerProg» (Short «App_1»)))
             [Con (SOME (Long «explorerProg» (Short «None_1»))) []; Con (SOME (Short «None»)) [];
              Con (SOME (Long «explorerProg» (Short «App_1»)))
                [Con (SOME (Long «explorerProg» (Short «None_1»))) []; Con (SOME (Short «None»)) [];
                 Con (SOME (Long «explorerProg» (Short «Var_3»)))
                   [Con (SOME (Long «explorerProg» (Short «None_1»))) []; Lit (IntLit 2)];
                 Con (SOME (Short «::»))
                   [Con (SOME (Long «explorerProg» (Short «Op_2»)))
                      [Con (SOME (Long «explorerProg» (Short «None_1»))) [];
                       Con (SOME (Long «explorerProg» (Short «Intop»)))
                         [Con (SOME (Long «explorerProg» (Short «Sub_2»))) []];
                       Con (SOME (Short «::»))
                         [Con (SOME (Long «explorerProg» (Short «Op_2»)))
                            [Con (SOME (Long «explorerProg» (Short «None_1»))) [];
                             Con (SOME (Long «explorerProg» (Short «Intop»)))
                               [Con (SOME (Long «explorerProg» (Short «Const_2»))) [Lit (IntLit 1)]];
                             Con (SOME (Short «[]»)) []];
                          Con (SOME (Short «::»))
                            [Con (SOME (Long «explorerProg» (Short «Var_3»)))
                               [Con (SOME (Long «explorerProg» (Short «None_1»))) []; Lit (IntLit 1)];
                             Con (SOME (Short «[]»)) []]]]; Con (SOME (Short «[]»)) []]];
              Con (SOME (Short «::»))
                [Con (SOME (Long «explorerProg» (Short «Op_2»)))
                   [Con (SOME (Long «explorerProg» (Short «None_1»))) [];
                    Con (SOME (Long «explorerProg» (Short «Blockop»)))
                      [Con (SOME (Long «explorerProg» (Short «Elemat»))) [Lit (IntLit 1)]];
                    Con (SOME (Short «::»))
                      [Con (SOME (Long «explorerProg» (Short «Var_3»)))
                         [Con (SOME (Long «explorerProg» (Short «None_1»))) []; Lit (IntLit 0)];
                       Con (SOME (Short «[]»)) []]]; Con (SOME (Short «[]»)) []]]]) ⇒
     refs' = []) -/
/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
def clos_interp_clos_interp_el_v : v := (HOL.Aux.specPick fun x => CLOSLANG_EXP_TYPE clos_interp_el x ∧
  ∀ (refs : List (store_v v)) (po : Nat → Nat → Prop),
    ∃ refs' po',
      eval_rel (build_state refs po) (merge_env from_flatProg_env_44 (merge_env from_closProg_env_147 init_env))
          (Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "If_4")))))
            [Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "None_1")))))
                [],
              Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
                [Con
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "None_1")))))
                    [],
                  Con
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
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "Var_3")))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "None_1")))))
                            [],
                          Lit (IntLit (int_of_num 1))],
                      Con (some («namespace».Short (implode (lit "[]")))) []]],
              Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
                [Con
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "None_1")))))
                    [],
                  Con
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Blockop")))))
                    [Con
                        (some
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "Elemat")))))
                        [Lit (IntLit (int_of_num 0))]],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Con
                        (some
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "Var_3")))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "None_1")))))
                            [],
                          Lit (IntLit (int_of_num 0))],
                      Con (some («namespace».Short (implode (lit "[]")))) []]],
              Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "App_1")))))
                [Con
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "None_1")))))
                    [],
                  Con (some («namespace».Short (implode (lit "None")))) [],
                  Con
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "App_1")))))
                    [Con
                        (some
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "None_1")))))
                        [],
                      Con (some («namespace».Short (implode (lit "None")))) [],
                      Con
                        (some
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "Var_3")))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "None_1")))))
                            [],
                          Lit (IntLit (int_of_num 2))],
                      Con (some («namespace».Short (implode (lit "::"))))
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
                                        («namespace».Short (implode (lit "Sub_2")))))
                                    []],
                              Con (some («namespace».Short (implode (lit "::"))))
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
                                            [Lit (IntLit (int_of_num 1))]],
                                      Con (some («namespace».Short (implode (lit "[]")))) []],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "Var_3")))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "None_1")))))
                                            [],
                                          Lit (IntLit (int_of_num 1))],
                                      Con (some («namespace».Short (implode (lit "[]")))) []]]],
                          Con (some («namespace».Short (implode (lit "[]")))) []]],
                  Con (some («namespace».Short (implode (lit "::"))))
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
                                    («namespace».Short (implode (lit "Var_3")))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "None_1")))))
                                    [],
                                  Lit (IntLit (int_of_num 0))],
                              Con (some («namespace».Short (implode (lit "[]")))) []]],
                      Con (some («namespace».Short (implode (lit "[]")))) []]]])
          (build_state (APPEND refs refs') po') x ∧
        (no_change_refs
            (Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "If_4")))))
              [Con
                  (some
                    («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "None_1")))))
                  [],
                Con
                  (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
                  [Con
                      (some
                        («namespace».Long (implode (lit "explorerProg"))
                          («namespace».Short (implode (lit "None_1")))))
                      [],
                    Con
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
                              («namespace».Short (implode (lit "Var_3")))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "None_1")))))
                              [],
                            Lit (IntLit (int_of_num 1))],
                        Con (some («namespace».Short (implode (lit "[]")))) []]],
                Con
                  (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
                  [Con
                      (some
                        («namespace».Long (implode (lit "explorerProg"))
                          («namespace».Short (implode (lit "None_1")))))
                      [],
                    Con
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
                              («namespace».Short (implode (lit "Var_3")))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "None_1")))))
                              [],
                            Lit (IntLit (int_of_num 0))],
                        Con (some («namespace».Short (implode (lit "[]")))) []]],
                Con
                  (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "App_1")))))
                  [Con
                      (some
                        («namespace».Long (implode (lit "explorerProg"))
                          («namespace».Short (implode (lit "None_1")))))
                      [],
                    Con (some («namespace».Short (implode (lit "None")))) [],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "App_1")))))
                      [Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "None_1")))))
                          [],
                        Con (some («namespace».Short (implode (lit "None")))) [],
                        Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Var_3")))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "None_1")))))
                              [],
                            Lit (IntLit (int_of_num 2))],
                        Con (some («namespace».Short (implode (lit "::"))))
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
                                          («namespace».Short (implode (lit "Sub_2")))))
                                      []],
                                Con (some («namespace».Short (implode (lit "::"))))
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
                                              [Lit (IntLit (int_of_num 1))]],
                                        Con (some («namespace».Short (implode (lit "[]")))) []],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Var_3")))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "None_1")))))
                                              [],
                                            Lit (IntLit (int_of_num 1))],
                                        Con (some («namespace».Short (implode (lit "[]")))) []]]],
                            Con (some («namespace».Short (implode (lit "[]")))) []]],
                    Con (some («namespace».Short (implode (lit "::"))))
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
                                      («namespace».Short (implode (lit "Var_3")))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "None_1")))))
                                      [],
                                    Lit (IntLit (int_of_num 0))],
                                Con (some («namespace».Short (implode (lit "[]")))) []]],
                        Con (some («namespace».Short (implode (lit "[]")))) []]]]) →
          refs' = [])).val

/- HOL4: from_flatProg_env_45 = write «clos_interp_clos_interp_el» clos_interp_clos_interp_el_v from_flatProg_env_44 -/
def from_flatProg_env_45 : sem_env v :=
  write (implode (lit "clos_interp_clos_interp_el")) clos_interp_clos_interp_el_v from_flatProg_env_44

/- HOL4: CLOSLANG_EXP_TYPE clos_interp_rev clos_interp_clos_interp_rev_v ∧
  ∀refs po. ∃refs' po'.
    eval_rel (build_state refs po) (merge_env from_flatProg_env_45 (merge_env from_closProg_env_147 init_env))
      (Con (SOME (Long «explorerProg» (Short «If_4»)))
         [Con (SOME (Long «explorerProg» (Short «None_1»))) [];
          Con (SOME (Long «explorerProg» (Short «Op_2»)))
            [Con (SOME (Long «explorerProg» (Short «None_1»))) [];
             Con (SOME (Long «explorerProg» (Short «Blockop»)))
               [Con (SOME (Long «explorerProg» (Short «Leneq_1»))) [Lit (IntLit 0)]];
             Con (SOME (Short «::»))
               [Con (SOME (Long «explorerProg» (Short «Var_3»)))
                  [Con (SOME (Long «explorerProg» (Short «None_1»))) []; Lit (IntLit 1)]; Con (SOME (Short «[]»)) []]];
          Con (SOME (Long «explorerProg» (Short «Var_3»)))
            [Con (SOME (Long «explorerProg» (Short «None_1»))) []; Lit (IntLit 0)];
          Con (SOME (Long «explorerProg» (Short «App_1»)))
            [Con (SOME (Long «explorerProg» (Short «None_1»))) []; Con (SOME (Short «None»)) [];
             Con (SOME (Long «explorerProg» (Short «App_1»)))
               [Con (SOME (Long «explorerProg» (Short «None_1»))) []; Con (SOME (Short «None»)) [];
                Con (SOME (Long «explorerProg» (Short «Var_3»)))
                  [Con (SOME (Long «explorerProg» (Short «None_1»))) []; Lit (IntLit 2)];
                Con (SOME (Short «::»))
                  [Con (SOME (Long «explorerProg» (Short «Op_2»)))
                     [Con (SOME (Long «explorerProg» (Short «None_1»))) [];
                      Con (SOME (Long «explorerProg» (Short «Blockop»)))
                        [Con (SOME (Long «explorerProg» (Short «Elemat»))) [Lit (IntLit 1)]];
                      Con (SOME (Short «::»))
                        [Con (SOME (Long «explorerProg» (Short «Var_3»)))
                           [Con (SOME (Long «explorerProg» (Short «None_1»))) []; Lit (IntLit 1)];
                         Con (SOME (Short «[]»)) []]]; Con (SOME (Short «[]»)) []]];
             Con (SOME (Short «::»))
               [Con (SOME (Long «explorerProg» (Short «Op_2»)))
                  [Con (SOME (Long «explorerProg» (Short «None_1»))) [];
                   Con (SOME (Long «explorerProg» (Short «Blockop»)))
                     [Con (SOME (Long «explorerProg» (Short «Cons_1»))) [Lit (IntLit 0)]];
                   Con (SOME (Short «::»))
                     [Con (SOME (Long «explorerProg» (Short «Var_3»)))
                        [Con (SOME (Long «explorerProg» (Short «None_1»))) []; Lit (IntLit 0)];
                      Con (SOME (Short «::»))
                        [Con (SOME (Long «explorerProg» (Short «Op_2»)))
                           [Con (SOME (Long «explorerProg» (Short «None_1»))) [];
                            Con (SOME (Long «explorerProg» (Short «Blockop»)))
                              [Con (SOME (Long «explorerProg» (Short «Elemat»))) [Lit (IntLit 0)]];
                            Con (SOME (Short «::»))
                              [Con (SOME (Long «explorerProg» (Short «Var_3»)))
                                 [Con (SOME (Long «explorerProg» (Short «None_1»))) []; Lit (IntLit 1)];
                               Con (SOME (Short «[]»)) []]]; Con (SOME (Short «[]»)) []]]]; Con (SOME (Short «[]»)) []]]])
      (build_state (refs ++ refs') po') clos_interp_clos_interp_rev_v ∧
    (no_change_refs
       (Con (SOME (Long «explorerProg» (Short «If_4»)))
          [Con (SOME (Long «explorerProg» (Short «None_1»))) [];
           Con (SOME (Long «explorerProg» (Short «Op_2»)))
             [Con (SOME (Long «explorerProg» (Short «None_1»))) [];
              Con (SOME (Long «explorerProg» (Short «Blockop»)))
                [Con (SOME (Long «explorerProg» (Short «Leneq_1»))) [Lit (IntLit 0)]];
              Con (SOME (Short «::»))
                [Con (SOME (Long «explorerProg» (Short «Var_3»)))
                   [Con (SOME (Long «explorerProg» (Short «None_1»))) []; Lit (IntLit 1)]; Con (SOME (Short «[]»)) []]];
           Con (SOME (Long «explorerProg» (Short «Var_3»)))
             [Con (SOME (Long «explorerProg» (Short «None_1»))) []; Lit (IntLit 0)];
           Con (SOME (Long «explorerProg» (Short «App_1»)))
             [Con (SOME (Long «explorerProg» (Short «None_1»))) []; Con (SOME (Short «None»)) [];
              Con (SOME (Long «explorerProg» (Short «App_1»)))
                [Con (SOME (Long «explorerProg» (Short «None_1»))) []; Con (SOME (Short «None»)) [];
                 Con (SOME (Long «explorerProg» (Short «Var_3»)))
                   [Con (SOME (Long «explorerProg» (Short «None_1»))) []; Lit (IntLit 2)];
                 Con (SOME (Short «::»))
                   [Con (SOME (Long «explorerProg» (Short «Op_2»)))
                      [Con (SOME (Long «explorerProg» (Short «None_1»))) [];
                       Con (SOME (Long «explorerProg» (Short «Blockop»)))
                         [Con (SOME (Long «explorerProg» (Short «Elemat»))) [Lit (IntLit 1)]];
                       Con (SOME (Short «::»))
                         [Con (SOME (Long «explorerProg» (Short «Var_3»)))
                            [Con (SOME (Long «explorerProg» (Short «None_1»))) []; Lit (IntLit 1)];
                          Con (SOME (Short «[]»)) []]]; Con (SOME (Short «[]»)) []]];
              Con (SOME (Short «::»))
                [Con (SOME (Long «explorerProg» (Short «Op_2»)))
                   [Con (SOME (Long «explorerProg» (Short «None_1»))) [];
                    Con (SOME (Long «explorerProg» (Short «Blockop»)))
                      [Con (SOME (Long «explorerProg» (Short «Cons_1»))) [Lit (IntLit 0)]];
                    Con (SOME (Short «::»))
                      [Con (SOME (Long «explorerProg» (Short «Var_3»)))
                         [Con (SOME (Long «explorerProg» (Short «None_1»))) []; Lit (IntLit 0)];
                       Con (SOME (Short «::»))
                         [Con (SOME (Long «explorerProg» (Short «Op_2»)))
                            [Con (SOME (Long «explorerProg» (Short «None_1»))) [];
                             Con (SOME (Long «explorerProg» (Short «Blockop»)))
                               [Con (SOME (Long «explorerProg» (Short «Elemat»))) [Lit (IntLit 0)]];
                             Con (SOME (Short «::»))
                               [Con (SOME (Long «explorerProg» (Short «Var_3»)))
                                  [Con (SOME (Long «explorerProg» (Short «None_1»))) []; Lit (IntLit 1)];
                                Con (SOME (Short «[]»)) []]]; Con (SOME (Short «[]»)) []]]]; Con (SOME (Short «[]»)) []]]]) ⇒
     refs' = []) -/
/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
def clos_interp_clos_interp_rev_v : v := (HOL.Aux.specPick fun x => CLOSLANG_EXP_TYPE clos_interp_rev x ∧
  ∀ (refs : List (store_v v)) (po : Nat → Nat → Prop),
    ∃ refs' po',
      eval_rel (build_state refs po) (merge_env from_flatProg_env_45 (merge_env from_closProg_env_147 init_env))
          (Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "If_4")))))
            [Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "None_1")))))
                [],
              Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
                [Con
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "None_1")))))
                    [],
                  Con
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Blockop")))))
                    [Con
                        (some
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "Leneq_1")))))
                        [Lit (IntLit (int_of_num 0))]],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Con
                        (some
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "Var_3")))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "None_1")))))
                            [],
                          Lit (IntLit (int_of_num 1))],
                      Con (some («namespace».Short (implode (lit "[]")))) []]],
              Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Var_3")))))
                [Con
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "None_1")))))
                    [],
                  Lit (IntLit (int_of_num 0))],
              Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "App_1")))))
                [Con
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "None_1")))))
                    [],
                  Con (some («namespace».Short (implode (lit "None")))) [],
                  Con
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "App_1")))))
                    [Con
                        (some
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "None_1")))))
                        [],
                      Con (some («namespace».Short (implode (lit "None")))) [],
                      Con
                        (some
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "Var_3")))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "None_1")))))
                            [],
                          Lit (IntLit (int_of_num 2))],
                      Con (some («namespace».Short (implode (lit "::"))))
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
                                        («namespace».Short (implode (lit "Var_3")))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "None_1")))))
                                        [],
                                      Lit (IntLit (int_of_num 1))],
                                  Con (some («namespace».Short (implode (lit "[]")))) []]],
                          Con (some («namespace».Short (implode (lit "[]")))) []]],
                  Con (some («namespace».Short (implode (lit "::"))))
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
                                («namespace».Short (implode (lit "Blockop")))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Cons_1")))))
                                [Lit (IntLit (int_of_num 0))]],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Var_3")))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "None_1")))))
                                    [],
                                  Lit (IntLit (int_of_num 0))],
                              Con (some («namespace».Short (implode (lit "::"))))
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
                                                («namespace».Short (implode (lit "Var_3")))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "None_1")))))
                                                [],
                                              Lit (IntLit (int_of_num 1))],
                                          Con (some («namespace».Short (implode (lit "[]")))) []]],
                                  Con (some («namespace».Short (implode (lit "[]")))) []]]],
                      Con (some («namespace».Short (implode (lit "[]")))) []]]])
          (build_state (APPEND refs refs') po') x ∧
        (no_change_refs
            (Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "If_4")))))
              [Con
                  (some
                    («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "None_1")))))
                  [],
                Con
                  (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
                  [Con
                      (some
                        («namespace».Long (implode (lit "explorerProg"))
                          («namespace».Short (implode (lit "None_1")))))
                      [],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg"))
                          («namespace».Short (implode (lit "Blockop")))))
                      [Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Leneq_1")))))
                          [Lit (IntLit (int_of_num 0))]],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Var_3")))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "None_1")))))
                              [],
                            Lit (IntLit (int_of_num 1))],
                        Con (some («namespace».Short (implode (lit "[]")))) []]],
                Con
                  (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Var_3")))))
                  [Con
                      (some
                        («namespace».Long (implode (lit "explorerProg"))
                          («namespace».Short (implode (lit "None_1")))))
                      [],
                    Lit (IntLit (int_of_num 0))],
                Con
                  (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "App_1")))))
                  [Con
                      (some
                        («namespace».Long (implode (lit "explorerProg"))
                          («namespace».Short (implode (lit "None_1")))))
                      [],
                    Con (some («namespace».Short (implode (lit "None")))) [],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "App_1")))))
                      [Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "None_1")))))
                          [],
                        Con (some («namespace».Short (implode (lit "None")))) [],
                        Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Var_3")))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "None_1")))))
                              [],
                            Lit (IntLit (int_of_num 2))],
                        Con (some («namespace».Short (implode (lit "::"))))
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
                                          («namespace».Short (implode (lit "Var_3")))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "None_1")))))
                                          [],
                                        Lit (IntLit (int_of_num 1))],
                                    Con (some («namespace».Short (implode (lit "[]")))) []]],
                            Con (some («namespace».Short (implode (lit "[]")))) []]],
                    Con (some («namespace».Short (implode (lit "::"))))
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
                                  («namespace».Short (implode (lit "Blockop")))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Cons_1")))))
                                  [Lit (IntLit (int_of_num 0))]],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Var_3")))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "None_1")))))
                                      [],
                                    Lit (IntLit (int_of_num 0))],
                                Con (some («namespace».Short (implode (lit "::"))))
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
                                                  («namespace».Short (implode (lit "Var_3")))))
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "explorerProg"))
                                                      («namespace».Short (implode (lit "None_1")))))
                                                  [],
                                                Lit (IntLit (int_of_num 1))],
                                            Con (some («namespace».Short (implode (lit "[]")))) []]],
                                    Con (some («namespace».Short (implode (lit "[]")))) []]]],
                        Con (some («namespace».Short (implode (lit "[]")))) []]]]) →
          refs' = [])).val

/- HOL4: from_flatProg_env_46 = write «clos_interp_clos_interp_rev» clos_interp_clos_interp_rev_v from_flatProg_env_45 -/
def from_flatProg_env_46 : sem_env v :=
  write (implode (lit "clos_interp_clos_interp_rev")) clos_interp_clos_interp_rev_v from_flatProg_env_45

/- HOL4: <pretty text omitted: 430261 term nodes> -/
/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
def clos_interp_clos_interpreter_body_v : v := (HOL.Aux.specPick fun x => CLOSLANG_EXP_TYPE clos_interpreter_body x ∧
  ∀ (refs : List (store_v v)) (po : Nat → Nat → Prop),
    ∃ refs' po',
      eval_rel (build_state refs po) (merge_env from_flatProg_env_46 (merge_env from_closProg_env_147 init_env))
          (Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "If_4")))))
            [Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "None_1")))))
                [],
              Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Var_3")))))
                [Con
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "None_1")))))
                    [],
                  Lit (IntLit (int_of_num 1))],
              Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "If_4")))))
                [Con
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "None_1")))))
                    [],
                  Con
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
                    [Con
                        (some
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "None_1")))))
                        [],
                      Con
                        (some
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "Blockop")))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Leneq_1")))))
                            [Lit (IntLit (int_of_num 0))]],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Var_3")))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "None_1")))))
                                [],
                              Lit (IntLit (int_of_num 0))],
                          Con (some («namespace».Short (implode (lit "[]")))) []]],
                  Con
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Var_3")))))
                    [Con
                        (some
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "None_1")))))
                        [],
                      Lit (IntLit (int_of_num 0))],
                  Con
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_3")))))
                    [Con
                        (some
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "None_1")))))
                        [],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "App_1")))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "None_1")))))
                                [],
                              Con (some («namespace».Short (implode (lit "None")))) [],
                              Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "App_1")))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "None_1")))))
                                    [],
                                  Con (some («namespace».Short (implode (lit "None")))) [],
                                  Con
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "App_1")))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "None_1")))))
                                        [],
                                      Con (some («namespace».Short (implode (lit "None")))) [],
                                      Con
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
                                                («namespace».Short (implode (lit "Globop")))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "Global")))))
                                                [Lit (IntLit (int_of_num 0))]],
                                          Con (some («namespace».Short (implode (lit "[]")))) []],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "Var_3")))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "None_1")))))
                                                [],
                                              Lit (IntLit (int_of_num 2))],
                                          Con (some («namespace».Short (implode (lit "[]")))) []]],
                                  Con (some («namespace».Short (implode (lit "::"))))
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
                                                («namespace».Short (implode (lit "Blockop")))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "Cons_1")))))
                                                [Lit (IntLit (int_of_num 0))]],
                                          Con (some («namespace».Short (implode (lit "[]")))) []],
                                      Con (some («namespace».Short (implode (lit "[]")))) []]],
                              Con (some («namespace».Short (implode (lit "::"))))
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
                                                («namespace».Short (implode (lit "Var_3")))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "None_1")))))
                                                [],
                                              Lit (IntLit (int_of_num 0))],
                                          Con (some («namespace».Short (implode (lit "[]")))) []]],
                                  Con (some («namespace».Short (implode (lit "[]")))) []]],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "App_1")))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "None_1")))))
                                    [],
                                  Con (some («namespace».Short (implode (lit "None")))) [],
                                  Con
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "App_1")))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "None_1")))))
                                        [],
                                      Con (some («namespace».Short (implode (lit "None")))) [],
                                      Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "App_1")))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "None_1")))))
                                            [],
                                          Con (some («namespace».Short (implode (lit "None")))) [],
                                          Con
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
                                                    («namespace».Short (implode (lit "Globop")))))
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "explorerProg"))
                                                        («namespace».Short (implode (lit "Global")))))
                                                    [Lit (IntLit (int_of_num 0))]],
                                              Con (some («namespace».Short (implode (lit "[]")))) []],
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "Var_3")))))
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "explorerProg"))
                                                        («namespace».Short (implode (lit "None_1")))))
                                                    [],
                                                  Lit (IntLit (int_of_num 2))],
                                              Con (some («namespace».Short (implode (lit "[]")))) []]],
                                      Con (some («namespace».Short (implode (lit "::"))))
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
                                                    («namespace».Short (implode (lit "Blockop")))))
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "explorerProg"))
                                                        («namespace».Short (implode (lit "Cons_1")))))
                                                    [Lit (IntLit (int_of_num 1))]],
                                              Con (some («namespace».Short (implode (lit "[]")))) []],
                                          Con (some («namespace».Short (implode (lit "[]")))) []]],
                                  Con (some («namespace».Short (implode (lit "::"))))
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
                                                    («namespace».Short (implode (lit "Var_3")))))
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "explorerProg"))
                                                        («namespace».Short (implode (lit "None_1")))))
                                                    [],
                                                  Lit (IntLit (int_of_num 0))],
                                              Con (some («namespace».Short (implode (lit "[]")))) []]],
                                      Con (some («namespace».Short (implode (lit "[]")))) []]],
                              Con (some («namespace».Short (implode (lit "[]")))) []]],
                      Con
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
                                («namespace».Short (implode (lit "Blockop")))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Cons_1")))))
                                [Lit (IntLit (int_of_num 0))]],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Var_3")))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "None_1")))))
                                    [],
                                  Lit (IntLit (int_of_num 1))],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "Var_3")))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "None_1")))))
                                        [],
                                      Lit (IntLit (int_of_num 0))],
                                  Con (some («namespace».Short (implode (lit "[]")))) []]]]]],
              Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "If_4")))))
                [Con
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "None_1")))))
                    [],
                  Con
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
                    [Con
                        (some
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "None_1")))))
                        [],
                      Con
                        (some
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "Blockop")))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Tagleneq_1")))))
                            [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 2))]],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Var_3")))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "None_1")))))
                                [],
                              Lit (IntLit (int_of_num 0))],
                          Con (some («namespace».Short (implode (lit "[]")))) []]],
                  Con
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "App_1")))))
                    [Con
                        (some
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "None_1")))))
                        [],
                      Con (some («namespace».Short (implode (lit "None")))) [],
                      Con
                        (some
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "App_1")))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "None_1")))))
                            [],
                          Con (some («namespace».Short (implode (lit "None")))) [],
                          Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "App_1")))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "None_1")))))
                                [],
                              Con (some («namespace».Short (implode (lit "None")))) [],
                              Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "App_1")))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "None_1")))))
                                    [],
                                  Con (some («namespace».Short (implode (lit "None")))) [],
                                  Con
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
                                            («namespace».Short (implode (lit "Globop")))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "Global")))))
                                            [Lit (IntLit (int_of_num 0))]],
                                      Con (some («namespace».Short (implode (lit "[]")))) []],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "Var_3")))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "None_1")))))
                                            [],
                                          Lit (IntLit (int_of_num 2))],
                                      Con (some («namespace».Short (implode (lit "[]")))) []]],
                              Con (some («namespace».Short (implode (lit "::"))))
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
                                            («namespace».Short (implode (lit "Blockop")))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "Cons_1")))))
                                            [Lit (IntLit (int_of_num 0))]],
                                      Con (some («namespace».Short (implode (lit "[]")))) []],
                                  Con (some («namespace».Short (implode (lit "[]")))) []]],
                          Con (some («namespace».Short (implode (lit "::"))))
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
                                            («namespace».Short (implode (lit "Var_3")))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "None_1")))))
                                            [],
                                          Lit (IntLit (int_of_num 0))],
                                      Con (some («namespace».Short (implode (lit "[]")))) []]],
                              Con (some («namespace».Short (implode (lit "[]")))) []]],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "App_1")))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "None_1")))))
                                [],
                              Con (some («namespace».Short (implode (lit "None")))) [],
                              Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "App_1")))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "None_1")))))
                                    [],
                                  Con (some («namespace».Short (implode (lit "None")))) [],
                                  Con
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "App_1")))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "None_1")))))
                                        [],
                                      Con (some («namespace».Short (implode (lit "None")))) [],
                                      Con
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
                                                («namespace».Short (implode (lit "Globop")))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "Global")))))
                                                [Lit (IntLit (int_of_num 0))]],
                                          Con (some («namespace».Short (implode (lit "[]")))) []],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "Var_3")))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "None_1")))))
                                                [],
                                              Lit (IntLit (int_of_num 2))],
                                          Con (some («namespace».Short (implode (lit "[]")))) []]],
                                  Con (some («namespace».Short (implode (lit "::"))))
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
                                                («namespace».Short (implode (lit "Blockop")))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "Cons_1")))))
                                                [Lit (IntLit (int_of_num 0))]],
                                          Con (some («namespace».Short (implode (lit "[]")))) []],
                                      Con (some («namespace».Short (implode (lit "[]")))) []]],
                              Con (some («namespace».Short (implode (lit "::"))))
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
                                                («namespace».Short (implode (lit "Var_3")))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "None_1")))))
                                                [],
                                              Lit (IntLit (int_of_num 0))],
                                          Con (some («namespace».Short (implode (lit "[]")))) []]],
                                  Con (some («namespace».Short (implode (lit "[]")))) []]],
                          Con (some («namespace».Short (implode (lit "[]")))) []]],
                  Con
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "If_4")))))
                    [Con
                        (some
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "None_1")))))
                        [],
                      Con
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
                                («namespace».Short (implode (lit "Blockop")))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Tagleneq_1")))))
                                [Lit (IntLit (int_of_num 1)), Lit (IntLit (int_of_num 1))]],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Var_3")))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "None_1")))))
                                    [],
                                  Lit (IntLit (int_of_num 0))],
                              Con (some («namespace».Short (implode (lit "[]")))) []]],
                      Con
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
                                    («namespace».Short (implode (lit "Var_3")))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "None_1")))))
                                    [],
                                  Lit (IntLit (int_of_num 0))],
                              Con (some («namespace».Short (implode (lit "[]")))) []]],
                      Con
                        (some
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "If_4")))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "None_1")))))
                            [],
                          Con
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
                                    («namespace».Short (implode (lit "Blockop")))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "Tagleneq_1")))))
                                    [Lit (IntLit (int_of_num 2)), Lit (IntLit (int_of_num 1))]],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "Var_3")))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "None_1")))))
                                        [],
                                      Lit (IntLit (int_of_num 0))],
                                  Con (some («namespace».Short (implode (lit "[]")))) []]],
                          Con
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
                                    («namespace».Short (implode (lit "Globop")))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "Global")))))
                                    [Lit (IntLit (int_of_num 0))]],
                              Con (some («namespace».Short (implode (lit "::"))))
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
                                                («namespace».Short (implode (lit "Var_3")))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "None_1")))))
                                                [],
                                              Lit (IntLit (int_of_num 0))],
                                          Con (some («namespace».Short (implode (lit "[]")))) []]],
                                  Con (some («namespace».Short (implode (lit "[]")))) []]],
                          Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "If_4")))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "None_1")))))
                                [],
                              Con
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
                                        («namespace».Short (implode (lit "Blockop")))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "Tagleneq_1")))))
                                        [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 1))]],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "Var_3")))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "None_1")))))
                                            [],
                                          Lit (IntLit (int_of_num 0))],
                                      Con (some («namespace».Short (implode (lit "[]")))) []]],
                              Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Letrec_1")))))
                                [Con (some («namespace».Short (implode (lit "[]")))) [],
                                  Con (some («namespace».Short (implode (lit "None")))) [],
                                  Con (some («namespace».Short (implode (lit "None")))) [],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Con none
                                        [Lit (IntLit (int_of_num 1)),
                                          Con
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "Fn")))))
                                            [Lit (StrLit (implode [])),
                                              Con (some («namespace».Short (implode (lit "None")))) [],
                                              Con (some («namespace».Short (implode (lit "None")))) [],
                                              Lit (IntLit (int_of_num 1)),
                                              Ident
                                                («namespace».Short (implode (lit "clos_interp_clos_interp_el")))]],
                                      Con (some («namespace».Short (implode (lit "[]")))) []],
                                  Con
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "App_1")))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "None_1")))))
                                        [],
                                      Con (some («namespace».Short (implode (lit "None")))) [],
                                      Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "App_1")))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "None_1")))))
                                            [],
                                          Con (some («namespace».Short (implode (lit "None")))) [],
                                          Con
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "Var_3")))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "None_1")))))
                                                [],
                                              Lit (IntLit (int_of_num 0))],
                                          Con (some («namespace».Short (implode (lit "::"))))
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
                                                            («namespace».Short (implode (lit "Var_3")))))
                                                        [Con
                                                            (some
                                                              («namespace».Long (implode (lit "explorerProg"))
                                                                («namespace».Short (implode (lit "None_1")))))
                                                            [],
                                                          Lit (IntLit (int_of_num 1))],
                                                      Con (some («namespace».Short (implode (lit "[]")))) []]],
                                              Con (some («namespace».Short (implode (lit "[]")))) []]],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "Var_3")))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "None_1")))))
                                                [],
                                              Lit (IntLit (int_of_num 3))],
                                          Con (some («namespace».Short (implode (lit "[]")))) []]]],
                              Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "If_4")))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "None_1")))))
                                    [],
                                  Con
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
                                            («namespace».Short (implode (lit "Blockop")))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "Tagleneq_1")))))
                                            [Lit (IntLit (int_of_num 1)), Lit (IntLit (int_of_num 2))]],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "Var_3")))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "None_1")))))
                                                [],
                                              Lit (IntLit (int_of_num 0))],
                                          Con (some («namespace».Short (implode (lit "[]")))) []]],
                                  Con
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "Let_3")))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "None_1")))))
                                        [],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "App_1")))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "None_1")))))
                                                [],
                                              Con (some («namespace».Short (implode (lit "None")))) [],
                                              Con
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "App_1")))))
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "explorerProg"))
                                                        («namespace».Short (implode (lit "None_1")))))
                                                    [],
                                                  Con (some («namespace».Short (implode (lit "None")))) [],
                                                  Con
                                                    (some
                                                      («namespace».Long (implode (lit "explorerProg"))
                                                        («namespace».Short (implode (lit "App_1")))))
                                                    [Con
                                                        (some
                                                          («namespace».Long (implode (lit "explorerProg"))
                                                            («namespace».Short (implode (lit "None_1")))))
                                                        [],
                                                      Con (some («namespace».Short (implode (lit "None")))) [],
                                                      Con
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
                                                                («namespace».Short (implode (lit "Globop")))))
                                                            [Con
                                                                (some
                                                                  («namespace».Long (implode (lit "explorerProg"))
                                                                    («namespace».Short (implode (lit "Global")))))
                                                                [Lit (IntLit (int_of_num 0))]],
                                                          Con (some («namespace».Short (implode (lit "[]")))) []],
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [Con
                                                            (some
                                                              («namespace».Long (implode (lit "explorerProg"))
                                                                («namespace».Short (implode (lit "Var_3")))))
                                                            [Con
                                                                (some
                                                                  («namespace».Long (implode (lit "explorerProg"))
                                                                    («namespace».Short (implode (lit "None_1")))))
                                                                [],
                                                              Lit (IntLit (int_of_num 2))],
                                                          Con (some («namespace».Short (implode (lit "[]")))) []]],
                                                  Con (some («namespace».Short (implode (lit "::"))))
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
                                                                («namespace».Short (implode (lit "Blockop")))))
                                                            [Con
                                                                (some
                                                                  («namespace».Long (implode (lit "explorerProg"))
                                                                    («namespace».Short (implode (lit "Cons_1")))))
                                                                [Lit (IntLit (int_of_num 1))]],
                                                          Con (some («namespace».Short (implode (lit "[]")))) []],
                                                      Con (some («namespace».Short (implode (lit "[]")))) []]],
                                              Con (some («namespace».Short (implode (lit "::"))))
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
                                                                («namespace».Short (implode (lit "Var_3")))))
                                                            [Con
                                                                (some
                                                                  («namespace».Long (implode (lit "explorerProg"))
                                                                    («namespace».Short (implode (lit "None_1")))))
                                                                [],
                                                              Lit (IntLit (int_of_num 0))],
                                                          Con (some («namespace».Short (implode (lit "[]")))) []]],
                                                  Con (some («namespace».Short (implode (lit "[]")))) []]],
                                          Con (some («namespace».Short (implode (lit "[]")))) []],
                                      Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "App_1")))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "None_1")))))
                                            [],
                                          Con (some («namespace».Short (implode (lit "None")))) [],
                                          Con
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "App_1")))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "None_1")))))
                                                [],
                                              Con (some («namespace».Short (implode (lit "None")))) [],
                                              Con
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "App_1")))))
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "explorerProg"))
                                                        («namespace».Short (implode (lit "None_1")))))
                                                    [],
                                                  Con (some («namespace».Short (implode (lit "None")))) [],
                                                  Con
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
                                                            («namespace».Short (implode (lit "Globop")))))
                                                        [Con
                                                            (some
                                                              («namespace».Long (implode (lit "explorerProg"))
                                                                («namespace».Short (implode (lit "Global")))))
                                                            [Lit (IntLit (int_of_num 0))]],
                                                      Con (some («namespace».Short (implode (lit "[]")))) []],
                                                  Con (some («namespace».Short (implode (lit "::"))))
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
                                                                («namespace».Short (implode (lit "Blockop")))))
                                                            [Con
                                                                (some
                                                                  («namespace».Long (implode (lit "explorerProg"))
                                                                    («namespace».Short (implode (lit "Listappend")))))
                                                                []],
                                                          Con (some («namespace».Short (implode (lit "::"))))
                                                            [Con
                                                                (some
                                                                  («namespace».Long (implode (lit "explorerProg"))
                                                                    («namespace».Short (implode (lit "Var_3")))))
                                                                [Con
                                                                    (some
                                                                      («namespace».Long (implode (lit "explorerProg"))
                                                                        («namespace».Short (implode (lit "None_1")))))
                                                                    [],
                                                                  Lit (IntLit (int_of_num 3))],
                                                              Con (some («namespace».Short (implode (lit "::"))))
                                                                [Con
                                                                    (some
                                                                      («namespace».Long (implode (lit "explorerProg"))
                                                                        («namespace».Short (implode (lit "Var_3")))))
                                                                    [Con
                                                                        (some
                                                                          («namespace».Long
                                                                            (implode (lit "explorerProg"))
                                                                            («namespace».Short
                                                                              (implode (lit "None_1")))))
                                                                        [],
                                                                      Lit (IntLit (int_of_num 0))],
                                                                  Con (some («namespace».Short (implode (lit "[]"))))
                                                                    []]]],
                                                      Con (some («namespace».Short (implode (lit "[]")))) []]],
                                              Con (some («namespace».Short (implode (lit "::"))))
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
                                                            («namespace».Short (implode (lit "Blockop")))))
                                                        [Con
                                                            (some
                                                              («namespace».Long (implode (lit "explorerProg"))
                                                                («namespace».Short (implode (lit "Cons_1")))))
                                                            [Lit (IntLit (int_of_num 0))]],
                                                      Con (some («namespace».Short (implode (lit "[]")))) []],
                                                  Con (some («namespace».Short (implode (lit "[]")))) []]],
                                          Con (some («namespace».Short (implode (lit "::"))))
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
                                                            («namespace».Short (implode (lit "Var_3")))))
                                                        [Con
                                                            (some
                                                              («namespace».Long (implode (lit "explorerProg"))
                                                                («namespace».Short (implode (lit "None_1")))))
                                                            [],
                                                          Lit (IntLit (int_of_num 1))],
                                                      Con (some («namespace».Short (implode (lit "[]")))) []]],
                                              Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                  Con
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "If_4")))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "None_1")))))
                                        [],
                                      Con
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
                                                («namespace».Short (implode (lit "Blockop")))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "Tagleneq_1")))))
                                                [Lit (IntLit (int_of_num 2)), Lit (IntLit (int_of_num 2))]],
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "Var_3")))))
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "explorerProg"))
                                                        («namespace».Short (implode (lit "None_1")))))
                                                    [],
                                                  Lit (IntLit (int_of_num 0))],
                                              Con (some («namespace».Short (implode (lit "[]")))) []]],
                                      Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "Handle_2")))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "None_1")))))
                                            [],
                                          Con
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "App_1")))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "None_1")))))
                                                [],
                                              Con (some («namespace».Short (implode (lit "None")))) [],
                                              Con
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "App_1")))))
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "explorerProg"))
                                                        («namespace».Short (implode (lit "None_1")))))
                                                    [],
                                                  Con (some («namespace».Short (implode (lit "None")))) [],
                                                  Con
                                                    (some
                                                      («namespace».Long (implode (lit "explorerProg"))
                                                        («namespace».Short (implode (lit "App_1")))))
                                                    [Con
                                                        (some
                                                          («namespace».Long (implode (lit "explorerProg"))
                                                            («namespace».Short (implode (lit "None_1")))))
                                                        [],
                                                      Con (some («namespace».Short (implode (lit "None")))) [],
                                                      Con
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
                                                                («namespace».Short (implode (lit "Globop")))))
                                                            [Con
                                                                (some
                                                                  («namespace».Long (implode (lit "explorerProg"))
                                                                    («namespace».Short (implode (lit "Global")))))
                                                                [Lit (IntLit (int_of_num 0))]],
                                                          Con (some («namespace».Short (implode (lit "[]")))) []],
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [Con
                                                            (some
                                                              («namespace».Long (implode (lit "explorerProg"))
                                                                («namespace».Short (implode (lit "Var_3")))))
                                                            [Con
                                                                (some
                                                                  («namespace».Long (implode (lit "explorerProg"))
                                                                    («namespace».Short (implode (lit "None_1")))))
                                                                [],
                                                              Lit (IntLit (int_of_num 2))],
                                                          Con (some («namespace».Short (implode (lit "[]")))) []]],
                                                  Con (some («namespace».Short (implode (lit "::"))))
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
                                                                («namespace».Short (implode (lit "Blockop")))))
                                                            [Con
                                                                (some
                                                                  («namespace».Long (implode (lit "explorerProg"))
                                                                    («namespace».Short (implode (lit "Cons_1")))))
                                                                [Lit (IntLit (int_of_num 0))]],
                                                          Con (some («namespace».Short (implode (lit "[]")))) []],
                                                      Con (some («namespace».Short (implode (lit "[]")))) []]],
                                              Con (some («namespace».Short (implode (lit "::"))))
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
                                                                («namespace».Short (implode (lit "Var_3")))))
                                                            [Con
                                                                (some
                                                                  («namespace».Long (implode (lit "explorerProg"))
                                                                    («namespace».Short (implode (lit "None_1")))))
                                                                [],
                                                              Lit (IntLit (int_of_num 0))],
                                                          Con (some («namespace».Short (implode (lit "[]")))) []]],
                                                  Con (some («namespace».Short (implode (lit "[]")))) []]],
                                          Con
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "App_1")))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "None_1")))))
                                                [],
                                              Con (some («namespace».Short (implode (lit "None")))) [],
                                              Con
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "App_1")))))
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "explorerProg"))
                                                        («namespace».Short (implode (lit "None_1")))))
                                                    [],
                                                  Con (some («namespace».Short (implode (lit "None")))) [],
                                                  Con
                                                    (some
                                                      («namespace».Long (implode (lit "explorerProg"))
                                                        («namespace».Short (implode (lit "App_1")))))
                                                    [Con
                                                        (some
                                                          («namespace».Long (implode (lit "explorerProg"))
                                                            («namespace».Short (implode (lit "None_1")))))
                                                        [],
                                                      Con (some («namespace».Short (implode (lit "None")))) [],
                                                      Con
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
                                                                («namespace».Short (implode (lit "Globop")))))
                                                            [Con
                                                                (some
                                                                  («namespace».Long (implode (lit "explorerProg"))
                                                                    («namespace».Short (implode (lit "Global")))))
                                                                [Lit (IntLit (int_of_num 0))]],
                                                          Con (some («namespace».Short (implode (lit "[]")))) []],
                                                      Con (some («namespace».Short (implode (lit "::"))))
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
                                                                    («namespace».Short (implode (lit "Blockop")))))
                                                                [Con
                                                                    (some
                                                                      («namespace».Long (implode (lit "explorerProg"))
                                                                        («namespace».Short (implode (lit "Cons_1")))))
                                                                    [Lit (IntLit (int_of_num 0))]],
                                                              Con (some («namespace».Short (implode (lit "::"))))
                                                                [Con
                                                                    (some
                                                                      («namespace».Long (implode (lit "explorerProg"))
                                                                        («namespace».Short (implode (lit "Var_3")))))
                                                                    [Con
                                                                        (some
                                                                          («namespace».Long
                                                                            (implode (lit "explorerProg"))
                                                                            («namespace».Short
                                                                              (implode (lit "None_1")))))
                                                                        [],
                                                                      Lit (IntLit (int_of_num 3))],
                                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                                    [Con
                                                                        (some
                                                                          («namespace».Long
                                                                            (implode (lit "explorerProg"))
                                                                            («namespace».Short
                                                                              (implode (lit "Var_3")))))
                                                                        [Con
                                                                            (some
                                                                              («namespace».Long
                                                                                (implode (lit "explorerProg"))
                                                                                («namespace».Short
                                                                                  (implode (lit "None_1")))))
                                                                            [],
                                                                          Lit (IntLit (int_of_num 0))],
                                                                      Con
                                                                        (some
                                                                          («namespace».Short (implode (lit "[]"))))
                                                                        []]]],
                                                          Con (some («namespace».Short (implode (lit "[]")))) []]],
                                                  Con (some («namespace».Short (implode (lit "::"))))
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
                                                                («namespace».Short (implode (lit "Blockop")))))
                                                            [Con
                                                                (some
                                                                  («namespace».Long (implode (lit "explorerProg"))
                                                                    («namespace».Short (implode (lit "Cons_1")))))
                                                                [Lit (IntLit (int_of_num 0))]],
                                                          Con (some («namespace».Short (implode (lit "[]")))) []],
                                                      Con (some («namespace».Short (implode (lit "[]")))) []]],
                                              Con (some («namespace».Short (implode (lit "::"))))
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
                                                                («namespace».Short (implode (lit "Var_3")))))
                                                            [Con
                                                                (some
                                                                  («namespace».Long (implode (lit "explorerProg"))
                                                                    («namespace».Short (implode (lit "None_1")))))
                                                                [],
                                                              Lit (IntLit (int_of_num 1))],
                                                          Con (some («namespace».Short (implode (lit "[]")))) []]],
                                                  Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                      Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "If_4")))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "None_1")))))
                                            [],
                                          Con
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
                                                    («namespace».Short (implode (lit "Blockop")))))
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "explorerProg"))
                                                        («namespace».Short (implode (lit "Tagleneq_1")))))
                                                    [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 3))]],
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "explorerProg"))
                                                        («namespace».Short (implode (lit "Var_3")))))
                                                    [Con
                                                        (some
                                                          («namespace».Long (implode (lit "explorerProg"))
                                                            («namespace».Short (implode (lit "None_1")))))
                                                        [],
                                                      Lit (IntLit (int_of_num 0))],
                                                  Con (some («namespace».Short (implode (lit "[]")))) []]],
                                          Con
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "If_4")))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "None_1")))))
                                                [],
                                              Con
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "App_1")))))
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "explorerProg"))
                                                        («namespace».Short (implode (lit "None_1")))))
                                                    [],
                                                  Con (some («namespace».Short (implode (lit "None")))) [],
                                                  Con
                                                    (some
                                                      («namespace».Long (implode (lit "explorerProg"))
                                                        («namespace».Short (implode (lit "App_1")))))
                                                    [Con
                                                        (some
                                                          («namespace».Long (implode (lit "explorerProg"))
                                                            («namespace».Short (implode (lit "None_1")))))
                                                        [],
                                                      Con (some («namespace».Short (implode (lit "None")))) [],
                                                      Con
                                                        (some
                                                          («namespace».Long (implode (lit "explorerProg"))
                                                            («namespace».Short (implode (lit "App_1")))))
                                                        [Con
                                                            (some
                                                              («namespace».Long (implode (lit "explorerProg"))
                                                                («namespace».Short (implode (lit "None_1")))))
                                                            [],
                                                          Con (some («namespace».Short (implode (lit "None")))) [],
                                                          Con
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
                                                                    («namespace».Short (implode (lit "Globop")))))
                                                                [Con
                                                                    (some
                                                                      («namespace».Long (implode (lit "explorerProg"))
                                                                        («namespace».Short (implode (lit "Global")))))
                                                                    [Lit (IntLit (int_of_num 0))]],
                                                              Con (some («namespace».Short (implode (lit "[]")))) []],
                                                          Con (some («namespace».Short (implode (lit "::"))))
                                                            [Con
                                                                (some
                                                                  («namespace».Long (implode (lit "explorerProg"))
                                                                    («namespace».Short (implode (lit "Var_3")))))
                                                                [Con
                                                                    (some
                                                                      («namespace».Long (implode (lit "explorerProg"))
                                                                        («namespace».Short (implode (lit "None_1")))))
                                                                    [],
                                                                  Lit (IntLit (int_of_num 2))],
                                                              Con (some («namespace».Short (implode (lit "[]"))))
                                                                []]],
                                                      Con (some («namespace».Short (implode (lit "::"))))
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
                                                                    («namespace».Short (implode (lit "Blockop")))))
                                                                [Con
                                                                    (some
                                                                      («namespace».Long (implode (lit "explorerProg"))
                                                                        («namespace».Short (implode (lit "Cons_1")))))
                                                                    [Lit (IntLit (int_of_num 0))]],
                                                              Con (some («namespace».Short (implode (lit "[]")))) []],
                                                          Con (some («namespace».Short (implode (lit "[]")))) []]],
                                                  Con (some («namespace».Short (implode (lit "::"))))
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
                                                                    («namespace».Short (implode (lit "Var_3")))))
                                                                [Con
                                                                    (some
                                                                      («namespace».Long (implode (lit "explorerProg"))
                                                                        («namespace».Short (implode (lit "None_1")))))
                                                                    [],
                                                                  Lit (IntLit (int_of_num 0))],
                                                              Con (some («namespace».Short (implode (lit "[]"))))
                                                                []]],
                                                      Con (some («namespace».Short (implode (lit "[]")))) []]],
                                              Con
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "App_1")))))
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "explorerProg"))
                                                        («namespace».Short (implode (lit "None_1")))))
                                                    [],
                                                  Con (some («namespace».Short (implode (lit "None")))) [],
                                                  Con
                                                    (some
                                                      («namespace».Long (implode (lit "explorerProg"))
                                                        («namespace».Short (implode (lit "App_1")))))
                                                    [Con
                                                        (some
                                                          («namespace».Long (implode (lit "explorerProg"))
                                                            («namespace».Short (implode (lit "None_1")))))
                                                        [],
                                                      Con (some («namespace».Short (implode (lit "None")))) [],
                                                      Con
                                                        (some
                                                          («namespace».Long (implode (lit "explorerProg"))
                                                            («namespace».Short (implode (lit "App_1")))))
                                                        [Con
                                                            (some
                                                              («namespace».Long (implode (lit "explorerProg"))
                                                                («namespace».Short (implode (lit "None_1")))))
                                                            [],
                                                          Con (some («namespace».Short (implode (lit "None")))) [],
                                                          Con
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
                                                                    («namespace».Short (implode (lit "Globop")))))
                                                                [Con
                                                                    (some
                                                                      («namespace».Long (implode (lit "explorerProg"))
                                                                        («namespace».Short (implode (lit "Global")))))
                                                                    [Lit (IntLit (int_of_num 0))]],
                                                              Con (some («namespace».Short (implode (lit "[]")))) []],
                                                          Con (some («namespace».Short (implode (lit "::"))))
                                                            [Con
                                                                (some
                                                                  («namespace».Long (implode (lit "explorerProg"))
                                                                    («namespace».Short (implode (lit "Var_3")))))
                                                                [Con
                                                                    (some
                                                                      («namespace».Long (implode (lit "explorerProg"))
                                                                        («namespace».Short (implode (lit "None_1")))))
                                                                    [],
                                                                  Lit (IntLit (int_of_num 2))],
                                                              Con (some («namespace».Short (implode (lit "[]"))))
                                                                []]],
                                                      Con (some («namespace».Short (implode (lit "::"))))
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
                                                                    («namespace».Short (implode (lit "Blockop")))))
                                                                [Con
                                                                    (some
                                                                      («namespace».Long (implode (lit "explorerProg"))
                                                                        («namespace».Short (implode (lit "Cons_1")))))
                                                                    [Lit (IntLit (int_of_num 0))]],
                                                              Con (some («namespace».Short (implode (lit "[]")))) []],
                                                          Con (some («namespace».Short (implode (lit "[]")))) []]],
                                                  Con (some («namespace».Short (implode (lit "::"))))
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
                                                                    («namespace».Short (implode (lit "Var_3")))))
                                                                [Con
                                                                    (some
                                                                      («namespace».Long (implode (lit "explorerProg"))
                                                                        («namespace».Short (implode (lit "None_1")))))
                                                                    [],
                                                                  Lit (IntLit (int_of_num 0))],
                                                              Con (some («namespace».Short (implode (lit "[]"))))
                                                                []]],
                                                      Con (some («namespace».Short (implode (lit "[]")))) []]],
                                              Con
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "App_1")))))
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "explorerProg"))
                                                        («namespace».Short (implode (lit "None_1")))))
                                                    [],
                                                  Con (some («namespace».Short (implode (lit "None")))) [],
                                                  Con
                                                    (some
                                                      («namespace».Long (implode (lit "explorerProg"))
                                                        («namespace».Short (implode (lit "App_1")))))
                                                    [Con
                                                        (some
                                                          («namespace».Long (implode (lit "explorerProg"))
                                                            («namespace».Short (implode (lit "None_1")))))
                                                        [],
                                                      Con (some («namespace».Short (implode (lit "None")))) [],
                                                      Con
                                                        (some
                                                          («namespace».Long (implode (lit "explorerProg"))
                                                            («namespace».Short (implode (lit "App_1")))))
                                                        [Con
                                                            (some
                                                              («namespace».Long (implode (lit "explorerProg"))
                                                                («namespace».Short (implode (lit "None_1")))))
                                                            [],
                                                          Con (some («namespace».Short (implode (lit "None")))) [],
                                                          Con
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
                                                                    («namespace».Short (implode (lit "Globop")))))
                                                                [Con
                                                                    (some
                                                                      («namespace».Long (implode (lit "explorerProg"))
                                                                        («namespace».Short (implode (lit "Global")))))
                                                                    [Lit (IntLit (int_of_num 0))]],
                                                              Con (some («namespace».Short (implode (lit "[]")))) []],
                                                          Con (some («namespace».Short (implode (lit "::"))))
                                                            [Con
                                                                (some
                                                                  («namespace».Long (implode (lit "explorerProg"))
                                                                    («namespace».Short (implode (lit "Var_3")))))
                                                                [Con
                                                                    (some
                                                                      («namespace».Long (implode (lit "explorerProg"))
                                                                        («namespace».Short (implode (lit "None_1")))))
                                                                    [],
                                                                  Lit (IntLit (int_of_num 2))],
                                                              Con (some («namespace».Short (implode (lit "[]"))))
                                                                []]],
                                                      Con (some («namespace».Short (implode (lit "::"))))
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
                                                                    («namespace».Short (implode (lit "Blockop")))))
                                                                [Con
                                                                    (some
                                                                      («namespace».Long (implode (lit "explorerProg"))
                                                                        («namespace».Short (implode (lit "Cons_1")))))
                                                                    [Lit (IntLit (int_of_num 0))]],
                                                              Con (some («namespace».Short (implode (lit "[]")))) []],
                                                          Con (some («namespace».Short (implode (lit "[]")))) []]],
                                                  Con (some («namespace».Short (implode (lit "::"))))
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
                                                                    («namespace».Short (implode (lit "Var_3")))))
                                                                [Con
                                                                    (some
                                                                      («namespace».Long (implode (lit "explorerProg"))
                                                                        («namespace».Short (implode (lit "None_1")))))
                                                                    [],
                                                                  Lit (IntLit (int_of_num 0))],
                                                              Con (some («namespace».Short (implode (lit "[]"))))
                                                                []]],
                                                      Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                          Con
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "If_4")))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "None_1")))))
                                                [],
                                              Con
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
                                                        («namespace».Short (implode (lit "Blockop")))))
                                                    [Con
                                                        (some
                                                          («namespace».Long (implode (lit "explorerProg"))
                                                            («namespace».Short (implode (lit "Tagleneq_1")))))
                                                        [Lit (IntLit (int_of_num 3)), Lit (IntLit (int_of_num 1))]],
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [Con
                                                        (some
                                                          («namespace».Long (implode (lit "explorerProg"))
                                                            («namespace».Short (implode (lit "Var_3")))))
                                                        [Con
                                                            (some
                                                              («namespace».Long (implode (lit "explorerProg"))
                                                                («namespace».Short (implode (lit "None_1")))))
                                                            [],
                                                          Lit (IntLit (int_of_num 0))],
                                                      Con (some («namespace».Short (implode (lit "[]")))) []]],
                                              Con
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "Raise_4")))))
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "explorerProg"))
                                                        («namespace».Short (implode (lit "None_1")))))
                                                    [],
                                                  Con
                                                    (some
                                                      («namespace».Long (implode (lit "explorerProg"))
                                                        («namespace».Short (implode (lit "App_1")))))
                                                    [Con
                                                        (some
                                                          («namespace».Long (implode (lit "explorerProg"))
                                                            («namespace».Short (implode (lit "None_1")))))
                                                        [],
                                                      Con (some («namespace».Short (implode (lit "None")))) [],
                                                      Con
                                                        (some
                                                          («namespace».Long (implode (lit "explorerProg"))
                                                            («namespace».Short (implode (lit "App_1")))))
                                                        [Con
                                                            (some
                                                              («namespace».Long (implode (lit "explorerProg"))
                                                                («namespace».Short (implode (lit "None_1")))))
                                                            [],
                                                          Con (some («namespace».Short (implode (lit "None")))) [],
                                                          Con
                                                            (some
                                                              («namespace».Long (implode (lit "explorerProg"))
                                                                («namespace».Short (implode (lit "App_1")))))
                                                            [Con
                                                                (some
                                                                  («namespace».Long (implode (lit "explorerProg"))
                                                                    («namespace».Short (implode (lit "None_1")))))
                                                                [],
                                                              Con (some («namespace».Short (implode (lit "None"))))
                                                                [],
                                                              Con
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
                                                                        («namespace».Short (implode (lit "Globop")))))
                                                                    [Con
                                                                        (some
                                                                          («namespace».Long
                                                                            (implode (lit "explorerProg"))
                                                                            («namespace».Short
                                                                              (implode (lit "Global")))))
                                                                        [Lit (IntLit (int_of_num 0))]],
                                                                  Con (some («namespace».Short (implode (lit "[]"))))
                                                                    []],
                                                              Con (some («namespace».Short (implode (lit "::"))))
                                                                [Con
                                                                    (some
                                                                      («namespace».Long (implode (lit "explorerProg"))
                                                                        («namespace».Short (implode (lit "Var_3")))))
                                                                    [Con
                                                                        (some
                                                                          («namespace».Long
                                                                            (implode (lit "explorerProg"))
                                                                            («namespace».Short
                                                                              (implode (lit "None_1")))))
                                                                        [],
                                                                      Lit (IntLit (int_of_num 2))],
                                                                  Con (some («namespace».Short (implode (lit "[]"))))
                                                                    []]],
                                                          Con (some («namespace».Short (implode (lit "::"))))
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
                                                                        («namespace».Short
                                                                          (implode (lit "Blockop")))))
                                                                    [Con
                                                                        (some
                                                                          («namespace».Long
                                                                            (implode (lit "explorerProg"))
                                                                            («namespace».Short
                                                                              (implode (lit "Cons_1")))))
                                                                        [Lit (IntLit (int_of_num 0))]],
                                                                  Con (some («namespace».Short (implode (lit "[]"))))
                                                                    []],
                                                              Con (some («namespace».Short (implode (lit "[]"))))
                                                                []]],
                                                      Con (some («namespace».Short (implode (lit "::"))))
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
                                                                        («namespace».Short (implode (lit "Var_3")))))
                                                                    [Con
                                                                        (some
                                                                          («namespace».Long
                                                                            (implode (lit "explorerProg"))
                                                                            («namespace».Short
                                                                              (implode (lit "None_1")))))
                                                                        [],
                                                                      Lit (IntLit (int_of_num 0))],
                                                                  Con (some («namespace».Short (implode (lit "[]"))))
                                                                    []]],
                                                          Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                              Con
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "If_4")))))
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "explorerProg"))
                                                        («namespace».Short (implode (lit "None_1")))))
                                                    [],
                                                  Con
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
                                                            («namespace».Short (implode (lit "Blockop")))))
                                                        [Con
                                                            (some
                                                              («namespace».Long (implode (lit "explorerProg"))
                                                                («namespace».Short (implode (lit "Tagleneq_1")))))
                                                            [Lit (IntLit (int_of_num 4)),
                                                              Lit (IntLit (int_of_num 1))]],
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [Con
                                                            (some
                                                              («namespace».Long (implode (lit "explorerProg"))
                                                                («namespace».Short (implode (lit "Var_3")))))
                                                            [Con
                                                                (some
                                                                  («namespace».Long (implode (lit "explorerProg"))
                                                                    («namespace».Short (implode (lit "None_1")))))
                                                                [],
                                                              Lit (IntLit (int_of_num 0))],
                                                          Con (some («namespace».Short (implode (lit "[]")))) []]],
                                                  Con
                                                    (some
                                                      («namespace».Long (implode (lit "explorerProg"))
                                                        («namespace».Short (implode (lit "App_1")))))
                                                    [Con
                                                        (some
                                                          («namespace».Long (implode (lit "explorerProg"))
                                                            («namespace».Short (implode (lit "None_1")))))
                                                        [],
                                                      Con (some («namespace».Short (implode (lit "None")))) [],
                                                      Con
                                                        (some
                                                          («namespace».Long (implode (lit "explorerProg"))
                                                            («namespace».Short (implode (lit "App_1")))))
                                                        [Con
                                                            (some
                                                              («namespace».Long (implode (lit "explorerProg"))
                                                                («namespace».Short (implode (lit "None_1")))))
                                                            [],
                                                          Con (some («namespace».Short (implode (lit "None")))) [],
                                                          Con
                                                            (some
                                                              («namespace».Long (implode (lit "explorerProg"))
                                                                («namespace».Short (implode (lit "App_1")))))
                                                            [Con
                                                                (some
                                                                  («namespace».Long (implode (lit "explorerProg"))
                                                                    («namespace».Short (implode (lit "None_1")))))
                                                                [],
                                                              Con (some («namespace».Short (implode (lit "None"))))
                                                                [],
                                                              Con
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
                                                                        («namespace».Short (implode (lit "Globop")))))
                                                                    [Con
                                                                        (some
                                                                          («namespace».Long
                                                                            (implode (lit "explorerProg"))
                                                                            («namespace».Short
                                                                              (implode (lit "Global")))))
                                                                        [Lit (IntLit (int_of_num 0))]],
                                                                  Con (some («namespace».Short (implode (lit "[]"))))
                                                                    []],
                                                              Con (some («namespace».Short (implode (lit "::"))))
                                                                [Con
                                                                    (some
                                                                      («namespace».Long (implode (lit "explorerProg"))
                                                                        («namespace».Short (implode (lit "Var_3")))))
                                                                    [Con
                                                                        (some
                                                                          («namespace».Long
                                                                            (implode (lit "explorerProg"))
                                                                            («namespace».Short
                                                                              (implode (lit "None_1")))))
                                                                        [],
                                                                      Lit (IntLit (int_of_num 2))],
                                                                  Con (some («namespace».Short (implode (lit "[]"))))
                                                                    []]],
                                                          Con (some («namespace».Short (implode (lit "::"))))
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
                                                                        («namespace».Short
                                                                          (implode (lit "Blockop")))))
                                                                    [Con
                                                                        (some
                                                                          («namespace».Long
                                                                            (implode (lit "explorerProg"))
                                                                            («namespace».Short
                                                                              (implode (lit "Cons_1")))))
                                                                        [Lit (IntLit (int_of_num 0))]],
                                                                  Con (some («namespace».Short (implode (lit "[]"))))
                                                                    []],
                                                              Con (some («namespace».Short (implode (lit "[]"))))
                                                                []]],
                                                      Con (some («namespace».Short (implode (lit "::"))))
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
                                                                        («namespace».Short (implode (lit "Var_3")))))
                                                                    [Con
                                                                        (some
                                                                          («namespace».Long
                                                                            (implode (lit "explorerProg"))
                                                                            («namespace».Short
                                                                              (implode (lit "None_1")))))
                                                                        [],
                                                                      Lit (IntLit (int_of_num 0))],
                                                                  Con (some («namespace».Short (implode (lit "[]"))))
                                                                    []]],
                                                          Con (some («namespace».Short (implode (lit "[]")))) []]],
                                                  Con
                                                    (some
                                                      («namespace».Long (implode (lit "explorerProg"))
                                                        («namespace».Short (implode (lit "Let_3")))))
                                                    [Con
                                                        (some
                                                          («namespace».Long (implode (lit "explorerProg"))
                                                            («namespace».Short (implode (lit "None_1")))))
                                                        [],
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [Con
                                                            (some
                                                              («namespace».Long (implode (lit "explorerProg"))
                                                                («namespace».Short (implode (lit "App_1")))))
                                                            [Con
                                                                (some
                                                                  («namespace».Long (implode (lit "explorerProg"))
                                                                    («namespace».Short (implode (lit "None_1")))))
                                                                [],
                                                              Con (some («namespace».Short (implode (lit "None"))))
                                                                [],
                                                              Con
                                                                (some
                                                                  («namespace».Long (implode (lit "explorerProg"))
                                                                    («namespace».Short (implode (lit "App_1")))))
                                                                [Con
                                                                    (some
                                                                      («namespace».Long (implode (lit "explorerProg"))
                                                                        («namespace».Short (implode (lit "None_1")))))
                                                                    [],
                                                                  Con
                                                                    (some («namespace».Short (implode (lit "None"))))
                                                                    [],
                                                                  Con
                                                                    (some
                                                                      («namespace».Long (implode (lit "explorerProg"))
                                                                        («namespace».Short (implode (lit "App_1")))))
                                                                    [Con
                                                                        (some
                                                                          («namespace».Long
                                                                            (implode (lit "explorerProg"))
                                                                            («namespace».Short
                                                                              (implode (lit "None_1")))))
                                                                        [],
                                                                      Con
                                                                        (some
                                                                          («namespace».Short (implode (lit "None"))))
                                                                        [],
                                                                      Con
                                                                        (some
                                                                          («namespace».Long
                                                                            (implode (lit "explorerProg"))
                                                                            («namespace».Short
                                                                              (implode (lit "Op_2")))))
                                                                        [Con
                                                                            (some
                                                                              («namespace».Long
                                                                                (implode (lit "explorerProg"))
                                                                                («namespace».Short
                                                                                  (implode (lit "None_1")))))
                                                                            [],
                                                                          Con
                                                                            (some
                                                                              («namespace».Long
                                                                                (implode (lit "explorerProg"))
                                                                                («namespace».Short
                                                                                  (implode (lit "Globop")))))
                                                                            [Con
                                                                                (some
                                                                                  («namespace».Long
                                                                                    (implode (lit "explorerProg"))
                                                                                    («namespace».Short
                                                                                      (implode (lit "Global")))))
                                                                                [Lit (IntLit (int_of_num 0))]],
                                                                          Con
                                                                            (some
                                                                              («namespace».Short
                                                                                (implode (lit "[]"))))
                                                                            []],
                                                                      Con
                                                                        (some
                                                                          («namespace».Short (implode (lit "::"))))
                                                                        [Con
                                                                            (some
                                                                              («namespace».Long
                                                                                (implode (lit "explorerProg"))
                                                                                («namespace».Short
                                                                                  (implode (lit "Var_3")))))
                                                                            [Con
                                                                                (some
                                                                                  («namespace».Long
                                                                                    (implode (lit "explorerProg"))
                                                                                    («namespace».Short
                                                                                      (implode (lit "None_1")))))
                                                                                [],
                                                                              Lit (IntLit (int_of_num 2))],
                                                                          Con
                                                                            (some
                                                                              («namespace».Short
                                                                                (implode (lit "[]"))))
                                                                            []]],
                                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                                    [Con
                                                                        (some
                                                                          («namespace».Long
                                                                            (implode (lit "explorerProg"))
                                                                            («namespace».Short
                                                                              (implode (lit "Op_2")))))
                                                                        [Con
                                                                            (some
                                                                              («namespace».Long
                                                                                (implode (lit "explorerProg"))
                                                                                («namespace».Short
                                                                                  (implode (lit "None_1")))))
                                                                            [],
                                                                          Con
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
                                                                                [Lit (IntLit (int_of_num 1))]],
                                                                          Con
                                                                            (some
                                                                              («namespace».Short
                                                                                (implode (lit "[]"))))
                                                                            []],
                                                                      Con
                                                                        (some
                                                                          («namespace».Short (implode (lit "[]"))))
                                                                        []]],
                                                              Con (some («namespace».Short (implode (lit "::"))))
                                                                [Con
                                                                    (some
                                                                      («namespace».Long (implode (lit "explorerProg"))
                                                                        («namespace».Short (implode (lit "Op_2")))))
                                                                    [Con
                                                                        (some
                                                                          («namespace».Long
                                                                            (implode (lit "explorerProg"))
                                                                            («namespace».Short
                                                                              (implode (lit "None_1")))))
                                                                        [],
                                                                      Con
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
                                                                                  (implode (lit "Elemat")))))
                                                                            [Lit (IntLit (int_of_num 0))]],
                                                                      Con
                                                                        (some
                                                                          («namespace».Short (implode (lit "::"))))
                                                                        [Con
                                                                            (some
                                                                              («namespace».Long
                                                                                (implode (lit "explorerProg"))
                                                                                («namespace».Short
                                                                                  (implode (lit "Var_3")))))
                                                                            [Con
                                                                                (some
                                                                                  («namespace».Long
                                                                                    (implode (lit "explorerProg"))
                                                                                    («namespace».Short
                                                                                      (implode (lit "None_1")))))
                                                                                [],
                                                                              Lit (IntLit (int_of_num 0))],
                                                                          Con
                                                                            (some
                                                                              («namespace».Short
                                                                                (implode (lit "[]"))))
                                                                            []]],
                                                                  Con (some («namespace».Short (implode (lit "[]"))))
                                                                    []]],
                                                          Con (some («namespace».Short (implode (lit "[]")))) []],
                                                      Con
                                                        (some
                                                          («namespace».Long (implode (lit "explorerProg"))
                                                            («namespace».Short (implode (lit "Letrec_1")))))
                                                        [Con (some («namespace».Short (implode (lit "[]")))) [],
                                                          Con (some («namespace».Short (implode (lit "None")))) [],
                                                          Con (some («namespace».Short (implode (lit "None")))) [],
                                                          Con (some («namespace».Short (implode (lit "::"))))
                                                            [Con none
                                                                [Lit (IntLit (int_of_num 1)),
                                                                  Con
                                                                    (some
                                                                      («namespace».Long (implode (lit "explorerProg"))
                                                                        («namespace».Short (implode (lit "Fn")))))
                                                                    [Lit (StrLit (implode [])),
                                                                      Con
                                                                        (some
                                                                          («namespace».Short (implode (lit "None"))))
                                                                        [],
                                                                      Con
                                                                        (some
                                                                          («namespace».Short (implode (lit "None"))))
                                                                        [],
                                                                      Lit (IntLit (int_of_num 1)),
                                                                      Ident
                                                                        («namespace».Short
                                                                          (implode
                                                                            (lit "clos_interp_clos_interp_rev")))]],
                                                              Con (some («namespace».Short (implode (lit "[]")))) []],
                                                          Con
                                                            (some
                                                              («namespace».Long (implode (lit "explorerProg"))
                                                                («namespace».Short (implode (lit "Let_3")))))
                                                            [Con
                                                                (some
                                                                  («namespace».Long (implode (lit "explorerProg"))
                                                                    («namespace».Short (implode (lit "None_1")))))
                                                                [],
                                                              Con (some («namespace».Short (implode (lit "::"))))
                                                                [Con
                                                                    (some
                                                                      («namespace».Long (implode (lit "explorerProg"))
                                                                        («namespace».Short (implode (lit "App_1")))))
                                                                    [Con
                                                                        (some
                                                                          («namespace».Long
                                                                            (implode (lit "explorerProg"))
                                                                            («namespace».Short
                                                                              (implode (lit "None_1")))))
                                                                        [],
                                                                      Con
                                                                        (some
                                                                          («namespace».Short (implode (lit "None"))))
                                                                        [],
                                                                      Con
                                                                        (some
                                                                          («namespace».Long
                                                                            (implode (lit "explorerProg"))
                                                                            («namespace».Short
                                                                              (implode (lit "App_1")))))
                                                                        [Con
                                                                            (some
                                                                              («namespace».Long
                                                                                (implode (lit "explorerProg"))
                                                                                («namespace».Short
                                                                                  (implode (lit "None_1")))))
                                                                            [],
                                                                          Con
                                                                            (some
                                                                              («namespace».Short
                                                                                (implode (lit "None"))))
                                                                            [],
                                                                          Con
                                                                            (some
                                                                              («namespace».Long
                                                                                (implode (lit "explorerProg"))
                                                                                («namespace».Short
                                                                                  (implode (lit "Var_3")))))
                                                                            [Con
                                                                                (some
                                                                                  («namespace».Long
                                                                                    (implode (lit "explorerProg"))
                                                                                    («namespace».Short
                                                                                      (implode (lit "None_1")))))
                                                                                [],
                                                                              Lit (IntLit (int_of_num 0))],
                                                                          Con
                                                                            (some
                                                                              («namespace».Short
                                                                                (implode (lit "::"))))
                                                                            [Con
                                                                                (some
                                                                                  («namespace».Long
                                                                                    (implode (lit "explorerProg"))
                                                                                    («namespace».Short
                                                                                      (implode (lit "Var_3")))))
                                                                                [Con
                                                                                    (some
                                                                                      («namespace».Long
                                                                                        (implode (lit "explorerProg"))
                                                                                        («namespace».Short
                                                                                          (implode (lit "None_1")))))
                                                                                    [],
                                                                                  Lit (IntLit (int_of_num 1))],
                                                                              Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "[]"))))
                                                                                []]],
                                                                      Con
                                                                        (some
                                                                          («namespace».Short (implode (lit "::"))))
                                                                        [Con
                                                                            (some
                                                                              («namespace».Long
                                                                                (implode (lit "explorerProg"))
                                                                                («namespace».Short
                                                                                  (implode (lit "Op_2")))))
                                                                            [Con
                                                                                (some
                                                                                  («namespace».Long
                                                                                    (implode (lit "explorerProg"))
                                                                                    («namespace».Short
                                                                                      (implode (lit "None_1")))))
                                                                                [],
                                                                              Con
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
                                                                                    [Lit (IntLit (int_of_num 0))]],
                                                                              Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "[]"))))
                                                                                []],
                                                                          Con
                                                                            (some
                                                                              («namespace».Short
                                                                                (implode (lit "[]"))))
                                                                            []]],
                                                                  Con (some («namespace».Short (implode (lit "[]"))))
                                                                    []],
                                                              Con
                                                                (some
                                                                  («namespace».Long (implode (lit "explorerProg"))
                                                                    («namespace».Short (implode (lit "Let_3")))))
                                                                [Con
                                                                    (some
                                                                      («namespace».Long (implode (lit "explorerProg"))
                                                                        («namespace».Short (implode (lit "None_1")))))
                                                                    [],
                                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                                    [Con
                                                                        (some
                                                                          («namespace».Long
                                                                            (implode (lit "explorerProg"))
                                                                            («namespace».Short
                                                                              (implode (lit "Var_3")))))
                                                                        [Con
                                                                            (some
                                                                              («namespace».Long
                                                                                (implode (lit "explorerProg"))
                                                                                («namespace».Short
                                                                                  (implode (lit "None_1")))))
                                                                            [],
                                                                          Lit (IntLit (int_of_num 3))],
                                                                      Con
                                                                        (some
                                                                          («namespace».Short (implode (lit "[]"))))
                                                                        []],
                                                                  Con
                                                                    (some
                                                                      («namespace».Long (implode (lit "explorerProg"))
                                                                        («namespace».Short (implode (lit "If_4")))))
                                                                    [Con
                                                                        (some
                                                                          («namespace».Long
                                                                            (implode (lit "explorerProg"))
                                                                            («namespace».Short
                                                                              (implode (lit "None_1")))))
                                                                        [],
                                                                      Con
                                                                        (some
                                                                          («namespace».Long
                                                                            (implode (lit "explorerProg"))
                                                                            («namespace».Short
                                                                              (implode (lit "Op_2")))))
                                                                        [Con
                                                                            (some
                                                                              («namespace».Long
                                                                                (implode (lit "explorerProg"))
                                                                                («namespace».Short
                                                                                  (implode (lit "None_1")))))
                                                                            [],
                                                                          Con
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
                                                                                      (implode (lit "Tagleneq_1")))))
                                                                                [Lit (IntLit (int_of_num 5)),
                                                                                  Lit (IntLit (int_of_num 1))]],
                                                                          Con
                                                                            (some
                                                                              («namespace».Short
                                                                                (implode (lit "::"))))
                                                                            [Con
                                                                                (some
                                                                                  («namespace».Long
                                                                                    (implode (lit "explorerProg"))
                                                                                    («namespace».Short
                                                                                      (implode (lit "Var_3")))))
                                                                                [Con
                                                                                    (some
                                                                                      («namespace».Long
                                                                                        (implode (lit "explorerProg"))
                                                                                        («namespace».Short
                                                                                          (implode (lit "None_1")))))
                                                                                    [],
                                                                                  Lit (IntLit (int_of_num 0))],
                                                                              Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "[]"))))
                                                                                []]],
                                                                      Con
                                                                        (some
                                                                          («namespace».Long
                                                                            (implode (lit "explorerProg"))
                                                                            («namespace».Short
                                                                              (implode (lit "Op_2")))))
                                                                        [Con
                                                                            (some
                                                                              («namespace».Long
                                                                                (implode (lit "explorerProg"))
                                                                                («namespace».Short
                                                                                  (implode (lit "None_1")))))
                                                                            [],
                                                                          Con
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
                                                                                      (implode (lit "Fromlist")))))
                                                                                [Lit (IntLit (int_of_num 0))]],
                                                                          Con
                                                                            (some
                                                                              («namespace».Short
                                                                                (implode (lit "::"))))
                                                                            [Con
                                                                                (some
                                                                                  («namespace».Long
                                                                                    (implode (lit "explorerProg"))
                                                                                    («namespace».Short
                                                                                      (implode (lit "Var_3")))))
                                                                                [Con
                                                                                    (some
                                                                                      («namespace».Long
                                                                                        (implode (lit "explorerProg"))
                                                                                        («namespace».Short
                                                                                          (implode (lit "None_1")))))
                                                                                    [],
                                                                                  Lit (IntLit (int_of_num 1))],
                                                                              Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "[]"))))
                                                                                []]],
                                                                      Con
                                                                        (some
                                                                          («namespace».Long
                                                                            (implode (lit "explorerProg"))
                                                                            («namespace».Short
                                                                              (implode (lit "If_4")))))
                                                                        [Con
                                                                            (some
                                                                              («namespace».Long
                                                                                (implode (lit "explorerProg"))
                                                                                («namespace».Short
                                                                                  (implode (lit "None_1")))))
                                                                            [],
                                                                          Con
                                                                            (some
                                                                              («namespace».Long
                                                                                (implode (lit "explorerProg"))
                                                                                («namespace».Short
                                                                                  (implode (lit "Op_2")))))
                                                                            [Con
                                                                                (some
                                                                                  («namespace».Long
                                                                                    (implode (lit "explorerProg"))
                                                                                    («namespace».Short
                                                                                      (implode (lit "None_1")))))
                                                                                [],
                                                                              Con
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
                                                                                          (implode
                                                                                            (lit "Tagleneq_1")))))
                                                                                    [Lit (IntLit (int_of_num 6)),
                                                                                      Lit (IntLit (int_of_num 1))]],
                                                                              Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "::"))))
                                                                                [Con
                                                                                    (some
                                                                                      («namespace».Long
                                                                                        (implode (lit "explorerProg"))
                                                                                        («namespace».Short
                                                                                          (implode (lit "Var_3")))))
                                                                                    [Con
                                                                                        (some
                                                                                          («namespace».Long
                                                                                            (implode
                                                                                              (lit "explorerProg"))
                                                                                            («namespace».Short
                                                                                              (implode
                                                                                                (lit "None_1")))))
                                                                                        [],
                                                                                      Lit (IntLit (int_of_num 0))],
                                                                                  Con
                                                                                    (some
                                                                                      («namespace».Short
                                                                                        (implode (lit "[]"))))
                                                                                    []]],
                                                                          Con
                                                                            (some
                                                                              («namespace».Long
                                                                                (implode (lit "explorerProg"))
                                                                                («namespace».Short
                                                                                  (implode (lit "Op_2")))))
                                                                            [Con
                                                                                (some
                                                                                  («namespace».Long
                                                                                    (implode (lit "explorerProg"))
                                                                                    («namespace».Short
                                                                                      (implode (lit "None_1")))))
                                                                                [],
                                                                              Con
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
                                                                                          (implode
                                                                                            (lit "Fromlist")))))
                                                                                    [Lit (IntLit (int_of_num 1))]],
                                                                              Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "::"))))
                                                                                [Con
                                                                                    (some
                                                                                      («namespace».Long
                                                                                        (implode (lit "explorerProg"))
                                                                                        («namespace».Short
                                                                                          (implode (lit "Var_3")))))
                                                                                    [Con
                                                                                        (some
                                                                                          («namespace».Long
                                                                                            (implode
                                                                                              (lit "explorerProg"))
                                                                                            («namespace».Short
                                                                                              (implode
                                                                                                (lit "None_1")))))
                                                                                        [],
                                                                                      Lit (IntLit (int_of_num 1))],
                                                                                  Con
                                                                                    (some
                                                                                      («namespace».Short
                                                                                        (implode (lit "[]"))))
                                                                                    []]],
                                                                          Con
                                                                            (some
                                                                              («namespace».Long
                                                                                (implode (lit "explorerProg"))
                                                                                («namespace».Short
                                                                                  (implode (lit "If_4")))))
                                                                            [Con
                                                                                (some
                                                                                  («namespace».Long
                                                                                    (implode (lit "explorerProg"))
                                                                                    («namespace».Short
                                                                                      (implode (lit "None_1")))))
                                                                                [],
                                                                              Con
                                                                                (some
                                                                                  («namespace».Long
                                                                                    (implode (lit "explorerProg"))
                                                                                    («namespace».Short
                                                                                      (implode (lit "Op_2")))))
                                                                                [Con
                                                                                    (some
                                                                                      («namespace».Long
                                                                                        (implode (lit "explorerProg"))
                                                                                        («namespace».Short
                                                                                          (implode (lit "None_1")))))
                                                                                    [],
                                                                                  Con
                                                                                    (some
                                                                                      («namespace».Long
                                                                                        (implode (lit "explorerProg"))
                                                                                        («namespace».Short
                                                                                          (implode (lit "Blockop")))))
                                                                                    [Con
                                                                                        (some
                                                                                          («namespace».Long
                                                                                            (implode
                                                                                              (lit "explorerProg"))
                                                                                            («namespace».Short
                                                                                              (implode
                                                                                                (lit "Tagleneq_1")))))
                                                                                        [Lit (IntLit (int_of_num 7)),
                                                                                          Lit
                                                                                            (IntLit (int_of_num 1))]],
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
                                                                                              (implode
                                                                                                (lit "Var_3")))))
                                                                                        [Con
                                                                                            (some
                                                                                              («namespace».Long
                                                                                                (implode
                                                                                                  (lit
                                                                                                    "explorerProg"))
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "None_1")))))
                                                                                            [],
                                                                                          Lit
                                                                                            (IntLit (int_of_num 0))],
                                                                                      Con
                                                                                        (some
                                                                                          («namespace».Short
                                                                                            (implode (lit "[]"))))
                                                                                        []]],
                                                                              Con
                                                                                (some
                                                                                  («namespace».Long
                                                                                    (implode (lit "explorerProg"))
                                                                                    («namespace».Short
                                                                                      (implode (lit "Op_2")))))
                                                                                [Con
                                                                                    (some
                                                                                      («namespace».Long
                                                                                        (implode (lit "explorerProg"))
                                                                                        («namespace».Short
                                                                                          (implode (lit "None_1")))))
                                                                                    [],
                                                                                  Con
                                                                                    (some
                                                                                      («namespace».Long
                                                                                        (implode (lit "explorerProg"))
                                                                                        («namespace».Short
                                                                                          (implode (lit "Blockop")))))
                                                                                    [Con
                                                                                        (some
                                                                                          («namespace».Long
                                                                                            (implode
                                                                                              (lit "explorerProg"))
                                                                                            («namespace».Short
                                                                                              (implode
                                                                                                (lit "Fromlist")))))
                                                                                        [Lit
                                                                                            (IntLit (int_of_num 2))]],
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
                                                                                              (implode
                                                                                                (lit "Var_3")))))
                                                                                        [Con
                                                                                            (some
                                                                                              («namespace».Long
                                                                                                (implode
                                                                                                  (lit
                                                                                                    "explorerProg"))
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "None_1")))))
                                                                                            [],
                                                                                          Lit
                                                                                            (IntLit (int_of_num 1))],
                                                                                      Con
                                                                                        (some
                                                                                          («namespace».Short
                                                                                            (implode (lit "[]"))))
                                                                                        []]],
                                                                              Con
                                                                                (some
                                                                                  («namespace».Long
                                                                                    (implode (lit "explorerProg"))
                                                                                    («namespace».Short
                                                                                      (implode (lit "Op_2")))))
                                                                                [Con
                                                                                    (some
                                                                                      («namespace».Long
                                                                                        (implode (lit "explorerProg"))
                                                                                        («namespace».Short
                                                                                          (implode (lit "None_1")))))
                                                                                    [],
                                                                                  Con
                                                                                    (some
                                                                                      («namespace».Long
                                                                                        (implode (lit "explorerProg"))
                                                                                        («namespace».Short
                                                                                          (implode (lit "Blockop")))))
                                                                                    [Con
                                                                                        (some
                                                                                          («namespace».Long
                                                                                            (implode
                                                                                              (lit "explorerProg"))
                                                                                            («namespace».Short
                                                                                              (implode
                                                                                                (lit "Cons_1")))))
                                                                                        [Lit
                                                                                            (IntLit (int_of_num 0))]],
                                                                                  Con
                                                                                    (some
                                                                                      («namespace».Short
                                                                                        (implode (lit "[]"))))
                                                                                    []]]]]]]]]]]]]]]]]]])
          (build_state (APPEND refs refs') po') x ∧
        (no_change_refs
            (Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "If_4")))))
              [Con
                  (some
                    («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "None_1")))))
                  [],
                Con
                  (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Var_3")))))
                  [Con
                      (some
                        («namespace».Long (implode (lit "explorerProg"))
                          («namespace».Short (implode (lit "None_1")))))
                      [],
                    Lit (IntLit (int_of_num 1))],
                Con
                  (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "If_4")))))
                  [Con
                      (some
                        («namespace».Long (implode (lit "explorerProg"))
                          («namespace».Short (implode (lit "None_1")))))
                      [],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
                      [Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "None_1")))))
                          [],
                        Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Blockop")))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Leneq_1")))))
                              [Lit (IntLit (int_of_num 0))]],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Var_3")))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "None_1")))))
                                  [],
                                Lit (IntLit (int_of_num 0))],
                            Con (some («namespace».Short (implode (lit "[]")))) []]],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Var_3")))))
                      [Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "None_1")))))
                          [],
                        Lit (IntLit (int_of_num 0))],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_3")))))
                      [Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "None_1")))))
                          [],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "App_1")))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "None_1")))))
                                  [],
                                Con (some («namespace».Short (implode (lit "None")))) [],
                                Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "App_1")))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "None_1")))))
                                      [],
                                    Con (some («namespace».Short (implode (lit "None")))) [],
                                    Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "App_1")))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "None_1")))))
                                          [],
                                        Con (some («namespace».Short (implode (lit "None")))) [],
                                        Con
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
                                                  («namespace».Short (implode (lit "Globop")))))
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "explorerProg"))
                                                      («namespace».Short (implode (lit "Global")))))
                                                  [Lit (IntLit (int_of_num 0))]],
                                            Con (some («namespace».Short (implode (lit "[]")))) []],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "Var_3")))))
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "explorerProg"))
                                                      («namespace».Short (implode (lit "None_1")))))
                                                  [],
                                                Lit (IntLit (int_of_num 2))],
                                            Con (some («namespace».Short (implode (lit "[]")))) []]],
                                    Con (some («namespace».Short (implode (lit "::"))))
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
                                                  («namespace».Short (implode (lit "Blockop")))))
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "explorerProg"))
                                                      («namespace».Short (implode (lit "Cons_1")))))
                                                  [Lit (IntLit (int_of_num 0))]],
                                            Con (some («namespace».Short (implode (lit "[]")))) []],
                                        Con (some («namespace».Short (implode (lit "[]")))) []]],
                                Con (some («namespace».Short (implode (lit "::"))))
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
                                                  («namespace».Short (implode (lit "Var_3")))))
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "explorerProg"))
                                                      («namespace».Short (implode (lit "None_1")))))
                                                  [],
                                                Lit (IntLit (int_of_num 0))],
                                            Con (some («namespace».Short (implode (lit "[]")))) []]],
                                    Con (some («namespace».Short (implode (lit "[]")))) []]],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "App_1")))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "None_1")))))
                                      [],
                                    Con (some («namespace».Short (implode (lit "None")))) [],
                                    Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "App_1")))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "None_1")))))
                                          [],
                                        Con (some («namespace».Short (implode (lit "None")))) [],
                                        Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "App_1")))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "None_1")))))
                                              [],
                                            Con (some («namespace».Short (implode (lit "None")))) [],
                                            Con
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
                                                      («namespace».Short (implode (lit "Globop")))))
                                                  [Con
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "Global")))))
                                                      [Lit (IntLit (int_of_num 0))]],
                                                Con (some («namespace».Short (implode (lit "[]")))) []],
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "explorerProg"))
                                                      («namespace».Short (implode (lit "Var_3")))))
                                                  [Con
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "None_1")))))
                                                      [],
                                                    Lit (IntLit (int_of_num 2))],
                                                Con (some («namespace».Short (implode (lit "[]")))) []]],
                                        Con (some («namespace».Short (implode (lit "::"))))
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
                                                      («namespace».Short (implode (lit "Blockop")))))
                                                  [Con
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "Cons_1")))))
                                                      [Lit (IntLit (int_of_num 1))]],
                                                Con (some («namespace».Short (implode (lit "[]")))) []],
                                            Con (some («namespace».Short (implode (lit "[]")))) []]],
                                    Con (some («namespace».Short (implode (lit "::"))))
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
                                                      («namespace».Short (implode (lit "Var_3")))))
                                                  [Con
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "None_1")))))
                                                      [],
                                                    Lit (IntLit (int_of_num 0))],
                                                Con (some («namespace».Short (implode (lit "[]")))) []]],
                                        Con (some («namespace».Short (implode (lit "[]")))) []]],
                                Con (some («namespace».Short (implode (lit "[]")))) []]],
                        Con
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
                                  («namespace».Short (implode (lit "Blockop")))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Cons_1")))))
                                  [Lit (IntLit (int_of_num 0))]],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Var_3")))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "None_1")))))
                                      [],
                                    Lit (IntLit (int_of_num 1))],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Var_3")))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "None_1")))))
                                          [],
                                        Lit (IntLit (int_of_num 0))],
                                    Con (some («namespace».Short (implode (lit "[]")))) []]]]]],
                Con
                  (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "If_4")))))
                  [Con
                      (some
                        («namespace».Long (implode (lit "explorerProg"))
                          («namespace».Short (implode (lit "None_1")))))
                      [],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
                      [Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "None_1")))))
                          [],
                        Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Blockop")))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Tagleneq_1")))))
                              [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 2))]],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Var_3")))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "None_1")))))
                                  [],
                                Lit (IntLit (int_of_num 0))],
                            Con (some («namespace».Short (implode (lit "[]")))) []]],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "App_1")))))
                      [Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "None_1")))))
                          [],
                        Con (some («namespace».Short (implode (lit "None")))) [],
                        Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "App_1")))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "None_1")))))
                              [],
                            Con (some («namespace».Short (implode (lit "None")))) [],
                            Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "App_1")))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "None_1")))))
                                  [],
                                Con (some («namespace».Short (implode (lit "None")))) [],
                                Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "App_1")))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "None_1")))))
                                      [],
                                    Con (some («namespace».Short (implode (lit "None")))) [],
                                    Con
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
                                              («namespace».Short (implode (lit "Globop")))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "Global")))))
                                              [Lit (IntLit (int_of_num 0))]],
                                        Con (some («namespace».Short (implode (lit "[]")))) []],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Var_3")))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "None_1")))))
                                              [],
                                            Lit (IntLit (int_of_num 2))],
                                        Con (some («namespace».Short (implode (lit "[]")))) []]],
                                Con (some («namespace».Short (implode (lit "::"))))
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
                                              («namespace».Short (implode (lit "Blockop")))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "Cons_1")))))
                                              [Lit (IntLit (int_of_num 0))]],
                                        Con (some («namespace».Short (implode (lit "[]")))) []],
                                    Con (some («namespace».Short (implode (lit "[]")))) []]],
                            Con (some («namespace».Short (implode (lit "::"))))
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
                                              («namespace».Short (implode (lit "Var_3")))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "None_1")))))
                                              [],
                                            Lit (IntLit (int_of_num 0))],
                                        Con (some («namespace».Short (implode (lit "[]")))) []]],
                                Con (some («namespace».Short (implode (lit "[]")))) []]],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "App_1")))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "None_1")))))
                                  [],
                                Con (some («namespace».Short (implode (lit "None")))) [],
                                Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "App_1")))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "None_1")))))
                                      [],
                                    Con (some («namespace».Short (implode (lit "None")))) [],
                                    Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "App_1")))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "None_1")))))
                                          [],
                                        Con (some («namespace».Short (implode (lit "None")))) [],
                                        Con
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
                                                  («namespace».Short (implode (lit "Globop")))))
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "explorerProg"))
                                                      («namespace».Short (implode (lit "Global")))))
                                                  [Lit (IntLit (int_of_num 0))]],
                                            Con (some («namespace».Short (implode (lit "[]")))) []],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "Var_3")))))
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "explorerProg"))
                                                      («namespace».Short (implode (lit "None_1")))))
                                                  [],
                                                Lit (IntLit (int_of_num 2))],
                                            Con (some («namespace».Short (implode (lit "[]")))) []]],
                                    Con (some («namespace».Short (implode (lit "::"))))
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
                                                  («namespace».Short (implode (lit "Blockop")))))
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "explorerProg"))
                                                      («namespace».Short (implode (lit "Cons_1")))))
                                                  [Lit (IntLit (int_of_num 0))]],
                                            Con (some («namespace».Short (implode (lit "[]")))) []],
                                        Con (some («namespace».Short (implode (lit "[]")))) []]],
                                Con (some («namespace».Short (implode (lit "::"))))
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
                                                  («namespace».Short (implode (lit "Var_3")))))
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "explorerProg"))
                                                      («namespace».Short (implode (lit "None_1")))))
                                                  [],
                                                Lit (IntLit (int_of_num 0))],
                                            Con (some («namespace».Short (implode (lit "[]")))) []]],
                                    Con (some («namespace».Short (implode (lit "[]")))) []]],
                            Con (some («namespace».Short (implode (lit "[]")))) []]],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "If_4")))))
                      [Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "None_1")))))
                          [],
                        Con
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
                                  («namespace».Short (implode (lit "Blockop")))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Tagleneq_1")))))
                                  [Lit (IntLit (int_of_num 1)), Lit (IntLit (int_of_num 1))]],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Var_3")))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "None_1")))))
                                      [],
                                    Lit (IntLit (int_of_num 0))],
                                Con (some («namespace».Short (implode (lit "[]")))) []]],
                        Con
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
                                      («namespace».Short (implode (lit "Var_3")))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "None_1")))))
                                      [],
                                    Lit (IntLit (int_of_num 0))],
                                Con (some («namespace».Short (implode (lit "[]")))) []]],
                        Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "If_4")))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "None_1")))))
                              [],
                            Con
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
                                      («namespace».Short (implode (lit "Blockop")))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Tagleneq_1")))))
                                      [Lit (IntLit (int_of_num 2)), Lit (IntLit (int_of_num 1))]],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Var_3")))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "None_1")))))
                                          [],
                                        Lit (IntLit (int_of_num 0))],
                                    Con (some («namespace».Short (implode (lit "[]")))) []]],
                            Con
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
                                      («namespace».Short (implode (lit "Globop")))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Global")))))
                                      [Lit (IntLit (int_of_num 0))]],
                                Con (some («namespace».Short (implode (lit "::"))))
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
                                                  («namespace».Short (implode (lit "Var_3")))))
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "explorerProg"))
                                                      («namespace».Short (implode (lit "None_1")))))
                                                  [],
                                                Lit (IntLit (int_of_num 0))],
                                            Con (some («namespace».Short (implode (lit "[]")))) []]],
                                    Con (some («namespace».Short (implode (lit "[]")))) []]],
                            Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "If_4")))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "None_1")))))
                                  [],
                                Con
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
                                          («namespace».Short (implode (lit "Blockop")))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Tagleneq_1")))))
                                          [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 1))]],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Var_3")))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "None_1")))))
                                              [],
                                            Lit (IntLit (int_of_num 0))],
                                        Con (some («namespace».Short (implode (lit "[]")))) []]],
                                Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Letrec_1")))))
                                  [Con (some («namespace».Short (implode (lit "[]")))) [],
                                    Con (some («namespace».Short (implode (lit "None")))) [],
                                    Con (some («namespace».Short (implode (lit "None")))) [],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Con none
                                          [Lit (IntLit (int_of_num 1)),
                                            Con
                                              (some
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "Fn")))))
                                              [Lit (StrLit (implode [])),
                                                Con (some («namespace».Short (implode (lit "None")))) [],
                                                Con (some («namespace».Short (implode (lit "None")))) [],
                                                Lit (IntLit (int_of_num 1)),
                                                Ident
                                                  («namespace».Short (implode (lit "clos_interp_clos_interp_el")))]],
                                        Con (some («namespace».Short (implode (lit "[]")))) []],
                                    Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "App_1")))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "None_1")))))
                                          [],
                                        Con (some («namespace».Short (implode (lit "None")))) [],
                                        Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "App_1")))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "None_1")))))
                                              [],
                                            Con (some («namespace».Short (implode (lit "None")))) [],
                                            Con
                                              (some
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "Var_3")))))
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "explorerProg"))
                                                      («namespace».Short (implode (lit "None_1")))))
                                                  [],
                                                Lit (IntLit (int_of_num 0))],
                                            Con (some («namespace».Short (implode (lit "::"))))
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
                                                              («namespace».Short (implode (lit "Var_3")))))
                                                          [Con
                                                              (some
                                                                («namespace».Long (implode (lit "explorerProg"))
                                                                  («namespace».Short (implode (lit "None_1")))))
                                                              [],
                                                            Lit (IntLit (int_of_num 1))],
                                                        Con (some («namespace».Short (implode (lit "[]")))) []]],
                                                Con (some («namespace».Short (implode (lit "[]")))) []]],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "Var_3")))))
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "explorerProg"))
                                                      («namespace».Short (implode (lit "None_1")))))
                                                  [],
                                                Lit (IntLit (int_of_num 3))],
                                            Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "If_4")))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "None_1")))))
                                      [],
                                    Con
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
                                              («namespace».Short (implode (lit "Blockop")))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "Tagleneq_1")))))
                                              [Lit (IntLit (int_of_num 1)), Lit (IntLit (int_of_num 2))]],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "Var_3")))))
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "explorerProg"))
                                                      («namespace».Short (implode (lit "None_1")))))
                                                  [],
                                                Lit (IntLit (int_of_num 0))],
                                            Con (some («namespace».Short (implode (lit "[]")))) []]],
                                    Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Let_3")))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "None_1")))))
                                          [],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "App_1")))))
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "explorerProg"))
                                                      («namespace».Short (implode (lit "None_1")))))
                                                  [],
                                                Con (some («namespace».Short (implode (lit "None")))) [],
                                                Con
                                                  (some
                                                    («namespace».Long (implode (lit "explorerProg"))
                                                      («namespace».Short (implode (lit "App_1")))))
                                                  [Con
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "None_1")))))
                                                      [],
                                                    Con (some («namespace».Short (implode (lit "None")))) [],
                                                    Con
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "App_1")))))
                                                      [Con
                                                          (some
                                                            («namespace».Long (implode (lit "explorerProg"))
                                                              («namespace».Short (implode (lit "None_1")))))
                                                          [],
                                                        Con (some («namespace».Short (implode (lit "None")))) [],
                                                        Con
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
                                                                  («namespace».Short (implode (lit "Globop")))))
                                                              [Con
                                                                  (some
                                                                    («namespace».Long (implode (lit "explorerProg"))
                                                                      («namespace».Short (implode (lit "Global")))))
                                                                  [Lit (IntLit (int_of_num 0))]],
                                                            Con (some («namespace».Short (implode (lit "[]")))) []],
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [Con
                                                              (some
                                                                («namespace».Long (implode (lit "explorerProg"))
                                                                  («namespace».Short (implode (lit "Var_3")))))
                                                              [Con
                                                                  (some
                                                                    («namespace».Long (implode (lit "explorerProg"))
                                                                      («namespace».Short (implode (lit "None_1")))))
                                                                  [],
                                                                Lit (IntLit (int_of_num 2))],
                                                            Con (some («namespace».Short (implode (lit "[]")))) []]],
                                                    Con (some («namespace».Short (implode (lit "::"))))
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
                                                                  («namespace».Short (implode (lit "Blockop")))))
                                                              [Con
                                                                  (some
                                                                    («namespace».Long (implode (lit "explorerProg"))
                                                                      («namespace».Short (implode (lit "Cons_1")))))
                                                                  [Lit (IntLit (int_of_num 1))]],
                                                            Con (some («namespace».Short (implode (lit "[]")))) []],
                                                        Con (some («namespace».Short (implode (lit "[]")))) []]],
                                                Con (some («namespace».Short (implode (lit "::"))))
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
                                                                  («namespace».Short (implode (lit "Var_3")))))
                                                              [Con
                                                                  (some
                                                                    («namespace».Long (implode (lit "explorerProg"))
                                                                      («namespace».Short (implode (lit "None_1")))))
                                                                  [],
                                                                Lit (IntLit (int_of_num 0))],
                                                            Con (some («namespace».Short (implode (lit "[]")))) []]],
                                                    Con (some («namespace».Short (implode (lit "[]")))) []]],
                                            Con (some («namespace».Short (implode (lit "[]")))) []],
                                        Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "App_1")))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "None_1")))))
                                              [],
                                            Con (some («namespace».Short (implode (lit "None")))) [],
                                            Con
                                              (some
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "App_1")))))
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "explorerProg"))
                                                      («namespace».Short (implode (lit "None_1")))))
                                                  [],
                                                Con (some («namespace».Short (implode (lit "None")))) [],
                                                Con
                                                  (some
                                                    («namespace».Long (implode (lit "explorerProg"))
                                                      («namespace».Short (implode (lit "App_1")))))
                                                  [Con
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "None_1")))))
                                                      [],
                                                    Con (some («namespace».Short (implode (lit "None")))) [],
                                                    Con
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
                                                              («namespace».Short (implode (lit "Globop")))))
                                                          [Con
                                                              (some
                                                                («namespace».Long (implode (lit "explorerProg"))
                                                                  («namespace».Short (implode (lit "Global")))))
                                                              [Lit (IntLit (int_of_num 0))]],
                                                        Con (some («namespace».Short (implode (lit "[]")))) []],
                                                    Con (some («namespace».Short (implode (lit "::"))))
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
                                                                  («namespace».Short (implode (lit "Blockop")))))
                                                              [Con
                                                                  (some
                                                                    («namespace».Long (implode (lit "explorerProg"))
                                                                      («namespace».Short
                                                                        (implode (lit "Listappend")))))
                                                                  []],
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [Con
                                                                  (some
                                                                    («namespace».Long (implode (lit "explorerProg"))
                                                                      («namespace».Short (implode (lit "Var_3")))))
                                                                  [Con
                                                                      (some
                                                                        («namespace».Long
                                                                          (implode (lit "explorerProg"))
                                                                          («namespace».Short
                                                                            (implode (lit "None_1")))))
                                                                      [],
                                                                    Lit (IntLit (int_of_num 3))],
                                                                Con (some («namespace».Short (implode (lit "::"))))
                                                                  [Con
                                                                      (some
                                                                        («namespace».Long
                                                                          (implode (lit "explorerProg"))
                                                                          («namespace».Short
                                                                            (implode (lit "Var_3")))))
                                                                      [Con
                                                                          (some
                                                                            («namespace».Long
                                                                              (implode (lit "explorerProg"))
                                                                              («namespace».Short
                                                                                (implode (lit "None_1")))))
                                                                          [],
                                                                        Lit (IntLit (int_of_num 0))],
                                                                    Con
                                                                      (some («namespace».Short (implode (lit "[]"))))
                                                                      []]]],
                                                        Con (some («namespace».Short (implode (lit "[]")))) []]],
                                                Con (some («namespace».Short (implode (lit "::"))))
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
                                                              («namespace».Short (implode (lit "Blockop")))))
                                                          [Con
                                                              (some
                                                                («namespace».Long (implode (lit "explorerProg"))
                                                                  («namespace».Short (implode (lit "Cons_1")))))
                                                              [Lit (IntLit (int_of_num 0))]],
                                                        Con (some («namespace».Short (implode (lit "[]")))) []],
                                                    Con (some («namespace».Short (implode (lit "[]")))) []]],
                                            Con (some («namespace».Short (implode (lit "::"))))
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
                                                              («namespace».Short (implode (lit "Var_3")))))
                                                          [Con
                                                              (some
                                                                («namespace».Long (implode (lit "explorerProg"))
                                                                  («namespace».Short (implode (lit "None_1")))))
                                                              [],
                                                            Lit (IntLit (int_of_num 1))],
                                                        Con (some («namespace».Short (implode (lit "[]")))) []]],
                                                Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                    Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "If_4")))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "None_1")))))
                                          [],
                                        Con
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
                                                  («namespace».Short (implode (lit "Blockop")))))
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "explorerProg"))
                                                      («namespace».Short (implode (lit "Tagleneq_1")))))
                                                  [Lit (IntLit (int_of_num 2)), Lit (IntLit (int_of_num 2))]],
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "explorerProg"))
                                                      («namespace».Short (implode (lit "Var_3")))))
                                                  [Con
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "None_1")))))
                                                      [],
                                                    Lit (IntLit (int_of_num 0))],
                                                Con (some («namespace».Short (implode (lit "[]")))) []]],
                                        Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Handle_2")))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "None_1")))))
                                              [],
                                            Con
                                              (some
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "App_1")))))
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "explorerProg"))
                                                      («namespace».Short (implode (lit "None_1")))))
                                                  [],
                                                Con (some («namespace».Short (implode (lit "None")))) [],
                                                Con
                                                  (some
                                                    («namespace».Long (implode (lit "explorerProg"))
                                                      («namespace».Short (implode (lit "App_1")))))
                                                  [Con
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "None_1")))))
                                                      [],
                                                    Con (some («namespace».Short (implode (lit "None")))) [],
                                                    Con
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "App_1")))))
                                                      [Con
                                                          (some
                                                            («namespace».Long (implode (lit "explorerProg"))
                                                              («namespace».Short (implode (lit "None_1")))))
                                                          [],
                                                        Con (some («namespace».Short (implode (lit "None")))) [],
                                                        Con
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
                                                                  («namespace».Short (implode (lit "Globop")))))
                                                              [Con
                                                                  (some
                                                                    («namespace».Long (implode (lit "explorerProg"))
                                                                      («namespace».Short (implode (lit "Global")))))
                                                                  [Lit (IntLit (int_of_num 0))]],
                                                            Con (some («namespace».Short (implode (lit "[]")))) []],
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [Con
                                                              (some
                                                                («namespace».Long (implode (lit "explorerProg"))
                                                                  («namespace».Short (implode (lit "Var_3")))))
                                                              [Con
                                                                  (some
                                                                    («namespace».Long (implode (lit "explorerProg"))
                                                                      («namespace».Short (implode (lit "None_1")))))
                                                                  [],
                                                                Lit (IntLit (int_of_num 2))],
                                                            Con (some («namespace».Short (implode (lit "[]")))) []]],
                                                    Con (some («namespace».Short (implode (lit "::"))))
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
                                                                  («namespace».Short (implode (lit "Blockop")))))
                                                              [Con
                                                                  (some
                                                                    («namespace».Long (implode (lit "explorerProg"))
                                                                      («namespace».Short (implode (lit "Cons_1")))))
                                                                  [Lit (IntLit (int_of_num 0))]],
                                                            Con (some («namespace».Short (implode (lit "[]")))) []],
                                                        Con (some («namespace».Short (implode (lit "[]")))) []]],
                                                Con (some («namespace».Short (implode (lit "::"))))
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
                                                                  («namespace».Short (implode (lit "Var_3")))))
                                                              [Con
                                                                  (some
                                                                    («namespace».Long (implode (lit "explorerProg"))
                                                                      («namespace».Short (implode (lit "None_1")))))
                                                                  [],
                                                                Lit (IntLit (int_of_num 0))],
                                                            Con (some («namespace».Short (implode (lit "[]")))) []]],
                                                    Con (some («namespace».Short (implode (lit "[]")))) []]],
                                            Con
                                              (some
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "App_1")))))
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "explorerProg"))
                                                      («namespace».Short (implode (lit "None_1")))))
                                                  [],
                                                Con (some («namespace».Short (implode (lit "None")))) [],
                                                Con
                                                  (some
                                                    («namespace».Long (implode (lit "explorerProg"))
                                                      («namespace».Short (implode (lit "App_1")))))
                                                  [Con
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "None_1")))))
                                                      [],
                                                    Con (some («namespace».Short (implode (lit "None")))) [],
                                                    Con
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "App_1")))))
                                                      [Con
                                                          (some
                                                            («namespace».Long (implode (lit "explorerProg"))
                                                              («namespace».Short (implode (lit "None_1")))))
                                                          [],
                                                        Con (some («namespace».Short (implode (lit "None")))) [],
                                                        Con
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
                                                                  («namespace».Short (implode (lit "Globop")))))
                                                              [Con
                                                                  (some
                                                                    («namespace».Long (implode (lit "explorerProg"))
                                                                      («namespace».Short (implode (lit "Global")))))
                                                                  [Lit (IntLit (int_of_num 0))]],
                                                            Con (some («namespace».Short (implode (lit "[]")))) []],
                                                        Con (some («namespace».Short (implode (lit "::"))))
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
                                                                      («namespace».Short (implode (lit "Blockop")))))
                                                                  [Con
                                                                      (some
                                                                        («namespace».Long
                                                                          (implode (lit "explorerProg"))
                                                                          («namespace».Short
                                                                            (implode (lit "Cons_1")))))
                                                                      [Lit (IntLit (int_of_num 0))]],
                                                                Con (some («namespace».Short (implode (lit "::"))))
                                                                  [Con
                                                                      (some
                                                                        («namespace».Long
                                                                          (implode (lit "explorerProg"))
                                                                          («namespace».Short
                                                                            (implode (lit "Var_3")))))
                                                                      [Con
                                                                          (some
                                                                            («namespace».Long
                                                                              (implode (lit "explorerProg"))
                                                                              («namespace».Short
                                                                                (implode (lit "None_1")))))
                                                                          [],
                                                                        Lit (IntLit (int_of_num 3))],
                                                                    Con
                                                                      (some («namespace».Short (implode (lit "::"))))
                                                                      [Con
                                                                          (some
                                                                            («namespace».Long
                                                                              (implode (lit "explorerProg"))
                                                                              («namespace».Short
                                                                                (implode (lit "Var_3")))))
                                                                          [Con
                                                                              (some
                                                                                («namespace».Long
                                                                                  (implode (lit "explorerProg"))
                                                                                  («namespace».Short
                                                                                    (implode (lit "None_1")))))
                                                                              [],
                                                                            Lit (IntLit (int_of_num 0))],
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "[]"))))
                                                                          []]]],
                                                            Con (some («namespace».Short (implode (lit "[]")))) []]],
                                                    Con (some («namespace».Short (implode (lit "::"))))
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
                                                                  («namespace».Short (implode (lit "Blockop")))))
                                                              [Con
                                                                  (some
                                                                    («namespace».Long (implode (lit "explorerProg"))
                                                                      («namespace».Short (implode (lit "Cons_1")))))
                                                                  [Lit (IntLit (int_of_num 0))]],
                                                            Con (some («namespace».Short (implode (lit "[]")))) []],
                                                        Con (some («namespace».Short (implode (lit "[]")))) []]],
                                                Con (some («namespace».Short (implode (lit "::"))))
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
                                                                  («namespace».Short (implode (lit "Var_3")))))
                                                              [Con
                                                                  (some
                                                                    («namespace».Long (implode (lit "explorerProg"))
                                                                      («namespace».Short (implode (lit "None_1")))))
                                                                  [],
                                                                Lit (IntLit (int_of_num 1))],
                                                            Con (some («namespace».Short (implode (lit "[]")))) []]],
                                                    Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                        Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "If_4")))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "None_1")))))
                                              [],
                                            Con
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
                                                      («namespace».Short (implode (lit "Blockop")))))
                                                  [Con
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "Tagleneq_1")))))
                                                      [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 3))]],
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Con
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "Var_3")))))
                                                      [Con
                                                          (some
                                                            («namespace».Long (implode (lit "explorerProg"))
                                                              («namespace».Short (implode (lit "None_1")))))
                                                          [],
                                                        Lit (IntLit (int_of_num 0))],
                                                    Con (some («namespace».Short (implode (lit "[]")))) []]],
                                            Con
                                              (some
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "If_4")))))
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "explorerProg"))
                                                      («namespace».Short (implode (lit "None_1")))))
                                                  [],
                                                Con
                                                  (some
                                                    («namespace».Long (implode (lit "explorerProg"))
                                                      («namespace».Short (implode (lit "App_1")))))
                                                  [Con
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "None_1")))))
                                                      [],
                                                    Con (some («namespace».Short (implode (lit "None")))) [],
                                                    Con
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "App_1")))))
                                                      [Con
                                                          (some
                                                            («namespace».Long (implode (lit "explorerProg"))
                                                              («namespace».Short (implode (lit "None_1")))))
                                                          [],
                                                        Con (some («namespace».Short (implode (lit "None")))) [],
                                                        Con
                                                          (some
                                                            («namespace».Long (implode (lit "explorerProg"))
                                                              («namespace».Short (implode (lit "App_1")))))
                                                          [Con
                                                              (some
                                                                («namespace».Long (implode (lit "explorerProg"))
                                                                  («namespace».Short (implode (lit "None_1")))))
                                                              [],
                                                            Con (some («namespace».Short (implode (lit "None")))) [],
                                                            Con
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
                                                                      («namespace».Short (implode (lit "Globop")))))
                                                                  [Con
                                                                      (some
                                                                        («namespace».Long
                                                                          (implode (lit "explorerProg"))
                                                                          («namespace».Short
                                                                            (implode (lit "Global")))))
                                                                      [Lit (IntLit (int_of_num 0))]],
                                                                Con (some («namespace».Short (implode (lit "[]"))))
                                                                  []],
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [Con
                                                                  (some
                                                                    («namespace».Long (implode (lit "explorerProg"))
                                                                      («namespace».Short (implode (lit "Var_3")))))
                                                                  [Con
                                                                      (some
                                                                        («namespace».Long
                                                                          (implode (lit "explorerProg"))
                                                                          («namespace».Short
                                                                            (implode (lit "None_1")))))
                                                                      [],
                                                                    Lit (IntLit (int_of_num 2))],
                                                                Con (some («namespace».Short (implode (lit "[]"))))
                                                                  []]],
                                                        Con (some («namespace».Short (implode (lit "::"))))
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
                                                                      («namespace».Short (implode (lit "Blockop")))))
                                                                  [Con
                                                                      (some
                                                                        («namespace».Long
                                                                          (implode (lit "explorerProg"))
                                                                          («namespace».Short
                                                                            (implode (lit "Cons_1")))))
                                                                      [Lit (IntLit (int_of_num 0))]],
                                                                Con (some («namespace».Short (implode (lit "[]"))))
                                                                  []],
                                                            Con (some («namespace».Short (implode (lit "[]")))) []]],
                                                    Con (some («namespace».Short (implode (lit "::"))))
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
                                                                      («namespace».Short (implode (lit "Var_3")))))
                                                                  [Con
                                                                      (some
                                                                        («namespace».Long
                                                                          (implode (lit "explorerProg"))
                                                                          («namespace».Short
                                                                            (implode (lit "None_1")))))
                                                                      [],
                                                                    Lit (IntLit (int_of_num 0))],
                                                                Con (some («namespace».Short (implode (lit "[]"))))
                                                                  []]],
                                                        Con (some («namespace».Short (implode (lit "[]")))) []]],
                                                Con
                                                  (some
                                                    («namespace».Long (implode (lit "explorerProg"))
                                                      («namespace».Short (implode (lit "App_1")))))
                                                  [Con
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "None_1")))))
                                                      [],
                                                    Con (some («namespace».Short (implode (lit "None")))) [],
                                                    Con
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "App_1")))))
                                                      [Con
                                                          (some
                                                            («namespace».Long (implode (lit "explorerProg"))
                                                              («namespace».Short (implode (lit "None_1")))))
                                                          [],
                                                        Con (some («namespace».Short (implode (lit "None")))) [],
                                                        Con
                                                          (some
                                                            («namespace».Long (implode (lit "explorerProg"))
                                                              («namespace».Short (implode (lit "App_1")))))
                                                          [Con
                                                              (some
                                                                («namespace».Long (implode (lit "explorerProg"))
                                                                  («namespace».Short (implode (lit "None_1")))))
                                                              [],
                                                            Con (some («namespace».Short (implode (lit "None")))) [],
                                                            Con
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
                                                                      («namespace».Short (implode (lit "Globop")))))
                                                                  [Con
                                                                      (some
                                                                        («namespace».Long
                                                                          (implode (lit "explorerProg"))
                                                                          («namespace».Short
                                                                            (implode (lit "Global")))))
                                                                      [Lit (IntLit (int_of_num 0))]],
                                                                Con (some («namespace».Short (implode (lit "[]"))))
                                                                  []],
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [Con
                                                                  (some
                                                                    («namespace».Long (implode (lit "explorerProg"))
                                                                      («namespace».Short (implode (lit "Var_3")))))
                                                                  [Con
                                                                      (some
                                                                        («namespace».Long
                                                                          (implode (lit "explorerProg"))
                                                                          («namespace».Short
                                                                            (implode (lit "None_1")))))
                                                                      [],
                                                                    Lit (IntLit (int_of_num 2))],
                                                                Con (some («namespace».Short (implode (lit "[]"))))
                                                                  []]],
                                                        Con (some («namespace».Short (implode (lit "::"))))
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
                                                                      («namespace».Short (implode (lit "Blockop")))))
                                                                  [Con
                                                                      (some
                                                                        («namespace».Long
                                                                          (implode (lit "explorerProg"))
                                                                          («namespace».Short
                                                                            (implode (lit "Cons_1")))))
                                                                      [Lit (IntLit (int_of_num 0))]],
                                                                Con (some («namespace».Short (implode (lit "[]"))))
                                                                  []],
                                                            Con (some («namespace».Short (implode (lit "[]")))) []]],
                                                    Con (some («namespace».Short (implode (lit "::"))))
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
                                                                      («namespace».Short (implode (lit "Var_3")))))
                                                                  [Con
                                                                      (some
                                                                        («namespace».Long
                                                                          (implode (lit "explorerProg"))
                                                                          («namespace».Short
                                                                            (implode (lit "None_1")))))
                                                                      [],
                                                                    Lit (IntLit (int_of_num 0))],
                                                                Con (some («namespace».Short (implode (lit "[]"))))
                                                                  []]],
                                                        Con (some («namespace».Short (implode (lit "[]")))) []]],
                                                Con
                                                  (some
                                                    («namespace».Long (implode (lit "explorerProg"))
                                                      («namespace».Short (implode (lit "App_1")))))
                                                  [Con
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "None_1")))))
                                                      [],
                                                    Con (some («namespace».Short (implode (lit "None")))) [],
                                                    Con
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "App_1")))))
                                                      [Con
                                                          (some
                                                            («namespace».Long (implode (lit "explorerProg"))
                                                              («namespace».Short (implode (lit "None_1")))))
                                                          [],
                                                        Con (some («namespace».Short (implode (lit "None")))) [],
                                                        Con
                                                          (some
                                                            («namespace».Long (implode (lit "explorerProg"))
                                                              («namespace».Short (implode (lit "App_1")))))
                                                          [Con
                                                              (some
                                                                («namespace».Long (implode (lit "explorerProg"))
                                                                  («namespace».Short (implode (lit "None_1")))))
                                                              [],
                                                            Con (some («namespace».Short (implode (lit "None")))) [],
                                                            Con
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
                                                                      («namespace».Short (implode (lit "Globop")))))
                                                                  [Con
                                                                      (some
                                                                        («namespace».Long
                                                                          (implode (lit "explorerProg"))
                                                                          («namespace».Short
                                                                            (implode (lit "Global")))))
                                                                      [Lit (IntLit (int_of_num 0))]],
                                                                Con (some («namespace».Short (implode (lit "[]"))))
                                                                  []],
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [Con
                                                                  (some
                                                                    («namespace».Long (implode (lit "explorerProg"))
                                                                      («namespace».Short (implode (lit "Var_3")))))
                                                                  [Con
                                                                      (some
                                                                        («namespace».Long
                                                                          (implode (lit "explorerProg"))
                                                                          («namespace».Short
                                                                            (implode (lit "None_1")))))
                                                                      [],
                                                                    Lit (IntLit (int_of_num 2))],
                                                                Con (some («namespace».Short (implode (lit "[]"))))
                                                                  []]],
                                                        Con (some («namespace».Short (implode (lit "::"))))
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
                                                                      («namespace».Short (implode (lit "Blockop")))))
                                                                  [Con
                                                                      (some
                                                                        («namespace».Long
                                                                          (implode (lit "explorerProg"))
                                                                          («namespace».Short
                                                                            (implode (lit "Cons_1")))))
                                                                      [Lit (IntLit (int_of_num 0))]],
                                                                Con (some («namespace».Short (implode (lit "[]"))))
                                                                  []],
                                                            Con (some («namespace».Short (implode (lit "[]")))) []]],
                                                    Con (some («namespace».Short (implode (lit "::"))))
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
                                                                      («namespace».Short (implode (lit "Var_3")))))
                                                                  [Con
                                                                      (some
                                                                        («namespace».Long
                                                                          (implode (lit "explorerProg"))
                                                                          («namespace».Short
                                                                            (implode (lit "None_1")))))
                                                                      [],
                                                                    Lit (IntLit (int_of_num 0))],
                                                                Con (some («namespace».Short (implode (lit "[]"))))
                                                                  []]],
                                                        Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                            Con
                                              (some
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "If_4")))))
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "explorerProg"))
                                                      («namespace».Short (implode (lit "None_1")))))
                                                  [],
                                                Con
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
                                                          («namespace».Short (implode (lit "Blockop")))))
                                                      [Con
                                                          (some
                                                            («namespace».Long (implode (lit "explorerProg"))
                                                              («namespace».Short (implode (lit "Tagleneq_1")))))
                                                          [Lit (IntLit (int_of_num 3)), Lit (IntLit (int_of_num 1))]],
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Con
                                                          (some
                                                            («namespace».Long (implode (lit "explorerProg"))
                                                              («namespace».Short (implode (lit "Var_3")))))
                                                          [Con
                                                              (some
                                                                («namespace».Long (implode (lit "explorerProg"))
                                                                  («namespace».Short (implode (lit "None_1")))))
                                                              [],
                                                            Lit (IntLit (int_of_num 0))],
                                                        Con (some («namespace».Short (implode (lit "[]")))) []]],
                                                Con
                                                  (some
                                                    («namespace».Long (implode (lit "explorerProg"))
                                                      («namespace».Short (implode (lit "Raise_4")))))
                                                  [Con
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "None_1")))))
                                                      [],
                                                    Con
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "App_1")))))
                                                      [Con
                                                          (some
                                                            («namespace».Long (implode (lit "explorerProg"))
                                                              («namespace».Short (implode (lit "None_1")))))
                                                          [],
                                                        Con (some («namespace».Short (implode (lit "None")))) [],
                                                        Con
                                                          (some
                                                            («namespace».Long (implode (lit "explorerProg"))
                                                              («namespace».Short (implode (lit "App_1")))))
                                                          [Con
                                                              (some
                                                                («namespace».Long (implode (lit "explorerProg"))
                                                                  («namespace».Short (implode (lit "None_1")))))
                                                              [],
                                                            Con (some («namespace».Short (implode (lit "None")))) [],
                                                            Con
                                                              (some
                                                                («namespace».Long (implode (lit "explorerProg"))
                                                                  («namespace».Short (implode (lit "App_1")))))
                                                              [Con
                                                                  (some
                                                                    («namespace».Long (implode (lit "explorerProg"))
                                                                      («namespace».Short (implode (lit "None_1")))))
                                                                  [],
                                                                Con (some («namespace».Short (implode (lit "None"))))
                                                                  [],
                                                                Con
                                                                  (some
                                                                    («namespace».Long (implode (lit "explorerProg"))
                                                                      («namespace».Short (implode (lit "Op_2")))))
                                                                  [Con
                                                                      (some
                                                                        («namespace».Long
                                                                          (implode (lit "explorerProg"))
                                                                          («namespace».Short
                                                                            (implode (lit "None_1")))))
                                                                      [],
                                                                    Con
                                                                      (some
                                                                        («namespace».Long
                                                                          (implode (lit "explorerProg"))
                                                                          («namespace».Short
                                                                            (implode (lit "Globop")))))
                                                                      [Con
                                                                          (some
                                                                            («namespace».Long
                                                                              (implode (lit "explorerProg"))
                                                                              («namespace».Short
                                                                                (implode (lit "Global")))))
                                                                          [Lit (IntLit (int_of_num 0))]],
                                                                    Con
                                                                      (some («namespace».Short (implode (lit "[]"))))
                                                                      []],
                                                                Con (some («namespace».Short (implode (lit "::"))))
                                                                  [Con
                                                                      (some
                                                                        («namespace».Long
                                                                          (implode (lit "explorerProg"))
                                                                          («namespace».Short
                                                                            (implode (lit "Var_3")))))
                                                                      [Con
                                                                          (some
                                                                            («namespace».Long
                                                                              (implode (lit "explorerProg"))
                                                                              («namespace».Short
                                                                                (implode (lit "None_1")))))
                                                                          [],
                                                                        Lit (IntLit (int_of_num 2))],
                                                                    Con
                                                                      (some («namespace».Short (implode (lit "[]"))))
                                                                      []]],
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [Con
                                                                  (some
                                                                    («namespace».Long (implode (lit "explorerProg"))
                                                                      («namespace».Short (implode (lit "Op_2")))))
                                                                  [Con
                                                                      (some
                                                                        («namespace».Long
                                                                          (implode (lit "explorerProg"))
                                                                          («namespace».Short
                                                                            (implode (lit "None_1")))))
                                                                      [],
                                                                    Con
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
                                                                          [Lit (IntLit (int_of_num 0))]],
                                                                    Con
                                                                      (some («namespace».Short (implode (lit "[]"))))
                                                                      []],
                                                                Con (some («namespace».Short (implode (lit "[]"))))
                                                                  []]],
                                                        Con (some («namespace».Short (implode (lit "::"))))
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
                                                                      («namespace».Short (implode (lit "Blockop")))))
                                                                  [Con
                                                                      (some
                                                                        («namespace».Long
                                                                          (implode (lit "explorerProg"))
                                                                          («namespace».Short
                                                                            (implode (lit "Elemat")))))
                                                                      [Lit (IntLit (int_of_num 0))]],
                                                                Con (some («namespace».Short (implode (lit "::"))))
                                                                  [Con
                                                                      (some
                                                                        («namespace».Long
                                                                          (implode (lit "explorerProg"))
                                                                          («namespace».Short
                                                                            (implode (lit "Var_3")))))
                                                                      [Con
                                                                          (some
                                                                            («namespace».Long
                                                                              (implode (lit "explorerProg"))
                                                                              («namespace».Short
                                                                                (implode (lit "None_1")))))
                                                                          [],
                                                                        Lit (IntLit (int_of_num 0))],
                                                                    Con
                                                                      (some («namespace».Short (implode (lit "[]"))))
                                                                      []]],
                                                            Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                                Con
                                                  (some
                                                    («namespace».Long (implode (lit "explorerProg"))
                                                      («namespace».Short (implode (lit "If_4")))))
                                                  [Con
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "None_1")))))
                                                      [],
                                                    Con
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
                                                              («namespace».Short (implode (lit "Blockop")))))
                                                          [Con
                                                              (some
                                                                («namespace».Long (implode (lit "explorerProg"))
                                                                  («namespace».Short (implode (lit "Tagleneq_1")))))
                                                              [Lit (IntLit (int_of_num 4)),
                                                                Lit (IntLit (int_of_num 1))]],
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [Con
                                                              (some
                                                                («namespace».Long (implode (lit "explorerProg"))
                                                                  («namespace».Short (implode (lit "Var_3")))))
                                                              [Con
                                                                  (some
                                                                    («namespace».Long (implode (lit "explorerProg"))
                                                                      («namespace».Short (implode (lit "None_1")))))
                                                                  [],
                                                                Lit (IntLit (int_of_num 0))],
                                                            Con (some («namespace».Short (implode (lit "[]")))) []]],
                                                    Con
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "App_1")))))
                                                      [Con
                                                          (some
                                                            («namespace».Long (implode (lit "explorerProg"))
                                                              («namespace».Short (implode (lit "None_1")))))
                                                          [],
                                                        Con (some («namespace».Short (implode (lit "None")))) [],
                                                        Con
                                                          (some
                                                            («namespace».Long (implode (lit "explorerProg"))
                                                              («namespace».Short (implode (lit "App_1")))))
                                                          [Con
                                                              (some
                                                                («namespace».Long (implode (lit "explorerProg"))
                                                                  («namespace».Short (implode (lit "None_1")))))
                                                              [],
                                                            Con (some («namespace».Short (implode (lit "None")))) [],
                                                            Con
                                                              (some
                                                                («namespace».Long (implode (lit "explorerProg"))
                                                                  («namespace».Short (implode (lit "App_1")))))
                                                              [Con
                                                                  (some
                                                                    («namespace».Long (implode (lit "explorerProg"))
                                                                      («namespace».Short (implode (lit "None_1")))))
                                                                  [],
                                                                Con (some («namespace».Short (implode (lit "None"))))
                                                                  [],
                                                                Con
                                                                  (some
                                                                    («namespace».Long (implode (lit "explorerProg"))
                                                                      («namespace».Short (implode (lit "Op_2")))))
                                                                  [Con
                                                                      (some
                                                                        («namespace».Long
                                                                          (implode (lit "explorerProg"))
                                                                          («namespace».Short
                                                                            (implode (lit "None_1")))))
                                                                      [],
                                                                    Con
                                                                      (some
                                                                        («namespace».Long
                                                                          (implode (lit "explorerProg"))
                                                                          («namespace».Short
                                                                            (implode (lit "Globop")))))
                                                                      [Con
                                                                          (some
                                                                            («namespace».Long
                                                                              (implode (lit "explorerProg"))
                                                                              («namespace».Short
                                                                                (implode (lit "Global")))))
                                                                          [Lit (IntLit (int_of_num 0))]],
                                                                    Con
                                                                      (some («namespace».Short (implode (lit "[]"))))
                                                                      []],
                                                                Con (some («namespace».Short (implode (lit "::"))))
                                                                  [Con
                                                                      (some
                                                                        («namespace».Long
                                                                          (implode (lit "explorerProg"))
                                                                          («namespace».Short
                                                                            (implode (lit "Var_3")))))
                                                                      [Con
                                                                          (some
                                                                            («namespace».Long
                                                                              (implode (lit "explorerProg"))
                                                                              («namespace».Short
                                                                                (implode (lit "None_1")))))
                                                                          [],
                                                                        Lit (IntLit (int_of_num 2))],
                                                                    Con
                                                                      (some («namespace».Short (implode (lit "[]"))))
                                                                      []]],
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [Con
                                                                  (some
                                                                    («namespace».Long (implode (lit "explorerProg"))
                                                                      («namespace».Short (implode (lit "Op_2")))))
                                                                  [Con
                                                                      (some
                                                                        («namespace».Long
                                                                          (implode (lit "explorerProg"))
                                                                          («namespace».Short
                                                                            (implode (lit "None_1")))))
                                                                      [],
                                                                    Con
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
                                                                          [Lit (IntLit (int_of_num 0))]],
                                                                    Con
                                                                      (some («namespace».Short (implode (lit "[]"))))
                                                                      []],
                                                                Con (some («namespace».Short (implode (lit "[]"))))
                                                                  []]],
                                                        Con (some («namespace».Short (implode (lit "::"))))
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
                                                                      («namespace».Short (implode (lit "Blockop")))))
                                                                  [Con
                                                                      (some
                                                                        («namespace».Long
                                                                          (implode (lit "explorerProg"))
                                                                          («namespace».Short
                                                                            (implode (lit "Elemat")))))
                                                                      [Lit (IntLit (int_of_num 0))]],
                                                                Con (some («namespace».Short (implode (lit "::"))))
                                                                  [Con
                                                                      (some
                                                                        («namespace».Long
                                                                          (implode (lit "explorerProg"))
                                                                          («namespace».Short
                                                                            (implode (lit "Var_3")))))
                                                                      [Con
                                                                          (some
                                                                            («namespace».Long
                                                                              (implode (lit "explorerProg"))
                                                                              («namespace».Short
                                                                                (implode (lit "None_1")))))
                                                                          [],
                                                                        Lit (IntLit (int_of_num 0))],
                                                                    Con
                                                                      (some («namespace».Short (implode (lit "[]"))))
                                                                      []]],
                                                            Con (some («namespace».Short (implode (lit "[]")))) []]],
                                                    Con
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "Let_3")))))
                                                      [Con
                                                          (some
                                                            («namespace».Long (implode (lit "explorerProg"))
                                                              («namespace».Short (implode (lit "None_1")))))
                                                          [],
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [Con
                                                              (some
                                                                («namespace».Long (implode (lit "explorerProg"))
                                                                  («namespace».Short (implode (lit "App_1")))))
                                                              [Con
                                                                  (some
                                                                    («namespace».Long (implode (lit "explorerProg"))
                                                                      («namespace».Short (implode (lit "None_1")))))
                                                                  [],
                                                                Con (some («namespace».Short (implode (lit "None"))))
                                                                  [],
                                                                Con
                                                                  (some
                                                                    («namespace».Long (implode (lit "explorerProg"))
                                                                      («namespace».Short (implode (lit "App_1")))))
                                                                  [Con
                                                                      (some
                                                                        («namespace».Long
                                                                          (implode (lit "explorerProg"))
                                                                          («namespace».Short
                                                                            (implode (lit "None_1")))))
                                                                      [],
                                                                    Con
                                                                      (some
                                                                        («namespace».Short (implode (lit "None"))))
                                                                      [],
                                                                    Con
                                                                      (some
                                                                        («namespace».Long
                                                                          (implode (lit "explorerProg"))
                                                                          («namespace».Short
                                                                            (implode (lit "App_1")))))
                                                                      [Con
                                                                          (some
                                                                            («namespace».Long
                                                                              (implode (lit "explorerProg"))
                                                                              («namespace».Short
                                                                                (implode (lit "None_1")))))
                                                                          [],
                                                                        Con
                                                                          (some
                                                                            («namespace».Short
                                                                              (implode (lit "None"))))
                                                                          [],
                                                                        Con
                                                                          (some
                                                                            («namespace».Long
                                                                              (implode (lit "explorerProg"))
                                                                              («namespace».Short
                                                                                (implode (lit "Op_2")))))
                                                                          [Con
                                                                              (some
                                                                                («namespace».Long
                                                                                  (implode (lit "explorerProg"))
                                                                                  («namespace».Short
                                                                                    (implode (lit "None_1")))))
                                                                              [],
                                                                            Con
                                                                              (some
                                                                                («namespace».Long
                                                                                  (implode (lit "explorerProg"))
                                                                                  («namespace».Short
                                                                                    (implode (lit "Globop")))))
                                                                              [Con
                                                                                  (some
                                                                                    («namespace».Long
                                                                                      (implode (lit "explorerProg"))
                                                                                      («namespace».Short
                                                                                        (implode (lit "Global")))))
                                                                                  [Lit (IntLit (int_of_num 0))]],
                                                                            Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "[]"))))
                                                                              []],
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "::"))))
                                                                          [Con
                                                                              (some
                                                                                («namespace».Long
                                                                                  (implode (lit "explorerProg"))
                                                                                  («namespace».Short
                                                                                    (implode (lit "Var_3")))))
                                                                              [Con
                                                                                  (some
                                                                                    («namespace».Long
                                                                                      (implode (lit "explorerProg"))
                                                                                      («namespace».Short
                                                                                        (implode (lit "None_1")))))
                                                                                  [],
                                                                                Lit (IntLit (int_of_num 2))],
                                                                            Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "[]"))))
                                                                              []]],
                                                                    Con
                                                                      (some («namespace».Short (implode (lit "::"))))
                                                                      [Con
                                                                          (some
                                                                            («namespace».Long
                                                                              (implode (lit "explorerProg"))
                                                                              («namespace».Short
                                                                                (implode (lit "Op_2")))))
                                                                          [Con
                                                                              (some
                                                                                («namespace».Long
                                                                                  (implode (lit "explorerProg"))
                                                                                  («namespace».Short
                                                                                    (implode (lit "None_1")))))
                                                                              [],
                                                                            Con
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
                                                                                  [Lit (IntLit (int_of_num 1))]],
                                                                            Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "[]"))))
                                                                              []],
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "[]"))))
                                                                          []]],
                                                                Con (some («namespace».Short (implode (lit "::"))))
                                                                  [Con
                                                                      (some
                                                                        («namespace».Long
                                                                          (implode (lit "explorerProg"))
                                                                          («namespace».Short (implode (lit "Op_2")))))
                                                                      [Con
                                                                          (some
                                                                            («namespace».Long
                                                                              (implode (lit "explorerProg"))
                                                                              («namespace».Short
                                                                                (implode (lit "None_1")))))
                                                                          [],
                                                                        Con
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
                                                                                    (implode (lit "Elemat")))))
                                                                              [Lit (IntLit (int_of_num 0))]],
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "::"))))
                                                                          [Con
                                                                              (some
                                                                                («namespace».Long
                                                                                  (implode (lit "explorerProg"))
                                                                                  («namespace».Short
                                                                                    (implode (lit "Var_3")))))
                                                                              [Con
                                                                                  (some
                                                                                    («namespace».Long
                                                                                      (implode (lit "explorerProg"))
                                                                                      («namespace».Short
                                                                                        (implode (lit "None_1")))))
                                                                                  [],
                                                                                Lit (IntLit (int_of_num 0))],
                                                                            Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "[]"))))
                                                                              []]],
                                                                    Con
                                                                      (some («namespace».Short (implode (lit "[]"))))
                                                                      []]],
                                                            Con (some («namespace».Short (implode (lit "[]")))) []],
                                                        Con
                                                          (some
                                                            («namespace».Long (implode (lit "explorerProg"))
                                                              («namespace».Short (implode (lit "Letrec_1")))))
                                                          [Con (some («namespace».Short (implode (lit "[]")))) [],
                                                            Con (some («namespace».Short (implode (lit "None")))) [],
                                                            Con (some («namespace».Short (implode (lit "None")))) [],
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [Con none
                                                                  [Lit (IntLit (int_of_num 1)),
                                                                    Con
                                                                      (some
                                                                        («namespace».Long
                                                                          (implode (lit "explorerProg"))
                                                                          («namespace».Short (implode (lit "Fn")))))
                                                                      [Lit (StrLit (implode [])),
                                                                        Con
                                                                          (some
                                                                            («namespace».Short
                                                                              (implode (lit "None"))))
                                                                          [],
                                                                        Con
                                                                          (some
                                                                            («namespace».Short
                                                                              (implode (lit "None"))))
                                                                          [],
                                                                        Lit (IntLit (int_of_num 1)),
                                                                        Ident
                                                                          («namespace».Short
                                                                            (implode
                                                                              (lit "clos_interp_clos_interp_rev")))]],
                                                                Con (some («namespace».Short (implode (lit "[]"))))
                                                                  []],
                                                            Con
                                                              (some
                                                                («namespace».Long (implode (lit "explorerProg"))
                                                                  («namespace».Short (implode (lit "Let_3")))))
                                                              [Con
                                                                  (some
                                                                    («namespace».Long (implode (lit "explorerProg"))
                                                                      («namespace».Short (implode (lit "None_1")))))
                                                                  [],
                                                                Con (some («namespace».Short (implode (lit "::"))))
                                                                  [Con
                                                                      (some
                                                                        («namespace».Long
                                                                          (implode (lit "explorerProg"))
                                                                          («namespace».Short
                                                                            (implode (lit "App_1")))))
                                                                      [Con
                                                                          (some
                                                                            («namespace».Long
                                                                              (implode (lit "explorerProg"))
                                                                              («namespace».Short
                                                                                (implode (lit "None_1")))))
                                                                          [],
                                                                        Con
                                                                          (some
                                                                            («namespace».Short
                                                                              (implode (lit "None"))))
                                                                          [],
                                                                        Con
                                                                          (some
                                                                            («namespace».Long
                                                                              (implode (lit "explorerProg"))
                                                                              («namespace».Short
                                                                                (implode (lit "App_1")))))
                                                                          [Con
                                                                              (some
                                                                                («namespace».Long
                                                                                  (implode (lit "explorerProg"))
                                                                                  («namespace».Short
                                                                                    (implode (lit "None_1")))))
                                                                              [],
                                                                            Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "None"))))
                                                                              [],
                                                                            Con
                                                                              (some
                                                                                («namespace».Long
                                                                                  (implode (lit "explorerProg"))
                                                                                  («namespace».Short
                                                                                    (implode (lit "Var_3")))))
                                                                              [Con
                                                                                  (some
                                                                                    («namespace».Long
                                                                                      (implode (lit "explorerProg"))
                                                                                      («namespace».Short
                                                                                        (implode (lit "None_1")))))
                                                                                  [],
                                                                                Lit (IntLit (int_of_num 0))],
                                                                            Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "::"))))
                                                                              [Con
                                                                                  (some
                                                                                    («namespace».Long
                                                                                      (implode (lit "explorerProg"))
                                                                                      («namespace».Short
                                                                                        (implode (lit "Var_3")))))
                                                                                  [Con
                                                                                      (some
                                                                                        («namespace».Long
                                                                                          (implode
                                                                                            (lit "explorerProg"))
                                                                                          («namespace».Short
                                                                                            (implode
                                                                                              (lit "None_1")))))
                                                                                      [],
                                                                                    Lit (IntLit (int_of_num 1))],
                                                                                Con
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "[]"))))
                                                                                  []]],
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "::"))))
                                                                          [Con
                                                                              (some
                                                                                («namespace».Long
                                                                                  (implode (lit "explorerProg"))
                                                                                  («namespace».Short
                                                                                    (implode (lit "Op_2")))))
                                                                              [Con
                                                                                  (some
                                                                                    («namespace».Long
                                                                                      (implode (lit "explorerProg"))
                                                                                      («namespace».Short
                                                                                        (implode (lit "None_1")))))
                                                                                  [],
                                                                                Con
                                                                                  (some
                                                                                    («namespace».Long
                                                                                      (implode (lit "explorerProg"))
                                                                                      («namespace».Short
                                                                                        (implode (lit "Blockop")))))
                                                                                  [Con
                                                                                      (some
                                                                                        («namespace».Long
                                                                                          (implode
                                                                                            (lit "explorerProg"))
                                                                                          («namespace».Short
                                                                                            (implode
                                                                                              (lit "Cons_1")))))
                                                                                      [Lit (IntLit (int_of_num 0))]],
                                                                                Con
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "[]"))))
                                                                                  []],
                                                                            Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "[]"))))
                                                                              []]],
                                                                    Con
                                                                      (some («namespace».Short (implode (lit "[]"))))
                                                                      []],
                                                                Con
                                                                  (some
                                                                    («namespace».Long (implode (lit "explorerProg"))
                                                                      («namespace».Short (implode (lit "Let_3")))))
                                                                  [Con
                                                                      (some
                                                                        («namespace».Long
                                                                          (implode (lit "explorerProg"))
                                                                          («namespace».Short
                                                                            (implode (lit "None_1")))))
                                                                      [],
                                                                    Con
                                                                      (some («namespace».Short (implode (lit "::"))))
                                                                      [Con
                                                                          (some
                                                                            («namespace».Long
                                                                              (implode (lit "explorerProg"))
                                                                              («namespace».Short
                                                                                (implode (lit "Var_3")))))
                                                                          [Con
                                                                              (some
                                                                                («namespace».Long
                                                                                  (implode (lit "explorerProg"))
                                                                                  («namespace».Short
                                                                                    (implode (lit "None_1")))))
                                                                              [],
                                                                            Lit (IntLit (int_of_num 3))],
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "[]"))))
                                                                          []],
                                                                    Con
                                                                      (some
                                                                        («namespace».Long
                                                                          (implode (lit "explorerProg"))
                                                                          («namespace».Short (implode (lit "If_4")))))
                                                                      [Con
                                                                          (some
                                                                            («namespace».Long
                                                                              (implode (lit "explorerProg"))
                                                                              («namespace».Short
                                                                                (implode (lit "None_1")))))
                                                                          [],
                                                                        Con
                                                                          (some
                                                                            («namespace».Long
                                                                              (implode (lit "explorerProg"))
                                                                              («namespace».Short
                                                                                (implode (lit "Op_2")))))
                                                                          [Con
                                                                              (some
                                                                                («namespace».Long
                                                                                  (implode (lit "explorerProg"))
                                                                                  («namespace».Short
                                                                                    (implode (lit "None_1")))))
                                                                              [],
                                                                            Con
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
                                                                                        (implode
                                                                                          (lit "Tagleneq_1")))))
                                                                                  [Lit (IntLit (int_of_num 5)),
                                                                                    Lit (IntLit (int_of_num 1))]],
                                                                            Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "::"))))
                                                                              [Con
                                                                                  (some
                                                                                    («namespace».Long
                                                                                      (implode (lit "explorerProg"))
                                                                                      («namespace».Short
                                                                                        (implode (lit "Var_3")))))
                                                                                  [Con
                                                                                      (some
                                                                                        («namespace».Long
                                                                                          (implode
                                                                                            (lit "explorerProg"))
                                                                                          («namespace».Short
                                                                                            (implode
                                                                                              (lit "None_1")))))
                                                                                      [],
                                                                                    Lit (IntLit (int_of_num 0))],
                                                                                Con
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "[]"))))
                                                                                  []]],
                                                                        Con
                                                                          (some
                                                                            («namespace».Long
                                                                              (implode (lit "explorerProg"))
                                                                              («namespace».Short
                                                                                (implode (lit "Op_2")))))
                                                                          [Con
                                                                              (some
                                                                                («namespace».Long
                                                                                  (implode (lit "explorerProg"))
                                                                                  («namespace».Short
                                                                                    (implode (lit "None_1")))))
                                                                              [],
                                                                            Con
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
                                                                                        (implode (lit "Fromlist")))))
                                                                                  [Lit (IntLit (int_of_num 0))]],
                                                                            Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "::"))))
                                                                              [Con
                                                                                  (some
                                                                                    («namespace».Long
                                                                                      (implode (lit "explorerProg"))
                                                                                      («namespace».Short
                                                                                        (implode (lit "Var_3")))))
                                                                                  [Con
                                                                                      (some
                                                                                        («namespace».Long
                                                                                          (implode
                                                                                            (lit "explorerProg"))
                                                                                          («namespace».Short
                                                                                            (implode
                                                                                              (lit "None_1")))))
                                                                                      [],
                                                                                    Lit (IntLit (int_of_num 1))],
                                                                                Con
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "[]"))))
                                                                                  []]],
                                                                        Con
                                                                          (some
                                                                            («namespace».Long
                                                                              (implode (lit "explorerProg"))
                                                                              («namespace».Short
                                                                                (implode (lit "If_4")))))
                                                                          [Con
                                                                              (some
                                                                                («namespace».Long
                                                                                  (implode (lit "explorerProg"))
                                                                                  («namespace».Short
                                                                                    (implode (lit "None_1")))))
                                                                              [],
                                                                            Con
                                                                              (some
                                                                                («namespace».Long
                                                                                  (implode (lit "explorerProg"))
                                                                                  («namespace».Short
                                                                                    (implode (lit "Op_2")))))
                                                                              [Con
                                                                                  (some
                                                                                    («namespace».Long
                                                                                      (implode (lit "explorerProg"))
                                                                                      («namespace».Short
                                                                                        (implode (lit "None_1")))))
                                                                                  [],
                                                                                Con
                                                                                  (some
                                                                                    («namespace».Long
                                                                                      (implode (lit "explorerProg"))
                                                                                      («namespace».Short
                                                                                        (implode (lit "Blockop")))))
                                                                                  [Con
                                                                                      (some
                                                                                        («namespace».Long
                                                                                          (implode
                                                                                            (lit "explorerProg"))
                                                                                          («namespace».Short
                                                                                            (implode
                                                                                              (lit "Tagleneq_1")))))
                                                                                      [Lit (IntLit (int_of_num 6)),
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
                                                                                            (implode (lit "Var_3")))))
                                                                                      [Con
                                                                                          (some
                                                                                            («namespace».Long
                                                                                              (implode
                                                                                                (lit "explorerProg"))
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit "None_1")))))
                                                                                          [],
                                                                                        Lit (IntLit (int_of_num 0))],
                                                                                    Con
                                                                                      (some
                                                                                        («namespace».Short
                                                                                          (implode (lit "[]"))))
                                                                                      []]],
                                                                            Con
                                                                              (some
                                                                                («namespace».Long
                                                                                  (implode (lit "explorerProg"))
                                                                                  («namespace».Short
                                                                                    (implode (lit "Op_2")))))
                                                                              [Con
                                                                                  (some
                                                                                    («namespace».Long
                                                                                      (implode (lit "explorerProg"))
                                                                                      («namespace».Short
                                                                                        (implode (lit "None_1")))))
                                                                                  [],
                                                                                Con
                                                                                  (some
                                                                                    («namespace».Long
                                                                                      (implode (lit "explorerProg"))
                                                                                      («namespace».Short
                                                                                        (implode (lit "Blockop")))))
                                                                                  [Con
                                                                                      (some
                                                                                        («namespace».Long
                                                                                          (implode
                                                                                            (lit "explorerProg"))
                                                                                          («namespace».Short
                                                                                            (implode
                                                                                              (lit "Fromlist")))))
                                                                                      [Lit (IntLit (int_of_num 1))]],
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
                                                                                            (implode (lit "Var_3")))))
                                                                                      [Con
                                                                                          (some
                                                                                            («namespace».Long
                                                                                              (implode
                                                                                                (lit "explorerProg"))
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit "None_1")))))
                                                                                          [],
                                                                                        Lit (IntLit (int_of_num 1))],
                                                                                    Con
                                                                                      (some
                                                                                        («namespace».Short
                                                                                          (implode (lit "[]"))))
                                                                                      []]],
                                                                            Con
                                                                              (some
                                                                                («namespace».Long
                                                                                  (implode (lit "explorerProg"))
                                                                                  («namespace».Short
                                                                                    (implode (lit "If_4")))))
                                                                              [Con
                                                                                  (some
                                                                                    («namespace».Long
                                                                                      (implode (lit "explorerProg"))
                                                                                      («namespace».Short
                                                                                        (implode (lit "None_1")))))
                                                                                  [],
                                                                                Con
                                                                                  (some
                                                                                    («namespace».Long
                                                                                      (implode (lit "explorerProg"))
                                                                                      («namespace».Short
                                                                                        (implode (lit "Op_2")))))
                                                                                  [Con
                                                                                      (some
                                                                                        («namespace».Long
                                                                                          (implode
                                                                                            (lit "explorerProg"))
                                                                                          («namespace».Short
                                                                                            (implode
                                                                                              (lit "None_1")))))
                                                                                      [],
                                                                                    Con
                                                                                      (some
                                                                                        («namespace».Long
                                                                                          (implode
                                                                                            (lit "explorerProg"))
                                                                                          («namespace».Short
                                                                                            (implode
                                                                                              (lit "Blockop")))))
                                                                                      [Con
                                                                                          (some
                                                                                            («namespace».Long
                                                                                              (implode
                                                                                                (lit "explorerProg"))
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit
                                                                                                    "Tagleneq_1")))))
                                                                                          [Lit
                                                                                              (IntLit (int_of_num 7)),
                                                                                            Lit
                                                                                              (IntLit
                                                                                                (int_of_num 1))]],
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
                                                                                                (implode
                                                                                                  (lit "Var_3")))))
                                                                                          [Con
                                                                                              (some
                                                                                                («namespace».Long
                                                                                                  (implode
                                                                                                    (lit
                                                                                                      "explorerProg"))
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit
                                                                                                        "None_1")))))
                                                                                              [],
                                                                                            Lit
                                                                                              (IntLit
                                                                                                (int_of_num 0))],
                                                                                        Con
                                                                                          (some
                                                                                            («namespace».Short
                                                                                              (implode (lit "[]"))))
                                                                                          []]],
                                                                                Con
                                                                                  (some
                                                                                    («namespace».Long
                                                                                      (implode (lit "explorerProg"))
                                                                                      («namespace».Short
                                                                                        (implode (lit "Op_2")))))
                                                                                  [Con
                                                                                      (some
                                                                                        («namespace».Long
                                                                                          (implode
                                                                                            (lit "explorerProg"))
                                                                                          («namespace».Short
                                                                                            (implode
                                                                                              (lit "None_1")))))
                                                                                      [],
                                                                                    Con
                                                                                      (some
                                                                                        («namespace».Long
                                                                                          (implode
                                                                                            (lit "explorerProg"))
                                                                                          («namespace».Short
                                                                                            (implode
                                                                                              (lit "Blockop")))))
                                                                                      [Con
                                                                                          (some
                                                                                            («namespace».Long
                                                                                              (implode
                                                                                                (lit "explorerProg"))
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit "Fromlist")))))
                                                                                          [Lit
                                                                                              (IntLit
                                                                                                (int_of_num 2))]],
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
                                                                                                (implode
                                                                                                  (lit "Var_3")))))
                                                                                          [Con
                                                                                              (some
                                                                                                («namespace».Long
                                                                                                  (implode
                                                                                                    (lit
                                                                                                      "explorerProg"))
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit
                                                                                                        "None_1")))))
                                                                                              [],
                                                                                            Lit
                                                                                              (IntLit
                                                                                                (int_of_num 1))],
                                                                                        Con
                                                                                          (some
                                                                                            («namespace».Short
                                                                                              (implode (lit "[]"))))
                                                                                          []]],
                                                                                Con
                                                                                  (some
                                                                                    («namespace».Long
                                                                                      (implode (lit "explorerProg"))
                                                                                      («namespace».Short
                                                                                        (implode (lit "Op_2")))))
                                                                                  [Con
                                                                                      (some
                                                                                        («namespace».Long
                                                                                          (implode
                                                                                            (lit "explorerProg"))
                                                                                          («namespace».Short
                                                                                            (implode
                                                                                              (lit "None_1")))))
                                                                                      [],
                                                                                    Con
                                                                                      (some
                                                                                        («namespace».Long
                                                                                          (implode
                                                                                            (lit "explorerProg"))
                                                                                          («namespace».Short
                                                                                            (implode
                                                                                              (lit "Blockop")))))
                                                                                      [Con
                                                                                          (some
                                                                                            («namespace».Long
                                                                                              (implode
                                                                                                (lit "explorerProg"))
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit "Cons_1")))))
                                                                                          [Lit
                                                                                              (IntLit
                                                                                                (int_of_num 0))]],
                                                                                    Con
                                                                                      (some
                                                                                        («namespace».Short
                                                                                          (implode (lit "[]"))))
                                                                                      []]]]]]]]]]]]]]]]]]]) →
          refs' = [])).val

/- HOL4: from_flatProg_env_47 =
  write «clos_interp_clos_interpreter_body» clos_interp_clos_interpreter_body_v from_flatProg_env_46 -/
def from_flatProg_env_47 : sem_env v :=
  write (implode (lit "clos_interp_clos_interpreter_body")) clos_interp_clos_interpreter_body_v from_flatProg_env_46

/- HOL4: CLOSLANG_EXP_TYPE clos_interpreter clos_interp_clos_interpreter_1_v ∧
  ∀refs po. ∃refs' po'.
    eval_rel (build_state refs po) (merge_env from_flatProg_env_47 (merge_env from_closProg_env_147 init_env))
      (Con (SOME (Long «explorerProg» (Short «Fn»)))
         [Lit (StrLit «env»); Con (SOME (Short «None»)) []; Con (SOME (Short «None»)) []; Lit (IntLit 1);
          Con (SOME (Long «explorerProg» (Short «Fn»)))
            [Lit (StrLit «exp»); Con (SOME (Short «None»)) []; Con (SOME (Short «None»)) []; Lit (IntLit 1);
             Var (Short «clos_interp_clos_interpreter_body»)]]) (build_state (refs ++ refs') po')
      clos_interp_clos_interpreter_1_v ∧
    (no_change_refs
       (Con (SOME (Long «explorerProg» (Short «Fn»)))
          [Lit (StrLit «env»); Con (SOME (Short «None»)) []; Con (SOME (Short «None»)) []; Lit (IntLit 1);
           Con (SOME (Long «explorerProg» (Short «Fn»)))
             [Lit (StrLit «exp»); Con (SOME (Short «None»)) []; Con (SOME (Short «None»)) []; Lit (IntLit 1);
              Var (Short «clos_interp_clos_interpreter_body»)]]) ⇒
     refs' = []) -/
/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
def clos_interp_clos_interpreter_1_v : v := (HOL.Aux.specPick fun x => CLOSLANG_EXP_TYPE clos_interpreter x ∧
  ∀ (refs : List (store_v v)) (po : Nat → Nat → Prop),
    ∃ refs' po',
      eval_rel (build_state refs po) (merge_env from_flatProg_env_47 (merge_env from_closProg_env_147 init_env))
          (Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Fn")))))
            [Lit (StrLit (implode (lit "env"))), Con (some («namespace».Short (implode (lit "None")))) [],
              Con (some («namespace».Short (implode (lit "None")))) [], Lit (IntLit (int_of_num 1)),
              Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Fn")))))
                [Lit (StrLit (implode (lit "exp"))), Con (some («namespace».Short (implode (lit "None")))) [],
                  Con (some («namespace».Short (implode (lit "None")))) [], Lit (IntLit (int_of_num 1)),
                  Ident («namespace».Short (implode (lit "clos_interp_clos_interpreter_body")))]])
          (build_state (APPEND refs refs') po') x ∧
        (no_change_refs
            (Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Fn")))))
              [Lit (StrLit (implode (lit "env"))), Con (some («namespace».Short (implode (lit "None")))) [],
                Con (some («namespace».Short (implode (lit "None")))) [], Lit (IntLit (int_of_num 1)),
                Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Fn")))))
                  [Lit (StrLit (implode (lit "exp"))), Con (some («namespace».Short (implode (lit "None")))) [],
                    Con (some («namespace».Short (implode (lit "None")))) [], Lit (IntLit (int_of_num 1)),
                    Ident («namespace».Short (implode (lit "clos_interp_clos_interpreter_body")))]]) →
          refs' = [])).val

/- HOL4: from_flatProg_env_48 =
  write «clos_interp_clos_interpreter_1» clos_interp_clos_interpreter_1_v from_flatProg_env_47 -/
def from_flatProg_env_48 : sem_env v :=
  write (implode (lit "clos_interp_clos_interpreter_1")) clos_interp_clos_interpreter_1_v from_flatProg_env_47

/- HOL4: clos_interp_compile_init_v =
  Closure (merge_env from_flatProg_env_48 (merge_env from_closProg_env_147 init_env)) «v1»
    (Con (SOME (Long «explorerProg» (Short «Let_3»)))
       [Con (SOME (Long «explorerProg» (Short «None_1»))) [];
        Con (SOME (Short «::»))
          [Con (SOME (Long «explorerProg» (Short «Op_2»)))
             [Con (SOME (Long «explorerProg» (Short «None_1»))) [];
              Con (SOME (Long «explorerProg» (Short «Globop»)))
                [Con (SOME (Long «explorerProg» (Short «Allocglobal»))) []];
              Con (SOME (Short «::»))
                [Con (SOME (Long «explorerProg» (Short «Op_2»)))
                   [Con (SOME (Long «explorerProg» (Short «None_1»))) [];
                    Con (SOME (Long «explorerProg» (Short «Intop»)))
                      [Con (SOME (Long «explorerProg» (Short «Const_2»))) [Lit (IntLit 1)]]; Con (SOME (Short «[]»)) []];
                 Con (SOME (Short «[]»)) []]];
           Con (SOME (Short «::»))
             [If (Var (Short «v1»))
                (Con (SOME (Long «explorerProg» (Short «Fn»)))
                   [Lit (StrLit «clos_interpreter»); Con (SOME (Short «None»)) []; Con (SOME (Short «None»)) [];
                    Lit (IntLit 1); Var (Short «clos_interp_clos_interpreter_1»)])
                (Con (SOME (Long «explorerProg» (Short «Op_2»)))
                   [Con (SOME (Long «explorerProg» (Short «None_1»))) [];
                    Con (SOME (Long «explorerProg» (Short «Blockop»)))
                      [Con (SOME (Long «explorerProg» (Short «Cons_1»))) [Lit (IntLit 0)]]; Con (SOME (Short «[]»)) []]);
              Con (SOME (Short «[]»)) []]];
        Con (SOME (Long «explorerProg» (Short «Op_2»)))
          [Con (SOME (Long «explorerProg» (Short «None_1»))) [];
           Con (SOME (Long «explorerProg» (Short «Globop»)))
             [Con (SOME (Long «explorerProg» (Short «Setglobal»))) [Lit (IntLit 0)]];
           Con (SOME (Short «::»))
             [Con (SOME (Long «explorerProg» (Short «Var_3»)))
                [Con (SOME (Long «explorerProg» (Short «None_1»))) []; Lit (IntLit 1)]; Con (SOME (Short «[]»)) []]]]) -/
def clos_interp_compile_init_v : v :=
  Closure (merge_env from_flatProg_env_48 (merge_env from_closProg_env_147 init_env)) (implode (lit "v1"))
    (Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_3")))))
      [Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "None_1"))))) [],
        Con (some («namespace».Short (implode (lit "::"))))
          [Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
              [Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "None_1")))))
                  [],
                Con
                  (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Globop")))))
                  [Con
                      (some
                        («namespace».Long (implode (lit "explorerProg"))
                          («namespace».Short (implode (lit "Allocglobal")))))
                      []],
                Con (some («namespace».Short (implode (lit "::"))))
                  [Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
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
                              [Lit (IntLit (int_of_num 1))]],
                        Con (some («namespace».Short (implode (lit "[]")))) []],
                    Con (some («namespace».Short (implode (lit "[]")))) []]],
            Con (some («namespace».Short (implode (lit "::"))))
              [If (Ident («namespace».Short (implode (lit "v1"))))
                  (Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Fn")))))
                    [Lit (StrLit (implode (lit "clos_interpreter"))),
                      Con (some («namespace».Short (implode (lit "None")))) [],
                      Con (some («namespace».Short (implode (lit "None")))) [], Lit (IntLit (int_of_num 1)),
                      Ident («namespace».Short (implode (lit "clos_interp_clos_interpreter_1")))])
                  (Con
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
                    [Con
                        (some
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "None_1")))))
                        [],
                      Con
                        (some
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "Blockop")))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Cons_1")))))
                            [Lit (IntLit (int_of_num 0))]],
                      Con (some («namespace».Short (implode (lit "[]")))) []]),
                Con (some («namespace».Short (implode (lit "[]")))) []]],
        Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
          [Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "None_1"))))) [],
            Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Globop")))))
              [Con
                  (some
                    («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Setglobal")))))
                  [Lit (IntLit (int_of_num 0))]],
            Con (some («namespace».Short (implode (lit "::"))))
              [Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Var_3")))))
                  [Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "None_1")))))
                      [],
                    Lit (IntLit (int_of_num 1))],
                Con (some («namespace».Short (implode (lit "[]")))) []]]])

/- HOL4: from_flatProg_env_49 = write «clos_interp_compile_init» clos_interp_compile_init_v from_flatProg_env_48 -/
def from_flatProg_env_49 : sem_env v :=
  write (implode (lit "clos_interp_compile_init")) clos_interp_compile_init_v from_flatProg_env_48

/- HOL4: closlang_has_install_list_v =
  Recclosure (merge_env from_flatProg_env_49 (merge_env from_closProg_env_147 init_env))
    [(«closlang_has_install»,«v38»,
      Mat (Var (Short «v38»))
        [(Pcon (SOME (Long «explorerProg» (Short «Var_3»))) [Pvar «v2»; Pvar «v1»],
          App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
         (Pcon (SOME (Long «explorerProg» (Short «If_4»))) [Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»],
          Log Orelse (App Opapp [Var (Short «closlang_has_install»); Var (Short «v5»)])
            (Log Orelse (App Opapp [Var (Short «closlang_has_install»); Var (Short «v4»)])
               (App Opapp [Var (Short «closlang_has_install»); Var (Short «v3»)])));
         (Pcon (SOME (Long «explorerProg» (Short «Let_3»))) [Pvar «v9»; Pvar «v8»; Pvar «v7»],
          Log Orelse (App Opapp [Var (Short «closlang_has_install»); Var (Short «v7»)])
            (App Opapp [Var (Short «closlang_has_install_list»); Var (Short «v8»)]));
         (Pcon (SOME (Long «explorerProg» (Short «Raise_4»))) [Pvar «v11»; Pvar «v10»],
          App Opapp [Var (Short «closlang_has_install»); Var (Short «v10»)]);
         (Pcon (SOME (Long «explorerProg» (Short «Handle_2»))) [Pvar «v14»; Pvar «v13»; Pvar «v12»],
          Log Orelse (App Opapp [Var (Short «closlang_has_install»); Var (Short «v13»)])
            (App Opapp [Var (Short «closlang_has_install»); Var (Short «v12»)]));
         (Pcon (SOME (Long «explorerProg» (Short «Tick_4»))) [Pvar «v16»; Pvar «v15»],
          App Opapp [Var (Short «closlang_has_install»); Var (Short «v15»)]);
         (Pcon (SOME (Long «explorerProg» (Short «Call_4»))) [Pvar «v20»; Pvar «v19»; Pvar «v18»; Pvar «v17»],
          App Opapp [Var (Short «closlang_has_install_list»); Var (Short «v17»)]);
         (Pcon (SOME (Long «explorerProg» (Short «App_1»))) [Pvar «v24»; Pvar «v23»; Pvar «v22»; Pvar «v21»],
          Log Orelse (App Opapp [Var (Short «closlang_has_install»); Var (Short «v22»)])
            (App Opapp [Var (Short «closlang_has_install_list»); Var (Short «v21»)]));
         (Pcon (SOME (Long «explorerProg» (Short «Fn»))) [Pvar «v29»; Pvar «v28»; Pvar «v27»; Pvar «v26»; Pvar «v25»],
          App Opapp [Var (Short «closlang_has_install»); Var (Short «v25»)]);
         (Pcon (SOME (Long «explorerProg» (Short «Letrec_1»)))
            [Pvar «v34»; Pvar «v33»; Pvar «v32»; Pvar «v31»; Pvar «v30»],
          Log Orelse
            (App Opapp
               [Var (Short «closlang_has_install_list»);
                App Opapp [App Opapp [Var (Long «List» (Short «map»)); Var (Short «snd»)]; Var (Short «v31»)]])
            (App Opapp [Var (Short «closlang_has_install»); Var (Short «v30»)]));
         (Pcon (SOME (Long «explorerProg» (Short «Op_2»))) [Pvar «v37»; Pvar «v36»; Pvar «v35»],
          Log Orelse (App Equality [Var (Short «v36»); Con (SOME (Long «explorerProg» (Short «Install»))) []])
            (App Opapp [Var (Short «closlang_has_install_list»); Var (Short «v35»)]))]);
     («closlang_has_install_list»,«v3»,
      Mat (Var (Short «v3»))
        [(Pcon (SOME (Short «[]»)) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
         (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
          Log Orelse (App Opapp [Var (Short «closlang_has_install»); Var (Short «v2»)])
            (App Opapp [Var (Short «closlang_has_install_list»); Var (Short «v1»)]))])] «closlang_has_install_list» -/
def closlang_has_install_list_v : v :=
  Recclosure (merge_env from_flatProg_env_49 (merge_env from_closProg_env_147 init_env))
    [(implode (lit "closlang_has_install"), implode (lit "v38"),
        Mat (Ident («namespace».Short (implode (lit "v38"))))
          [(Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Var_3")))))
                [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
              App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "If_4")))))
                [Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4")),
                  Pvar (implode (lit "v3"))],
              Log Orelse
                (App Opapp
                  [Ident («namespace».Short (implode (lit "closlang_has_install"))),
                    Ident («namespace».Short (implode (lit "v5")))])
                (Log Orelse
                  (App Opapp
                    [Ident («namespace».Short (implode (lit "closlang_has_install"))),
                      Ident («namespace».Short (implode (lit "v4")))])
                  (App Opapp
                    [Ident («namespace».Short (implode (lit "closlang_has_install"))),
                      Ident («namespace».Short (implode (lit "v3")))]))),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_3")))))
                [Pvar (implode (lit "v9")), Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
              Log Orelse
                (App Opapp
                  [Ident («namespace».Short (implode (lit "closlang_has_install"))),
                    Ident («namespace».Short (implode (lit "v7")))])
                (App Opapp
                  [Ident («namespace».Short (implode (lit "closlang_has_install_list"))),
                    Ident («namespace».Short (implode (lit "v8")))])),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Raise_4")))))
                [Pvar (implode (lit "v11")), Pvar (implode (lit "v10"))],
              App Opapp
                [Ident («namespace».Short (implode (lit "closlang_has_install"))),
                  Ident («namespace».Short (implode (lit "v10")))]),
            (Pcon
                (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Handle_2")))))
                [Pvar (implode (lit "v14")), Pvar (implode (lit "v13")), Pvar (implode (lit "v12"))],
              Log Orelse
                (App Opapp
                  [Ident («namespace».Short (implode (lit "closlang_has_install"))),
                    Ident («namespace».Short (implode (lit "v13")))])
                (App Opapp
                  [Ident («namespace».Short (implode (lit "closlang_has_install"))),
                    Ident («namespace».Short (implode (lit "v12")))])),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Tick_4")))))
                [Pvar (implode (lit "v16")), Pvar (implode (lit "v15"))],
              App Opapp
                [Ident («namespace».Short (implode (lit "closlang_has_install"))),
                  Ident («namespace».Short (implode (lit "v15")))]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Call_4")))))
                [Pvar (implode (lit "v20")), Pvar (implode (lit "v19")), Pvar (implode (lit "v18")),
                  Pvar (implode (lit "v17"))],
              App Opapp
                [Ident («namespace».Short (implode (lit "closlang_has_install_list"))),
                  Ident («namespace».Short (implode (lit "v17")))]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "App_1")))))
                [Pvar (implode (lit "v24")), Pvar (implode (lit "v23")), Pvar (implode (lit "v22")),
                  Pvar (implode (lit "v21"))],
              Log Orelse
                (App Opapp
                  [Ident («namespace».Short (implode (lit "closlang_has_install"))),
                    Ident («namespace».Short (implode (lit "v22")))])
                (App Opapp
                  [Ident («namespace».Short (implode (lit "closlang_has_install_list"))),
                    Ident («namespace».Short (implode (lit "v21")))])),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Fn")))))
                [Pvar (implode (lit "v29")), Pvar (implode (lit "v28")), Pvar (implode (lit "v27")),
                  Pvar (implode (lit "v26")), Pvar (implode (lit "v25"))],
              App Opapp
                [Ident («namespace».Short (implode (lit "closlang_has_install"))),
                  Ident («namespace».Short (implode (lit "v25")))]),
            (Pcon
                (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Letrec_1")))))
                [Pvar (implode (lit "v34")), Pvar (implode (lit "v33")), Pvar (implode (lit "v32")),
                  Pvar (implode (lit "v31")), Pvar (implode (lit "v30"))],
              Log Orelse
                (App Opapp
                  [Ident («namespace».Short (implode (lit "closlang_has_install_list"))),
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                            Ident («namespace».Short (implode (lit "snd")))],
                        Ident («namespace».Short (implode (lit "v31")))]])
                (App Opapp
                  [Ident («namespace».Short (implode (lit "closlang_has_install"))),
                    Ident («namespace».Short (implode (lit "v30")))])),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
                [Pvar (implode (lit "v37")), Pvar (implode (lit "v36")), Pvar (implode (lit "v35"))],
              Log Orelse
                (App Equality
                  [Ident («namespace».Short (implode (lit "v36"))),
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Install")))))
                      []])
                (App Opapp
                  [Ident («namespace».Short (implode (lit "closlang_has_install_list"))),
                    Ident («namespace».Short (implode (lit "v35")))]))]),
      (implode (lit "closlang_has_install_list"), implode (lit "v3"),
        Mat (Ident («namespace».Short (implode (lit "v3"))))
          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
              App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
            (Pcon (some («namespace».Short (implode (lit "::"))))
                [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
              Log Orelse
                (App Opapp
                  [Ident («namespace».Short (implode (lit "closlang_has_install"))),
                    Ident («namespace».Short (implode (lit "v2")))])
                (App Opapp
                  [Ident («namespace».Short (implode (lit "closlang_has_install_list"))),
                    Ident («namespace».Short (implode (lit "v1")))]))])]
    (implode (lit "closlang_has_install_list"))

/- HOL4: closlang_has_install_v =
  Recclosure (merge_env from_flatProg_env_49 (merge_env from_closProg_env_147 init_env))
    [(«closlang_has_install»,«v38»,
      Mat (Var (Short «v38»))
        [(Pcon (SOME (Long «explorerProg» (Short «Var_3»))) [Pvar «v2»; Pvar «v1»],
          App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
         (Pcon (SOME (Long «explorerProg» (Short «If_4»))) [Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»],
          Log Orelse (App Opapp [Var (Short «closlang_has_install»); Var (Short «v5»)])
            (Log Orelse (App Opapp [Var (Short «closlang_has_install»); Var (Short «v4»)])
               (App Opapp [Var (Short «closlang_has_install»); Var (Short «v3»)])));
         (Pcon (SOME (Long «explorerProg» (Short «Let_3»))) [Pvar «v9»; Pvar «v8»; Pvar «v7»],
          Log Orelse (App Opapp [Var (Short «closlang_has_install»); Var (Short «v7»)])
            (App Opapp [Var (Short «closlang_has_install_list»); Var (Short «v8»)]));
         (Pcon (SOME (Long «explorerProg» (Short «Raise_4»))) [Pvar «v11»; Pvar «v10»],
          App Opapp [Var (Short «closlang_has_install»); Var (Short «v10»)]);
         (Pcon (SOME (Long «explorerProg» (Short «Handle_2»))) [Pvar «v14»; Pvar «v13»; Pvar «v12»],
          Log Orelse (App Opapp [Var (Short «closlang_has_install»); Var (Short «v13»)])
            (App Opapp [Var (Short «closlang_has_install»); Var (Short «v12»)]));
         (Pcon (SOME (Long «explorerProg» (Short «Tick_4»))) [Pvar «v16»; Pvar «v15»],
          App Opapp [Var (Short «closlang_has_install»); Var (Short «v15»)]);
         (Pcon (SOME (Long «explorerProg» (Short «Call_4»))) [Pvar «v20»; Pvar «v19»; Pvar «v18»; Pvar «v17»],
          App Opapp [Var (Short «closlang_has_install_list»); Var (Short «v17»)]);
         (Pcon (SOME (Long «explorerProg» (Short «App_1»))) [Pvar «v24»; Pvar «v23»; Pvar «v22»; Pvar «v21»],
          Log Orelse (App Opapp [Var (Short «closlang_has_install»); Var (Short «v22»)])
            (App Opapp [Var (Short «closlang_has_install_list»); Var (Short «v21»)]));
         (Pcon (SOME (Long «explorerProg» (Short «Fn»))) [Pvar «v29»; Pvar «v28»; Pvar «v27»; Pvar «v26»; Pvar «v25»],
          App Opapp [Var (Short «closlang_has_install»); Var (Short «v25»)]);
         (Pcon (SOME (Long «explorerProg» (Short «Letrec_1»)))
            [Pvar «v34»; Pvar «v33»; Pvar «v32»; Pvar «v31»; Pvar «v30»],
          Log Orelse
            (App Opapp
               [Var (Short «closlang_has_install_list»);
                App Opapp [App Opapp [Var (Long «List» (Short «map»)); Var (Short «snd»)]; Var (Short «v31»)]])
            (App Opapp [Var (Short «closlang_has_install»); Var (Short «v30»)]));
         (Pcon (SOME (Long «explorerProg» (Short «Op_2»))) [Pvar «v37»; Pvar «v36»; Pvar «v35»],
          Log Orelse (App Equality [Var (Short «v36»); Con (SOME (Long «explorerProg» (Short «Install»))) []])
            (App Opapp [Var (Short «closlang_has_install_list»); Var (Short «v35»)]))]);
     («closlang_has_install_list»,«v3»,
      Mat (Var (Short «v3»))
        [(Pcon (SOME (Short «[]»)) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
         (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
          Log Orelse (App Opapp [Var (Short «closlang_has_install»); Var (Short «v2»)])
            (App Opapp [Var (Short «closlang_has_install_list»); Var (Short «v1»)]))])] «closlang_has_install» -/
def closlang_has_install_v : v :=
  Recclosure (merge_env from_flatProg_env_49 (merge_env from_closProg_env_147 init_env))
    [(implode (lit "closlang_has_install"), implode (lit "v38"),
        Mat (Ident («namespace».Short (implode (lit "v38"))))
          [(Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Var_3")))))
                [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
              App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "If_4")))))
                [Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4")),
                  Pvar (implode (lit "v3"))],
              Log Orelse
                (App Opapp
                  [Ident («namespace».Short (implode (lit "closlang_has_install"))),
                    Ident («namespace».Short (implode (lit "v5")))])
                (Log Orelse
                  (App Opapp
                    [Ident («namespace».Short (implode (lit "closlang_has_install"))),
                      Ident («namespace».Short (implode (lit "v4")))])
                  (App Opapp
                    [Ident («namespace».Short (implode (lit "closlang_has_install"))),
                      Ident («namespace».Short (implode (lit "v3")))]))),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_3")))))
                [Pvar (implode (lit "v9")), Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
              Log Orelse
                (App Opapp
                  [Ident («namespace».Short (implode (lit "closlang_has_install"))),
                    Ident («namespace».Short (implode (lit "v7")))])
                (App Opapp
                  [Ident («namespace».Short (implode (lit "closlang_has_install_list"))),
                    Ident («namespace».Short (implode (lit "v8")))])),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Raise_4")))))
                [Pvar (implode (lit "v11")), Pvar (implode (lit "v10"))],
              App Opapp
                [Ident («namespace».Short (implode (lit "closlang_has_install"))),
                  Ident («namespace».Short (implode (lit "v10")))]),
            (Pcon
                (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Handle_2")))))
                [Pvar (implode (lit "v14")), Pvar (implode (lit "v13")), Pvar (implode (lit "v12"))],
              Log Orelse
                (App Opapp
                  [Ident («namespace».Short (implode (lit "closlang_has_install"))),
                    Ident («namespace».Short (implode (lit "v13")))])
                (App Opapp
                  [Ident («namespace».Short (implode (lit "closlang_has_install"))),
                    Ident («namespace».Short (implode (lit "v12")))])),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Tick_4")))))
                [Pvar (implode (lit "v16")), Pvar (implode (lit "v15"))],
              App Opapp
                [Ident («namespace».Short (implode (lit "closlang_has_install"))),
                  Ident («namespace».Short (implode (lit "v15")))]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Call_4")))))
                [Pvar (implode (lit "v20")), Pvar (implode (lit "v19")), Pvar (implode (lit "v18")),
                  Pvar (implode (lit "v17"))],
              App Opapp
                [Ident («namespace».Short (implode (lit "closlang_has_install_list"))),
                  Ident («namespace».Short (implode (lit "v17")))]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "App_1")))))
                [Pvar (implode (lit "v24")), Pvar (implode (lit "v23")), Pvar (implode (lit "v22")),
                  Pvar (implode (lit "v21"))],
              Log Orelse
                (App Opapp
                  [Ident («namespace».Short (implode (lit "closlang_has_install"))),
                    Ident («namespace».Short (implode (lit "v22")))])
                (App Opapp
                  [Ident («namespace».Short (implode (lit "closlang_has_install_list"))),
                    Ident («namespace».Short (implode (lit "v21")))])),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Fn")))))
                [Pvar (implode (lit "v29")), Pvar (implode (lit "v28")), Pvar (implode (lit "v27")),
                  Pvar (implode (lit "v26")), Pvar (implode (lit "v25"))],
              App Opapp
                [Ident («namespace».Short (implode (lit "closlang_has_install"))),
                  Ident («namespace».Short (implode (lit "v25")))]),
            (Pcon
                (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Letrec_1")))))
                [Pvar (implode (lit "v34")), Pvar (implode (lit "v33")), Pvar (implode (lit "v32")),
                  Pvar (implode (lit "v31")), Pvar (implode (lit "v30"))],
              Log Orelse
                (App Opapp
                  [Ident («namespace».Short (implode (lit "closlang_has_install_list"))),
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                            Ident («namespace».Short (implode (lit "snd")))],
                        Ident («namespace».Short (implode (lit "v31")))]])
                (App Opapp
                  [Ident («namespace».Short (implode (lit "closlang_has_install"))),
                    Ident («namespace».Short (implode (lit "v30")))])),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
                [Pvar (implode (lit "v37")), Pvar (implode (lit "v36")), Pvar (implode (lit "v35"))],
              Log Orelse
                (App Equality
                  [Ident («namespace».Short (implode (lit "v36"))),
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Install")))))
                      []])
                (App Opapp
                  [Ident («namespace».Short (implode (lit "closlang_has_install_list"))),
                    Ident («namespace».Short (implode (lit "v35")))]))]),
      (implode (lit "closlang_has_install_list"), implode (lit "v3"),
        Mat (Ident («namespace».Short (implode (lit "v3"))))
          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
              App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
            (Pcon (some («namespace».Short (implode (lit "::"))))
                [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
              Log Orelse
                (App Opapp
                  [Ident («namespace».Short (implode (lit "closlang_has_install"))),
                    Ident («namespace».Short (implode (lit "v2")))])
                (App Opapp
                  [Ident («namespace».Short (implode (lit "closlang_has_install_list"))),
                    Ident («namespace».Short (implode (lit "v1")))]))])]
    (implode (lit "closlang_has_install"))

/- HOL4: from_flatProg_env_50 =
  write «closlang_has_install» closlang_has_install_v
    (write «closlang_has_install_list» closlang_has_install_list_v from_flatProg_env_49) -/
def from_flatProg_env_50 : sem_env v :=
  write (implode (lit "closlang_has_install")) closlang_has_install_v
    (write (implode (lit "closlang_has_install_list")) closlang_has_install_list_v from_flatProg_env_49)

/- HOL4: clos_interp_attach_interpreter_v =
  Closure (merge_env from_flatProg_env_50 (merge_env from_closProg_env_147 init_env)) «v1»
    (Con (SOME (Short «::»))
       [App Opapp
          [Var (Short «clos_interp_compile_init»);
           App Opapp [Var (Short «closlang_has_install_list»); Var (Short «v1»)]]; Var (Short «v1»)]) -/
def clos_interp_attach_interpreter_v : v :=
  Closure (merge_env from_flatProg_env_50 (merge_env from_closProg_env_147 init_env)) (implode (lit "v1"))
    (Con (some («namespace».Short (implode (lit "::"))))
      [App Opapp
          [Ident («namespace».Short (implode (lit "clos_interp_compile_init"))),
            App Opapp
              [Ident («namespace».Short (implode (lit "closlang_has_install_list"))),
                Ident («namespace».Short (implode (lit "v1")))]],
        Ident («namespace».Short (implode (lit "v1")))])

/- HOL4: from_flatProg_env_51 =
  write «clos_interp_attach_interpreter» clos_interp_attach_interpreter_v from_flatProg_env_50 -/
def from_flatProg_env_51 : sem_env v :=
  write (implode (lit "clos_interp_attach_interpreter")) clos_interp_attach_interpreter_v from_flatProg_env_50

/- HOL4: flat_to_clos_compile_prog_v =
  Closure (merge_env from_flatProg_env_51 (merge_env from_closProg_env_147 init_env)) «v1»
    (App Opapp
       [Var (Short «clos_interp_attach_interpreter»);
        App Opapp [Var (Short «flat_to_clos_compile_decs»); Var (Short «v1»)]]) -/
def flat_to_clos_compile_prog_v : v :=
  Closure (merge_env from_flatProg_env_51 (merge_env from_closProg_env_147 init_env)) (implode (lit "v1"))
    (App Opapp
      [Ident («namespace».Short (implode (lit "clos_interp_attach_interpreter"))),
        App Opapp
          [Ident («namespace».Short (implode (lit "flat_to_clos_compile_decs"))),
            Ident («namespace».Short (implode (lit "v1")))]])

/- HOL4: from_flatProg_env_52 = write «flat_to_clos_compile_prog» flat_to_clos_compile_prog_v from_flatProg_env_51 -/
def from_flatProg_env_52 : sem_env v :=
  write (implode (lit "flat_to_clos_compile_prog")) flat_to_clos_compile_prog_v from_flatProg_env_51

/- HOL4: backend_from_flat_v =
  Closure (merge_env from_flatProg_env_52 (merge_env from_closProg_env_147 init_env)) «v2»
    (Fun «v3»
       (Fun «v4»
          (Let (SOME «v1») (App Opapp [Var (Short «flat_to_clos_compile_prog»); Var (Short «v4»)])
             (App Opapp
                [App Opapp
                   [App Opapp [Var (Long «from_closProg» (Short «backend_from_clos»)); Var (Short «v2»)];
                    Var (Short «v3»)]; Var (Short «v1»)])))) -/
def backend_from_flat_v : v :=
  Closure (merge_env from_flatProg_env_52 (merge_env from_closProg_env_147 init_env)) (implode (lit "v2"))
    (Fun (implode (lit "v3"))
      (Fun (implode (lit "v4"))
        (Let (some (implode (lit "v1")))
          (App Opapp
            [Ident («namespace».Short (implode (lit "flat_to_clos_compile_prog"))),
              Ident («namespace».Short (implode (lit "v4")))])
          (App Opapp
            [App Opapp
                [App Opapp
                    [Ident
                        («namespace».Long (implode (lit "from_closProg"))
                          («namespace».Short (implode (lit "backend_from_clos")))),
                      Ident («namespace».Short (implode (lit "v2")))],
                  Ident («namespace».Short (implode (lit "v3")))],
              Ident («namespace».Short (implode (lit "v1")))]))))

/- HOL4: from_flatProg_env_53 = write «backend_from_flat» backend_from_flat_v from_flatProg_env_52 -/
def from_flatProg_env_53 : sem_env v :=
  write (implode (lit "backend_from_flat")) backend_from_flat_v from_flatProg_env_52

/- HOL4: from_flatProg_env_54 = write_mod «from_flatProg» from_flatProg_env_53 from_closProg_env_147 -/
def from_flatProg_env_54 : sem_env v :=
  write_mod (implode (lit "from_flatProg")) from_flatProg_env_53 from_closProg_env_147

end from_flatProg
