import CakeML.Prelude.M21LibraryB
import CakeML.Compiler.Scheme.SchemeAstDefs
import CakeML.Compiler.Scheme.SchemeSemantics
import CakeML.Compiler.Scheme.SchemeToCake
import CakeML.Translator.MlProg
import CakeML.Compiler.Scheme.Proofs.SchemeSemanticsPropsDefs
import CakeML.Semantics.Ast
import CakeML.Semantics.Evaluate
import CakeML.Semantics.Proofs.EvaluateProps
import CakeML.Semantics.SemanticPrimitives
import CakeML.Semantics.Namespace
import CakeML.Semantics.PrimTypes
import CakeML.Semantics.Proofs.NamespaceProps
import CakeML.Semantics.Ffi.Ffi
import CakeML.Basis.Pure.Mlstring

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace scheme_to_cake_env
open HOL
open ast (AallocFixed App Arith Asub Con Equality Fun Ident IntLit IntT Let Lit Mat Opapp Pany Pcon Pvar StrLit arith dec exp op pat prim_type)
open ffi (ffi_state)
open ml_prog (empty_env init_env merge_env write write_cons)
open mlstring (implode mlstring)
open scheme_to_cake (scheme_basis scheme_basis_app scheme_basis_list scheme_basis_types)
open semanticPrimitives (Closure Recclosure TypeStamp sem_env source_eval_state stamp state store_v v)

/- HOL4: scheme_init = scheme_basis_types ++ scheme_basis ++ [scheme_basis_list; scheme_basis_app] -/
def scheme_init : List dec :=
  APPEND (APPEND scheme_basis_types scheme_basis) [scheme_basis_list, scheme_basis_app]

/- HOL4: scheme_to_cake_env_env =
  write_cons «Some» (1,TypeStamp «Some» 2 1) (write_cons «None» (0,TypeStamp «None» 2 0) empty_env) -/
def scheme_to_cake_env_env : sem_env v :=
  write_cons (implode (lit "Some")) (1, TypeStamp (implode (lit "Some")) 2 1)
    (write_cons (implode (lit "None")) (0, TypeStamp (implode (lit "None")) 2 0) empty_env)

/- HOL4: scheme_to_cake_env_env_0 =
  write_cons «IsPair» (0,TypeStamp «IsPair» 3 9)
    (write_cons «IsNull» (0,TypeStamp «IsNull» 3 8)
       (write_cons «Cdr» (0,TypeStamp «Cdr» 3 7)
          (write_cons «Car» (0,TypeStamp «Car» 3 6)
             (write_cons «Cons» (0,TypeStamp «Cons» 3 5)
                (write_cons «CallCC» (0,TypeStamp «CallCC» 3 4)
                   (write_cons «SEqv» (0,TypeStamp «SEqv» 3 3)
                      (write_cons «SMinus» (0,TypeStamp «SMinus» 3 2)
                         (write_cons «SMul» (0,TypeStamp «SMul» 3 1)
                            (write_cons «SAdd» (0,TypeStamp «SAdd» 3 0) scheme_to_cake_env_env))))))))) -/
def scheme_to_cake_env_env_0 : sem_env v :=
  write_cons (implode (lit "IsPair")) (0, TypeStamp (implode (lit "IsPair")) 3 9)
    (write_cons (implode (lit "IsNull")) (0, TypeStamp (implode (lit "IsNull")) 3 8)
      (write_cons (implode (lit "Cdr")) (0, TypeStamp (implode (lit "Cdr")) 3 7)
        (write_cons (implode (lit "Car")) (0, TypeStamp (implode (lit "Car")) 3 6)
          (write_cons (implode (lit "Cons")) (0, TypeStamp (implode (lit "Cons")) 3 5)
            (write_cons (implode (lit "CallCC")) (0, TypeStamp (implode (lit "CallCC")) 3 4)
              (write_cons (implode (lit "SEqv")) (0, TypeStamp (implode (lit "SEqv")) 3 3)
                (write_cons (implode (lit "SMinus")) (0, TypeStamp (implode (lit "SMinus")) 3 2)
                  (write_cons (implode (lit "SMul")) (0, TypeStamp (implode (lit "SMul")) 3 1)
                    (write_cons (implode (lit "SAdd")) (0, TypeStamp (implode (lit "SAdd")) 3 0)
                      scheme_to_cake_env_env)))))))))

/- HOL4: scheme_to_cake_env_env_1 =
  write_cons «Throw» (1,TypeStamp «Throw» 4 8)
    (write_cons «Proc» (1,TypeStamp «Proc» 4 7)
       (write_cons «Ex» (1,TypeStamp «Ex» 4 6)
          (write_cons «Wrong» (1,TypeStamp «Wrong» 4 5)
             (write_cons «PairP» (1,TypeStamp «PairP» 4 4)
                (write_cons «Null» (0,TypeStamp «Null» 4 3)
                   (write_cons «Prim» (1,TypeStamp «Prim» 4 2)
                      (write_cons «SBool» (1,TypeStamp «SBool» 4 1)
                         (write_cons «SNum» (1,TypeStamp «SNum» 4 0) scheme_to_cake_env_env_0)))))))) -/
def scheme_to_cake_env_env_1 : sem_env v :=
  write_cons (implode (lit "Throw")) (1, TypeStamp (implode (lit "Throw")) 4 8)
    (write_cons (implode (lit "Proc")) (1, TypeStamp (implode (lit "Proc")) 4 7)
      (write_cons (implode (lit "Ex")) (1, TypeStamp (implode (lit "Ex")) 4 6)
        (write_cons (implode (lit "Wrong")) (1, TypeStamp (implode (lit "Wrong")) 4 5)
          (write_cons (implode (lit "PairP")) (1, TypeStamp (implode (lit "PairP")) 4 4)
            (write_cons (implode (lit "Null")) (0, TypeStamp (implode (lit "Null")) 4 3)
              (write_cons (implode (lit "Prim")) (1, TypeStamp (implode (lit "Prim")) 4 2)
                (write_cons (implode (lit "SBool")) (1, TypeStamp (implode (lit "SBool")) 4 1)
                  (write_cons (implode (lit "SNum")) (1, TypeStamp (implode (lit "SNum")) 4 0)
                    scheme_to_cake_env_env_0))))))))

/- HOL4: sadd_v =
  Recclosure (merge_env scheme_to_cake_env_env_1 init_env)
    [(«sadd»,«k»,
      Fun «n»
        (Fun «ts»
           (Mat (Var (Short «ts»))
              [(Pcon (SOME (Short «[]»)) [],App Opapp [Var (Short «k»); Con (SOME (Short «SNum»)) [Var (Short «n»)]]);
               (Pcon (SOME (Short «::»)) [Pvar «t»; Pvar «ts'»],
                Mat (Var (Short «t»))
                  [(Pcon (SOME (Short «SNum»)) [Pvar «tn»],
                    App Opapp
                      [App Opapp
                         [App Opapp [Var (Short «sadd»); Var (Short «k»)];
                          App (Arith Add IntT) [Var (Short «n»); Var (Short «tn»)]]; Var (Short «ts'»)]);
                   (Pany,Con (SOME (Short «Ex»)) [Lit (StrLit «Arith-op applied to non-number»)])])])))] «sadd» -/
def sadd_v : v :=
  Recclosure (merge_env scheme_to_cake_env_env_1 init_env)
    [(implode (lit "sadd"), implode (lit "k"),
        Fun (implode (lit "n"))
          (Fun (implode (lit "ts"))
            (Mat (Ident («namespace».Short (implode (lit "ts"))))
              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "k"))),
                      Con (some («namespace».Short (implode (lit "SNum"))))
                        [Ident («namespace».Short (implode (lit "n")))]]),
                (Pcon (some («namespace».Short (implode (lit "::"))))
                    [Pvar (implode (lit "t")), Pvar (implode (lit "ts'"))],
                  Mat (Ident («namespace».Short (implode (lit "t"))))
                    [(Pcon (some («namespace».Short (implode (lit "SNum")))) [Pvar (implode (lit "tn"))],
                        App Opapp
                          [App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "sadd"))),
                                    Ident («namespace».Short (implode (lit "k")))],
                                App (Arith ast.Add IntT)
                                  [Ident («namespace».Short (implode (lit "n"))),
                                    Ident («namespace».Short (implode (lit "tn")))]],
                            Ident («namespace».Short (implode (lit "ts'")))]),
                      (Pany,
                        Con (some («namespace».Short (implode (lit "Ex"))))
                          [Lit (StrLit (implode (lit "Arith-op applied to non-number")))])])])))]
    (implode (lit "sadd"))

/- HOL4: scheme_to_cake_env_env_2 = write «sadd» sadd_v scheme_to_cake_env_env_1 -/
def scheme_to_cake_env_env_2 : sem_env v := write (implode (lit "sadd")) sadd_v scheme_to_cake_env_env_1

/- HOL4: smul_v =
  Recclosure (merge_env scheme_to_cake_env_env_2 init_env)
    [(«smul»,«k»,
      Fun «n»
        (Fun «ts»
           (Mat (Var (Short «ts»))
              [(Pcon (SOME (Short «[]»)) [],App Opapp [Var (Short «k»); Con (SOME (Short «SNum»)) [Var (Short «n»)]]);
               (Pcon (SOME (Short «::»)) [Pvar «t»; Pvar «ts'»],
                Mat (Var (Short «t»))
                  [(Pcon (SOME (Short «SNum»)) [Pvar «tn»],
                    App Opapp
                      [App Opapp
                         [App Opapp [Var (Short «smul»); Var (Short «k»)];
                          App (Arith Mul IntT) [Var (Short «n»); Var (Short «tn»)]]; Var (Short «ts'»)]);
                   (Pany,Con (SOME (Short «Ex»)) [Lit (StrLit «Arith-op applied to non-number»)])])])))] «smul» -/
def smul_v : v :=
  Recclosure (merge_env scheme_to_cake_env_env_2 init_env)
    [(implode (lit "smul"), implode (lit "k"),
        Fun (implode (lit "n"))
          (Fun (implode (lit "ts"))
            (Mat (Ident («namespace».Short (implode (lit "ts"))))
              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "k"))),
                      Con (some («namespace».Short (implode (lit "SNum"))))
                        [Ident («namespace».Short (implode (lit "n")))]]),
                (Pcon (some («namespace».Short (implode (lit "::"))))
                    [Pvar (implode (lit "t")), Pvar (implode (lit "ts'"))],
                  Mat (Ident («namespace».Short (implode (lit "t"))))
                    [(Pcon (some («namespace».Short (implode (lit "SNum")))) [Pvar (implode (lit "tn"))],
                        App Opapp
                          [App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "smul"))),
                                    Ident («namespace».Short (implode (lit "k")))],
                                App (Arith ast.Mul IntT)
                                  [Ident («namespace».Short (implode (lit "n"))),
                                    Ident («namespace».Short (implode (lit "tn")))]],
                            Ident («namespace».Short (implode (lit "ts'")))]),
                      (Pany,
                        Con (some («namespace».Short (implode (lit "Ex"))))
                          [Lit (StrLit (implode (lit "Arith-op applied to non-number")))])])])))]
    (implode (lit "smul"))

/- HOL4: scheme_to_cake_env_env_3 = write «smul» smul_v scheme_to_cake_env_env_2 -/
def scheme_to_cake_env_env_3 : sem_env v := write (implode (lit "smul")) smul_v scheme_to_cake_env_env_2

/- HOL4: sminus_v =
  Closure (merge_env scheme_to_cake_env_env_3 init_env) «k»
    (Fun «ts»
       (Mat (Var (Short «ts»))
          [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «Ex»)) [Lit (StrLit «Arity mismatch»)]);
           (Pcon (SOME (Short «::»)) [Pvar «t»; Pvar «ts'»],
            Mat (Var (Short «t»))
              [(Pcon (SOME (Short «SNum»)) [Pvar «n»],
                Mat (Var (Short «ts'»))
                  [(Pcon (SOME (Short «[]»)) [],
                    App Opapp
                      [Var (Short «k»);
                       Con (SOME (Short «SNum»)) [App (Arith Sub IntT) [Lit (IntLit 0); Var (Short «n»)]]]);
                   (Pany,
                    App Opapp
                      [App Opapp
                         [App Opapp
                            [Var (Short «sadd»);
                             Fun «t»
                               (Mat (Var (Short «t»))
                                  [(Pcon (SOME (Short «SNum»)) [Pvar «m»],
                                    App Opapp
                                      [Var (Short «k»);
                                       Con (SOME (Short «SNum»))
                                         [App (Arith Sub IntT) [Var (Short «n»); Var (Short «m»)]]]);
                                   (Pany,App Opapp [Var (Short «k»); Var (Short «t»)])])]; Lit (IntLit 0)];
                       Var (Short «ts'»)])]);
               (Pany,Con (SOME (Short «Ex»)) [Lit (StrLit «Arith-op applied to non-number»)])])])) -/
def sminus_v : v :=
  Closure (merge_env scheme_to_cake_env_env_3 init_env) (implode (lit "k"))
    (Fun (implode (lit "ts"))
      (Mat (Ident («namespace».Short (implode (lit "ts"))))
        [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
            Con (some («namespace».Short (implode (lit "Ex")))) [Lit (StrLit (implode (lit "Arity mismatch")))]),
          (Pcon (some («namespace».Short (implode (lit "::")))) [Pvar (implode (lit "t")), Pvar (implode (lit "ts'"))],
            Mat (Ident («namespace».Short (implode (lit "t"))))
              [(Pcon (some («namespace».Short (implode (lit "SNum")))) [Pvar (implode (lit "n"))],
                  Mat (Ident («namespace».Short (implode (lit "ts'"))))
                    [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                        App Opapp
                          [Ident («namespace».Short (implode (lit "k"))),
                            Con (some («namespace».Short (implode (lit "SNum"))))
                              [App (Arith ast.Sub IntT)
                                  [Lit (IntLit (int_of_num 0)), Ident («namespace».Short (implode (lit "n")))]]]),
                      (Pany,
                        App Opapp
                          [App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "sadd"))),
                                    Fun (implode (lit "t"))
                                      (Mat (Ident («namespace».Short (implode (lit "t"))))
                                        [(Pcon (some («namespace».Short (implode (lit "SNum"))))
                                              [Pvar (implode (lit "m"))],
                                            App Opapp
                                              [Ident («namespace».Short (implode (lit "k"))),
                                                Con (some («namespace».Short (implode (lit "SNum"))))
                                                  [App (Arith ast.Sub IntT)
                                                      [Ident («namespace».Short (implode (lit "n"))),
                                                        Ident («namespace».Short (implode (lit "m")))]]]),
                                          (Pany,
                                            App Opapp
                                              [Ident («namespace».Short (implode (lit "k"))),
                                                Ident («namespace».Short (implode (lit "t")))])])],
                                Lit (IntLit (int_of_num 0))],
                            Ident («namespace».Short (implode (lit "ts'")))])]),
                (Pany,
                  Con (some («namespace».Short (implode (lit "Ex"))))
                    [Lit (StrLit (implode (lit "Arith-op applied to non-number")))])])]))

/- HOL4: scheme_to_cake_env_env_4 = write «sminus» sminus_v scheme_to_cake_env_env_3 -/
def scheme_to_cake_env_env_4 : sem_env v := write (implode (lit "sminus")) sminus_v scheme_to_cake_env_env_3

/- HOL4: seqv_v =
  Closure (merge_env scheme_to_cake_env_env_4 init_env) «k»
    (Fun «ts»
       (Mat (Var (Short «ts»))
          [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «Ex»)) [Lit (StrLit «Arity mismatch»)]);
           (Pcon (SOME (Short «::»)) [Pvar «t1»; Pvar «ts'»],
            Mat (Var (Short «ts'»))
              [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «Ex»)) [Lit (StrLit «Arity mismatch»)]);
               (Pcon (SOME (Short «::»)) [Pvar «t2»; Pvar «ts''»],
                Mat (Var (Short «ts''»))
                  [(Pcon (SOME (Short «[]»)) [],
                    Mat (Var (Short «t1»))
                      [(Pcon (SOME (Short «SNum»)) [Pvar «n»],
                        Mat (Var (Short «t2»))
                          [(Pcon (SOME (Short «SNum»)) [Pvar «m»],
                            App Opapp
                              [Var (Short «k»);
                               Con (SOME (Short «SBool»)) [App Equality [Var (Short «n»); Var (Short «m»)]]]);
                           (Pany,App Opapp [Var (Short «k»); Con (SOME (Short «SBool»)) [Con (SOME (Short «False»)) []]])]);
                       (Pcon (SOME (Short «SBool»)) [Pvar «b»],
                        Mat (Var (Short «t2»))
                          [(Pcon (SOME (Short «SBool»)) [Pvar «b'»],
                            App Opapp
                              [Var (Short «k»);
                               Con (SOME (Short «SBool»)) [App Equality [Var (Short «b»); Var (Short «b'»)]]]);
                           (Pany,App Opapp [Var (Short «k»); Con (SOME (Short «SBool»)) [Con (SOME (Short «False»)) []]])]);
                       (Pany,App Opapp [Var (Short «k»); Con (SOME (Short «SBool»)) [Con (SOME (Short «False»)) []]])]);
                   (Pany,Con (SOME (Short «Ex»)) [Lit (StrLit «Arity mismatch»)])])])])) -/
def seqv_v : v :=
  Closure (merge_env scheme_to_cake_env_env_4 init_env) (implode (lit "k"))
    (Fun (implode (lit "ts"))
      (Mat (Ident («namespace».Short (implode (lit "ts"))))
        [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
            Con (some («namespace».Short (implode (lit "Ex")))) [Lit (StrLit (implode (lit "Arity mismatch")))]),
          (Pcon (some («namespace».Short (implode (lit "::")))) [Pvar (implode (lit "t1")), Pvar (implode (lit "ts'"))],
            Mat (Ident («namespace».Short (implode (lit "ts'"))))
              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                  Con (some («namespace».Short (implode (lit "Ex")))) [Lit (StrLit (implode (lit "Arity mismatch")))]),
                (Pcon (some («namespace».Short (implode (lit "::"))))
                    [Pvar (implode (lit "t2")), Pvar (implode (lit "ts''"))],
                  Mat (Ident («namespace».Short (implode (lit "ts''"))))
                    [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                        Mat (Ident («namespace».Short (implode (lit "t1"))))
                          [(Pcon (some («namespace».Short (implode (lit "SNum")))) [Pvar (implode (lit "n"))],
                              Mat (Ident («namespace».Short (implode (lit "t2"))))
                                [(Pcon (some («namespace».Short (implode (lit "SNum")))) [Pvar (implode (lit "m"))],
                                    App Opapp
                                      [Ident («namespace».Short (implode (lit "k"))),
                                        Con (some («namespace».Short (implode (lit "SBool"))))
                                          [App Equality
                                              [Ident («namespace».Short (implode (lit "n"))),
                                                Ident («namespace».Short (implode (lit "m")))]]]),
                                  (Pany,
                                    App Opapp
                                      [Ident («namespace».Short (implode (lit "k"))),
                                        Con (some («namespace».Short (implode (lit "SBool"))))
                                          [Con (some («namespace».Short (implode (lit "False")))) []]])]),
                            (Pcon (some («namespace».Short (implode (lit "SBool")))) [Pvar (implode (lit "b"))],
                              Mat (Ident («namespace».Short (implode (lit "t2"))))
                                [(Pcon (some («namespace».Short (implode (lit "SBool")))) [Pvar (implode (lit "b'"))],
                                    App Opapp
                                      [Ident («namespace».Short (implode (lit "k"))),
                                        Con (some («namespace».Short (implode (lit "SBool"))))
                                          [App Equality
                                              [Ident («namespace».Short (implode (lit "b"))),
                                                Ident («namespace».Short (implode (lit "b'")))]]]),
                                  (Pany,
                                    App Opapp
                                      [Ident («namespace».Short (implode (lit "k"))),
                                        Con (some («namespace».Short (implode (lit "SBool"))))
                                          [Con (some («namespace».Short (implode (lit "False")))) []]])]),
                            (Pany,
                              App Opapp
                                [Ident («namespace».Short (implode (lit "k"))),
                                  Con (some («namespace».Short (implode (lit "SBool"))))
                                    [Con (some («namespace».Short (implode (lit "False")))) []]])]),
                      (Pany,
                        Con (some («namespace».Short (implode (lit "Ex"))))
                          [Lit (StrLit (implode (lit "Arity mismatch")))])])])]))

/- HOL4: scheme_to_cake_env_env_5 = write «seqv» seqv_v scheme_to_cake_env_env_4 -/
def scheme_to_cake_env_env_5 : sem_env v := write (implode (lit "seqv")) seqv_v scheme_to_cake_env_env_4

/- HOL4: cons_v =
  Closure (merge_env scheme_to_cake_env_env_5 init_env) «k»
    (Fun «ts»
       (Mat (Var (Short «ts»))
          [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «Ex»)) [Lit (StrLit «Arity mismatch»)]);
           (Pcon (SOME (Short «::»)) [Pvar «t1»; Pvar «ts'»],
            Mat (Var (Short «ts'»))
              [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «Ex»)) [Lit (StrLit «Arity mismatch»)]);
               (Pcon (SOME (Short «::»)) [Pvar «t2»; Pvar «ts''»],
                Mat (Var (Short «ts''»))
                  [(Pcon (SOME (Short «[]»)) [],
                    Let (SOME «t») (Con (SOME (Short «PairP»)) [App AallocFixed [Var (Short «t1»); Var (Short «t2»)]])
                      (App Opapp [Var (Short «k»); Var (Short «t»)]));
                   (Pany,Con (SOME (Short «Ex»)) [Lit (StrLit «Arity mismatch»)])])])])) -/
def cons_v : v :=
  Closure (merge_env scheme_to_cake_env_env_5 init_env) (implode (lit "k"))
    (Fun (implode (lit "ts"))
      (Mat (Ident («namespace».Short (implode (lit "ts"))))
        [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
            Con (some («namespace».Short (implode (lit "Ex")))) [Lit (StrLit (implode (lit "Arity mismatch")))]),
          (Pcon (some («namespace».Short (implode (lit "::")))) [Pvar (implode (lit "t1")), Pvar (implode (lit "ts'"))],
            Mat (Ident («namespace».Short (implode (lit "ts'"))))
              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                  Con (some («namespace».Short (implode (lit "Ex")))) [Lit (StrLit (implode (lit "Arity mismatch")))]),
                (Pcon (some («namespace».Short (implode (lit "::"))))
                    [Pvar (implode (lit "t2")), Pvar (implode (lit "ts''"))],
                  Mat (Ident («namespace».Short (implode (lit "ts''"))))
                    [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                        Let (some (implode (lit "t")))
                          (Con (some («namespace».Short (implode (lit "PairP"))))
                            [App AallocFixed
                                [Ident («namespace».Short (implode (lit "t1"))),
                                  Ident («namespace».Short (implode (lit "t2")))]])
                          (App Opapp
                            [Ident («namespace».Short (implode (lit "k"))),
                              Ident («namespace».Short (implode (lit "t")))])),
                      (Pany,
                        Con (some («namespace».Short (implode (lit "Ex"))))
                          [Lit (StrLit (implode (lit "Arity mismatch")))])])])]))

/- HOL4: scheme_to_cake_env_env_6 = write «cons» cons_v scheme_to_cake_env_env_5 -/
def scheme_to_cake_env_env_6 : sem_env v := write (implode (lit "cons")) cons_v scheme_to_cake_env_env_5

/- HOL4: car_v =
  Closure (merge_env scheme_to_cake_env_env_6 init_env) «k»
    (Fun «ts»
       (Mat (Var (Short «ts»))
          [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «Ex»)) [Lit (StrLit «Arity mismatch»)]);
           (Pcon (SOME (Short «::»)) [Pvar «t»; Pvar «ts'»],
            Mat (Var (Short «ts'»))
              [(Pcon (SOME (Short «[]»)) [],
                Mat (Var (Short «t»))
                  [(Pcon (SOME (Short «PairP»)) [Pvar «pp»],
                    Let (SOME «t») (App Asub [Var (Short «pp»); Lit (IntLit 0)])
                      (App Opapp [Var (Short «k»); Var (Short «t»)]));
                   (Pany,Con (SOME (Short «Ex»)) [Lit (StrLit «Can't take car of non-pair»)])]);
               (Pany,Con (SOME (Short «Ex»)) [Lit (StrLit «Arity mismatch»)])])])) -/
def car_v : v :=
  Closure (merge_env scheme_to_cake_env_env_6 init_env) (implode (lit "k"))
    (Fun (implode (lit "ts"))
      (Mat (Ident («namespace».Short (implode (lit "ts"))))
        [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
            Con (some («namespace».Short (implode (lit "Ex")))) [Lit (StrLit (implode (lit "Arity mismatch")))]),
          (Pcon (some («namespace».Short (implode (lit "::")))) [Pvar (implode (lit "t")), Pvar (implode (lit "ts'"))],
            Mat (Ident («namespace».Short (implode (lit "ts'"))))
              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                  Mat (Ident («namespace».Short (implode (lit "t"))))
                    [(Pcon (some («namespace».Short (implode (lit "PairP")))) [Pvar (implode (lit "pp"))],
                        Let (some (implode (lit "t")))
                          (App Asub [Ident («namespace».Short (implode (lit "pp"))), Lit (IntLit (int_of_num 0))])
                          (App Opapp
                            [Ident («namespace».Short (implode (lit "k"))),
                              Ident («namespace».Short (implode (lit "t")))])),
                      (Pany,
                        Con (some («namespace».Short (implode (lit "Ex"))))
                          [Lit (StrLit (implode (lit "Can't take car of non-pair")))])]),
                (Pany,
                  Con (some («namespace».Short (implode (lit "Ex"))))
                    [Lit (StrLit (implode (lit "Arity mismatch")))])])]))

/- HOL4: scheme_to_cake_env_env_7 = write «car» car_v scheme_to_cake_env_env_6 -/
def scheme_to_cake_env_env_7 : sem_env v := write (implode (lit "car")) car_v scheme_to_cake_env_env_6

/- HOL4: cdr_v =
  Closure (merge_env scheme_to_cake_env_env_7 init_env) «k»
    (Fun «ts»
       (Mat (Var (Short «ts»))
          [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «Ex»)) [Lit (StrLit «Arity mismatch»)]);
           (Pcon (SOME (Short «::»)) [Pvar «t»; Pvar «ts'»],
            Mat (Var (Short «ts'»))
              [(Pcon (SOME (Short «[]»)) [],
                Mat (Var (Short «t»))
                  [(Pcon (SOME (Short «PairP»)) [Pvar «pp»],
                    Let (SOME «t») (App Asub [Var (Short «pp»); Lit (IntLit 1)])
                      (App Opapp [Var (Short «k»); Var (Short «t»)]));
                   (Pany,Con (SOME (Short «Ex»)) [Lit (StrLit «Can't take cdr of non-pair»)])]);
               (Pany,Con (SOME (Short «Ex»)) [Lit (StrLit «Arity mismatch»)])])])) -/
def cdr_v : v :=
  Closure (merge_env scheme_to_cake_env_env_7 init_env) (implode (lit "k"))
    (Fun (implode (lit "ts"))
      (Mat (Ident («namespace».Short (implode (lit "ts"))))
        [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
            Con (some («namespace».Short (implode (lit "Ex")))) [Lit (StrLit (implode (lit "Arity mismatch")))]),
          (Pcon (some («namespace».Short (implode (lit "::")))) [Pvar (implode (lit "t")), Pvar (implode (lit "ts'"))],
            Mat (Ident («namespace».Short (implode (lit "ts'"))))
              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                  Mat (Ident («namespace».Short (implode (lit "t"))))
                    [(Pcon (some («namespace».Short (implode (lit "PairP")))) [Pvar (implode (lit "pp"))],
                        Let (some (implode (lit "t")))
                          (App Asub [Ident («namespace».Short (implode (lit "pp"))), Lit (IntLit (int_of_num 1))])
                          (App Opapp
                            [Ident («namespace».Short (implode (lit "k"))),
                              Ident («namespace».Short (implode (lit "t")))])),
                      (Pany,
                        Con (some («namespace».Short (implode (lit "Ex"))))
                          [Lit (StrLit (implode (lit "Can't take cdr of non-pair")))])]),
                (Pany,
                  Con (some («namespace».Short (implode (lit "Ex"))))
                    [Lit (StrLit (implode (lit "Arity mismatch")))])])]))

/- HOL4: scheme_to_cake_env_env_8 = write «cdr» cdr_v scheme_to_cake_env_env_7 -/
def scheme_to_cake_env_env_8 : sem_env v := write (implode (lit "cdr")) cdr_v scheme_to_cake_env_env_7

/- HOL4: isnull_v =
  Closure (merge_env scheme_to_cake_env_env_8 init_env) «k»
    (Fun «ts»
       (Mat (Var (Short «ts»))
          [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «Ex»)) [Lit (StrLit «Arity mismatch»)]);
           (Pcon (SOME (Short «::»)) [Pvar «t»; Pvar «ts'»],
            Mat (Var (Short «ts'»))
              [(Pcon (SOME (Short «[]»)) [],
                Mat (Var (Short «t»))
                  [(Pcon (SOME (Short «Null»)) [],
                    App Opapp [Var (Short «k»); Con (SOME (Short «SBool»)) [Con (SOME (Short «True»)) []]]);
                   (Pany,App Opapp [Var (Short «k»); Con (SOME (Short «SBool»)) [Con (SOME (Short «False»)) []]])]);
               (Pany,Con (SOME (Short «Ex»)) [Lit (StrLit «Arity mismatch»)])])])) -/
def isnull_v : v :=
  Closure (merge_env scheme_to_cake_env_env_8 init_env) (implode (lit "k"))
    (Fun (implode (lit "ts"))
      (Mat (Ident («namespace».Short (implode (lit "ts"))))
        [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
            Con (some («namespace».Short (implode (lit "Ex")))) [Lit (StrLit (implode (lit "Arity mismatch")))]),
          (Pcon (some («namespace».Short (implode (lit "::")))) [Pvar (implode (lit "t")), Pvar (implode (lit "ts'"))],
            Mat (Ident («namespace».Short (implode (lit "ts'"))))
              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                  Mat (Ident («namespace».Short (implode (lit "t"))))
                    [(Pcon (some («namespace».Short (implode (lit "Null")))) [],
                        App Opapp
                          [Ident («namespace».Short (implode (lit "k"))),
                            Con (some («namespace».Short (implode (lit "SBool"))))
                              [Con (some («namespace».Short (implode (lit "True")))) []]]),
                      (Pany,
                        App Opapp
                          [Ident («namespace».Short (implode (lit "k"))),
                            Con (some («namespace».Short (implode (lit "SBool"))))
                              [Con (some («namespace».Short (implode (lit "False")))) []]])]),
                (Pany,
                  Con (some («namespace».Short (implode (lit "Ex"))))
                    [Lit (StrLit (implode (lit "Arity mismatch")))])])]))

/- HOL4: scheme_to_cake_env_env_9 = write «isnull» isnull_v scheme_to_cake_env_env_8 -/
def scheme_to_cake_env_env_9 : sem_env v := write (implode (lit "isnull")) isnull_v scheme_to_cake_env_env_8

/- HOL4: ispair_v =
  Closure (merge_env scheme_to_cake_env_env_9 init_env) «k»
    (Fun «ts»
       (Mat (Var (Short «ts»))
          [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «Ex»)) [Lit (StrLit «Arity mismatch»)]);
           (Pcon (SOME (Short «::»)) [Pvar «t»; Pvar «ts'»],
            Mat (Var (Short «ts'»))
              [(Pcon (SOME (Short «[]»)) [],
                Mat (Var (Short «t»))
                  [(Pcon (SOME (Short «PairP»)) [Pany],
                    App Opapp [Var (Short «k»); Con (SOME (Short «SBool»)) [Con (SOME (Short «True»)) []]]);
                   (Pany,App Opapp [Var (Short «k»); Con (SOME (Short «SBool»)) [Con (SOME (Short «False»)) []]])]);
               (Pany,Con (SOME (Short «Ex»)) [Lit (StrLit «Arity mismatch»)])])])) -/
def ispair_v : v :=
  Closure (merge_env scheme_to_cake_env_env_9 init_env) (implode (lit "k"))
    (Fun (implode (lit "ts"))
      (Mat (Ident («namespace».Short (implode (lit "ts"))))
        [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
            Con (some («namespace».Short (implode (lit "Ex")))) [Lit (StrLit (implode (lit "Arity mismatch")))]),
          (Pcon (some («namespace».Short (implode (lit "::")))) [Pvar (implode (lit "t")), Pvar (implode (lit "ts'"))],
            Mat (Ident («namespace».Short (implode (lit "ts'"))))
              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                  Mat (Ident («namespace».Short (implode (lit "t"))))
                    [(Pcon (some («namespace».Short (implode (lit "PairP")))) [Pany],
                        App Opapp
                          [Ident («namespace».Short (implode (lit "k"))),
                            Con (some («namespace».Short (implode (lit "SBool"))))
                              [Con (some («namespace».Short (implode (lit "True")))) []]]),
                      (Pany,
                        App Opapp
                          [Ident («namespace».Short (implode (lit "k"))),
                            Con (some («namespace».Short (implode (lit "SBool"))))
                              [Con (some («namespace».Short (implode (lit "False")))) []]])]),
                (Pany,
                  Con (some («namespace».Short (implode (lit "Ex"))))
                    [Lit (StrLit (implode (lit "Arity mismatch")))])])]))

/- HOL4: scheme_to_cake_env_env_10 = write «ispair» ispair_v scheme_to_cake_env_env_9 -/
def scheme_to_cake_env_env_10 : sem_env v := write (implode (lit "ispair")) ispair_v scheme_to_cake_env_env_9

/- HOL4: throw_v =
  Closure (merge_env scheme_to_cake_env_env_10 init_env) «k»
    (Fun «ts»
       (Mat (Var (Short «ts»))
          [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «Ex»)) [Lit (StrLit «Arity mismatch»)]);
           (Pcon (SOME (Short «::»)) [Pvar «t»; Pvar «ts'»],
            Mat (Var (Short «ts'»))
              [(Pcon (SOME (Short «[]»)) [],App Opapp [Var (Short «k»); Var (Short «t»)]);
               (Pany,Con (SOME (Short «Ex»)) [Lit (StrLit «Arity mismatch»)])])])) -/
def throw_v : v :=
  Closure (merge_env scheme_to_cake_env_env_10 init_env) (implode (lit "k"))
    (Fun (implode (lit "ts"))
      (Mat (Ident («namespace».Short (implode (lit "ts"))))
        [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
            Con (some («namespace».Short (implode (lit "Ex")))) [Lit (StrLit (implode (lit "Arity mismatch")))]),
          (Pcon (some («namespace».Short (implode (lit "::")))) [Pvar (implode (lit "t")), Pvar (implode (lit "ts'"))],
            Mat (Ident («namespace».Short (implode (lit "ts'"))))
              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "k"))), Ident («namespace».Short (implode (lit "t")))]),
                (Pany,
                  Con (some («namespace».Short (implode (lit "Ex"))))
                    [Lit (StrLit (implode (lit "Arity mismatch")))])])]))

/- HOL4: scheme_to_cake_env_env_11 = write «throw» throw_v scheme_to_cake_env_env_10 -/
def scheme_to_cake_env_env_11 : sem_env v := write (implode (lit "throw")) throw_v scheme_to_cake_env_env_10

/- HOL4: allocate_list_v =
  Recclosure (merge_env scheme_to_cake_env_env_11 init_env)
    [(«allocate_list»,«ts»,
      Mat (Var (Short «ts»))
        [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «Null»)) []);
         (Pcon (SOME (Short «::»)) [Pvar «t»; Pvar «ts'»],
          Con (SOME (Short «PairP»))
            [App AallocFixed [Var (Short «t»); App Opapp [Var (Short «allocate_list»); Var (Short «ts'»)]]])])]
    «allocate_list» -/
def allocate_list_v : v :=
  Recclosure (merge_env scheme_to_cake_env_env_11 init_env)
    [(implode (lit "allocate_list"), implode (lit "ts"),
        Mat (Ident («namespace».Short (implode (lit "ts"))))
          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
              Con (some («namespace».Short (implode (lit "Null")))) []),
            (Pcon (some («namespace».Short (implode (lit "::"))))
                [Pvar (implode (lit "t")), Pvar (implode (lit "ts'"))],
              Con (some («namespace».Short (implode (lit "PairP"))))
                [App AallocFixed
                    [Ident («namespace».Short (implode (lit "t"))),
                      App Opapp
                        [Ident («namespace».Short (implode (lit "allocate_list"))),
                          Ident («namespace».Short (implode (lit "ts'")))]]])])]
    (implode (lit "allocate_list"))

/- HOL4: scheme_to_cake_env_env_12 = write «allocate_list» allocate_list_v scheme_to_cake_env_env_11 -/
def scheme_to_cake_env_env_12 : sem_env v :=
  write (implode (lit "allocate_list")) allocate_list_v scheme_to_cake_env_env_11

/- HOL4: app_v =
  Recclosure (merge_env scheme_to_cake_env_env_12 init_env)
    [(«callcc»,«k»,
      Fun «ts»
        (Mat (Var (Short «ts»))
           [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «Ex»)) [Lit (StrLit «Arity mismatch»)]);
            (Pcon (SOME (Short «::»)) [Pvar «t»; Pvar «ts»],
             Mat (Var (Short «ts»))
               [(Pcon (SOME (Short «[]»)) [],
                 Let (SOME «k'»)
                   (Fun «t0»
                      (App Opapp
                         [App Opapp [App Opapp [Var (Short «app»); Var (Short «k»)]; Var (Short «t»)];
                          Con (SOME (Short «::»)) [Var (Short «t0»); Con (SOME (Short «[]»)) []]]))
                   (App Opapp [Var (Short «k'»); Con (SOME (Short «Throw»)) [Var (Short «k»)]]));
                (Pany,Con (SOME (Short «Ex»)) [Lit (StrLit «Arity mismatch»)])])]));
     («app»,«k»,
      Fun «fn»
        (Mat (Var (Short «fn»))
           [(Pcon (SOME (Short «Prim»)) [Pcon (SOME (Short «SAdd»)) []],
             App Opapp [App Opapp [Var (Short «sadd»); Var (Short «k»)]; Lit (IntLit 0)]);
            (Pcon (SOME (Short «Prim»)) [Pcon (SOME (Short «SMul»)) []],
             App Opapp [App Opapp [Var (Short «smul»); Var (Short «k»)]; Lit (IntLit 1)]);
            (Pcon (SOME (Short «Prim»)) [Pcon (SOME (Short «SMinus»)) []],
             App Opapp [Var (Short «sminus»); Var (Short «k»)]);
            (Pcon (SOME (Short «Prim»)) [Pcon (SOME (Short «SEqv»)) []],App Opapp [Var (Short «seqv»); Var (Short «k»)]);
            (Pcon (SOME (Short «Prim»)) [Pcon (SOME (Short «Cons»)) []],App Opapp [Var (Short «cons»); Var (Short «k»)]);
            (Pcon (SOME (Short «Prim»)) [Pcon (SOME (Short «Car»)) []],App Opapp [Var (Short «car»); Var (Short «k»)]);
            (Pcon (SOME (Short «Prim»)) [Pcon (SOME (Short «Cdr»)) []],App Opapp [Var (Short «cdr»); Var (Short «k»)]);
            (Pcon (SOME (Short «Prim»)) [Pcon (SOME (Short «IsNull»)) []],
             App Opapp [Var (Short «isnull»); Var (Short «k»)]);
            (Pcon (SOME (Short «Prim»)) [Pcon (SOME (Short «IsPair»)) []],
             App Opapp [Var (Short «ispair»); Var (Short «k»)]);
            (Pcon (SOME (Short «Prim»)) [Pcon (SOME (Short «CallCC»)) []],
             App Opapp [Var (Short «callcc»); Var (Short «k»)]);
            (Pcon (SOME (Short «Proc»)) [Pvar «e»],App Opapp [Var (Short «e»); Var (Short «k»)]);
            (Pcon (SOME (Short «Throw»)) [Pvar «k'»],App Opapp [Var (Short «throw»); Var (Short «k'»)]);
            (Pany,Fun «_» (Con (SOME (Short «Ex»)) [Lit (StrLit «Not a procedure»)]))]))] «app» -/
def app_v : v :=
  Recclosure (merge_env scheme_to_cake_env_env_12 init_env)
    [(implode (lit "callcc"), implode (lit "k"),
        Fun (implode (lit "ts"))
          (Mat (Ident («namespace».Short (implode (lit "ts"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                Con (some («namespace».Short (implode (lit "Ex")))) [Lit (StrLit (implode (lit "Arity mismatch")))]),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "t")), Pvar (implode (lit "ts"))],
                Mat (Ident («namespace».Short (implode (lit "ts"))))
                  [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                      Let (some (implode (lit "k'")))
                        (Fun (implode (lit "t0"))
                          (App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "app"))),
                                      Ident («namespace».Short (implode (lit "k")))],
                                  Ident («namespace».Short (implode (lit "t")))],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Ident («namespace».Short (implode (lit "t0"))),
                                  Con (some («namespace».Short (implode (lit "[]")))) []]]))
                        (App Opapp
                          [Ident («namespace».Short (implode (lit "k'"))),
                            Con (some («namespace».Short (implode (lit "Throw"))))
                              [Ident («namespace».Short (implode (lit "k")))]])),
                    (Pany,
                      Con (some («namespace».Short (implode (lit "Ex"))))
                        [Lit (StrLit (implode (lit "Arity mismatch")))])])])),
      (implode (lit "app"), implode (lit "k"),
        Fun (implode (lit "fn"))
          (Mat (Ident («namespace».Short (implode (lit "fn"))))
            [(Pcon (some («namespace».Short (implode (lit "Prim"))))
                  [Pcon (some («namespace».Short (implode (lit "SAdd")))) []],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "sadd"))), Ident («namespace».Short (implode (lit "k")))],
                    Lit (IntLit (int_of_num 0))]),
              (Pcon (some («namespace».Short (implode (lit "Prim"))))
                  [Pcon (some («namespace».Short (implode (lit "SMul")))) []],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "smul"))), Ident («namespace».Short (implode (lit "k")))],
                    Lit (IntLit (int_of_num 1))]),
              (Pcon (some («namespace».Short (implode (lit "Prim"))))
                  [Pcon (some («namespace».Short (implode (lit "SMinus")))) []],
                App Opapp
                  [Ident («namespace».Short (implode (lit "sminus"))), Ident («namespace».Short (implode (lit "k")))]),
              (Pcon (some («namespace».Short (implode (lit "Prim"))))
                  [Pcon (some («namespace».Short (implode (lit "SEqv")))) []],
                App Opapp
                  [Ident («namespace».Short (implode (lit "seqv"))), Ident («namespace».Short (implode (lit "k")))]),
              (Pcon (some («namespace».Short (implode (lit "Prim"))))
                  [Pcon (some («namespace».Short (implode (lit "Cons")))) []],
                App Opapp
                  [Ident («namespace».Short (implode (lit "cons"))), Ident («namespace».Short (implode (lit "k")))]),
              (Pcon (some («namespace».Short (implode (lit "Prim"))))
                  [Pcon (some («namespace».Short (implode (lit "Car")))) []],
                App Opapp
                  [Ident («namespace».Short (implode (lit "car"))), Ident («namespace».Short (implode (lit "k")))]),
              (Pcon (some («namespace».Short (implode (lit "Prim"))))
                  [Pcon (some («namespace».Short (implode (lit "Cdr")))) []],
                App Opapp
                  [Ident («namespace».Short (implode (lit "cdr"))), Ident («namespace».Short (implode (lit "k")))]),
              (Pcon (some («namespace».Short (implode (lit "Prim"))))
                  [Pcon (some («namespace».Short (implode (lit "IsNull")))) []],
                App Opapp
                  [Ident («namespace».Short (implode (lit "isnull"))), Ident («namespace».Short (implode (lit "k")))]),
              (Pcon (some («namespace».Short (implode (lit "Prim"))))
                  [Pcon (some («namespace».Short (implode (lit "IsPair")))) []],
                App Opapp
                  [Ident («namespace».Short (implode (lit "ispair"))), Ident («namespace».Short (implode (lit "k")))]),
              (Pcon (some («namespace».Short (implode (lit "Prim"))))
                  [Pcon (some («namespace».Short (implode (lit "CallCC")))) []],
                App Opapp
                  [Ident («namespace».Short (implode (lit "callcc"))), Ident («namespace».Short (implode (lit "k")))]),
              (Pcon (some («namespace».Short (implode (lit "Proc")))) [Pvar (implode (lit "e"))],
                App Opapp
                  [Ident («namespace».Short (implode (lit "e"))), Ident («namespace».Short (implode (lit "k")))]),
              (Pcon (some («namespace».Short (implode (lit "Throw")))) [Pvar (implode (lit "k'"))],
                App Opapp
                  [Ident («namespace».Short (implode (lit "throw"))), Ident («namespace».Short (implode (lit "k'")))]),
              (Pany,
                Fun (implode (lit "_"))
                  (Con (some («namespace».Short (implode (lit "Ex"))))
                    [Lit (StrLit (implode (lit "Not a procedure")))]))]))]
    (implode (lit "app"))

/- HOL4: callcc_v =
  Recclosure (merge_env scheme_to_cake_env_env_12 init_env)
    [(«callcc»,«k»,
      Fun «ts»
        (Mat (Var (Short «ts»))
           [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «Ex»)) [Lit (StrLit «Arity mismatch»)]);
            (Pcon (SOME (Short «::»)) [Pvar «t»; Pvar «ts»],
             Mat (Var (Short «ts»))
               [(Pcon (SOME (Short «[]»)) [],
                 Let (SOME «k'»)
                   (Fun «t0»
                      (App Opapp
                         [App Opapp [App Opapp [Var (Short «app»); Var (Short «k»)]; Var (Short «t»)];
                          Con (SOME (Short «::»)) [Var (Short «t0»); Con (SOME (Short «[]»)) []]]))
                   (App Opapp [Var (Short «k'»); Con (SOME (Short «Throw»)) [Var (Short «k»)]]));
                (Pany,Con (SOME (Short «Ex»)) [Lit (StrLit «Arity mismatch»)])])]));
     («app»,«k»,
      Fun «fn»
        (Mat (Var (Short «fn»))
           [(Pcon (SOME (Short «Prim»)) [Pcon (SOME (Short «SAdd»)) []],
             App Opapp [App Opapp [Var (Short «sadd»); Var (Short «k»)]; Lit (IntLit 0)]);
            (Pcon (SOME (Short «Prim»)) [Pcon (SOME (Short «SMul»)) []],
             App Opapp [App Opapp [Var (Short «smul»); Var (Short «k»)]; Lit (IntLit 1)]);
            (Pcon (SOME (Short «Prim»)) [Pcon (SOME (Short «SMinus»)) []],
             App Opapp [Var (Short «sminus»); Var (Short «k»)]);
            (Pcon (SOME (Short «Prim»)) [Pcon (SOME (Short «SEqv»)) []],App Opapp [Var (Short «seqv»); Var (Short «k»)]);
            (Pcon (SOME (Short «Prim»)) [Pcon (SOME (Short «Cons»)) []],App Opapp [Var (Short «cons»); Var (Short «k»)]);
            (Pcon (SOME (Short «Prim»)) [Pcon (SOME (Short «Car»)) []],App Opapp [Var (Short «car»); Var (Short «k»)]);
            (Pcon (SOME (Short «Prim»)) [Pcon (SOME (Short «Cdr»)) []],App Opapp [Var (Short «cdr»); Var (Short «k»)]);
            (Pcon (SOME (Short «Prim»)) [Pcon (SOME (Short «IsNull»)) []],
             App Opapp [Var (Short «isnull»); Var (Short «k»)]);
            (Pcon (SOME (Short «Prim»)) [Pcon (SOME (Short «IsPair»)) []],
             App Opapp [Var (Short «ispair»); Var (Short «k»)]);
            (Pcon (SOME (Short «Prim»)) [Pcon (SOME (Short «CallCC»)) []],
             App Opapp [Var (Short «callcc»); Var (Short «k»)]);
            (Pcon (SOME (Short «Proc»)) [Pvar «e»],App Opapp [Var (Short «e»); Var (Short «k»)]);
            (Pcon (SOME (Short «Throw»)) [Pvar «k'»],App Opapp [Var (Short «throw»); Var (Short «k'»)]);
            (Pany,Fun «_» (Con (SOME (Short «Ex»)) [Lit (StrLit «Not a procedure»)]))]))] «callcc» -/
def callcc_v : v :=
  Recclosure (merge_env scheme_to_cake_env_env_12 init_env)
    [(implode (lit "callcc"), implode (lit "k"),
        Fun (implode (lit "ts"))
          (Mat (Ident («namespace».Short (implode (lit "ts"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                Con (some («namespace».Short (implode (lit "Ex")))) [Lit (StrLit (implode (lit "Arity mismatch")))]),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "t")), Pvar (implode (lit "ts"))],
                Mat (Ident («namespace».Short (implode (lit "ts"))))
                  [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                      Let (some (implode (lit "k'")))
                        (Fun (implode (lit "t0"))
                          (App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "app"))),
                                      Ident («namespace».Short (implode (lit "k")))],
                                  Ident («namespace».Short (implode (lit "t")))],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Ident («namespace».Short (implode (lit "t0"))),
                                  Con (some («namespace».Short (implode (lit "[]")))) []]]))
                        (App Opapp
                          [Ident («namespace».Short (implode (lit "k'"))),
                            Con (some («namespace».Short (implode (lit "Throw"))))
                              [Ident («namespace».Short (implode (lit "k")))]])),
                    (Pany,
                      Con (some («namespace».Short (implode (lit "Ex"))))
                        [Lit (StrLit (implode (lit "Arity mismatch")))])])])),
      (implode (lit "app"), implode (lit "k"),
        Fun (implode (lit "fn"))
          (Mat (Ident («namespace».Short (implode (lit "fn"))))
            [(Pcon (some («namespace».Short (implode (lit "Prim"))))
                  [Pcon (some («namespace».Short (implode (lit "SAdd")))) []],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "sadd"))), Ident («namespace».Short (implode (lit "k")))],
                    Lit (IntLit (int_of_num 0))]),
              (Pcon (some («namespace».Short (implode (lit "Prim"))))
                  [Pcon (some («namespace».Short (implode (lit "SMul")))) []],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "smul"))), Ident («namespace».Short (implode (lit "k")))],
                    Lit (IntLit (int_of_num 1))]),
              (Pcon (some («namespace».Short (implode (lit "Prim"))))
                  [Pcon (some («namespace».Short (implode (lit "SMinus")))) []],
                App Opapp
                  [Ident («namespace».Short (implode (lit "sminus"))), Ident («namespace».Short (implode (lit "k")))]),
              (Pcon (some («namespace».Short (implode (lit "Prim"))))
                  [Pcon (some («namespace».Short (implode (lit "SEqv")))) []],
                App Opapp
                  [Ident («namespace».Short (implode (lit "seqv"))), Ident («namespace».Short (implode (lit "k")))]),
              (Pcon (some («namespace».Short (implode (lit "Prim"))))
                  [Pcon (some («namespace».Short (implode (lit "Cons")))) []],
                App Opapp
                  [Ident («namespace».Short (implode (lit "cons"))), Ident («namespace».Short (implode (lit "k")))]),
              (Pcon (some («namespace».Short (implode (lit "Prim"))))
                  [Pcon (some («namespace».Short (implode (lit "Car")))) []],
                App Opapp
                  [Ident («namespace».Short (implode (lit "car"))), Ident («namespace».Short (implode (lit "k")))]),
              (Pcon (some («namespace».Short (implode (lit "Prim"))))
                  [Pcon (some («namespace».Short (implode (lit "Cdr")))) []],
                App Opapp
                  [Ident («namespace».Short (implode (lit "cdr"))), Ident («namespace».Short (implode (lit "k")))]),
              (Pcon (some («namespace».Short (implode (lit "Prim"))))
                  [Pcon (some («namespace».Short (implode (lit "IsNull")))) []],
                App Opapp
                  [Ident («namespace».Short (implode (lit "isnull"))), Ident («namespace».Short (implode (lit "k")))]),
              (Pcon (some («namespace».Short (implode (lit "Prim"))))
                  [Pcon (some («namespace».Short (implode (lit "IsPair")))) []],
                App Opapp
                  [Ident («namespace».Short (implode (lit "ispair"))), Ident («namespace».Short (implode (lit "k")))]),
              (Pcon (some («namespace».Short (implode (lit "Prim"))))
                  [Pcon (some («namespace».Short (implode (lit "CallCC")))) []],
                App Opapp
                  [Ident («namespace».Short (implode (lit "callcc"))), Ident («namespace».Short (implode (lit "k")))]),
              (Pcon (some («namespace».Short (implode (lit "Proc")))) [Pvar (implode (lit "e"))],
                App Opapp
                  [Ident («namespace».Short (implode (lit "e"))), Ident («namespace».Short (implode (lit "k")))]),
              (Pcon (some («namespace».Short (implode (lit "Throw")))) [Pvar (implode (lit "k'"))],
                App Opapp
                  [Ident («namespace».Short (implode (lit "throw"))), Ident («namespace».Short (implode (lit "k'")))]),
              (Pany,
                Fun (implode (lit "_"))
                  (Con (some («namespace».Short (implode (lit "Ex"))))
                    [Lit (StrLit (implode (lit "Not a procedure")))]))]))]
    (implode (lit "callcc"))

/- HOL4: scheme_to_cake_env_env_13 = write «callcc» callcc_v (write «app» app_v scheme_to_cake_env_env_12) -/
def scheme_to_cake_env_env_13 : sem_env v :=
  write (implode (lit "callcc")) callcc_v (write (implode (lit "app")) app_v scheme_to_cake_env_env_12)

/- HOL4: ∀ffi po.
    scheme_to_cake_env_st_1 (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 5; next_exn_stamp := 4; eval_state := NONE;
      ptr_eq_oracle := po; eval_oracle := K (F,K (K (K 0)))|> -/
def scheme_to_cake_env_st_1 {α : Type} [Nonempty α] : ffi_state α × (Nat → Nat → Prop) → state α
  | (ffi, po) =>
    {
      clock := 0, refs := [], ffi := ffi, next_type_stamp := 5, next_exn_stamp := 4, eval_state := none,
      ptr_eq_oracle := po, eval_oracle := K (False, K (K (K 0))) : state α }

/- HOL4: ∀ffi po.
    scheme_to_cake_env_st (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 3; next_exn_stamp := 4; eval_state := NONE;
      ptr_eq_oracle := po; eval_oracle := K (F,K (K (K 0)))|> -/
def scheme_to_cake_env_st {α : Type} [Nonempty α] : ffi_state α × (Nat → Nat → Prop) → state α
  | (ffi, po) =>
    {
      clock := 0, refs := [], ffi := ffi, next_type_stamp := 3, next_exn_stamp := 4, eval_state := none,
      ptr_eq_oracle := po, eval_oracle := K (False, K (K (K 0))) : state α }

/- HOL4: ∀ffi po.
    scheme_to_cake_env_st_0 (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 4; next_exn_stamp := 4; eval_state := NONE;
      ptr_eq_oracle := po; eval_oracle := K (F,K (K (K 0)))|> -/
def scheme_to_cake_env_st_0 {α : Type} [Nonempty α] : ffi_state α × (Nat → Nat → Prop) → state α
  | (ffi, po) =>
    {
      clock := 0, refs := [], ffi := ffi, next_type_stamp := 4, next_exn_stamp := 4, eval_state := none,
      ptr_eq_oracle := po, eval_oracle := K (False, K (K (K 0))) : state α }

/- HOL4: scheme_to_cake_env = merge_env scheme_to_cake_env_env_13 init_env -/
def scheme_to_cake_env : sem_env v := merge_env scheme_to_cake_env_env_13 init_env

end scheme_to_cake_env
