import CakeML.Compiler.Scheme.Translation.Generated.SchemeCompilerProg4
noncomputable section
open Classical
set_option linter.unusedVariables false

namespace scheme_compilerProg
open HOL
open AstProg (DEC_TYPE)
open ast (Andalso App Arith CharT Compare Con Equality Explode FromTo Fun If Implode IntLit IntT Leq Let ListAppend Log Lt Mat Opapp Orelse Pcon Pvar Raise StrLit Strcat Test Word8 arith dec lop op opb pat prim_type test)
open basisProg (basisProg_env_9)
open ml_prog (eval_rel init_env merge_env write write_cons)
open ml_translator (CHAR INT LIST_TYPE PAIR_TYPE STRING_TYPE build_state no_change_refs)
open mlint (num_to_str)
open mlstring (explode implode mlstring strcat)
open scheme_ast (prim)
open scheme_parsing (cons_ast cons_ast_bindings cons_ast_list cons_formals delimits_next end_line lexer pair_to_list parse parse_to_ast read_bool read_num read_word token)
open scheme_to_cake (scheme_basis scheme_basis_app scheme_basis_list scheme_basis_types static_scope_check)
open scheme_values (head)
open semanticPrimitives (Closure Conv Recclosure TypeStamp sem_env stamp state store_v)
open std_prelude (OPTION_TYPE)

/- HOL4: scheme_compilerProg_env_18 =
  write «cons_ast» cons_ast_v
    (write «cons_ast_list» cons_ast_list_v (write «cons_ast_bindings» cons_ast_bindings_v scheme_compilerProg_env_17)) -/
def scheme_compilerProg_env_18 : sem_env semanticPrimitives.v :=
  write (implode (lit "cons_ast")) cons_ast_v
    (write (implode (lit "cons_ast_list")) cons_ast_list_v
      (write (implode (lit "cons_ast_bindings")) cons_ast_bindings_v scheme_compilerProg_env_17))

/- HOL4: empty_1_v =
  Closure (merge_env scheme_compilerProg_env_18 init_env) «v1_x_»
    (App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]) -/
def empty_1_v : semanticPrimitives.v :=
  Closure (merge_env scheme_compilerProg_env_18 init_env) (implode (lit "v1_x_"))
    (App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))])

/- HOL4: scheme_compilerProg_env_19 = write «empty_1» empty_1_v scheme_compilerProg_env_18 -/
def scheme_compilerProg_env_19 : sem_env semanticPrimitives.v :=
  write (implode (lit "empty_1")) empty_1_v scheme_compilerProg_env_18

/- HOL4: static_scope_check_v =
  Closure (merge_env scheme_compilerProg_env_19 init_env) «v1»
    (If (App Opapp [App Opapp [Var (Short «static_scope»); Var (Short «empty_1»)]; Var (Short «v1»)])
       (Con (SOME (Short «Inr»)) [Var (Short «v1»)])
       (Con (SOME (Short «Inl»)) [Lit (StrLit «Not statically scoped or duplicate parameter in lambda or letrec»)])) -/
def static_scope_check_v : semanticPrimitives.v :=
  Closure (merge_env scheme_compilerProg_env_19 init_env) (implode (lit "v1"))
    (If
      (App Opapp
        [App Opapp
            [ast.Ident («namespace».Short (implode (lit "static_scope"))),
              ast.Ident («namespace».Short (implode (lit "empty_1")))],
          ast.Ident («namespace».Short (implode (lit "v1")))])
      (Con (some («namespace».Short (implode (lit "Inr")))) [ast.Ident («namespace».Short (implode (lit "v1")))])
      (Con (some («namespace».Short (implode (lit "Inl"))))
        [ast.Lit (StrLit (implode (lit "Not statically scoped or duplicate parameter in lambda or letrec")))]))

/- HOL4: scheme_compilerProg_env_20 = write «static_scope_check» static_scope_check_v scheme_compilerProg_env_19 -/
def scheme_compilerProg_env_20 : sem_env semanticPrimitives.v :=
  write (implode (lit "static_scope_check")) static_scope_check_v scheme_compilerProg_env_19

/- HOL4: parse_to_ast_v =
  Closure (merge_env scheme_compilerProg_env_20 init_env) «v5»
    (Mat (App Opapp [Var (Short «lexer»); Var (Short «v5»)])
       [(Pcon (SOME (Short «Inl»)) [Pvar «v1»],Con (SOME (Short «Inl»)) [Var (Short «v1»)]);
        (Pcon (SOME (Short «Inr»)) [Pvar «v4»],
         Mat
           (App Opapp
              [App Opapp [App Opapp [Var (Short «parse_1»); Var (Short «v4»)]; Con (SOME (Short «Nil_1»)) []];
               Con (SOME (Short «[]»)) []])
           [(Pcon (SOME (Short «Inl»)) [Pvar «v2»],Con (SOME (Short «Inl»)) [Var (Short «v2»)]);
            (Pcon (SOME (Short «Inr»)) [Pvar «v3»],
             App Opapp [Var (Short «cons_ast»); App Opapp [Var (Short «head»); Var (Short «v3»)]])])]) -/
def parse_to_ast_v : semanticPrimitives.v :=
  Closure (merge_env scheme_compilerProg_env_20 init_env) (implode (lit "v5"))
    (Mat
      (App Opapp
        [ast.Ident («namespace».Short (implode (lit "lexer"))), ast.Ident («namespace».Short (implode (lit "v5")))])
      [(Pcon (some («namespace».Short (implode (lit "Inl")))) [Pvar (implode (lit "v1"))],
          Con (some («namespace».Short (implode (lit "Inl")))) [ast.Ident («namespace».Short (implode (lit "v1")))]),
        (Pcon (some («namespace».Short (implode (lit "Inr")))) [Pvar (implode (lit "v4"))],
          Mat
            (App Opapp
              [App Opapp
                  [App Opapp
                      [ast.Ident («namespace».Short (implode (lit "parse_1"))),
                        ast.Ident («namespace».Short (implode (lit "v4")))],
                    Con (some («namespace».Short (implode (lit "Nil_1")))) []],
                Con (some («namespace».Short (implode (lit "[]")))) []])
            [(Pcon (some («namespace».Short (implode (lit "Inl")))) [Pvar (implode (lit "v2"))],
                Con (some («namespace».Short (implode (lit "Inl"))))
                  [ast.Ident («namespace».Short (implode (lit "v2")))]),
              (Pcon (some («namespace».Short (implode (lit "Inr")))) [Pvar (implode (lit "v3"))],
                App Opapp
                  [ast.Ident («namespace».Short (implode (lit "cons_ast"))),
                    App Opapp
                      [ast.Ident («namespace».Short (implode (lit "head"))),
                        ast.Ident («namespace».Short (implode (lit "v3")))]])])])

/- HOL4: scheme_compilerProg_env_21 = write «parse_to_ast» parse_to_ast_v scheme_compilerProg_env_20 -/
def scheme_compilerProg_env_21 : sem_env semanticPrimitives.v :=
  write (implode (lit "parse_to_ast")) parse_to_ast_v scheme_compilerProg_env_20

/- HOL4: lit_to_ml_val_v =
  Closure (merge_env scheme_compilerProg_env_21 init_env) «v4»
    (Mat (Var (Short «v4»))
       [(Pcon (SOME (Short «Litprim»)) [Pvar «v1»],
         Con (SOME (Long «Ast» (Short «Con»)))
           [Con (SOME (Short «Some»)) [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «Prim»)]];
            Con (SOME (Short «::»))
              [Mat (Var (Short «v1»))
                 [(Pcon (SOME (Short «Sadd»)) [],
                   Con (SOME (Long «Ast» (Short «Con»)))
                     [Con (SOME (Short «Some»)) [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «SAdd»)]];
                      Con (SOME (Short «[]»)) []]);
                  (Pcon (SOME (Short «Smul»)) [],
                   Con (SOME (Long «Ast» (Short «Con»)))
                     [Con (SOME (Short «Some»)) [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «SMul»)]];
                      Con (SOME (Short «[]»)) []]);
                  (Pcon (SOME (Short «Sminus»)) [],
                   Con (SOME (Long «Ast» (Short «Con»)))
                     [Con (SOME (Short «Some»)) [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «SMinus»)]];
                      Con (SOME (Short «[]»)) []]);
                  (Pcon (SOME (Short «Seqv»)) [],
                   Con (SOME (Long «Ast» (Short «Con»)))
                     [Con (SOME (Short «Some»)) [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «SEqv»)]];
                      Con (SOME (Short «[]»)) []]);
                  (Pcon (SOME (Short «Callcc»)) [],
                   Con (SOME (Long «Ast» (Short «Con»)))
                     [Con (SOME (Short «Some»)) [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «CallCC»)]];
                      Con (SOME (Short «[]»)) []]);
                  (Pcon (SOME (Short «Cons»)) [],
                   Con (SOME (Long «Ast» (Short «Con»)))
                     [Con (SOME (Short «Some»)) [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «Cons»)]];
                      Con (SOME (Short «[]»)) []]);
                  (Pcon (SOME (Short «Car»)) [],
                   Con (SOME (Long «Ast» (Short «Con»)))
                     [Con (SOME (Short «Some»)) [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «Car»)]];
                      Con (SOME (Short «[]»)) []]);
                  (Pcon (SOME (Short «Cdr»)) [],
                   Con (SOME (Long «Ast» (Short «Con»)))
                     [Con (SOME (Short «Some»)) [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «Cdr»)]];
                      Con (SOME (Short «[]»)) []]);
                  (Pcon (SOME (Short «Isnull»)) [],
                   Con (SOME (Long «Ast» (Short «Con»)))
                     [Con (SOME (Short «Some»)) [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «IsNull»)]];
                      Con (SOME (Short «[]»)) []]);
                  (Pcon (SOME (Short «Ispair»)) [],
                   Con (SOME (Long «Ast» (Short «Con»)))
                     [Con (SOME (Short «Some»)) [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «IsPair»)]];
                      Con (SOME (Short «[]»)) []])]; Con (SOME (Short «[]»)) []]]);
        (Pcon (SOME (Short «Litnum»)) [Pvar «v2»],
         Con (SOME (Long «Ast» (Short «Con»)))
           [Con (SOME (Short «Some»)) [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «SNum»)]];
            Con (SOME (Short «::»))
              [Con (SOME (Long «Ast» (Short «Lit»))) [Con (SOME (Long «Ast» (Short «Intlit»))) [Var (Short «v2»)]];
               Con (SOME (Short «[]»)) []]]);
        (Pcon (SOME (Short «Litbool»)) [Pvar «v3»],
         Con (SOME (Long «Ast» (Short «Con»)))
           [Con (SOME (Short «Some»)) [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «SBool»)]];
            Con (SOME (Short «::»))
              [Con (SOME (Long «Ast» (Short «Con»)))
                 [Con (SOME (Short «Some»))
                    [Con (SOME (Long «Ast» (Short «Short»)))
                       [If (Var (Short «v3»)) (Lit (StrLit «True»)) (Lit (StrLit «False»))]];
                  Con (SOME (Short «[]»)) []]; Con (SOME (Short «[]»)) []]]);
        (Pcon (SOME (Short «Litnull»)) [],
         Con (SOME (Long «Ast» (Short «Con»)))
           [Con (SOME (Short «Some»)) [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «Null»)]];
            Con (SOME (Short «[]»)) []])]) -/
def lit_to_ml_val_v : semanticPrimitives.v :=
  Closure (merge_env scheme_compilerProg_env_21 init_env) (implode (lit "v4"))
    (Mat (ast.Ident («namespace».Short (implode (lit "v4"))))
      [(Pcon (some («namespace».Short (implode (lit "Litprim")))) [Pvar (implode (lit "v1"))],
          Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Con")))))
            [Con (some («namespace».Short (implode (lit "Some"))))
                [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Short")))))
                    [ast.Lit (StrLit (implode (lit "Prim")))]],
              Con (some («namespace».Short (implode (lit "::"))))
                [Mat (ast.Ident («namespace».Short (implode (lit "v1"))))
                    [(Pcon (some («namespace».Short (implode (lit "Sadd")))) [],
                        Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Con")))))
                          [Con (some («namespace».Short (implode (lit "Some"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "Ast"))
                                      («namespace».Short (implode (lit "Short")))))
                                  [ast.Lit (StrLit (implode (lit "SAdd")))]],
                            Con (some («namespace».Short (implode (lit "[]")))) []]),
                      (Pcon (some («namespace».Short (implode (lit "Smul")))) [],
                        Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Con")))))
                          [Con (some («namespace».Short (implode (lit "Some"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "Ast"))
                                      («namespace».Short (implode (lit "Short")))))
                                  [ast.Lit (StrLit (implode (lit "SMul")))]],
                            Con (some («namespace».Short (implode (lit "[]")))) []]),
                      (Pcon (some («namespace».Short (implode (lit "Sminus")))) [],
                        Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Con")))))
                          [Con (some («namespace».Short (implode (lit "Some"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "Ast"))
                                      («namespace».Short (implode (lit "Short")))))
                                  [ast.Lit (StrLit (implode (lit "SMinus")))]],
                            Con (some («namespace».Short (implode (lit "[]")))) []]),
                      (Pcon (some («namespace».Short (implode (lit "Seqv")))) [],
                        Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Con")))))
                          [Con (some («namespace».Short (implode (lit "Some"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "Ast"))
                                      («namespace».Short (implode (lit "Short")))))
                                  [ast.Lit (StrLit (implode (lit "SEqv")))]],
                            Con (some («namespace».Short (implode (lit "[]")))) []]),
                      (Pcon (some («namespace».Short (implode (lit "Callcc")))) [],
                        Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Con")))))
                          [Con (some («namespace».Short (implode (lit "Some"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "Ast"))
                                      («namespace».Short (implode (lit "Short")))))
                                  [ast.Lit (StrLit (implode (lit "CallCC")))]],
                            Con (some («namespace».Short (implode (lit "[]")))) []]),
                      (Pcon (some («namespace».Short (implode (lit "Cons")))) [],
                        Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Con")))))
                          [Con (some («namespace».Short (implode (lit "Some"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "Ast"))
                                      («namespace».Short (implode (lit "Short")))))
                                  [ast.Lit (StrLit (implode (lit "Cons")))]],
                            Con (some («namespace».Short (implode (lit "[]")))) []]),
                      (Pcon (some («namespace».Short (implode (lit "Car")))) [],
                        Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Con")))))
                          [Con (some («namespace».Short (implode (lit "Some"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "Ast"))
                                      («namespace».Short (implode (lit "Short")))))
                                  [ast.Lit (StrLit (implode (lit "Car")))]],
                            Con (some («namespace».Short (implode (lit "[]")))) []]),
                      (Pcon (some («namespace».Short (implode (lit "Cdr")))) [],
                        Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Con")))))
                          [Con (some («namespace».Short (implode (lit "Some"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "Ast"))
                                      («namespace».Short (implode (lit "Short")))))
                                  [ast.Lit (StrLit (implode (lit "Cdr")))]],
                            Con (some («namespace».Short (implode (lit "[]")))) []]),
                      (Pcon (some («namespace».Short (implode (lit "Isnull")))) [],
                        Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Con")))))
                          [Con (some («namespace».Short (implode (lit "Some"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "Ast"))
                                      («namespace».Short (implode (lit "Short")))))
                                  [ast.Lit (StrLit (implode (lit "IsNull")))]],
                            Con (some («namespace».Short (implode (lit "[]")))) []]),
                      (Pcon (some («namespace».Short (implode (lit "Ispair")))) [],
                        Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Con")))))
                          [Con (some («namespace».Short (implode (lit "Some"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "Ast"))
                                      («namespace».Short (implode (lit "Short")))))
                                  [ast.Lit (StrLit (implode (lit "IsPair")))]],
                            Con (some («namespace».Short (implode (lit "[]")))) []])],
                  Con (some («namespace».Short (implode (lit "[]")))) []]]),
        (Pcon (some («namespace».Short (implode (lit "Litnum")))) [Pvar (implode (lit "v2"))],
          Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Con")))))
            [Con (some («namespace».Short (implode (lit "Some"))))
                [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Short")))))
                    [ast.Lit (StrLit (implode (lit "SNum")))]],
              Con (some («namespace».Short (implode (lit "::"))))
                [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lit")))))
                    [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Intlit")))))
                        [ast.Ident («namespace».Short (implode (lit "v2")))]],
                  Con (some («namespace».Short (implode (lit "[]")))) []]]),
        (Pcon (some («namespace».Short (implode (lit "Litbool")))) [Pvar (implode (lit "v3"))],
          Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Con")))))
            [Con (some («namespace».Short (implode (lit "Some"))))
                [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Short")))))
                    [ast.Lit (StrLit (implode (lit "SBool")))]],
              Con (some («namespace».Short (implode (lit "::"))))
                [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Con")))))
                    [Con (some («namespace».Short (implode (lit "Some"))))
                        [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Short")))))
                            [If (ast.Ident («namespace».Short (implode (lit "v3"))))
                                (ast.Lit (StrLit (implode (lit "True")))) (ast.Lit (StrLit (implode (lit "False"))))]],
                      Con (some («namespace».Short (implode (lit "[]")))) []],
                  Con (some («namespace».Short (implode (lit "[]")))) []]]),
        (Pcon (some («namespace».Short (implode (lit "Litnull")))) [],
          Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Con")))))
            [Con (some («namespace».Short (implode (lit "Some"))))
                [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Short")))))
                    [ast.Lit (StrLit (implode (lit "Null")))]],
              Con (some («namespace».Short (implode (lit "[]")))) []])])

/- HOL4: scheme_compilerProg_env_22 = write «lit_to_ml_val» lit_to_ml_val_v scheme_compilerProg_env_21 -/
def scheme_compilerProg_env_22 : sem_env semanticPrimitives.v :=
  write (implode (lit "lit_to_ml_val")) lit_to_ml_val_v scheme_compilerProg_env_21

/- HOL4: cake_print_v =
  Closure (merge_env scheme_compilerProg_env_22 init_env) «v1»
    (Con (SOME (Short «::»))
       [Con (SOME (Long «Ast» (Short «Dlet»)))
          [Con (SOME (Long «Ast» (Short «Nolocs»))) []; Con (SOME (Long «Ast» (Short «Pany»))) [];
           Con (SOME (Long «Ast» (Short «App»)))
             [Con (SOME (Long «Ast» (Short «Opapp»))) [];
              Con (SOME (Short «::»))
                [Con (SOME (Long «Ast» (Short «Ident»)))
                   [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «print»)]];
                 Con (SOME (Short «::»)) [Var (Short «v1»); Con (SOME (Short «[]»)) []]]]]; Con (SOME (Short «[]»)) []]) -/
def cake_print_v : semanticPrimitives.v :=
  Closure (merge_env scheme_compilerProg_env_22 init_env) (implode (lit "v1"))
    (Con (some («namespace».Short (implode (lit "::"))))
      [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dlet")))))
          [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Nolocs"))))) [],
            Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pany"))))) [],
            Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
              [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Opapp"))))) [],
                Con (some («namespace».Short (implode (lit "::"))))
                  [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ident")))))
                      [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Short")))))
                          [ast.Lit (StrLit (implode (lit "print")))]],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [ast.Ident («namespace».Short (implode (lit "v1"))),
                        Con (some («namespace».Short (implode (lit "[]")))) []]]]],
        Con (some («namespace».Short (implode (lit "[]")))) []])

/- HOL4: scheme_compilerProg_env_23 = write «cake_print» cake_print_v scheme_compilerProg_env_22 -/
def scheme_compilerProg_env_23 : sem_env semanticPrimitives.v :=
  write (implode (lit "cake_print")) cake_print_v scheme_compilerProg_env_22

/- HOL4: cons_list_v =
  Recclosure (merge_env scheme_compilerProg_env_23 init_env)
    [(«cons_list»,«v3»,
      Mat (Var (Short «v3»))
        [(Pcon (SOME (Short «[]»)) [],
          Con (SOME (Long «Ast» (Short «Con»)))
            [Con (SOME (Short «Some»)) [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «[]»)]];
             Con (SOME (Short «[]»)) []]);
         (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
          Con (SOME (Long «Ast» (Short «Con»)))
            [Con (SOME (Short «Some»)) [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «::»)]];
             Con (SOME (Short «::»))
               [Var (Short «v2»);
                Con (SOME (Short «::»))
                  [App Opapp [Var (Short «cons_list»); Var (Short «v1»)]; Con (SOME (Short «[]»)) []]]])])] «cons_list» -/
def cons_list_v : semanticPrimitives.v :=
  Recclosure (merge_env scheme_compilerProg_env_23 init_env)
    [(implode (lit "cons_list"), implode (lit "v3"),
        Mat (ast.Ident («namespace».Short (implode (lit "v3"))))
          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
              Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Con")))))
                [Con (some («namespace».Short (implode (lit "Some"))))
                    [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Short")))))
                        [ast.Lit (StrLit (implode (lit "[]")))]],
                  Con (some («namespace».Short (implode (lit "[]")))) []]),
            (Pcon (some («namespace».Short (implode (lit "::"))))
                [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
              Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Con")))))
                [Con (some («namespace».Short (implode (lit "Some"))))
                    [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Short")))))
                        [ast.Lit (StrLit (implode (lit "::")))]],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [ast.Ident («namespace».Short (implode (lit "v2"))),
                      Con (some («namespace».Short (implode (lit "::"))))
                        [App Opapp
                            [ast.Ident («namespace».Short (implode (lit "cons_list"))),
                              ast.Ident («namespace».Short (implode (lit "v1")))],
                          Con (some («namespace».Short (implode (lit "[]")))) []]]])])]
    (implode (lit "cons_list"))

/- HOL4: scheme_compilerProg_env_24 = write «cons_list» cons_list_v scheme_compilerProg_env_23 -/
def scheme_compilerProg_env_24 : sem_env semanticPrimitives.v :=
  write (implode (lit "cons_list")) cons_list_v scheme_compilerProg_env_23

/- HOL4: proc_ml_v =
  Recclosure (merge_env scheme_compilerProg_env_24 init_env)
    [(«proc_ml»,«v5»,
      Fun «v6»
        (Fun «v7»
           (Mat (Var (Short «v5»))
              [(Pcon (SOME (Short «[]»)) [],
                Mat (Var (Short «v6»))
                  [(Pcon (SOME (Short «None»)) [],
                    Con (SOME (Long «Ast» (Short «Mat»)))
                      [Con (SOME (Long «Ast» (Short «Ident»)))
                         [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «ts»)]];
                       Con (SOME (Short «::»))
                         [Con NONE
                            [Con (SOME (Long «Ast» (Short «Pcon»)))
                               [Con (SOME (Short «Some»)) [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «[]»)]];
                                Con (SOME (Short «[]»)) []]; Var (Short «v7»)];
                          Con (SOME (Short «::»))
                            [Con NONE
                               [Con (SOME (Long «Ast» (Short «Pany»))) [];
                                Con (SOME (Long «Ast» (Short «Con»)))
                                  [Con (SOME (Short «Some»))
                                     [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «Ex»)]];
                                   Con (SOME (Short «::»))
                                     [Con (SOME (Long «Ast» (Short «Lit»)))
                                        [Con (SOME (Long «Ast» (Short «Strlit»)))
                                           [Lit (StrLit «Wrong number of arguments»)]]; Con (SOME (Short «[]»)) []]]];
                             Con (SOME (Short «[]»)) []]]]);
                   (Pcon (SOME (Short «Some»)) [Pvar «v1»],
                    Con (SOME (Long «Ast» (Short «Let»)))
                      [Con (SOME (Short «Some»))
                         [App Opapp
                            [App Opapp [Var (Long «String» (Short «strcat»)); Lit (StrLit «var»)]; Var (Short «v1»)]];
                       Con (SOME (Long «Ast» (Short «App»)))
                         [Con (SOME (Long «Ast» (Short «Opref»))) [];
                          Con (SOME (Short «::»))
                            [Con (SOME (Long «Ast» (Short «Con»)))
                               [Con (SOME (Short «Some»))
                                  [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «Some»)]];
                                Con (SOME (Short «::»))
                                  [Con (SOME (Long «Ast» (Short «App»)))
                                     [Con (SOME (Long «Ast» (Short «Opapp»))) [];
                                      Con (SOME (Short «::»))
                                        [Con (SOME (Long «Ast» (Short «Ident»)))
                                           [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «allocate_list»)]];
                                         Con (SOME (Short «::»))
                                           [Con (SOME (Long «Ast» (Short «Ident»)))
                                              [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «ts»)]];
                                            Con (SOME (Short «[]»)) []]]]; Con (SOME (Short «[]»)) []]];
                             Con (SOME (Short «[]»)) []]]; Var (Short «v7»)])]);
               (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
                Let (SOME «v2»)
                  (App Opapp
                     [App Opapp [App Opapp [Var (Short «proc_ml»); Var (Short «v3»)]; Var (Short «v6»)];
                      Var (Short «v7»)])
                  (Con (SOME (Long «Ast» (Short «Mat»)))
                     [Con (SOME (Long «Ast» (Short «Ident»)))
                        [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «ts»)]];
                      Con (SOME (Short «::»))
                        [Con NONE
                           [Con (SOME (Long «Ast» (Short «Pcon»)))
                              [Con (SOME (Short «Some»)) [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «[]»)]];
                               Con (SOME (Short «[]»)) []];
                            Con (SOME (Long «Ast» (Short «Con»)))
                              [Con (SOME (Short «Some»)) [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «Ex»)]];
                               Con (SOME (Short «::»))
                                 [Con (SOME (Long «Ast» (Short «Lit»)))
                                    [Con (SOME (Long «Ast» (Short «Strlit»))) [Lit (StrLit «Wrong number of arguments»)]];
                                  Con (SOME (Short «[]»)) []]]];
                         Con (SOME (Short «::»))
                           [Con NONE
                              [Con (SOME (Long «Ast» (Short «Pcon»)))
                                 [Con (SOME (Short «Some»))
                                    [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «::»)]];
                                  Con (SOME (Short «::»))
                                    [Con (SOME (Long «Ast» (Short «Pvar»))) [Lit (StrLit «t»)];
                                     Con (SOME (Short «::»))
                                       [Con (SOME (Long «Ast» (Short «Pvar»))) [Lit (StrLit «ts»)];
                                        Con (SOME (Short «[]»)) []]]];
                               Con (SOME (Long «Ast» (Short «Let»)))
                                 [Con (SOME (Short «Some»))
                                    [App Opapp
                                       [App Opapp [Var (Long «String» (Short «strcat»)); Lit (StrLit «var»)];
                                        Var (Short «v4»)]];
                                  Con (SOME (Long «Ast» (Short «App»)))
                                    [Con (SOME (Long «Ast» (Short «Opref»))) [];
                                     Con (SOME (Short «::»))
                                       [Con (SOME (Long «Ast» (Short «Con»)))
                                          [Con (SOME (Short «Some»))
                                             [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «Some»)]];
                                           Con (SOME (Short «::»))
                                             [Con (SOME (Long «Ast» (Short «Ident»)))
                                                [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «t»)]];
                                              Con (SOME (Short «[]»)) []]]; Con (SOME (Short «[]»)) []]];
                                  Var (Short «v2»)]]; Con (SOME (Short «[]»)) []]]]))])))] «proc_ml» -/
def proc_ml_v : semanticPrimitives.v :=
  Recclosure (merge_env scheme_compilerProg_env_24 init_env)
    [(implode (lit "proc_ml"), implode (lit "v5"),
        Fun (implode (lit "v6"))
          (Fun (implode (lit "v7"))
            (Mat (ast.Ident («namespace».Short (implode (lit "v5"))))
              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                  Mat (ast.Ident («namespace».Short (implode (lit "v6"))))
                    [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                        Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Mat")))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ident")))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "Ast"))
                                      («namespace».Short (implode (lit "Short")))))
                                  [ast.Lit (StrLit (implode (lit "ts")))]],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con none
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "Ast"))
                                          («namespace».Short (implode (lit "Pcon")))))
                                      [Con (some («namespace».Short (implode (lit "Some"))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "Ast"))
                                                  («namespace».Short (implode (lit "Short")))))
                                              [ast.Lit (StrLit (implode (lit "[]")))]],
                                        Con (some («namespace».Short (implode (lit "[]")))) []],
                                    ast.Ident («namespace».Short (implode (lit "v7")))],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Con none
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "Ast"))
                                              («namespace».Short (implode (lit "Pany")))))
                                          [],
                                        Con
                                          (some
                                            («namespace».Long (implode (lit "Ast"))
                                              («namespace».Short (implode (lit "Con")))))
                                          [Con (some («namespace».Short (implode (lit "Some"))))
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "Ast"))
                                                      («namespace».Short (implode (lit "Short")))))
                                                  [ast.Lit (StrLit (implode (lit "Ex")))]],
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "Ast"))
                                                      («namespace».Short (implode (lit "Lit")))))
                                                  [Con
                                                      (some
                                                        («namespace».Long (implode (lit "Ast"))
                                                          («namespace».Short (implode (lit "Strlit")))))
                                                      [ast.Lit (StrLit (implode (lit "Wrong number of arguments")))]],
                                                Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                    Con (some («namespace».Short (implode (lit "[]")))) []]]]),
                      (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v1"))],
                        Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Let")))))
                          [Con (some («namespace».Short (implode (lit "Some"))))
                              [App Opapp
                                  [App Opapp
                                      [ast.Ident
                                          («namespace».Long (implode (lit "String"))
                                            («namespace».Short (implode (lit "strcat")))),
                                        ast.Lit (StrLit (implode (lit "var")))],
                                    ast.Ident («namespace».Short (implode (lit "v1")))]],
                            Con
                              (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "Ast"))
                                      («namespace».Short (implode (lit "Opref")))))
                                  [],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "Ast"))
                                          («namespace».Short (implode (lit "Con")))))
                                      [Con (some («namespace».Short (implode (lit "Some"))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "Ast"))
                                                  («namespace».Short (implode (lit "Short")))))
                                              [ast.Lit (StrLit (implode (lit "Some")))]],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "Ast"))
                                                  («namespace».Short (implode (lit "App")))))
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "Ast"))
                                                      («namespace».Short (implode (lit "Opapp")))))
                                                  [],
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Con
                                                      (some
                                                        («namespace».Long (implode (lit "Ast"))
                                                          («namespace».Short (implode (lit "Ident")))))
                                                      [Con
                                                          (some
                                                            («namespace».Long (implode (lit "Ast"))
                                                              («namespace».Short (implode (lit "Short")))))
                                                          [ast.Lit (StrLit (implode (lit "allocate_list")))]],
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Con
                                                          (some
                                                            («namespace».Long (implode (lit "Ast"))
                                                              («namespace».Short (implode (lit "Ident")))))
                                                          [Con
                                                              (some
                                                                («namespace».Long (implode (lit "Ast"))
                                                                  («namespace».Short (implode (lit "Short")))))
                                                              [ast.Lit (StrLit (implode (lit "ts")))]],
                                                        Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                            Con (some («namespace».Short (implode (lit "[]")))) []]],
                                    Con (some («namespace».Short (implode (lit "[]")))) []]],
                            ast.Ident («namespace».Short (implode (lit "v7")))])]),
                (Pcon (some («namespace».Short (implode (lit "::"))))
                    [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                  Let (some (implode (lit "v2")))
                    (App Opapp
                      [App Opapp
                          [App Opapp
                              [ast.Ident («namespace».Short (implode (lit "proc_ml"))),
                                ast.Ident («namespace».Short (implode (lit "v3")))],
                            ast.Ident («namespace».Short (implode (lit "v6")))],
                        ast.Ident («namespace».Short (implode (lit "v7")))])
                    (Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Mat")))))
                      [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ident")))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Short")))))
                              [ast.Lit (StrLit (implode (lit "ts")))]],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Con none
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pcon")))))
                                  [Con (some («namespace».Short (implode (lit "Some"))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "Ast"))
                                              («namespace».Short (implode (lit "Short")))))
                                          [ast.Lit (StrLit (implode (lit "[]")))]],
                                    Con (some («namespace».Short (implode (lit "[]")))) []],
                                Con
                                  (some
                                    («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Con")))))
                                  [Con (some («namespace».Short (implode (lit "Some"))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "Ast"))
                                              («namespace».Short (implode (lit "Short")))))
                                          [ast.Lit (StrLit (implode (lit "Ex")))]],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "Ast"))
                                              («namespace».Short (implode (lit "Lit")))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "Ast"))
                                                  («namespace».Short (implode (lit "Strlit")))))
                                              [ast.Lit (StrLit (implode (lit "Wrong number of arguments")))]],
                                        Con (some («namespace».Short (implode (lit "[]")))) []]]],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con none
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "Ast"))
                                          («namespace».Short (implode (lit "Pcon")))))
                                      [Con (some («namespace».Short (implode (lit "Some"))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "Ast"))
                                                  («namespace».Short (implode (lit "Short")))))
                                              [ast.Lit (StrLit (implode (lit "::")))]],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "Ast"))
                                                  («namespace».Short (implode (lit "Pvar")))))
                                              [ast.Lit (StrLit (implode (lit "t")))],
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "Ast"))
                                                      («namespace».Short (implode (lit "Pvar")))))
                                                  [ast.Lit (StrLit (implode (lit "ts")))],
                                                Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                    Con
                                      (some
                                        («namespace».Long (implode (lit "Ast"))
                                          («namespace».Short (implode (lit "Let")))))
                                      [Con (some («namespace».Short (implode (lit "Some"))))
                                          [App Opapp
                                              [App Opapp
                                                  [ast.Ident
                                                      («namespace».Long (implode (lit "String"))
                                                        («namespace».Short (implode (lit "strcat")))),
                                                    ast.Lit (StrLit (implode (lit "var")))],
                                                ast.Ident («namespace».Short (implode (lit "v4")))]],
                                        Con
                                          (some
                                            («namespace».Long (implode (lit "Ast"))
                                              («namespace».Short (implode (lit "App")))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "Ast"))
                                                  («namespace».Short (implode (lit "Opref")))))
                                              [],
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "Ast"))
                                                      («namespace».Short (implode (lit "Con")))))
                                                  [Con (some («namespace».Short (implode (lit "Some"))))
                                                      [Con
                                                          (some
                                                            («namespace».Long (implode (lit "Ast"))
                                                              («namespace».Short (implode (lit "Short")))))
                                                          [ast.Lit (StrLit (implode (lit "Some")))]],
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Con
                                                          (some
                                                            («namespace».Long (implode (lit "Ast"))
                                                              («namespace».Short (implode (lit "Ident")))))
                                                          [Con
                                                              (some
                                                                («namespace».Long (implode (lit "Ast"))
                                                                  («namespace».Short (implode (lit "Short")))))
                                                              [ast.Lit (StrLit (implode (lit "t")))]],
                                                        Con (some («namespace».Short (implode (lit "[]")))) []]],
                                                Con (some («namespace».Short (implode (lit "[]")))) []]],
                                        ast.Ident («namespace».Short (implode (lit "v2")))]],
                                Con (some («namespace».Short (implode (lit "[]")))) []]]]))])))]
    (implode (lit "proc_ml"))

/- HOL4: scheme_compilerProg_env_25 = write «proc_ml» proc_ml_v scheme_compilerProg_env_24 -/
def scheme_compilerProg_env_25 : sem_env semanticPrimitives.v :=
  write (implode (lit "proc_ml")) proc_ml_v scheme_compilerProg_env_24

/- HOL4: letpreinit_ml_v =
  Recclosure (merge_env scheme_compilerProg_env_25 init_env)
    [(«letpreinit_ml»,«v4»,
      Fun «v3»
        (Mat (Var (Short «v4»))
           [(Pcon (SOME (Short «[]»)) [],Var (Short «v3»));
            (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
             Con (SOME (Long «Ast» (Short «Let»)))
               [Con (SOME (Short «Some»))
                  [App Opapp [App Opapp [Var (Long «String» (Short «strcat»)); Lit (StrLit «var»)]; Var (Short «v2»)]];
                Con (SOME (Long «Ast» (Short «App»)))
                  [Con (SOME (Long «Ast» (Short «Opref»))) [];
                   Con (SOME (Short «::»))
                     [Con (SOME (Long «Ast» (Short «Con»)))
                        [Con (SOME (Short «Some»)) [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «None»)]];
                         Con (SOME (Short «[]»)) []]; Con (SOME (Short «[]»)) []]];
                App Opapp [App Opapp [Var (Short «letpreinit_ml»); Var (Short «v1»)]; Var (Short «v3»)]])]))]
    «letpreinit_ml» -/
def letpreinit_ml_v : semanticPrimitives.v :=
  Recclosure (merge_env scheme_compilerProg_env_25 init_env)
    [(implode (lit "letpreinit_ml"), implode (lit "v4"),
        Fun (implode (lit "v3"))
          (Mat (ast.Ident («namespace».Short (implode (lit "v4"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                ast.Ident («namespace».Short (implode (lit "v3")))),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Let")))))
                  [Con (some («namespace».Short (implode (lit "Some"))))
                      [App Opapp
                          [App Opapp
                              [ast.Ident
                                  («namespace».Long (implode (lit "String"))
                                    («namespace».Short (implode (lit "strcat")))),
                                ast.Lit (StrLit (implode (lit "var")))],
                            ast.Ident («namespace».Short (implode (lit "v2")))]],
                    Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                      [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Opref")))))
                          [],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Con")))))
                              [Con (some («namespace».Short (implode (lit "Some"))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "Ast"))
                                          («namespace».Short (implode (lit "Short")))))
                                      [ast.Lit (StrLit (implode (lit "None")))]],
                                Con (some («namespace».Short (implode (lit "[]")))) []],
                            Con (some («namespace».Short (implode (lit "[]")))) []]],
                    App Opapp
                      [App Opapp
                          [ast.Ident («namespace».Short (implode (lit "letpreinit_ml"))),
                            ast.Ident («namespace».Short (implode (lit "v1")))],
                        ast.Ident («namespace».Short (implode (lit "v3")))]])]))]
    (implode (lit "letpreinit_ml"))

/- HOL4: scheme_compilerProg_env_26 = write «letpreinit_ml» letpreinit_ml_v scheme_compilerProg_env_25 -/
def scheme_compilerProg_env_26 : sem_env semanticPrimitives.v :=
  write (implode (lit "letpreinit_ml")) letpreinit_ml_v scheme_compilerProg_env_25

/- HOL4: refunc_set_v =
  Closure (merge_env scheme_compilerProg_env_26 init_env) «v2»
    (Fun «v1»
       (Fun «v3»
          (Con (SOME (Long «Ast» (Short «Let»)))
             [Con (SOME (Short «None»)) [];
              Con (SOME (Long «Ast» (Short «App»)))
                [Con (SOME (Long «Ast» (Short «Opassign»))) [];
                 Con (SOME (Short «::»))
                   [Con (SOME (Long «Ast» (Short «Ident»)))
                      [Con (SOME (Long «Ast» (Short «Short»)))
                         [App Opapp
                            [App Opapp [Var (Long «String» (Short «strcat»)); Lit (StrLit «var»)]; Var (Short «v3»)]]];
                    Con (SOME (Short «::»))
                      [Con (SOME (Long «Ast» (Short «Con»)))
                         [Con (SOME (Short «Some»)) [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «Some»)]];
                          Con (SOME (Short «::»)) [Var (Short «v2»); Con (SOME (Short «[]»)) []]];
                       Con (SOME (Short «[]»)) []]]];
              Con (SOME (Long «Ast» (Short «App»)))
                [Con (SOME (Long «Ast» (Short «Opapp»))) [];
                 Con (SOME (Short «::»))
                   [Con (SOME (Long «Ast» (Short «Ident»))) [Con (SOME (Long «Ast» (Short «Short»))) [Var (Short «v1»)]];
                    Con (SOME (Short «::»))
                      [Con (SOME (Long «Ast» (Short «Con»)))
                         [Con (SOME (Short «Some»)) [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «Wrong»)]];
                          Con (SOME (Short «::»))
                            [Con (SOME (Long «Ast» (Short «Lit»)))
                               [Con (SOME (Long «Ast» (Short «Strlit»))) [Lit (StrLit «Unspecified»)]];
                             Con (SOME (Short «[]»)) []]]; Con (SOME (Short «[]»)) []]]]]))) -/
def refunc_set_v : semanticPrimitives.v :=
  Closure (merge_env scheme_compilerProg_env_26 init_env) (implode (lit "v2"))
    (Fun (implode (lit "v1"))
      (Fun (implode (lit "v3"))
        (Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Let")))))
          [Con (some («namespace».Short (implode (lit "None")))) [],
            Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
              [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Opassign"))))) [],
                Con (some («namespace».Short (implode (lit "::"))))
                  [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ident")))))
                      [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Short")))))
                          [App Opapp
                              [App Opapp
                                  [ast.Ident
                                      («namespace».Long (implode (lit "String"))
                                        («namespace».Short (implode (lit "strcat")))),
                                    ast.Lit (StrLit (implode (lit "var")))],
                                ast.Ident («namespace».Short (implode (lit "v3")))]]],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Con")))))
                          [Con (some («namespace».Short (implode (lit "Some"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "Ast"))
                                      («namespace».Short (implode (lit "Short")))))
                                  [ast.Lit (StrLit (implode (lit "Some")))]],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [ast.Ident («namespace».Short (implode (lit "v2"))),
                                Con (some («namespace».Short (implode (lit "[]")))) []]],
                        Con (some («namespace».Short (implode (lit "[]")))) []]]],
            Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
              [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Opapp"))))) [],
                Con (some («namespace».Short (implode (lit "::"))))
                  [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ident")))))
                      [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Short")))))
                          [ast.Ident («namespace».Short (implode (lit "v1")))]],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Con")))))
                          [Con (some («namespace».Short (implode (lit "Some"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "Ast"))
                                      («namespace».Short (implode (lit "Short")))))
                                  [ast.Lit (StrLit (implode (lit "Wrong")))]],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lit")))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "Ast"))
                                          («namespace».Short (implode (lit "Strlit")))))
                                      [ast.Lit (StrLit (implode (lit "Unspecified")))]],
                                Con (some («namespace».Short (implode (lit "[]")))) []]],
                        Con (some («namespace».Short (implode (lit "[]")))) []]]]])))

/- HOL4: scheme_compilerProg_env_27 = write «refunc_set» refunc_set_v scheme_compilerProg_env_26 -/
def scheme_compilerProg_env_27 : sem_env semanticPrimitives.v :=
  write (implode (lit "refunc_set")) refunc_set_v scheme_compilerProg_env_26

/- HOL4: letinit_ml_v =
  Recclosure (merge_env scheme_compilerProg_env_27 init_env)
    [(«letinit_ml»,«v5»,
      Fun «v6»
        (Mat (Var (Short «v5»))
           [(Pcon (SOME (Short «[]»)) [],Var (Short «v6»));
            (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
             Mat (Var (Short «v4»))
               [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                 Con (SOME (Long «Ast» (Short «Let»)))
                   [Con (SOME (Short «None»)) [];
                    Con (SOME (Long «Ast» (Short «App»)))
                      [Con (SOME (Long «Ast» (Short «Opassign»))) [];
                       Con (SOME (Short «::»))
                         [Con (SOME (Long «Ast» (Short «Ident»)))
                            [Con (SOME (Long «Ast» (Short «Short»)))
                               [App Opapp
                                  [App Opapp [Var (Long «String» (Short «strcat»)); Lit (StrLit «var»)];
                                   Var (Short «v2»)]]];
                          Con (SOME (Short «::»))
                            [Con (SOME (Long «Ast» (Short «Con»)))
                               [Con (SOME (Short «Some»))
                                  [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «Some»)]];
                                Con (SOME (Short «::»)) [Var (Short «v1»); Con (SOME (Short «[]»)) []]];
                             Con (SOME (Short «[]»)) []]]];
                    App Opapp [App Opapp [Var (Short «letinit_ml»); Var (Short «v3»)]; Var (Short «v6»)]])])]))]
    «letinit_ml» -/
def letinit_ml_v : semanticPrimitives.v :=
  Recclosure (merge_env scheme_compilerProg_env_27 init_env)
    [(implode (lit "letinit_ml"), implode (lit "v5"),
        Fun (implode (lit "v6"))
          (Mat (ast.Ident («namespace».Short (implode (lit "v5"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                ast.Ident («namespace».Short (implode (lit "v6")))),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                Mat (ast.Ident («namespace».Short (implode (lit "v4"))))
                  [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                      Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Let")))))
                        [Con (some («namespace».Short (implode (lit "None")))) [],
                          Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "Ast"))
                                    («namespace».Short (implode (lit "Opassign")))))
                                [],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "Ast"))
                                        («namespace».Short (implode (lit "Ident")))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "Ast"))
                                            («namespace».Short (implode (lit "Short")))))
                                        [App Opapp
                                            [App Opapp
                                                [ast.Ident
                                                    («namespace».Long (implode (lit "String"))
                                                      («namespace».Short (implode (lit "strcat")))),
                                                  ast.Lit (StrLit (implode (lit "var")))],
                                              ast.Ident («namespace».Short (implode (lit "v2")))]]],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "Ast"))
                                            («namespace».Short (implode (lit "Con")))))
                                        [Con (some («namespace».Short (implode (lit "Some"))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "Ast"))
                                                    («namespace».Short (implode (lit "Short")))))
                                                [ast.Lit (StrLit (implode (lit "Some")))]],
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [ast.Ident («namespace».Short (implode (lit "v1"))),
                                              Con (some («namespace».Short (implode (lit "[]")))) []]],
                                      Con (some («namespace».Short (implode (lit "[]")))) []]]],
                          App Opapp
                            [App Opapp
                                [ast.Ident («namespace».Short (implode (lit "letinit_ml"))),
                                  ast.Ident («namespace».Short (implode (lit "v3")))],
                              ast.Ident («namespace».Short (implode (lit "v6")))]])])]))]
    (implode (lit "letinit_ml"))

/- HOL4: scheme_compilerProg_env_28 = write «letinit_ml» letinit_ml_v scheme_compilerProg_env_27 -/
def scheme_compilerProg_env_28 : sem_env semanticPrimitives.v :=
  write (implode (lit "letinit_ml")) letinit_ml_v scheme_compilerProg_env_27

/- HOL4: cps_transform_app_v =
  Recclosure (merge_env scheme_compilerProg_env_28 init_env)
    [(«cps_transform»,«v23»,
      Fun «v24»
        (Mat (Var (Short «v23»))
           [(Pcon (SOME (Short «Apply»)) [Pvar «v2»; Pvar «v1»],
             Con (SOME (Long «Ast» (Short «Let»)))
               [Con (SOME (Short «Some»)) [Lit (StrLit «k»)];
                Con (SOME (Long «Ast» (Short «Fun»)))
                  [Lit (StrLit «t»);
                   App Opapp
                     [App Opapp
                        [App Opapp
                           [App Opapp
                              [Var (Short «cps_transform_app»);
                               Con (SOME (Long «Ast» (Short «Ident»)))
                                 [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «t»)]]];
                            Con (SOME (Short «[]»)) []]; Var (Short «v1»)]; Var (Short «v24»)]];
                App Opapp [App Opapp [Var (Short «cps_transform»); Var (Short «v2»)]; Lit (StrLit «k»)]]);
            (Pcon (SOME (Short «Lit»)) [Pvar «v4»],
             Let (SOME «v3») (App Opapp [Var (Short «lit_to_ml_val»); Var (Short «v4»)])
               (Con (SOME (Long «Ast» (Short «App»)))
                  [Con (SOME (Long «Ast» (Short «Opapp»))) [];
                   Con (SOME (Short «::»))
                     [Con (SOME (Long «Ast» (Short «Ident»)))
                        [Con (SOME (Long «Ast» (Short «Short»))) [Var (Short «v24»)]];
                      Con (SOME (Short «::»)) [Var (Short «v3»); Con (SOME (Short «[]»)) []]]]));
            (Pcon (SOME (Short «Cond»)) [Pvar «v7»; Pvar «v6»; Pvar «v5»],
             Con (SOME (Long «Ast» (Short «Let»)))
               [Con (SOME (Short «Some»)) [Lit (StrLit «k»)];
                Con (SOME (Long «Ast» (Short «Fun»)))
                  [Lit (StrLit «t»);
                   Con (SOME (Long «Ast» (Short «Mat»)))
                     [Con (SOME (Long «Ast» (Short «Ident»)))
                        [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «t»)]];
                      Con (SOME (Short «::»))
                        [Con NONE
                           [Con (SOME (Long «Ast» (Short «Pcon»)))
                              [Con (SOME (Short «Some»))
                                 [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «SBool»)]];
                               Con (SOME (Short «::»))
                                 [Con (SOME (Long «Ast» (Short «Pcon»)))
                                    [Con (SOME (Short «Some»))
                                       [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «False»)]];
                                     Con (SOME (Short «[]»)) []]; Con (SOME (Short «[]»)) []]];
                            App Opapp [App Opapp [Var (Short «cps_transform»); Var (Short «v5»)]; Var (Short «v24»)]];
                         Con (SOME (Short «::»))
                           [Con NONE
                              [Con (SOME (Long «Ast» (Short «Pany»))) [];
                               App Opapp [App Opapp [Var (Short «cps_transform»); Var (Short «v6»)]; Var (Short «v24»)]];
                            Con (SOME (Short «[]»)) []]]]];
                App Opapp [App Opapp [Var (Short «cps_transform»); Var (Short «v7»)]; Lit (StrLit «k»)]]);
            (Pcon (SOME (Short «Ident»)) [Pvar «v8»],
             Con (SOME (Long «Ast» (Short «Mat»)))
               [Con (SOME (Long «Ast» (Short «App»)))
                  [Con (SOME (Long «Ast» (Short «Opderef»))) [];
                   Con (SOME (Short «::»))
                     [Con (SOME (Long «Ast» (Short «Ident»)))
                        [Con (SOME (Long «Ast» (Short «Short»)))
                           [App Opapp
                              [App Opapp [Var (Long «String» (Short «strcat»)); Lit (StrLit «var»)]; Var (Short «v8»)]]];
                      Con (SOME (Short «[]»)) []]];
                Con (SOME (Short «::»))
                  [Con NONE
                     [Con (SOME (Long «Ast» (Short «Pcon»)))
                        [Con (SOME (Short «Some»)) [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «None»)]];
                         Con (SOME (Short «[]»)) []];
                      Con (SOME (Long «Ast» (Short «Con»)))
                        [Con (SOME (Short «Some»)) [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «Ex»)]];
                         Con (SOME (Short «::»))
                           [Con (SOME (Long «Ast» (Short «Lit»)))
                              [Con (SOME (Long «Ast» (Short «Strlit»))) [Lit (StrLit «Letrec variable touched»)]];
                            Con (SOME (Short «[]»)) []]]];
                   Con (SOME (Short «::»))
                     [Con NONE
                        [Con (SOME (Long «Ast» (Short «Pcon»)))
                           [Con (SOME (Short «Some»)) [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «Some»)]];
                            Con (SOME (Short «::»))
                              [Con (SOME (Long «Ast» (Short «Pvar»))) [Lit (StrLit «t»)]; Con (SOME (Short «[]»)) []]];
                         Con (SOME (Long «Ast» (Short «App»)))
                           [Con (SOME (Long «Ast» (Short «Opapp»))) [];
                            Con (SOME (Short «::»))
                              [Con (SOME (Long «Ast» (Short «Ident»)))
                                 [Con (SOME (Long «Ast» (Short «Short»))) [Var (Short «v24»)]];
                               Con (SOME (Short «::»))
                                 [Con (SOME (Long «Ast» (Short «Ident»)))
                                    [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «t»)]];
                                  Con (SOME (Short «[]»)) []]]]]; Con (SOME (Short «[]»)) []]]]);
            (Pcon (SOME (Short «Lambda»)) [Pvar «v11»; Pvar «v10»; Pvar «v9»],
             Con (SOME (Long «Ast» (Short «App»)))
               [Con (SOME (Long «Ast» (Short «Opapp»))) [];
                Con (SOME (Short «::»))
                  [Con (SOME (Long «Ast» (Short «Ident»))) [Con (SOME (Long «Ast» (Short «Short»))) [Var (Short «v24»)]];
                   Con (SOME (Short «::»))
                     [Con (SOME (Long «Ast» (Short «Con»)))
                        [Con (SOME (Short «Some»)) [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «Proc»)]];
                         Con (SOME (Short «::»))
                           [Con (SOME (Long «Ast» (Short «Fun»)))
                              [Lit (StrLit «k»);
                               Con (SOME (Long «Ast» (Short «Fun»)))
                                 [Lit (StrLit «ts»);
                                  App Opapp
                                    [App Opapp [App Opapp [Var (Short «proc_ml»); Var (Short «v11»)]; Var (Short «v10»)];
                                     App Opapp
                                       [App Opapp [Var (Short «cps_transform»); Var (Short «v9»)]; Lit (StrLit «k»)]]]];
                            Con (SOME (Short «[]»)) []]]; Con (SOME (Short «[]»)) []]]]);
            (Pcon (SOME (Short «Begin»)) [Pvar «v13»; Pvar «v12»],
             App Opapp
               [App Opapp [App Opapp [Var (Short «cps_transform_seq»); Var (Short «v24»)]; Var (Short «v13»)];
                Var (Short «v12»)]);
            (Pcon (SOME (Short «Set»)) [Pvar «v15»; Pvar «v14»],
             Con (SOME (Long «Ast» (Short «Let»)))
               [Con (SOME (Short «Some»)) [Lit (StrLit «k»)];
                Con (SOME (Long «Ast» (Short «Fun»)))
                  [Lit (StrLit «t»);
                   App Opapp
                     [App Opapp
                        [App Opapp
                           [Var (Short «refunc_set»);
                            Con (SOME (Long «Ast» (Short «Ident»)))
                              [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «t»)]]]; Var (Short «v24»)];
                      Var (Short «v15»)]];
                App Opapp [App Opapp [Var (Short «cps_transform»); Var (Short «v14»)]; Lit (StrLit «k»)]]);
            (Pcon (SOME (Short «Letrec»)) [Pvar «v17»; Pvar «v16»],
             App Opapp
               [App Opapp
                  [Var (Short «letpreinit_ml»);
                   App Opapp [App Opapp [Var (Long «List» (Short «map»)); Var (Short «fst»)]; Var (Short «v17»)]];
                App Opapp
                  [App Opapp
                     [App Opapp
                        [App Opapp [Var (Short «cps_transform_letinit»); Con (SOME (Short «[]»)) []]; Var (Short «v17»)];
                      Var (Short «v16»)]; Var (Short «v24»)]]);
            (Pcon (SOME (Short «Letrecstar»)) [Pvar «v22»; Pvar «v21»],
             App Opapp
               [App Opapp
                  [Var (Short «letpreinit_ml»);
                   App Opapp [App Opapp [Var (Long «List» (Short «map»)); Var (Short «fst»)]; Var (Short «v22»)]];
                App Opapp
                  [App Opapp
                     [Var (Short «cps_transform»);
                      Con (SOME (Short «Begin»))
                        [App Opapp
                           [App Opapp
                              [Var (Long «List» (Short «map»));
                               Fun «v20»
                                 (Mat (Var (Short «v20»))
                                    [(Pcon NONE [Pvar «v19»; Pvar «v18»],
                                      Con (SOME (Short «Set»)) [Var (Short «v19»); Var (Short «v18»)])])];
                            Var (Short «v22»)]; Var (Short «v21»)]]; Var (Short «v24»)]])]));
     («cps_transform_app»,«v5»,
      Fun «v6»
        (Fun «v7»
           (Fun «v8»
              (Mat (Var (Short «v7»))
                 [(Pcon (SOME (Short «[]»)) [],
                   Con (SOME (Long «Ast» (Short «App»)))
                     [Con (SOME (Long «Ast» (Short «Opapp»))) [];
                      Con (SOME (Short «::»))
                        [Con (SOME (Long «Ast» (Short «App»)))
                           [Con (SOME (Long «Ast» (Short «Opapp»))) [];
                            Con (SOME (Short «::»))
                              [Con (SOME (Long «Ast» (Short «App»)))
                                 [Con (SOME (Long «Ast» (Short «Opapp»))) [];
                                  Con (SOME (Short «::»))
                                    [Con (SOME (Long «Ast» (Short «Ident»)))
                                       [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «app»)]];
                                     Con (SOME (Short «::»))
                                       [Con (SOME (Long «Ast» (Short «Ident»)))
                                          [Con (SOME (Long «Ast» (Short «Short»))) [Var (Short «v8»)]];
                                        Con (SOME (Short «[]»)) []]]];
                               Con (SOME (Short «::»)) [Var (Short «v5»); Con (SOME (Short «[]»)) []]]];
                         Con (SOME (Short «::»))
                           [App Opapp
                              [Var (Short «cons_list»); App Opapp [Var (Long «List» (Short «rev»)); Var (Short «v6»)]];
                            Con (SOME (Short «[]»)) []]]]);
                  (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
                   Let (SOME «v2»)
                     (App Opapp
                        [App Opapp [Var (Long «String» (Short «strcat»)); Lit (StrLit «t»)];
                         App Opapp
                           [Var (Long «Int» (Short «toString»));
                            App Opapp [Var (Long «List» (Short «length»)); Var (Short «v6»)]]])
                     (Let (SOME «v1»)
                        (App Opapp
                           [App Opapp
                              [App Opapp
                                 [App Opapp [Var (Short «cps_transform_app»); Var (Short «v5»)];
                                  Con (SOME (Short «::»))
                                    [Con (SOME (Long «Ast» (Short «Ident»)))
                                       [Con (SOME (Long «Ast» (Short «Short»))) [Var (Short «v2»)]]; Var (Short «v6»)]];
                               Var (Short «v3»)]; Var (Short «v8»)])
                        (Con (SOME (Long «Ast» (Short «Let»)))
                           [Con (SOME (Short «Some»)) [Lit (StrLit «k»)];
                            Con (SOME (Long «Ast» (Short «Fun»))) [Var (Short «v2»); Var (Short «v1»)];
                            App Opapp [App Opapp [Var (Short «cps_transform»); Var (Short «v4»)]; Lit (StrLit «k»)]])))]))));
     («cps_transform_letinit»,«v8»,
      Fun «v9»
        (Fun «v10»
           (Fun «v7»
              (Mat (Var (Short «v9»))
                 [(Pcon (SOME (Short «[]»)) [],
                   App Opapp
                     [App Opapp [Var (Short «letinit_ml»); Var (Short «v8»)];
                      App Opapp [App Opapp [Var (Short «cps_transform»); Var (Short «v10»)]; Var (Short «v7»)]]);
                  (Pcon (SOME (Short «::»)) [Pvar «v6»; Pvar «v5»],
                   Mat (Var (Short «v6»))
                     [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                       Let (SOME «v2»)
                         (App Opapp
                            [App Opapp [Var (Long «String» (Short «strcat»)); Lit (StrLit «t»)];
                             App Opapp
                               [Var (Long «Int» (Short «toString»));
                                App Opapp [Var (Long «List» (Short «length»)); Var (Short «v8»)]]])
                         (Let (SOME «v1»)
                            (App Opapp
                               [App Opapp
                                  [App Opapp
                                     [App Opapp
                                        [Var (Short «cps_transform_letinit»);
                                         Con (SOME (Short «::»))
                                           [Con NONE
                                              [Var (Short «v4»);
                                               Con (SOME (Long «Ast» (Short «Ident»)))
                                                 [Con (SOME (Long «Ast» (Short «Short»))) [Var (Short «v2»)]]];
                                            Var (Short «v8»)]]; Var (Short «v5»)]; Var (Short «v10»)]; Var (Short «v7»)])
                            (Con (SOME (Long «Ast» (Short «Let»)))
                               [Con (SOME (Short «Some»)) [Lit (StrLit «k»)];
                                Con (SOME (Long «Ast» (Short «Fun»))) [Var (Short «v2»); Var (Short «v1»)];
                                App Opapp [App Opapp [Var (Short «cps_transform»); Var (Short «v3»)]; Lit (StrLit «k»)]])))])]))));
     («cps_transform_seq»,«v3»,
      Fun «v4»
        (Fun «v5»
           (Mat (Var (Short «v4»))
              [(Pcon (SOME (Short «[]»)) [],
                App Opapp [App Opapp [Var (Short «cps_transform»); Var (Short «v5»)]; Var (Short «v3»)]);
               (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
                Con (SOME (Long «Ast» (Short «Let»)))
                  [Con (SOME (Short «Some»)) [Lit (StrLit «k»)];
                   Con (SOME (Long «Ast» (Short «Fun»)))
                     [Lit (StrLit «_»);
                      App Opapp
                        [App Opapp [App Opapp [Var (Short «cps_transform_seq»); Var (Short «v3»)]; Var (Short «v1»)];
                         Var (Short «v5»)]];
                   App Opapp [App Opapp [Var (Short «cps_transform»); Var (Short «v2»)]; Lit (StrLit «k»)]])])))]
    «cps_transform_app» -/
def cps_transform_app_v : semanticPrimitives.v :=
  Recclosure (merge_env scheme_compilerProg_env_28 init_env)
    [(implode (lit "cps_transform"), implode (lit "v23"),
        Fun (implode (lit "v24"))
          (Mat (ast.Ident («namespace».Short (implode (lit "v23"))))
            [(Pcon (some («namespace».Short (implode (lit "Apply"))))
                  [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Let")))))
                  [Con (some («namespace».Short (implode (lit "Some")))) [ast.Lit (StrLit (implode (lit "k")))],
                    Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Fun")))))
                      [ast.Lit (StrLit (implode (lit "t"))),
                        App Opapp
                          [App Opapp
                              [App Opapp
                                  [App Opapp
                                      [ast.Ident («namespace».Short (implode (lit "cps_transform_app"))),
                                        Con
                                          (some
                                            («namespace».Long (implode (lit "Ast"))
                                              («namespace».Short (implode (lit "Ident")))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "Ast"))
                                                  («namespace».Short (implode (lit "Short")))))
                                              [ast.Lit (StrLit (implode (lit "t")))]]],
                                    Con (some («namespace».Short (implode (lit "[]")))) []],
                                ast.Ident («namespace».Short (implode (lit "v1")))],
                            ast.Ident («namespace».Short (implode (lit "v24")))]],
                    App Opapp
                      [App Opapp
                          [ast.Ident («namespace».Short (implode (lit "cps_transform"))),
                            ast.Ident («namespace».Short (implode (lit "v2")))],
                        ast.Lit (StrLit (implode (lit "k")))]]),
              (Pcon (some («namespace».Short (implode (lit "Lit")))) [Pvar (implode (lit "v4"))],
                Let (some (implode (lit "v3")))
                  (App Opapp
                    [ast.Ident («namespace».Short (implode (lit "lit_to_ml_val"))),
                      ast.Ident («namespace».Short (implode (lit "v4")))])
                  (Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                    [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Opapp"))))) [],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ident")))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Short")))))
                                [ast.Ident («namespace».Short (implode (lit "v24")))]],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [ast.Ident («namespace».Short (implode (lit "v3"))),
                              Con (some («namespace».Short (implode (lit "[]")))) []]]])),
              (Pcon (some («namespace».Short (implode (lit "Cond"))))
                  [Pvar (implode (lit "v7")), Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Let")))))
                  [Con (some («namespace».Short (implode (lit "Some")))) [ast.Lit (StrLit (implode (lit "k")))],
                    Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Fun")))))
                      [ast.Lit (StrLit (implode (lit "t"))),
                        Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Mat")))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ident")))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "Ast"))
                                      («namespace».Short (implode (lit "Short")))))
                                  [ast.Lit (StrLit (implode (lit "t")))]],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con none
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "Ast"))
                                          («namespace».Short (implode (lit "Pcon")))))
                                      [Con (some («namespace».Short (implode (lit "Some"))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "Ast"))
                                                  («namespace».Short (implode (lit "Short")))))
                                              [ast.Lit (StrLit (implode (lit "SBool")))]],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "Ast"))
                                                  («namespace».Short (implode (lit "Pcon")))))
                                              [Con (some («namespace».Short (implode (lit "Some"))))
                                                  [Con
                                                      (some
                                                        («namespace».Long (implode (lit "Ast"))
                                                          («namespace».Short (implode (lit "Short")))))
                                                      [ast.Lit (StrLit (implode (lit "False")))]],
                                                Con (some («namespace».Short (implode (lit "[]")))) []],
                                            Con (some («namespace».Short (implode (lit "[]")))) []]],
                                    App Opapp
                                      [App Opapp
                                          [ast.Ident («namespace».Short (implode (lit "cps_transform"))),
                                            ast.Ident («namespace».Short (implode (lit "v5")))],
                                        ast.Ident («namespace».Short (implode (lit "v24")))]],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Con none
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "Ast"))
                                              («namespace».Short (implode (lit "Pany")))))
                                          [],
                                        App Opapp
                                          [App Opapp
                                              [ast.Ident («namespace».Short (implode (lit "cps_transform"))),
                                                ast.Ident («namespace».Short (implode (lit "v6")))],
                                            ast.Ident («namespace».Short (implode (lit "v24")))]],
                                    Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                    App Opapp
                      [App Opapp
                          [ast.Ident («namespace».Short (implode (lit "cps_transform"))),
                            ast.Ident («namespace».Short (implode (lit "v7")))],
                        ast.Lit (StrLit (implode (lit "k")))]]),
              (Pcon (some («namespace».Short (implode (lit "Ident")))) [Pvar (implode (lit "v8"))],
                Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Mat")))))
                  [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                      [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Opderef")))))
                          [],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ident")))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "Ast"))
                                      («namespace».Short (implode (lit "Short")))))
                                  [App Opapp
                                      [App Opapp
                                          [ast.Ident
                                              («namespace».Long (implode (lit "String"))
                                                («namespace».Short (implode (lit "strcat")))),
                                            ast.Lit (StrLit (implode (lit "var")))],
                                        ast.Ident («namespace».Short (implode (lit "v8")))]]],
                            Con (some («namespace».Short (implode (lit "[]")))) []]],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Con none
                          [Con
                              (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pcon")))))
                              [Con (some («namespace».Short (implode (lit "Some"))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "Ast"))
                                          («namespace».Short (implode (lit "Short")))))
                                      [ast.Lit (StrLit (implode (lit "None")))]],
                                Con (some («namespace».Short (implode (lit "[]")))) []],
                            Con
                              (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Con")))))
                              [Con (some («namespace».Short (implode (lit "Some"))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "Ast"))
                                          («namespace».Short (implode (lit "Short")))))
                                      [ast.Lit (StrLit (implode (lit "Ex")))]],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "Ast"))
                                          («namespace».Short (implode (lit "Lit")))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "Ast"))
                                              («namespace».Short (implode (lit "Strlit")))))
                                          [ast.Lit (StrLit (implode (lit "Letrec variable touched")))]],
                                    Con (some («namespace».Short (implode (lit "[]")))) []]]],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Con none
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pcon")))))
                                  [Con (some («namespace».Short (implode (lit "Some"))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "Ast"))
                                              («namespace».Short (implode (lit "Short")))))
                                          [ast.Lit (StrLit (implode (lit "Some")))]],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "Ast"))
                                              («namespace».Short (implode (lit "Pvar")))))
                                          [ast.Lit (StrLit (implode (lit "t")))],
                                        Con (some («namespace».Short (implode (lit "[]")))) []]],
                                Con
                                  (some
                                    («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "Ast"))
                                          («namespace».Short (implode (lit "Opapp")))))
                                      [],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "Ast"))
                                              («namespace».Short (implode (lit "Ident")))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "Ast"))
                                                  («namespace».Short (implode (lit "Short")))))
                                              [ast.Ident («namespace».Short (implode (lit "v24")))]],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "Ast"))
                                                  («namespace».Short (implode (lit "Ident")))))
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "Ast"))
                                                      («namespace».Short (implode (lit "Short")))))
                                                  [ast.Lit (StrLit (implode (lit "t")))]],
                                            Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                            Con (some («namespace».Short (implode (lit "[]")))) []]]]),
              (Pcon (some («namespace».Short (implode (lit "Lambda"))))
                  [Pvar (implode (lit "v11")), Pvar (implode (lit "v10")), Pvar (implode (lit "v9"))],
                Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                  [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Opapp"))))) [],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ident")))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Short")))))
                              [ast.Ident («namespace».Short (implode (lit "v24")))]],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Con")))))
                              [Con (some («namespace».Short (implode (lit "Some"))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "Ast"))
                                          («namespace».Short (implode (lit "Short")))))
                                      [ast.Lit (StrLit (implode (lit "Proc")))]],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "Ast"))
                                          («namespace».Short (implode (lit "Fun")))))
                                      [ast.Lit (StrLit (implode (lit "k"))),
                                        Con
                                          (some
                                            («namespace».Long (implode (lit "Ast"))
                                              («namespace».Short (implode (lit "Fun")))))
                                          [ast.Lit (StrLit (implode (lit "ts"))),
                                            App Opapp
                                              [App Opapp
                                                  [App Opapp
                                                      [ast.Ident («namespace».Short (implode (lit "proc_ml"))),
                                                        ast.Ident («namespace».Short (implode (lit "v11")))],
                                                    ast.Ident («namespace».Short (implode (lit "v10")))],
                                                App Opapp
                                                  [App Opapp
                                                      [ast.Ident («namespace».Short (implode (lit "cps_transform"))),
                                                        ast.Ident («namespace».Short (implode (lit "v9")))],
                                                    ast.Lit (StrLit (implode (lit "k")))]]]],
                                    Con (some («namespace».Short (implode (lit "[]")))) []]],
                            Con (some («namespace».Short (implode (lit "[]")))) []]]]),
              (Pcon (some («namespace».Short (implode (lit "Begin"))))
                  [Pvar (implode (lit "v13")), Pvar (implode (lit "v12"))],
                App Opapp
                  [App Opapp
                      [App Opapp
                          [ast.Ident («namespace».Short (implode (lit "cps_transform_seq"))),
                            ast.Ident («namespace».Short (implode (lit "v24")))],
                        ast.Ident («namespace».Short (implode (lit "v13")))],
                    ast.Ident («namespace».Short (implode (lit "v12")))]),
              (Pcon (some («namespace».Short (implode (lit "Set"))))
                  [Pvar (implode (lit "v15")), Pvar (implode (lit "v14"))],
                Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Let")))))
                  [Con (some («namespace».Short (implode (lit "Some")))) [ast.Lit (StrLit (implode (lit "k")))],
                    Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Fun")))))
                      [ast.Lit (StrLit (implode (lit "t"))),
                        App Opapp
                          [App Opapp
                              [App Opapp
                                  [ast.Ident («namespace».Short (implode (lit "refunc_set"))),
                                    Con
                                      (some
                                        («namespace».Long (implode (lit "Ast"))
                                          («namespace».Short (implode (lit "Ident")))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "Ast"))
                                              («namespace».Short (implode (lit "Short")))))
                                          [ast.Lit (StrLit (implode (lit "t")))]]],
                                ast.Ident («namespace».Short (implode (lit "v24")))],
                            ast.Ident («namespace».Short (implode (lit "v15")))]],
                    App Opapp
                      [App Opapp
                          [ast.Ident («namespace».Short (implode (lit "cps_transform"))),
                            ast.Ident («namespace».Short (implode (lit "v14")))],
                        ast.Lit (StrLit (implode (lit "k")))]]),
              (Pcon (some («namespace».Short (implode (lit "Letrec"))))
                  [Pvar (implode (lit "v17")), Pvar (implode (lit "v16"))],
                App Opapp
                  [App Opapp
                      [ast.Ident («namespace».Short (implode (lit "letpreinit_ml"))),
                        App Opapp
                          [App Opapp
                              [ast.Ident
                                  («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                                ast.Ident («namespace».Short (implode (lit "fst")))],
                            ast.Ident («namespace».Short (implode (lit "v17")))]],
                    App Opapp
                      [App Opapp
                          [App Opapp
                              [App Opapp
                                  [ast.Ident («namespace».Short (implode (lit "cps_transform_letinit"))),
                                    Con (some («namespace».Short (implode (lit "[]")))) []],
                                ast.Ident («namespace».Short (implode (lit "v17")))],
                            ast.Ident («namespace».Short (implode (lit "v16")))],
                        ast.Ident («namespace».Short (implode (lit "v24")))]]),
              (Pcon (some («namespace».Short (implode (lit "Letrecstar"))))
                  [Pvar (implode (lit "v22")), Pvar (implode (lit "v21"))],
                App Opapp
                  [App Opapp
                      [ast.Ident («namespace».Short (implode (lit "letpreinit_ml"))),
                        App Opapp
                          [App Opapp
                              [ast.Ident
                                  («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                                ast.Ident («namespace».Short (implode (lit "fst")))],
                            ast.Ident («namespace».Short (implode (lit "v22")))]],
                    App Opapp
                      [App Opapp
                          [ast.Ident («namespace».Short (implode (lit "cps_transform"))),
                            Con (some («namespace».Short (implode (lit "Begin"))))
                              [App Opapp
                                  [App Opapp
                                      [ast.Ident
                                          («namespace».Long (implode (lit "List"))
                                            («namespace».Short (implode (lit "map")))),
                                        Fun (implode (lit "v20"))
                                          (Mat (ast.Ident («namespace».Short (implode (lit "v20"))))
                                            [(Pcon none [Pvar (implode (lit "v19")), Pvar (implode (lit "v18"))],
                                                Con (some («namespace».Short (implode (lit "Set"))))
                                                  [ast.Ident («namespace».Short (implode (lit "v19"))),
                                                    ast.Ident («namespace».Short (implode (lit "v18")))])])],
                                    ast.Ident («namespace».Short (implode (lit "v22")))],
                                ast.Ident («namespace».Short (implode (lit "v21")))]],
                        ast.Ident («namespace».Short (implode (lit "v24")))]])])),
      (implode (lit "cps_transform_app"), implode (lit "v5"),
        Fun (implode (lit "v6"))
          (Fun (implode (lit "v7"))
            (Fun (implode (lit "v8"))
              (Mat (ast.Ident («namespace».Short (implode (lit "v7"))))
                [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                    Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                      [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Opapp")))))
                          [],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "Ast"))
                                      («namespace».Short (implode (lit "Opapp")))))
                                  [],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "Ast"))
                                          («namespace».Short (implode (lit "App")))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "Ast"))
                                              («namespace».Short (implode (lit "Opapp")))))
                                          [],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "Ast"))
                                                  («namespace».Short (implode (lit "Ident")))))
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "Ast"))
                                                      («namespace».Short (implode (lit "Short")))))
                                                  [ast.Lit (StrLit (implode (lit "app")))]],
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "Ast"))
                                                      («namespace».Short (implode (lit "Ident")))))
                                                  [Con
                                                      (some
                                                        («namespace».Long (implode (lit "Ast"))
                                                          («namespace».Short (implode (lit "Short")))))
                                                      [ast.Ident («namespace».Short (implode (lit "v8")))]],
                                                Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [ast.Ident («namespace».Short (implode (lit "v5"))),
                                        Con (some («namespace».Short (implode (lit "[]")))) []]]],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [App Opapp
                                  [ast.Ident («namespace».Short (implode (lit "cons_list"))),
                                    App Opapp
                                      [ast.Ident
                                          («namespace».Long (implode (lit "List"))
                                            («namespace».Short (implode (lit "rev")))),
                                        ast.Ident («namespace».Short (implode (lit "v6")))]],
                                Con (some («namespace».Short (implode (lit "[]")))) []]]]),
                  (Pcon (some («namespace».Short (implode (lit "::"))))
                      [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                    Let (some (implode (lit "v2")))
                      (App Opapp
                        [App Opapp
                            [ast.Ident
                                («namespace».Long (implode (lit "String"))
                                  («namespace».Short (implode (lit "strcat")))),
                              ast.Lit (StrLit (implode (lit "t")))],
                          App Opapp
                            [ast.Ident
                                («namespace».Long (implode (lit "Int")) («namespace».Short (implode (lit "toString")))),
                              App Opapp
                                [ast.Ident
                                    («namespace».Long (implode (lit "List"))
                                      («namespace».Short (implode (lit "length")))),
                                  ast.Ident («namespace».Short (implode (lit "v6")))]]])
                      (Let (some (implode (lit "v1")))
                        (App Opapp
                          [App Opapp
                              [App Opapp
                                  [App Opapp
                                      [ast.Ident («namespace».Short (implode (lit "cps_transform_app"))),
                                        ast.Ident («namespace».Short (implode (lit "v5")))],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "Ast"))
                                              («namespace».Short (implode (lit "Ident")))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "Ast"))
                                                  («namespace».Short (implode (lit "Short")))))
                                              [ast.Ident («namespace».Short (implode (lit "v2")))]],
                                        ast.Ident («namespace».Short (implode (lit "v6")))]],
                                ast.Ident («namespace».Short (implode (lit "v3")))],
                            ast.Ident («namespace».Short (implode (lit "v8")))])
                        (Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Let")))))
                          [Con (some («namespace».Short (implode (lit "Some")))) [ast.Lit (StrLit (implode (lit "k")))],
                            Con
                              (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Fun")))))
                              [ast.Ident («namespace».Short (implode (lit "v2"))),
                                ast.Ident («namespace».Short (implode (lit "v1")))],
                            App Opapp
                              [App Opapp
                                  [ast.Ident («namespace».Short (implode (lit "cps_transform"))),
                                    ast.Ident («namespace».Short (implode (lit "v4")))],
                                ast.Lit (StrLit (implode (lit "k")))]])))])))),
      (implode (lit "cps_transform_letinit"), implode (lit "v8"),
        Fun (implode (lit "v9"))
          (Fun (implode (lit "v10"))
            (Fun (implode (lit "v7"))
              (Mat (ast.Ident («namespace».Short (implode (lit "v9"))))
                [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                    App Opapp
                      [App Opapp
                          [ast.Ident («namespace».Short (implode (lit "letinit_ml"))),
                            ast.Ident («namespace».Short (implode (lit "v8")))],
                        App Opapp
                          [App Opapp
                              [ast.Ident («namespace».Short (implode (lit "cps_transform"))),
                                ast.Ident («namespace».Short (implode (lit "v10")))],
                            ast.Ident («namespace».Short (implode (lit "v7")))]]),
                  (Pcon (some («namespace».Short (implode (lit "::"))))
                      [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                    Mat (ast.Ident («namespace».Short (implode (lit "v6"))))
                      [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                          Let (some (implode (lit "v2")))
                            (App Opapp
                              [App Opapp
                                  [ast.Ident
                                      («namespace».Long (implode (lit "String"))
                                        («namespace».Short (implode (lit "strcat")))),
                                    ast.Lit (StrLit (implode (lit "t")))],
                                App Opapp
                                  [ast.Ident
                                      («namespace».Long (implode (lit "Int"))
                                        («namespace».Short (implode (lit "toString")))),
                                    App Opapp
                                      [ast.Ident
                                          («namespace».Long (implode (lit "List"))
                                            («namespace».Short (implode (lit "length")))),
                                        ast.Ident («namespace».Short (implode (lit "v8")))]]])
                            (Let (some (implode (lit "v1")))
                              (App Opapp
                                [App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [ast.Ident («namespace».Short (implode (lit "cps_transform_letinit"))),
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Con none
                                                    [ast.Ident («namespace».Short (implode (lit "v4"))),
                                                      Con
                                                        (some
                                                          («namespace».Long (implode (lit "Ast"))
                                                            («namespace».Short (implode (lit "Ident")))))
                                                        [Con
                                                            (some
                                                              («namespace».Long (implode (lit "Ast"))
                                                                («namespace».Short (implode (lit "Short")))))
                                                            [ast.Ident («namespace».Short (implode (lit "v2")))]]],
                                                  ast.Ident («namespace».Short (implode (lit "v8")))]],
                                          ast.Ident («namespace».Short (implode (lit "v5")))],
                                      ast.Ident («namespace».Short (implode (lit "v10")))],
                                  ast.Ident («namespace».Short (implode (lit "v7")))])
                              (Con
                                (some
                                  («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Let")))))
                                [Con (some («namespace».Short (implode (lit "Some"))))
                                    [ast.Lit (StrLit (implode (lit "k")))],
                                  Con
                                    (some
                                      («namespace».Long (implode (lit "Ast"))
                                        («namespace».Short (implode (lit "Fun")))))
                                    [ast.Ident («namespace».Short (implode (lit "v2"))),
                                      ast.Ident («namespace».Short (implode (lit "v1")))],
                                  App Opapp
                                    [App Opapp
                                        [ast.Ident («namespace».Short (implode (lit "cps_transform"))),
                                          ast.Ident («namespace».Short (implode (lit "v3")))],
                                      ast.Lit (StrLit (implode (lit "k")))]])))])])))),
      (implode (lit "cps_transform_seq"), implode (lit "v3"),
        Fun (implode (lit "v4"))
          (Fun (implode (lit "v5"))
            (Mat (ast.Ident («namespace».Short (implode (lit "v4"))))
              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                  App Opapp
                    [App Opapp
                        [ast.Ident («namespace».Short (implode (lit "cps_transform"))),
                          ast.Ident («namespace».Short (implode (lit "v5")))],
                      ast.Ident («namespace».Short (implode (lit "v3")))]),
                (Pcon (some («namespace».Short (implode (lit "::"))))
                    [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                  Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Let")))))
                    [Con (some («namespace».Short (implode (lit "Some")))) [ast.Lit (StrLit (implode (lit "k")))],
                      Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Fun")))))
                        [ast.Lit (StrLit (implode (lit "_"))),
                          App Opapp
                            [App Opapp
                                [App Opapp
                                    [ast.Ident («namespace».Short (implode (lit "cps_transform_seq"))),
                                      ast.Ident («namespace».Short (implode (lit "v3")))],
                                  ast.Ident («namespace».Short (implode (lit "v1")))],
                              ast.Ident («namespace».Short (implode (lit "v5")))]],
                      App Opapp
                        [App Opapp
                            [ast.Ident («namespace».Short (implode (lit "cps_transform"))),
                              ast.Ident («namespace».Short (implode (lit "v2")))],
                          ast.Lit (StrLit (implode (lit "k")))]])])))]
    (implode (lit "cps_transform_app"))

/- HOL4: cps_transform_letinit_v =
  Recclosure (merge_env scheme_compilerProg_env_28 init_env)
    [(«cps_transform»,«v23»,
      Fun «v24»
        (Mat (Var (Short «v23»))
           [(Pcon (SOME (Short «Apply»)) [Pvar «v2»; Pvar «v1»],
             Con (SOME (Long «Ast» (Short «Let»)))
               [Con (SOME (Short «Some»)) [Lit (StrLit «k»)];
                Con (SOME (Long «Ast» (Short «Fun»)))
                  [Lit (StrLit «t»);
                   App Opapp
                     [App Opapp
                        [App Opapp
                           [App Opapp
                              [Var (Short «cps_transform_app»);
                               Con (SOME (Long «Ast» (Short «Ident»)))
                                 [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «t»)]]];
                            Con (SOME (Short «[]»)) []]; Var (Short «v1»)]; Var (Short «v24»)]];
                App Opapp [App Opapp [Var (Short «cps_transform»); Var (Short «v2»)]; Lit (StrLit «k»)]]);
            (Pcon (SOME (Short «Lit»)) [Pvar «v4»],
             Let (SOME «v3») (App Opapp [Var (Short «lit_to_ml_val»); Var (Short «v4»)])
               (Con (SOME (Long «Ast» (Short «App»)))
                  [Con (SOME (Long «Ast» (Short «Opapp»))) [];
                   Con (SOME (Short «::»))
                     [Con (SOME (Long «Ast» (Short «Ident»)))
                        [Con (SOME (Long «Ast» (Short «Short»))) [Var (Short «v24»)]];
                      Con (SOME (Short «::»)) [Var (Short «v3»); Con (SOME (Short «[]»)) []]]]));
            (Pcon (SOME (Short «Cond»)) [Pvar «v7»; Pvar «v6»; Pvar «v5»],
             Con (SOME (Long «Ast» (Short «Let»)))
               [Con (SOME (Short «Some»)) [Lit (StrLit «k»)];
                Con (SOME (Long «Ast» (Short «Fun»)))
                  [Lit (StrLit «t»);
                   Con (SOME (Long «Ast» (Short «Mat»)))
                     [Con (SOME (Long «Ast» (Short «Ident»)))
                        [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «t»)]];
                      Con (SOME (Short «::»))
                        [Con NONE
                           [Con (SOME (Long «Ast» (Short «Pcon»)))
                              [Con (SOME (Short «Some»))
                                 [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «SBool»)]];
                               Con (SOME (Short «::»))
                                 [Con (SOME (Long «Ast» (Short «Pcon»)))
                                    [Con (SOME (Short «Some»))
                                       [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «False»)]];
                                     Con (SOME (Short «[]»)) []]; Con (SOME (Short «[]»)) []]];
                            App Opapp [App Opapp [Var (Short «cps_transform»); Var (Short «v5»)]; Var (Short «v24»)]];
                         Con (SOME (Short «::»))
                           [Con NONE
                              [Con (SOME (Long «Ast» (Short «Pany»))) [];
                               App Opapp [App Opapp [Var (Short «cps_transform»); Var (Short «v6»)]; Var (Short «v24»)]];
                            Con (SOME (Short «[]»)) []]]]];
                App Opapp [App Opapp [Var (Short «cps_transform»); Var (Short «v7»)]; Lit (StrLit «k»)]]);
            (Pcon (SOME (Short «Ident»)) [Pvar «v8»],
             Con (SOME (Long «Ast» (Short «Mat»)))
               [Con (SOME (Long «Ast» (Short «App»)))
                  [Con (SOME (Long «Ast» (Short «Opderef»))) [];
                   Con (SOME (Short «::»))
                     [Con (SOME (Long «Ast» (Short «Ident»)))
                        [Con (SOME (Long «Ast» (Short «Short»)))
                           [App Opapp
                              [App Opapp [Var (Long «String» (Short «strcat»)); Lit (StrLit «var»)]; Var (Short «v8»)]]];
                      Con (SOME (Short «[]»)) []]];
                Con (SOME (Short «::»))
                  [Con NONE
                     [Con (SOME (Long «Ast» (Short «Pcon»)))
                        [Con (SOME (Short «Some»)) [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «None»)]];
                         Con (SOME (Short «[]»)) []];
                      Con (SOME (Long «Ast» (Short «Con»)))
                        [Con (SOME (Short «Some»)) [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «Ex»)]];
                         Con (SOME (Short «::»))
                           [Con (SOME (Long «Ast» (Short «Lit»)))
                              [Con (SOME (Long «Ast» (Short «Strlit»))) [Lit (StrLit «Letrec variable touched»)]];
                            Con (SOME (Short «[]»)) []]]];
                   Con (SOME (Short «::»))
                     [Con NONE
                        [Con (SOME (Long «Ast» (Short «Pcon»)))
                           [Con (SOME (Short «Some»)) [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «Some»)]];
                            Con (SOME (Short «::»))
                              [Con (SOME (Long «Ast» (Short «Pvar»))) [Lit (StrLit «t»)]; Con (SOME (Short «[]»)) []]];
                         Con (SOME (Long «Ast» (Short «App»)))
                           [Con (SOME (Long «Ast» (Short «Opapp»))) [];
                            Con (SOME (Short «::»))
                              [Con (SOME (Long «Ast» (Short «Ident»)))
                                 [Con (SOME (Long «Ast» (Short «Short»))) [Var (Short «v24»)]];
                               Con (SOME (Short «::»))
                                 [Con (SOME (Long «Ast» (Short «Ident»)))
                                    [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «t»)]];
                                  Con (SOME (Short «[]»)) []]]]]; Con (SOME (Short «[]»)) []]]]);
            (Pcon (SOME (Short «Lambda»)) [Pvar «v11»; Pvar «v10»; Pvar «v9»],
             Con (SOME (Long «Ast» (Short «App»)))
               [Con (SOME (Long «Ast» (Short «Opapp»))) [];
                Con (SOME (Short «::»))
                  [Con (SOME (Long «Ast» (Short «Ident»))) [Con (SOME (Long «Ast» (Short «Short»))) [Var (Short «v24»)]];
                   Con (SOME (Short «::»))
                     [Con (SOME (Long «Ast» (Short «Con»)))
                        [Con (SOME (Short «Some»)) [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «Proc»)]];
                         Con (SOME (Short «::»))
                           [Con (SOME (Long «Ast» (Short «Fun»)))
                              [Lit (StrLit «k»);
                               Con (SOME (Long «Ast» (Short «Fun»)))
                                 [Lit (StrLit «ts»);
                                  App Opapp
                                    [App Opapp [App Opapp [Var (Short «proc_ml»); Var (Short «v11»)]; Var (Short «v10»)];
                                     App Opapp
                                       [App Opapp [Var (Short «cps_transform»); Var (Short «v9»)]; Lit (StrLit «k»)]]]];
                            Con (SOME (Short «[]»)) []]]; Con (SOME (Short «[]»)) []]]]);
            (Pcon (SOME (Short «Begin»)) [Pvar «v13»; Pvar «v12»],
             App Opapp
               [App Opapp [App Opapp [Var (Short «cps_transform_seq»); Var (Short «v24»)]; Var (Short «v13»)];
                Var (Short «v12»)]);
            (Pcon (SOME (Short «Set»)) [Pvar «v15»; Pvar «v14»],
             Con (SOME (Long «Ast» (Short «Let»)))
               [Con (SOME (Short «Some»)) [Lit (StrLit «k»)];
                Con (SOME (Long «Ast» (Short «Fun»)))
                  [Lit (StrLit «t»);
                   App Opapp
                     [App Opapp
                        [App Opapp
                           [Var (Short «refunc_set»);
                            Con (SOME (Long «Ast» (Short «Ident»)))
                              [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «t»)]]]; Var (Short «v24»)];
                      Var (Short «v15»)]];
                App Opapp [App Opapp [Var (Short «cps_transform»); Var (Short «v14»)]; Lit (StrLit «k»)]]);
            (Pcon (SOME (Short «Letrec»)) [Pvar «v17»; Pvar «v16»],
             App Opapp
               [App Opapp
                  [Var (Short «letpreinit_ml»);
                   App Opapp [App Opapp [Var (Long «List» (Short «map»)); Var (Short «fst»)]; Var (Short «v17»)]];
                App Opapp
                  [App Opapp
                     [App Opapp
                        [App Opapp [Var (Short «cps_transform_letinit»); Con (SOME (Short «[]»)) []]; Var (Short «v17»)];
                      Var (Short «v16»)]; Var (Short «v24»)]]);
            (Pcon (SOME (Short «Letrecstar»)) [Pvar «v22»; Pvar «v21»],
             App Opapp
               [App Opapp
                  [Var (Short «letpreinit_ml»);
                   App Opapp [App Opapp [Var (Long «List» (Short «map»)); Var (Short «fst»)]; Var (Short «v22»)]];
                App Opapp
                  [App Opapp
                     [Var (Short «cps_transform»);
                      Con (SOME (Short «Begin»))
                        [App Opapp
                           [App Opapp
                              [Var (Long «List» (Short «map»));
                               Fun «v20»
                                 (Mat (Var (Short «v20»))
                                    [(Pcon NONE [Pvar «v19»; Pvar «v18»],
                                      Con (SOME (Short «Set»)) [Var (Short «v19»); Var (Short «v18»)])])];
                            Var (Short «v22»)]; Var (Short «v21»)]]; Var (Short «v24»)]])]));
     («cps_transform_app»,«v5»,
      Fun «v6»
        (Fun «v7»
           (Fun «v8»
              (Mat (Var (Short «v7»))
                 [(Pcon (SOME (Short «[]»)) [],
                   Con (SOME (Long «Ast» (Short «App»)))
                     [Con (SOME (Long «Ast» (Short «Opapp»))) [];
                      Con (SOME (Short «::»))
                        [Con (SOME (Long «Ast» (Short «App»)))
                           [Con (SOME (Long «Ast» (Short «Opapp»))) [];
                            Con (SOME (Short «::»))
                              [Con (SOME (Long «Ast» (Short «App»)))
                                 [Con (SOME (Long «Ast» (Short «Opapp»))) [];
                                  Con (SOME (Short «::»))
                                    [Con (SOME (Long «Ast» (Short «Ident»)))
                                       [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «app»)]];
                                     Con (SOME (Short «::»))
                                       [Con (SOME (Long «Ast» (Short «Ident»)))
                                          [Con (SOME (Long «Ast» (Short «Short»))) [Var (Short «v8»)]];
                                        Con (SOME (Short «[]»)) []]]];
                               Con (SOME (Short «::»)) [Var (Short «v5»); Con (SOME (Short «[]»)) []]]];
                         Con (SOME (Short «::»))
                           [App Opapp
                              [Var (Short «cons_list»); App Opapp [Var (Long «List» (Short «rev»)); Var (Short «v6»)]];
                            Con (SOME (Short «[]»)) []]]]);
                  (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
                   Let (SOME «v2»)
                     (App Opapp
                        [App Opapp [Var (Long «String» (Short «strcat»)); Lit (StrLit «t»)];
                         App Opapp
                           [Var (Long «Int» (Short «toString»));
                            App Opapp [Var (Long «List» (Short «length»)); Var (Short «v6»)]]])
                     (Let (SOME «v1»)
                        (App Opapp
                           [App Opapp
                              [App Opapp
                                 [App Opapp [Var (Short «cps_transform_app»); Var (Short «v5»)];
                                  Con (SOME (Short «::»))
                                    [Con (SOME (Long «Ast» (Short «Ident»)))
                                       [Con (SOME (Long «Ast» (Short «Short»))) [Var (Short «v2»)]]; Var (Short «v6»)]];
                               Var (Short «v3»)]; Var (Short «v8»)])
                        (Con (SOME (Long «Ast» (Short «Let»)))
                           [Con (SOME (Short «Some»)) [Lit (StrLit «k»)];
                            Con (SOME (Long «Ast» (Short «Fun»))) [Var (Short «v2»); Var (Short «v1»)];
                            App Opapp [App Opapp [Var (Short «cps_transform»); Var (Short «v4»)]; Lit (StrLit «k»)]])))]))));
     («cps_transform_letinit»,«v8»,
      Fun «v9»
        (Fun «v10»
           (Fun «v7»
              (Mat (Var (Short «v9»))
                 [(Pcon (SOME (Short «[]»)) [],
                   App Opapp
                     [App Opapp [Var (Short «letinit_ml»); Var (Short «v8»)];
                      App Opapp [App Opapp [Var (Short «cps_transform»); Var (Short «v10»)]; Var (Short «v7»)]]);
                  (Pcon (SOME (Short «::»)) [Pvar «v6»; Pvar «v5»],
                   Mat (Var (Short «v6»))
                     [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                       Let (SOME «v2»)
                         (App Opapp
                            [App Opapp [Var (Long «String» (Short «strcat»)); Lit (StrLit «t»)];
                             App Opapp
                               [Var (Long «Int» (Short «toString»));
                                App Opapp [Var (Long «List» (Short «length»)); Var (Short «v8»)]]])
                         (Let (SOME «v1»)
                            (App Opapp
                               [App Opapp
                                  [App Opapp
                                     [App Opapp
                                        [Var (Short «cps_transform_letinit»);
                                         Con (SOME (Short «::»))
                                           [Con NONE
                                              [Var (Short «v4»);
                                               Con (SOME (Long «Ast» (Short «Ident»)))
                                                 [Con (SOME (Long «Ast» (Short «Short»))) [Var (Short «v2»)]]];
                                            Var (Short «v8»)]]; Var (Short «v5»)]; Var (Short «v10»)]; Var (Short «v7»)])
                            (Con (SOME (Long «Ast» (Short «Let»)))
                               [Con (SOME (Short «Some»)) [Lit (StrLit «k»)];
                                Con (SOME (Long «Ast» (Short «Fun»))) [Var (Short «v2»); Var (Short «v1»)];
                                App Opapp [App Opapp [Var (Short «cps_transform»); Var (Short «v3»)]; Lit (StrLit «k»)]])))])]))));
     («cps_transform_seq»,«v3»,
      Fun «v4»
        (Fun «v5»
           (Mat (Var (Short «v4»))
              [(Pcon (SOME (Short «[]»)) [],
                App Opapp [App Opapp [Var (Short «cps_transform»); Var (Short «v5»)]; Var (Short «v3»)]);
               (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
                Con (SOME (Long «Ast» (Short «Let»)))
                  [Con (SOME (Short «Some»)) [Lit (StrLit «k»)];
                   Con (SOME (Long «Ast» (Short «Fun»)))
                     [Lit (StrLit «_»);
                      App Opapp
                        [App Opapp [App Opapp [Var (Short «cps_transform_seq»); Var (Short «v3»)]; Var (Short «v1»)];
                         Var (Short «v5»)]];
                   App Opapp [App Opapp [Var (Short «cps_transform»); Var (Short «v2»)]; Lit (StrLit «k»)]])])))]
    «cps_transform_letinit» -/
def cps_transform_letinit_v : semanticPrimitives.v :=
  Recclosure (merge_env scheme_compilerProg_env_28 init_env)
    [(implode (lit "cps_transform"), implode (lit "v23"),
        Fun (implode (lit "v24"))
          (Mat (ast.Ident («namespace».Short (implode (lit "v23"))))
            [(Pcon (some («namespace».Short (implode (lit "Apply"))))
                  [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Let")))))
                  [Con (some («namespace».Short (implode (lit "Some")))) [ast.Lit (StrLit (implode (lit "k")))],
                    Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Fun")))))
                      [ast.Lit (StrLit (implode (lit "t"))),
                        App Opapp
                          [App Opapp
                              [App Opapp
                                  [App Opapp
                                      [ast.Ident («namespace».Short (implode (lit "cps_transform_app"))),
                                        Con
                                          (some
                                            («namespace».Long (implode (lit "Ast"))
                                              («namespace».Short (implode (lit "Ident")))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "Ast"))
                                                  («namespace».Short (implode (lit "Short")))))
                                              [ast.Lit (StrLit (implode (lit "t")))]]],
                                    Con (some («namespace».Short (implode (lit "[]")))) []],
                                ast.Ident («namespace».Short (implode (lit "v1")))],
                            ast.Ident («namespace».Short (implode (lit "v24")))]],
                    App Opapp
                      [App Opapp
                          [ast.Ident («namespace».Short (implode (lit "cps_transform"))),
                            ast.Ident («namespace».Short (implode (lit "v2")))],
                        ast.Lit (StrLit (implode (lit "k")))]]),
              (Pcon (some («namespace».Short (implode (lit "Lit")))) [Pvar (implode (lit "v4"))],
                Let (some (implode (lit "v3")))
                  (App Opapp
                    [ast.Ident («namespace».Short (implode (lit "lit_to_ml_val"))),
                      ast.Ident («namespace».Short (implode (lit "v4")))])
                  (Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                    [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Opapp"))))) [],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ident")))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Short")))))
                                [ast.Ident («namespace».Short (implode (lit "v24")))]],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [ast.Ident («namespace».Short (implode (lit "v3"))),
                              Con (some («namespace».Short (implode (lit "[]")))) []]]])),
              (Pcon (some («namespace».Short (implode (lit "Cond"))))
                  [Pvar (implode (lit "v7")), Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Let")))))
                  [Con (some («namespace».Short (implode (lit "Some")))) [ast.Lit (StrLit (implode (lit "k")))],
                    Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Fun")))))
                      [ast.Lit (StrLit (implode (lit "t"))),
                        Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Mat")))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ident")))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "Ast"))
                                      («namespace».Short (implode (lit "Short")))))
                                  [ast.Lit (StrLit (implode (lit "t")))]],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con none
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "Ast"))
                                          («namespace».Short (implode (lit "Pcon")))))
                                      [Con (some («namespace».Short (implode (lit "Some"))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "Ast"))
                                                  («namespace».Short (implode (lit "Short")))))
                                              [ast.Lit (StrLit (implode (lit "SBool")))]],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "Ast"))
                                                  («namespace».Short (implode (lit "Pcon")))))
                                              [Con (some («namespace».Short (implode (lit "Some"))))
                                                  [Con
                                                      (some
                                                        («namespace».Long (implode (lit "Ast"))
                                                          («namespace».Short (implode (lit "Short")))))
                                                      [ast.Lit (StrLit (implode (lit "False")))]],
                                                Con (some («namespace».Short (implode (lit "[]")))) []],
                                            Con (some («namespace».Short (implode (lit "[]")))) []]],
                                    App Opapp
                                      [App Opapp
                                          [ast.Ident («namespace».Short (implode (lit "cps_transform"))),
                                            ast.Ident («namespace».Short (implode (lit "v5")))],
                                        ast.Ident («namespace».Short (implode (lit "v24")))]],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Con none
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "Ast"))
                                              («namespace».Short (implode (lit "Pany")))))
                                          [],
                                        App Opapp
                                          [App Opapp
                                              [ast.Ident («namespace».Short (implode (lit "cps_transform"))),
                                                ast.Ident («namespace».Short (implode (lit "v6")))],
                                            ast.Ident («namespace».Short (implode (lit "v24")))]],
                                    Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                    App Opapp
                      [App Opapp
                          [ast.Ident («namespace».Short (implode (lit "cps_transform"))),
                            ast.Ident («namespace».Short (implode (lit "v7")))],
                        ast.Lit (StrLit (implode (lit "k")))]]),
              (Pcon (some («namespace».Short (implode (lit "Ident")))) [Pvar (implode (lit "v8"))],
                Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Mat")))))
                  [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                      [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Opderef")))))
                          [],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ident")))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "Ast"))
                                      («namespace».Short (implode (lit "Short")))))
                                  [App Opapp
                                      [App Opapp
                                          [ast.Ident
                                              («namespace».Long (implode (lit "String"))
                                                («namespace».Short (implode (lit "strcat")))),
                                            ast.Lit (StrLit (implode (lit "var")))],
                                        ast.Ident («namespace».Short (implode (lit "v8")))]]],
                            Con (some («namespace».Short (implode (lit "[]")))) []]],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Con none
                          [Con
                              (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pcon")))))
                              [Con (some («namespace».Short (implode (lit "Some"))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "Ast"))
                                          («namespace».Short (implode (lit "Short")))))
                                      [ast.Lit (StrLit (implode (lit "None")))]],
                                Con (some («namespace».Short (implode (lit "[]")))) []],
                            Con
                              (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Con")))))
                              [Con (some («namespace».Short (implode (lit "Some"))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "Ast"))
                                          («namespace».Short (implode (lit "Short")))))
                                      [ast.Lit (StrLit (implode (lit "Ex")))]],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "Ast"))
                                          («namespace».Short (implode (lit "Lit")))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "Ast"))
                                              («namespace».Short (implode (lit "Strlit")))))
                                          [ast.Lit (StrLit (implode (lit "Letrec variable touched")))]],
                                    Con (some («namespace».Short (implode (lit "[]")))) []]]],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Con none
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pcon")))))
                                  [Con (some («namespace».Short (implode (lit "Some"))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "Ast"))
                                              («namespace».Short (implode (lit "Short")))))
                                          [ast.Lit (StrLit (implode (lit "Some")))]],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "Ast"))
                                              («namespace».Short (implode (lit "Pvar")))))
                                          [ast.Lit (StrLit (implode (lit "t")))],
                                        Con (some («namespace».Short (implode (lit "[]")))) []]],
                                Con
                                  (some
                                    («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "Ast"))
                                          («namespace».Short (implode (lit "Opapp")))))
                                      [],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "Ast"))
                                              («namespace».Short (implode (lit "Ident")))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "Ast"))
                                                  («namespace».Short (implode (lit "Short")))))
                                              [ast.Ident («namespace».Short (implode (lit "v24")))]],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "Ast"))
                                                  («namespace».Short (implode (lit "Ident")))))
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "Ast"))
                                                      («namespace».Short (implode (lit "Short")))))
                                                  [ast.Lit (StrLit (implode (lit "t")))]],
                                            Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                            Con (some («namespace».Short (implode (lit "[]")))) []]]]),
              (Pcon (some («namespace».Short (implode (lit "Lambda"))))
                  [Pvar (implode (lit "v11")), Pvar (implode (lit "v10")), Pvar (implode (lit "v9"))],
                Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                  [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Opapp"))))) [],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ident")))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Short")))))
                              [ast.Ident («namespace».Short (implode (lit "v24")))]],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Con")))))
                              [Con (some («namespace».Short (implode (lit "Some"))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "Ast"))
                                          («namespace».Short (implode (lit "Short")))))
                                      [ast.Lit (StrLit (implode (lit "Proc")))]],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "Ast"))
                                          («namespace».Short (implode (lit "Fun")))))
                                      [ast.Lit (StrLit (implode (lit "k"))),
                                        Con
                                          (some
                                            («namespace».Long (implode (lit "Ast"))
                                              («namespace».Short (implode (lit "Fun")))))
                                          [ast.Lit (StrLit (implode (lit "ts"))),
                                            App Opapp
                                              [App Opapp
                                                  [App Opapp
                                                      [ast.Ident («namespace».Short (implode (lit "proc_ml"))),
                                                        ast.Ident («namespace».Short (implode (lit "v11")))],
                                                    ast.Ident («namespace».Short (implode (lit "v10")))],
                                                App Opapp
                                                  [App Opapp
                                                      [ast.Ident («namespace».Short (implode (lit "cps_transform"))),
                                                        ast.Ident («namespace».Short (implode (lit "v9")))],
                                                    ast.Lit (StrLit (implode (lit "k")))]]]],
                                    Con (some («namespace».Short (implode (lit "[]")))) []]],
                            Con (some («namespace».Short (implode (lit "[]")))) []]]]),
              (Pcon (some («namespace».Short (implode (lit "Begin"))))
                  [Pvar (implode (lit "v13")), Pvar (implode (lit "v12"))],
                App Opapp
                  [App Opapp
                      [App Opapp
                          [ast.Ident («namespace».Short (implode (lit "cps_transform_seq"))),
                            ast.Ident («namespace».Short (implode (lit "v24")))],
                        ast.Ident («namespace».Short (implode (lit "v13")))],
                    ast.Ident («namespace».Short (implode (lit "v12")))]),
              (Pcon (some («namespace».Short (implode (lit "Set"))))
                  [Pvar (implode (lit "v15")), Pvar (implode (lit "v14"))],
                Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Let")))))
                  [Con (some («namespace».Short (implode (lit "Some")))) [ast.Lit (StrLit (implode (lit "k")))],
                    Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Fun")))))
                      [ast.Lit (StrLit (implode (lit "t"))),
                        App Opapp
                          [App Opapp
                              [App Opapp
                                  [ast.Ident («namespace».Short (implode (lit "refunc_set"))),
                                    Con
                                      (some
                                        («namespace».Long (implode (lit "Ast"))
                                          («namespace».Short (implode (lit "Ident")))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "Ast"))
                                              («namespace».Short (implode (lit "Short")))))
                                          [ast.Lit (StrLit (implode (lit "t")))]]],
                                ast.Ident («namespace».Short (implode (lit "v24")))],
                            ast.Ident («namespace».Short (implode (lit "v15")))]],
                    App Opapp
                      [App Opapp
                          [ast.Ident («namespace».Short (implode (lit "cps_transform"))),
                            ast.Ident («namespace».Short (implode (lit "v14")))],
                        ast.Lit (StrLit (implode (lit "k")))]]),
              (Pcon (some («namespace».Short (implode (lit "Letrec"))))
                  [Pvar (implode (lit "v17")), Pvar (implode (lit "v16"))],
                App Opapp
                  [App Opapp
                      [ast.Ident («namespace».Short (implode (lit "letpreinit_ml"))),
                        App Opapp
                          [App Opapp
                              [ast.Ident
                                  («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                                ast.Ident («namespace».Short (implode (lit "fst")))],
                            ast.Ident («namespace».Short (implode (lit "v17")))]],
                    App Opapp
                      [App Opapp
                          [App Opapp
                              [App Opapp
                                  [ast.Ident («namespace».Short (implode (lit "cps_transform_letinit"))),
                                    Con (some («namespace».Short (implode (lit "[]")))) []],
                                ast.Ident («namespace».Short (implode (lit "v17")))],
                            ast.Ident («namespace».Short (implode (lit "v16")))],
                        ast.Ident («namespace».Short (implode (lit "v24")))]]),
              (Pcon (some («namespace».Short (implode (lit "Letrecstar"))))
                  [Pvar (implode (lit "v22")), Pvar (implode (lit "v21"))],
                App Opapp
                  [App Opapp
                      [ast.Ident («namespace».Short (implode (lit "letpreinit_ml"))),
                        App Opapp
                          [App Opapp
                              [ast.Ident
                                  («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                                ast.Ident («namespace».Short (implode (lit "fst")))],
                            ast.Ident («namespace».Short (implode (lit "v22")))]],
                    App Opapp
                      [App Opapp
                          [ast.Ident («namespace».Short (implode (lit "cps_transform"))),
                            Con (some («namespace».Short (implode (lit "Begin"))))
                              [App Opapp
                                  [App Opapp
                                      [ast.Ident
                                          («namespace».Long (implode (lit "List"))
                                            («namespace».Short (implode (lit "map")))),
                                        Fun (implode (lit "v20"))
                                          (Mat (ast.Ident («namespace».Short (implode (lit "v20"))))
                                            [(Pcon none [Pvar (implode (lit "v19")), Pvar (implode (lit "v18"))],
                                                Con (some («namespace».Short (implode (lit "Set"))))
                                                  [ast.Ident («namespace».Short (implode (lit "v19"))),
                                                    ast.Ident («namespace».Short (implode (lit "v18")))])])],
                                    ast.Ident («namespace».Short (implode (lit "v22")))],
                                ast.Ident («namespace».Short (implode (lit "v21")))]],
                        ast.Ident («namespace».Short (implode (lit "v24")))]])])),
      (implode (lit "cps_transform_app"), implode (lit "v5"),
        Fun (implode (lit "v6"))
          (Fun (implode (lit "v7"))
            (Fun (implode (lit "v8"))
              (Mat (ast.Ident («namespace».Short (implode (lit "v7"))))
                [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                    Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                      [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Opapp")))))
                          [],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "Ast"))
                                      («namespace».Short (implode (lit "Opapp")))))
                                  [],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "Ast"))
                                          («namespace».Short (implode (lit "App")))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "Ast"))
                                              («namespace».Short (implode (lit "Opapp")))))
                                          [],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "Ast"))
                                                  («namespace».Short (implode (lit "Ident")))))
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "Ast"))
                                                      («namespace».Short (implode (lit "Short")))))
                                                  [ast.Lit (StrLit (implode (lit "app")))]],
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "Ast"))
                                                      («namespace».Short (implode (lit "Ident")))))
                                                  [Con
                                                      (some
                                                        («namespace».Long (implode (lit "Ast"))
                                                          («namespace».Short (implode (lit "Short")))))
                                                      [ast.Ident («namespace».Short (implode (lit "v8")))]],
                                                Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [ast.Ident («namespace».Short (implode (lit "v5"))),
                                        Con (some («namespace».Short (implode (lit "[]")))) []]]],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [App Opapp
                                  [ast.Ident («namespace».Short (implode (lit "cons_list"))),
                                    App Opapp
                                      [ast.Ident
                                          («namespace».Long (implode (lit "List"))
                                            («namespace».Short (implode (lit "rev")))),
                                        ast.Ident («namespace».Short (implode (lit "v6")))]],
                                Con (some («namespace».Short (implode (lit "[]")))) []]]]),
                  (Pcon (some («namespace».Short (implode (lit "::"))))
                      [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                    Let (some (implode (lit "v2")))
                      (App Opapp
                        [App Opapp
                            [ast.Ident
                                («namespace».Long (implode (lit "String"))
                                  («namespace».Short (implode (lit "strcat")))),
                              ast.Lit (StrLit (implode (lit "t")))],
                          App Opapp
                            [ast.Ident
                                («namespace».Long (implode (lit "Int")) («namespace».Short (implode (lit "toString")))),
                              App Opapp
                                [ast.Ident
                                    («namespace».Long (implode (lit "List"))
                                      («namespace».Short (implode (lit "length")))),
                                  ast.Ident («namespace».Short (implode (lit "v6")))]]])
                      (Let (some (implode (lit "v1")))
                        (App Opapp
                          [App Opapp
                              [App Opapp
                                  [App Opapp
                                      [ast.Ident («namespace».Short (implode (lit "cps_transform_app"))),
                                        ast.Ident («namespace».Short (implode (lit "v5")))],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "Ast"))
                                              («namespace».Short (implode (lit "Ident")))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "Ast"))
                                                  («namespace».Short (implode (lit "Short")))))
                                              [ast.Ident («namespace».Short (implode (lit "v2")))]],
                                        ast.Ident («namespace».Short (implode (lit "v6")))]],
                                ast.Ident («namespace».Short (implode (lit "v3")))],
                            ast.Ident («namespace».Short (implode (lit "v8")))])
                        (Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Let")))))
                          [Con (some («namespace».Short (implode (lit "Some")))) [ast.Lit (StrLit (implode (lit "k")))],
                            Con
                              (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Fun")))))
                              [ast.Ident («namespace».Short (implode (lit "v2"))),
                                ast.Ident («namespace».Short (implode (lit "v1")))],
                            App Opapp
                              [App Opapp
                                  [ast.Ident («namespace».Short (implode (lit "cps_transform"))),
                                    ast.Ident («namespace».Short (implode (lit "v4")))],
                                ast.Lit (StrLit (implode (lit "k")))]])))])))),
      (implode (lit "cps_transform_letinit"), implode (lit "v8"),
        Fun (implode (lit "v9"))
          (Fun (implode (lit "v10"))
            (Fun (implode (lit "v7"))
              (Mat (ast.Ident («namespace».Short (implode (lit "v9"))))
                [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                    App Opapp
                      [App Opapp
                          [ast.Ident («namespace».Short (implode (lit "letinit_ml"))),
                            ast.Ident («namespace».Short (implode (lit "v8")))],
                        App Opapp
                          [App Opapp
                              [ast.Ident («namespace».Short (implode (lit "cps_transform"))),
                                ast.Ident («namespace».Short (implode (lit "v10")))],
                            ast.Ident («namespace».Short (implode (lit "v7")))]]),
                  (Pcon (some («namespace».Short (implode (lit "::"))))
                      [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                    Mat (ast.Ident («namespace».Short (implode (lit "v6"))))
                      [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                          Let (some (implode (lit "v2")))
                            (App Opapp
                              [App Opapp
                                  [ast.Ident
                                      («namespace».Long (implode (lit "String"))
                                        («namespace».Short (implode (lit "strcat")))),
                                    ast.Lit (StrLit (implode (lit "t")))],
                                App Opapp
                                  [ast.Ident
                                      («namespace».Long (implode (lit "Int"))
                                        («namespace».Short (implode (lit "toString")))),
                                    App Opapp
                                      [ast.Ident
                                          («namespace».Long (implode (lit "List"))
                                            («namespace».Short (implode (lit "length")))),
                                        ast.Ident («namespace».Short (implode (lit "v8")))]]])
                            (Let (some (implode (lit "v1")))
                              (App Opapp
                                [App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [ast.Ident («namespace».Short (implode (lit "cps_transform_letinit"))),
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Con none
                                                    [ast.Ident («namespace».Short (implode (lit "v4"))),
                                                      Con
                                                        (some
                                                          («namespace».Long (implode (lit "Ast"))
                                                            («namespace».Short (implode (lit "Ident")))))
                                                        [Con
                                                            (some
                                                              («namespace».Long (implode (lit "Ast"))
                                                                («namespace».Short (implode (lit "Short")))))
                                                            [ast.Ident («namespace».Short (implode (lit "v2")))]]],
                                                  ast.Ident («namespace».Short (implode (lit "v8")))]],
                                          ast.Ident («namespace».Short (implode (lit "v5")))],
                                      ast.Ident («namespace».Short (implode (lit "v10")))],
                                  ast.Ident («namespace».Short (implode (lit "v7")))])
                              (Con
                                (some
                                  («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Let")))))
                                [Con (some («namespace».Short (implode (lit "Some"))))
                                    [ast.Lit (StrLit (implode (lit "k")))],
                                  Con
                                    (some
                                      («namespace».Long (implode (lit "Ast"))
                                        («namespace».Short (implode (lit "Fun")))))
                                    [ast.Ident («namespace».Short (implode (lit "v2"))),
                                      ast.Ident («namespace».Short (implode (lit "v1")))],
                                  App Opapp
                                    [App Opapp
                                        [ast.Ident («namespace».Short (implode (lit "cps_transform"))),
                                          ast.Ident («namespace».Short (implode (lit "v3")))],
                                      ast.Lit (StrLit (implode (lit "k")))]])))])])))),
      (implode (lit "cps_transform_seq"), implode (lit "v3"),
        Fun (implode (lit "v4"))
          (Fun (implode (lit "v5"))
            (Mat (ast.Ident («namespace».Short (implode (lit "v4"))))
              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                  App Opapp
                    [App Opapp
                        [ast.Ident («namespace».Short (implode (lit "cps_transform"))),
                          ast.Ident («namespace».Short (implode (lit "v5")))],
                      ast.Ident («namespace».Short (implode (lit "v3")))]),
                (Pcon (some («namespace».Short (implode (lit "::"))))
                    [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                  Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Let")))))
                    [Con (some («namespace».Short (implode (lit "Some")))) [ast.Lit (StrLit (implode (lit "k")))],
                      Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Fun")))))
                        [ast.Lit (StrLit (implode (lit "_"))),
                          App Opapp
                            [App Opapp
                                [App Opapp
                                    [ast.Ident («namespace».Short (implode (lit "cps_transform_seq"))),
                                      ast.Ident («namespace».Short (implode (lit "v3")))],
                                  ast.Ident («namespace».Short (implode (lit "v1")))],
                              ast.Ident («namespace».Short (implode (lit "v5")))]],
                      App Opapp
                        [App Opapp
                            [ast.Ident («namespace».Short (implode (lit "cps_transform"))),
                              ast.Ident («namespace».Short (implode (lit "v2")))],
                          ast.Lit (StrLit (implode (lit "k")))]])])))]
    (implode (lit "cps_transform_letinit"))

/- HOL4: cps_transform_seq_v =
  Recclosure (merge_env scheme_compilerProg_env_28 init_env)
    [(«cps_transform»,«v23»,
      Fun «v24»
        (Mat (Var (Short «v23»))
           [(Pcon (SOME (Short «Apply»)) [Pvar «v2»; Pvar «v1»],
             Con (SOME (Long «Ast» (Short «Let»)))
               [Con (SOME (Short «Some»)) [Lit (StrLit «k»)];
                Con (SOME (Long «Ast» (Short «Fun»)))
                  [Lit (StrLit «t»);
                   App Opapp
                     [App Opapp
                        [App Opapp
                           [App Opapp
                              [Var (Short «cps_transform_app»);
                               Con (SOME (Long «Ast» (Short «Ident»)))
                                 [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «t»)]]];
                            Con (SOME (Short «[]»)) []]; Var (Short «v1»)]; Var (Short «v24»)]];
                App Opapp [App Opapp [Var (Short «cps_transform»); Var (Short «v2»)]; Lit (StrLit «k»)]]);
            (Pcon (SOME (Short «Lit»)) [Pvar «v4»],
             Let (SOME «v3») (App Opapp [Var (Short «lit_to_ml_val»); Var (Short «v4»)])
               (Con (SOME (Long «Ast» (Short «App»)))
                  [Con (SOME (Long «Ast» (Short «Opapp»))) [];
                   Con (SOME (Short «::»))
                     [Con (SOME (Long «Ast» (Short «Ident»)))
                        [Con (SOME (Long «Ast» (Short «Short»))) [Var (Short «v24»)]];
                      Con (SOME (Short «::»)) [Var (Short «v3»); Con (SOME (Short «[]»)) []]]]));
            (Pcon (SOME (Short «Cond»)) [Pvar «v7»; Pvar «v6»; Pvar «v5»],
             Con (SOME (Long «Ast» (Short «Let»)))
               [Con (SOME (Short «Some»)) [Lit (StrLit «k»)];
                Con (SOME (Long «Ast» (Short «Fun»)))
                  [Lit (StrLit «t»);
                   Con (SOME (Long «Ast» (Short «Mat»)))
                     [Con (SOME (Long «Ast» (Short «Ident»)))
                        [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «t»)]];
                      Con (SOME (Short «::»))
                        [Con NONE
                           [Con (SOME (Long «Ast» (Short «Pcon»)))
                              [Con (SOME (Short «Some»))
                                 [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «SBool»)]];
                               Con (SOME (Short «::»))
                                 [Con (SOME (Long «Ast» (Short «Pcon»)))
                                    [Con (SOME (Short «Some»))
                                       [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «False»)]];
                                     Con (SOME (Short «[]»)) []]; Con (SOME (Short «[]»)) []]];
                            App Opapp [App Opapp [Var (Short «cps_transform»); Var (Short «v5»)]; Var (Short «v24»)]];
                         Con (SOME (Short «::»))
                           [Con NONE
                              [Con (SOME (Long «Ast» (Short «Pany»))) [];
                               App Opapp [App Opapp [Var (Short «cps_transform»); Var (Short «v6»)]; Var (Short «v24»)]];
                            Con (SOME (Short «[]»)) []]]]];
                App Opapp [App Opapp [Var (Short «cps_transform»); Var (Short «v7»)]; Lit (StrLit «k»)]]);
            (Pcon (SOME (Short «Ident»)) [Pvar «v8»],
             Con (SOME (Long «Ast» (Short «Mat»)))
               [Con (SOME (Long «Ast» (Short «App»)))
                  [Con (SOME (Long «Ast» (Short «Opderef»))) [];
                   Con (SOME (Short «::»))
                     [Con (SOME (Long «Ast» (Short «Ident»)))
                        [Con (SOME (Long «Ast» (Short «Short»)))
                           [App Opapp
                              [App Opapp [Var (Long «String» (Short «strcat»)); Lit (StrLit «var»)]; Var (Short «v8»)]]];
                      Con (SOME (Short «[]»)) []]];
                Con (SOME (Short «::»))
                  [Con NONE
                     [Con (SOME (Long «Ast» (Short «Pcon»)))
                        [Con (SOME (Short «Some»)) [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «None»)]];
                         Con (SOME (Short «[]»)) []];
                      Con (SOME (Long «Ast» (Short «Con»)))
                        [Con (SOME (Short «Some»)) [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «Ex»)]];
                         Con (SOME (Short «::»))
                           [Con (SOME (Long «Ast» (Short «Lit»)))
                              [Con (SOME (Long «Ast» (Short «Strlit»))) [Lit (StrLit «Letrec variable touched»)]];
                            Con (SOME (Short «[]»)) []]]];
                   Con (SOME (Short «::»))
                     [Con NONE
                        [Con (SOME (Long «Ast» (Short «Pcon»)))
                           [Con (SOME (Short «Some»)) [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «Some»)]];
                            Con (SOME (Short «::»))
                              [Con (SOME (Long «Ast» (Short «Pvar»))) [Lit (StrLit «t»)]; Con (SOME (Short «[]»)) []]];
                         Con (SOME (Long «Ast» (Short «App»)))
                           [Con (SOME (Long «Ast» (Short «Opapp»))) [];
                            Con (SOME (Short «::»))
                              [Con (SOME (Long «Ast» (Short «Ident»)))
                                 [Con (SOME (Long «Ast» (Short «Short»))) [Var (Short «v24»)]];
                               Con (SOME (Short «::»))
                                 [Con (SOME (Long «Ast» (Short «Ident»)))
                                    [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «t»)]];
                                  Con (SOME (Short «[]»)) []]]]]; Con (SOME (Short «[]»)) []]]]);
            (Pcon (SOME (Short «Lambda»)) [Pvar «v11»; Pvar «v10»; Pvar «v9»],
             Con (SOME (Long «Ast» (Short «App»)))
               [Con (SOME (Long «Ast» (Short «Opapp»))) [];
                Con (SOME (Short «::»))
                  [Con (SOME (Long «Ast» (Short «Ident»))) [Con (SOME (Long «Ast» (Short «Short»))) [Var (Short «v24»)]];
                   Con (SOME (Short «::»))
                     [Con (SOME (Long «Ast» (Short «Con»)))
                        [Con (SOME (Short «Some»)) [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «Proc»)]];
                         Con (SOME (Short «::»))
                           [Con (SOME (Long «Ast» (Short «Fun»)))
                              [Lit (StrLit «k»);
                               Con (SOME (Long «Ast» (Short «Fun»)))
                                 [Lit (StrLit «ts»);
                                  App Opapp
                                    [App Opapp [App Opapp [Var (Short «proc_ml»); Var (Short «v11»)]; Var (Short «v10»)];
                                     App Opapp
                                       [App Opapp [Var (Short «cps_transform»); Var (Short «v9»)]; Lit (StrLit «k»)]]]];
                            Con (SOME (Short «[]»)) []]]; Con (SOME (Short «[]»)) []]]]);
            (Pcon (SOME (Short «Begin»)) [Pvar «v13»; Pvar «v12»],
             App Opapp
               [App Opapp [App Opapp [Var (Short «cps_transform_seq»); Var (Short «v24»)]; Var (Short «v13»)];
                Var (Short «v12»)]);
            (Pcon (SOME (Short «Set»)) [Pvar «v15»; Pvar «v14»],
             Con (SOME (Long «Ast» (Short «Let»)))
               [Con (SOME (Short «Some»)) [Lit (StrLit «k»)];
                Con (SOME (Long «Ast» (Short «Fun»)))
                  [Lit (StrLit «t»);
                   App Opapp
                     [App Opapp
                        [App Opapp
                           [Var (Short «refunc_set»);
                            Con (SOME (Long «Ast» (Short «Ident»)))
                              [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «t»)]]]; Var (Short «v24»)];
                      Var (Short «v15»)]];
                App Opapp [App Opapp [Var (Short «cps_transform»); Var (Short «v14»)]; Lit (StrLit «k»)]]);
            (Pcon (SOME (Short «Letrec»)) [Pvar «v17»; Pvar «v16»],
             App Opapp
               [App Opapp
                  [Var (Short «letpreinit_ml»);
                   App Opapp [App Opapp [Var (Long «List» (Short «map»)); Var (Short «fst»)]; Var (Short «v17»)]];
                App Opapp
                  [App Opapp
                     [App Opapp
                        [App Opapp [Var (Short «cps_transform_letinit»); Con (SOME (Short «[]»)) []]; Var (Short «v17»)];
                      Var (Short «v16»)]; Var (Short «v24»)]]);
            (Pcon (SOME (Short «Letrecstar»)) [Pvar «v22»; Pvar «v21»],
             App Opapp
               [App Opapp
                  [Var (Short «letpreinit_ml»);
                   App Opapp [App Opapp [Var (Long «List» (Short «map»)); Var (Short «fst»)]; Var (Short «v22»)]];
                App Opapp
                  [App Opapp
                     [Var (Short «cps_transform»);
                      Con (SOME (Short «Begin»))
                        [App Opapp
                           [App Opapp
                              [Var (Long «List» (Short «map»));
                               Fun «v20»
                                 (Mat (Var (Short «v20»))
                                    [(Pcon NONE [Pvar «v19»; Pvar «v18»],
                                      Con (SOME (Short «Set»)) [Var (Short «v19»); Var (Short «v18»)])])];
                            Var (Short «v22»)]; Var (Short «v21»)]]; Var (Short «v24»)]])]));
     («cps_transform_app»,«v5»,
      Fun «v6»
        (Fun «v7»
           (Fun «v8»
              (Mat (Var (Short «v7»))
                 [(Pcon (SOME (Short «[]»)) [],
                   Con (SOME (Long «Ast» (Short «App»)))
                     [Con (SOME (Long «Ast» (Short «Opapp»))) [];
                      Con (SOME (Short «::»))
                        [Con (SOME (Long «Ast» (Short «App»)))
                           [Con (SOME (Long «Ast» (Short «Opapp»))) [];
                            Con (SOME (Short «::»))
                              [Con (SOME (Long «Ast» (Short «App»)))
                                 [Con (SOME (Long «Ast» (Short «Opapp»))) [];
                                  Con (SOME (Short «::»))
                                    [Con (SOME (Long «Ast» (Short «Ident»)))
                                       [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «app»)]];
                                     Con (SOME (Short «::»))
                                       [Con (SOME (Long «Ast» (Short «Ident»)))
                                          [Con (SOME (Long «Ast» (Short «Short»))) [Var (Short «v8»)]];
                                        Con (SOME (Short «[]»)) []]]];
                               Con (SOME (Short «::»)) [Var (Short «v5»); Con (SOME (Short «[]»)) []]]];
                         Con (SOME (Short «::»))
                           [App Opapp
                              [Var (Short «cons_list»); App Opapp [Var (Long «List» (Short «rev»)); Var (Short «v6»)]];
                            Con (SOME (Short «[]»)) []]]]);
                  (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
                   Let (SOME «v2»)
                     (App Opapp
                        [App Opapp [Var (Long «String» (Short «strcat»)); Lit (StrLit «t»)];
                         App Opapp
                           [Var (Long «Int» (Short «toString»));
                            App Opapp [Var (Long «List» (Short «length»)); Var (Short «v6»)]]])
                     (Let (SOME «v1»)
                        (App Opapp
                           [App Opapp
                              [App Opapp
                                 [App Opapp [Var (Short «cps_transform_app»); Var (Short «v5»)];
                                  Con (SOME (Short «::»))
                                    [Con (SOME (Long «Ast» (Short «Ident»)))
                                       [Con (SOME (Long «Ast» (Short «Short»))) [Var (Short «v2»)]]; Var (Short «v6»)]];
                               Var (Short «v3»)]; Var (Short «v8»)])
                        (Con (SOME (Long «Ast» (Short «Let»)))
                           [Con (SOME (Short «Some»)) [Lit (StrLit «k»)];
                            Con (SOME (Long «Ast» (Short «Fun»))) [Var (Short «v2»); Var (Short «v1»)];
                            App Opapp [App Opapp [Var (Short «cps_transform»); Var (Short «v4»)]; Lit (StrLit «k»)]])))]))));
     («cps_transform_letinit»,«v8»,
      Fun «v9»
        (Fun «v10»
           (Fun «v7»
              (Mat (Var (Short «v9»))
                 [(Pcon (SOME (Short «[]»)) [],
                   App Opapp
                     [App Opapp [Var (Short «letinit_ml»); Var (Short «v8»)];
                      App Opapp [App Opapp [Var (Short «cps_transform»); Var (Short «v10»)]; Var (Short «v7»)]]);
                  (Pcon (SOME (Short «::»)) [Pvar «v6»; Pvar «v5»],
                   Mat (Var (Short «v6»))
                     [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                       Let (SOME «v2»)
                         (App Opapp
                            [App Opapp [Var (Long «String» (Short «strcat»)); Lit (StrLit «t»)];
                             App Opapp
                               [Var (Long «Int» (Short «toString»));
                                App Opapp [Var (Long «List» (Short «length»)); Var (Short «v8»)]]])
                         (Let (SOME «v1»)
                            (App Opapp
                               [App Opapp
                                  [App Opapp
                                     [App Opapp
                                        [Var (Short «cps_transform_letinit»);
                                         Con (SOME (Short «::»))
                                           [Con NONE
                                              [Var (Short «v4»);
                                               Con (SOME (Long «Ast» (Short «Ident»)))
                                                 [Con (SOME (Long «Ast» (Short «Short»))) [Var (Short «v2»)]]];
                                            Var (Short «v8»)]]; Var (Short «v5»)]; Var (Short «v10»)]; Var (Short «v7»)])
                            (Con (SOME (Long «Ast» (Short «Let»)))
                               [Con (SOME (Short «Some»)) [Lit (StrLit «k»)];
                                Con (SOME (Long «Ast» (Short «Fun»))) [Var (Short «v2»); Var (Short «v1»)];
                                App Opapp [App Opapp [Var (Short «cps_transform»); Var (Short «v3»)]; Lit (StrLit «k»)]])))])]))));
     («cps_transform_seq»,«v3»,
      Fun «v4»
        (Fun «v5»
           (Mat (Var (Short «v4»))
              [(Pcon (SOME (Short «[]»)) [],
                App Opapp [App Opapp [Var (Short «cps_transform»); Var (Short «v5»)]; Var (Short «v3»)]);
               (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
                Con (SOME (Long «Ast» (Short «Let»)))
                  [Con (SOME (Short «Some»)) [Lit (StrLit «k»)];
                   Con (SOME (Long «Ast» (Short «Fun»)))
                     [Lit (StrLit «_»);
                      App Opapp
                        [App Opapp [App Opapp [Var (Short «cps_transform_seq»); Var (Short «v3»)]; Var (Short «v1»)];
                         Var (Short «v5»)]];
                   App Opapp [App Opapp [Var (Short «cps_transform»); Var (Short «v2»)]; Lit (StrLit «k»)]])])))]
    «cps_transform_seq» -/
def cps_transform_seq_v : semanticPrimitives.v :=
  Recclosure (merge_env scheme_compilerProg_env_28 init_env)
    [(implode (lit "cps_transform"), implode (lit "v23"),
        Fun (implode (lit "v24"))
          (Mat (ast.Ident («namespace».Short (implode (lit "v23"))))
            [(Pcon (some («namespace».Short (implode (lit "Apply"))))
                  [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Let")))))
                  [Con (some («namespace».Short (implode (lit "Some")))) [ast.Lit (StrLit (implode (lit "k")))],
                    Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Fun")))))
                      [ast.Lit (StrLit (implode (lit "t"))),
                        App Opapp
                          [App Opapp
                              [App Opapp
                                  [App Opapp
                                      [ast.Ident («namespace».Short (implode (lit "cps_transform_app"))),
                                        Con
                                          (some
                                            («namespace».Long (implode (lit "Ast"))
                                              («namespace».Short (implode (lit "Ident")))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "Ast"))
                                                  («namespace».Short (implode (lit "Short")))))
                                              [ast.Lit (StrLit (implode (lit "t")))]]],
                                    Con (some («namespace».Short (implode (lit "[]")))) []],
                                ast.Ident («namespace».Short (implode (lit "v1")))],
                            ast.Ident («namespace».Short (implode (lit "v24")))]],
                    App Opapp
                      [App Opapp
                          [ast.Ident («namespace».Short (implode (lit "cps_transform"))),
                            ast.Ident («namespace».Short (implode (lit "v2")))],
                        ast.Lit (StrLit (implode (lit "k")))]]),
              (Pcon (some («namespace».Short (implode (lit "Lit")))) [Pvar (implode (lit "v4"))],
                Let (some (implode (lit "v3")))
                  (App Opapp
                    [ast.Ident («namespace».Short (implode (lit "lit_to_ml_val"))),
                      ast.Ident («namespace».Short (implode (lit "v4")))])
                  (Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                    [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Opapp"))))) [],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ident")))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Short")))))
                                [ast.Ident («namespace».Short (implode (lit "v24")))]],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [ast.Ident («namespace».Short (implode (lit "v3"))),
                              Con (some («namespace».Short (implode (lit "[]")))) []]]])),
              (Pcon (some («namespace».Short (implode (lit "Cond"))))
                  [Pvar (implode (lit "v7")), Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Let")))))
                  [Con (some («namespace».Short (implode (lit "Some")))) [ast.Lit (StrLit (implode (lit "k")))],
                    Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Fun")))))
                      [ast.Lit (StrLit (implode (lit "t"))),
                        Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Mat")))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ident")))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "Ast"))
                                      («namespace».Short (implode (lit "Short")))))
                                  [ast.Lit (StrLit (implode (lit "t")))]],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con none
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "Ast"))
                                          («namespace».Short (implode (lit "Pcon")))))
                                      [Con (some («namespace».Short (implode (lit "Some"))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "Ast"))
                                                  («namespace».Short (implode (lit "Short")))))
                                              [ast.Lit (StrLit (implode (lit "SBool")))]],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "Ast"))
                                                  («namespace».Short (implode (lit "Pcon")))))
                                              [Con (some («namespace».Short (implode (lit "Some"))))
                                                  [Con
                                                      (some
                                                        («namespace».Long (implode (lit "Ast"))
                                                          («namespace».Short (implode (lit "Short")))))
                                                      [ast.Lit (StrLit (implode (lit "False")))]],
                                                Con (some («namespace».Short (implode (lit "[]")))) []],
                                            Con (some («namespace».Short (implode (lit "[]")))) []]],
                                    App Opapp
                                      [App Opapp
                                          [ast.Ident («namespace».Short (implode (lit "cps_transform"))),
                                            ast.Ident («namespace».Short (implode (lit "v5")))],
                                        ast.Ident («namespace».Short (implode (lit "v24")))]],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Con none
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "Ast"))
                                              («namespace».Short (implode (lit "Pany")))))
                                          [],
                                        App Opapp
                                          [App Opapp
                                              [ast.Ident («namespace».Short (implode (lit "cps_transform"))),
                                                ast.Ident («namespace».Short (implode (lit "v6")))],
                                            ast.Ident («namespace».Short (implode (lit "v24")))]],
                                    Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                    App Opapp
                      [App Opapp
                          [ast.Ident («namespace».Short (implode (lit "cps_transform"))),
                            ast.Ident («namespace».Short (implode (lit "v7")))],
                        ast.Lit (StrLit (implode (lit "k")))]]),
              (Pcon (some («namespace».Short (implode (lit "Ident")))) [Pvar (implode (lit "v8"))],
                Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Mat")))))
                  [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                      [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Opderef")))))
                          [],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ident")))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "Ast"))
                                      («namespace».Short (implode (lit "Short")))))
                                  [App Opapp
                                      [App Opapp
                                          [ast.Ident
                                              («namespace».Long (implode (lit "String"))
                                                («namespace».Short (implode (lit "strcat")))),
                                            ast.Lit (StrLit (implode (lit "var")))],
                                        ast.Ident («namespace».Short (implode (lit "v8")))]]],
                            Con (some («namespace».Short (implode (lit "[]")))) []]],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Con none
                          [Con
                              (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pcon")))))
                              [Con (some («namespace».Short (implode (lit "Some"))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "Ast"))
                                          («namespace».Short (implode (lit "Short")))))
                                      [ast.Lit (StrLit (implode (lit "None")))]],
                                Con (some («namespace».Short (implode (lit "[]")))) []],
                            Con
                              (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Con")))))
                              [Con (some («namespace».Short (implode (lit "Some"))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "Ast"))
                                          («namespace».Short (implode (lit "Short")))))
                                      [ast.Lit (StrLit (implode (lit "Ex")))]],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "Ast"))
                                          («namespace».Short (implode (lit "Lit")))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "Ast"))
                                              («namespace».Short (implode (lit "Strlit")))))
                                          [ast.Lit (StrLit (implode (lit "Letrec variable touched")))]],
                                    Con (some («namespace».Short (implode (lit "[]")))) []]]],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Con none
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pcon")))))
                                  [Con (some («namespace».Short (implode (lit "Some"))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "Ast"))
                                              («namespace».Short (implode (lit "Short")))))
                                          [ast.Lit (StrLit (implode (lit "Some")))]],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "Ast"))
                                              («namespace».Short (implode (lit "Pvar")))))
                                          [ast.Lit (StrLit (implode (lit "t")))],
                                        Con (some («namespace».Short (implode (lit "[]")))) []]],
                                Con
                                  (some
                                    («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "Ast"))
                                          («namespace».Short (implode (lit "Opapp")))))
                                      [],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "Ast"))
                                              («namespace».Short (implode (lit "Ident")))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "Ast"))
                                                  («namespace».Short (implode (lit "Short")))))
                                              [ast.Ident («namespace».Short (implode (lit "v24")))]],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "Ast"))
                                                  («namespace».Short (implode (lit "Ident")))))
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "Ast"))
                                                      («namespace».Short (implode (lit "Short")))))
                                                  [ast.Lit (StrLit (implode (lit "t")))]],
                                            Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                            Con (some («namespace».Short (implode (lit "[]")))) []]]]),
              (Pcon (some («namespace».Short (implode (lit "Lambda"))))
                  [Pvar (implode (lit "v11")), Pvar (implode (lit "v10")), Pvar (implode (lit "v9"))],
                Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                  [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Opapp"))))) [],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ident")))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Short")))))
                              [ast.Ident («namespace».Short (implode (lit "v24")))]],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Con")))))
                              [Con (some («namespace».Short (implode (lit "Some"))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "Ast"))
                                          («namespace».Short (implode (lit "Short")))))
                                      [ast.Lit (StrLit (implode (lit "Proc")))]],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "Ast"))
                                          («namespace».Short (implode (lit "Fun")))))
                                      [ast.Lit (StrLit (implode (lit "k"))),
                                        Con
                                          (some
                                            («namespace».Long (implode (lit "Ast"))
                                              («namespace».Short (implode (lit "Fun")))))
                                          [ast.Lit (StrLit (implode (lit "ts"))),
                                            App Opapp
                                              [App Opapp
                                                  [App Opapp
                                                      [ast.Ident («namespace».Short (implode (lit "proc_ml"))),
                                                        ast.Ident («namespace».Short (implode (lit "v11")))],
                                                    ast.Ident («namespace».Short (implode (lit "v10")))],
                                                App Opapp
                                                  [App Opapp
                                                      [ast.Ident («namespace».Short (implode (lit "cps_transform"))),
                                                        ast.Ident («namespace».Short (implode (lit "v9")))],
                                                    ast.Lit (StrLit (implode (lit "k")))]]]],
                                    Con (some («namespace».Short (implode (lit "[]")))) []]],
                            Con (some («namespace».Short (implode (lit "[]")))) []]]]),
              (Pcon (some («namespace».Short (implode (lit "Begin"))))
                  [Pvar (implode (lit "v13")), Pvar (implode (lit "v12"))],
                App Opapp
                  [App Opapp
                      [App Opapp
                          [ast.Ident («namespace».Short (implode (lit "cps_transform_seq"))),
                            ast.Ident («namespace».Short (implode (lit "v24")))],
                        ast.Ident («namespace».Short (implode (lit "v13")))],
                    ast.Ident («namespace».Short (implode (lit "v12")))]),
              (Pcon (some («namespace».Short (implode (lit "Set"))))
                  [Pvar (implode (lit "v15")), Pvar (implode (lit "v14"))],
                Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Let")))))
                  [Con (some («namespace».Short (implode (lit "Some")))) [ast.Lit (StrLit (implode (lit "k")))],
                    Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Fun")))))
                      [ast.Lit (StrLit (implode (lit "t"))),
                        App Opapp
                          [App Opapp
                              [App Opapp
                                  [ast.Ident («namespace».Short (implode (lit "refunc_set"))),
                                    Con
                                      (some
                                        («namespace».Long (implode (lit "Ast"))
                                          («namespace».Short (implode (lit "Ident")))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "Ast"))
                                              («namespace».Short (implode (lit "Short")))))
                                          [ast.Lit (StrLit (implode (lit "t")))]]],
                                ast.Ident («namespace».Short (implode (lit "v24")))],
                            ast.Ident («namespace».Short (implode (lit "v15")))]],
                    App Opapp
                      [App Opapp
                          [ast.Ident («namespace».Short (implode (lit "cps_transform"))),
                            ast.Ident («namespace».Short (implode (lit "v14")))],
                        ast.Lit (StrLit (implode (lit "k")))]]),
              (Pcon (some («namespace».Short (implode (lit "Letrec"))))
                  [Pvar (implode (lit "v17")), Pvar (implode (lit "v16"))],
                App Opapp
                  [App Opapp
                      [ast.Ident («namespace».Short (implode (lit "letpreinit_ml"))),
                        App Opapp
                          [App Opapp
                              [ast.Ident
                                  («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                                ast.Ident («namespace».Short (implode (lit "fst")))],
                            ast.Ident («namespace».Short (implode (lit "v17")))]],
                    App Opapp
                      [App Opapp
                          [App Opapp
                              [App Opapp
                                  [ast.Ident («namespace».Short (implode (lit "cps_transform_letinit"))),
                                    Con (some («namespace».Short (implode (lit "[]")))) []],
                                ast.Ident («namespace».Short (implode (lit "v17")))],
                            ast.Ident («namespace».Short (implode (lit "v16")))],
                        ast.Ident («namespace».Short (implode (lit "v24")))]]),
              (Pcon (some («namespace».Short (implode (lit "Letrecstar"))))
                  [Pvar (implode (lit "v22")), Pvar (implode (lit "v21"))],
                App Opapp
                  [App Opapp
                      [ast.Ident («namespace».Short (implode (lit "letpreinit_ml"))),
                        App Opapp
                          [App Opapp
                              [ast.Ident
                                  («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                                ast.Ident («namespace».Short (implode (lit "fst")))],
                            ast.Ident («namespace».Short (implode (lit "v22")))]],
                    App Opapp
                      [App Opapp
                          [ast.Ident («namespace».Short (implode (lit "cps_transform"))),
                            Con (some («namespace».Short (implode (lit "Begin"))))
                              [App Opapp
                                  [App Opapp
                                      [ast.Ident
                                          («namespace».Long (implode (lit "List"))
                                            («namespace».Short (implode (lit "map")))),
                                        Fun (implode (lit "v20"))
                                          (Mat (ast.Ident («namespace».Short (implode (lit "v20"))))
                                            [(Pcon none [Pvar (implode (lit "v19")), Pvar (implode (lit "v18"))],
                                                Con (some («namespace».Short (implode (lit "Set"))))
                                                  [ast.Ident («namespace».Short (implode (lit "v19"))),
                                                    ast.Ident («namespace».Short (implode (lit "v18")))])])],
                                    ast.Ident («namespace».Short (implode (lit "v22")))],
                                ast.Ident («namespace».Short (implode (lit "v21")))]],
                        ast.Ident («namespace».Short (implode (lit "v24")))]])])),
      (implode (lit "cps_transform_app"), implode (lit "v5"),
        Fun (implode (lit "v6"))
          (Fun (implode (lit "v7"))
            (Fun (implode (lit "v8"))
              (Mat (ast.Ident («namespace».Short (implode (lit "v7"))))
                [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                    Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                      [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Opapp")))))
                          [],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "Ast"))
                                      («namespace».Short (implode (lit "Opapp")))))
                                  [],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "Ast"))
                                          («namespace».Short (implode (lit "App")))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "Ast"))
                                              («namespace».Short (implode (lit "Opapp")))))
                                          [],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "Ast"))
                                                  («namespace».Short (implode (lit "Ident")))))
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "Ast"))
                                                      («namespace».Short (implode (lit "Short")))))
                                                  [ast.Lit (StrLit (implode (lit "app")))]],
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "Ast"))
                                                      («namespace».Short (implode (lit "Ident")))))
                                                  [Con
                                                      (some
                                                        («namespace».Long (implode (lit "Ast"))
                                                          («namespace».Short (implode (lit "Short")))))
                                                      [ast.Ident («namespace».Short (implode (lit "v8")))]],
                                                Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [ast.Ident («namespace».Short (implode (lit "v5"))),
                                        Con (some («namespace».Short (implode (lit "[]")))) []]]],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [App Opapp
                                  [ast.Ident («namespace».Short (implode (lit "cons_list"))),
                                    App Opapp
                                      [ast.Ident
                                          («namespace».Long (implode (lit "List"))
                                            («namespace».Short (implode (lit "rev")))),
                                        ast.Ident («namespace».Short (implode (lit "v6")))]],
                                Con (some («namespace».Short (implode (lit "[]")))) []]]]),
                  (Pcon (some («namespace».Short (implode (lit "::"))))
                      [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                    Let (some (implode (lit "v2")))
                      (App Opapp
                        [App Opapp
                            [ast.Ident
                                («namespace».Long (implode (lit "String"))
                                  («namespace».Short (implode (lit "strcat")))),
                              ast.Lit (StrLit (implode (lit "t")))],
                          App Opapp
                            [ast.Ident
                                («namespace».Long (implode (lit "Int")) («namespace».Short (implode (lit "toString")))),
                              App Opapp
                                [ast.Ident
                                    («namespace».Long (implode (lit "List"))
                                      («namespace».Short (implode (lit "length")))),
                                  ast.Ident («namespace».Short (implode (lit "v6")))]]])
                      (Let (some (implode (lit "v1")))
                        (App Opapp
                          [App Opapp
                              [App Opapp
                                  [App Opapp
                                      [ast.Ident («namespace».Short (implode (lit "cps_transform_app"))),
                                        ast.Ident («namespace».Short (implode (lit "v5")))],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "Ast"))
                                              («namespace».Short (implode (lit "Ident")))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "Ast"))
                                                  («namespace».Short (implode (lit "Short")))))
                                              [ast.Ident («namespace».Short (implode (lit "v2")))]],
                                        ast.Ident («namespace».Short (implode (lit "v6")))]],
                                ast.Ident («namespace».Short (implode (lit "v3")))],
                            ast.Ident («namespace».Short (implode (lit "v8")))])
                        (Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Let")))))
                          [Con (some («namespace».Short (implode (lit "Some")))) [ast.Lit (StrLit (implode (lit "k")))],
                            Con
                              (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Fun")))))
                              [ast.Ident («namespace».Short (implode (lit "v2"))),
                                ast.Ident («namespace».Short (implode (lit "v1")))],
                            App Opapp
                              [App Opapp
                                  [ast.Ident («namespace».Short (implode (lit "cps_transform"))),
                                    ast.Ident («namespace».Short (implode (lit "v4")))],
                                ast.Lit (StrLit (implode (lit "k")))]])))])))),
      (implode (lit "cps_transform_letinit"), implode (lit "v8"),
        Fun (implode (lit "v9"))
          (Fun (implode (lit "v10"))
            (Fun (implode (lit "v7"))
              (Mat (ast.Ident («namespace».Short (implode (lit "v9"))))
                [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                    App Opapp
                      [App Opapp
                          [ast.Ident («namespace».Short (implode (lit "letinit_ml"))),
                            ast.Ident («namespace».Short (implode (lit "v8")))],
                        App Opapp
                          [App Opapp
                              [ast.Ident («namespace».Short (implode (lit "cps_transform"))),
                                ast.Ident («namespace».Short (implode (lit "v10")))],
                            ast.Ident («namespace».Short (implode (lit "v7")))]]),
                  (Pcon (some («namespace».Short (implode (lit "::"))))
                      [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                    Mat (ast.Ident («namespace».Short (implode (lit "v6"))))
                      [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                          Let (some (implode (lit "v2")))
                            (App Opapp
                              [App Opapp
                                  [ast.Ident
                                      («namespace».Long (implode (lit "String"))
                                        («namespace».Short (implode (lit "strcat")))),
                                    ast.Lit (StrLit (implode (lit "t")))],
                                App Opapp
                                  [ast.Ident
                                      («namespace».Long (implode (lit "Int"))
                                        («namespace».Short (implode (lit "toString")))),
                                    App Opapp
                                      [ast.Ident
                                          («namespace».Long (implode (lit "List"))
                                            («namespace».Short (implode (lit "length")))),
                                        ast.Ident («namespace».Short (implode (lit "v8")))]]])
                            (Let (some (implode (lit "v1")))
                              (App Opapp
                                [App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [ast.Ident («namespace».Short (implode (lit "cps_transform_letinit"))),
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Con none
                                                    [ast.Ident («namespace».Short (implode (lit "v4"))),
                                                      Con
                                                        (some
                                                          («namespace».Long (implode (lit "Ast"))
                                                            («namespace».Short (implode (lit "Ident")))))
                                                        [Con
                                                            (some
                                                              («namespace».Long (implode (lit "Ast"))
                                                                («namespace».Short (implode (lit "Short")))))
                                                            [ast.Ident («namespace».Short (implode (lit "v2")))]]],
                                                  ast.Ident («namespace».Short (implode (lit "v8")))]],
                                          ast.Ident («namespace».Short (implode (lit "v5")))],
                                      ast.Ident («namespace».Short (implode (lit "v10")))],
                                  ast.Ident («namespace».Short (implode (lit "v7")))])
                              (Con
                                (some
                                  («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Let")))))
                                [Con (some («namespace».Short (implode (lit "Some"))))
                                    [ast.Lit (StrLit (implode (lit "k")))],
                                  Con
                                    (some
                                      («namespace».Long (implode (lit "Ast"))
                                        («namespace».Short (implode (lit "Fun")))))
                                    [ast.Ident («namespace».Short (implode (lit "v2"))),
                                      ast.Ident («namespace».Short (implode (lit "v1")))],
                                  App Opapp
                                    [App Opapp
                                        [ast.Ident («namespace».Short (implode (lit "cps_transform"))),
                                          ast.Ident («namespace».Short (implode (lit "v3")))],
                                      ast.Lit (StrLit (implode (lit "k")))]])))])])))),
      (implode (lit "cps_transform_seq"), implode (lit "v3"),
        Fun (implode (lit "v4"))
          (Fun (implode (lit "v5"))
            (Mat (ast.Ident («namespace».Short (implode (lit "v4"))))
              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                  App Opapp
                    [App Opapp
                        [ast.Ident («namespace».Short (implode (lit "cps_transform"))),
                          ast.Ident («namespace».Short (implode (lit "v5")))],
                      ast.Ident («namespace».Short (implode (lit "v3")))]),
                (Pcon (some («namespace».Short (implode (lit "::"))))
                    [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                  Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Let")))))
                    [Con (some («namespace».Short (implode (lit "Some")))) [ast.Lit (StrLit (implode (lit "k")))],
                      Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Fun")))))
                        [ast.Lit (StrLit (implode (lit "_"))),
                          App Opapp
                            [App Opapp
                                [App Opapp
                                    [ast.Ident («namespace».Short (implode (lit "cps_transform_seq"))),
                                      ast.Ident («namespace».Short (implode (lit "v3")))],
                                  ast.Ident («namespace».Short (implode (lit "v1")))],
                              ast.Ident («namespace».Short (implode (lit "v5")))]],
                      App Opapp
                        [App Opapp
                            [ast.Ident («namespace».Short (implode (lit "cps_transform"))),
                              ast.Ident («namespace».Short (implode (lit "v2")))],
                          ast.Lit (StrLit (implode (lit "k")))]])])))]
    (implode (lit "cps_transform_seq"))

/- HOL4: cps_transform_v =
  Recclosure (merge_env scheme_compilerProg_env_28 init_env)
    [(«cps_transform»,«v23»,
      Fun «v24»
        (Mat (Var (Short «v23»))
           [(Pcon (SOME (Short «Apply»)) [Pvar «v2»; Pvar «v1»],
             Con (SOME (Long «Ast» (Short «Let»)))
               [Con (SOME (Short «Some»)) [Lit (StrLit «k»)];
                Con (SOME (Long «Ast» (Short «Fun»)))
                  [Lit (StrLit «t»);
                   App Opapp
                     [App Opapp
                        [App Opapp
                           [App Opapp
                              [Var (Short «cps_transform_app»);
                               Con (SOME (Long «Ast» (Short «Ident»)))
                                 [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «t»)]]];
                            Con (SOME (Short «[]»)) []]; Var (Short «v1»)]; Var (Short «v24»)]];
                App Opapp [App Opapp [Var (Short «cps_transform»); Var (Short «v2»)]; Lit (StrLit «k»)]]);
            (Pcon (SOME (Short «Lit»)) [Pvar «v4»],
             Let (SOME «v3») (App Opapp [Var (Short «lit_to_ml_val»); Var (Short «v4»)])
               (Con (SOME (Long «Ast» (Short «App»)))
                  [Con (SOME (Long «Ast» (Short «Opapp»))) [];
                   Con (SOME (Short «::»))
                     [Con (SOME (Long «Ast» (Short «Ident»)))
                        [Con (SOME (Long «Ast» (Short «Short»))) [Var (Short «v24»)]];
                      Con (SOME (Short «::»)) [Var (Short «v3»); Con (SOME (Short «[]»)) []]]]));
            (Pcon (SOME (Short «Cond»)) [Pvar «v7»; Pvar «v6»; Pvar «v5»],
             Con (SOME (Long «Ast» (Short «Let»)))
               [Con (SOME (Short «Some»)) [Lit (StrLit «k»)];
                Con (SOME (Long «Ast» (Short «Fun»)))
                  [Lit (StrLit «t»);
                   Con (SOME (Long «Ast» (Short «Mat»)))
                     [Con (SOME (Long «Ast» (Short «Ident»)))
                        [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «t»)]];
                      Con (SOME (Short «::»))
                        [Con NONE
                           [Con (SOME (Long «Ast» (Short «Pcon»)))
                              [Con (SOME (Short «Some»))
                                 [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «SBool»)]];
                               Con (SOME (Short «::»))
                                 [Con (SOME (Long «Ast» (Short «Pcon»)))
                                    [Con (SOME (Short «Some»))
                                       [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «False»)]];
                                     Con (SOME (Short «[]»)) []]; Con (SOME (Short «[]»)) []]];
                            App Opapp [App Opapp [Var (Short «cps_transform»); Var (Short «v5»)]; Var (Short «v24»)]];
                         Con (SOME (Short «::»))
                           [Con NONE
                              [Con (SOME (Long «Ast» (Short «Pany»))) [];
                               App Opapp [App Opapp [Var (Short «cps_transform»); Var (Short «v6»)]; Var (Short «v24»)]];
                            Con (SOME (Short «[]»)) []]]]];
                App Opapp [App Opapp [Var (Short «cps_transform»); Var (Short «v7»)]; Lit (StrLit «k»)]]);
            (Pcon (SOME (Short «Ident»)) [Pvar «v8»],
             Con (SOME (Long «Ast» (Short «Mat»)))
               [Con (SOME (Long «Ast» (Short «App»)))
                  [Con (SOME (Long «Ast» (Short «Opderef»))) [];
                   Con (SOME (Short «::»))
                     [Con (SOME (Long «Ast» (Short «Ident»)))
                        [Con (SOME (Long «Ast» (Short «Short»)))
                           [App Opapp
                              [App Opapp [Var (Long «String» (Short «strcat»)); Lit (StrLit «var»)]; Var (Short «v8»)]]];
                      Con (SOME (Short «[]»)) []]];
                Con (SOME (Short «::»))
                  [Con NONE
                     [Con (SOME (Long «Ast» (Short «Pcon»)))
                        [Con (SOME (Short «Some»)) [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «None»)]];
                         Con (SOME (Short «[]»)) []];
                      Con (SOME (Long «Ast» (Short «Con»)))
                        [Con (SOME (Short «Some»)) [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «Ex»)]];
                         Con (SOME (Short «::»))
                           [Con (SOME (Long «Ast» (Short «Lit»)))
                              [Con (SOME (Long «Ast» (Short «Strlit»))) [Lit (StrLit «Letrec variable touched»)]];
                            Con (SOME (Short «[]»)) []]]];
                   Con (SOME (Short «::»))
                     [Con NONE
                        [Con (SOME (Long «Ast» (Short «Pcon»)))
                           [Con (SOME (Short «Some»)) [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «Some»)]];
                            Con (SOME (Short «::»))
                              [Con (SOME (Long «Ast» (Short «Pvar»))) [Lit (StrLit «t»)]; Con (SOME (Short «[]»)) []]];
                         Con (SOME (Long «Ast» (Short «App»)))
                           [Con (SOME (Long «Ast» (Short «Opapp»))) [];
                            Con (SOME (Short «::»))
                              [Con (SOME (Long «Ast» (Short «Ident»)))
                                 [Con (SOME (Long «Ast» (Short «Short»))) [Var (Short «v24»)]];
                               Con (SOME (Short «::»))
                                 [Con (SOME (Long «Ast» (Short «Ident»)))
                                    [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «t»)]];
                                  Con (SOME (Short «[]»)) []]]]]; Con (SOME (Short «[]»)) []]]]);
            (Pcon (SOME (Short «Lambda»)) [Pvar «v11»; Pvar «v10»; Pvar «v9»],
             Con (SOME (Long «Ast» (Short «App»)))
               [Con (SOME (Long «Ast» (Short «Opapp»))) [];
                Con (SOME (Short «::»))
                  [Con (SOME (Long «Ast» (Short «Ident»))) [Con (SOME (Long «Ast» (Short «Short»))) [Var (Short «v24»)]];
                   Con (SOME (Short «::»))
                     [Con (SOME (Long «Ast» (Short «Con»)))
                        [Con (SOME (Short «Some»)) [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «Proc»)]];
                         Con (SOME (Short «::»))
                           [Con (SOME (Long «Ast» (Short «Fun»)))
                              [Lit (StrLit «k»);
                               Con (SOME (Long «Ast» (Short «Fun»)))
                                 [Lit (StrLit «ts»);
                                  App Opapp
                                    [App Opapp [App Opapp [Var (Short «proc_ml»); Var (Short «v11»)]; Var (Short «v10»)];
                                     App Opapp
                                       [App Opapp [Var (Short «cps_transform»); Var (Short «v9»)]; Lit (StrLit «k»)]]]];
                            Con (SOME (Short «[]»)) []]]; Con (SOME (Short «[]»)) []]]]);
            (Pcon (SOME (Short «Begin»)) [Pvar «v13»; Pvar «v12»],
             App Opapp
               [App Opapp [App Opapp [Var (Short «cps_transform_seq»); Var (Short «v24»)]; Var (Short «v13»)];
                Var (Short «v12»)]);
            (Pcon (SOME (Short «Set»)) [Pvar «v15»; Pvar «v14»],
             Con (SOME (Long «Ast» (Short «Let»)))
               [Con (SOME (Short «Some»)) [Lit (StrLit «k»)];
                Con (SOME (Long «Ast» (Short «Fun»)))
                  [Lit (StrLit «t»);
                   App Opapp
                     [App Opapp
                        [App Opapp
                           [Var (Short «refunc_set»);
                            Con (SOME (Long «Ast» (Short «Ident»)))
                              [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «t»)]]]; Var (Short «v24»)];
                      Var (Short «v15»)]];
                App Opapp [App Opapp [Var (Short «cps_transform»); Var (Short «v14»)]; Lit (StrLit «k»)]]);
            (Pcon (SOME (Short «Letrec»)) [Pvar «v17»; Pvar «v16»],
             App Opapp
               [App Opapp
                  [Var (Short «letpreinit_ml»);
                   App Opapp [App Opapp [Var (Long «List» (Short «map»)); Var (Short «fst»)]; Var (Short «v17»)]];
                App Opapp
                  [App Opapp
                     [App Opapp
                        [App Opapp [Var (Short «cps_transform_letinit»); Con (SOME (Short «[]»)) []]; Var (Short «v17»)];
                      Var (Short «v16»)]; Var (Short «v24»)]]);
            (Pcon (SOME (Short «Letrecstar»)) [Pvar «v22»; Pvar «v21»],
             App Opapp
               [App Opapp
                  [Var (Short «letpreinit_ml»);
                   App Opapp [App Opapp [Var (Long «List» (Short «map»)); Var (Short «fst»)]; Var (Short «v22»)]];
                App Opapp
                  [App Opapp
                     [Var (Short «cps_transform»);
                      Con (SOME (Short «Begin»))
                        [App Opapp
                           [App Opapp
                              [Var (Long «List» (Short «map»));
                               Fun «v20»
                                 (Mat (Var (Short «v20»))
                                    [(Pcon NONE [Pvar «v19»; Pvar «v18»],
                                      Con (SOME (Short «Set»)) [Var (Short «v19»); Var (Short «v18»)])])];
                            Var (Short «v22»)]; Var (Short «v21»)]]; Var (Short «v24»)]])]));
     («cps_transform_app»,«v5»,
      Fun «v6»
        (Fun «v7»
           (Fun «v8»
              (Mat (Var (Short «v7»))
                 [(Pcon (SOME (Short «[]»)) [],
                   Con (SOME (Long «Ast» (Short «App»)))
                     [Con (SOME (Long «Ast» (Short «Opapp»))) [];
                      Con (SOME (Short «::»))
                        [Con (SOME (Long «Ast» (Short «App»)))
                           [Con (SOME (Long «Ast» (Short «Opapp»))) [];
                            Con (SOME (Short «::»))
                              [Con (SOME (Long «Ast» (Short «App»)))
                                 [Con (SOME (Long «Ast» (Short «Opapp»))) [];
                                  Con (SOME (Short «::»))
                                    [Con (SOME (Long «Ast» (Short «Ident»)))
                                       [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «app»)]];
                                     Con (SOME (Short «::»))
                                       [Con (SOME (Long «Ast» (Short «Ident»)))
                                          [Con (SOME (Long «Ast» (Short «Short»))) [Var (Short «v8»)]];
                                        Con (SOME (Short «[]»)) []]]];
                               Con (SOME (Short «::»)) [Var (Short «v5»); Con (SOME (Short «[]»)) []]]];
                         Con (SOME (Short «::»))
                           [App Opapp
                              [Var (Short «cons_list»); App Opapp [Var (Long «List» (Short «rev»)); Var (Short «v6»)]];
                            Con (SOME (Short «[]»)) []]]]);
                  (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
                   Let (SOME «v2»)
                     (App Opapp
                        [App Opapp [Var (Long «String» (Short «strcat»)); Lit (StrLit «t»)];
                         App Opapp
                           [Var (Long «Int» (Short «toString»));
                            App Opapp [Var (Long «List» (Short «length»)); Var (Short «v6»)]]])
                     (Let (SOME «v1»)
                        (App Opapp
                           [App Opapp
                              [App Opapp
                                 [App Opapp [Var (Short «cps_transform_app»); Var (Short «v5»)];
                                  Con (SOME (Short «::»))
                                    [Con (SOME (Long «Ast» (Short «Ident»)))
                                       [Con (SOME (Long «Ast» (Short «Short»))) [Var (Short «v2»)]]; Var (Short «v6»)]];
                               Var (Short «v3»)]; Var (Short «v8»)])
                        (Con (SOME (Long «Ast» (Short «Let»)))
                           [Con (SOME (Short «Some»)) [Lit (StrLit «k»)];
                            Con (SOME (Long «Ast» (Short «Fun»))) [Var (Short «v2»); Var (Short «v1»)];
                            App Opapp [App Opapp [Var (Short «cps_transform»); Var (Short «v4»)]; Lit (StrLit «k»)]])))]))));
     («cps_transform_letinit»,«v8»,
      Fun «v9»
        (Fun «v10»
           (Fun «v7»
              (Mat (Var (Short «v9»))
                 [(Pcon (SOME (Short «[]»)) [],
                   App Opapp
                     [App Opapp [Var (Short «letinit_ml»); Var (Short «v8»)];
                      App Opapp [App Opapp [Var (Short «cps_transform»); Var (Short «v10»)]; Var (Short «v7»)]]);
                  (Pcon (SOME (Short «::»)) [Pvar «v6»; Pvar «v5»],
                   Mat (Var (Short «v6»))
                     [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                       Let (SOME «v2»)
                         (App Opapp
                            [App Opapp [Var (Long «String» (Short «strcat»)); Lit (StrLit «t»)];
                             App Opapp
                               [Var (Long «Int» (Short «toString»));
                                App Opapp [Var (Long «List» (Short «length»)); Var (Short «v8»)]]])
                         (Let (SOME «v1»)
                            (App Opapp
                               [App Opapp
                                  [App Opapp
                                     [App Opapp
                                        [Var (Short «cps_transform_letinit»);
                                         Con (SOME (Short «::»))
                                           [Con NONE
                                              [Var (Short «v4»);
                                               Con (SOME (Long «Ast» (Short «Ident»)))
                                                 [Con (SOME (Long «Ast» (Short «Short»))) [Var (Short «v2»)]]];
                                            Var (Short «v8»)]]; Var (Short «v5»)]; Var (Short «v10»)]; Var (Short «v7»)])
                            (Con (SOME (Long «Ast» (Short «Let»)))
                               [Con (SOME (Short «Some»)) [Lit (StrLit «k»)];
                                Con (SOME (Long «Ast» (Short «Fun»))) [Var (Short «v2»); Var (Short «v1»)];
                                App Opapp [App Opapp [Var (Short «cps_transform»); Var (Short «v3»)]; Lit (StrLit «k»)]])))])]))));
     («cps_transform_seq»,«v3»,
      Fun «v4»
        (Fun «v5»
           (Mat (Var (Short «v4»))
              [(Pcon (SOME (Short «[]»)) [],
                App Opapp [App Opapp [Var (Short «cps_transform»); Var (Short «v5»)]; Var (Short «v3»)]);
               (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
                Con (SOME (Long «Ast» (Short «Let»)))
                  [Con (SOME (Short «Some»)) [Lit (StrLit «k»)];
                   Con (SOME (Long «Ast» (Short «Fun»)))
                     [Lit (StrLit «_»);
                      App Opapp
                        [App Opapp [App Opapp [Var (Short «cps_transform_seq»); Var (Short «v3»)]; Var (Short «v1»)];
                         Var (Short «v5»)]];
                   App Opapp [App Opapp [Var (Short «cps_transform»); Var (Short «v2»)]; Lit (StrLit «k»)]])])))]
    «cps_transform» -/
def cps_transform_v : semanticPrimitives.v :=
  Recclosure (merge_env scheme_compilerProg_env_28 init_env)
    [(implode (lit "cps_transform"), implode (lit "v23"),
        Fun (implode (lit "v24"))
          (Mat (ast.Ident («namespace».Short (implode (lit "v23"))))
            [(Pcon (some («namespace».Short (implode (lit "Apply"))))
                  [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Let")))))
                  [Con (some («namespace».Short (implode (lit "Some")))) [ast.Lit (StrLit (implode (lit "k")))],
                    Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Fun")))))
                      [ast.Lit (StrLit (implode (lit "t"))),
                        App Opapp
                          [App Opapp
                              [App Opapp
                                  [App Opapp
                                      [ast.Ident («namespace».Short (implode (lit "cps_transform_app"))),
                                        Con
                                          (some
                                            («namespace».Long (implode (lit "Ast"))
                                              («namespace».Short (implode (lit "Ident")))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "Ast"))
                                                  («namespace».Short (implode (lit "Short")))))
                                              [ast.Lit (StrLit (implode (lit "t")))]]],
                                    Con (some («namespace».Short (implode (lit "[]")))) []],
                                ast.Ident («namespace».Short (implode (lit "v1")))],
                            ast.Ident («namespace».Short (implode (lit "v24")))]],
                    App Opapp
                      [App Opapp
                          [ast.Ident («namespace».Short (implode (lit "cps_transform"))),
                            ast.Ident («namespace».Short (implode (lit "v2")))],
                        ast.Lit (StrLit (implode (lit "k")))]]),
              (Pcon (some («namespace».Short (implode (lit "Lit")))) [Pvar (implode (lit "v4"))],
                Let (some (implode (lit "v3")))
                  (App Opapp
                    [ast.Ident («namespace».Short (implode (lit "lit_to_ml_val"))),
                      ast.Ident («namespace».Short (implode (lit "v4")))])
                  (Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                    [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Opapp"))))) [],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ident")))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Short")))))
                                [ast.Ident («namespace».Short (implode (lit "v24")))]],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [ast.Ident («namespace».Short (implode (lit "v3"))),
                              Con (some («namespace».Short (implode (lit "[]")))) []]]])),
              (Pcon (some («namespace».Short (implode (lit "Cond"))))
                  [Pvar (implode (lit "v7")), Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Let")))))
                  [Con (some («namespace».Short (implode (lit "Some")))) [ast.Lit (StrLit (implode (lit "k")))],
                    Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Fun")))))
                      [ast.Lit (StrLit (implode (lit "t"))),
                        Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Mat")))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ident")))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "Ast"))
                                      («namespace».Short (implode (lit "Short")))))
                                  [ast.Lit (StrLit (implode (lit "t")))]],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con none
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "Ast"))
                                          («namespace».Short (implode (lit "Pcon")))))
                                      [Con (some («namespace».Short (implode (lit "Some"))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "Ast"))
                                                  («namespace».Short (implode (lit "Short")))))
                                              [ast.Lit (StrLit (implode (lit "SBool")))]],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "Ast"))
                                                  («namespace».Short (implode (lit "Pcon")))))
                                              [Con (some («namespace».Short (implode (lit "Some"))))
                                                  [Con
                                                      (some
                                                        («namespace».Long (implode (lit "Ast"))
                                                          («namespace».Short (implode (lit "Short")))))
                                                      [ast.Lit (StrLit (implode (lit "False")))]],
                                                Con (some («namespace».Short (implode (lit "[]")))) []],
                                            Con (some («namespace».Short (implode (lit "[]")))) []]],
                                    App Opapp
                                      [App Opapp
                                          [ast.Ident («namespace».Short (implode (lit "cps_transform"))),
                                            ast.Ident («namespace».Short (implode (lit "v5")))],
                                        ast.Ident («namespace».Short (implode (lit "v24")))]],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Con none
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "Ast"))
                                              («namespace».Short (implode (lit "Pany")))))
                                          [],
                                        App Opapp
                                          [App Opapp
                                              [ast.Ident («namespace».Short (implode (lit "cps_transform"))),
                                                ast.Ident («namespace».Short (implode (lit "v6")))],
                                            ast.Ident («namespace».Short (implode (lit "v24")))]],
                                    Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                    App Opapp
                      [App Opapp
                          [ast.Ident («namespace».Short (implode (lit "cps_transform"))),
                            ast.Ident («namespace».Short (implode (lit "v7")))],
                        ast.Lit (StrLit (implode (lit "k")))]]),
              (Pcon (some («namespace».Short (implode (lit "Ident")))) [Pvar (implode (lit "v8"))],
                Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Mat")))))
                  [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                      [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Opderef")))))
                          [],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ident")))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "Ast"))
                                      («namespace».Short (implode (lit "Short")))))
                                  [App Opapp
                                      [App Opapp
                                          [ast.Ident
                                              («namespace».Long (implode (lit "String"))
                                                («namespace».Short (implode (lit "strcat")))),
                                            ast.Lit (StrLit (implode (lit "var")))],
                                        ast.Ident («namespace».Short (implode (lit "v8")))]]],
                            Con (some («namespace».Short (implode (lit "[]")))) []]],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Con none
                          [Con
                              (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pcon")))))
                              [Con (some («namespace».Short (implode (lit "Some"))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "Ast"))
                                          («namespace».Short (implode (lit "Short")))))
                                      [ast.Lit (StrLit (implode (lit "None")))]],
                                Con (some («namespace».Short (implode (lit "[]")))) []],
                            Con
                              (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Con")))))
                              [Con (some («namespace».Short (implode (lit "Some"))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "Ast"))
                                          («namespace».Short (implode (lit "Short")))))
                                      [ast.Lit (StrLit (implode (lit "Ex")))]],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "Ast"))
                                          («namespace».Short (implode (lit "Lit")))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "Ast"))
                                              («namespace».Short (implode (lit "Strlit")))))
                                          [ast.Lit (StrLit (implode (lit "Letrec variable touched")))]],
                                    Con (some («namespace».Short (implode (lit "[]")))) []]]],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Con none
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pcon")))))
                                  [Con (some («namespace».Short (implode (lit "Some"))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "Ast"))
                                              («namespace».Short (implode (lit "Short")))))
                                          [ast.Lit (StrLit (implode (lit "Some")))]],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "Ast"))
                                              («namespace».Short (implode (lit "Pvar")))))
                                          [ast.Lit (StrLit (implode (lit "t")))],
                                        Con (some («namespace».Short (implode (lit "[]")))) []]],
                                Con
                                  (some
                                    («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "Ast"))
                                          («namespace».Short (implode (lit "Opapp")))))
                                      [],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "Ast"))
                                              («namespace».Short (implode (lit "Ident")))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "Ast"))
                                                  («namespace».Short (implode (lit "Short")))))
                                              [ast.Ident («namespace».Short (implode (lit "v24")))]],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "Ast"))
                                                  («namespace».Short (implode (lit "Ident")))))
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "Ast"))
                                                      («namespace».Short (implode (lit "Short")))))
                                                  [ast.Lit (StrLit (implode (lit "t")))]],
                                            Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                            Con (some («namespace».Short (implode (lit "[]")))) []]]]),
              (Pcon (some («namespace».Short (implode (lit "Lambda"))))
                  [Pvar (implode (lit "v11")), Pvar (implode (lit "v10")), Pvar (implode (lit "v9"))],
                Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                  [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Opapp"))))) [],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ident")))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Short")))))
                              [ast.Ident («namespace».Short (implode (lit "v24")))]],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Con")))))
                              [Con (some («namespace».Short (implode (lit "Some"))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "Ast"))
                                          («namespace».Short (implode (lit "Short")))))
                                      [ast.Lit (StrLit (implode (lit "Proc")))]],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "Ast"))
                                          («namespace».Short (implode (lit "Fun")))))
                                      [ast.Lit (StrLit (implode (lit "k"))),
                                        Con
                                          (some
                                            («namespace».Long (implode (lit "Ast"))
                                              («namespace».Short (implode (lit "Fun")))))
                                          [ast.Lit (StrLit (implode (lit "ts"))),
                                            App Opapp
                                              [App Opapp
                                                  [App Opapp
                                                      [ast.Ident («namespace».Short (implode (lit "proc_ml"))),
                                                        ast.Ident («namespace».Short (implode (lit "v11")))],
                                                    ast.Ident («namespace».Short (implode (lit "v10")))],
                                                App Opapp
                                                  [App Opapp
                                                      [ast.Ident («namespace».Short (implode (lit "cps_transform"))),
                                                        ast.Ident («namespace».Short (implode (lit "v9")))],
                                                    ast.Lit (StrLit (implode (lit "k")))]]]],
                                    Con (some («namespace».Short (implode (lit "[]")))) []]],
                            Con (some («namespace».Short (implode (lit "[]")))) []]]]),
              (Pcon (some («namespace».Short (implode (lit "Begin"))))
                  [Pvar (implode (lit "v13")), Pvar (implode (lit "v12"))],
                App Opapp
                  [App Opapp
                      [App Opapp
                          [ast.Ident («namespace».Short (implode (lit "cps_transform_seq"))),
                            ast.Ident («namespace».Short (implode (lit "v24")))],
                        ast.Ident («namespace».Short (implode (lit "v13")))],
                    ast.Ident («namespace».Short (implode (lit "v12")))]),
              (Pcon (some («namespace».Short (implode (lit "Set"))))
                  [Pvar (implode (lit "v15")), Pvar (implode (lit "v14"))],
                Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Let")))))
                  [Con (some («namespace».Short (implode (lit "Some")))) [ast.Lit (StrLit (implode (lit "k")))],
                    Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Fun")))))
                      [ast.Lit (StrLit (implode (lit "t"))),
                        App Opapp
                          [App Opapp
                              [App Opapp
                                  [ast.Ident («namespace».Short (implode (lit "refunc_set"))),
                                    Con
                                      (some
                                        («namespace».Long (implode (lit "Ast"))
                                          («namespace».Short (implode (lit "Ident")))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "Ast"))
                                              («namespace».Short (implode (lit "Short")))))
                                          [ast.Lit (StrLit (implode (lit "t")))]]],
                                ast.Ident («namespace».Short (implode (lit "v24")))],
                            ast.Ident («namespace».Short (implode (lit "v15")))]],
                    App Opapp
                      [App Opapp
                          [ast.Ident («namespace».Short (implode (lit "cps_transform"))),
                            ast.Ident («namespace».Short (implode (lit "v14")))],
                        ast.Lit (StrLit (implode (lit "k")))]]),
              (Pcon (some («namespace».Short (implode (lit "Letrec"))))
                  [Pvar (implode (lit "v17")), Pvar (implode (lit "v16"))],
                App Opapp
                  [App Opapp
                      [ast.Ident («namespace».Short (implode (lit "letpreinit_ml"))),
                        App Opapp
                          [App Opapp
                              [ast.Ident
                                  («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                                ast.Ident («namespace».Short (implode (lit "fst")))],
                            ast.Ident («namespace».Short (implode (lit "v17")))]],
                    App Opapp
                      [App Opapp
                          [App Opapp
                              [App Opapp
                                  [ast.Ident («namespace».Short (implode (lit "cps_transform_letinit"))),
                                    Con (some («namespace».Short (implode (lit "[]")))) []],
                                ast.Ident («namespace».Short (implode (lit "v17")))],
                            ast.Ident («namespace».Short (implode (lit "v16")))],
                        ast.Ident («namespace».Short (implode (lit "v24")))]]),
              (Pcon (some («namespace».Short (implode (lit "Letrecstar"))))
                  [Pvar (implode (lit "v22")), Pvar (implode (lit "v21"))],
                App Opapp
                  [App Opapp
                      [ast.Ident («namespace».Short (implode (lit "letpreinit_ml"))),
                        App Opapp
                          [App Opapp
                              [ast.Ident
                                  («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                                ast.Ident («namespace».Short (implode (lit "fst")))],
                            ast.Ident («namespace».Short (implode (lit "v22")))]],
                    App Opapp
                      [App Opapp
                          [ast.Ident («namespace».Short (implode (lit "cps_transform"))),
                            Con (some («namespace».Short (implode (lit "Begin"))))
                              [App Opapp
                                  [App Opapp
                                      [ast.Ident
                                          («namespace».Long (implode (lit "List"))
                                            («namespace».Short (implode (lit "map")))),
                                        Fun (implode (lit "v20"))
                                          (Mat (ast.Ident («namespace».Short (implode (lit "v20"))))
                                            [(Pcon none [Pvar (implode (lit "v19")), Pvar (implode (lit "v18"))],
                                                Con (some («namespace».Short (implode (lit "Set"))))
                                                  [ast.Ident («namespace».Short (implode (lit "v19"))),
                                                    ast.Ident («namespace».Short (implode (lit "v18")))])])],
                                    ast.Ident («namespace».Short (implode (lit "v22")))],
                                ast.Ident («namespace».Short (implode (lit "v21")))]],
                        ast.Ident («namespace».Short (implode (lit "v24")))]])])),
      (implode (lit "cps_transform_app"), implode (lit "v5"),
        Fun (implode (lit "v6"))
          (Fun (implode (lit "v7"))
            (Fun (implode (lit "v8"))
              (Mat (ast.Ident («namespace».Short (implode (lit "v7"))))
                [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                    Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                      [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Opapp")))))
                          [],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "Ast"))
                                      («namespace».Short (implode (lit "Opapp")))))
                                  [],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "Ast"))
                                          («namespace».Short (implode (lit "App")))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "Ast"))
                                              («namespace».Short (implode (lit "Opapp")))))
                                          [],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "Ast"))
                                                  («namespace».Short (implode (lit "Ident")))))
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "Ast"))
                                                      («namespace».Short (implode (lit "Short")))))
                                                  [ast.Lit (StrLit (implode (lit "app")))]],
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "Ast"))
                                                      («namespace».Short (implode (lit "Ident")))))
                                                  [Con
                                                      (some
                                                        («namespace».Long (implode (lit "Ast"))
                                                          («namespace».Short (implode (lit "Short")))))
                                                      [ast.Ident («namespace».Short (implode (lit "v8")))]],
                                                Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [ast.Ident («namespace».Short (implode (lit "v5"))),
                                        Con (some («namespace».Short (implode (lit "[]")))) []]]],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [App Opapp
                                  [ast.Ident («namespace».Short (implode (lit "cons_list"))),
                                    App Opapp
                                      [ast.Ident
                                          («namespace».Long (implode (lit "List"))
                                            («namespace».Short (implode (lit "rev")))),
                                        ast.Ident («namespace».Short (implode (lit "v6")))]],
                                Con (some («namespace».Short (implode (lit "[]")))) []]]]),
                  (Pcon (some («namespace».Short (implode (lit "::"))))
                      [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                    Let (some (implode (lit "v2")))
                      (App Opapp
                        [App Opapp
                            [ast.Ident
                                («namespace».Long (implode (lit "String"))
                                  («namespace».Short (implode (lit "strcat")))),
                              ast.Lit (StrLit (implode (lit "t")))],
                          App Opapp
                            [ast.Ident
                                («namespace».Long (implode (lit "Int")) («namespace».Short (implode (lit "toString")))),
                              App Opapp
                                [ast.Ident
                                    («namespace».Long (implode (lit "List"))
                                      («namespace».Short (implode (lit "length")))),
                                  ast.Ident («namespace».Short (implode (lit "v6")))]]])
                      (Let (some (implode (lit "v1")))
                        (App Opapp
                          [App Opapp
                              [App Opapp
                                  [App Opapp
                                      [ast.Ident («namespace».Short (implode (lit "cps_transform_app"))),
                                        ast.Ident («namespace».Short (implode (lit "v5")))],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "Ast"))
                                              («namespace».Short (implode (lit "Ident")))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "Ast"))
                                                  («namespace».Short (implode (lit "Short")))))
                                              [ast.Ident («namespace».Short (implode (lit "v2")))]],
                                        ast.Ident («namespace».Short (implode (lit "v6")))]],
                                ast.Ident («namespace».Short (implode (lit "v3")))],
                            ast.Ident («namespace».Short (implode (lit "v8")))])
                        (Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Let")))))
                          [Con (some («namespace».Short (implode (lit "Some")))) [ast.Lit (StrLit (implode (lit "k")))],
                            Con
                              (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Fun")))))
                              [ast.Ident («namespace».Short (implode (lit "v2"))),
                                ast.Ident («namespace».Short (implode (lit "v1")))],
                            App Opapp
                              [App Opapp
                                  [ast.Ident («namespace».Short (implode (lit "cps_transform"))),
                                    ast.Ident («namespace».Short (implode (lit "v4")))],
                                ast.Lit (StrLit (implode (lit "k")))]])))])))),
      (implode (lit "cps_transform_letinit"), implode (lit "v8"),
        Fun (implode (lit "v9"))
          (Fun (implode (lit "v10"))
            (Fun (implode (lit "v7"))
              (Mat (ast.Ident («namespace».Short (implode (lit "v9"))))
                [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                    App Opapp
                      [App Opapp
                          [ast.Ident («namespace».Short (implode (lit "letinit_ml"))),
                            ast.Ident («namespace».Short (implode (lit "v8")))],
                        App Opapp
                          [App Opapp
                              [ast.Ident («namespace».Short (implode (lit "cps_transform"))),
                                ast.Ident («namespace».Short (implode (lit "v10")))],
                            ast.Ident («namespace».Short (implode (lit "v7")))]]),
                  (Pcon (some («namespace».Short (implode (lit "::"))))
                      [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                    Mat (ast.Ident («namespace».Short (implode (lit "v6"))))
                      [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                          Let (some (implode (lit "v2")))
                            (App Opapp
                              [App Opapp
                                  [ast.Ident
                                      («namespace».Long (implode (lit "String"))
                                        («namespace».Short (implode (lit "strcat")))),
                                    ast.Lit (StrLit (implode (lit "t")))],
                                App Opapp
                                  [ast.Ident
                                      («namespace».Long (implode (lit "Int"))
                                        («namespace».Short (implode (lit "toString")))),
                                    App Opapp
                                      [ast.Ident
                                          («namespace».Long (implode (lit "List"))
                                            («namespace».Short (implode (lit "length")))),
                                        ast.Ident («namespace».Short (implode (lit "v8")))]]])
                            (Let (some (implode (lit "v1")))
                              (App Opapp
                                [App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [ast.Ident («namespace».Short (implode (lit "cps_transform_letinit"))),
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Con none
                                                    [ast.Ident («namespace».Short (implode (lit "v4"))),
                                                      Con
                                                        (some
                                                          («namespace».Long (implode (lit "Ast"))
                                                            («namespace».Short (implode (lit "Ident")))))
                                                        [Con
                                                            (some
                                                              («namespace».Long (implode (lit "Ast"))
                                                                («namespace».Short (implode (lit "Short")))))
                                                            [ast.Ident («namespace».Short (implode (lit "v2")))]]],
                                                  ast.Ident («namespace».Short (implode (lit "v8")))]],
                                          ast.Ident («namespace».Short (implode (lit "v5")))],
                                      ast.Ident («namespace».Short (implode (lit "v10")))],
                                  ast.Ident («namespace».Short (implode (lit "v7")))])
                              (Con
                                (some
                                  («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Let")))))
                                [Con (some («namespace».Short (implode (lit "Some"))))
                                    [ast.Lit (StrLit (implode (lit "k")))],
                                  Con
                                    (some
                                      («namespace».Long (implode (lit "Ast"))
                                        («namespace».Short (implode (lit "Fun")))))
                                    [ast.Ident («namespace».Short (implode (lit "v2"))),
                                      ast.Ident («namespace».Short (implode (lit "v1")))],
                                  App Opapp
                                    [App Opapp
                                        [ast.Ident («namespace».Short (implode (lit "cps_transform"))),
                                          ast.Ident («namespace».Short (implode (lit "v3")))],
                                      ast.Lit (StrLit (implode (lit "k")))]])))])])))),
      (implode (lit "cps_transform_seq"), implode (lit "v3"),
        Fun (implode (lit "v4"))
          (Fun (implode (lit "v5"))
            (Mat (ast.Ident («namespace».Short (implode (lit "v4"))))
              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                  App Opapp
                    [App Opapp
                        [ast.Ident («namespace».Short (implode (lit "cps_transform"))),
                          ast.Ident («namespace».Short (implode (lit "v5")))],
                      ast.Ident («namespace».Short (implode (lit "v3")))]),
                (Pcon (some («namespace».Short (implode (lit "::"))))
                    [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                  Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Let")))))
                    [Con (some («namespace».Short (implode (lit "Some")))) [ast.Lit (StrLit (implode (lit "k")))],
                      Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Fun")))))
                        [ast.Lit (StrLit (implode (lit "_"))),
                          App Opapp
                            [App Opapp
                                [App Opapp
                                    [ast.Ident («namespace».Short (implode (lit "cps_transform_seq"))),
                                      ast.Ident («namespace».Short (implode (lit "v3")))],
                                  ast.Ident («namespace».Short (implode (lit "v1")))],
                              ast.Ident («namespace».Short (implode (lit "v5")))]],
                      App Opapp
                        [App Opapp
                            [ast.Ident («namespace».Short (implode (lit "cps_transform"))),
                              ast.Ident («namespace».Short (implode (lit "v2")))],
                          ast.Lit (StrLit (implode (lit "k")))]])])))]
    (implode (lit "cps_transform"))

/- HOL4: scheme_compilerProg_env_29 =
  write «cps_transform» cps_transform_v
    (write «cps_transform_app» cps_transform_app_v
       (write «cps_transform_letinit» cps_transform_letinit_v
          (write «cps_transform_seq» cps_transform_seq_v scheme_compilerProg_env_28))) -/
def scheme_compilerProg_env_29 : sem_env semanticPrimitives.v :=
  write (implode (lit "cps_transform")) cps_transform_v
    (write (implode (lit "cps_transform_app")) cps_transform_app_v
      (write (implode (lit "cps_transform_letinit")) cps_transform_letinit_v
        (write (implode (lit "cps_transform_seq")) cps_transform_seq_v scheme_compilerProg_env_28)))

/- HOL4: compile_scheme_prog_v =
  Closure (merge_env scheme_compilerProg_env_29 init_env) «v1»
    (Con (SOME (Long «Ast» (Short «Let»)))
       [Con (SOME (Short «Some»)) [Lit (StrLit «k»)];
        Con (SOME (Long «Ast» (Short «Fun»)))
          [Lit (StrLit «t»);
           Con (SOME (Long «Ast» (Short «Ident»))) [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «t»)]]];
        App Opapp [App Opapp [Var (Short «cps_transform»); Var (Short «v1»)]; Lit (StrLit «k»)]]) -/
def compile_scheme_prog_v : semanticPrimitives.v :=
  Closure (merge_env scheme_compilerProg_env_29 init_env) (implode (lit "v1"))
    (Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Let")))))
      [Con (some («namespace».Short (implode (lit "Some")))) [ast.Lit (StrLit (implode (lit "k")))],
        Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Fun")))))
          [ast.Lit (StrLit (implode (lit "t"))),
            Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ident")))))
              [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Short")))))
                  [ast.Lit (StrLit (implode (lit "t")))]]],
        App Opapp
          [App Opapp
              [ast.Ident («namespace».Short (implode (lit "cps_transform"))),
                ast.Ident («namespace».Short (implode (lit "v1")))],
            ast.Lit (StrLit (implode (lit "k")))]])

/- HOL4: scheme_compilerProg_env_30 = write «compile_scheme_prog» compile_scheme_prog_v scheme_compilerProg_env_29 -/
def scheme_compilerProg_env_30 : sem_env semanticPrimitives.v :=
  write (implode (lit "compile_scheme_prog")) compile_scheme_prog_v scheme_compilerProg_env_29

/- HOL4: LIST_TYPE DEC_TYPE scheme_basis_types scheme_basis_types_v ∧
  ∀refs po. ∃refs' po'.
    eval_rel (build_state refs po) (merge_env scheme_compilerProg_env_30 init_env)
      (Con (SOME (Short «::»))
         [Con (SOME (Long «Ast» (Short «Dtype»)))
            [Con (SOME (Long «Ast» (Short «Nolocs»))) [];
             Con (SOME (Short «::»))
               [Con NONE
                  [Con (SOME (Short «::»)) [Lit (StrLit «'a»); Con (SOME (Short «[]»)) []];
                   Con NONE
                     [Lit (StrLit «option»);
                      Con (SOME (Short «::»))
                        [Con NONE [Lit (StrLit «None»); Con (SOME (Short «[]»)) []];
                         Con (SOME (Short «::»))
                           [Con NONE
                              [Lit (StrLit «Some»);
                               Con (SOME (Short «::»))
                                 [Con (SOME (Long «Ast» (Short «Atvar»))) [Lit (StrLit «'a»)];
                                  Con (SOME (Short «[]»)) []]]; Con (SOME (Short «[]»)) []]]]];
                Con (SOME (Short «[]»)) []]];
          Con (SOME (Short «::»))
            [Con (SOME (Long «Ast» (Short «Dtype»)))
               [Con (SOME (Long «Ast» (Short «Nolocs»))) [];
                Con (SOME (Short «::»))
                  [Con NONE
                     [Con (SOME (Short «[]»)) [];
                      Con NONE
                        [Lit (StrLit «sprim»);
                         Con (SOME (Short «::»))
                           [Con NONE [Lit (StrLit «SAdd»); Con (SOME (Short «[]»)) []];
                            Con (SOME (Short «::»))
                              [Con NONE [Lit (StrLit «SMul»); Con (SOME (Short «[]»)) []];
                               Con (SOME (Short «::»))
                                 [Con NONE [Lit (StrLit «SMinus»); Con (SOME (Short «[]»)) []];
                                  Con (SOME (Short «::»))
                                    [Con NONE [Lit (StrLit «SEqv»); Con (SOME (Short «[]»)) []];
                                     Con (SOME (Short «::»))
                                       [Con NONE [Lit (StrLit «CallCC»); Con (SOME (Short «[]»)) []];
                                        Con (SOME (Short «::»))
                                          [Con NONE [Lit (StrLit «Cons»); Con (SOME (Short «[]»)) []];
                                           Con (SOME (Short «::»))
                                             [Con NONE [Lit (StrLit «Car»); Con (SOME (Short «[]»)) []];
                                              Con (SOME (Short «::»))
                                                [Con NONE [Lit (StrLit «Cdr»); Con (SOME (Short «[]»)) []];
                                                 Con (SOME (Short «::»))
                                                   [Con NONE [Lit (StrLit «IsNull»); Con (SOME (Short «[]»)) []];
                                                    Con (SOME (Short «::»))
                                                      [Con NONE [Lit (StrLit «IsPair»); Con (SOME (Short «[]»)) []];
                                                       Con (SOME (Short «[]»)) []]]]]]]]]]]]];
                   Con (SOME (Short «[]»)) []]];
             Con (SOME (Short «::»))
               [Con (SOME (Long «Ast» (Short «Dtype»)))
                  [Con (SOME (Long «Ast» (Short «Nolocs»))) [];
                   Con (SOME (Short «::»))
                     [Con NONE
                        [Con (SOME (Short «[]»)) [];
                         Con NONE
                           [Lit (StrLit «sval»);
                            Con (SOME (Short «::»))
                              [Con NONE
                                 [Lit (StrLit «SNum»);
                                  Con (SOME (Short «::»))
                                    [Con (SOME (Long «Ast» (Short «Atapp»)))
                                       [Con (SOME (Short «[]»)) [];
                                        Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «int»)]];
                                     Con (SOME (Short «[]»)) []]];
                               Con (SOME (Short «::»))
                                 [Con NONE
                                    [Lit (StrLit «SBool»);
                                     Con (SOME (Short «::»))
                                       [Con (SOME (Long «Ast» (Short «Atapp»)))
                                          [Con (SOME (Short «[]»)) [];
                                           Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «bool»)]];
                                        Con (SOME (Short «[]»)) []]];
                                  Con (SOME (Short «::»))
                                    [Con NONE
                                       [Lit (StrLit «Prim»);
                                        Con (SOME (Short «::»))
                                          [Con (SOME (Long «Ast» (Short «Atapp»)))
                                             [Con (SOME (Short «[]»)) [];
                                              Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «sprim»)]];
                                           Con (SOME (Short «[]»)) []]];
                                     Con (SOME (Short «::»))
                                       [Con NONE [Lit (StrLit «Null»); Con (SOME (Short «[]»)) []];
                                        Con (SOME (Short «::»))
                                          [Con NONE
                                             [Lit (StrLit «PairP»);
                                              Con (SOME (Short «::»))
                                                [Con (SOME (Long «Ast» (Short «Atapp»)))
                                                   [Con (SOME (Short «[]»)) [];
                                                    Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «sval»)]];
                                                 Con (SOME (Short «[]»)) []]];
                                           Con (SOME (Short «::»))
                                             [Con NONE
                                                [Lit (StrLit «Wrong»);
                                                 Con (SOME (Short «::»))
                                                   [Con (SOME (Long «Ast» (Short «Atapp»)))
                                                      [Con (SOME (Short «[]»)) [];
                                                       Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «string»)]];
                                                    Con (SOME (Short «[]»)) []]];
                                              Con (SOME (Short «::»))
                                                [Con NONE
                                                   [Lit (StrLit «Ex»);
                                                    Con (SOME (Short «::»))
                                                      [Con (SOME (Long «Ast» (Short «Atapp»)))
                                                         [Con (SOME (Short «[]»)) [];
                                                          Con (SOME (Long «Ast» (Short «Short»)))
                                                            [Lit (StrLit «string»)]]; Con (SOME (Short «[]»)) []]];
                                                 Con (SOME (Short «::»))
                                                   [Con NONE
                                                      [Lit (StrLit «Proc»);
                                                       Con (SOME (Short «::»))
                                                         [Con (SOME (Long «Ast» (Short «Atfun»)))
                                                            [Con (SOME (Long «Ast» (Short «Atfun»)))
                                                               [Con (SOME (Long «Ast» (Short «Atapp»)))
                                                                  [Con (SOME (Short «[]»)) [];
                                                                   Con (SOME (Long «Ast» (Short «Short»)))
                                                                     [Lit (StrLit «sval»)]];
                                                                Con (SOME (Long «Ast» (Short «Atapp»)))
                                                                  [Con (SOME (Short «[]»)) [];
                                                                   Con (SOME (Long «Ast» (Short «Short»)))
                                                                     [Lit (StrLit «sval»)]]];
                                                             Con (SOME (Long «Ast» (Short «Atfun»)))
                                                               [Con (SOME (Long «Ast» (Short «Atapp»)))
                                                                  [Con (SOME (Short «::»))
                                                                     [Con (SOME (Long «Ast» (Short «Atapp»)))
                                                                        [Con (SOME (Short «[]»)) [];
                                                                         Con (SOME (Long «Ast» (Short «Short»)))
                                                                           [Lit (StrLit «sval»)]];
                                                                      Con (SOME (Short «[]»)) []];
                                                                   Con (SOME (Long «Ast» (Short «Short»)))
                                                                     [Lit (StrLit «list»)]];
                                                                Con (SOME (Long «Ast» (Short «Atapp»)))
                                                                  [Con (SOME (Short «[]»)) [];
                                                                   Con (SOME (Long «Ast» (Short «Short»)))
                                                                     [Lit (StrLit «sval»)]]]];
                                                          Con (SOME (Short «[]»)) []]];
                                                    Con (SOME (Short «::»))
                                                      [Con NONE
                                                         [Lit (StrLit «Throw»);
                                                          Con (SOME (Short «::»))
                                                            [Con (SOME (Long «Ast» (Short «Atfun»)))
                                                               [Con (SOME (Long «Ast» (Short «Atapp»)))
                                                                  [Con (SOME (Short «[]»)) [];
                                                                   Con (SOME (Long «Ast» (Short «Short»)))
                                                                     [Lit (StrLit «sval»)]];
                                                                Con (SOME (Long «Ast» (Short «Atapp»)))
                                                                  [Con (SOME (Short «[]»)) [];
                                                                   Con (SOME (Long «Ast» (Short «Short»)))
                                                                     [Lit (StrLit «sval»)]]];
                                                             Con (SOME (Short «[]»)) []]]; Con (SOME (Short «[]»)) []]]]]]]]]]]];
                      Con (SOME (Short «[]»)) []]]; Con (SOME (Short «[]»)) []]]]) (build_state (refs ++ refs') po')
      scheme_basis_types_v ∧
    (no_change_refs
       (Con (SOME (Short «::»))
          [Con (SOME (Long «Ast» (Short «Dtype»)))
             [Con (SOME (Long «Ast» (Short «Nolocs»))) [];
              Con (SOME (Short «::»))
                [Con NONE
                   [Con (SOME (Short «::»)) [Lit (StrLit «'a»); Con (SOME (Short «[]»)) []];
                    Con NONE
                      [Lit (StrLit «option»);
                       Con (SOME (Short «::»))
                         [Con NONE [Lit (StrLit «None»); Con (SOME (Short «[]»)) []];
                          Con (SOME (Short «::»))
                            [Con NONE
                               [Lit (StrLit «Some»);
                                Con (SOME (Short «::»))
                                  [Con (SOME (Long «Ast» (Short «Atvar»))) [Lit (StrLit «'a»)];
                                   Con (SOME (Short «[]»)) []]]; Con (SOME (Short «[]»)) []]]]];
                 Con (SOME (Short «[]»)) []]];
           Con (SOME (Short «::»))
             [Con (SOME (Long «Ast» (Short «Dtype»)))
                [Con (SOME (Long «Ast» (Short «Nolocs»))) [];
                 Con (SOME (Short «::»))
                   [Con NONE
                      [Con (SOME (Short «[]»)) [];
                       Con NONE
                         [Lit (StrLit «sprim»);
                          Con (SOME (Short «::»))
                            [Con NONE [Lit (StrLit «SAdd»); Con (SOME (Short «[]»)) []];
                             Con (SOME (Short «::»))
                               [Con NONE [Lit (StrLit «SMul»); Con (SOME (Short «[]»)) []];
                                Con (SOME (Short «::»))
                                  [Con NONE [Lit (StrLit «SMinus»); Con (SOME (Short «[]»)) []];
                                   Con (SOME (Short «::»))
                                     [Con NONE [Lit (StrLit «SEqv»); Con (SOME (Short «[]»)) []];
                                      Con (SOME (Short «::»))
                                        [Con NONE [Lit (StrLit «CallCC»); Con (SOME (Short «[]»)) []];
                                         Con (SOME (Short «::»))
                                           [Con NONE [Lit (StrLit «Cons»); Con (SOME (Short «[]»)) []];
                                            Con (SOME (Short «::»))
                                              [Con NONE [Lit (StrLit «Car»); Con (SOME (Short «[]»)) []];
                                               Con (SOME (Short «::»))
                                                 [Con NONE [Lit (StrLit «Cdr»); Con (SOME (Short «[]»)) []];
                                                  Con (SOME (Short «::»))
                                                    [Con NONE [Lit (StrLit «IsNull»); Con (SOME (Short «[]»)) []];
                                                     Con (SOME (Short «::»))
                                                       [Con NONE [Lit (StrLit «IsPair»); Con (SOME (Short «[]»)) []];
                                                        Con (SOME (Short «[]»)) []]]]]]]]]]]]];
                    Con (SOME (Short «[]»)) []]];
              Con (SOME (Short «::»))
                [Con (SOME (Long «Ast» (Short «Dtype»)))
                   [Con (SOME (Long «Ast» (Short «Nolocs»))) [];
                    Con (SOME (Short «::»))
                      [Con NONE
                         [Con (SOME (Short «[]»)) [];
                          Con NONE
                            [Lit (StrLit «sval»);
                             Con (SOME (Short «::»))
                               [Con NONE
                                  [Lit (StrLit «SNum»);
                                   Con (SOME (Short «::»))
                                     [Con (SOME (Long «Ast» (Short «Atapp»)))
                                        [Con (SOME (Short «[]»)) [];
                                         Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «int»)]];
                                      Con (SOME (Short «[]»)) []]];
                                Con (SOME (Short «::»))
                                  [Con NONE
                                     [Lit (StrLit «SBool»);
                                      Con (SOME (Short «::»))
                                        [Con (SOME (Long «Ast» (Short «Atapp»)))
                                           [Con (SOME (Short «[]»)) [];
                                            Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «bool»)]];
                                         Con (SOME (Short «[]»)) []]];
                                   Con (SOME (Short «::»))
                                     [Con NONE
                                        [Lit (StrLit «Prim»);
                                         Con (SOME (Short «::»))
                                           [Con (SOME (Long «Ast» (Short «Atapp»)))
                                              [Con (SOME (Short «[]»)) [];
                                               Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «sprim»)]];
                                            Con (SOME (Short «[]»)) []]];
                                      Con (SOME (Short «::»))
                                        [Con NONE [Lit (StrLit «Null»); Con (SOME (Short «[]»)) []];
                                         Con (SOME (Short «::»))
                                           [Con NONE
                                              [Lit (StrLit «PairP»);
                                               Con (SOME (Short «::»))
                                                 [Con (SOME (Long «Ast» (Short «Atapp»)))
                                                    [Con (SOME (Short «[]»)) [];
                                                     Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «sval»)]];
                                                  Con (SOME (Short «[]»)) []]];
                                            Con (SOME (Short «::»))
                                              [Con NONE
                                                 [Lit (StrLit «Wrong»);
                                                  Con (SOME (Short «::»))
                                                    [Con (SOME (Long «Ast» (Short «Atapp»)))
                                                       [Con (SOME (Short «[]»)) [];
                                                        Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «string»)]];
                                                     Con (SOME (Short «[]»)) []]];
                                               Con (SOME (Short «::»))
                                                 [Con NONE
                                                    [Lit (StrLit «Ex»);
                                                     Con (SOME (Short «::»))
                                                       [Con (SOME (Long «Ast» (Short «Atapp»)))
                                                          [Con (SOME (Short «[]»)) [];
                                                           Con (SOME (Long «Ast» (Short «Short»)))
                                                             [Lit (StrLit «string»)]]; Con (SOME (Short «[]»)) []]];
                                                  Con (SOME (Short «::»))
                                                    [Con NONE
                                                       [Lit (StrLit «Proc»);
                                                        Con (SOME (Short «::»))
                                                          [Con (SOME (Long «Ast» (Short «Atfun»)))
                                                             [Con (SOME (Long «Ast» (Short «Atfun»)))
                                                                [Con (SOME (Long «Ast» (Short «Atapp»)))
                                                                   [Con (SOME (Short «[]»)) [];
                                                                    Con (SOME (Long «Ast» (Short «Short»)))
                                                                      [Lit (StrLit «sval»)]];
                                                                 Con (SOME (Long «Ast» (Short «Atapp»)))
                                                                   [Con (SOME (Short «[]»)) [];
                                                                    Con (SOME (Long «Ast» (Short «Short»)))
                                                                      [Lit (StrLit «sval»)]]];
                                                              Con (SOME (Long «Ast» (Short «Atfun»)))
                                                                [Con (SOME (Long «Ast» (Short «Atapp»)))
                                                                   [Con (SOME (Short «::»))
                                                                      [Con (SOME (Long «Ast» (Short «Atapp»)))
                                                                         [Con (SOME (Short «[]»)) [];
                                                                          Con (SOME (Long «Ast» (Short «Short»)))
                                                                            [Lit (StrLit «sval»)]];
                                                                       Con (SOME (Short «[]»)) []];
                                                                    Con (SOME (Long «Ast» (Short «Short»)))
                                                                      [Lit (StrLit «list»)]];
                                                                 Con (SOME (Long «Ast» (Short «Atapp»)))
                                                                   [Con (SOME (Short «[]»)) [];
                                                                    Con (SOME (Long «Ast» (Short «Short»)))
                                                                      [Lit (StrLit «sval»)]]]];
                                                           Con (SOME (Short «[]»)) []]];
                                                     Con (SOME (Short «::»))
                                                       [Con NONE
                                                          [Lit (StrLit «Throw»);
                                                           Con (SOME (Short «::»))
                                                             [Con (SOME (Long «Ast» (Short «Atfun»)))
                                                                [Con (SOME (Long «Ast» (Short «Atapp»)))
                                                                   [Con (SOME (Short «[]»)) [];
                                                                    Con (SOME (Long «Ast» (Short «Short»)))
                                                                      [Lit (StrLit «sval»)]];
                                                                 Con (SOME (Long «Ast» (Short «Atapp»)))
                                                                   [Con (SOME (Short «[]»)) [];
                                                                    Con (SOME (Long «Ast» (Short «Short»)))
                                                                      [Lit (StrLit «sval»)]]];
                                                              Con (SOME (Short «[]»)) []]]; Con (SOME (Short «[]»)) []]]]]]]]]]]];
                       Con (SOME (Short «[]»)) []]]; Con (SOME (Short «[]»)) []]]]) ⇒
     refs' = []) -/
/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
def scheme_basis_types_v : semanticPrimitives.v := (HOL.Aux.specPick fun x => LIST_TYPE DEC_TYPE scheme_basis_types x ∧
  ∀ (refs : List (store_v semanticPrimitives.v)) (po : Nat → Nat → Prop),
    ∃ refs' po',
      eval_rel (build_state refs po) (merge_env scheme_compilerProg_env_30 init_env)
          (Con (some («namespace».Short (implode (lit "::"))))
            [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dtype")))))
                [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Nolocs"))))) [],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Con none
                        [Con (some («namespace».Short (implode (lit "::"))))
                            [ast.Lit (StrLit (implode (lit "'a"))),
                              Con (some («namespace».Short (implode (lit "[]")))) []],
                          Con none
                            [ast.Lit (StrLit (implode (lit "option"))),
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Con none
                                    [ast.Lit (StrLit (implode (lit "None"))),
                                      Con (some («namespace».Short (implode (lit "[]")))) []],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Con none
                                        [ast.Lit (StrLit (implode (lit "Some"))),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "Ast"))
                                                    («namespace».Short (implode (lit "Atvar")))))
                                                [ast.Lit (StrLit (implode (lit "'a")))],
                                              Con (some («namespace».Short (implode (lit "[]")))) []]],
                                      Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                      Con (some («namespace».Short (implode (lit "[]")))) []]],
              Con (some («namespace».Short (implode (lit "::"))))
                [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dtype")))))
                    [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Nolocs")))))
                        [],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Con none
                            [Con (some («namespace».Short (implode (lit "[]")))) [],
                              Con none
                                [ast.Lit (StrLit (implode (lit "sprim"))),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Con none
                                        [ast.Lit (StrLit (implode (lit "SAdd"))),
                                          Con (some («namespace».Short (implode (lit "[]")))) []],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Con none
                                            [ast.Lit (StrLit (implode (lit "SMul"))),
                                              Con (some («namespace».Short (implode (lit "[]")))) []],
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Con none
                                                [ast.Lit (StrLit (implode (lit "SMinus"))),
                                                  Con (some («namespace».Short (implode (lit "[]")))) []],
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Con none
                                                    [ast.Lit (StrLit (implode (lit "SEqv"))),
                                                      Con (some («namespace».Short (implode (lit "[]")))) []],
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [Con none
                                                        [ast.Lit (StrLit (implode (lit "CallCC"))),
                                                          Con (some («namespace».Short (implode (lit "[]")))) []],
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [Con none
                                                            [ast.Lit (StrLit (implode (lit "Cons"))),
                                                              Con (some («namespace».Short (implode (lit "[]")))) []],
                                                          Con (some («namespace».Short (implode (lit "::"))))
                                                            [Con none
                                                                [ast.Lit (StrLit (implode (lit "Car"))),
                                                                  Con (some («namespace».Short (implode (lit "[]"))))
                                                                    []],
                                                              Con (some («namespace».Short (implode (lit "::"))))
                                                                [Con none
                                                                    [ast.Lit (StrLit (implode (lit "Cdr"))),
                                                                      Con
                                                                        (some
                                                                          («namespace».Short (implode (lit "[]"))))
                                                                        []],
                                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                                    [Con none
                                                                        [ast.Lit (StrLit (implode (lit "IsNull"))),
                                                                          Con
                                                                            (some
                                                                              («namespace».Short
                                                                                (implode (lit "[]"))))
                                                                            []],
                                                                      Con
                                                                        (some
                                                                          («namespace».Short (implode (lit "::"))))
                                                                        [Con none
                                                                            [ast.Lit
                                                                                (StrLit (implode (lit "IsPair"))),
                                                                              Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "[]"))))
                                                                                []],
                                                                          Con
                                                                            (some
                                                                              («namespace».Short
                                                                                (implode (lit "[]"))))
                                                                            []]]]]]]]]]]]],
                          Con (some («namespace».Short (implode (lit "[]")))) []]],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dtype")))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Nolocs")))))
                            [],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Con none
                                [Con (some («namespace».Short (implode (lit "[]")))) [],
                                  Con none
                                    [ast.Lit (StrLit (implode (lit "sval"))),
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Con none
                                            [ast.Lit (StrLit (implode (lit "SNum"))),
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "Ast"))
                                                        («namespace».Short (implode (lit "Atapp")))))
                                                    [Con (some («namespace».Short (implode (lit "[]")))) [],
                                                      Con
                                                        (some
                                                          («namespace».Long (implode (lit "Ast"))
                                                            («namespace».Short (implode (lit "Short")))))
                                                        [ast.Lit (StrLit (implode (lit "int")))]],
                                                  Con (some («namespace».Short (implode (lit "[]")))) []]],
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Con none
                                                [ast.Lit (StrLit (implode (lit "SBool"))),
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [Con
                                                        (some
                                                          («namespace».Long (implode (lit "Ast"))
                                                            («namespace».Short (implode (lit "Atapp")))))
                                                        [Con (some («namespace».Short (implode (lit "[]")))) [],
                                                          Con
                                                            (some
                                                              («namespace».Long (implode (lit "Ast"))
                                                                («namespace».Short (implode (lit "Short")))))
                                                            [ast.Lit (StrLit (implode (lit "bool")))]],
                                                      Con (some («namespace».Short (implode (lit "[]")))) []]],
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Con none
                                                    [ast.Lit (StrLit (implode (lit "Prim"))),
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [Con
                                                            (some
                                                              («namespace».Long (implode (lit "Ast"))
                                                                («namespace».Short (implode (lit "Atapp")))))
                                                            [Con (some («namespace».Short (implode (lit "[]")))) [],
                                                              Con
                                                                (some
                                                                  («namespace».Long (implode (lit "Ast"))
                                                                    («namespace».Short (implode (lit "Short")))))
                                                                [ast.Lit (StrLit (implode (lit "sprim")))]],
                                                          Con (some («namespace».Short (implode (lit "[]")))) []]],
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [Con none
                                                        [ast.Lit (StrLit (implode (lit "Null"))),
                                                          Con (some («namespace».Short (implode (lit "[]")))) []],
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [Con none
                                                            [ast.Lit (StrLit (implode (lit "PairP"))),
                                                              Con (some («namespace».Short (implode (lit "::"))))
                                                                [Con
                                                                    (some
                                                                      («namespace».Long (implode (lit "Ast"))
                                                                        («namespace».Short (implode (lit "Atapp")))))
                                                                    [Con
                                                                        (some
                                                                          («namespace».Short (implode (lit "[]"))))
                                                                        [],
                                                                      Con
                                                                        (some
                                                                          («namespace».Long (implode (lit "Ast"))
                                                                            («namespace».Short
                                                                              (implode (lit "Short")))))
                                                                        [ast.Lit (StrLit (implode (lit "sval")))]],
                                                                  Con (some («namespace».Short (implode (lit "[]"))))
                                                                    []]],
                                                          Con (some («namespace».Short (implode (lit "::"))))
                                                            [Con none
                                                                [ast.Lit (StrLit (implode (lit "Wrong"))),
                                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                                    [Con
                                                                        (some
                                                                          («namespace».Long (implode (lit "Ast"))
                                                                            («namespace».Short
                                                                              (implode (lit "Atapp")))))
                                                                        [Con
                                                                            (some
                                                                              («namespace».Short
                                                                                (implode (lit "[]"))))
                                                                            [],
                                                                          Con
                                                                            (some
                                                                              («namespace».Long (implode (lit "Ast"))
                                                                                («namespace».Short
                                                                                  (implode (lit "Short")))))
                                                                            [ast.Lit
                                                                                (StrLit (implode (lit "string")))]],
                                                                      Con
                                                                        (some
                                                                          («namespace».Short (implode (lit "[]"))))
                                                                        []]],
                                                              Con (some («namespace».Short (implode (lit "::"))))
                                                                [Con none
                                                                    [ast.Lit (StrLit (implode (lit "Ex"))),
                                                                      Con
                                                                        (some
                                                                          («namespace».Short (implode (lit "::"))))
                                                                        [Con
                                                                            (some
                                                                              («namespace».Long (implode (lit "Ast"))
                                                                                («namespace».Short
                                                                                  (implode (lit "Atapp")))))
                                                                            [Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "[]"))))
                                                                                [],
                                                                              Con
                                                                                (some
                                                                                  («namespace».Long
                                                                                    (implode (lit "Ast"))
                                                                                    («namespace».Short
                                                                                      (implode (lit "Short")))))
                                                                                [ast.Lit
                                                                                    (StrLit
                                                                                      (implode (lit "string")))]],
                                                                          Con
                                                                            (some
                                                                              («namespace».Short
                                                                                (implode (lit "[]"))))
                                                                            []]],
                                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                                    [Con none
                                                                        [ast.Lit (StrLit (implode (lit "Proc"))),
                                                                          Con
                                                                            (some
                                                                              («namespace».Short
                                                                                (implode (lit "::"))))
                                                                            [Con
                                                                                (some
                                                                                  («namespace».Long
                                                                                    (implode (lit "Ast"))
                                                                                    («namespace».Short
                                                                                      (implode (lit "Atfun")))))
                                                                                [Con
                                                                                    (some
                                                                                      («namespace».Long
                                                                                        (implode (lit "Ast"))
                                                                                        («namespace».Short
                                                                                          (implode (lit "Atfun")))))
                                                                                    [Con
                                                                                        (some
                                                                                          («namespace».Long
                                                                                            (implode (lit "Ast"))
                                                                                            («namespace».Short
                                                                                              (implode
                                                                                                (lit "Atapp")))))
                                                                                        [Con
                                                                                            (some
                                                                                              («namespace».Short
                                                                                                (implode (lit "[]"))))
                                                                                            [],
                                                                                          Con
                                                                                            (some
                                                                                              («namespace».Long
                                                                                                (implode (lit "Ast"))
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "Short")))))
                                                                                            [ast.Lit
                                                                                                (StrLit
                                                                                                  (implode
                                                                                                    (lit "sval")))]],
                                                                                      Con
                                                                                        (some
                                                                                          («namespace».Long
                                                                                            (implode (lit "Ast"))
                                                                                            («namespace».Short
                                                                                              (implode
                                                                                                (lit "Atapp")))))
                                                                                        [Con
                                                                                            (some
                                                                                              («namespace».Short
                                                                                                (implode (lit "[]"))))
                                                                                            [],
                                                                                          Con
                                                                                            (some
                                                                                              («namespace».Long
                                                                                                (implode (lit "Ast"))
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "Short")))))
                                                                                            [ast.Lit
                                                                                                (StrLit
                                                                                                  (implode
                                                                                                    (lit "sval")))]]],
                                                                                  Con
                                                                                    (some
                                                                                      («namespace».Long
                                                                                        (implode (lit "Ast"))
                                                                                        («namespace».Short
                                                                                          (implode (lit "Atfun")))))
                                                                                    [Con
                                                                                        (some
                                                                                          («namespace».Long
                                                                                            (implode (lit "Ast"))
                                                                                            («namespace».Short
                                                                                              (implode
                                                                                                (lit "Atapp")))))
                                                                                        [Con
                                                                                            (some
                                                                                              («namespace».Short
                                                                                                (implode (lit "::"))))
                                                                                            [Con
                                                                                                (some
                                                                                                  («namespace».Long
                                                                                                    (implode
                                                                                                      (lit "Ast"))
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit
                                                                                                          "Atapp")))))
                                                                                                [Con
                                                                                                    (some
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit
                                                                                                            "[]"))))
                                                                                                    [],
                                                                                                  Con
                                                                                                    (some
                                                                                                      («namespace».Long
                                                                                                        (implode
                                                                                                          (lit "Ast"))
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "Short")))))
                                                                                                    [ast.Lit
                                                                                                        (StrLit
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "sval")))]],
                                                                                              Con
                                                                                                (some
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "[]"))))
                                                                                                []],
                                                                                          Con
                                                                                            (some
                                                                                              («namespace».Long
                                                                                                (implode (lit "Ast"))
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "Short")))))
                                                                                            [ast.Lit
                                                                                                (StrLit
                                                                                                  (implode
                                                                                                    (lit "list")))]],
                                                                                      Con
                                                                                        (some
                                                                                          («namespace».Long
                                                                                            (implode (lit "Ast"))
                                                                                            («namespace».Short
                                                                                              (implode
                                                                                                (lit "Atapp")))))
                                                                                        [Con
                                                                                            (some
                                                                                              («namespace».Short
                                                                                                (implode (lit "[]"))))
                                                                                            [],
                                                                                          Con
                                                                                            (some
                                                                                              («namespace».Long
                                                                                                (implode (lit "Ast"))
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "Short")))))
                                                                                            [ast.Lit
                                                                                                (StrLit
                                                                                                  (implode
                                                                                                    (lit
                                                                                                      "sval")))]]]],
                                                                              Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "[]"))))
                                                                                []]],
                                                                      Con
                                                                        (some
                                                                          («namespace».Short (implode (lit "::"))))
                                                                        [Con none
                                                                            [ast.Lit (StrLit (implode (lit "Throw"))),
                                                                              Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "::"))))
                                                                                [Con
                                                                                    (some
                                                                                      («namespace».Long
                                                                                        (implode (lit "Ast"))
                                                                                        («namespace».Short
                                                                                          (implode (lit "Atfun")))))
                                                                                    [Con
                                                                                        (some
                                                                                          («namespace».Long
                                                                                            (implode (lit "Ast"))
                                                                                            («namespace».Short
                                                                                              (implode
                                                                                                (lit "Atapp")))))
                                                                                        [Con
                                                                                            (some
                                                                                              («namespace».Short
                                                                                                (implode (lit "[]"))))
                                                                                            [],
                                                                                          Con
                                                                                            (some
                                                                                              («namespace».Long
                                                                                                (implode (lit "Ast"))
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "Short")))))
                                                                                            [ast.Lit
                                                                                                (StrLit
                                                                                                  (implode
                                                                                                    (lit "sval")))]],
                                                                                      Con
                                                                                        (some
                                                                                          («namespace».Long
                                                                                            (implode (lit "Ast"))
                                                                                            («namespace».Short
                                                                                              (implode
                                                                                                (lit "Atapp")))))
                                                                                        [Con
                                                                                            (some
                                                                                              («namespace».Short
                                                                                                (implode (lit "[]"))))
                                                                                            [],
                                                                                          Con
                                                                                            (some
                                                                                              («namespace».Long
                                                                                                (implode (lit "Ast"))
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "Short")))))
                                                                                            [ast.Lit
                                                                                                (StrLit
                                                                                                  (implode
                                                                                                    (lit "sval")))]]],
                                                                                  Con
                                                                                    (some
                                                                                      («namespace».Short
                                                                                        (implode (lit "[]"))))
                                                                                    []]],
                                                                          Con
                                                                            (some
                                                                              («namespace».Short
                                                                                (implode (lit "[]"))))
                                                                            []]]]]]]]]]]],
                              Con (some («namespace».Short (implode (lit "[]")))) []]],
                      Con (some («namespace».Short (implode (lit "[]")))) []]]])
          (build_state (APPEND refs refs') po') x ∧
        (no_change_refs
            (Con (some («namespace».Short (implode (lit "::"))))
              [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dtype")))))
                  [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Nolocs")))))
                      [],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Con none
                          [Con (some («namespace».Short (implode (lit "::"))))
                              [ast.Lit (StrLit (implode (lit "'a"))),
                                Con (some («namespace».Short (implode (lit "[]")))) []],
                            Con none
                              [ast.Lit (StrLit (implode (lit "option"))),
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Con none
                                      [ast.Lit (StrLit (implode (lit "None"))),
                                        Con (some («namespace».Short (implode (lit "[]")))) []],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Con none
                                          [ast.Lit (StrLit (implode (lit "Some"))),
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "Ast"))
                                                      («namespace».Short (implode (lit "Atvar")))))
                                                  [ast.Lit (StrLit (implode (lit "'a")))],
                                                Con (some («namespace».Short (implode (lit "[]")))) []]],
                                        Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                        Con (some («namespace».Short (implode (lit "[]")))) []]],
                Con (some («namespace».Short (implode (lit "::"))))
                  [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dtype")))))
                      [Con
                          (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Nolocs")))))
                          [],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Con none
                              [Con (some («namespace».Short (implode (lit "[]")))) [],
                                Con none
                                  [ast.Lit (StrLit (implode (lit "sprim"))),
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Con none
                                          [ast.Lit (StrLit (implode (lit "SAdd"))),
                                            Con (some («namespace».Short (implode (lit "[]")))) []],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Con none
                                              [ast.Lit (StrLit (implode (lit "SMul"))),
                                                Con (some («namespace».Short (implode (lit "[]")))) []],
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Con none
                                                  [ast.Lit (StrLit (implode (lit "SMinus"))),
                                                    Con (some («namespace».Short (implode (lit "[]")))) []],
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Con none
                                                      [ast.Lit (StrLit (implode (lit "SEqv"))),
                                                        Con (some («namespace».Short (implode (lit "[]")))) []],
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Con none
                                                          [ast.Lit (StrLit (implode (lit "CallCC"))),
                                                            Con (some («namespace».Short (implode (lit "[]")))) []],
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [Con none
                                                              [ast.Lit (StrLit (implode (lit "Cons"))),
                                                                Con (some («namespace».Short (implode (lit "[]"))))
                                                                  []],
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [Con none
                                                                  [ast.Lit (StrLit (implode (lit "Car"))),
                                                                    Con
                                                                      (some («namespace».Short (implode (lit "[]"))))
                                                                      []],
                                                                Con (some («namespace».Short (implode (lit "::"))))
                                                                  [Con none
                                                                      [ast.Lit (StrLit (implode (lit "Cdr"))),
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "[]"))))
                                                                          []],
                                                                    Con
                                                                      (some («namespace».Short (implode (lit "::"))))
                                                                      [Con none
                                                                          [ast.Lit (StrLit (implode (lit "IsNull"))),
                                                                            Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "[]"))))
                                                                              []],
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "::"))))
                                                                          [Con none
                                                                              [ast.Lit
                                                                                  (StrLit (implode (lit "IsPair"))),
                                                                                Con
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "[]"))))
                                                                                  []],
                                                                            Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "[]"))))
                                                                              []]]]]]]]]]]]],
                            Con (some («namespace».Short (implode (lit "[]")))) []]],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dtype")))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Nolocs")))))
                              [],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con none
                                  [Con (some («namespace».Short (implode (lit "[]")))) [],
                                    Con none
                                      [ast.Lit (StrLit (implode (lit "sval"))),
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Con none
                                              [ast.Lit (StrLit (implode (lit "SNum"))),
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Con
                                                      (some
                                                        («namespace».Long (implode (lit "Ast"))
                                                          («namespace».Short (implode (lit "Atapp")))))
                                                      [Con (some («namespace».Short (implode (lit "[]")))) [],
                                                        Con
                                                          (some
                                                            («namespace».Long (implode (lit "Ast"))
                                                              («namespace».Short (implode (lit "Short")))))
                                                          [ast.Lit (StrLit (implode (lit "int")))]],
                                                    Con (some («namespace».Short (implode (lit "[]")))) []]],
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Con none
                                                  [ast.Lit (StrLit (implode (lit "SBool"))),
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Con
                                                          (some
                                                            («namespace».Long (implode (lit "Ast"))
                                                              («namespace».Short (implode (lit "Atapp")))))
                                                          [Con (some («namespace».Short (implode (lit "[]")))) [],
                                                            Con
                                                              (some
                                                                («namespace».Long (implode (lit "Ast"))
                                                                  («namespace».Short (implode (lit "Short")))))
                                                              [ast.Lit (StrLit (implode (lit "bool")))]],
                                                        Con (some («namespace».Short (implode (lit "[]")))) []]],
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Con none
                                                      [ast.Lit (StrLit (implode (lit "Prim"))),
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [Con
                                                              (some
                                                                («namespace».Long (implode (lit "Ast"))
                                                                  («namespace».Short (implode (lit "Atapp")))))
                                                              [Con (some («namespace».Short (implode (lit "[]")))) [],
                                                                Con
                                                                  (some
                                                                    («namespace».Long (implode (lit "Ast"))
                                                                      («namespace».Short (implode (lit "Short")))))
                                                                  [ast.Lit (StrLit (implode (lit "sprim")))]],
                                                            Con (some («namespace».Short (implode (lit "[]")))) []]],
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Con none
                                                          [ast.Lit (StrLit (implode (lit "Null"))),
                                                            Con (some («namespace».Short (implode (lit "[]")))) []],
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [Con none
                                                              [ast.Lit (StrLit (implode (lit "PairP"))),
                                                                Con (some («namespace».Short (implode (lit "::"))))
                                                                  [Con
                                                                      (some
                                                                        («namespace».Long (implode (lit "Ast"))
                                                                          («namespace».Short
                                                                            (implode (lit "Atapp")))))
                                                                      [Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "[]"))))
                                                                          [],
                                                                        Con
                                                                          (some
                                                                            («namespace».Long (implode (lit "Ast"))
                                                                              («namespace».Short
                                                                                (implode (lit "Short")))))
                                                                          [ast.Lit (StrLit (implode (lit "sval")))]],
                                                                    Con
                                                                      (some («namespace».Short (implode (lit "[]"))))
                                                                      []]],
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [Con none
                                                                  [ast.Lit (StrLit (implode (lit "Wrong"))),
                                                                    Con
                                                                      (some («namespace».Short (implode (lit "::"))))
                                                                      [Con
                                                                          (some
                                                                            («namespace».Long (implode (lit "Ast"))
                                                                              («namespace».Short
                                                                                (implode (lit "Atapp")))))
                                                                          [Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "[]"))))
                                                                              [],
                                                                            Con
                                                                              (some
                                                                                («namespace».Long
                                                                                  (implode (lit "Ast"))
                                                                                  («namespace».Short
                                                                                    (implode (lit "Short")))))
                                                                              [ast.Lit
                                                                                  (StrLit (implode (lit "string")))]],
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "[]"))))
                                                                          []]],
                                                                Con (some («namespace».Short (implode (lit "::"))))
                                                                  [Con none
                                                                      [ast.Lit (StrLit (implode (lit "Ex"))),
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "::"))))
                                                                          [Con
                                                                              (some
                                                                                («namespace».Long
                                                                                  (implode (lit "Ast"))
                                                                                  («namespace».Short
                                                                                    (implode (lit "Atapp")))))
                                                                              [Con
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "[]"))))
                                                                                  [],
                                                                                Con
                                                                                  (some
                                                                                    («namespace».Long
                                                                                      (implode (lit "Ast"))
                                                                                      («namespace».Short
                                                                                        (implode (lit "Short")))))
                                                                                  [ast.Lit
                                                                                      (StrLit
                                                                                        (implode (lit "string")))]],
                                                                            Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "[]"))))
                                                                              []]],
                                                                    Con
                                                                      (some («namespace».Short (implode (lit "::"))))
                                                                      [Con none
                                                                          [ast.Lit (StrLit (implode (lit "Proc"))),
                                                                            Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "::"))))
                                                                              [Con
                                                                                  (some
                                                                                    («namespace».Long
                                                                                      (implode (lit "Ast"))
                                                                                      («namespace».Short
                                                                                        (implode (lit "Atfun")))))
                                                                                  [Con
                                                                                      (some
                                                                                        («namespace».Long
                                                                                          (implode (lit "Ast"))
                                                                                          («namespace».Short
                                                                                            (implode (lit "Atfun")))))
                                                                                      [Con
                                                                                          (some
                                                                                            («namespace».Long
                                                                                              (implode (lit "Ast"))
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit "Atapp")))))
                                                                                          [Con
                                                                                              (some
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "[]"))))
                                                                                              [],
                                                                                            Con
                                                                                              (some
                                                                                                («namespace».Long
                                                                                                  (implode
                                                                                                    (lit "Ast"))
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit
                                                                                                        "Short")))))
                                                                                              [ast.Lit
                                                                                                  (StrLit
                                                                                                    (implode
                                                                                                      (lit
                                                                                                        "sval")))]],
                                                                                        Con
                                                                                          (some
                                                                                            («namespace».Long
                                                                                              (implode (lit "Ast"))
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit "Atapp")))))
                                                                                          [Con
                                                                                              (some
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "[]"))))
                                                                                              [],
                                                                                            Con
                                                                                              (some
                                                                                                («namespace».Long
                                                                                                  (implode
                                                                                                    (lit "Ast"))
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit
                                                                                                        "Short")))))
                                                                                              [ast.Lit
                                                                                                  (StrLit
                                                                                                    (implode
                                                                                                      (lit
                                                                                                        "sval")))]]],
                                                                                    Con
                                                                                      (some
                                                                                        («namespace».Long
                                                                                          (implode (lit "Ast"))
                                                                                          («namespace».Short
                                                                                            (implode (lit "Atfun")))))
                                                                                      [Con
                                                                                          (some
                                                                                            («namespace».Long
                                                                                              (implode (lit "Ast"))
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit "Atapp")))))
                                                                                          [Con
                                                                                              (some
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "::"))))
                                                                                              [Con
                                                                                                  (some
                                                                                                    («namespace».Long
                                                                                                      (implode
                                                                                                        (lit "Ast"))
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit
                                                                                                            "Atapp")))))
                                                                                                  [Con
                                                                                                      (some
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "[]"))))
                                                                                                      [],
                                                                                                    Con
                                                                                                      (some
                                                                                                        («namespace».Long
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "Ast"))
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "Short")))))
                                                                                                      [ast.Lit
                                                                                                          (StrLit
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "sval")))]],
                                                                                                Con
                                                                                                  (some
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "[]"))))
                                                                                                  []],
                                                                                            Con
                                                                                              (some
                                                                                                («namespace».Long
                                                                                                  (implode
                                                                                                    (lit "Ast"))
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit
                                                                                                        "Short")))))
                                                                                              [ast.Lit
                                                                                                  (StrLit
                                                                                                    (implode
                                                                                                      (lit
                                                                                                        "list")))]],
                                                                                        Con
                                                                                          (some
                                                                                            («namespace».Long
                                                                                              (implode (lit "Ast"))
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit "Atapp")))))
                                                                                          [Con
                                                                                              (some
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "[]"))))
                                                                                              [],
                                                                                            Con
                                                                                              (some
                                                                                                («namespace».Long
                                                                                                  (implode
                                                                                                    (lit "Ast"))
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit
                                                                                                        "Short")))))
                                                                                              [ast.Lit
                                                                                                  (StrLit
                                                                                                    (implode
                                                                                                      (lit
                                                                                                        "sval")))]]]],
                                                                                Con
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "[]"))))
                                                                                  []]],
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "::"))))
                                                                          [Con none
                                                                              [ast.Lit
                                                                                  (StrLit (implode (lit "Throw"))),
                                                                                Con
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "::"))))
                                                                                  [Con
                                                                                      (some
                                                                                        («namespace».Long
                                                                                          (implode (lit "Ast"))
                                                                                          («namespace».Short
                                                                                            (implode (lit "Atfun")))))
                                                                                      [Con
                                                                                          (some
                                                                                            («namespace».Long
                                                                                              (implode (lit "Ast"))
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit "Atapp")))))
                                                                                          [Con
                                                                                              (some
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "[]"))))
                                                                                              [],
                                                                                            Con
                                                                                              (some
                                                                                                («namespace».Long
                                                                                                  (implode
                                                                                                    (lit "Ast"))
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit
                                                                                                        "Short")))))
                                                                                              [ast.Lit
                                                                                                  (StrLit
                                                                                                    (implode
                                                                                                      (lit
                                                                                                        "sval")))]],
                                                                                        Con
                                                                                          (some
                                                                                            («namespace».Long
                                                                                              (implode (lit "Ast"))
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit "Atapp")))))
                                                                                          [Con
                                                                                              (some
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "[]"))))
                                                                                              [],
                                                                                            Con
                                                                                              (some
                                                                                                («namespace».Long
                                                                                                  (implode
                                                                                                    (lit "Ast"))
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit
                                                                                                        "Short")))))
                                                                                              [ast.Lit
                                                                                                  (StrLit
                                                                                                    (implode
                                                                                                      (lit
                                                                                                        "sval")))]]],
                                                                                    Con
                                                                                      (some
                                                                                        («namespace».Short
                                                                                          (implode (lit "[]"))))
                                                                                      []]],
                                                                            Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "[]"))))
                                                                              []]]]]]]]]]]],
                                Con (some («namespace».Short (implode (lit "[]")))) []]],
                        Con (some («namespace».Short (implode (lit "[]")))) []]]]) →
          refs' = [])).val

/- HOL4: scheme_compilerProg_env_31 = write «scheme_basis_types» scheme_basis_types_v scheme_compilerProg_env_30 -/
def scheme_compilerProg_env_31 : sem_env semanticPrimitives.v :=
  write (implode (lit "scheme_basis_types")) scheme_basis_types_v scheme_compilerProg_env_30

end scheme_compilerProg
