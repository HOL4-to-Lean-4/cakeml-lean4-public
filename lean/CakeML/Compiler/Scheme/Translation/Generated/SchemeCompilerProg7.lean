import CakeML.Compiler.Scheme.Translation.Generated.SchemeCompilerProg6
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

/- HOL4: scheme_compilerProg_env_32 = write «scheme_basis» scheme_basis_v scheme_compilerProg_env_31 -/
def scheme_compilerProg_env_32 : sem_env semanticPrimitives.v :=
  write (implode (lit "scheme_basis")) scheme_basis_v scheme_compilerProg_env_31

/- HOL4: DEC_TYPE scheme_basis_list scheme_basis_list_v ∧
  ∀refs po. ∃refs' po'.
    eval_rel (build_state refs po) (merge_env scheme_compilerProg_env_32 init_env)
      (Con (SOME (Long «Ast» (Short «Dletrec»)))
         [Con (SOME (Long «Ast» (Short «Nolocs»))) [];
          Con (SOME (Short «::»))
            [Con NONE
               [Lit (StrLit «allocate_list»);
                Con NONE
                  [Lit (StrLit «ts»);
                   Con (SOME (Long «Ast» (Short «Mat»)))
                     [Con (SOME (Long «Ast» (Short «Ident»)))
                        [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «ts»)]];
                      Con (SOME (Short «::»))
                        [Con NONE
                           [Con (SOME (Long «Ast» (Short «Pcon»)))
                              [Con (SOME (Short «Some»)) [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «[]»)]];
                               Con (SOME (Short «[]»)) []];
                            Con (SOME (Long «Ast» (Short «Con»)))
                              [Con (SOME (Short «Some»)) [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «Null»)]];
                               Con (SOME (Short «[]»)) []]];
                         Con (SOME (Short «::»))
                           [Con NONE
                              [Con (SOME (Long «Ast» (Short «Pcon»)))
                                 [Con (SOME (Short «Some»))
                                    [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «::»)]];
                                  Con (SOME (Short «::»))
                                    [Con (SOME (Long «Ast» (Short «Pvar»))) [Lit (StrLit «t»)];
                                     Con (SOME (Short «::»))
                                       [Con (SOME (Long «Ast» (Short «Pvar»))) [Lit (StrLit «ts'»)];
                                        Con (SOME (Short «[]»)) []]]];
                               Con (SOME (Long «Ast» (Short «Con»)))
                                 [Con (SOME (Short «Some»))
                                    [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «PairP»)]];
                                  Con (SOME (Short «::»))
                                    [Con (SOME (Long «Ast» (Short «App»)))
                                       [Con (SOME (Long «Ast» (Short «Aallocfixed»))) [];
                                        Con (SOME (Short «::»))
                                          [Con (SOME (Long «Ast» (Short «Ident»)))
                                             [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «t»)]];
                                           Con (SOME (Short «::»))
                                             [Con (SOME (Long «Ast» (Short «App»)))
                                                [Con (SOME (Long «Ast» (Short «Opapp»))) [];
                                                 Con (SOME (Short «::»))
                                                   [Con (SOME (Long «Ast» (Short «Ident»)))
                                                      [Con (SOME (Long «Ast» (Short «Short»)))
                                                         [Lit (StrLit «allocate_list»)]];
                                                    Con (SOME (Short «::»))
                                                      [Con (SOME (Long «Ast» (Short «Ident»)))
                                                         [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «ts'»)]];
                                                       Con (SOME (Short «[]»)) []]]]; Con (SOME (Short «[]»)) []]]];
                                     Con (SOME (Short «[]»)) []]]]; Con (SOME (Short «[]»)) []]]]]];
             Con (SOME (Short «[]»)) []]]) (build_state (refs ++ refs') po') scheme_basis_list_v ∧
    (no_change_refs
       (Con (SOME (Long «Ast» (Short «Dletrec»)))
          [Con (SOME (Long «Ast» (Short «Nolocs»))) [];
           Con (SOME (Short «::»))
             [Con NONE
                [Lit (StrLit «allocate_list»);
                 Con NONE
                   [Lit (StrLit «ts»);
                    Con (SOME (Long «Ast» (Short «Mat»)))
                      [Con (SOME (Long «Ast» (Short «Ident»)))
                         [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «ts»)]];
                       Con (SOME (Short «::»))
                         [Con NONE
                            [Con (SOME (Long «Ast» (Short «Pcon»)))
                               [Con (SOME (Short «Some»)) [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «[]»)]];
                                Con (SOME (Short «[]»)) []];
                             Con (SOME (Long «Ast» (Short «Con»)))
                               [Con (SOME (Short «Some»))
                                  [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «Null»)]];
                                Con (SOME (Short «[]»)) []]];
                          Con (SOME (Short «::»))
                            [Con NONE
                               [Con (SOME (Long «Ast» (Short «Pcon»)))
                                  [Con (SOME (Short «Some»))
                                     [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «::»)]];
                                   Con (SOME (Short «::»))
                                     [Con (SOME (Long «Ast» (Short «Pvar»))) [Lit (StrLit «t»)];
                                      Con (SOME (Short «::»))
                                        [Con (SOME (Long «Ast» (Short «Pvar»))) [Lit (StrLit «ts'»)];
                                         Con (SOME (Short «[]»)) []]]];
                                Con (SOME (Long «Ast» (Short «Con»)))
                                  [Con (SOME (Short «Some»))
                                     [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «PairP»)]];
                                   Con (SOME (Short «::»))
                                     [Con (SOME (Long «Ast» (Short «App»)))
                                        [Con (SOME (Long «Ast» (Short «Aallocfixed»))) [];
                                         Con (SOME (Short «::»))
                                           [Con (SOME (Long «Ast» (Short «Ident»)))
                                              [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «t»)]];
                                            Con (SOME (Short «::»))
                                              [Con (SOME (Long «Ast» (Short «App»)))
                                                 [Con (SOME (Long «Ast» (Short «Opapp»))) [];
                                                  Con (SOME (Short «::»))
                                                    [Con (SOME (Long «Ast» (Short «Ident»)))
                                                       [Con (SOME (Long «Ast» (Short «Short»)))
                                                          [Lit (StrLit «allocate_list»)]];
                                                     Con (SOME (Short «::»))
                                                       [Con (SOME (Long «Ast» (Short «Ident»)))
                                                          [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «ts'»)]];
                                                        Con (SOME (Short «[]»)) []]]]; Con (SOME (Short «[]»)) []]]];
                                      Con (SOME (Short «[]»)) []]]]; Con (SOME (Short «[]»)) []]]]]];
              Con (SOME (Short «[]»)) []]]) ⇒
     refs' = []) -/
/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
def scheme_basis_list_v : semanticPrimitives.v := (HOL.Aux.specPick fun x => DEC_TYPE scheme_basis_list x ∧
  ∀ (refs : List (store_v semanticPrimitives.v)) (po : Nat → Nat → Prop),
    ∃ refs' po',
      eval_rel (build_state refs po) (merge_env scheme_compilerProg_env_32 init_env)
          (Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dletrec")))))
            [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Nolocs"))))) [],
              Con (some («namespace».Short (implode (lit "::"))))
                [Con none
                    [ast.Lit (StrLit (implode (lit "allocate_list"))),
                      Con none
                        [ast.Lit (StrLit (implode (lit "ts"))),
                          Con
                            (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Mat")))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "Ast"))
                                    («namespace».Short (implode (lit "Ident")))))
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
                                      Con
                                        (some
                                          («namespace».Long (implode (lit "Ast"))
                                            («namespace».Short (implode (lit "Con")))))
                                        [Con (some («namespace».Short (implode (lit "Some"))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "Ast"))
                                                    («namespace».Short (implode (lit "Short")))))
                                                [ast.Lit (StrLit (implode (lit "Null")))]],
                                          Con (some («namespace».Short (implode (lit "[]")))) []]],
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
                                                        [ast.Lit (StrLit (implode (lit "ts'")))],
                                                      Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                          Con
                                            (some
                                              («namespace».Long (implode (lit "Ast"))
                                                («namespace».Short (implode (lit "Con")))))
                                            [Con (some («namespace».Short (implode (lit "Some"))))
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "Ast"))
                                                        («namespace».Short (implode (lit "Short")))))
                                                    [ast.Lit (StrLit (implode (lit "PairP")))]],
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "Ast"))
                                                        («namespace».Short (implode (lit "App")))))
                                                    [Con
                                                        (some
                                                          («namespace».Long (implode (lit "Ast"))
                                                            («namespace».Short (implode (lit "Aallocfixed")))))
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
                                                                [ast.Lit (StrLit (implode (lit "t")))]],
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
                                                                            («namespace».Short
                                                                              (implode (lit "Ident")))))
                                                                        [Con
                                                                            (some
                                                                              («namespace».Long (implode (lit "Ast"))
                                                                                («namespace».Short
                                                                                  (implode (lit "Short")))))
                                                                            [ast.Lit
                                                                                (StrLit
                                                                                  (implode (lit "allocate_list")))]],
                                                                      Con
                                                                        (some
                                                                          («namespace».Short (implode (lit "::"))))
                                                                        [Con
                                                                            (some
                                                                              («namespace».Long (implode (lit "Ast"))
                                                                                («namespace».Short
                                                                                  (implode (lit "Ident")))))
                                                                            [Con
                                                                                (some
                                                                                  («namespace».Long
                                                                                    (implode (lit "Ast"))
                                                                                    («namespace».Short
                                                                                      (implode (lit "Short")))))
                                                                                [ast.Lit
                                                                                    (StrLit (implode (lit "ts'")))]],
                                                                          Con
                                                                            (some
                                                                              («namespace».Short
                                                                                (implode (lit "[]"))))
                                                                            []]]],
                                                              Con (some («namespace».Short (implode (lit "[]"))))
                                                                []]]],
                                                  Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                      Con (some («namespace».Short (implode (lit "[]")))) []]]]]],
                  Con (some («namespace».Short (implode (lit "[]")))) []]])
          (build_state (APPEND refs refs') po') x ∧
        (no_change_refs
            (Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dletrec")))))
              [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Nolocs"))))) [],
                Con (some («namespace».Short (implode (lit "::"))))
                  [Con none
                      [ast.Lit (StrLit (implode (lit "allocate_list"))),
                        Con none
                          [ast.Lit (StrLit (implode (lit "ts"))),
                            Con
                              (some
                                («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Mat")))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "Ast"))
                                      («namespace».Short (implode (lit "Ident")))))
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
                                        Con
                                          (some
                                            («namespace».Long (implode (lit "Ast"))
                                              («namespace».Short (implode (lit "Con")))))
                                          [Con (some («namespace».Short (implode (lit "Some"))))
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "Ast"))
                                                      («namespace».Short (implode (lit "Short")))))
                                                  [ast.Lit (StrLit (implode (lit "Null")))]],
                                            Con (some («namespace».Short (implode (lit "[]")))) []]],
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
                                                          [ast.Lit (StrLit (implode (lit "ts'")))],
                                                        Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                            Con
                                              (some
                                                («namespace».Long (implode (lit "Ast"))
                                                  («namespace».Short (implode (lit "Con")))))
                                              [Con (some («namespace».Short (implode (lit "Some"))))
                                                  [Con
                                                      (some
                                                        («namespace».Long (implode (lit "Ast"))
                                                          («namespace».Short (implode (lit "Short")))))
                                                      [ast.Lit (StrLit (implode (lit "PairP")))]],
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Con
                                                      (some
                                                        («namespace».Long (implode (lit "Ast"))
                                                          («namespace».Short (implode (lit "App")))))
                                                      [Con
                                                          (some
                                                            («namespace».Long (implode (lit "Ast"))
                                                              («namespace».Short (implode (lit "Aallocfixed")))))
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
                                                                  [ast.Lit (StrLit (implode (lit "t")))]],
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [Con
                                                                  (some
                                                                    («namespace».Long (implode (lit "Ast"))
                                                                      («namespace».Short (implode (lit "App")))))
                                                                  [Con
                                                                      (some
                                                                        («namespace».Long (implode (lit "Ast"))
                                                                          («namespace».Short
                                                                            (implode (lit "Opapp")))))
                                                                      [],
                                                                    Con
                                                                      (some («namespace».Short (implode (lit "::"))))
                                                                      [Con
                                                                          (some
                                                                            («namespace».Long (implode (lit "Ast"))
                                                                              («namespace».Short
                                                                                (implode (lit "Ident")))))
                                                                          [Con
                                                                              (some
                                                                                («namespace».Long
                                                                                  (implode (lit "Ast"))
                                                                                  («namespace».Short
                                                                                    (implode (lit "Short")))))
                                                                              [ast.Lit
                                                                                  (StrLit
                                                                                    (implode
                                                                                      (lit "allocate_list")))]],
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "::"))))
                                                                          [Con
                                                                              (some
                                                                                («namespace».Long
                                                                                  (implode (lit "Ast"))
                                                                                  («namespace».Short
                                                                                    (implode (lit "Ident")))))
                                                                              [Con
                                                                                  (some
                                                                                    («namespace».Long
                                                                                      (implode (lit "Ast"))
                                                                                      («namespace».Short
                                                                                        (implode (lit "Short")))))
                                                                                  [ast.Lit
                                                                                      (StrLit
                                                                                        (implode (lit "ts'")))]],
                                                                            Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "[]"))))
                                                                              []]]],
                                                                Con (some («namespace».Short (implode (lit "[]"))))
                                                                  []]]],
                                                    Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                        Con (some («namespace».Short (implode (lit "[]")))) []]]]]],
                    Con (some («namespace».Short (implode (lit "[]")))) []]]) →
          refs' = [])).val

/- HOL4: scheme_compilerProg_env_33 = write «scheme_basis_list» scheme_basis_list_v scheme_compilerProg_env_32 -/
def scheme_compilerProg_env_33 : sem_env semanticPrimitives.v :=
  write (implode (lit "scheme_basis_list")) scheme_basis_list_v scheme_compilerProg_env_32

/- HOL4: DEC_TYPE scheme_basis_app scheme_basis_app_v ∧
  ∀refs po. ∃refs' po'.
    eval_rel (build_state refs po) (merge_env scheme_compilerProg_env_33 init_env)
      (Con (SOME (Long «Ast» (Short «Dletrec»)))
         [Con (SOME (Long «Ast» (Short «Nolocs»))) [];
          Con (SOME (Short «::»))
            [Con NONE
               [Lit (StrLit «callcc»);
                Con NONE
                  [Lit (StrLit «k»);
                   Con (SOME (Long «Ast» (Short «Fun»)))
                     [Lit (StrLit «ts»);
                      Con (SOME (Long «Ast» (Short «Mat»)))
                        [Con (SOME (Long «Ast» (Short «Ident»)))
                           [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «ts»)]];
                         Con (SOME (Short «::»))
                           [Con NONE
                              [Con (SOME (Long «Ast» (Short «Pcon»)))
                                 [Con (SOME (Short «Some»))
                                    [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «[]»)]];
                                  Con (SOME (Short «[]»)) []];
                               Con (SOME (Long «Ast» (Short «Con»)))
                                 [Con (SOME (Short «Some»))
                                    [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «Ex»)]];
                                  Con (SOME (Short «::»))
                                    [Con (SOME (Long «Ast» (Short «Lit»)))
                                       [Con (SOME (Long «Ast» (Short «Strlit»))) [Lit (StrLit «Arity mismatch»)]];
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
                                  Con (SOME (Long «Ast» (Short «Mat»)))
                                    [Con (SOME (Long «Ast» (Short «Ident»)))
                                       [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «ts»)]];
                                     Con (SOME (Short «::»))
                                       [Con NONE
                                          [Con (SOME (Long «Ast» (Short «Pcon»)))
                                             [Con (SOME (Short «Some»))
                                                [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «[]»)]];
                                              Con (SOME (Short «[]»)) []];
                                           Con (SOME (Long «Ast» (Short «Let»)))
                                             [Con (SOME (Short «Some»)) [Lit (StrLit «k'»)];
                                              Con (SOME (Long «Ast» (Short «Fun»)))
                                                [Lit (StrLit «t0»);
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
                                                                     [Con (SOME (Long «Ast» (Short «Short»)))
                                                                        [Lit (StrLit «app»)]];
                                                                   Con (SOME (Short «::»))
                                                                     [Con (SOME (Long «Ast» (Short «Ident»)))
                                                                        [Con (SOME (Long «Ast» (Short «Short»)))
                                                                           [Lit (StrLit «k»)]];
                                                                      Con (SOME (Short «[]»)) []]]];
                                                             Con (SOME (Short «::»))
                                                               [Con (SOME (Long «Ast» (Short «Ident»)))
                                                                  [Con (SOME (Long «Ast» (Short «Short»)))
                                                                     [Lit (StrLit «t»)]]; Con (SOME (Short «[]»)) []]]];
                                                       Con (SOME (Short «::»))
                                                         [Con (SOME (Long «Ast» (Short «Con»)))
                                                            [Con (SOME (Short «Some»))
                                                               [Con (SOME (Long «Ast» (Short «Short»)))
                                                                  [Lit (StrLit «::»)]];
                                                             Con (SOME (Short «::»))
                                                               [Con (SOME (Long «Ast» (Short «Ident»)))
                                                                  [Con (SOME (Long «Ast» (Short «Short»)))
                                                                     [Lit (StrLit «t0»)]];
                                                                Con (SOME (Short «::»))
                                                                  [Con (SOME (Long «Ast» (Short «Con»)))
                                                                     [Con (SOME (Short «Some»))
                                                                        [Con (SOME (Long «Ast» (Short «Short»)))
                                                                           [Lit (StrLit «[]»)]];
                                                                      Con (SOME (Short «[]»)) []];
                                                                   Con (SOME (Short «[]»)) []]]];
                                                          Con (SOME (Short «[]»)) []]]]];
                                              Con (SOME (Long «Ast» (Short «App»)))
                                                [Con (SOME (Long «Ast» (Short «Opapp»))) [];
                                                 Con (SOME (Short «::»))
                                                   [Con (SOME (Long «Ast» (Short «Ident»)))
                                                      [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «k'»)]];
                                                    Con (SOME (Short «::»))
                                                      [Con (SOME (Long «Ast» (Short «Con»)))
                                                         [Con (SOME (Short «Some»))
                                                            [Con (SOME (Long «Ast» (Short «Short»)))
                                                               [Lit (StrLit «Throw»)]];
                                                          Con (SOME (Short «::»))
                                                            [Con (SOME (Long «Ast» (Short «Ident»)))
                                                               [Con (SOME (Long «Ast» (Short «Short»)))
                                                                  [Lit (StrLit «k»)]]; Con (SOME (Short «[]»)) []]];
                                                       Con (SOME (Short «[]»)) []]]]]];
                                        Con (SOME (Short «::»))
                                          [Con NONE
                                             [Con (SOME (Long «Ast» (Short «Pany»))) [];
                                              Con (SOME (Long «Ast» (Short «Con»)))
                                                [Con (SOME (Short «Some»))
                                                   [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «Ex»)]];
                                                 Con (SOME (Short «::»))
                                                   [Con (SOME (Long «Ast» (Short «Lit»)))
                                                      [Con (SOME (Long «Ast» (Short «Strlit»)))
                                                         [Lit (StrLit «Arity mismatch»)]]; Con (SOME (Short «[]»)) []]]];
                                           Con (SOME (Short «[]»)) []]]]]; Con (SOME (Short «[]»)) []]]]]]];
             Con (SOME (Short «::»))
               [Con NONE
                  [Lit (StrLit «app»);
                   Con NONE
                     [Lit (StrLit «k»);
                      Con (SOME (Long «Ast» (Short «Fun»)))
                        [Lit (StrLit «fn»);
                         Con (SOME (Long «Ast» (Short «Mat»)))
                           [Con (SOME (Long «Ast» (Short «Ident»)))
                              [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «fn»)]];
                            Con (SOME (Short «::»))
                              [Con NONE
                                 [Con (SOME (Long «Ast» (Short «Pcon»)))
                                    [Con (SOME (Short «Some»))
                                       [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «Prim»)]];
                                     Con (SOME (Short «::»))
                                       [Con (SOME (Long «Ast» (Short «Pcon»)))
                                          [Con (SOME (Short «Some»))
                                             [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «SAdd»)]];
                                           Con (SOME (Short «[]»)) []]; Con (SOME (Short «[]»)) []]];
                                  Con (SOME (Long «Ast» (Short «App»)))
                                    [Con (SOME (Long «Ast» (Short «Opapp»))) [];
                                     Con (SOME (Short «::»))
                                       [Con (SOME (Long «Ast» (Short «App»)))
                                          [Con (SOME (Long «Ast» (Short «Opapp»))) [];
                                           Con (SOME (Short «::»))
                                             [Con (SOME (Long «Ast» (Short «Ident»)))
                                                [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «sadd»)]];
                                              Con (SOME (Short «::»))
                                                [Con (SOME (Long «Ast» (Short «Ident»)))
                                                   [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «k»)]];
                                                 Con (SOME (Short «[]»)) []]]];
                                        Con (SOME (Short «::»))
                                          [Con (SOME (Long «Ast» (Short «Lit»)))
                                             [Con (SOME (Long «Ast» (Short «Intlit»))) [Lit (IntLit 0)]];
                                           Con (SOME (Short «[]»)) []]]]];
                               Con (SOME (Short «::»))
                                 [Con NONE
                                    [Con (SOME (Long «Ast» (Short «Pcon»)))
                                       [Con (SOME (Short «Some»))
                                          [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «Prim»)]];
                                        Con (SOME (Short «::»))
                                          [Con (SOME (Long «Ast» (Short «Pcon»)))
                                             [Con (SOME (Short «Some»))
                                                [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «SMul»)]];
                                              Con (SOME (Short «[]»)) []]; Con (SOME (Short «[]»)) []]];
                                     Con (SOME (Long «Ast» (Short «App»)))
                                       [Con (SOME (Long «Ast» (Short «Opapp»))) [];
                                        Con (SOME (Short «::»))
                                          [Con (SOME (Long «Ast» (Short «App»)))
                                             [Con (SOME (Long «Ast» (Short «Opapp»))) [];
                                              Con (SOME (Short «::»))
                                                [Con (SOME (Long «Ast» (Short «Ident»)))
                                                   [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «smul»)]];
                                                 Con (SOME (Short «::»))
                                                   [Con (SOME (Long «Ast» (Short «Ident»)))
                                                      [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «k»)]];
                                                    Con (SOME (Short «[]»)) []]]];
                                           Con (SOME (Short «::»))
                                             [Con (SOME (Long «Ast» (Short «Lit»)))
                                                [Con (SOME (Long «Ast» (Short «Intlit»))) [Lit (IntLit 1)]];
                                              Con (SOME (Short «[]»)) []]]]];
                                  Con (SOME (Short «::»))
                                    [Con NONE
                                       [Con (SOME (Long «Ast» (Short «Pcon»)))
                                          [Con (SOME (Short «Some»))
                                             [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «Prim»)]];
                                           Con (SOME (Short «::»))
                                             [Con (SOME (Long «Ast» (Short «Pcon»)))
                                                [Con (SOME (Short «Some»))
                                                   [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «SMinus»)]];
                                                 Con (SOME (Short «[]»)) []]; Con (SOME (Short «[]»)) []]];
                                        Con (SOME (Long «Ast» (Short «App»)))
                                          [Con (SOME (Long «Ast» (Short «Opapp»))) [];
                                           Con (SOME (Short «::»))
                                             [Con (SOME (Long «Ast» (Short «Ident»)))
                                                [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «sminus»)]];
                                              Con (SOME (Short «::»))
                                                [Con (SOME (Long «Ast» (Short «Ident»)))
                                                   [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «k»)]];
                                                 Con (SOME (Short «[]»)) []]]]];
                                     Con (SOME (Short «::»))
                                       [Con NONE
                                          [Con (SOME (Long «Ast» (Short «Pcon»)))
                                             [Con (SOME (Short «Some»))
                                                [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «Prim»)]];
                                              Con (SOME (Short «::»))
                                                [Con (SOME (Long «Ast» (Short «Pcon»)))
                                                   [Con (SOME (Short «Some»))
                                                      [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «SEqv»)]];
                                                    Con (SOME (Short «[]»)) []]; Con (SOME (Short «[]»)) []]];
                                           Con (SOME (Long «Ast» (Short «App»)))
                                             [Con (SOME (Long «Ast» (Short «Opapp»))) [];
                                              Con (SOME (Short «::»))
                                                [Con (SOME (Long «Ast» (Short «Ident»)))
                                                   [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «seqv»)]];
                                                 Con (SOME (Short «::»))
                                                   [Con (SOME (Long «Ast» (Short «Ident»)))
                                                      [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «k»)]];
                                                    Con (SOME (Short «[]»)) []]]]];
                                        Con (SOME (Short «::»))
                                          [Con NONE
                                             [Con (SOME (Long «Ast» (Short «Pcon»)))
                                                [Con (SOME (Short «Some»))
                                                   [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «Prim»)]];
                                                 Con (SOME (Short «::»))
                                                   [Con (SOME (Long «Ast» (Short «Pcon»)))
                                                      [Con (SOME (Short «Some»))
                                                         [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «Cons»)]];
                                                       Con (SOME (Short «[]»)) []]; Con (SOME (Short «[]»)) []]];
                                              Con (SOME (Long «Ast» (Short «App»)))
                                                [Con (SOME (Long «Ast» (Short «Opapp»))) [];
                                                 Con (SOME (Short «::»))
                                                   [Con (SOME (Long «Ast» (Short «Ident»)))
                                                      [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «cons»)]];
                                                    Con (SOME (Short «::»))
                                                      [Con (SOME (Long «Ast» (Short «Ident»)))
                                                         [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «k»)]];
                                                       Con (SOME (Short «[]»)) []]]]];
                                           Con (SOME (Short «::»))
                                             [Con NONE
                                                [Con (SOME (Long «Ast» (Short «Pcon»)))
                                                   [Con (SOME (Short «Some»))
                                                      [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «Prim»)]];
                                                    Con (SOME (Short «::»))
                                                      [Con (SOME (Long «Ast» (Short «Pcon»)))
                                                         [Con (SOME (Short «Some»))
                                                            [Con (SOME (Long «Ast» (Short «Short»)))
                                                               [Lit (StrLit «Car»)]]; Con (SOME (Short «[]»)) []];
                                                       Con (SOME (Short «[]»)) []]];
                                                 Con (SOME (Long «Ast» (Short «App»)))
                                                   [Con (SOME (Long «Ast» (Short «Opapp»))) [];
                                                    Con (SOME (Short «::»))
                                                      [Con (SOME (Long «Ast» (Short «Ident»)))
                                                         [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «car»)]];
                                                       Con (SOME (Short «::»))
                                                         [Con (SOME (Long «Ast» (Short «Ident»)))
                                                            [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «k»)]];
                                                          Con (SOME (Short «[]»)) []]]]];
                                              Con (SOME (Short «::»))
                                                [Con NONE
                                                   [Con (SOME (Long «Ast» (Short «Pcon»)))
                                                      [Con (SOME (Short «Some»))
                                                         [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «Prim»)]];
                                                       Con (SOME (Short «::»))
                                                         [Con (SOME (Long «Ast» (Short «Pcon»)))
                                                            [Con (SOME (Short «Some»))
                                                               [Con (SOME (Long «Ast» (Short «Short»)))
                                                                  [Lit (StrLit «Cdr»)]]; Con (SOME (Short «[]»)) []];
                                                          Con (SOME (Short «[]»)) []]];
                                                    Con (SOME (Long «Ast» (Short «App»)))
                                                      [Con (SOME (Long «Ast» (Short «Opapp»))) [];
                                                       Con (SOME (Short «::»))
                                                         [Con (SOME (Long «Ast» (Short «Ident»)))
                                                            [Con (SOME (Long «Ast» (Short «Short»)))
                                                               [Lit (StrLit «cdr»)]];
                                                          Con (SOME (Short «::»))
                                                            [Con (SOME (Long «Ast» (Short «Ident»)))
                                                               [Con (SOME (Long «Ast» (Short «Short»)))
                                                                  [Lit (StrLit «k»)]]; Con (SOME (Short «[]»)) []]]]];
                                                 Con (SOME (Short «::»))
                                                   [Con NONE
                                                      [Con (SOME (Long «Ast» (Short «Pcon»)))
                                                         [Con (SOME (Short «Some»))
                                                            [Con (SOME (Long «Ast» (Short «Short»)))
                                                               [Lit (StrLit «Prim»)]];
                                                          Con (SOME (Short «::»))
                                                            [Con (SOME (Long «Ast» (Short «Pcon»)))
                                                               [Con (SOME (Short «Some»))
                                                                  [Con (SOME (Long «Ast» (Short «Short»)))
                                                                     [Lit (StrLit «IsNull»)]];
                                                                Con (SOME (Short «[]»)) []]; Con (SOME (Short «[]»)) []]];
                                                       Con (SOME (Long «Ast» (Short «App»)))
                                                         [Con (SOME (Long «Ast» (Short «Opapp»))) [];
                                                          Con (SOME (Short «::»))
                                                            [Con (SOME (Long «Ast» (Short «Ident»)))
                                                               [Con (SOME (Long «Ast» (Short «Short»)))
                                                                  [Lit (StrLit «isnull»)]];
                                                             Con (SOME (Short «::»))
                                                               [Con (SOME (Long «Ast» (Short «Ident»)))
                                                                  [Con (SOME (Long «Ast» (Short «Short»)))
                                                                     [Lit (StrLit «k»)]]; Con (SOME (Short «[]»)) []]]]];
                                                    Con (SOME (Short «::»))
                                                      [Con NONE
                                                         [Con (SOME (Long «Ast» (Short «Pcon»)))
                                                            [Con (SOME (Short «Some»))
                                                               [Con (SOME (Long «Ast» (Short «Short»)))
                                                                  [Lit (StrLit «Prim»)]];
                                                             Con (SOME (Short «::»))
                                                               [Con (SOME (Long «Ast» (Short «Pcon»)))
                                                                  [Con (SOME (Short «Some»))
                                                                     [Con (SOME (Long «Ast» (Short «Short»)))
                                                                        [Lit (StrLit «IsPair»)]];
                                                                   Con (SOME (Short «[]»)) []];
                                                                Con (SOME (Short «[]»)) []]];
                                                          Con (SOME (Long «Ast» (Short «App»)))
                                                            [Con (SOME (Long «Ast» (Short «Opapp»))) [];
                                                             Con (SOME (Short «::»))
                                                               [Con (SOME (Long «Ast» (Short «Ident»)))
                                                                  [Con (SOME (Long «Ast» (Short «Short»)))
                                                                     [Lit (StrLit «ispair»)]];
                                                                Con (SOME (Short «::»))
                                                                  [Con (SOME (Long «Ast» (Short «Ident»)))
                                                                     [Con (SOME (Long «Ast» (Short «Short»)))
                                                                        [Lit (StrLit «k»)]]; Con (SOME (Short «[]»)) []]]]];
                                                       Con (SOME (Short «::»))
                                                         [Con NONE
                                                            [Con (SOME (Long «Ast» (Short «Pcon»)))
                                                               [Con (SOME (Short «Some»))
                                                                  [Con (SOME (Long «Ast» (Short «Short»)))
                                                                     [Lit (StrLit «Prim»)]];
                                                                Con (SOME (Short «::»))
                                                                  [Con (SOME (Long «Ast» (Short «Pcon»)))
                                                                     [Con (SOME (Short «Some»))
                                                                        [Con (SOME (Long «Ast» (Short «Short»)))
                                                                           [Lit (StrLit «CallCC»)]];
                                                                      Con (SOME (Short «[]»)) []];
                                                                   Con (SOME (Short «[]»)) []]];
                                                             Con (SOME (Long «Ast» (Short «App»)))
                                                               [Con (SOME (Long «Ast» (Short «Opapp»))) [];
                                                                Con (SOME (Short «::»))
                                                                  [Con (SOME (Long «Ast» (Short «Ident»)))
                                                                     [Con (SOME (Long «Ast» (Short «Short»)))
                                                                        [Lit (StrLit «callcc»)]];
                                                                   Con (SOME (Short «::»))
                                                                     [Con (SOME (Long «Ast» (Short «Ident»)))
                                                                        [Con (SOME (Long «Ast» (Short «Short»)))
                                                                           [Lit (StrLit «k»)]];
                                                                      Con (SOME (Short «[]»)) []]]]];
                                                          Con (SOME (Short «::»))
                                                            [Con NONE
                                                               [Con (SOME (Long «Ast» (Short «Pcon»)))
                                                                  [Con (SOME (Short «Some»))
                                                                     [Con (SOME (Long «Ast» (Short «Short»)))
                                                                        [Lit (StrLit «Proc»)]];
                                                                   Con (SOME (Short «::»))
                                                                     [Con (SOME (Long «Ast» (Short «Pvar»)))
                                                                        [Lit (StrLit «e»)]; Con (SOME (Short «[]»)) []]];
                                                                Con (SOME (Long «Ast» (Short «App»)))
                                                                  [Con (SOME (Long «Ast» (Short «Opapp»))) [];
                                                                   Con (SOME (Short «::»))
                                                                     [Con (SOME (Long «Ast» (Short «Ident»)))
                                                                        [Con (SOME (Long «Ast» (Short «Short»)))
                                                                           [Lit (StrLit «e»)]];
                                                                      Con (SOME (Short «::»))
                                                                        [Con (SOME (Long «Ast» (Short «Ident»)))
                                                                           [Con (SOME (Long «Ast» (Short «Short»)))
                                                                              [Lit (StrLit «k»)]];
                                                                         Con (SOME (Short «[]»)) []]]]];
                                                             Con (SOME (Short «::»))
                                                               [Con NONE
                                                                  [Con (SOME (Long «Ast» (Short «Pcon»)))
                                                                     [Con (SOME (Short «Some»))
                                                                        [Con (SOME (Long «Ast» (Short «Short»)))
                                                                           [Lit (StrLit «Throw»)]];
                                                                      Con (SOME (Short «::»))
                                                                        [Con (SOME (Long «Ast» (Short «Pvar»)))
                                                                           [Lit (StrLit «k'»)];
                                                                         Con (SOME (Short «[]»)) []]];
                                                                   Con (SOME (Long «Ast» (Short «App»)))
                                                                     [Con (SOME (Long «Ast» (Short «Opapp»))) [];
                                                                      Con (SOME (Short «::»))
                                                                        [Con (SOME (Long «Ast» (Short «Ident»)))
                                                                           [Con (SOME (Long «Ast» (Short «Short»)))
                                                                              [Lit (StrLit «throw»)]];
                                                                         Con (SOME (Short «::»))
                                                                           [Con (SOME (Long «Ast» (Short «Ident»)))
                                                                              [Con (SOME (Long «Ast» (Short «Short»)))
                                                                                 [Lit (StrLit «k'»)]];
                                                                            Con (SOME (Short «[]»)) []]]]];
                                                                Con (SOME (Short «::»))
                                                                  [Con NONE
                                                                     [Con (SOME (Long «Ast» (Short «Pany»))) [];
                                                                      Con (SOME (Long «Ast» (Short «Fun»)))
                                                                        [Lit (StrLit «_»);
                                                                         Con (SOME (Long «Ast» (Short «Con»)))
                                                                           [Con (SOME (Short «Some»))
                                                                              [Con (SOME (Long «Ast» (Short «Short»)))
                                                                                 [Lit (StrLit «Ex»)]];
                                                                            Con (SOME (Short «::»))
                                                                              [Con (SOME (Long «Ast» (Short «Lit»)))
                                                                                 [Con
                                                                                    (SOME (Long «Ast» (Short «Strlit»)))
                                                                                    [Lit (StrLit «Not a procedure»)]];
                                                                               Con (SOME (Short «[]»)) []]]]];
                                                                   Con (SOME (Short «[]»)) []]]]]]]]]]]]]]]]]];
                Con (SOME (Short «[]»)) []]]]) (build_state (refs ++ refs') po') scheme_basis_app_v ∧
    (no_change_refs
       (Con (SOME (Long «Ast» (Short «Dletrec»)))
          [Con (SOME (Long «Ast» (Short «Nolocs»))) [];
           Con (SOME (Short «::»))
             [Con NONE
                [Lit (StrLit «callcc»);
                 Con NONE
                   [Lit (StrLit «k»);
                    Con (SOME (Long «Ast» (Short «Fun»)))
                      [Lit (StrLit «ts»);
                       Con (SOME (Long «Ast» (Short «Mat»)))
                         [Con (SOME (Long «Ast» (Short «Ident»)))
                            [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «ts»)]];
                          Con (SOME (Short «::»))
                            [Con NONE
                               [Con (SOME (Long «Ast» (Short «Pcon»)))
                                  [Con (SOME (Short «Some»))
                                     [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «[]»)]];
                                   Con (SOME (Short «[]»)) []];
                                Con (SOME (Long «Ast» (Short «Con»)))
                                  [Con (SOME (Short «Some»))
                                     [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «Ex»)]];
                                   Con (SOME (Short «::»))
                                     [Con (SOME (Long «Ast» (Short «Lit»)))
                                        [Con (SOME (Long «Ast» (Short «Strlit»))) [Lit (StrLit «Arity mismatch»)]];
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
                                   Con (SOME (Long «Ast» (Short «Mat»)))
                                     [Con (SOME (Long «Ast» (Short «Ident»)))
                                        [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «ts»)]];
                                      Con (SOME (Short «::»))
                                        [Con NONE
                                           [Con (SOME (Long «Ast» (Short «Pcon»)))
                                              [Con (SOME (Short «Some»))
                                                 [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «[]»)]];
                                               Con (SOME (Short «[]»)) []];
                                            Con (SOME (Long «Ast» (Short «Let»)))
                                              [Con (SOME (Short «Some»)) [Lit (StrLit «k'»)];
                                               Con (SOME (Long «Ast» (Short «Fun»)))
                                                 [Lit (StrLit «t0»);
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
                                                                      [Con (SOME (Long «Ast» (Short «Short»)))
                                                                         [Lit (StrLit «app»)]];
                                                                    Con (SOME (Short «::»))
                                                                      [Con (SOME (Long «Ast» (Short «Ident»)))
                                                                         [Con (SOME (Long «Ast» (Short «Short»)))
                                                                            [Lit (StrLit «k»)]];
                                                                       Con (SOME (Short «[]»)) []]]];
                                                              Con (SOME (Short «::»))
                                                                [Con (SOME (Long «Ast» (Short «Ident»)))
                                                                   [Con (SOME (Long «Ast» (Short «Short»)))
                                                                      [Lit (StrLit «t»)]]; Con (SOME (Short «[]»)) []]]];
                                                        Con (SOME (Short «::»))
                                                          [Con (SOME (Long «Ast» (Short «Con»)))
                                                             [Con (SOME (Short «Some»))
                                                                [Con (SOME (Long «Ast» (Short «Short»)))
                                                                   [Lit (StrLit «::»)]];
                                                              Con (SOME (Short «::»))
                                                                [Con (SOME (Long «Ast» (Short «Ident»)))
                                                                   [Con (SOME (Long «Ast» (Short «Short»)))
                                                                      [Lit (StrLit «t0»)]];
                                                                 Con (SOME (Short «::»))
                                                                   [Con (SOME (Long «Ast» (Short «Con»)))
                                                                      [Con (SOME (Short «Some»))
                                                                         [Con (SOME (Long «Ast» (Short «Short»)))
                                                                            [Lit (StrLit «[]»)]];
                                                                       Con (SOME (Short «[]»)) []];
                                                                    Con (SOME (Short «[]»)) []]]];
                                                           Con (SOME (Short «[]»)) []]]]];
                                               Con (SOME (Long «Ast» (Short «App»)))
                                                 [Con (SOME (Long «Ast» (Short «Opapp»))) [];
                                                  Con (SOME (Short «::»))
                                                    [Con (SOME (Long «Ast» (Short «Ident»)))
                                                       [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «k'»)]];
                                                     Con (SOME (Short «::»))
                                                       [Con (SOME (Long «Ast» (Short «Con»)))
                                                          [Con (SOME (Short «Some»))
                                                             [Con (SOME (Long «Ast» (Short «Short»)))
                                                                [Lit (StrLit «Throw»)]];
                                                           Con (SOME (Short «::»))
                                                             [Con (SOME (Long «Ast» (Short «Ident»)))
                                                                [Con (SOME (Long «Ast» (Short «Short»)))
                                                                   [Lit (StrLit «k»)]]; Con (SOME (Short «[]»)) []]];
                                                        Con (SOME (Short «[]»)) []]]]]];
                                         Con (SOME (Short «::»))
                                           [Con NONE
                                              [Con (SOME (Long «Ast» (Short «Pany»))) [];
                                               Con (SOME (Long «Ast» (Short «Con»)))
                                                 [Con (SOME (Short «Some»))
                                                    [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «Ex»)]];
                                                  Con (SOME (Short «::»))
                                                    [Con (SOME (Long «Ast» (Short «Lit»)))
                                                       [Con (SOME (Long «Ast» (Short «Strlit»)))
                                                          [Lit (StrLit «Arity mismatch»)]]; Con (SOME (Short «[]»)) []]]];
                                            Con (SOME (Short «[]»)) []]]]]; Con (SOME (Short «[]»)) []]]]]]];
              Con (SOME (Short «::»))
                [Con NONE
                   [Lit (StrLit «app»);
                    Con NONE
                      [Lit (StrLit «k»);
                       Con (SOME (Long «Ast» (Short «Fun»)))
                         [Lit (StrLit «fn»);
                          Con (SOME (Long «Ast» (Short «Mat»)))
                            [Con (SOME (Long «Ast» (Short «Ident»)))
                               [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «fn»)]];
                             Con (SOME (Short «::»))
                               [Con NONE
                                  [Con (SOME (Long «Ast» (Short «Pcon»)))
                                     [Con (SOME (Short «Some»))
                                        [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «Prim»)]];
                                      Con (SOME (Short «::»))
                                        [Con (SOME (Long «Ast» (Short «Pcon»)))
                                           [Con (SOME (Short «Some»))
                                              [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «SAdd»)]];
                                            Con (SOME (Short «[]»)) []]; Con (SOME (Short «[]»)) []]];
                                   Con (SOME (Long «Ast» (Short «App»)))
                                     [Con (SOME (Long «Ast» (Short «Opapp»))) [];
                                      Con (SOME (Short «::»))
                                        [Con (SOME (Long «Ast» (Short «App»)))
                                           [Con (SOME (Long «Ast» (Short «Opapp»))) [];
                                            Con (SOME (Short «::»))
                                              [Con (SOME (Long «Ast» (Short «Ident»)))
                                                 [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «sadd»)]];
                                               Con (SOME (Short «::»))
                                                 [Con (SOME (Long «Ast» (Short «Ident»)))
                                                    [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «k»)]];
                                                  Con (SOME (Short «[]»)) []]]];
                                         Con (SOME (Short «::»))
                                           [Con (SOME (Long «Ast» (Short «Lit»)))
                                              [Con (SOME (Long «Ast» (Short «Intlit»))) [Lit (IntLit 0)]];
                                            Con (SOME (Short «[]»)) []]]]];
                                Con (SOME (Short «::»))
                                  [Con NONE
                                     [Con (SOME (Long «Ast» (Short «Pcon»)))
                                        [Con (SOME (Short «Some»))
                                           [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «Prim»)]];
                                         Con (SOME (Short «::»))
                                           [Con (SOME (Long «Ast» (Short «Pcon»)))
                                              [Con (SOME (Short «Some»))
                                                 [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «SMul»)]];
                                               Con (SOME (Short «[]»)) []]; Con (SOME (Short «[]»)) []]];
                                      Con (SOME (Long «Ast» (Short «App»)))
                                        [Con (SOME (Long «Ast» (Short «Opapp»))) [];
                                         Con (SOME (Short «::»))
                                           [Con (SOME (Long «Ast» (Short «App»)))
                                              [Con (SOME (Long «Ast» (Short «Opapp»))) [];
                                               Con (SOME (Short «::»))
                                                 [Con (SOME (Long «Ast» (Short «Ident»)))
                                                    [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «smul»)]];
                                                  Con (SOME (Short «::»))
                                                    [Con (SOME (Long «Ast» (Short «Ident»)))
                                                       [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «k»)]];
                                                     Con (SOME (Short «[]»)) []]]];
                                            Con (SOME (Short «::»))
                                              [Con (SOME (Long «Ast» (Short «Lit»)))
                                                 [Con (SOME (Long «Ast» (Short «Intlit»))) [Lit (IntLit 1)]];
                                               Con (SOME (Short «[]»)) []]]]];
                                   Con (SOME (Short «::»))
                                     [Con NONE
                                        [Con (SOME (Long «Ast» (Short «Pcon»)))
                                           [Con (SOME (Short «Some»))
                                              [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «Prim»)]];
                                            Con (SOME (Short «::»))
                                              [Con (SOME (Long «Ast» (Short «Pcon»)))
                                                 [Con (SOME (Short «Some»))
                                                    [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «SMinus»)]];
                                                  Con (SOME (Short «[]»)) []]; Con (SOME (Short «[]»)) []]];
                                         Con (SOME (Long «Ast» (Short «App»)))
                                           [Con (SOME (Long «Ast» (Short «Opapp»))) [];
                                            Con (SOME (Short «::»))
                                              [Con (SOME (Long «Ast» (Short «Ident»)))
                                                 [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «sminus»)]];
                                               Con (SOME (Short «::»))
                                                 [Con (SOME (Long «Ast» (Short «Ident»)))
                                                    [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «k»)]];
                                                  Con (SOME (Short «[]»)) []]]]];
                                      Con (SOME (Short «::»))
                                        [Con NONE
                                           [Con (SOME (Long «Ast» (Short «Pcon»)))
                                              [Con (SOME (Short «Some»))
                                                 [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «Prim»)]];
                                               Con (SOME (Short «::»))
                                                 [Con (SOME (Long «Ast» (Short «Pcon»)))
                                                    [Con (SOME (Short «Some»))
                                                       [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «SEqv»)]];
                                                     Con (SOME (Short «[]»)) []]; Con (SOME (Short «[]»)) []]];
                                            Con (SOME (Long «Ast» (Short «App»)))
                                              [Con (SOME (Long «Ast» (Short «Opapp»))) [];
                                               Con (SOME (Short «::»))
                                                 [Con (SOME (Long «Ast» (Short «Ident»)))
                                                    [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «seqv»)]];
                                                  Con (SOME (Short «::»))
                                                    [Con (SOME (Long «Ast» (Short «Ident»)))
                                                       [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «k»)]];
                                                     Con (SOME (Short «[]»)) []]]]];
                                         Con (SOME (Short «::»))
                                           [Con NONE
                                              [Con (SOME (Long «Ast» (Short «Pcon»)))
                                                 [Con (SOME (Short «Some»))
                                                    [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «Prim»)]];
                                                  Con (SOME (Short «::»))
                                                    [Con (SOME (Long «Ast» (Short «Pcon»)))
                                                       [Con (SOME (Short «Some»))
                                                          [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «Cons»)]];
                                                        Con (SOME (Short «[]»)) []]; Con (SOME (Short «[]»)) []]];
                                               Con (SOME (Long «Ast» (Short «App»)))
                                                 [Con (SOME (Long «Ast» (Short «Opapp»))) [];
                                                  Con (SOME (Short «::»))
                                                    [Con (SOME (Long «Ast» (Short «Ident»)))
                                                       [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «cons»)]];
                                                     Con (SOME (Short «::»))
                                                       [Con (SOME (Long «Ast» (Short «Ident»)))
                                                          [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «k»)]];
                                                        Con (SOME (Short «[]»)) []]]]];
                                            Con (SOME (Short «::»))
                                              [Con NONE
                                                 [Con (SOME (Long «Ast» (Short «Pcon»)))
                                                    [Con (SOME (Short «Some»))
                                                       [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «Prim»)]];
                                                     Con (SOME (Short «::»))
                                                       [Con (SOME (Long «Ast» (Short «Pcon»)))
                                                          [Con (SOME (Short «Some»))
                                                             [Con (SOME (Long «Ast» (Short «Short»)))
                                                                [Lit (StrLit «Car»)]]; Con (SOME (Short «[]»)) []];
                                                        Con (SOME (Short «[]»)) []]];
                                                  Con (SOME (Long «Ast» (Short «App»)))
                                                    [Con (SOME (Long «Ast» (Short «Opapp»))) [];
                                                     Con (SOME (Short «::»))
                                                       [Con (SOME (Long «Ast» (Short «Ident»)))
                                                          [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «car»)]];
                                                        Con (SOME (Short «::»))
                                                          [Con (SOME (Long «Ast» (Short «Ident»)))
                                                             [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «k»)]];
                                                           Con (SOME (Short «[]»)) []]]]];
                                               Con (SOME (Short «::»))
                                                 [Con NONE
                                                    [Con (SOME (Long «Ast» (Short «Pcon»)))
                                                       [Con (SOME (Short «Some»))
                                                          [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «Prim»)]];
                                                        Con (SOME (Short «::»))
                                                          [Con (SOME (Long «Ast» (Short «Pcon»)))
                                                             [Con (SOME (Short «Some»))
                                                                [Con (SOME (Long «Ast» (Short «Short»)))
                                                                   [Lit (StrLit «Cdr»)]]; Con (SOME (Short «[]»)) []];
                                                           Con (SOME (Short «[]»)) []]];
                                                     Con (SOME (Long «Ast» (Short «App»)))
                                                       [Con (SOME (Long «Ast» (Short «Opapp»))) [];
                                                        Con (SOME (Short «::»))
                                                          [Con (SOME (Long «Ast» (Short «Ident»)))
                                                             [Con (SOME (Long «Ast» (Short «Short»)))
                                                                [Lit (StrLit «cdr»)]];
                                                           Con (SOME (Short «::»))
                                                             [Con (SOME (Long «Ast» (Short «Ident»)))
                                                                [Con (SOME (Long «Ast» (Short «Short»)))
                                                                   [Lit (StrLit «k»)]]; Con (SOME (Short «[]»)) []]]]];
                                                  Con (SOME (Short «::»))
                                                    [Con NONE
                                                       [Con (SOME (Long «Ast» (Short «Pcon»)))
                                                          [Con (SOME (Short «Some»))
                                                             [Con (SOME (Long «Ast» (Short «Short»)))
                                                                [Lit (StrLit «Prim»)]];
                                                           Con (SOME (Short «::»))
                                                             [Con (SOME (Long «Ast» (Short «Pcon»)))
                                                                [Con (SOME (Short «Some»))
                                                                   [Con (SOME (Long «Ast» (Short «Short»)))
                                                                      [Lit (StrLit «IsNull»)]];
                                                                 Con (SOME (Short «[]»)) []];
                                                              Con (SOME (Short «[]»)) []]];
                                                        Con (SOME (Long «Ast» (Short «App»)))
                                                          [Con (SOME (Long «Ast» (Short «Opapp»))) [];
                                                           Con (SOME (Short «::»))
                                                             [Con (SOME (Long «Ast» (Short «Ident»)))
                                                                [Con (SOME (Long «Ast» (Short «Short»)))
                                                                   [Lit (StrLit «isnull»)]];
                                                              Con (SOME (Short «::»))
                                                                [Con (SOME (Long «Ast» (Short «Ident»)))
                                                                   [Con (SOME (Long «Ast» (Short «Short»)))
                                                                      [Lit (StrLit «k»)]]; Con (SOME (Short «[]»)) []]]]];
                                                     Con (SOME (Short «::»))
                                                       [Con NONE
                                                          [Con (SOME (Long «Ast» (Short «Pcon»)))
                                                             [Con (SOME (Short «Some»))
                                                                [Con (SOME (Long «Ast» (Short «Short»)))
                                                                   [Lit (StrLit «Prim»)]];
                                                              Con (SOME (Short «::»))
                                                                [Con (SOME (Long «Ast» (Short «Pcon»)))
                                                                   [Con (SOME (Short «Some»))
                                                                      [Con (SOME (Long «Ast» (Short «Short»)))
                                                                         [Lit (StrLit «IsPair»)]];
                                                                    Con (SOME (Short «[]»)) []];
                                                                 Con (SOME (Short «[]»)) []]];
                                                           Con (SOME (Long «Ast» (Short «App»)))
                                                             [Con (SOME (Long «Ast» (Short «Opapp»))) [];
                                                              Con (SOME (Short «::»))
                                                                [Con (SOME (Long «Ast» (Short «Ident»)))
                                                                   [Con (SOME (Long «Ast» (Short «Short»)))
                                                                      [Lit (StrLit «ispair»)]];
                                                                 Con (SOME (Short «::»))
                                                                   [Con (SOME (Long «Ast» (Short «Ident»)))
                                                                      [Con (SOME (Long «Ast» (Short «Short»)))
                                                                         [Lit (StrLit «k»)]];
                                                                    Con (SOME (Short «[]»)) []]]]];
                                                        Con (SOME (Short «::»))
                                                          [Con NONE
                                                             [Con (SOME (Long «Ast» (Short «Pcon»)))
                                                                [Con (SOME (Short «Some»))
                                                                   [Con (SOME (Long «Ast» (Short «Short»)))
                                                                      [Lit (StrLit «Prim»)]];
                                                                 Con (SOME (Short «::»))
                                                                   [Con (SOME (Long «Ast» (Short «Pcon»)))
                                                                      [Con (SOME (Short «Some»))
                                                                         [Con (SOME (Long «Ast» (Short «Short»)))
                                                                            [Lit (StrLit «CallCC»)]];
                                                                       Con (SOME (Short «[]»)) []];
                                                                    Con (SOME (Short «[]»)) []]];
                                                              Con (SOME (Long «Ast» (Short «App»)))
                                                                [Con (SOME (Long «Ast» (Short «Opapp»))) [];
                                                                 Con (SOME (Short «::»))
                                                                   [Con (SOME (Long «Ast» (Short «Ident»)))
                                                                      [Con (SOME (Long «Ast» (Short «Short»)))
                                                                         [Lit (StrLit «callcc»)]];
                                                                    Con (SOME (Short «::»))
                                                                      [Con (SOME (Long «Ast» (Short «Ident»)))
                                                                         [Con (SOME (Long «Ast» (Short «Short»)))
                                                                            [Lit (StrLit «k»)]];
                                                                       Con (SOME (Short «[]»)) []]]]];
                                                           Con (SOME (Short «::»))
                                                             [Con NONE
                                                                [Con (SOME (Long «Ast» (Short «Pcon»)))
                                                                   [Con (SOME (Short «Some»))
                                                                      [Con (SOME (Long «Ast» (Short «Short»)))
                                                                         [Lit (StrLit «Proc»)]];
                                                                    Con (SOME (Short «::»))
                                                                      [Con (SOME (Long «Ast» (Short «Pvar»)))
                                                                         [Lit (StrLit «e»)]; Con (SOME (Short «[]»)) []]];
                                                                 Con (SOME (Long «Ast» (Short «App»)))
                                                                   [Con (SOME (Long «Ast» (Short «Opapp»))) [];
                                                                    Con (SOME (Short «::»))
                                                                      [Con (SOME (Long «Ast» (Short «Ident»)))
                                                                         [Con (SOME (Long «Ast» (Short «Short»)))
                                                                            [Lit (StrLit «e»)]];
                                                                       Con (SOME (Short «::»))
                                                                         [Con (SOME (Long «Ast» (Short «Ident»)))
                                                                            [Con (SOME (Long «Ast» (Short «Short»)))
                                                                               [Lit (StrLit «k»)]];
                                                                          Con (SOME (Short «[]»)) []]]]];
                                                              Con (SOME (Short «::»))
                                                                [Con NONE
                                                                   [Con (SOME (Long «Ast» (Short «Pcon»)))
                                                                      [Con (SOME (Short «Some»))
                                                                         [Con (SOME (Long «Ast» (Short «Short»)))
                                                                            [Lit (StrLit «Throw»)]];
                                                                       Con (SOME (Short «::»))
                                                                         [Con (SOME (Long «Ast» (Short «Pvar»)))
                                                                            [Lit (StrLit «k'»)];
                                                                          Con (SOME (Short «[]»)) []]];
                                                                    Con (SOME (Long «Ast» (Short «App»)))
                                                                      [Con (SOME (Long «Ast» (Short «Opapp»))) [];
                                                                       Con (SOME (Short «::»))
                                                                         [Con (SOME (Long «Ast» (Short «Ident»)))
                                                                            [Con (SOME (Long «Ast» (Short «Short»)))
                                                                               [Lit (StrLit «throw»)]];
                                                                          Con (SOME (Short «::»))
                                                                            [Con (SOME (Long «Ast» (Short «Ident»)))
                                                                               [Con (SOME (Long «Ast» (Short «Short»)))
                                                                                  [Lit (StrLit «k'»)]];
                                                                             Con (SOME (Short «[]»)) []]]]];
                                                                 Con (SOME (Short «::»))
                                                                   [Con NONE
                                                                      [Con (SOME (Long «Ast» (Short «Pany»))) [];
                                                                       Con (SOME (Long «Ast» (Short «Fun»)))
                                                                         [Lit (StrLit «_»);
                                                                          Con (SOME (Long «Ast» (Short «Con»)))
                                                                            [Con (SOME (Short «Some»))
                                                                               [Con (SOME (Long «Ast» (Short «Short»)))
                                                                                  [Lit (StrLit «Ex»)]];
                                                                             Con (SOME (Short «::»))
                                                                               [Con (SOME (Long «Ast» (Short «Lit»)))
                                                                                  [Con
                                                                                     (SOME (Long «Ast» (Short «Strlit»)))
                                                                                     [Lit (StrLit «Not a procedure»)]];
                                                                                Con (SOME (Short «[]»)) []]]]];
                                                                    Con (SOME (Short «[]»)) []]]]]]]]]]]]]]]]]];
                 Con (SOME (Short «[]»)) []]]]) ⇒
     refs' = []) -/
/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
def scheme_basis_app_v : semanticPrimitives.v := (HOL.Aux.specPick fun x => DEC_TYPE scheme_basis_app x ∧
  ∀ (refs : List (store_v semanticPrimitives.v)) (po : Nat → Nat → Prop),
    ∃ refs' po',
      eval_rel (build_state refs po) (merge_env scheme_compilerProg_env_33 init_env)
          (Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dletrec")))))
            [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Nolocs"))))) [],
              Con (some («namespace».Short (implode (lit "::"))))
                [Con none
                    [ast.Lit (StrLit (implode (lit "callcc"))),
                      Con none
                        [ast.Lit (StrLit (implode (lit "k"))),
                          Con
                            (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Fun")))))
                            [ast.Lit (StrLit (implode (lit "ts"))),
                              Con
                                (some
                                  («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Mat")))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "Ast"))
                                        («namespace».Short (implode (lit "Ident")))))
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
                                                        [ast.Lit (StrLit (implode (lit "Arity mismatch")))]],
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
                                                    («namespace».Short (implode (lit "Mat")))))
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "Ast"))
                                                        («namespace».Short (implode (lit "Ident")))))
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
                                                          Con
                                                            (some
                                                              («namespace».Long (implode (lit "Ast"))
                                                                («namespace».Short (implode (lit "Let")))))
                                                            [Con (some («namespace».Short (implode (lit "Some"))))
                                                                [ast.Lit (StrLit (implode (lit "k'")))],
                                                              Con
                                                                (some
                                                                  («namespace».Long (implode (lit "Ast"))
                                                                    («namespace».Short (implode (lit "Fun")))))
                                                                [ast.Lit (StrLit (implode (lit "t0"))),
                                                                  Con
                                                                    (some
                                                                      («namespace».Long (implode (lit "Ast"))
                                                                        («namespace».Short (implode (lit "App")))))
                                                                    [Con
                                                                        (some
                                                                          («namespace».Long (implode (lit "Ast"))
                                                                            («namespace».Short
                                                                              (implode (lit "Opapp")))))
                                                                        [],
                                                                      Con
                                                                        (some
                                                                          («namespace».Short (implode (lit "::"))))
                                                                        [Con
                                                                            (some
                                                                              («namespace».Long (implode (lit "Ast"))
                                                                                («namespace».Short
                                                                                  (implode (lit "App")))))
                                                                            [Con
                                                                                (some
                                                                                  («namespace».Long
                                                                                    (implode (lit "Ast"))
                                                                                    («namespace».Short
                                                                                      (implode (lit "Opapp")))))
                                                                                [],
                                                                              Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "::"))))
                                                                                [Con
                                                                                    (some
                                                                                      («namespace».Long
                                                                                        (implode (lit "Ast"))
                                                                                        («namespace».Short
                                                                                          (implode (lit "App")))))
                                                                                    [Con
                                                                                        (some
                                                                                          («namespace».Long
                                                                                            (implode (lit "Ast"))
                                                                                            («namespace».Short
                                                                                              (implode
                                                                                                (lit "Opapp")))))
                                                                                        [],
                                                                                      Con
                                                                                        (some
                                                                                          («namespace».Short
                                                                                            (implode (lit "::"))))
                                                                                        [Con
                                                                                            (some
                                                                                              («namespace».Long
                                                                                                (implode (lit "Ast"))
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "Ident")))))
                                                                                            [Con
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
                                                                                                          "app")))]],
                                                                                          Con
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
                                                                                                          "Ident")))))
                                                                                                [Con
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
                                                                                                              "k")))]],
                                                                                              Con
                                                                                                (some
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "[]"))))
                                                                                                []]]],
                                                                                  Con
                                                                                    (some
                                                                                      («namespace».Short
                                                                                        (implode (lit "::"))))
                                                                                    [Con
                                                                                        (some
                                                                                          («namespace».Long
                                                                                            (implode (lit "Ast"))
                                                                                            («namespace».Short
                                                                                              (implode
                                                                                                (lit "Ident")))))
                                                                                        [Con
                                                                                            (some
                                                                                              («namespace».Long
                                                                                                (implode (lit "Ast"))
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "Short")))))
                                                                                            [ast.Lit
                                                                                                (StrLit
                                                                                                  (implode
                                                                                                    (lit "t")))]],
                                                                                      Con
                                                                                        (some
                                                                                          («namespace».Short
                                                                                            (implode (lit "[]"))))
                                                                                        []]]],
                                                                          Con
                                                                            (some
                                                                              («namespace».Short
                                                                                (implode (lit "::"))))
                                                                            [Con
                                                                                (some
                                                                                  («namespace».Long
                                                                                    (implode (lit "Ast"))
                                                                                    («namespace».Short
                                                                                      (implode (lit "Con")))))
                                                                                [Con
                                                                                    (some
                                                                                      («namespace».Short
                                                                                        (implode (lit "Some"))))
                                                                                    [Con
                                                                                        (some
                                                                                          («namespace».Long
                                                                                            (implode (lit "Ast"))
                                                                                            («namespace».Short
                                                                                              (implode
                                                                                                (lit "Short")))))
                                                                                        [ast.Lit
                                                                                            (StrLit
                                                                                              (implode (lit "::")))]],
                                                                                  Con
                                                                                    (some
                                                                                      («namespace».Short
                                                                                        (implode (lit "::"))))
                                                                                    [Con
                                                                                        (some
                                                                                          («namespace».Long
                                                                                            (implode (lit "Ast"))
                                                                                            («namespace».Short
                                                                                              (implode
                                                                                                (lit "Ident")))))
                                                                                        [Con
                                                                                            (some
                                                                                              («namespace».Long
                                                                                                (implode (lit "Ast"))
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "Short")))))
                                                                                            [ast.Lit
                                                                                                (StrLit
                                                                                                  (implode
                                                                                                    (lit "t0")))]],
                                                                                      Con
                                                                                        (some
                                                                                          («namespace».Short
                                                                                            (implode (lit "::"))))
                                                                                        [Con
                                                                                            (some
                                                                                              («namespace».Long
                                                                                                (implode (lit "Ast"))
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "Con")))))
                                                                                            [Con
                                                                                                (some
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "Some"))))
                                                                                                [Con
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
                                                                                                              "[]")))]],
                                                                                              Con
                                                                                                (some
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "[]"))))
                                                                                                []],
                                                                                          Con
                                                                                            (some
                                                                                              («namespace».Short
                                                                                                (implode (lit "[]"))))
                                                                                            []]]],
                                                                              Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "[]"))))
                                                                                []]]]],
                                                              Con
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
                                                                            («namespace».Short
                                                                              (implode (lit "Ident")))))
                                                                        [Con
                                                                            (some
                                                                              («namespace».Long (implode (lit "Ast"))
                                                                                («namespace».Short
                                                                                  (implode (lit "Short")))))
                                                                            [ast.Lit (StrLit (implode (lit "k'")))]],
                                                                      Con
                                                                        (some
                                                                          («namespace».Short (implode (lit "::"))))
                                                                        [Con
                                                                            (some
                                                                              («namespace».Long (implode (lit "Ast"))
                                                                                («namespace».Short
                                                                                  (implode (lit "Con")))))
                                                                            [Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "Some"))))
                                                                                [Con
                                                                                    (some
                                                                                      («namespace».Long
                                                                                        (implode (lit "Ast"))
                                                                                        («namespace».Short
                                                                                          (implode (lit "Short")))))
                                                                                    [ast.Lit
                                                                                        (StrLit
                                                                                          (implode (lit "Throw")))]],
                                                                              Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "::"))))
                                                                                [Con
                                                                                    (some
                                                                                      («namespace».Long
                                                                                        (implode (lit "Ast"))
                                                                                        («namespace».Short
                                                                                          (implode (lit "Ident")))))
                                                                                    [Con
                                                                                        (some
                                                                                          («namespace».Long
                                                                                            (implode (lit "Ast"))
                                                                                            («namespace».Short
                                                                                              (implode
                                                                                                (lit "Short")))))
                                                                                        [ast.Lit
                                                                                            (StrLit
                                                                                              (implode (lit "k")))]],
                                                                                  Con
                                                                                    (some
                                                                                      («namespace».Short
                                                                                        (implode (lit "[]"))))
                                                                                    []]],
                                                                          Con
                                                                            (some
                                                                              («namespace».Short
                                                                                (implode (lit "[]"))))
                                                                            []]]]]],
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
                                                                            («namespace».Short
                                                                              (implode (lit "Short")))))
                                                                        [ast.Lit (StrLit (implode (lit "Ex")))]],
                                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                                    [Con
                                                                        (some
                                                                          («namespace».Long (implode (lit "Ast"))
                                                                            («namespace».Short
                                                                              (implode (lit "Lit")))))
                                                                        [Con
                                                                            (some
                                                                              («namespace».Long (implode (lit "Ast"))
                                                                                («namespace».Short
                                                                                  (implode (lit "Strlit")))))
                                                                            [ast.Lit
                                                                                (StrLit
                                                                                  (implode (lit "Arity mismatch")))]],
                                                                      Con
                                                                        (some
                                                                          («namespace».Short (implode (lit "[]"))))
                                                                        []]]],
                                                          Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                                          Con (some («namespace».Short (implode (lit "[]")))) []]]]]]],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Con none
                        [ast.Lit (StrLit (implode (lit "app"))),
                          Con none
                            [ast.Lit (StrLit (implode (lit "k"))),
                              Con
                                (some
                                  («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Fun")))))
                                [ast.Lit (StrLit (implode (lit "fn"))),
                                  Con
                                    (some
                                      («namespace».Long (implode (lit "Ast"))
                                        («namespace».Short (implode (lit "Mat")))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "Ast"))
                                            («namespace».Short (implode (lit "Ident")))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "Ast"))
                                                («namespace».Short (implode (lit "Short")))))
                                            [ast.Lit (StrLit (implode (lit "fn")))]],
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
                                                        [ast.Lit (StrLit (implode (lit "Prim")))]],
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
                                                                [ast.Lit (StrLit (implode (lit "SAdd")))]],
                                                          Con (some («namespace».Short (implode (lit "[]")))) []],
                                                      Con (some («namespace».Short (implode (lit "[]")))) []]],
                                              Con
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
                                                                    [ast.Lit (StrLit (implode (lit "sadd")))]],
                                                              Con (some («namespace».Short (implode (lit "::"))))
                                                                [Con
                                                                    (some
                                                                      («namespace».Long (implode (lit "Ast"))
                                                                        («namespace».Short (implode (lit "Ident")))))
                                                                    [Con
                                                                        (some
                                                                          («namespace».Long (implode (lit "Ast"))
                                                                            («namespace».Short
                                                                              (implode (lit "Short")))))
                                                                        [ast.Lit (StrLit (implode (lit "k")))]],
                                                                  Con (some («namespace».Short (implode (lit "[]"))))
                                                                    []]]],
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [Con
                                                            (some
                                                              («namespace».Long (implode (lit "Ast"))
                                                                («namespace».Short (implode (lit "Lit")))))
                                                            [Con
                                                                (some
                                                                  («namespace».Long (implode (lit "Ast"))
                                                                    («namespace».Short (implode (lit "Intlit")))))
                                                                [ast.Lit (IntLit (int_of_num 0))]],
                                                          Con (some («namespace».Short (implode (lit "[]")))) []]]]],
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
                                                            [ast.Lit (StrLit (implode (lit "Prim")))]],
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
                                                                    [ast.Lit (StrLit (implode (lit "SMul")))]],
                                                              Con (some («namespace».Short (implode (lit "[]")))) []],
                                                          Con (some («namespace».Short (implode (lit "[]")))) []]],
                                                  Con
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
                                                                            («namespace».Short
                                                                              (implode (lit "Short")))))
                                                                        [ast.Lit (StrLit (implode (lit "smul")))]],
                                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                                    [Con
                                                                        (some
                                                                          («namespace».Long (implode (lit "Ast"))
                                                                            («namespace».Short
                                                                              (implode (lit "Ident")))))
                                                                        [Con
                                                                            (some
                                                                              («namespace».Long (implode (lit "Ast"))
                                                                                («namespace».Short
                                                                                  (implode (lit "Short")))))
                                                                            [ast.Lit (StrLit (implode (lit "k")))]],
                                                                      Con
                                                                        (some
                                                                          («namespace».Short (implode (lit "[]"))))
                                                                        []]]],
                                                          Con (some («namespace».Short (implode (lit "::"))))
                                                            [Con
                                                                (some
                                                                  («namespace».Long (implode (lit "Ast"))
                                                                    («namespace».Short (implode (lit "Lit")))))
                                                                [Con
                                                                    (some
                                                                      («namespace».Long (implode (lit "Ast"))
                                                                        («namespace».Short (implode (lit "Intlit")))))
                                                                    [ast.Lit (IntLit (int_of_num 1))]],
                                                              Con (some («namespace».Short (implode (lit "[]"))))
                                                                []]]]],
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
                                                                [ast.Lit (StrLit (implode (lit "Prim")))]],
                                                          Con (some («namespace».Short (implode (lit "::"))))
                                                            [Con
                                                                (some
                                                                  («namespace».Long (implode (lit "Ast"))
                                                                    («namespace».Short (implode (lit "Pcon")))))
                                                                [Con (some («namespace».Short (implode (lit "Some"))))
                                                                    [Con
                                                                        (some
                                                                          («namespace».Long (implode (lit "Ast"))
                                                                            («namespace».Short
                                                                              (implode (lit "Short")))))
                                                                        [ast.Lit (StrLit (implode (lit "SMinus")))]],
                                                                  Con (some («namespace».Short (implode (lit "[]"))))
                                                                    []],
                                                              Con (some («namespace».Short (implode (lit "[]"))))
                                                                []]],
                                                      Con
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
                                                                    [ast.Lit (StrLit (implode (lit "sminus")))]],
                                                              Con (some («namespace».Short (implode (lit "::"))))
                                                                [Con
                                                                    (some
                                                                      («namespace».Long (implode (lit "Ast"))
                                                                        («namespace».Short (implode (lit "Ident")))))
                                                                    [Con
                                                                        (some
                                                                          («namespace».Long (implode (lit "Ast"))
                                                                            («namespace».Short
                                                                              (implode (lit "Short")))))
                                                                        [ast.Lit (StrLit (implode (lit "k")))]],
                                                                  Con (some («namespace».Short (implode (lit "[]"))))
                                                                    []]]]],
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
                                                                    [ast.Lit (StrLit (implode (lit "Prim")))]],
                                                              Con (some («namespace».Short (implode (lit "::"))))
                                                                [Con
                                                                    (some
                                                                      («namespace».Long (implode (lit "Ast"))
                                                                        («namespace».Short (implode (lit "Pcon")))))
                                                                    [Con
                                                                        (some
                                                                          («namespace».Short (implode (lit "Some"))))
                                                                        [Con
                                                                            (some
                                                                              («namespace».Long (implode (lit "Ast"))
                                                                                («namespace».Short
                                                                                  (implode (lit "Short")))))
                                                                            [ast.Lit
                                                                                (StrLit (implode (lit "SEqv")))]],
                                                                      Con
                                                                        (some
                                                                          («namespace».Short (implode (lit "[]"))))
                                                                        []],
                                                                  Con (some («namespace».Short (implode (lit "[]"))))
                                                                    []]],
                                                          Con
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
                                                                            («namespace».Short
                                                                              (implode (lit "Short")))))
                                                                        [ast.Lit (StrLit (implode (lit "seqv")))]],
                                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                                    [Con
                                                                        (some
                                                                          («namespace».Long (implode (lit "Ast"))
                                                                            («namespace».Short
                                                                              (implode (lit "Ident")))))
                                                                        [Con
                                                                            (some
                                                                              («namespace».Long (implode (lit "Ast"))
                                                                                («namespace».Short
                                                                                  (implode (lit "Short")))))
                                                                            [ast.Lit (StrLit (implode (lit "k")))]],
                                                                      Con
                                                                        (some
                                                                          («namespace».Short (implode (lit "[]"))))
                                                                        []]]]],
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
                                                                            («namespace».Short
                                                                              (implode (lit "Short")))))
                                                                        [ast.Lit (StrLit (implode (lit "Prim")))]],
                                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                                    [Con
                                                                        (some
                                                                          («namespace».Long (implode (lit "Ast"))
                                                                            («namespace».Short
                                                                              (implode (lit "Pcon")))))
                                                                        [Con
                                                                            (some
                                                                              («namespace».Short
                                                                                (implode (lit "Some"))))
                                                                            [Con
                                                                                (some
                                                                                  («namespace».Long
                                                                                    (implode (lit "Ast"))
                                                                                    («namespace».Short
                                                                                      (implode (lit "Short")))))
                                                                                [ast.Lit
                                                                                    (StrLit (implode (lit "Cons")))]],
                                                                          Con
                                                                            (some
                                                                              («namespace».Short
                                                                                (implode (lit "[]"))))
                                                                            []],
                                                                      Con
                                                                        (some
                                                                          («namespace».Short (implode (lit "[]"))))
                                                                        []]],
                                                              Con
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
                                                                            («namespace».Short
                                                                              (implode (lit "Ident")))))
                                                                        [Con
                                                                            (some
                                                                              («namespace».Long (implode (lit "Ast"))
                                                                                («namespace».Short
                                                                                  (implode (lit "Short")))))
                                                                            [ast.Lit
                                                                                (StrLit (implode (lit "cons")))]],
                                                                      Con
                                                                        (some
                                                                          («namespace».Short (implode (lit "::"))))
                                                                        [Con
                                                                            (some
                                                                              («namespace».Long (implode (lit "Ast"))
                                                                                («namespace».Short
                                                                                  (implode (lit "Ident")))))
                                                                            [Con
                                                                                (some
                                                                                  («namespace».Long
                                                                                    (implode (lit "Ast"))
                                                                                    («namespace».Short
                                                                                      (implode (lit "Short")))))
                                                                                [ast.Lit
                                                                                    (StrLit (implode (lit "k")))]],
                                                                          Con
                                                                            (some
                                                                              («namespace».Short
                                                                                (implode (lit "[]"))))
                                                                            []]]]],
                                                          Con (some («namespace».Short (implode (lit "::"))))
                                                            [Con none
                                                                [Con
                                                                    (some
                                                                      («namespace».Long (implode (lit "Ast"))
                                                                        («namespace».Short (implode (lit "Pcon")))))
                                                                    [Con
                                                                        (some
                                                                          («namespace».Short (implode (lit "Some"))))
                                                                        [Con
                                                                            (some
                                                                              («namespace».Long (implode (lit "Ast"))
                                                                                («namespace».Short
                                                                                  (implode (lit "Short")))))
                                                                            [ast.Lit
                                                                                (StrLit (implode (lit "Prim")))]],
                                                                      Con
                                                                        (some
                                                                          («namespace».Short (implode (lit "::"))))
                                                                        [Con
                                                                            (some
                                                                              («namespace».Long (implode (lit "Ast"))
                                                                                («namespace».Short
                                                                                  (implode (lit "Pcon")))))
                                                                            [Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "Some"))))
                                                                                [Con
                                                                                    (some
                                                                                      («namespace».Long
                                                                                        (implode (lit "Ast"))
                                                                                        («namespace».Short
                                                                                          (implode (lit "Short")))))
                                                                                    [ast.Lit
                                                                                        (StrLit
                                                                                          (implode (lit "Car")))]],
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
                                                                    (some
                                                                      («namespace».Long (implode (lit "Ast"))
                                                                        («namespace».Short (implode (lit "App")))))
                                                                    [Con
                                                                        (some
                                                                          («namespace».Long (implode (lit "Ast"))
                                                                            («namespace».Short
                                                                              (implode (lit "Opapp")))))
                                                                        [],
                                                                      Con
                                                                        (some
                                                                          («namespace».Short (implode (lit "::"))))
                                                                        [Con
                                                                            (some
                                                                              («namespace».Long (implode (lit "Ast"))
                                                                                («namespace».Short
                                                                                  (implode (lit "Ident")))))
                                                                            [Con
                                                                                (some
                                                                                  («namespace».Long
                                                                                    (implode (lit "Ast"))
                                                                                    («namespace».Short
                                                                                      (implode (lit "Short")))))
                                                                                [ast.Lit
                                                                                    (StrLit (implode (lit "car")))]],
                                                                          Con
                                                                            (some
                                                                              («namespace».Short
                                                                                (implode (lit "::"))))
                                                                            [Con
                                                                                (some
                                                                                  («namespace».Long
                                                                                    (implode (lit "Ast"))
                                                                                    («namespace».Short
                                                                                      (implode (lit "Ident")))))
                                                                                [Con
                                                                                    (some
                                                                                      («namespace».Long
                                                                                        (implode (lit "Ast"))
                                                                                        («namespace».Short
                                                                                          (implode (lit "Short")))))
                                                                                    [ast.Lit
                                                                                        (StrLit
                                                                                          (implode (lit "k")))]],
                                                                              Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "[]"))))
                                                                                []]]]],
                                                              Con (some («namespace».Short (implode (lit "::"))))
                                                                [Con none
                                                                    [Con
                                                                        (some
                                                                          («namespace».Long (implode (lit "Ast"))
                                                                            («namespace».Short
                                                                              (implode (lit "Pcon")))))
                                                                        [Con
                                                                            (some
                                                                              («namespace».Short
                                                                                (implode (lit "Some"))))
                                                                            [Con
                                                                                (some
                                                                                  («namespace».Long
                                                                                    (implode (lit "Ast"))
                                                                                    («namespace».Short
                                                                                      (implode (lit "Short")))))
                                                                                [ast.Lit
                                                                                    (StrLit (implode (lit "Prim")))]],
                                                                          Con
                                                                            (some
                                                                              («namespace».Short
                                                                                (implode (lit "::"))))
                                                                            [Con
                                                                                (some
                                                                                  («namespace».Long
                                                                                    (implode (lit "Ast"))
                                                                                    («namespace».Short
                                                                                      (implode (lit "Pcon")))))
                                                                                [Con
                                                                                    (some
                                                                                      («namespace».Short
                                                                                        (implode (lit "Some"))))
                                                                                    [Con
                                                                                        (some
                                                                                          («namespace».Long
                                                                                            (implode (lit "Ast"))
                                                                                            («namespace».Short
                                                                                              (implode
                                                                                                (lit "Short")))))
                                                                                        [ast.Lit
                                                                                            (StrLit
                                                                                              (implode
                                                                                                (lit "Cdr")))]],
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
                                                                        (some
                                                                          («namespace».Long (implode (lit "Ast"))
                                                                            («namespace».Short
                                                                              (implode (lit "App")))))
                                                                        [Con
                                                                            (some
                                                                              («namespace».Long (implode (lit "Ast"))
                                                                                («namespace».Short
                                                                                  (implode (lit "Opapp")))))
                                                                            [],
                                                                          Con
                                                                            (some
                                                                              («namespace».Short
                                                                                (implode (lit "::"))))
                                                                            [Con
                                                                                (some
                                                                                  («namespace».Long
                                                                                    (implode (lit "Ast"))
                                                                                    («namespace».Short
                                                                                      (implode (lit "Ident")))))
                                                                                [Con
                                                                                    (some
                                                                                      («namespace».Long
                                                                                        (implode (lit "Ast"))
                                                                                        («namespace».Short
                                                                                          (implode (lit "Short")))))
                                                                                    [ast.Lit
                                                                                        (StrLit
                                                                                          (implode (lit "cdr")))]],
                                                                              Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "::"))))
                                                                                [Con
                                                                                    (some
                                                                                      («namespace».Long
                                                                                        (implode (lit "Ast"))
                                                                                        («namespace».Short
                                                                                          (implode (lit "Ident")))))
                                                                                    [Con
                                                                                        (some
                                                                                          («namespace».Long
                                                                                            (implode (lit "Ast"))
                                                                                            («namespace».Short
                                                                                              (implode
                                                                                                (lit "Short")))))
                                                                                        [ast.Lit
                                                                                            (StrLit
                                                                                              (implode (lit "k")))]],
                                                                                  Con
                                                                                    (some
                                                                                      («namespace».Short
                                                                                        (implode (lit "[]"))))
                                                                                    []]]]],
                                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                                    [Con none
                                                                        [Con
                                                                            (some
                                                                              («namespace».Long (implode (lit "Ast"))
                                                                                («namespace».Short
                                                                                  (implode (lit "Pcon")))))
                                                                            [Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "Some"))))
                                                                                [Con
                                                                                    (some
                                                                                      («namespace».Long
                                                                                        (implode (lit "Ast"))
                                                                                        («namespace».Short
                                                                                          (implode (lit "Short")))))
                                                                                    [ast.Lit
                                                                                        (StrLit
                                                                                          (implode (lit "Prim")))]],
                                                                              Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "::"))))
                                                                                [Con
                                                                                    (some
                                                                                      («namespace».Long
                                                                                        (implode (lit "Ast"))
                                                                                        («namespace».Short
                                                                                          (implode (lit "Pcon")))))
                                                                                    [Con
                                                                                        (some
                                                                                          («namespace».Short
                                                                                            (implode (lit "Some"))))
                                                                                        [Con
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
                                                                                                      "IsNull")))]],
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
                                                                            (some
                                                                              («namespace».Long (implode (lit "Ast"))
                                                                                («namespace».Short
                                                                                  (implode (lit "App")))))
                                                                            [Con
                                                                                (some
                                                                                  («namespace».Long
                                                                                    (implode (lit "Ast"))
                                                                                    («namespace».Short
                                                                                      (implode (lit "Opapp")))))
                                                                                [],
                                                                              Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "::"))))
                                                                                [Con
                                                                                    (some
                                                                                      («namespace».Long
                                                                                        (implode (lit "Ast"))
                                                                                        («namespace».Short
                                                                                          (implode (lit "Ident")))))
                                                                                    [Con
                                                                                        (some
                                                                                          («namespace».Long
                                                                                            (implode (lit "Ast"))
                                                                                            («namespace».Short
                                                                                              (implode
                                                                                                (lit "Short")))))
                                                                                        [ast.Lit
                                                                                            (StrLit
                                                                                              (implode
                                                                                                (lit "isnull")))]],
                                                                                  Con
                                                                                    (some
                                                                                      («namespace».Short
                                                                                        (implode (lit "::"))))
                                                                                    [Con
                                                                                        (some
                                                                                          («namespace».Long
                                                                                            (implode (lit "Ast"))
                                                                                            («namespace».Short
                                                                                              (implode
                                                                                                (lit "Ident")))))
                                                                                        [Con
                                                                                            (some
                                                                                              («namespace».Long
                                                                                                (implode (lit "Ast"))
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "Short")))))
                                                                                            [ast.Lit
                                                                                                (StrLit
                                                                                                  (implode
                                                                                                    (lit "k")))]],
                                                                                      Con
                                                                                        (some
                                                                                          («namespace».Short
                                                                                            (implode (lit "[]"))))
                                                                                        []]]]],
                                                                      Con
                                                                        (some
                                                                          («namespace».Short (implode (lit "::"))))
                                                                        [Con none
                                                                            [Con
                                                                                (some
                                                                                  («namespace».Long
                                                                                    (implode (lit "Ast"))
                                                                                    («namespace».Short
                                                                                      (implode (lit "Pcon")))))
                                                                                [Con
                                                                                    (some
                                                                                      («namespace».Short
                                                                                        (implode (lit "Some"))))
                                                                                    [Con
                                                                                        (some
                                                                                          («namespace».Long
                                                                                            (implode (lit "Ast"))
                                                                                            («namespace».Short
                                                                                              (implode
                                                                                                (lit "Short")))))
                                                                                        [ast.Lit
                                                                                            (StrLit
                                                                                              (implode
                                                                                                (lit "Prim")))]],
                                                                                  Con
                                                                                    (some
                                                                                      («namespace».Short
                                                                                        (implode (lit "::"))))
                                                                                    [Con
                                                                                        (some
                                                                                          («namespace».Long
                                                                                            (implode (lit "Ast"))
                                                                                            («namespace».Short
                                                                                              (implode
                                                                                                (lit "Pcon")))))
                                                                                        [Con
                                                                                            (some
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit "Some"))))
                                                                                            [Con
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
                                                                                                          "IsPair")))]],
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
                                                                                (some
                                                                                  («namespace».Long
                                                                                    (implode (lit "Ast"))
                                                                                    («namespace».Short
                                                                                      (implode (lit "App")))))
                                                                                [Con
                                                                                    (some
                                                                                      («namespace».Long
                                                                                        (implode (lit "Ast"))
                                                                                        («namespace».Short
                                                                                          (implode (lit "Opapp")))))
                                                                                    [],
                                                                                  Con
                                                                                    (some
                                                                                      («namespace».Short
                                                                                        (implode (lit "::"))))
                                                                                    [Con
                                                                                        (some
                                                                                          («namespace».Long
                                                                                            (implode (lit "Ast"))
                                                                                            («namespace».Short
                                                                                              (implode
                                                                                                (lit "Ident")))))
                                                                                        [Con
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
                                                                                                      "ispair")))]],
                                                                                      Con
                                                                                        (some
                                                                                          («namespace».Short
                                                                                            (implode (lit "::"))))
                                                                                        [Con
                                                                                            (some
                                                                                              («namespace».Long
                                                                                                (implode (lit "Ast"))
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "Ident")))))
                                                                                            [Con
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
                                                                                                        (lit "k")))]],
                                                                                          Con
                                                                                            (some
                                                                                              («namespace».Short
                                                                                                (implode (lit "[]"))))
                                                                                            []]]]],
                                                                          Con
                                                                            (some
                                                                              («namespace».Short
                                                                                (implode (lit "::"))))
                                                                            [Con none
                                                                                [Con
                                                                                    (some
                                                                                      («namespace».Long
                                                                                        (implode (lit "Ast"))
                                                                                        («namespace».Short
                                                                                          (implode (lit "Pcon")))))
                                                                                    [Con
                                                                                        (some
                                                                                          («namespace».Short
                                                                                            (implode (lit "Some"))))
                                                                                        [Con
                                                                                            (some
                                                                                              («namespace».Long
                                                                                                (implode (lit "Ast"))
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "Short")))))
                                                                                            [ast.Lit
                                                                                                (StrLit
                                                                                                  (implode
                                                                                                    (lit "Prim")))]],
                                                                                      Con
                                                                                        (some
                                                                                          («namespace».Short
                                                                                            (implode (lit "::"))))
                                                                                        [Con
                                                                                            (some
                                                                                              («namespace».Long
                                                                                                (implode (lit "Ast"))
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "Pcon")))))
                                                                                            [Con
                                                                                                (some
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "Some"))))
                                                                                                [Con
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
                                                                                                              "CallCC")))]],
                                                                                              Con
                                                                                                (some
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "[]"))))
                                                                                                []],
                                                                                          Con
                                                                                            (some
                                                                                              («namespace».Short
                                                                                                (implode (lit "[]"))))
                                                                                            []]],
                                                                                  Con
                                                                                    (some
                                                                                      («namespace».Long
                                                                                        (implode (lit "Ast"))
                                                                                        («namespace».Short
                                                                                          (implode (lit "App")))))
                                                                                    [Con
                                                                                        (some
                                                                                          («namespace».Long
                                                                                            (implode (lit "Ast"))
                                                                                            («namespace».Short
                                                                                              (implode
                                                                                                (lit "Opapp")))))
                                                                                        [],
                                                                                      Con
                                                                                        (some
                                                                                          («namespace».Short
                                                                                            (implode (lit "::"))))
                                                                                        [Con
                                                                                            (some
                                                                                              («namespace».Long
                                                                                                (implode (lit "Ast"))
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "Ident")))))
                                                                                            [Con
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
                                                                                                          "callcc")))]],
                                                                                          Con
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
                                                                                                          "Ident")))))
                                                                                                [Con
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
                                                                                                              "k")))]],
                                                                                              Con
                                                                                                (some
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "[]"))))
                                                                                                []]]]],
                                                                              Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "::"))))
                                                                                [Con none
                                                                                    [Con
                                                                                        (some
                                                                                          («namespace».Long
                                                                                            (implode (lit "Ast"))
                                                                                            («namespace».Short
                                                                                              (implode
                                                                                                (lit "Pcon")))))
                                                                                        [Con
                                                                                            (some
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit "Some"))))
                                                                                            [Con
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
                                                                                                          "Proc")))]],
                                                                                          Con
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
                                                                                                          "Pvar")))))
                                                                                                [ast.Lit
                                                                                                    (StrLit
                                                                                                      (implode
                                                                                                        (lit "e")))],
                                                                                              Con
                                                                                                (some
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "[]"))))
                                                                                                []]],
                                                                                      Con
                                                                                        (some
                                                                                          («namespace».Long
                                                                                            (implode (lit "Ast"))
                                                                                            («namespace».Short
                                                                                              (implode (lit "App")))))
                                                                                        [Con
                                                                                            (some
                                                                                              («namespace».Long
                                                                                                (implode (lit "Ast"))
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "Opapp")))))
                                                                                            [],
                                                                                          Con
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
                                                                                                          "Ident")))))
                                                                                                [Con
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
                                                                                                              "e")))]],
                                                                                              Con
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
                                                                                                              "Ident")))))
                                                                                                    [Con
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
                                                                                                                  "k")))]],
                                                                                                  Con
                                                                                                    (some
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit
                                                                                                            "[]"))))
                                                                                                    []]]]],
                                                                                  Con
                                                                                    (some
                                                                                      («namespace».Short
                                                                                        (implode (lit "::"))))
                                                                                    [Con none
                                                                                        [Con
                                                                                            (some
                                                                                              («namespace».Long
                                                                                                (implode (lit "Ast"))
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "Pcon")))))
                                                                                            [Con
                                                                                                (some
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "Some"))))
                                                                                                [Con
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
                                                                                                              "Throw")))]],
                                                                                              Con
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
                                                                                                              "Pvar")))))
                                                                                                    [ast.Lit
                                                                                                        (StrLit
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "k'")))],
                                                                                                  Con
                                                                                                    (some
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit
                                                                                                            "[]"))))
                                                                                                    []]],
                                                                                          Con
                                                                                            (some
                                                                                              («namespace».Long
                                                                                                (implode (lit "Ast"))
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "App")))))
                                                                                            [Con
                                                                                                (some
                                                                                                  («namespace».Long
                                                                                                    (implode
                                                                                                      (lit "Ast"))
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit
                                                                                                          "Opapp")))))
                                                                                                [],
                                                                                              Con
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
                                                                                                              "Ident")))))
                                                                                                    [Con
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
                                                                                                                  "throw")))]],
                                                                                                  Con
                                                                                                    (some
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit
                                                                                                            "::"))))
                                                                                                    [Con
                                                                                                        (some
                                                                                                          («namespace».Long
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "Ast"))
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "Ident")))))
                                                                                                        [Con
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
                                                                                                                      "k'")))]],
                                                                                                      Con
                                                                                                        (some
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "[]"))))
                                                                                                        []]]]],
                                                                                      Con
                                                                                        (some
                                                                                          («namespace».Short
                                                                                            (implode (lit "::"))))
                                                                                        [Con none
                                                                                            [Con
                                                                                                (some
                                                                                                  («namespace».Long
                                                                                                    (implode
                                                                                                      (lit "Ast"))
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit
                                                                                                          "Pany")))))
                                                                                                [],
                                                                                              Con
                                                                                                (some
                                                                                                  («namespace».Long
                                                                                                    (implode
                                                                                                      (lit "Ast"))
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit
                                                                                                          "Fun")))))
                                                                                                [ast.Lit
                                                                                                    (StrLit
                                                                                                      (implode
                                                                                                        (lit "_"))),
                                                                                                  Con
                                                                                                    (some
                                                                                                      («namespace».Long
                                                                                                        (implode
                                                                                                          (lit "Ast"))
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "Con")))))
                                                                                                    [Con
                                                                                                        (some
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "Some"))))
                                                                                                        [Con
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
                                                                                                                      "Ex")))]],
                                                                                                      Con
                                                                                                        (some
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "::"))))
                                                                                                        [Con
                                                                                                            (some
                                                                                                              («namespace».Long
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "Ast"))
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "Lit")))))
                                                                                                            [Con
                                                                                                                (some
                                                                                                                  («namespace».Long
                                                                                                                    (implode
                                                                                                                      (lit
                                                                                                                        "Ast"))
                                                                                                                    («namespace».Short
                                                                                                                      (implode
                                                                                                                        (lit
                                                                                                                          "Strlit")))))
                                                                                                                [ast.Lit
                                                                                                                    (StrLit
                                                                                                                      (implode
                                                                                                                        (lit
                                                                                                                          "Not a procedure")))]],
                                                                                                          Con
                                                                                                            (some
                                                                                                              («namespace».Short
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "[]"))))
                                                                                                            []]]]],
                                                                                          Con
                                                                                            (some
                                                                                              («namespace».Short
                                                                                                (implode (lit "[]"))))
                                                                                            []]]]]]]]]]]]]]]]]],
                      Con (some («namespace».Short (implode (lit "[]")))) []]]])
          (build_state (APPEND refs refs') po') x ∧
        (no_change_refs
            (Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dletrec")))))
              [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Nolocs"))))) [],
                Con (some («namespace».Short (implode (lit "::"))))
                  [Con none
                      [ast.Lit (StrLit (implode (lit "callcc"))),
                        Con none
                          [ast.Lit (StrLit (implode (lit "k"))),
                            Con
                              (some
                                («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Fun")))))
                              [ast.Lit (StrLit (implode (lit "ts"))),
                                Con
                                  (some
                                    («namespace».Long (implode (lit "Ast"))
                                      («namespace».Short (implode (lit "Mat")))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "Ast"))
                                          («namespace».Short (implode (lit "Ident")))))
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
                                                          [ast.Lit (StrLit (implode (lit "Arity mismatch")))]],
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
                                                      («namespace».Short (implode (lit "Mat")))))
                                                  [Con
                                                      (some
                                                        («namespace».Long (implode (lit "Ast"))
                                                          («namespace».Short (implode (lit "Ident")))))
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
                                                                          («namespace».Short
                                                                            (implode (lit "Short")))))
                                                                      [ast.Lit (StrLit (implode (lit "[]")))]],
                                                                Con (some («namespace».Short (implode (lit "[]"))))
                                                                  []],
                                                            Con
                                                              (some
                                                                («namespace».Long (implode (lit "Ast"))
                                                                  («namespace».Short (implode (lit "Let")))))
                                                              [Con (some («namespace».Short (implode (lit "Some"))))
                                                                  [ast.Lit (StrLit (implode (lit "k'")))],
                                                                Con
                                                                  (some
                                                                    («namespace».Long (implode (lit "Ast"))
                                                                      («namespace».Short (implode (lit "Fun")))))
                                                                  [ast.Lit (StrLit (implode (lit "t0"))),
                                                                    Con
                                                                      (some
                                                                        («namespace».Long (implode (lit "Ast"))
                                                                          («namespace».Short (implode (lit "App")))))
                                                                      [Con
                                                                          (some
                                                                            («namespace».Long (implode (lit "Ast"))
                                                                              («namespace».Short
                                                                                (implode (lit "Opapp")))))
                                                                          [],
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "::"))))
                                                                          [Con
                                                                              (some
                                                                                («namespace».Long
                                                                                  (implode (lit "Ast"))
                                                                                  («namespace».Short
                                                                                    (implode (lit "App")))))
                                                                              [Con
                                                                                  (some
                                                                                    («namespace».Long
                                                                                      (implode (lit "Ast"))
                                                                                      («namespace».Short
                                                                                        (implode (lit "Opapp")))))
                                                                                  [],
                                                                                Con
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "::"))))
                                                                                  [Con
                                                                                      (some
                                                                                        («namespace».Long
                                                                                          (implode (lit "Ast"))
                                                                                          («namespace».Short
                                                                                            (implode (lit "App")))))
                                                                                      [Con
                                                                                          (some
                                                                                            («namespace».Long
                                                                                              (implode (lit "Ast"))
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit "Opapp")))))
                                                                                          [],
                                                                                        Con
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
                                                                                                        "Ident")))))
                                                                                              [Con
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
                                                                                                            "app")))]],
                                                                                            Con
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
                                                                                                            "Ident")))))
                                                                                                  [Con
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
                                                                                                                "k")))]],
                                                                                                Con
                                                                                                  (some
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "[]"))))
                                                                                                  []]]],
                                                                                    Con
                                                                                      (some
                                                                                        («namespace».Short
                                                                                          (implode (lit "::"))))
                                                                                      [Con
                                                                                          (some
                                                                                            («namespace».Long
                                                                                              (implode (lit "Ast"))
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit "Ident")))))
                                                                                          [Con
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
                                                                                                      (lit "t")))]],
                                                                                        Con
                                                                                          (some
                                                                                            («namespace».Short
                                                                                              (implode (lit "[]"))))
                                                                                          []]]],
                                                                            Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "::"))))
                                                                              [Con
                                                                                  (some
                                                                                    («namespace».Long
                                                                                      (implode (lit "Ast"))
                                                                                      («namespace».Short
                                                                                        (implode (lit "Con")))))
                                                                                  [Con
                                                                                      (some
                                                                                        («namespace».Short
                                                                                          (implode (lit "Some"))))
                                                                                      [Con
                                                                                          (some
                                                                                            («namespace».Long
                                                                                              (implode (lit "Ast"))
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit "Short")))))
                                                                                          [ast.Lit
                                                                                              (StrLit
                                                                                                (implode
                                                                                                  (lit "::")))]],
                                                                                    Con
                                                                                      (some
                                                                                        («namespace».Short
                                                                                          (implode (lit "::"))))
                                                                                      [Con
                                                                                          (some
                                                                                            («namespace».Long
                                                                                              (implode (lit "Ast"))
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit "Ident")))))
                                                                                          [Con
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
                                                                                                      (lit "t0")))]],
                                                                                        Con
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
                                                                                                      (lit "Con")))))
                                                                                              [Con
                                                                                                  (some
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit
                                                                                                          "Some"))))
                                                                                                  [Con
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
                                                                                                                "[]")))]],
                                                                                                Con
                                                                                                  (some
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "[]"))))
                                                                                                  []],
                                                                                            Con
                                                                                              (some
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "[]"))))
                                                                                              []]]],
                                                                                Con
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "[]"))))
                                                                                  []]]]],
                                                                Con
                                                                  (some
                                                                    («namespace».Long (implode (lit "Ast"))
                                                                      («namespace».Short (implode (lit "App")))))
                                                                  [Con
                                                                      (some
                                                                        («namespace».Long (implode (lit "Ast"))
                                                                          («namespace».Short
                                                                            (implode (lit "Opapp")))))
                                                                      [],
                                                                    Con
                                                                      (some («namespace».Short (implode (lit "::"))))
                                                                      [Con
                                                                          (some
                                                                            («namespace».Long (implode (lit "Ast"))
                                                                              («namespace».Short
                                                                                (implode (lit "Ident")))))
                                                                          [Con
                                                                              (some
                                                                                («namespace».Long
                                                                                  (implode (lit "Ast"))
                                                                                  («namespace».Short
                                                                                    (implode (lit "Short")))))
                                                                              [ast.Lit
                                                                                  (StrLit (implode (lit "k'")))]],
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "::"))))
                                                                          [Con
                                                                              (some
                                                                                («namespace».Long
                                                                                  (implode (lit "Ast"))
                                                                                  («namespace».Short
                                                                                    (implode (lit "Con")))))
                                                                              [Con
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "Some"))))
                                                                                  [Con
                                                                                      (some
                                                                                        («namespace».Long
                                                                                          (implode (lit "Ast"))
                                                                                          («namespace».Short
                                                                                            (implode (lit "Short")))))
                                                                                      [ast.Lit
                                                                                          (StrLit
                                                                                            (implode
                                                                                              (lit "Throw")))]],
                                                                                Con
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "::"))))
                                                                                  [Con
                                                                                      (some
                                                                                        («namespace».Long
                                                                                          (implode (lit "Ast"))
                                                                                          («namespace».Short
                                                                                            (implode (lit "Ident")))))
                                                                                      [Con
                                                                                          (some
                                                                                            («namespace».Long
                                                                                              (implode (lit "Ast"))
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit "Short")))))
                                                                                          [ast.Lit
                                                                                              (StrLit
                                                                                                (implode
                                                                                                  (lit "k")))]],
                                                                                    Con
                                                                                      (some
                                                                                        («namespace».Short
                                                                                          (implode (lit "[]"))))
                                                                                      []]],
                                                                            Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "[]"))))
                                                                              []]]]]],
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
                                                                  [Con
                                                                      (some
                                                                        («namespace».Short (implode (lit "Some"))))
                                                                      [Con
                                                                          (some
                                                                            («namespace».Long (implode (lit "Ast"))
                                                                              («namespace».Short
                                                                                (implode (lit "Short")))))
                                                                          [ast.Lit (StrLit (implode (lit "Ex")))]],
                                                                    Con
                                                                      (some («namespace».Short (implode (lit "::"))))
                                                                      [Con
                                                                          (some
                                                                            («namespace».Long (implode (lit "Ast"))
                                                                              («namespace».Short
                                                                                (implode (lit "Lit")))))
                                                                          [Con
                                                                              (some
                                                                                («namespace».Long
                                                                                  (implode (lit "Ast"))
                                                                                  («namespace».Short
                                                                                    (implode (lit "Strlit")))))
                                                                              [ast.Lit
                                                                                  (StrLit
                                                                                    (implode
                                                                                      (lit "Arity mismatch")))]],
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "[]"))))
                                                                          []]]],
                                                            Con (some («namespace».Short (implode (lit "[]"))))
                                                              []]]]],
                                            Con (some («namespace».Short (implode (lit "[]")))) []]]]]]],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Con none
                          [ast.Lit (StrLit (implode (lit "app"))),
                            Con none
                              [ast.Lit (StrLit (implode (lit "k"))),
                                Con
                                  (some
                                    («namespace».Long (implode (lit "Ast"))
                                      («namespace».Short (implode (lit "Fun")))))
                                  [ast.Lit (StrLit (implode (lit "fn"))),
                                    Con
                                      (some
                                        («namespace».Long (implode (lit "Ast"))
                                          («namespace».Short (implode (lit "Mat")))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "Ast"))
                                              («namespace».Short (implode (lit "Ident")))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "Ast"))
                                                  («namespace».Short (implode (lit "Short")))))
                                              [ast.Lit (StrLit (implode (lit "fn")))]],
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
                                                          [ast.Lit (StrLit (implode (lit "Prim")))]],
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
                                                                  [ast.Lit (StrLit (implode (lit "SAdd")))]],
                                                            Con (some («namespace».Short (implode (lit "[]")))) []],
                                                        Con (some («namespace».Short (implode (lit "[]")))) []]],
                                                Con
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
                                                                          («namespace».Short
                                                                            (implode (lit "Short")))))
                                                                      [ast.Lit (StrLit (implode (lit "sadd")))]],
                                                                Con (some («namespace».Short (implode (lit "::"))))
                                                                  [Con
                                                                      (some
                                                                        («namespace».Long (implode (lit "Ast"))
                                                                          («namespace».Short
                                                                            (implode (lit "Ident")))))
                                                                      [Con
                                                                          (some
                                                                            («namespace».Long (implode (lit "Ast"))
                                                                              («namespace».Short
                                                                                (implode (lit "Short")))))
                                                                          [ast.Lit (StrLit (implode (lit "k")))]],
                                                                    Con
                                                                      (some («namespace».Short (implode (lit "[]"))))
                                                                      []]]],
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [Con
                                                              (some
                                                                («namespace».Long (implode (lit "Ast"))
                                                                  («namespace».Short (implode (lit "Lit")))))
                                                              [Con
                                                                  (some
                                                                    («namespace».Long (implode (lit "Ast"))
                                                                      («namespace».Short (implode (lit "Intlit")))))
                                                                  [ast.Lit (IntLit (int_of_num 0))]],
                                                            Con (some («namespace».Short (implode (lit "[]"))))
                                                              []]]]],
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
                                                              [ast.Lit (StrLit (implode (lit "Prim")))]],
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [Con
                                                              (some
                                                                («namespace».Long (implode (lit "Ast"))
                                                                  («namespace».Short (implode (lit "Pcon")))))
                                                              [Con (some («namespace».Short (implode (lit "Some"))))
                                                                  [Con
                                                                      (some
                                                                        («namespace».Long (implode (lit "Ast"))
                                                                          («namespace».Short
                                                                            (implode (lit "Short")))))
                                                                      [ast.Lit (StrLit (implode (lit "SMul")))]],
                                                                Con (some («namespace».Short (implode (lit "[]"))))
                                                                  []],
                                                            Con (some («namespace».Short (implode (lit "[]")))) []]],
                                                    Con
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
                                                                          («namespace».Short
                                                                            (implode (lit "Ident")))))
                                                                      [Con
                                                                          (some
                                                                            («namespace».Long (implode (lit "Ast"))
                                                                              («namespace».Short
                                                                                (implode (lit "Short")))))
                                                                          [ast.Lit (StrLit (implode (lit "smul")))]],
                                                                    Con
                                                                      (some («namespace».Short (implode (lit "::"))))
                                                                      [Con
                                                                          (some
                                                                            («namespace».Long (implode (lit "Ast"))
                                                                              («namespace».Short
                                                                                (implode (lit "Ident")))))
                                                                          [Con
                                                                              (some
                                                                                («namespace».Long
                                                                                  (implode (lit "Ast"))
                                                                                  («namespace».Short
                                                                                    (implode (lit "Short")))))
                                                                              [ast.Lit (StrLit (implode (lit "k")))]],
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "[]"))))
                                                                          []]]],
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [Con
                                                                  (some
                                                                    («namespace».Long (implode (lit "Ast"))
                                                                      («namespace».Short (implode (lit "Lit")))))
                                                                  [Con
                                                                      (some
                                                                        («namespace».Long (implode (lit "Ast"))
                                                                          («namespace».Short
                                                                            (implode (lit "Intlit")))))
                                                                      [ast.Lit (IntLit (int_of_num 1))]],
                                                                Con (some («namespace».Short (implode (lit "[]"))))
                                                                  []]]]],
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
                                                                  [ast.Lit (StrLit (implode (lit "Prim")))]],
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [Con
                                                                  (some
                                                                    («namespace».Long (implode (lit "Ast"))
                                                                      («namespace».Short (implode (lit "Pcon")))))
                                                                  [Con
                                                                      (some
                                                                        («namespace».Short (implode (lit "Some"))))
                                                                      [Con
                                                                          (some
                                                                            («namespace».Long (implode (lit "Ast"))
                                                                              («namespace».Short
                                                                                (implode (lit "Short")))))
                                                                          [ast.Lit
                                                                              (StrLit (implode (lit "SMinus")))]],
                                                                    Con
                                                                      (some («namespace».Short (implode (lit "[]"))))
                                                                      []],
                                                                Con (some («namespace».Short (implode (lit "[]"))))
                                                                  []]],
                                                        Con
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
                                                                          («namespace».Short
                                                                            (implode (lit "Short")))))
                                                                      [ast.Lit (StrLit (implode (lit "sminus")))]],
                                                                Con (some («namespace».Short (implode (lit "::"))))
                                                                  [Con
                                                                      (some
                                                                        («namespace».Long (implode (lit "Ast"))
                                                                          («namespace».Short
                                                                            (implode (lit "Ident")))))
                                                                      [Con
                                                                          (some
                                                                            («namespace».Long (implode (lit "Ast"))
                                                                              («namespace».Short
                                                                                (implode (lit "Short")))))
                                                                          [ast.Lit (StrLit (implode (lit "k")))]],
                                                                    Con
                                                                      (some («namespace».Short (implode (lit "[]"))))
                                                                      []]]]],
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
                                                                          («namespace».Short
                                                                            (implode (lit "Short")))))
                                                                      [ast.Lit (StrLit (implode (lit "Prim")))]],
                                                                Con (some («namespace».Short (implode (lit "::"))))
                                                                  [Con
                                                                      (some
                                                                        («namespace».Long (implode (lit "Ast"))
                                                                          («namespace».Short (implode (lit "Pcon")))))
                                                                      [Con
                                                                          (some
                                                                            («namespace».Short
                                                                              (implode (lit "Some"))))
                                                                          [Con
                                                                              (some
                                                                                («namespace».Long
                                                                                  (implode (lit "Ast"))
                                                                                  («namespace».Short
                                                                                    (implode (lit "Short")))))
                                                                              [ast.Lit
                                                                                  (StrLit (implode (lit "SEqv")))]],
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "[]"))))
                                                                          []],
                                                                    Con
                                                                      (some («namespace».Short (implode (lit "[]"))))
                                                                      []]],
                                                            Con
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
                                                                          («namespace».Short
                                                                            (implode (lit "Ident")))))
                                                                      [Con
                                                                          (some
                                                                            («namespace».Long (implode (lit "Ast"))
                                                                              («namespace».Short
                                                                                (implode (lit "Short")))))
                                                                          [ast.Lit (StrLit (implode (lit "seqv")))]],
                                                                    Con
                                                                      (some («namespace».Short (implode (lit "::"))))
                                                                      [Con
                                                                          (some
                                                                            («namespace».Long (implode (lit "Ast"))
                                                                              («namespace».Short
                                                                                (implode (lit "Ident")))))
                                                                          [Con
                                                                              (some
                                                                                («namespace».Long
                                                                                  (implode (lit "Ast"))
                                                                                  («namespace».Short
                                                                                    (implode (lit "Short")))))
                                                                              [ast.Lit (StrLit (implode (lit "k")))]],
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "[]"))))
                                                                          []]]]],
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [Con none
                                                              [Con
                                                                  (some
                                                                    («namespace».Long (implode (lit "Ast"))
                                                                      («namespace».Short (implode (lit "Pcon")))))
                                                                  [Con
                                                                      (some
                                                                        («namespace».Short (implode (lit "Some"))))
                                                                      [Con
                                                                          (some
                                                                            («namespace».Long (implode (lit "Ast"))
                                                                              («namespace».Short
                                                                                (implode (lit "Short")))))
                                                                          [ast.Lit (StrLit (implode (lit "Prim")))]],
                                                                    Con
                                                                      (some («namespace».Short (implode (lit "::"))))
                                                                      [Con
                                                                          (some
                                                                            («namespace».Long (implode (lit "Ast"))
                                                                              («namespace».Short
                                                                                (implode (lit "Pcon")))))
                                                                          [Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "Some"))))
                                                                              [Con
                                                                                  (some
                                                                                    («namespace».Long
                                                                                      (implode (lit "Ast"))
                                                                                      («namespace».Short
                                                                                        (implode (lit "Short")))))
                                                                                  [ast.Lit
                                                                                      (StrLit
                                                                                        (implode (lit "Cons")))]],
                                                                            Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "[]"))))
                                                                              []],
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "[]"))))
                                                                          []]],
                                                                Con
                                                                  (some
                                                                    («namespace».Long (implode (lit "Ast"))
                                                                      («namespace».Short (implode (lit "App")))))
                                                                  [Con
                                                                      (some
                                                                        («namespace».Long (implode (lit "Ast"))
                                                                          («namespace».Short
                                                                            (implode (lit "Opapp")))))
                                                                      [],
                                                                    Con
                                                                      (some («namespace».Short (implode (lit "::"))))
                                                                      [Con
                                                                          (some
                                                                            («namespace».Long (implode (lit "Ast"))
                                                                              («namespace».Short
                                                                                (implode (lit "Ident")))))
                                                                          [Con
                                                                              (some
                                                                                («namespace».Long
                                                                                  (implode (lit "Ast"))
                                                                                  («namespace».Short
                                                                                    (implode (lit "Short")))))
                                                                              [ast.Lit
                                                                                  (StrLit (implode (lit "cons")))]],
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "::"))))
                                                                          [Con
                                                                              (some
                                                                                («namespace».Long
                                                                                  (implode (lit "Ast"))
                                                                                  («namespace».Short
                                                                                    (implode (lit "Ident")))))
                                                                              [Con
                                                                                  (some
                                                                                    («namespace».Long
                                                                                      (implode (lit "Ast"))
                                                                                      («namespace».Short
                                                                                        (implode (lit "Short")))))
                                                                                  [ast.Lit
                                                                                      (StrLit (implode (lit "k")))]],
                                                                            Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "[]"))))
                                                                              []]]]],
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [Con none
                                                                  [Con
                                                                      (some
                                                                        («namespace».Long (implode (lit "Ast"))
                                                                          («namespace».Short (implode (lit "Pcon")))))
                                                                      [Con
                                                                          (some
                                                                            («namespace».Short
                                                                              (implode (lit "Some"))))
                                                                          [Con
                                                                              (some
                                                                                («namespace».Long
                                                                                  (implode (lit "Ast"))
                                                                                  («namespace».Short
                                                                                    (implode (lit "Short")))))
                                                                              [ast.Lit
                                                                                  (StrLit (implode (lit "Prim")))]],
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "::"))))
                                                                          [Con
                                                                              (some
                                                                                («namespace».Long
                                                                                  (implode (lit "Ast"))
                                                                                  («namespace».Short
                                                                                    (implode (lit "Pcon")))))
                                                                              [Con
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "Some"))))
                                                                                  [Con
                                                                                      (some
                                                                                        («namespace».Long
                                                                                          (implode (lit "Ast"))
                                                                                          («namespace».Short
                                                                                            (implode (lit "Short")))))
                                                                                      [ast.Lit
                                                                                          (StrLit
                                                                                            (implode (lit "Car")))]],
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
                                                                      (some
                                                                        («namespace».Long (implode (lit "Ast"))
                                                                          («namespace».Short (implode (lit "App")))))
                                                                      [Con
                                                                          (some
                                                                            («namespace».Long (implode (lit "Ast"))
                                                                              («namespace».Short
                                                                                (implode (lit "Opapp")))))
                                                                          [],
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "::"))))
                                                                          [Con
                                                                              (some
                                                                                («namespace».Long
                                                                                  (implode (lit "Ast"))
                                                                                  («namespace».Short
                                                                                    (implode (lit "Ident")))))
                                                                              [Con
                                                                                  (some
                                                                                    («namespace».Long
                                                                                      (implode (lit "Ast"))
                                                                                      («namespace».Short
                                                                                        (implode (lit "Short")))))
                                                                                  [ast.Lit
                                                                                      (StrLit
                                                                                        (implode (lit "car")))]],
                                                                            Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "::"))))
                                                                              [Con
                                                                                  (some
                                                                                    («namespace».Long
                                                                                      (implode (lit "Ast"))
                                                                                      («namespace».Short
                                                                                        (implode (lit "Ident")))))
                                                                                  [Con
                                                                                      (some
                                                                                        («namespace».Long
                                                                                          (implode (lit "Ast"))
                                                                                          («namespace».Short
                                                                                            (implode (lit "Short")))))
                                                                                      [ast.Lit
                                                                                          (StrLit
                                                                                            (implode (lit "k")))]],
                                                                                Con
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "[]"))))
                                                                                  []]]]],
                                                                Con (some («namespace».Short (implode (lit "::"))))
                                                                  [Con none
                                                                      [Con
                                                                          (some
                                                                            («namespace».Long (implode (lit "Ast"))
                                                                              («namespace».Short
                                                                                (implode (lit "Pcon")))))
                                                                          [Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "Some"))))
                                                                              [Con
                                                                                  (some
                                                                                    («namespace».Long
                                                                                      (implode (lit "Ast"))
                                                                                      («namespace».Short
                                                                                        (implode (lit "Short")))))
                                                                                  [ast.Lit
                                                                                      (StrLit
                                                                                        (implode (lit "Prim")))]],
                                                                            Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "::"))))
                                                                              [Con
                                                                                  (some
                                                                                    («namespace».Long
                                                                                      (implode (lit "Ast"))
                                                                                      («namespace».Short
                                                                                        (implode (lit "Pcon")))))
                                                                                  [Con
                                                                                      (some
                                                                                        («namespace».Short
                                                                                          (implode (lit "Some"))))
                                                                                      [Con
                                                                                          (some
                                                                                            («namespace».Long
                                                                                              (implode (lit "Ast"))
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit "Short")))))
                                                                                          [ast.Lit
                                                                                              (StrLit
                                                                                                (implode
                                                                                                  (lit "Cdr")))]],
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
                                                                          (some
                                                                            («namespace».Long (implode (lit "Ast"))
                                                                              («namespace».Short
                                                                                (implode (lit "App")))))
                                                                          [Con
                                                                              (some
                                                                                («namespace».Long
                                                                                  (implode (lit "Ast"))
                                                                                  («namespace».Short
                                                                                    (implode (lit "Opapp")))))
                                                                              [],
                                                                            Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "::"))))
                                                                              [Con
                                                                                  (some
                                                                                    («namespace».Long
                                                                                      (implode (lit "Ast"))
                                                                                      («namespace».Short
                                                                                        (implode (lit "Ident")))))
                                                                                  [Con
                                                                                      (some
                                                                                        («namespace».Long
                                                                                          (implode (lit "Ast"))
                                                                                          («namespace».Short
                                                                                            (implode (lit "Short")))))
                                                                                      [ast.Lit
                                                                                          (StrLit
                                                                                            (implode (lit "cdr")))]],
                                                                                Con
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "::"))))
                                                                                  [Con
                                                                                      (some
                                                                                        («namespace».Long
                                                                                          (implode (lit "Ast"))
                                                                                          («namespace».Short
                                                                                            (implode (lit "Ident")))))
                                                                                      [Con
                                                                                          (some
                                                                                            («namespace».Long
                                                                                              (implode (lit "Ast"))
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit "Short")))))
                                                                                          [ast.Lit
                                                                                              (StrLit
                                                                                                (implode
                                                                                                  (lit "k")))]],
                                                                                    Con
                                                                                      (some
                                                                                        («namespace».Short
                                                                                          (implode (lit "[]"))))
                                                                                      []]]]],
                                                                    Con
                                                                      (some («namespace».Short (implode (lit "::"))))
                                                                      [Con none
                                                                          [Con
                                                                              (some
                                                                                («namespace».Long
                                                                                  (implode (lit "Ast"))
                                                                                  («namespace».Short
                                                                                    (implode (lit "Pcon")))))
                                                                              [Con
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "Some"))))
                                                                                  [Con
                                                                                      (some
                                                                                        («namespace».Long
                                                                                          (implode (lit "Ast"))
                                                                                          («namespace».Short
                                                                                            (implode (lit "Short")))))
                                                                                      [ast.Lit
                                                                                          (StrLit
                                                                                            (implode (lit "Prim")))]],
                                                                                Con
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "::"))))
                                                                                  [Con
                                                                                      (some
                                                                                        («namespace».Long
                                                                                          (implode (lit "Ast"))
                                                                                          («namespace».Short
                                                                                            (implode (lit "Pcon")))))
                                                                                      [Con
                                                                                          (some
                                                                                            («namespace».Short
                                                                                              (implode (lit "Some"))))
                                                                                          [Con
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
                                                                                                        "IsNull")))]],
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
                                                                              (some
                                                                                («namespace».Long
                                                                                  (implode (lit "Ast"))
                                                                                  («namespace».Short
                                                                                    (implode (lit "App")))))
                                                                              [Con
                                                                                  (some
                                                                                    («namespace».Long
                                                                                      (implode (lit "Ast"))
                                                                                      («namespace».Short
                                                                                        (implode (lit "Opapp")))))
                                                                                  [],
                                                                                Con
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "::"))))
                                                                                  [Con
                                                                                      (some
                                                                                        («namespace».Long
                                                                                          (implode (lit "Ast"))
                                                                                          («namespace».Short
                                                                                            (implode (lit "Ident")))))
                                                                                      [Con
                                                                                          (some
                                                                                            («namespace».Long
                                                                                              (implode (lit "Ast"))
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit "Short")))))
                                                                                          [ast.Lit
                                                                                              (StrLit
                                                                                                (implode
                                                                                                  (lit "isnull")))]],
                                                                                    Con
                                                                                      (some
                                                                                        («namespace».Short
                                                                                          (implode (lit "::"))))
                                                                                      [Con
                                                                                          (some
                                                                                            («namespace».Long
                                                                                              (implode (lit "Ast"))
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit "Ident")))))
                                                                                          [Con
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
                                                                                                      (lit "k")))]],
                                                                                        Con
                                                                                          (some
                                                                                            («namespace».Short
                                                                                              (implode (lit "[]"))))
                                                                                          []]]]],
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "::"))))
                                                                          [Con none
                                                                              [Con
                                                                                  (some
                                                                                    («namespace».Long
                                                                                      (implode (lit "Ast"))
                                                                                      («namespace».Short
                                                                                        (implode (lit "Pcon")))))
                                                                                  [Con
                                                                                      (some
                                                                                        («namespace».Short
                                                                                          (implode (lit "Some"))))
                                                                                      [Con
                                                                                          (some
                                                                                            («namespace».Long
                                                                                              (implode (lit "Ast"))
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit "Short")))))
                                                                                          [ast.Lit
                                                                                              (StrLit
                                                                                                (implode
                                                                                                  (lit "Prim")))]],
                                                                                    Con
                                                                                      (some
                                                                                        («namespace».Short
                                                                                          (implode (lit "::"))))
                                                                                      [Con
                                                                                          (some
                                                                                            («namespace».Long
                                                                                              (implode (lit "Ast"))
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit "Pcon")))))
                                                                                          [Con
                                                                                              (some
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "Some"))))
                                                                                              [Con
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
                                                                                                            "IsPair")))]],
                                                                                            Con
                                                                                              (some
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "[]"))))
                                                                                              []],
                                                                                        Con
                                                                                          (some
                                                                                            («namespace».Short
                                                                                              (implode (lit "[]"))))
                                                                                          []]],
                                                                                Con
                                                                                  (some
                                                                                    («namespace».Long
                                                                                      (implode (lit "Ast"))
                                                                                      («namespace».Short
                                                                                        (implode (lit "App")))))
                                                                                  [Con
                                                                                      (some
                                                                                        («namespace».Long
                                                                                          (implode (lit "Ast"))
                                                                                          («namespace».Short
                                                                                            (implode (lit "Opapp")))))
                                                                                      [],
                                                                                    Con
                                                                                      (some
                                                                                        («namespace».Short
                                                                                          (implode (lit "::"))))
                                                                                      [Con
                                                                                          (some
                                                                                            («namespace».Long
                                                                                              (implode (lit "Ast"))
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit "Ident")))))
                                                                                          [Con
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
                                                                                                        "ispair")))]],
                                                                                        Con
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
                                                                                                        "Ident")))))
                                                                                              [Con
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
                                                                                                            "k")))]],
                                                                                            Con
                                                                                              (some
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "[]"))))
                                                                                              []]]]],
                                                                            Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "::"))))
                                                                              [Con none
                                                                                  [Con
                                                                                      (some
                                                                                        («namespace».Long
                                                                                          (implode (lit "Ast"))
                                                                                          («namespace».Short
                                                                                            (implode (lit "Pcon")))))
                                                                                      [Con
                                                                                          (some
                                                                                            («namespace».Short
                                                                                              (implode (lit "Some"))))
                                                                                          [Con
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
                                                                                                        "Prim")))]],
                                                                                        Con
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
                                                                                                      (lit "Pcon")))))
                                                                                              [Con
                                                                                                  (some
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit
                                                                                                          "Some"))))
                                                                                                  [Con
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
                                                                                                                "CallCC")))]],
                                                                                                Con
                                                                                                  (some
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "[]"))))
                                                                                                  []],
                                                                                            Con
                                                                                              (some
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "[]"))))
                                                                                              []]],
                                                                                    Con
                                                                                      (some
                                                                                        («namespace».Long
                                                                                          (implode (lit "Ast"))
                                                                                          («namespace».Short
                                                                                            (implode (lit "App")))))
                                                                                      [Con
                                                                                          (some
                                                                                            («namespace».Long
                                                                                              (implode (lit "Ast"))
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit "Opapp")))))
                                                                                          [],
                                                                                        Con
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
                                                                                                        "Ident")))))
                                                                                              [Con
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
                                                                                                            "callcc")))]],
                                                                                            Con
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
                                                                                                            "Ident")))))
                                                                                                  [Con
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
                                                                                                                "k")))]],
                                                                                                Con
                                                                                                  (some
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "[]"))))
                                                                                                  []]]]],
                                                                                Con
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "::"))))
                                                                                  [Con none
                                                                                      [Con
                                                                                          (some
                                                                                            («namespace».Long
                                                                                              (implode (lit "Ast"))
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit "Pcon")))))
                                                                                          [Con
                                                                                              (some
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "Some"))))
                                                                                              [Con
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
                                                                                                            "Proc")))]],
                                                                                            Con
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
                                                                                                            "Pvar")))))
                                                                                                  [ast.Lit
                                                                                                      (StrLit
                                                                                                        (implode
                                                                                                          (lit
                                                                                                            "e")))],
                                                                                                Con
                                                                                                  (some
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "[]"))))
                                                                                                  []]],
                                                                                        Con
                                                                                          (some
                                                                                            («namespace».Long
                                                                                              (implode (lit "Ast"))
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit "App")))))
                                                                                          [Con
                                                                                              (some
                                                                                                («namespace».Long
                                                                                                  (implode
                                                                                                    (lit "Ast"))
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit
                                                                                                        "Opapp")))))
                                                                                              [],
                                                                                            Con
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
                                                                                                            "Ident")))))
                                                                                                  [Con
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
                                                                                                                "e")))]],
                                                                                                Con
                                                                                                  (some
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "::"))))
                                                                                                  [Con
                                                                                                      (some
                                                                                                        («namespace».Long
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "Ast"))
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "Ident")))))
                                                                                                      [Con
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
                                                                                                                    "k")))]],
                                                                                                    Con
                                                                                                      (some
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "[]"))))
                                                                                                      []]]]],
                                                                                    Con
                                                                                      (some
                                                                                        («namespace».Short
                                                                                          (implode (lit "::"))))
                                                                                      [Con none
                                                                                          [Con
                                                                                              (some
                                                                                                («namespace».Long
                                                                                                  (implode
                                                                                                    (lit "Ast"))
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "Pcon")))))
                                                                                              [Con
                                                                                                  (some
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit
                                                                                                          "Some"))))
                                                                                                  [Con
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
                                                                                                                "Throw")))]],
                                                                                                Con
                                                                                                  (some
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "::"))))
                                                                                                  [Con
                                                                                                      (some
                                                                                                        («namespace».Long
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "Ast"))
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "Pvar")))))
                                                                                                      [ast.Lit
                                                                                                          (StrLit
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "k'")))],
                                                                                                    Con
                                                                                                      (some
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "[]"))))
                                                                                                      []]],
                                                                                            Con
                                                                                              (some
                                                                                                («namespace».Long
                                                                                                  (implode
                                                                                                    (lit "Ast"))
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "App")))))
                                                                                              [Con
                                                                                                  (some
                                                                                                    («namespace».Long
                                                                                                      (implode
                                                                                                        (lit "Ast"))
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit
                                                                                                            "Opapp")))))
                                                                                                  [],
                                                                                                Con
                                                                                                  (some
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "::"))))
                                                                                                  [Con
                                                                                                      (some
                                                                                                        («namespace».Long
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "Ast"))
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "Ident")))))
                                                                                                      [Con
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
                                                                                                                    "throw")))]],
                                                                                                    Con
                                                                                                      (some
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "::"))))
                                                                                                      [Con
                                                                                                          (some
                                                                                                            («namespace».Long
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "Ast"))
                                                                                                              («namespace».Short
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "Ident")))))
                                                                                                          [Con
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
                                                                                                                        "k'")))]],
                                                                                                        Con
                                                                                                          (some
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "[]"))))
                                                                                                          []]]]],
                                                                                        Con
                                                                                          (some
                                                                                            («namespace».Short
                                                                                              (implode (lit "::"))))
                                                                                          [Con none
                                                                                              [Con
                                                                                                  (some
                                                                                                    («namespace».Long
                                                                                                      (implode
                                                                                                        (lit "Ast"))
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit
                                                                                                            "Pany")))))
                                                                                                  [],
                                                                                                Con
                                                                                                  (some
                                                                                                    («namespace».Long
                                                                                                      (implode
                                                                                                        (lit "Ast"))
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit
                                                                                                            "Fun")))))
                                                                                                  [ast.Lit
                                                                                                      (StrLit
                                                                                                        (implode
                                                                                                          (lit "_"))),
                                                                                                    Con
                                                                                                      (some
                                                                                                        («namespace».Long
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "Ast"))
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "Con")))))
                                                                                                      [Con
                                                                                                          (some
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "Some"))))
                                                                                                          [Con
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
                                                                                                                        "Ex")))]],
                                                                                                        Con
                                                                                                          (some
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "::"))))
                                                                                                          [Con
                                                                                                              (some
                                                                                                                («namespace».Long
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "Ast"))
                                                                                                                  («namespace».Short
                                                                                                                    (implode
                                                                                                                      (lit
                                                                                                                        "Lit")))))
                                                                                                              [Con
                                                                                                                  (some
                                                                                                                    («namespace».Long
                                                                                                                      (implode
                                                                                                                        (lit
                                                                                                                          "Ast"))
                                                                                                                      («namespace».Short
                                                                                                                        (implode
                                                                                                                          (lit
                                                                                                                            "Strlit")))))
                                                                                                                  [ast.Lit
                                                                                                                      (StrLit
                                                                                                                        (implode
                                                                                                                          (lit
                                                                                                                            "Not a procedure")))]],
                                                                                                            Con
                                                                                                              (some
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "[]"))))
                                                                                                              []]]]],
                                                                                            Con
                                                                                              (some
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "[]"))))
                                                                                              []]]]]]]]]]]]]]]]]],
                        Con (some («namespace».Short (implode (lit "[]")))) []]]]) →
          refs' = [])).val

/- HOL4: scheme_compilerProg_env_34 = write «scheme_basis_app» scheme_basis_app_v scheme_compilerProg_env_33 -/
def scheme_compilerProg_env_34 : sem_env semanticPrimitives.v :=
  write (implode (lit "scheme_basis_app")) scheme_basis_app_v scheme_compilerProg_env_33

/- HOL4: codegen_v =
  Closure (merge_env scheme_compilerProg_env_34 init_env) «v1»
    (Con (SOME (Short «Inr»))
       [App ListAppend
          [App ListAppend
             [App ListAppend [Var (Short «scheme_basis_types»); Var (Short «scheme_basis»)];
              Con (SOME (Short «::»))
                [Var (Short «scheme_basis_list»);
                 Con (SOME (Short «::»)) [Var (Short «scheme_basis_app»); Con (SOME (Short «[]»)) []]]];
           Con (SOME (Short «::»))
             [Con (SOME (Long «Ast» (Short «Dlet»)))
                [Con (SOME (Long «Ast» (Short «Nolocs»))) [];
                 Con (SOME (Long «Ast» (Short «Pvar»))) [Lit (StrLit «res»)];
                 App Opapp [Var (Short «compile_scheme_prog»); Var (Short «v1»)]];
              Con (SOME (Short «::»))
                [Con (SOME (Long «Ast» (Short «Dlet»)))
                   [Con (SOME (Long «Ast» (Short «Nolocs»))) []; Con (SOME (Long «Ast» (Short «Pany»))) [];
                    Con (SOME (Long «Ast» (Short «Mat»)))
                      [Con (SOME (Long «Ast» (Short «Ident»)))
                         [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «res»)]];
                       Con (SOME (Short «::»))
                         [Con NONE
                            [Con (SOME (Long «Ast» (Short «Pcon»)))
                               [Con (SOME (Short «Some»))
                                  [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «SNum»)]];
                                Con (SOME (Short «::»))
                                  [Con (SOME (Long «Ast» (Short «Pvar»))) [Lit (StrLit «n»)];
                                   Con (SOME (Short «[]»)) []]];
                             Con (SOME (Long «Ast» (Short «App»)))
                               [Con (SOME (Long «Ast» (Short «Ffi»))) [Lit (StrLit «scheme_out»)];
                                Con (SOME (Short «::»))
                                  [Con (SOME (Long «Ast» (Short «Lit»)))
                                     [Con (SOME (Long «Ast» (Short «Strlit»))) [Lit (StrLit «num»)]];
                                   Con (SOME (Short «::»))
                                     [Con (SOME (Long «Ast» (Short «App»)))
                                        [Con (SOME (Long «Ast» (Short «Aw8alloc»))) [];
                                         Con (SOME (Short «::»))
                                           [Con (SOME (Long «Ast» (Short «Lit»)))
                                              [Con (SOME (Long «Ast» (Short «Intlit»))) [Lit (IntLit 0)]];
                                            Con (SOME (Short «::»))
                                              [Con (SOME (Long «Ast» (Short «Lit»)))
                                                 [Con (SOME (Long «Ast» (Short «Word8»))) [Lit (Word8 0w)]];
                                               Con (SOME (Short «[]»)) []]]]; Con (SOME (Short «[]»)) []]]]];
                          Con (SOME (Short «::»))
                            [Con NONE
                               [Con (SOME (Long «Ast» (Short «Pcon»)))
                                  [Con (SOME (Short «Some»))
                                     [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «SBool»)]];
                                   Con (SOME (Short «::»))
                                     [Con (SOME (Long «Ast» (Short «Pcon»)))
                                        [Con (SOME (Short «Some»))
                                           [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «True»)]];
                                         Con (SOME (Short «[]»)) []]; Con (SOME (Short «[]»)) []]];
                                Con (SOME (Long «Ast» (Short «App»)))
                                  [Con (SOME (Long «Ast» (Short «Ffi»))) [Lit (StrLit «scheme_out»)];
                                   Con (SOME (Short «::»))
                                     [Con (SOME (Long «Ast» (Short «Lit»)))
                                        [Con (SOME (Long «Ast» (Short «Strlit»))) [Lit (StrLit «#t»)]];
                                      Con (SOME (Short «::»))
                                        [Con (SOME (Long «Ast» (Short «App»)))
                                           [Con (SOME (Long «Ast» (Short «Aw8alloc»))) [];
                                            Con (SOME (Short «::»))
                                              [Con (SOME (Long «Ast» (Short «Lit»)))
                                                 [Con (SOME (Long «Ast» (Short «Intlit»))) [Lit (IntLit 0)]];
                                               Con (SOME (Short «::»))
                                                 [Con (SOME (Long «Ast» (Short «Lit»)))
                                                    [Con (SOME (Long «Ast» (Short «Word8»))) [Lit (Word8 0w)]];
                                                  Con (SOME (Short «[]»)) []]]]; Con (SOME (Short «[]»)) []]]]];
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
                                   Con (SOME (Long «Ast» (Short «App»)))
                                     [Con (SOME (Long «Ast» (Short «Ffi»))) [Lit (StrLit «scheme_out»)];
                                      Con (SOME (Short «::»))
                                        [Con (SOME (Long «Ast» (Short «Lit»)))
                                           [Con (SOME (Long «Ast» (Short «Strlit»))) [Lit (StrLit «#f»)]];
                                         Con (SOME (Short «::»))
                                           [Con (SOME (Long «Ast» (Short «App»)))
                                              [Con (SOME (Long «Ast» (Short «Aw8alloc»))) [];
                                               Con (SOME (Short «::»))
                                                 [Con (SOME (Long «Ast» (Short «Lit»)))
                                                    [Con (SOME (Long «Ast» (Short «Intlit»))) [Lit (IntLit 0)]];
                                                  Con (SOME (Short «::»))
                                                    [Con (SOME (Long «Ast» (Short «Lit»)))
                                                       [Con (SOME (Long «Ast» (Short «Word8»))) [Lit (Word8 0w)]];
                                                     Con (SOME (Short «[]»)) []]]]; Con (SOME (Short «[]»)) []]]]];
                                Con (SOME (Short «::»))
                                  [Con NONE
                                     [Con (SOME (Long «Ast» (Short «Pcon»)))
                                        [Con (SOME (Short «Some»))
                                           [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «Ex»)]];
                                         Con (SOME (Short «::»))
                                           [Con (SOME (Long «Ast» (Short «Pvar»))) [Lit (StrLit «ex»)];
                                            Con (SOME (Short «[]»)) []]];
                                      Con (SOME (Long «Ast» (Short «App»)))
                                        [Con (SOME (Long «Ast» (Short «Ffi»))) [Lit (StrLit «scheme_out»)];
                                         Con (SOME (Short «::»))
                                           [Con (SOME (Long «Ast» (Short «Ident»)))
                                              [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «ex»)]];
                                            Con (SOME (Short «::»))
                                              [Con (SOME (Long «Ast» (Short «App»)))
                                                 [Con (SOME (Long «Ast» (Short «Aw8alloc»))) [];
                                                  Con (SOME (Short «::»))
                                                    [Con (SOME (Long «Ast» (Short «Lit»)))
                                                       [Con (SOME (Long «Ast» (Short «Intlit»))) [Lit (IntLit 0)]];
                                                     Con (SOME (Short «::»))
                                                       [Con (SOME (Long «Ast» (Short «Lit»)))
                                                          [Con (SOME (Long «Ast» (Short «Word8»))) [Lit (Word8 0w)]];
                                                        Con (SOME (Short «[]»)) []]]]; Con (SOME (Short «[]»)) []]]]];
                                   Con (SOME (Short «::»))
                                     [Con NONE
                                        [Con (SOME (Long «Ast» (Short «Pcon»)))
                                           [Con (SOME (Short «Some»))
                                              [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «Wrong»)]];
                                            Con (SOME (Short «::»))
                                              [Con (SOME (Long «Ast» (Short «Pany»))) []; Con (SOME (Short «[]»)) []]];
                                         Con (SOME (Long «Ast» (Short «App»)))
                                           [Con (SOME (Long «Ast» (Short «Ffi»))) [Lit (StrLit «scheme_out»)];
                                            Con (SOME (Short «::»))
                                              [Con (SOME (Long «Ast» (Short «Lit»)))
                                                 [Con (SOME (Long «Ast» (Short «Strlit»))) [Lit (StrLit «unspecified»)]];
                                               Con (SOME (Short «::»))
                                                 [Con (SOME (Long «Ast» (Short «App»)))
                                                    [Con (SOME (Long «Ast» (Short «Aw8alloc»))) [];
                                                     Con (SOME (Short «::»))
                                                       [Con (SOME (Long «Ast» (Short «Lit»)))
                                                          [Con (SOME (Long «Ast» (Short «Intlit»))) [Lit (IntLit 0)]];
                                                        Con (SOME (Short «::»))
                                                          [Con (SOME (Long «Ast» (Short «Lit»)))
                                                             [Con (SOME (Long «Ast» (Short «Word8»))) [Lit (Word8 0w)]];
                                                           Con (SOME (Short «[]»)) []]]]; Con (SOME (Short «[]»)) []]]]];
                                      Con (SOME (Short «::»))
                                        [Con NONE
                                           [Con (SOME (Long «Ast» (Short «Pcon»)))
                                              [Con (SOME (Short «Some»))
                                                 [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «PairP»)]];
                                               Con (SOME (Short «::»))
                                                 [Con (SOME (Long «Ast» (Short «Pany»))) []; Con (SOME (Short «[]»)) []]];
                                            Con (SOME (Long «Ast» (Short «App»)))
                                              [Con (SOME (Long «Ast» (Short «Ffi»))) [Lit (StrLit «scheme_out»)];
                                               Con (SOME (Short «::»))
                                                 [Con (SOME (Long «Ast» (Short «Lit»)))
                                                    [Con (SOME (Long «Ast» (Short «Strlit»))) [Lit (StrLit «pair»)]];
                                                  Con (SOME (Short «::»))
                                                    [Con (SOME (Long «Ast» (Short «App»)))
                                                       [Con (SOME (Long «Ast» (Short «Aw8alloc»))) [];
                                                        Con (SOME (Short «::»))
                                                          [Con (SOME (Long «Ast» (Short «Lit»)))
                                                             [Con (SOME (Long «Ast» (Short «Intlit»))) [Lit (IntLit 0)]];
                                                           Con (SOME (Short «::»))
                                                             [Con (SOME (Long «Ast» (Short «Lit»)))
                                                                [Con (SOME (Long «Ast» (Short «Word8»)))
                                                                   [Lit (Word8 0w)]]; Con (SOME (Short «[]»)) []]]];
                                                     Con (SOME (Short «[]»)) []]]]];
                                         Con (SOME (Short «::»))
                                           [Con NONE
                                              [Con (SOME (Long «Ast» (Short «Pcon»)))
                                                 [Con (SOME (Short «Some»))
                                                    [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «Null»)]];
                                                  Con (SOME (Short «[]»)) []];
                                               Con (SOME (Long «Ast» (Short «App»)))
                                                 [Con (SOME (Long «Ast» (Short «Ffi»))) [Lit (StrLit «scheme_out»)];
                                                  Con (SOME (Short «::»))
                                                    [Con (SOME (Long «Ast» (Short «Lit»)))
                                                       [Con (SOME (Long «Ast» (Short «Strlit»))) [Lit (StrLit «null»)]];
                                                     Con (SOME (Short «::»))
                                                       [Con (SOME (Long «Ast» (Short «App»)))
                                                          [Con (SOME (Long «Ast» (Short «Aw8alloc»))) [];
                                                           Con (SOME (Short «::»))
                                                             [Con (SOME (Long «Ast» (Short «Lit»)))
                                                                [Con (SOME (Long «Ast» (Short «Intlit»)))
                                                                   [Lit (IntLit 0)]];
                                                              Con (SOME (Short «::»))
                                                                [Con (SOME (Long «Ast» (Short «Lit»)))
                                                                   [Con (SOME (Long «Ast» (Short «Word8»)))
                                                                      [Lit (Word8 0w)]]; Con (SOME (Short «[]»)) []]]];
                                                        Con (SOME (Short «[]»)) []]]]];
                                            Con (SOME (Short «::»))
                                              [Con NONE
                                                 [Con (SOME (Long «Ast» (Short «Pany»))) [];
                                                  Con (SOME (Long «Ast» (Short «App»)))
                                                    [Con (SOME (Long «Ast» (Short «Ffi»))) [Lit (StrLit «scheme_out»)];
                                                     Con (SOME (Short «::»))
                                                       [Con (SOME (Long «Ast» (Short «Lit»)))
                                                          [Con (SOME (Long «Ast» (Short «Strlit»)))
                                                             [Lit (StrLit «proc»)]];
                                                        Con (SOME (Short «::»))
                                                          [Con (SOME (Long «Ast» (Short «App»)))
                                                             [Con (SOME (Long «Ast» (Short «Aw8alloc»))) [];
                                                              Con (SOME (Short «::»))
                                                                [Con (SOME (Long «Ast» (Short «Lit»)))
                                                                   [Con (SOME (Long «Ast» (Short «Intlit»)))
                                                                      [Lit (IntLit 0)]];
                                                                 Con (SOME (Short «::»))
                                                                   [Con (SOME (Long «Ast» (Short «Lit»)))
                                                                      [Con (SOME (Long «Ast» (Short «Word8»)))
                                                                         [Lit (Word8 0w)]]; Con (SOME (Short «[]»)) []]]];
                                                           Con (SOME (Short «[]»)) []]]]]; Con (SOME (Short «[]»)) []]]]]]]]]]];
                 Con (SOME (Short «[]»)) []]]]]) -/
def codegen_v : semanticPrimitives.v :=
  Closure (merge_env scheme_compilerProg_env_34 init_env) (implode (lit "v1"))
    (Con (some («namespace».Short (implode (lit "Inr"))))
      [App ListAppend
          [App ListAppend
              [App ListAppend
                  [ast.Ident («namespace».Short (implode (lit "scheme_basis_types"))),
                    ast.Ident («namespace».Short (implode (lit "scheme_basis")))],
                Con (some («namespace».Short (implode (lit "::"))))
                  [ast.Ident («namespace».Short (implode (lit "scheme_basis_list"))),
                    Con (some («namespace».Short (implode (lit "::"))))
                      [ast.Ident («namespace».Short (implode (lit "scheme_basis_app"))),
                        Con (some («namespace».Short (implode (lit "[]")))) []]]],
            Con (some («namespace».Short (implode (lit "::"))))
              [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dlet")))))
                  [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Nolocs"))))) [],
                    Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pvar")))))
                      [ast.Lit (StrLit (implode (lit "res")))],
                    App Opapp
                      [ast.Ident («namespace».Short (implode (lit "compile_scheme_prog"))),
                        ast.Ident («namespace».Short (implode (lit "v1")))]],
                Con (some («namespace».Short (implode (lit "::"))))
                  [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dlet")))))
                      [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Nolocs")))))
                          [],
                        Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pany")))))
                          [],
                        Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Mat")))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ident")))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "Ast"))
                                      («namespace».Short (implode (lit "Short")))))
                                  [ast.Lit (StrLit (implode (lit "res")))]],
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
                                              [ast.Lit (StrLit (implode (lit "SNum")))]],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "Ast"))
                                                  («namespace».Short (implode (lit "Pvar")))))
                                              [ast.Lit (StrLit (implode (lit "n")))],
                                            Con (some («namespace».Short (implode (lit "[]")))) []]],
                                    Con
                                      (some
                                        («namespace».Long (implode (lit "Ast"))
                                          («namespace».Short (implode (lit "App")))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "Ast"))
                                              («namespace».Short (implode (lit "Ffi")))))
                                          [ast.Lit (StrLit (implode (lit "scheme_out")))],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "Ast"))
                                                  («namespace».Short (implode (lit "Lit")))))
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "Ast"))
                                                      («namespace».Short (implode (lit "Strlit")))))
                                                  [ast.Lit (StrLit (implode (lit "num")))]],
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "Ast"))
                                                      («namespace».Short (implode (lit "App")))))
                                                  [Con
                                                      (some
                                                        («namespace».Long (implode (lit "Ast"))
                                                          («namespace».Short (implode (lit "Aw8alloc")))))
                                                      [],
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Con
                                                          (some
                                                            («namespace».Long (implode (lit "Ast"))
                                                              («namespace».Short (implode (lit "Lit")))))
                                                          [Con
                                                              (some
                                                                («namespace».Long (implode (lit "Ast"))
                                                                  («namespace».Short (implode (lit "Intlit")))))
                                                              [ast.Lit (IntLit (int_of_num 0))]],
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [Con
                                                              (some
                                                                («namespace».Long (implode (lit "Ast"))
                                                                  («namespace».Short (implode (lit "Lit")))))
                                                              [Con
                                                                  (some
                                                                    («namespace».Long (implode (lit "Ast"))
                                                                      («namespace».Short (implode (lit "Word8")))))
                                                                  [ast.Lit (Word8 (n2w 0))]],
                                                            Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                                Con (some («namespace».Short (implode (lit "[]")))) []]]]],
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
                                                          [ast.Lit (StrLit (implode (lit "True")))]],
                                                    Con (some («namespace».Short (implode (lit "[]")))) []],
                                                Con (some («namespace».Short (implode (lit "[]")))) []]],
                                        Con
                                          (some
                                            («namespace».Long (implode (lit "Ast"))
                                              («namespace».Short (implode (lit "App")))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "Ast"))
                                                  («namespace».Short (implode (lit "Ffi")))))
                                              [ast.Lit (StrLit (implode (lit "scheme_out")))],
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "Ast"))
                                                      («namespace».Short (implode (lit "Lit")))))
                                                  [Con
                                                      (some
                                                        («namespace».Long (implode (lit "Ast"))
                                                          («namespace».Short (implode (lit "Strlit")))))
                                                      [ast.Lit (StrLit (implode (lit "#t")))]],
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Con
                                                      (some
                                                        («namespace».Long (implode (lit "Ast"))
                                                          («namespace».Short (implode (lit "App")))))
                                                      [Con
                                                          (some
                                                            («namespace».Long (implode (lit "Ast"))
                                                              («namespace».Short (implode (lit "Aw8alloc")))))
                                                          [],
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [Con
                                                              (some
                                                                («namespace».Long (implode (lit "Ast"))
                                                                  («namespace».Short (implode (lit "Lit")))))
                                                              [Con
                                                                  (some
                                                                    («namespace».Long (implode (lit "Ast"))
                                                                      («namespace».Short (implode (lit "Intlit")))))
                                                                  [ast.Lit (IntLit (int_of_num 0))]],
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [Con
                                                                  (some
                                                                    («namespace».Long (implode (lit "Ast"))
                                                                      («namespace».Short (implode (lit "Lit")))))
                                                                  [Con
                                                                      (some
                                                                        («namespace».Long (implode (lit "Ast"))
                                                                          («namespace».Short (implode (lit "Word8")))))
                                                                      [ast.Lit (Word8 (n2w 0))]],
                                                                Con (some («namespace».Short (implode (lit "[]"))))
                                                                  []]]],
                                                    Con (some («namespace».Short (implode (lit "[]")))) []]]]],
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
                                            Con
                                              (some
                                                («namespace».Long (implode (lit "Ast"))
                                                  («namespace».Short (implode (lit "App")))))
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "Ast"))
                                                      («namespace».Short (implode (lit "Ffi")))))
                                                  [ast.Lit (StrLit (implode (lit "scheme_out")))],
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Con
                                                      (some
                                                        («namespace».Long (implode (lit "Ast"))
                                                          («namespace».Short (implode (lit "Lit")))))
                                                      [Con
                                                          (some
                                                            («namespace».Long (implode (lit "Ast"))
                                                              («namespace».Short (implode (lit "Strlit")))))
                                                          [ast.Lit (StrLit (implode (lit "#f")))]],
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Con
                                                          (some
                                                            («namespace».Long (implode (lit "Ast"))
                                                              («namespace».Short (implode (lit "App")))))
                                                          [Con
                                                              (some
                                                                («namespace».Long (implode (lit "Ast"))
                                                                  («namespace».Short (implode (lit "Aw8alloc")))))
                                                              [],
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [Con
                                                                  (some
                                                                    («namespace».Long (implode (lit "Ast"))
                                                                      («namespace».Short (implode (lit "Lit")))))
                                                                  [Con
                                                                      (some
                                                                        («namespace».Long (implode (lit "Ast"))
                                                                          («namespace».Short (implode (lit "Intlit")))))
                                                                      [ast.Lit (IntLit (int_of_num 0))]],
                                                                Con (some («namespace».Short (implode (lit "::"))))
                                                                  [Con
                                                                      (some
                                                                        («namespace».Long (implode (lit "Ast"))
                                                                          («namespace».Short (implode (lit "Lit")))))
                                                                      [Con
                                                                          (some
                                                                            («namespace».Long (implode (lit "Ast"))
                                                                              («namespace».Short
                                                                                (implode (lit "Word8")))))
                                                                          [ast.Lit (Word8 (n2w 0))]],
                                                                    Con (some («namespace».Short (implode (lit "[]"))))
                                                                      []]]],
                                                        Con (some («namespace».Short (implode (lit "[]")))) []]]]],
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
                                                          [ast.Lit (StrLit (implode (lit "Ex")))]],
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Con
                                                          (some
                                                            («namespace».Long (implode (lit "Ast"))
                                                              («namespace».Short (implode (lit "Pvar")))))
                                                          [ast.Lit (StrLit (implode (lit "ex")))],
                                                        Con (some («namespace».Short (implode (lit "[]")))) []]],
                                                Con
                                                  (some
                                                    («namespace».Long (implode (lit "Ast"))
                                                      («namespace».Short (implode (lit "App")))))
                                                  [Con
                                                      (some
                                                        («namespace».Long (implode (lit "Ast"))
                                                          («namespace».Short (implode (lit "Ffi")))))
                                                      [ast.Lit (StrLit (implode (lit "scheme_out")))],
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Con
                                                          (some
                                                            («namespace».Long (implode (lit "Ast"))
                                                              («namespace».Short (implode (lit "Ident")))))
                                                          [Con
                                                              (some
                                                                («namespace».Long (implode (lit "Ast"))
                                                                  («namespace».Short (implode (lit "Short")))))
                                                              [ast.Lit (StrLit (implode (lit "ex")))]],
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [Con
                                                              (some
                                                                («namespace».Long (implode (lit "Ast"))
                                                                  («namespace».Short (implode (lit "App")))))
                                                              [Con
                                                                  (some
                                                                    («namespace».Long (implode (lit "Ast"))
                                                                      («namespace».Short (implode (lit "Aw8alloc")))))
                                                                  [],
                                                                Con (some («namespace».Short (implode (lit "::"))))
                                                                  [Con
                                                                      (some
                                                                        («namespace».Long (implode (lit "Ast"))
                                                                          («namespace».Short (implode (lit "Lit")))))
                                                                      [Con
                                                                          (some
                                                                            («namespace».Long (implode (lit "Ast"))
                                                                              («namespace».Short
                                                                                (implode (lit "Intlit")))))
                                                                          [ast.Lit (IntLit (int_of_num 0))]],
                                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                                      [Con
                                                                          (some
                                                                            («namespace».Long (implode (lit "Ast"))
                                                                              («namespace».Short
                                                                                (implode (lit "Lit")))))
                                                                          [Con
                                                                              (some
                                                                                («namespace».Long (implode (lit "Ast"))
                                                                                  («namespace».Short
                                                                                    (implode (lit "Word8")))))
                                                                              [ast.Lit (Word8 (n2w 0))]],
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "[]"))))
                                                                          []]]],
                                                            Con (some («namespace».Short (implode (lit "[]")))) []]]]],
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
                                                              [ast.Lit (StrLit (implode (lit "Wrong")))]],
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [Con
                                                              (some
                                                                («namespace».Long (implode (lit "Ast"))
                                                                  («namespace».Short (implode (lit "Pany")))))
                                                              [],
                                                            Con (some («namespace».Short (implode (lit "[]")))) []]],
                                                    Con
                                                      (some
                                                        («namespace».Long (implode (lit "Ast"))
                                                          («namespace».Short (implode (lit "App")))))
                                                      [Con
                                                          (some
                                                            («namespace».Long (implode (lit "Ast"))
                                                              («namespace».Short (implode (lit "Ffi")))))
                                                          [ast.Lit (StrLit (implode (lit "scheme_out")))],
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [Con
                                                              (some
                                                                («namespace».Long (implode (lit "Ast"))
                                                                  («namespace».Short (implode (lit "Lit")))))
                                                              [Con
                                                                  (some
                                                                    («namespace».Long (implode (lit "Ast"))
                                                                      («namespace».Short (implode (lit "Strlit")))))
                                                                  [ast.Lit (StrLit (implode (lit "unspecified")))]],
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [Con
                                                                  (some
                                                                    («namespace».Long (implode (lit "Ast"))
                                                                      («namespace».Short (implode (lit "App")))))
                                                                  [Con
                                                                      (some
                                                                        («namespace».Long (implode (lit "Ast"))
                                                                          («namespace».Short
                                                                            (implode (lit "Aw8alloc")))))
                                                                      [],
                                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                                      [Con
                                                                          (some
                                                                            («namespace».Long (implode (lit "Ast"))
                                                                              («namespace».Short
                                                                                (implode (lit "Lit")))))
                                                                          [Con
                                                                              (some
                                                                                («namespace».Long (implode (lit "Ast"))
                                                                                  («namespace».Short
                                                                                    (implode (lit "Intlit")))))
                                                                              [ast.Lit (IntLit (int_of_num 0))]],
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "::"))))
                                                                          [Con
                                                                              (some
                                                                                («namespace».Long (implode (lit "Ast"))
                                                                                  («namespace».Short
                                                                                    (implode (lit "Lit")))))
                                                                              [Con
                                                                                  (some
                                                                                    («namespace».Long
                                                                                      (implode (lit "Ast"))
                                                                                      («namespace».Short
                                                                                        (implode (lit "Word8")))))
                                                                                  [ast.Lit (Word8 (n2w 0))]],
                                                                            Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "[]"))))
                                                                              []]]],
                                                                Con (some («namespace».Short (implode (lit "[]"))))
                                                                  []]]]],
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
                                                                  [ast.Lit (StrLit (implode (lit "PairP")))]],
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [Con
                                                                  (some
                                                                    («namespace».Long (implode (lit "Ast"))
                                                                      («namespace».Short (implode (lit "Pany")))))
                                                                  [],
                                                                Con (some («namespace».Short (implode (lit "[]"))))
                                                                  []]],
                                                        Con
                                                          (some
                                                            («namespace».Long (implode (lit "Ast"))
                                                              («namespace».Short (implode (lit "App")))))
                                                          [Con
                                                              (some
                                                                («namespace».Long (implode (lit "Ast"))
                                                                  («namespace».Short (implode (lit "Ffi")))))
                                                              [ast.Lit (StrLit (implode (lit "scheme_out")))],
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [Con
                                                                  (some
                                                                    («namespace».Long (implode (lit "Ast"))
                                                                      («namespace».Short (implode (lit "Lit")))))
                                                                  [Con
                                                                      (some
                                                                        («namespace».Long (implode (lit "Ast"))
                                                                          («namespace».Short (implode (lit "Strlit")))))
                                                                      [ast.Lit (StrLit (implode (lit "pair")))]],
                                                                Con (some («namespace».Short (implode (lit "::"))))
                                                                  [Con
                                                                      (some
                                                                        («namespace».Long (implode (lit "Ast"))
                                                                          («namespace».Short (implode (lit "App")))))
                                                                      [Con
                                                                          (some
                                                                            («namespace».Long (implode (lit "Ast"))
                                                                              («namespace».Short
                                                                                (implode (lit "Aw8alloc")))))
                                                                          [],
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "::"))))
                                                                          [Con
                                                                              (some
                                                                                («namespace».Long (implode (lit "Ast"))
                                                                                  («namespace».Short
                                                                                    (implode (lit "Lit")))))
                                                                              [Con
                                                                                  (some
                                                                                    («namespace».Long
                                                                                      (implode (lit "Ast"))
                                                                                      («namespace».Short
                                                                                        (implode (lit "Intlit")))))
                                                                                  [ast.Lit (IntLit (int_of_num 0))]],
                                                                            Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "::"))))
                                                                              [Con
                                                                                  (some
                                                                                    («namespace».Long
                                                                                      (implode (lit "Ast"))
                                                                                      («namespace».Short
                                                                                        (implode (lit "Lit")))))
                                                                                  [Con
                                                                                      (some
                                                                                        («namespace».Long
                                                                                          (implode (lit "Ast"))
                                                                                          («namespace».Short
                                                                                            (implode (lit "Word8")))))
                                                                                      [ast.Lit (Word8 (n2w 0))]],
                                                                                Con
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "[]"))))
                                                                                  []]]],
                                                                    Con (some («namespace».Short (implode (lit "[]"))))
                                                                      []]]]],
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
                                                                      [ast.Lit (StrLit (implode (lit "Null")))]],
                                                                Con (some («namespace».Short (implode (lit "[]")))) []],
                                                            Con
                                                              (some
                                                                («namespace».Long (implode (lit "Ast"))
                                                                  («namespace».Short (implode (lit "App")))))
                                                              [Con
                                                                  (some
                                                                    («namespace».Long (implode (lit "Ast"))
                                                                      («namespace».Short (implode (lit "Ffi")))))
                                                                  [ast.Lit (StrLit (implode (lit "scheme_out")))],
                                                                Con (some («namespace».Short (implode (lit "::"))))
                                                                  [Con
                                                                      (some
                                                                        («namespace».Long (implode (lit "Ast"))
                                                                          («namespace».Short (implode (lit "Lit")))))
                                                                      [Con
                                                                          (some
                                                                            («namespace».Long (implode (lit "Ast"))
                                                                              («namespace».Short
                                                                                (implode (lit "Strlit")))))
                                                                          [ast.Lit (StrLit (implode (lit "null")))]],
                                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                                      [Con
                                                                          (some
                                                                            («namespace».Long (implode (lit "Ast"))
                                                                              («namespace».Short
                                                                                (implode (lit "App")))))
                                                                          [Con
                                                                              (some
                                                                                («namespace».Long (implode (lit "Ast"))
                                                                                  («namespace».Short
                                                                                    (implode (lit "Aw8alloc")))))
                                                                              [],
                                                                            Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "::"))))
                                                                              [Con
                                                                                  (some
                                                                                    («namespace».Long
                                                                                      (implode (lit "Ast"))
                                                                                      («namespace».Short
                                                                                        (implode (lit "Lit")))))
                                                                                  [Con
                                                                                      (some
                                                                                        («namespace».Long
                                                                                          (implode (lit "Ast"))
                                                                                          («namespace».Short
                                                                                            (implode (lit "Intlit")))))
                                                                                      [ast.Lit
                                                                                          (IntLit (int_of_num 0))]],
                                                                                Con
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "::"))))
                                                                                  [Con
                                                                                      (some
                                                                                        («namespace».Long
                                                                                          (implode (lit "Ast"))
                                                                                          («namespace».Short
                                                                                            (implode (lit "Lit")))))
                                                                                      [Con
                                                                                          (some
                                                                                            («namespace».Long
                                                                                              (implode (lit "Ast"))
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit "Word8")))))
                                                                                          [ast.Lit (Word8 (n2w 0))]],
                                                                                    Con
                                                                                      (some
                                                                                        («namespace».Short
                                                                                          (implode (lit "[]"))))
                                                                                      []]]],
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "[]"))))
                                                                          []]]]],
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
                                                                      («namespace».Short (implode (lit "App")))))
                                                                  [Con
                                                                      (some
                                                                        («namespace».Long (implode (lit "Ast"))
                                                                          («namespace».Short (implode (lit "Ffi")))))
                                                                      [ast.Lit (StrLit (implode (lit "scheme_out")))],
                                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                                      [Con
                                                                          (some
                                                                            («namespace».Long (implode (lit "Ast"))
                                                                              («namespace».Short
                                                                                (implode (lit "Lit")))))
                                                                          [Con
                                                                              (some
                                                                                («namespace».Long (implode (lit "Ast"))
                                                                                  («namespace».Short
                                                                                    (implode (lit "Strlit")))))
                                                                              [ast.Lit
                                                                                  (StrLit (implode (lit "proc")))]],
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "::"))))
                                                                          [Con
                                                                              (some
                                                                                («namespace».Long (implode (lit "Ast"))
                                                                                  («namespace».Short
                                                                                    (implode (lit "App")))))
                                                                              [Con
                                                                                  (some
                                                                                    («namespace».Long
                                                                                      (implode (lit "Ast"))
                                                                                      («namespace».Short
                                                                                        (implode (lit "Aw8alloc")))))
                                                                                  [],
                                                                                Con
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "::"))))
                                                                                  [Con
                                                                                      (some
                                                                                        («namespace».Long
                                                                                          (implode (lit "Ast"))
                                                                                          («namespace».Short
                                                                                            (implode (lit "Lit")))))
                                                                                      [Con
                                                                                          (some
                                                                                            («namespace».Long
                                                                                              (implode (lit "Ast"))
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit "Intlit")))))
                                                                                          [ast.Lit
                                                                                              (IntLit (int_of_num 0))]],
                                                                                    Con
                                                                                      (some
                                                                                        («namespace».Short
                                                                                          (implode (lit "::"))))
                                                                                      [Con
                                                                                          (some
                                                                                            («namespace».Long
                                                                                              (implode (lit "Ast"))
                                                                                              («namespace».Short
                                                                                                (implode (lit "Lit")))))
                                                                                          [Con
                                                                                              (some
                                                                                                («namespace».Long
                                                                                                  (implode (lit "Ast"))
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "Word8")))))
                                                                                              [ast.Lit
                                                                                                  (Word8 (n2w 0))]],
                                                                                        Con
                                                                                          (some
                                                                                            («namespace».Short
                                                                                              (implode (lit "[]"))))
                                                                                          []]]],
                                                                            Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "[]"))))
                                                                              []]]]],
                                                            Con (some («namespace».Short (implode (lit "[]"))))
                                                              []]]]]]]]]]],
                    Con (some («namespace».Short (implode (lit "[]")))) []]]]])

/- HOL4: scheme_compilerProg_env_35 = write «codegen» codegen_v scheme_compilerProg_env_34 -/
def scheme_compilerProg_env_35 : sem_env semanticPrimitives.v :=
  write (implode (lit "codegen")) codegen_v scheme_compilerProg_env_34

/- HOL4: cake_prog_to_string_v =
  Closure (merge_env scheme_compilerProg_env_35 init_env) «v1»
    (App Opapp
       [Var (Long «Sexp» (Short «toString»));
        App Opapp [Var (Long «AstSexp» (Short «from_dec_list»)); Var (Short «v1»)]]) -/
def cake_prog_to_string_v : semanticPrimitives.v :=
  Closure (merge_env scheme_compilerProg_env_35 init_env) (implode (lit "v1"))
    (App Opapp
      [ast.Ident («namespace».Long (implode (lit "Sexp")) («namespace».Short (implode (lit "toString")))),
        App Opapp
          [ast.Ident («namespace».Long (implode (lit "AstSexp")) («namespace».Short (implode (lit "from_dec_list")))),
            ast.Ident («namespace».Short (implode (lit "v1")))]])

/- HOL4: scheme_compilerProg_env_36 = write «cake_prog_to_string» cake_prog_to_string_v scheme_compilerProg_env_35 -/
def scheme_compilerProg_env_36 : sem_env semanticPrimitives.v :=
  write (implode (lit "cake_prog_to_string")) cake_prog_to_string_v scheme_compilerProg_env_35

/- HOL4: cake_for_err_v =
  Closure (merge_env scheme_compilerProg_env_36 init_env) «v2»
    (Let (SOME «v1»)
       (Con (SOME (Long «Ast» (Short «Lit»))) [Con (SOME (Long «Ast» (Short «Strlit»))) [Var (Short «v2»)]])
       (App Opapp [Var (Short «cake_prog_to_string»); App Opapp [Var (Short «cake_print»); Var (Short «v1»)]])) -/
def cake_for_err_v : semanticPrimitives.v :=
  Closure (merge_env scheme_compilerProg_env_36 init_env) (implode (lit "v2"))
    (Let (some (implode (lit "v1")))
      (Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lit")))))
        [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Strlit")))))
            [ast.Ident («namespace».Short (implode (lit "v2")))]])
      (App Opapp
        [ast.Ident («namespace».Short (implode (lit "cake_prog_to_string"))),
          App Opapp
            [ast.Ident («namespace».Short (implode (lit "cake_print"))),
              ast.Ident («namespace».Short (implode (lit "v1")))]]))

/- HOL4: scheme_compilerProg_env_37 = write «cake_for_err» cake_for_err_v scheme_compilerProg_env_36 -/
def scheme_compilerProg_env_37 : sem_env semanticPrimitives.v :=
  write (implode (lit "cake_for_err")) cake_for_err_v scheme_compilerProg_env_36

/- HOL4: compile_v =
  Closure (merge_env scheme_compilerProg_env_37 init_env) «v7»
    (Mat (App Opapp [Var (Short «parse_to_ast»); Var (Short «v7»)])
       [(Pcon (SOME (Short «Inl»)) [Pvar «v1»],
         App Opapp
           [Var (Short «cake_for_err»);
            App Strcat
              [Con (SOME (Short «::»))
                 [Lit (StrLit «PARSE ERROR: »);
                  Con (SOME (Short «::»))
                    [App Implode [Var (Short «v1»)];
                     Con (SOME (Short «::»)) [Lit (StrLit «\n»); Con (SOME (Short «[]»)) []]]]]]);
        (Pcon (SOME (Short «Inr»)) [Pvar «v6»],
         Mat (App Opapp [Var (Short «static_scope_check»); Var (Short «v6»)])
           [(Pcon (SOME (Short «Inl»)) [Pvar «v2»],
             App Opapp
               [Var (Short «cake_for_err»);
                App Strcat
                  [Con (SOME (Short «::»))
                     [Lit (StrLit «TYPE ERROR: »);
                      Con (SOME (Short «::»))
                        [Var (Short «v2»); Con (SOME (Short «::»)) [Lit (StrLit «\n»); Con (SOME (Short «[]»)) []]]]]]);
            (Pcon (SOME (Short «Inr»)) [Pvar «v5»],
             Mat (App Opapp [Var (Short «codegen»); Var (Short «v6»)])
               [(Pcon (SOME (Short «Inl»)) [Pvar «v3»],
                 App Opapp
                   [Var (Short «cake_for_err»);
                    App Strcat
                      [Con (SOME (Short «::»))
                         [Lit (StrLit «CODEGEN ERROR: »);
                          Con (SOME (Short «::»))
                            [Var (Short «v3»); Con (SOME (Short «::»)) [Lit (StrLit «\n»); Con (SOME (Short «[]»)) []]]]]]);
                (Pcon (SOME (Short «Inr»)) [Pvar «v4»],App Opapp [Var (Short «cake_prog_to_string»); Var (Short «v4»)])])])]) -/
def compile_v : semanticPrimitives.v :=
  Closure (merge_env scheme_compilerProg_env_37 init_env) (implode (lit "v7"))
    (Mat
      (App Opapp
        [ast.Ident («namespace».Short (implode (lit "parse_to_ast"))),
          ast.Ident («namespace».Short (implode (lit "v7")))])
      [(Pcon (some («namespace».Short (implode (lit "Inl")))) [Pvar (implode (lit "v1"))],
          App Opapp
            [ast.Ident («namespace».Short (implode (lit "cake_for_err"))),
              App Strcat
                [Con (some («namespace».Short (implode (lit "::"))))
                    [ast.Lit (StrLit (implode (lit "PARSE ERROR: "))),
                      Con (some («namespace».Short (implode (lit "::"))))
                        [App Implode [ast.Ident («namespace».Short (implode (lit "v1")))],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [ast.Lit (StrLit (implode (lit "\n"))),
                              Con (some («namespace».Short (implode (lit "[]")))) []]]]]]),
        (Pcon (some («namespace».Short (implode (lit "Inr")))) [Pvar (implode (lit "v6"))],
          Mat
            (App Opapp
              [ast.Ident («namespace».Short (implode (lit "static_scope_check"))),
                ast.Ident («namespace».Short (implode (lit "v6")))])
            [(Pcon (some («namespace».Short (implode (lit "Inl")))) [Pvar (implode (lit "v2"))],
                App Opapp
                  [ast.Ident («namespace».Short (implode (lit "cake_for_err"))),
                    App Strcat
                      [Con (some («namespace».Short (implode (lit "::"))))
                          [ast.Lit (StrLit (implode (lit "TYPE ERROR: "))),
                            Con (some («namespace».Short (implode (lit "::"))))
                              [ast.Ident («namespace».Short (implode (lit "v2"))),
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [ast.Lit (StrLit (implode (lit "\n"))),
                                    Con (some («namespace».Short (implode (lit "[]")))) []]]]]]),
              (Pcon (some («namespace».Short (implode (lit "Inr")))) [Pvar (implode (lit "v5"))],
                Mat
                  (App Opapp
                    [ast.Ident («namespace».Short (implode (lit "codegen"))),
                      ast.Ident («namespace».Short (implode (lit "v6")))])
                  [(Pcon (some («namespace».Short (implode (lit "Inl")))) [Pvar (implode (lit "v3"))],
                      App Opapp
                        [ast.Ident («namespace».Short (implode (lit "cake_for_err"))),
                          App Strcat
                            [Con (some («namespace».Short (implode (lit "::"))))
                                [ast.Lit (StrLit (implode (lit "CODEGEN ERROR: "))),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [ast.Ident («namespace».Short (implode (lit "v3"))),
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [ast.Lit (StrLit (implode (lit "\n"))),
                                          Con (some («namespace».Short (implode (lit "[]")))) []]]]]]),
                    (Pcon (some («namespace».Short (implode (lit "Inr")))) [Pvar (implode (lit "v4"))],
                      App Opapp
                        [ast.Ident («namespace».Short (implode (lit "cake_prog_to_string"))),
                          ast.Ident («namespace».Short (implode (lit "v4")))])])])])

/- HOL4: scheme_compilerProg_env_38 = write «compile» compile_v scheme_compilerProg_env_37 -/
def scheme_compilerProg_env_38 : sem_env semanticPrimitives.v :=
  write (implode (lit "compile")) compile_v scheme_compilerProg_env_37

/- HOL4: main_function_v =
  Closure (merge_env scheme_compilerProg_env_38 init_env) «v1»
    (App Opapp [Var (Short «compile»); App Explode [Var (Short «v1»)]]) -/
def main_function_v : semanticPrimitives.v :=
  Closure (merge_env scheme_compilerProg_env_38 init_env) (implode (lit "v1"))
    (App Opapp
      [ast.Ident («namespace».Short (implode (lit "compile"))),
        App Explode [ast.Ident («namespace».Short (implode (lit "v1")))]])

/- HOL4: (∀x_2_x1_1_ x_1_x1_2_ v.
     SCHEME_VALUES_V_TYPE (Pair x_2_x1_1_ x_1_x1_2_) v ⇔
     ∃v5_1 v5_2.
       v = Conv (SOME (TypeStamp «Pair» 42 0)) [v5_1; v5_2] ∧ SCHEME_VALUES_V_TYPE x_2_x1_1_ v5_1 ∧
       SCHEME_VALUES_V_TYPE x_1_x1_2_ v5_2) ∧
  (∀x_3_x2_1_ v.
     SCHEME_VALUES_V_TYPE (Num x_3_x2_1_) v ⇔
     ∃v4_1. v = Conv (SOME (TypeStamp «Num_1» 42 1)) [v4_1] ∧ INT x_3_x2_1_ v4_1) ∧
  (∀x_4_x3_1_ v.
     SCHEME_VALUES_V_TYPE (Bool x_4_x3_1_) v ⇔
     ∃v3_1. v = Conv (SOME (TypeStamp «Bool_1» 42 2)) [v3_1] ∧ BOOL x_4_x3_1_ v3_1) ∧
  (∀x_5_x4_1_ v.
     SCHEME_VALUES_V_TYPE (Word x_5_x4_1_) v ⇔
     ∃v2_1. v = Conv (SOME (TypeStamp «Word_1» 42 3)) [v2_1] ∧ LIST_TYPE CHAR x_5_x4_1_ v2_1) ∧
  ∀v. SCHEME_VALUES_V_TYPE Nil v ⇔ v = Conv (SOME (TypeStamp «Nil_1» 42 4)) [] -/
def SCHEME_VALUES_V_TYPE : scheme_values.v → semanticPrimitives.v → Prop
  | scheme_values.v.Pair x_2_x1_1_ x_1_x1_2_, v =>
    ∃ v5_1 v5_2,
      v = Conv (some (TypeStamp (implode (lit "Pair")) 42 0)) [v5_1, v5_2] ∧
        SCHEME_VALUES_V_TYPE x_2_x1_1_ v5_1 ∧ SCHEME_VALUES_V_TYPE x_1_x1_2_ v5_2
  | scheme_values.v.Num x_3_x2_1_, v =>
    ∃ v4_1, v = Conv (some (TypeStamp (implode (lit "Num_1")) 42 1)) [v4_1] ∧ INT x_3_x2_1_ v4_1
  | scheme_values.v.Bool x_4_x3_1_, v =>
    ∃ v3_1, v = Conv (some (TypeStamp (implode (lit "Bool_1")) 42 2)) [v3_1] ∧ ml_translator.BOOL x_4_x3_1_ v3_1
  | scheme_values.v.Word x_5_x4_1_, v =>
    ∃ v2_1, v = Conv (some (TypeStamp (implode (lit "Word_1")) 42 3)) [v2_1] ∧ LIST_TYPE CHAR x_5_x4_1_ v2_1
  | scheme_values.v.Nil, v => v = Conv (some (TypeStamp (implode (lit "Nil_1")) 42 4)) []

/- HOL4: (∀v. SCHEME_PARSING_TOKEN_TYPE OPEN v ⇔ v = Conv (SOME (TypeStamp «Open» 41 0)) []) ∧
  (∀v. SCHEME_PARSING_TOKEN_TYPE CLOSE v ⇔ v = Conv (SOME (TypeStamp «Close» 41 1)) []) ∧
  (∀v. SCHEME_PARSING_TOKEN_TYPE DOT v ⇔ v = Conv (SOME (TypeStamp «Dot» 41 2)) []) ∧
  (∀x_1_x4_1_ v.
     SCHEME_PARSING_TOKEN_TYPE (NUM x_1_x4_1_) v ⇔
     ∃v7_1. v = Conv (SOME (TypeStamp «Num» 41 3)) [v7_1] ∧ NUM x_1_x4_1_ v7_1) ∧
  (∀x_2_x5_1_ v.
     SCHEME_PARSING_TOKEN_TYPE (QUOTE x_2_x5_1_) v ⇔
     ∃v6_1. v = Conv (SOME (TypeStamp «Quote» 41 4)) [v6_1] ∧ NUM x_2_x5_1_ v6_1) ∧
  (∀v. SCHEME_PARSING_TOKEN_TYPE PLUS v ⇔ v = Conv (SOME (TypeStamp «Plus» 41 5)) []) ∧
  (∀v. SCHEME_PARSING_TOKEN_TYPE MINUS v ⇔ v = Conv (SOME (TypeStamp «Minus» 41 6)) []) ∧
  (∀v. SCHEME_PARSING_TOKEN_TYPE TIMES v ⇔ v = Conv (SOME (TypeStamp «Times» 41 7)) []) ∧
  (∀x_3_x9_1_ v.
     SCHEME_PARSING_TOKEN_TYPE (BOOL x_3_x9_1_) v ⇔
     ∃v2_1. v = Conv (SOME (TypeStamp «Bool» 41 8)) [v2_1] ∧ BOOL x_3_x9_1_ v2_1) ∧
  ∀x_4_x10_1_ v.
    SCHEME_PARSING_TOKEN_TYPE (WORD x_4_x10_1_) v ⇔
    ∃v1_1. v = Conv (SOME (TypeStamp «Word» 41 9)) [v1_1] ∧ LIST_TYPE CHAR x_4_x10_1_ v1_1 -/
def SCHEME_PARSING_TOKEN_TYPE : token → semanticPrimitives.v → Prop
  | token.OPEN, v => v = Conv (some (TypeStamp (implode (lit "Open")) 41 0)) []
  | token.CLOSE, v => v = Conv (some (TypeStamp (implode (lit "Close")) 41 1)) []
  | token.DOT, v => v = Conv (some (TypeStamp (implode (lit "Dot")) 41 2)) []
  | token.NUM x_1_x4_1_, v =>
    ∃ v7_1, v = Conv (some (TypeStamp (implode (lit "Num")) 41 3)) [v7_1] ∧ ml_translator.NUM x_1_x4_1_ v7_1
  | token.QUOTE x_2_x5_1_, v =>
    ∃ v6_1, v = Conv (some (TypeStamp (implode (lit "Quote")) 41 4)) [v6_1] ∧ ml_translator.NUM x_2_x5_1_ v6_1
  | token.PLUS, v => v = Conv (some (TypeStamp (implode (lit "Plus")) 41 5)) []
  | token.MINUS, v => v = Conv (some (TypeStamp (implode (lit "Minus")) 41 6)) []
  | token.TIMES, v => v = Conv (some (TypeStamp (implode (lit "Times")) 41 7)) []
  | token.BOOL x_3_x9_1_, v =>
    ∃ v2_1, v = Conv (some (TypeStamp (implode (lit "Bool")) 41 8)) [v2_1] ∧ ml_translator.BOOL x_3_x9_1_ v2_1
  | token.WORD x_4_x10_1_, v =>
    ∃ v1_1, v = Conv (some (TypeStamp (implode (lit "Word")) 41 9)) [v1_1] ∧ LIST_TYPE CHAR x_4_x10_1_ v1_1

/- HOL4: (∀v. SCHEME_AST_PRIM_TYPE SAdd v ⇔ v = Conv (SOME (TypeStamp «Sadd» 43 0)) []) ∧
  (∀v. SCHEME_AST_PRIM_TYPE SMul v ⇔ v = Conv (SOME (TypeStamp «Smul» 43 1)) []) ∧
  (∀v. SCHEME_AST_PRIM_TYPE SMinus v ⇔ v = Conv (SOME (TypeStamp «Sminus» 43 2)) []) ∧
  (∀v. SCHEME_AST_PRIM_TYPE SEqv v ⇔ v = Conv (SOME (TypeStamp «Seqv» 43 3)) []) ∧
  (∀v. SCHEME_AST_PRIM_TYPE CallCC v ⇔ v = Conv (SOME (TypeStamp «Callcc» 43 4)) []) ∧
  (∀v. SCHEME_AST_PRIM_TYPE Cons v ⇔ v = Conv (SOME (TypeStamp «Cons» 43 5)) []) ∧
  (∀v. SCHEME_AST_PRIM_TYPE Car v ⇔ v = Conv (SOME (TypeStamp «Car» 43 6)) []) ∧
  (∀v. SCHEME_AST_PRIM_TYPE Cdr v ⇔ v = Conv (SOME (TypeStamp «Cdr» 43 7)) []) ∧
  (∀v. SCHEME_AST_PRIM_TYPE IsNull v ⇔ v = Conv (SOME (TypeStamp «Isnull» 43 8)) []) ∧
  ∀v. SCHEME_AST_PRIM_TYPE IsPair v ⇔ v = Conv (SOME (TypeStamp «Ispair» 43 9)) [] -/
def SCHEME_AST_PRIM_TYPE : prim → semanticPrimitives.v → Prop
  | prim.SAdd, v => v = Conv (some (TypeStamp (implode (lit "Sadd")) 43 0)) []
  | prim.SMul, v => v = Conv (some (TypeStamp (implode (lit "Smul")) 43 1)) []
  | prim.SMinus, v => v = Conv (some (TypeStamp (implode (lit "Sminus")) 43 2)) []
  | prim.SEqv, v => v = Conv (some (TypeStamp (implode (lit "Seqv")) 43 3)) []
  | prim.CallCC, v => v = Conv (some (TypeStamp (implode (lit "Callcc")) 43 4)) []
  | prim.Cons, v => v = Conv (some (TypeStamp (implode (lit "Cons")) 43 5)) []
  | prim.Car, v => v = Conv (some (TypeStamp (implode (lit "Car")) 43 6)) []
  | prim.Cdr, v => v = Conv (some (TypeStamp (implode (lit "Cdr")) 43 7)) []
  | prim.IsNull, v => v = Conv (some (TypeStamp (implode (lit "Isnull")) 43 8)) []
  | prim.IsPair, v => v = Conv (some (TypeStamp (implode (lit "Ispair")) 43 9)) []

/- HOL4: (∀x_1_x1_1_ v.
     SCHEME_AST_LIT_TYPE (LitPrim x_1_x1_1_) v ⇔
     ∃v4_1. v = Conv (SOME (TypeStamp «Litprim» 44 0)) [v4_1] ∧ SCHEME_AST_PRIM_TYPE x_1_x1_1_ v4_1) ∧
  (∀x_2_x2_1_ v.
     SCHEME_AST_LIT_TYPE (LitNum x_2_x2_1_) v ⇔
     ∃v3_1. v = Conv (SOME (TypeStamp «Litnum» 44 1)) [v3_1] ∧ INT x_2_x2_1_ v3_1) ∧
  (∀x_3_x3_1_ v.
     SCHEME_AST_LIT_TYPE (LitBool x_3_x3_1_) v ⇔
     ∃v2_1. v = Conv (SOME (TypeStamp «Litbool» 44 2)) [v2_1] ∧ BOOL x_3_x3_1_ v2_1) ∧
  ∀v. SCHEME_AST_LIT_TYPE LitNull v ⇔ v = Conv (SOME (TypeStamp «Litnull» 44 3)) [] -/
def SCHEME_AST_LIT_TYPE : scheme_ast.lit → semanticPrimitives.v → Prop
  | scheme_ast.lit.LitPrim x_1_x1_1_, v =>
    ∃ v4_1, v = Conv (some (TypeStamp (implode (lit "Litprim")) 44 0)) [v4_1] ∧ SCHEME_AST_PRIM_TYPE x_1_x1_1_ v4_1
  | scheme_ast.lit.LitNum x_2_x2_1_, v =>
    ∃ v3_1, v = Conv (some (TypeStamp (implode (lit "Litnum")) 44 1)) [v3_1] ∧ INT x_2_x2_1_ v3_1
  | scheme_ast.lit.LitBool x_3_x3_1_, v =>
    ∃ v2_1, v = Conv (some (TypeStamp (implode (lit "Litbool")) 44 2)) [v2_1] ∧ ml_translator.BOOL x_3_x3_1_ v2_1
  | scheme_ast.lit.LitNull, v => v = Conv (some (TypeStamp (implode (lit "Litnull")) 44 3)) []

/- HOL4: (∀x_2_x1_1_ x_1_x1_2_ v.
     SCHEME_AST_EXP_TYPE (Apply x_2_x1_1_ x_1_x1_2_) v ⇔
     ∃v9_1 v9_2.
       v = Conv (SOME (TypeStamp «Apply» 45 0)) [v9_1; v9_2] ∧ SCHEME_AST_EXP_TYPE x_2_x1_1_ v9_1 ∧
       LIST_TYPE SCHEME_AST_EXP_TYPE x_1_x1_2_ v9_2) ∧
  (∀x_3_x2_1_ v.
     SCHEME_AST_EXP_TYPE (Lit x_3_x2_1_) v ⇔
     ∃v8_1. v = Conv (SOME (TypeStamp «Lit» 45 1)) [v8_1] ∧ SCHEME_AST_LIT_TYPE x_3_x2_1_ v8_1) ∧
  (∀x_6_x3_1_ x_5_x3_2_ x_4_x3_3_ v.
     SCHEME_AST_EXP_TYPE (Cond x_6_x3_1_ x_5_x3_2_ x_4_x3_3_) v ⇔
     ∃v7_1 v7_2 v7_3.
       v = Conv (SOME (TypeStamp «Cond» 45 2)) [v7_1; v7_2; v7_3] ∧ SCHEME_AST_EXP_TYPE x_6_x3_1_ v7_1 ∧
       SCHEME_AST_EXP_TYPE x_5_x3_2_ v7_2 ∧ SCHEME_AST_EXP_TYPE x_4_x3_3_ v7_3) ∧
  (∀x_7_x4_1_ v.
     SCHEME_AST_EXP_TYPE (Ident x_7_x4_1_) v ⇔
     ∃v6_1. v = Conv (SOME (TypeStamp «Ident» 45 3)) [v6_1] ∧ STRING_TYPE x_7_x4_1_ v6_1) ∧
  (∀x_9_x5_2_ x_8_x5_3_ x_10_x5_1_ v.
     SCHEME_AST_EXP_TYPE (Lambda x_10_x5_1_ x_9_x5_2_ x_8_x5_3_) v ⇔
     ∃v5_1 v5_2 v5_3.
       v = Conv (SOME (TypeStamp «Lambda» 45 4)) [v5_1; v5_2; v5_3] ∧ LIST_TYPE STRING_TYPE x_10_x5_1_ v5_1 ∧
       OPTION_TYPE STRING_TYPE x_9_x5_2_ v5_2 ∧ SCHEME_AST_EXP_TYPE x_8_x5_3_ v5_3) ∧
  (∀x_12_x6_1_ x_11_x6_2_ v.
     SCHEME_AST_EXP_TYPE (Begin x_12_x6_1_ x_11_x6_2_) v ⇔
     ∃v4_1 v4_2.
       v = Conv (SOME (TypeStamp «Begin» 45 5)) [v4_1; v4_2] ∧ LIST_TYPE SCHEME_AST_EXP_TYPE x_12_x6_1_ v4_1 ∧
       SCHEME_AST_EXP_TYPE x_11_x6_2_ v4_2) ∧
  (∀x_14_x7_1_ x_13_x7_2_ v.
     SCHEME_AST_EXP_TYPE (Set x_14_x7_1_ x_13_x7_2_) v ⇔
     ∃v3_1 v3_2.
       v = Conv (SOME (TypeStamp «Set» 45 6)) [v3_1; v3_2] ∧ STRING_TYPE x_14_x7_1_ v3_1 ∧
       SCHEME_AST_EXP_TYPE x_13_x7_2_ v3_2) ∧
  (∀x_16_x8_1_ x_15_x8_2_ v.
     SCHEME_AST_EXP_TYPE (Letrec x_16_x8_1_ x_15_x8_2_) v ⇔
     ∃v2_1 v2_2.
       v = Conv (SOME (TypeStamp «Letrec» 45 7)) [v2_1; v2_2] ∧
       LIST_TYPE (PAIR_TYPE STRING_TYPE SCHEME_AST_EXP_TYPE) x_16_x8_1_ v2_1 ∧ SCHEME_AST_EXP_TYPE x_15_x8_2_ v2_2) ∧
  ∀x_18_x9_1_ x_17_x9_2_ v.
    SCHEME_AST_EXP_TYPE (Letrecstar x_18_x9_1_ x_17_x9_2_) v ⇔
    ∃v1_1 v1_2.
      v = Conv (SOME (TypeStamp «Letrecstar» 45 8)) [v1_1; v1_2] ∧
      LIST_TYPE (PAIR_TYPE STRING_TYPE SCHEME_AST_EXP_TYPE) x_18_x9_1_ v1_1 ∧ SCHEME_AST_EXP_TYPE x_17_x9_2_ v1_2 -/
def SCHEME_AST_EXP_TYPE : scheme_ast.exp → semanticPrimitives.v → Prop
  | scheme_ast.exp.Apply x_2_x1_1_ x_1_x1_2_, v =>
    ∃ v9_1 v9_2,
      v = Conv (some (TypeStamp (implode (lit "Apply")) 45 0)) [v9_1, v9_2] ∧
        SCHEME_AST_EXP_TYPE x_2_x1_1_ v9_1 ∧ LIST_TYPE SCHEME_AST_EXP_TYPE x_1_x1_2_ v9_2
  | scheme_ast.exp.Lit x_3_x2_1_, v =>
    ∃ v8_1, v = Conv (some (TypeStamp (implode (lit "Lit")) 45 1)) [v8_1] ∧ SCHEME_AST_LIT_TYPE x_3_x2_1_ v8_1
  | scheme_ast.exp.Cond x_6_x3_1_ x_5_x3_2_ x_4_x3_3_, v =>
    ∃ v7_1 v7_2 v7_3,
      v = Conv (some (TypeStamp (implode (lit "Cond")) 45 2)) [v7_1, v7_2, v7_3] ∧
        SCHEME_AST_EXP_TYPE x_6_x3_1_ v7_1 ∧ SCHEME_AST_EXP_TYPE x_5_x3_2_ v7_2 ∧ SCHEME_AST_EXP_TYPE x_4_x3_3_ v7_3
  | scheme_ast.exp.Ident x_7_x4_1_, v =>
    ∃ v6_1, v = Conv (some (TypeStamp (implode (lit "Ident")) 45 3)) [v6_1] ∧ STRING_TYPE x_7_x4_1_ v6_1
  | scheme_ast.exp.Lambda x_10_x5_1_ x_9_x5_2_ x_8_x5_3_, v =>
    ∃ v5_1 v5_2 v5_3,
      v = Conv (some (TypeStamp (implode (lit "Lambda")) 45 4)) [v5_1, v5_2, v5_3] ∧
        LIST_TYPE STRING_TYPE x_10_x5_1_ v5_1 ∧
          OPTION_TYPE STRING_TYPE x_9_x5_2_ v5_2 ∧ SCHEME_AST_EXP_TYPE x_8_x5_3_ v5_3
  | scheme_ast.exp.Begin x_12_x6_1_ x_11_x6_2_, v =>
    ∃ v4_1 v4_2,
      v = Conv (some (TypeStamp (implode (lit "Begin")) 45 5)) [v4_1, v4_2] ∧
        LIST_TYPE SCHEME_AST_EXP_TYPE x_12_x6_1_ v4_1 ∧ SCHEME_AST_EXP_TYPE x_11_x6_2_ v4_2
  | scheme_ast.exp.Set x_14_x7_1_ x_13_x7_2_, v =>
    ∃ v3_1 v3_2,
      v = Conv (some (TypeStamp (implode (lit "Set")) 45 6)) [v3_1, v3_2] ∧
        STRING_TYPE x_14_x7_1_ v3_1 ∧ SCHEME_AST_EXP_TYPE x_13_x7_2_ v3_2
  | scheme_ast.exp.Letrec x_16_x8_1_ x_15_x8_2_, v =>
    ∃ v2_1 v2_2,
      v = Conv (some (TypeStamp (implode (lit "Letrec")) 45 7)) [v2_1, v2_2] ∧
        LIST_TYPE (PAIR_TYPE STRING_TYPE SCHEME_AST_EXP_TYPE) x_16_x8_1_ v2_1 ∧ SCHEME_AST_EXP_TYPE x_15_x8_2_ v2_2
  | scheme_ast.exp.Letrecstar x_18_x9_1_ x_17_x9_2_, v =>
    ∃ v1_1 v1_2,
      v = Conv (some (TypeStamp (implode (lit "Letrecstar")) 45 8)) [v1_1, v1_2] ∧
        LIST_TYPE (PAIR_TYPE STRING_TYPE SCHEME_AST_EXP_TYPE) x_18_x9_1_ v1_1 ∧ SCHEME_AST_EXP_TYPE x_17_x9_2_ v1_2

/- HOL4: ∀a0.
    read_word_side a0 ⇔
    (∃x2_cs_ x1_c_. a0 = STRING x1_c_ x2_cs_) ∧
    ∀x4_v5_ x3_v4_. (a0 = "" ⇒ F) ∧ (a0 = STRING x4_v5_ x3_v4_ ⇒ ¬delimits_next x3_v4_ ⇒ T ∧ read_word_side x3_v4_) -/
def read_word_side (a0 : List char) : Prop :=
  (∃ x2_cs_ x1_c_, a0 = x1_c_ :: x2_cs_) ∧
    ∀ (x4_v5_ : char) (x3_v4_ : List char),
      (a0 = [] → False) ∧ (a0 = x4_v5_ :: x3_v4_ → ¬delimits_next x3_v4_ → True ∧ read_word_side x3_v4_)

/- HOL4: ∀a0 a1 a2 a3 a4 a5.
    read_num_side a0 a1 a2 a3 a4 a5 ⇔
    (∃x2_cs_ x1_c_. a5 = STRING x1_c_ x2_cs_) ∧
    ∀x4_v3_ x3_v2_.
      (a5 = "" ⇒ F) ∧
      (a5 = STRING x4_v3_ x3_v2_ ⇒
       ORD a0 ≤ ORD x4_v3_ ∧ ORD x4_v3_ ≤ ORD a1 ⇒
       (¬delimits_next x3_v2_ ⇒ T ∧ read_num_side a0 a1 a2 a3 (a2 * a4 + (ORD x4_v3_ − a3)) x3_v2_) ∧ a3 ≤ ORD x4_v3_) -/
def read_num_side (a0 : char) (a1 : char) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : List char) : Prop :=
  (∃ x2_cs_ x1_c_, a5 = x1_c_ :: x2_cs_) ∧
    ∀ (x4_v3_ : char) (x3_v2_ : List char),
      (a5 = [] → False) ∧
        (a5 = x4_v3_ :: x3_v2_ →
          ORD a0 ≤ ORD x4_v3_ ∧ ORD x4_v3_ ≤ ORD a1 →
            (¬delimits_next x3_v2_ → True ∧ read_num_side a0 a1 a2 a3 (a2 * a4 + (ORD x4_v3_ - a3)) x3_v2_) ∧
              a3 ≤ ORD x4_v3_)

/- HOL4: (∀a0.
     cons_ast_side a0 ⇔
     ∀x92_v235_ x91_v234_.
       a0 = Pair x92_v235_ x91_v234_ ⇒
       ∀x90_v233_.
         pair_to_list x91_v234_ = SOME x90_v233_ ⇒
         ∀x89_v6_ x88_v5_ x87_v11_ x86_v16_ x85_v228_.
           (x92_v235_ = Pair x89_v6_ x88_v5_ ⇒
            ∀x1_v4_.
              (T ∧ cons_ast_side (Pair x89_v6_ x88_v5_)) ∧
              (cons_ast (Pair x89_v6_ x88_v5_) = INR x1_v4_ ⇒ T ∧ cons_ast_list_side x90_v233_)) ∧
           (x92_v235_ = Num x87_v11_ ⇒
            ∀x2_v10_.
              (T ∧ cons_ast_side (Num x87_v11_)) ∧
              (cons_ast (Num x87_v11_) = INR x2_v10_ ⇒ T ∧ cons_ast_list_side x90_v233_)) ∧
           (x92_v235_ = Bool x86_v16_ ⇒
            ∀x3_v15_.
              (T ∧ cons_ast_side (Bool x86_v16_)) ∧
              (cons_ast (Bool x86_v16_) = INR x3_v15_ ⇒ T ∧ cons_ast_list_side x90_v233_)) ∧
           (x92_v235_ = Word x85_v228_ ⇒
            ∀x83_v227_ x82_v226_.
              (x85_v228_ = "" ⇒
               ∀x4_v20_.
                 (T ∧ cons_ast_side (Word "")) ∧ (cons_ast (Word "") = INR x4_v20_ ⇒ T ∧ cons_ast_list_side x90_v233_)) ∧
              (x85_v228_ = STRING x83_v227_ x82_v226_ ⇒
               ∀x81_v225_ x80_v224_.
                 (x82_v226_ = "" ⇒
                  ∀x5_v24_.
                    (T ∧ cons_ast_side (Word (STRING x83_v227_ ""))) ∧
                    (cons_ast (Word (STRING x83_v227_ "")) = INR x5_v24_ ⇒ T ∧ cons_ast_list_side x90_v233_)) ∧
                 (x82_v226_ = STRING x81_v225_ x80_v224_ ⇒
                  ∀x79_v223_ x78_v222_.
                    (x80_v224_ = "" ⇒
                     (x81_v225_ = #"f" ⇒
                      (x83_v227_ = #"i" ⇒
                       ∀x13_v38_ x12_v37_.
                         x90_v233_ = x13_v38_::x12_v37_ ⇒
                         ∀x11_v36_ x10_v35_.
                           x12_v37_ = x11_v36_::x10_v35_ ⇒
                           ∀x9_v34_ x8_v33_.
                             x10_v35_ = x9_v34_::x8_v33_ ⇒
                             x8_v33_ = [] ⇒
                             ∀x7_v30_.
                               (T ∧ cons_ast_side x13_v38_) ∧
                               (cons_ast x13_v38_ = INR x7_v30_ ⇒
                                ∀x6_v29_.
                                  (T ∧ cons_ast_side x11_v36_) ∧
                                  (cons_ast x11_v36_ = INR x6_v29_ ⇒ T ∧ cons_ast_side x9_v34_))) ∧
                      (x83_v227_ ≠ #"i" ⇒
                       ∀x14_v42_.
                         (T ∧ cons_ast_side (Word (STRING x83_v227_ "f"))) ∧
                         (cons_ast (Word (STRING x83_v227_ "f")) = INR x14_v42_ ⇒ T ∧ cons_ast_list_side x90_v233_))) ∧
                     (x81_v225_ ≠ #"f" ⇒
                      ∀x15_v46_.
                        (T ∧ cons_ast_side (Word (STRING x83_v227_ (STRING x81_v225_ "")))) ∧
                        (cons_ast (Word (STRING x83_v227_ (STRING x81_v225_ ""))) = INR x15_v46_ ⇒
                         T ∧ cons_ast_list_side x90_v233_))) ∧
                    (x80_v224_ = STRING x79_v223_ x78_v222_ ⇒
                     ∀x77_v221_ x76_v220_.
                       (x78_v222_ = "" ⇒
                        ∀x16_v50_.
                          (T ∧ cons_ast_side (Word (STRING x83_v227_ (STRING x81_v225_ (STRING x79_v223_ ""))))) ∧
                          (cons_ast (Word (STRING x83_v227_ (STRING x81_v225_ (STRING x79_v223_ "")))) = INR x16_v50_ ⇒
                           T ∧ cons_ast_list_side x90_v233_)) ∧
                       (x78_v222_ = STRING x77_v221_ x76_v220_ ⇒
                        ∀x75_v219_ x74_v218_.
                          (x76_v220_ = "" ⇒
                           (x77_v221_ = #"!" ⇒
                            (x79_v223_ = #"t" ⇒
                             (x81_v225_ = #"e" ⇒
                              (x83_v227_ = #"s" ⇒
                               ∀x21_v63_ x20_v62_.
                                 x90_v233_ = x21_v63_::x20_v62_ ⇒
                                 ∀x19_v61_.
                                   x21_v63_ = Word x19_v61_ ⇒
                                   ∀x18_v60_ x17_v59_.
                                     x20_v62_ = x18_v60_::x17_v59_ ⇒ x17_v59_ = [] ⇒ T ∧ cons_ast_side x18_v60_) ∧
                              (x83_v227_ ≠ #"s" ⇒
                               ∀x22_v67_.
                                 (T ∧ cons_ast_side (Word (STRING x83_v227_ "et!"))) ∧
                                 (cons_ast (Word (STRING x83_v227_ "et!")) = INR x22_v67_ ⇒
                                  T ∧ cons_ast_list_side x90_v233_))) ∧
                             (x81_v225_ ≠ #"e" ⇒
                              ∀x23_v71_.
                                (T ∧ cons_ast_side (Word (STRING x83_v227_ (STRING x81_v225_ "t!")))) ∧
                                (cons_ast (Word (STRING x83_v227_ (STRING x81_v225_ "t!"))) = INR x23_v71_ ⇒
                                 T ∧ cons_ast_list_side x90_v233_))) ∧
                            (x79_v223_ ≠ #"t" ⇒
                             ∀x24_v75_.
                               (T ∧ cons_ast_side (Word (STRING x83_v227_ (STRING x81_v225_ (STRING x79_v223_ "!"))))) ∧
                               (cons_ast (Word (STRING x83_v227_ (STRING x81_v225_ (STRING x79_v223_ "!")))) =
                                INR x24_v75_ ⇒
                                T ∧ cons_ast_list_side x90_v233_))) ∧
                           (x77_v221_ ≠ #"!" ⇒
                            ∀x25_v79_.
                              (T ∧
                               cons_ast_side
                                 (Word (STRING x83_v227_ (STRING x81_v225_ (STRING x79_v223_ (STRING x77_v221_ "")))))) ∧
                              (cons_ast
                                 (Word (STRING x83_v227_ (STRING x81_v225_ (STRING x79_v223_ (STRING x77_v221_ ""))))) =
                               INR x25_v79_ ⇒
                               T ∧ cons_ast_list_side x90_v233_))) ∧
                          (x76_v220_ = STRING x75_v219_ x74_v218_ ⇒
                           ∀x73_v217_ x72_v216_.
                             (x74_v218_ = "" ⇒
                              (x75_v219_ = #"n" ⇒
                               (x77_v221_ = #"i" ⇒
                                (x79_v223_ = #"g" ⇒
                                 (x81_v225_ = #"e" ⇒
                                  (x83_v227_ = #"b" ⇒
                                   ¬NULL x90_v233_ ⇒
                                   ∀x26_v83_.
                                     (T ∧ cons_ast_list_side (FRONT x90_v233_)) ∧
                                     (cons_ast_list (FRONT x90_v233_) = INR x26_v83_ ⇒
                                      (T ∧ x90_v233_ ≠ []) ∧ cons_ast_side (LAST x90_v233_))) ∧
                                  (x83_v227_ ≠ #"b" ⇒
                                   ∀x27_v87_.
                                     (T ∧ cons_ast_side (Word (STRING x83_v227_ "egin"))) ∧
                                     (cons_ast (Word (STRING x83_v227_ "egin")) = INR x27_v87_ ⇒
                                      T ∧ cons_ast_list_side x90_v233_))) ∧
                                 (x81_v225_ ≠ #"e" ⇒
                                  ∀x28_v91_.
                                    (T ∧ cons_ast_side (Word (STRING x83_v227_ (STRING x81_v225_ "gin")))) ∧
                                    (cons_ast (Word (STRING x83_v227_ (STRING x81_v225_ "gin"))) = INR x28_v91_ ⇒
                                     T ∧ cons_ast_list_side x90_v233_))) ∧
                                (x79_v223_ ≠ #"g" ⇒
                                 ∀x29_v95_.
                                   (T ∧
                                    cons_ast_side (Word (STRING x83_v227_ (STRING x81_v225_ (STRING x79_v223_ "in"))))) ∧
                                   (cons_ast (Word (STRING x83_v227_ (STRING x81_v225_ (STRING x79_v223_ "in")))) =
                                    INR x29_v95_ ⇒
                                    T ∧ cons_ast_list_side x90_v233_))) ∧
                               (x77_v221_ ≠ #"i" ⇒
                                ∀x30_v99_.
                                  (T ∧
                                   cons_ast_side
                                     (Word
                                        (STRING x83_v227_ (STRING x81_v225_ (STRING x79_v223_ (STRING x77_v221_ "n")))))) ∧
                                  (cons_ast
                                     (Word
                                        (STRING x83_v227_ (STRING x81_v225_ (STRING x79_v223_ (STRING x77_v221_ "n"))))) =
                                   INR x30_v99_ ⇒
                                   T ∧ cons_ast_list_side x90_v233_))) ∧
                              (x75_v219_ ≠ #"n" ⇒
                               ∀x31_v103_.
                                 (T ∧
                                  cons_ast_side
                                    (Word
                                       (STRING x83_v227_
                                          (STRING x81_v225_ (STRING x79_v223_ (STRING x77_v221_ (STRING x75_v219_ ""))))))) ∧
                                 (cons_ast
                                    (Word
                                       (STRING x83_v227_
                                          (STRING x81_v225_ (STRING x79_v223_ (STRING x77_v221_ (STRING x75_v219_ "")))))) =
                                  INR x31_v103_ ⇒
                                  T ∧ cons_ast_list_side x90_v233_))) ∧
                             (x74_v218_ = STRING x73_v217_ x72_v216_ ⇒
                              ∀x71_v215_ x70_v214_.
                                (x72_v216_ = "" ⇒
                                 (x73_v217_ = #"a" ⇒
                                  (x75_v219_ = #"d" ⇒
                                   (x77_v221_ = #"b" ⇒
                                    (x79_v223_ = #"m" ⇒
                                     (x81_v225_ = #"a" ⇒
                                      (x83_v227_ = #"l" ⇒
                                       ∀x36_v113_ x35_v112_.
                                         x90_v233_ = x36_v113_::x35_v112_ ⇒
                                         ∀x34_v111_ x33_v110_.
                                           x35_v112_ = x34_v111_::x33_v110_ ⇒
                                           x33_v110_ = [] ⇒
                                           ∀x32_v107_.
                                             cons_formals [] x36_v113_ = INR x32_v107_ ⇒ T ∧ cons_ast_side x34_v111_) ∧
                                      (x83_v227_ ≠ #"l" ⇒
                                       ∀x37_v117_.
                                         (T ∧ cons_ast_side (Word (STRING x83_v227_ "ambda"))) ∧
                                         (cons_ast (Word (STRING x83_v227_ "ambda")) = INR x37_v117_ ⇒
                                          T ∧ cons_ast_list_side x90_v233_))) ∧
                                     (x81_v225_ ≠ #"a" ⇒
                                      ∀x38_v121_.
                                        (T ∧ cons_ast_side (Word (STRING x83_v227_ (STRING x81_v225_ "mbda")))) ∧
                                        (cons_ast (Word (STRING x83_v227_ (STRING x81_v225_ "mbda"))) = INR x38_v121_ ⇒
                                         T ∧ cons_ast_list_side x90_v233_))) ∧
                                    (x79_v223_ ≠ #"m" ⇒
                                     ∀x39_v125_.
                                       (T ∧
                                        cons_ast_side
                                          (Word (STRING x83_v227_ (STRING x81_v225_ (STRING x79_v223_ "bda"))))) ∧
                                       (cons_ast (Word (STRING x83_v227_ (STRING x81_v225_ (STRING x79_v223_ "bda")))) =
                                        INR x39_v125_ ⇒
                                        T ∧ cons_ast_list_side x90_v233_))) ∧
                                   (x77_v221_ ≠ #"b" ⇒
                                    ∀x40_v129_.
                                      (T ∧
                                       cons_ast_side
                                         (Word
                                            (STRING x83_v227_
                                               (STRING x81_v225_ (STRING x79_v223_ (STRING x77_v221_ "da")))))) ∧
                                      (cons_ast
                                         (Word
                                            (STRING x83_v227_
                                               (STRING x81_v225_ (STRING x79_v223_ (STRING x77_v221_ "da"))))) =
                                       INR x40_v129_ ⇒
                                       T ∧ cons_ast_list_side x90_v233_))) ∧
                                  (x75_v219_ ≠ #"d" ⇒
                                   ∀x41_v133_.
                                     (T ∧
                                      cons_ast_side
                                        (Word
                                           (STRING x83_v227_
                                              (STRING x81_v225_
                                                 (STRING x79_v223_ (STRING x77_v221_ (STRING x75_v219_ "a"))))))) ∧
                                     (cons_ast
                                        (Word
                                           (STRING x83_v227_
                                              (STRING x81_v225_
                                                 (STRING x79_v223_ (STRING x77_v221_ (STRING x75_v219_ "a")))))) =
                                      INR x41_v133_ ⇒
                                      T ∧ cons_ast_list_side x90_v233_))) ∧
                                 (x73_v217_ ≠ #"a" ⇒
                                  (x73_v217_ = #"c" ⇒
                                   (x75_v219_ = #"e" ⇒
                                    (x77_v221_ = #"r" ⇒
                                     (x79_v223_ = #"t" ⇒
                                      (x81_v225_ = #"e" ⇒
                                       (x83_v227_ = #"l" ⇒
                                        ∀x47_v144_ x46_v143_.
                                          x90_v233_ = x47_v144_::x46_v143_ ⇒
                                          ∀x45_v142_ x44_v141_.
                                            x46_v143_ = x45_v142_::x44_v141_ ⇒
                                            x44_v141_ = [] ⇒
                                            ∀x43_v138_.
                                              pair_to_list x47_v144_ = SOME x43_v138_ ⇒
                                              ∀x42_v137_.
                                                (T ∧ cons_ast_bindings_side x43_v138_) ∧
                                                (cons_ast_bindings x43_v138_ = INR x42_v137_ ⇒
                                                 T ∧ cons_ast_side x45_v142_)) ∧
                                       (x83_v227_ ≠ #"l" ⇒
                                        ∀x48_v148_.
                                          (T ∧ cons_ast_side (Word (STRING x83_v227_ "etrec"))) ∧
                                          (cons_ast (Word (STRING x83_v227_ "etrec")) = INR x48_v148_ ⇒
                                           T ∧ cons_ast_list_side x90_v233_))) ∧
                                      (x81_v225_ ≠ #"e" ⇒
                                       ∀x49_v152_.
                                         (T ∧ cons_ast_side (Word (STRING x83_v227_ (STRING x81_v225_ "trec")))) ∧
                                         (cons_ast (Word (STRING x83_v227_ (STRING x81_v225_ "trec"))) = INR x49_v152_ ⇒
                                          T ∧ cons_ast_list_side x90_v233_))) ∧
                                     (x79_v223_ ≠ #"t" ⇒
                                      ∀x50_v156_.
                                        (T ∧
                                         cons_ast_side
                                           (Word (STRING x83_v227_ (STRING x81_v225_ (STRING x79_v223_ "rec"))))) ∧
                                        (cons_ast (Word (STRING x83_v227_ (STRING x81_v225_ (STRING x79_v223_ "rec")))) =
                                         INR x50_v156_ ⇒
                                         T ∧ cons_ast_list_side x90_v233_))) ∧
                                    (x77_v221_ ≠ #"r" ⇒
                                     ∀x51_v160_.
                                       (T ∧
                                        cons_ast_side
                                          (Word
                                             (STRING x83_v227_
                                                (STRING x81_v225_ (STRING x79_v223_ (STRING x77_v221_ "ec")))))) ∧
                                       (cons_ast
                                          (Word
                                             (STRING x83_v227_
                                                (STRING x81_v225_ (STRING x79_v223_ (STRING x77_v221_ "ec"))))) =
                                        INR x51_v160_ ⇒
                                        T ∧ cons_ast_list_side x90_v233_))) ∧
                                   (x75_v219_ ≠ #"e" ⇒
                                    ∀x52_v164_.
                                      (T ∧
                                       cons_ast_side
                                         (Word
                                            (STRING x83_v227_
                                               (STRING x81_v225_
                                                  (STRING x79_v223_ (STRING x77_v221_ (STRING x75_v219_ "c"))))))) ∧
                                      (cons_ast
                                         (Word
                                            (STRING x83_v227_
                                               (STRING x81_v225_
                                                  (STRING x79_v223_ (STRING x77_v221_ (STRING x75_v219_ "c")))))) =
                                       INR x52_v164_ ⇒
                                       T ∧ cons_ast_list_side x90_v233_))) ∧
                                  (x73_v217_ ≠ #"c" ⇒
                                   ∀x53_v168_.
                                     (T ∧
                                      cons_ast_side
                                        (Word
                                           (STRING x83_v227_
                                              (STRING x81_v225_
                                                 (STRING x79_v223_
                                                    (STRING x77_v221_ (STRING x75_v219_ (STRING x73_v217_ "")))))))) ∧
                                     (cons_ast
                                        (Word
                                           (STRING x83_v227_
                                              (STRING x81_v225_
                                                 (STRING x79_v223_
                                                    (STRING x77_v221_ (STRING x75_v219_ (STRING x73_v217_ ""))))))) =
                                      INR x53_v168_ ⇒
                                      T ∧ cons_ast_list_side x90_v233_)))) ∧
                                (x72_v216_ = STRING x71_v215_ x70_v214_ ⇒
                                 ∀x69_v213_ x68_v212_.
                                   (x70_v214_ = "" ⇒
                                    (x71_v215_ = #"*" ⇒
                                     (x73_v217_ = #"c" ⇒
                                      (x75_v219_ = #"e" ⇒
                                       (x77_v221_ = #"r" ⇒
                                        (x79_v223_ = #"t" ⇒
                                         (x81_v225_ = #"e" ⇒
                                          (x83_v227_ = #"l" ⇒
                                           ∀x59_v179_ x58_v178_.
                                             x90_v233_ = x59_v179_::x58_v178_ ⇒
                                             ∀x57_v177_ x56_v176_.
                                               x58_v178_ = x57_v177_::x56_v176_ ⇒
                                               x56_v176_ = [] ⇒
                                               ∀x55_v173_.
                                                 pair_to_list x59_v179_ = SOME x55_v173_ ⇒
                                                 ∀x54_v172_.
                                                   (T ∧ cons_ast_bindings_side x55_v173_) ∧
                                                   (cons_ast_bindings x55_v173_ = INR x54_v172_ ⇒
                                                    T ∧ cons_ast_side x57_v177_)) ∧
                                          (x83_v227_ ≠ #"l" ⇒
                                           ∀x60_v183_.
                                             (T ∧ cons_ast_side (Word (STRING x83_v227_ "etrec*"))) ∧
                                             (cons_ast (Word (STRING x83_v227_ "etrec*")) = INR x60_v183_ ⇒
                                              T ∧ cons_ast_list_side x90_v233_))) ∧
                                         (x81_v225_ ≠ #"e" ⇒
                                          ∀x61_v187_.
                                            (T ∧ cons_ast_side (Word (STRING x83_v227_ (STRING x81_v225_ "trec*")))) ∧
                                            (cons_ast (Word (STRING x83_v227_ (STRING x81_v225_ "trec*"))) =
                                             INR x61_v187_ ⇒
                                             T ∧ cons_ast_list_side x90_v233_))) ∧
                                        (x79_v223_ ≠ #"t" ⇒
                                         ∀x62_v191_.
                                           (T ∧
                                            cons_ast_side
                                              (Word (STRING x83_v227_ (STRING x81_v225_ (STRING x79_v223_ "rec*"))))) ∧
                                           (cons_ast
                                              (Word (STRING x83_v227_ (STRING x81_v225_ (STRING x79_v223_ "rec*")))) =
                                            INR x62_v191_ ⇒
                                            T ∧ cons_ast_list_side x90_v233_))) ∧
                                       (x77_v221_ ≠ #"r" ⇒
                                        ∀x63_v195_.
                                          (T ∧
                                           cons_ast_side
                                             (Word
                                                (STRING x83_v227_
                                                   (STRING x81_v225_ (STRING x79_v223_ (STRING x77_v221_ "ec*")))))) ∧
                                          (cons_ast
                                             (Word
                                                (STRING x83_v227_
                                                   (STRING x81_v225_ (STRING x79_v223_ (STRING x77_v221_ "ec*"))))) =
                                           INR x63_v195_ ⇒
                                           T ∧ cons_ast_list_side x90_v233_))) ∧
                                      (x75_v219_ ≠ #"e" ⇒
                                       ∀x64_v199_.
                                         (T ∧
                                          cons_ast_side
                                            (Word
                                               (STRING x83_v227_
                                                  (STRING x81_v225_
                                                     (STRING x79_v223_ (STRING x77_v221_ (STRING x75_v219_ "c*"))))))) ∧
                                         (cons_ast
                                            (Word
                                               (STRING x83_v227_
                                                  (STRING x81_v225_
                                                     (STRING x79_v223_ (STRING x77_v221_ (STRING x75_v219_ "c*")))))) =
                                          INR x64_v199_ ⇒
                                          T ∧ cons_ast_list_side x90_v233_))) ∧
                                     (x73_v217_ ≠ #"c" ⇒
                                      ∀x65_v203_.
                                        (T ∧
                                         cons_ast_side
                                           (Word
                                              (STRING x83_v227_
                                                 (STRING x81_v225_
                                                    (STRING x79_v223_
                                                       (STRING x77_v221_ (STRING x75_v219_ (STRING x73_v217_ "*")))))))) ∧
                                        (cons_ast
                                           (Word
                                              (STRING x83_v227_
                                                 (STRING x81_v225_
                                                    (STRING x79_v223_
                                                       (STRING x77_v221_ (STRING x75_v219_ (STRING x73_v217_ "*"))))))) =
                                         INR x65_v203_ ⇒
                                         T ∧ cons_ast_list_side x90_v233_))) ∧
                                    (x71_v215_ ≠ #"*" ⇒
                                     ∀x66_v207_.
                                       (T ∧
                                        cons_ast_side
                                          (Word
                                             (STRING x83_v227_
                                                (STRING x81_v225_
                                                   (STRING x79_v223_
                                                      (STRING x77_v221_
                                                         (STRING x75_v219_ (STRING x73_v217_ (STRING x71_v215_ ""))))))))) ∧
                                       (cons_ast
                                          (Word
                                             (STRING x83_v227_
                                                (STRING x81_v225_
                                                   (STRING x79_v223_
                                                      (STRING x77_v221_
                                                         (STRING x75_v219_ (STRING x73_v217_ (STRING x71_v215_ "")))))))) =
                                        INR x66_v207_ ⇒
                                        T ∧ cons_ast_list_side x90_v233_))) ∧
                                   (x70_v214_ = STRING x69_v213_ x68_v212_ ⇒
                                    ∀x67_v211_.
                                      (T ∧
                                       cons_ast_side
                                         (Word
                                            (STRING x83_v227_
                                               (STRING x81_v225_
                                                  (STRING x79_v223_
                                                     (STRING x77_v221_
                                                        (STRING x75_v219_
                                                           (STRING x73_v217_
                                                              (STRING x71_v215_ (STRING x69_v213_ x68_v212_)))))))))) ∧
                                      (cons_ast
                                         (Word
                                            (STRING x83_v227_
                                               (STRING x81_v225_
                                                  (STRING x79_v223_
                                                     (STRING x77_v221_
                                                        (STRING x75_v219_
                                                           (STRING x73_v217_
                                                              (STRING x71_v215_ (STRING x69_v213_ x68_v212_))))))))) =
                                       INR x67_v211_ ⇒
                                       T ∧ cons_ast_list_side x90_v233_)))))))))) ∧
           (x92_v235_ = Nil ⇒
            ∀x84_v232_. (T ∧ cons_ast_side Nil) ∧ (cons_ast Nil = INR x84_v232_ ⇒ T ∧ cons_ast_list_side x90_v233_))) ∧
  (∀a1.
     cons_ast_list_side a1 ⇔
     ∀x3_v6_ x2_v5_.
       a1 = x3_v6_::x2_v5_ ⇒
       ∀x1_v4_. (T ∧ cons_ast_side x3_v6_) ∧ (cons_ast x3_v6_ = INR x1_v4_ ⇒ T ∧ cons_ast_list_side x2_v5_)) ∧
  ∀a2.
    cons_ast_bindings_side a2 ⇔
    ∀x9_v18_ x8_v17_.
      a2 = x9_v18_::x8_v17_ ⇒
      ∀x7_v16_.
        pair_to_list x9_v18_ = SOME x7_v16_ ⇒
        ∀x6_v15_ x5_v14_.
          x7_v16_ = x6_v15_::x5_v14_ ⇒
          ∀x4_v13_.
            x6_v15_ = Word x4_v13_ ⇒
            ∀x3_v12_ x2_v11_.
              x5_v14_ = x3_v12_::x2_v11_ ⇒
              x2_v11_ = [] ⇒
              ∀x1_v8_.
                (T ∧ cons_ast_side x3_v12_) ∧ (cons_ast x3_v12_ = INR x1_v8_ ⇒ T ∧ cons_ast_bindings_side x8_v17_) -/
mutual
def cons_ast_side : scheme_values.v → Prop
  | a0 =>
    ∀ (x92_v235_ x91_v234_ : scheme_values.v),
      a0 = scheme_values.v.Pair x92_v235_ x91_v234_ →
        ∀ (x90_v233_ : List scheme_values.v),
          pair_to_list x91_v234_ = some x90_v233_ →
            ∀ (x89_v6_ x88_v5_ : scheme_values.v) (x87_v11_ : Int) (x86_v16_ : Prop) (x85_v228_ : List char),
              (x92_v235_ = scheme_values.v.Pair x89_v6_ x88_v5_ →
                  ∀ (x1_v4_ : scheme_ast.exp),
                    (True ∧ cons_ast_side (scheme_values.v.Pair x89_v6_ x88_v5_)) ∧
                      (cons_ast (scheme_values.v.Pair x89_v6_ x88_v5_) = Sum.inr x1_v4_ →
                        True ∧ cons_ast_list_side x90_v233_)) ∧
                (x92_v235_ = scheme_values.v.Num x87_v11_ →
                    ∀ (x2_v10_ : scheme_ast.exp),
                      (True ∧ cons_ast_side (scheme_values.v.Num x87_v11_)) ∧
                        (cons_ast (scheme_values.v.Num x87_v11_) = Sum.inr x2_v10_ →
                          True ∧ cons_ast_list_side x90_v233_)) ∧
                  (x92_v235_ = scheme_values.v.Bool x86_v16_ →
                      ∀ (x3_v15_ : scheme_ast.exp),
                        (True ∧ cons_ast_side (scheme_values.v.Bool x86_v16_)) ∧
                          (cons_ast (scheme_values.v.Bool x86_v16_) = Sum.inr x3_v15_ →
                            True ∧ cons_ast_list_side x90_v233_)) ∧
                    (x92_v235_ = scheme_values.v.Word x85_v228_ →
                        ∀ (x83_v227_ : char) (x82_v226_ : List char),
                          (x85_v228_ = [] →
                              ∀ (x4_v20_ : scheme_ast.exp),
                                (True ∧ cons_ast_side (scheme_values.v.Word [])) ∧
                                  (cons_ast (scheme_values.v.Word []) = Sum.inr x4_v20_ →
                                    True ∧ cons_ast_list_side x90_v233_)) ∧
                            (x85_v228_ = x83_v227_ :: x82_v226_ →
                              ∀ (x81_v225_ : char) (x80_v224_ : List char),
                                (x82_v226_ = [] →
                                    ∀ (x5_v24_ : scheme_ast.exp),
                                      (True ∧ cons_ast_side (scheme_values.v.Word [x83_v227_])) ∧
                                        (cons_ast (scheme_values.v.Word [x83_v227_]) = Sum.inr x5_v24_ →
                                          True ∧ cons_ast_list_side x90_v233_)) ∧
                                  (x82_v226_ = x81_v225_ :: x80_v224_ →
                                    ∀ (x79_v223_ : char) (x78_v222_ : List char),
                                      (x80_v224_ = [] →
                                          (x81_v225_ = CHR 102 →
                                              (x83_v227_ = CHR 105 →
                                                  ∀ (x13_v38_ : scheme_values.v) (x12_v37_ : List scheme_values.v),
                                                    x90_v233_ = x13_v38_ :: x12_v37_ →
                                                      ∀ (x11_v36_ : scheme_values.v) (x10_v35_ : List scheme_values.v),
                                                        x12_v37_ = x11_v36_ :: x10_v35_ →
                                                          ∀ (x9_v34_ : scheme_values.v) (x8_v33_ : List scheme_values.v),
                                                            x10_v35_ = x9_v34_ :: x8_v33_ →
                                                              x8_v33_ = [] →
                                                                ∀ (x7_v30_ : scheme_ast.exp),
                                                                  (True ∧ cons_ast_side x13_v38_) ∧
                                                                    (cons_ast x13_v38_ = Sum.inr x7_v30_ →
                                                                      ∀ (x6_v29_ : scheme_ast.exp),
                                                                        (True ∧ cons_ast_side x11_v36_) ∧
                                                                          (cons_ast x11_v36_ = Sum.inr x6_v29_ →
                                                                            True ∧ cons_ast_side x9_v34_))) ∧
                                                (¬x83_v227_ = CHR 105 →
                                                  ∀ (x14_v42_ : scheme_ast.exp),
                                                    (True ∧ cons_ast_side (scheme_values.v.Word (x83_v227_ :: lit "f"))) ∧
                                                      (cons_ast (scheme_values.v.Word (x83_v227_ :: lit "f")) =
                                                          Sum.inr x14_v42_ →
                                                        True ∧ cons_ast_list_side x90_v233_))) ∧
                                            (¬x81_v225_ = CHR 102 →
                                              ∀ (x15_v46_ : scheme_ast.exp),
                                                (True ∧ cons_ast_side (scheme_values.v.Word [x83_v227_, x81_v225_])) ∧
                                                  (cons_ast (scheme_values.v.Word [x83_v227_, x81_v225_]) =
                                                      Sum.inr x15_v46_ →
                                                    True ∧ cons_ast_list_side x90_v233_))) ∧
                                        (x80_v224_ = x79_v223_ :: x78_v222_ →
                                          ∀ (x77_v221_ : char) (x76_v220_ : List char),
                                            (x78_v222_ = [] →
                                                ∀ (x16_v50_ : scheme_ast.exp),
                                                  (True ∧
                                                      cons_ast_side
                                                        (scheme_values.v.Word [x83_v227_, x81_v225_, x79_v223_])) ∧
                                                    (cons_ast (scheme_values.v.Word [x83_v227_, x81_v225_, x79_v223_]) =
                                                        Sum.inr x16_v50_ →
                                                      True ∧ cons_ast_list_side x90_v233_)) ∧
                                              (x78_v222_ = x77_v221_ :: x76_v220_ →
                                                ∀ (x75_v219_ : char) (x74_v218_ : List char),
                                                  (x76_v220_ = [] →
                                                      (x77_v221_ = CHR 33 →
                                                          (x79_v223_ = CHR 116 →
                                                              (x81_v225_ = CHR 101 →
                                                                  (x83_v227_ = CHR 115 →
                                                                      ∀ (x21_v63_ : scheme_values.v)
                                                                        (x20_v62_ : List scheme_values.v),
                                                                        x90_v233_ = x21_v63_ :: x20_v62_ →
                                                                          ∀ (x19_v61_ : List char),
                                                                            x21_v63_ = scheme_values.v.Word x19_v61_ →
                                                                              ∀ (x18_v60_ : scheme_values.v)
                                                                                (x17_v59_ : List scheme_values.v),
                                                                                x20_v62_ = x18_v60_ :: x17_v59_ →
                                                                                  x17_v59_ = [] →
                                                                                    True ∧ cons_ast_side x18_v60_) ∧
                                                                    (¬x83_v227_ = CHR 115 →
                                                                      ∀ (x22_v67_ : scheme_ast.exp),
                                                                        (True ∧
                                                                            cons_ast_side
                                                                              (scheme_values.v.Word
                                                                                (x83_v227_ :: lit "et!"))) ∧
                                                                          (cons_ast
                                                                                (scheme_values.v.Word
                                                                                  (x83_v227_ :: lit "et!")) =
                                                                              Sum.inr x22_v67_ →
                                                                            True ∧ cons_ast_list_side x90_v233_))) ∧
                                                                (¬x81_v225_ = CHR 101 →
                                                                  ∀ (x23_v71_ : scheme_ast.exp),
                                                                    (True ∧
                                                                        cons_ast_side
                                                                          (scheme_values.v.Word
                                                                            (x83_v227_ :: x81_v225_ :: lit "t!"))) ∧
                                                                      (cons_ast
                                                                            (scheme_values.v.Word
                                                                              (x83_v227_ :: x81_v225_ :: lit "t!")) =
                                                                          Sum.inr x23_v71_ →
                                                                        True ∧ cons_ast_list_side x90_v233_))) ∧
                                                            (¬x79_v223_ = CHR 116 →
                                                              ∀ (x24_v75_ : scheme_ast.exp),
                                                                (True ∧
                                                                    cons_ast_side
                                                                      (scheme_values.v.Word
                                                                        (x83_v227_ ::
                                                                          x81_v225_ :: x79_v223_ :: lit "!"))) ∧
                                                                  (cons_ast
                                                                        (scheme_values.v.Word
                                                                          (x83_v227_ ::
                                                                            x81_v225_ :: x79_v223_ :: lit "!")) =
                                                                      Sum.inr x24_v75_ →
                                                                    True ∧ cons_ast_list_side x90_v233_))) ∧
                                                        (¬x77_v221_ = CHR 33 →
                                                          ∀ (x25_v79_ : scheme_ast.exp),
                                                            (True ∧
                                                                cons_ast_side
                                                                  (scheme_values.v.Word
                                                                    [x83_v227_, x81_v225_, x79_v223_, x77_v221_])) ∧
                                                              (cons_ast
                                                                    (scheme_values.v.Word
                                                                      [x83_v227_, x81_v225_, x79_v223_, x77_v221_]) =
                                                                  Sum.inr x25_v79_ →
                                                                True ∧ cons_ast_list_side x90_v233_))) ∧
                                                    (x76_v220_ = x75_v219_ :: x74_v218_ →
                                                      ∀ (x73_v217_ : char) (x72_v216_ : List char),
                                                        (x74_v218_ = [] →
                                                            (x75_v219_ = CHR 110 →
                                                                (x77_v221_ = CHR 105 →
                                                                    (x79_v223_ = CHR 103 →
                                                                        (x81_v225_ = CHR 101 →
                                                                            (x83_v227_ = CHR 98 →
                                                                                ¬NULL x90_v233_ →
                                                                                  ∀ (x26_v83_ : List scheme_ast.exp),
                                                                                    (True ∧
                                                                                        cons_ast_list_side
                                                                                          (FRONT x90_v233_)) ∧
                                                                                      (cons_ast_list (FRONT x90_v233_) =
                                                                                          Sum.inr x26_v83_ →
                                                                                        (True ∧ ¬x90_v233_ = []) ∧
                                                                                          cons_ast_side
                                                                                            (LAST x90_v233_))) ∧
                                                                              (¬x83_v227_ = CHR 98 →
                                                                                ∀ (x27_v87_ : scheme_ast.exp),
                                                                                  (True ∧
                                                                                      cons_ast_side
                                                                                        (scheme_values.v.Word
                                                                                          (x83_v227_ :: lit "egin"))) ∧
                                                                                    (cons_ast
                                                                                          (scheme_values.v.Word
                                                                                            (x83_v227_ :: lit "egin")) =
                                                                                        Sum.inr x27_v87_ →
                                                                                      True ∧
                                                                                        cons_ast_list_side x90_v233_))) ∧
                                                                          (¬x81_v225_ = CHR 101 →
                                                                            ∀ (x28_v91_ : scheme_ast.exp),
                                                                              (True ∧
                                                                                  cons_ast_side
                                                                                    (scheme_values.v.Word
                                                                                      (x83_v227_ ::
                                                                                        x81_v225_ :: lit "gin"))) ∧
                                                                                (cons_ast
                                                                                      (scheme_values.v.Word
                                                                                        (x83_v227_ ::
                                                                                          x81_v225_ :: lit "gin")) =
                                                                                    Sum.inr x28_v91_ →
                                                                                  True ∧ cons_ast_list_side x90_v233_))) ∧
                                                                      (¬x79_v223_ = CHR 103 →
                                                                        ∀ (x29_v95_ : scheme_ast.exp),
                                                                          (True ∧
                                                                              cons_ast_side
                                                                                (scheme_values.v.Word
                                                                                  (x83_v227_ ::
                                                                                    x81_v225_ ::
                                                                                      x79_v223_ :: lit "in"))) ∧
                                                                            (cons_ast
                                                                                  (scheme_values.v.Word
                                                                                    (x83_v227_ ::
                                                                                      x81_v225_ ::
                                                                                        x79_v223_ :: lit "in")) =
                                                                                Sum.inr x29_v95_ →
                                                                              True ∧ cons_ast_list_side x90_v233_))) ∧
                                                                  (¬x77_v221_ = CHR 105 →
                                                                    ∀ (x30_v99_ : scheme_ast.exp),
                                                                      (True ∧
                                                                          cons_ast_side
                                                                            (scheme_values.v.Word
                                                                              (x83_v227_ ::
                                                                                x81_v225_ ::
                                                                                  x79_v223_ :: x77_v221_ :: lit "n"))) ∧
                                                                        (cons_ast
                                                                              (scheme_values.v.Word
                                                                                (x83_v227_ ::
                                                                                  x81_v225_ ::
                                                                                    x79_v223_ :: x77_v221_ :: lit "n")) =
                                                                            Sum.inr x30_v99_ →
                                                                          True ∧ cons_ast_list_side x90_v233_))) ∧
                                                              (¬x75_v219_ = CHR 110 →
                                                                ∀ (x31_v103_ : scheme_ast.exp),
                                                                  (True ∧
                                                                      cons_ast_side
                                                                        (scheme_values.v.Word
                                                                          [x83_v227_, x81_v225_, x79_v223_, x77_v221_,
                                                                            x75_v219_])) ∧
                                                                    (cons_ast
                                                                          (scheme_values.v.Word
                                                                            [x83_v227_, x81_v225_, x79_v223_, x77_v221_,
                                                                              x75_v219_]) =
                                                                        Sum.inr x31_v103_ →
                                                                      True ∧ cons_ast_list_side x90_v233_))) ∧
                                                          (x74_v218_ = x73_v217_ :: x72_v216_ →
                                                            ∀ (x71_v215_ : char) (x70_v214_ : List char),
                                                              (x72_v216_ = [] →
                                                                  (x73_v217_ = CHR 97 →
                                                                      (x75_v219_ = CHR 100 →
                                                                          (x77_v221_ = CHR 98 →
                                                                              (x79_v223_ = CHR 109 →
                                                                                  (x81_v225_ = CHR 97 →
                                                                                      (x83_v227_ = CHR 108 →
                                                                                          ∀ (x36_v113_ : scheme_values.v)
                                                                                            (x35_v112_ :
                                                                                              List scheme_values.v),
                                                                                            x90_v233_ =
                                                                                                x36_v113_ :: x35_v112_ →
                                                                                              ∀
                                                                                                (x34_v111_ :
                                                                                                  scheme_values.v)
                                                                                                (x33_v110_ :
                                                                                                  List scheme_values.v),
                                                                                                x35_v112_ =
                                                                                                    x34_v111_ ::
                                                                                                      x33_v110_ →
                                                                                                  x33_v110_ = [] →
                                                                                                    ∀
                                                                                                      (x32_v107_ :
                                                                                                        List mlstring ×
                                                                                                          Option
                                                                                                            mlstring),
                                                                                                      cons_formals []
                                                                                                            x36_v113_ =
                                                                                                          Sum.inr
                                                                                                            x32_v107_ →
                                                                                                        True ∧
                                                                                                          cons_ast_side
                                                                                                            x34_v111_) ∧
                                                                                        (¬x83_v227_ = CHR 108 →
                                                                                          ∀ (x37_v117_ : scheme_ast.exp),
                                                                                            (True ∧
                                                                                                cons_ast_side
                                                                                                  (scheme_values.v.Word
                                                                                                    (x83_v227_ ::
                                                                                                      lit "ambda"))) ∧
                                                                                              (cons_ast
                                                                                                    (scheme_values.v.Word
                                                                                                      (x83_v227_ ::
                                                                                                        lit "ambda")) =
                                                                                                  Sum.inr x37_v117_ →
                                                                                                True ∧
                                                                                                  cons_ast_list_side
                                                                                                    x90_v233_))) ∧
                                                                                    (¬x81_v225_ = CHR 97 →
                                                                                      ∀ (x38_v121_ : scheme_ast.exp),
                                                                                        (True ∧
                                                                                            cons_ast_side
                                                                                              (scheme_values.v.Word
                                                                                                (x83_v227_ ::
                                                                                                  x81_v225_ ::
                                                                                                    lit "mbda"))) ∧
                                                                                          (cons_ast
                                                                                                (scheme_values.v.Word
                                                                                                  (x83_v227_ ::
                                                                                                    x81_v225_ ::
                                                                                                      lit "mbda")) =
                                                                                              Sum.inr x38_v121_ →
                                                                                            True ∧
                                                                                              cons_ast_list_side
                                                                                                x90_v233_))) ∧
                                                                                (¬x79_v223_ = CHR 109 →
                                                                                  ∀ (x39_v125_ : scheme_ast.exp),
                                                                                    (True ∧
                                                                                        cons_ast_side
                                                                                          (scheme_values.v.Word
                                                                                            (x83_v227_ ::
                                                                                              x81_v225_ ::
                                                                                                x79_v223_ ::
                                                                                                  lit "bda"))) ∧
                                                                                      (cons_ast
                                                                                            (scheme_values.v.Word
                                                                                              (x83_v227_ ::
                                                                                                x81_v225_ ::
                                                                                                  x79_v223_ ::
                                                                                                    lit "bda")) =
                                                                                          Sum.inr x39_v125_ →
                                                                                        True ∧
                                                                                          cons_ast_list_side
                                                                                            x90_v233_))) ∧
                                                                            (¬x77_v221_ = CHR 98 →
                                                                              ∀ (x40_v129_ : scheme_ast.exp),
                                                                                (True ∧
                                                                                    cons_ast_side
                                                                                      (scheme_values.v.Word
                                                                                        (x83_v227_ ::
                                                                                          x81_v225_ ::
                                                                                            x79_v223_ ::
                                                                                              x77_v221_ :: lit "da"))) ∧
                                                                                  (cons_ast
                                                                                        (scheme_values.v.Word
                                                                                          (x83_v227_ ::
                                                                                            x81_v225_ ::
                                                                                              x79_v223_ ::
                                                                                                x77_v221_ :: lit "da")) =
                                                                                      Sum.inr x40_v129_ →
                                                                                    True ∧
                                                                                      cons_ast_list_side x90_v233_))) ∧
                                                                        (¬x75_v219_ = CHR 100 →
                                                                          ∀ (x41_v133_ : scheme_ast.exp),
                                                                            (True ∧
                                                                                cons_ast_side
                                                                                  (scheme_values.v.Word
                                                                                    (x83_v227_ ::
                                                                                      x81_v225_ ::
                                                                                        x79_v223_ ::
                                                                                          x77_v221_ ::
                                                                                            x75_v219_ :: lit "a"))) ∧
                                                                              (cons_ast
                                                                                    (scheme_values.v.Word
                                                                                      (x83_v227_ ::
                                                                                        x81_v225_ ::
                                                                                          x79_v223_ ::
                                                                                            x77_v221_ ::
                                                                                              x75_v219_ :: lit "a")) =
                                                                                  Sum.inr x41_v133_ →
                                                                                True ∧ cons_ast_list_side x90_v233_))) ∧
                                                                    (¬x73_v217_ = CHR 97 →
                                                                      (x73_v217_ = CHR 99 →
                                                                          (x75_v219_ = CHR 101 →
                                                                              (x77_v221_ = CHR 114 →
                                                                                  (x79_v223_ = CHR 116 →
                                                                                      (x81_v225_ = CHR 101 →
                                                                                          (x83_v227_ = CHR 108 →
                                                                                              ∀
                                                                                                (x47_v144_ :
                                                                                                  scheme_values.v)
                                                                                                (x46_v143_ :
                                                                                                  List scheme_values.v),
                                                                                                x90_v233_ =
                                                                                                    x47_v144_ ::
                                                                                                      x46_v143_ →
                                                                                                  ∀
                                                                                                    (x45_v142_ :
                                                                                                      scheme_values.v)
                                                                                                    (x44_v141_ :
                                                                                                      List
                                                                                                        scheme_values.v),
                                                                                                    x46_v143_ =
                                                                                                        x45_v142_ ::
                                                                                                          x44_v141_ →
                                                                                                      x44_v141_ = [] →
                                                                                                        ∀
                                                                                                          (x43_v138_ :
                                                                                                            List
                                                                                                              scheme_values.v),
                                                                                                          pair_to_list
                                                                                                                x47_v144_ =
                                                                                                              some
                                                                                                                x43_v138_ →
                                                                                                            ∀
                                                                                                              (x42_v137_ :
                                                                                                                List
                                                                                                                  (mlstring ×
                                                                                                                    scheme_ast.exp)),
                                                                                                              (True ∧
                                                                                                                  cons_ast_bindings_side
                                                                                                                    x43_v138_) ∧
                                                                                                                (cons_ast_bindings
                                                                                                                      x43_v138_ =
                                                                                                                    Sum.inr
                                                                                                                      x42_v137_ →
                                                                                                                  True ∧
                                                                                                                    cons_ast_side
                                                                                                                      x45_v142_)) ∧
                                                                                            (¬x83_v227_ = CHR 108 →
                                                                                              ∀
                                                                                                (x48_v148_ :
                                                                                                  scheme_ast.exp),
                                                                                                (True ∧
                                                                                                    cons_ast_side
                                                                                                      (scheme_values.v.Word
                                                                                                        (x83_v227_ ::
                                                                                                          lit "etrec"))) ∧
                                                                                                  (cons_ast
                                                                                                        (scheme_values.v.Word
                                                                                                          (x83_v227_ ::
                                                                                                            lit
                                                                                                              "etrec")) =
                                                                                                      Sum.inr x48_v148_ →
                                                                                                    True ∧
                                                                                                      cons_ast_list_side
                                                                                                        x90_v233_))) ∧
                                                                                        (¬x81_v225_ = CHR 101 →
                                                                                          ∀ (x49_v152_ : scheme_ast.exp),
                                                                                            (True ∧
                                                                                                cons_ast_side
                                                                                                  (scheme_values.v.Word
                                                                                                    (x83_v227_ ::
                                                                                                      x81_v225_ ::
                                                                                                        lit "trec"))) ∧
                                                                                              (cons_ast
                                                                                                    (scheme_values.v.Word
                                                                                                      (x83_v227_ ::
                                                                                                        x81_v225_ ::
                                                                                                          lit "trec")) =
                                                                                                  Sum.inr x49_v152_ →
                                                                                                True ∧
                                                                                                  cons_ast_list_side
                                                                                                    x90_v233_))) ∧
                                                                                    (¬x79_v223_ = CHR 116 →
                                                                                      ∀ (x50_v156_ : scheme_ast.exp),
                                                                                        (True ∧
                                                                                            cons_ast_side
                                                                                              (scheme_values.v.Word
                                                                                                (x83_v227_ ::
                                                                                                  x81_v225_ ::
                                                                                                    x79_v223_ ::
                                                                                                      lit "rec"))) ∧
                                                                                          (cons_ast
                                                                                                (scheme_values.v.Word
                                                                                                  (x83_v227_ ::
                                                                                                    x81_v225_ ::
                                                                                                      x79_v223_ ::
                                                                                                        lit "rec")) =
                                                                                              Sum.inr x50_v156_ →
                                                                                            True ∧
                                                                                              cons_ast_list_side
                                                                                                x90_v233_))) ∧
                                                                                (¬x77_v221_ = CHR 114 →
                                                                                  ∀ (x51_v160_ : scheme_ast.exp),
                                                                                    (True ∧
                                                                                        cons_ast_side
                                                                                          (scheme_values.v.Word
                                                                                            (x83_v227_ ::
                                                                                              x81_v225_ ::
                                                                                                x79_v223_ ::
                                                                                                  x77_v221_ ::
                                                                                                    lit "ec"))) ∧
                                                                                      (cons_ast
                                                                                            (scheme_values.v.Word
                                                                                              (x83_v227_ ::
                                                                                                x81_v225_ ::
                                                                                                  x79_v223_ ::
                                                                                                    x77_v221_ ::
                                                                                                      lit "ec")) =
                                                                                          Sum.inr x51_v160_ →
                                                                                        True ∧
                                                                                          cons_ast_list_side
                                                                                            x90_v233_))) ∧
                                                                            (¬x75_v219_ = CHR 101 →
                                                                              ∀ (x52_v164_ : scheme_ast.exp),
                                                                                (True ∧
                                                                                    cons_ast_side
                                                                                      (scheme_values.v.Word
                                                                                        (x83_v227_ ::
                                                                                          x81_v225_ ::
                                                                                            x79_v223_ ::
                                                                                              x77_v221_ ::
                                                                                                x75_v219_ :: lit "c"))) ∧
                                                                                  (cons_ast
                                                                                        (scheme_values.v.Word
                                                                                          (x83_v227_ ::
                                                                                            x81_v225_ ::
                                                                                              x79_v223_ ::
                                                                                                x77_v221_ ::
                                                                                                  x75_v219_ :: lit "c")) =
                                                                                      Sum.inr x52_v164_ →
                                                                                    True ∧
                                                                                      cons_ast_list_side x90_v233_))) ∧
                                                                        (¬x73_v217_ = CHR 99 →
                                                                          ∀ (x53_v168_ : scheme_ast.exp),
                                                                            (True ∧
                                                                                cons_ast_side
                                                                                  (scheme_values.v.Word
                                                                                    [x83_v227_, x81_v225_, x79_v223_,
                                                                                      x77_v221_, x75_v219_, x73_v217_])) ∧
                                                                              (cons_ast
                                                                                    (scheme_values.v.Word
                                                                                      [x83_v227_, x81_v225_, x79_v223_,
                                                                                        x77_v221_, x75_v219_,
                                                                                        x73_v217_]) =
                                                                                  Sum.inr x53_v168_ →
                                                                                True ∧ cons_ast_list_side x90_v233_)))) ∧
                                                                (x72_v216_ = x71_v215_ :: x70_v214_ →
                                                                  ∀ (x69_v213_ : char) (x68_v212_ : List char),
                                                                    (x70_v214_ = [] →
                                                                        (x71_v215_ = CHR 42 →
                                                                            (x73_v217_ = CHR 99 →
                                                                                (x75_v219_ = CHR 101 →
                                                                                    (x77_v221_ = CHR 114 →
                                                                                        (x79_v223_ = CHR 116 →
                                                                                            (x81_v225_ = CHR 101 →
                                                                                                (x83_v227_ = CHR 108 →
                                                                                                    ∀
                                                                                                      (x59_v179_ :
                                                                                                        scheme_values.v)
                                                                                                      (x58_v178_ :
                                                                                                        List
                                                                                                          scheme_values.v),
                                                                                                      x90_v233_ =
                                                                                                          x59_v179_ ::
                                                                                                            x58_v178_ →
                                                                                                        ∀
                                                                                                          (x57_v177_ :
                                                                                                            scheme_values.v)
                                                                                                          (x56_v176_ :
                                                                                                            List
                                                                                                              scheme_values.v),
                                                                                                          x58_v178_ =
                                                                                                              x57_v177_ ::
                                                                                                                x56_v176_ →
                                                                                                            x56_v176_ =
                                                                                                                [] →
                                                                                                              ∀
                                                                                                                (x55_v173_ :
                                                                                                                  List
                                                                                                                    scheme_values.v),
                                                                                                                pair_to_list
                                                                                                                      x59_v179_ =
                                                                                                                    some
                                                                                                                      x55_v173_ →
                                                                                                                  ∀
                                                                                                                    (x54_v172_ :
                                                                                                                      List
                                                                                                                        (mlstring ×
                                                                                                                          scheme_ast.exp)),
                                                                                                                    (True ∧
                                                                                                                        cons_ast_bindings_side
                                                                                                                          x55_v173_) ∧
                                                                                                                      (cons_ast_bindings
                                                                                                                            x55_v173_ =
                                                                                                                          Sum.inr
                                                                                                                            x54_v172_ →
                                                                                                                        True ∧
                                                                                                                          cons_ast_side
                                                                                                                            x57_v177_)) ∧
                                                                                                  (¬x83_v227_ = CHR 108 →
                                                                                                    ∀
                                                                                                      (x60_v183_ :
                                                                                                        scheme_ast.exp),
                                                                                                      (True ∧
                                                                                                          cons_ast_side
                                                                                                            (scheme_values.v.Word
                                                                                                              (x83_v227_ ::
                                                                                                                lit
                                                                                                                  "etrec*"))) ∧
                                                                                                        (cons_ast
                                                                                                              (scheme_values.v.Word
                                                                                                                (x83_v227_ ::
                                                                                                                  lit
                                                                                                                    "etrec*")) =
                                                                                                            Sum.inr
                                                                                                              x60_v183_ →
                                                                                                          True ∧
                                                                                                            cons_ast_list_side
                                                                                                              x90_v233_))) ∧
                                                                                              (¬x81_v225_ = CHR 101 →
                                                                                                ∀
                                                                                                  (x61_v187_ :
                                                                                                    scheme_ast.exp),
                                                                                                  (True ∧
                                                                                                      cons_ast_side
                                                                                                        (scheme_values.v.Word
                                                                                                          (x83_v227_ ::
                                                                                                            x81_v225_ ::
                                                                                                              lit
                                                                                                                "trec*"))) ∧
                                                                                                    (cons_ast
                                                                                                          (scheme_values.v.Word
                                                                                                            (x83_v227_ ::
                                                                                                              x81_v225_ ::
                                                                                                                lit
                                                                                                                  "trec*")) =
                                                                                                        Sum.inr
                                                                                                          x61_v187_ →
                                                                                                      True ∧
                                                                                                        cons_ast_list_side
                                                                                                          x90_v233_))) ∧
                                                                                          (¬x79_v223_ = CHR 116 →
                                                                                            ∀
                                                                                              (x62_v191_ :
                                                                                                scheme_ast.exp),
                                                                                              (True ∧
                                                                                                  cons_ast_side
                                                                                                    (scheme_values.v.Word
                                                                                                      (x83_v227_ ::
                                                                                                        x81_v225_ ::
                                                                                                          x79_v223_ ::
                                                                                                            lit
                                                                                                              "rec*"))) ∧
                                                                                                (cons_ast
                                                                                                      (scheme_values.v.Word
                                                                                                        (x83_v227_ ::
                                                                                                          x81_v225_ ::
                                                                                                            x79_v223_ ::
                                                                                                              lit
                                                                                                                "rec*")) =
                                                                                                    Sum.inr x62_v191_ →
                                                                                                  True ∧
                                                                                                    cons_ast_list_side
                                                                                                      x90_v233_))) ∧
                                                                                      (¬x77_v221_ = CHR 114 →
                                                                                        ∀ (x63_v195_ : scheme_ast.exp),
                                                                                          (True ∧
                                                                                              cons_ast_side
                                                                                                (scheme_values.v.Word
                                                                                                  (x83_v227_ ::
                                                                                                    x81_v225_ ::
                                                                                                      x79_v223_ ::
                                                                                                        x77_v221_ ::
                                                                                                          lit "ec*"))) ∧
                                                                                            (cons_ast
                                                                                                  (scheme_values.v.Word
                                                                                                    (x83_v227_ ::
                                                                                                      x81_v225_ ::
                                                                                                        x79_v223_ ::
                                                                                                          x77_v221_ ::
                                                                                                            lit "ec*")) =
                                                                                                Sum.inr x63_v195_ →
                                                                                              True ∧
                                                                                                cons_ast_list_side
                                                                                                  x90_v233_))) ∧
                                                                                  (¬x75_v219_ = CHR 101 →
                                                                                    ∀ (x64_v199_ : scheme_ast.exp),
                                                                                      (True ∧
                                                                                          cons_ast_side
                                                                                            (scheme_values.v.Word
                                                                                              (x83_v227_ ::
                                                                                                x81_v225_ ::
                                                                                                  x79_v223_ ::
                                                                                                    x77_v221_ ::
                                                                                                      x75_v219_ ::
                                                                                                        lit "c*"))) ∧
                                                                                        (cons_ast
                                                                                              (scheme_values.v.Word
                                                                                                (x83_v227_ ::
                                                                                                  x81_v225_ ::
                                                                                                    x79_v223_ ::
                                                                                                      x77_v221_ ::
                                                                                                        x75_v219_ ::
                                                                                                          lit "c*")) =
                                                                                            Sum.inr x64_v199_ →
                                                                                          True ∧
                                                                                            cons_ast_list_side
                                                                                              x90_v233_))) ∧
                                                                              (¬x73_v217_ = CHR 99 →
                                                                                ∀ (x65_v203_ : scheme_ast.exp),
                                                                                  (True ∧
                                                                                      cons_ast_side
                                                                                        (scheme_values.v.Word
                                                                                          (x83_v227_ ::
                                                                                            x81_v225_ ::
                                                                                              x79_v223_ ::
                                                                                                x77_v221_ ::
                                                                                                  x75_v219_ ::
                                                                                                    x73_v217_ ::
                                                                                                      lit "*"))) ∧
                                                                                    (cons_ast
                                                                                          (scheme_values.v.Word
                                                                                            (x83_v227_ ::
                                                                                              x81_v225_ ::
                                                                                                x79_v223_ ::
                                                                                                  x77_v221_ ::
                                                                                                    x75_v219_ ::
                                                                                                      x73_v217_ ::
                                                                                                        lit "*")) =
                                                                                        Sum.inr x65_v203_ →
                                                                                      True ∧
                                                                                        cons_ast_list_side x90_v233_))) ∧
                                                                          (¬x71_v215_ = CHR 42 →
                                                                            ∀ (x66_v207_ : scheme_ast.exp),
                                                                              (True ∧
                                                                                  cons_ast_side
                                                                                    (scheme_values.v.Word
                                                                                      [x83_v227_, x81_v225_, x79_v223_,
                                                                                        x77_v221_, x75_v219_, x73_v217_,
                                                                                        x71_v215_])) ∧
                                                                                (cons_ast
                                                                                      (scheme_values.v.Word
                                                                                        [x83_v227_, x81_v225_, x79_v223_,
                                                                                          x77_v221_, x75_v219_, x73_v217_,
                                                                                          x71_v215_]) =
                                                                                    Sum.inr x66_v207_ →
                                                                                  True ∧ cons_ast_list_side x90_v233_))) ∧
                                                                      (x70_v214_ = x69_v213_ :: x68_v212_ →
                                                                        ∀ (x67_v211_ : scheme_ast.exp),
                                                                          (True ∧
                                                                              cons_ast_side
                                                                                (scheme_values.v.Word
                                                                                  (x83_v227_ ::
                                                                                    x81_v225_ ::
                                                                                      x79_v223_ ::
                                                                                        x77_v221_ ::
                                                                                          x75_v219_ ::
                                                                                            x73_v217_ ::
                                                                                              x71_v215_ ::
                                                                                                x69_v213_ ::
                                                                                                  x68_v212_))) ∧
                                                                            (cons_ast
                                                                                  (scheme_values.v.Word
                                                                                    (x83_v227_ ::
                                                                                      x81_v225_ ::
                                                                                        x79_v223_ ::
                                                                                          x77_v221_ ::
                                                                                            x75_v219_ ::
                                                                                              x73_v217_ ::
                                                                                                x71_v215_ ::
                                                                                                  x69_v213_ ::
                                                                                                    x68_v212_)) =
                                                                                Sum.inr x67_v211_ →
                                                                              True ∧
                                                                                cons_ast_list_side x90_v233_)))))))))) ∧
                      (x92_v235_ = scheme_values.v.Nil →
                        ∀ (x84_v232_ : scheme_ast.exp),
                          (True ∧ cons_ast_side scheme_values.v.Nil) ∧
                            (cons_ast scheme_values.v.Nil = Sum.inr x84_v232_ → True ∧ cons_ast_list_side x90_v233_))
  termination_by x => scheme_parsing.Aux.vsize x
  decreasing_by
    all_goals first
      | (subst_vars; simp only [scheme_parsing.Aux.vsize, scheme_parsing.Aux.lsize]; omega)
      | (have h1 := scheme_parsing.Aux.ptl_le _ _ ‹pair_to_list _ = some _›
         subst_vars
         simp only [scheme_parsing.Aux.vsize, scheme_parsing.Aux.lsize] at h1 ⊢
         omega)
      | (have h1 := scheme_parsing.Aux.ptl_le _ _ ‹pair_to_list _ = some _›
         subst_vars
         refine Nat.lt_of_le_of_lt (scheme_parsing.Aux.front_le _) ?_
         simp only [scheme_parsing.Aux.vsize, scheme_parsing.Aux.lsize] at h1 ⊢
         omega)
      | (have h1 := scheme_parsing.Aux.ptl_le _ _ ‹pair_to_list _ = some _›
         have h3 := scheme_parsing.Aux.last_lt _ ‹¬NULL _›
         subst_vars
         simp only [scheme_parsing.Aux.vsize, scheme_parsing.Aux.lsize] at h1 ⊢
         omega)
      | (refine Nat.lt_of_le_of_lt (scheme_parsing.Aux.ptl_le _ _ (by assumption)) ?_
         subst_vars
         have h1 := scheme_parsing.Aux.ptl_le _ _ ‹pair_to_list _ = some (_ :: _)›
         simp only [scheme_parsing.Aux.vsize, scheme_parsing.Aux.lsize] at h1 ⊢
         omega)
      | (subst_vars
         have h1 := scheme_parsing.Aux.ptl_le _ _ ‹pair_to_list _ = some (_ :: _)›
         simp only [scheme_parsing.Aux.vsize, scheme_parsing.Aux.lsize] at h1 ⊢
         omega)
      | grind [scheme_parsing.Aux.ptl_le, scheme_parsing.Aux.front_le, scheme_parsing.Aux.last_lt, scheme_parsing.Aux.vsize, scheme_parsing.Aux.lsize]
def cons_ast_list_side : List scheme_values.v → Prop
  | a1 =>
    ∀ (x3_v6_ : scheme_values.v) (x2_v5_ : List scheme_values.v),
      a1 = x3_v6_ :: x2_v5_ →
        ∀ (x1_v4_ : scheme_ast.exp),
          (True ∧ cons_ast_side x3_v6_) ∧ (cons_ast x3_v6_ = Sum.inr x1_v4_ → True ∧ cons_ast_list_side x2_v5_)
  termination_by x => scheme_parsing.Aux.lsize x
  decreasing_by
    all_goals first
      | (subst_vars; simp only [scheme_parsing.Aux.vsize, scheme_parsing.Aux.lsize]; omega)
      | (have h1 := scheme_parsing.Aux.ptl_le _ _ ‹pair_to_list _ = some _›
         subst_vars
         simp only [scheme_parsing.Aux.vsize, scheme_parsing.Aux.lsize] at h1 ⊢
         omega)
      | (have h1 := scheme_parsing.Aux.ptl_le _ _ ‹pair_to_list _ = some _›
         subst_vars
         refine Nat.lt_of_le_of_lt (scheme_parsing.Aux.front_le _) ?_
         simp only [scheme_parsing.Aux.vsize, scheme_parsing.Aux.lsize] at h1 ⊢
         omega)
      | (have h1 := scheme_parsing.Aux.ptl_le _ _ ‹pair_to_list _ = some _›
         have h3 := scheme_parsing.Aux.last_lt _ ‹¬NULL _›
         subst_vars
         simp only [scheme_parsing.Aux.vsize, scheme_parsing.Aux.lsize] at h1 ⊢
         omega)
      | (refine Nat.lt_of_le_of_lt (scheme_parsing.Aux.ptl_le _ _ (by assumption)) ?_
         subst_vars
         have h1 := scheme_parsing.Aux.ptl_le _ _ ‹pair_to_list _ = some (_ :: _)›
         simp only [scheme_parsing.Aux.vsize, scheme_parsing.Aux.lsize] at h1 ⊢
         omega)
      | (subst_vars
         have h1 := scheme_parsing.Aux.ptl_le _ _ ‹pair_to_list _ = some (_ :: _)›
         simp only [scheme_parsing.Aux.vsize, scheme_parsing.Aux.lsize] at h1 ⊢
         omega)
      | grind [scheme_parsing.Aux.ptl_le, scheme_parsing.Aux.front_le, scheme_parsing.Aux.last_lt, scheme_parsing.Aux.vsize, scheme_parsing.Aux.lsize]
def cons_ast_bindings_side : List scheme_values.v → Prop
  | a2 =>
    ∀ (x9_v18_ : scheme_values.v) (x8_v17_ : List scheme_values.v),
      a2 = x9_v18_ :: x8_v17_ →
        ∀ (x7_v16_ : List scheme_values.v),
          pair_to_list x9_v18_ = some x7_v16_ →
            ∀ (x6_v15_ : scheme_values.v) (x5_v14_ : List scheme_values.v),
              x7_v16_ = x6_v15_ :: x5_v14_ →
                ∀ (x4_v13_ : List char),
                  x6_v15_ = scheme_values.v.Word x4_v13_ →
                    ∀ (x3_v12_ : scheme_values.v) (x2_v11_ : List scheme_values.v),
                      x5_v14_ = x3_v12_ :: x2_v11_ →
                        x2_v11_ = [] →
                          ∀ (x1_v8_ : scheme_ast.exp),
                            (True ∧ cons_ast_side x3_v12_) ∧
                              (cons_ast x3_v12_ = Sum.inr x1_v8_ → True ∧ cons_ast_bindings_side x8_v17_)
  termination_by x => scheme_parsing.Aux.lsize x
  decreasing_by
    all_goals first
      | (subst_vars; simp only [scheme_parsing.Aux.vsize, scheme_parsing.Aux.lsize]; omega)
      | (have h1 := scheme_parsing.Aux.ptl_le _ _ ‹pair_to_list _ = some _›
         subst_vars
         simp only [scheme_parsing.Aux.vsize, scheme_parsing.Aux.lsize] at h1 ⊢
         omega)
      | (have h1 := scheme_parsing.Aux.ptl_le _ _ ‹pair_to_list _ = some _›
         subst_vars
         refine Nat.lt_of_le_of_lt (scheme_parsing.Aux.front_le _) ?_
         simp only [scheme_parsing.Aux.vsize, scheme_parsing.Aux.lsize] at h1 ⊢
         omega)
      | (have h1 := scheme_parsing.Aux.ptl_le _ _ ‹pair_to_list _ = some _›
         have h3 := scheme_parsing.Aux.last_lt _ ‹¬NULL _›
         subst_vars
         simp only [scheme_parsing.Aux.vsize, scheme_parsing.Aux.lsize] at h1 ⊢
         omega)
      | (refine Nat.lt_of_le_of_lt (scheme_parsing.Aux.ptl_le _ _ (by assumption)) ?_
         subst_vars
         have h1 := scheme_parsing.Aux.ptl_le _ _ ‹pair_to_list _ = some (_ :: _)›
         simp only [scheme_parsing.Aux.vsize, scheme_parsing.Aux.lsize] at h1 ⊢
         omega)
      | (subst_vars
         have h1 := scheme_parsing.Aux.ptl_le _ _ ‹pair_to_list _ = some (_ :: _)›
         simp only [scheme_parsing.Aux.vsize, scheme_parsing.Aux.lsize] at h1 ⊢
         omega)
      | grind [scheme_parsing.Aux.ptl_le, scheme_parsing.Aux.front_le, scheme_parsing.Aux.last_lt, scheme_parsing.Aux.vsize, scheme_parsing.Aux.lsize]
end

/- HOL4: ∀a0 a1.
    lex_side a0 a1 ⇔
    ∀x11_v11_ x10_v10_.
      a0 = STRING x11_v11_ x10_v10_ ⇒
      (x11_v11_ = #" " ∨ x11_v11_ = #"\t" ∨ x11_v11_ = #"\n" ⇒ T ∧ lex_side x10_v10_ a1) ∧
      (¬(x11_v11_ = #" " ∨ x11_v11_ = #"\t" ∨ x11_v11_ = #"\n") ⇒
       (x11_v11_ = #";" ⇒ T ∧ lex_side (end_line x10_v10_) a1) ∧
       (x11_v11_ ≠ #";" ⇒
        (x11_v11_ = #"." ⇒ T ∧ lex_side x10_v10_ (DOT::a1)) ∧
        (x11_v11_ ≠ #"." ⇒
         (x11_v11_ = #"(" ⇒ T ∧ lex_side x10_v10_ (OPEN::a1)) ∧
         (x11_v11_ ≠ #"(" ⇒
          (x11_v11_ = #")" ⇒ T ∧ lex_side x10_v10_ (CLOSE::a1)) ∧
          (x11_v11_ ≠ #")" ⇒
           (x11_v11_ = #"+" ⇒ T ∧ lex_side x10_v10_ (PLUS::a1)) ∧
           (x11_v11_ ≠ #"+" ⇒
            (x11_v11_ = #"-" ⇒ T ∧ lex_side x10_v10_ (MINUS::a1)) ∧
            (x11_v11_ ≠ #"-" ⇒
             (x11_v11_ = #"*" ⇒ T ∧ lex_side x10_v10_ (TIMES::a1)) ∧
             (x11_v11_ ≠ #"*" ⇒
              ∀x9_v9_.
                (read_bool (STRING x11_v11_ x10_v10_) = NONE ⇒
                 ∀x6_v6_.
                   read_num_side #"0" #"9" 10 48 0 (STRING x11_v11_ x10_v10_) ∧
                   (read_num #"0" #"9" 10 48 0 (STRING x11_v11_ x10_v10_) = NONE ⇒
                    ∀x3_v3_.
                      read_word_side (STRING x11_v11_ x10_v10_) ∧
                      (read_word (STRING x11_v11_ x10_v10_) = SOME x3_v3_ ⇒
                       ∀x2_v2_ x1_v1_. x3_v3_ = (x2_v2_,x1_v1_) ⇒ T ∧ lex_side x1_v1_ (WORD x2_v2_::a1))) ∧
                   (read_num #"0" #"9" 10 48 0 (STRING x11_v11_ x10_v10_) = SOME x6_v6_ ⇒
                    ∀x5_v5_ x4_v4_. x6_v6_ = (x5_v5_,x4_v4_) ⇒ T ∧ lex_side x4_v4_ (NUM x5_v5_::a1))) ∧
                (read_bool (STRING x11_v11_ x10_v10_) = SOME x9_v9_ ⇒
                 ∀x8_v8_ x7_v7_. x9_v9_ = (x8_v8_,x7_v7_) ⇒ T ∧ lex_side x7_v7_ (BOOL x8_v8_::a1)))))))))) -/
def lex_side : List char → List token → Prop
  | a0, a1 =>
    ∀ (x11_v11_ : char) (x10_v10_ : List char),
      a0 = x11_v11_ :: x10_v10_ →
        (x11_v11_ = CHR 32 ∨ x11_v11_ = CHR 9 ∨ x11_v11_ = CHR 10 → True ∧ lex_side x10_v10_ a1) ∧
          (¬(x11_v11_ = CHR 32 ∨ x11_v11_ = CHR 9 ∨ x11_v11_ = CHR 10) →
            (x11_v11_ = CHR 59 → True ∧ lex_side (end_line x10_v10_) a1) ∧
              (¬x11_v11_ = CHR 59 →
                (x11_v11_ = CHR 46 → True ∧ lex_side x10_v10_ (token.DOT :: a1)) ∧
                  (¬x11_v11_ = CHR 46 →
                    (x11_v11_ = CHR 40 → True ∧ lex_side x10_v10_ (token.OPEN :: a1)) ∧
                      (¬x11_v11_ = CHR 40 →
                        (x11_v11_ = CHR 41 → True ∧ lex_side x10_v10_ (token.CLOSE :: a1)) ∧
                          (¬x11_v11_ = CHR 41 →
                            (x11_v11_ = CHR 43 → True ∧ lex_side x10_v10_ (token.PLUS :: a1)) ∧
                              (¬x11_v11_ = CHR 43 →
                                (x11_v11_ = CHR 45 → True ∧ lex_side x10_v10_ (token.MINUS :: a1)) ∧
                                  (¬x11_v11_ = CHR 45 →
                                    (x11_v11_ = CHR 42 → True ∧ lex_side x10_v10_ (token.TIMES :: a1)) ∧
                                      (¬x11_v11_ = CHR 42 →
                                        ∀ (x9_v9_ : Prop × List char),
                                          (read_bool (x11_v11_ :: x10_v10_) = none →
                                              ∀ (x6_v6_ : Nat × List char),
                                                read_num_side (CHR 48) (CHR 57) 10 48 0 (x11_v11_ :: x10_v10_) ∧
                                                  (read_num (CHR 48) (CHR 57) 10 48 0 (x11_v11_ :: x10_v10_) = none →
                                                      ∀ (x3_v3_ : List char × List char),
                                                        read_word_side (x11_v11_ :: x10_v10_) ∧
                                                          (read_word (x11_v11_ :: x10_v10_) = some x3_v3_ →
                                                            ∀ (x2_v2_ x1_v1_ : List char),
                                                              x3_v3_ = (x2_v2_, x1_v1_) →
                                                                True ∧ lex_side x1_v1_ (token.WORD x2_v2_ :: a1))) ∧
                                                    (read_num (CHR 48) (CHR 57) 10 48 0 (x11_v11_ :: x10_v10_) =
                                                        some x6_v6_ →
                                                      ∀ (x5_v5_ : Nat) (x4_v4_ : List char),
                                                        x6_v6_ = (x5_v5_, x4_v4_) →
                                                          True ∧ lex_side x4_v4_ (token.NUM x5_v5_ :: a1))) ∧
                                            (read_bool (x11_v11_ :: x10_v10_) = some x9_v9_ →
                                              ∀ (x8_v8_ : Prop) (x7_v7_ : List char),
                                                x9_v9_ = (x8_v8_, x7_v7_) →
                                                  True ∧ lex_side x7_v7_ (token.BOOL x8_v8_ :: a1))))))))))
  termination_by s _ => s.length
  decreasing_by
    all_goals first
      | (subst_vars; exact Nat.lt_succ_self _)
      | (subst_vars; exact Nat.lt_succ_of_le (scheme_parsing.Aux.end_line_le _))
      | (subst_vars; exact scheme_parsing.Aux.read_bool_lt (by assumption))
      | (subst_vars; exact scheme_parsing.Aux.read_num_lt _ _ _ _ _ _ _ _ _ (by assumption))
      | (subst_vars; exact scheme_parsing.Aux.read_word_lt _ _ _ _ (by assumption))

/- HOL4: ∀v1. lexer_side v1 ⇔ lex_side v1 [] -/
def lexer_side (v1 : List char) : Prop := lex_side v1 []

/- HOL4: ∀a0 a1 a2.
    parse_1_side a0 a1 a2 ⇔
    (a0 = [] ∧ a2 = [] ∨ (∃x2_v7_ x1_v6_. a0 = [] ∧ a2 = x1_v6_::x2_v7_) ∨ (∃x3_rest_. a0 = OPEN::x3_rest_ ∧ a2 = []) ∨
     (∃x6_ys_ x5_y_ x4_rest_. a0 = OPEN::x4_rest_ ∧ a2 = x5_y_::x6_ys_) ∨ (∃x7_rest_. a0 = CLOSE::x7_rest_) ∨
     (∃x8_rest_. a0 = DOT::x8_rest_) ∨ (∃x10_rest_ x9_n_. a0 = NUM x9_n_::x10_rest_) ∨
     (∃x11_rest_. a0 = PLUS::x11_rest_) ∨ (∃x12_rest_. a0 = MINUS::x12_rest_) ∨ (∃x13_rest_. a0 = TIMES::x13_rest_) ∨
     (∃x15_rest_ x14_b_. a0 = BOOL x14_b_::x15_rest_) ∨ ∃x17_rest_ x16_w_. a0 = WORD x16_w_::x17_rest_) ∧
    ∀x25_v10_ x24_v9_.
      a0 = x25_v10_::x24_v9_ ⇒
      ∀x23_v5_ x22_v6_ x21_v7_ x20_v8_.
        (x25_v10_ = OPEN ⇒ ∀x19_v4_ x18_v3_. a2 = x19_v4_::x18_v3_ ⇒ T ∧ parse_1_side x24_v9_ (Pair a1 x19_v4_) x18_v3_) ∧
        (x25_v10_ = CLOSE ⇒ T ∧ parse_1_side x24_v9_ Nil (a1::a2)) ∧
        (x25_v10_ = DOT ⇒ T ∧ parse_1_side x24_v9_ (head a1) a2) ∧
        (x25_v10_ = NUM x23_v5_ ⇒ T ∧ parse_1_side x24_v9_ (Pair (Num (&x23_v5_)) a1) a2) ∧
        (x25_v10_ = QUOTE x22_v6_ ⇒ F) ∧ (x25_v10_ = PLUS ⇒ T ∧ parse_1_side x24_v9_ (Pair (Word "+") a1) a2) ∧
        (x25_v10_ = MINUS ⇒ T ∧ parse_1_side x24_v9_ (Pair (Word "-") a1) a2) ∧
        (x25_v10_ = TIMES ⇒ T ∧ parse_1_side x24_v9_ (Pair (Word "*") a1) a2) ∧
        (x25_v10_ = BOOL x21_v7_ ⇒ T ∧ parse_1_side x24_v9_ (Pair (Bool x21_v7_) a1) a2) ∧
        (x25_v10_ = WORD x20_v8_ ⇒ T ∧ parse_1_side x24_v9_ (Pair (Word x20_v8_) a1) a2) -/
def parse_1_side (a0 : List token) (a1 : scheme_values.v) (a2 : List scheme_values.v) : Prop :=
  (a0 = [] ∧ a2 = [] ∨
      (∃ x2_v7_ x1_v6_, a0 = [] ∧ a2 = x1_v6_ :: x2_v7_) ∨
        (∃ x3_rest_, a0 = token.OPEN :: x3_rest_ ∧ a2 = []) ∨
          (∃ x6_ys_ x5_y_ x4_rest_, a0 = token.OPEN :: x4_rest_ ∧ a2 = x5_y_ :: x6_ys_) ∨
            (∃ x7_rest_, a0 = token.CLOSE :: x7_rest_) ∨
              (∃ x8_rest_, a0 = token.DOT :: x8_rest_) ∨
                (∃ x10_rest_ x9_n_, a0 = token.NUM x9_n_ :: x10_rest_) ∨
                  (∃ x11_rest_, a0 = token.PLUS :: x11_rest_) ∨
                    (∃ x12_rest_, a0 = token.MINUS :: x12_rest_) ∨
                      (∃ x13_rest_, a0 = token.TIMES :: x13_rest_) ∨
                        (∃ x15_rest_ x14_b_, a0 = token.BOOL x14_b_ :: x15_rest_) ∨
                          ∃ x17_rest_ x16_w_, a0 = token.WORD x16_w_ :: x17_rest_) ∧
    ∀ (x25_v10_ : token) (x24_v9_ : List token),
      a0 = x25_v10_ :: x24_v9_ →
        ∀ (x23_v5_ x22_v6_ : Nat) (x21_v7_ : Prop) (x20_v8_ : List char),
          (x25_v10_ = token.OPEN →
              ∀ (x19_v4_ : scheme_values.v) (x18_v3_ : List scheme_values.v),
                a2 = x19_v4_ :: x18_v3_ → True ∧ parse_1_side x24_v9_ (scheme_values.v.Pair a1 x19_v4_) x18_v3_) ∧
            (x25_v10_ = token.CLOSE → True ∧ parse_1_side x24_v9_ scheme_values.v.Nil (a1 :: a2)) ∧
              (x25_v10_ = token.DOT → True ∧ parse_1_side x24_v9_ (head a1) a2) ∧
                (x25_v10_ = token.NUM x23_v5_ →
                    True ∧
                      parse_1_side x24_v9_ (scheme_values.v.Pair (scheme_values.v.Num (int_of_num x23_v5_)) a1) a2) ∧
                  (x25_v10_ = token.QUOTE x22_v6_ → False) ∧
                    (x25_v10_ = token.PLUS →
                        True ∧ parse_1_side x24_v9_ (scheme_values.v.Pair (scheme_values.v.Word (lit "+")) a1) a2) ∧
                      (x25_v10_ = token.MINUS →
                          True ∧ parse_1_side x24_v9_ (scheme_values.v.Pair (scheme_values.v.Word (lit "-")) a1) a2) ∧
                        (x25_v10_ = token.TIMES →
                            True ∧ parse_1_side x24_v9_ (scheme_values.v.Pair (scheme_values.v.Word (lit "*")) a1) a2) ∧
                          (x25_v10_ = token.BOOL x21_v7_ →
                              True ∧ parse_1_side x24_v9_ (scheme_values.v.Pair (scheme_values.v.Bool x21_v7_) a1) a2) ∧
                            (x25_v10_ = token.WORD x20_v8_ →
                              True ∧ parse_1_side x24_v9_ (scheme_values.v.Pair (scheme_values.v.Word x20_v8_) a1) a2)

/- HOL4: ∀v5.
    parse_to_ast_side v5 ⇔
    ∀v4.
      lexer_side v5 ∧
      (lexer v5 = INR v4 ⇒ ∀v3. parse_1_side v4 Nil [] ∧ (parse v4 Nil [] = INR v3 ⇒ cons_ast_side (head v3))) -/
def parse_to_ast_side (v5 : List char) : Prop :=
  ∀ (v4 : List token),
    lexer_side v5 ∧
      (lexer v5 = Sum.inr v4 →
        ∀ (v3 : scheme_values.v),
          parse_1_side v4 scheme_values.v.Nil [] ∧
            (parse v4 scheme_values.v.Nil [] = Sum.inr v3 → cons_ast_side (head v3)))

/- HOL4: cps_transform_ind ⇔
  ∀P0 P1 P2 P3.
    (∀v23 v24.
       (∀x19_v2_ x18_v1_ x17_v7_ x16_v6_ x15_v5_ x14_v11_ x13_v10_ x12_v9_ x11_v13_ x10_v12_ x9_v15_ x8_v14_ x7_v17_
            x6_v16_ x5_v22_ x4_v21_.
          (v23 = Apply x19_v2_ x18_v1_ ⇒ P1 (Var (Short «t»)) [] x18_v1_ v24 ∧ P0 x19_v2_ «k») ∧
          (v23 = Cond x17_v7_ x16_v6_ x15_v5_ ⇒ (P0 x17_v7_ «k» ∧ P0 x16_v6_ v24) ∧ P0 x15_v5_ v24) ∧
          (v23 = Lambda x14_v11_ x13_v10_ x12_v9_ ⇒ P0 x12_v9_ «k») ∧
          (v23 = Begin x11_v13_ x10_v12_ ⇒ P3 v24 x11_v13_ x10_v12_) ∧ (v23 = Set x9_v15_ x8_v14_ ⇒ P0 x8_v14_ «k») ∧
          (v23 = Letrec x7_v17_ x6_v16_ ⇒ P2 [] x7_v17_ x6_v16_ v24) ∧
          (v23 = Letrecstar x5_v22_ x4_v21_ ⇒ P0 (Begin (MAP (λx2_v20_. pair_CASE x2_v20_ Set) x5_v22_) x4_v21_) v24)) ⇒
       P0 v23 v24) ∧
    (∀v5 v6 v7 v8.
       (∀x2_v4_ x1_v3_.
          v7 = x2_v4_::x1_v3_ ⇒ P1 v5 (Var (Short («t» ^ toString (LENGTH v6)))::v6) x1_v3_ v8 ∧ P0 x2_v4_ «k») ⇒
       P1 v5 v6 v7 v8) ∧
    (∀v8 v9 v10 v7.
       (∀x4_v6_ x3_v5_.
          (v9 = [] ⇒ P0 v10 v7) ∧
          (v9 = x4_v6_::x3_v5_ ⇒
           ∀x2_v4_ x1_v3_.
             x4_v6_ = (x2_v4_,x1_v3_) ⇒
             P2 ((x2_v4_,Var (Short («t» ^ toString (LENGTH v8))))::v8) x3_v5_ v10 v7 ∧ P0 x1_v3_ «k»)) ⇒
       P2 v8 v9 v10 v7) ∧
    (∀v3 v4 v5.
       (∀x2_v2_ x1_v1_. (v4 = [] ⇒ P0 v5 v3) ∧ (v4 = x2_v2_::x1_v1_ ⇒ P3 v3 x1_v1_ v5 ∧ P0 x2_v2_ «k»)) ⇒ P3 v3 v4 v5) ⇒
    (∀v23 v24. P0 v23 v24) ∧ (∀v5 v6 v7 v8. P1 v5 v6 v7 v8) ∧ (∀v8 v9 v10 v7. P2 v8 v9 v10 v7) ∧ ∀v3 v4 v5. P3 v3 v4 v5 -/
def cps_transform_ind : Prop :=
  ∀ (P0 : scheme_ast.exp → mlstring → Prop) (P1 : ast.exp → List ast.exp → List scheme_ast.exp → mlstring → Prop)
    (P2 : List (mlstring × ast.exp) → List (mlstring × scheme_ast.exp) → scheme_ast.exp → mlstring → Prop)
    (P3 : mlstring → List scheme_ast.exp → scheme_ast.exp → Prop),
    ((∀ (v23 : scheme_ast.exp) (v24 : mlstring),
          (∀ (x19_v2_ : scheme_ast.exp) (x18_v1_ : List scheme_ast.exp) (x17_v7_ x16_v6_ x15_v5_ : scheme_ast.exp)
              (x14_v11_ : List mlstring) (x13_v10_ : Option mlstring) (x12_v9_ : scheme_ast.exp)
              (x11_v13_ : List scheme_ast.exp) (x10_v12_ : scheme_ast.exp) (x9_v15_ : mlstring)
              (x8_v14_ : scheme_ast.exp) (x7_v17_ : List (mlstring × scheme_ast.exp)) (x6_v16_ : scheme_ast.exp)
              (x5_v22_ : List (mlstring × scheme_ast.exp)) (x4_v21_ : scheme_ast.exp),
              (v23 = scheme_ast.exp.Apply x19_v2_ x18_v1_ →
                  P1 (ast.Ident («namespace».Short (implode (lit "t")))) [] x18_v1_ v24 ∧
                    P0 x19_v2_ (implode (lit "k"))) ∧
                (v23 = scheme_ast.exp.Cond x17_v7_ x16_v6_ x15_v5_ →
                    (P0 x17_v7_ (implode (lit "k")) ∧ P0 x16_v6_ v24) ∧ P0 x15_v5_ v24) ∧
                  (v23 = scheme_ast.exp.Lambda x14_v11_ x13_v10_ x12_v9_ → P0 x12_v9_ (implode (lit "k"))) ∧
                    (v23 = scheme_ast.exp.Begin x11_v13_ x10_v12_ → P3 v24 x11_v13_ x10_v12_) ∧
                      (v23 = scheme_ast.exp.Set x9_v15_ x8_v14_ → P0 x8_v14_ (implode (lit "k"))) ∧
                        (v23 = scheme_ast.exp.Letrec x7_v17_ x6_v16_ → P2 [] x7_v17_ x6_v16_ v24) ∧
                          (v23 = scheme_ast.exp.Letrecstar x5_v22_ x4_v21_ →
                            P0
                              (scheme_ast.exp.Begin
                                (MAP
                                  (fun x2_v20_ =>
                                    match x2_v20_ with
                                    | (x, x_1) => scheme_ast.exp.Set x x_1)
                                  x5_v22_)
                                x4_v21_)
                              v24)) →
            P0 v23 v24) ∧
        (∀ (v5 : ast.exp) (v6 : List ast.exp) (v7 : List scheme_ast.exp) (v8 : mlstring),
            (∀ (x2_v4_ : scheme_ast.exp) (x1_v3_ : List scheme_ast.exp),
                v7 = x2_v4_ :: x1_v3_ →
                  P1 v5 (ast.Ident («namespace».Short (strcat (implode (lit "t")) (num_to_str (LENGTH v6)))) :: v6)
                      x1_v3_ v8 ∧
                    P0 x2_v4_ (implode (lit "k"))) →
              P1 v5 v6 v7 v8) ∧
          (∀ (v8 : List (mlstring × ast.exp)) (v9 : List (mlstring × scheme_ast.exp)) (v10 : scheme_ast.exp)
              (v7 : mlstring),
              (∀ (x4_v6_ : mlstring × scheme_ast.exp) (x3_v5_ : List (mlstring × scheme_ast.exp)),
                  (v9 = [] → P0 v10 v7) ∧
                    (v9 = x4_v6_ :: x3_v5_ →
                      ∀ (x2_v4_ : mlstring) (x1_v3_ : scheme_ast.exp),
                        x4_v6_ = (x2_v4_, x1_v3_) →
                          P2
                              ((x2_v4_,
                                  ast.Ident
                                    («namespace».Short (strcat (implode (lit "t")) (num_to_str (LENGTH v8))))) ::
                                v8)
                              x3_v5_ v10 v7 ∧
                            P0 x1_v3_ (implode (lit "k")))) →
                P2 v8 v9 v10 v7) ∧
            ∀ (v3 : mlstring) (v4 : List scheme_ast.exp) (v5 : scheme_ast.exp),
              (∀ (x2_v2_ : scheme_ast.exp) (x1_v1_ : List scheme_ast.exp),
                  (v4 = [] → P0 v5 v3) ∧ (v4 = x2_v2_ :: x1_v1_ → P3 v3 x1_v1_ v5 ∧ P0 x2_v2_ (implode (lit "k")))) →
                P3 v3 v4 v5) →
      (∀ (v23 : scheme_ast.exp) (v24 : mlstring), P0 v23 v24) ∧
        (∀ (v5 : ast.exp) (v6 : List ast.exp) (v7 : List scheme_ast.exp) (v8 : mlstring), P1 v5 v6 v7 v8) ∧
          (∀ (v8 : List (mlstring × ast.exp)) (v9 : List (mlstring × scheme_ast.exp)) (v10 : scheme_ast.exp)
              (v7 : mlstring), P2 v8 v9 v10 v7) ∧
            ∀ (v3 : mlstring) (v4 : List scheme_ast.exp) (v5 : scheme_ast.exp), P3 v3 v4 v5

/- HOL4: ∀v1. compile_scheme_prog_side v1 ⇔ cps_transform_ind -/
def compile_scheme_prog_side (v1 : scheme_ast.exp) : Prop := cps_transform_ind

/- HOL4: ∀v1. codegen_side v1 ⇔ compile_scheme_prog_side v1 -/
def codegen_side (v1 : scheme_ast.exp) : Prop := compile_scheme_prog_side v1

/- HOL4: ∀v7.
    compile_side v7 ⇔
    ∀v6. parse_to_ast_side v7 ∧ (parse_to_ast v7 = INR v6 ⇒ ∀v5. static_scope_check v6 = INR v5 ⇒ codegen_side v6) -/
def compile_side (v7 : List char) : Prop :=
  ∀ (v6 : scheme_ast.exp),
    parse_to_ast_side v7 ∧
      (parse_to_ast v7 = Sum.inr v6 → ∀ (v5 : scheme_ast.exp), static_scope_check v6 = Sum.inr v5 → codegen_side v6)

/- HOL4: ∀v1. main_function_side v1 ⇔ compile_side (explode v1) -/
def main_function_side (v1 : mlstring) : Prop := compile_side (explode v1)

end scheme_compilerProg
