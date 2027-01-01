import CakeML.Basis.AstProg
import CakeML.Basis.BasisProg
import CakeML.Basis.ListProgSaved
import CakeML.Basis.Pure.Mlint
import CakeML.Basis.Pure.Mlstring
import CakeML.Compiler.Bootstrap.Translation.FrontEndPrograms
import CakeML.Compiler.Bootstrap.Translation.PackedCv
import CakeML.Compiler.Scheme.SchemeAst
import CakeML.Compiler.Scheme.SchemeAstDefs
import CakeML.Compiler.Scheme.SchemeParsing
import CakeML.Compiler.Scheme.SchemeParsingDefs
import CakeML.Compiler.Scheme.SchemeToCake
import CakeML.Compiler.Scheme.SchemeValues
import CakeML.Compiler.Scheme.SchemeValuesDefs
import CakeML.Compiler.Scheme.Translation.SchemeCompilerProg
import CakeML.CvTranslator.CvNested
import CakeML.Prelude.BagExtra
import CakeML.Prelude.BagImage
import CakeML.Prelude.BagOrder
import CakeML.Prelude.BasisOperations
import CakeML.Prelude.Byte
import CakeML.Prelude.CandleLists
import CakeML.Prelude.CardinalSets
import CakeML.Prelude.CollectionOverloads
import CakeML.Prelude.Core
import CakeML.Prelude.Cv
import CakeML.Prelude.CvInference
import CakeML.Prelude.DatatypeSets
import CakeML.Prelude.FiniteMap
import CakeML.Prelude.Gcd
import CakeML.Prelude.Ieee
import CakeML.Prelude.IeeeConversions
import CakeML.Prelude.IndexedListRelations
import CakeML.Prelude.InferenceSizes
import CakeML.Prelude.InitialAlgebra
import CakeML.Prelude.Int
import CakeML.Prelude.LazyAppend
import CakeML.Prelude.List
import CakeML.Prelude.Llist
import CakeML.Prelude.LlistExtra
import CakeML.Prelude.LogicalOverloads
import CakeML.Prelude.M16Library
import CakeML.Prelude.M18Library
import CakeML.Prelude.M21Library
import CakeML.Prelude.M21LibraryB
import CakeML.Prelude.Multiword
import CakeML.Prelude.Numerals
import CakeML.Prelude.PatternMatches
import CakeML.Prelude.PredSet
import CakeML.Prelude.PredSetExtra
import CakeML.Prelude.PrefixLub
import CakeML.Prelude.PrimitiveEliminators
import CakeML.Prelude.RatBasis
import CakeML.Prelude.Real
import CakeML.Prelude.Recursion
import CakeML.Prelude.RichList
import CakeML.Prelude.RichListSublist
import CakeML.Prelude.SemanticsSizes
import CakeML.Prelude.Specification
import CakeML.Prelude.Sptree
import CakeML.Prelude.String
import CakeML.Prelude.Toto
import CakeML.Prelude.Transfer
import CakeML.Prelude.Translator
import CakeML.Prelude.TypeDefinition
import CakeML.Prelude.WordDivision
import CakeML.Prelude.WordHexString
import CakeML.Prelude.WordShifts
import CakeML.Prelude.Words
import CakeML.Semantics.Ast
import CakeML.Semantics.Namespace
import CakeML.Semantics.SemanticPrimitives
import CakeML.Translator.MlProg
import CakeML.Translator.MlTranslator
import CakeML.Translator.StdPrelude
import CakeML.Translator.StdPreludeSaved
import CakeML.Prelude.M16Library
import CakeML.CvTranslator.Generated.CvLess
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

/- HOL4: delimits_next_v =
  Closure (merge_env basisProg_env_9 init_env) «v3»
    (Mat (Var (Short «v3»))
       [(Pcon (SOME (Short «[]»)) [],App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
         Log Orelse (App (Test Equal CharT) [Var (Short «v2»); Lit (Char #" ")])
           (Log Orelse (App (Test Equal CharT) [Var (Short «v2»); Lit (Char #"\t")])
              (Log Orelse (App (Test Equal CharT) [Var (Short «v2»); Lit (Char #"\n")])
                 (Log Orelse (App (Test Equal CharT) [Var (Short «v2»); Lit (Char #"(")])
                    (Log Orelse (App (Test Equal CharT) [Var (Short «v2»); Lit (Char #")")])
                       (Log Orelse (App (Test Equal CharT) [Var (Short «v2»); Lit (Char #"#")])
                          (App (Test Equal CharT) [Var (Short «v2»); Lit (Char #";")])))))))]) -/
def delimits_next_v : semanticPrimitives.v :=
  Closure (merge_env basisProg_env_9 init_env) (implode (lit "v3"))
    (Mat (ast.Ident («namespace».Short (implode (lit "v3"))))
      [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
          App (Test (Compare Leq) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Short (implode (lit "::")))) [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          Log Orelse
            (App (Test ast.Equal CharT)
              [ast.Ident («namespace».Short (implode (lit "v2"))), ast.Lit (ast.Char (CHR 32))])
            (Log Orelse
              (App (Test ast.Equal CharT)
                [ast.Ident («namespace».Short (implode (lit "v2"))), ast.Lit (ast.Char (CHR 9))])
              (Log Orelse
                (App (Test ast.Equal CharT)
                  [ast.Ident («namespace».Short (implode (lit "v2"))), ast.Lit (ast.Char (CHR 10))])
                (Log Orelse
                  (App (Test ast.Equal CharT)
                    [ast.Ident («namespace».Short (implode (lit "v2"))), ast.Lit (ast.Char (CHR 40))])
                  (Log Orelse
                    (App (Test ast.Equal CharT)
                      [ast.Ident («namespace».Short (implode (lit "v2"))), ast.Lit (ast.Char (CHR 41))])
                    (Log Orelse
                      (App (Test ast.Equal CharT)
                        [ast.Ident («namespace».Short (implode (lit "v2"))), ast.Lit (ast.Char (CHR 35))])
                      (App (Test ast.Equal CharT)
                        [ast.Ident («namespace».Short (implode (lit "v2"))), ast.Lit (ast.Char (CHR 59))])))))))])

/- HOL4: scheme_compilerProg_env = write «delimits_next» delimits_next_v basisProg_env_9 -/
def scheme_compilerProg_env : sem_env semanticPrimitives.v :=
  write (implode (lit "delimits_next")) delimits_next_v basisProg_env_9

/- HOL4: read_bool_v =
  Closure (merge_env scheme_compilerProg_env init_env) «v7»
    (Mat (Var (Short «v7»))
       [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Short «::»)) [Pvar «v6»; Pvar «v5»],
         If (App (Test Equal CharT) [Var (Short «v6»); Lit (Char #"#")])
           (Mat (Var (Short «v5»))
              [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «None»)) []);
               (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
                If (App Opapp [Var (Short «delimits_next»); Var (Short «v1»)])
                  (If
                     (Log Orelse (App (Test Equal CharT) [Var (Short «v2»); Lit (Char #"t")])
                        (App (Test Equal CharT) [Var (Short «v2»); Lit (Char #"T")]))
                     (Con (SOME (Short «Some»))
                        [Con NONE [App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]; Var (Short «v1»)]])
                     (If
                        (Log Orelse (App (Test Equal CharT) [Var (Short «v2»); Lit (Char #"f")])
                           (App (Test Equal CharT) [Var (Short «v2»); Lit (Char #"F")]))
                        (Con (SOME (Short «Some»))
                           [Con NONE [App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]; Var (Short «v1»)]])
                        (Con (SOME (Short «None»)) []))) (Con (SOME (Short «None»)) []))])
           (If (App (Test Equal CharT) [Var (Short «v6»); Lit (Char #"#")])
              (Mat (Var (Short «v5»))
                 [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «None»)) []);
                  (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
                   If (App Opapp [Var (Short «delimits_next»); Var (Short «v3»)])
                     (If
                        (Log Orelse (App (Test Equal CharT) [Var (Short «v4»); Lit (Char #"t")])
                           (App (Test Equal CharT) [Var (Short «v4»); Lit (Char #"T")]))
                        (Con (SOME (Short «Some»))
                           [Con NONE [App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]; Var (Short «v3»)]])
                        (If
                           (Log Orelse (App (Test Equal CharT) [Var (Short «v4»); Lit (Char #"f")])
                              (App (Test Equal CharT) [Var (Short «v4»); Lit (Char #"F")]))
                           (Con (SOME (Short «Some»))
                              [Con NONE
                                 [App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]; Var (Short «v3»)]])
                           (Con (SOME (Short «None»)) []))) (Con (SOME (Short «None»)) []))])
              (Con (SOME (Short «None»)) [])))]) -/
def read_bool_v : semanticPrimitives.v :=
  Closure (merge_env scheme_compilerProg_env init_env) (implode (lit "v7"))
    (Mat (ast.Ident («namespace».Short (implode (lit "v7"))))
      [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Short (implode (lit "::")))) [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
          If
            (App (Test ast.Equal CharT)
              [ast.Ident («namespace».Short (implode (lit "v6"))), ast.Lit (ast.Char (CHR 35))])
            (Mat (ast.Ident («namespace».Short (implode (lit "v5"))))
              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                  Con (some («namespace».Short (implode (lit "None")))) []),
                (Pcon (some («namespace».Short (implode (lit "::"))))
                    [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                  If
                    (App Opapp
                      [ast.Ident («namespace».Short (implode (lit "delimits_next"))),
                        ast.Ident («namespace».Short (implode (lit "v1")))])
                    (If
                      (Log Orelse
                        (App (Test ast.Equal CharT)
                          [ast.Ident («namespace».Short (implode (lit "v2"))), ast.Lit (ast.Char (CHR 116))])
                        (App (Test ast.Equal CharT)
                          [ast.Ident («namespace».Short (implode (lit "v2"))), ast.Lit (ast.Char (CHR 84))]))
                      (Con (some («namespace».Short (implode (lit "Some"))))
                        [Con none
                            [App (Test (Compare Leq) IntT)
                                [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))],
                              ast.Ident («namespace».Short (implode (lit "v1")))]])
                      (If
                        (Log Orelse
                          (App (Test ast.Equal CharT)
                            [ast.Ident («namespace».Short (implode (lit "v2"))), ast.Lit (ast.Char (CHR 102))])
                          (App (Test ast.Equal CharT)
                            [ast.Ident («namespace».Short (implode (lit "v2"))), ast.Lit (ast.Char (CHR 70))]))
                        (Con (some («namespace».Short (implode (lit "Some"))))
                          [Con none
                              [App (Test (Compare Lt) IntT)
                                  [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))],
                                ast.Ident («namespace».Short (implode (lit "v1")))]])
                        (Con (some («namespace».Short (implode (lit "None")))) [])))
                    (Con (some («namespace».Short (implode (lit "None")))) []))])
            (If
              (App (Test ast.Equal CharT)
                [ast.Ident («namespace».Short (implode (lit "v6"))), ast.Lit (ast.Char (CHR 35))])
              (Mat (ast.Ident («namespace».Short (implode (lit "v5"))))
                [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                    Con (some («namespace».Short (implode (lit "None")))) []),
                  (Pcon (some («namespace».Short (implode (lit "::"))))
                      [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                    If
                      (App Opapp
                        [ast.Ident («namespace».Short (implode (lit "delimits_next"))),
                          ast.Ident («namespace».Short (implode (lit "v3")))])
                      (If
                        (Log Orelse
                          (App (Test ast.Equal CharT)
                            [ast.Ident («namespace».Short (implode (lit "v4"))), ast.Lit (ast.Char (CHR 116))])
                          (App (Test ast.Equal CharT)
                            [ast.Ident («namespace».Short (implode (lit "v4"))), ast.Lit (ast.Char (CHR 84))]))
                        (Con (some («namespace».Short (implode (lit "Some"))))
                          [Con none
                              [App (Test (Compare Leq) IntT)
                                  [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))],
                                ast.Ident («namespace».Short (implode (lit "v3")))]])
                        (If
                          (Log Orelse
                            (App (Test ast.Equal CharT)
                              [ast.Ident («namespace».Short (implode (lit "v4"))), ast.Lit (ast.Char (CHR 102))])
                            (App (Test ast.Equal CharT)
                              [ast.Ident («namespace».Short (implode (lit "v4"))), ast.Lit (ast.Char (CHR 70))]))
                          (Con (some («namespace».Short (implode (lit "Some"))))
                            [Con none
                                [App (Test (Compare Lt) IntT)
                                    [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))],
                                  ast.Ident («namespace».Short (implode (lit "v3")))]])
                          (Con (some («namespace».Short (implode (lit "None")))) [])))
                      (Con (some («namespace».Short (implode (lit "None")))) []))])
              (Con (some («namespace».Short (implode (lit "None")))) [])))])

/- HOL4: scheme_compilerProg_env_0 = write «read_bool» read_bool_v scheme_compilerProg_env -/
def scheme_compilerProg_env_0 : sem_env semanticPrimitives.v :=
  write (implode (lit "read_bool")) read_bool_v scheme_compilerProg_env

/- HOL4: read_num_v =
  Recclosure (merge_env scheme_compilerProg_env_0 init_env)
    [(«read_num»,«v7»,
      Fun «v6»
        (Fun «v5»
           (Fun «v8»
              (Fun «v4»
                 (Fun «v»
                    (Mat (Var (Short «v»))
                       [(Pcon (SOME (Short «[]»)) [],Raise (Con (SOME (Short «Bind»)) []));
                        (Pcon (SOME (Short «::»)) [Pvar «v3»; Pvar «v2»],
                         If
                           (Log Andalso
                              (App (Test (Compare Leq) IntT)
                                 [App (FromTo CharT IntT) [Var (Short «v7»)];
                                  App (FromTo CharT IntT) [Var (Short «v3»)]])
                              (App (Test (Compare Leq) IntT)
                                 [App (FromTo CharT IntT) [Var (Short «v3»)];
                                  App (FromTo CharT IntT) [Var (Short «v6»)]]))
                           (Let (SOME «v1»)
                              (App (Arith Add IntT)
                                 [App (Arith Mul IntT) [Var (Short «v5»); Var (Short «v4»)];
                                  App (Arith Sub IntT) [App (FromTo CharT IntT) [Var (Short «v3»)]; Var (Short «v8»)]])
                              (If (App Opapp [Var (Short «delimits_next»); Var (Short «v2»)])
                                 (Con (SOME (Short «Some»)) [Con NONE [Var (Short «v1»); Var (Short «v2»)]])
                                 (App Opapp
                                    [App Opapp
                                       [App Opapp
                                          [App Opapp
                                             [App Opapp
                                                [App Opapp [Var (Short «read_num»); Var (Short «v7»)]; Var (Short «v6»)];
                                              Var (Short «v5»)]; Var (Short «v8»)]; Var (Short «v1»)]; Var (Short «v2»)])))
                           (Con (SOME (Short «None»)) []))]))))))] «read_num» -/
def read_num_v : semanticPrimitives.v :=
  Recclosure (merge_env scheme_compilerProg_env_0 init_env)
    [(implode (lit "read_num"), implode (lit "v7"),
        Fun (implode (lit "v6"))
          (Fun (implode (lit "v5"))
            (Fun (implode (lit "v8"))
              (Fun (implode (lit "v4"))
                (Fun (implode (lit "v"))
                  (Mat (ast.Ident («namespace».Short (implode (lit "v"))))
                    [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                        Raise (Con (some («namespace».Short (implode (lit "Bind")))) [])),
                      (Pcon (some («namespace».Short (implode (lit "::"))))
                          [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
                        If
                          (Log Andalso
                            (App (Test (Compare Leq) IntT)
                              [App (FromTo CharT IntT) [ast.Ident («namespace».Short (implode (lit "v7")))],
                                App (FromTo CharT IntT) [ast.Ident («namespace».Short (implode (lit "v3")))]])
                            (App (Test (Compare Leq) IntT)
                              [App (FromTo CharT IntT) [ast.Ident («namespace».Short (implode (lit "v3")))],
                                App (FromTo CharT IntT) [ast.Ident («namespace».Short (implode (lit "v6")))]]))
                          (Let (some (implode (lit "v1")))
                            (App (Arith ast.Add IntT)
                              [App (Arith ast.Mul IntT)
                                  [ast.Ident («namespace».Short (implode (lit "v5"))),
                                    ast.Ident («namespace».Short (implode (lit "v4")))],
                                App (Arith ast.Sub IntT)
                                  [App (FromTo CharT IntT) [ast.Ident («namespace».Short (implode (lit "v3")))],
                                    ast.Ident («namespace».Short (implode (lit "v8")))]])
                            (If
                              (App Opapp
                                [ast.Ident («namespace».Short (implode (lit "delimits_next"))),
                                  ast.Ident («namespace».Short (implode (lit "v2")))])
                              (Con (some («namespace».Short (implode (lit "Some"))))
                                [Con none
                                    [ast.Ident («namespace».Short (implode (lit "v1"))),
                                      ast.Ident («namespace».Short (implode (lit "v2")))]])
                              (App Opapp
                                [App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [App Opapp
                                                [App Opapp
                                                    [ast.Ident («namespace».Short (implode (lit "read_num"))),
                                                      ast.Ident («namespace».Short (implode (lit "v7")))],
                                                  ast.Ident («namespace».Short (implode (lit "v6")))],
                                              ast.Ident («namespace».Short (implode (lit "v5")))],
                                          ast.Ident («namespace».Short (implode (lit "v8")))],
                                      ast.Ident («namespace».Short (implode (lit "v1")))],
                                  ast.Ident («namespace».Short (implode (lit "v2")))])))
                          (Con (some («namespace».Short (implode (lit "None")))) []))]))))))]
    (implode (lit "read_num"))

/- HOL4: scheme_compilerProg_env_1 = write «read_num» read_num_v scheme_compilerProg_env_0 -/
def scheme_compilerProg_env_1 : sem_env semanticPrimitives.v :=
  write (implode (lit "read_num")) read_num_v scheme_compilerProg_env_0

/- HOL4: read_word_v =
  Recclosure (merge_env scheme_compilerProg_env_1 init_env)
    [(«read_word»,«v»,
      Mat (Var (Short «v»))
        [(Pcon (SOME (Short «[]»)) [],Raise (Con (SOME (Short «Bind»)) []));
         (Pcon (SOME (Short «::»)) [Pvar «v5»; Pvar «v4»],
          If (App Opapp [Var (Short «delimits_next»); Var (Short «v4»)])
            (Con (SOME (Short «Some»))
               [Con NONE [Con (SOME (Short «::»)) [Var (Short «v5»); Con (SOME (Short «[]»)) []]; Var (Short «v4»)]])
            (Mat (App Opapp [Var (Short «read_word»); Var (Short «v4»)])
               [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                (Pcon (SOME (Short «Some»)) [Pvar «v3»],
                 Mat (Var (Short «v3»))
                   [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                     Con (SOME (Short «Some»))
                       [Con NONE [Con (SOME (Short «::»)) [Var (Short «v5»); Var (Short «v2»)]; Var (Short «v1»)]])])]))])]
    «read_word» -/
def read_word_v : semanticPrimitives.v :=
  Recclosure (merge_env scheme_compilerProg_env_1 init_env)
    [(implode (lit "read_word"), implode (lit "v"),
        Mat (ast.Ident («namespace».Short (implode (lit "v"))))
          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
              Raise (Con (some («namespace».Short (implode (lit "Bind")))) [])),
            (Pcon (some («namespace».Short (implode (lit "::"))))
                [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
              If
                (App Opapp
                  [ast.Ident («namespace».Short (implode (lit "delimits_next"))),
                    ast.Ident («namespace».Short (implode (lit "v4")))])
                (Con (some («namespace».Short (implode (lit "Some"))))
                  [Con none
                      [Con (some («namespace».Short (implode (lit "::"))))
                          [ast.Ident («namespace».Short (implode (lit "v5"))),
                            Con (some («namespace».Short (implode (lit "[]")))) []],
                        ast.Ident («namespace».Short (implode (lit "v4")))]])
                (Mat
                  (App Opapp
                    [ast.Ident («namespace».Short (implode (lit "read_word"))),
                      ast.Ident («namespace».Short (implode (lit "v4")))])
                  [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                      Con (some («namespace».Short (implode (lit "None")))) []),
                    (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v3"))],
                      Mat (ast.Ident («namespace».Short (implode (lit "v3"))))
                        [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                            Con (some («namespace».Short (implode (lit "Some"))))
                              [Con none
                                  [Con (some («namespace».Short (implode (lit "::"))))
                                      [ast.Ident («namespace».Short (implode (lit "v5"))),
                                        ast.Ident («namespace».Short (implode (lit "v2")))],
                                    ast.Ident («namespace».Short (implode (lit "v1")))]])])]))])]
    (implode (lit "read_word"))

/- HOL4: scheme_compilerProg_env_2 = write «read_word» read_word_v scheme_compilerProg_env_1 -/
def scheme_compilerProg_env_2 : sem_env semanticPrimitives.v :=
  write (implode (lit "read_word")) read_word_v scheme_compilerProg_env_1

/- HOL4: end_line_v =
  Recclosure (merge_env scheme_compilerProg_env_2 init_env)
    [(«end_line»,«v3»,
      Mat (Var (Short «v3»))
        [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
         (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
          If (App (Test Equal CharT) [Var (Short «v2»); Lit (Char #"\n")]) (Var (Short «v1»))
            (App Opapp [Var (Short «end_line»); Var (Short «v1»)]))])] «end_line» -/
def end_line_v : semanticPrimitives.v :=
  Recclosure (merge_env scheme_compilerProg_env_2 init_env)
    [(implode (lit "end_line"), implode (lit "v3"),
        Mat (ast.Ident («namespace».Short (implode (lit "v3"))))
          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
              Con (some («namespace».Short (implode (lit "[]")))) []),
            (Pcon (some («namespace».Short (implode (lit "::"))))
                [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
              If
                (App (Test ast.Equal CharT)
                  [ast.Ident («namespace».Short (implode (lit "v2"))), ast.Lit (ast.Char (CHR 10))])
                (ast.Ident («namespace».Short (implode (lit "v1"))))
                (App Opapp
                  [ast.Ident («namespace».Short (implode (lit "end_line"))),
                    ast.Ident («namespace».Short (implode (lit "v1")))]))])]
    (implode (lit "end_line"))

/- HOL4: scheme_compilerProg_env_3 = write «end_line» end_line_v scheme_compilerProg_env_2 -/
def scheme_compilerProg_env_3 : sem_env semanticPrimitives.v :=
  write (implode (lit "end_line")) end_line_v scheme_compilerProg_env_2

/- HOL4: scheme_compilerProg_env_4 =
  write_cons «Word» (1,TypeStamp «Word» 41 9)
    (write_cons «Bool» (1,TypeStamp «Bool» 41 8)
       (write_cons «Times» (0,TypeStamp «Times» 41 7)
          (write_cons «Minus» (0,TypeStamp «Minus» 41 6)
             (write_cons «Plus» (0,TypeStamp «Plus» 41 5)
                (write_cons «Quote» (1,TypeStamp «Quote» 41 4)
                   (write_cons «Num» (1,TypeStamp «Num» 41 3)
                      (write_cons «Dot» (0,TypeStamp «Dot» 41 2)
                         (write_cons «Close» (0,TypeStamp «Close» 41 1)
                            (write_cons «Open» (0,TypeStamp «Open» 41 0) scheme_compilerProg_env_3))))))))) -/
def scheme_compilerProg_env_4 : sem_env semanticPrimitives.v :=
  write_cons (implode (lit "Word")) (1, TypeStamp (implode (lit "Word")) 41 9)
    (write_cons (implode (lit "Bool")) (1, TypeStamp (implode (lit "Bool")) 41 8)
      (write_cons (implode (lit "Times")) (0, TypeStamp (implode (lit "Times")) 41 7)
        (write_cons (implode (lit "Minus")) (0, TypeStamp (implode (lit "Minus")) 41 6)
          (write_cons (implode (lit "Plus")) (0, TypeStamp (implode (lit "Plus")) 41 5)
            (write_cons (implode (lit "Quote")) (1, TypeStamp (implode (lit "Quote")) 41 4)
              (write_cons (implode (lit "Num")) (1, TypeStamp (implode (lit "Num")) 41 3)
                (write_cons (implode (lit "Dot")) (0, TypeStamp (implode (lit "Dot")) 41 2)
                  (write_cons (implode (lit "Close")) (0, TypeStamp (implode (lit "Close")) 41 1)
                    (write_cons (implode (lit "Open")) (0, TypeStamp (implode (lit "Open")) 41 0)
                      scheme_compilerProg_env_3)))))))))

/- HOL4: lex_v =
  Recclosure (merge_env scheme_compilerProg_env_4 init_env)
    [(«lex»,«v12»,
      Fun «v13»
        (Mat (Var (Short «v12»))
           [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «Inr»)) [Var (Short «v13»)]);
            (Pcon (SOME (Short «::»)) [Pvar «v11»; Pvar «v10»],
             If
               (Log Orelse (App (Test Equal CharT) [Var (Short «v11»); Lit (Char #" ")])
                  (Log Orelse (App (Test Equal CharT) [Var (Short «v11»); Lit (Char #"\t")])
                     (App (Test Equal CharT) [Var (Short «v11»); Lit (Char #"\n")])))
               (App Opapp [App Opapp [Var (Short «lex»); Var (Short «v10»)]; Var (Short «v13»)])
               (If (App (Test Equal CharT) [Var (Short «v11»); Lit (Char #";")])
                  (App Opapp
                     [App Opapp [Var (Short «lex»); App Opapp [Var (Short «end_line»); Var (Short «v10»)]];
                      Var (Short «v13»)])
                  (If (App (Test Equal CharT) [Var (Short «v11»); Lit (Char #".")])
                     (App Opapp
                        [App Opapp [Var (Short «lex»); Var (Short «v10»)];
                         Con (SOME (Short «::»)) [Con (SOME (Short «Dot»)) []; Var (Short «v13»)]])
                     (If (App (Test Equal CharT) [Var (Short «v11»); Lit (Char #"(")])
                        (App Opapp
                           [App Opapp [Var (Short «lex»); Var (Short «v10»)];
                            Con (SOME (Short «::»)) [Con (SOME (Short «Open»)) []; Var (Short «v13»)]])
                        (If (App (Test Equal CharT) [Var (Short «v11»); Lit (Char #")")])
                           (App Opapp
                              [App Opapp [Var (Short «lex»); Var (Short «v10»)];
                               Con (SOME (Short «::»)) [Con (SOME (Short «Close»)) []; Var (Short «v13»)]])
                           (If (App (Test Equal CharT) [Var (Short «v11»); Lit (Char #"+")])
                              (App Opapp
                                 [App Opapp [Var (Short «lex»); Var (Short «v10»)];
                                  Con (SOME (Short «::»)) [Con (SOME (Short «Plus»)) []; Var (Short «v13»)]])
                              (If (App (Test Equal CharT) [Var (Short «v11»); Lit (Char #"-")])
                                 (App Opapp
                                    [App Opapp [Var (Short «lex»); Var (Short «v10»)];
                                     Con (SOME (Short «::»)) [Con (SOME (Short «Minus»)) []; Var (Short «v13»)]])
                                 (If (App (Test Equal CharT) [Var (Short «v11»); Lit (Char #"*")])
                                    (App Opapp
                                       [App Opapp [Var (Short «lex»); Var (Short «v10»)];
                                        Con (SOME (Short «::»)) [Con (SOME (Short «Times»)) []; Var (Short «v13»)]])
                                    (Mat
                                       (App Opapp
                                          [Var (Short «read_bool»);
                                           Con (SOME (Short «::»)) [Var (Short «v11»); Var (Short «v10»)]])
                                       [(Pcon (SOME (Short «None»)) [],
                                         Mat
                                           (App Opapp
                                              [App Opapp
                                                 [App Opapp
                                                    [App Opapp
                                                       [App Opapp
                                                          [App Opapp [Var (Short «read_num»); Lit (Char #"0")];
                                                           Lit (Char #"9")]; Lit (IntLit 10)]; Lit (IntLit 48)];
                                                  Lit (IntLit 0)];
                                               Con (SOME (Short «::»)) [Var (Short «v11»); Var (Short «v10»)]])
                                           [(Pcon (SOME (Short «None»)) [],
                                             Mat
                                               (App Opapp
                                                  [Var (Short «read_word»);
                                                   Con (SOME (Short «::»)) [Var (Short «v11»); Var (Short «v10»)]])
                                               [(Pcon (SOME (Short «None»)) [],
                                                 Con (SOME (Short «Inl»))
                                                   [Con (SOME (Short «::»))
                                                      [Lit (Char #"F");
                                                       Con (SOME (Short «::»))
                                                         [Lit (Char #"a");
                                                          Con (SOME (Short «::»))
                                                            [Lit (Char #"i");
                                                             Con (SOME (Short «::»))
                                                               [Lit (Char #"l");
                                                                Con (SOME (Short «::»))
                                                                  [Lit (Char #"e");
                                                                   Con (SOME (Short «::»))
                                                                     [Lit (Char #"d");
                                                                      Con (SOME (Short «::»))
                                                                        [Lit (Char #" ");
                                                                         Con (SOME (Short «::»))
                                                                           [Lit (Char #"t");
                                                                            Con (SOME (Short «::»))
                                                                              [Lit (Char #"o");
                                                                               Con (SOME (Short «::»))
                                                                                 [Lit (Char #" ");
                                                                                  Con (SOME (Short «::»))
                                                                                    [Lit (Char #"p");
                                                                                     Con (SOME (Short «::»))
                                                                                       [Lit (Char #"a");
                                                                                        Con (SOME (Short «::»))
                                                                                          [Lit (Char #"r");
                                                                                           Con (SOME (Short «::»))
                                                                                             [Lit (Char #"s");
                                                                                              Con (SOME (Short «::»))
                                                                                                [Lit (Char #"e");
                                                                                                 Con (SOME (Short «::»))
                                                                                                   [Lit (Char #" ");
                                                                                                    Con
                                                                                                      (SOME (Short «::»))
                                                                                                      [Lit (Char #"a");
                                                                                                       Con
                                                                                                         (SOME
                                                                                                            (Short «::»))
                                                                                                         [Lit
                                                                                                            (Char #"t");
                                                                                                          Con
                                                                                                            (SOME
                                                                                                               (Short
                                                                                                                  «::»))
                                                                                                            [Lit
                                                                                                               (Char
                                                                                                                  #" ");
                                                                                                             Con
                                                                                                               (SOME
                                                                                                                  (Short
                                                                                                                     «::»))
                                                                                                               [Lit
                                                                                                                  (Char
                                                                                                                     #"c");
                                                                                                                Con
                                                                                                                  (SOME
                                                                                                                     (Short
                                                                                                                        «::»))
                                                                                                                  [Lit
                                                                                                                     (Char
                                                                                                                        #"h");
                                                                                                                   Con
                                                                                                                     (SOME
                                                                                                                        (Short
                                                                                                                           «::»))
                                                                                                                     [Lit
                                                                                                                        (Char
                                                                                                                           #"a");
                                                                                                                      Con
                                                                                                                        (SOME
                                                                                                                           (Short
                                                                                                                              «::»))
                                                                                                                        [Lit
                                                                                                                           (Char
                                                                                                                              #"r");
                                                                                                                         Con
                                                                                                                           (SOME
                                                                                                                              (Short
                                                                                                                                 «::»))
                                                                                                                           [Lit
                                                                                                                              (Char
                                                                                                                                 #"a");
                                                                                                                            Con
                                                                                                                              (SOME
                                                                                                                                 (Short
                                                                                                                                    «::»))
                                                                                                                              [Lit
                                                                                                                                 (Char
                                                                                                                                    #"c");
                                                                                                                               Con
                                                                                                                                 (SOME
                                                                                                                                    (Short
                                                                                                                                       «::»))
                                                                                                                                 [Lit
                                                                                                                                    (Char
                                                                                                                                       #"t");
                                                                                                                                  Con
                                                                                                                                    (SOME
                                                                                                                                       (Short
                                                                                                                                          «::»))
                                                                                                                                    [Lit
                                                                                                                                       (Char
                                                                                                                                          #"e");
                                                                                                                                     Con
                                                                                                                                       (SOME
                                                                                                                                          (Short
                                                                                                                                             «::»))
                                                                                                                                       [Lit
                                                                                                                                          (Char
                                                                                                                                             #"r");
                                                                                                                                        Con
                                                                                                                                          (SOME
                                                                                                                                             (Short
                                                                                                                                                «::»))
                                                                                                                                          [Lit
                                                                                                                                             (Char
                                                                                                                                                #" ");
                                                                                                                                           Con
                                                                                                                                             (SOME
                                                                                                                                                (Short
                                                                                                                                                   «::»))
                                                                                                                                             [Var
                                                                                                                                                (Short
                                                                                                                                                   «v11»);
                                                                                                                                              Con
                                                                                                                                                (SOME
                                                                                                                                                   (Short
                                                                                                                                                      «[]»))
                                                                                                                                                []]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]);
                                                (Pcon (SOME (Short «Some»)) [Pvar «v3»],
                                                 Mat (Var (Short «v3»))
                                                   [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                                                     App Opapp
                                                       [App Opapp [Var (Short «lex»); Var (Short «v1»)];
                                                        Con (SOME (Short «::»))
                                                          [Con (SOME (Short «Word»)) [Var (Short «v2»)];
                                                           Var (Short «v13»)]])])]);
                                            (Pcon (SOME (Short «Some»)) [Pvar «v6»],
                                             Mat (Var (Short «v6»))
                                               [(Pcon NONE [Pvar «v5»; Pvar «v4»],
                                                 App Opapp
                                                   [App Opapp [Var (Short «lex»); Var (Short «v4»)];
                                                    Con (SOME (Short «::»))
                                                      [Con (SOME (Short «Num»)) [Var (Short «v5»)]; Var (Short «v13»)]])])]);
                                        (Pcon (SOME (Short «Some»)) [Pvar «v9»],
                                         Mat (Var (Short «v9»))
                                           [(Pcon NONE [Pvar «v8»; Pvar «v7»],
                                             App Opapp
                                               [App Opapp [Var (Short «lex»); Var (Short «v7»)];
                                                Con (SOME (Short «::»))
                                                  [Con (SOME (Short «Bool»)) [Var (Short «v8»)]; Var (Short «v13»)]])])])))))))))]))]
    «lex» -/
def lex_v : semanticPrimitives.v :=
  Recclosure (merge_env scheme_compilerProg_env_4 init_env)
    [(implode (lit "lex"), implode (lit "v12"),
        Fun (implode (lit "v13"))
          (Mat (ast.Ident («namespace».Short (implode (lit "v12"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                Con (some («namespace».Short (implode (lit "Inr"))))
                  [ast.Ident («namespace».Short (implode (lit "v13")))]),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v11")), Pvar (implode (lit "v10"))],
                If
                  (Log Orelse
                    (App (Test ast.Equal CharT)
                      [ast.Ident («namespace».Short (implode (lit "v11"))), ast.Lit (ast.Char (CHR 32))])
                    (Log Orelse
                      (App (Test ast.Equal CharT)
                        [ast.Ident («namespace».Short (implode (lit "v11"))), ast.Lit (ast.Char (CHR 9))])
                      (App (Test ast.Equal CharT)
                        [ast.Ident («namespace».Short (implode (lit "v11"))), ast.Lit (ast.Char (CHR 10))])))
                  (App Opapp
                    [App Opapp
                        [ast.Ident («namespace».Short (implode (lit "lex"))),
                          ast.Ident («namespace».Short (implode (lit "v10")))],
                      ast.Ident («namespace».Short (implode (lit "v13")))])
                  (If
                    (App (Test ast.Equal CharT)
                      [ast.Ident («namespace».Short (implode (lit "v11"))), ast.Lit (ast.Char (CHR 59))])
                    (App Opapp
                      [App Opapp
                          [ast.Ident («namespace».Short (implode (lit "lex"))),
                            App Opapp
                              [ast.Ident («namespace».Short (implode (lit "end_line"))),
                                ast.Ident («namespace».Short (implode (lit "v10")))]],
                        ast.Ident («namespace».Short (implode (lit "v13")))])
                    (If
                      (App (Test ast.Equal CharT)
                        [ast.Ident («namespace».Short (implode (lit "v11"))), ast.Lit (ast.Char (CHR 46))])
                      (App Opapp
                        [App Opapp
                            [ast.Ident («namespace».Short (implode (lit "lex"))),
                              ast.Ident («namespace».Short (implode (lit "v10")))],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Con (some («namespace».Short (implode (lit "Dot")))) [],
                              ast.Ident («namespace».Short (implode (lit "v13")))]])
                      (If
                        (App (Test ast.Equal CharT)
                          [ast.Ident («namespace».Short (implode (lit "v11"))), ast.Lit (ast.Char (CHR 40))])
                        (App Opapp
                          [App Opapp
                              [ast.Ident («namespace».Short (implode (lit "lex"))),
                                ast.Ident («namespace».Short (implode (lit "v10")))],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con (some («namespace».Short (implode (lit "Open")))) [],
                                ast.Ident («namespace».Short (implode (lit "v13")))]])
                        (If
                          (App (Test ast.Equal CharT)
                            [ast.Ident («namespace».Short (implode (lit "v11"))), ast.Lit (ast.Char (CHR 41))])
                          (App Opapp
                            [App Opapp
                                [ast.Ident («namespace».Short (implode (lit "lex"))),
                                  ast.Ident («namespace».Short (implode (lit "v10")))],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Con (some («namespace».Short (implode (lit "Close")))) [],
                                  ast.Ident («namespace».Short (implode (lit "v13")))]])
                          (If
                            (App (Test ast.Equal CharT)
                              [ast.Ident («namespace».Short (implode (lit "v11"))), ast.Lit (ast.Char (CHR 43))])
                            (App Opapp
                              [App Opapp
                                  [ast.Ident («namespace».Short (implode (lit "lex"))),
                                    ast.Ident («namespace».Short (implode (lit "v10")))],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Con (some («namespace».Short (implode (lit "Plus")))) [],
                                    ast.Ident («namespace».Short (implode (lit "v13")))]])
                            (If
                              (App (Test ast.Equal CharT)
                                [ast.Ident («namespace».Short (implode (lit "v11"))), ast.Lit (ast.Char (CHR 45))])
                              (App Opapp
                                [App Opapp
                                    [ast.Ident («namespace».Short (implode (lit "lex"))),
                                      ast.Ident («namespace».Short (implode (lit "v10")))],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Con (some («namespace».Short (implode (lit "Minus")))) [],
                                      ast.Ident («namespace».Short (implode (lit "v13")))]])
                              (If
                                (App (Test ast.Equal CharT)
                                  [ast.Ident («namespace».Short (implode (lit "v11"))), ast.Lit (ast.Char (CHR 42))])
                                (App Opapp
                                  [App Opapp
                                      [ast.Ident («namespace».Short (implode (lit "lex"))),
                                        ast.Ident («namespace».Short (implode (lit "v10")))],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Con (some («namespace».Short (implode (lit "Times")))) [],
                                        ast.Ident («namespace».Short (implode (lit "v13")))]])
                                (Mat
                                  (App Opapp
                                    [ast.Ident («namespace».Short (implode (lit "read_bool"))),
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [ast.Ident («namespace».Short (implode (lit "v11"))),
                                          ast.Ident («namespace».Short (implode (lit "v10")))]])
                                  [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                      Mat
                                        (App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [App Opapp
                                                      [App Opapp
                                                          [App Opapp
                                                              [ast.Ident («namespace».Short (implode (lit "read_num"))),
                                                                ast.Lit (ast.Char (CHR 48))],
                                                            ast.Lit (ast.Char (CHR 57))],
                                                        ast.Lit (IntLit (int_of_num 10))],
                                                    ast.Lit (IntLit (int_of_num 48))],
                                                ast.Lit (IntLit (int_of_num 0))],
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [ast.Ident («namespace».Short (implode (lit "v11"))),
                                                ast.Ident («namespace».Short (implode (lit "v10")))]])
                                        [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                            Mat
                                              (App Opapp
                                                [ast.Ident («namespace».Short (implode (lit "read_word"))),
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [ast.Ident («namespace».Short (implode (lit "v11"))),
                                                      ast.Ident («namespace».Short (implode (lit "v10")))]])
                                              [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                                  Con (some («namespace».Short (implode (lit "Inl"))))
                                                    [Con (some («namespace».Short (implode (lit "::"))))
                                                        [ast.Lit (ast.Char (CHR 70)),
                                                          Con (some («namespace».Short (implode (lit "::"))))
                                                            [ast.Lit (ast.Char (CHR 97)),
                                                              Con (some («namespace».Short (implode (lit "::"))))
                                                                [ast.Lit (ast.Char (CHR 105)),
                                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                                    [ast.Lit (ast.Char (CHR 108)),
                                                                      Con
                                                                        (some («namespace».Short (implode (lit "::"))))
                                                                        [ast.Lit (ast.Char (CHR 101)),
                                                                          Con
                                                                            (some
                                                                              («namespace».Short (implode (lit "::"))))
                                                                            [ast.Lit (ast.Char (CHR 100)),
                                                                              Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "::"))))
                                                                                [ast.Lit (ast.Char (CHR 32)),
                                                                                  Con
                                                                                    (some
                                                                                      («namespace».Short
                                                                                        (implode (lit "::"))))
                                                                                    [ast.Lit (ast.Char (CHR 116)),
                                                                                      Con
                                                                                        (some
                                                                                          («namespace».Short
                                                                                            (implode (lit "::"))))
                                                                                        [ast.Lit (ast.Char (CHR 111)),
                                                                                          Con
                                                                                            (some
                                                                                              («namespace».Short
                                                                                                (implode (lit "::"))))
                                                                                            [ast.Lit
                                                                                                (ast.Char (CHR 32)),
                                                                                              Con
                                                                                                (some
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "::"))))
                                                                                                [ast.Lit
                                                                                                    (ast.Char
                                                                                                      (CHR 112)),
                                                                                                  Con
                                                                                                    (some
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit "::"))))
                                                                                                    [ast.Lit
                                                                                                        (ast.Char
                                                                                                          (CHR 97)),
                                                                                                      Con
                                                                                                        (some
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "::"))))
                                                                                                        [ast.Lit
                                                                                                            (ast.Char
                                                                                                              (CHR
                                                                                                                114)),
                                                                                                          Con
                                                                                                            (some
                                                                                                              («namespace».Short
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "::"))))
                                                                                                            [ast.Lit
                                                                                                                (ast.Char
                                                                                                                  (CHR
                                                                                                                    115)),
                                                                                                              Con
                                                                                                                (some
                                                                                                                  («namespace».Short
                                                                                                                    (implode
                                                                                                                      (lit
                                                                                                                        "::"))))
                                                                                                                [ast.Lit
                                                                                                                    (ast.Char
                                                                                                                      (CHR
                                                                                                                        101)),
                                                                                                                  Con
                                                                                                                    (some
                                                                                                                      («namespace».Short
                                                                                                                        (implode
                                                                                                                          (lit
                                                                                                                            "::"))))
                                                                                                                    [ast.Lit
                                                                                                                        (ast.Char
                                                                                                                          (CHR
                                                                                                                            32)),
                                                                                                                      Con
                                                                                                                        (some
                                                                                                                          («namespace».Short
                                                                                                                            (implode
                                                                                                                              (lit
                                                                                                                                "::"))))
                                                                                                                        [ast.Lit
                                                                                                                            (ast.Char
                                                                                                                              (CHR
                                                                                                                                97)),
                                                                                                                          Con
                                                                                                                            (some
                                                                                                                              («namespace».Short
                                                                                                                                (implode
                                                                                                                                  (lit
                                                                                                                                    "::"))))
                                                                                                                            [ast.Lit
                                                                                                                                (ast.Char
                                                                                                                                  (CHR
                                                                                                                                    116)),
                                                                                                                              Con
                                                                                                                                (some
                                                                                                                                  («namespace».Short
                                                                                                                                    (implode
                                                                                                                                      (lit
                                                                                                                                        "::"))))
                                                                                                                                [ast.Lit
                                                                                                                                    (ast.Char
                                                                                                                                      (CHR
                                                                                                                                        32)),
                                                                                                                                  Con
                                                                                                                                    (some
                                                                                                                                      («namespace».Short
                                                                                                                                        (implode
                                                                                                                                          (lit
                                                                                                                                            "::"))))
                                                                                                                                    [ast.Lit
                                                                                                                                        (ast.Char
                                                                                                                                          (CHR
                                                                                                                                            99)),
                                                                                                                                      Con
                                                                                                                                        (some
                                                                                                                                          («namespace».Short
                                                                                                                                            (implode
                                                                                                                                              (lit
                                                                                                                                                "::"))))
                                                                                                                                        [ast.Lit
                                                                                                                                            (ast.Char
                                                                                                                                              (CHR
                                                                                                                                                104)),
                                                                                                                                          Con
                                                                                                                                            (some
                                                                                                                                              («namespace».Short
                                                                                                                                                (implode
                                                                                                                                                  (lit
                                                                                                                                                    "::"))))
                                                                                                                                            [ast.Lit
                                                                                                                                                (ast.Char
                                                                                                                                                  (CHR
                                                                                                                                                    97)),
                                                                                                                                              Con
                                                                                                                                                (some
                                                                                                                                                  («namespace».Short
                                                                                                                                                    (implode
                                                                                                                                                      (lit
                                                                                                                                                        "::"))))
                                                                                                                                                [ast.Lit
                                                                                                                                                    (ast.Char
                                                                                                                                                      (CHR
                                                                                                                                                        114)),
                                                                                                                                                  Con
                                                                                                                                                    (some
                                                                                                                                                      («namespace».Short
                                                                                                                                                        (implode
                                                                                                                                                          (lit
                                                                                                                                                            "::"))))
                                                                                                                                                    [ast.Lit
                                                                                                                                                        (ast.Char
                                                                                                                                                          (CHR
                                                                                                                                                            97)),
                                                                                                                                                      Con
                                                                                                                                                        (some
                                                                                                                                                          («namespace».Short
                                                                                                                                                            (implode
                                                                                                                                                              (lit
                                                                                                                                                                "::"))))
                                                                                                                                                        [ast.Lit
                                                                                                                                                            (ast.Char
                                                                                                                                                              (CHR
                                                                                                                                                                99)),
                                                                                                                                                          Con
                                                                                                                                                            (some
                                                                                                                                                              («namespace».Short
                                                                                                                                                                (implode
                                                                                                                                                                  (lit
                                                                                                                                                                    "::"))))
                                                                                                                                                            [ast.Lit
                                                                                                                                                                (ast.Char
                                                                                                                                                                  (CHR
                                                                                                                                                                    116)),
                                                                                                                                                              Con
                                                                                                                                                                (some
                                                                                                                                                                  («namespace».Short
                                                                                                                                                                    (implode
                                                                                                                                                                      (lit
                                                                                                                                                                        "::"))))
                                                                                                                                                                [ast.Lit
                                                                                                                                                                    (ast.Char
                                                                                                                                                                      (CHR
                                                                                                                                                                        101)),
                                                                                                                                                                  Con
                                                                                                                                                                    (some
                                                                                                                                                                      («namespace».Short
                                                                                                                                                                        (implode
                                                                                                                                                                          (lit
                                                                                                                                                                            "::"))))
                                                                                                                                                                    [ast.Lit
                                                                                                                                                                        (ast.Char
                                                                                                                                                                          (CHR
                                                                                                                                                                            114)),
                                                                                                                                                                      Con
                                                                                                                                                                        (some
                                                                                                                                                                          («namespace».Short
                                                                                                                                                                            (implode
                                                                                                                                                                              (lit
                                                                                                                                                                                "::"))))
                                                                                                                                                                        [ast.Lit
                                                                                                                                                                            (ast.Char
                                                                                                                                                                              (CHR
                                                                                                                                                                                32)),
                                                                                                                                                                          Con
                                                                                                                                                                            (some
                                                                                                                                                                              («namespace».Short
                                                                                                                                                                                (implode
                                                                                                                                                                                  (lit
                                                                                                                                                                                    "::"))))
                                                                                                                                                                            [ast.Ident
                                                                                                                                                                                («namespace».Short
                                                                                                                                                                                  (implode
                                                                                                                                                                                    (lit
                                                                                                                                                                                      "v11"))),
                                                                                                                                                                              Con
                                                                                                                                                                                (some
                                                                                                                                                                                  («namespace».Short
                                                                                                                                                                                    (implode
                                                                                                                                                                                      (lit
                                                                                                                                                                                        "[]"))))
                                                                                                                                                                                []]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]),
                                                (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                    [Pvar (implode (lit "v3"))],
                                                  Mat (ast.Ident («namespace».Short (implode (lit "v3"))))
                                                    [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                                                        App Opapp
                                                          [App Opapp
                                                              [ast.Ident («namespace».Short (implode (lit "lex"))),
                                                                ast.Ident («namespace».Short (implode (lit "v1")))],
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [Con (some («namespace».Short (implode (lit "Word"))))
                                                                  [ast.Ident («namespace».Short (implode (lit "v2")))],
                                                                ast.Ident
                                                                  («namespace».Short (implode (lit "v13")))]])])]),
                                          (Pcon (some («namespace».Short (implode (lit "Some"))))
                                              [Pvar (implode (lit "v6"))],
                                            Mat (ast.Ident («namespace».Short (implode (lit "v6"))))
                                              [(Pcon none [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                                                  App Opapp
                                                    [App Opapp
                                                        [ast.Ident («namespace».Short (implode (lit "lex"))),
                                                          ast.Ident («namespace».Short (implode (lit "v4")))],
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [Con (some («namespace».Short (implode (lit "Num"))))
                                                            [ast.Ident («namespace».Short (implode (lit "v5")))],
                                                          ast.Ident («namespace».Short (implode (lit "v13")))]])])]),
                                    (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v9"))],
                                      Mat (ast.Ident («namespace».Short (implode (lit "v9"))))
                                        [(Pcon none [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
                                            App Opapp
                                              [App Opapp
                                                  [ast.Ident («namespace».Short (implode (lit "lex"))),
                                                    ast.Ident («namespace».Short (implode (lit "v7")))],
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Con (some («namespace».Short (implode (lit "Bool"))))
                                                      [ast.Ident («namespace».Short (implode (lit "v8")))],
                                                    ast.Ident
                                                      («namespace».Short (implode (lit "v13")))]])])])))))))))]))]
    (implode (lit "lex"))

/- HOL4: scheme_compilerProg_env_5 = write «lex» lex_v scheme_compilerProg_env_4 -/
def scheme_compilerProg_env_5 : sem_env semanticPrimitives.v :=
  write (implode (lit "lex")) lex_v scheme_compilerProg_env_4

/- HOL4: lexer_v =
  Closure (merge_env scheme_compilerProg_env_5 init_env) «v1»
    (App Opapp [App Opapp [Var (Short «lex»); Var (Short «v1»)]; Con (SOME (Short «[]»)) []]) -/
def lexer_v : semanticPrimitives.v :=
  Closure (merge_env scheme_compilerProg_env_5 init_env) (implode (lit "v1"))
    (App Opapp
      [App Opapp
          [ast.Ident («namespace».Short (implode (lit "lex"))), ast.Ident («namespace».Short (implode (lit "v1")))],
        Con (some («namespace».Short (implode (lit "[]")))) []])

/- HOL4: scheme_compilerProg_env_6 = write «lexer» lexer_v scheme_compilerProg_env_5 -/
def scheme_compilerProg_env_6 : sem_env semanticPrimitives.v :=
  write (implode (lit "lexer")) lexer_v scheme_compilerProg_env_5

/- HOL4: scheme_compilerProg_env_7 =
  write_cons «Nil_1» (0,TypeStamp «Nil_1» 42 4)
    (write_cons «Word_1» (1,TypeStamp «Word_1» 42 3)
       (write_cons «Bool_1» (1,TypeStamp «Bool_1» 42 2)
          (write_cons «Num_1» (1,TypeStamp «Num_1» 42 1)
             (write_cons «Pair» (2,TypeStamp «Pair» 42 0) scheme_compilerProg_env_6)))) -/
def scheme_compilerProg_env_7 : sem_env semanticPrimitives.v :=
  write_cons (implode (lit "Nil_1")) (0, TypeStamp (implode (lit "Nil_1")) 42 4)
    (write_cons (implode (lit "Word_1")) (1, TypeStamp (implode (lit "Word_1")) 42 3)
      (write_cons (implode (lit "Bool_1")) (1, TypeStamp (implode (lit "Bool_1")) 42 2)
        (write_cons (implode (lit "Num_1")) (1, TypeStamp (implode (lit "Num_1")) 42 1)
          (write_cons (implode (lit "Pair")) (2, TypeStamp (implode (lit "Pair")) 42 0) scheme_compilerProg_env_6))))

/- HOL4: head_v =
  Closure (merge_env scheme_compilerProg_env_7 init_env) «v6»
    (Mat (Var (Short «v6»))
       [(Pcon (SOME (Short «Pair»)) [Pvar «v2»; Pvar «v1»],Var (Short «v2»));
        (Pcon (SOME (Short «Num_1»)) [Pvar «v3»],Con (SOME (Short «Num_1»)) [Var (Short «v3»)]);
        (Pcon (SOME (Short «Bool_1»)) [Pvar «v4»],Con (SOME (Short «Bool_1»)) [Var (Short «v4»)]);
        (Pcon (SOME (Short «Word_1»)) [Pvar «v5»],Con (SOME (Short «Word_1»)) [Var (Short «v5»)]);
        (Pcon (SOME (Short «Nil_1»)) [],Con (SOME (Short «Nil_1»)) [])]) -/
def head_v : semanticPrimitives.v :=
  Closure (merge_env scheme_compilerProg_env_7 init_env) (implode (lit "v6"))
    (Mat (ast.Ident («namespace».Short (implode (lit "v6"))))
      [(Pcon (some («namespace».Short (implode (lit "Pair")))) [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          ast.Ident («namespace».Short (implode (lit "v2")))),
        (Pcon (some («namespace».Short (implode (lit "Num_1")))) [Pvar (implode (lit "v3"))],
          Con (some («namespace».Short (implode (lit "Num_1")))) [ast.Ident («namespace».Short (implode (lit "v3")))]),
        (Pcon (some («namespace».Short (implode (lit "Bool_1")))) [Pvar (implode (lit "v4"))],
          Con (some («namespace».Short (implode (lit "Bool_1")))) [ast.Ident («namespace».Short (implode (lit "v4")))]),
        (Pcon (some («namespace».Short (implode (lit "Word_1")))) [Pvar (implode (lit "v5"))],
          Con (some («namespace».Short (implode (lit "Word_1")))) [ast.Ident («namespace».Short (implode (lit "v5")))]),
        (Pcon (some («namespace».Short (implode (lit "Nil_1")))) [],
          Con (some («namespace».Short (implode (lit "Nil_1")))) [])])

/- HOL4: scheme_compilerProg_env_8 = write «head» head_v scheme_compilerProg_env_7 -/
def scheme_compilerProg_env_8 : sem_env semanticPrimitives.v :=
  write (implode (lit "head")) head_v scheme_compilerProg_env_7

/- HOL4: union_1_v =
  Closure (merge_env scheme_compilerProg_env_8 init_env) «v1»
    (Fun «v2»
       (Fun «v3»
          (Log Orelse (App Opapp [Var (Short «v1»); Var (Short «v3»)]) (App Opapp [Var (Short «v2»); Var (Short «v3»)])))) -/
def union_1_v : semanticPrimitives.v :=
  Closure (merge_env scheme_compilerProg_env_8 init_env) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Fun (implode (lit "v3"))
        (Log Orelse
          (App Opapp
            [ast.Ident («namespace».Short (implode (lit "v1"))), ast.Ident («namespace».Short (implode (lit "v3")))])
          (App Opapp
            [ast.Ident («namespace».Short (implode (lit "v2"))), ast.Ident («namespace».Short (implode (lit "v3")))]))))

/- HOL4: scheme_compilerProg_env_9 = write «union_1» union_1_v scheme_compilerProg_env_8 -/
def scheme_compilerProg_env_9 : sem_env semanticPrimitives.v :=
  write (implode (lit "union_1")) union_1_v scheme_compilerProg_env_8

/- HOL4: list_to_set_v =
  Recclosure (merge_env scheme_compilerProg_env_9 init_env)
    [(«list_to_set»,«v3»,
      Fun «v4»
        (Mat (Var (Short «v3»))
           [(Pcon (SOME (Short «[]»)) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
             Log Orelse (App Equality [Var (Short «v4»); Var (Short «v2»)])
               (App Opapp [App Opapp [Var (Short «list_to_set»); Var (Short «v1»)]; Var (Short «v4»)]))]))]
    «list_to_set» -/
def list_to_set_v : semanticPrimitives.v :=
  Recclosure (merge_env scheme_compilerProg_env_9 init_env)
    [(implode (lit "list_to_set"), implode (lit "v3"),
        Fun (implode (lit "v4"))
          (Mat (ast.Ident («namespace».Short (implode (lit "v3"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                Log Orelse
                  (App Equality
                    [ast.Ident («namespace».Short (implode (lit "v4"))),
                      ast.Ident («namespace».Short (implode (lit "v2")))])
                  (App Opapp
                    [App Opapp
                        [ast.Ident («namespace».Short (implode (lit "list_to_set"))),
                          ast.Ident («namespace».Short (implode (lit "v1")))],
                      ast.Ident («namespace».Short (implode (lit "v4")))]))]))]
    (implode (lit "list_to_set"))

/- HOL4: scheme_compilerProg_env_10 = write «list_to_set» list_to_set_v scheme_compilerProg_env_9 -/
def scheme_compilerProg_env_10 : sem_env semanticPrimitives.v :=
  write (implode (lit "list_to_set")) list_to_set_v scheme_compilerProg_env_9

/- HOL4: scheme_compilerProg_env_11 =
  write_cons «Ispair» (0,TypeStamp «Ispair» 43 9)
    (write_cons «Isnull» (0,TypeStamp «Isnull» 43 8)
       (write_cons «Cdr» (0,TypeStamp «Cdr» 43 7)
          (write_cons «Car» (0,TypeStamp «Car» 43 6)
             (write_cons «Cons» (0,TypeStamp «Cons» 43 5)
                (write_cons «Callcc» (0,TypeStamp «Callcc» 43 4)
                   (write_cons «Seqv» (0,TypeStamp «Seqv» 43 3)
                      (write_cons «Sminus» (0,TypeStamp «Sminus» 43 2)
                         (write_cons «Smul» (0,TypeStamp «Smul» 43 1)
                            (write_cons «Sadd» (0,TypeStamp «Sadd» 43 0) scheme_compilerProg_env_10))))))))) -/
def scheme_compilerProg_env_11 : sem_env semanticPrimitives.v :=
  write_cons (implode (lit "Ispair")) (0, TypeStamp (implode (lit "Ispair")) 43 9)
    (write_cons (implode (lit "Isnull")) (0, TypeStamp (implode (lit "Isnull")) 43 8)
      (write_cons (implode (lit "Cdr")) (0, TypeStamp (implode (lit "Cdr")) 43 7)
        (write_cons (implode (lit "Car")) (0, TypeStamp (implode (lit "Car")) 43 6)
          (write_cons (implode (lit "Cons")) (0, TypeStamp (implode (lit "Cons")) 43 5)
            (write_cons (implode (lit "Callcc")) (0, TypeStamp (implode (lit "Callcc")) 43 4)
              (write_cons (implode (lit "Seqv")) (0, TypeStamp (implode (lit "Seqv")) 43 3)
                (write_cons (implode (lit "Sminus")) (0, TypeStamp (implode (lit "Sminus")) 43 2)
                  (write_cons (implode (lit "Smul")) (0, TypeStamp (implode (lit "Smul")) 43 1)
                    (write_cons (implode (lit "Sadd")) (0, TypeStamp (implode (lit "Sadd")) 43 0)
                      scheme_compilerProg_env_10)))))))))

/- HOL4: scheme_compilerProg_env_12 =
  write_cons «Litnull» (0,TypeStamp «Litnull» 44 3)
    (write_cons «Litbool» (1,TypeStamp «Litbool» 44 2)
       (write_cons «Litnum» (1,TypeStamp «Litnum» 44 1)
          (write_cons «Litprim» (1,TypeStamp «Litprim» 44 0) scheme_compilerProg_env_11))) -/
def scheme_compilerProg_env_12 : sem_env semanticPrimitives.v :=
  write_cons (implode (lit "Litnull")) (0, TypeStamp (implode (lit "Litnull")) 44 3)
    (write_cons (implode (lit "Litbool")) (1, TypeStamp (implode (lit "Litbool")) 44 2)
      (write_cons (implode (lit "Litnum")) (1, TypeStamp (implode (lit "Litnum")) 44 1)
        (write_cons (implode (lit "Litprim")) (1, TypeStamp (implode (lit "Litprim")) 44 0)
          scheme_compilerProg_env_11)))

/- HOL4: scheme_compilerProg_env_13 =
  write_cons «Letrecstar» (2,TypeStamp «Letrecstar» 45 8)
    (write_cons «Letrec» (2,TypeStamp «Letrec» 45 7)
       (write_cons «Set» (2,TypeStamp «Set» 45 6)
          (write_cons «Begin» (2,TypeStamp «Begin» 45 5)
             (write_cons «Lambda» (3,TypeStamp «Lambda» 45 4)
                (write_cons «Ident» (1,TypeStamp «Ident» 45 3)
                   (write_cons «Cond» (3,TypeStamp «Cond» 45 2)
                      (write_cons «Lit» (1,TypeStamp «Lit» 45 1)
                         (write_cons «Apply» (2,TypeStamp «Apply» 45 0) scheme_compilerProg_env_12)))))))) -/
def scheme_compilerProg_env_13 : sem_env semanticPrimitives.v :=
  write_cons (implode (lit "Letrecstar")) (2, TypeStamp (implode (lit "Letrecstar")) 45 8)
    (write_cons (implode (lit "Letrec")) (2, TypeStamp (implode (lit "Letrec")) 45 7)
      (write_cons (implode (lit "Set")) (2, TypeStamp (implode (lit "Set")) 45 6)
        (write_cons (implode (lit "Begin")) (2, TypeStamp (implode (lit "Begin")) 45 5)
          (write_cons (implode (lit "Lambda")) (3, TypeStamp (implode (lit "Lambda")) 45 4)
            (write_cons (implode (lit "Ident")) (1, TypeStamp (implode (lit "Ident")) 45 3)
              (write_cons (implode (lit "Cond")) (3, TypeStamp (implode (lit "Cond")) 45 2)
                (write_cons (implode (lit "Lit")) (1, TypeStamp (implode (lit "Lit")) 45 1)
                  (write_cons (implode (lit "Apply")) (2, TypeStamp (implode (lit "Apply")) 45 0)
                    scheme_compilerProg_env_12))))))))

/- HOL4: static_scope_v =
  Recclosure (merge_env scheme_compilerProg_env_13 init_env)
    [(«static_scope»,«v20»,
      Fun «v21»
        (Mat (Var (Short «v21»))
           [(Pcon (SOME (Short «Apply»)) [Pvar «v2»; Pvar «v1»],
             Log Andalso (App Opapp [App Opapp [Var (Short «static_scope»); Var (Short «v20»)]; Var (Short «v2»)])
               (App Opapp [App Opapp [Var (Short «static_scope_list»); Var (Short «v20»)]; Var (Short «v1»)]));
            (Pcon (SOME (Short «Lit»)) [Pvar «v3»],App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Short «Cond»)) [Pvar «v6»; Pvar «v5»; Pvar «v4»],
             Log Andalso
               (Log Andalso (App Opapp [App Opapp [Var (Short «static_scope»); Var (Short «v20»)]; Var (Short «v6»)])
                  (App Opapp [App Opapp [Var (Short «static_scope»); Var (Short «v20»)]; Var (Short «v5»)]))
               (App Opapp [App Opapp [Var (Short «static_scope»); Var (Short «v20»)]; Var (Short «v4»)]));
            (Pcon (SOME (Short «Ident»)) [Pvar «v7»],App Opapp [Var (Short «v20»); Var (Short «v7»)]);
            (Pcon (SOME (Short «Lambda»)) [Pvar «v11»; Pvar «v10»; Pvar «v9»],
             Mat (Var (Short «v10»))
               [(Pcon (SOME (Short «None»)) [],
                 Log Andalso (App Opapp [Var (Long «List» (Short «all_distinct»)); Var (Short «v11»)])
                   (App Opapp
                      [App Opapp
                         [Var (Short «static_scope»);
                          App Opapp
                            [App Opapp [Var (Short «union_1»); Var (Short «v20»)];
                             App Opapp [Var (Short «list_to_set»); Var (Short «v11»)]]]; Var (Short «v9»)]));
                (Pcon (SOME (Short «Some»)) [Pvar «v8»],
                 Log Andalso
                   (App Opapp
                      [Var (Long «List» (Short «all_distinct»));
                       Con (SOME (Short «::»)) [Var (Short «v8»); Var (Short «v11»)]])
                   (App Opapp
                      [App Opapp
                         [Var (Short «static_scope»);
                          App Opapp
                            [App Opapp [Var (Short «union_1»); Var (Short «v20»)];
                             App Opapp
                               [Var (Short «list_to_set»);
                                Con (SOME (Short «::»)) [Var (Short «v8»); Var (Short «v11»)]]]]; Var (Short «v9»)]))]);
            (Pcon (SOME (Short «Begin»)) [Pvar «v13»; Pvar «v12»],
             Log Andalso (App Opapp [App Opapp [Var (Short «static_scope_list»); Var (Short «v20»)]; Var (Short «v13»)])
               (App Opapp [App Opapp [Var (Short «static_scope»); Var (Short «v20»)]; Var (Short «v12»)]));
            (Pcon (SOME (Short «Set»)) [Pvar «v15»; Pvar «v14»],
             Log Andalso (App Opapp [Var (Short «v20»); Var (Short «v15»)])
               (App Opapp [App Opapp [Var (Short «static_scope»); Var (Short «v20»)]; Var (Short «v14»)]));
            (Pcon (SOME (Short «Letrec»)) [Pvar «v17»; Pvar «v16»],
             Log Andalso
               (Log Andalso
                  (App Opapp
                     [Var (Long «List» (Short «all_distinct»));
                      App Opapp [App Opapp [Var (Long «List» (Short «map»)); Var (Short «fst»)]; Var (Short «v17»)]])
                  (App Opapp
                     [App Opapp
                        [Var (Short «static_scope_list»);
                         App Opapp
                           [App Opapp [Var (Short «union_1»); Var (Short «v20»)];
                            App Opapp
                              [Var (Short «list_to_set»);
                               App Opapp
                                 [App Opapp [Var (Long «List» (Short «map»)); Var (Short «fst»)]; Var (Short «v17»)]]]];
                      App Opapp [App Opapp [Var (Long «List» (Short «map»)); Var (Short «snd»)]; Var (Short «v17»)]]))
               (App Opapp
                  [App Opapp
                     [Var (Short «static_scope»);
                      App Opapp
                        [App Opapp [Var (Short «union_1»); Var (Short «v20»)];
                         App Opapp
                           [Var (Short «list_to_set»);
                            App Opapp
                              [App Opapp [Var (Long «List» (Short «map»)); Var (Short «fst»)]; Var (Short «v17»)]]]];
                   Var (Short «v16»)]));
            (Pcon (SOME (Short «Letrecstar»)) [Pvar «v19»; Pvar «v18»],
             Log Andalso
               (Log Andalso
                  (App Opapp
                     [Var (Long «List» (Short «all_distinct»));
                      App Opapp [App Opapp [Var (Long «List» (Short «map»)); Var (Short «fst»)]; Var (Short «v19»)]])
                  (App Opapp
                     [App Opapp
                        [Var (Short «static_scope_list»);
                         App Opapp
                           [App Opapp [Var (Short «union_1»); Var (Short «v20»)];
                            App Opapp
                              [Var (Short «list_to_set»);
                               App Opapp
                                 [App Opapp [Var (Long «List» (Short «map»)); Var (Short «fst»)]; Var (Short «v19»)]]]];
                      App Opapp [App Opapp [Var (Long «List» (Short «map»)); Var (Short «snd»)]; Var (Short «v19»)]]))
               (App Opapp
                  [App Opapp
                     [Var (Short «static_scope»);
                      App Opapp
                        [App Opapp [Var (Short «union_1»); Var (Short «v20»)];
                         App Opapp
                           [Var (Short «list_to_set»);
                            App Opapp
                              [App Opapp [Var (Long «List» (Short «map»)); Var (Short «fst»)]; Var (Short «v19»)]]]];
                   Var (Short «v18»)]))]));
     («static_scope_list»,«v3»,
      Fun «v4»
        (Mat (Var (Short «v4»))
           [(Pcon (SOME (Short «[]»)) [],App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
             Log Andalso (App Opapp [App Opapp [Var (Short «static_scope»); Var (Short «v3»)]; Var (Short «v2»)])
               (App Opapp [App Opapp [Var (Short «static_scope_list»); Var (Short «v3»)]; Var (Short «v1»)]))]))]
    «static_scope» -/
def static_scope_v : semanticPrimitives.v :=
  Recclosure (merge_env scheme_compilerProg_env_13 init_env)
    [(implode (lit "static_scope"), implode (lit "v20"),
        Fun (implode (lit "v21"))
          (Mat (ast.Ident («namespace».Short (implode (lit "v21"))))
            [(Pcon (some («namespace».Short (implode (lit "Apply"))))
                  [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                Log Andalso
                  (App Opapp
                    [App Opapp
                        [ast.Ident («namespace».Short (implode (lit "static_scope"))),
                          ast.Ident («namespace».Short (implode (lit "v20")))],
                      ast.Ident («namespace».Short (implode (lit "v2")))])
                  (App Opapp
                    [App Opapp
                        [ast.Ident («namespace».Short (implode (lit "static_scope_list"))),
                          ast.Ident («namespace».Short (implode (lit "v20")))],
                      ast.Ident («namespace».Short (implode (lit "v1")))])),
              (Pcon (some («namespace».Short (implode (lit "Lit")))) [Pvar (implode (lit "v3"))],
                App (Test (Compare Leq) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
              (Pcon (some («namespace».Short (implode (lit "Cond"))))
                  [Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                Log Andalso
                  (Log Andalso
                    (App Opapp
                      [App Opapp
                          [ast.Ident («namespace».Short (implode (lit "static_scope"))),
                            ast.Ident («namespace».Short (implode (lit "v20")))],
                        ast.Ident («namespace».Short (implode (lit "v6")))])
                    (App Opapp
                      [App Opapp
                          [ast.Ident («namespace».Short (implode (lit "static_scope"))),
                            ast.Ident («namespace».Short (implode (lit "v20")))],
                        ast.Ident («namespace».Short (implode (lit "v5")))]))
                  (App Opapp
                    [App Opapp
                        [ast.Ident («namespace».Short (implode (lit "static_scope"))),
                          ast.Ident («namespace».Short (implode (lit "v20")))],
                      ast.Ident («namespace».Short (implode (lit "v4")))])),
              (Pcon (some («namespace».Short (implode (lit "Ident")))) [Pvar (implode (lit "v7"))],
                App Opapp
                  [ast.Ident («namespace».Short (implode (lit "v20"))),
                    ast.Ident («namespace».Short (implode (lit "v7")))]),
              (Pcon (some («namespace».Short (implode (lit "Lambda"))))
                  [Pvar (implode (lit "v11")), Pvar (implode (lit "v10")), Pvar (implode (lit "v9"))],
                Mat (ast.Ident («namespace».Short (implode (lit "v10"))))
                  [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                      Log Andalso
                        (App Opapp
                          [ast.Ident
                              («namespace».Long (implode (lit "List"))
                                («namespace».Short (implode (lit "all_distinct")))),
                            ast.Ident («namespace».Short (implode (lit "v11")))])
                        (App Opapp
                          [App Opapp
                              [ast.Ident («namespace».Short (implode (lit "static_scope"))),
                                App Opapp
                                  [App Opapp
                                      [ast.Ident («namespace».Short (implode (lit "union_1"))),
                                        ast.Ident («namespace».Short (implode (lit "v20")))],
                                    App Opapp
                                      [ast.Ident («namespace».Short (implode (lit "list_to_set"))),
                                        ast.Ident («namespace».Short (implode (lit "v11")))]]],
                            ast.Ident («namespace».Short (implode (lit "v9")))])),
                    (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v8"))],
                      Log Andalso
                        (App Opapp
                          [ast.Ident
                              («namespace».Long (implode (lit "List"))
                                («namespace».Short (implode (lit "all_distinct")))),
                            Con (some («namespace».Short (implode (lit "::"))))
                              [ast.Ident («namespace».Short (implode (lit "v8"))),
                                ast.Ident («namespace».Short (implode (lit "v11")))]])
                        (App Opapp
                          [App Opapp
                              [ast.Ident («namespace».Short (implode (lit "static_scope"))),
                                App Opapp
                                  [App Opapp
                                      [ast.Ident («namespace».Short (implode (lit "union_1"))),
                                        ast.Ident («namespace».Short (implode (lit "v20")))],
                                    App Opapp
                                      [ast.Ident («namespace».Short (implode (lit "list_to_set"))),
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [ast.Ident («namespace».Short (implode (lit "v8"))),
                                            ast.Ident («namespace».Short (implode (lit "v11")))]]]],
                            ast.Ident («namespace».Short (implode (lit "v9")))]))]),
              (Pcon (some («namespace».Short (implode (lit "Begin"))))
                  [Pvar (implode (lit "v13")), Pvar (implode (lit "v12"))],
                Log Andalso
                  (App Opapp
                    [App Opapp
                        [ast.Ident («namespace».Short (implode (lit "static_scope_list"))),
                          ast.Ident («namespace».Short (implode (lit "v20")))],
                      ast.Ident («namespace».Short (implode (lit "v13")))])
                  (App Opapp
                    [App Opapp
                        [ast.Ident («namespace».Short (implode (lit "static_scope"))),
                          ast.Ident («namespace».Short (implode (lit "v20")))],
                      ast.Ident («namespace».Short (implode (lit "v12")))])),
              (Pcon (some («namespace».Short (implode (lit "Set"))))
                  [Pvar (implode (lit "v15")), Pvar (implode (lit "v14"))],
                Log Andalso
                  (App Opapp
                    [ast.Ident («namespace».Short (implode (lit "v20"))),
                      ast.Ident («namespace».Short (implode (lit "v15")))])
                  (App Opapp
                    [App Opapp
                        [ast.Ident («namespace».Short (implode (lit "static_scope"))),
                          ast.Ident («namespace».Short (implode (lit "v20")))],
                      ast.Ident («namespace».Short (implode (lit "v14")))])),
              (Pcon (some («namespace».Short (implode (lit "Letrec"))))
                  [Pvar (implode (lit "v17")), Pvar (implode (lit "v16"))],
                Log Andalso
                  (Log Andalso
                    (App Opapp
                      [ast.Ident
                          («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "all_distinct")))),
                        App Opapp
                          [App Opapp
                              [ast.Ident
                                  («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                                ast.Ident («namespace».Short (implode (lit "fst")))],
                            ast.Ident («namespace».Short (implode (lit "v17")))]])
                    (App Opapp
                      [App Opapp
                          [ast.Ident («namespace».Short (implode (lit "static_scope_list"))),
                            App Opapp
                              [App Opapp
                                  [ast.Ident («namespace».Short (implode (lit "union_1"))),
                                    ast.Ident («namespace».Short (implode (lit "v20")))],
                                App Opapp
                                  [ast.Ident («namespace».Short (implode (lit "list_to_set"))),
                                    App Opapp
                                      [App Opapp
                                          [ast.Ident
                                              («namespace».Long (implode (lit "List"))
                                                («namespace».Short (implode (lit "map")))),
                                            ast.Ident («namespace».Short (implode (lit "fst")))],
                                        ast.Ident («namespace».Short (implode (lit "v17")))]]]],
                        App Opapp
                          [App Opapp
                              [ast.Ident
                                  («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                                ast.Ident («namespace».Short (implode (lit "snd")))],
                            ast.Ident («namespace».Short (implode (lit "v17")))]]))
                  (App Opapp
                    [App Opapp
                        [ast.Ident («namespace».Short (implode (lit "static_scope"))),
                          App Opapp
                            [App Opapp
                                [ast.Ident («namespace».Short (implode (lit "union_1"))),
                                  ast.Ident («namespace».Short (implode (lit "v20")))],
                              App Opapp
                                [ast.Ident («namespace».Short (implode (lit "list_to_set"))),
                                  App Opapp
                                    [App Opapp
                                        [ast.Ident
                                            («namespace».Long (implode (lit "List"))
                                              («namespace».Short (implode (lit "map")))),
                                          ast.Ident («namespace».Short (implode (lit "fst")))],
                                      ast.Ident («namespace».Short (implode (lit "v17")))]]]],
                      ast.Ident («namespace».Short (implode (lit "v16")))])),
              (Pcon (some («namespace».Short (implode (lit "Letrecstar"))))
                  [Pvar (implode (lit "v19")), Pvar (implode (lit "v18"))],
                Log Andalso
                  (Log Andalso
                    (App Opapp
                      [ast.Ident
                          («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "all_distinct")))),
                        App Opapp
                          [App Opapp
                              [ast.Ident
                                  («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                                ast.Ident («namespace».Short (implode (lit "fst")))],
                            ast.Ident («namespace».Short (implode (lit "v19")))]])
                    (App Opapp
                      [App Opapp
                          [ast.Ident («namespace».Short (implode (lit "static_scope_list"))),
                            App Opapp
                              [App Opapp
                                  [ast.Ident («namespace».Short (implode (lit "union_1"))),
                                    ast.Ident («namespace».Short (implode (lit "v20")))],
                                App Opapp
                                  [ast.Ident («namespace».Short (implode (lit "list_to_set"))),
                                    App Opapp
                                      [App Opapp
                                          [ast.Ident
                                              («namespace».Long (implode (lit "List"))
                                                («namespace».Short (implode (lit "map")))),
                                            ast.Ident («namespace».Short (implode (lit "fst")))],
                                        ast.Ident («namespace».Short (implode (lit "v19")))]]]],
                        App Opapp
                          [App Opapp
                              [ast.Ident
                                  («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                                ast.Ident («namespace».Short (implode (lit "snd")))],
                            ast.Ident («namespace».Short (implode (lit "v19")))]]))
                  (App Opapp
                    [App Opapp
                        [ast.Ident («namespace».Short (implode (lit "static_scope"))),
                          App Opapp
                            [App Opapp
                                [ast.Ident («namespace».Short (implode (lit "union_1"))),
                                  ast.Ident («namespace».Short (implode (lit "v20")))],
                              App Opapp
                                [ast.Ident («namespace».Short (implode (lit "list_to_set"))),
                                  App Opapp
                                    [App Opapp
                                        [ast.Ident
                                            («namespace».Long (implode (lit "List"))
                                              («namespace».Short (implode (lit "map")))),
                                          ast.Ident («namespace».Short (implode (lit "fst")))],
                                      ast.Ident («namespace».Short (implode (lit "v19")))]]]],
                      ast.Ident («namespace».Short (implode (lit "v18")))]))])),
      (implode (lit "static_scope_list"), implode (lit "v3"),
        Fun (implode (lit "v4"))
          (Mat (ast.Ident («namespace».Short (implode (lit "v4"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                App (Test (Compare Leq) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                Log Andalso
                  (App Opapp
                    [App Opapp
                        [ast.Ident («namespace».Short (implode (lit "static_scope"))),
                          ast.Ident («namespace».Short (implode (lit "v3")))],
                      ast.Ident («namespace».Short (implode (lit "v2")))])
                  (App Opapp
                    [App Opapp
                        [ast.Ident («namespace».Short (implode (lit "static_scope_list"))),
                          ast.Ident («namespace».Short (implode (lit "v3")))],
                      ast.Ident («namespace».Short (implode (lit "v1")))]))]))]
    (implode (lit "static_scope"))

/- HOL4: static_scope_list_v =
  Recclosure (merge_env scheme_compilerProg_env_13 init_env)
    [(«static_scope»,«v20»,
      Fun «v21»
        (Mat (Var (Short «v21»))
           [(Pcon (SOME (Short «Apply»)) [Pvar «v2»; Pvar «v1»],
             Log Andalso (App Opapp [App Opapp [Var (Short «static_scope»); Var (Short «v20»)]; Var (Short «v2»)])
               (App Opapp [App Opapp [Var (Short «static_scope_list»); Var (Short «v20»)]; Var (Short «v1»)]));
            (Pcon (SOME (Short «Lit»)) [Pvar «v3»],App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Short «Cond»)) [Pvar «v6»; Pvar «v5»; Pvar «v4»],
             Log Andalso
               (Log Andalso (App Opapp [App Opapp [Var (Short «static_scope»); Var (Short «v20»)]; Var (Short «v6»)])
                  (App Opapp [App Opapp [Var (Short «static_scope»); Var (Short «v20»)]; Var (Short «v5»)]))
               (App Opapp [App Opapp [Var (Short «static_scope»); Var (Short «v20»)]; Var (Short «v4»)]));
            (Pcon (SOME (Short «Ident»)) [Pvar «v7»],App Opapp [Var (Short «v20»); Var (Short «v7»)]);
            (Pcon (SOME (Short «Lambda»)) [Pvar «v11»; Pvar «v10»; Pvar «v9»],
             Mat (Var (Short «v10»))
               [(Pcon (SOME (Short «None»)) [],
                 Log Andalso (App Opapp [Var (Long «List» (Short «all_distinct»)); Var (Short «v11»)])
                   (App Opapp
                      [App Opapp
                         [Var (Short «static_scope»);
                          App Opapp
                            [App Opapp [Var (Short «union_1»); Var (Short «v20»)];
                             App Opapp [Var (Short «list_to_set»); Var (Short «v11»)]]]; Var (Short «v9»)]));
                (Pcon (SOME (Short «Some»)) [Pvar «v8»],
                 Log Andalso
                   (App Opapp
                      [Var (Long «List» (Short «all_distinct»));
                       Con (SOME (Short «::»)) [Var (Short «v8»); Var (Short «v11»)]])
                   (App Opapp
                      [App Opapp
                         [Var (Short «static_scope»);
                          App Opapp
                            [App Opapp [Var (Short «union_1»); Var (Short «v20»)];
                             App Opapp
                               [Var (Short «list_to_set»);
                                Con (SOME (Short «::»)) [Var (Short «v8»); Var (Short «v11»)]]]]; Var (Short «v9»)]))]);
            (Pcon (SOME (Short «Begin»)) [Pvar «v13»; Pvar «v12»],
             Log Andalso (App Opapp [App Opapp [Var (Short «static_scope_list»); Var (Short «v20»)]; Var (Short «v13»)])
               (App Opapp [App Opapp [Var (Short «static_scope»); Var (Short «v20»)]; Var (Short «v12»)]));
            (Pcon (SOME (Short «Set»)) [Pvar «v15»; Pvar «v14»],
             Log Andalso (App Opapp [Var (Short «v20»); Var (Short «v15»)])
               (App Opapp [App Opapp [Var (Short «static_scope»); Var (Short «v20»)]; Var (Short «v14»)]));
            (Pcon (SOME (Short «Letrec»)) [Pvar «v17»; Pvar «v16»],
             Log Andalso
               (Log Andalso
                  (App Opapp
                     [Var (Long «List» (Short «all_distinct»));
                      App Opapp [App Opapp [Var (Long «List» (Short «map»)); Var (Short «fst»)]; Var (Short «v17»)]])
                  (App Opapp
                     [App Opapp
                        [Var (Short «static_scope_list»);
                         App Opapp
                           [App Opapp [Var (Short «union_1»); Var (Short «v20»)];
                            App Opapp
                              [Var (Short «list_to_set»);
                               App Opapp
                                 [App Opapp [Var (Long «List» (Short «map»)); Var (Short «fst»)]; Var (Short «v17»)]]]];
                      App Opapp [App Opapp [Var (Long «List» (Short «map»)); Var (Short «snd»)]; Var (Short «v17»)]]))
               (App Opapp
                  [App Opapp
                     [Var (Short «static_scope»);
                      App Opapp
                        [App Opapp [Var (Short «union_1»); Var (Short «v20»)];
                         App Opapp
                           [Var (Short «list_to_set»);
                            App Opapp
                              [App Opapp [Var (Long «List» (Short «map»)); Var (Short «fst»)]; Var (Short «v17»)]]]];
                   Var (Short «v16»)]));
            (Pcon (SOME (Short «Letrecstar»)) [Pvar «v19»; Pvar «v18»],
             Log Andalso
               (Log Andalso
                  (App Opapp
                     [Var (Long «List» (Short «all_distinct»));
                      App Opapp [App Opapp [Var (Long «List» (Short «map»)); Var (Short «fst»)]; Var (Short «v19»)]])
                  (App Opapp
                     [App Opapp
                        [Var (Short «static_scope_list»);
                         App Opapp
                           [App Opapp [Var (Short «union_1»); Var (Short «v20»)];
                            App Opapp
                              [Var (Short «list_to_set»);
                               App Opapp
                                 [App Opapp [Var (Long «List» (Short «map»)); Var (Short «fst»)]; Var (Short «v19»)]]]];
                      App Opapp [App Opapp [Var (Long «List» (Short «map»)); Var (Short «snd»)]; Var (Short «v19»)]]))
               (App Opapp
                  [App Opapp
                     [Var (Short «static_scope»);
                      App Opapp
                        [App Opapp [Var (Short «union_1»); Var (Short «v20»)];
                         App Opapp
                           [Var (Short «list_to_set»);
                            App Opapp
                              [App Opapp [Var (Long «List» (Short «map»)); Var (Short «fst»)]; Var (Short «v19»)]]]];
                   Var (Short «v18»)]))]));
     («static_scope_list»,«v3»,
      Fun «v4»
        (Mat (Var (Short «v4»))
           [(Pcon (SOME (Short «[]»)) [],App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
             Log Andalso (App Opapp [App Opapp [Var (Short «static_scope»); Var (Short «v3»)]; Var (Short «v2»)])
               (App Opapp [App Opapp [Var (Short «static_scope_list»); Var (Short «v3»)]; Var (Short «v1»)]))]))]
    «static_scope_list» -/
def static_scope_list_v : semanticPrimitives.v :=
  Recclosure (merge_env scheme_compilerProg_env_13 init_env)
    [(implode (lit "static_scope"), implode (lit "v20"),
        Fun (implode (lit "v21"))
          (Mat (ast.Ident («namespace».Short (implode (lit "v21"))))
            [(Pcon (some («namespace».Short (implode (lit "Apply"))))
                  [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                Log Andalso
                  (App Opapp
                    [App Opapp
                        [ast.Ident («namespace».Short (implode (lit "static_scope"))),
                          ast.Ident («namespace».Short (implode (lit "v20")))],
                      ast.Ident («namespace».Short (implode (lit "v2")))])
                  (App Opapp
                    [App Opapp
                        [ast.Ident («namespace».Short (implode (lit "static_scope_list"))),
                          ast.Ident («namespace».Short (implode (lit "v20")))],
                      ast.Ident («namespace».Short (implode (lit "v1")))])),
              (Pcon (some («namespace».Short (implode (lit "Lit")))) [Pvar (implode (lit "v3"))],
                App (Test (Compare Leq) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
              (Pcon (some («namespace».Short (implode (lit "Cond"))))
                  [Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                Log Andalso
                  (Log Andalso
                    (App Opapp
                      [App Opapp
                          [ast.Ident («namespace».Short (implode (lit "static_scope"))),
                            ast.Ident («namespace».Short (implode (lit "v20")))],
                        ast.Ident («namespace».Short (implode (lit "v6")))])
                    (App Opapp
                      [App Opapp
                          [ast.Ident («namespace».Short (implode (lit "static_scope"))),
                            ast.Ident («namespace».Short (implode (lit "v20")))],
                        ast.Ident («namespace».Short (implode (lit "v5")))]))
                  (App Opapp
                    [App Opapp
                        [ast.Ident («namespace».Short (implode (lit "static_scope"))),
                          ast.Ident («namespace».Short (implode (lit "v20")))],
                      ast.Ident («namespace».Short (implode (lit "v4")))])),
              (Pcon (some («namespace».Short (implode (lit "Ident")))) [Pvar (implode (lit "v7"))],
                App Opapp
                  [ast.Ident («namespace».Short (implode (lit "v20"))),
                    ast.Ident («namespace».Short (implode (lit "v7")))]),
              (Pcon (some («namespace».Short (implode (lit "Lambda"))))
                  [Pvar (implode (lit "v11")), Pvar (implode (lit "v10")), Pvar (implode (lit "v9"))],
                Mat (ast.Ident («namespace».Short (implode (lit "v10"))))
                  [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                      Log Andalso
                        (App Opapp
                          [ast.Ident
                              («namespace».Long (implode (lit "List"))
                                («namespace».Short (implode (lit "all_distinct")))),
                            ast.Ident («namespace».Short (implode (lit "v11")))])
                        (App Opapp
                          [App Opapp
                              [ast.Ident («namespace».Short (implode (lit "static_scope"))),
                                App Opapp
                                  [App Opapp
                                      [ast.Ident («namespace».Short (implode (lit "union_1"))),
                                        ast.Ident («namespace».Short (implode (lit "v20")))],
                                    App Opapp
                                      [ast.Ident («namespace».Short (implode (lit "list_to_set"))),
                                        ast.Ident («namespace».Short (implode (lit "v11")))]]],
                            ast.Ident («namespace».Short (implode (lit "v9")))])),
                    (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v8"))],
                      Log Andalso
                        (App Opapp
                          [ast.Ident
                              («namespace».Long (implode (lit "List"))
                                («namespace».Short (implode (lit "all_distinct")))),
                            Con (some («namespace».Short (implode (lit "::"))))
                              [ast.Ident («namespace».Short (implode (lit "v8"))),
                                ast.Ident («namespace».Short (implode (lit "v11")))]])
                        (App Opapp
                          [App Opapp
                              [ast.Ident («namespace».Short (implode (lit "static_scope"))),
                                App Opapp
                                  [App Opapp
                                      [ast.Ident («namespace».Short (implode (lit "union_1"))),
                                        ast.Ident («namespace».Short (implode (lit "v20")))],
                                    App Opapp
                                      [ast.Ident («namespace».Short (implode (lit "list_to_set"))),
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [ast.Ident («namespace».Short (implode (lit "v8"))),
                                            ast.Ident («namespace».Short (implode (lit "v11")))]]]],
                            ast.Ident («namespace».Short (implode (lit "v9")))]))]),
              (Pcon (some («namespace».Short (implode (lit "Begin"))))
                  [Pvar (implode (lit "v13")), Pvar (implode (lit "v12"))],
                Log Andalso
                  (App Opapp
                    [App Opapp
                        [ast.Ident («namespace».Short (implode (lit "static_scope_list"))),
                          ast.Ident («namespace».Short (implode (lit "v20")))],
                      ast.Ident («namespace».Short (implode (lit "v13")))])
                  (App Opapp
                    [App Opapp
                        [ast.Ident («namespace».Short (implode (lit "static_scope"))),
                          ast.Ident («namespace».Short (implode (lit "v20")))],
                      ast.Ident («namespace».Short (implode (lit "v12")))])),
              (Pcon (some («namespace».Short (implode (lit "Set"))))
                  [Pvar (implode (lit "v15")), Pvar (implode (lit "v14"))],
                Log Andalso
                  (App Opapp
                    [ast.Ident («namespace».Short (implode (lit "v20"))),
                      ast.Ident («namespace».Short (implode (lit "v15")))])
                  (App Opapp
                    [App Opapp
                        [ast.Ident («namespace».Short (implode (lit "static_scope"))),
                          ast.Ident («namespace».Short (implode (lit "v20")))],
                      ast.Ident («namespace».Short (implode (lit "v14")))])),
              (Pcon (some («namespace».Short (implode (lit "Letrec"))))
                  [Pvar (implode (lit "v17")), Pvar (implode (lit "v16"))],
                Log Andalso
                  (Log Andalso
                    (App Opapp
                      [ast.Ident
                          («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "all_distinct")))),
                        App Opapp
                          [App Opapp
                              [ast.Ident
                                  («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                                ast.Ident («namespace».Short (implode (lit "fst")))],
                            ast.Ident («namespace».Short (implode (lit "v17")))]])
                    (App Opapp
                      [App Opapp
                          [ast.Ident («namespace».Short (implode (lit "static_scope_list"))),
                            App Opapp
                              [App Opapp
                                  [ast.Ident («namespace».Short (implode (lit "union_1"))),
                                    ast.Ident («namespace».Short (implode (lit "v20")))],
                                App Opapp
                                  [ast.Ident («namespace».Short (implode (lit "list_to_set"))),
                                    App Opapp
                                      [App Opapp
                                          [ast.Ident
                                              («namespace».Long (implode (lit "List"))
                                                («namespace».Short (implode (lit "map")))),
                                            ast.Ident («namespace».Short (implode (lit "fst")))],
                                        ast.Ident («namespace».Short (implode (lit "v17")))]]]],
                        App Opapp
                          [App Opapp
                              [ast.Ident
                                  («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                                ast.Ident («namespace».Short (implode (lit "snd")))],
                            ast.Ident («namespace».Short (implode (lit "v17")))]]))
                  (App Opapp
                    [App Opapp
                        [ast.Ident («namespace».Short (implode (lit "static_scope"))),
                          App Opapp
                            [App Opapp
                                [ast.Ident («namespace».Short (implode (lit "union_1"))),
                                  ast.Ident («namespace».Short (implode (lit "v20")))],
                              App Opapp
                                [ast.Ident («namespace».Short (implode (lit "list_to_set"))),
                                  App Opapp
                                    [App Opapp
                                        [ast.Ident
                                            («namespace».Long (implode (lit "List"))
                                              («namespace».Short (implode (lit "map")))),
                                          ast.Ident («namespace».Short (implode (lit "fst")))],
                                      ast.Ident («namespace».Short (implode (lit "v17")))]]]],
                      ast.Ident («namespace».Short (implode (lit "v16")))])),
              (Pcon (some («namespace».Short (implode (lit "Letrecstar"))))
                  [Pvar (implode (lit "v19")), Pvar (implode (lit "v18"))],
                Log Andalso
                  (Log Andalso
                    (App Opapp
                      [ast.Ident
                          («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "all_distinct")))),
                        App Opapp
                          [App Opapp
                              [ast.Ident
                                  («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                                ast.Ident («namespace».Short (implode (lit "fst")))],
                            ast.Ident («namespace».Short (implode (lit "v19")))]])
                    (App Opapp
                      [App Opapp
                          [ast.Ident («namespace».Short (implode (lit "static_scope_list"))),
                            App Opapp
                              [App Opapp
                                  [ast.Ident («namespace».Short (implode (lit "union_1"))),
                                    ast.Ident («namespace».Short (implode (lit "v20")))],
                                App Opapp
                                  [ast.Ident («namespace».Short (implode (lit "list_to_set"))),
                                    App Opapp
                                      [App Opapp
                                          [ast.Ident
                                              («namespace».Long (implode (lit "List"))
                                                («namespace».Short (implode (lit "map")))),
                                            ast.Ident («namespace».Short (implode (lit "fst")))],
                                        ast.Ident («namespace».Short (implode (lit "v19")))]]]],
                        App Opapp
                          [App Opapp
                              [ast.Ident
                                  («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                                ast.Ident («namespace».Short (implode (lit "snd")))],
                            ast.Ident («namespace».Short (implode (lit "v19")))]]))
                  (App Opapp
                    [App Opapp
                        [ast.Ident («namespace».Short (implode (lit "static_scope"))),
                          App Opapp
                            [App Opapp
                                [ast.Ident («namespace».Short (implode (lit "union_1"))),
                                  ast.Ident («namespace».Short (implode (lit "v20")))],
                              App Opapp
                                [ast.Ident («namespace».Short (implode (lit "list_to_set"))),
                                  App Opapp
                                    [App Opapp
                                        [ast.Ident
                                            («namespace».Long (implode (lit "List"))
                                              («namespace».Short (implode (lit "map")))),
                                          ast.Ident («namespace».Short (implode (lit "fst")))],
                                      ast.Ident («namespace».Short (implode (lit "v19")))]]]],
                      ast.Ident («namespace».Short (implode (lit "v18")))]))])),
      (implode (lit "static_scope_list"), implode (lit "v3"),
        Fun (implode (lit "v4"))
          (Mat (ast.Ident («namespace».Short (implode (lit "v4"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                App (Test (Compare Leq) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                Log Andalso
                  (App Opapp
                    [App Opapp
                        [ast.Ident («namespace».Short (implode (lit "static_scope"))),
                          ast.Ident («namespace».Short (implode (lit "v3")))],
                      ast.Ident («namespace».Short (implode (lit "v2")))])
                  (App Opapp
                    [App Opapp
                        [ast.Ident («namespace».Short (implode (lit "static_scope_list"))),
                          ast.Ident («namespace».Short (implode (lit "v3")))],
                      ast.Ident («namespace».Short (implode (lit "v1")))]))]))]
    (implode (lit "static_scope_list"))

/- HOL4: scheme_compilerProg_env_14 =
  write «static_scope» static_scope_v (write «static_scope_list» static_scope_list_v scheme_compilerProg_env_13) -/
def scheme_compilerProg_env_14 : sem_env semanticPrimitives.v :=
  write (implode (lit "static_scope")) static_scope_v
    (write (implode (lit "static_scope_list")) static_scope_list_v scheme_compilerProg_env_13)

/- HOL4: parse_1_v =
  Recclosure (merge_env scheme_compilerProg_env_14 init_env)
    [(«parse_1»,«v0»,
      Fun «v11»
        (Fun «v»
           (Mat (Var (Short «v0»))
              [(Pcon (SOME (Short «[]»)) [],
                Mat (Var (Short «v»))
                  [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «Inr»)) [Var (Short «v11»)]);
                   (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
                    Con (SOME (Short «Inl»))
                      [Con (SOME (Short «::»))
                         [Lit (Char #"T");
                          Con (SOME (Short «::»))
                            [Lit (Char #"o");
                             Con (SOME (Short «::»))
                               [Lit (Char #"o");
                                Con (SOME (Short «::»))
                                  [Lit (Char #" ");
                                   Con (SOME (Short «::»))
                                     [Lit (Char #"m");
                                      Con (SOME (Short «::»))
                                        [Lit (Char #"a");
                                         Con (SOME (Short «::»))
                                           [Lit (Char #"n");
                                            Con (SOME (Short «::»))
                                              [Lit (Char #"y");
                                               Con (SOME (Short «::»))
                                                 [Lit (Char #" ");
                                                  Con (SOME (Short «::»))
                                                    [Lit (Char #"c");
                                                     Con (SOME (Short «::»))
                                                       [Lit (Char #"l");
                                                        Con (SOME (Short «::»))
                                                          [Lit (Char #"o");
                                                           Con (SOME (Short «::»))
                                                             [Lit (Char #"s");
                                                              Con (SOME (Short «::»))
                                                                [Lit (Char #"e");
                                                                 Con (SOME (Short «::»))
                                                                   [Lit (Char #" ");
                                                                    Con (SOME (Short «::»))
                                                                      [Lit (Char #"b");
                                                                       Con (SOME (Short «::»))
                                                                         [Lit (Char #"r");
                                                                          Con (SOME (Short «::»))
                                                                            [Lit (Char #"a");
                                                                             Con (SOME (Short «::»))
                                                                               [Lit (Char #"c");
                                                                                Con (SOME (Short «::»))
                                                                                  [Lit (Char #"k");
                                                                                   Con (SOME (Short «::»))
                                                                                     [Lit (Char #"e");
                                                                                      Con (SOME (Short «::»))
                                                                                        [Lit (Char #"t");
                                                                                         Con (SOME (Short «::»))
                                                                                           [Lit (Char #"s");
                                                                                            Con (SOME (Short «[]»)) []]]]]]]]]]]]]]]]]]]]]]]]])]);
               (Pcon (SOME (Short «::»)) [Pvar «v10»; Pvar «v9»],
                Mat (Var (Short «v10»))
                  [(Pcon (SOME (Short «Open»)) [],
                    Mat (Var (Short «v»))
                      [(Pcon (SOME (Short «[]»)) [],
                        Con (SOME (Short «Inl»))
                          [Con (SOME (Short «::»))
                             [Lit (Char #"T");
                              Con (SOME (Short «::»))
                                [Lit (Char #"o");
                                 Con (SOME (Short «::»))
                                   [Lit (Char #"o");
                                    Con (SOME (Short «::»))
                                      [Lit (Char #" ");
                                       Con (SOME (Short «::»))
                                         [Lit (Char #"m");
                                          Con (SOME (Short «::»))
                                            [Lit (Char #"a");
                                             Con (SOME (Short «::»))
                                               [Lit (Char #"n");
                                                Con (SOME (Short «::»))
                                                  [Lit (Char #"y");
                                                   Con (SOME (Short «::»))
                                                     [Lit (Char #" ");
                                                      Con (SOME (Short «::»))
                                                        [Lit (Char #"o");
                                                         Con (SOME (Short «::»))
                                                           [Lit (Char #"p");
                                                            Con (SOME (Short «::»))
                                                              [Lit (Char #"e");
                                                               Con (SOME (Short «::»))
                                                                 [Lit (Char #"n");
                                                                  Con (SOME (Short «::»))
                                                                    [Lit (Char #" ");
                                                                     Con (SOME (Short «::»))
                                                                       [Lit (Char #"b");
                                                                        Con (SOME (Short «::»))
                                                                          [Lit (Char #"r");
                                                                           Con (SOME (Short «::»))
                                                                             [Lit (Char #"a");
                                                                              Con (SOME (Short «::»))
                                                                                [Lit (Char #"c");
                                                                                 Con (SOME (Short «::»))
                                                                                   [Lit (Char #"k");
                                                                                    Con (SOME (Short «::»))
                                                                                      [Lit (Char #"e");
                                                                                       Con (SOME (Short «::»))
                                                                                         [Lit (Char #"t");
                                                                                          Con (SOME (Short «::»))
                                                                                            [Lit (Char #"s");
                                                                                             Con (SOME (Short «[]»)) []]]]]]]]]]]]]]]]]]]]]]]]);
                       (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
                        App Opapp
                          [App Opapp
                             [App Opapp [Var (Short «parse_1»); Var (Short «v9»)];
                              Con (SOME (Short «Pair»)) [Var (Short «v11»); Var (Short «v4»)]]; Var (Short «v3»)])]);
                   (Pcon (SOME (Short «Close»)) [],
                    App Opapp
                      [App Opapp [App Opapp [Var (Short «parse_1»); Var (Short «v9»)]; Con (SOME (Short «Nil_1»)) []];
                       Con (SOME (Short «::»)) [Var (Short «v11»); Var (Short «v»)]]);
                   (Pcon (SOME (Short «Dot»)) [],
                    App Opapp
                      [App Opapp
                         [App Opapp [Var (Short «parse_1»); Var (Short «v9»)];
                          App Opapp [Var (Short «head»); Var (Short «v11»)]]; Var (Short «v»)]);
                   (Pcon (SOME (Short «Num»)) [Pvar «v5»],
                    App Opapp
                      [App Opapp
                         [App Opapp [Var (Short «parse_1»); Var (Short «v9»)];
                          Con (SOME (Short «Pair»)) [Con (SOME (Short «Num_1»)) [Var (Short «v5»)]; Var (Short «v11»)]];
                       Var (Short «v»)]);
                   (Pcon (SOME (Short «Quote»)) [Pvar «v6»],Raise (Con (SOME (Short «Bind»)) []));
                   (Pcon (SOME (Short «Plus»)) [],
                    App Opapp
                      [App Opapp
                         [App Opapp [Var (Short «parse_1»); Var (Short «v9»)];
                          Con (SOME (Short «Pair»))
                            [Con (SOME (Short «Word_1»))
                               [Con (SOME (Short «::»)) [Lit (Char #"+"); Con (SOME (Short «[]»)) []]];
                             Var (Short «v11»)]]; Var (Short «v»)]);
                   (Pcon (SOME (Short «Minus»)) [],
                    App Opapp
                      [App Opapp
                         [App Opapp [Var (Short «parse_1»); Var (Short «v9»)];
                          Con (SOME (Short «Pair»))
                            [Con (SOME (Short «Word_1»))
                               [Con (SOME (Short «::»)) [Lit (Char #"-"); Con (SOME (Short «[]»)) []]];
                             Var (Short «v11»)]]; Var (Short «v»)]);
                   (Pcon (SOME (Short «Times»)) [],
                    App Opapp
                      [App Opapp
                         [App Opapp [Var (Short «parse_1»); Var (Short «v9»)];
                          Con (SOME (Short «Pair»))
                            [Con (SOME (Short «Word_1»))
                               [Con (SOME (Short «::»)) [Lit (Char #"*"); Con (SOME (Short «[]»)) []]];
                             Var (Short «v11»)]]; Var (Short «v»)]);
                   (Pcon (SOME (Short «Bool»)) [Pvar «v7»],
                    App Opapp
                      [App Opapp
                         [App Opapp [Var (Short «parse_1»); Var (Short «v9»)];
                          Con (SOME (Short «Pair»)) [Con (SOME (Short «Bool_1»)) [Var (Short «v7»)]; Var (Short «v11»)]];
                       Var (Short «v»)]);
                   (Pcon (SOME (Short «Word»)) [Pvar «v8»],
                    App Opapp
                      [App Opapp
                         [App Opapp [Var (Short «parse_1»); Var (Short «v9»)];
                          Con (SOME (Short «Pair»)) [Con (SOME (Short «Word_1»)) [Var (Short «v8»)]; Var (Short «v11»)]];
                       Var (Short «v»)])])])))] «parse_1» -/
def parse_1_v : semanticPrimitives.v :=
  Recclosure (merge_env scheme_compilerProg_env_14 init_env)
    [(implode (lit "parse_1"), implode (lit "v0"),
        Fun (implode (lit "v11"))
          (Fun (implode (lit "v"))
            (Mat (ast.Ident («namespace».Short (implode (lit "v0"))))
              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                  Mat (ast.Ident («namespace».Short (implode (lit "v"))))
                    [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                        Con (some («namespace».Short (implode (lit "Inr"))))
                          [ast.Ident («namespace».Short (implode (lit "v11")))]),
                      (Pcon (some («namespace».Short (implode (lit "::"))))
                          [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                        Con (some («namespace».Short (implode (lit "Inl"))))
                          [Con (some («namespace».Short (implode (lit "::"))))
                              [ast.Lit (ast.Char (CHR 84)),
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [ast.Lit (ast.Char (CHR 111)),
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [ast.Lit (ast.Char (CHR 111)),
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [ast.Lit (ast.Char (CHR 32)),
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [ast.Lit (ast.Char (CHR 109)),
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [ast.Lit (ast.Char (CHR 97)),
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [ast.Lit (ast.Char (CHR 110)),
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [ast.Lit (ast.Char (CHR 121)),
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [ast.Lit (ast.Char (CHR 32)),
                                                                Con (some («namespace».Short (implode (lit "::"))))
                                                                  [ast.Lit (ast.Char (CHR 99)),
                                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                                      [ast.Lit (ast.Char (CHR 108)),
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "::"))))
                                                                          [ast.Lit (ast.Char (CHR 111)),
                                                                            Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "::"))))
                                                                              [ast.Lit (ast.Char (CHR 115)),
                                                                                Con
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "::"))))
                                                                                  [ast.Lit (ast.Char (CHR 101)),
                                                                                    Con
                                                                                      (some
                                                                                        («namespace».Short
                                                                                          (implode (lit "::"))))
                                                                                      [ast.Lit (ast.Char (CHR 32)),
                                                                                        Con
                                                                                          (some
                                                                                            («namespace».Short
                                                                                              (implode (lit "::"))))
                                                                                          [ast.Lit (ast.Char (CHR 98)),
                                                                                            Con
                                                                                              (some
                                                                                                («namespace».Short
                                                                                                  (implode (lit "::"))))
                                                                                              [ast.Lit
                                                                                                  (ast.Char (CHR 114)),
                                                                                                Con
                                                                                                  (some
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "::"))))
                                                                                                  [ast.Lit
                                                                                                      (ast.Char
                                                                                                        (CHR 97)),
                                                                                                    Con
                                                                                                      (some
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "::"))))
                                                                                                      [ast.Lit
                                                                                                          (ast.Char
                                                                                                            (CHR 99)),
                                                                                                        Con
                                                                                                          (some
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "::"))))
                                                                                                          [ast.Lit
                                                                                                              (ast.Char
                                                                                                                (CHR
                                                                                                                  107)),
                                                                                                            Con
                                                                                                              (some
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "::"))))
                                                                                                              [ast.Lit
                                                                                                                  (ast.Char
                                                                                                                    (CHR
                                                                                                                      101)),
                                                                                                                Con
                                                                                                                  (some
                                                                                                                    («namespace».Short
                                                                                                                      (implode
                                                                                                                        (lit
                                                                                                                          "::"))))
                                                                                                                  [ast.Lit
                                                                                                                      (ast.Char
                                                                                                                        (CHR
                                                                                                                          116)),
                                                                                                                    Con
                                                                                                                      (some
                                                                                                                        («namespace».Short
                                                                                                                          (implode
                                                                                                                            (lit
                                                                                                                              "::"))))
                                                                                                                      [ast.Lit
                                                                                                                          (ast.Char
                                                                                                                            (CHR
                                                                                                                              115)),
                                                                                                                        Con
                                                                                                                          (some
                                                                                                                            («namespace».Short
                                                                                                                              (implode
                                                                                                                                (lit
                                                                                                                                  "[]"))))
                                                                                                                          []]]]]]]]]]]]]]]]]]]]]]]]])]),
                (Pcon (some («namespace».Short (implode (lit "::"))))
                    [Pvar (implode (lit "v10")), Pvar (implode (lit "v9"))],
                  Mat (ast.Ident («namespace».Short (implode (lit "v10"))))
                    [(Pcon (some («namespace».Short (implode (lit "Open")))) [],
                        Mat (ast.Ident («namespace».Short (implode (lit "v"))))
                          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                              Con (some («namespace».Short (implode (lit "Inl"))))
                                [Con (some («namespace».Short (implode (lit "::"))))
                                    [ast.Lit (ast.Char (CHR 84)),
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [ast.Lit (ast.Char (CHR 111)),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [ast.Lit (ast.Char (CHR 111)),
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [ast.Lit (ast.Char (CHR 32)),
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [ast.Lit (ast.Char (CHR 109)),
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [ast.Lit (ast.Char (CHR 97)),
                                                          Con (some («namespace».Short (implode (lit "::"))))
                                                            [ast.Lit (ast.Char (CHR 110)),
                                                              Con (some («namespace».Short (implode (lit "::"))))
                                                                [ast.Lit (ast.Char (CHR 121)),
                                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                                    [ast.Lit (ast.Char (CHR 32)),
                                                                      Con
                                                                        (some («namespace».Short (implode (lit "::"))))
                                                                        [ast.Lit (ast.Char (CHR 111)),
                                                                          Con
                                                                            (some
                                                                              («namespace».Short (implode (lit "::"))))
                                                                            [ast.Lit (ast.Char (CHR 112)),
                                                                              Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "::"))))
                                                                                [ast.Lit (ast.Char (CHR 101)),
                                                                                  Con
                                                                                    (some
                                                                                      («namespace».Short
                                                                                        (implode (lit "::"))))
                                                                                    [ast.Lit (ast.Char (CHR 110)),
                                                                                      Con
                                                                                        (some
                                                                                          («namespace».Short
                                                                                            (implode (lit "::"))))
                                                                                        [ast.Lit (ast.Char (CHR 32)),
                                                                                          Con
                                                                                            (some
                                                                                              («namespace».Short
                                                                                                (implode (lit "::"))))
                                                                                            [ast.Lit
                                                                                                (ast.Char (CHR 98)),
                                                                                              Con
                                                                                                (some
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "::"))))
                                                                                                [ast.Lit
                                                                                                    (ast.Char
                                                                                                      (CHR 114)),
                                                                                                  Con
                                                                                                    (some
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit "::"))))
                                                                                                    [ast.Lit
                                                                                                        (ast.Char
                                                                                                          (CHR 97)),
                                                                                                      Con
                                                                                                        (some
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "::"))))
                                                                                                        [ast.Lit
                                                                                                            (ast.Char
                                                                                                              (CHR 99)),
                                                                                                          Con
                                                                                                            (some
                                                                                                              («namespace».Short
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "::"))))
                                                                                                            [ast.Lit
                                                                                                                (ast.Char
                                                                                                                  (CHR
                                                                                                                    107)),
                                                                                                              Con
                                                                                                                (some
                                                                                                                  («namespace».Short
                                                                                                                    (implode
                                                                                                                      (lit
                                                                                                                        "::"))))
                                                                                                                [ast.Lit
                                                                                                                    (ast.Char
                                                                                                                      (CHR
                                                                                                                        101)),
                                                                                                                  Con
                                                                                                                    (some
                                                                                                                      («namespace».Short
                                                                                                                        (implode
                                                                                                                          (lit
                                                                                                                            "::"))))
                                                                                                                    [ast.Lit
                                                                                                                        (ast.Char
                                                                                                                          (CHR
                                                                                                                            116)),
                                                                                                                      Con
                                                                                                                        (some
                                                                                                                          («namespace».Short
                                                                                                                            (implode
                                                                                                                              (lit
                                                                                                                                "::"))))
                                                                                                                        [ast.Lit
                                                                                                                            (ast.Char
                                                                                                                              (CHR
                                                                                                                                115)),
                                                                                                                          Con
                                                                                                                            (some
                                                                                                                              («namespace».Short
                                                                                                                                (implode
                                                                                                                                  (lit
                                                                                                                                    "[]"))))
                                                                                                                            []]]]]]]]]]]]]]]]]]]]]]]]),
                            (Pcon (some («namespace».Short (implode (lit "::"))))
                                [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                              App Opapp
                                [App Opapp
                                    [App Opapp
                                        [ast.Ident («namespace».Short (implode (lit "parse_1"))),
                                          ast.Ident («namespace».Short (implode (lit "v9")))],
                                      Con (some («namespace».Short (implode (lit "Pair"))))
                                        [ast.Ident («namespace».Short (implode (lit "v11"))),
                                          ast.Ident («namespace».Short (implode (lit "v4")))]],
                                  ast.Ident («namespace».Short (implode (lit "v3")))])]),
                      (Pcon (some («namespace».Short (implode (lit "Close")))) [],
                        App Opapp
                          [App Opapp
                              [App Opapp
                                  [ast.Ident («namespace».Short (implode (lit "parse_1"))),
                                    ast.Ident («namespace».Short (implode (lit "v9")))],
                                Con (some («namespace».Short (implode (lit "Nil_1")))) []],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [ast.Ident («namespace».Short (implode (lit "v11"))),
                                ast.Ident («namespace».Short (implode (lit "v")))]]),
                      (Pcon (some («namespace».Short (implode (lit "Dot")))) [],
                        App Opapp
                          [App Opapp
                              [App Opapp
                                  [ast.Ident («namespace».Short (implode (lit "parse_1"))),
                                    ast.Ident («namespace».Short (implode (lit "v9")))],
                                App Opapp
                                  [ast.Ident («namespace».Short (implode (lit "head"))),
                                    ast.Ident («namespace».Short (implode (lit "v11")))]],
                            ast.Ident («namespace».Short (implode (lit "v")))]),
                      (Pcon (some («namespace».Short (implode (lit "Num")))) [Pvar (implode (lit "v5"))],
                        App Opapp
                          [App Opapp
                              [App Opapp
                                  [ast.Ident («namespace».Short (implode (lit "parse_1"))),
                                    ast.Ident («namespace».Short (implode (lit "v9")))],
                                Con (some («namespace».Short (implode (lit "Pair"))))
                                  [Con (some («namespace».Short (implode (lit "Num_1"))))
                                      [ast.Ident («namespace».Short (implode (lit "v5")))],
                                    ast.Ident («namespace».Short (implode (lit "v11")))]],
                            ast.Ident («namespace».Short (implode (lit "v")))]),
                      (Pcon (some («namespace».Short (implode (lit "Quote")))) [Pvar (implode (lit "v6"))],
                        Raise (Con (some («namespace».Short (implode (lit "Bind")))) [])),
                      (Pcon (some («namespace».Short (implode (lit "Plus")))) [],
                        App Opapp
                          [App Opapp
                              [App Opapp
                                  [ast.Ident («namespace».Short (implode (lit "parse_1"))),
                                    ast.Ident («namespace».Short (implode (lit "v9")))],
                                Con (some («namespace».Short (implode (lit "Pair"))))
                                  [Con (some («namespace».Short (implode (lit "Word_1"))))
                                      [Con (some («namespace».Short (implode (lit "::"))))
                                          [ast.Lit (ast.Char (CHR 43)),
                                            Con (some («namespace».Short (implode (lit "[]")))) []]],
                                    ast.Ident («namespace».Short (implode (lit "v11")))]],
                            ast.Ident («namespace».Short (implode (lit "v")))]),
                      (Pcon (some («namespace».Short (implode (lit "Minus")))) [],
                        App Opapp
                          [App Opapp
                              [App Opapp
                                  [ast.Ident («namespace».Short (implode (lit "parse_1"))),
                                    ast.Ident («namespace».Short (implode (lit "v9")))],
                                Con (some («namespace».Short (implode (lit "Pair"))))
                                  [Con (some («namespace».Short (implode (lit "Word_1"))))
                                      [Con (some («namespace».Short (implode (lit "::"))))
                                          [ast.Lit (ast.Char (CHR 45)),
                                            Con (some («namespace».Short (implode (lit "[]")))) []]],
                                    ast.Ident («namespace».Short (implode (lit "v11")))]],
                            ast.Ident («namespace».Short (implode (lit "v")))]),
                      (Pcon (some («namespace».Short (implode (lit "Times")))) [],
                        App Opapp
                          [App Opapp
                              [App Opapp
                                  [ast.Ident («namespace».Short (implode (lit "parse_1"))),
                                    ast.Ident («namespace».Short (implode (lit "v9")))],
                                Con (some («namespace».Short (implode (lit "Pair"))))
                                  [Con (some («namespace».Short (implode (lit "Word_1"))))
                                      [Con (some («namespace».Short (implode (lit "::"))))
                                          [ast.Lit (ast.Char (CHR 42)),
                                            Con (some («namespace».Short (implode (lit "[]")))) []]],
                                    ast.Ident («namespace».Short (implode (lit "v11")))]],
                            ast.Ident («namespace».Short (implode (lit "v")))]),
                      (Pcon (some («namespace».Short (implode (lit "Bool")))) [Pvar (implode (lit "v7"))],
                        App Opapp
                          [App Opapp
                              [App Opapp
                                  [ast.Ident («namespace».Short (implode (lit "parse_1"))),
                                    ast.Ident («namespace».Short (implode (lit "v9")))],
                                Con (some («namespace».Short (implode (lit "Pair"))))
                                  [Con (some («namespace».Short (implode (lit "Bool_1"))))
                                      [ast.Ident («namespace».Short (implode (lit "v7")))],
                                    ast.Ident («namespace».Short (implode (lit "v11")))]],
                            ast.Ident («namespace».Short (implode (lit "v")))]),
                      (Pcon (some («namespace».Short (implode (lit "Word")))) [Pvar (implode (lit "v8"))],
                        App Opapp
                          [App Opapp
                              [App Opapp
                                  [ast.Ident («namespace».Short (implode (lit "parse_1"))),
                                    ast.Ident («namespace».Short (implode (lit "v9")))],
                                Con (some («namespace».Short (implode (lit "Pair"))))
                                  [Con (some («namespace».Short (implode (lit "Word_1"))))
                                      [ast.Ident («namespace».Short (implode (lit "v8")))],
                                    ast.Ident («namespace».Short (implode (lit "v11")))]],
                            ast.Ident («namespace».Short (implode (lit "v")))])])])))]
    (implode (lit "parse_1"))

/- HOL4: scheme_compilerProg_env_15 = write «parse_1» parse_1_v scheme_compilerProg_env_14 -/
def scheme_compilerProg_env_15 : sem_env semanticPrimitives.v :=
  write (implode (lit "parse_1")) parse_1_v scheme_compilerProg_env_14

/- HOL4: pair_to_list_v =
  Recclosure (merge_env scheme_compilerProg_env_15 init_env)
    [(«pair_to_list»,«v7»,
      Mat (Var (Short «v7»))
        [(Pcon (SOME (Short «Pair»)) [Pvar «v3»; Pvar «v2»],
          Mat (App Opapp [Var (Short «pair_to_list»); Var (Short «v2»)])
            [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
             (Pcon (SOME (Short «Some»)) [Pvar «v1»],
              Con (SOME (Short «Some»)) [Con (SOME (Short «::»)) [Var (Short «v3»); Var (Short «v1»)]])]);
         (Pcon (SOME (Short «Num_1»)) [Pvar «v4»],Con (SOME (Short «None»)) []);
         (Pcon (SOME (Short «Bool_1»)) [Pvar «v5»],Con (SOME (Short «None»)) []);
         (Pcon (SOME (Short «Word_1»)) [Pvar «v6»],Con (SOME (Short «None»)) []);
         (Pcon (SOME (Short «Nil_1»)) [],Con (SOME (Short «Some»)) [Con (SOME (Short «[]»)) []])])] «pair_to_list» -/
def pair_to_list_v : semanticPrimitives.v :=
  Recclosure (merge_env scheme_compilerProg_env_15 init_env)
    [(implode (lit "pair_to_list"), implode (lit "v7"),
        Mat (ast.Ident («namespace».Short (implode (lit "v7"))))
          [(Pcon (some («namespace».Short (implode (lit "Pair"))))
                [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
              Mat
                (App Opapp
                  [ast.Ident («namespace».Short (implode (lit "pair_to_list"))),
                    ast.Ident («namespace».Short (implode (lit "v2")))])
                [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                    Con (some («namespace».Short (implode (lit "None")))) []),
                  (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v1"))],
                    Con (some («namespace».Short (implode (lit "Some"))))
                      [Con (some («namespace».Short (implode (lit "::"))))
                          [ast.Ident («namespace».Short (implode (lit "v3"))),
                            ast.Ident («namespace».Short (implode (lit "v1")))]])]),
            (Pcon (some («namespace».Short (implode (lit "Num_1")))) [Pvar (implode (lit "v4"))],
              Con (some («namespace».Short (implode (lit "None")))) []),
            (Pcon (some («namespace».Short (implode (lit "Bool_1")))) [Pvar (implode (lit "v5"))],
              Con (some («namespace».Short (implode (lit "None")))) []),
            (Pcon (some («namespace».Short (implode (lit "Word_1")))) [Pvar (implode (lit "v6"))],
              Con (some («namespace».Short (implode (lit "None")))) []),
            (Pcon (some («namespace».Short (implode (lit "Nil_1")))) [],
              Con (some («namespace».Short (implode (lit "Some"))))
                [Con (some («namespace».Short (implode (lit "[]")))) []])])]
    (implode (lit "pair_to_list"))

/- HOL4: scheme_compilerProg_env_16 = write «pair_to_list» pair_to_list_v scheme_compilerProg_env_15 -/
def scheme_compilerProg_env_16 : sem_env semanticPrimitives.v :=
  write (implode (lit "pair_to_list")) pair_to_list_v scheme_compilerProg_env_15

/- HOL4: cons_formals_v =
  Recclosure (merge_env scheme_compilerProg_env_16 init_env)
    [(«cons_formals»,«v11»,
      Fun «v12»
        (Mat (Var (Short «v12»))
           [(Pcon (SOME (Short «Pair»)) [Pvar «v7»; Pvar «v6»],
             Mat (Var (Short «v7»))
               [(Pcon (SOME (Short «Pair»)) [Pvar «v2»; Pvar «v1»],
                 Con (SOME (Short «Inl»))
                   [Con (SOME (Short «::»))
                      [Lit (Char #"I");
                       Con (SOME (Short «::»))
                         [Lit (Char #"n");
                          Con (SOME (Short «::»))
                            [Lit (Char #"v");
                             Con (SOME (Short «::»))
                               [Lit (Char #"a");
                                Con (SOME (Short «::»))
                                  [Lit (Char #"l");
                                   Con (SOME (Short «::»))
                                     [Lit (Char #"i");
                                      Con (SOME (Short «::»))
                                        [Lit (Char #"d");
                                         Con (SOME (Short «::»))
                                           [Lit (Char #" ");
                                            Con (SOME (Short «::»))
                                              [Lit (Char #"l");
                                               Con (SOME (Short «::»))
                                                 [Lit (Char #"a");
                                                  Con (SOME (Short «::»))
                                                    [Lit (Char #"m");
                                                     Con (SOME (Short «::»))
                                                       [Lit (Char #"b");
                                                        Con (SOME (Short «::»))
                                                          [Lit (Char #"d");
                                                           Con (SOME (Short «::»))
                                                             [Lit (Char #"a");
                                                              Con (SOME (Short «::»))
                                                                [Lit (Char #" ");
                                                                 Con (SOME (Short «::»))
                                                                   [Lit (Char #"f");
                                                                    Con (SOME (Short «::»))
                                                                      [Lit (Char #"o");
                                                                       Con (SOME (Short «::»))
                                                                         [Lit (Char #"r");
                                                                          Con (SOME (Short «::»))
                                                                            [Lit (Char #"m");
                                                                             Con (SOME (Short «::»))
                                                                               [Lit (Char #"a");
                                                                                Con (SOME (Short «::»))
                                                                                  [Lit (Char #"l");
                                                                                   Con (SOME (Short «::»))
                                                                                     [Lit (Char #"s");
                                                                                      Con (SOME (Short «[]»)) []]]]]]]]]]]]]]]]]]]]]]]]);
                (Pcon (SOME (Short «Num_1»)) [Pvar «v3»],
                 Con (SOME (Short «Inl»))
                   [Con (SOME (Short «::»))
                      [Lit (Char #"I");
                       Con (SOME (Short «::»))
                         [Lit (Char #"n");
                          Con (SOME (Short «::»))
                            [Lit (Char #"v");
                             Con (SOME (Short «::»))
                               [Lit (Char #"a");
                                Con (SOME (Short «::»))
                                  [Lit (Char #"l");
                                   Con (SOME (Short «::»))
                                     [Lit (Char #"i");
                                      Con (SOME (Short «::»))
                                        [Lit (Char #"d");
                                         Con (SOME (Short «::»))
                                           [Lit (Char #" ");
                                            Con (SOME (Short «::»))
                                              [Lit (Char #"l");
                                               Con (SOME (Short «::»))
                                                 [Lit (Char #"a");
                                                  Con (SOME (Short «::»))
                                                    [Lit (Char #"m");
                                                     Con (SOME (Short «::»))
                                                       [Lit (Char #"b");
                                                        Con (SOME (Short «::»))
                                                          [Lit (Char #"d");
                                                           Con (SOME (Short «::»))
                                                             [Lit (Char #"a");
                                                              Con (SOME (Short «::»))
                                                                [Lit (Char #" ");
                                                                 Con (SOME (Short «::»))
                                                                   [Lit (Char #"f");
                                                                    Con (SOME (Short «::»))
                                                                      [Lit (Char #"o");
                                                                       Con (SOME (Short «::»))
                                                                         [Lit (Char #"r");
                                                                          Con (SOME (Short «::»))
                                                                            [Lit (Char #"m");
                                                                             Con (SOME (Short «::»))
                                                                               [Lit (Char #"a");
                                                                                Con (SOME (Short «::»))
                                                                                  [Lit (Char #"l");
                                                                                   Con (SOME (Short «::»))
                                                                                     [Lit (Char #"s");
                                                                                      Con (SOME (Short «[]»)) []]]]]]]]]]]]]]]]]]]]]]]]);
                (Pcon (SOME (Short «Bool_1»)) [Pvar «v4»],
                 Con (SOME (Short «Inl»))
                   [Con (SOME (Short «::»))
                      [Lit (Char #"I");
                       Con (SOME (Short «::»))
                         [Lit (Char #"n");
                          Con (SOME (Short «::»))
                            [Lit (Char #"v");
                             Con (SOME (Short «::»))
                               [Lit (Char #"a");
                                Con (SOME (Short «::»))
                                  [Lit (Char #"l");
                                   Con (SOME (Short «::»))
                                     [Lit (Char #"i");
                                      Con (SOME (Short «::»))
                                        [Lit (Char #"d");
                                         Con (SOME (Short «::»))
                                           [Lit (Char #" ");
                                            Con (SOME (Short «::»))
                                              [Lit (Char #"l");
                                               Con (SOME (Short «::»))
                                                 [Lit (Char #"a");
                                                  Con (SOME (Short «::»))
                                                    [Lit (Char #"m");
                                                     Con (SOME (Short «::»))
                                                       [Lit (Char #"b");
                                                        Con (SOME (Short «::»))
                                                          [Lit (Char #"d");
                                                           Con (SOME (Short «::»))
                                                             [Lit (Char #"a");
                                                              Con (SOME (Short «::»))
                                                                [Lit (Char #" ");
                                                                 Con (SOME (Short «::»))
                                                                   [Lit (Char #"f");
                                                                    Con (SOME (Short «::»))
                                                                      [Lit (Char #"o");
                                                                       Con (SOME (Short «::»))
                                                                         [Lit (Char #"r");
                                                                          Con (SOME (Short «::»))
                                                                            [Lit (Char #"m");
                                                                             Con (SOME (Short «::»))
                                                                               [Lit (Char #"a");
                                                                                Con (SOME (Short «::»))
                                                                                  [Lit (Char #"l");
                                                                                   Con (SOME (Short «::»))
                                                                                     [Lit (Char #"s");
                                                                                      Con (SOME (Short «[]»)) []]]]]]]]]]]]]]]]]]]]]]]]);
                (Pcon (SOME (Short «Word_1»)) [Pvar «v5»],
                 App Opapp
                   [App Opapp
                      [Var (Short «cons_formals»);
                       Con (SOME (Short «::»)) [App Implode [Var (Short «v5»)]; Var (Short «v11»)]]; Var (Short «v6»)]);
                (Pcon (SOME (Short «Nil_1»)) [],
                 Con (SOME (Short «Inl»))
                   [Con (SOME (Short «::»))
                      [Lit (Char #"I");
                       Con (SOME (Short «::»))
                         [Lit (Char #"n");
                          Con (SOME (Short «::»))
                            [Lit (Char #"v");
                             Con (SOME (Short «::»))
                               [Lit (Char #"a");
                                Con (SOME (Short «::»))
                                  [Lit (Char #"l");
                                   Con (SOME (Short «::»))
                                     [Lit (Char #"i");
                                      Con (SOME (Short «::»))
                                        [Lit (Char #"d");
                                         Con (SOME (Short «::»))
                                           [Lit (Char #" ");
                                            Con (SOME (Short «::»))
                                              [Lit (Char #"l");
                                               Con (SOME (Short «::»))
                                                 [Lit (Char #"a");
                                                  Con (SOME (Short «::»))
                                                    [Lit (Char #"m");
                                                     Con (SOME (Short «::»))
                                                       [Lit (Char #"b");
                                                        Con (SOME (Short «::»))
                                                          [Lit (Char #"d");
                                                           Con (SOME (Short «::»))
                                                             [Lit (Char #"a");
                                                              Con (SOME (Short «::»))
                                                                [Lit (Char #" ");
                                                                 Con (SOME (Short «::»))
                                                                   [Lit (Char #"f");
                                                                    Con (SOME (Short «::»))
                                                                      [Lit (Char #"o");
                                                                       Con (SOME (Short «::»))
                                                                         [Lit (Char #"r");
                                                                          Con (SOME (Short «::»))
                                                                            [Lit (Char #"m");
                                                                             Con (SOME (Short «::»))
                                                                               [Lit (Char #"a");
                                                                                Con (SOME (Short «::»))
                                                                                  [Lit (Char #"l");
                                                                                   Con (SOME (Short «::»))
                                                                                     [Lit (Char #"s");
                                                                                      Con (SOME (Short «[]»)) []]]]]]]]]]]]]]]]]]]]]]]])]);
            (Pcon (SOME (Short «Num_1»)) [Pvar «v8»],
             Con (SOME (Short «Inl»))
               [Con (SOME (Short «::»))
                  [Lit (Char #"I");
                   Con (SOME (Short «::»))
                     [Lit (Char #"n");
                      Con (SOME (Short «::»))
                        [Lit (Char #"v");
                         Con (SOME (Short «::»))
                           [Lit (Char #"a");
                            Con (SOME (Short «::»))
                              [Lit (Char #"l");
                               Con (SOME (Short «::»))
                                 [Lit (Char #"i");
                                  Con (SOME (Short «::»))
                                    [Lit (Char #"d");
                                     Con (SOME (Short «::»))
                                       [Lit (Char #" ");
                                        Con (SOME (Short «::»))
                                          [Lit (Char #"l");
                                           Con (SOME (Short «::»))
                                             [Lit (Char #"a");
                                              Con (SOME (Short «::»))
                                                [Lit (Char #"m");
                                                 Con (SOME (Short «::»))
                                                   [Lit (Char #"b");
                                                    Con (SOME (Short «::»))
                                                      [Lit (Char #"d");
                                                       Con (SOME (Short «::»))
                                                         [Lit (Char #"a");
                                                          Con (SOME (Short «::»))
                                                            [Lit (Char #" ");
                                                             Con (SOME (Short «::»))
                                                               [Lit (Char #"f");
                                                                Con (SOME (Short «::»))
                                                                  [Lit (Char #"o");
                                                                   Con (SOME (Short «::»))
                                                                     [Lit (Char #"r");
                                                                      Con (SOME (Short «::»))
                                                                        [Lit (Char #"m");
                                                                         Con (SOME (Short «::»))
                                                                           [Lit (Char #"a");
                                                                            Con (SOME (Short «::»))
                                                                              [Lit (Char #"l");
                                                                               Con (SOME (Short «::»))
                                                                                 [Lit (Char #"s");
                                                                                  Con (SOME (Short «[]»)) []]]]]]]]]]]]]]]]]]]]]]]]);
            (Pcon (SOME (Short «Bool_1»)) [Pvar «v9»],
             Con (SOME (Short «Inl»))
               [Con (SOME (Short «::»))
                  [Lit (Char #"I");
                   Con (SOME (Short «::»))
                     [Lit (Char #"n");
                      Con (SOME (Short «::»))
                        [Lit (Char #"v");
                         Con (SOME (Short «::»))
                           [Lit (Char #"a");
                            Con (SOME (Short «::»))
                              [Lit (Char #"l");
                               Con (SOME (Short «::»))
                                 [Lit (Char #"i");
                                  Con (SOME (Short «::»))
                                    [Lit (Char #"d");
                                     Con (SOME (Short «::»))
                                       [Lit (Char #" ");
                                        Con (SOME (Short «::»))
                                          [Lit (Char #"l");
                                           Con (SOME (Short «::»))
                                             [Lit (Char #"a");
                                              Con (SOME (Short «::»))
                                                [Lit (Char #"m");
                                                 Con (SOME (Short «::»))
                                                   [Lit (Char #"b");
                                                    Con (SOME (Short «::»))
                                                      [Lit (Char #"d");
                                                       Con (SOME (Short «::»))
                                                         [Lit (Char #"a");
                                                          Con (SOME (Short «::»))
                                                            [Lit (Char #" ");
                                                             Con (SOME (Short «::»))
                                                               [Lit (Char #"f");
                                                                Con (SOME (Short «::»))
                                                                  [Lit (Char #"o");
                                                                   Con (SOME (Short «::»))
                                                                     [Lit (Char #"r");
                                                                      Con (SOME (Short «::»))
                                                                        [Lit (Char #"m");
                                                                         Con (SOME (Short «::»))
                                                                           [Lit (Char #"a");
                                                                            Con (SOME (Short «::»))
                                                                              [Lit (Char #"l");
                                                                               Con (SOME (Short «::»))
                                                                                 [Lit (Char #"s");
                                                                                  Con (SOME (Short «[]»)) []]]]]]]]]]]]]]]]]]]]]]]]);
            (Pcon (SOME (Short «Word_1»)) [Pvar «v10»],
             Con (SOME (Short «Inr»))
               [Con NONE
                  [App Opapp [Var (Long «List» (Short «rev»)); Var (Short «v11»)];
                   Con (SOME (Short «Some»)) [App Implode [Var (Short «v10»)]]]]);
            (Pcon (SOME (Short «Nil_1»)) [],
             Con (SOME (Short «Inr»))
               [Con NONE [App Opapp [Var (Long «List» (Short «rev»)); Var (Short «v11»)]; Con (SOME (Short «None»)) []]])]))]
    «cons_formals» -/
def cons_formals_v : semanticPrimitives.v :=
  Recclosure (merge_env scheme_compilerProg_env_16 init_env)
    [(implode (lit "cons_formals"), implode (lit "v11"),
        Fun (implode (lit "v12"))
          (Mat (ast.Ident («namespace».Short (implode (lit "v12"))))
            [(Pcon (some («namespace».Short (implode (lit "Pair"))))
                  [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
                Mat (ast.Ident («namespace».Short (implode (lit "v7"))))
                  [(Pcon (some («namespace».Short (implode (lit "Pair"))))
                        [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                      Con (some («namespace».Short (implode (lit "Inl"))))
                        [Con (some («namespace».Short (implode (lit "::"))))
                            [ast.Lit (ast.Char (CHR 73)),
                              Con (some («namespace».Short (implode (lit "::"))))
                                [ast.Lit (ast.Char (CHR 110)),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [ast.Lit (ast.Char (CHR 118)),
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [ast.Lit (ast.Char (CHR 97)),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [ast.Lit (ast.Char (CHR 108)),
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [ast.Lit (ast.Char (CHR 105)),
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [ast.Lit (ast.Char (CHR 100)),
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [ast.Lit (ast.Char (CHR 32)),
                                                          Con (some («namespace».Short (implode (lit "::"))))
                                                            [ast.Lit (ast.Char (CHR 108)),
                                                              Con (some («namespace».Short (implode (lit "::"))))
                                                                [ast.Lit (ast.Char (CHR 97)),
                                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                                    [ast.Lit (ast.Char (CHR 109)),
                                                                      Con
                                                                        (some («namespace».Short (implode (lit "::"))))
                                                                        [ast.Lit (ast.Char (CHR 98)),
                                                                          Con
                                                                            (some
                                                                              («namespace».Short (implode (lit "::"))))
                                                                            [ast.Lit (ast.Char (CHR 100)),
                                                                              Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "::"))))
                                                                                [ast.Lit (ast.Char (CHR 97)),
                                                                                  Con
                                                                                    (some
                                                                                      («namespace».Short
                                                                                        (implode (lit "::"))))
                                                                                    [ast.Lit (ast.Char (CHR 32)),
                                                                                      Con
                                                                                        (some
                                                                                          («namespace».Short
                                                                                            (implode (lit "::"))))
                                                                                        [ast.Lit (ast.Char (CHR 102)),
                                                                                          Con
                                                                                            (some
                                                                                              («namespace».Short
                                                                                                (implode (lit "::"))))
                                                                                            [ast.Lit
                                                                                                (ast.Char (CHR 111)),
                                                                                              Con
                                                                                                (some
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "::"))))
                                                                                                [ast.Lit
                                                                                                    (ast.Char
                                                                                                      (CHR 114)),
                                                                                                  Con
                                                                                                    (some
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit "::"))))
                                                                                                    [ast.Lit
                                                                                                        (ast.Char
                                                                                                          (CHR 109)),
                                                                                                      Con
                                                                                                        (some
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "::"))))
                                                                                                        [ast.Lit
                                                                                                            (ast.Char
                                                                                                              (CHR 97)),
                                                                                                          Con
                                                                                                            (some
                                                                                                              («namespace».Short
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "::"))))
                                                                                                            [ast.Lit
                                                                                                                (ast.Char
                                                                                                                  (CHR
                                                                                                                    108)),
                                                                                                              Con
                                                                                                                (some
                                                                                                                  («namespace».Short
                                                                                                                    (implode
                                                                                                                      (lit
                                                                                                                        "::"))))
                                                                                                                [ast.Lit
                                                                                                                    (ast.Char
                                                                                                                      (CHR
                                                                                                                        115)),
                                                                                                                  Con
                                                                                                                    (some
                                                                                                                      («namespace».Short
                                                                                                                        (implode
                                                                                                                          (lit
                                                                                                                            "[]"))))
                                                                                                                    []]]]]]]]]]]]]]]]]]]]]]]]),
                    (Pcon (some («namespace».Short (implode (lit "Num_1")))) [Pvar (implode (lit "v3"))],
                      Con (some («namespace».Short (implode (lit "Inl"))))
                        [Con (some («namespace».Short (implode (lit "::"))))
                            [ast.Lit (ast.Char (CHR 73)),
                              Con (some («namespace».Short (implode (lit "::"))))
                                [ast.Lit (ast.Char (CHR 110)),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [ast.Lit (ast.Char (CHR 118)),
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [ast.Lit (ast.Char (CHR 97)),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [ast.Lit (ast.Char (CHR 108)),
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [ast.Lit (ast.Char (CHR 105)),
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [ast.Lit (ast.Char (CHR 100)),
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [ast.Lit (ast.Char (CHR 32)),
                                                          Con (some («namespace».Short (implode (lit "::"))))
                                                            [ast.Lit (ast.Char (CHR 108)),
                                                              Con (some («namespace».Short (implode (lit "::"))))
                                                                [ast.Lit (ast.Char (CHR 97)),
                                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                                    [ast.Lit (ast.Char (CHR 109)),
                                                                      Con
                                                                        (some («namespace».Short (implode (lit "::"))))
                                                                        [ast.Lit (ast.Char (CHR 98)),
                                                                          Con
                                                                            (some
                                                                              («namespace».Short (implode (lit "::"))))
                                                                            [ast.Lit (ast.Char (CHR 100)),
                                                                              Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "::"))))
                                                                                [ast.Lit (ast.Char (CHR 97)),
                                                                                  Con
                                                                                    (some
                                                                                      («namespace».Short
                                                                                        (implode (lit "::"))))
                                                                                    [ast.Lit (ast.Char (CHR 32)),
                                                                                      Con
                                                                                        (some
                                                                                          («namespace».Short
                                                                                            (implode (lit "::"))))
                                                                                        [ast.Lit (ast.Char (CHR 102)),
                                                                                          Con
                                                                                            (some
                                                                                              («namespace».Short
                                                                                                (implode (lit "::"))))
                                                                                            [ast.Lit
                                                                                                (ast.Char (CHR 111)),
                                                                                              Con
                                                                                                (some
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "::"))))
                                                                                                [ast.Lit
                                                                                                    (ast.Char
                                                                                                      (CHR 114)),
                                                                                                  Con
                                                                                                    (some
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit "::"))))
                                                                                                    [ast.Lit
                                                                                                        (ast.Char
                                                                                                          (CHR 109)),
                                                                                                      Con
                                                                                                        (some
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "::"))))
                                                                                                        [ast.Lit
                                                                                                            (ast.Char
                                                                                                              (CHR 97)),
                                                                                                          Con
                                                                                                            (some
                                                                                                              («namespace».Short
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "::"))))
                                                                                                            [ast.Lit
                                                                                                                (ast.Char
                                                                                                                  (CHR
                                                                                                                    108)),
                                                                                                              Con
                                                                                                                (some
                                                                                                                  («namespace».Short
                                                                                                                    (implode
                                                                                                                      (lit
                                                                                                                        "::"))))
                                                                                                                [ast.Lit
                                                                                                                    (ast.Char
                                                                                                                      (CHR
                                                                                                                        115)),
                                                                                                                  Con
                                                                                                                    (some
                                                                                                                      («namespace».Short
                                                                                                                        (implode
                                                                                                                          (lit
                                                                                                                            "[]"))))
                                                                                                                    []]]]]]]]]]]]]]]]]]]]]]]]),
                    (Pcon (some («namespace».Short (implode (lit "Bool_1")))) [Pvar (implode (lit "v4"))],
                      Con (some («namespace».Short (implode (lit "Inl"))))
                        [Con (some («namespace».Short (implode (lit "::"))))
                            [ast.Lit (ast.Char (CHR 73)),
                              Con (some («namespace».Short (implode (lit "::"))))
                                [ast.Lit (ast.Char (CHR 110)),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [ast.Lit (ast.Char (CHR 118)),
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [ast.Lit (ast.Char (CHR 97)),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [ast.Lit (ast.Char (CHR 108)),
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [ast.Lit (ast.Char (CHR 105)),
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [ast.Lit (ast.Char (CHR 100)),
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [ast.Lit (ast.Char (CHR 32)),
                                                          Con (some («namespace».Short (implode (lit "::"))))
                                                            [ast.Lit (ast.Char (CHR 108)),
                                                              Con (some («namespace».Short (implode (lit "::"))))
                                                                [ast.Lit (ast.Char (CHR 97)),
                                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                                    [ast.Lit (ast.Char (CHR 109)),
                                                                      Con
                                                                        (some («namespace».Short (implode (lit "::"))))
                                                                        [ast.Lit (ast.Char (CHR 98)),
                                                                          Con
                                                                            (some
                                                                              («namespace».Short (implode (lit "::"))))
                                                                            [ast.Lit (ast.Char (CHR 100)),
                                                                              Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "::"))))
                                                                                [ast.Lit (ast.Char (CHR 97)),
                                                                                  Con
                                                                                    (some
                                                                                      («namespace».Short
                                                                                        (implode (lit "::"))))
                                                                                    [ast.Lit (ast.Char (CHR 32)),
                                                                                      Con
                                                                                        (some
                                                                                          («namespace».Short
                                                                                            (implode (lit "::"))))
                                                                                        [ast.Lit (ast.Char (CHR 102)),
                                                                                          Con
                                                                                            (some
                                                                                              («namespace».Short
                                                                                                (implode (lit "::"))))
                                                                                            [ast.Lit
                                                                                                (ast.Char (CHR 111)),
                                                                                              Con
                                                                                                (some
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "::"))))
                                                                                                [ast.Lit
                                                                                                    (ast.Char
                                                                                                      (CHR 114)),
                                                                                                  Con
                                                                                                    (some
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit "::"))))
                                                                                                    [ast.Lit
                                                                                                        (ast.Char
                                                                                                          (CHR 109)),
                                                                                                      Con
                                                                                                        (some
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "::"))))
                                                                                                        [ast.Lit
                                                                                                            (ast.Char
                                                                                                              (CHR 97)),
                                                                                                          Con
                                                                                                            (some
                                                                                                              («namespace».Short
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "::"))))
                                                                                                            [ast.Lit
                                                                                                                (ast.Char
                                                                                                                  (CHR
                                                                                                                    108)),
                                                                                                              Con
                                                                                                                (some
                                                                                                                  («namespace».Short
                                                                                                                    (implode
                                                                                                                      (lit
                                                                                                                        "::"))))
                                                                                                                [ast.Lit
                                                                                                                    (ast.Char
                                                                                                                      (CHR
                                                                                                                        115)),
                                                                                                                  Con
                                                                                                                    (some
                                                                                                                      («namespace».Short
                                                                                                                        (implode
                                                                                                                          (lit
                                                                                                                            "[]"))))
                                                                                                                    []]]]]]]]]]]]]]]]]]]]]]]]),
                    (Pcon (some («namespace».Short (implode (lit "Word_1")))) [Pvar (implode (lit "v5"))],
                      App Opapp
                        [App Opapp
                            [ast.Ident («namespace».Short (implode (lit "cons_formals"))),
                              Con (some («namespace».Short (implode (lit "::"))))
                                [App Implode [ast.Ident («namespace».Short (implode (lit "v5")))],
                                  ast.Ident («namespace».Short (implode (lit "v11")))]],
                          ast.Ident («namespace».Short (implode (lit "v6")))]),
                    (Pcon (some («namespace».Short (implode (lit "Nil_1")))) [],
                      Con (some («namespace».Short (implode (lit "Inl"))))
                        [Con (some («namespace».Short (implode (lit "::"))))
                            [ast.Lit (ast.Char (CHR 73)),
                              Con (some («namespace».Short (implode (lit "::"))))
                                [ast.Lit (ast.Char (CHR 110)),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [ast.Lit (ast.Char (CHR 118)),
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [ast.Lit (ast.Char (CHR 97)),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [ast.Lit (ast.Char (CHR 108)),
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [ast.Lit (ast.Char (CHR 105)),
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [ast.Lit (ast.Char (CHR 100)),
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [ast.Lit (ast.Char (CHR 32)),
                                                          Con (some («namespace».Short (implode (lit "::"))))
                                                            [ast.Lit (ast.Char (CHR 108)),
                                                              Con (some («namespace».Short (implode (lit "::"))))
                                                                [ast.Lit (ast.Char (CHR 97)),
                                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                                    [ast.Lit (ast.Char (CHR 109)),
                                                                      Con
                                                                        (some («namespace».Short (implode (lit "::"))))
                                                                        [ast.Lit (ast.Char (CHR 98)),
                                                                          Con
                                                                            (some
                                                                              («namespace».Short (implode (lit "::"))))
                                                                            [ast.Lit (ast.Char (CHR 100)),
                                                                              Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "::"))))
                                                                                [ast.Lit (ast.Char (CHR 97)),
                                                                                  Con
                                                                                    (some
                                                                                      («namespace».Short
                                                                                        (implode (lit "::"))))
                                                                                    [ast.Lit (ast.Char (CHR 32)),
                                                                                      Con
                                                                                        (some
                                                                                          («namespace».Short
                                                                                            (implode (lit "::"))))
                                                                                        [ast.Lit (ast.Char (CHR 102)),
                                                                                          Con
                                                                                            (some
                                                                                              («namespace».Short
                                                                                                (implode (lit "::"))))
                                                                                            [ast.Lit
                                                                                                (ast.Char (CHR 111)),
                                                                                              Con
                                                                                                (some
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "::"))))
                                                                                                [ast.Lit
                                                                                                    (ast.Char
                                                                                                      (CHR 114)),
                                                                                                  Con
                                                                                                    (some
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit "::"))))
                                                                                                    [ast.Lit
                                                                                                        (ast.Char
                                                                                                          (CHR 109)),
                                                                                                      Con
                                                                                                        (some
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "::"))))
                                                                                                        [ast.Lit
                                                                                                            (ast.Char
                                                                                                              (CHR 97)),
                                                                                                          Con
                                                                                                            (some
                                                                                                              («namespace».Short
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "::"))))
                                                                                                            [ast.Lit
                                                                                                                (ast.Char
                                                                                                                  (CHR
                                                                                                                    108)),
                                                                                                              Con
                                                                                                                (some
                                                                                                                  («namespace».Short
                                                                                                                    (implode
                                                                                                                      (lit
                                                                                                                        "::"))))
                                                                                                                [ast.Lit
                                                                                                                    (ast.Char
                                                                                                                      (CHR
                                                                                                                        115)),
                                                                                                                  Con
                                                                                                                    (some
                                                                                                                      («namespace».Short
                                                                                                                        (implode
                                                                                                                          (lit
                                                                                                                            "[]"))))
                                                                                                                    []]]]]]]]]]]]]]]]]]]]]]]])]),
              (Pcon (some («namespace».Short (implode (lit "Num_1")))) [Pvar (implode (lit "v8"))],
                Con (some («namespace».Short (implode (lit "Inl"))))
                  [Con (some («namespace».Short (implode (lit "::"))))
                      [ast.Lit (ast.Char (CHR 73)),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [ast.Lit (ast.Char (CHR 110)),
                            Con (some («namespace».Short (implode (lit "::"))))
                              [ast.Lit (ast.Char (CHR 118)),
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [ast.Lit (ast.Char (CHR 97)),
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [ast.Lit (ast.Char (CHR 108)),
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [ast.Lit (ast.Char (CHR 105)),
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [ast.Lit (ast.Char (CHR 100)),
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [ast.Lit (ast.Char (CHR 32)),
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [ast.Lit (ast.Char (CHR 108)),
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [ast.Lit (ast.Char (CHR 97)),
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [ast.Lit (ast.Char (CHR 109)),
                                                                Con (some («namespace».Short (implode (lit "::"))))
                                                                  [ast.Lit (ast.Char (CHR 98)),
                                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                                      [ast.Lit (ast.Char (CHR 100)),
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "::"))))
                                                                          [ast.Lit (ast.Char (CHR 97)),
                                                                            Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "::"))))
                                                                              [ast.Lit (ast.Char (CHR 32)),
                                                                                Con
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "::"))))
                                                                                  [ast.Lit (ast.Char (CHR 102)),
                                                                                    Con
                                                                                      (some
                                                                                        («namespace».Short
                                                                                          (implode (lit "::"))))
                                                                                      [ast.Lit (ast.Char (CHR 111)),
                                                                                        Con
                                                                                          (some
                                                                                            («namespace».Short
                                                                                              (implode (lit "::"))))
                                                                                          [ast.Lit (ast.Char (CHR 114)),
                                                                                            Con
                                                                                              (some
                                                                                                («namespace».Short
                                                                                                  (implode (lit "::"))))
                                                                                              [ast.Lit
                                                                                                  (ast.Char (CHR 109)),
                                                                                                Con
                                                                                                  (some
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "::"))))
                                                                                                  [ast.Lit
                                                                                                      (ast.Char
                                                                                                        (CHR 97)),
                                                                                                    Con
                                                                                                      (some
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "::"))))
                                                                                                      [ast.Lit
                                                                                                          (ast.Char
                                                                                                            (CHR 108)),
                                                                                                        Con
                                                                                                          (some
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "::"))))
                                                                                                          [ast.Lit
                                                                                                              (ast.Char
                                                                                                                (CHR
                                                                                                                  115)),
                                                                                                            Con
                                                                                                              (some
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "[]"))))
                                                                                                              []]]]]]]]]]]]]]]]]]]]]]]]),
              (Pcon (some («namespace».Short (implode (lit "Bool_1")))) [Pvar (implode (lit "v9"))],
                Con (some («namespace».Short (implode (lit "Inl"))))
                  [Con (some («namespace».Short (implode (lit "::"))))
                      [ast.Lit (ast.Char (CHR 73)),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [ast.Lit (ast.Char (CHR 110)),
                            Con (some («namespace».Short (implode (lit "::"))))
                              [ast.Lit (ast.Char (CHR 118)),
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [ast.Lit (ast.Char (CHR 97)),
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [ast.Lit (ast.Char (CHR 108)),
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [ast.Lit (ast.Char (CHR 105)),
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [ast.Lit (ast.Char (CHR 100)),
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [ast.Lit (ast.Char (CHR 32)),
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [ast.Lit (ast.Char (CHR 108)),
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [ast.Lit (ast.Char (CHR 97)),
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [ast.Lit (ast.Char (CHR 109)),
                                                                Con (some («namespace».Short (implode (lit "::"))))
                                                                  [ast.Lit (ast.Char (CHR 98)),
                                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                                      [ast.Lit (ast.Char (CHR 100)),
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "::"))))
                                                                          [ast.Lit (ast.Char (CHR 97)),
                                                                            Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "::"))))
                                                                              [ast.Lit (ast.Char (CHR 32)),
                                                                                Con
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "::"))))
                                                                                  [ast.Lit (ast.Char (CHR 102)),
                                                                                    Con
                                                                                      (some
                                                                                        («namespace».Short
                                                                                          (implode (lit "::"))))
                                                                                      [ast.Lit (ast.Char (CHR 111)),
                                                                                        Con
                                                                                          (some
                                                                                            («namespace».Short
                                                                                              (implode (lit "::"))))
                                                                                          [ast.Lit (ast.Char (CHR 114)),
                                                                                            Con
                                                                                              (some
                                                                                                («namespace».Short
                                                                                                  (implode (lit "::"))))
                                                                                              [ast.Lit
                                                                                                  (ast.Char (CHR 109)),
                                                                                                Con
                                                                                                  (some
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "::"))))
                                                                                                  [ast.Lit
                                                                                                      (ast.Char
                                                                                                        (CHR 97)),
                                                                                                    Con
                                                                                                      (some
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "::"))))
                                                                                                      [ast.Lit
                                                                                                          (ast.Char
                                                                                                            (CHR 108)),
                                                                                                        Con
                                                                                                          (some
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "::"))))
                                                                                                          [ast.Lit
                                                                                                              (ast.Char
                                                                                                                (CHR
                                                                                                                  115)),
                                                                                                            Con
                                                                                                              (some
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "[]"))))
                                                                                                              []]]]]]]]]]]]]]]]]]]]]]]]),
              (Pcon (some («namespace».Short (implode (lit "Word_1")))) [Pvar (implode (lit "v10"))],
                Con (some («namespace».Short (implode (lit "Inr"))))
                  [Con none
                      [App Opapp
                          [ast.Ident
                              («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "rev")))),
                            ast.Ident («namespace».Short (implode (lit "v11")))],
                        Con (some («namespace».Short (implode (lit "Some"))))
                          [App Implode [ast.Ident («namespace».Short (implode (lit "v10")))]]]]),
              (Pcon (some («namespace».Short (implode (lit "Nil_1")))) [],
                Con (some («namespace».Short (implode (lit "Inr"))))
                  [Con none
                      [App Opapp
                          [ast.Ident
                              («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "rev")))),
                            ast.Ident («namespace».Short (implode (lit "v11")))],
                        Con (some («namespace».Short (implode (lit "None")))) []]])]))]
    (implode (lit "cons_formals"))

/- HOL4: scheme_compilerProg_env_17 = write «cons_formals» cons_formals_v scheme_compilerProg_env_16 -/
def scheme_compilerProg_env_17 : sem_env semanticPrimitives.v :=
  write (implode (lit "cons_formals")) cons_formals_v scheme_compilerProg_env_16

end scheme_compilerProg
