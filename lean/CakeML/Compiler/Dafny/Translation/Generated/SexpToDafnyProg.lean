import CakeML.Basis.ListProgSaved
import CakeML.Basis.Pure.Mlstring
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
import CakeML.Compiler.Dafny.Translation.Generated.ResultMonadProg
noncomputable section
open Classical
set_option linter.unusedVariables false

namespace sexp_to_dafnyProg
open HOL
open ast (App Compare Con Fun Ident If IntLit IntT Leq Let Lit Lt Mat Opapp Pcon Pvar StrLit StrT Strcat Test exp op opb pat prim_type test)
open ml_prog (init_env merge_env write)
open mlstring (implode mlstring)
open result_monadProg (result_monadProg_env_3)
open semanticPrimitives (Closure Recclosure sem_env v)

/- HOL4: to_mlstring_v =
  Closure (merge_env result_monadProg_env_3 init_env) «v3»
    (Mat (Var (Short «v3»))
       [(Pcon (SOME (Long «Sexp» (Short «Atom»))) [Pvar «v1»],Con (SOME (Short «Inr»)) [Var (Short «v1»)]);
        (Pcon (SOME (Long «Sexp» (Short «Expr»))) [Pvar «v2»],
         Con (SOME (Short «Inl»)) [Lit (StrLit «to_mlstring: Was not Atom»)])]) -/
def to_mlstring_v : v :=
  Closure (merge_env result_monadProg_env_3 init_env) (implode (lit "v3"))
    (Mat (Ident («namespace».Short (implode (lit "v3"))))
      [(Pcon (some («namespace».Long (implode (lit "Sexp")) («namespace».Short (implode (lit "Atom")))))
            [Pvar (implode (lit "v1"))],
          Con (some («namespace».Short (implode (lit "Inr")))) [Ident («namespace».Short (implode (lit "v1")))]),
        (Pcon (some («namespace».Long (implode (lit "Sexp")) («namespace».Short (implode (lit "Expr")))))
            [Pvar (implode (lit "v2"))],
          Con (some («namespace».Short (implode (lit "Inl"))))
            [Lit (StrLit (implode (lit "to_mlstring: Was not Atom")))])])

/- HOL4: sexp_to_dafnyProg_env = write «to_mlstring» to_mlstring_v result_monadProg_env_3 -/
def sexp_to_dafnyProg_env : sem_env v :=
  write (implode (lit "to_mlstring")) to_mlstring_v result_monadProg_env_3

/- HOL4: to_bool_v =
  Closure (merge_env sexp_to_dafnyProg_env init_env) «v3»
    (Mat (Var (Short «v3»))
       [(Pcon (SOME (Long «Sexp» (Short «Atom»))) [Pvar «v1»],
         If (App (Test Equal StrT) [Var (Short «v1»); Lit (StrLit «True»)])
           (Con (SOME (Short «Inr»)) [App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]])
           (If (App (Test Equal StrT) [Var (Short «v1»); Lit (StrLit «False»)])
              (Con (SOME (Short «Inr»)) [App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]])
              (Con (SOME (Short «Inl»)) [Lit (StrLit «to_bool: Not a bool»)])));
        (Pcon (SOME (Long «Sexp» (Short «Expr»))) [Pvar «v2»],
         Con (SOME (Short «Inl»)) [Lit (StrLit «to_bool: Was not Atom»)])]) -/
def to_bool_v : v :=
  Closure (merge_env sexp_to_dafnyProg_env init_env) (implode (lit "v3"))
    (Mat (Ident («namespace».Short (implode (lit "v3"))))
      [(Pcon (some («namespace».Long (implode (lit "Sexp")) («namespace».Short (implode (lit "Atom")))))
            [Pvar (implode (lit "v1"))],
          If
            (App (Test ast.Equal StrT)
              [Ident («namespace».Short (implode (lit "v1"))), Lit (StrLit (implode (lit "True")))])
            (Con (some («namespace».Short (implode (lit "Inr"))))
              [App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]])
            (If
              (App (Test ast.Equal StrT)
                [Ident («namespace».Short (implode (lit "v1"))), Lit (StrLit (implode (lit "False")))])
              (Con (some («namespace».Short (implode (lit "Inr"))))
                [App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]])
              (Con (some («namespace».Short (implode (lit "Inl"))))
                [Lit (StrLit (implode (lit "to_bool: Not a bool")))]))),
        (Pcon (some («namespace».Long (implode (lit "Sexp")) («namespace».Short (implode (lit "Expr")))))
            [Pvar (implode (lit "v2"))],
          Con (some («namespace».Short (implode (lit "Inl")))) [Lit (StrLit (implode (lit "to_bool: Was not Atom")))])])

/- HOL4: sexp_to_dafnyProg_env_0 = write «to_bool» to_bool_v sexp_to_dafnyProg_env -/
def sexp_to_dafnyProg_env_0 : sem_env v := write (implode (lit "to_bool")) to_bool_v sexp_to_dafnyProg_env

/- HOL4: to_int_v =
  Closure (merge_env sexp_to_dafnyProg_env_0 init_env) «v4»
    (Mat (Var (Short «v4»))
       [(Pcon (SOME (Long «Sexp» (Short «Atom»))) [Pvar «v2»],
         Mat (App Opapp [Var (Long «Int» (Short «fromString»)); Var (Short «v2»)])
           [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «Inl»)) [Lit (StrLit «to_int: fromString failed»)]);
            (Pcon (SOME (Short «Some»)) [Pvar «v1»],Con (SOME (Short «Inr»)) [Var (Short «v1»)])]);
        (Pcon (SOME (Long «Sexp» (Short «Expr»))) [Pvar «v3»],
         Con (SOME (Short «Inl»)) [Lit (StrLit «to_int: Was not Atom»)])]) -/
def to_int_v : v :=
  Closure (merge_env sexp_to_dafnyProg_env_0 init_env) (implode (lit "v4"))
    (Mat (Ident («namespace».Short (implode (lit "v4"))))
      [(Pcon (some («namespace».Long (implode (lit "Sexp")) («namespace».Short (implode (lit "Atom")))))
            [Pvar (implode (lit "v2"))],
          Mat
            (App Opapp
              [Ident («namespace».Long (implode (lit "Int")) («namespace».Short (implode (lit "fromString")))),
                Ident («namespace».Short (implode (lit "v2")))])
            [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                Con (some («namespace».Short (implode (lit "Inl"))))
                  [Lit (StrLit (implode (lit "to_int: fromString failed")))]),
              (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v1"))],
                Con (some («namespace».Short (implode (lit "Inr"))))
                  [Ident («namespace».Short (implode (lit "v1")))])]),
        (Pcon (some («namespace».Long (implode (lit "Sexp")) («namespace».Short (implode (lit "Expr")))))
            [Pvar (implode (lit "v3"))],
          Con (some («namespace».Short (implode (lit "Inl")))) [Lit (StrLit (implode (lit "to_int: Was not Atom")))])])

/- HOL4: sexp_to_dafnyProg_env_1 = write «to_int» to_int_v sexp_to_dafnyProg_env_0 -/
def sexp_to_dafnyProg_env_1 : sem_env v := write (implode (lit "to_int")) to_int_v sexp_to_dafnyProg_env_0

/- HOL4: dest_expr_1_v =
  Closure (merge_env sexp_to_dafnyProg_env_1 init_env) «v3»
    (Mat (Var (Short «v3»))
       [(Pcon (SOME (Long «Sexp» (Short «Atom»))) [Pvar «v1»],
         Con (SOME (Short «Inl»)) [Lit (StrLit «dest_expr: Was not Expr»)]);
        (Pcon (SOME (Long «Sexp» (Short «Expr»))) [Pvar «v2»],Con (SOME (Short «Inr»)) [Var (Short «v2»)])]) -/
def dest_expr_1_v : v :=
  Closure (merge_env sexp_to_dafnyProg_env_1 init_env) (implode (lit "v3"))
    (Mat (Ident («namespace».Short (implode (lit "v3"))))
      [(Pcon (some («namespace».Long (implode (lit "Sexp")) («namespace».Short (implode (lit "Atom")))))
            [Pvar (implode (lit "v1"))],
          Con (some («namespace».Short (implode (lit "Inl"))))
            [Lit (StrLit (implode (lit "dest_expr: Was not Expr")))]),
        (Pcon (some («namespace».Long (implode (lit "Sexp")) («namespace».Short (implode (lit "Expr")))))
            [Pvar (implode (lit "v2"))],
          Con (some («namespace».Short (implode (lit "Inr")))) [Ident («namespace».Short (implode (lit "v2")))])])

/- HOL4: sexp_to_dafnyProg_env_2 = write «dest_expr_1» dest_expr_1_v sexp_to_dafnyProg_env_1 -/
def sexp_to_dafnyProg_env_2 : sem_env v :=
  write (implode (lit "dest_expr_1")) dest_expr_1_v sexp_to_dafnyProg_env_1

/- HOL4: split_1_v =
  Closure (merge_env sexp_to_dafnyProg_env_2 init_env) «v7»
    (Mat (Var (Short «v7»))
       [(Pcon (SOME (Long «Sexp» (Short «Atom»))) [Pvar «v1»],
         Con (SOME (Short «Inl»)) [Lit (StrLit «split: Did not match pattern»)]);
        (Pcon (SOME (Long «Sexp» (Short «Expr»))) [Pvar «v6»],
         Mat (Var (Short «v6»))
           [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «Inl»)) [Lit (StrLit «split: Did not match pattern»)]);
            (Pcon (SOME (Short «::»)) [Pvar «v5»; Pvar «v4»],
             Mat (Var (Short «v5»))
               [(Pcon (SOME (Long «Sexp» (Short «Atom»))) [Pvar «v2»],
                 Con (SOME (Short «Inr»)) [Tuple [Var (Short «v2»); Var (Short «v4»)]]);
                (Pcon (SOME (Long «Sexp» (Short «Expr»))) [Pvar «v3»],
                 Con (SOME (Short «Inl»)) [Lit (StrLit «split: Did not match pattern»)])])])]) -/
def split_1_v : v :=
  Closure (merge_env sexp_to_dafnyProg_env_2 init_env) (implode (lit "v7"))
    (Mat (Ident («namespace».Short (implode (lit "v7"))))
      [(Pcon (some («namespace».Long (implode (lit "Sexp")) («namespace».Short (implode (lit "Atom")))))
            [Pvar (implode (lit "v1"))],
          Con (some («namespace».Short (implode (lit "Inl"))))
            [Lit (StrLit (implode (lit "split: Did not match pattern")))]),
        (Pcon (some («namespace».Long (implode (lit "Sexp")) («namespace».Short (implode (lit "Expr")))))
            [Pvar (implode (lit "v6"))],
          Mat (Ident («namespace».Short (implode (lit "v6"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                Con (some («namespace».Short (implode (lit "Inl"))))
                  [Lit (StrLit (implode (lit "split: Did not match pattern")))]),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                Mat (Ident («namespace».Short (implode (lit "v5"))))
                  [(Pcon (some («namespace».Long (implode (lit "Sexp")) («namespace».Short (implode (lit "Atom")))))
                        [Pvar (implode (lit "v2"))],
                      Con (some («namespace».Short (implode (lit "Inr"))))
                        [Con none
                            [Ident («namespace».Short (implode (lit "v2"))),
                              Ident («namespace».Short (implode (lit "v4")))]]),
                    (Pcon (some («namespace».Long (implode (lit "Sexp")) («namespace».Short (implode (lit "Expr")))))
                        [Pvar (implode (lit "v3"))],
                      Con (some («namespace».Short (implode (lit "Inl"))))
                        [Lit (StrLit (implode (lit "split: Did not match pattern")))])])])])

/- HOL4: sexp_to_dafnyProg_env_3 = write «split_1» split_1_v sexp_to_dafnyProg_env_2 -/
def sexp_to_dafnyProg_env_3 : sem_env v := write (implode (lit "split_1")) split_1_v sexp_to_dafnyProg_env_2

/- HOL4: dest_fail_v =
  Closure (merge_env sexp_to_dafnyProg_env_3 init_env) «v3»
    (Fun «v4»
       (Let (SOME «v2») (App Opapp [Var (Long «Int» (Short «toString»)); Var (Short «v3»)])
          (Let (SOME «v1»)
             (App Opapp
                [Var (Long «Int» (Short «toString»)); App Opapp [Var (Long «List» (Short «length»)); Var (Short «v4»)]])
             (Con (SOME (Short «Inl»))
                [App Strcat
                   [Con (SOME (Short «::»))
                      [Lit (StrLit «dest»);
                       Con (SOME (Short «::»))
                         [Var (Short «v2»);
                          Con (SOME (Short «::»))
                            [Lit (StrLit «: Expected length »);
                             Con (SOME (Short «::»))
                               [Var (Short «v2»);
                                Con (SOME (Short «::»))
                                  [Lit (StrLit «, received length »);
                                   Con (SOME (Short «::»)) [Var (Short «v1»); Con (SOME (Short «[]»)) []]]]]]]]])))) -/
def dest_fail_v : v :=
  Closure (merge_env sexp_to_dafnyProg_env_3 init_env) (implode (lit "v3"))
    (Fun (implode (lit "v4"))
      (Let (some (implode (lit "v2")))
        (App Opapp
          [Ident («namespace».Long (implode (lit "Int")) («namespace».Short (implode (lit "toString")))),
            Ident («namespace».Short (implode (lit "v3")))])
        (Let (some (implode (lit "v1")))
          (App Opapp
            [Ident («namespace».Long (implode (lit "Int")) («namespace».Short (implode (lit "toString")))),
              App Opapp
                [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "length")))),
                  Ident («namespace».Short (implode (lit "v4")))]])
          (Con (some («namespace».Short (implode (lit "Inl"))))
            [App Strcat
                [Con (some («namespace».Short (implode (lit "::"))))
                    [Lit (StrLit (implode (lit "dest"))),
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Ident («namespace».Short (implode (lit "v2"))),
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Lit (StrLit (implode (lit ": Expected length "))),
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Ident («namespace».Short (implode (lit "v2"))),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Lit (StrLit (implode (lit ", received length "))),
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Ident («namespace».Short (implode (lit "v1"))),
                                          Con (some («namespace».Short (implode (lit "[]")))) []]]]]]]]]))))

/- HOL4: sexp_to_dafnyProg_env_4 = write «dest_fail» dest_fail_v sexp_to_dafnyProg_env_3 -/
def sexp_to_dafnyProg_env_4 : sem_env v :=
  write (implode (lit "dest_fail")) dest_fail_v sexp_to_dafnyProg_env_3

/- HOL4: dest0_v =
  Closure (merge_env sexp_to_dafnyProg_env_4 init_env) «v3»
    (Mat (Var (Short «v3»))
       [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «Inr»)) [Unit]);
        (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
         App Opapp
           [App Opapp [Var (Short «dest_fail»); Lit (IntLit 0)];
            Con (SOME (Short «::»)) [Var (Short «v2»); Var (Short «v1»)]])]) -/
def dest0_v : v :=
  Closure (merge_env sexp_to_dafnyProg_env_4 init_env) (implode (lit "v3"))
    (Mat (Ident («namespace».Short (implode (lit "v3"))))
      [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
          Con (some («namespace».Short (implode (lit "Inr")))) [Con none []]),
        (Pcon (some («namespace».Short (implode (lit "::")))) [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          App Opapp
            [App Opapp [Ident («namespace».Short (implode (lit "dest_fail"))), Lit (IntLit (int_of_num 0))],
              Con (some («namespace».Short (implode (lit "::"))))
                [Ident («namespace».Short (implode (lit "v2"))), Ident («namespace».Short (implode (lit "v1")))]])])

/- HOL4: sexp_to_dafnyProg_env_5 = write «dest0» dest0_v sexp_to_dafnyProg_env_4 -/
def sexp_to_dafnyProg_env_5 : sem_env v := write (implode (lit "dest0")) dest0_v sexp_to_dafnyProg_env_4

/- HOL4: list_case_v =
  Closure (merge_env sexp_to_dafnyProg_env_5 init_env) «v4»
    (Fun «v5»
       (Fun «v3»
          (Mat (Var (Short «v4»))
             [(Pcon (SOME (Short «[]»)) [],Var (Short «v5»));
              (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
               App Opapp [App Opapp [Var (Short «v3»); Var (Short «v2»)]; Var (Short «v1»)])]))) -/
def list_case_v : v :=
  Closure (merge_env sexp_to_dafnyProg_env_5 init_env) (implode (lit "v4"))
    (Fun (implode (lit "v5"))
      (Fun (implode (lit "v3"))
        (Mat (Ident («namespace».Short (implode (lit "v4"))))
          [(Pcon (some («namespace».Short (implode (lit "[]")))) [], Ident («namespace».Short (implode (lit "v5")))),
            (Pcon (some («namespace».Short (implode (lit "::"))))
                [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
              App Opapp
                [App Opapp
                    [Ident («namespace».Short (implode (lit "v3"))), Ident («namespace».Short (implode (lit "v2")))],
                  Ident («namespace».Short (implode (lit "v1")))])])))

/- HOL4: sexp_to_dafnyProg_env_6 = write «list_case» list_case_v sexp_to_dafnyProg_env_5 -/
def sexp_to_dafnyProg_env_6 : sem_env v :=
  write (implode (lit "list_case")) list_case_v sexp_to_dafnyProg_env_5

/- HOL4: dest1_v =
  Closure (merge_env sexp_to_dafnyProg_env_6 init_env) «v5»
    (Mat (Var (Short «v5»))
       [(Pcon (SOME (Short «[]»)) [],
         App Opapp [App Opapp [Var (Short «dest_fail»); Lit (IntLit 1)]; Con (SOME (Short «[]»)) []]);
        (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
         Mat (Var (Short «v3»))
           [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «Inr»)) [Var (Short «v4»)]);
            (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
             App Opapp
               [App Opapp [Var (Short «dest_fail»); Lit (IntLit 1)];
                Con (SOME (Short «::»)) [Var (Short «v4»); Con (SOME (Short «::»)) [Var (Short «v2»); Var (Short «v1»)]]])])]) -/
def dest1_v : v :=
  Closure (merge_env sexp_to_dafnyProg_env_6 init_env) (implode (lit "v5"))
    (Mat (Ident («namespace».Short (implode (lit "v5"))))
      [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
          App Opapp
            [App Opapp [Ident («namespace».Short (implode (lit "dest_fail"))), Lit (IntLit (int_of_num 1))],
              Con (some («namespace».Short (implode (lit "[]")))) []]),
        (Pcon (some («namespace».Short (implode (lit "::")))) [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
          Mat (Ident («namespace».Short (implode (lit "v3"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                Con (some («namespace».Short (implode (lit "Inr")))) [Ident («namespace».Short (implode (lit "v4")))]),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                App Opapp
                  [App Opapp [Ident («namespace».Short (implode (lit "dest_fail"))), Lit (IntLit (int_of_num 1))],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Ident («namespace».Short (implode (lit "v4"))),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Ident («namespace».Short (implode (lit "v2"))),
                            Ident («namespace».Short (implode (lit "v1")))]]])])])

/- HOL4: sexp_to_dafnyProg_env_7 = write «dest1» dest1_v sexp_to_dafnyProg_env_6 -/
def sexp_to_dafnyProg_env_7 : sem_env v := write (implode (lit "dest1")) dest1_v sexp_to_dafnyProg_env_6

/- HOL4: dest2_v =
  Closure (merge_env sexp_to_dafnyProg_env_7 init_env) «v7»
    (Mat (Var (Short «v7»))
       [(Pcon (SOME (Short «[]»)) [],
         App Opapp [App Opapp [Var (Short «dest_fail»); Lit (IntLit 2)]; Con (SOME (Short «[]»)) []]);
        (Pcon (SOME (Short «::»)) [Pvar «v6»; Pvar «v5»],
         Mat (Var (Short «v5»))
           [(Pcon (SOME (Short «[]»)) [],
             App Opapp
               [App Opapp [Var (Short «dest_fail»); Lit (IntLit 2)];
                Con (SOME (Short «::»)) [Var (Short «v6»); Con (SOME (Short «[]»)) []]]);
            (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
             Mat (Var (Short «v3»))
               [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «Inr»)) [Tuple [Var (Short «v6»); Var (Short «v4»)]]);
                (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
                 App Opapp
                   [App Opapp [Var (Short «dest_fail»); Lit (IntLit 2)];
                    Con (SOME (Short «::»))
                      [Var (Short «v6»);
                       Con (SOME (Short «::»))
                         [Var (Short «v4»); Con (SOME (Short «::»)) [Var (Short «v2»); Var (Short «v1»)]]]])])])]) -/
def dest2_v : v :=
  Closure (merge_env sexp_to_dafnyProg_env_7 init_env) (implode (lit "v7"))
    (Mat (Ident («namespace».Short (implode (lit "v7"))))
      [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
          App Opapp
            [App Opapp [Ident («namespace».Short (implode (lit "dest_fail"))), Lit (IntLit (int_of_num 2))],
              Con (some («namespace».Short (implode (lit "[]")))) []]),
        (Pcon (some («namespace».Short (implode (lit "::")))) [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
          Mat (Ident («namespace».Short (implode (lit "v5"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                App Opapp
                  [App Opapp [Ident («namespace».Short (implode (lit "dest_fail"))), Lit (IntLit (int_of_num 2))],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Ident («namespace».Short (implode (lit "v6"))),
                        Con (some («namespace».Short (implode (lit "[]")))) []]]),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                Mat (Ident («namespace».Short (implode (lit "v3"))))
                  [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                      Con (some («namespace».Short (implode (lit "Inr"))))
                        [Con none
                            [Ident («namespace».Short (implode (lit "v6"))),
                              Ident («namespace».Short (implode (lit "v4")))]]),
                    (Pcon (some («namespace».Short (implode (lit "::"))))
                        [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                      App Opapp
                        [App Opapp [Ident («namespace».Short (implode (lit "dest_fail"))), Lit (IntLit (int_of_num 2))],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Ident («namespace».Short (implode (lit "v6"))),
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Ident («namespace».Short (implode (lit "v4"))),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Ident («namespace».Short (implode (lit "v2"))),
                                      Ident («namespace».Short (implode (lit "v1")))]]]])])])])

/- HOL4: sexp_to_dafnyProg_env_8 = write «dest2» dest2_v sexp_to_dafnyProg_env_7 -/
def sexp_to_dafnyProg_env_8 : sem_env v := write (implode (lit "dest2")) dest2_v sexp_to_dafnyProg_env_7

/- HOL4: dest3_v =
  Closure (merge_env sexp_to_dafnyProg_env_8 init_env) «v9»
    (Mat (Var (Short «v9»))
       [(Pcon (SOME (Short «[]»)) [],
         App Opapp [App Opapp [Var (Short «dest_fail»); Lit (IntLit 3)]; Con (SOME (Short «[]»)) []]);
        (Pcon (SOME (Short «::»)) [Pvar «v8»; Pvar «v7»],
         Mat (Var (Short «v7»))
           [(Pcon (SOME (Short «[]»)) [],
             App Opapp
               [App Opapp [Var (Short «dest_fail»); Lit (IntLit 3)];
                Con (SOME (Short «::»)) [Var (Short «v8»); Con (SOME (Short «[]»)) []]]);
            (Pcon (SOME (Short «::»)) [Pvar «v6»; Pvar «v5»],
             Mat (Var (Short «v5»))
               [(Pcon (SOME (Short «[]»)) [],
                 App Opapp
                   [App Opapp [Var (Short «dest_fail»); Lit (IntLit 3)];
                    Con (SOME (Short «::»))
                      [Var (Short «v8»); Con (SOME (Short «::»)) [Var (Short «v6»); Con (SOME (Short «[]»)) []]]]);
                (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
                 Mat (Var (Short «v3»))
                   [(Pcon (SOME (Short «[]»)) [],
                     Con (SOME (Short «Inr»)) [Tuple [Var (Short «v8»); Tuple [Var (Short «v6»); Var (Short «v4»)]]]);
                    (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
                     App Opapp
                       [App Opapp [Var (Short «dest_fail»); Lit (IntLit 3)];
                        Con (SOME (Short «::»))
                          [Var (Short «v8»);
                           Con (SOME (Short «::»))
                             [Var (Short «v6»);
                              Con (SOME (Short «::»))
                                [Var (Short «v4»); Con (SOME (Short «::»)) [Var (Short «v2»); Var (Short «v1»)]]]]])])])])]) -/
def dest3_v : v :=
  Closure (merge_env sexp_to_dafnyProg_env_8 init_env) (implode (lit "v9"))
    (Mat (Ident («namespace».Short (implode (lit "v9"))))
      [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
          App Opapp
            [App Opapp [Ident («namespace».Short (implode (lit "dest_fail"))), Lit (IntLit (int_of_num 3))],
              Con (some («namespace».Short (implode (lit "[]")))) []]),
        (Pcon (some («namespace».Short (implode (lit "::")))) [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
          Mat (Ident («namespace».Short (implode (lit "v7"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                App Opapp
                  [App Opapp [Ident («namespace».Short (implode (lit "dest_fail"))), Lit (IntLit (int_of_num 3))],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Ident («namespace».Short (implode (lit "v8"))),
                        Con (some («namespace».Short (implode (lit "[]")))) []]]),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                Mat (Ident («namespace».Short (implode (lit "v5"))))
                  [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                      App Opapp
                        [App Opapp [Ident («namespace».Short (implode (lit "dest_fail"))), Lit (IntLit (int_of_num 3))],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Ident («namespace».Short (implode (lit "v8"))),
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Ident («namespace».Short (implode (lit "v6"))),
                                  Con (some («namespace».Short (implode (lit "[]")))) []]]]),
                    (Pcon (some («namespace».Short (implode (lit "::"))))
                        [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                      Mat (Ident («namespace».Short (implode (lit "v3"))))
                        [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                            Con (some («namespace».Short (implode (lit "Inr"))))
                              [Con none
                                  [Ident («namespace».Short (implode (lit "v8"))),
                                    Con none
                                      [Ident («namespace».Short (implode (lit "v6"))),
                                        Ident («namespace».Short (implode (lit "v4")))]]]),
                          (Pcon (some («namespace».Short (implode (lit "::"))))
                              [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                            App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "dest_fail"))), Lit (IntLit (int_of_num 3))],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Ident («namespace».Short (implode (lit "v8"))),
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Ident («namespace».Short (implode (lit "v6"))),
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Ident («namespace».Short (implode (lit "v4"))),
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Ident («namespace».Short (implode (lit "v2"))),
                                                Ident («namespace».Short (implode (lit "v1")))]]]]])])])])])

/- HOL4: sexp_to_dafnyProg_env_9 = write «dest3» dest3_v sexp_to_dafnyProg_env_8 -/
def sexp_to_dafnyProg_env_9 : sem_env v := write (implode (lit "dest3")) dest3_v sexp_to_dafnyProg_env_8

/- HOL4: dest5_v =
  Closure (merge_env sexp_to_dafnyProg_env_9 init_env) «v13»
    (Mat (Var (Short «v13»))
       [(Pcon (SOME (Short «[]»)) [],
         App Opapp [App Opapp [Var (Short «dest_fail»); Lit (IntLit 5)]; Con (SOME (Short «[]»)) []]);
        (Pcon (SOME (Short «::»)) [Pvar «v12»; Pvar «v11»],
         Mat (Var (Short «v11»))
           [(Pcon (SOME (Short «[]»)) [],
             App Opapp
               [App Opapp [Var (Short «dest_fail»); Lit (IntLit 5)];
                Con (SOME (Short «::»)) [Var (Short «v12»); Con (SOME (Short «[]»)) []]]);
            (Pcon (SOME (Short «::»)) [Pvar «v10»; Pvar «v9»],
             Mat (Var (Short «v9»))
               [(Pcon (SOME (Short «[]»)) [],
                 App Opapp
                   [App Opapp [Var (Short «dest_fail»); Lit (IntLit 5)];
                    Con (SOME (Short «::»))
                      [Var (Short «v12»); Con (SOME (Short «::»)) [Var (Short «v10»); Con (SOME (Short «[]»)) []]]]);
                (Pcon (SOME (Short «::»)) [Pvar «v8»; Pvar «v7»],
                 Mat (Var (Short «v7»))
                   [(Pcon (SOME (Short «[]»)) [],
                     App Opapp
                       [App Opapp [Var (Short «dest_fail»); Lit (IntLit 5)];
                        Con (SOME (Short «::»))
                          [Var (Short «v12»);
                           Con (SOME (Short «::»))
                             [Var (Short «v10»); Con (SOME (Short «::»)) [Var (Short «v8»); Con (SOME (Short «[]»)) []]]]]);
                    (Pcon (SOME (Short «::»)) [Pvar «v6»; Pvar «v5»],
                     Mat (Var (Short «v5»))
                       [(Pcon (SOME (Short «[]»)) [],
                         App Opapp
                           [App Opapp [Var (Short «dest_fail»); Lit (IntLit 5)];
                            Con (SOME (Short «::»))
                              [Var (Short «v12»);
                               Con (SOME (Short «::»))
                                 [Var (Short «v10»);
                                  Con (SOME (Short «::»))
                                    [Var (Short «v8»);
                                     Con (SOME (Short «::»)) [Var (Short «v6»); Con (SOME (Short «[]»)) []]]]]]);
                        (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
                         Mat (Var (Short «v3»))
                           [(Pcon (SOME (Short «[]»)) [],
                             Con (SOME (Short «Inr»))
                               [Tuple
                                  [Var (Short «v12»);
                                   Tuple
                                     [Var (Short «v10»);
                                      Tuple [Var (Short «v8»); Tuple [Var (Short «v6»); Var (Short «v4»)]]]]]);
                            (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
                             App Opapp
                               [App Opapp [Var (Short «dest_fail»); Lit (IntLit 5)];
                                Con (SOME (Short «::»))
                                  [Var (Short «v12»);
                                   Con (SOME (Short «::»))
                                     [Var (Short «v10»);
                                      Con (SOME (Short «::»))
                                        [Var (Short «v8»);
                                         Con (SOME (Short «::»))
                                           [Var (Short «v6»);
                                            Con (SOME (Short «::»))
                                              [Var (Short «v4»);
                                               Con (SOME (Short «::»)) [Var (Short «v2»); Var (Short «v1»)]]]]]]])])])])])])]) -/
def dest5_v : v :=
  Closure (merge_env sexp_to_dafnyProg_env_9 init_env) (implode (lit "v13"))
    (Mat (Ident («namespace».Short (implode (lit "v13"))))
      [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
          App Opapp
            [App Opapp [Ident («namespace».Short (implode (lit "dest_fail"))), Lit (IntLit (int_of_num 5))],
              Con (some («namespace».Short (implode (lit "[]")))) []]),
        (Pcon (some («namespace».Short (implode (lit "::")))) [Pvar (implode (lit "v12")), Pvar (implode (lit "v11"))],
          Mat (Ident («namespace».Short (implode (lit "v11"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                App Opapp
                  [App Opapp [Ident («namespace».Short (implode (lit "dest_fail"))), Lit (IntLit (int_of_num 5))],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Ident («namespace».Short (implode (lit "v12"))),
                        Con (some («namespace».Short (implode (lit "[]")))) []]]),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v10")), Pvar (implode (lit "v9"))],
                Mat (Ident («namespace».Short (implode (lit "v9"))))
                  [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                      App Opapp
                        [App Opapp [Ident («namespace».Short (implode (lit "dest_fail"))), Lit (IntLit (int_of_num 5))],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Ident («namespace».Short (implode (lit "v12"))),
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Ident («namespace».Short (implode (lit "v10"))),
                                  Con (some («namespace».Short (implode (lit "[]")))) []]]]),
                    (Pcon (some («namespace».Short (implode (lit "::"))))
                        [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
                      Mat (Ident («namespace».Short (implode (lit "v7"))))
                        [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                            App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "dest_fail"))), Lit (IntLit (int_of_num 5))],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Ident («namespace».Short (implode (lit "v12"))),
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Ident («namespace».Short (implode (lit "v10"))),
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Ident («namespace».Short (implode (lit "v8"))),
                                            Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
                          (Pcon (some («namespace».Short (implode (lit "::"))))
                              [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                            Mat (Ident («namespace».Short (implode (lit "v5"))))
                              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                  App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "dest_fail"))),
                                          Lit (IntLit (int_of_num 5))],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Ident («namespace».Short (implode (lit "v12"))),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Ident («namespace».Short (implode (lit "v10"))),
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Ident («namespace».Short (implode (lit "v8"))),
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [Ident («namespace».Short (implode (lit "v6"))),
                                                      Con (some («namespace».Short (implode (lit "[]")))) []]]]]]),
                                (Pcon (some («namespace».Short (implode (lit "::"))))
                                    [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                                  Mat (Ident («namespace».Short (implode (lit "v3"))))
                                    [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                        Con (some («namespace».Short (implode (lit "Inr"))))
                                          [Con none
                                              [Ident («namespace».Short (implode (lit "v12"))),
                                                Con none
                                                  [Ident («namespace».Short (implode (lit "v10"))),
                                                    Con none
                                                      [Ident («namespace».Short (implode (lit "v8"))),
                                                        Con none
                                                          [Ident («namespace».Short (implode (lit "v6"))),
                                                            Ident («namespace».Short (implode (lit "v4")))]]]]]),
                                      (Pcon (some («namespace».Short (implode (lit "::"))))
                                          [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                                        App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "dest_fail"))),
                                                Lit (IntLit (int_of_num 5))],
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Ident («namespace».Short (implode (lit "v12"))),
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Ident («namespace».Short (implode (lit "v10"))),
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Ident («namespace».Short (implode (lit "v8"))),
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [Ident («namespace».Short (implode (lit "v6"))),
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [Ident («namespace».Short (implode (lit "v4"))),
                                                                Con (some («namespace».Short (implode (lit "::"))))
                                                                  [Ident («namespace».Short (implode (lit "v2"))),
                                                                    Ident
                                                                      («namespace».Short
                                                                        (implode (lit "v1")))]]]]]]])])])])])])])

/- HOL4: sexp_to_dafnyProg_env_10 = write «dest5» dest5_v sexp_to_dafnyProg_env_9 -/
def sexp_to_dafnyProg_env_10 : sem_env v := write (implode (lit "dest5")) dest5_v sexp_to_dafnyProg_env_9

/- HOL4: dest7_v =
  Closure (merge_env sexp_to_dafnyProg_env_10 init_env) «v17»
    (Mat (Var (Short «v17»))
       [(Pcon (SOME (Short «[]»)) [],
         App Opapp [App Opapp [Var (Short «dest_fail»); Lit (IntLit 7)]; Con (SOME (Short «[]»)) []]);
        (Pcon (SOME (Short «::»)) [Pvar «v16»; Pvar «v15»],
         Mat (Var (Short «v15»))
           [(Pcon (SOME (Short «[]»)) [],
             App Opapp
               [App Opapp [Var (Short «dest_fail»); Lit (IntLit 7)];
                Con (SOME (Short «::»)) [Var (Short «v16»); Con (SOME (Short «[]»)) []]]);
            (Pcon (SOME (Short «::»)) [Pvar «v14»; Pvar «v13»],
             Mat (Var (Short «v13»))
               [(Pcon (SOME (Short «[]»)) [],
                 App Opapp
                   [App Opapp [Var (Short «dest_fail»); Lit (IntLit 7)];
                    Con (SOME (Short «::»))
                      [Var (Short «v16»); Con (SOME (Short «::»)) [Var (Short «v14»); Con (SOME (Short «[]»)) []]]]);
                (Pcon (SOME (Short «::»)) [Pvar «v12»; Pvar «v11»],
                 Mat (Var (Short «v11»))
                   [(Pcon (SOME (Short «[]»)) [],
                     App Opapp
                       [App Opapp [Var (Short «dest_fail»); Lit (IntLit 7)];
                        Con (SOME (Short «::»))
                          [Var (Short «v16»);
                           Con (SOME (Short «::»))
                             [Var (Short «v14»);
                              Con (SOME (Short «::»)) [Var (Short «v12»); Con (SOME (Short «[]»)) []]]]]);
                    (Pcon (SOME (Short «::»)) [Pvar «v10»; Pvar «v9»],
                     Mat (Var (Short «v9»))
                       [(Pcon (SOME (Short «[]»)) [],
                         App Opapp
                           [App Opapp [Var (Short «dest_fail»); Lit (IntLit 7)];
                            Con (SOME (Short «::»))
                              [Var (Short «v16»);
                               Con (SOME (Short «::»))
                                 [Var (Short «v14»);
                                  Con (SOME (Short «::»))
                                    [Var (Short «v12»);
                                     Con (SOME (Short «::»)) [Var (Short «v10»); Con (SOME (Short «[]»)) []]]]]]);
                        (Pcon (SOME (Short «::»)) [Pvar «v8»; Pvar «v7»],
                         Mat (Var (Short «v7»))
                           [(Pcon (SOME (Short «[]»)) [],
                             App Opapp
                               [App Opapp [Var (Short «dest_fail»); Lit (IntLit 7)];
                                Con (SOME (Short «::»))
                                  [Var (Short «v16»);
                                   Con (SOME (Short «::»))
                                     [Var (Short «v14»);
                                      Con (SOME (Short «::»))
                                        [Var (Short «v12»);
                                         Con (SOME (Short «::»))
                                           [Var (Short «v10»);
                                            Con (SOME (Short «::»)) [Var (Short «v8»); Con (SOME (Short «[]»)) []]]]]]]);
                            (Pcon (SOME (Short «::»)) [Pvar «v6»; Pvar «v5»],
                             Mat (Var (Short «v5»))
                               [(Pcon (SOME (Short «[]»)) [],
                                 App Opapp
                                   [App Opapp [Var (Short «dest_fail»); Lit (IntLit 7)];
                                    Con (SOME (Short «::»))
                                      [Var (Short «v16»);
                                       Con (SOME (Short «::»))
                                         [Var (Short «v14»);
                                          Con (SOME (Short «::»))
                                            [Var (Short «v12»);
                                             Con (SOME (Short «::»))
                                               [Var (Short «v10»);
                                                Con (SOME (Short «::»))
                                                  [Var (Short «v8»);
                                                   Con (SOME (Short «::»))
                                                     [Var (Short «v6»); Con (SOME (Short «[]»)) []]]]]]]]);
                                (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
                                 Mat (Var (Short «v3»))
                                   [(Pcon (SOME (Short «[]»)) [],
                                     Con (SOME (Short «Inr»))
                                       [Tuple
                                          [Var (Short «v16»);
                                           Tuple
                                             [Var (Short «v14»);
                                              Tuple
                                                [Var (Short «v12»);
                                                 Tuple
                                                   [Var (Short «v10»);
                                                    Tuple [Var (Short «v8»); Tuple [Var (Short «v6»); Var (Short «v4»)]]]]]]]);
                                    (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
                                     App Opapp
                                       [App Opapp [Var (Short «dest_fail»); Lit (IntLit 7)];
                                        Con (SOME (Short «::»))
                                          [Var (Short «v16»);
                                           Con (SOME (Short «::»))
                                             [Var (Short «v14»);
                                              Con (SOME (Short «::»))
                                                [Var (Short «v12»);
                                                 Con (SOME (Short «::»))
                                                   [Var (Short «v10»);
                                                    Con (SOME (Short «::»))
                                                      [Var (Short «v8»);
                                                       Con (SOME (Short «::»))
                                                         [Var (Short «v6»);
                                                          Con (SOME (Short «::»))
                                                            [Var (Short «v4»);
                                                             Con (SOME (Short «::»))
                                                               [Var (Short «v2»); Var (Short «v1»)]]]]]]]]])])])])])])])])]) -/
def dest7_v : v :=
  Closure (merge_env sexp_to_dafnyProg_env_10 init_env) (implode (lit "v17"))
    (Mat (Ident («namespace».Short (implode (lit "v17"))))
      [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
          App Opapp
            [App Opapp [Ident («namespace».Short (implode (lit "dest_fail"))), Lit (IntLit (int_of_num 7))],
              Con (some («namespace».Short (implode (lit "[]")))) []]),
        (Pcon (some («namespace».Short (implode (lit "::")))) [Pvar (implode (lit "v16")), Pvar (implode (lit "v15"))],
          Mat (Ident («namespace».Short (implode (lit "v15"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                App Opapp
                  [App Opapp [Ident («namespace».Short (implode (lit "dest_fail"))), Lit (IntLit (int_of_num 7))],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Ident («namespace».Short (implode (lit "v16"))),
                        Con (some («namespace».Short (implode (lit "[]")))) []]]),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v14")), Pvar (implode (lit "v13"))],
                Mat (Ident («namespace».Short (implode (lit "v13"))))
                  [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                      App Opapp
                        [App Opapp [Ident («namespace».Short (implode (lit "dest_fail"))), Lit (IntLit (int_of_num 7))],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Ident («namespace».Short (implode (lit "v16"))),
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Ident («namespace».Short (implode (lit "v14"))),
                                  Con (some («namespace».Short (implode (lit "[]")))) []]]]),
                    (Pcon (some («namespace».Short (implode (lit "::"))))
                        [Pvar (implode (lit "v12")), Pvar (implode (lit "v11"))],
                      Mat (Ident («namespace».Short (implode (lit "v11"))))
                        [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                            App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "dest_fail"))), Lit (IntLit (int_of_num 7))],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Ident («namespace».Short (implode (lit "v16"))),
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Ident («namespace».Short (implode (lit "v14"))),
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Ident («namespace».Short (implode (lit "v12"))),
                                            Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
                          (Pcon (some («namespace».Short (implode (lit "::"))))
                              [Pvar (implode (lit "v10")), Pvar (implode (lit "v9"))],
                            Mat (Ident («namespace».Short (implode (lit "v9"))))
                              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                  App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "dest_fail"))),
                                          Lit (IntLit (int_of_num 7))],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Ident («namespace».Short (implode (lit "v16"))),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Ident («namespace».Short (implode (lit "v14"))),
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Ident («namespace».Short (implode (lit "v12"))),
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [Ident («namespace».Short (implode (lit "v10"))),
                                                      Con (some («namespace».Short (implode (lit "[]")))) []]]]]]),
                                (Pcon (some («namespace».Short (implode (lit "::"))))
                                    [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
                                  Mat (Ident («namespace».Short (implode (lit "v7"))))
                                    [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                        App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "dest_fail"))),
                                                Lit (IntLit (int_of_num 7))],
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Ident («namespace».Short (implode (lit "v16"))),
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Ident («namespace».Short (implode (lit "v14"))),
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Ident («namespace».Short (implode (lit "v12"))),
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [Ident («namespace».Short (implode (lit "v10"))),
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [Ident («namespace».Short (implode (lit "v8"))),
                                                                Con (some («namespace».Short (implode (lit "[]"))))
                                                                  []]]]]]]),
                                      (Pcon (some («namespace».Short (implode (lit "::"))))
                                          [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                                        Mat (Ident («namespace».Short (implode (lit "v5"))))
                                          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                              App Opapp
                                                [App Opapp
                                                    [Ident («namespace».Short (implode (lit "dest_fail"))),
                                                      Lit (IntLit (int_of_num 7))],
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [Ident («namespace».Short (implode (lit "v16"))),
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [Ident («namespace».Short (implode (lit "v14"))),
                                                          Con (some («namespace».Short (implode (lit "::"))))
                                                            [Ident («namespace».Short (implode (lit "v12"))),
                                                              Con (some («namespace».Short (implode (lit "::"))))
                                                                [Ident («namespace».Short (implode (lit "v10"))),
                                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                                    [Ident («namespace».Short (implode (lit "v8"))),
                                                                      Con
                                                                        (some («namespace».Short (implode (lit "::"))))
                                                                        [Ident («namespace».Short (implode (lit "v6"))),
                                                                          Con
                                                                            (some
                                                                              («namespace».Short (implode (lit "[]"))))
                                                                            []]]]]]]]),
                                            (Pcon (some («namespace».Short (implode (lit "::"))))
                                                [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                                              Mat (Ident («namespace».Short (implode (lit "v3"))))
                                                [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                                    Con (some («namespace».Short (implode (lit "Inr"))))
                                                      [Con none
                                                          [Ident («namespace».Short (implode (lit "v16"))),
                                                            Con none
                                                              [Ident («namespace».Short (implode (lit "v14"))),
                                                                Con none
                                                                  [Ident («namespace».Short (implode (lit "v12"))),
                                                                    Con none
                                                                      [Ident («namespace».Short (implode (lit "v10"))),
                                                                        Con none
                                                                          [Ident
                                                                              («namespace».Short (implode (lit "v8"))),
                                                                            Con none
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v6"))),
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v4")))]]]]]]]),
                                                  (Pcon (some («namespace».Short (implode (lit "::"))))
                                                      [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                                                    App Opapp
                                                      [App Opapp
                                                          [Ident («namespace».Short (implode (lit "dest_fail"))),
                                                            Lit (IntLit (int_of_num 7))],
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [Ident («namespace».Short (implode (lit "v16"))),
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [Ident («namespace».Short (implode (lit "v14"))),
                                                                Con (some («namespace».Short (implode (lit "::"))))
                                                                  [Ident («namespace».Short (implode (lit "v12"))),
                                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                                      [Ident («namespace».Short (implode (lit "v10"))),
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "::"))))
                                                                          [Ident
                                                                              («namespace».Short (implode (lit "v8"))),
                                                                            Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "::"))))
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v6"))),
                                                                                Con
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "::"))))
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v4"))),
                                                                                    Con
                                                                                      (some
                                                                                        («namespace».Short
                                                                                          (implode (lit "::"))))
                                                                                      [Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "v2"))),
                                                                                        Ident
                                                                                          («namespace».Short
                                                                                            (implode
                                                                                              (lit
                                                                                                "v1")))]]]]]]]]])])])])])])])])])

/- HOL4: sexp_to_dafnyProg_env_11 = write «dest7» dest7_v sexp_to_dafnyProg_env_10 -/
def sexp_to_dafnyProg_env_11 : sem_env v := write (implode (lit "dest7")) dest7_v sexp_to_dafnyProg_env_10

/- HOL4: dest9_v =
  Closure (merge_env sexp_to_dafnyProg_env_11 init_env) «v21»
    (Mat (Var (Short «v21»))
       [(Pcon (SOME (Short «[]»)) [],
         App Opapp [App Opapp [Var (Short «dest_fail»); Lit (IntLit 9)]; Con (SOME (Short «[]»)) []]);
        (Pcon (SOME (Short «::»)) [Pvar «v20»; Pvar «v19»],
         Mat (Var (Short «v19»))
           [(Pcon (SOME (Short «[]»)) [],
             App Opapp
               [App Opapp [Var (Short «dest_fail»); Lit (IntLit 9)];
                Con (SOME (Short «::»)) [Var (Short «v20»); Con (SOME (Short «[]»)) []]]);
            (Pcon (SOME (Short «::»)) [Pvar «v18»; Pvar «v17»],
             Mat (Var (Short «v17»))
               [(Pcon (SOME (Short «[]»)) [],
                 App Opapp
                   [App Opapp [Var (Short «dest_fail»); Lit (IntLit 9)];
                    Con (SOME (Short «::»))
                      [Var (Short «v20»); Con (SOME (Short «::»)) [Var (Short «v18»); Con (SOME (Short «[]»)) []]]]);
                (Pcon (SOME (Short «::»)) [Pvar «v16»; Pvar «v15»],
                 Mat (Var (Short «v15»))
                   [(Pcon (SOME (Short «[]»)) [],
                     App Opapp
                       [App Opapp [Var (Short «dest_fail»); Lit (IntLit 9)];
                        Con (SOME (Short «::»))
                          [Var (Short «v20»);
                           Con (SOME (Short «::»))
                             [Var (Short «v18»);
                              Con (SOME (Short «::»)) [Var (Short «v16»); Con (SOME (Short «[]»)) []]]]]);
                    (Pcon (SOME (Short «::»)) [Pvar «v14»; Pvar «v13»],
                     Mat (Var (Short «v13»))
                       [(Pcon (SOME (Short «[]»)) [],
                         App Opapp
                           [App Opapp [Var (Short «dest_fail»); Lit (IntLit 9)];
                            Con (SOME (Short «::»))
                              [Var (Short «v20»);
                               Con (SOME (Short «::»))
                                 [Var (Short «v18»);
                                  Con (SOME (Short «::»))
                                    [Var (Short «v16»);
                                     Con (SOME (Short «::»)) [Var (Short «v14»); Con (SOME (Short «[]»)) []]]]]]);
                        (Pcon (SOME (Short «::»)) [Pvar «v12»; Pvar «v11»],
                         Mat (Var (Short «v11»))
                           [(Pcon (SOME (Short «[]»)) [],
                             App Opapp
                               [App Opapp [Var (Short «dest_fail»); Lit (IntLit 9)];
                                Con (SOME (Short «::»))
                                  [Var (Short «v20»);
                                   Con (SOME (Short «::»))
                                     [Var (Short «v18»);
                                      Con (SOME (Short «::»))
                                        [Var (Short «v16»);
                                         Con (SOME (Short «::»))
                                           [Var (Short «v14»);
                                            Con (SOME (Short «::»)) [Var (Short «v12»); Con (SOME (Short «[]»)) []]]]]]]);
                            (Pcon (SOME (Short «::»)) [Pvar «v10»; Pvar «v9»],
                             Mat (Var (Short «v9»))
                               [(Pcon (SOME (Short «[]»)) [],
                                 App Opapp
                                   [App Opapp [Var (Short «dest_fail»); Lit (IntLit 9)];
                                    Con (SOME (Short «::»))
                                      [Var (Short «v20»);
                                       Con (SOME (Short «::»))
                                         [Var (Short «v18»);
                                          Con (SOME (Short «::»))
                                            [Var (Short «v16»);
                                             Con (SOME (Short «::»))
                                               [Var (Short «v14»);
                                                Con (SOME (Short «::»))
                                                  [Var (Short «v12»);
                                                   Con (SOME (Short «::»))
                                                     [Var (Short «v10»); Con (SOME (Short «[]»)) []]]]]]]]);
                                (Pcon (SOME (Short «::»)) [Pvar «v8»; Pvar «v7»],
                                 Mat (Var (Short «v7»))
                                   [(Pcon (SOME (Short «[]»)) [],
                                     App Opapp
                                       [App Opapp [Var (Short «dest_fail»); Lit (IntLit 9)];
                                        Con (SOME (Short «::»))
                                          [Var (Short «v20»);
                                           Con (SOME (Short «::»))
                                             [Var (Short «v18»);
                                              Con (SOME (Short «::»))
                                                [Var (Short «v16»);
                                                 Con (SOME (Short «::»))
                                                   [Var (Short «v14»);
                                                    Con (SOME (Short «::»))
                                                      [Var (Short «v12»);
                                                       Con (SOME (Short «::»))
                                                         [Var (Short «v10»);
                                                          Con (SOME (Short «::»))
                                                            [Var (Short «v8»); Con (SOME (Short «[]»)) []]]]]]]]]);
                                    (Pcon (SOME (Short «::»)) [Pvar «v6»; Pvar «v5»],
                                     Mat (Var (Short «v5»))
                                       [(Pcon (SOME (Short «[]»)) [],
                                         App Opapp
                                           [App Opapp [Var (Short «dest_fail»); Lit (IntLit 9)];
                                            Con (SOME (Short «::»))
                                              [Var (Short «v20»);
                                               Con (SOME (Short «::»))
                                                 [Var (Short «v18»);
                                                  Con (SOME (Short «::»))
                                                    [Var (Short «v16»);
                                                     Con (SOME (Short «::»))
                                                       [Var (Short «v14»);
                                                        Con (SOME (Short «::»))
                                                          [Var (Short «v12»);
                                                           Con (SOME (Short «::»))
                                                             [Var (Short «v10»);
                                                              Con (SOME (Short «::»))
                                                                [Var (Short «v8»);
                                                                 Con (SOME (Short «::»))
                                                                   [Var (Short «v6»); Con (SOME (Short «[]»)) []]]]]]]]]]);
                                        (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
                                         Mat (Var (Short «v3»))
                                           [(Pcon (SOME (Short «[]»)) [],
                                             Con (SOME (Short «Inr»))
                                               [Tuple
                                                  [Var (Short «v20»);
                                                   Tuple
                                                     [Var (Short «v18»);
                                                      Tuple
                                                        [Var (Short «v16»);
                                                         Tuple
                                                           [Var (Short «v14»);
                                                            Tuple
                                                              [Var (Short «v12»);
                                                               Tuple
                                                                 [Var (Short «v10»);
                                                                  Tuple
                                                                    [Var (Short «v8»);
                                                                     Tuple [Var (Short «v6»); Var (Short «v4»)]]]]]]]]]);
                                            (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
                                             App Opapp
                                               [App Opapp [Var (Short «dest_fail»); Lit (IntLit 9)];
                                                Con (SOME (Short «::»))
                                                  [Var (Short «v20»);
                                                   Con (SOME (Short «::»))
                                                     [Var (Short «v18»);
                                                      Con (SOME (Short «::»))
                                                        [Var (Short «v16»);
                                                         Con (SOME (Short «::»))
                                                           [Var (Short «v14»);
                                                            Con (SOME (Short «::»))
                                                              [Var (Short «v12»);
                                                               Con (SOME (Short «::»))
                                                                 [Var (Short «v10»);
                                                                  Con (SOME (Short «::»))
                                                                    [Var (Short «v8»);
                                                                     Con (SOME (Short «::»))
                                                                       [Var (Short «v6»);
                                                                        Con (SOME (Short «::»))
                                                                          [Var (Short «v4»);
                                                                           Con (SOME (Short «::»))
                                                                             [Var (Short «v2»); Var (Short «v1»)]]]]]]]]]]])])])])])])])])])])]) -/
def dest9_v : v :=
  Closure (merge_env sexp_to_dafnyProg_env_11 init_env) (implode (lit "v21"))
    (Mat (Ident («namespace».Short (implode (lit "v21"))))
      [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
          App Opapp
            [App Opapp [Ident («namespace».Short (implode (lit "dest_fail"))), Lit (IntLit (int_of_num 9))],
              Con (some («namespace».Short (implode (lit "[]")))) []]),
        (Pcon (some («namespace».Short (implode (lit "::")))) [Pvar (implode (lit "v20")), Pvar (implode (lit "v19"))],
          Mat (Ident («namespace».Short (implode (lit "v19"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                App Opapp
                  [App Opapp [Ident («namespace».Short (implode (lit "dest_fail"))), Lit (IntLit (int_of_num 9))],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Ident («namespace».Short (implode (lit "v20"))),
                        Con (some («namespace».Short (implode (lit "[]")))) []]]),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v18")), Pvar (implode (lit "v17"))],
                Mat (Ident («namespace».Short (implode (lit "v17"))))
                  [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                      App Opapp
                        [App Opapp [Ident («namespace».Short (implode (lit "dest_fail"))), Lit (IntLit (int_of_num 9))],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Ident («namespace».Short (implode (lit "v20"))),
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Ident («namespace».Short (implode (lit "v18"))),
                                  Con (some («namespace».Short (implode (lit "[]")))) []]]]),
                    (Pcon (some («namespace».Short (implode (lit "::"))))
                        [Pvar (implode (lit "v16")), Pvar (implode (lit "v15"))],
                      Mat (Ident («namespace».Short (implode (lit "v15"))))
                        [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                            App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "dest_fail"))), Lit (IntLit (int_of_num 9))],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Ident («namespace».Short (implode (lit "v20"))),
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Ident («namespace».Short (implode (lit "v18"))),
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Ident («namespace».Short (implode (lit "v16"))),
                                            Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
                          (Pcon (some («namespace».Short (implode (lit "::"))))
                              [Pvar (implode (lit "v14")), Pvar (implode (lit "v13"))],
                            Mat (Ident («namespace».Short (implode (lit "v13"))))
                              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                  App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "dest_fail"))),
                                          Lit (IntLit (int_of_num 9))],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Ident («namespace».Short (implode (lit "v20"))),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Ident («namespace».Short (implode (lit "v18"))),
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Ident («namespace».Short (implode (lit "v16"))),
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [Ident («namespace».Short (implode (lit "v14"))),
                                                      Con (some («namespace».Short (implode (lit "[]")))) []]]]]]),
                                (Pcon (some («namespace».Short (implode (lit "::"))))
                                    [Pvar (implode (lit "v12")), Pvar (implode (lit "v11"))],
                                  Mat (Ident («namespace».Short (implode (lit "v11"))))
                                    [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                        App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "dest_fail"))),
                                                Lit (IntLit (int_of_num 9))],
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Ident («namespace».Short (implode (lit "v20"))),
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Ident («namespace».Short (implode (lit "v18"))),
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Ident («namespace».Short (implode (lit "v16"))),
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [Ident («namespace».Short (implode (lit "v14"))),
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [Ident («namespace».Short (implode (lit "v12"))),
                                                                Con (some («namespace».Short (implode (lit "[]"))))
                                                                  []]]]]]]),
                                      (Pcon (some («namespace».Short (implode (lit "::"))))
                                          [Pvar (implode (lit "v10")), Pvar (implode (lit "v9"))],
                                        Mat (Ident («namespace».Short (implode (lit "v9"))))
                                          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                              App Opapp
                                                [App Opapp
                                                    [Ident («namespace».Short (implode (lit "dest_fail"))),
                                                      Lit (IntLit (int_of_num 9))],
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [Ident («namespace».Short (implode (lit "v20"))),
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [Ident («namespace».Short (implode (lit "v18"))),
                                                          Con (some («namespace».Short (implode (lit "::"))))
                                                            [Ident («namespace».Short (implode (lit "v16"))),
                                                              Con (some («namespace».Short (implode (lit "::"))))
                                                                [Ident («namespace».Short (implode (lit "v14"))),
                                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                                    [Ident («namespace».Short (implode (lit "v12"))),
                                                                      Con
                                                                        (some («namespace».Short (implode (lit "::"))))
                                                                        [Ident
                                                                            («namespace».Short (implode (lit "v10"))),
                                                                          Con
                                                                            (some
                                                                              («namespace».Short (implode (lit "[]"))))
                                                                            []]]]]]]]),
                                            (Pcon (some («namespace».Short (implode (lit "::"))))
                                                [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
                                              Mat (Ident («namespace».Short (implode (lit "v7"))))
                                                [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                                    App Opapp
                                                      [App Opapp
                                                          [Ident («namespace».Short (implode (lit "dest_fail"))),
                                                            Lit (IntLit (int_of_num 9))],
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [Ident («namespace».Short (implode (lit "v20"))),
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [Ident («namespace».Short (implode (lit "v18"))),
                                                                Con (some («namespace».Short (implode (lit "::"))))
                                                                  [Ident («namespace».Short (implode (lit "v16"))),
                                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                                      [Ident («namespace».Short (implode (lit "v14"))),
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "::"))))
                                                                          [Ident
                                                                              («namespace».Short (implode (lit "v12"))),
                                                                            Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "::"))))
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v10"))),
                                                                                Con
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "::"))))
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v8"))),
                                                                                    Con
                                                                                      (some
                                                                                        («namespace».Short
                                                                                          (implode (lit "[]"))))
                                                                                      []]]]]]]]]),
                                                  (Pcon (some («namespace».Short (implode (lit "::"))))
                                                      [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                                                    Mat (Ident («namespace».Short (implode (lit "v5"))))
                                                      [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                                          App Opapp
                                                            [App Opapp
                                                                [Ident («namespace».Short (implode (lit "dest_fail"))),
                                                                  Lit (IntLit (int_of_num 9))],
                                                              Con (some («namespace».Short (implode (lit "::"))))
                                                                [Ident («namespace».Short (implode (lit "v20"))),
                                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                                    [Ident («namespace».Short (implode (lit "v18"))),
                                                                      Con
                                                                        (some («namespace».Short (implode (lit "::"))))
                                                                        [Ident
                                                                            («namespace».Short (implode (lit "v16"))),
                                                                          Con
                                                                            (some
                                                                              («namespace».Short (implode (lit "::"))))
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v14"))),
                                                                              Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "::"))))
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v12"))),
                                                                                  Con
                                                                                    (some
                                                                                      («namespace».Short
                                                                                        (implode (lit "::"))))
                                                                                    [Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "v10"))),
                                                                                      Con
                                                                                        (some
                                                                                          («namespace».Short
                                                                                            (implode (lit "::"))))
                                                                                        [Ident
                                                                                            («namespace».Short
                                                                                              (implode (lit "v8"))),
                                                                                          Con
                                                                                            (some
                                                                                              («namespace».Short
                                                                                                (implode (lit "::"))))
                                                                                            [Ident
                                                                                                («namespace».Short
                                                                                                  (implode (lit "v6"))),
                                                                                              Con
                                                                                                (some
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "[]"))))
                                                                                                []]]]]]]]]]),
                                                        (Pcon (some («namespace».Short (implode (lit "::"))))
                                                            [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                                                          Mat (Ident («namespace».Short (implode (lit "v3"))))
                                                            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                                                Con (some («namespace».Short (implode (lit "Inr"))))
                                                                  [Con none
                                                                      [Ident («namespace».Short (implode (lit "v20"))),
                                                                        Con none
                                                                          [Ident
                                                                              («namespace».Short (implode (lit "v18"))),
                                                                            Con none
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v16"))),
                                                                                Con none
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v14"))),
                                                                                    Con none
                                                                                      [Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "v12"))),
                                                                                        Con none
                                                                                          [Ident
                                                                                              («namespace».Short
                                                                                                (implode (lit "v10"))),
                                                                                            Con none
                                                                                              [Ident
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "v8"))),
                                                                                                Con none
                                                                                                  [Ident
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit "v6"))),
                                                                                                    Ident
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit
                                                                                                            "v4")))]]]]]]]]]),
                                                              (Pcon (some («namespace».Short (implode (lit "::"))))
                                                                  [Pvar (implode (lit "v2")),
                                                                    Pvar (implode (lit "v1"))],
                                                                App Opapp
                                                                  [App Opapp
                                                                      [Ident
                                                                          («namespace».Short
                                                                            (implode (lit "dest_fail"))),
                                                                        Lit (IntLit (int_of_num 9))],
                                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                                      [Ident («namespace».Short (implode (lit "v20"))),
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "::"))))
                                                                          [Ident
                                                                              («namespace».Short (implode (lit "v18"))),
                                                                            Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "::"))))
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v16"))),
                                                                                Con
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "::"))))
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v14"))),
                                                                                    Con
                                                                                      (some
                                                                                        («namespace».Short
                                                                                          (implode (lit "::"))))
                                                                                      [Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "v12"))),
                                                                                        Con
                                                                                          (some
                                                                                            («namespace».Short
                                                                                              (implode (lit "::"))))
                                                                                          [Ident
                                                                                              («namespace».Short
                                                                                                (implode (lit "v10"))),
                                                                                            Con
                                                                                              (some
                                                                                                («namespace».Short
                                                                                                  (implode (lit "::"))))
                                                                                              [Ident
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "v8"))),
                                                                                                Con
                                                                                                  (some
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "::"))))
                                                                                                  [Ident
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit "v6"))),
                                                                                                    Con
                                                                                                      (some
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "::"))))
                                                                                                      [Ident
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "v4"))),
                                                                                                        Con
                                                                                                          (some
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "::"))))
                                                                                                          [Ident
                                                                                                              («namespace».Short
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "v2"))),
                                                                                                            Ident
                                                                                                              («namespace».Short
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "v1")))]]]]]]]]]]])])])])])])])])])])])

/- HOL4: sexp_to_dafnyProg_env_12 = write «dest9» dest9_v sexp_to_dafnyProg_env_11 -/
def sexp_to_dafnyProg_env_12 : sem_env v := write (implode (lit "dest9")) dest9_v sexp_to_dafnyProg_env_11

/- HOL4: bad_con_v =
  Closure (merge_env sexp_to_dafnyProg_env_12 init_env) «v1»
    (Con (SOME (Short «Inl»))
       [App Opapp
          [App Opapp [Var (Long «String» (Short «strcat»)); Var (Short «v1»)]; Lit (StrLit « Unexpected constructor»)]]) -/
def bad_con_v : v :=
  Closure (merge_env sexp_to_dafnyProg_env_12 init_env) (implode (lit "v1"))
    (Con (some («namespace».Short (implode (lit "Inl"))))
      [App Opapp
          [App Opapp
              [Ident («namespace».Long (implode (lit "String")) («namespace».Short (implode (lit "strcat")))),
                Ident («namespace».Short (implode (lit "v1")))],
            Lit (StrLit (implode (lit " Unexpected constructor")))]])

/- HOL4: sexp_to_dafnyProg_env_13 = write «bad_con» bad_con_v sexp_to_dafnyProg_env_12 -/
def sexp_to_dafnyProg_env_13 : sem_env v := write (implode (lit "bad_con")) bad_con_v sexp_to_dafnyProg_env_12

/- HOL4: to_type_v =
  Recclosure (merge_env sexp_to_dafnyProg_env_13 init_env)
    [(«to_type»,«v13»,
      Let (SOME «v12») (App Opapp [App Opapp [Var (Short «extend_path»); Lit (StrLit «»)]; Lit (StrLit «to_type»)])
        (Mat (App Opapp [Var (Short «split_1»); Var (Short «v13»)])
           [(Pcon (SOME (Short «Inl»)) [Pvar «v1»],
             Con (SOME (Short «Inl»))
               [App Opapp [App Opapp [Var (Long «String» (Short «strcat»)); Var (Short «v12»)]; Var (Short «v1»)]]);
            (Pcon (SOME (Short «Inr»)) [Pvar «v11»],
             Mat (Var (Short «v11»))
               [(Pcon NONE [Pvar «v10»; Pvar «v9»],
                 Let (SOME «v8»)
                   (App Opapp [App Opapp [Var (Short «extend_path»); Var (Short «v12»)]; Var (Short «v10»)])
                   (If (App (Test Equal StrT) [Var (Short «v10»); Lit (StrLit «BoolT»)])
                      (App Opapp
                         [App Opapp
                            [Var (Short «bind»);
                             App Opapp
                               [App Opapp [Var (Short «prefix_error»); Var (Short «v8»)];
                                App Opapp [Var (Short «dest0»); Var (Short «v9»)]]];
                          Fun «v2» (Con (SOME (Short «Inr»)) [Con (SOME (Short «Boolt»)) []])])
                      (If (App (Test Equal StrT) [Var (Short «v10»); Lit (StrLit «IntT»)])
                         (App Opapp
                            [App Opapp
                               [Var (Short «bind»);
                                App Opapp
                                  [App Opapp [Var (Short «prefix_error»); Var (Short «v8»)];
                                   App Opapp [Var (Short «dest0»); Var (Short «v9»)]]];
                             Fun «v3» (Con (SOME (Short «Inr»)) [Con (SOME (Short «Intt»)) []])])
                         (If (App (Test Equal StrT) [Var (Short «v10»); Lit (StrLit «StrT»)])
                            (App Opapp
                               [App Opapp
                                  [Var (Short «bind»);
                                   App Opapp
                                     [App Opapp [Var (Short «prefix_error»); Var (Short «v8»)];
                                      App Opapp [Var (Short «dest0»); Var (Short «v9»)]]];
                                Fun «v4» (Con (SOME (Short «Inr»)) [Con (SOME (Short «Strt»)) []])])
                            (If (App (Test Equal StrT) [Var (Short «v10»); Lit (StrLit «ArrT»)])
                               (Mat (App Opapp [Var (Short «dest1»); Var (Short «v9»)])
                                  [(Pcon (SOME (Short «Inl»)) [Pvar «v5»],
                                    Con (SOME (Short «Inl»))
                                      [App Opapp
                                         [App Opapp [Var (Long «String» (Short «strcat»)); Var (Short «v8»)];
                                          Var (Short «v5»)]]);
                                   (Pcon (SOME (Short «Inr»)) [Pvar «v7»],
                                    App Opapp
                                      [App Opapp
                                         [Var (Short «bind»); App Opapp [Var (Short «to_type»); Var (Short «v7»)]];
                                       Fun «v6»
                                         (Con (SOME (Short «Inr»)) [Con (SOME (Short «Arrt»)) [Var (Short «v6»)]])])])
                               (App Opapp [Var (Short «bad_con»); Var (Short «v8»)]))))))])]))] «to_type» -/
def to_type_v : v :=
  Recclosure (merge_env sexp_to_dafnyProg_env_13 init_env)
    [(implode (lit "to_type"), implode (lit "v13"),
        Let (some (implode (lit "v12")))
          (App Opapp
            [App Opapp [Ident («namespace».Short (implode (lit "extend_path"))), Lit (StrLit (implode []))],
              Lit (StrLit (implode (lit "to_type")))])
          (Mat
            (App Opapp
              [Ident («namespace».Short (implode (lit "split_1"))), Ident («namespace».Short (implode (lit "v13")))])
            [(Pcon (some («namespace».Short (implode (lit "Inl")))) [Pvar (implode (lit "v1"))],
                Con (some («namespace».Short (implode (lit "Inl"))))
                  [App Opapp
                      [App Opapp
                          [Ident
                              («namespace».Long (implode (lit "String")) («namespace».Short (implode (lit "strcat")))),
                            Ident («namespace».Short (implode (lit "v12")))],
                        Ident («namespace».Short (implode (lit "v1")))]]),
              (Pcon (some («namespace».Short (implode (lit "Inr")))) [Pvar (implode (lit "v11"))],
                Mat (Ident («namespace».Short (implode (lit "v11"))))
                  [(Pcon none [Pvar (implode (lit "v10")), Pvar (implode (lit "v9"))],
                      Let (some (implode (lit "v8")))
                        (App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "extend_path"))),
                                Ident («namespace».Short (implode (lit "v12")))],
                            Ident («namespace».Short (implode (lit "v10")))])
                        (If
                          (App (Test ast.Equal StrT)
                            [Ident («namespace».Short (implode (lit "v10"))), Lit (StrLit (implode (lit "BoolT")))])
                          (App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "bind"))),
                                  App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "prefix_error"))),
                                          Ident («namespace».Short (implode (lit "v8")))],
                                      App Opapp
                                        [Ident («namespace».Short (implode (lit "dest0"))),
                                          Ident («namespace».Short (implode (lit "v9")))]]],
                              Fun (implode (lit "v2"))
                                (Con (some («namespace».Short (implode (lit "Inr"))))
                                  [Con (some («namespace».Short (implode (lit "Boolt")))) []])])
                          (If
                            (App (Test ast.Equal StrT)
                              [Ident («namespace».Short (implode (lit "v10"))), Lit (StrLit (implode (lit "IntT")))])
                            (App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "bind"))),
                                    App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "prefix_error"))),
                                            Ident («namespace».Short (implode (lit "v8")))],
                                        App Opapp
                                          [Ident («namespace».Short (implode (lit "dest0"))),
                                            Ident («namespace».Short (implode (lit "v9")))]]],
                                Fun (implode (lit "v3"))
                                  (Con (some («namespace».Short (implode (lit "Inr"))))
                                    [Con (some («namespace».Short (implode (lit "Intt")))) []])])
                            (If
                              (App (Test ast.Equal StrT)
                                [Ident («namespace».Short (implode (lit "v10"))), Lit (StrLit (implode (lit "StrT")))])
                              (App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "bind"))),
                                      App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "prefix_error"))),
                                              Ident («namespace».Short (implode (lit "v8")))],
                                          App Opapp
                                            [Ident («namespace».Short (implode (lit "dest0"))),
                                              Ident («namespace».Short (implode (lit "v9")))]]],
                                  Fun (implode (lit "v4"))
                                    (Con (some («namespace».Short (implode (lit "Inr"))))
                                      [Con (some («namespace».Short (implode (lit "Strt")))) []])])
                              (If
                                (App (Test ast.Equal StrT)
                                  [Ident («namespace».Short (implode (lit "v10"))),
                                    Lit (StrLit (implode (lit "ArrT")))])
                                (Mat
                                  (App Opapp
                                    [Ident («namespace».Short (implode (lit "dest1"))),
                                      Ident («namespace».Short (implode (lit "v9")))])
                                  [(Pcon (some («namespace».Short (implode (lit "Inl")))) [Pvar (implode (lit "v5"))],
                                      Con (some («namespace».Short (implode (lit "Inl"))))
                                        [App Opapp
                                            [App Opapp
                                                [Ident
                                                    («namespace».Long (implode (lit "String"))
                                                      («namespace».Short (implode (lit "strcat")))),
                                                  Ident («namespace».Short (implode (lit "v8")))],
                                              Ident («namespace».Short (implode (lit "v5")))]]),
                                    (Pcon (some («namespace».Short (implode (lit "Inr")))) [Pvar (implode (lit "v7"))],
                                      App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "bind"))),
                                              App Opapp
                                                [Ident («namespace».Short (implode (lit "to_type"))),
                                                  Ident («namespace».Short (implode (lit "v7")))]],
                                          Fun (implode (lit "v6"))
                                            (Con (some («namespace».Short (implode (lit "Inr"))))
                                              [Con (some («namespace».Short (implode (lit "Arrt"))))
                                                  [Ident («namespace».Short (implode (lit "v6")))]])])])
                                (App Opapp
                                  [Ident («namespace».Short (implode (lit "bad_con"))),
                                    Ident («namespace».Short (implode (lit "v8")))]))))))])]))]
    (implode (lit "to_type"))

/- HOL4: sexp_to_dafnyProg_env_14 = write «to_type» to_type_v sexp_to_dafnyProg_env_13 -/
def sexp_to_dafnyProg_env_14 : sem_env v := write (implode (lit "to_type")) to_type_v sexp_to_dafnyProg_env_13

/- HOL4: to_mlstring_type_tup_v =
  Closure (merge_env sexp_to_dafnyProg_env_14 init_env) «v8»
    (Let (SOME «v7»)
       (App Opapp [App Opapp [Var (Short «extend_path»); Lit (StrLit «»)]; Lit (StrLit «to_mlstring_type_tup»)])
       (App Opapp
          [App Opapp
             [Var (Short «bind»);
              App Opapp
                [App Opapp [Var (Short «prefix_error»); Var (Short «v7»)];
                 App Opapp [Var (Short «dest_expr_1»); Var (Short «v8»)]]];
           Fun «v6»
             (App Opapp
                [App Opapp
                   [Var (Short «bind»);
                    App Opapp
                      [App Opapp [Var (Short «prefix_error»); Var (Short «v7»)];
                       App Opapp [Var (Short «dest2»); Var (Short «v6»)]]];
                 Fun «v5»
                   (Mat (Var (Short «v5»))
                      [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                        App Opapp
                          [App Opapp
                             [Var (Short «bind»);
                              App Opapp
                                [App Opapp [Var (Short «prefix_error»); Var (Short «v7»)];
                                 App Opapp [Var (Short «to_mlstring»); Var (Short «v4»)]]];
                           Fun «v2»
                             (App Opapp
                                [App Opapp
                                   [Var (Short «bind»);
                                    App Opapp
                                      [App Opapp [Var (Short «prefix_error»); Var (Short «v7»)];
                                       App Opapp [Var (Short «to_type»); Var (Short «v3»)]]];
                                 Fun «v1» (Con (SOME (Short «Inr»)) [Tuple [Var (Short «v2»); Var (Short «v1»)]])])])])])])) -/
def to_mlstring_type_tup_v : v :=
  Closure (merge_env sexp_to_dafnyProg_env_14 init_env) (implode (lit "v8"))
    (Let (some (implode (lit "v7")))
      (App Opapp
        [App Opapp [Ident («namespace».Short (implode (lit "extend_path"))), Lit (StrLit (implode []))],
          Lit (StrLit (implode (lit "to_mlstring_type_tup")))])
      (App Opapp
        [App Opapp
            [Ident («namespace».Short (implode (lit "bind"))),
              App Opapp
                [App Opapp
                    [Ident («namespace».Short (implode (lit "prefix_error"))),
                      Ident («namespace».Short (implode (lit "v7")))],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "dest_expr_1"))),
                      Ident («namespace».Short (implode (lit "v8")))]]],
          Fun (implode (lit "v6"))
            (App Opapp
              [App Opapp
                  [Ident («namespace».Short (implode (lit "bind"))),
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "prefix_error"))),
                            Ident («namespace».Short (implode (lit "v7")))],
                        App Opapp
                          [Ident («namespace».Short (implode (lit "dest2"))),
                            Ident («namespace».Short (implode (lit "v6")))]]],
                Fun (implode (lit "v5"))
                  (Mat (Ident («namespace».Short (implode (lit "v5"))))
                    [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                        App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "bind"))),
                                App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "prefix_error"))),
                                        Ident («namespace».Short (implode (lit "v7")))],
                                    App Opapp
                                      [Ident («namespace».Short (implode (lit "to_mlstring"))),
                                        Ident («namespace».Short (implode (lit "v4")))]]],
                            Fun (implode (lit "v2"))
                              (App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "bind"))),
                                      App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "prefix_error"))),
                                              Ident («namespace».Short (implode (lit "v7")))],
                                          App Opapp
                                            [Ident («namespace».Short (implode (lit "to_type"))),
                                              Ident («namespace».Short (implode (lit "v3")))]]],
                                  Fun (implode (lit "v1"))
                                    (Con (some («namespace».Short (implode (lit "Inr"))))
                                      [Con none
                                          [Ident («namespace».Short (implode (lit "v2"))),
                                            Ident («namespace».Short (implode (lit "v1")))]])])])])])]))

/- HOL4: sexp_to_dafnyProg_env_15 = write «to_mlstring_type_tup» to_mlstring_type_tup_v sexp_to_dafnyProg_env_14 -/
def sexp_to_dafnyProg_env_15 : sem_env v :=
  write (implode (lit "to_mlstring_type_tup")) to_mlstring_type_tup_v sexp_to_dafnyProg_env_14

/- HOL4: to_mlstring_type_tup_lst_v =
  Closure (merge_env sexp_to_dafnyProg_env_15 init_env) «v3»
    (Let (SOME «v2»)
       (App Opapp [App Opapp [Var (Short «extend_path»); Lit (StrLit «»)]; Lit (StrLit «to_mlstring_type_tup_lst»)])
       (App Opapp
          [App Opapp
             [Var (Short «bind»);
              App Opapp
                [App Opapp [Var (Short «prefix_error»); Var (Short «v2»)];
                 App Opapp [Var (Short «dest_expr_1»); Var (Short «v3»)]]];
           Fun «v1»
             (App Opapp
                [App Opapp [Var (Short «prefix_error»); Var (Short «v2»)];
                 App Opapp [App Opapp [Var (Short «result_mmap»); Var (Short «to_mlstring_type_tup»)]; Var (Short «v1»)]])])) -/
def to_mlstring_type_tup_lst_v : v :=
  Closure (merge_env sexp_to_dafnyProg_env_15 init_env) (implode (lit "v3"))
    (Let (some (implode (lit "v2")))
      (App Opapp
        [App Opapp [Ident («namespace».Short (implode (lit "extend_path"))), Lit (StrLit (implode []))],
          Lit (StrLit (implode (lit "to_mlstring_type_tup_lst")))])
      (App Opapp
        [App Opapp
            [Ident («namespace».Short (implode (lit "bind"))),
              App Opapp
                [App Opapp
                    [Ident («namespace».Short (implode (lit "prefix_error"))),
                      Ident («namespace».Short (implode (lit "v2")))],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "dest_expr_1"))),
                      Ident («namespace».Short (implode (lit "v3")))]]],
          Fun (implode (lit "v1"))
            (App Opapp
              [App Opapp
                  [Ident («namespace».Short (implode (lit "prefix_error"))),
                    Ident («namespace».Short (implode (lit "v2")))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "result_mmap"))),
                        Ident («namespace».Short (implode (lit "to_mlstring_type_tup")))],
                    Ident («namespace».Short (implode (lit "v1")))]])]))

/- HOL4: sexp_to_dafnyProg_env_16 = write «to_mlstring_type_tup_lst» to_mlstring_type_tup_lst_v sexp_to_dafnyProg_env_15 -/
def sexp_to_dafnyProg_env_16 : sem_env v :=
  write (implode (lit "to_mlstring_type_tup_lst")) to_mlstring_type_tup_lst_v sexp_to_dafnyProg_env_15

/- HOL4: to_un_op_v =
  Closure (merge_env sexp_to_dafnyProg_env_16 init_env) «v7»
    (Let (SOME «v6») (App Opapp [App Opapp [Var (Short «extend_path»); Lit (StrLit «»)]; Lit (StrLit «to_un_op»)])
       (App Opapp
          [App Opapp
             [Var (Short «bind»);
              App Opapp
                [App Opapp [Var (Short «prefix_error»); Var (Short «v6»)];
                 App Opapp [Var (Short «split_1»); Var (Short «v7»)]]];
           Fun «v5»
             (Mat (Var (Short «v5»))
                [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                  Let (SOME «v2»)
                    (App Opapp [App Opapp [Var (Short «extend_path»); Var (Short «v6»)]; Var (Short «v4»)])
                    (If (App (Test Equal StrT) [Var (Short «v4»); Lit (StrLit «Not»)])
                       (App Opapp
                          [App Opapp
                             [Var (Short «bind»);
                              App Opapp
                                [App Opapp [Var (Short «prefix_error»); Var (Short «v2»)];
                                 App Opapp [Var (Short «dest0»); Var (Short «v3»)]]];
                           Fun «v1» (Con (SOME (Short «Inr»)) [Con (SOME (Short «Not»)) []])])
                       (App Opapp [Var (Short «bad_con»); Var (Short «v2»)])))])])) -/
def to_un_op_v : v :=
  Closure (merge_env sexp_to_dafnyProg_env_16 init_env) (implode (lit "v7"))
    (Let (some (implode (lit "v6")))
      (App Opapp
        [App Opapp [Ident («namespace».Short (implode (lit "extend_path"))), Lit (StrLit (implode []))],
          Lit (StrLit (implode (lit "to_un_op")))])
      (App Opapp
        [App Opapp
            [Ident («namespace».Short (implode (lit "bind"))),
              App Opapp
                [App Opapp
                    [Ident («namespace».Short (implode (lit "prefix_error"))),
                      Ident («namespace».Short (implode (lit "v6")))],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "split_1"))),
                      Ident («namespace».Short (implode (lit "v7")))]]],
          Fun (implode (lit "v5"))
            (Mat (Ident («namespace».Short (implode (lit "v5"))))
              [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                  Let (some (implode (lit "v2")))
                    (App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "extend_path"))),
                            Ident («namespace».Short (implode (lit "v6")))],
                        Ident («namespace».Short (implode (lit "v4")))])
                    (If
                      (App (Test ast.Equal StrT)
                        [Ident («namespace».Short (implode (lit "v4"))), Lit (StrLit (implode (lit "Not")))])
                      (App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "bind"))),
                              App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "prefix_error"))),
                                      Ident («namespace».Short (implode (lit "v2")))],
                                  App Opapp
                                    [Ident («namespace».Short (implode (lit "dest0"))),
                                      Ident («namespace».Short (implode (lit "v3")))]]],
                          Fun (implode (lit "v1"))
                            (Con (some («namespace».Short (implode (lit "Inr"))))
                              [Con (some («namespace».Short (implode (lit "Not")))) []])])
                      (App Opapp
                        [Ident («namespace».Short (implode (lit "bad_con"))),
                          Ident («namespace».Short (implode (lit "v2")))])))])]))

/- HOL4: sexp_to_dafnyProg_env_17 = write «to_un_op» to_un_op_v sexp_to_dafnyProg_env_16 -/
def sexp_to_dafnyProg_env_17 : sem_env v :=
  write (implode (lit "to_un_op")) to_un_op_v sexp_to_dafnyProg_env_16

/- HOL4: to_bin_op_v =
  Closure (merge_env sexp_to_dafnyProg_env_17 init_env) «v19»
    (Let (SOME «v18») (App Opapp [App Opapp [Var (Short «extend_path»); Lit (StrLit «»)]; Lit (StrLit «to_bin_op»)])
       (App Opapp
          [App Opapp
             [Var (Short «bind»);
              App Opapp
                [App Opapp [Var (Short «prefix_error»); Var (Short «v18»)];
                 App Opapp [Var (Short «split_1»); Var (Short «v19»)]]];
           Fun «v17»
             (Mat (Var (Short «v17»))
                [(Pcon NONE [Pvar «v16»; Pvar «v15»],
                  Let (SOME «v14»)
                    (App Opapp [App Opapp [Var (Short «extend_path»); Var (Short «v18»)]; Var (Short «v16»)])
                    (If (App (Test Equal StrT) [Var (Short «v16»); Lit (StrLit «Lt»)])
                       (App Opapp
                          [App Opapp
                             [Var (Short «bind»);
                              App Opapp
                                [App Opapp [Var (Short «prefix_error»); Var (Short «v14»)];
                                 App Opapp [Var (Short «dest0»); Var (Short «v15»)]]];
                           Fun «v1» (Con (SOME (Short «Inr»)) [Con (SOME (Short «Lt»)) []])])
                       (If (App (Test Equal StrT) [Var (Short «v16»); Lit (StrLit «Le»)])
                          (App Opapp
                             [App Opapp
                                [Var (Short «bind»);
                                 App Opapp
                                   [App Opapp [Var (Short «prefix_error»); Var (Short «v14»)];
                                    App Opapp [Var (Short «dest0»); Var (Short «v15»)]]];
                              Fun «v2» (Con (SOME (Short «Inr»)) [Con (SOME (Short «Le»)) []])])
                          (If (App (Test Equal StrT) [Var (Short «v16»); Lit (StrLit «Ge»)])
                             (App Opapp
                                [App Opapp
                                   [Var (Short «bind»);
                                    App Opapp
                                      [App Opapp [Var (Short «prefix_error»); Var (Short «v14»)];
                                       App Opapp [Var (Short «dest0»); Var (Short «v15»)]]];
                                 Fun «v3» (Con (SOME (Short «Inr»)) [Con (SOME (Short «Ge»)) []])])
                             (If (App (Test Equal StrT) [Var (Short «v16»); Lit (StrLit «Eq»)])
                                (App Opapp
                                   [App Opapp
                                      [Var (Short «bind»);
                                       App Opapp
                                         [App Opapp [Var (Short «prefix_error»); Var (Short «v14»)];
                                          App Opapp [Var (Short «dest0»); Var (Short «v15»)]]];
                                    Fun «v4» (Con (SOME (Short «Inr»)) [Con (SOME (Short «Eq»)) []])])
                                (If (App (Test Equal StrT) [Var (Short «v16»); Lit (StrLit «Neq»)])
                                   (App Opapp
                                      [App Opapp
                                         [Var (Short «bind»);
                                          App Opapp
                                            [App Opapp [Var (Short «prefix_error»); Var (Short «v14»)];
                                             App Opapp [Var (Short «dest0»); Var (Short «v15»)]]];
                                       Fun «v5» (Con (SOME (Short «Inr»)) [Con (SOME (Short «Neq»)) []])])
                                   (If (App (Test Equal StrT) [Var (Short «v16»); Lit (StrLit «Sub»)])
                                      (App Opapp
                                         [App Opapp
                                            [Var (Short «bind»);
                                             App Opapp
                                               [App Opapp [Var (Short «prefix_error»); Var (Short «v14»)];
                                                App Opapp [Var (Short «dest0»); Var (Short «v15»)]]];
                                          Fun «v6» (Con (SOME (Short «Inr»)) [Con (SOME (Short «Sub»)) []])])
                                      (If (App (Test Equal StrT) [Var (Short «v16»); Lit (StrLit «Add»)])
                                         (App Opapp
                                            [App Opapp
                                               [Var (Short «bind»);
                                                App Opapp
                                                  [App Opapp [Var (Short «prefix_error»); Var (Short «v14»)];
                                                   App Opapp [Var (Short «dest0»); Var (Short «v15»)]]];
                                             Fun «v7» (Con (SOME (Short «Inr»)) [Con (SOME (Short «Add»)) []])])
                                         (If (App (Test Equal StrT) [Var (Short «v16»); Lit (StrLit «Mul»)])
                                            (App Opapp
                                               [App Opapp
                                                  [Var (Short «bind»);
                                                   App Opapp
                                                     [App Opapp [Var (Short «prefix_error»); Var (Short «v14»)];
                                                      App Opapp [Var (Short «dest0»); Var (Short «v15»)]]];
                                                Fun «v8» (Con (SOME (Short «Inr»)) [Con (SOME (Short «Mul»)) []])])
                                            (If (App (Test Equal StrT) [Var (Short «v16»); Lit (StrLit «And»)])
                                               (App Opapp
                                                  [App Opapp
                                                     [Var (Short «bind»);
                                                      App Opapp
                                                        [App Opapp [Var (Short «prefix_error»); Var (Short «v14»)];
                                                         App Opapp [Var (Short «dest0»); Var (Short «v15»)]]];
                                                   Fun «v9» (Con (SOME (Short «Inr»)) [Con (SOME (Short «And»)) []])])
                                               (If (App (Test Equal StrT) [Var (Short «v16»); Lit (StrLit «Or»)])
                                                  (App Opapp
                                                     [App Opapp
                                                        [Var (Short «bind»);
                                                         App Opapp
                                                           [App Opapp [Var (Short «prefix_error»); Var (Short «v14»)];
                                                            App Opapp [Var (Short «dest0»); Var (Short «v15»)]]];
                                                      Fun «v10» (Con (SOME (Short «Inr»)) [Con (SOME (Short «Or»)) []])])
                                                  (If (App (Test Equal StrT) [Var (Short «v16»); Lit (StrLit «Imp»)])
                                                     (App Opapp
                                                        [App Opapp
                                                           [Var (Short «bind»);
                                                            App Opapp
                                                              [App Opapp [Var (Short «prefix_error»); Var (Short «v14»)];
                                                               App Opapp [Var (Short «dest0»); Var (Short «v15»)]]];
                                                         Fun «v11»
                                                           (Con (SOME (Short «Inr»)) [Con (SOME (Short «Imp»)) []])])
                                                     (If (App (Test Equal StrT) [Var (Short «v16»); Lit (StrLit «Div»)])
                                                        (App Opapp
                                                           [App Opapp
                                                              [Var (Short «bind»);
                                                               App Opapp
                                                                 [App Opapp
                                                                    [Var (Short «prefix_error»); Var (Short «v14»)];
                                                                  App Opapp [Var (Short «dest0»); Var (Short «v15»)]]];
                                                            Fun «v12»
                                                              (Con (SOME (Short «Inr»)) [Con (SOME (Short «Div_1»)) []])])
                                                        (If
                                                           (App (Test Equal StrT)
                                                              [Var (Short «v16»); Lit (StrLit «Mod»)])
                                                           (App Opapp
                                                              [App Opapp
                                                                 [Var (Short «bind»);
                                                                  App Opapp
                                                                    [App Opapp
                                                                       [Var (Short «prefix_error»); Var (Short «v14»)];
                                                                     App Opapp [Var (Short «dest0»); Var (Short «v15»)]]];
                                                               Fun «v13»
                                                                 (Con (SOME (Short «Inr»)) [Con (SOME (Short «Mod»)) []])])
                                                           (App Opapp [Var (Short «bad_con»); Var (Short «v14»)])))))))))))))))])])) -/
def to_bin_op_v : v :=
  Closure (merge_env sexp_to_dafnyProg_env_17 init_env) (implode (lit "v19"))
    (Let (some (implode (lit "v18")))
      (App Opapp
        [App Opapp [Ident («namespace».Short (implode (lit "extend_path"))), Lit (StrLit (implode []))],
          Lit (StrLit (implode (lit "to_bin_op")))])
      (App Opapp
        [App Opapp
            [Ident («namespace».Short (implode (lit "bind"))),
              App Opapp
                [App Opapp
                    [Ident («namespace».Short (implode (lit "prefix_error"))),
                      Ident («namespace».Short (implode (lit "v18")))],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "split_1"))),
                      Ident («namespace».Short (implode (lit "v19")))]]],
          Fun (implode (lit "v17"))
            (Mat (Ident («namespace».Short (implode (lit "v17"))))
              [(Pcon none [Pvar (implode (lit "v16")), Pvar (implode (lit "v15"))],
                  Let (some (implode (lit "v14")))
                    (App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "extend_path"))),
                            Ident («namespace».Short (implode (lit "v18")))],
                        Ident («namespace».Short (implode (lit "v16")))])
                    (If
                      (App (Test ast.Equal StrT)
                        [Ident («namespace».Short (implode (lit "v16"))), Lit (StrLit (implode (lit "Lt")))])
                      (App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "bind"))),
                              App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "prefix_error"))),
                                      Ident («namespace».Short (implode (lit "v14")))],
                                  App Opapp
                                    [Ident («namespace».Short (implode (lit "dest0"))),
                                      Ident («namespace».Short (implode (lit "v15")))]]],
                          Fun (implode (lit "v1"))
                            (Con (some («namespace».Short (implode (lit "Inr"))))
                              [Con (some («namespace».Short (implode (lit "Lt")))) []])])
                      (If
                        (App (Test ast.Equal StrT)
                          [Ident («namespace».Short (implode (lit "v16"))), Lit (StrLit (implode (lit "Le")))])
                        (App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "bind"))),
                                App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "prefix_error"))),
                                        Ident («namespace».Short (implode (lit "v14")))],
                                    App Opapp
                                      [Ident («namespace».Short (implode (lit "dest0"))),
                                        Ident («namespace».Short (implode (lit "v15")))]]],
                            Fun (implode (lit "v2"))
                              (Con (some («namespace».Short (implode (lit "Inr"))))
                                [Con (some («namespace».Short (implode (lit "Le")))) []])])
                        (If
                          (App (Test ast.Equal StrT)
                            [Ident («namespace».Short (implode (lit "v16"))), Lit (StrLit (implode (lit "Ge")))])
                          (App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "bind"))),
                                  App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "prefix_error"))),
                                          Ident («namespace».Short (implode (lit "v14")))],
                                      App Opapp
                                        [Ident («namespace».Short (implode (lit "dest0"))),
                                          Ident («namespace».Short (implode (lit "v15")))]]],
                              Fun (implode (lit "v3"))
                                (Con (some («namespace».Short (implode (lit "Inr"))))
                                  [Con (some («namespace».Short (implode (lit "Ge")))) []])])
                          (If
                            (App (Test ast.Equal StrT)
                              [Ident («namespace».Short (implode (lit "v16"))), Lit (StrLit (implode (lit "Eq")))])
                            (App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "bind"))),
                                    App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "prefix_error"))),
                                            Ident («namespace».Short (implode (lit "v14")))],
                                        App Opapp
                                          [Ident («namespace».Short (implode (lit "dest0"))),
                                            Ident («namespace».Short (implode (lit "v15")))]]],
                                Fun (implode (lit "v4"))
                                  (Con (some («namespace».Short (implode (lit "Inr"))))
                                    [Con (some («namespace».Short (implode (lit "Eq")))) []])])
                            (If
                              (App (Test ast.Equal StrT)
                                [Ident («namespace».Short (implode (lit "v16"))), Lit (StrLit (implode (lit "Neq")))])
                              (App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "bind"))),
                                      App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "prefix_error"))),
                                              Ident («namespace».Short (implode (lit "v14")))],
                                          App Opapp
                                            [Ident («namespace».Short (implode (lit "dest0"))),
                                              Ident («namespace».Short (implode (lit "v15")))]]],
                                  Fun (implode (lit "v5"))
                                    (Con (some («namespace».Short (implode (lit "Inr"))))
                                      [Con (some («namespace».Short (implode (lit "Neq")))) []])])
                              (If
                                (App (Test ast.Equal StrT)
                                  [Ident («namespace».Short (implode (lit "v16"))), Lit (StrLit (implode (lit "Sub")))])
                                (App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "bind"))),
                                        App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "prefix_error"))),
                                                Ident («namespace».Short (implode (lit "v14")))],
                                            App Opapp
                                              [Ident («namespace».Short (implode (lit "dest0"))),
                                                Ident («namespace».Short (implode (lit "v15")))]]],
                                    Fun (implode (lit "v6"))
                                      (Con (some («namespace».Short (implode (lit "Inr"))))
                                        [Con (some («namespace».Short (implode (lit "Sub")))) []])])
                                (If
                                  (App (Test ast.Equal StrT)
                                    [Ident («namespace».Short (implode (lit "v16"))),
                                      Lit (StrLit (implode (lit "Add")))])
                                  (App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "bind"))),
                                          App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "prefix_error"))),
                                                  Ident («namespace».Short (implode (lit "v14")))],
                                              App Opapp
                                                [Ident («namespace».Short (implode (lit "dest0"))),
                                                  Ident («namespace».Short (implode (lit "v15")))]]],
                                      Fun (implode (lit "v7"))
                                        (Con (some («namespace».Short (implode (lit "Inr"))))
                                          [Con (some («namespace».Short (implode (lit "Add")))) []])])
                                  (If
                                    (App (Test ast.Equal StrT)
                                      [Ident («namespace».Short (implode (lit "v16"))),
                                        Lit (StrLit (implode (lit "Mul")))])
                                    (App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "bind"))),
                                            App Opapp
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "prefix_error"))),
                                                    Ident («namespace».Short (implode (lit "v14")))],
                                                App Opapp
                                                  [Ident («namespace».Short (implode (lit "dest0"))),
                                                    Ident («namespace».Short (implode (lit "v15")))]]],
                                        Fun (implode (lit "v8"))
                                          (Con (some («namespace».Short (implode (lit "Inr"))))
                                            [Con (some («namespace».Short (implode (lit "Mul")))) []])])
                                    (If
                                      (App (Test ast.Equal StrT)
                                        [Ident («namespace».Short (implode (lit "v16"))),
                                          Lit (StrLit (implode (lit "And")))])
                                      (App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "bind"))),
                                              App Opapp
                                                [App Opapp
                                                    [Ident («namespace».Short (implode (lit "prefix_error"))),
                                                      Ident («namespace».Short (implode (lit "v14")))],
                                                  App Opapp
                                                    [Ident («namespace».Short (implode (lit "dest0"))),
                                                      Ident («namespace».Short (implode (lit "v15")))]]],
                                          Fun (implode (lit "v9"))
                                            (Con (some («namespace».Short (implode (lit "Inr"))))
                                              [Con (some («namespace».Short (implode (lit "And")))) []])])
                                      (If
                                        (App (Test ast.Equal StrT)
                                          [Ident («namespace».Short (implode (lit "v16"))),
                                            Lit (StrLit (implode (lit "Or")))])
                                        (App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "bind"))),
                                                App Opapp
                                                  [App Opapp
                                                      [Ident («namespace».Short (implode (lit "prefix_error"))),
                                                        Ident («namespace».Short (implode (lit "v14")))],
                                                    App Opapp
                                                      [Ident («namespace».Short (implode (lit "dest0"))),
                                                        Ident («namespace».Short (implode (lit "v15")))]]],
                                            Fun (implode (lit "v10"))
                                              (Con (some («namespace».Short (implode (lit "Inr"))))
                                                [Con (some («namespace».Short (implode (lit "Or")))) []])])
                                        (If
                                          (App (Test ast.Equal StrT)
                                            [Ident («namespace».Short (implode (lit "v16"))),
                                              Lit (StrLit (implode (lit "Imp")))])
                                          (App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "bind"))),
                                                  App Opapp
                                                    [App Opapp
                                                        [Ident («namespace».Short (implode (lit "prefix_error"))),
                                                          Ident («namespace».Short (implode (lit "v14")))],
                                                      App Opapp
                                                        [Ident («namespace».Short (implode (lit "dest0"))),
                                                          Ident («namespace».Short (implode (lit "v15")))]]],
                                              Fun (implode (lit "v11"))
                                                (Con (some («namespace».Short (implode (lit "Inr"))))
                                                  [Con (some («namespace».Short (implode (lit "Imp")))) []])])
                                          (If
                                            (App (Test ast.Equal StrT)
                                              [Ident («namespace».Short (implode (lit "v16"))),
                                                Lit (StrLit (implode (lit "Div")))])
                                            (App Opapp
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "bind"))),
                                                    App Opapp
                                                      [App Opapp
                                                          [Ident («namespace».Short (implode (lit "prefix_error"))),
                                                            Ident («namespace».Short (implode (lit "v14")))],
                                                        App Opapp
                                                          [Ident («namespace».Short (implode (lit "dest0"))),
                                                            Ident («namespace».Short (implode (lit "v15")))]]],
                                                Fun (implode (lit "v12"))
                                                  (Con (some («namespace».Short (implode (lit "Inr"))))
                                                    [Con (some («namespace».Short (implode (lit "Div_1")))) []])])
                                            (If
                                              (App (Test ast.Equal StrT)
                                                [Ident («namespace».Short (implode (lit "v16"))),
                                                  Lit (StrLit (implode (lit "Mod")))])
                                              (App Opapp
                                                [App Opapp
                                                    [Ident («namespace».Short (implode (lit "bind"))),
                                                      App Opapp
                                                        [App Opapp
                                                            [Ident («namespace».Short (implode (lit "prefix_error"))),
                                                              Ident («namespace».Short (implode (lit "v14")))],
                                                          App Opapp
                                                            [Ident («namespace».Short (implode (lit "dest0"))),
                                                              Ident («namespace».Short (implode (lit "v15")))]]],
                                                  Fun (implode (lit "v13"))
                                                    (Con (some («namespace».Short (implode (lit "Inr"))))
                                                      [Con (some («namespace».Short (implode (lit "Mod")))) []])])
                                              (App Opapp
                                                [Ident («namespace».Short (implode (lit "bad_con"))),
                                                  Ident («namespace».Short (implode (lit "v14")))])))))))))))))))])]))

/- HOL4: sexp_to_dafnyProg_env_18 = write «to_bin_op» to_bin_op_v sexp_to_dafnyProg_env_17 -/
def sexp_to_dafnyProg_env_18 : sem_env v :=
  write (implode (lit "to_bin_op")) to_bin_op_v sexp_to_dafnyProg_env_17

/- HOL4: to_lit_1_v =
  Closure (merge_env sexp_to_dafnyProg_env_18 init_env) «v12»
    (Let (SOME «v11») (App Opapp [App Opapp [Var (Short «extend_path»); Lit (StrLit «»)]; Lit (StrLit «to_lit»)])
       (App Opapp
          [App Opapp
             [Var (Short «bind»);
              App Opapp
                [App Opapp [Var (Short «prefix_error»); Var (Short «v11»)];
                 App Opapp [Var (Short «split_1»); Var (Short «v12»)]]];
           Fun «v10»
             (Mat (Var (Short «v10»))
                [(Pcon NONE [Pvar «v9»; Pvar «v8»],
                  Let (SOME «v7»)
                    (App Opapp [App Opapp [Var (Short «extend_path»); Var (Short «v11»)]; Var (Short «v9»)])
                    (If (App (Test Equal StrT) [Var (Short «v9»); Lit (StrLit «BoolL»)])
                       (App Opapp
                          [App Opapp
                             [Var (Short «bind»);
                              App Opapp
                                [App Opapp [Var (Short «prefix_error»); Var (Short «v7»)];
                                 App Opapp [Var (Short «dest1»); Var (Short «v8»)]]];
                           Fun «v2»
                             (App Opapp
                                [App Opapp
                                   [Var (Short «bind»);
                                    App Opapp
                                      [App Opapp [Var (Short «prefix_error»); Var (Short «v7»)];
                                       App Opapp [Var (Short «to_bool»); Var (Short «v2»)]]];
                                 Fun «v1» (Con (SOME (Short «Inr»)) [Con (SOME (Short «Booll»)) [Var (Short «v1»)]])])])
                       (If (App (Test Equal StrT) [Var (Short «v9»); Lit (StrLit «IntL»)])
                          (App Opapp
                             [App Opapp
                                [Var (Short «bind»);
                                 App Opapp
                                   [App Opapp [Var (Short «prefix_error»); Var (Short «v7»)];
                                    App Opapp [Var (Short «dest1»); Var (Short «v8»)]]];
                              Fun «v4»
                                (App Opapp
                                   [App Opapp
                                      [Var (Short «bind»);
                                       App Opapp
                                         [App Opapp [Var (Short «prefix_error»); Var (Short «v7»)];
                                          App Opapp [Var (Short «to_int»); Var (Short «v4»)]]];
                                    Fun «v3» (Con (SOME (Short «Inr»)) [Con (SOME (Short «Intl»)) [Var (Short «v3»)]])])])
                          (If (App (Test Equal StrT) [Var (Short «v9»); Lit (StrLit «StrL»)])
                             (App Opapp
                                [App Opapp
                                   [Var (Short «bind»);
                                    App Opapp
                                      [App Opapp [Var (Short «prefix_error»); Var (Short «v7»)];
                                       App Opapp [Var (Short «dest1»); Var (Short «v8»)]]];
                                 Fun «v6»
                                   (App Opapp
                                      [App Opapp
                                         [Var (Short «bind»);
                                          App Opapp
                                            [App Opapp [Var (Short «prefix_error»); Var (Short «v7»)];
                                             App Opapp [Var (Short «to_mlstring»); Var (Short «v6»)]]];
                                       Fun «v5»
                                         (Con (SOME (Short «Inr»)) [Con (SOME (Short «Strl»)) [Var (Short «v5»)]])])])
                             (App Opapp [Var (Short «bad_con»); Var (Short «v7»)])))))])])) -/
def to_lit_1_v : v :=
  Closure (merge_env sexp_to_dafnyProg_env_18 init_env) (implode (lit "v12"))
    (Let (some (implode (lit "v11")))
      (App Opapp
        [App Opapp [Ident («namespace».Short (implode (lit "extend_path"))), Lit (StrLit (implode []))],
          Lit (StrLit (implode (lit "to_lit")))])
      (App Opapp
        [App Opapp
            [Ident («namespace».Short (implode (lit "bind"))),
              App Opapp
                [App Opapp
                    [Ident («namespace».Short (implode (lit "prefix_error"))),
                      Ident («namespace».Short (implode (lit "v11")))],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "split_1"))),
                      Ident («namespace».Short (implode (lit "v12")))]]],
          Fun (implode (lit "v10"))
            (Mat (Ident («namespace».Short (implode (lit "v10"))))
              [(Pcon none [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
                  Let (some (implode (lit "v7")))
                    (App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "extend_path"))),
                            Ident («namespace».Short (implode (lit "v11")))],
                        Ident («namespace».Short (implode (lit "v9")))])
                    (If
                      (App (Test ast.Equal StrT)
                        [Ident («namespace».Short (implode (lit "v9"))), Lit (StrLit (implode (lit "BoolL")))])
                      (App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "bind"))),
                              App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "prefix_error"))),
                                      Ident («namespace».Short (implode (lit "v7")))],
                                  App Opapp
                                    [Ident («namespace».Short (implode (lit "dest1"))),
                                      Ident («namespace».Short (implode (lit "v8")))]]],
                          Fun (implode (lit "v2"))
                            (App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "bind"))),
                                    App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "prefix_error"))),
                                            Ident («namespace».Short (implode (lit "v7")))],
                                        App Opapp
                                          [Ident («namespace».Short (implode (lit "to_bool"))),
                                            Ident («namespace».Short (implode (lit "v2")))]]],
                                Fun (implode (lit "v1"))
                                  (Con (some («namespace».Short (implode (lit "Inr"))))
                                    [Con (some («namespace».Short (implode (lit "Booll"))))
                                        [Ident («namespace».Short (implode (lit "v1")))]])])])
                      (If
                        (App (Test ast.Equal StrT)
                          [Ident («namespace».Short (implode (lit "v9"))), Lit (StrLit (implode (lit "IntL")))])
                        (App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "bind"))),
                                App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "prefix_error"))),
                                        Ident («namespace».Short (implode (lit "v7")))],
                                    App Opapp
                                      [Ident («namespace».Short (implode (lit "dest1"))),
                                        Ident («namespace».Short (implode (lit "v8")))]]],
                            Fun (implode (lit "v4"))
                              (App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "bind"))),
                                      App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "prefix_error"))),
                                              Ident («namespace».Short (implode (lit "v7")))],
                                          App Opapp
                                            [Ident («namespace».Short (implode (lit "to_int"))),
                                              Ident («namespace».Short (implode (lit "v4")))]]],
                                  Fun (implode (lit "v3"))
                                    (Con (some («namespace».Short (implode (lit "Inr"))))
                                      [Con (some («namespace».Short (implode (lit "Intl"))))
                                          [Ident («namespace».Short (implode (lit "v3")))]])])])
                        (If
                          (App (Test ast.Equal StrT)
                            [Ident («namespace».Short (implode (lit "v9"))), Lit (StrLit (implode (lit "StrL")))])
                          (App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "bind"))),
                                  App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "prefix_error"))),
                                          Ident («namespace».Short (implode (lit "v7")))],
                                      App Opapp
                                        [Ident («namespace».Short (implode (lit "dest1"))),
                                          Ident («namespace».Short (implode (lit "v8")))]]],
                              Fun (implode (lit "v6"))
                                (App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "bind"))),
                                        App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "prefix_error"))),
                                                Ident («namespace».Short (implode (lit "v7")))],
                                            App Opapp
                                              [Ident («namespace».Short (implode (lit "to_mlstring"))),
                                                Ident («namespace».Short (implode (lit "v6")))]]],
                                    Fun (implode (lit "v5"))
                                      (Con (some («namespace».Short (implode (lit "Inr"))))
                                        [Con (some («namespace».Short (implode (lit "Strl"))))
                                            [Ident («namespace».Short (implode (lit "v5")))]])])])
                          (App Opapp
                            [Ident («namespace».Short (implode (lit "bad_con"))),
                              Ident («namespace».Short (implode (lit "v7")))])))))])]))

/- HOL4: sexp_to_dafnyProg_env_19 = write «to_lit_1» to_lit_1_v sexp_to_dafnyProg_env_18 -/
def sexp_to_dafnyProg_env_19 : sem_env v :=
  write (implode (lit "to_lit_1")) to_lit_1_v sexp_to_dafnyProg_env_18

/- HOL4: map_to_exp_v =
  Recclosure (merge_env sexp_to_dafnyProg_env_19 init_env)
    [(«to_exp_1»,«v61»,
      Let (SOME «v60») (App Opapp [App Opapp [Var (Short «extend_path»); Lit (StrLit «»)]; Lit (StrLit «to_exp»)])
        (Mat (App Opapp [Var (Short «split_1»); Var (Short «v61»)])
           [(Pcon (SOME (Short «Inl»)) [Pvar «v1»],
             Con (SOME (Short «Inl»))
               [App Opapp [App Opapp [Var (Long «String» (Short «strcat»)); Var (Short «v60»)]; Var (Short «v1»)]]);
            (Pcon (SOME (Short «Inr»)) [Pvar «v59»],
             Mat (Var (Short «v59»))
               [(Pcon NONE [Pvar «v58»; Pvar «v57»],
                 Let (SOME «v56»)
                   (App Opapp [App Opapp [Var (Short «extend_path»); Var (Short «v60»)]; Var (Short «v58»)])
                   (If (App (Test Equal StrT) [Var (Short «v58»); Lit (StrLit «Lit»)])
                      (App Opapp
                         [App Opapp
                            [Var (Short «bind»);
                             App Opapp
                               [App Opapp [Var (Short «prefix_error»); Var (Short «v56»)];
                                App Opapp [Var (Short «dest1»); Var (Short «v57»)]]];
                          Fun «v3»
                            (App Opapp
                               [App Opapp
                                  [Var (Short «bind»);
                                   App Opapp
                                     [App Opapp [Var (Short «prefix_error»); Var (Short «v56»)];
                                      App Opapp [Var (Short «to_lit_1»); Var (Short «v3»)]]];
                                Fun «v2» (Con (SOME (Short «Inr»)) [Con (SOME (Short «Lit»)) [Var (Short «v2»)]])])])
                      (If (App (Test Equal StrT) [Var (Short «v58»); Lit (StrLit «Var»)])
                         (App Opapp
                            [App Opapp
                               [Var (Short «bind»);
                                App Opapp
                                  [App Opapp [Var (Short «prefix_error»); Var (Short «v56»)];
                                   App Opapp [Var (Short «dest1»); Var (Short «v57»)]]];
                             Fun «v5»
                               (App Opapp
                                  [App Opapp
                                     [Var (Short «bind»);
                                      App Opapp
                                        [App Opapp [Var (Short «prefix_error»); Var (Short «v56»)];
                                         App Opapp [Var (Short «to_mlstring»); Var (Short «v5»)]]];
                                   Fun «v4» (Con (SOME (Short «Inr»)) [Con (SOME (Short «Var»)) [Var (Short «v4»)]])])])
                         (If (App (Test Equal StrT) [Var (Short «v58»); Lit (StrLit «Exp_If»)])
                            (Mat (App Opapp [Var (Short «dest3»); Var (Short «v57»)])
                               [(Pcon (SOME (Short «Inl»)) [Pvar «v6»],
                                 Con (SOME (Short «Inl»))
                                   [App Opapp
                                      [App Opapp [Var (Long «String» (Short «strcat»)); Var (Short «v56»)];
                                       Var (Short «v6»)]]);
                                (Pcon (SOME (Short «Inr»)) [Pvar «v14»],
                                 Mat (Var (Short «v14»))
                                   [(Pcon NONE [Pvar «v13»; Pvar «v12»],
                                     Mat (Var (Short «v12»))
                                       [(Pcon NONE [Pvar «v11»; Pvar «v10»],
                                         App Opapp
                                           [App Opapp
                                              [Var (Short «bind»);
                                               App Opapp
                                                 [App Opapp [Var (Short «prefix_error»); Var (Short «v56»)];
                                                  App Opapp [Var (Short «to_exp_1»); Var (Short «v13»)]]];
                                            Fun «v9»
                                              (App Opapp
                                                 [App Opapp
                                                    [Var (Short «bind»);
                                                     App Opapp
                                                       [App Opapp [Var (Short «prefix_error»); Var (Short «v56»)];
                                                        App Opapp [Var (Short «to_exp_1»); Var (Short «v11»)]]];
                                                  Fun «v8»
                                                    (App Opapp
                                                       [App Opapp
                                                          [Var (Short «bind»);
                                                           App Opapp
                                                             [App Opapp [Var (Short «prefix_error»); Var (Short «v56»)];
                                                              App Opapp [Var (Short «to_exp_1»); Var (Short «v10»)]]];
                                                        Fun «v7»
                                                          (Con (SOME (Short «Inr»))
                                                             [Con (SOME (Short «Exp_if»))
                                                                [Var (Short «v9»); Var (Short «v8»); Var (Short «v7»)]])])])])])])])
                            (If (App (Test Equal StrT) [Var (Short «v58»); Lit (StrLit «UnOp»)])
                               (Mat (App Opapp [Var (Short «dest2»); Var (Short «v57»)])
                                  [(Pcon (SOME (Short «Inl»)) [Pvar «v15»],
                                    Con (SOME (Short «Inl»))
                                      [App Opapp
                                         [App Opapp [Var (Long «String» (Short «strcat»)); Var (Short «v56»)];
                                          Var (Short «v15»)]]);
                                   (Pcon (SOME (Short «Inr»)) [Pvar «v20»],
                                    Mat (Var (Short «v20»))
                                      [(Pcon NONE [Pvar «v19»; Pvar «v18»],
                                        App Opapp
                                          [App Opapp
                                             [Var (Short «bind»);
                                              App Opapp
                                                [App Opapp [Var (Short «prefix_error»); Var (Short «v56»)];
                                                 App Opapp [Var (Short «to_un_op»); Var (Short «v19»)]]];
                                           Fun «v17»
                                             (App Opapp
                                                [App Opapp
                                                   [Var (Short «bind»);
                                                    App Opapp
                                                      [App Opapp [Var (Short «prefix_error»); Var (Short «v56»)];
                                                       App Opapp [Var (Short «to_exp_1»); Var (Short «v18»)]]];
                                                 Fun «v16»
                                                   (Con (SOME (Short «Inr»))
                                                      [Con (SOME (Short «Unop»)) [Var (Short «v17»); Var (Short «v16»)]])])])])])
                               (If (App (Test Equal StrT) [Var (Short «v58»); Lit (StrLit «BinOp»)])
                                  (Mat (App Opapp [Var (Short «dest3»); Var (Short «v57»)])
                                     [(Pcon (SOME (Short «Inl»)) [Pvar «v21»],
                                       Con (SOME (Short «Inl»))
                                         [App Opapp
                                            [App Opapp [Var (Long «String» (Short «strcat»)); Var (Short «v56»)];
                                             Var (Short «v21»)]]);
                                      (Pcon (SOME (Short «Inr»)) [Pvar «v29»],
                                       Mat (Var (Short «v29»))
                                         [(Pcon NONE [Pvar «v28»; Pvar «v27»],
                                           Mat (Var (Short «v27»))
                                             [(Pcon NONE [Pvar «v26»; Pvar «v25»],
                                               App Opapp
                                                 [App Opapp
                                                    [Var (Short «bind»);
                                                     App Opapp
                                                       [App Opapp [Var (Short «prefix_error»); Var (Short «v56»)];
                                                        App Opapp [Var (Short «to_exp_1»); Var (Short «v26»)]]];
                                                  Fun «v24»
                                                    (App Opapp
                                                       [App Opapp
                                                          [Var (Short «bind»);
                                                           App Opapp
                                                             [App Opapp [Var (Short «prefix_error»); Var (Short «v56»)];
                                                              App Opapp [Var (Short «to_exp_1»); Var (Short «v25»)]]];
                                                        Fun «v23»
                                                          (App Opapp
                                                             [App Opapp
                                                                [Var (Short «bind»);
                                                                 App Opapp
                                                                   [App Opapp
                                                                      [Var (Short «prefix_error»); Var (Short «v56»)];
                                                                    App Opapp
                                                                      [Var (Short «to_bin_op»); Var (Short «v28»)]]];
                                                              Fun «v22»
                                                                (Con (SOME (Short «Inr»))
                                                                   [Con (SOME (Short «Binop»))
                                                                      [Var (Short «v22»); Var (Short «v24»);
                                                                       Var (Short «v23»)]])])])])])])])
                                  (If (App (Test Equal StrT) [Var (Short «v58»); Lit (StrLit «ArrLen»)])
                                     (Mat (App Opapp [Var (Short «dest1»); Var (Short «v57»)])
                                        [(Pcon (SOME (Short «Inl»)) [Pvar «v30»],
                                          Con (SOME (Short «Inl»))
                                            [App Opapp
                                               [App Opapp [Var (Long «String» (Short «strcat»)); Var (Short «v56»)];
                                                Var (Short «v30»)]]);
                                         (Pcon (SOME (Short «Inr»)) [Pvar «v32»],
                                          App Opapp
                                            [App Opapp
                                               [Var (Short «bind»);
                                                App Opapp
                                                  [App Opapp [Var (Short «prefix_error»); Var (Short «v56»)];
                                                   App Opapp [Var (Short «to_exp_1»); Var (Short «v32»)]]];
                                             Fun «v31»
                                               (Con (SOME (Short «Inr»))
                                                  [Con (SOME (Short «Arrlen»)) [Var (Short «v31»)]])])])
                                     (If (App (Test Equal StrT) [Var (Short «v58»); Lit (StrLit «ArrSel»)])
                                        (Mat (App Opapp [Var (Short «dest2»); Var (Short «v57»)])
                                           [(Pcon (SOME (Short «Inl»)) [Pvar «v33»],
                                             Con (SOME (Short «Inl»))
                                               [App Opapp
                                                  [App Opapp [Var (Long «String» (Short «strcat»)); Var (Short «v56»)];
                                                   Var (Short «v33»)]]);
                                            (Pcon (SOME (Short «Inr»)) [Pvar «v38»],
                                             Mat (Var (Short «v38»))
                                               [(Pcon NONE [Pvar «v37»; Pvar «v36»],
                                                 App Opapp
                                                   [App Opapp
                                                      [Var (Short «bind»);
                                                       App Opapp
                                                         [App Opapp [Var (Short «prefix_error»); Var (Short «v56»)];
                                                          App Opapp [Var (Short «to_exp_1»); Var (Short «v37»)]]];
                                                    Fun «v35»
                                                      (App Opapp
                                                         [App Opapp
                                                            [Var (Short «bind»);
                                                             App Opapp
                                                               [App Opapp
                                                                  [Var (Short «prefix_error»); Var (Short «v56»)];
                                                                App Opapp [Var (Short «to_exp_1»); Var (Short «v36»)]]];
                                                          Fun «v34»
                                                            (Con (SOME (Short «Inr»))
                                                               [Con (SOME (Short «Arrsel»))
                                                                  [Var (Short «v35»); Var (Short «v34»)]])])])])])
                                        (If (App (Test Equal StrT) [Var (Short «v58»); Lit (StrLit «FunCall»)])
                                           (Mat (App Opapp [Var (Short «dest2»); Var (Short «v57»)])
                                              [(Pcon (SOME (Short «Inl»)) [Pvar «v39»],
                                                Con (SOME (Short «Inl»))
                                                  [App Opapp
                                                     [App Opapp
                                                        [Var (Long «String» (Short «strcat»)); Var (Short «v56»)];
                                                      Var (Short «v39»)]]);
                                               (Pcon (SOME (Short «Inr»)) [Pvar «v46»],
                                                Mat (Var (Short «v46»))
                                                  [(Pcon NONE [Pvar «v45»; Pvar «v44»],
                                                    Mat (App Opapp [Var (Short «dest_expr_1»); Var (Short «v44»)])
                                                      [(Pcon (SOME (Short «Inl»)) [Pvar «v40»],
                                                        Con (SOME (Short «Inl»))
                                                          [App Opapp
                                                             [App Opapp
                                                                [Var (Long «String» (Short «strcat»));
                                                                 Var (Short «v56»)]; Var (Short «v40»)]]);
                                                       (Pcon (SOME (Short «Inr»)) [Pvar «v43»],
                                                        App Opapp
                                                          [App Opapp
                                                             [Var (Short «bind»);
                                                              App Opapp
                                                                [App Opapp
                                                                   [Var (Short «prefix_error»); Var (Short «v56»)];
                                                                 App Opapp [Var (Short «map_to_exp»); Var (Short «v43»)]]];
                                                           Fun «v42»
                                                             (App Opapp
                                                                [App Opapp
                                                                   [Var (Short «bind»);
                                                                    App Opapp
                                                                      [App Opapp
                                                                         [Var (Short «prefix_error»); Var (Short «v56»)];
                                                                       App Opapp
                                                                         [Var (Short «to_mlstring»); Var (Short «v45»)]]];
                                                                 Fun «v41»
                                                                   (Con (SOME (Short «Inr»))
                                                                      [Con (SOME (Short «Funcall»))
                                                                         [Var (Short «v41»); Var (Short «v42»)]])])])])])])
                                           (If (App (Test Equal StrT) [Var (Short «v58»); Lit (StrLit «Forall»)])
                                              (Mat (App Opapp [Var (Short «dest2»); Var (Short «v57»)])
                                                 [(Pcon (SOME (Short «Inl»)) [Pvar «v47»],
                                                   Con (SOME (Short «Inl»))
                                                     [App Opapp
                                                        [App Opapp
                                                           [Var (Long «String» (Short «strcat»)); Var (Short «v56»)];
                                                         Var (Short «v47»)]]);
                                                  (Pcon (SOME (Short «Inr»)) [Pvar «v52»],
                                                   Mat (Var (Short «v52»))
                                                     [(Pcon NONE [Pvar «v51»; Pvar «v50»],
                                                       App Opapp
                                                         [App Opapp
                                                            [Var (Short «bind»);
                                                             App Opapp
                                                               [App Opapp
                                                                  [Var (Short «prefix_error»); Var (Short «v56»)];
                                                                App Opapp
                                                                  [Var (Short «to_mlstring_type_tup»);
                                                                   Var (Short «v51»)]]];
                                                          Fun «v49»
                                                            (App Opapp
                                                               [App Opapp
                                                                  [Var (Short «bind»);
                                                                   App Opapp
                                                                     [App Opapp
                                                                        [Var (Short «prefix_error»); Var (Short «v56»)];
                                                                      App Opapp
                                                                        [Var (Short «to_exp_1»); Var (Short «v50»)]]];
                                                                Fun «v48»
                                                                  (Con (SOME (Short «Inr»))
                                                                     [Con (SOME (Short «Forall»))
                                                                        [Var (Short «v49»); Var (Short «v48»)]])])])])])
                                              (If (App (Test Equal StrT) [Var (Short «v58»); Lit (StrLit «OldHeap»)])
                                                 (Mat (App Opapp [Var (Short «dest1»); Var (Short «v57»)])
                                                    [(Pcon (SOME (Short «Inl»)) [Pvar «v53»],
                                                      Con (SOME (Short «Inl»))
                                                        [App Opapp
                                                           [App Opapp
                                                              [Var (Long «String» (Short «strcat»)); Var (Short «v56»)];
                                                            Var (Short «v53»)]]);
                                                     (Pcon (SOME (Short «Inr»)) [Pvar «v55»],
                                                      App Opapp
                                                        [App Opapp
                                                           [Var (Short «bind»);
                                                            App Opapp
                                                              [App Opapp [Var (Short «prefix_error»); Var (Short «v56»)];
                                                               App Opapp [Var (Short «to_exp_1»); Var (Short «v55»)]]];
                                                         Fun «v54»
                                                           (Con (SOME (Short «Inr»))
                                                              [Con (SOME (Short «Oldheap»)) [Var (Short «v54»)]])])])
                                                 (App Opapp [Var (Short «bad_con»); Var (Short «v56»)]))))))))))))])]));
     («map_to_exp»,«v5»,
      Mat (Var (Short «v5»))
        [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «Inr»)) [Con (SOME (Short «[]»)) []]);
         (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
          App Opapp
            [App Opapp [Var (Short «bind»); App Opapp [Var (Short «to_exp_1»); Var (Short «v4»)]];
             Fun «v2»
               (App Opapp
                  [App Opapp [Var (Short «bind»); App Opapp [Var (Short «map_to_exp»); Var (Short «v3»)]];
                   Fun «v1» (Con (SOME (Short «Inr»)) [Con (SOME (Short «::»)) [Var (Short «v2»); Var (Short «v1»)]])])])])]
    «map_to_exp» -/
def map_to_exp_v : v :=
  Recclosure (merge_env sexp_to_dafnyProg_env_19 init_env)
    [(implode (lit "to_exp_1"), implode (lit "v61"),
        Let (some (implode (lit "v60")))
          (App Opapp
            [App Opapp [Ident («namespace».Short (implode (lit "extend_path"))), Lit (StrLit (implode []))],
              Lit (StrLit (implode (lit "to_exp")))])
          (Mat
            (App Opapp
              [Ident («namespace».Short (implode (lit "split_1"))), Ident («namespace».Short (implode (lit "v61")))])
            [(Pcon (some («namespace».Short (implode (lit "Inl")))) [Pvar (implode (lit "v1"))],
                Con (some («namespace».Short (implode (lit "Inl"))))
                  [App Opapp
                      [App Opapp
                          [Ident
                              («namespace».Long (implode (lit "String")) («namespace».Short (implode (lit "strcat")))),
                            Ident («namespace».Short (implode (lit "v60")))],
                        Ident («namespace».Short (implode (lit "v1")))]]),
              (Pcon (some («namespace».Short (implode (lit "Inr")))) [Pvar (implode (lit "v59"))],
                Mat (Ident («namespace».Short (implode (lit "v59"))))
                  [(Pcon none [Pvar (implode (lit "v58")), Pvar (implode (lit "v57"))],
                      Let (some (implode (lit "v56")))
                        (App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "extend_path"))),
                                Ident («namespace».Short (implode (lit "v60")))],
                            Ident («namespace».Short (implode (lit "v58")))])
                        (If
                          (App (Test ast.Equal StrT)
                            [Ident («namespace».Short (implode (lit "v58"))), Lit (StrLit (implode (lit "Lit")))])
                          (App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "bind"))),
                                  App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "prefix_error"))),
                                          Ident («namespace».Short (implode (lit "v56")))],
                                      App Opapp
                                        [Ident («namespace».Short (implode (lit "dest1"))),
                                          Ident («namespace».Short (implode (lit "v57")))]]],
                              Fun (implode (lit "v3"))
                                (App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "bind"))),
                                        App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "prefix_error"))),
                                                Ident («namespace».Short (implode (lit "v56")))],
                                            App Opapp
                                              [Ident («namespace».Short (implode (lit "to_lit_1"))),
                                                Ident («namespace».Short (implode (lit "v3")))]]],
                                    Fun (implode (lit "v2"))
                                      (Con (some («namespace».Short (implode (lit "Inr"))))
                                        [Con (some («namespace».Short (implode (lit "Lit"))))
                                            [Ident («namespace».Short (implode (lit "v2")))]])])])
                          (If
                            (App (Test ast.Equal StrT)
                              [Ident («namespace».Short (implode (lit "v58"))), Lit (StrLit (implode (lit "Var")))])
                            (App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "bind"))),
                                    App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "prefix_error"))),
                                            Ident («namespace».Short (implode (lit "v56")))],
                                        App Opapp
                                          [Ident («namespace».Short (implode (lit "dest1"))),
                                            Ident («namespace».Short (implode (lit "v57")))]]],
                                Fun (implode (lit "v5"))
                                  (App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "bind"))),
                                          App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "prefix_error"))),
                                                  Ident («namespace».Short (implode (lit "v56")))],
                                              App Opapp
                                                [Ident («namespace».Short (implode (lit "to_mlstring"))),
                                                  Ident («namespace».Short (implode (lit "v5")))]]],
                                      Fun (implode (lit "v4"))
                                        (Con (some («namespace».Short (implode (lit "Inr"))))
                                          [Con (some («namespace».Short (implode (lit "Var"))))
                                              [Ident («namespace».Short (implode (lit "v4")))]])])])
                            (If
                              (App (Test ast.Equal StrT)
                                [Ident («namespace».Short (implode (lit "v58"))),
                                  Lit (StrLit (implode (lit "Exp_If")))])
                              (Mat
                                (App Opapp
                                  [Ident («namespace».Short (implode (lit "dest3"))),
                                    Ident («namespace».Short (implode (lit "v57")))])
                                [(Pcon (some («namespace».Short (implode (lit "Inl")))) [Pvar (implode (lit "v6"))],
                                    Con (some («namespace».Short (implode (lit "Inl"))))
                                      [App Opapp
                                          [App Opapp
                                              [Ident
                                                  («namespace».Long (implode (lit "String"))
                                                    («namespace».Short (implode (lit "strcat")))),
                                                Ident («namespace».Short (implode (lit "v56")))],
                                            Ident («namespace».Short (implode (lit "v6")))]]),
                                  (Pcon (some («namespace».Short (implode (lit "Inr")))) [Pvar (implode (lit "v14"))],
                                    Mat (Ident («namespace».Short (implode (lit "v14"))))
                                      [(Pcon none [Pvar (implode (lit "v13")), Pvar (implode (lit "v12"))],
                                          Mat (Ident («namespace».Short (implode (lit "v12"))))
                                            [(Pcon none [Pvar (implode (lit "v11")), Pvar (implode (lit "v10"))],
                                                App Opapp
                                                  [App Opapp
                                                      [Ident («namespace».Short (implode (lit "bind"))),
                                                        App Opapp
                                                          [App Opapp
                                                              [Ident («namespace».Short (implode (lit "prefix_error"))),
                                                                Ident («namespace».Short (implode (lit "v56")))],
                                                            App Opapp
                                                              [Ident («namespace».Short (implode (lit "to_exp_1"))),
                                                                Ident («namespace».Short (implode (lit "v13")))]]],
                                                    Fun (implode (lit "v9"))
                                                      (App Opapp
                                                        [App Opapp
                                                            [Ident («namespace».Short (implode (lit "bind"))),
                                                              App Opapp
                                                                [App Opapp
                                                                    [Ident
                                                                        («namespace».Short
                                                                          (implode (lit "prefix_error"))),
                                                                      Ident («namespace».Short (implode (lit "v56")))],
                                                                  App Opapp
                                                                    [Ident
                                                                        («namespace».Short (implode (lit "to_exp_1"))),
                                                                      Ident
                                                                        («namespace».Short (implode (lit "v11")))]]],
                                                          Fun (implode (lit "v8"))
                                                            (App Opapp
                                                              [App Opapp
                                                                  [Ident («namespace».Short (implode (lit "bind"))),
                                                                    App Opapp
                                                                      [App Opapp
                                                                          [Ident
                                                                              («namespace».Short
                                                                                (implode (lit "prefix_error"))),
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v56")))],
                                                                        App Opapp
                                                                          [Ident
                                                                              («namespace».Short
                                                                                (implode (lit "to_exp_1"))),
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v10")))]]],
                                                                Fun (implode (lit "v7"))
                                                                  (Con (some («namespace».Short (implode (lit "Inr"))))
                                                                    [Con
                                                                        (some
                                                                          («namespace».Short (implode (lit "Exp_if"))))
                                                                        [Ident («namespace».Short (implode (lit "v9"))),
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v8"))),
                                                                          Ident
                                                                            («namespace».Short
                                                                              (implode (lit "v7")))]])])])])])])])
                              (If
                                (App (Test ast.Equal StrT)
                                  [Ident («namespace».Short (implode (lit "v58"))),
                                    Lit (StrLit (implode (lit "UnOp")))])
                                (Mat
                                  (App Opapp
                                    [Ident («namespace».Short (implode (lit "dest2"))),
                                      Ident («namespace».Short (implode (lit "v57")))])
                                  [(Pcon (some («namespace».Short (implode (lit "Inl")))) [Pvar (implode (lit "v15"))],
                                      Con (some («namespace».Short (implode (lit "Inl"))))
                                        [App Opapp
                                            [App Opapp
                                                [Ident
                                                    («namespace».Long (implode (lit "String"))
                                                      («namespace».Short (implode (lit "strcat")))),
                                                  Ident («namespace».Short (implode (lit "v56")))],
                                              Ident («namespace».Short (implode (lit "v15")))]]),
                                    (Pcon (some («namespace».Short (implode (lit "Inr")))) [Pvar (implode (lit "v20"))],
                                      Mat (Ident («namespace».Short (implode (lit "v20"))))
                                        [(Pcon none [Pvar (implode (lit "v19")), Pvar (implode (lit "v18"))],
                                            App Opapp
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "bind"))),
                                                    App Opapp
                                                      [App Opapp
                                                          [Ident («namespace».Short (implode (lit "prefix_error"))),
                                                            Ident («namespace».Short (implode (lit "v56")))],
                                                        App Opapp
                                                          [Ident («namespace».Short (implode (lit "to_un_op"))),
                                                            Ident («namespace».Short (implode (lit "v19")))]]],
                                                Fun (implode (lit "v17"))
                                                  (App Opapp
                                                    [App Opapp
                                                        [Ident («namespace».Short (implode (lit "bind"))),
                                                          App Opapp
                                                            [App Opapp
                                                                [Ident
                                                                    («namespace».Short (implode (lit "prefix_error"))),
                                                                  Ident («namespace».Short (implode (lit "v56")))],
                                                              App Opapp
                                                                [Ident («namespace».Short (implode (lit "to_exp_1"))),
                                                                  Ident («namespace».Short (implode (lit "v18")))]]],
                                                      Fun (implode (lit "v16"))
                                                        (Con (some («namespace».Short (implode (lit "Inr"))))
                                                          [Con (some («namespace».Short (implode (lit "Unop"))))
                                                              [Ident («namespace».Short (implode (lit "v17"))),
                                                                Ident
                                                                  («namespace».Short (implode (lit "v16")))]])])])])])
                                (If
                                  (App (Test ast.Equal StrT)
                                    [Ident («namespace».Short (implode (lit "v58"))),
                                      Lit (StrLit (implode (lit "BinOp")))])
                                  (Mat
                                    (App Opapp
                                      [Ident («namespace».Short (implode (lit "dest3"))),
                                        Ident («namespace».Short (implode (lit "v57")))])
                                    [(Pcon (some («namespace».Short (implode (lit "Inl"))))
                                          [Pvar (implode (lit "v21"))],
                                        Con (some («namespace».Short (implode (lit "Inl"))))
                                          [App Opapp
                                              [App Opapp
                                                  [Ident
                                                      («namespace».Long (implode (lit "String"))
                                                        («namespace».Short (implode (lit "strcat")))),
                                                    Ident («namespace».Short (implode (lit "v56")))],
                                                Ident («namespace».Short (implode (lit "v21")))]]),
                                      (Pcon (some («namespace».Short (implode (lit "Inr"))))
                                          [Pvar (implode (lit "v29"))],
                                        Mat (Ident («namespace».Short (implode (lit "v29"))))
                                          [(Pcon none [Pvar (implode (lit "v28")), Pvar (implode (lit "v27"))],
                                              Mat (Ident («namespace».Short (implode (lit "v27"))))
                                                [(Pcon none [Pvar (implode (lit "v26")), Pvar (implode (lit "v25"))],
                                                    App Opapp
                                                      [App Opapp
                                                          [Ident («namespace».Short (implode (lit "bind"))),
                                                            App Opapp
                                                              [App Opapp
                                                                  [Ident
                                                                      («namespace».Short
                                                                        (implode (lit "prefix_error"))),
                                                                    Ident («namespace».Short (implode (lit "v56")))],
                                                                App Opapp
                                                                  [Ident («namespace».Short (implode (lit "to_exp_1"))),
                                                                    Ident («namespace».Short (implode (lit "v26")))]]],
                                                        Fun (implode (lit "v24"))
                                                          (App Opapp
                                                            [App Opapp
                                                                [Ident («namespace».Short (implode (lit "bind"))),
                                                                  App Opapp
                                                                    [App Opapp
                                                                        [Ident
                                                                            («namespace».Short
                                                                              (implode (lit "prefix_error"))),
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v56")))],
                                                                      App Opapp
                                                                        [Ident
                                                                            («namespace».Short
                                                                              (implode (lit "to_exp_1"))),
                                                                          Ident
                                                                            («namespace».Short
                                                                              (implode (lit "v25")))]]],
                                                              Fun (implode (lit "v23"))
                                                                (App Opapp
                                                                  [App Opapp
                                                                      [Ident («namespace».Short (implode (lit "bind"))),
                                                                        App Opapp
                                                                          [App Opapp
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "prefix_error"))),
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v56")))],
                                                                            App Opapp
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "to_bin_op"))),
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v28")))]]],
                                                                    Fun (implode (lit "v22"))
                                                                      (Con
                                                                        (some («namespace».Short (implode (lit "Inr"))))
                                                                        [Con
                                                                            (some
                                                                              («namespace».Short
                                                                                (implode (lit "Binop"))))
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v22"))),
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v24"))),
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v23")))]])])])])])])])
                                  (If
                                    (App (Test ast.Equal StrT)
                                      [Ident («namespace».Short (implode (lit "v58"))),
                                        Lit (StrLit (implode (lit "ArrLen")))])
                                    (Mat
                                      (App Opapp
                                        [Ident («namespace».Short (implode (lit "dest1"))),
                                          Ident («namespace».Short (implode (lit "v57")))])
                                      [(Pcon (some («namespace».Short (implode (lit "Inl"))))
                                            [Pvar (implode (lit "v30"))],
                                          Con (some («namespace».Short (implode (lit "Inl"))))
                                            [App Opapp
                                                [App Opapp
                                                    [Ident
                                                        («namespace».Long (implode (lit "String"))
                                                          («namespace».Short (implode (lit "strcat")))),
                                                      Ident («namespace».Short (implode (lit "v56")))],
                                                  Ident («namespace».Short (implode (lit "v30")))]]),
                                        (Pcon (some («namespace».Short (implode (lit "Inr"))))
                                            [Pvar (implode (lit "v32"))],
                                          App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "bind"))),
                                                  App Opapp
                                                    [App Opapp
                                                        [Ident («namespace».Short (implode (lit "prefix_error"))),
                                                          Ident («namespace».Short (implode (lit "v56")))],
                                                      App Opapp
                                                        [Ident («namespace».Short (implode (lit "to_exp_1"))),
                                                          Ident («namespace».Short (implode (lit "v32")))]]],
                                              Fun (implode (lit "v31"))
                                                (Con (some («namespace».Short (implode (lit "Inr"))))
                                                  [Con (some («namespace».Short (implode (lit "Arrlen"))))
                                                      [Ident («namespace».Short (implode (lit "v31")))]])])])
                                    (If
                                      (App (Test ast.Equal StrT)
                                        [Ident («namespace».Short (implode (lit "v58"))),
                                          Lit (StrLit (implode (lit "ArrSel")))])
                                      (Mat
                                        (App Opapp
                                          [Ident («namespace».Short (implode (lit "dest2"))),
                                            Ident («namespace».Short (implode (lit "v57")))])
                                        [(Pcon (some («namespace».Short (implode (lit "Inl"))))
                                              [Pvar (implode (lit "v33"))],
                                            Con (some («namespace».Short (implode (lit "Inl"))))
                                              [App Opapp
                                                  [App Opapp
                                                      [Ident
                                                          («namespace».Long (implode (lit "String"))
                                                            («namespace».Short (implode (lit "strcat")))),
                                                        Ident («namespace».Short (implode (lit "v56")))],
                                                    Ident («namespace».Short (implode (lit "v33")))]]),
                                          (Pcon (some («namespace».Short (implode (lit "Inr"))))
                                              [Pvar (implode (lit "v38"))],
                                            Mat (Ident («namespace».Short (implode (lit "v38"))))
                                              [(Pcon none [Pvar (implode (lit "v37")), Pvar (implode (lit "v36"))],
                                                  App Opapp
                                                    [App Opapp
                                                        [Ident («namespace».Short (implode (lit "bind"))),
                                                          App Opapp
                                                            [App Opapp
                                                                [Ident
                                                                    («namespace».Short (implode (lit "prefix_error"))),
                                                                  Ident («namespace».Short (implode (lit "v56")))],
                                                              App Opapp
                                                                [Ident («namespace».Short (implode (lit "to_exp_1"))),
                                                                  Ident («namespace».Short (implode (lit "v37")))]]],
                                                      Fun (implode (lit "v35"))
                                                        (App Opapp
                                                          [App Opapp
                                                              [Ident («namespace».Short (implode (lit "bind"))),
                                                                App Opapp
                                                                  [App Opapp
                                                                      [Ident
                                                                          («namespace».Short
                                                                            (implode (lit "prefix_error"))),
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v56")))],
                                                                    App Opapp
                                                                      [Ident
                                                                          («namespace».Short
                                                                            (implode (lit "to_exp_1"))),
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v36")))]]],
                                                            Fun (implode (lit "v34"))
                                                              (Con (some («namespace».Short (implode (lit "Inr"))))
                                                                [Con (some («namespace».Short (implode (lit "Arrsel"))))
                                                                    [Ident («namespace».Short (implode (lit "v35"))),
                                                                      Ident
                                                                        («namespace».Short
                                                                          (implode (lit "v34")))]])])])])])
                                      (If
                                        (App (Test ast.Equal StrT)
                                          [Ident («namespace».Short (implode (lit "v58"))),
                                            Lit (StrLit (implode (lit "FunCall")))])
                                        (Mat
                                          (App Opapp
                                            [Ident («namespace».Short (implode (lit "dest2"))),
                                              Ident («namespace».Short (implode (lit "v57")))])
                                          [(Pcon (some («namespace».Short (implode (lit "Inl"))))
                                                [Pvar (implode (lit "v39"))],
                                              Con (some («namespace».Short (implode (lit "Inl"))))
                                                [App Opapp
                                                    [App Opapp
                                                        [Ident
                                                            («namespace».Long (implode (lit "String"))
                                                              («namespace».Short (implode (lit "strcat")))),
                                                          Ident («namespace».Short (implode (lit "v56")))],
                                                      Ident («namespace».Short (implode (lit "v39")))]]),
                                            (Pcon (some («namespace».Short (implode (lit "Inr"))))
                                                [Pvar (implode (lit "v46"))],
                                              Mat (Ident («namespace».Short (implode (lit "v46"))))
                                                [(Pcon none [Pvar (implode (lit "v45")), Pvar (implode (lit "v44"))],
                                                    Mat
                                                      (App Opapp
                                                        [Ident («namespace».Short (implode (lit "dest_expr_1"))),
                                                          Ident («namespace».Short (implode (lit "v44")))])
                                                      [(Pcon (some («namespace».Short (implode (lit "Inl"))))
                                                            [Pvar (implode (lit "v40"))],
                                                          Con (some («namespace».Short (implode (lit "Inl"))))
                                                            [App Opapp
                                                                [App Opapp
                                                                    [Ident
                                                                        («namespace».Long (implode (lit "String"))
                                                                          («namespace».Short (implode (lit "strcat")))),
                                                                      Ident («namespace».Short (implode (lit "v56")))],
                                                                  Ident («namespace».Short (implode (lit "v40")))]]),
                                                        (Pcon (some («namespace».Short (implode (lit "Inr"))))
                                                            [Pvar (implode (lit "v43"))],
                                                          App Opapp
                                                            [App Opapp
                                                                [Ident («namespace».Short (implode (lit "bind"))),
                                                                  App Opapp
                                                                    [App Opapp
                                                                        [Ident
                                                                            («namespace».Short
                                                                              (implode (lit "prefix_error"))),
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v56")))],
                                                                      App Opapp
                                                                        [Ident
                                                                            («namespace».Short
                                                                              (implode (lit "map_to_exp"))),
                                                                          Ident
                                                                            («namespace».Short
                                                                              (implode (lit "v43")))]]],
                                                              Fun (implode (lit "v42"))
                                                                (App Opapp
                                                                  [App Opapp
                                                                      [Ident («namespace».Short (implode (lit "bind"))),
                                                                        App Opapp
                                                                          [App Opapp
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "prefix_error"))),
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v56")))],
                                                                            App Opapp
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "to_mlstring"))),
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v45")))]]],
                                                                    Fun (implode (lit "v41"))
                                                                      (Con
                                                                        (some («namespace».Short (implode (lit "Inr"))))
                                                                        [Con
                                                                            (some
                                                                              («namespace».Short
                                                                                (implode (lit "Funcall"))))
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v41"))),
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v42")))]])])])])])])
                                        (If
                                          (App (Test ast.Equal StrT)
                                            [Ident («namespace».Short (implode (lit "v58"))),
                                              Lit (StrLit (implode (lit "Forall")))])
                                          (Mat
                                            (App Opapp
                                              [Ident («namespace».Short (implode (lit "dest2"))),
                                                Ident («namespace».Short (implode (lit "v57")))])
                                            [(Pcon (some («namespace».Short (implode (lit "Inl"))))
                                                  [Pvar (implode (lit "v47"))],
                                                Con (some («namespace».Short (implode (lit "Inl"))))
                                                  [App Opapp
                                                      [App Opapp
                                                          [Ident
                                                              («namespace».Long (implode (lit "String"))
                                                                («namespace».Short (implode (lit "strcat")))),
                                                            Ident («namespace».Short (implode (lit "v56")))],
                                                        Ident («namespace».Short (implode (lit "v47")))]]),
                                              (Pcon (some («namespace».Short (implode (lit "Inr"))))
                                                  [Pvar (implode (lit "v52"))],
                                                Mat (Ident («namespace».Short (implode (lit "v52"))))
                                                  [(Pcon none [Pvar (implode (lit "v51")), Pvar (implode (lit "v50"))],
                                                      App Opapp
                                                        [App Opapp
                                                            [Ident («namespace».Short (implode (lit "bind"))),
                                                              App Opapp
                                                                [App Opapp
                                                                    [Ident
                                                                        («namespace».Short
                                                                          (implode (lit "prefix_error"))),
                                                                      Ident («namespace».Short (implode (lit "v56")))],
                                                                  App Opapp
                                                                    [Ident
                                                                        («namespace».Short
                                                                          (implode (lit "to_mlstring_type_tup"))),
                                                                      Ident
                                                                        («namespace».Short (implode (lit "v51")))]]],
                                                          Fun (implode (lit "v49"))
                                                            (App Opapp
                                                              [App Opapp
                                                                  [Ident («namespace».Short (implode (lit "bind"))),
                                                                    App Opapp
                                                                      [App Opapp
                                                                          [Ident
                                                                              («namespace».Short
                                                                                (implode (lit "prefix_error"))),
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v56")))],
                                                                        App Opapp
                                                                          [Ident
                                                                              («namespace».Short
                                                                                (implode (lit "to_exp_1"))),
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v50")))]]],
                                                                Fun (implode (lit "v48"))
                                                                  (Con (some («namespace».Short (implode (lit "Inr"))))
                                                                    [Con
                                                                        (some
                                                                          («namespace».Short (implode (lit "Forall"))))
                                                                        [Ident
                                                                            («namespace».Short (implode (lit "v49"))),
                                                                          Ident
                                                                            («namespace».Short
                                                                              (implode (lit "v48")))]])])])])])
                                          (If
                                            (App (Test ast.Equal StrT)
                                              [Ident («namespace».Short (implode (lit "v58"))),
                                                Lit (StrLit (implode (lit "OldHeap")))])
                                            (Mat
                                              (App Opapp
                                                [Ident («namespace».Short (implode (lit "dest1"))),
                                                  Ident («namespace».Short (implode (lit "v57")))])
                                              [(Pcon (some («namespace».Short (implode (lit "Inl"))))
                                                    [Pvar (implode (lit "v53"))],
                                                  Con (some («namespace».Short (implode (lit "Inl"))))
                                                    [App Opapp
                                                        [App Opapp
                                                            [Ident
                                                                («namespace».Long (implode (lit "String"))
                                                                  («namespace».Short (implode (lit "strcat")))),
                                                              Ident («namespace».Short (implode (lit "v56")))],
                                                          Ident («namespace».Short (implode (lit "v53")))]]),
                                                (Pcon (some («namespace».Short (implode (lit "Inr"))))
                                                    [Pvar (implode (lit "v55"))],
                                                  App Opapp
                                                    [App Opapp
                                                        [Ident («namespace».Short (implode (lit "bind"))),
                                                          App Opapp
                                                            [App Opapp
                                                                [Ident
                                                                    («namespace».Short (implode (lit "prefix_error"))),
                                                                  Ident («namespace».Short (implode (lit "v56")))],
                                                              App Opapp
                                                                [Ident («namespace».Short (implode (lit "to_exp_1"))),
                                                                  Ident («namespace».Short (implode (lit "v55")))]]],
                                                      Fun (implode (lit "v54"))
                                                        (Con (some («namespace».Short (implode (lit "Inr"))))
                                                          [Con (some («namespace».Short (implode (lit "Oldheap"))))
                                                              [Ident («namespace».Short (implode (lit "v54")))]])])])
                                            (App Opapp
                                              [Ident («namespace».Short (implode (lit "bad_con"))),
                                                Ident («namespace».Short (implode (lit "v56")))]))))))))))))])])),
      (implode (lit "map_to_exp"), implode (lit "v5"),
        Mat (Ident («namespace».Short (implode (lit "v5"))))
          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
              Con (some («namespace».Short (implode (lit "Inr"))))
                [Con (some («namespace».Short (implode (lit "[]")))) []]),
            (Pcon (some («namespace».Short (implode (lit "::"))))
                [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
              App Opapp
                [App Opapp
                    [Ident («namespace».Short (implode (lit "bind"))),
                      App Opapp
                        [Ident («namespace».Short (implode (lit "to_exp_1"))),
                          Ident («namespace».Short (implode (lit "v4")))]],
                  Fun (implode (lit "v2"))
                    (App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "bind"))),
                            App Opapp
                              [Ident («namespace».Short (implode (lit "map_to_exp"))),
                                Ident («namespace».Short (implode (lit "v3")))]],
                        Fun (implode (lit "v1"))
                          (Con (some («namespace».Short (implode (lit "Inr"))))
                            [Con (some («namespace».Short (implode (lit "::"))))
                                [Ident («namespace».Short (implode (lit "v2"))),
                                  Ident («namespace».Short (implode (lit "v1")))]])])])])]
    (implode (lit "map_to_exp"))

/- HOL4: to_exp_1_v =
  Recclosure (merge_env sexp_to_dafnyProg_env_19 init_env)
    [(«to_exp_1»,«v61»,
      Let (SOME «v60») (App Opapp [App Opapp [Var (Short «extend_path»); Lit (StrLit «»)]; Lit (StrLit «to_exp»)])
        (Mat (App Opapp [Var (Short «split_1»); Var (Short «v61»)])
           [(Pcon (SOME (Short «Inl»)) [Pvar «v1»],
             Con (SOME (Short «Inl»))
               [App Opapp [App Opapp [Var (Long «String» (Short «strcat»)); Var (Short «v60»)]; Var (Short «v1»)]]);
            (Pcon (SOME (Short «Inr»)) [Pvar «v59»],
             Mat (Var (Short «v59»))
               [(Pcon NONE [Pvar «v58»; Pvar «v57»],
                 Let (SOME «v56»)
                   (App Opapp [App Opapp [Var (Short «extend_path»); Var (Short «v60»)]; Var (Short «v58»)])
                   (If (App (Test Equal StrT) [Var (Short «v58»); Lit (StrLit «Lit»)])
                      (App Opapp
                         [App Opapp
                            [Var (Short «bind»);
                             App Opapp
                               [App Opapp [Var (Short «prefix_error»); Var (Short «v56»)];
                                App Opapp [Var (Short «dest1»); Var (Short «v57»)]]];
                          Fun «v3»
                            (App Opapp
                               [App Opapp
                                  [Var (Short «bind»);
                                   App Opapp
                                     [App Opapp [Var (Short «prefix_error»); Var (Short «v56»)];
                                      App Opapp [Var (Short «to_lit_1»); Var (Short «v3»)]]];
                                Fun «v2» (Con (SOME (Short «Inr»)) [Con (SOME (Short «Lit»)) [Var (Short «v2»)]])])])
                      (If (App (Test Equal StrT) [Var (Short «v58»); Lit (StrLit «Var»)])
                         (App Opapp
                            [App Opapp
                               [Var (Short «bind»);
                                App Opapp
                                  [App Opapp [Var (Short «prefix_error»); Var (Short «v56»)];
                                   App Opapp [Var (Short «dest1»); Var (Short «v57»)]]];
                             Fun «v5»
                               (App Opapp
                                  [App Opapp
                                     [Var (Short «bind»);
                                      App Opapp
                                        [App Opapp [Var (Short «prefix_error»); Var (Short «v56»)];
                                         App Opapp [Var (Short «to_mlstring»); Var (Short «v5»)]]];
                                   Fun «v4» (Con (SOME (Short «Inr»)) [Con (SOME (Short «Var»)) [Var (Short «v4»)]])])])
                         (If (App (Test Equal StrT) [Var (Short «v58»); Lit (StrLit «Exp_If»)])
                            (Mat (App Opapp [Var (Short «dest3»); Var (Short «v57»)])
                               [(Pcon (SOME (Short «Inl»)) [Pvar «v6»],
                                 Con (SOME (Short «Inl»))
                                   [App Opapp
                                      [App Opapp [Var (Long «String» (Short «strcat»)); Var (Short «v56»)];
                                       Var (Short «v6»)]]);
                                (Pcon (SOME (Short «Inr»)) [Pvar «v14»],
                                 Mat (Var (Short «v14»))
                                   [(Pcon NONE [Pvar «v13»; Pvar «v12»],
                                     Mat (Var (Short «v12»))
                                       [(Pcon NONE [Pvar «v11»; Pvar «v10»],
                                         App Opapp
                                           [App Opapp
                                              [Var (Short «bind»);
                                               App Opapp
                                                 [App Opapp [Var (Short «prefix_error»); Var (Short «v56»)];
                                                  App Opapp [Var (Short «to_exp_1»); Var (Short «v13»)]]];
                                            Fun «v9»
                                              (App Opapp
                                                 [App Opapp
                                                    [Var (Short «bind»);
                                                     App Opapp
                                                       [App Opapp [Var (Short «prefix_error»); Var (Short «v56»)];
                                                        App Opapp [Var (Short «to_exp_1»); Var (Short «v11»)]]];
                                                  Fun «v8»
                                                    (App Opapp
                                                       [App Opapp
                                                          [Var (Short «bind»);
                                                           App Opapp
                                                             [App Opapp [Var (Short «prefix_error»); Var (Short «v56»)];
                                                              App Opapp [Var (Short «to_exp_1»); Var (Short «v10»)]]];
                                                        Fun «v7»
                                                          (Con (SOME (Short «Inr»))
                                                             [Con (SOME (Short «Exp_if»))
                                                                [Var (Short «v9»); Var (Short «v8»); Var (Short «v7»)]])])])])])])])
                            (If (App (Test Equal StrT) [Var (Short «v58»); Lit (StrLit «UnOp»)])
                               (Mat (App Opapp [Var (Short «dest2»); Var (Short «v57»)])
                                  [(Pcon (SOME (Short «Inl»)) [Pvar «v15»],
                                    Con (SOME (Short «Inl»))
                                      [App Opapp
                                         [App Opapp [Var (Long «String» (Short «strcat»)); Var (Short «v56»)];
                                          Var (Short «v15»)]]);
                                   (Pcon (SOME (Short «Inr»)) [Pvar «v20»],
                                    Mat (Var (Short «v20»))
                                      [(Pcon NONE [Pvar «v19»; Pvar «v18»],
                                        App Opapp
                                          [App Opapp
                                             [Var (Short «bind»);
                                              App Opapp
                                                [App Opapp [Var (Short «prefix_error»); Var (Short «v56»)];
                                                 App Opapp [Var (Short «to_un_op»); Var (Short «v19»)]]];
                                           Fun «v17»
                                             (App Opapp
                                                [App Opapp
                                                   [Var (Short «bind»);
                                                    App Opapp
                                                      [App Opapp [Var (Short «prefix_error»); Var (Short «v56»)];
                                                       App Opapp [Var (Short «to_exp_1»); Var (Short «v18»)]]];
                                                 Fun «v16»
                                                   (Con (SOME (Short «Inr»))
                                                      [Con (SOME (Short «Unop»)) [Var (Short «v17»); Var (Short «v16»)]])])])])])
                               (If (App (Test Equal StrT) [Var (Short «v58»); Lit (StrLit «BinOp»)])
                                  (Mat (App Opapp [Var (Short «dest3»); Var (Short «v57»)])
                                     [(Pcon (SOME (Short «Inl»)) [Pvar «v21»],
                                       Con (SOME (Short «Inl»))
                                         [App Opapp
                                            [App Opapp [Var (Long «String» (Short «strcat»)); Var (Short «v56»)];
                                             Var (Short «v21»)]]);
                                      (Pcon (SOME (Short «Inr»)) [Pvar «v29»],
                                       Mat (Var (Short «v29»))
                                         [(Pcon NONE [Pvar «v28»; Pvar «v27»],
                                           Mat (Var (Short «v27»))
                                             [(Pcon NONE [Pvar «v26»; Pvar «v25»],
                                               App Opapp
                                                 [App Opapp
                                                    [Var (Short «bind»);
                                                     App Opapp
                                                       [App Opapp [Var (Short «prefix_error»); Var (Short «v56»)];
                                                        App Opapp [Var (Short «to_exp_1»); Var (Short «v26»)]]];
                                                  Fun «v24»
                                                    (App Opapp
                                                       [App Opapp
                                                          [Var (Short «bind»);
                                                           App Opapp
                                                             [App Opapp [Var (Short «prefix_error»); Var (Short «v56»)];
                                                              App Opapp [Var (Short «to_exp_1»); Var (Short «v25»)]]];
                                                        Fun «v23»
                                                          (App Opapp
                                                             [App Opapp
                                                                [Var (Short «bind»);
                                                                 App Opapp
                                                                   [App Opapp
                                                                      [Var (Short «prefix_error»); Var (Short «v56»)];
                                                                    App Opapp
                                                                      [Var (Short «to_bin_op»); Var (Short «v28»)]]];
                                                              Fun «v22»
                                                                (Con (SOME (Short «Inr»))
                                                                   [Con (SOME (Short «Binop»))
                                                                      [Var (Short «v22»); Var (Short «v24»);
                                                                       Var (Short «v23»)]])])])])])])])
                                  (If (App (Test Equal StrT) [Var (Short «v58»); Lit (StrLit «ArrLen»)])
                                     (Mat (App Opapp [Var (Short «dest1»); Var (Short «v57»)])
                                        [(Pcon (SOME (Short «Inl»)) [Pvar «v30»],
                                          Con (SOME (Short «Inl»))
                                            [App Opapp
                                               [App Opapp [Var (Long «String» (Short «strcat»)); Var (Short «v56»)];
                                                Var (Short «v30»)]]);
                                         (Pcon (SOME (Short «Inr»)) [Pvar «v32»],
                                          App Opapp
                                            [App Opapp
                                               [Var (Short «bind»);
                                                App Opapp
                                                  [App Opapp [Var (Short «prefix_error»); Var (Short «v56»)];
                                                   App Opapp [Var (Short «to_exp_1»); Var (Short «v32»)]]];
                                             Fun «v31»
                                               (Con (SOME (Short «Inr»))
                                                  [Con (SOME (Short «Arrlen»)) [Var (Short «v31»)]])])])
                                     (If (App (Test Equal StrT) [Var (Short «v58»); Lit (StrLit «ArrSel»)])
                                        (Mat (App Opapp [Var (Short «dest2»); Var (Short «v57»)])
                                           [(Pcon (SOME (Short «Inl»)) [Pvar «v33»],
                                             Con (SOME (Short «Inl»))
                                               [App Opapp
                                                  [App Opapp [Var (Long «String» (Short «strcat»)); Var (Short «v56»)];
                                                   Var (Short «v33»)]]);
                                            (Pcon (SOME (Short «Inr»)) [Pvar «v38»],
                                             Mat (Var (Short «v38»))
                                               [(Pcon NONE [Pvar «v37»; Pvar «v36»],
                                                 App Opapp
                                                   [App Opapp
                                                      [Var (Short «bind»);
                                                       App Opapp
                                                         [App Opapp [Var (Short «prefix_error»); Var (Short «v56»)];
                                                          App Opapp [Var (Short «to_exp_1»); Var (Short «v37»)]]];
                                                    Fun «v35»
                                                      (App Opapp
                                                         [App Opapp
                                                            [Var (Short «bind»);
                                                             App Opapp
                                                               [App Opapp
                                                                  [Var (Short «prefix_error»); Var (Short «v56»)];
                                                                App Opapp [Var (Short «to_exp_1»); Var (Short «v36»)]]];
                                                          Fun «v34»
                                                            (Con (SOME (Short «Inr»))
                                                               [Con (SOME (Short «Arrsel»))
                                                                  [Var (Short «v35»); Var (Short «v34»)]])])])])])
                                        (If (App (Test Equal StrT) [Var (Short «v58»); Lit (StrLit «FunCall»)])
                                           (Mat (App Opapp [Var (Short «dest2»); Var (Short «v57»)])
                                              [(Pcon (SOME (Short «Inl»)) [Pvar «v39»],
                                                Con (SOME (Short «Inl»))
                                                  [App Opapp
                                                     [App Opapp
                                                        [Var (Long «String» (Short «strcat»)); Var (Short «v56»)];
                                                      Var (Short «v39»)]]);
                                               (Pcon (SOME (Short «Inr»)) [Pvar «v46»],
                                                Mat (Var (Short «v46»))
                                                  [(Pcon NONE [Pvar «v45»; Pvar «v44»],
                                                    Mat (App Opapp [Var (Short «dest_expr_1»); Var (Short «v44»)])
                                                      [(Pcon (SOME (Short «Inl»)) [Pvar «v40»],
                                                        Con (SOME (Short «Inl»))
                                                          [App Opapp
                                                             [App Opapp
                                                                [Var (Long «String» (Short «strcat»));
                                                                 Var (Short «v56»)]; Var (Short «v40»)]]);
                                                       (Pcon (SOME (Short «Inr»)) [Pvar «v43»],
                                                        App Opapp
                                                          [App Opapp
                                                             [Var (Short «bind»);
                                                              App Opapp
                                                                [App Opapp
                                                                   [Var (Short «prefix_error»); Var (Short «v56»)];
                                                                 App Opapp [Var (Short «map_to_exp»); Var (Short «v43»)]]];
                                                           Fun «v42»
                                                             (App Opapp
                                                                [App Opapp
                                                                   [Var (Short «bind»);
                                                                    App Opapp
                                                                      [App Opapp
                                                                         [Var (Short «prefix_error»); Var (Short «v56»)];
                                                                       App Opapp
                                                                         [Var (Short «to_mlstring»); Var (Short «v45»)]]];
                                                                 Fun «v41»
                                                                   (Con (SOME (Short «Inr»))
                                                                      [Con (SOME (Short «Funcall»))
                                                                         [Var (Short «v41»); Var (Short «v42»)]])])])])])])
                                           (If (App (Test Equal StrT) [Var (Short «v58»); Lit (StrLit «Forall»)])
                                              (Mat (App Opapp [Var (Short «dest2»); Var (Short «v57»)])
                                                 [(Pcon (SOME (Short «Inl»)) [Pvar «v47»],
                                                   Con (SOME (Short «Inl»))
                                                     [App Opapp
                                                        [App Opapp
                                                           [Var (Long «String» (Short «strcat»)); Var (Short «v56»)];
                                                         Var (Short «v47»)]]);
                                                  (Pcon (SOME (Short «Inr»)) [Pvar «v52»],
                                                   Mat (Var (Short «v52»))
                                                     [(Pcon NONE [Pvar «v51»; Pvar «v50»],
                                                       App Opapp
                                                         [App Opapp
                                                            [Var (Short «bind»);
                                                             App Opapp
                                                               [App Opapp
                                                                  [Var (Short «prefix_error»); Var (Short «v56»)];
                                                                App Opapp
                                                                  [Var (Short «to_mlstring_type_tup»);
                                                                   Var (Short «v51»)]]];
                                                          Fun «v49»
                                                            (App Opapp
                                                               [App Opapp
                                                                  [Var (Short «bind»);
                                                                   App Opapp
                                                                     [App Opapp
                                                                        [Var (Short «prefix_error»); Var (Short «v56»)];
                                                                      App Opapp
                                                                        [Var (Short «to_exp_1»); Var (Short «v50»)]]];
                                                                Fun «v48»
                                                                  (Con (SOME (Short «Inr»))
                                                                     [Con (SOME (Short «Forall»))
                                                                        [Var (Short «v49»); Var (Short «v48»)]])])])])])
                                              (If (App (Test Equal StrT) [Var (Short «v58»); Lit (StrLit «OldHeap»)])
                                                 (Mat (App Opapp [Var (Short «dest1»); Var (Short «v57»)])
                                                    [(Pcon (SOME (Short «Inl»)) [Pvar «v53»],
                                                      Con (SOME (Short «Inl»))
                                                        [App Opapp
                                                           [App Opapp
                                                              [Var (Long «String» (Short «strcat»)); Var (Short «v56»)];
                                                            Var (Short «v53»)]]);
                                                     (Pcon (SOME (Short «Inr»)) [Pvar «v55»],
                                                      App Opapp
                                                        [App Opapp
                                                           [Var (Short «bind»);
                                                            App Opapp
                                                              [App Opapp [Var (Short «prefix_error»); Var (Short «v56»)];
                                                               App Opapp [Var (Short «to_exp_1»); Var (Short «v55»)]]];
                                                         Fun «v54»
                                                           (Con (SOME (Short «Inr»))
                                                              [Con (SOME (Short «Oldheap»)) [Var (Short «v54»)]])])])
                                                 (App Opapp [Var (Short «bad_con»); Var (Short «v56»)]))))))))))))])]));
     («map_to_exp»,«v5»,
      Mat (Var (Short «v5»))
        [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «Inr»)) [Con (SOME (Short «[]»)) []]);
         (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
          App Opapp
            [App Opapp [Var (Short «bind»); App Opapp [Var (Short «to_exp_1»); Var (Short «v4»)]];
             Fun «v2»
               (App Opapp
                  [App Opapp [Var (Short «bind»); App Opapp [Var (Short «map_to_exp»); Var (Short «v3»)]];
                   Fun «v1» (Con (SOME (Short «Inr»)) [Con (SOME (Short «::»)) [Var (Short «v2»); Var (Short «v1»)]])])])])]
    «to_exp_1» -/
def to_exp_1_v : v :=
  Recclosure (merge_env sexp_to_dafnyProg_env_19 init_env)
    [(implode (lit "to_exp_1"), implode (lit "v61"),
        Let (some (implode (lit "v60")))
          (App Opapp
            [App Opapp [Ident («namespace».Short (implode (lit "extend_path"))), Lit (StrLit (implode []))],
              Lit (StrLit (implode (lit "to_exp")))])
          (Mat
            (App Opapp
              [Ident («namespace».Short (implode (lit "split_1"))), Ident («namespace».Short (implode (lit "v61")))])
            [(Pcon (some («namespace».Short (implode (lit "Inl")))) [Pvar (implode (lit "v1"))],
                Con (some («namespace».Short (implode (lit "Inl"))))
                  [App Opapp
                      [App Opapp
                          [Ident
                              («namespace».Long (implode (lit "String")) («namespace».Short (implode (lit "strcat")))),
                            Ident («namespace».Short (implode (lit "v60")))],
                        Ident («namespace».Short (implode (lit "v1")))]]),
              (Pcon (some («namespace».Short (implode (lit "Inr")))) [Pvar (implode (lit "v59"))],
                Mat (Ident («namespace».Short (implode (lit "v59"))))
                  [(Pcon none [Pvar (implode (lit "v58")), Pvar (implode (lit "v57"))],
                      Let (some (implode (lit "v56")))
                        (App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "extend_path"))),
                                Ident («namespace».Short (implode (lit "v60")))],
                            Ident («namespace».Short (implode (lit "v58")))])
                        (If
                          (App (Test ast.Equal StrT)
                            [Ident («namespace».Short (implode (lit "v58"))), Lit (StrLit (implode (lit "Lit")))])
                          (App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "bind"))),
                                  App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "prefix_error"))),
                                          Ident («namespace».Short (implode (lit "v56")))],
                                      App Opapp
                                        [Ident («namespace».Short (implode (lit "dest1"))),
                                          Ident («namespace».Short (implode (lit "v57")))]]],
                              Fun (implode (lit "v3"))
                                (App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "bind"))),
                                        App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "prefix_error"))),
                                                Ident («namespace».Short (implode (lit "v56")))],
                                            App Opapp
                                              [Ident («namespace».Short (implode (lit "to_lit_1"))),
                                                Ident («namespace».Short (implode (lit "v3")))]]],
                                    Fun (implode (lit "v2"))
                                      (Con (some («namespace».Short (implode (lit "Inr"))))
                                        [Con (some («namespace».Short (implode (lit "Lit"))))
                                            [Ident («namespace».Short (implode (lit "v2")))]])])])
                          (If
                            (App (Test ast.Equal StrT)
                              [Ident («namespace».Short (implode (lit "v58"))), Lit (StrLit (implode (lit "Var")))])
                            (App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "bind"))),
                                    App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "prefix_error"))),
                                            Ident («namespace».Short (implode (lit "v56")))],
                                        App Opapp
                                          [Ident («namespace».Short (implode (lit "dest1"))),
                                            Ident («namespace».Short (implode (lit "v57")))]]],
                                Fun (implode (lit "v5"))
                                  (App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "bind"))),
                                          App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "prefix_error"))),
                                                  Ident («namespace».Short (implode (lit "v56")))],
                                              App Opapp
                                                [Ident («namespace».Short (implode (lit "to_mlstring"))),
                                                  Ident («namespace».Short (implode (lit "v5")))]]],
                                      Fun (implode (lit "v4"))
                                        (Con (some («namespace».Short (implode (lit "Inr"))))
                                          [Con (some («namespace».Short (implode (lit "Var"))))
                                              [Ident («namespace».Short (implode (lit "v4")))]])])])
                            (If
                              (App (Test ast.Equal StrT)
                                [Ident («namespace».Short (implode (lit "v58"))),
                                  Lit (StrLit (implode (lit "Exp_If")))])
                              (Mat
                                (App Opapp
                                  [Ident («namespace».Short (implode (lit "dest3"))),
                                    Ident («namespace».Short (implode (lit "v57")))])
                                [(Pcon (some («namespace».Short (implode (lit "Inl")))) [Pvar (implode (lit "v6"))],
                                    Con (some («namespace».Short (implode (lit "Inl"))))
                                      [App Opapp
                                          [App Opapp
                                              [Ident
                                                  («namespace».Long (implode (lit "String"))
                                                    («namespace».Short (implode (lit "strcat")))),
                                                Ident («namespace».Short (implode (lit "v56")))],
                                            Ident («namespace».Short (implode (lit "v6")))]]),
                                  (Pcon (some («namespace».Short (implode (lit "Inr")))) [Pvar (implode (lit "v14"))],
                                    Mat (Ident («namespace».Short (implode (lit "v14"))))
                                      [(Pcon none [Pvar (implode (lit "v13")), Pvar (implode (lit "v12"))],
                                          Mat (Ident («namespace».Short (implode (lit "v12"))))
                                            [(Pcon none [Pvar (implode (lit "v11")), Pvar (implode (lit "v10"))],
                                                App Opapp
                                                  [App Opapp
                                                      [Ident («namespace».Short (implode (lit "bind"))),
                                                        App Opapp
                                                          [App Opapp
                                                              [Ident («namespace».Short (implode (lit "prefix_error"))),
                                                                Ident («namespace».Short (implode (lit "v56")))],
                                                            App Opapp
                                                              [Ident («namespace».Short (implode (lit "to_exp_1"))),
                                                                Ident («namespace».Short (implode (lit "v13")))]]],
                                                    Fun (implode (lit "v9"))
                                                      (App Opapp
                                                        [App Opapp
                                                            [Ident («namespace».Short (implode (lit "bind"))),
                                                              App Opapp
                                                                [App Opapp
                                                                    [Ident
                                                                        («namespace».Short
                                                                          (implode (lit "prefix_error"))),
                                                                      Ident («namespace».Short (implode (lit "v56")))],
                                                                  App Opapp
                                                                    [Ident
                                                                        («namespace».Short (implode (lit "to_exp_1"))),
                                                                      Ident
                                                                        («namespace».Short (implode (lit "v11")))]]],
                                                          Fun (implode (lit "v8"))
                                                            (App Opapp
                                                              [App Opapp
                                                                  [Ident («namespace».Short (implode (lit "bind"))),
                                                                    App Opapp
                                                                      [App Opapp
                                                                          [Ident
                                                                              («namespace».Short
                                                                                (implode (lit "prefix_error"))),
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v56")))],
                                                                        App Opapp
                                                                          [Ident
                                                                              («namespace».Short
                                                                                (implode (lit "to_exp_1"))),
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v10")))]]],
                                                                Fun (implode (lit "v7"))
                                                                  (Con (some («namespace».Short (implode (lit "Inr"))))
                                                                    [Con
                                                                        (some
                                                                          («namespace».Short (implode (lit "Exp_if"))))
                                                                        [Ident («namespace».Short (implode (lit "v9"))),
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v8"))),
                                                                          Ident
                                                                            («namespace».Short
                                                                              (implode (lit "v7")))]])])])])])])])
                              (If
                                (App (Test ast.Equal StrT)
                                  [Ident («namespace».Short (implode (lit "v58"))),
                                    Lit (StrLit (implode (lit "UnOp")))])
                                (Mat
                                  (App Opapp
                                    [Ident («namespace».Short (implode (lit "dest2"))),
                                      Ident («namespace».Short (implode (lit "v57")))])
                                  [(Pcon (some («namespace».Short (implode (lit "Inl")))) [Pvar (implode (lit "v15"))],
                                      Con (some («namespace».Short (implode (lit "Inl"))))
                                        [App Opapp
                                            [App Opapp
                                                [Ident
                                                    («namespace».Long (implode (lit "String"))
                                                      («namespace».Short (implode (lit "strcat")))),
                                                  Ident («namespace».Short (implode (lit "v56")))],
                                              Ident («namespace».Short (implode (lit "v15")))]]),
                                    (Pcon (some («namespace».Short (implode (lit "Inr")))) [Pvar (implode (lit "v20"))],
                                      Mat (Ident («namespace».Short (implode (lit "v20"))))
                                        [(Pcon none [Pvar (implode (lit "v19")), Pvar (implode (lit "v18"))],
                                            App Opapp
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "bind"))),
                                                    App Opapp
                                                      [App Opapp
                                                          [Ident («namespace».Short (implode (lit "prefix_error"))),
                                                            Ident («namespace».Short (implode (lit "v56")))],
                                                        App Opapp
                                                          [Ident («namespace».Short (implode (lit "to_un_op"))),
                                                            Ident («namespace».Short (implode (lit "v19")))]]],
                                                Fun (implode (lit "v17"))
                                                  (App Opapp
                                                    [App Opapp
                                                        [Ident («namespace».Short (implode (lit "bind"))),
                                                          App Opapp
                                                            [App Opapp
                                                                [Ident
                                                                    («namespace».Short (implode (lit "prefix_error"))),
                                                                  Ident («namespace».Short (implode (lit "v56")))],
                                                              App Opapp
                                                                [Ident («namespace».Short (implode (lit "to_exp_1"))),
                                                                  Ident («namespace».Short (implode (lit "v18")))]]],
                                                      Fun (implode (lit "v16"))
                                                        (Con (some («namespace».Short (implode (lit "Inr"))))
                                                          [Con (some («namespace».Short (implode (lit "Unop"))))
                                                              [Ident («namespace».Short (implode (lit "v17"))),
                                                                Ident
                                                                  («namespace».Short (implode (lit "v16")))]])])])])])
                                (If
                                  (App (Test ast.Equal StrT)
                                    [Ident («namespace».Short (implode (lit "v58"))),
                                      Lit (StrLit (implode (lit "BinOp")))])
                                  (Mat
                                    (App Opapp
                                      [Ident («namespace».Short (implode (lit "dest3"))),
                                        Ident («namespace».Short (implode (lit "v57")))])
                                    [(Pcon (some («namespace».Short (implode (lit "Inl"))))
                                          [Pvar (implode (lit "v21"))],
                                        Con (some («namespace».Short (implode (lit "Inl"))))
                                          [App Opapp
                                              [App Opapp
                                                  [Ident
                                                      («namespace».Long (implode (lit "String"))
                                                        («namespace».Short (implode (lit "strcat")))),
                                                    Ident («namespace».Short (implode (lit "v56")))],
                                                Ident («namespace».Short (implode (lit "v21")))]]),
                                      (Pcon (some («namespace».Short (implode (lit "Inr"))))
                                          [Pvar (implode (lit "v29"))],
                                        Mat (Ident («namespace».Short (implode (lit "v29"))))
                                          [(Pcon none [Pvar (implode (lit "v28")), Pvar (implode (lit "v27"))],
                                              Mat (Ident («namespace».Short (implode (lit "v27"))))
                                                [(Pcon none [Pvar (implode (lit "v26")), Pvar (implode (lit "v25"))],
                                                    App Opapp
                                                      [App Opapp
                                                          [Ident («namespace».Short (implode (lit "bind"))),
                                                            App Opapp
                                                              [App Opapp
                                                                  [Ident
                                                                      («namespace».Short
                                                                        (implode (lit "prefix_error"))),
                                                                    Ident («namespace».Short (implode (lit "v56")))],
                                                                App Opapp
                                                                  [Ident («namespace».Short (implode (lit "to_exp_1"))),
                                                                    Ident («namespace».Short (implode (lit "v26")))]]],
                                                        Fun (implode (lit "v24"))
                                                          (App Opapp
                                                            [App Opapp
                                                                [Ident («namespace».Short (implode (lit "bind"))),
                                                                  App Opapp
                                                                    [App Opapp
                                                                        [Ident
                                                                            («namespace».Short
                                                                              (implode (lit "prefix_error"))),
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v56")))],
                                                                      App Opapp
                                                                        [Ident
                                                                            («namespace».Short
                                                                              (implode (lit "to_exp_1"))),
                                                                          Ident
                                                                            («namespace».Short
                                                                              (implode (lit "v25")))]]],
                                                              Fun (implode (lit "v23"))
                                                                (App Opapp
                                                                  [App Opapp
                                                                      [Ident («namespace».Short (implode (lit "bind"))),
                                                                        App Opapp
                                                                          [App Opapp
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "prefix_error"))),
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v56")))],
                                                                            App Opapp
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "to_bin_op"))),
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v28")))]]],
                                                                    Fun (implode (lit "v22"))
                                                                      (Con
                                                                        (some («namespace».Short (implode (lit "Inr"))))
                                                                        [Con
                                                                            (some
                                                                              («namespace».Short
                                                                                (implode (lit "Binop"))))
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v22"))),
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v24"))),
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v23")))]])])])])])])])
                                  (If
                                    (App (Test ast.Equal StrT)
                                      [Ident («namespace».Short (implode (lit "v58"))),
                                        Lit (StrLit (implode (lit "ArrLen")))])
                                    (Mat
                                      (App Opapp
                                        [Ident («namespace».Short (implode (lit "dest1"))),
                                          Ident («namespace».Short (implode (lit "v57")))])
                                      [(Pcon (some («namespace».Short (implode (lit "Inl"))))
                                            [Pvar (implode (lit "v30"))],
                                          Con (some («namespace».Short (implode (lit "Inl"))))
                                            [App Opapp
                                                [App Opapp
                                                    [Ident
                                                        («namespace».Long (implode (lit "String"))
                                                          («namespace».Short (implode (lit "strcat")))),
                                                      Ident («namespace».Short (implode (lit "v56")))],
                                                  Ident («namespace».Short (implode (lit "v30")))]]),
                                        (Pcon (some («namespace».Short (implode (lit "Inr"))))
                                            [Pvar (implode (lit "v32"))],
                                          App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "bind"))),
                                                  App Opapp
                                                    [App Opapp
                                                        [Ident («namespace».Short (implode (lit "prefix_error"))),
                                                          Ident («namespace».Short (implode (lit "v56")))],
                                                      App Opapp
                                                        [Ident («namespace».Short (implode (lit "to_exp_1"))),
                                                          Ident («namespace».Short (implode (lit "v32")))]]],
                                              Fun (implode (lit "v31"))
                                                (Con (some («namespace».Short (implode (lit "Inr"))))
                                                  [Con (some («namespace».Short (implode (lit "Arrlen"))))
                                                      [Ident («namespace».Short (implode (lit "v31")))]])])])
                                    (If
                                      (App (Test ast.Equal StrT)
                                        [Ident («namespace».Short (implode (lit "v58"))),
                                          Lit (StrLit (implode (lit "ArrSel")))])
                                      (Mat
                                        (App Opapp
                                          [Ident («namespace».Short (implode (lit "dest2"))),
                                            Ident («namespace».Short (implode (lit "v57")))])
                                        [(Pcon (some («namespace».Short (implode (lit "Inl"))))
                                              [Pvar (implode (lit "v33"))],
                                            Con (some («namespace».Short (implode (lit "Inl"))))
                                              [App Opapp
                                                  [App Opapp
                                                      [Ident
                                                          («namespace».Long (implode (lit "String"))
                                                            («namespace».Short (implode (lit "strcat")))),
                                                        Ident («namespace».Short (implode (lit "v56")))],
                                                    Ident («namespace».Short (implode (lit "v33")))]]),
                                          (Pcon (some («namespace».Short (implode (lit "Inr"))))
                                              [Pvar (implode (lit "v38"))],
                                            Mat (Ident («namespace».Short (implode (lit "v38"))))
                                              [(Pcon none [Pvar (implode (lit "v37")), Pvar (implode (lit "v36"))],
                                                  App Opapp
                                                    [App Opapp
                                                        [Ident («namespace».Short (implode (lit "bind"))),
                                                          App Opapp
                                                            [App Opapp
                                                                [Ident
                                                                    («namespace».Short (implode (lit "prefix_error"))),
                                                                  Ident («namespace».Short (implode (lit "v56")))],
                                                              App Opapp
                                                                [Ident («namespace».Short (implode (lit "to_exp_1"))),
                                                                  Ident («namespace».Short (implode (lit "v37")))]]],
                                                      Fun (implode (lit "v35"))
                                                        (App Opapp
                                                          [App Opapp
                                                              [Ident («namespace».Short (implode (lit "bind"))),
                                                                App Opapp
                                                                  [App Opapp
                                                                      [Ident
                                                                          («namespace».Short
                                                                            (implode (lit "prefix_error"))),
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v56")))],
                                                                    App Opapp
                                                                      [Ident
                                                                          («namespace».Short
                                                                            (implode (lit "to_exp_1"))),
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v36")))]]],
                                                            Fun (implode (lit "v34"))
                                                              (Con (some («namespace».Short (implode (lit "Inr"))))
                                                                [Con (some («namespace».Short (implode (lit "Arrsel"))))
                                                                    [Ident («namespace».Short (implode (lit "v35"))),
                                                                      Ident
                                                                        («namespace».Short
                                                                          (implode (lit "v34")))]])])])])])
                                      (If
                                        (App (Test ast.Equal StrT)
                                          [Ident («namespace».Short (implode (lit "v58"))),
                                            Lit (StrLit (implode (lit "FunCall")))])
                                        (Mat
                                          (App Opapp
                                            [Ident («namespace».Short (implode (lit "dest2"))),
                                              Ident («namespace».Short (implode (lit "v57")))])
                                          [(Pcon (some («namespace».Short (implode (lit "Inl"))))
                                                [Pvar (implode (lit "v39"))],
                                              Con (some («namespace».Short (implode (lit "Inl"))))
                                                [App Opapp
                                                    [App Opapp
                                                        [Ident
                                                            («namespace».Long (implode (lit "String"))
                                                              («namespace».Short (implode (lit "strcat")))),
                                                          Ident («namespace».Short (implode (lit "v56")))],
                                                      Ident («namespace».Short (implode (lit "v39")))]]),
                                            (Pcon (some («namespace».Short (implode (lit "Inr"))))
                                                [Pvar (implode (lit "v46"))],
                                              Mat (Ident («namespace».Short (implode (lit "v46"))))
                                                [(Pcon none [Pvar (implode (lit "v45")), Pvar (implode (lit "v44"))],
                                                    Mat
                                                      (App Opapp
                                                        [Ident («namespace».Short (implode (lit "dest_expr_1"))),
                                                          Ident («namespace».Short (implode (lit "v44")))])
                                                      [(Pcon (some («namespace».Short (implode (lit "Inl"))))
                                                            [Pvar (implode (lit "v40"))],
                                                          Con (some («namespace».Short (implode (lit "Inl"))))
                                                            [App Opapp
                                                                [App Opapp
                                                                    [Ident
                                                                        («namespace».Long (implode (lit "String"))
                                                                          («namespace».Short (implode (lit "strcat")))),
                                                                      Ident («namespace».Short (implode (lit "v56")))],
                                                                  Ident («namespace».Short (implode (lit "v40")))]]),
                                                        (Pcon (some («namespace».Short (implode (lit "Inr"))))
                                                            [Pvar (implode (lit "v43"))],
                                                          App Opapp
                                                            [App Opapp
                                                                [Ident («namespace».Short (implode (lit "bind"))),
                                                                  App Opapp
                                                                    [App Opapp
                                                                        [Ident
                                                                            («namespace».Short
                                                                              (implode (lit "prefix_error"))),
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v56")))],
                                                                      App Opapp
                                                                        [Ident
                                                                            («namespace».Short
                                                                              (implode (lit "map_to_exp"))),
                                                                          Ident
                                                                            («namespace».Short
                                                                              (implode (lit "v43")))]]],
                                                              Fun (implode (lit "v42"))
                                                                (App Opapp
                                                                  [App Opapp
                                                                      [Ident («namespace».Short (implode (lit "bind"))),
                                                                        App Opapp
                                                                          [App Opapp
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "prefix_error"))),
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v56")))],
                                                                            App Opapp
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "to_mlstring"))),
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v45")))]]],
                                                                    Fun (implode (lit "v41"))
                                                                      (Con
                                                                        (some («namespace».Short (implode (lit "Inr"))))
                                                                        [Con
                                                                            (some
                                                                              («namespace».Short
                                                                                (implode (lit "Funcall"))))
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v41"))),
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v42")))]])])])])])])
                                        (If
                                          (App (Test ast.Equal StrT)
                                            [Ident («namespace».Short (implode (lit "v58"))),
                                              Lit (StrLit (implode (lit "Forall")))])
                                          (Mat
                                            (App Opapp
                                              [Ident («namespace».Short (implode (lit "dest2"))),
                                                Ident («namespace».Short (implode (lit "v57")))])
                                            [(Pcon (some («namespace».Short (implode (lit "Inl"))))
                                                  [Pvar (implode (lit "v47"))],
                                                Con (some («namespace».Short (implode (lit "Inl"))))
                                                  [App Opapp
                                                      [App Opapp
                                                          [Ident
                                                              («namespace».Long (implode (lit "String"))
                                                                («namespace».Short (implode (lit "strcat")))),
                                                            Ident («namespace».Short (implode (lit "v56")))],
                                                        Ident («namespace».Short (implode (lit "v47")))]]),
                                              (Pcon (some («namespace».Short (implode (lit "Inr"))))
                                                  [Pvar (implode (lit "v52"))],
                                                Mat (Ident («namespace».Short (implode (lit "v52"))))
                                                  [(Pcon none [Pvar (implode (lit "v51")), Pvar (implode (lit "v50"))],
                                                      App Opapp
                                                        [App Opapp
                                                            [Ident («namespace».Short (implode (lit "bind"))),
                                                              App Opapp
                                                                [App Opapp
                                                                    [Ident
                                                                        («namespace».Short
                                                                          (implode (lit "prefix_error"))),
                                                                      Ident («namespace».Short (implode (lit "v56")))],
                                                                  App Opapp
                                                                    [Ident
                                                                        («namespace».Short
                                                                          (implode (lit "to_mlstring_type_tup"))),
                                                                      Ident
                                                                        («namespace».Short (implode (lit "v51")))]]],
                                                          Fun (implode (lit "v49"))
                                                            (App Opapp
                                                              [App Opapp
                                                                  [Ident («namespace».Short (implode (lit "bind"))),
                                                                    App Opapp
                                                                      [App Opapp
                                                                          [Ident
                                                                              («namespace».Short
                                                                                (implode (lit "prefix_error"))),
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v56")))],
                                                                        App Opapp
                                                                          [Ident
                                                                              («namespace».Short
                                                                                (implode (lit "to_exp_1"))),
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v50")))]]],
                                                                Fun (implode (lit "v48"))
                                                                  (Con (some («namespace».Short (implode (lit "Inr"))))
                                                                    [Con
                                                                        (some
                                                                          («namespace».Short (implode (lit "Forall"))))
                                                                        [Ident
                                                                            («namespace».Short (implode (lit "v49"))),
                                                                          Ident
                                                                            («namespace».Short
                                                                              (implode (lit "v48")))]])])])])])
                                          (If
                                            (App (Test ast.Equal StrT)
                                              [Ident («namespace».Short (implode (lit "v58"))),
                                                Lit (StrLit (implode (lit "OldHeap")))])
                                            (Mat
                                              (App Opapp
                                                [Ident («namespace».Short (implode (lit "dest1"))),
                                                  Ident («namespace».Short (implode (lit "v57")))])
                                              [(Pcon (some («namespace».Short (implode (lit "Inl"))))
                                                    [Pvar (implode (lit "v53"))],
                                                  Con (some («namespace».Short (implode (lit "Inl"))))
                                                    [App Opapp
                                                        [App Opapp
                                                            [Ident
                                                                («namespace».Long (implode (lit "String"))
                                                                  («namespace».Short (implode (lit "strcat")))),
                                                              Ident («namespace».Short (implode (lit "v56")))],
                                                          Ident («namespace».Short (implode (lit "v53")))]]),
                                                (Pcon (some («namespace».Short (implode (lit "Inr"))))
                                                    [Pvar (implode (lit "v55"))],
                                                  App Opapp
                                                    [App Opapp
                                                        [Ident («namespace».Short (implode (lit "bind"))),
                                                          App Opapp
                                                            [App Opapp
                                                                [Ident
                                                                    («namespace».Short (implode (lit "prefix_error"))),
                                                                  Ident («namespace».Short (implode (lit "v56")))],
                                                              App Opapp
                                                                [Ident («namespace».Short (implode (lit "to_exp_1"))),
                                                                  Ident («namespace».Short (implode (lit "v55")))]]],
                                                      Fun (implode (lit "v54"))
                                                        (Con (some («namespace».Short (implode (lit "Inr"))))
                                                          [Con (some («namespace».Short (implode (lit "Oldheap"))))
                                                              [Ident («namespace».Short (implode (lit "v54")))]])])])
                                            (App Opapp
                                              [Ident («namespace».Short (implode (lit "bad_con"))),
                                                Ident («namespace».Short (implode (lit "v56")))]))))))))))))])])),
      (implode (lit "map_to_exp"), implode (lit "v5"),
        Mat (Ident («namespace».Short (implode (lit "v5"))))
          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
              Con (some («namespace».Short (implode (lit "Inr"))))
                [Con (some («namespace».Short (implode (lit "[]")))) []]),
            (Pcon (some («namespace».Short (implode (lit "::"))))
                [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
              App Opapp
                [App Opapp
                    [Ident («namespace».Short (implode (lit "bind"))),
                      App Opapp
                        [Ident («namespace».Short (implode (lit "to_exp_1"))),
                          Ident («namespace».Short (implode (lit "v4")))]],
                  Fun (implode (lit "v2"))
                    (App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "bind"))),
                            App Opapp
                              [Ident («namespace».Short (implode (lit "map_to_exp"))),
                                Ident («namespace».Short (implode (lit "v3")))]],
                        Fun (implode (lit "v1"))
                          (Con (some («namespace».Short (implode (lit "Inr"))))
                            [Con (some («namespace».Short (implode (lit "::"))))
                                [Ident («namespace».Short (implode (lit "v2"))),
                                  Ident («namespace».Short (implode (lit "v1")))]])])])])]
    (implode (lit "to_exp_1"))

/- HOL4: sexp_to_dafnyProg_env_20 = write «to_exp_1» to_exp_1_v (write «map_to_exp» map_to_exp_v sexp_to_dafnyProg_env_19) -/
def sexp_to_dafnyProg_env_20 : sem_env v :=
  write (implode (lit "to_exp_1")) to_exp_1_v (write (implode (lit "map_to_exp")) map_to_exp_v sexp_to_dafnyProg_env_19)

/- HOL4: to_exp_list_v =
  Closure (merge_env sexp_to_dafnyProg_env_20 init_env) «v3»
    (Let (SOME «v2») (App Opapp [App Opapp [Var (Short «extend_path»); Lit (StrLit «»)]; Lit (StrLit «to_exp_list»)])
       (App Opapp
          [App Opapp
             [Var (Short «bind»);
              App Opapp
                [App Opapp [Var (Short «prefix_error»); Var (Short «v2»)];
                 App Opapp [Var (Short «dest_expr_1»); Var (Short «v3»)]]];
           Fun «v1»
             (App Opapp
                [App Opapp [Var (Short «prefix_error»); Var (Short «v2»)];
                 App Opapp [Var (Short «map_to_exp»); Var (Short «v1»)]])])) -/
def to_exp_list_v : v :=
  Closure (merge_env sexp_to_dafnyProg_env_20 init_env) (implode (lit "v3"))
    (Let (some (implode (lit "v2")))
      (App Opapp
        [App Opapp [Ident («namespace».Short (implode (lit "extend_path"))), Lit (StrLit (implode []))],
          Lit (StrLit (implode (lit "to_exp_list")))])
      (App Opapp
        [App Opapp
            [Ident («namespace».Short (implode (lit "bind"))),
              App Opapp
                [App Opapp
                    [Ident («namespace».Short (implode (lit "prefix_error"))),
                      Ident («namespace».Short (implode (lit "v2")))],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "dest_expr_1"))),
                      Ident («namespace».Short (implode (lit "v3")))]]],
          Fun (implode (lit "v1"))
            (App Opapp
              [App Opapp
                  [Ident («namespace».Short (implode (lit "prefix_error"))),
                    Ident («namespace».Short (implode (lit "v2")))],
                App Opapp
                  [Ident («namespace».Short (implode (lit "map_to_exp"))),
                    Ident («namespace».Short (implode (lit "v1")))]])]))

/- HOL4: sexp_to_dafnyProg_env_21 = write «to_exp_list» to_exp_list_v sexp_to_dafnyProg_env_20 -/
def sexp_to_dafnyProg_env_21 : sem_env v :=
  write (implode (lit "to_exp_list")) to_exp_list_v sexp_to_dafnyProg_env_20

/- HOL4: to_exp_type_tup_v =
  Closure (merge_env sexp_to_dafnyProg_env_21 init_env) «v8»
    (Let (SOME «v7»)
       (App Opapp [App Opapp [Var (Short «extend_path»); Lit (StrLit «»)]; Lit (StrLit «to_exp_type_tup»)])
       (App Opapp
          [App Opapp
             [Var (Short «bind»);
              App Opapp
                [App Opapp [Var (Short «prefix_error»); Var (Short «v7»)];
                 App Opapp [Var (Short «dest_expr_1»); Var (Short «v8»)]]];
           Fun «v6»
             (App Opapp
                [App Opapp
                   [Var (Short «bind»);
                    App Opapp
                      [App Opapp [Var (Short «prefix_error»); Var (Short «v7»)];
                       App Opapp [Var (Short «dest2»); Var (Short «v6»)]]];
                 Fun «v5»
                   (Mat (Var (Short «v5»))
                      [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                        App Opapp
                          [App Opapp
                             [Var (Short «bind»);
                              App Opapp
                                [App Opapp [Var (Short «prefix_error»); Var (Short «v7»)];
                                 App Opapp [Var (Short «to_exp_1»); Var (Short «v4»)]]];
                           Fun «v2»
                             (App Opapp
                                [App Opapp
                                   [Var (Short «bind»);
                                    App Opapp
                                      [App Opapp [Var (Short «prefix_error»); Var (Short «v7»)];
                                       App Opapp [Var (Short «to_type»); Var (Short «v3»)]]];
                                 Fun «v1» (Con (SOME (Short «Inr»)) [Tuple [Var (Short «v2»); Var (Short «v1»)]])])])])])])) -/
def to_exp_type_tup_v : v :=
  Closure (merge_env sexp_to_dafnyProg_env_21 init_env) (implode (lit "v8"))
    (Let (some (implode (lit "v7")))
      (App Opapp
        [App Opapp [Ident («namespace».Short (implode (lit "extend_path"))), Lit (StrLit (implode []))],
          Lit (StrLit (implode (lit "to_exp_type_tup")))])
      (App Opapp
        [App Opapp
            [Ident («namespace».Short (implode (lit "bind"))),
              App Opapp
                [App Opapp
                    [Ident («namespace».Short (implode (lit "prefix_error"))),
                      Ident («namespace».Short (implode (lit "v7")))],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "dest_expr_1"))),
                      Ident («namespace».Short (implode (lit "v8")))]]],
          Fun (implode (lit "v6"))
            (App Opapp
              [App Opapp
                  [Ident («namespace».Short (implode (lit "bind"))),
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "prefix_error"))),
                            Ident («namespace».Short (implode (lit "v7")))],
                        App Opapp
                          [Ident («namespace».Short (implode (lit "dest2"))),
                            Ident («namespace».Short (implode (lit "v6")))]]],
                Fun (implode (lit "v5"))
                  (Mat (Ident («namespace».Short (implode (lit "v5"))))
                    [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                        App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "bind"))),
                                App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "prefix_error"))),
                                        Ident («namespace».Short (implode (lit "v7")))],
                                    App Opapp
                                      [Ident («namespace».Short (implode (lit "to_exp_1"))),
                                        Ident («namespace».Short (implode (lit "v4")))]]],
                            Fun (implode (lit "v2"))
                              (App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "bind"))),
                                      App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "prefix_error"))),
                                              Ident («namespace».Short (implode (lit "v7")))],
                                          App Opapp
                                            [Ident («namespace».Short (implode (lit "to_type"))),
                                              Ident («namespace».Short (implode (lit "v3")))]]],
                                  Fun (implode (lit "v1"))
                                    (Con (some («namespace».Short (implode (lit "Inr"))))
                                      [Con none
                                          [Ident («namespace».Short (implode (lit "v2"))),
                                            Ident («namespace».Short (implode (lit "v1")))]])])])])])]))

/- HOL4: sexp_to_dafnyProg_env_22 = write «to_exp_type_tup» to_exp_type_tup_v sexp_to_dafnyProg_env_21 -/
def sexp_to_dafnyProg_env_22 : sem_env v :=
  write (implode (lit "to_exp_type_tup")) to_exp_type_tup_v sexp_to_dafnyProg_env_21

/- HOL4: to_exp_type_tup_lst_v =
  Closure (merge_env sexp_to_dafnyProg_env_22 init_env) «v3»
    (Let (SOME «v2»)
       (App Opapp [App Opapp [Var (Short «extend_path»); Lit (StrLit «»)]; Lit (StrLit «to_exp_type_tup_lst»)])
       (App Opapp
          [App Opapp
             [Var (Short «bind»);
              App Opapp
                [App Opapp [Var (Short «prefix_error»); Var (Short «v2»)];
                 App Opapp [Var (Short «dest_expr_1»); Var (Short «v3»)]]];
           Fun «v1»
             (App Opapp
                [App Opapp [Var (Short «prefix_error»); Var (Short «v2»)];
                 App Opapp [App Opapp [Var (Short «result_mmap»); Var (Short «to_exp_type_tup»)]; Var (Short «v1»)]])])) -/
def to_exp_type_tup_lst_v : v :=
  Closure (merge_env sexp_to_dafnyProg_env_22 init_env) (implode (lit "v3"))
    (Let (some (implode (lit "v2")))
      (App Opapp
        [App Opapp [Ident («namespace».Short (implode (lit "extend_path"))), Lit (StrLit (implode []))],
          Lit (StrLit (implode (lit "to_exp_type_tup_lst")))])
      (App Opapp
        [App Opapp
            [Ident («namespace».Short (implode (lit "bind"))),
              App Opapp
                [App Opapp
                    [Ident («namespace».Short (implode (lit "prefix_error"))),
                      Ident («namespace».Short (implode (lit "v2")))],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "dest_expr_1"))),
                      Ident («namespace».Short (implode (lit "v3")))]]],
          Fun (implode (lit "v1"))
            (App Opapp
              [App Opapp
                  [Ident («namespace».Short (implode (lit "prefix_error"))),
                    Ident («namespace».Short (implode (lit "v2")))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "result_mmap"))),
                        Ident («namespace».Short (implode (lit "to_exp_type_tup")))],
                    Ident («namespace».Short (implode (lit "v1")))]])]))

/- HOL4: sexp_to_dafnyProg_env_23 = write «to_exp_type_tup_lst» to_exp_type_tup_lst_v sexp_to_dafnyProg_env_22 -/
def sexp_to_dafnyProg_env_23 : sem_env v :=
  write (implode (lit "to_exp_type_tup_lst")) to_exp_type_tup_lst_v sexp_to_dafnyProg_env_22

/- HOL4: to_lhs_exp_v =
  Closure (merge_env sexp_to_dafnyProg_env_23 init_env) «v13»
    (Let (SOME «v12») (App Opapp [App Opapp [Var (Short «extend_path»); Lit (StrLit «»)]; Lit (StrLit «to_lhs_exp»)])
       (App Opapp
          [App Opapp
             [Var (Short «bind»);
              App Opapp
                [App Opapp [Var (Short «prefix_error»); Var (Short «v12»)];
                 App Opapp [Var (Short «split_1»); Var (Short «v13»)]]];
           Fun «v11»
             (Mat (Var (Short «v11»))
                [(Pcon NONE [Pvar «v10»; Pvar «v9»],
                  Let (SOME «v8»)
                    (App Opapp [App Opapp [Var (Short «extend_path»); Var (Short «v12»)]; Var (Short «v10»)])
                    (If (App (Test Equal StrT) [Var (Short «v10»); Lit (StrLit «VarLhs»)])
                       (App Opapp
                          [App Opapp
                             [Var (Short «bind»);
                              App Opapp
                                [App Opapp [Var (Short «prefix_error»); Var (Short «v8»)];
                                 App Opapp [Var (Short «dest1»); Var (Short «v9»)]]];
                           Fun «v2»
                             (App Opapp
                                [App Opapp
                                   [Var (Short «bind»);
                                    App Opapp
                                      [App Opapp [Var (Short «prefix_error»); Var (Short «v8»)];
                                       App Opapp [Var (Short «to_mlstring»); Var (Short «v2»)]]];
                                 Fun «v1» (Con (SOME (Short «Inr»)) [Con (SOME (Short «Varlhs»)) [Var (Short «v1»)]])])])
                       (If (App (Test Equal StrT) [Var (Short «v10»); Lit (StrLit «ArrSelLhs»)])
                          (App Opapp
                             [App Opapp
                                [Var (Short «bind»);
                                 App Opapp
                                   [App Opapp [Var (Short «prefix_error»); Var (Short «v8»)];
                                    App Opapp [Var (Short «dest2»); Var (Short «v9»)]]];
                              Fun «v7»
                                (Mat (Var (Short «v7»))
                                   [(Pcon NONE [Pvar «v6»; Pvar «v5»],
                                     App Opapp
                                       [App Opapp
                                          [Var (Short «bind»);
                                           App Opapp
                                             [App Opapp [Var (Short «prefix_error»); Var (Short «v8»)];
                                              App Opapp [Var (Short «to_exp_1»); Var (Short «v6»)]]];
                                        Fun «v4»
                                          (App Opapp
                                             [App Opapp
                                                [Var (Short «bind»);
                                                 App Opapp
                                                   [App Opapp [Var (Short «prefix_error»); Var (Short «v8»)];
                                                    App Opapp [Var (Short «to_exp_1»); Var (Short «v5»)]]];
                                              Fun «v3»
                                                (Con (SOME (Short «Inr»))
                                                   [Con (SOME (Short «Arrsellhs»)) [Var (Short «v4»); Var (Short «v3»)]])])])])])
                          (App Opapp [Var (Short «bad_con»); Var (Short «v8»)]))))])])) -/
def to_lhs_exp_v : v :=
  Closure (merge_env sexp_to_dafnyProg_env_23 init_env) (implode (lit "v13"))
    (Let (some (implode (lit "v12")))
      (App Opapp
        [App Opapp [Ident («namespace».Short (implode (lit "extend_path"))), Lit (StrLit (implode []))],
          Lit (StrLit (implode (lit "to_lhs_exp")))])
      (App Opapp
        [App Opapp
            [Ident («namespace».Short (implode (lit "bind"))),
              App Opapp
                [App Opapp
                    [Ident («namespace».Short (implode (lit "prefix_error"))),
                      Ident («namespace».Short (implode (lit "v12")))],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "split_1"))),
                      Ident («namespace».Short (implode (lit "v13")))]]],
          Fun (implode (lit "v11"))
            (Mat (Ident («namespace».Short (implode (lit "v11"))))
              [(Pcon none [Pvar (implode (lit "v10")), Pvar (implode (lit "v9"))],
                  Let (some (implode (lit "v8")))
                    (App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "extend_path"))),
                            Ident («namespace».Short (implode (lit "v12")))],
                        Ident («namespace».Short (implode (lit "v10")))])
                    (If
                      (App (Test ast.Equal StrT)
                        [Ident («namespace».Short (implode (lit "v10"))), Lit (StrLit (implode (lit "VarLhs")))])
                      (App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "bind"))),
                              App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "prefix_error"))),
                                      Ident («namespace».Short (implode (lit "v8")))],
                                  App Opapp
                                    [Ident («namespace».Short (implode (lit "dest1"))),
                                      Ident («namespace».Short (implode (lit "v9")))]]],
                          Fun (implode (lit "v2"))
                            (App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "bind"))),
                                    App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "prefix_error"))),
                                            Ident («namespace».Short (implode (lit "v8")))],
                                        App Opapp
                                          [Ident («namespace».Short (implode (lit "to_mlstring"))),
                                            Ident («namespace».Short (implode (lit "v2")))]]],
                                Fun (implode (lit "v1"))
                                  (Con (some («namespace».Short (implode (lit "Inr"))))
                                    [Con (some («namespace».Short (implode (lit "Varlhs"))))
                                        [Ident («namespace».Short (implode (lit "v1")))]])])])
                      (If
                        (App (Test ast.Equal StrT)
                          [Ident («namespace».Short (implode (lit "v10"))), Lit (StrLit (implode (lit "ArrSelLhs")))])
                        (App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "bind"))),
                                App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "prefix_error"))),
                                        Ident («namespace».Short (implode (lit "v8")))],
                                    App Opapp
                                      [Ident («namespace».Short (implode (lit "dest2"))),
                                        Ident («namespace».Short (implode (lit "v9")))]]],
                            Fun (implode (lit "v7"))
                              (Mat (Ident («namespace».Short (implode (lit "v7"))))
                                [(Pcon none [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                                    App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "bind"))),
                                            App Opapp
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "prefix_error"))),
                                                    Ident («namespace».Short (implode (lit "v8")))],
                                                App Opapp
                                                  [Ident («namespace».Short (implode (lit "to_exp_1"))),
                                                    Ident («namespace».Short (implode (lit "v6")))]]],
                                        Fun (implode (lit "v4"))
                                          (App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "bind"))),
                                                  App Opapp
                                                    [App Opapp
                                                        [Ident («namespace».Short (implode (lit "prefix_error"))),
                                                          Ident («namespace».Short (implode (lit "v8")))],
                                                      App Opapp
                                                        [Ident («namespace».Short (implode (lit "to_exp_1"))),
                                                          Ident («namespace».Short (implode (lit "v5")))]]],
                                              Fun (implode (lit "v3"))
                                                (Con (some («namespace».Short (implode (lit "Inr"))))
                                                  [Con (some («namespace».Short (implode (lit "Arrsellhs"))))
                                                      [Ident («namespace».Short (implode (lit "v4"))),
                                                        Ident («namespace».Short (implode (lit "v3")))]])])])])])
                        (App Opapp
                          [Ident («namespace».Short (implode (lit "bad_con"))),
                            Ident («namespace».Short (implode (lit "v8")))]))))])]))

/- HOL4: sexp_to_dafnyProg_env_24 = write «to_lhs_exp» to_lhs_exp_v sexp_to_dafnyProg_env_23 -/
def sexp_to_dafnyProg_env_24 : sem_env v :=
  write (implode (lit "to_lhs_exp")) to_lhs_exp_v sexp_to_dafnyProg_env_23

/- HOL4: to_lhs_exp_list_v =
  Closure (merge_env sexp_to_dafnyProg_env_24 init_env) «v3»
    (Let (SOME «v2»)
       (App Opapp [App Opapp [Var (Short «extend_path»); Lit (StrLit «»)]; Lit (StrLit «to_lhs_exp_list»)])
       (App Opapp
          [App Opapp
             [Var (Short «bind»);
              App Opapp
                [App Opapp [Var (Short «prefix_error»); Var (Short «v2»)];
                 App Opapp [Var (Short «dest_expr_1»); Var (Short «v3»)]]];
           Fun «v1»
             (App Opapp
                [App Opapp [Var (Short «prefix_error»); Var (Short «v2»)];
                 App Opapp [App Opapp [Var (Short «result_mmap»); Var (Short «to_lhs_exp»)]; Var (Short «v1»)]])])) -/
def to_lhs_exp_list_v : v :=
  Closure (merge_env sexp_to_dafnyProg_env_24 init_env) (implode (lit "v3"))
    (Let (some (implode (lit "v2")))
      (App Opapp
        [App Opapp [Ident («namespace».Short (implode (lit "extend_path"))), Lit (StrLit (implode []))],
          Lit (StrLit (implode (lit "to_lhs_exp_list")))])
      (App Opapp
        [App Opapp
            [Ident («namespace».Short (implode (lit "bind"))),
              App Opapp
                [App Opapp
                    [Ident («namespace».Short (implode (lit "prefix_error"))),
                      Ident («namespace».Short (implode (lit "v2")))],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "dest_expr_1"))),
                      Ident («namespace».Short (implode (lit "v3")))]]],
          Fun (implode (lit "v1"))
            (App Opapp
              [App Opapp
                  [Ident («namespace».Short (implode (lit "prefix_error"))),
                    Ident («namespace».Short (implode (lit "v2")))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "result_mmap"))),
                        Ident («namespace».Short (implode (lit "to_lhs_exp")))],
                    Ident («namespace».Short (implode (lit "v1")))]])]))

/- HOL4: sexp_to_dafnyProg_env_25 = write «to_lhs_exp_list» to_lhs_exp_list_v sexp_to_dafnyProg_env_24 -/
def sexp_to_dafnyProg_env_25 : sem_env v :=
  write (implode (lit "to_lhs_exp_list")) to_lhs_exp_list_v sexp_to_dafnyProg_env_24

/- HOL4: to_rhs_exp_v =
  Closure (merge_env sexp_to_dafnyProg_env_25 init_env) «v16»
    (Let (SOME «v15») (App Opapp [App Opapp [Var (Short «extend_path»); Lit (StrLit «»)]; Lit (StrLit «to_rhs_exp»)])
       (App Opapp
          [App Opapp
             [Var (Short «bind»);
              App Opapp
                [App Opapp [Var (Short «prefix_error»); Var (Short «v15»)];
                 App Opapp [Var (Short «split_1»); Var (Short «v16»)]]];
           Fun «v14»
             (Mat (Var (Short «v14»))
                [(Pcon NONE [Pvar «v13»; Pvar «v12»],
                  Let (SOME «v11»)
                    (App Opapp [App Opapp [Var (Short «extend_path»); Var (Short «v15»)]; Var (Short «v13»)])
                    (If (App (Test Equal StrT) [Var (Short «v13»); Lit (StrLit «ExpRhs»)])
                       (App Opapp
                          [App Opapp
                             [Var (Short «bind»);
                              App Opapp
                                [App Opapp [Var (Short «prefix_error»); Var (Short «v11»)];
                                 App Opapp [Var (Short «dest1»); Var (Short «v12»)]]];
                           Fun «v2»
                             (App Opapp
                                [App Opapp
                                   [Var (Short «bind»);
                                    App Opapp
                                      [App Opapp [Var (Short «prefix_error»); Var (Short «v11»)];
                                       App Opapp [Var (Short «to_exp_1»); Var (Short «v2»)]]];
                                 Fun «v1» (Con (SOME (Short «Inr»)) [Con (SOME (Short «Exprhs»)) [Var (Short «v1»)]])])])
                       (If (App (Test Equal StrT) [Var (Short «v13»); Lit (StrLit «ArrAlloc»)])
                          (App Opapp
                             [App Opapp
                                [Var (Short «bind»);
                                 App Opapp
                                   [App Opapp [Var (Short «prefix_error»); Var (Short «v11»)];
                                    App Opapp [Var (Short «dest3»); Var (Short «v12»)]]];
                              Fun «v10»
                                (Mat (Var (Short «v10»))
                                   [(Pcon NONE [Pvar «v9»; Pvar «v8»],
                                     Mat (Var (Short «v8»))
                                       [(Pcon NONE [Pvar «v7»; Pvar «v6»],
                                         App Opapp
                                           [App Opapp
                                              [Var (Short «bind»);
                                               App Opapp
                                                 [App Opapp [Var (Short «prefix_error»); Var (Short «v11»)];
                                                  App Opapp [Var (Short «to_exp_1»); Var (Short «v9»)]]];
                                            Fun «v5»
                                              (App Opapp
                                                 [App Opapp
                                                    [Var (Short «bind»);
                                                     App Opapp
                                                       [App Opapp [Var (Short «prefix_error»); Var (Short «v11»)];
                                                        App Opapp [Var (Short «to_exp_1»); Var (Short «v7»)]]];
                                                  Fun «v4»
                                                    (App Opapp
                                                       [App Opapp
                                                          [Var (Short «bind»);
                                                           App Opapp
                                                             [App Opapp [Var (Short «prefix_error»); Var (Short «v11»)];
                                                              App Opapp [Var (Short «to_type»); Var (Short «v6»)]]];
                                                        Fun «v3»
                                                          (Con (SOME (Short «Inr»))
                                                             [Con (SOME (Short «Arralloc»))
                                                                [Var (Short «v5»); Var (Short «v4»); Var (Short «v3»)]])])])])])])])
                          (App Opapp [Var (Short «bad_con»); Var (Short «v11»)]))))])])) -/
def to_rhs_exp_v : v :=
  Closure (merge_env sexp_to_dafnyProg_env_25 init_env) (implode (lit "v16"))
    (Let (some (implode (lit "v15")))
      (App Opapp
        [App Opapp [Ident («namespace».Short (implode (lit "extend_path"))), Lit (StrLit (implode []))],
          Lit (StrLit (implode (lit "to_rhs_exp")))])
      (App Opapp
        [App Opapp
            [Ident («namespace».Short (implode (lit "bind"))),
              App Opapp
                [App Opapp
                    [Ident («namespace».Short (implode (lit "prefix_error"))),
                      Ident («namespace».Short (implode (lit "v15")))],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "split_1"))),
                      Ident («namespace».Short (implode (lit "v16")))]]],
          Fun (implode (lit "v14"))
            (Mat (Ident («namespace».Short (implode (lit "v14"))))
              [(Pcon none [Pvar (implode (lit "v13")), Pvar (implode (lit "v12"))],
                  Let (some (implode (lit "v11")))
                    (App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "extend_path"))),
                            Ident («namespace».Short (implode (lit "v15")))],
                        Ident («namespace».Short (implode (lit "v13")))])
                    (If
                      (App (Test ast.Equal StrT)
                        [Ident («namespace».Short (implode (lit "v13"))), Lit (StrLit (implode (lit "ExpRhs")))])
                      (App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "bind"))),
                              App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "prefix_error"))),
                                      Ident («namespace».Short (implode (lit "v11")))],
                                  App Opapp
                                    [Ident («namespace».Short (implode (lit "dest1"))),
                                      Ident («namespace».Short (implode (lit "v12")))]]],
                          Fun (implode (lit "v2"))
                            (App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "bind"))),
                                    App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "prefix_error"))),
                                            Ident («namespace».Short (implode (lit "v11")))],
                                        App Opapp
                                          [Ident («namespace».Short (implode (lit "to_exp_1"))),
                                            Ident («namespace».Short (implode (lit "v2")))]]],
                                Fun (implode (lit "v1"))
                                  (Con (some («namespace».Short (implode (lit "Inr"))))
                                    [Con (some («namespace».Short (implode (lit "Exprhs"))))
                                        [Ident («namespace».Short (implode (lit "v1")))]])])])
                      (If
                        (App (Test ast.Equal StrT)
                          [Ident («namespace».Short (implode (lit "v13"))), Lit (StrLit (implode (lit "ArrAlloc")))])
                        (App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "bind"))),
                                App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "prefix_error"))),
                                        Ident («namespace».Short (implode (lit "v11")))],
                                    App Opapp
                                      [Ident («namespace».Short (implode (lit "dest3"))),
                                        Ident («namespace».Short (implode (lit "v12")))]]],
                            Fun (implode (lit "v10"))
                              (Mat (Ident («namespace».Short (implode (lit "v10"))))
                                [(Pcon none [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
                                    Mat (Ident («namespace».Short (implode (lit "v8"))))
                                      [(Pcon none [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
                                          App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "bind"))),
                                                  App Opapp
                                                    [App Opapp
                                                        [Ident («namespace».Short (implode (lit "prefix_error"))),
                                                          Ident («namespace».Short (implode (lit "v11")))],
                                                      App Opapp
                                                        [Ident («namespace».Short (implode (lit "to_exp_1"))),
                                                          Ident («namespace».Short (implode (lit "v9")))]]],
                                              Fun (implode (lit "v5"))
                                                (App Opapp
                                                  [App Opapp
                                                      [Ident («namespace».Short (implode (lit "bind"))),
                                                        App Opapp
                                                          [App Opapp
                                                              [Ident («namespace».Short (implode (lit "prefix_error"))),
                                                                Ident («namespace».Short (implode (lit "v11")))],
                                                            App Opapp
                                                              [Ident («namespace».Short (implode (lit "to_exp_1"))),
                                                                Ident («namespace».Short (implode (lit "v7")))]]],
                                                    Fun (implode (lit "v4"))
                                                      (App Opapp
                                                        [App Opapp
                                                            [Ident («namespace».Short (implode (lit "bind"))),
                                                              App Opapp
                                                                [App Opapp
                                                                    [Ident
                                                                        («namespace».Short
                                                                          (implode (lit "prefix_error"))),
                                                                      Ident («namespace».Short (implode (lit "v11")))],
                                                                  App Opapp
                                                                    [Ident
                                                                        («namespace».Short (implode (lit "to_type"))),
                                                                      Ident («namespace».Short (implode (lit "v6")))]]],
                                                          Fun (implode (lit "v3"))
                                                            (Con (some («namespace».Short (implode (lit "Inr"))))
                                                              [Con (some («namespace».Short (implode (lit "Arralloc"))))
                                                                  [Ident («namespace».Short (implode (lit "v5"))),
                                                                    Ident («namespace».Short (implode (lit "v4"))),
                                                                    Ident
                                                                      («namespace».Short
                                                                        (implode (lit "v3")))]])])])])])])])
                        (App Opapp
                          [Ident («namespace».Short (implode (lit "bad_con"))),
                            Ident («namespace».Short (implode (lit "v11")))]))))])]))

/- HOL4: sexp_to_dafnyProg_env_26 = write «to_rhs_exp» to_rhs_exp_v sexp_to_dafnyProg_env_25 -/
def sexp_to_dafnyProg_env_26 : sem_env v :=
  write (implode (lit "to_rhs_exp")) to_rhs_exp_v sexp_to_dafnyProg_env_25

/- HOL4: to_lhs_rhs_exp_tup_v =
  Closure (merge_env sexp_to_dafnyProg_env_26 init_env) «v8»
    (Let (SOME «v7»)
       (App Opapp [App Opapp [Var (Short «extend_path»); Lit (StrLit «»)]; Lit (StrLit «to_lhs_rhs_exp_tup»)])
       (App Opapp
          [App Opapp
             [Var (Short «bind»);
              App Opapp
                [App Opapp [Var (Short «prefix_error»); Var (Short «v7»)];
                 App Opapp [Var (Short «dest_expr_1»); Var (Short «v8»)]]];
           Fun «v6»
             (App Opapp
                [App Opapp
                   [Var (Short «bind»);
                    App Opapp
                      [App Opapp [Var (Short «prefix_error»); Var (Short «v7»)];
                       App Opapp [Var (Short «dest2»); Var (Short «v6»)]]];
                 Fun «v5»
                   (Mat (Var (Short «v5»))
                      [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                        App Opapp
                          [App Opapp
                             [Var (Short «bind»);
                              App Opapp
                                [App Opapp [Var (Short «prefix_error»); Var (Short «v7»)];
                                 App Opapp [Var (Short «to_lhs_exp»); Var (Short «v4»)]]];
                           Fun «v2»
                             (App Opapp
                                [App Opapp
                                   [Var (Short «bind»);
                                    App Opapp
                                      [App Opapp [Var (Short «prefix_error»); Var (Short «v7»)];
                                       App Opapp [Var (Short «to_rhs_exp»); Var (Short «v3»)]]];
                                 Fun «v1» (Con (SOME (Short «Inr»)) [Tuple [Var (Short «v2»); Var (Short «v1»)]])])])])])])) -/
def to_lhs_rhs_exp_tup_v : v :=
  Closure (merge_env sexp_to_dafnyProg_env_26 init_env) (implode (lit "v8"))
    (Let (some (implode (lit "v7")))
      (App Opapp
        [App Opapp [Ident («namespace».Short (implode (lit "extend_path"))), Lit (StrLit (implode []))],
          Lit (StrLit (implode (lit "to_lhs_rhs_exp_tup")))])
      (App Opapp
        [App Opapp
            [Ident («namespace».Short (implode (lit "bind"))),
              App Opapp
                [App Opapp
                    [Ident («namespace».Short (implode (lit "prefix_error"))),
                      Ident («namespace».Short (implode (lit "v7")))],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "dest_expr_1"))),
                      Ident («namespace».Short (implode (lit "v8")))]]],
          Fun (implode (lit "v6"))
            (App Opapp
              [App Opapp
                  [Ident («namespace».Short (implode (lit "bind"))),
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "prefix_error"))),
                            Ident («namespace».Short (implode (lit "v7")))],
                        App Opapp
                          [Ident («namespace».Short (implode (lit "dest2"))),
                            Ident («namespace».Short (implode (lit "v6")))]]],
                Fun (implode (lit "v5"))
                  (Mat (Ident («namespace».Short (implode (lit "v5"))))
                    [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                        App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "bind"))),
                                App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "prefix_error"))),
                                        Ident («namespace».Short (implode (lit "v7")))],
                                    App Opapp
                                      [Ident («namespace».Short (implode (lit "to_lhs_exp"))),
                                        Ident («namespace».Short (implode (lit "v4")))]]],
                            Fun (implode (lit "v2"))
                              (App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "bind"))),
                                      App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "prefix_error"))),
                                              Ident («namespace».Short (implode (lit "v7")))],
                                          App Opapp
                                            [Ident («namespace».Short (implode (lit "to_rhs_exp"))),
                                              Ident («namespace».Short (implode (lit "v3")))]]],
                                  Fun (implode (lit "v1"))
                                    (Con (some («namespace».Short (implode (lit "Inr"))))
                                      [Con none
                                          [Ident («namespace».Short (implode (lit "v2"))),
                                            Ident («namespace».Short (implode (lit "v1")))]])])])])])]))

/- HOL4: sexp_to_dafnyProg_env_27 = write «to_lhs_rhs_exp_tup» to_lhs_rhs_exp_tup_v sexp_to_dafnyProg_env_26 -/
def sexp_to_dafnyProg_env_27 : sem_env v :=
  write (implode (lit "to_lhs_rhs_exp_tup")) to_lhs_rhs_exp_tup_v sexp_to_dafnyProg_env_26

/- HOL4: to_lhs_rhs_exp_tup_list_v =
  Closure (merge_env sexp_to_dafnyProg_env_27 init_env) «v3»
    (Let (SOME «v2»)
       (App Opapp [App Opapp [Var (Short «extend_path»); Lit (StrLit «»)]; Lit (StrLit «to_lhs_rhs_exp_tup_list»)])
       (App Opapp
          [App Opapp
             [Var (Short «bind»);
              App Opapp
                [App Opapp [Var (Short «prefix_error»); Var (Short «v2»)];
                 App Opapp [Var (Short «dest_expr_1»); Var (Short «v3»)]]];
           Fun «v1»
             (App Opapp
                [App Opapp [Var (Short «prefix_error»); Var (Short «v2»)];
                 App Opapp [App Opapp [Var (Short «result_mmap»); Var (Short «to_lhs_rhs_exp_tup»)]; Var (Short «v1»)]])])) -/
def to_lhs_rhs_exp_tup_list_v : v :=
  Closure (merge_env sexp_to_dafnyProg_env_27 init_env) (implode (lit "v3"))
    (Let (some (implode (lit "v2")))
      (App Opapp
        [App Opapp [Ident («namespace».Short (implode (lit "extend_path"))), Lit (StrLit (implode []))],
          Lit (StrLit (implode (lit "to_lhs_rhs_exp_tup_list")))])
      (App Opapp
        [App Opapp
            [Ident («namespace».Short (implode (lit "bind"))),
              App Opapp
                [App Opapp
                    [Ident («namespace».Short (implode (lit "prefix_error"))),
                      Ident («namespace».Short (implode (lit "v2")))],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "dest_expr_1"))),
                      Ident («namespace».Short (implode (lit "v3")))]]],
          Fun (implode (lit "v1"))
            (App Opapp
              [App Opapp
                  [Ident («namespace».Short (implode (lit "prefix_error"))),
                    Ident («namespace».Short (implode (lit "v2")))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "result_mmap"))),
                        Ident («namespace».Short (implode (lit "to_lhs_rhs_exp_tup")))],
                    Ident («namespace».Short (implode (lit "v1")))]])]))

/- HOL4: sexp_to_dafnyProg_env_28 = write «to_lhs_rhs_exp_tup_list» to_lhs_rhs_exp_tup_list_v sexp_to_dafnyProg_env_27 -/
def sexp_to_dafnyProg_env_28 : sem_env v :=
  write (implode (lit "to_lhs_rhs_exp_tup_list")) to_lhs_rhs_exp_tup_list_v sexp_to_dafnyProg_env_27

/- HOL4: to_statement_v =
  Recclosure (merge_env sexp_to_dafnyProg_env_28 init_env)
    [(«to_statement»,«v62»,
      Let (SOME «v61») (App Opapp [App Opapp [Var (Short «extend_path»); Lit (StrLit «»)]; Lit (StrLit «to_statement»)])
        (Mat (App Opapp [Var (Short «split_1»); Var (Short «v62»)])
           [(Pcon (SOME (Short «Inl»)) [Pvar «v1»],
             Con (SOME (Short «Inl»))
               [App Opapp [App Opapp [Var (Long «String» (Short «strcat»)); Var (Short «v61»)]; Var (Short «v1»)]]);
            (Pcon (SOME (Short «Inr»)) [Pvar «v60»],
             Mat (Var (Short «v60»))
               [(Pcon NONE [Pvar «v59»; Pvar «v58»],
                 Let (SOME «v57»)
                   (App Opapp [App Opapp [Var (Short «extend_path»); Var (Short «v61»)]; Var (Short «v59»)])
                   (If (App (Test Equal StrT) [Var (Short «v59»); Lit (StrLit «Skip»)])
                      (App Opapp
                         [App Opapp
                            [Var (Short «bind»);
                             App Opapp
                               [App Opapp [Var (Short «prefix_error»); Var (Short «v57»)];
                                App Opapp [Var (Short «dest0»); Var (Short «v58»)]]];
                          Fun «v2» (Con (SOME (Short «Inr»)) [Con (SOME (Short «Skip»)) []])])
                      (If (App (Test Equal StrT) [Var (Short «v59»); Lit (StrLit «Assert»)])
                         (App Opapp
                            [App Opapp
                               [Var (Short «bind»);
                                App Opapp
                                  [App Opapp [Var (Short «prefix_error»); Var (Short «v57»)];
                                   App Opapp [Var (Short «dest1»); Var (Short «v58»)]]];
                             Fun «v4»
                               (App Opapp
                                  [App Opapp
                                     [Var (Short «bind»);
                                      App Opapp
                                        [App Opapp [Var (Short «prefix_error»); Var (Short «v57»)];
                                         App Opapp [Var (Short «to_exp_1»); Var (Short «v4»)]]];
                                   Fun «v3» (Con (SOME (Short «Inr»)) [Con (SOME (Short «Assert»)) [Var (Short «v3»)]])])])
                         (If (App (Test Equal StrT) [Var (Short «v59»); Lit (StrLit «Then»)])
                            (Mat (App Opapp [Var (Short «dest2»); Var (Short «v58»)])
                               [(Pcon (SOME (Short «Inl»)) [Pvar «v5»],
                                 Con (SOME (Short «Inl»))
                                   [App Opapp
                                      [App Opapp [Var (Long «String» (Short «strcat»)); Var (Short «v57»)];
                                       Var (Short «v5»)]]);
                                (Pcon (SOME (Short «Inr»)) [Pvar «v10»],
                                 Mat (Var (Short «v10»))
                                   [(Pcon NONE [Pvar «v9»; Pvar «v8»],
                                     App Opapp
                                       [App Opapp
                                          [Var (Short «bind»);
                                           App Opapp
                                             [App Opapp [Var (Short «prefix_error»); Var (Short «v57»)];
                                              App Opapp [Var (Short «to_statement»); Var (Short «v9»)]]];
                                        Fun «v7»
                                          (App Opapp
                                             [App Opapp
                                                [Var (Short «bind»);
                                                 App Opapp
                                                   [App Opapp [Var (Short «prefix_error»); Var (Short «v57»)];
                                                    App Opapp [Var (Short «to_statement»); Var (Short «v8»)]]];
                                              Fun «v6»
                                                (Con (SOME (Short «Inr»))
                                                   [Con (SOME (Short «Then»)) [Var (Short «v7»); Var (Short «v6»)]])])])])])
                            (If (App (Test Equal StrT) [Var (Short «v59»); Lit (StrLit «If»)])
                               (Mat (App Opapp [Var (Short «dest3»); Var (Short «v58»)])
                                  [(Pcon (SOME (Short «Inl»)) [Pvar «v11»],
                                    Con (SOME (Short «Inl»))
                                      [App Opapp
                                         [App Opapp [Var (Long «String» (Short «strcat»)); Var (Short «v57»)];
                                          Var (Short «v11»)]]);
                                   (Pcon (SOME (Short «Inr»)) [Pvar «v19»],
                                    Mat (Var (Short «v19»))
                                      [(Pcon NONE [Pvar «v18»; Pvar «v17»],
                                        Mat (Var (Short «v17»))
                                          [(Pcon NONE [Pvar «v16»; Pvar «v15»],
                                            App Opapp
                                              [App Opapp
                                                 [Var (Short «bind»);
                                                  App Opapp
                                                    [App Opapp [Var (Short «prefix_error»); Var (Short «v57»)];
                                                     App Opapp [Var (Short «to_exp_1»); Var (Short «v18»)]]];
                                               Fun «v14»
                                                 (App Opapp
                                                    [App Opapp
                                                       [Var (Short «bind»);
                                                        App Opapp
                                                          [App Opapp [Var (Short «prefix_error»); Var (Short «v57»)];
                                                           App Opapp [Var (Short «to_statement»); Var (Short «v16»)]]];
                                                     Fun «v13»
                                                       (App Opapp
                                                          [App Opapp
                                                             [Var (Short «bind»);
                                                              App Opapp
                                                                [App Opapp
                                                                   [Var (Short «prefix_error»); Var (Short «v57»)];
                                                                 App Opapp
                                                                   [Var (Short «to_statement»); Var (Short «v15»)]]];
                                                           Fun «v12»
                                                             (Con (SOME (Short «Inr»))
                                                                [Con (SOME (Short «If»))
                                                                   [Var (Short «v14»); Var (Short «v13»);
                                                                    Var (Short «v12»)]])])])])])])])
                               (If (App (Test Equal StrT) [Var (Short «v59»); Lit (StrLit «Dec»)])
                                  (Mat (App Opapp [Var (Short «dest2»); Var (Short «v58»)])
                                     [(Pcon (SOME (Short «Inl»)) [Pvar «v20»],
                                       Con (SOME (Short «Inl»))
                                         [App Opapp
                                            [App Opapp [Var (Long «String» (Short «strcat»)); Var (Short «v57»)];
                                             Var (Short «v20»)]]);
                                      (Pcon (SOME (Short «Inr»)) [Pvar «v25»],
                                       Mat (Var (Short «v25»))
                                         [(Pcon NONE [Pvar «v24»; Pvar «v23»],
                                           App Opapp
                                             [App Opapp
                                                [Var (Short «bind»);
                                                 App Opapp
                                                   [App Opapp [Var (Short «prefix_error»); Var (Short «v57»)];
                                                    App Opapp [Var (Short «to_mlstring_type_tup»); Var (Short «v24»)]]];
                                              Fun «v22»
                                                (App Opapp
                                                   [App Opapp
                                                      [Var (Short «bind»);
                                                       App Opapp
                                                         [App Opapp [Var (Short «prefix_error»); Var (Short «v57»)];
                                                          App Opapp [Var (Short «to_statement»); Var (Short «v23»)]]];
                                                    Fun «v21»
                                                      (Con (SOME (Short «Inr»))
                                                         [Con (SOME (Short «Dec»))
                                                            [Var (Short «v22»); Var (Short «v21»)]])])])])])
                                  (If (App (Test Equal StrT) [Var (Short «v59»); Lit (StrLit «Assign»)])
                                     (App Opapp
                                        [App Opapp
                                           [Var (Short «bind»);
                                            App Opapp
                                              [App Opapp [Var (Short «prefix_error»); Var (Short «v57»)];
                                               App Opapp [Var (Short «dest1»); Var (Short «v58»)]]];
                                         Fun «v27»
                                           (App Opapp
                                              [App Opapp
                                                 [Var (Short «bind»);
                                                  App Opapp
                                                    [App Opapp [Var (Short «prefix_error»); Var (Short «v57»)];
                                                     App Opapp
                                                       [Var (Short «to_lhs_rhs_exp_tup_list»); Var (Short «v27»)]]];
                                               Fun «v26»
                                                 (Con (SOME (Short «Inr»))
                                                    [Con (SOME (Short «Assign»)) [Var (Short «v26»)]])])])
                                     (If (App (Test Equal StrT) [Var (Short «v59»); Lit (StrLit «While»)])
                                        (Mat (App Opapp [Var (Short «dest5»); Var (Short «v58»)])
                                           [(Pcon (SOME (Short «Inl»)) [Pvar «v28»],
                                             Con (SOME (Short «Inl»))
                                               [App Opapp
                                                  [App Opapp [Var (Long «String» (Short «strcat»)); Var (Short «v57»)];
                                                   Var (Short «v28»)]]);
                                            (Pcon (SOME (Short «Inr»)) [Pvar «v42»],
                                             Mat (Var (Short «v42»))
                                               [(Pcon NONE [Pvar «v41»; Pvar «v40»],
                                                 Mat (Var (Short «v40»))
                                                   [(Pcon NONE [Pvar «v39»; Pvar «v38»],
                                                     Mat (Var (Short «v38»))
                                                       [(Pcon NONE [Pvar «v37»; Pvar «v36»],
                                                         Mat (Var (Short «v36»))
                                                           [(Pcon NONE [Pvar «v35»; Pvar «v34»],
                                                             App Opapp
                                                               [App Opapp
                                                                  [Var (Short «bind»);
                                                                   App Opapp
                                                                     [App Opapp
                                                                        [Var (Short «prefix_error»); Var (Short «v57»)];
                                                                      App Opapp
                                                                        [Var (Short «to_exp_1»); Var (Short «v41»)]]];
                                                                Fun «v33»
                                                                  (App Opapp
                                                                     [App Opapp
                                                                        [Var (Short «bind»);
                                                                         App Opapp
                                                                           [App Opapp
                                                                              [Var (Short «prefix_error»);
                                                                               Var (Short «v57»)];
                                                                            App Opapp
                                                                              [Var (Short «to_exp_list»);
                                                                               Var (Short «v39»)]]];
                                                                      Fun «v32»
                                                                        (App Opapp
                                                                           [App Opapp
                                                                              [Var (Short «bind»);
                                                                               App Opapp
                                                                                 [App Opapp
                                                                                    [Var (Short «prefix_error»);
                                                                                     Var (Short «v57»)];
                                                                                  App Opapp
                                                                                    [Var (Short «to_exp_list»);
                                                                                     Var (Short «v37»)]]];
                                                                            Fun «v31»
                                                                              (App Opapp
                                                                                 [App Opapp
                                                                                    [Var (Short «bind»);
                                                                                     App Opapp
                                                                                       [App Opapp
                                                                                          [Var (Short «prefix_error»);
                                                                                           Var (Short «v57»)];
                                                                                        App Opapp
                                                                                          [Var (Short «to_exp_list»);
                                                                                           Var (Short «v35»)]]];
                                                                                  Fun «v30»
                                                                                    (App Opapp
                                                                                       [App Opapp
                                                                                          [Var (Short «bind»);
                                                                                           App Opapp
                                                                                             [App Opapp
                                                                                                [Var
                                                                                                   (Short «prefix_error»);
                                                                                                 Var (Short «v57»)];
                                                                                              App Opapp
                                                                                                [Var
                                                                                                   (Short «to_statement»);
                                                                                                 Var (Short «v34»)]]];
                                                                                        Fun «v29»
                                                                                          (Con (SOME (Short «Inr»))
                                                                                             [Con (SOME (Short «While»))
                                                                                                [Var (Short «v33»);
                                                                                                 Var (Short «v32»);
                                                                                                 Var (Short «v31»);
                                                                                                 Var (Short «v30»);
                                                                                                 Var (Short «v29»)]])])])])])])])])])])])
                                        (If (App (Test Equal StrT) [Var (Short «v59»); Lit (StrLit «Print»)])
                                           (App Opapp
                                              [App Opapp
                                                 [Var (Short «bind»);
                                                  App Opapp
                                                    [App Opapp [Var (Short «prefix_error»); Var (Short «v57»)];
                                                     App Opapp [Var (Short «dest2»); Var (Short «v58»)]]];
                                               Fun «v47»
                                                 (Mat (Var (Short «v47»))
                                                    [(Pcon NONE [Pvar «v46»; Pvar «v45»],
                                                      App Opapp
                                                        [App Opapp
                                                           [Var (Short «bind»);
                                                            App Opapp
                                                              [App Opapp [Var (Short «prefix_error»); Var (Short «v57»)];
                                                               App Opapp [Var (Short «to_exp_1»); Var (Short «v46»)]]];
                                                         Fun «v44»
                                                           (App Opapp
                                                              [App Opapp
                                                                 [Var (Short «bind»);
                                                                  App Opapp
                                                                    [App Opapp
                                                                       [Var (Short «prefix_error»); Var (Short «v57»)];
                                                                     App Opapp
                                                                       [Var (Short «to_type»); Var (Short «v45»)]]];
                                                               Fun «v43»
                                                                 (Con (SOME (Short «Inr»))
                                                                    [Con (SOME (Short «Print»))
                                                                       [Var (Short «v44»); Var (Short «v43»)]])])])])])
                                           (If (App (Test Equal StrT) [Var (Short «v59»); Lit (StrLit «MetCall»)])
                                              (App Opapp
                                                 [App Opapp
                                                    [Var (Short «bind»);
                                                     App Opapp
                                                       [App Opapp [Var (Short «prefix_error»); Var (Short «v57»)];
                                                        App Opapp [Var (Short «dest3»); Var (Short «v58»)]]];
                                                  Fun «v55»
                                                    (Mat (Var (Short «v55»))
                                                       [(Pcon NONE [Pvar «v54»; Pvar «v53»],
                                                         Mat (Var (Short «v53»))
                                                           [(Pcon NONE [Pvar «v52»; Pvar «v51»],
                                                             App Opapp
                                                               [App Opapp
                                                                  [Var (Short «bind»);
                                                                   App Opapp
                                                                     [App Opapp
                                                                        [Var (Short «prefix_error»); Var (Short «v57»)];
                                                                      App Opapp
                                                                        [Var (Short «to_lhs_exp_list»);
                                                                         Var (Short «v54»)]]];
                                                                Fun «v50»
                                                                  (App Opapp
                                                                     [App Opapp
                                                                        [Var (Short «bind»);
                                                                         App Opapp
                                                                           [App Opapp
                                                                              [Var (Short «prefix_error»);
                                                                               Var (Short «v57»)];
                                                                            App Opapp
                                                                              [Var (Short «to_mlstring»);
                                                                               Var (Short «v52»)]]];
                                                                      Fun «v49»
                                                                        (App Opapp
                                                                           [App Opapp
                                                                              [Var (Short «bind»);
                                                                               App Opapp
                                                                                 [App Opapp
                                                                                    [Var (Short «prefix_error»);
                                                                                     Var (Short «v57»)];
                                                                                  App Opapp
                                                                                    [Var (Short «to_exp_list»);
                                                                                     Var (Short «v51»)]]];
                                                                            Fun «v48»
                                                                              (Con (SOME (Short «Inr»))
                                                                                 [Con (SOME (Short «Metcall»))
                                                                                    [Var (Short «v50»);
                                                                                     Var (Short «v49»);
                                                                                     Var (Short «v48»)]])])])])])])])
                                              (If (App (Test Equal StrT) [Var (Short «v59»); Lit (StrLit «Return»)])
                                                 (App Opapp
                                                    [App Opapp
                                                       [Var (Short «bind»);
                                                        App Opapp
                                                          [App Opapp [Var (Short «prefix_error»); Var (Short «v57»)];
                                                           App Opapp [Var (Short «dest0»); Var (Short «v58»)]]];
                                                     Fun «v56»
                                                       (Con (SOME (Short «Inr»)) [Con (SOME (Short «Return»)) []])])
                                                 (App Opapp [Var (Short «bad_con»); Var (Short «v57»)]))))))))))))])]))]
    «to_statement» -/
def to_statement_v : v :=
  Recclosure (merge_env sexp_to_dafnyProg_env_28 init_env)
    [(implode (lit "to_statement"), implode (lit "v62"),
        Let (some (implode (lit "v61")))
          (App Opapp
            [App Opapp [Ident («namespace».Short (implode (lit "extend_path"))), Lit (StrLit (implode []))],
              Lit (StrLit (implode (lit "to_statement")))])
          (Mat
            (App Opapp
              [Ident («namespace».Short (implode (lit "split_1"))), Ident («namespace».Short (implode (lit "v62")))])
            [(Pcon (some («namespace».Short (implode (lit "Inl")))) [Pvar (implode (lit "v1"))],
                Con (some («namespace».Short (implode (lit "Inl"))))
                  [App Opapp
                      [App Opapp
                          [Ident
                              («namespace».Long (implode (lit "String")) («namespace».Short (implode (lit "strcat")))),
                            Ident («namespace».Short (implode (lit "v61")))],
                        Ident («namespace».Short (implode (lit "v1")))]]),
              (Pcon (some («namespace».Short (implode (lit "Inr")))) [Pvar (implode (lit "v60"))],
                Mat (Ident («namespace».Short (implode (lit "v60"))))
                  [(Pcon none [Pvar (implode (lit "v59")), Pvar (implode (lit "v58"))],
                      Let (some (implode (lit "v57")))
                        (App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "extend_path"))),
                                Ident («namespace».Short (implode (lit "v61")))],
                            Ident («namespace».Short (implode (lit "v59")))])
                        (If
                          (App (Test ast.Equal StrT)
                            [Ident («namespace».Short (implode (lit "v59"))), Lit (StrLit (implode (lit "Skip")))])
                          (App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "bind"))),
                                  App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "prefix_error"))),
                                          Ident («namespace».Short (implode (lit "v57")))],
                                      App Opapp
                                        [Ident («namespace».Short (implode (lit "dest0"))),
                                          Ident («namespace».Short (implode (lit "v58")))]]],
                              Fun (implode (lit "v2"))
                                (Con (some («namespace».Short (implode (lit "Inr"))))
                                  [Con (some («namespace».Short (implode (lit "Skip")))) []])])
                          (If
                            (App (Test ast.Equal StrT)
                              [Ident («namespace».Short (implode (lit "v59"))), Lit (StrLit (implode (lit "Assert")))])
                            (App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "bind"))),
                                    App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "prefix_error"))),
                                            Ident («namespace».Short (implode (lit "v57")))],
                                        App Opapp
                                          [Ident («namespace».Short (implode (lit "dest1"))),
                                            Ident («namespace».Short (implode (lit "v58")))]]],
                                Fun (implode (lit "v4"))
                                  (App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "bind"))),
                                          App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "prefix_error"))),
                                                  Ident («namespace».Short (implode (lit "v57")))],
                                              App Opapp
                                                [Ident («namespace».Short (implode (lit "to_exp_1"))),
                                                  Ident («namespace».Short (implode (lit "v4")))]]],
                                      Fun (implode (lit "v3"))
                                        (Con (some («namespace».Short (implode (lit "Inr"))))
                                          [Con (some («namespace».Short (implode (lit "Assert"))))
                                              [Ident («namespace».Short (implode (lit "v3")))]])])])
                            (If
                              (App (Test ast.Equal StrT)
                                [Ident («namespace».Short (implode (lit "v59"))), Lit (StrLit (implode (lit "Then")))])
                              (Mat
                                (App Opapp
                                  [Ident («namespace».Short (implode (lit "dest2"))),
                                    Ident («namespace».Short (implode (lit "v58")))])
                                [(Pcon (some («namespace».Short (implode (lit "Inl")))) [Pvar (implode (lit "v5"))],
                                    Con (some («namespace».Short (implode (lit "Inl"))))
                                      [App Opapp
                                          [App Opapp
                                              [Ident
                                                  («namespace».Long (implode (lit "String"))
                                                    («namespace».Short (implode (lit "strcat")))),
                                                Ident («namespace».Short (implode (lit "v57")))],
                                            Ident («namespace».Short (implode (lit "v5")))]]),
                                  (Pcon (some («namespace».Short (implode (lit "Inr")))) [Pvar (implode (lit "v10"))],
                                    Mat (Ident («namespace».Short (implode (lit "v10"))))
                                      [(Pcon none [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
                                          App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "bind"))),
                                                  App Opapp
                                                    [App Opapp
                                                        [Ident («namespace».Short (implode (lit "prefix_error"))),
                                                          Ident («namespace».Short (implode (lit "v57")))],
                                                      App Opapp
                                                        [Ident («namespace».Short (implode (lit "to_statement"))),
                                                          Ident («namespace».Short (implode (lit "v9")))]]],
                                              Fun (implode (lit "v7"))
                                                (App Opapp
                                                  [App Opapp
                                                      [Ident («namespace».Short (implode (lit "bind"))),
                                                        App Opapp
                                                          [App Opapp
                                                              [Ident («namespace».Short (implode (lit "prefix_error"))),
                                                                Ident («namespace».Short (implode (lit "v57")))],
                                                            App Opapp
                                                              [Ident («namespace».Short (implode (lit "to_statement"))),
                                                                Ident («namespace».Short (implode (lit "v8")))]]],
                                                    Fun (implode (lit "v6"))
                                                      (Con (some («namespace».Short (implode (lit "Inr"))))
                                                        [Con (some («namespace».Short (implode (lit "Then"))))
                                                            [Ident («namespace».Short (implode (lit "v7"))),
                                                              Ident («namespace».Short (implode (lit "v6")))]])])])])])
                              (If
                                (App (Test ast.Equal StrT)
                                  [Ident («namespace».Short (implode (lit "v59"))), Lit (StrLit (implode (lit "If")))])
                                (Mat
                                  (App Opapp
                                    [Ident («namespace».Short (implode (lit "dest3"))),
                                      Ident («namespace».Short (implode (lit "v58")))])
                                  [(Pcon (some («namespace».Short (implode (lit "Inl")))) [Pvar (implode (lit "v11"))],
                                      Con (some («namespace».Short (implode (lit "Inl"))))
                                        [App Opapp
                                            [App Opapp
                                                [Ident
                                                    («namespace».Long (implode (lit "String"))
                                                      («namespace».Short (implode (lit "strcat")))),
                                                  Ident («namespace».Short (implode (lit "v57")))],
                                              Ident («namespace».Short (implode (lit "v11")))]]),
                                    (Pcon (some («namespace».Short (implode (lit "Inr")))) [Pvar (implode (lit "v19"))],
                                      Mat (Ident («namespace».Short (implode (lit "v19"))))
                                        [(Pcon none [Pvar (implode (lit "v18")), Pvar (implode (lit "v17"))],
                                            Mat (Ident («namespace».Short (implode (lit "v17"))))
                                              [(Pcon none [Pvar (implode (lit "v16")), Pvar (implode (lit "v15"))],
                                                  App Opapp
                                                    [App Opapp
                                                        [Ident («namespace».Short (implode (lit "bind"))),
                                                          App Opapp
                                                            [App Opapp
                                                                [Ident
                                                                    («namespace».Short (implode (lit "prefix_error"))),
                                                                  Ident («namespace».Short (implode (lit "v57")))],
                                                              App Opapp
                                                                [Ident («namespace».Short (implode (lit "to_exp_1"))),
                                                                  Ident («namespace».Short (implode (lit "v18")))]]],
                                                      Fun (implode (lit "v14"))
                                                        (App Opapp
                                                          [App Opapp
                                                              [Ident («namespace».Short (implode (lit "bind"))),
                                                                App Opapp
                                                                  [App Opapp
                                                                      [Ident
                                                                          («namespace».Short
                                                                            (implode (lit "prefix_error"))),
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v57")))],
                                                                    App Opapp
                                                                      [Ident
                                                                          («namespace».Short
                                                                            (implode (lit "to_statement"))),
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v16")))]]],
                                                            Fun (implode (lit "v13"))
                                                              (App Opapp
                                                                [App Opapp
                                                                    [Ident («namespace».Short (implode (lit "bind"))),
                                                                      App Opapp
                                                                        [App Opapp
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "prefix_error"))),
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v57")))],
                                                                          App Opapp
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "to_statement"))),
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v15")))]]],
                                                                  Fun (implode (lit "v12"))
                                                                    (Con
                                                                      (some («namespace».Short (implode (lit "Inr"))))
                                                                      [Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "If"))))
                                                                          [Ident
                                                                              («namespace».Short (implode (lit "v14"))),
                                                                            Ident
                                                                              («namespace».Short (implode (lit "v13"))),
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v12")))]])])])])])])])
                                (If
                                  (App (Test ast.Equal StrT)
                                    [Ident («namespace».Short (implode (lit "v59"))),
                                      Lit (StrLit (implode (lit "Dec")))])
                                  (Mat
                                    (App Opapp
                                      [Ident («namespace».Short (implode (lit "dest2"))),
                                        Ident («namespace».Short (implode (lit "v58")))])
                                    [(Pcon (some («namespace».Short (implode (lit "Inl"))))
                                          [Pvar (implode (lit "v20"))],
                                        Con (some («namespace».Short (implode (lit "Inl"))))
                                          [App Opapp
                                              [App Opapp
                                                  [Ident
                                                      («namespace».Long (implode (lit "String"))
                                                        («namespace».Short (implode (lit "strcat")))),
                                                    Ident («namespace».Short (implode (lit "v57")))],
                                                Ident («namespace».Short (implode (lit "v20")))]]),
                                      (Pcon (some («namespace».Short (implode (lit "Inr"))))
                                          [Pvar (implode (lit "v25"))],
                                        Mat (Ident («namespace».Short (implode (lit "v25"))))
                                          [(Pcon none [Pvar (implode (lit "v24")), Pvar (implode (lit "v23"))],
                                              App Opapp
                                                [App Opapp
                                                    [Ident («namespace».Short (implode (lit "bind"))),
                                                      App Opapp
                                                        [App Opapp
                                                            [Ident («namespace».Short (implode (lit "prefix_error"))),
                                                              Ident («namespace».Short (implode (lit "v57")))],
                                                          App Opapp
                                                            [Ident
                                                                («namespace».Short
                                                                  (implode (lit "to_mlstring_type_tup"))),
                                                              Ident («namespace».Short (implode (lit "v24")))]]],
                                                  Fun (implode (lit "v22"))
                                                    (App Opapp
                                                      [App Opapp
                                                          [Ident («namespace».Short (implode (lit "bind"))),
                                                            App Opapp
                                                              [App Opapp
                                                                  [Ident
                                                                      («namespace».Short
                                                                        (implode (lit "prefix_error"))),
                                                                    Ident («namespace».Short (implode (lit "v57")))],
                                                                App Opapp
                                                                  [Ident
                                                                      («namespace».Short
                                                                        (implode (lit "to_statement"))),
                                                                    Ident («namespace».Short (implode (lit "v23")))]]],
                                                        Fun (implode (lit "v21"))
                                                          (Con (some («namespace».Short (implode (lit "Inr"))))
                                                            [Con (some («namespace».Short (implode (lit "Dec"))))
                                                                [Ident («namespace».Short (implode (lit "v22"))),
                                                                  Ident
                                                                    («namespace».Short (implode (lit "v21")))]])])])])])
                                  (If
                                    (App (Test ast.Equal StrT)
                                      [Ident («namespace».Short (implode (lit "v59"))),
                                        Lit (StrLit (implode (lit "Assign")))])
                                    (App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "bind"))),
                                            App Opapp
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "prefix_error"))),
                                                    Ident («namespace».Short (implode (lit "v57")))],
                                                App Opapp
                                                  [Ident («namespace».Short (implode (lit "dest1"))),
                                                    Ident («namespace».Short (implode (lit "v58")))]]],
                                        Fun (implode (lit "v27"))
                                          (App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "bind"))),
                                                  App Opapp
                                                    [App Opapp
                                                        [Ident («namespace».Short (implode (lit "prefix_error"))),
                                                          Ident («namespace».Short (implode (lit "v57")))],
                                                      App Opapp
                                                        [Ident
                                                            («namespace».Short
                                                              (implode (lit "to_lhs_rhs_exp_tup_list"))),
                                                          Ident («namespace».Short (implode (lit "v27")))]]],
                                              Fun (implode (lit "v26"))
                                                (Con (some («namespace».Short (implode (lit "Inr"))))
                                                  [Con (some («namespace».Short (implode (lit "Assign"))))
                                                      [Ident («namespace».Short (implode (lit "v26")))]])])])
                                    (If
                                      (App (Test ast.Equal StrT)
                                        [Ident («namespace».Short (implode (lit "v59"))),
                                          Lit (StrLit (implode (lit "While")))])
                                      (Mat
                                        (App Opapp
                                          [Ident («namespace».Short (implode (lit "dest5"))),
                                            Ident («namespace».Short (implode (lit "v58")))])
                                        [(Pcon (some («namespace».Short (implode (lit "Inl"))))
                                              [Pvar (implode (lit "v28"))],
                                            Con (some («namespace».Short (implode (lit "Inl"))))
                                              [App Opapp
                                                  [App Opapp
                                                      [Ident
                                                          («namespace».Long (implode (lit "String"))
                                                            («namespace».Short (implode (lit "strcat")))),
                                                        Ident («namespace».Short (implode (lit "v57")))],
                                                    Ident («namespace».Short (implode (lit "v28")))]]),
                                          (Pcon (some («namespace».Short (implode (lit "Inr"))))
                                              [Pvar (implode (lit "v42"))],
                                            Mat (Ident («namespace».Short (implode (lit "v42"))))
                                              [(Pcon none [Pvar (implode (lit "v41")), Pvar (implode (lit "v40"))],
                                                  Mat (Ident («namespace».Short (implode (lit "v40"))))
                                                    [(Pcon none
                                                          [Pvar (implode (lit "v39")), Pvar (implode (lit "v38"))],
                                                        Mat (Ident («namespace».Short (implode (lit "v38"))))
                                                          [(Pcon none
                                                                [Pvar (implode (lit "v37")),
                                                                  Pvar (implode (lit "v36"))],
                                                              Mat (Ident («namespace».Short (implode (lit "v36"))))
                                                                [(Pcon none
                                                                      [Pvar (implode (lit "v35")),
                                                                        Pvar (implode (lit "v34"))],
                                                                    App Opapp
                                                                      [App Opapp
                                                                          [Ident
                                                                              («namespace».Short
                                                                                (implode (lit "bind"))),
                                                                            App Opapp
                                                                              [App Opapp
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "prefix_error"))),
                                                                                    Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v57")))],
                                                                                App Opapp
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "to_exp_1"))),
                                                                                    Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v41")))]]],
                                                                        Fun (implode (lit "v33"))
                                                                          (App Opapp
                                                                            [App Opapp
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "bind"))),
                                                                                  App Opapp
                                                                                    [App Opapp
                                                                                        [Ident
                                                                                            («namespace».Short
                                                                                              (implode
                                                                                                (lit "prefix_error"))),
                                                                                          Ident
                                                                                            («namespace».Short
                                                                                              (implode (lit "v57")))],
                                                                                      App Opapp
                                                                                        [Ident
                                                                                            («namespace».Short
                                                                                              (implode
                                                                                                (lit "to_exp_list"))),
                                                                                          Ident
                                                                                            («namespace».Short
                                                                                              (implode (lit "v39")))]]],
                                                                              Fun (implode (lit "v32"))
                                                                                (App Opapp
                                                                                  [App Opapp
                                                                                      [Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "bind"))),
                                                                                        App Opapp
                                                                                          [App Opapp
                                                                                              [Ident
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit
                                                                                                        "prefix_error"))),
                                                                                                Ident
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "v57")))],
                                                                                            App Opapp
                                                                                              [Ident
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit
                                                                                                        "to_exp_list"))),
                                                                                                Ident
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "v37")))]]],
                                                                                    Fun (implode (lit "v31"))
                                                                                      (App Opapp
                                                                                        [App Opapp
                                                                                            [Ident
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "bind"))),
                                                                                              App Opapp
                                                                                                [App Opapp
                                                                                                    [Ident
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "prefix_error"))),
                                                                                                      Ident
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "v57")))],
                                                                                                  App Opapp
                                                                                                    [Ident
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "to_exp_list"))),
                                                                                                      Ident
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "v35")))]]],
                                                                                          Fun (implode (lit "v30"))
                                                                                            (App Opapp
                                                                                              [App Opapp
                                                                                                  [Ident
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit
                                                                                                            "bind"))),
                                                                                                    App Opapp
                                                                                                      [App Opapp
                                                                                                          [Ident
                                                                                                              («namespace».Short
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "prefix_error"))),
                                                                                                            Ident
                                                                                                              («namespace».Short
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "v57")))],
                                                                                                        App Opapp
                                                                                                          [Ident
                                                                                                              («namespace».Short
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "to_statement"))),
                                                                                                            Ident
                                                                                                              («namespace».Short
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "v34")))]]],
                                                                                                Fun
                                                                                                  (implode (lit "v29"))
                                                                                                  (Con
                                                                                                    (some
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit "Inr"))))
                                                                                                    [Con
                                                                                                        (some
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "While"))))
                                                                                                        [Ident
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "v33"))),
                                                                                                          Ident
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "v32"))),
                                                                                                          Ident
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "v31"))),
                                                                                                          Ident
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "v30"))),
                                                                                                          Ident
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "v29")))]])])])])])])])])])])])
                                      (If
                                        (App (Test ast.Equal StrT)
                                          [Ident («namespace».Short (implode (lit "v59"))),
                                            Lit (StrLit (implode (lit "Print")))])
                                        (App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "bind"))),
                                                App Opapp
                                                  [App Opapp
                                                      [Ident («namespace».Short (implode (lit "prefix_error"))),
                                                        Ident («namespace».Short (implode (lit "v57")))],
                                                    App Opapp
                                                      [Ident («namespace».Short (implode (lit "dest2"))),
                                                        Ident («namespace».Short (implode (lit "v58")))]]],
                                            Fun (implode (lit "v47"))
                                              (Mat (Ident («namespace».Short (implode (lit "v47"))))
                                                [(Pcon none [Pvar (implode (lit "v46")), Pvar (implode (lit "v45"))],
                                                    App Opapp
                                                      [App Opapp
                                                          [Ident («namespace».Short (implode (lit "bind"))),
                                                            App Opapp
                                                              [App Opapp
                                                                  [Ident
                                                                      («namespace».Short
                                                                        (implode (lit "prefix_error"))),
                                                                    Ident («namespace».Short (implode (lit "v57")))],
                                                                App Opapp
                                                                  [Ident («namespace».Short (implode (lit "to_exp_1"))),
                                                                    Ident («namespace».Short (implode (lit "v46")))]]],
                                                        Fun (implode (lit "v44"))
                                                          (App Opapp
                                                            [App Opapp
                                                                [Ident («namespace».Short (implode (lit "bind"))),
                                                                  App Opapp
                                                                    [App Opapp
                                                                        [Ident
                                                                            («namespace».Short
                                                                              (implode (lit "prefix_error"))),
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v57")))],
                                                                      App Opapp
                                                                        [Ident
                                                                            («namespace».Short
                                                                              (implode (lit "to_type"))),
                                                                          Ident
                                                                            («namespace».Short
                                                                              (implode (lit "v45")))]]],
                                                              Fun (implode (lit "v43"))
                                                                (Con (some («namespace».Short (implode (lit "Inr"))))
                                                                  [Con
                                                                      (some («namespace».Short (implode (lit "Print"))))
                                                                      [Ident («namespace».Short (implode (lit "v44"))),
                                                                        Ident
                                                                          («namespace».Short
                                                                            (implode (lit "v43")))]])])])])])
                                        (If
                                          (App (Test ast.Equal StrT)
                                            [Ident («namespace».Short (implode (lit "v59"))),
                                              Lit (StrLit (implode (lit "MetCall")))])
                                          (App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "bind"))),
                                                  App Opapp
                                                    [App Opapp
                                                        [Ident («namespace».Short (implode (lit "prefix_error"))),
                                                          Ident («namespace».Short (implode (lit "v57")))],
                                                      App Opapp
                                                        [Ident («namespace».Short (implode (lit "dest3"))),
                                                          Ident («namespace».Short (implode (lit "v58")))]]],
                                              Fun (implode (lit "v55"))
                                                (Mat (Ident («namespace».Short (implode (lit "v55"))))
                                                  [(Pcon none [Pvar (implode (lit "v54")), Pvar (implode (lit "v53"))],
                                                      Mat (Ident («namespace».Short (implode (lit "v53"))))
                                                        [(Pcon none
                                                              [Pvar (implode (lit "v52")), Pvar (implode (lit "v51"))],
                                                            App Opapp
                                                              [App Opapp
                                                                  [Ident («namespace».Short (implode (lit "bind"))),
                                                                    App Opapp
                                                                      [App Opapp
                                                                          [Ident
                                                                              («namespace».Short
                                                                                (implode (lit "prefix_error"))),
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v57")))],
                                                                        App Opapp
                                                                          [Ident
                                                                              («namespace».Short
                                                                                (implode (lit "to_lhs_exp_list"))),
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v54")))]]],
                                                                Fun (implode (lit "v50"))
                                                                  (App Opapp
                                                                    [App Opapp
                                                                        [Ident
                                                                            («namespace».Short (implode (lit "bind"))),
                                                                          App Opapp
                                                                            [App Opapp
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "prefix_error"))),
                                                                                  Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v57")))],
                                                                              App Opapp
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "to_mlstring"))),
                                                                                  Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v52")))]]],
                                                                      Fun (implode (lit "v49"))
                                                                        (App Opapp
                                                                          [App Opapp
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "bind"))),
                                                                                App Opapp
                                                                                  [App Opapp
                                                                                      [Ident
                                                                                          («namespace».Short
                                                                                            (implode
                                                                                              (lit "prefix_error"))),
                                                                                        Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "v57")))],
                                                                                    App Opapp
                                                                                      [Ident
                                                                                          («namespace».Short
                                                                                            (implode
                                                                                              (lit "to_exp_list"))),
                                                                                        Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "v51")))]]],
                                                                            Fun (implode (lit "v48"))
                                                                              (Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "Inr"))))
                                                                                [Con
                                                                                    (some
                                                                                      («namespace».Short
                                                                                        (implode (lit "Metcall"))))
                                                                                    [Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "v50"))),
                                                                                      Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "v49"))),
                                                                                      Ident
                                                                                        («namespace».Short
                                                                                          (implode
                                                                                            (lit "v48")))]])])])])])])])
                                          (If
                                            (App (Test ast.Equal StrT)
                                              [Ident («namespace».Short (implode (lit "v59"))),
                                                Lit (StrLit (implode (lit "Return")))])
                                            (App Opapp
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "bind"))),
                                                    App Opapp
                                                      [App Opapp
                                                          [Ident («namespace».Short (implode (lit "prefix_error"))),
                                                            Ident («namespace».Short (implode (lit "v57")))],
                                                        App Opapp
                                                          [Ident («namespace».Short (implode (lit "dest0"))),
                                                            Ident («namespace».Short (implode (lit "v58")))]]],
                                                Fun (implode (lit "v56"))
                                                  (Con (some («namespace».Short (implode (lit "Inr"))))
                                                    [Con (some («namespace».Short (implode (lit "Return")))) []])])
                                            (App Opapp
                                              [Ident («namespace».Short (implode (lit "bad_con"))),
                                                Ident («namespace».Short (implode (lit "v57")))]))))))))))))])]))]
    (implode (lit "to_statement"))

/- HOL4: sexp_to_dafnyProg_env_29 = write «to_statement» to_statement_v sexp_to_dafnyProg_env_28 -/
def sexp_to_dafnyProg_env_29 : sem_env v :=
  write (implode (lit "to_statement")) to_statement_v sexp_to_dafnyProg_env_28

/- HOL4: to_member_decl_v =
  Closure (merge_env sexp_to_dafnyProg_env_29 init_env) «v52»
    (Let (SOME «v51»)
       (App Opapp [App Opapp [Var (Short «extend_path»); Lit (StrLit «»)]; Lit (StrLit «to_member_decl»)])
       (App Opapp
          [App Opapp
             [Var (Short «bind»);
              App Opapp
                [App Opapp [Var (Short «prefix_error»); Var (Short «v51»)];
                 App Opapp [Var (Short «split_1»); Var (Short «v52»)]]];
           Fun «v50»
             (Mat (Var (Short «v50»))
                [(Pcon NONE [Pvar «v49»; Pvar «v48»],
                  Let (SOME «v47»)
                    (App Opapp [App Opapp [Var (Short «extend_path»); Var (Short «v51»)]; Var (Short «v49»)])
                    (If (App (Test Equal StrT) [Var (Short «v49»); Lit (StrLit «Method»)])
                       (App Opapp
                          [App Opapp
                             [Var (Short «bind»);
                              App Opapp
                                [App Opapp [Var (Short «prefix_error»); Var (Short «v47»)];
                                 App Opapp [Var (Short «dest9»); Var (Short «v48»)]]];
                           Fun «v26»
                             (Mat (Var (Short «v26»))
                                [(Pcon NONE [Pvar «v25»; Pvar «v24»],
                                  Mat (Var (Short «v24»))
                                    [(Pcon NONE [Pvar «v23»; Pvar «v22»],
                                      Mat (Var (Short «v22»))
                                        [(Pcon NONE [Pvar «v21»; Pvar «v20»],
                                          Mat (Var (Short «v20»))
                                            [(Pcon NONE [Pvar «v19»; Pvar «v18»],
                                              Mat (Var (Short «v18»))
                                                [(Pcon NONE [Pvar «v17»; Pvar «v16»],
                                                  Mat (Var (Short «v16»))
                                                    [(Pcon NONE [Pvar «v15»; Pvar «v14»],
                                                      Mat (Var (Short «v14»))
                                                        [(Pcon NONE [Pvar «v13»; Pvar «v12»],
                                                          Mat (Var (Short «v12»))
                                                            [(Pcon NONE [Pvar «v11»; Pvar «v10»],
                                                              App Opapp
                                                                [App Opapp
                                                                   [Var (Short «bind»);
                                                                    App Opapp
                                                                      [App Opapp
                                                                         [Var (Short «prefix_error»); Var (Short «v47»)];
                                                                       App Opapp
                                                                         [Var (Short «to_mlstring»); Var (Short «v25»)]]];
                                                                 Fun «v9»
                                                                   (App Opapp
                                                                      [App Opapp
                                                                         [Var (Short «bind»);
                                                                          App Opapp
                                                                            [App Opapp
                                                                               [Var (Short «prefix_error»);
                                                                                Var (Short «v47»)];
                                                                             App Opapp
                                                                               [Var (Short «to_mlstring_type_tup_lst»);
                                                                                Var (Short «v23»)]]];
                                                                       Fun «v8»
                                                                         (App Opapp
                                                                            [App Opapp
                                                                               [Var (Short «bind»);
                                                                                App Opapp
                                                                                  [App Opapp
                                                                                     [Var (Short «prefix_error»);
                                                                                      Var (Short «v47»)];
                                                                                   App Opapp
                                                                                     [Var (Short «to_exp_list»);
                                                                                      Var (Short «v21»)]]];
                                                                             Fun «v7»
                                                                               (App Opapp
                                                                                  [App Opapp
                                                                                     [Var (Short «bind»);
                                                                                      App Opapp
                                                                                        [App Opapp
                                                                                           [Var (Short «prefix_error»);
                                                                                            Var (Short «v47»)];
                                                                                         App Opapp
                                                                                           [Var (Short «to_exp_list»);
                                                                                            Var (Short «v19»)]]];
                                                                                   Fun «v6»
                                                                                     (App Opapp
                                                                                        [App Opapp
                                                                                           [Var (Short «bind»);
                                                                                            App Opapp
                                                                                              [App Opapp
                                                                                                 [Var
                                                                                                    (Short
                                                                                                       «prefix_error»);
                                                                                                  Var (Short «v47»)];
                                                                                               App Opapp
                                                                                                 [Var
                                                                                                    (Short «to_exp_list»);
                                                                                                  Var (Short «v17»)]]];
                                                                                         Fun «v5»
                                                                                           (App Opapp
                                                                                              [App Opapp
                                                                                                 [Var (Short «bind»);
                                                                                                  App Opapp
                                                                                                    [App Opapp
                                                                                                       [Var
                                                                                                          (Short
                                                                                                             «prefix_error»);
                                                                                                        Var
                                                                                                          (Short «v47»)];
                                                                                                     App Opapp
                                                                                                       [Var
                                                                                                          (Short
                                                                                                             «to_exp_list»);
                                                                                                        Var
                                                                                                          (Short «v15»)]]];
                                                                                               Fun «v4»
                                                                                                 (App Opapp
                                                                                                    [App Opapp
                                                                                                       [Var
                                                                                                          (Short «bind»);
                                                                                                        App Opapp
                                                                                                          [App Opapp
                                                                                                             [Var
                                                                                                                (Short
                                                                                                                   «prefix_error»);
                                                                                                              Var
                                                                                                                (Short
                                                                                                                   «v47»)];
                                                                                                           App Opapp
                                                                                                             [Var
                                                                                                                (Short
                                                                                                                   «to_mlstring_type_tup_lst»);
                                                                                                              Var
                                                                                                                (Short
                                                                                                                   «v13»)]]];
                                                                                                     Fun «v3»
                                                                                                       (App Opapp
                                                                                                          [App Opapp
                                                                                                             [Var
                                                                                                                (Short
                                                                                                                   «bind»);
                                                                                                              App Opapp
                                                                                                                [App
                                                                                                                   Opapp
                                                                                                                   [Var
                                                                                                                      (Short
                                                                                                                         «prefix_error»);
                                                                                                                    Var
                                                                                                                      (Short
                                                                                                                         «v47»)];
                                                                                                                 App
                                                                                                                   Opapp
                                                                                                                   [Var
                                                                                                                      (Short
                                                                                                                         «to_exp_list»);
                                                                                                                    Var
                                                                                                                      (Short
                                                                                                                         «v11»)]]];
                                                                                                           Fun «v2»
                                                                                                             (App Opapp
                                                                                                                [App
                                                                                                                   Opapp
                                                                                                                   [Var
                                                                                                                      (Short
                                                                                                                         «bind»);
                                                                                                                    App
                                                                                                                      Opapp
                                                                                                                      [App
                                                                                                                         Opapp
                                                                                                                         [Var
                                                                                                                            (Short
                                                                                                                               «prefix_error»);
                                                                                                                          Var
                                                                                                                            (Short
                                                                                                                               «v47»)];
                                                                                                                       App
                                                                                                                         Opapp
                                                                                                                         [Var
                                                                                                                            (Short
                                                                                                                               «to_statement»);
                                                                                                                          Var
                                                                                                                            (Short
                                                                                                                               «v10»)]]];
                                                                                                                 Fun
                                                                                                                   «v1»
                                                                                                                   (Con
                                                                                                                      (SOME
                                                                                                                         (Short
                                                                                                                            «Inr»))
                                                                                                                      [Con
                                                                                                                         (SOME
                                                                                                                            (Short
                                                                                                                               «Method»))
                                                                                                                         [Var
                                                                                                                            (Short
                                                                                                                               «v9»);
                                                                                                                          Var
                                                                                                                            (Short
                                                                                                                               «v8»);
                                                                                                                          Var
                                                                                                                            (Short
                                                                                                                               «v7»);
                                                                                                                          Var
                                                                                                                            (Short
                                                                                                                               «v6»);
                                                                                                                          Var
                                                                                                                            (Short
                                                                                                                               «v5»);
                                                                                                                          Var
                                                                                                                            (Short
                                                                                                                               «v4»);
                                                                                                                          Var
                                                                                                                            (Short
                                                                                                                               «v3»);
                                                                                                                          Var
                                                                                                                            (Short
                                                                                                                               «v2»);
                                                                                                                          Var
                                                                                                                            (Short
                                                                                                                               «v1»)]])])])])])])])])])])])])])])])])])])])
                       (If (App (Test Equal StrT) [Var (Short «v49»); Lit (StrLit «Function»)])
                          (App Opapp
                             [App Opapp
                                [Var (Short «bind»);
                                 App Opapp
                                   [App Opapp [Var (Short «prefix_error»); Var (Short «v47»)];
                                    App Opapp [Var (Short «dest7»); Var (Short «v48»)]]];
                              Fun «v46»
                                (Mat (Var (Short «v46»))
                                   [(Pcon NONE [Pvar «v45»; Pvar «v44»],
                                     Mat (Var (Short «v44»))
                                       [(Pcon NONE [Pvar «v43»; Pvar «v42»],
                                         Mat (Var (Short «v42»))
                                           [(Pcon NONE [Pvar «v41»; Pvar «v40»],
                                             Mat (Var (Short «v40»))
                                               [(Pcon NONE [Pvar «v39»; Pvar «v38»],
                                                 Mat (Var (Short «v38»))
                                                   [(Pcon NONE [Pvar «v37»; Pvar «v36»],
                                                     Mat (Var (Short «v36»))
                                                       [(Pcon NONE [Pvar «v35»; Pvar «v34»],
                                                         App Opapp
                                                           [App Opapp
                                                              [Var (Short «bind»);
                                                               App Opapp
                                                                 [App Opapp
                                                                    [Var (Short «prefix_error»); Var (Short «v47»)];
                                                                  App Opapp
                                                                    [Var (Short «to_mlstring»); Var (Short «v45»)]]];
                                                            Fun «v33»
                                                              (App Opapp
                                                                 [App Opapp
                                                                    [Var (Short «bind»);
                                                                     App Opapp
                                                                       [App Opapp
                                                                          [Var (Short «prefix_error»);
                                                                           Var (Short «v47»)];
                                                                        App Opapp
                                                                          [Var (Short «to_mlstring_type_tup_lst»);
                                                                           Var (Short «v43»)]]];
                                                                  Fun «v32»
                                                                    (App Opapp
                                                                       [App Opapp
                                                                          [Var (Short «bind»);
                                                                           App Opapp
                                                                             [App Opapp
                                                                                [Var (Short «prefix_error»);
                                                                                 Var (Short «v47»)];
                                                                              App Opapp
                                                                                [Var (Short «to_type»);
                                                                                 Var (Short «v41»)]]];
                                                                        Fun «v31»
                                                                          (App Opapp
                                                                             [App Opapp
                                                                                [Var (Short «bind»);
                                                                                 App Opapp
                                                                                   [App Opapp
                                                                                      [Var (Short «prefix_error»);
                                                                                       Var (Short «v47»)];
                                                                                    App Opapp
                                                                                      [Var (Short «to_exp_list»);
                                                                                       Var (Short «v39»)]]];
                                                                              Fun «v30»
                                                                                (App Opapp
                                                                                   [App Opapp
                                                                                      [Var (Short «bind»);
                                                                                       App Opapp
                                                                                         [App Opapp
                                                                                            [Var (Short «prefix_error»);
                                                                                             Var (Short «v47»)];
                                                                                          App Opapp
                                                                                            [Var (Short «to_exp_list»);
                                                                                             Var (Short «v37»)]]];
                                                                                    Fun «v29»
                                                                                      (App Opapp
                                                                                         [App Opapp
                                                                                            [Var (Short «bind»);
                                                                                             App Opapp
                                                                                               [App Opapp
                                                                                                  [Var
                                                                                                     (Short
                                                                                                        «prefix_error»);
                                                                                                   Var (Short «v47»)];
                                                                                                App Opapp
                                                                                                  [Var
                                                                                                     (Short
                                                                                                        «to_exp_list»);
                                                                                                   Var (Short «v35»)]]];
                                                                                          Fun «v28»
                                                                                            (App Opapp
                                                                                               [App Opapp
                                                                                                  [Var (Short «bind»);
                                                                                                   App Opapp
                                                                                                     [App Opapp
                                                                                                        [Var
                                                                                                           (Short
                                                                                                              «prefix_error»);
                                                                                                         Var
                                                                                                           (Short «v47»)];
                                                                                                      App Opapp
                                                                                                        [Var
                                                                                                           (Short
                                                                                                              «to_exp_1»);
                                                                                                         Var
                                                                                                           (Short «v34»)]]];
                                                                                                Fun «v27»
                                                                                                  (Con
                                                                                                     (SOME (Short «Inr»))
                                                                                                     [Con
                                                                                                        (SOME
                                                                                                           (Short
                                                                                                              «Function»))
                                                                                                        [Var
                                                                                                           (Short «v33»);
                                                                                                         Var
                                                                                                           (Short «v32»);
                                                                                                         Var
                                                                                                           (Short «v31»);
                                                                                                         Var
                                                                                                           (Short «v30»);
                                                                                                         Var
                                                                                                           (Short «v29»);
                                                                                                         Var
                                                                                                           (Short «v28»);
                                                                                                         Var
                                                                                                           (Short «v27»)]])])])])])])])])])])])])])])])
                          (App Opapp [Var (Short «bad_con»); Var (Short «v47»)]))))])])) -/
def to_member_decl_v : v :=
  Closure (merge_env sexp_to_dafnyProg_env_29 init_env) (implode (lit "v52"))
    (Let (some (implode (lit "v51")))
      (App Opapp
        [App Opapp [Ident («namespace».Short (implode (lit "extend_path"))), Lit (StrLit (implode []))],
          Lit (StrLit (implode (lit "to_member_decl")))])
      (App Opapp
        [App Opapp
            [Ident («namespace».Short (implode (lit "bind"))),
              App Opapp
                [App Opapp
                    [Ident («namespace».Short (implode (lit "prefix_error"))),
                      Ident («namespace».Short (implode (lit "v51")))],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "split_1"))),
                      Ident («namespace».Short (implode (lit "v52")))]]],
          Fun (implode (lit "v50"))
            (Mat (Ident («namespace».Short (implode (lit "v50"))))
              [(Pcon none [Pvar (implode (lit "v49")), Pvar (implode (lit "v48"))],
                  Let (some (implode (lit "v47")))
                    (App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "extend_path"))),
                            Ident («namespace».Short (implode (lit "v51")))],
                        Ident («namespace».Short (implode (lit "v49")))])
                    (If
                      (App (Test ast.Equal StrT)
                        [Ident («namespace».Short (implode (lit "v49"))), Lit (StrLit (implode (lit "Method")))])
                      (App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "bind"))),
                              App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "prefix_error"))),
                                      Ident («namespace».Short (implode (lit "v47")))],
                                  App Opapp
                                    [Ident («namespace».Short (implode (lit "dest9"))),
                                      Ident («namespace».Short (implode (lit "v48")))]]],
                          Fun (implode (lit "v26"))
                            (Mat (Ident («namespace».Short (implode (lit "v26"))))
                              [(Pcon none [Pvar (implode (lit "v25")), Pvar (implode (lit "v24"))],
                                  Mat (Ident («namespace».Short (implode (lit "v24"))))
                                    [(Pcon none [Pvar (implode (lit "v23")), Pvar (implode (lit "v22"))],
                                        Mat (Ident («namespace».Short (implode (lit "v22"))))
                                          [(Pcon none [Pvar (implode (lit "v21")), Pvar (implode (lit "v20"))],
                                              Mat (Ident («namespace».Short (implode (lit "v20"))))
                                                [(Pcon none [Pvar (implode (lit "v19")), Pvar (implode (lit "v18"))],
                                                    Mat (Ident («namespace».Short (implode (lit "v18"))))
                                                      [(Pcon none
                                                            [Pvar (implode (lit "v17")), Pvar (implode (lit "v16"))],
                                                          Mat (Ident («namespace».Short (implode (lit "v16"))))
                                                            [(Pcon none
                                                                  [Pvar (implode (lit "v15")),
                                                                    Pvar (implode (lit "v14"))],
                                                                Mat (Ident («namespace».Short (implode (lit "v14"))))
                                                                  [(Pcon none
                                                                        [Pvar (implode (lit "v13")),
                                                                          Pvar (implode (lit "v12"))],
                                                                      Mat
                                                                        (Ident
                                                                          («namespace».Short (implode (lit "v12"))))
                                                                        [(Pcon none
                                                                              [Pvar (implode (lit "v11")),
                                                                                Pvar (implode (lit "v10"))],
                                                                            App Opapp
                                                                              [App Opapp
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "bind"))),
                                                                                    App Opapp
                                                                                      [App Opapp
                                                                                          [Ident
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit
                                                                                                    "prefix_error"))),
                                                                                            Ident
                                                                                              («namespace».Short
                                                                                                (implode (lit "v47")))],
                                                                                        App Opapp
                                                                                          [Ident
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit "to_mlstring"))),
                                                                                            Ident
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit "v25")))]]],
                                                                                Fun (implode (lit "v9"))
                                                                                  (App Opapp
                                                                                    [App Opapp
                                                                                        [Ident
                                                                                            («namespace».Short
                                                                                              (implode (lit "bind"))),
                                                                                          App Opapp
                                                                                            [App Opapp
                                                                                                [Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit
                                                                                                          "prefix_error"))),
                                                                                                  Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "v47")))],
                                                                                              App Opapp
                                                                                                [Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit
                                                                                                          "to_mlstring_type_tup_lst"))),
                                                                                                  Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit
                                                                                                          "v23")))]]],
                                                                                      Fun (implode (lit "v8"))
                                                                                        (App Opapp
                                                                                          [App Opapp
                                                                                              [Ident
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "bind"))),
                                                                                                App Opapp
                                                                                                  [App Opapp
                                                                                                      [Ident
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "prefix_error"))),
                                                                                                        Ident
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "v47")))],
                                                                                                    App Opapp
                                                                                                      [Ident
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "to_exp_list"))),
                                                                                                        Ident
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "v21")))]]],
                                                                                            Fun (implode (lit "v7"))
                                                                                              (App Opapp
                                                                                                [App Opapp
                                                                                                    [Ident
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "bind"))),
                                                                                                      App Opapp
                                                                                                        [App Opapp
                                                                                                            [Ident
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "prefix_error"))),
                                                                                                              Ident
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "v47")))],
                                                                                                          App Opapp
                                                                                                            [Ident
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "to_exp_list"))),
                                                                                                              Ident
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "v19")))]]],
                                                                                                  Fun
                                                                                                    (implode (lit "v6"))
                                                                                                    (App Opapp
                                                                                                      [App Opapp
                                                                                                          [Ident
                                                                                                              («namespace».Short
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "bind"))),
                                                                                                            App Opapp
                                                                                                              [App Opapp
                                                                                                                  [Ident
                                                                                                                      («namespace».Short
                                                                                                                        (implode
                                                                                                                          (lit
                                                                                                                            "prefix_error"))),
                                                                                                                    Ident
                                                                                                                      («namespace».Short
                                                                                                                        (implode
                                                                                                                          (lit
                                                                                                                            "v47")))],
                                                                                                                App
                                                                                                                  Opapp
                                                                                                                  [Ident
                                                                                                                      («namespace».Short
                                                                                                                        (implode
                                                                                                                          (lit
                                                                                                                            "to_exp_list"))),
                                                                                                                    Ident
                                                                                                                      («namespace».Short
                                                                                                                        (implode
                                                                                                                          (lit
                                                                                                                            "v17")))]]],
                                                                                                        Fun
                                                                                                          (implode
                                                                                                            (lit "v5"))
                                                                                                          (App Opapp
                                                                                                            [App Opapp
                                                                                                                [Ident
                                                                                                                    («namespace».Short
                                                                                                                      (implode
                                                                                                                        (lit
                                                                                                                          "bind"))),
                                                                                                                  App
                                                                                                                    Opapp
                                                                                                                    [App
                                                                                                                        Opapp
                                                                                                                        [Ident
                                                                                                                            («namespace».Short
                                                                                                                              (implode
                                                                                                                                (lit
                                                                                                                                  "prefix_error"))),
                                                                                                                          Ident
                                                                                                                            («namespace».Short
                                                                                                                              (implode
                                                                                                                                (lit
                                                                                                                                  "v47")))],
                                                                                                                      App
                                                                                                                        Opapp
                                                                                                                        [Ident
                                                                                                                            («namespace».Short
                                                                                                                              (implode
                                                                                                                                (lit
                                                                                                                                  "to_exp_list"))),
                                                                                                                          Ident
                                                                                                                            («namespace».Short
                                                                                                                              (implode
                                                                                                                                (lit
                                                                                                                                  "v15")))]]],
                                                                                                              Fun
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "v4"))
                                                                                                                (App
                                                                                                                  Opapp
                                                                                                                  [App
                                                                                                                      Opapp
                                                                                                                      [Ident
                                                                                                                          («namespace».Short
                                                                                                                            (implode
                                                                                                                              (lit
                                                                                                                                "bind"))),
                                                                                                                        App
                                                                                                                          Opapp
                                                                                                                          [App
                                                                                                                              Opapp
                                                                                                                              [Ident
                                                                                                                                  («namespace».Short
                                                                                                                                    (implode
                                                                                                                                      (lit
                                                                                                                                        "prefix_error"))),
                                                                                                                                Ident
                                                                                                                                  («namespace».Short
                                                                                                                                    (implode
                                                                                                                                      (lit
                                                                                                                                        "v47")))],
                                                                                                                            App
                                                                                                                              Opapp
                                                                                                                              [Ident
                                                                                                                                  («namespace».Short
                                                                                                                                    (implode
                                                                                                                                      (lit
                                                                                                                                        "to_mlstring_type_tup_lst"))),
                                                                                                                                Ident
                                                                                                                                  («namespace».Short
                                                                                                                                    (implode
                                                                                                                                      (lit
                                                                                                                                        "v13")))]]],
                                                                                                                    Fun
                                                                                                                      (implode
                                                                                                                        (lit
                                                                                                                          "v3"))
                                                                                                                      (App
                                                                                                                        Opapp
                                                                                                                        [App
                                                                                                                            Opapp
                                                                                                                            [Ident
                                                                                                                                («namespace».Short
                                                                                                                                  (implode
                                                                                                                                    (lit
                                                                                                                                      "bind"))),
                                                                                                                              App
                                                                                                                                Opapp
                                                                                                                                [App
                                                                                                                                    Opapp
                                                                                                                                    [Ident
                                                                                                                                        («namespace».Short
                                                                                                                                          (implode
                                                                                                                                            (lit
                                                                                                                                              "prefix_error"))),
                                                                                                                                      Ident
                                                                                                                                        («namespace».Short
                                                                                                                                          (implode
                                                                                                                                            (lit
                                                                                                                                              "v47")))],
                                                                                                                                  App
                                                                                                                                    Opapp
                                                                                                                                    [Ident
                                                                                                                                        («namespace».Short
                                                                                                                                          (implode
                                                                                                                                            (lit
                                                                                                                                              "to_exp_list"))),
                                                                                                                                      Ident
                                                                                                                                        («namespace».Short
                                                                                                                                          (implode
                                                                                                                                            (lit
                                                                                                                                              "v11")))]]],
                                                                                                                          Fun
                                                                                                                            (implode
                                                                                                                              (lit
                                                                                                                                "v2"))
                                                                                                                            (App
                                                                                                                              Opapp
                                                                                                                              [App
                                                                                                                                  Opapp
                                                                                                                                  [Ident
                                                                                                                                      («namespace».Short
                                                                                                                                        (implode
                                                                                                                                          (lit
                                                                                                                                            "bind"))),
                                                                                                                                    App
                                                                                                                                      Opapp
                                                                                                                                      [App
                                                                                                                                          Opapp
                                                                                                                                          [Ident
                                                                                                                                              («namespace».Short
                                                                                                                                                (implode
                                                                                                                                                  (lit
                                                                                                                                                    "prefix_error"))),
                                                                                                                                            Ident
                                                                                                                                              («namespace».Short
                                                                                                                                                (implode
                                                                                                                                                  (lit
                                                                                                                                                    "v47")))],
                                                                                                                                        App
                                                                                                                                          Opapp
                                                                                                                                          [Ident
                                                                                                                                              («namespace».Short
                                                                                                                                                (implode
                                                                                                                                                  (lit
                                                                                                                                                    "to_statement"))),
                                                                                                                                            Ident
                                                                                                                                              («namespace».Short
                                                                                                                                                (implode
                                                                                                                                                  (lit
                                                                                                                                                    "v10")))]]],
                                                                                                                                Fun
                                                                                                                                  (implode
                                                                                                                                    (lit
                                                                                                                                      "v1"))
                                                                                                                                  (Con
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
                                                                                                                                                "Method"))))
                                                                                                                                        [Ident
                                                                                                                                            («namespace».Short
                                                                                                                                              (implode
                                                                                                                                                (lit
                                                                                                                                                  "v9"))),
                                                                                                                                          Ident
                                                                                                                                            («namespace».Short
                                                                                                                                              (implode
                                                                                                                                                (lit
                                                                                                                                                  "v8"))),
                                                                                                                                          Ident
                                                                                                                                            («namespace».Short
                                                                                                                                              (implode
                                                                                                                                                (lit
                                                                                                                                                  "v7"))),
                                                                                                                                          Ident
                                                                                                                                            («namespace».Short
                                                                                                                                              (implode
                                                                                                                                                (lit
                                                                                                                                                  "v6"))),
                                                                                                                                          Ident
                                                                                                                                            («namespace».Short
                                                                                                                                              (implode
                                                                                                                                                (lit
                                                                                                                                                  "v5"))),
                                                                                                                                          Ident
                                                                                                                                            («namespace».Short
                                                                                                                                              (implode
                                                                                                                                                (lit
                                                                                                                                                  "v4"))),
                                                                                                                                          Ident
                                                                                                                                            («namespace».Short
                                                                                                                                              (implode
                                                                                                                                                (lit
                                                                                                                                                  "v3"))),
                                                                                                                                          Ident
                                                                                                                                            («namespace».Short
                                                                                                                                              (implode
                                                                                                                                                (lit
                                                                                                                                                  "v2"))),
                                                                                                                                          Ident
                                                                                                                                            («namespace».Short
                                                                                                                                              (implode
                                                                                                                                                (lit
                                                                                                                                                  "v1")))]])])])])])])])])])])])])])])])])])])])
                      (If
                        (App (Test ast.Equal StrT)
                          [Ident («namespace».Short (implode (lit "v49"))), Lit (StrLit (implode (lit "Function")))])
                        (App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "bind"))),
                                App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "prefix_error"))),
                                        Ident («namespace».Short (implode (lit "v47")))],
                                    App Opapp
                                      [Ident («namespace».Short (implode (lit "dest7"))),
                                        Ident («namespace».Short (implode (lit "v48")))]]],
                            Fun (implode (lit "v46"))
                              (Mat (Ident («namespace».Short (implode (lit "v46"))))
                                [(Pcon none [Pvar (implode (lit "v45")), Pvar (implode (lit "v44"))],
                                    Mat (Ident («namespace».Short (implode (lit "v44"))))
                                      [(Pcon none [Pvar (implode (lit "v43")), Pvar (implode (lit "v42"))],
                                          Mat (Ident («namespace».Short (implode (lit "v42"))))
                                            [(Pcon none [Pvar (implode (lit "v41")), Pvar (implode (lit "v40"))],
                                                Mat (Ident («namespace».Short (implode (lit "v40"))))
                                                  [(Pcon none [Pvar (implode (lit "v39")), Pvar (implode (lit "v38"))],
                                                      Mat (Ident («namespace».Short (implode (lit "v38"))))
                                                        [(Pcon none
                                                              [Pvar (implode (lit "v37")), Pvar (implode (lit "v36"))],
                                                            Mat (Ident («namespace».Short (implode (lit "v36"))))
                                                              [(Pcon none
                                                                    [Pvar (implode (lit "v35")),
                                                                      Pvar (implode (lit "v34"))],
                                                                  App Opapp
                                                                    [App Opapp
                                                                        [Ident
                                                                            («namespace».Short (implode (lit "bind"))),
                                                                          App Opapp
                                                                            [App Opapp
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "prefix_error"))),
                                                                                  Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v47")))],
                                                                              App Opapp
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "to_mlstring"))),
                                                                                  Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v45")))]]],
                                                                      Fun (implode (lit "v33"))
                                                                        (App Opapp
                                                                          [App Opapp
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "bind"))),
                                                                                App Opapp
                                                                                  [App Opapp
                                                                                      [Ident
                                                                                          («namespace».Short
                                                                                            (implode
                                                                                              (lit "prefix_error"))),
                                                                                        Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "v47")))],
                                                                                    App Opapp
                                                                                      [Ident
                                                                                          («namespace».Short
                                                                                            (implode
                                                                                              (lit
                                                                                                "to_mlstring_type_tup_lst"))),
                                                                                        Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "v43")))]]],
                                                                            Fun (implode (lit "v32"))
                                                                              (App Opapp
                                                                                [App Opapp
                                                                                    [Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "bind"))),
                                                                                      App Opapp
                                                                                        [App Opapp
                                                                                            [Ident
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit
                                                                                                      "prefix_error"))),
                                                                                              Ident
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "v47")))],
                                                                                          App Opapp
                                                                                            [Ident
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "to_type"))),
                                                                                              Ident
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "v41")))]]],
                                                                                  Fun (implode (lit "v31"))
                                                                                    (App Opapp
                                                                                      [App Opapp
                                                                                          [Ident
                                                                                              («namespace».Short
                                                                                                (implode (lit "bind"))),
                                                                                            App Opapp
                                                                                              [App Opapp
                                                                                                  [Ident
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit
                                                                                                            "prefix_error"))),
                                                                                                    Ident
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit
                                                                                                            "v47")))],
                                                                                                App Opapp
                                                                                                  [Ident
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit
                                                                                                            "to_exp_list"))),
                                                                                                    Ident
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit
                                                                                                            "v39")))]]],
                                                                                        Fun (implode (lit "v30"))
                                                                                          (App Opapp
                                                                                            [App Opapp
                                                                                                [Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "bind"))),
                                                                                                  App Opapp
                                                                                                    [App Opapp
                                                                                                        [Ident
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "prefix_error"))),
                                                                                                          Ident
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "v47")))],
                                                                                                      App Opapp
                                                                                                        [Ident
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "to_exp_list"))),
                                                                                                          Ident
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "v37")))]]],
                                                                                              Fun (implode (lit "v29"))
                                                                                                (App Opapp
                                                                                                  [App Opapp
                                                                                                      [Ident
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "bind"))),
                                                                                                        App Opapp
                                                                                                          [App Opapp
                                                                                                              [Ident
                                                                                                                  («namespace».Short
                                                                                                                    (implode
                                                                                                                      (lit
                                                                                                                        "prefix_error"))),
                                                                                                                Ident
                                                                                                                  («namespace».Short
                                                                                                                    (implode
                                                                                                                      (lit
                                                                                                                        "v47")))],
                                                                                                            App Opapp
                                                                                                              [Ident
                                                                                                                  («namespace».Short
                                                                                                                    (implode
                                                                                                                      (lit
                                                                                                                        "to_exp_list"))),
                                                                                                                Ident
                                                                                                                  («namespace».Short
                                                                                                                    (implode
                                                                                                                      (lit
                                                                                                                        "v35")))]]],
                                                                                                    Fun
                                                                                                      (implode
                                                                                                        (lit "v28"))
                                                                                                      (App Opapp
                                                                                                        [App Opapp
                                                                                                            [Ident
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "bind"))),
                                                                                                              App Opapp
                                                                                                                [App
                                                                                                                    Opapp
                                                                                                                    [Ident
                                                                                                                        («namespace».Short
                                                                                                                          (implode
                                                                                                                            (lit
                                                                                                                              "prefix_error"))),
                                                                                                                      Ident
                                                                                                                        («namespace».Short
                                                                                                                          (implode
                                                                                                                            (lit
                                                                                                                              "v47")))],
                                                                                                                  App
                                                                                                                    Opapp
                                                                                                                    [Ident
                                                                                                                        («namespace».Short
                                                                                                                          (implode
                                                                                                                            (lit
                                                                                                                              "to_exp_1"))),
                                                                                                                      Ident
                                                                                                                        («namespace».Short
                                                                                                                          (implode
                                                                                                                            (lit
                                                                                                                              "v34")))]]],
                                                                                                          Fun
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "v27"))
                                                                                                            (Con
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
                                                                                                                          "Function"))))
                                                                                                                  [Ident
                                                                                                                      («namespace».Short
                                                                                                                        (implode
                                                                                                                          (lit
                                                                                                                            "v33"))),
                                                                                                                    Ident
                                                                                                                      («namespace».Short
                                                                                                                        (implode
                                                                                                                          (lit
                                                                                                                            "v32"))),
                                                                                                                    Ident
                                                                                                                      («namespace».Short
                                                                                                                        (implode
                                                                                                                          (lit
                                                                                                                            "v31"))),
                                                                                                                    Ident
                                                                                                                      («namespace».Short
                                                                                                                        (implode
                                                                                                                          (lit
                                                                                                                            "v30"))),
                                                                                                                    Ident
                                                                                                                      («namespace».Short
                                                                                                                        (implode
                                                                                                                          (lit
                                                                                                                            "v29"))),
                                                                                                                    Ident
                                                                                                                      («namespace».Short
                                                                                                                        (implode
                                                                                                                          (lit
                                                                                                                            "v28"))),
                                                                                                                    Ident
                                                                                                                      («namespace».Short
                                                                                                                        (implode
                                                                                                                          (lit
                                                                                                                            "v27")))]])])])])])])])])])])])])])])])
                        (App Opapp
                          [Ident («namespace».Short (implode (lit "bad_con"))),
                            Ident («namespace».Short (implode (lit "v47")))]))))])]))

/- HOL4: sexp_to_dafnyProg_env_30 = write «to_member_decl» to_member_decl_v sexp_to_dafnyProg_env_29 -/
def sexp_to_dafnyProg_env_30 : sem_env v :=
  write (implode (lit "to_member_decl")) to_member_decl_v sexp_to_dafnyProg_env_29

/- HOL4: to_program_v =
  Closure (merge_env sexp_to_dafnyProg_env_30 init_env) «v9»
    (Let (SOME «v8») (App Opapp [App Opapp [Var (Short «extend_path»); Lit (StrLit «»)]; Lit (StrLit «to_program»)])
       (App Opapp
          [App Opapp
             [Var (Short «bind»);
              App Opapp
                [App Opapp [Var (Short «prefix_error»); Var (Short «v8»)];
                 App Opapp [Var (Short «split_1»); Var (Short «v9»)]]];
           Fun «v7»
             (Mat (Var (Short «v7»))
                [(Pcon NONE [Pvar «v6»; Pvar «v5»],
                  Let (SOME «v4»)
                    (App Opapp [App Opapp [Var (Short «extend_path»); Var (Short «v8»)]; Var (Short «v6»)])
                    (If (App (Test Equal StrT) [Var (Short «v6»); Lit (StrLit «Program»)])
                       (App Opapp
                          [App Opapp
                             [Var (Short «bind»);
                              App Opapp
                                [App Opapp [Var (Short «prefix_error»); Var (Short «v4»)];
                                 App Opapp [Var (Short «dest1»); Var (Short «v5»)]]];
                           Fun «v3»
                             (App Opapp
                                [App Opapp
                                   [Var (Short «bind»);
                                    App Opapp
                                      [App Opapp [Var (Short «prefix_error»); Var (Short «v4»)];
                                       App Opapp [Var (Short «dest_expr_1»); Var (Short «v3»)]]];
                                 Fun «v2»
                                   (App Opapp
                                      [App Opapp
                                         [Var (Short «bind»);
                                          App Opapp
                                            [App Opapp [Var (Short «prefix_error»); Var (Short «v4»)];
                                             App Opapp
                                               [App Opapp [Var (Short «result_mmap»); Var (Short «to_member_decl»)];
                                                Var (Short «v2»)]]];
                                       Fun «v1»
                                         (Con (SOME (Short «Inr»)) [Con (SOME (Short «Program»)) [Var (Short «v1»)]])])])])
                       (App Opapp [Var (Short «bad_con»); Var (Short «v4»)])))])])) -/
def to_program_v : v :=
  Closure (merge_env sexp_to_dafnyProg_env_30 init_env) (implode (lit "v9"))
    (Let (some (implode (lit "v8")))
      (App Opapp
        [App Opapp [Ident («namespace».Short (implode (lit "extend_path"))), Lit (StrLit (implode []))],
          Lit (StrLit (implode (lit "to_program")))])
      (App Opapp
        [App Opapp
            [Ident («namespace».Short (implode (lit "bind"))),
              App Opapp
                [App Opapp
                    [Ident («namespace».Short (implode (lit "prefix_error"))),
                      Ident («namespace».Short (implode (lit "v8")))],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "split_1"))),
                      Ident («namespace».Short (implode (lit "v9")))]]],
          Fun (implode (lit "v7"))
            (Mat (Ident («namespace».Short (implode (lit "v7"))))
              [(Pcon none [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                  Let (some (implode (lit "v4")))
                    (App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "extend_path"))),
                            Ident («namespace».Short (implode (lit "v8")))],
                        Ident («namespace».Short (implode (lit "v6")))])
                    (If
                      (App (Test ast.Equal StrT)
                        [Ident («namespace».Short (implode (lit "v6"))), Lit (StrLit (implode (lit "Program")))])
                      (App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "bind"))),
                              App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "prefix_error"))),
                                      Ident («namespace».Short (implode (lit "v4")))],
                                  App Opapp
                                    [Ident («namespace».Short (implode (lit "dest1"))),
                                      Ident («namespace».Short (implode (lit "v5")))]]],
                          Fun (implode (lit "v3"))
                            (App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "bind"))),
                                    App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "prefix_error"))),
                                            Ident («namespace».Short (implode (lit "v4")))],
                                        App Opapp
                                          [Ident («namespace».Short (implode (lit "dest_expr_1"))),
                                            Ident («namespace».Short (implode (lit "v3")))]]],
                                Fun (implode (lit "v2"))
                                  (App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "bind"))),
                                          App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "prefix_error"))),
                                                  Ident («namespace».Short (implode (lit "v4")))],
                                              App Opapp
                                                [App Opapp
                                                    [Ident («namespace».Short (implode (lit "result_mmap"))),
                                                      Ident («namespace».Short (implode (lit "to_member_decl")))],
                                                  Ident («namespace».Short (implode (lit "v2")))]]],
                                      Fun (implode (lit "v1"))
                                        (Con (some («namespace».Short (implode (lit "Inr"))))
                                          [Con (some («namespace».Short (implode (lit "Program"))))
                                              [Ident («namespace».Short (implode (lit "v1")))]])])])])
                      (App Opapp
                        [Ident («namespace».Short (implode (lit "bad_con"))),
                          Ident («namespace».Short (implode (lit "v4")))])))])]))

/- HOL4: sexp_to_dafnyProg_env_31 = write «to_program» to_program_v sexp_to_dafnyProg_env_30 -/
def sexp_to_dafnyProg_env_31 : sem_env v :=
  write (implode (lit "to_program")) to_program_v sexp_to_dafnyProg_env_30

end sexp_to_dafnyProg
