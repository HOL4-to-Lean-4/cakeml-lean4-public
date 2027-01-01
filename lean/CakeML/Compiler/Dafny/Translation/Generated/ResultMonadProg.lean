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
import CakeML.Compiler.Dafny.Translation.Generated.DafnyAstProg
noncomputable section
open Classical
set_option linter.unusedVariables false

namespace result_monadProg
open HOL
open ast (App Con Fun Ident Lit Mat Opapp Pcon Pvar StrLit Strcat exp op pat)
open dafny_astProg (dafny_astProg_env_8)
open ml_prog (init_env merge_env write)
open mlstring (implode mlstring)
open semanticPrimitives (Closure Recclosure sem_env v)

/- HOL4: bind_v =
  Closure (merge_env dafny_astProg_env_8 init_env) «v4»
    (Fun «v3»
       (Mat (Var (Short «v4»))
          [(Pcon (SOME (Short «Inl»)) [Pvar «v1»],Con (SOME (Short «Inl»)) [Var (Short «v1»)]);
           (Pcon (SOME (Short «Inr»)) [Pvar «v2»],App Opapp [Var (Short «v3»); Var (Short «v2»)])])) -/
def bind_v : v :=
  Closure (merge_env dafny_astProg_env_8 init_env) (implode (lit "v4"))
    (Fun (implode (lit "v3"))
      (Mat (Ident («namespace».Short (implode (lit "v4"))))
        [(Pcon (some («namespace».Short (implode (lit "Inl")))) [Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Inl")))) [Ident («namespace».Short (implode (lit "v1")))]),
          (Pcon (some («namespace».Short (implode (lit "Inr")))) [Pvar (implode (lit "v2"))],
            App Opapp
              [Ident («namespace».Short (implode (lit "v3"))), Ident («namespace».Short (implode (lit "v2")))])]))

/- HOL4: result_monadProg_env = write «bind» bind_v dafny_astProg_env_8 -/
def result_monadProg_env : sem_env v := write (implode (lit "bind")) bind_v dafny_astProg_env_8

/- HOL4: result_mmap_v =
  Recclosure (merge_env result_monadProg_env init_env)
    [(«result_mmap»,«v5»,
      Fun «v6»
        (Mat (Var (Short «v6»))
           [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «Inr»)) [Con (SOME (Short «[]»)) []]);
            (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
             App Opapp
               [App Opapp [Var (Short «bind»); App Opapp [Var (Short «v5»); Var (Short «v4»)]];
                Fun «v2»
                  (App Opapp
                     [App Opapp
                        [Var (Short «bind»);
                         App Opapp [App Opapp [Var (Short «result_mmap»); Var (Short «v5»)]; Var (Short «v3»)]];
                      Fun «v1» (Con (SOME (Short «Inr»)) [Con (SOME (Short «::»)) [Var (Short «v2»); Var (Short «v1»)]])])])]))]
    «result_mmap» -/
def result_mmap_v : v :=
  Recclosure (merge_env result_monadProg_env init_env)
    [(implode (lit "result_mmap"), implode (lit "v5"),
        Fun (implode (lit "v6"))
          (Mat (Ident («namespace».Short (implode (lit "v6"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                Con (some («namespace».Short (implode (lit "Inr"))))
                  [Con (some («namespace».Short (implode (lit "[]")))) []]),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "bind"))),
                        App Opapp
                          [Ident («namespace».Short (implode (lit "v5"))),
                            Ident («namespace».Short (implode (lit "v4")))]],
                    Fun (implode (lit "v2"))
                      (App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "bind"))),
                              App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "result_mmap"))),
                                      Ident («namespace».Short (implode (lit "v5")))],
                                  Ident («namespace».Short (implode (lit "v3")))]],
                          Fun (implode (lit "v1"))
                            (Con (some («namespace».Short (implode (lit "Inr"))))
                              [Con (some («namespace».Short (implode (lit "::"))))
                                  [Ident («namespace».Short (implode (lit "v2"))),
                                    Ident («namespace».Short (implode (lit "v1")))]])])])]))]
    (implode (lit "result_mmap"))

/- HOL4: result_monadProg_env_0 = write «result_mmap» result_mmap_v result_monadProg_env -/
def result_monadProg_env_0 : sem_env v :=
  write (implode (lit "result_mmap")) result_mmap_v result_monadProg_env

/- HOL4: result_mmap2_v =
  Recclosure (merge_env result_monadProg_env_0 init_env)
    [(«result_mmap2»,«v11»,
      Fun «v12»
        (Fun «v13»
           (Mat (Tuple [Var (Short «v12»); Var (Short «v13»)])
              [(Pcon NONE [Pvar «v10»; Pvar «v9»],
                Mat (Var (Short «v10»))
                  [(Pcon (SOME (Short «[]»)) [],
                    Mat (Var (Short «v9»))
                      [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «Inr»)) [Con (SOME (Short «[]»)) []]);
                       (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
                        Con (SOME (Short «Inl»)) [Lit (StrLit «result_mmap2: Lists of different size»)])]);
                   (Pcon (SOME (Short «::»)) [Pvar «v8»; Pvar «v7»],
                    Mat (Var (Short «v9»))
                      [(Pcon (SOME (Short «[]»)) [],
                        Con (SOME (Short «Inl»)) [Lit (StrLit «result_mmap2: Lists of different size»)]);
                       (Pcon (SOME (Short «::»)) [Pvar «v6»; Pvar «v5»],
                        App Opapp
                          [App Opapp
                             [Var (Short «bind»);
                              App Opapp [App Opapp [Var (Short «v11»); Var (Short «v8»)]; Var (Short «v6»)]];
                           Fun «v4»
                             (App Opapp
                                [App Opapp
                                   [Var (Short «bind»);
                                    App Opapp
                                      [App Opapp
                                         [App Opapp [Var (Short «result_mmap2»); Var (Short «v11»)]; Var (Short «v7»)];
                                       Var (Short «v5»)]];
                                 Fun «v3»
                                   (Con (SOME (Short «Inr»))
                                      [Con (SOME (Short «::»)) [Var (Short «v4»); Var (Short «v3»)]])])])])])])))]
    «result_mmap2» -/
def result_mmap2_v : v :=
  Recclosure (merge_env result_monadProg_env_0 init_env)
    [(implode (lit "result_mmap2"), implode (lit "v11"),
        Fun (implode (lit "v12"))
          (Fun (implode (lit "v13"))
            (Mat
              (Con none
                [Ident («namespace».Short (implode (lit "v12"))), Ident («namespace».Short (implode (lit "v13")))])
              [(Pcon none [Pvar (implode (lit "v10")), Pvar (implode (lit "v9"))],
                  Mat (Ident («namespace».Short (implode (lit "v10"))))
                    [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                        Mat (Ident («namespace».Short (implode (lit "v9"))))
                          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                              Con (some («namespace».Short (implode (lit "Inr"))))
                                [Con (some («namespace».Short (implode (lit "[]")))) []]),
                            (Pcon (some («namespace».Short (implode (lit "::"))))
                                [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                              Con (some («namespace».Short (implode (lit "Inl"))))
                                [Lit (StrLit (implode (lit "result_mmap2: Lists of different size")))])]),
                      (Pcon (some («namespace».Short (implode (lit "::"))))
                          [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
                        Mat (Ident («namespace».Short (implode (lit "v9"))))
                          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                              Con (some («namespace».Short (implode (lit "Inl"))))
                                [Lit (StrLit (implode (lit "result_mmap2: Lists of different size")))]),
                            (Pcon (some («namespace».Short (implode (lit "::"))))
                                [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                              App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "bind"))),
                                      App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "v11"))),
                                              Ident («namespace».Short (implode (lit "v8")))],
                                          Ident («namespace».Short (implode (lit "v6")))]],
                                  Fun (implode (lit "v4"))
                                    (App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "bind"))),
                                            App Opapp
                                              [App Opapp
                                                  [App Opapp
                                                      [Ident («namespace».Short (implode (lit "result_mmap2"))),
                                                        Ident («namespace».Short (implode (lit "v11")))],
                                                    Ident («namespace».Short (implode (lit "v7")))],
                                                Ident («namespace».Short (implode (lit "v5")))]],
                                        Fun (implode (lit "v3"))
                                          (Con (some («namespace».Short (implode (lit "Inr"))))
                                            [Con (some («namespace».Short (implode (lit "::"))))
                                                [Ident («namespace».Short (implode (lit "v4"))),
                                                  Ident («namespace».Short (implode (lit "v3")))]])])])])])])))]
    (implode (lit "result_mmap2"))

/- HOL4: result_monadProg_env_1 = write «result_mmap2» result_mmap2_v result_monadProg_env_0 -/
def result_monadProg_env_1 : sem_env v :=
  write (implode (lit "result_mmap2")) result_mmap2_v result_monadProg_env_0

/- HOL4: prefix_error_v =
  Closure (merge_env result_monadProg_env_1 init_env) «v4»
    (Fun «v3»
       (Mat (Var (Short «v3»))
          [(Pcon (SOME (Short «Inl»)) [Pvar «v1»],
            Con (SOME (Short «Inl»))
              [App Opapp [App Opapp [Var (Long «String» (Short «strcat»)); Var (Short «v4»)]; Var (Short «v1»)]]);
           (Pcon (SOME (Short «Inr»)) [Pvar «v2»],Con (SOME (Short «Inr»)) [Var (Short «v2»)])])) -/
def prefix_error_v : v :=
  Closure (merge_env result_monadProg_env_1 init_env) (implode (lit "v4"))
    (Fun (implode (lit "v3"))
      (Mat (Ident («namespace».Short (implode (lit "v3"))))
        [(Pcon (some («namespace».Short (implode (lit "Inl")))) [Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Inl"))))
              [App Opapp
                  [App Opapp
                      [Ident («namespace».Long (implode (lit "String")) («namespace».Short (implode (lit "strcat")))),
                        Ident («namespace».Short (implode (lit "v4")))],
                    Ident («namespace».Short (implode (lit "v1")))]]),
          (Pcon (some («namespace».Short (implode (lit "Inr")))) [Pvar (implode (lit "v2"))],
            Con (some («namespace».Short (implode (lit "Inr")))) [Ident («namespace».Short (implode (lit "v2")))])]))

/- HOL4: result_monadProg_env_2 = write «prefix_error» prefix_error_v result_monadProg_env_1 -/
def result_monadProg_env_2 : sem_env v :=
  write (implode (lit "prefix_error")) prefix_error_v result_monadProg_env_1

/- HOL4: extend_path_v =
  Closure (merge_env result_monadProg_env_2 init_env) «v1»
    (Fun «v2»
       (App Strcat
          [Con (SOME (Short «::»))
             [Var (Short «v1»);
              Con (SOME (Short «::»))
                [Var (Short «v2»); Con (SOME (Short «::»)) [Lit (StrLit «:»); Con (SOME (Short «[]»)) []]]]])) -/
def extend_path_v : v :=
  Closure (merge_env result_monadProg_env_2 init_env) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (App Strcat
        [Con (some («namespace».Short (implode (lit "::"))))
            [Ident («namespace».Short (implode (lit "v1"))),
              Con (some («namespace».Short (implode (lit "::"))))
                [Ident («namespace».Short (implode (lit "v2"))),
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Lit (StrLit (implode (lit ":"))), Con (some («namespace».Short (implode (lit "[]")))) []]]]]))

/- HOL4: result_monadProg_env_3 = write «extend_path» extend_path_v result_monadProg_env_2 -/
def result_monadProg_env_3 : sem_env v :=
  write (implode (lit "extend_path")) extend_path_v result_monadProg_env_2

end result_monadProg
