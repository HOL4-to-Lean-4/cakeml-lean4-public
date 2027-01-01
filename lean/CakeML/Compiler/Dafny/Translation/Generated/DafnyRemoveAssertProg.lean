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
import CakeML.Compiler.Dafny.Translation.Generated.DafnyFreshenProg
noncomputable section
open Classical
set_option linter.unusedVariables false

namespace dafny_remove_assertProg
open HOL
open ast (App Con Ident Mat Opapp Pcon Pvar exp op pat)
open dafny_freshenProg (dafny_freshenProg_env_9)
open ml_prog (init_env merge_env write)
open mlstring (implode mlstring)
open semanticPrimitives (Closure Recclosure sem_env v)

/- HOL4: remove_assert_stmt_v =
  Recclosure (merge_env dafny_freshenProg_env_9 init_env)
    [(«remove_assert_stmt»,«v20»,
      Mat (Var (Short «v20»))
        [(Pcon (SOME (Short «Skip»)) [],Con (SOME (Short «Skip»)) []);
         (Pcon (SOME (Short «Assert»)) [Pvar «v1»],Con (SOME (Short «Skip»)) []);
         (Pcon (SOME (Short «Then»)) [Pvar «v3»; Pvar «v2»],
          Con (SOME (Short «Then»))
            [App Opapp [Var (Short «remove_assert_stmt»); Var (Short «v3»)];
             App Opapp [Var (Short «remove_assert_stmt»); Var (Short «v2»)]]);
         (Pcon (SOME (Short «If»)) [Pvar «v6»; Pvar «v5»; Pvar «v4»],
          Con (SOME (Short «If»))
            [Var (Short «v6»); App Opapp [Var (Short «remove_assert_stmt»); Var (Short «v5»)];
             App Opapp [Var (Short «remove_assert_stmt»); Var (Short «v4»)]]);
         (Pcon (SOME (Short «Dec»)) [Pvar «v8»; Pvar «v7»],
          Con (SOME (Short «Dec»)) [Var (Short «v8»); App Opapp [Var (Short «remove_assert_stmt»); Var (Short «v7»)]]);
         (Pcon (SOME (Short «Assign»)) [Pvar «v9»],Con (SOME (Short «Assign»)) [Var (Short «v9»)]);
         (Pcon (SOME (Short «While»)) [Pvar «v14»; Pvar «v13»; Pvar «v12»; Pvar «v11»; Pvar «v10»],
          Con (SOME (Short «While»))
            [Var (Short «v14»); Var (Short «v13»); Var (Short «v12»); Var (Short «v11»);
             App Opapp [Var (Short «remove_assert_stmt»); Var (Short «v10»)]]);
         (Pcon (SOME (Short «Print»)) [Pvar «v16»; Pvar «v15»],
          Con (SOME (Short «Print»)) [Var (Short «v16»); Var (Short «v15»)]);
         (Pcon (SOME (Short «Metcall»)) [Pvar «v19»; Pvar «v18»; Pvar «v17»],
          Con (SOME (Short «Metcall»)) [Var (Short «v19»); Var (Short «v18»); Var (Short «v17»)]);
         (Pcon (SOME (Short «Return»)) [],Con (SOME (Short «Return»)) [])])] «remove_assert_stmt» -/
def remove_assert_stmt_v : v :=
  Recclosure (merge_env dafny_freshenProg_env_9 init_env)
    [(implode (lit "remove_assert_stmt"), implode (lit "v20"),
        Mat (Ident («namespace».Short (implode (lit "v20"))))
          [(Pcon (some («namespace».Short (implode (lit "Skip")))) [],
              Con (some («namespace».Short (implode (lit "Skip")))) []),
            (Pcon (some («namespace».Short (implode (lit "Assert")))) [Pvar (implode (lit "v1"))],
              Con (some («namespace».Short (implode (lit "Skip")))) []),
            (Pcon (some («namespace».Short (implode (lit "Then"))))
                [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
              Con (some («namespace».Short (implode (lit "Then"))))
                [App Opapp
                    [Ident («namespace».Short (implode (lit "remove_assert_stmt"))),
                      Ident («namespace».Short (implode (lit "v3")))],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "remove_assert_stmt"))),
                      Ident («namespace».Short (implode (lit "v2")))]]),
            (Pcon (some («namespace».Short (implode (lit "If"))))
                [Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
              Con (some («namespace».Short (implode (lit "If"))))
                [Ident («namespace».Short (implode (lit "v6"))),
                  App Opapp
                    [Ident («namespace».Short (implode (lit "remove_assert_stmt"))),
                      Ident («namespace».Short (implode (lit "v5")))],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "remove_assert_stmt"))),
                      Ident («namespace».Short (implode (lit "v4")))]]),
            (Pcon (some («namespace».Short (implode (lit "Dec"))))
                [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
              Con (some («namespace».Short (implode (lit "Dec"))))
                [Ident («namespace».Short (implode (lit "v8"))),
                  App Opapp
                    [Ident («namespace».Short (implode (lit "remove_assert_stmt"))),
                      Ident («namespace».Short (implode (lit "v7")))]]),
            (Pcon (some («namespace».Short (implode (lit "Assign")))) [Pvar (implode (lit "v9"))],
              Con (some («namespace».Short (implode (lit "Assign")))) [Ident («namespace».Short (implode (lit "v9")))]),
            (Pcon (some («namespace».Short (implode (lit "While"))))
                [Pvar (implode (lit "v14")), Pvar (implode (lit "v13")), Pvar (implode (lit "v12")),
                  Pvar (implode (lit "v11")), Pvar (implode (lit "v10"))],
              Con (some («namespace».Short (implode (lit "While"))))
                [Ident («namespace».Short (implode (lit "v14"))), Ident («namespace».Short (implode (lit "v13"))),
                  Ident («namespace».Short (implode (lit "v12"))), Ident («namespace».Short (implode (lit "v11"))),
                  App Opapp
                    [Ident («namespace».Short (implode (lit "remove_assert_stmt"))),
                      Ident («namespace».Short (implode (lit "v10")))]]),
            (Pcon (some («namespace».Short (implode (lit "Print"))))
                [Pvar (implode (lit "v16")), Pvar (implode (lit "v15"))],
              Con (some («namespace».Short (implode (lit "Print"))))
                [Ident («namespace».Short (implode (lit "v16"))), Ident («namespace».Short (implode (lit "v15")))]),
            (Pcon (some («namespace».Short (implode (lit "Metcall"))))
                [Pvar (implode (lit "v19")), Pvar (implode (lit "v18")), Pvar (implode (lit "v17"))],
              Con (some («namespace».Short (implode (lit "Metcall"))))
                [Ident («namespace».Short (implode (lit "v19"))), Ident («namespace».Short (implode (lit "v18"))),
                  Ident («namespace».Short (implode (lit "v17")))]),
            (Pcon (some («namespace».Short (implode (lit "Return")))) [],
              Con (some («namespace».Short (implode (lit "Return")))) [])])]
    (implode (lit "remove_assert_stmt"))

/- HOL4: dafny_remove_assertProg_env = write «remove_assert_stmt» remove_assert_stmt_v dafny_freshenProg_env_9 -/
def dafny_remove_assertProg_env : sem_env v :=
  write (implode (lit "remove_assert_stmt")) remove_assert_stmt_v dafny_freshenProg_env_9

/- HOL4: remove_assert_member_v =
  Closure (merge_env dafny_remove_assertProg_env init_env) «v17»
    (Mat (Var (Short «v17»))
       [(Pcon (SOME (Short «Method»))
           [Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
         Con (SOME (Short «Method»))
           [Var (Short «v9»); Var (Short «v8»); Var (Short «v7»); Var (Short «v6»); Var (Short «v5»); Var (Short «v4»);
            Var (Short «v3»); Var (Short «v2»); App Opapp [Var (Short «remove_assert_stmt»); Var (Short «v1»)]]);
        (Pcon (SOME (Short «Function»))
           [Pvar «v16»; Pvar «v15»; Pvar «v14»; Pvar «v13»; Pvar «v12»; Pvar «v11»; Pvar «v10»],
         Con (SOME (Short «Function»))
           [Var (Short «v16»); Var (Short «v15»); Var (Short «v14»); Var (Short «v13»); Var (Short «v12»);
            Var (Short «v11»); Var (Short «v10»)])]) -/
def remove_assert_member_v : v :=
  Closure (merge_env dafny_remove_assertProg_env init_env) (implode (lit "v17"))
    (Mat (Ident («namespace».Short (implode (lit "v17"))))
      [(Pcon (some («namespace».Short (implode (lit "Method"))))
            [Pvar (implode (lit "v9")), Pvar (implode (lit "v8")), Pvar (implode (lit "v7")), Pvar (implode (lit "v6")),
              Pvar (implode (lit "v5")), Pvar (implode (lit "v4")), Pvar (implode (lit "v3")),
              Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          Con (some («namespace».Short (implode (lit "Method"))))
            [Ident («namespace».Short (implode (lit "v9"))), Ident («namespace».Short (implode (lit "v8"))),
              Ident («namespace».Short (implode (lit "v7"))), Ident («namespace».Short (implode (lit "v6"))),
              Ident («namespace».Short (implode (lit "v5"))), Ident («namespace».Short (implode (lit "v4"))),
              Ident («namespace».Short (implode (lit "v3"))), Ident («namespace».Short (implode (lit "v2"))),
              App Opapp
                [Ident («namespace».Short (implode (lit "remove_assert_stmt"))),
                  Ident («namespace».Short (implode (lit "v1")))]]),
        (Pcon (some («namespace».Short (implode (lit "Function"))))
            [Pvar (implode (lit "v16")), Pvar (implode (lit "v15")), Pvar (implode (lit "v14")),
              Pvar (implode (lit "v13")), Pvar (implode (lit "v12")), Pvar (implode (lit "v11")),
              Pvar (implode (lit "v10"))],
          Con (some («namespace».Short (implode (lit "Function"))))
            [Ident («namespace».Short (implode (lit "v16"))), Ident («namespace».Short (implode (lit "v15"))),
              Ident («namespace».Short (implode (lit "v14"))), Ident («namespace».Short (implode (lit "v13"))),
              Ident («namespace».Short (implode (lit "v12"))), Ident («namespace».Short (implode (lit "v11"))),
              Ident («namespace».Short (implode (lit "v10")))])])

/- HOL4: dafny_remove_assertProg_env_0 = write «remove_assert_member» remove_assert_member_v dafny_remove_assertProg_env -/
def dafny_remove_assertProg_env_0 : sem_env v :=
  write (implode (lit "remove_assert_member")) remove_assert_member_v dafny_remove_assertProg_env

/- HOL4: remove_assert_v =
  Closure (merge_env dafny_remove_assertProg_env_0 init_env) «v2»
    (Mat (Var (Short «v2»))
       [(Pcon (SOME (Short «Program»)) [Pvar «v1»],
         Con (SOME (Short «Program»))
           [App Opapp
              [App Opapp [Var (Long «List» (Short «map»)); Var (Short «remove_assert_member»)]; Var (Short «v1»)]])]) -/
def remove_assert_v : v :=
  Closure (merge_env dafny_remove_assertProg_env_0 init_env) (implode (lit "v2"))
    (Mat (Ident («namespace».Short (implode (lit "v2"))))
      [(Pcon (some («namespace».Short (implode (lit "Program")))) [Pvar (implode (lit "v1"))],
          Con (some («namespace».Short (implode (lit "Program"))))
            [App Opapp
                [App Opapp
                    [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                      Ident («namespace».Short (implode (lit "remove_assert_member")))],
                  Ident («namespace».Short (implode (lit "v1")))]])])

/- HOL4: dafny_remove_assertProg_env_1 = write «remove_assert» remove_assert_v dafny_remove_assertProg_env_0 -/
def dafny_remove_assertProg_env_1 : sem_env v :=
  write (implode (lit "remove_assert")) remove_assert_v dafny_remove_assertProg_env_0

end dafny_remove_assertProg
