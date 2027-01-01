import CakeML.Basis.ListProgSaved
import CakeML.Basis.Pure.Mlstring
import CakeML.Compiler.Bootstrap.Translation.FrontEndPrograms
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
import CakeML.Compiler.Dafny.Translation.Generated.DafnyRemoveAssertProg
noncomputable section
open Classical
set_option linter.unusedVariables false

namespace dafny_compilerProg
open HOL
open ast (App Con Fun Ident Let Lit Mat Opapp Pcon Pvar StrLit exp op pat)
open dafny_remove_assertProg (dafny_remove_assertProg_env_1)
open ml_prog (init_env merge_env write)
open mlstring (implode mlstring)
open semanticPrimitives (Closure sem_env v)

/- HOL4: compile_v =
  Closure (merge_env dafny_remove_assertProg_env_1 init_env) «v1»
    (App Opapp
       [Var (Short «from_program»);
        App Opapp [Var (Short «freshen_program»); App Opapp [Var (Short «remove_assert»); Var (Short «v1»)]]]) -/
def compile_v : v :=
  Closure (merge_env dafny_remove_assertProg_env_1 init_env) (implode (lit "v1"))
    (App Opapp
      [Ident («namespace».Short (implode (lit "from_program"))),
        App Opapp
          [Ident («namespace».Short (implode (lit "freshen_program"))),
            App Opapp
              [Ident («namespace».Short (implode (lit "remove_assert"))),
                Ident («namespace».Short (implode (lit "v1")))]]])

/- HOL4: dafny_compilerProg_env = write «compile» compile_v dafny_remove_assertProg_env_1 -/
def dafny_compilerProg_env : sem_env v :=
  write (implode (lit "compile")) compile_v dafny_remove_assertProg_env_1

/- HOL4: dfy_to_cml_v =
  Closure (merge_env dafny_compilerProg_env init_env) «v2»
    (App Opapp
       [App Opapp [Var (Short «bind»); App Opapp [Var (Short «to_program»); Var (Short «v2»)]];
        Fun «v1» (App Opapp [Var (Short «compile»); Var (Short «v1»)])]) -/
def dfy_to_cml_v : v :=
  Closure (merge_env dafny_compilerProg_env init_env) (implode (lit "v2"))
    (App Opapp
      [App Opapp
          [Ident («namespace».Short (implode (lit "bind"))),
            App Opapp
              [Ident («namespace».Short (implode (lit "to_program"))), Ident («namespace».Short (implode (lit "v2")))]],
        Fun (implode (lit "v1"))
          (App Opapp
            [Ident («namespace».Short (implode (lit "compile"))), Ident («namespace».Short (implode (lit "v1")))])])

/- HOL4: dafny_compilerProg_env_0 = write «dfy_to_cml» dfy_to_cml_v dafny_compilerProg_env -/
def dafny_compilerProg_env_0 : sem_env v :=
  write (implode (lit "dfy_to_cml")) dfy_to_cml_v dafny_compilerProg_env

/- HOL4: unpack_v =
  Closure (merge_env dafny_compilerProg_env_0 init_env) «v3»
    (Mat (Var (Short «v3»))
       [(Pcon (SOME (Short «Inl»)) [Pvar «v1»],
         Con (SOME (Short «::»))
           [Con (SOME (Long «Ast» (Short «Dlet»)))
              [Con (SOME (Long «Ast» (Short «Nolocs»))) []; Con (SOME (Long «Ast» (Short «Pany»))) [];
               App Opapp
                 [App Opapp [App Opapp [Var (Short «cml_fapp»); Con (SOME (Short «[]»)) []]; Lit (StrLit «print»)];
                  Con (SOME (Short «::»))
                    [Con (SOME (Long «Ast» (Short «Lit»))) [Con (SOME (Long «Ast» (Short «Strlit»))) [Var (Short «v1»)]];
                     Con (SOME (Short «[]»)) []]]]; Con (SOME (Short «[]»)) []]);
        (Pcon (SOME (Short «Inr»)) [Pvar «v2»],Var (Short «v2»))]) -/
def unpack_v : v :=
  Closure (merge_env dafny_compilerProg_env_0 init_env) (implode (lit "v3"))
    (Mat (Ident («namespace».Short (implode (lit "v3"))))
      [(Pcon (some («namespace».Short (implode (lit "Inl")))) [Pvar (implode (lit "v1"))],
          Con (some («namespace».Short (implode (lit "::"))))
            [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dlet")))))
                [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Nolocs"))))) [],
                  Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pany"))))) [],
                  App Opapp
                    [App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "cml_fapp"))),
                              Con (some («namespace».Short (implode (lit "[]")))) []],
                          Lit (StrLit (implode (lit "print")))],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lit")))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Strlit")))))
                                [Ident («namespace».Short (implode (lit "v1")))]],
                          Con (some («namespace».Short (implode (lit "[]")))) []]]],
              Con (some («namespace».Short (implode (lit "[]")))) []]),
        (Pcon (some («namespace».Short (implode (lit "Inr")))) [Pvar (implode (lit "v2"))],
          Ident («namespace».Short (implode (lit "v2"))))])

/- HOL4: dafny_compilerProg_env_1 = write «unpack» unpack_v dafny_compilerProg_env_0 -/
def dafny_compilerProg_env_1 : sem_env v := write (implode (lit "unpack")) unpack_v dafny_compilerProg_env_0

/- HOL4: cmlm_to_str_v =
  Closure (merge_env dafny_compilerProg_env_1 init_env) «v3»
    (Let (SOME «v2») (App Opapp [Var (Short «unpack»); Var (Short «v3»)])
       (Let (SOME «v1») (App Opapp [Var (Long «AstSexp» (Short «from_dec_list»)); Var (Short «v2»)])
          (App Opapp [Var (Long «Sexp» (Short «toString»)); Var (Short «v1»)]))) -/
def cmlm_to_str_v : v :=
  Closure (merge_env dafny_compilerProg_env_1 init_env) (implode (lit "v3"))
    (Let (some (implode (lit "v2")))
      (App Opapp [Ident («namespace».Short (implode (lit "unpack"))), Ident («namespace».Short (implode (lit "v3")))])
      (Let (some (implode (lit "v1")))
        (App Opapp
          [Ident («namespace».Long (implode (lit "AstSexp")) («namespace».Short (implode (lit "from_dec_list")))),
            Ident («namespace».Short (implode (lit "v2")))])
        (App Opapp
          [Ident («namespace».Long (implode (lit "Sexp")) («namespace».Short (implode (lit "toString")))),
            Ident («namespace».Short (implode (lit "v1")))])))

/- HOL4: dafny_compilerProg_env_2 = write «cmlm_to_str» cmlm_to_str_v dafny_compilerProg_env_1 -/
def dafny_compilerProg_env_2 : sem_env v :=
  write (implode (lit "cmlm_to_str")) cmlm_to_str_v dafny_compilerProg_env_1

/- HOL4: main_function_v =
  Closure (merge_env dafny_compilerProg_env_2 init_env) «v1»
    (App Opapp [Var (Short «cmlm_to_str»); App Opapp [Var (Short «dfy_to_cml»); Var (Short «v1»)]]) -/
def main_function_v : v :=
  Closure (merge_env dafny_compilerProg_env_2 init_env) (implode (lit "v1"))
    (App Opapp
      [Ident («namespace».Short (implode (lit "cmlm_to_str"))),
        App Opapp
          [Ident («namespace».Short (implode (lit "dfy_to_cml"))), Ident («namespace».Short (implode (lit "v1")))]])

end dafny_compilerProg
