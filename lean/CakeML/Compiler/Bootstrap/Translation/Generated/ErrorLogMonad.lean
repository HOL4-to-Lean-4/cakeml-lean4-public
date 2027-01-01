import CakeML.Basis.ListProgSaved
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
import CakeML.Prelude.ErrorMonad
import CakeML.Prelude.FiniteMap
import CakeML.Prelude.Gcd
import CakeML.Prelude.Ieee
import CakeML.Prelude.IeeeConversions
import CakeML.Prelude.IndexedListRelations
import CakeML.Prelude.InitialAlgebra
import CakeML.Prelude.Int
import CakeML.Prelude.LazyAppend
import CakeML.Prelude.List
import CakeML.Prelude.Llist
import CakeML.Prelude.LlistExtra
import CakeML.Prelude.LogicalOverloads
import CakeML.Prelude.M16Library
import CakeML.Prelude.M18Library
import CakeML.Prelude.Multiword
import CakeML.Prelude.Numerals
import CakeML.Prelude.PatternMatches
import CakeML.Prelude.PredSet
import CakeML.Prelude.PredSetExtra
import CakeML.Prelude.PrefixLub
import CakeML.Prelude.RatBasis
import CakeML.Prelude.Real
import CakeML.Prelude.Recursion
import CakeML.Prelude.RichList
import CakeML.Prelude.RichListSublist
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
noncomputable section
open Classical
set_option linter.unusedVariables false

namespace errorLogMonad
open HOL

/- HOL4: ∀v. return v = (emret v,[]) -/
def return_ {α ε w : Type} (v : α) : errorMonad.error α ε × List w := (errorMonad.error.return v, [])

/- HOL4: ∀m. log m = (emret (),[m]) -/
def log {ι ε : Type} (m : ι) : errorMonad.error Unit ε × List ι := (errorMonad.error.return (), [m])

/- HOL4: ∀e. error e = (error e,[]) -/
def error {ε α ι : Type} (e : ε) : errorMonad.error α ε × List ι := (errorMonad.error.error e, [])

/- HOL4: ∀M f. bind M f = case M of (emret u,ms1) => (I ## $++ ms1) (f u) | (error e,ms1) => (error e,ms1) -/
def bind {α ε ι β : Type} (M : errorMonad.error α ε × List ι) (f : α → errorMonad.error β ε × List ι) : errorMonad.error β ε × List ι :=
  match M with
  | (v, ms1) =>
    match v with
    | .return u => PAIR_MAP I (APPEND ms1) (f u)
    | .error e => (errorMonad.error.error e, ms1)

end errorLogMonad
