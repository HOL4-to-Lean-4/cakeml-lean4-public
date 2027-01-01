import CakeML.Basis.ListProgSaved
import CakeML.Compiler.Backend.Semantics.StackSem
import CakeML.Compiler.Backend.Semantics.WordSem
import CakeML.Compiler.Encoders.MonadicEnc.MonadicEnc64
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
import CakeML.Translator.Monadic.MonadBase.MlMonadBase
noncomputable section
open Classical
set_option linter.unusedVariables false

namespace monadic_enc64
open HOL
open ml_monadBase (M_failure M_success exc)

/- HOL4: raise_Subscript = (λstate. (M_failure Subscript,state)) -/
def raise_Subscript {α : Type} : enc_state_64 → exc α state_exn_64 × enc_state_64 :=
  fun state => (M_failure state_exn_64.Subscript, state)

/- HOL4: ∀e1. raise_Fail e1 = (λstate. (M_failure (Fail e1),state)) -/
def raise_Fail {α : Type} (e1 : List char) : enc_state_64 → exc α state_exn_64 × enc_state_64 :=
  fun state => (M_failure (state_exn_64.Fail e1), state)

/- HOL4: ∀x f.
    handle_Subscript x f =
    (λstate.
       case x state of
         (M_success y,state) => (M_success y,state)
       | (M_failure (Fail e1),state) => (M_failure (Fail e1),state)
       | (M_failure Subscript,state) => f state) -/
def handle_Subscript {α : Type} (x : enc_state_64 → exc α state_exn_64 × enc_state_64) (f : enc_state_64 → exc α state_exn_64 × enc_state_64) : enc_state_64 → exc α state_exn_64 × enc_state_64 :=
  fun state =>
    match x state with
    | (res, state) =>
      match res with
      | .M_success y => (M_success y, state)
      | .M_failure e =>
        match e with
        | .Fail e1 => (M_failure (state_exn_64.Fail e1), state)
        | .Subscript => f state

/- HOL4: ∀x f.
    handle_Fail x f =
    (λstate.
       case x state of
         (M_success y,state) => (M_success y,state)
       | (M_failure (Fail e1),state) => f e1 state
       | (M_failure Subscript,state) => (M_failure Subscript,state)) -/
def handle_Fail {α : Type} (x : enc_state_64 → exc α state_exn_64 × enc_state_64) (f : List char → enc_state_64 → exc α state_exn_64 × enc_state_64) : enc_state_64 → exc α state_exn_64 × enc_state_64 :=
  fun state =>
    match x state with
    | (res, state) =>
      match res with
      | .M_success y => (M_success y, state)
      | .M_failure e =>
        match e with
        | .Fail e1 => f e1 state
        | .Subscript => (M_failure state_exn_64.Subscript, state)

end monadic_enc64
