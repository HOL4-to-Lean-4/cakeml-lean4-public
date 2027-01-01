import CakeML.Compiler.Bootstrap.Translation.Generated.BasisDefProgCode
import CakeML.Basis.AstProg
import CakeML.Basis.BasisProg
import CakeML.Basis.ListProgSaved
import CakeML.Basis.Pure.Mlstring
import CakeML.Compiler.Bootstrap.Translation.DecodeProg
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
import CakeML.Semantics.SemanticPrimitives
import CakeML.Translator.MlProg
import CakeML.Translator.MlTranslator
import CakeML.Compiler.Bootstrap.Translation.Generated.DecodeProg3
import CakeML.Prelude.M16Library
import CakeML.CvTranslator.Generated.CvLess
noncomputable section
set_option autoImplicit false
open Classical
set_option linter.unusedVariables false

namespace basis_defProg
open HOL
open AstProg (DEC_TYPE)
open ast (Con IntLit Lit StrLit Word64 Word8 dec exp)
open basisProg (basis)
open decodeProg (decodeProg_env_114)
open ml_prog (empty_env eval_rel init_env merge_env write write_mod)
open ml_translator (LIST_TYPE build_state no_change_refs)
open mlstring (implode mlstring)
open semanticPrimitives (sem_env state store_v v)

/-- HOL4 introduces this constant by its property alone (`new_specification`): it represents the program `basis`, and `progcode.code` evaluates to it.
HOL4 writes that code out where `progcode.code` stands. -/
def basis_v : v := (HOL.Aux.specPick fun x => LIST_TYPE DEC_TYPE basis x ∧
  ∀ (refs : List (store_v v)) (po : Nat → Nat → Prop),
    ∃ refs' po',
      eval_rel (build_state refs po) (merge_env empty_env (merge_env decodeProg_env_114 init_env)) progcode.code
          (build_state (APPEND refs refs') po') x ∧
        (no_change_refs progcode.code → refs' = [])).val

/- HOL4: basis_defProg_env = write «basis» basis_v empty_env -/
def basis_defProg_env : sem_env v := write (implode (lit "basis")) basis_v empty_env

/- HOL4: basis_defProg_env_0 = write_mod «basis_defProg» basis_defProg_env decodeProg_env_114 -/
def basis_defProg_env_0 : sem_env v :=
  write_mod (implode (lit "basis_defProg")) basis_defProg_env decodeProg_env_114

end basis_defProg
