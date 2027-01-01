import CakeML.Basis.ListProgSaved
import CakeML.CvTranslator.BackendX64Eval
import CakeML.CvTranslator.CvNested
import CakeML.CvTranslator.Generated.BackendX64EvalCv
import CakeML.CvTranslator.Generated.CvLess
import CakeML.CvTranslator.Generated.CvPrim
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
import CakeML.Replay.BackendX64EvalProofs0
import CakeML.Replay.LoadProofs
/-! Theorems that HOL4 generates with cv_trans. The statements come from HOL4; the proofs are HOL4's own, translated and checked by Lean's kernel (CakeML/Replay). -/
set_option linter.all false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open Classical
open HOL
open ast (dec)
open source_cv (from_ast_ast_dec)
namespace backend_x64_eval
open HOL
open ast (dec)
open source_cv (from_ast_ast_dec)

/- HOL4: from_list from_ast_dec prog = prog_cv (cv$Num 0) -/
theorem prog_cv_thm : from_list from_ast_ast_dec prog = prog_cv (cv.Num 0) := by replayed

/- HOL4: from_list (from_option (from_sptree_spt cv$Num)) temp_oracle = temp_oracle_cv (cv$Num 0) -/
theorem temp_oracle_cv_thm :
    from_list (from_option (from_sptree_sptree_spt cv.Num)) temp_oracle = temp_oracle_cv (cv.Num 0) := by replayed

end backend_x64_eval
