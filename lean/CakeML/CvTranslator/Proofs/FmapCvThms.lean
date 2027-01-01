import CakeML.Basis.ListProgSaved
import CakeML.CvTranslator.CvNested
import CakeML.CvTranslator.FmapCv
import CakeML.CvTranslator.Generated.CvLess
import CakeML.CvTranslator.Generated.CvPrim
import CakeML.CvTranslator.Generated.FmapCv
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
import CakeML.CvTranslator.Generated.BackendX64EvalCv
import CakeML.Replay.FmapCvProofs1
import CakeML.Replay.LoadProofs
/-! Theorems that HOL4 generates with cv_trans. The statements come from HOL4; the proofs are HOL4's own, translated and checked by Lean's kernel (CakeML/Replay). -/
set_option linter.all false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open Classical
namespace fmap_cv
open HOL

/- HOL4: from_pair (from_option cv$Num) (from_str_fmap cv$Num) (test m) = cv_test (from_str_fmap cv$Num m) -/
theorem cv_test_thm (m : fmap (List char) Nat) :
    from_pair (from_option cv.Num) (from_str_fmap cv.Num) (test m) = cv_test (from_str_fmap cv.Num m) := by replayed

/- HOL4: b2c (string_lt v0 v) = cv_string_lt (from_list from_char v0) (from_list from_char v) -/
theorem cv_string_lt_thm (v0 : List char) (v : List char) :
    b2c (string_lt v0 v) = cv_string_lt (from_list from_char v0) (from_list from_char v) := by replayed

/- HOL4: from_list (from_pair (from_list from_char) f_a) (str_insert v0 k v) =
  cv_str_insert (from_list (from_pair (from_list from_char) f_a) v0) (from_list from_char k) (f_a v) -/
theorem cv_str_insert_thm {α : Type} [Nonempty α] (f_a : α → cv) (v0 : List (List char × α)) (k : List char) (v : α) :
    from_list (from_pair (from_list from_char) f_a) (str_insert v0 k v) =
      cv_str_insert (from_list (from_pair (from_list from_char) f_a) v0) (from_list from_char k) (f_a v) := by replayed

end fmap_cv
