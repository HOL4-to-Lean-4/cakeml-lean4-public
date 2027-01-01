import CakeML.Basis.AstProg
import CakeML.Basis.ListProgSaved
import CakeML.Candle.Prover.AstExtras
import CakeML.Candle.Prover.CandleProverInv
import CakeML.Compiler.Repl.ReplDecsAllowed
import CakeML.CvTranslator.CvNested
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
import CakeML.Translator.MlTranslator
import CakeML.CvTranslator.BitsBitwise
import CakeML.Compiler.Bootstrap.Translation.Generated.ErrorLogMonad
import CakeML.Compiler.Bootstrap.Translation.Generated.RichList
import CakeML.Compiler.Bootstrap.Translation.Generated.DecProg
import CakeML.Replay.DecProofs5
import CakeML.Replay.LoadProofs
/-! Theorems that HOL4 generates with its translator from functions to CakeML code (ml_translatorLib). The statements come from HOL4; the proofs are HOL4's own, translated and checked by Lean's kernel (CakeML/Replay). -/
set_option linter.all false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open Classical
namespace decProg
open HOL
open AstProg (DEC_TYPE EXP_TYPE ID_TYPE)
open ast (dec exp)
open ast_extras (every_dec every_exp)
open candle_prover_inv (safe_dec safe_exp)
open ml_translator (Arrow BOOL LIST_TYPE)
open repl_decs_allowed (decs_allowed)
open semanticPrimitives (v)

/- HOL4: (EXP_TYPE --> BOOL) safe_exp safe_exp_v -/
theorem safe_exp_v_thm : Arrow EXP_TYPE BOOL safe_exp safe_exp_v := by replayed

/- HOL4: (DEC_TYPE --> BOOL) safe_dec safe_dec_v -/
theorem safe_dec_v_thm : Arrow DEC_TYPE BOOL safe_dec safe_dec_v := by replayed

/- HOL4: (ID_TYPE b a --> a) id_to_n id_to_n_v -/
theorem id_to_n_v_thm {α β : Type} [Nonempty α] [Nonempty β] (b : β → v → Prop) (a : α → v → Prop) :
    Arrow (ID_TYPE b a) a «namespace».id_to_n id_to_n_v := by replayed

/- HOL4: ((EXP_TYPE --> BOOL) --> EXP_TYPE --> BOOL) every_exp every_exp_v -/
theorem every_exp_v_thm : Arrow (Arrow EXP_TYPE BOOL) (Arrow EXP_TYPE BOOL) every_exp every_exp_v := by replayed

/- HOL4: ((DEC_TYPE --> BOOL) --> DEC_TYPE --> BOOL) every_dec every_dec_v -/
theorem every_dec_v_thm : Arrow (Arrow DEC_TYPE BOOL) (Arrow DEC_TYPE BOOL) every_dec every_dec_v := by replayed

/- HOL4: (LIST_TYPE DEC_TYPE --> BOOL) decs_allowed decs_allowed_v -/
theorem decs_allowed_v_thm : Arrow (LIST_TYPE DEC_TYPE) BOOL decs_allowed decs_allowed_v := by replayed

end decProg
