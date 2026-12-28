import CakeML.Prelude.M19Library
import CakeML.Compiler.Backend.Semantics.WordSem
import CakeML.Compiler.Backend.BackendCommon
import CakeML.Compiler.Backend.Proofs.DataToWordMemoryProofDefs
import CakeML.Compiler.Backend.Proofs.DataToWordGcProofDefs
import CakeML.Compiler.Backend.Semantics.DataSem
import CakeML.Compiler.Backend.DataToWord
import CakeML.Compiler.Backend.Semantics.DataProps
import CakeML.Compiler.Backend.Semantics.WordProps
import CakeML.Semantics.Proofs.SemanticsProps
import CakeML.Compiler.Backend.Semantics.BackendProps
import CakeML.Compiler.Backend.WordBignum
import CakeML.Compiler.Backend.WordLang
import CakeML.Compiler.Backend.Proofs.WordBignumProof
import CakeML.Compiler.Backend.Gc.GcShared
import CakeML.Compiler.Backend.Proofs.WordGcFunctions
import CakeML.Compiler.Backend.Proofs.WordSimpProof
import CakeML.Compiler.Backend.Semantics.WordConvs
import CakeML.Compiler.Backend.Proofs.DataToWordAssignCommonProofDefs
import CakeML.Compiler.Backend.Semantics.BvlSem
import CakeML.Compiler.Backend.ClosLang
import CakeML.Compiler.Backend.DataLang
import CakeML.Semantics.Ffi.Ffi
import CakeML.Misc.Misc
import CakeML.Basis.Pure.Mlstring
import CakeML.Semantics.SemanticPrimitives
import CakeML.Compiler.Backend.StackLang

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace data_to_word_assign_miscProof
open HOL

/- HOL4: ∀w. w2w_upper w = if dimindex (:α) = 32 then (63 >< 32) w else w2w w -/
def w2w_upper {α : Type} (w : word (Fin 64)) : word α :=
  if dimindex α = 32 then word_extract 63 32 w else w2w w

end data_to_word_assign_miscProof
