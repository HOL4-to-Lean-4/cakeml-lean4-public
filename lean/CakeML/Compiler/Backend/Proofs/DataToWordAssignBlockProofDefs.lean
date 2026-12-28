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
import CakeML.Compiler.Encoders.Asm.Asm
import CakeML.Semantics.Ast
import CakeML.Compiler.Backend.Semantics.BvlSem
import CakeML.Compiler.Backend.ClosLang
import CakeML.Compiler.Backend.DataLang
import CakeML.Semantics.Ffi.Ffi
import CakeML.Compiler.Backend.Gc.GcCombined
import CakeML.Misc.Misc
import CakeML.Basis.Pure.Mlstring
import CakeML.Semantics.SemanticPrimitives
import CakeML.Compiler.Backend.StackLang

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace data_to_word_assign_blockProof
open HOL
open data_to_word (Equal1_location Equal_location)
open sptree (lookup)
open wordSem (state)

/- HOL4: ∀x. STOP x = x -/
def STOP {α : Type} (x : α) : α := x

/- HOL4: ∀t. sane_locals_size t ⇔
      t.locals_size = lookup Equal_location t.stack_size ∨ t.locals_size = lookup Equal1_location t.stack_size -/
def sane_locals_size {α β γ : Type} (t : state α β γ) : Prop :=
  state.locals_size t = lookup Equal_location (state.stack_size t) ∨
    state.locals_size t = lookup Equal1_location (state.stack_size t)

end data_to_word_assign_blockProof
