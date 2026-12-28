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
import CakeML.Compiler.Encoders.Asm.Asm
import CakeML.Semantics.Ast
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

namespace data_to_word_assign_commonProof
open HOL
open dataSem (stack v)
open wordSem (Word theWord word_loc)

/- HOL4: ∀be d carry b m.
    byte_copy_flush be d carry b m =
    if d = 0 then m else m⦇b ↦ Word (carry ‖ theWord (m b) && if be then -1w ⋙ (8 * d) else -1w ≪ (8 * d))⦈ -/
def byte_copy_flush {α β : Type} (be : Prop) (d : Nat) (carry : word β) (b : word α) (m : word α → word_loc β) : word α → word_loc β :=
  if d = 0 then m
  else
    UPDATE b
      (Word
        (word_or carry
          (word_and (theWord (m b))
            (if be then word_lsr (word_2comp (n2w 1)) (8 * d) else word_lsl (word_2comp (n2w 1)) (8 * d)))))
      m

/- HOL4: ∀st. is_env st ⇔ ∃n vs. st = Env n vs -/
def is_env (st : stack) : Prop := ∃ n vs, st = stack.Env n vs

end data_to_word_assign_commonProof
