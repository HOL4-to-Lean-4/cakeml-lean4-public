import CakeML.Prelude.M22Library
import CakeML.Compiler.Backend.Ag32.Ag32MemoryDefs
import CakeML.Compiler.Backend.Proofs.DataToWordMemoryProofDefs
import CakeML.Compiler.Backend.Proofs.BackendProofDefs
import CakeML.Compiler.Backend.Ag32.Proofs.Ag32MachineConfigDefs
import CakeML.Compiler.Encoders.Ag32.Ag32Target
import CakeML.Compiler.Encoders.Asm.AsmSem
import CakeML.Basis.Pure.Mlstring

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace ag32_memoryProof
open HOL
open ag32_machine_config (ag32_init_asm_state ag32_startup_addresses)
open ag32_memory (init_memory startup_asm_code)
open ag32_target (ag32_enc)
open asmSem (asm_state)
open mlstring (mlstring)

/- HOL4: ∀code data ffis input.
    init_asm_state code data ffis input =
    (let
       im = init_memory code data ffis;
       sac = startup_asm_code (LENGTH ffis) (LENGTH code) (4 * LENGTH data)
     in
       FOLDL (λs i. asm i (s.pc + n2w (LENGTH (ag32_enc i))) s) (ag32_init_asm_state (im input) ag32_startup_addresses)
         sac) -/
def init_asm_state (code : List (word (Fin 8))) (data : List Nat) (ffis : List mlstring) (input : List mlstring × List char) : asm_state (Fin 32) :=
  let im := init_memory code data ffis;
  let sac := startup_asm_code (LENGTH ffis) (LENGTH code) (4 * LENGTH data);
  FOLDL (fun s i => asmSem.asm i (word_add (asm_state.pc s) (n2w (LENGTH (ag32_enc i)))) s)
    (ag32_init_asm_state (im input) ag32_startup_addresses) sac

end ag32_memoryProof
