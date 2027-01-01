import CakeML.Prelude.M22Library
import CakeML.Compiler.Backend.Ag32.Proofs.Ag32MachineConfigDefs
import CakeML.Compiler.Backend.Ag32.Ag32Memory
import CakeML.Compiler.Backend.Ag32.Proofs.Ag32ConfigProof
import CakeML.Compiler.Encoders.Ag32.Ag32
import CakeML.Basis.Pure.Mlstring
import CakeML.Compiler.Backend.Semantics.TargetSem
import CakeML.Replay.EncoderProofsD2
import CakeML.Replay.LoadProofs

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace ag32_machine_config
set_option autoImplicit false
open HOL
open ag32 (ag32_state)
open ag32_configProof (is_ag32_machine_config)
open ag32_memory (FFI_codes code_start_offset memory_size)
open mlstring (mlstring)
open targetSem (machine_config)

/- HOL4: is_ag32_machine_config (ag32_machine_config a b c) -/
theorem is_ag32_machine_config_ag32_machine_config (a : List mlstring) (b : Nat) (c : Nat) :
    is_ag32_machine_config (ag32_machine_config a b c) := by replayed

/- HOL4: num_ffis ≤ LENGTH FFI_codes ∧ code_start_offset num_ffis + lc + ld ≤ memory_size ⇒
  DISJOINT ag32_ffi_mem_domain (ag32_prog_addresses num_ffis lc ld) -/
theorem ag32_ffi_mem_domain_DISJOINT_prog_addresses (num_ffis : Nat) (lc : Nat) (ld : Nat) :
    num_ffis ≤ LENGTH FFI_codes ∧ code_start_offset num_ffis + lc + ld ≤ memory_size →
      DISJOINT ag32_ffi_mem_domain (ag32_prog_addresses num_ffis lc ld) := by replayed

end ag32_machine_config
