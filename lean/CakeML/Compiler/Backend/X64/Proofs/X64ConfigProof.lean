import CakeML.Prelude.M22Library
import CakeML.Compiler.Backend.X64.Proofs.X64ConfigProofDefs
import CakeML.Compiler.Backend.Proofs.LabToTargetProof
import CakeML.Compiler.Backend.Proofs.BackendProofDefs
import CakeML.Compiler.Backend.X64.X64Config
import CakeML.Compiler.Encoders.X64.Proofs.X64TargetProof
import CakeML.Compiler.Encoders.Asm.Asm
import CakeML.Semantics.Ast
import CakeML.Compiler.Backend.Backend
import CakeML.Semantics.Ffi.Ffi
import CakeML.Compiler.Backend.LabToTarget
import CakeML.Semantics.PrimTypes
import CakeML.Semantics.SemanticPrimitives
import CakeML.Semantics.Semantics
import CakeML.Semantics.Proofs.SemanticsProps
import CakeML.Compiler.Backend.Semantics.TargetSem
import CakeML.L3MachineCode.X64.Model.X64
import CakeML.Compiler.Encoders.X64.X64Target
import CakeML.Replay.EncoderProofsD2
import CakeML.Replay.EncoderProofsXC20
import CakeML.Replay.LoadProofs

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace x64_configProof
set_option autoImplicit false
open HOL
open asm (asm_config)
open ast (dec)
open backend (compile)
open backendProof (backend_config_ok mc_init_ok)
open ffi (Fail behaviour ffi_state ffiname)
open lab_to_target (shmem_info_num)
open lab_to_targetProof (mc_conf_ok)
open primTypes (prim_sem_env)
open semanticPrimitives (sem_env state v)
open semantics (semantics_prog)
open semanticsProps (extend_with_resource_limit)
open targetSem (installed machine_config machine_sem)
open x64 (MXCSR Zeflags Zreg exception x64_state)
open x64_config (x64_backend_config)
open x64_target (x64_config)

/- HOL4: backend_config_ok x64_config x64_backend_config -/
theorem x64_backend_config_ok : backend_config_ok x64_config x64_backend_config := by replayed

/- HOL4: is_x64_machine_config mc ⇒ mc_conf_ok mc -/
theorem x64_machine_config_ok (mc : machine_config (Fin 64) x64_state
  (word (Fin 64) ×
    (Zreg → word (Fin 64)) ×
      (word (Fin 3) → word (Fin 128)) ×
        (word (Fin 64) × word (Fin 8) → Prop) × (Zeflags → Option Prop) × MXCSR × exception)) :
    is_x64_machine_config mc → mc_conf_ok mc := by replayed

/- HOL4: is_x64_machine_config mc ⇒ mc_init_ok x64_config x64_backend_config mc -/
theorem x64_init_ok (mc : machine_config (Fin 64) x64_state
  (word (Fin 64) ×
    (Zreg → word (Fin 64)) ×
      (word (Fin 3) → word (Fin 128)) ×
        (word (Fin 64) × word (Fin 8) → Prop) × (Zeflags → Option Prop) × MXCSR × exception)) :
    is_x64_machine_config mc → mc_init_ok x64_config x64_backend_config mc := by replayed

/- HOL4: is_x64_machine_config mc ⇒ mc_conf_ok mc ∧ mc_init_ok x64_config x64_backend_config mc -/
theorem is_x64_machine_config_IMP (mc : machine_config (Fin 64) x64_state
  (word (Fin 64) ×
    (Zreg → word (Fin 64)) ×
      (word (Fin 3) → word (Fin 128)) ×
        (word (Fin 64) × word (Fin 8) → Prop) × (Zeflags → Option Prop) × MXCSR × exception)) :
    is_x64_machine_config mc → mc_conf_ok mc ∧ mc_init_ok x64_config x64_backend_config mc := by replayed

/- HOL4: is_x64_machine_config mc ⇒
  compile x64_config x64_backend_config prog = SOME (bytes,bitmaps,c') ⇒
  (let
     (s,env) = THE (prim_sem_env ffi)
   in
     ¬semantics_prog s env prog Fail ∧
     installed bytes cbspace bitmaps data_sp c'.lab_conf.ffi_names (6,1) mc c'.lab_conf.shmem_extra ms ⇒
     machine_sem mc ffi ms ⊆ extend_with_resource_limit (semantics_prog s env prog)) -/
theorem x64_compile_correct {ffiT : Type} [Nonempty ffiT] (mc : machine_config (Fin 64) x64_state
  (word (Fin 64) ×
    (Zreg → word (Fin 64)) ×
      (word (Fin 3) → word (Fin 128)) ×
        (word (Fin 64) × word (Fin 8) → Prop) × (Zeflags → Option Prop) × MXCSR × exception)) (prog : List dec) (bytes : List (word (Fin 8))) (bitmaps : List Nat) (c' : backend.config) (cbspace : Nat) (data_sp : Nat) (ms : x64_state) (ffi : ffi_state ffiT) :
    is_x64_machine_config mc →
      compile x64_config x64_backend_config prog = some (bytes, bitmaps, c') →
        let (s, env) := THE (prim_sem_env ffi);
        ¬semantics_prog s env prog Fail ∧
            installed bytes cbspace bitmaps data_sp (lab_to_target.config.ffi_names (backend.config.lab_conf c')) (6, 1)
              mc (lab_to_target.config.shmem_extra (backend.config.lab_conf c')) ms →
          SUBSET (machine_sem mc ffi ms) (extend_with_resource_limit (semantics_prog s env prog)) := by replayed

end x64_configProof
