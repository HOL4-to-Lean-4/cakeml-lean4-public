import CakeML.Prelude.M22Library
import CakeML.Compiler.Backend.Riscv.Proofs.RiscvConfigProofDefs
import CakeML.Compiler.Backend.Proofs.BackendProofDefs
import CakeML.Compiler.Backend.Riscv.RiscvConfig
import CakeML.Compiler.Backend.Proofs.LabToTargetProof
import CakeML.Compiler.Encoders.Riscv.Proofs.RiscvTargetProof
import CakeML.Compiler.Encoders.Asm.Asm
import CakeML.Semantics.Ast
import CakeML.Compiler.Backend.Backend
import CakeML.Semantics.Ffi.Ffi
import CakeML.Compiler.Backend.LabToTarget
import CakeML.Semantics.PrimTypes
import CakeML.L3MachineCode.Riscv.Model.Riscv
import CakeML.Compiler.Encoders.Riscv.RiscvTarget
import CakeML.Semantics.SemanticPrimitives
import CakeML.Semantics.Semantics
import CakeML.Semantics.Proofs.SemanticsProps
import CakeML.Compiler.Backend.Semantics.TargetSem
import CakeML.Replay.EncoderProofsD2
import CakeML.Replay.EncoderProofsG26
import CakeML.Replay.LoadProofs

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace riscv_configProof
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
open riscv (TransferControl exception riscv_state)
open riscv_config (riscv_backend_config)
open riscv_target (riscv_config)
open semanticPrimitives (sem_env state v)
open semantics (semantics_prog)
open semanticsProps (extend_with_resource_limit)
open targetSem (installed machine_config machine_sem)

/- HOL4: backend_config_ok riscv_config riscv_backend_config -/
theorem riscv_backend_config_ok : backend_config_ok riscv_config riscv_backend_config := by replayed

/- HOL4: is_riscv_machine_config mc ⇒ mc_conf_ok mc -/
theorem riscv_machine_config_ok (mc : machine_config (Fin 64) riscv_state
  (word (Fin 5) ×
    word (Fin 2) ×
      Option TransferControl ×
        exception × (word (Fin 5) → word (Fin 64)) × (word (Fin 64) × word (Fin 8) → Prop) × word (Fin 64))) :
    is_riscv_machine_config mc → mc_conf_ok mc := by replayed

/- HOL4: is_riscv_machine_config mc ⇒ mc_init_ok riscv_config riscv_backend_config mc -/
theorem riscv_init_ok (mc : machine_config (Fin 64) riscv_state
  (word (Fin 5) ×
    word (Fin 2) ×
      Option TransferControl ×
        exception × (word (Fin 5) → word (Fin 64)) × (word (Fin 64) × word (Fin 8) → Prop) × word (Fin 64))) :
    is_riscv_machine_config mc → mc_init_ok riscv_config riscv_backend_config mc := by replayed

/- HOL4: is_riscv_machine_config mc ⇒
  compile riscv_config riscv_backend_config prog = SOME (bytes,bitmaps,c') ⇒
  (let
     (s,env) = THE (prim_sem_env ffi)
   in
     ¬semantics_prog s env prog Fail ∧
     installed bytes cbspace bitmaps data_sp c'.lab_conf.ffi_names (11,13) mc c'.lab_conf.shmem_extra ms ⇒
     machine_sem mc ffi ms ⊆ extend_with_resource_limit (semantics_prog s env prog)) -/
theorem riscv_compile_correct {ffiT : Type} [Nonempty ffiT] (mc : machine_config (Fin 64) riscv_state
  (word (Fin 5) ×
    word (Fin 2) ×
      Option TransferControl ×
        exception × (word (Fin 5) → word (Fin 64)) × (word (Fin 64) × word (Fin 8) → Prop) × word (Fin 64))) (prog : List dec) (bytes : List (word (Fin 8))) (bitmaps : List Nat) (c' : backend.config) (cbspace : Nat) (data_sp : Nat) (ms : riscv_state) (ffi : ffi_state ffiT) :
    is_riscv_machine_config mc →
      compile riscv_config riscv_backend_config prog = some (bytes, bitmaps, c') →
        let (s, env) := THE (prim_sem_env ffi);
        ¬semantics_prog s env prog Fail ∧
            installed bytes cbspace bitmaps data_sp (lab_to_target.config.ffi_names (backend.config.lab_conf c')) (11, 13)
              mc (lab_to_target.config.shmem_extra (backend.config.lab_conf c')) ms →
          SUBSET (machine_sem mc ffi ms) (extend_with_resource_limit (semantics_prog s env prog)) := by replayed

end riscv_configProof
