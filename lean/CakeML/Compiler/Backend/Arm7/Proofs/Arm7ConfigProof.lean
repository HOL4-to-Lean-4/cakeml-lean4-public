import CakeML.Prelude.M22Library
import CakeML.Compiler.Backend.Arm7.Proofs.Arm7ConfigProofDefs
import CakeML.Compiler.Backend.Proofs.BackendProofDefs
import CakeML.Compiler.Backend.Arm7.Arm7Config
import CakeML.Compiler.Backend.Proofs.LabToTargetProof
import CakeML.Compiler.Encoders.Arm7.Proofs.Arm7TargetProof
import CakeML.L3MachineCode.Arm.Model.Arm
import CakeML.Compiler.Encoders.Arm7.Arm7Target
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
import CakeML.Replay.EncoderProofsD2
import CakeML.Replay.EncoderProofsK26
import CakeML.Replay.LoadProofs

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace arm7_configProof
set_option autoImplicit false
open HOL
open arm (Architecture Extensions FPSCR PSR VFPExtension arm_state exception)
open arm7_config (arm7_backend_config)
open arm7_target (arm7_config)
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

/- HOL4: backend_config_ok arm7_config arm7_backend_config -/
theorem arm7_backend_config_ok : backend_config_ok arm7_config arm7_backend_config := by replayed

/- HOL4: is_arm7_machine_config mc ⇒ mc_conf_ok mc -/
theorem arm7_machine_config_ok (mc : machine_config (Fin 32) arm_state
  (PSR ×
    FPSCR ×
      Architecture ×
        (Extensions → Prop) ×
          VFPExtension ×
            exception ×
              (word (Fin 4) → word (Fin 32)) × (word (Fin 5) → word (Fin 64)) × (word (Fin 32) × word (Fin 8) → Prop))) :
    is_arm7_machine_config mc → mc_conf_ok mc := by replayed

/- HOL4: is_arm7_machine_config mc ⇒ mc_init_ok arm7_config arm7_backend_config mc -/
theorem arm7_init_ok (mc : machine_config (Fin 32) arm_state
  (PSR ×
    FPSCR ×
      Architecture ×
        (Extensions → Prop) ×
          VFPExtension ×
            exception ×
              (word (Fin 4) → word (Fin 32)) × (word (Fin 5) → word (Fin 64)) × (word (Fin 32) × word (Fin 8) → Prop))) :
    is_arm7_machine_config mc → mc_init_ok arm7_config arm7_backend_config mc := by replayed

/- HOL4: is_arm7_machine_config mc ⇒
  compile arm7_config arm7_backend_config prog = SOME (bytes,bitmaps,c') ⇒
  (let
     (s,env) = THE (prim_sem_env ffi)
   in
     ¬semantics_prog s env prog Fail ∧
     installed bytes cbspace bitmaps data_sp c'.lab_conf.ffi_names (1,3) mc c'.lab_conf.shmem_extra ms ⇒
     machine_sem mc ffi ms ⊆ extend_with_resource_limit (semantics_prog s env prog)) -/
theorem arm7_compile_correct {ffiT : Type} [Nonempty ffiT] (mc : machine_config (Fin 32) arm_state
  (PSR ×
    FPSCR ×
      Architecture ×
        (Extensions → Prop) ×
          VFPExtension ×
            exception ×
              (word (Fin 4) → word (Fin 32)) × (word (Fin 5) → word (Fin 64)) × (word (Fin 32) × word (Fin 8) → Prop))) (prog : List dec) (bytes : List (word (Fin 8))) (bitmaps : List Nat) (c' : backend.config) (cbspace : Nat) (data_sp : Nat) (ms : arm_state) (ffi : ffi_state ffiT) :
    is_arm7_machine_config mc →
      compile arm7_config arm7_backend_config prog = some (bytes, bitmaps, c') →
        let (s, env) := THE (prim_sem_env ffi);
        ¬semantics_prog s env prog Fail ∧
            installed bytes cbspace bitmaps data_sp (lab_to_target.config.ffi_names (backend.config.lab_conf c')) (1, 3)
              mc (lab_to_target.config.shmem_extra (backend.config.lab_conf c')) ms →
          SUBSET (machine_sem mc ffi ms) (extend_with_resource_limit (semantics_prog s env prog)) := by replayed

end arm7_configProof
