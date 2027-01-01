import CakeML.Prelude.M22Library
import CakeML.Compiler.Backend.Proofs.LabToTargetProof
import CakeML.Compiler.Backend.Proofs.BackendProofDefs
import CakeML.Compiler.Backend.Arm8.Arm8Config
import CakeML.Compiler.Encoders.Arm8.Arm8Target
import CakeML.Prelude.M19Library
import CakeML.Compiler.Encoders.Asm.AsmProps
import CakeML.L3MachineCode.Arm8.Model.Arm8
import CakeML.Compiler.Encoders.Asm.Asm
import CakeML.Compiler.Backend.Semantics.TargetSem

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace arm8_configProof
open HOL
open arm8 (ProcState SCTLRType TCR_EL1 arm8_state exception)
open arm8_target (arm8_target)
open asmProps (target)
open targetSem (machine_config)

/- HOL4: ∀mc.
    is_arm8_machine_config mc ⇔
    mc.target = arm8_target ∧ mc.len_reg = 1 ∧ mc.ptr_reg = 0 ∧ mc.len2_reg = 3 ∧ mc.ptr2_reg = 2 ∧
    mc.callee_saved_regs = [19; 20; 21; 22; 23; 24; 25; 26; 27; 28] -/
def is_arm8_machine_config (mc : machine_config (Fin 64) arm8_state
  (ProcState ×
    SCTLRType ×
      TCR_EL1 ×
        exception ×
          (word (Fin 5) → word (Fin 64)) ×
            (word (Fin 5) → word (Fin 64)) × word (Fin 32) × (word (Fin 64) × word (Fin 8) → Prop) × word (Fin 64))) : Prop :=
  machine_config.target mc = arm8_target ∧
    machine_config.len_reg mc = 1 ∧
      machine_config.ptr_reg mc = 0 ∧
        machine_config.len2_reg mc = 3 ∧
          machine_config.ptr2_reg mc = 2 ∧
            machine_config.callee_saved_regs mc = [19, 20, 21, 22, 23, 24, 25, 26, 27, 28]

end arm8_configProof
