import CakeML.Prelude.M22Library
import CakeML.Compiler.Backend.Proofs.BackendProofDefs
import CakeML.Compiler.Backend.Arm7.Arm7Config
import CakeML.Compiler.Backend.Proofs.LabToTargetProof
import CakeML.Compiler.Encoders.Arm7.Arm7Target
import CakeML.Prelude.M19Library
import CakeML.Compiler.Encoders.Asm.AsmProps
import CakeML.L3MachineCode.Arm.Model.Arm
import CakeML.Compiler.Encoders.Asm.Asm
import CakeML.Compiler.Encoders.Asm.AsmSem
import CakeML.Misc.Misc
import CakeML.Compiler.Backend.Semantics.TargetSem

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace arm7_configProof
open HOL
open arm (Architecture Extensions FPSCR PSR VFPExtension arm_state exception)
open arm7_target (arm7_target)
open asmProps (target)
open targetSem (machine_config)

/- HOL4: ∀mc.
    is_arm7_machine_config mc ⇔
    mc.target = arm7_target ∧ mc.len_reg = 1 ∧ mc.ptr_reg = 0 ∧ mc.len2_reg = 3 ∧ mc.ptr2_reg = 2 ∧
    mc.callee_saved_regs = [8; 10; 11] -/
def is_arm7_machine_config (mc : machine_config (Fin 32) arm_state
  (PSR ×
    FPSCR ×
      Architecture ×
        (Extensions → Prop) ×
          VFPExtension ×
            exception ×
              (word (Fin 4) → word (Fin 32)) × (word (Fin 5) → word (Fin 64)) × (word (Fin 32) × word (Fin 8) → Prop))) : Prop :=
  machine_config.target mc = arm7_target ∧
    machine_config.len_reg mc = 1 ∧
      machine_config.ptr_reg mc = 0 ∧
        machine_config.len2_reg mc = 3 ∧
          machine_config.ptr2_reg mc = 2 ∧ machine_config.callee_saved_regs mc = [8, 10, 11]

end arm7_configProof
