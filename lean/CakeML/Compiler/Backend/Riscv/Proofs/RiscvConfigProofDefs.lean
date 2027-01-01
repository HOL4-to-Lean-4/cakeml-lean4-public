import CakeML.Prelude.M22Library
import CakeML.Compiler.Backend.Proofs.BackendProofDefs
import CakeML.Compiler.Backend.Riscv.RiscvConfig
import CakeML.Compiler.Backend.Proofs.LabToTargetProof
import CakeML.Compiler.Encoders.Riscv.RiscvTarget
import CakeML.Prelude.M19Library
import CakeML.Compiler.Encoders.Asm.AsmProps
import CakeML.Compiler.Encoders.Asm.Asm
import CakeML.Compiler.Encoders.Asm.AsmSem
import CakeML.Misc.Misc
import CakeML.L3MachineCode.Riscv.Model.Riscv
import CakeML.Compiler.Backend.Semantics.TargetSem

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace riscv_configProof
open HOL
open asmProps (target)
open riscv (TransferControl exception riscv_state)
open riscv_target (riscv_target)
open targetSem (machine_config)

/- HOL4: ∀mc.
    is_riscv_machine_config mc ⇔
    mc.target = riscv_target ∧ mc.len_reg = 11 ∧ mc.ptr_reg = 10 ∧ mc.len2_reg = 13 ∧ mc.ptr2_reg = 12 ∧
    mc.callee_saved_regs = [24; 25; 26] -/
def is_riscv_machine_config (mc : machine_config (Fin 64) riscv_state
  (word (Fin 5) ×
    word (Fin 2) ×
      Option TransferControl ×
        exception × (word (Fin 5) → word (Fin 64)) × (word (Fin 64) × word (Fin 8) → Prop) × word (Fin 64))) : Prop :=
  machine_config.target mc = riscv_target ∧
    machine_config.len_reg mc = 11 ∧
      machine_config.ptr_reg mc = 10 ∧
        machine_config.len2_reg mc = 13 ∧
          machine_config.ptr2_reg mc = 12 ∧ machine_config.callee_saved_regs mc = [24, 25, 26]

end riscv_configProof
