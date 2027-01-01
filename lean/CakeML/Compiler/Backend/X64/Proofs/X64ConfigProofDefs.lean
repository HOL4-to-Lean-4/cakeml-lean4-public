import CakeML.Prelude.M22Library
import CakeML.Compiler.Backend.Proofs.LabToTargetProof
import CakeML.Compiler.Backend.Proofs.BackendProofDefs
import CakeML.Compiler.Backend.X64.X64Config
import CakeML.Compiler.Encoders.X64.X64Target
import CakeML.Prelude.M19Library
import CakeML.Compiler.Encoders.Asm.AsmProps
import CakeML.Compiler.Encoders.Asm.Asm
import CakeML.Compiler.Encoders.Asm.AsmSem
import CakeML.L3MachineCode.X64.Model.X64
import CakeML.Compiler.Backend.Semantics.TargetSem

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace x64_configProof
open HOL
open asmProps (target)
open targetSem (machine_config)
open x64 (MXCSR Zeflags Zreg exception x64_state)
open x64_target (x64_target)

/- HOL4: ∀mc.
    is_x64_machine_config mc ⇔
    mc.target = x64_target ∧ mc.len_reg = 6 ∧ mc.ptr_reg = 7 ∧ mc.len2_reg = 1 ∧ mc.ptr2_reg = 2 ∧
    mc.callee_saved_regs = [12; 13; 14] -/
def is_x64_machine_config (mc : machine_config (Fin 64) x64_state
  (word (Fin 64) ×
    (Zreg → word (Fin 64)) ×
      (word (Fin 3) → word (Fin 128)) ×
        (word (Fin 64) × word (Fin 8) → Prop) × (Zeflags → Option Prop) × MXCSR × exception)) : Prop :=
  machine_config.target mc = x64_target ∧
    machine_config.len_reg mc = 6 ∧
      machine_config.ptr_reg mc = 7 ∧
        machine_config.len2_reg mc = 1 ∧
          machine_config.ptr2_reg mc = 2 ∧ machine_config.callee_saved_regs mc = [12, 13, 14]

end x64_configProof
