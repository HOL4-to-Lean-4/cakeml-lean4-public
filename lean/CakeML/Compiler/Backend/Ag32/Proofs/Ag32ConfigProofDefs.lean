import CakeML.Prelude.M22Library
import CakeML.Compiler.Backend.Proofs.LabToTargetProof
import CakeML.Compiler.Backend.Proofs.BackendProofDefs
import CakeML.Compiler.Backend.Ag32.Ag32Config
import CakeML.Compiler.Encoders.Ag32.Ag32Target
import CakeML.Compiler.Encoders.Ag32.Ag32
import CakeML.Compiler.Encoders.Asm.AsmProps
import CakeML.Compiler.Encoders.Asm.AsmSem
import CakeML.Misc.Misc
import CakeML.Compiler.Backend.Semantics.TargetSem

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace ag32_configProof
open HOL
open ag32 (ag32_state)
open ag32_target (ag32_target)
open asmProps (target)
open targetSem (machine_config)

/- HOL4: ∀mc.
    is_ag32_machine_config mc ⇔
    mc.target = ag32_target ∧ mc.ptr_reg = 1 ∧ mc.len_reg = 2 ∧ mc.ptr2_reg = 3 ∧ mc.len2_reg = 4 ∧
    mc.callee_saved_regs = [60; 61; 62] -/
def is_ag32_machine_config (mc : machine_config (Fin 32) ag32_state
  (word (Fin 32) × (word (Fin 6) → word (Fin 32)) × (word (Fin 32) × word (Fin 8) → Prop) × Prop × Prop)) : Prop :=
  machine_config.target mc = ag32_target ∧
    machine_config.ptr_reg mc = 1 ∧
      machine_config.len_reg mc = 2 ∧
        machine_config.ptr2_reg mc = 3 ∧
          machine_config.len2_reg mc = 4 ∧ machine_config.callee_saved_regs mc = [60, 61, 62]

end ag32_configProof
