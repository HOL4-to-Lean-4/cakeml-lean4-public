import CakeML.Prelude.M22Library
import CakeML.Compiler.Backend.Proofs.BackendProofDefs
import CakeML.Compiler.Backend.Mips.MipsConfig
import CakeML.Compiler.Backend.Proofs.LabToTargetProof
import CakeML.Compiler.Encoders.Mips.MipsTarget
import CakeML.Prelude.M19Library
import CakeML.Compiler.Encoders.Asm.AsmProps
import CakeML.Compiler.Encoders.Asm.AsmSem
import CakeML.L3MachineCode.Mips.Model.Mips
import CakeML.Misc.Misc
import CakeML.Compiler.Backend.Semantics.TargetSem

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace mips_configProof
open HOL
open asmProps (target)
open mips (ConfigRegister exception mips_state)
open mips_target (mips_target)
open targetSem (machine_config)

/- HOL4: ∀mc.
    is_mips_machine_config mc ⇔
    mc.target = mips_target ∧ mc.len_reg = 5 ∧ mc.ptr_reg = 4 ∧ mc.len2_reg = 7 ∧ mc.ptr2_reg = 6 ∧
    mc.callee_saved_regs = [21; 22; 23] -/
def is_mips_machine_config (mc : machine_config (Fin 64) mips_state
  (ConfigRegister ×
    Prop ×
      Prop ×
        Prop ×
          Prop ×
            word (Fin 2) ×
              word (Fin 8) ×
                Prop ×
                  Option (Option (word (Fin 64))) ×
                    Option (Prop × word (Fin 64)) ×
                      exception ×
                        (word (Fin 5) → word (Fin 64)) ×
                          Option (word (Fin 64)) ×
                            Option (word (Fin 64)) ×
                              (word (Fin 5) → word (Fin 64)) × (word (Fin 64) × word (Fin 8) → Prop) × word (Fin 64))) : Prop :=
  machine_config.target mc = mips_target ∧
    machine_config.len_reg mc = 5 ∧
      machine_config.ptr_reg mc = 4 ∧
        machine_config.len2_reg mc = 7 ∧
          machine_config.ptr2_reg mc = 6 ∧ machine_config.callee_saved_regs mc = [21, 22, 23]

end mips_configProof
