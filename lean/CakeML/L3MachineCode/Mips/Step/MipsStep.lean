import CakeML.L3MachineCode.Mips.Model.Mips

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace mips_step
open HOL
open mips (Next exception mips_state)

/- HOL4: ∀s0. NextStateMIPS s0 = (let s1 = Next s0 in if s1.exception = NoException then SOME s1 else NONE) -/
def NextStateMIPS (s0 : mips_state) : Option mips_state :=
  let s1 := Next s0;
  if mips_state.exception s1 = exception.NoException then some s1 else none

end mips_step
