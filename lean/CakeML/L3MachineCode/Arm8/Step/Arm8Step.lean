import CakeML.L3MachineCode.Arm8.Model.Arm8

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace arm8_step
open HOL
open arm8 (Next arm8_state exception)

/- HOL4: ∀s0. NextStateARM8 s0 = (let s1 = Next s0 in if s1.exception = NoException then SOME s1 else NONE) -/
def NextStateARM8 (s0 : arm8_state) : Option arm8_state :=
  let s1 := Next s0;
  if arm8_state.exception s1 = exception.NoException then some s1 else none

end arm8_step
