import CakeML.L3MachineCode.X64.Model.X64

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace x64_step
open HOL
open x64 (exception x64_next x64_state)

/- HOL4: ∀s0. NextStateX64 s0 = (let s1 = x64_next s0 in if s1.exception = NoException then SOME s1 else NONE) -/
def NextStateX64 (s0 : x64_state) : Option x64_state :=
  let s1 := x64_next s0;
  if x64_state.exception s1 = exception.NoException then some s1 else none

end x64_step
