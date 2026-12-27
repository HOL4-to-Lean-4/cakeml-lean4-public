import CakeML.Prelude.M16Library

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace backend_x64_eval
open HOL
open ast (dec)

/- HOL4: prog = [] -/
def prog : List dec := []

end backend_x64_eval
