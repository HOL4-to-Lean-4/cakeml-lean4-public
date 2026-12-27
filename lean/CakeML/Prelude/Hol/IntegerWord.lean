import CakeML.Prelude.M16Library

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace integer_word
open HOL

/- HOL4: ∀a b. word_sdiv a b = i2w (w2i a / w2i b) -/
def _root_.HOL.word_sdiv {α : Type} (a : word α) (b : word α) : word α := i2w (int_div (w2i a) (w2i b))

/- HOL4: ∀a b. word_smod a b = i2w (w2i a % w2i b) -/
def _root_.HOL.word_smod {α : Type} (a : word α) (b : word α) : word α := i2w (int_mod (w2i a) (w2i b))

end integer_word
