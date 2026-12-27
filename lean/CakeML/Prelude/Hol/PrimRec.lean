import CakeML.Prelude.M16Library

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace prim_rec
open HOL

/- HOL4: (∀v f. num_CASE 0 v f = v) ∧ ∀n v f. num_CASE (SUC n) v f = f n -/
def _root_.HOL.prim_rec_num_CASE {α : Type} : Nat → α → (Nat → α) → α
  | 0, v, f => v
  | Nat.succ n, v, f => f n

end prim_rec
