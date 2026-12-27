import CakeML.Prelude.M16Library
import CakeML.Prelude.MillerRabin

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace state_transformer
open HOL

/- HOL4: ∀j i a. FOR (i,j,a) = if i = j then a i else do u <- a i; FOR (if i < j then i + 1 else i − 1,j,a) od -/
def _root_.HOL.FOR {state : Type} : Nat × Nat × (Nat → state → Unit × state) → state → Unit × state
  | (i, j, a) =>
    if i = j then a i else BIND (a i) fun u => FOR (if i < j then i + (1 : Nat) else i - (1 : Nat), j, a)
  termination_by x => (x.1 - x.2.1) + (x.2.1 - x.1)
  decreasing_by simp_wf; split <;> omega

/- HOL4: (∀a. FOREACH ([],a) = UNIT ()) ∧ ∀t h a. FOREACH (h::t,a) = do u <- a h; FOREACH (t,a) od -/
def _root_.HOL.FOREACH {α state : Type} : List α × (α → state → Unit × state) → state → Unit × state
  | ([], a) => UNIT PUnit.unit
  | (h :: t, a) => BIND (a h) fun u => FOREACH (t, a)

end state_transformer
