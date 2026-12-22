/-
  Helper for HOL4 `new_specification` constants (not a HOL4 constant), added by milestone 7.
-/
import CakeML.Prelude.Core

noncomputable section
open Classical
namespace HOL

/-- Some value satisfying `P`, provided one exists. Nothing else can be proved about the value, which is the
    status HOL4 gives to a constant introduced by `new_specification`. For a function constant, `P` is the
    specification of the whole function, so values at different arguments stay unrelated.
    Opaque: a transparent choice would be provably equal to a value of `HOL.SELECT`. -/
opaque Aux.specPick {α : Type} [Nonempty α] (P : α → Prop) : { x : α // (∃ y, P y) → P x } :=
  ⟨Classical.epsilon P, fun h => Classical.epsilon_spec h⟩

end HOL
