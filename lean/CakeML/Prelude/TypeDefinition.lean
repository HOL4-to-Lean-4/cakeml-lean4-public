import CakeML.Prelude.Core

namespace HOL

/- HOL4: bool$TYPE_DEFINITION = λP rep.
  (!x' x''. rep x' = rep x'' ==> x' = x'') /\ (!x. P x = (?x'. x = rep x')) -/
def TYPE_DEFINITION {α β : Type} (P : α → Prop) (rep : β → α) : Prop :=
  (∀ a b, rep a = rep b → a = b) ∧ ∀ x, P x ↔ ∃ y, x = rep y

/-- The two inverse laws in a HOL4 datatype's ABSREP specification for the full carrier. -/
structure Aux.DatatypeBijection (α β : Type) where
  abs : α → β
  rep : β → α
  abs_rep : ∀ x, abs (rep x) = x
  rep_abs : ∀ r, rep (abs r) = r

end HOL
