import CakeML.Prelude.PatternMatches

namespace Aux.M16PartZD
open HOL

theorem rowCond {α β : Type} (pat : α → β) (g : α → Prop) (v : β) :
    PMATCH_ROW_COND pat g v = fun x => pat x = v ∧ g x := rfl

theorem noChoice {α : Type} : option_some (fun _ : α => False) = none := by
  simp [option_some]

theorem unitChoice : option_some (fun _ : Unit => True) = some () := by
  simp [option_some]

theorem eqChoice {α : Type} (a : α) : option_some (fun x => x = a) = some a := by
  have h : ∃ x, x = a := ⟨a, rfl⟩
  rw [option_some, dif_pos h]
  exact congrArg some (Classical.epsilon_spec h)

theorem pairEq {α β : Type} (p : α × β) (a : α) (b : β) :
    (p.1 = a ∧ p.2 = b) ↔ p = (a, b) := by
  cases p
  simp

end Aux.M16PartZD
