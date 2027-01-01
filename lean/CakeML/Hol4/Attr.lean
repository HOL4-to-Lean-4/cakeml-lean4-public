import Lean
open Lean Meta
/-- the standard simplifier set of HOL4 (`srw_ss`), as far as the release needs it -/
register_simp_attr hol_ss
initialize holLog : IO.Ref (Array String) ← IO.mkRef #[]

/-- HOL4's `(λ(a, b). f a b) p` as Lean's `match` -/
def Hol4.pairMatch {α β γ : Type} (f : α → β → γ) (p : α × β) : γ := match p with | (a, b) => f a b

namespace Hol4Facts
theorem forall_or1 {α : Type} {a : α} {Q P : α → Prop} : (∀ x, (x = a ∨ Q x) → P x) ↔ (P a ∧ ∀ x, Q x → P x) := by grind
theorem forall_or2 {α β : Type} {a : α} {b : β} {Q P : α → β → Prop} : (∀ x y, (x = a ∧ y = b ∨ Q x y) → P x y) ↔ (P a b ∧ ∀ x y, Q x y → P x y) := by grind
theorem forall_or3 {α β γ : Type} {a : α} {b : β} {c : γ} {Q P : α → β → γ → Prop} : (∀ x y z, (x = a ∧ y = b ∧ z = c ∨ Q x y z) → P x y z) ↔ (P a b c ∧ ∀ x y z, Q x y z → P x y z) := by grind
end Hol4Facts
/-- order between numbers, decided by the assumptions -/
register_simp_attr hol_arith

/-- The commands of the first theories stay as they were when their proofs were written; later theories set this option. -/
register_option hol4.v2 : Bool := { defValue := false, descr := "HOL4 commands: use each part of a theorem `A ∧ B` as a rule, induction for functions that call each other, bare constructors in patterns" }
/-- set by the theories written after `hol4.v2` -/
register_option hol4.v3 : Bool := { defValue := false, descr := "HOL4 commands: `f_def` holds the clauses of all functions defined together with `f`, `gvs` simplifies again after it has replaced a variable, bare names of other theories in terms" }
/-- set by the theories written after `hol4.v3` -/
register_option hol4.v4 : Bool := { defValue := false, descr := "HOL4 commands: the simplifier also gets each fact with its left side in simplified form" }
/-- set by the theories written after `hol4.v4` -/
register_option hol4.v5 : Bool := { defValue := false, descr := "HOL4 commands: `fs` and `rw` make cases from assumptions `A ∨ B`, words and integers are split as in HOL4, steps that only fit after a small change of form" }
