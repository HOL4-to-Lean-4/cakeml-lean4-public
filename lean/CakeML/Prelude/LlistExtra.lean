/-
  HOL4 library: further constants of llist (HOL4 src/coalgebras/llistScript.sml), added by milestone 7.
-/
import CakeML.Prelude.Llist

noncomputable section
open Classical
namespace HOL

/- HOL4: llist$LDROP: (LDROP 0 ll = SOME ll) /\ (LDROP (SUC n) ll = OPTION_JOIN (OPTION_MAP (LDROP n) (LTL ll))) -/
def LDROP {α : Type} : Nat → llist α → Option (llist α)
  | 0, ll => some ll
  | n + 1, ll => OPTION_JOIN (OPTION_MAP (LDROP n) (LTL ll))

/- HOL4: llist$always (coinductive): !h t. P (h:::t) /\ always P t ==> always P (h:::t).
   The greatest such predicate: `always P ll` holds iff `ll` is in some set closed backwards under the rule. -/
def always {α : Type} (P : llist α → Prop) (ll : llist α) : Prop :=
  ∃ Q : llist α → Prop, Q ll ∧ ∀ l, Q l → ∃ h t, l = LCONS h t ∧ P (LCONS h t) ∧ Q t

end HOL
