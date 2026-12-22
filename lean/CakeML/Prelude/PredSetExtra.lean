/-
  HOL4 library constants added in milestone 2 (Candle): bool$?! (EXISTS_UNIQUE),
  pred_set$CHOICE, pred_set$REST and list$SET_TO_LIST.
  Everything lives in `namespace HOL` under the HOL4 constant name (see CONVENTIONS.md, milestone 2).
-/
import CakeML.Prelude.PredSet
open Classical

noncomputable section

namespace HOL

/- HOL4: bool$?! (EXISTS_UNIQUE_DEF, written `?!x. P x` / `∃!x. P x`):
     $?! = \P. $? P /\ !x y. P x /\ P y ==> (x = y) -/
def EXISTS_UNIQUE {α : Type} (P : α → Prop) : Prop :=
  (∃ x, P x) ∧ ∀ x y, P x → P y → x = y

/-- The value of `CHOICE s`. HOL4 introduces `CHOICE` by `new_specification` from
    `?CHOICE. !s. ~(s = EMPTY) ==> (CHOICE s) IN s`, so only that property is known:
    this opaque function returns, for every set, some unknown element that lies in the set
    whenever the set is not empty (nothing is known about the value for the empty set, and the
    values for different sets are unrelated). -/
opaque CHOICE_pick {α : Type} [Nonempty α] (s : set α) : {x : α // s ≠ EMPTY → x ∈ s} :=
  ⟨Classical.epsilon (fun x => x ∈ s), fun h => by
    apply Classical.epsilon_spec
    apply Classical.byContradiction
    intro hn
    apply h
    funext x
    exact propext ⟨fun hx => hn ⟨x, hx⟩, False.elim⟩⟩

/- HOL4: pred_set$CHOICE (new_specification CHOICE_DEF):
     !s. ~(s = EMPTY) ==> (CHOICE s) IN s -/
def CHOICE {α : Type} [Nonempty α] (s : set α) : α := (CHOICE_pick s).val

/- HOL4: pred_set$REST (REST_DEF): REST (s:'a set) = s DELETE (CHOICE s) -/
def REST {α : Type} [Nonempty α] (s : set α) : set α := DELETE s (CHOICE s)

end HOL

namespace Aux
open HOL

/-- Helper for `SET_TO_LIST` (not a HOL4 constant): the HOL4 recursion unfolded `n` times. -/
def SET_TO_LIST_fuel {α : Type} [Nonempty α] : Nat → set α → List α
  | 0, _ => []
  | n + 1, s => if s = EMPTY then [] else CHOICE s :: SET_TO_LIST_fuel n (REST s)

end Aux

namespace HOL

/- HOL4: list$SET_TO_LIST (recursion justified by `measure CARD`):
     SET_TO_LIST s =
       if FINITE s then
          if s={} then []
          else CHOICE s :: SET_TO_LIST (REST s)
       else ARB
   For a finite set the recursion stops after exactly `CARD s` steps (`CARD (REST s) = CARD s - 1`
   for a finite non-empty `s`), so the HOL4 recursion is unfolded `CARD s` times. -/
def SET_TO_LIST {α : Type} [Nonempty α] (s : set α) : List α :=
  if FINITE s then Aux.SET_TO_LIST_fuel (CARD s) s else ARB

end HOL

end
