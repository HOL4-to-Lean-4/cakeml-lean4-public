/-
  HOL4 library: further constants of bag (HOL4 src/bag/bagScript.sml) and container
  (HOL4 src/finite_maps/containerScript.sml), added by milestone 9.
-/
import CakeML.Prelude.BagExtra

noncomputable section
open Classical
namespace HOL

/- HOL4: bag$BAG_CARD_RELn: BAG_CARD_RELn (b:'a->num) n =
      !P. P EMPTY_BAG 0 /\
          (!b n. P b n ==> (!e. P (BAG_INSERT e b) (SUC n))) ==>
          P b n -/
def BAG_CARD_RELn {α : Type} (b : bag α) (n : Nat) : Prop :=
  ∀ P : bag α → Nat → Prop,
    P EMPTY_BAG 0 ∧ (∀ b n, P b n → ∀ e, P (BAG_INSERT e b) (n + 1)) → P b n

/-- Unspecified value of `BAG_CARD b` for a bag that is not finite. -/
opaque BAG_CARD_unspec {α : Type} : bag α → Nat

/- HOL4: bag$BAG_CARD (a specification):
     !b. FINITE_BAG b ==> !n. (BAG_CARD b = n) = BAG_CARD_RELn b n
   On a finite bag exactly one number satisfies the relation, so the choice below is determined. HOL4 leaves
   the value on other bags open. -/
def BAG_CARD {α : Type} (b : bag α) : Nat :=
  if FINITE_BAG b then Classical.epsilon (BAG_CARD_RELn b) else BAG_CARD_unspec b

/- HOL4: bag$BAG_IMAGE_DEF: BAG_IMAGE f b = \e. let sb = BAG_FILTER (\e0. f e0 = e) b
                        in
                            if FINITE_BAG sb then BAG_CARD sb
                            else 1 -/
def BAG_IMAGE {α β : Type} (f : α → β) (b : bag α) : bag β := fun e =>
  let sb := BAG_FILTER (fun e0 => f e0 = e) b
  if FINITE_BAG sb then BAG_CARD sb else 1

/- HOL4: container$LIST_TO_BAG_def: (LIST_TO_BAG [] = {||})
 /\  (LIST_TO_BAG (h::t) = BAG_INSERT h (LIST_TO_BAG t)) -/
def LIST_TO_BAG {α : Type} : List α → bag α
  | [] => EMPTY_BAG
  | h :: t => BAG_INSERT h (LIST_TO_BAG t)

end HOL
