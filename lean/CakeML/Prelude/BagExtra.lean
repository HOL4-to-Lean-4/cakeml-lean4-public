/-
  HOL4 library: further constants of bag (HOL4 src/bag/bagScript.sml), added by milestone 7.
-/
import CakeML.Prelude.BagOrder

noncomputable section
open Classical
namespace HOL

/- HOL4: bag$BAG_INN: BAG_INN (e:'a) n b <=> b e >= n -/
def BAG_INN {α : Type} (e : α) (n : Nat) (b : bag α) : Prop := b e ≥ n
/- HOL4: bag$SUB_BAG: SUB_BAG b1 b2 = !x n. BAG_INN x n b1 ==> BAG_INN x n b2 -/
def SUB_BAG {α : Type} (b1 b2 : bag α) : Prop := ∀ x n, BAG_INN x n b1 → BAG_INN x n b2
/- HOL4: bag$BAG_DIFF: BAG_DIFF b1 (b2:'a bag) = \x. b1 x - b2 x -/
def BAG_DIFF {α : Type} (b1 b2 : bag α) : bag α := fun x => b1 x - b2 x
/- HOL4: bag$EL_BAG: EL_BAG (e:'a) = BAG_INSERT e EMPTY_BAG -/
def EL_BAG {α : Type} (e : α) : bag α := BAG_INSERT e EMPTY_BAG
/- HOL4: bag$SET_OF_BAG: SET_OF_BAG (b:'a->num) = \x. BAG_IN x b -/
def SET_OF_BAG {α : Type} (b : bag α) : set α := fun x => BAG_IN x b
/- HOL4: bag$BAG_OF_SET: BAG_OF_SET (P:'a->bool) = \x. if x IN P then 1 else 0 -/
def BAG_OF_SET {α : Type} (P : set α) : bag α := fun x => if x ∈ P then 1 else 0
/- HOL4: bag$BAG_FILTER_DEF: BAG_FILTER P (b :'a bag) : 'a bag = \e. if P e then b e else 0 -/
def BAG_FILTER {α : Type} (P : α → Prop) (b : bag α) : bag α := fun e => if P e then b e else 0
/- HOL4: bag$BAG_EVERY: BAG_EVERY P b = !e. BAG_IN e b ==> P e -/
def BAG_EVERY {α : Type} (P : α → Prop) (b : bag α) : Prop := ∀ e, BAG_IN e b → P e

end HOL
