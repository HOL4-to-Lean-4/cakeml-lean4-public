import CakeML.Prelude.PredSet

noncomputable section
open Classical
namespace HOL

/- HOL4: bag$BAG_INSERT (e:'a) b = (\x. if (x = e) then b e + 1 else b x) -/
def BAG_INSERT {α : Type} (e : α) (b : bag α) : bag α :=
  fun x => if x = e then b e + 1 else b x

/- HOL4: bag$FINITE_BAG (b:'a->num) =
     !P. P EMPTY_BAG /\ (!b. P b ==> (!e. P (BAG_INSERT e b))) ==> P b -/
def FINITE_BAG {α : Type} (b : bag α) : Prop :=
  ∀ P : bag α → Prop, P EMPTY_BAG ∧ (∀ a, P a → ∀ e, P (BAG_INSERT e a)) → P b

/- HOL4: bag$mlt1 r b1 b2 <=> FINITE_BAG b1 /\ FINITE_BAG b2 /\
    ?e rep res. (b1 = rep + res) /\ (b2 = res + {|e|}) /\
                !e'. BAG_IN e' rep ==> r e' e -/
def mlt1 {α : Type} (r : α → α → Prop) (b₁ b₂ : bag α) : Prop :=
  FINITE_BAG b₁ ∧ FINITE_BAG b₂ ∧ ∃ e rep res,
    b₁ = BAG_UNION rep res ∧ b₂ = BAG_UNION res (BAG_INSERT e EMPTY_BAG) ∧
    ∀ x, BAG_IN x rep → r x e

/- HOL4: bag$mlt = λR. TC (mlt1 R) -/
abbrev mlt {α : Type} (r : α → α → Prop) := TC (mlt1 r)

/- HOL4: tcallUnif overload BAG_OF_LIST = FOLDR BAG_INSERT EMPTY_BAG -/
abbrev BAG_OF_LIST {α : Type} (xs : List α) : bag α := xs.foldr BAG_INSERT EMPTY_BAG

end HOL
end
