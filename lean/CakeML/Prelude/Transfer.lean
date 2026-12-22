import CakeML.Prelude.Core

namespace HOL

/- HOL4: quotient$===> R1 R2 f g = !x y. R1 x y ==> R2 (f x) (g y) -/
def FUN_REL {α β γ δ : Type} (R : α → β → Prop) (S : γ → δ → Prop)
    (f : α → γ) (g : β → δ) := ∀ x y, R x y → S (f x) (g y)

/- HOL4: bool$RES_FORALL = λp m. !x. x IN p ==> m x -/
def RES_FORALL {α : Type} (p m : α → Prop) := ∀ x, p x → m x

/- HOL4: sum$sum_CASE (INL x) f g = f x ∧ sum_CASE (INR y) f g = g y -/
def sum_CASE {α β γ : Type} (s : Sum α β) (f : α → γ) (g : β → γ) := s.elim f g

/- HOL4: bool$DATATYPE = λx. T -/
def DATATYPE {α : Type} (_ : α) : Prop := True

end HOL
namespace transfer

/- HOL4: transfer$surj R <=> !y. ?x. R x y -/
def surj {α β : Type} (R : α → β → Prop) := ∀ y, ∃ x, R x y

end transfer
