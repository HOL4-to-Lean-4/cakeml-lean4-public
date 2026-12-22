import CakeML.Prelude.PredSet

namespace HOL

/- HOL4: sum$SUM_MAP f g (INL a) = INL (f a) ∧ SUM_MAP f g (INR b) = INR (g b) -/
def SUM_MAP (f : α → γ) (g : β → δ) : Sum α β → Sum γ δ
  | .inl x => .inl (f x)
  | .inr x => .inr (g x)

/- HOL4: sum$setL (INL a) = (λx. x = a) ∧ setL (INR b) = λx. F -/
def setL : Sum α β → set α
  | .inl a => fun x => x = a
  | .inr _ => EMPTY

/- HOL4: sum$setR (INL a) = (λx. F) ∧ setR (INR b) = λx. x = b -/
def setR : Sum α β → set β
  | .inl _ => EMPTY
  | .inr b => fun x => x = b

/- HOL4: bnfPrelims$BIMG = (o) BIGUNION o IMAGE -/
def BIMG (f : α → set β) (s : set α) := BIGUNION (IMAGE f s)

/- HOL4: cardinalityCore$cardleq s1 s2 ⇔ ∃f. INJ f s1 s2 -/
def cardleq (s : set α) (t : set β) := ∃ f, INJ f s t

/- HOL4: pred_set$equiv_class = λR s x. {y | y IN s /\ R x y} -/
def equiv_class (R : α → β → Prop) (s : set β) (x : α) : set β := fun y => s y ∧ R x y

end HOL
