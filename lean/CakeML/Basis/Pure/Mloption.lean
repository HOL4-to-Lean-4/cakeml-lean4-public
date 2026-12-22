import CakeML.Prelude.Toto

noncomputable section
open Classical
namespace mloption
open HOL 
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {α β γ δ φ : Type}

/- HOL4: (∀v a. getOpt (SOME v) a = v) ∧ ∀a. getOpt NONE a = a -/
def getOpt (o : Option α) (a : α) := o.getD a
/- HOL4: ∀f a. filter f a = if f a then SOME a else NONE -/
def filter (p : α → Prop) (a : α) := if p a then some a else none
/- HOL4: ∀f opt. mapPartial f opt = monad_bind opt f -/
def mapPartial (f : α → Option β) (o : Option α) := o.bind f
/- HOL4: ∀f g a. compose f g a = case g a of NONE => NONE | SOME v => SOME (f v) -/
def compose (f : β → γ) (g : α → Option β) (a : α) := (g a).map f
/- HOL4: ∀f g a. composePartial f g a = case g a of NONE => NONE | SOME v => f v -/
def composePartial (f : β → Option γ) (g : α → Option β) (a : α) := (g a).bind f
/- HOL4: ∀f x y.
    compare f x y =
    case x of
      NONE => (case y of NONE => Equal | SOME v1 => Less)
    | SOME vx => case y of NONE => Greater | SOME vy => f vx vy -/
def compare (f : α → β → ordering) : Option α → Option β → ordering
  | none, none => EQUAL
  | none, some _ => LESS
  | some _, none => GREATER
  | some x, some y => f x y


end mloption
