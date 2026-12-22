import CakeML.Prelude.PredSet

namespace HOL

/- HOL4: min$==> : bool -> bool -> bool -/
abbrev IMP (p q : Prop) : Prop := p → q

/- HOL4: bool$! = \P:'a->bool. P = \x. T -/
abbrev FORALL {α : Type} (P : α → Prop) : Prop := ∀ x, P x

/- HOL4: bool$itself, bool$the_value : 'a itself
   !i:'a itself. i = (:'a) -/
inductive itself (α : Type) where
  | the_value
  deriving Inhabited

/- HOL4: bool$itself_case (:'a) b = b -/
abbrev itself_case {α β : Type} (_ : itself α) (b : β) : β := b

/- HOL4: bool$NOTIN = \x:'a y:('a -> bool). ~(x IN y) -/
abbrev NOTIN {α : Type} (x : α) (s : set α) : Prop := ¬ IN x s

/- HOL4: pred_set$univ = \x:'a itself. UNIV : 'a set -/
abbrev univ {α : Type} (_ : itself α) : set α := UNIV

end HOL
