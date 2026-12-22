import CakeML.Prelude.List

noncomputable section
namespace regexp_compiler
open HOL

/- HOL4: regexp_compiler$vector, Vector ('a list) -/
inductive vector (α : Type) where
  | Vector (l : List α)
  deriving Inhabited

export vector (Vector)

/- HOL4: regexp_compiler$fromList, fromList l = Vector l -/
abbrev fromList {α} := @Vector α

/- HOL4: regexp_compiler$sub, sub (Vector l) n = EL n l -/
def sub {α} [Nonempty α] : vector α → Nat → α
  | .Vector l, n => EL n l

/- HOL4: regexp_compiler$length, length (Vector l) = LENGTH l -/
def length {α} : vector α → Nat
  | .Vector l => l.length

end regexp_compiler

end
