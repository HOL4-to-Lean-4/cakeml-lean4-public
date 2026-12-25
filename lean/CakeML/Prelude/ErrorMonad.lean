import CakeML.Prelude.Core

namespace errorMonad
/- HOL4: errorMonad$error = return 'a | error 'e -/
inductive error (α ε : Type) where
  | «return» : α → error α ε
  | error : ε → error α ε
  deriving Inhabited, Nonempty

/- HOL4: errorMonad$bind (return v) f = f v ∧ bind (error e) f = error e -/
def bind : error α ε → (α → error β ε) → error β ε
  | .return v,f => f v
  | .error e,_ => .error e

end errorMonad
