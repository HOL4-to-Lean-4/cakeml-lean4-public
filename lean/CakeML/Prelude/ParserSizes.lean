import CakeML.Prelude.InferenceSizes
import CakeML.Prelude.Peg
import CakeML.Semantics.Gram

open HOL mlstring location

/- HOL4: basicSize$full_sum_size -/
def HOL.full_sum_size (f : α → Nat) (g : β → Nat) : Sum α β → Nat
  | .inl a => 1 + f a
  | .inr b => 1 + g b

/- HOL4: string_size = list_size char_size -/
abbrev HOL.string_size := list_size char_size

/- HOL4: location$locn_size -/
def location.locn_size : locn → Nat
  | .POSN r c => 1 + (r + c)
  | _ => 0

/- HOL4: location$locs_size -/
def location.locs_size : locs → Nat
  | .Locs a b => 1 + (locn_size a + locn_size b)

/- HOL4: tokens$path_size -/
def tokens.path_size : tokens.path → Nat
  | .Mod s p => 1 + (mlstring_size s + path_size p)
  | .End => 0

/- HOL4: tokens$token_size -/
def tokens.token_size : tokens.token → Nat
  | .WhitespaceT n | .WordT n => 1 + n
  | .IntT _ => 1
  | .CharT c => 1 + char_size c
  | .HexintT s | .RealT s | .StringT s | .TyvarT s | .AlphaT s | .SymbolT s
  | .FFIT s | .REPLIDT s => 1 + mlstring_size s
  | .LongidT p s => 1 + (path_size p + mlstring_size s)
  | _ => 0

/- HOL4: gram$MMLnonT_size -/
def gram.MMLnonT_size (_ : gram.MMLnonT) := 0

namespace grammar
variable {α β γ : Type}

/- HOL4: grammar$symbol_size -/
def symbol_size (f : α → Nat) (g : β → Nat) : symbol α β → Nat
  | .TOK t => 1 + f t
  | .NT n => 1 + full_sum_size g id n

mutual
/- HOL4: grammar$parsetree_size -/
def parsetree_size (f : α → Nat) (g : β → Nat) (h : γ → Nat) : parsetree α β γ → Nat
  | .Lf p => 1 + pair_size (symbol_size f g) h p
  | .Nd p ts => 1 + (pair_size (full_sum_size g id) h p + parsetree1_size f g h ts)

/- HOL4: grammar$parsetree1_size (list_size on the children) -/
def parsetree1_size (f : α → Nat) (g : β → Nat) (h : γ → Nat) : List (parsetree α β γ) → Nat
  | [] => 0
  | t :: ts => 1 + parsetree_size f g h t + parsetree1_size f g h ts
end
end grammar

/- HOL4: peg$pegresult_size -/
def peg.pegresult_size (f : α → Nat) (g : β → Nat) (h : γ → Nat) : peg.pegresult α β γ → Nat
  | .Success x y z => 1 + (f x + (g y + option_size (pair_size locs_size h) z))
  | .Failure l e => 1 + (locs_size l + h e)
