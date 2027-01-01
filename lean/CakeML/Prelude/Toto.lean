/-
  HOL4 library: ternaryComparisons (type ordering), toto (TotOrd, ...), comparison (good_cmp, ...).
-/
import CakeML.Prelude.List
open Classical

noncomputable section

namespace HOL

/- HOL4: ternaryComparisons$ordering: ordering = LESS | EQUAL | GREATER
   (toto$cpn is a type abbreviation for it; comparison overloads Less/Equal/Greater) -/
inductive ordering where
  | LESS | EQUAL | GREATER
  deriving DecidableEq, Repr, Inhabited

export ordering (LESS EQUAL GREATER)

/- HOL4: comparison$Less / Equal / Greater (overloads) -/
abbrev Less : ordering := .LESS
abbrev Equal : ordering := .EQUAL
abbrev Greater : ordering := .GREATER

/- HOL4: ternaryComparisons$bool_compare -/
def bool_compare (a b : Prop) : ordering :=
  if a then (if b then .EQUAL else .GREATER) else (if b then .LESS else .EQUAL)
/- HOL4: ternaryComparisons$pair_compare -/
def pair_compare {α β γ δ : Type} (c1 : α → β → ordering) (c2 : γ → δ → ordering) (p : α × γ) (q : β × δ) : ordering :=
  match c1 p.1 q.1 with
  | .EQUAL => c2 p.2 q.2
  | res => res
/- HOL4: ternaryComparisons$option_compare -/
def option_compare {α β : Type} (c : α → β → ordering) : Option α → Option β → ordering
  | none, none => .EQUAL
  | none, some _ => .LESS
  | some _, none => .GREATER
  | some v1, some v2 => c v1 v2
/- HOL4: ternaryComparisons$num_compare -/
def num_compare (n1 n2 : Nat) : ordering :=
  if n1 = n2 then .EQUAL else if n1 < n2 then .LESS else .GREATER
/- HOL4: ternaryComparisons$list_compare -/
def list_compare {α β : Type} (cmp : α → β → ordering) : List α → List β → ordering
  | [], [] => .EQUAL
  | [], _ :: _ => .LESS
  | _ :: _, [] => .GREATER
  | x :: l1, y :: l2 =>
    match cmp x y with
    | .LESS => .LESS
    | .EQUAL => list_compare cmp l1 l2
    | .GREATER => .GREATER
/- HOL4: ternaryComparisons$invert_comparison -/
def invert_comparison : ordering → ordering
  | .GREATER => .LESS
  | .LESS => .GREATER
  | .EQUAL => .EQUAL
/- HOL4: comparison$num_cmp / pair_cmp / list_cmp / option_cmp / bool_cmp (overloads) -/
abbrev num_cmp := num_compare
abbrev pair_cmp {α β γ δ : Type} := @pair_compare α β γ δ
abbrev list_cmp {α β : Type} := @list_compare α β
abbrev option_cmp {α β : Type} := @option_compare α β
abbrev bool_cmp := bool_compare
/- HOL4: comparison$option_cmp2 -/
def option_cmp2 {α β : Type} (cmp : α → β → ordering) : Option α → Option β → ordering
  | none, none => .EQUAL
  | none, some _ => .GREATER
  | some _, none => .LESS
  | some x, some y => cmp x y

/- HOL4: toto$TotOrd -/
def TotOrd {α : Type} (c : α → α → ordering) : Prop :=
  (∀ x y, c x y = .EQUAL ↔ x = y) ∧
  (∀ x y, c x y = .GREATER ↔ c y x = .LESS) ∧
  (∀ x y z, c x y = .LESS → c y z = .LESS → c x z = .LESS)
/- HOL4: toto$TO_of_LinearOrder -/
def TO_of_LinearOrder {α : Type} (r : α → α → Prop) (x y : α) : ordering :=
  if x = y then .EQUAL else if r x y then .LESS else .GREATER
/- HOL4: toto$WeakLinearOrder_of_TO / StrongLinearOrder_of_TO -/
def WeakLinearOrder_of_TO {α : Type} (c : α → α → ordering) (x y : α) : Prop :=
  match c x y with | .LESS => True | .EQUAL => True | .GREATER => False
def StrongLinearOrder_of_TO {α : Type} (c : α → α → ordering) (x y : α) : Prop :=
  match c x y with | .LESS => True | .EQUAL => False | .GREATER => False
/- HOL4: toto$TO_inv -/
def TO_inv {α : Type} (c : α → α → ordering) (x y : α) : ordering := c y x
/- HOL4: toto$lexTO -/
def lexTO {α β : Type} (R : α → α → ordering) (V : β → β → ordering) : α × β → α × β → ordering :=
  TO_of_LinearOrder (LEX (StrongLinearOrder_of_TO R) (StrongLinearOrder_of_TO V))
/- HOL4: toto$numOrd -/
def numOrd : Nat → Nat → ordering := TO_of_LinearOrder (· < ·)
/- HOL4: comparison$good_cmp -/
def good_cmp {α : Type} (cmp : α → α → ordering) : Prop :=
  (∀ x, cmp x x = .EQUAL) ∧
  (∀ x y, cmp x y = .EQUAL → cmp y x = .EQUAL) ∧
  (∀ x y, cmp x y = .GREATER ↔ cmp y x = .LESS) ∧
  (∀ x y z, cmp x y = .EQUAL → cmp y z = .LESS → cmp x z = .LESS) ∧
  (∀ x y z, cmp x y = .LESS → cmp y z = .EQUAL → cmp x z = .LESS) ∧
  (∀ x y z, cmp x y = .EQUAL → cmp y z = .EQUAL → cmp x z = .EQUAL) ∧
  (∀ x y z, cmp x y = .LESS → cmp y z = .LESS → cmp x z = .LESS)
/- HOL4: ternaryComparisons$ordering_CASE -/
def ordering_CASE {β : Type} (o : ordering) (l e g : β) : β :=
  match o with | .LESS => l | .EQUAL => e | .GREATER => g

end HOL

end
