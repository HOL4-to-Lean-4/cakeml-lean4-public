import CakeML.Prelude.Core

/-! Translation of CakeML `compiler/backend/pattern_matching/pattern_commonScript.sml`: types shared by
the parts of the pattern match compiler. -/

noncomputable section
namespace pattern_common

/- HOL4: position =
    EmptyPos
  | Pos num position -/
inductive position where
  | EmptyPos
  | Pos : Nat → position → position
  deriving Inhabited
export position (EmptyPos Pos)

/- HOL4: pmatchResult =
    PMatchSuccess
  | PMatchFailure
  | PTypeFailure -/
inductive pmatchResult where
  | PMatchSuccess
  | PMatchFailure
  | PTypeFailure
  deriving Inhabited
export pmatchResult (PMatchSuccess PMatchFailure PTypeFailure)

/- HOL4: matchResult =
    MatchSuccess num
  | MatchFailure -/
inductive matchResult where
  | MatchSuccess : Nat → matchResult
  | MatchFailure
  deriving Inhabited
export matchResult (MatchSuccess MatchFailure)

/- HOL4: (∀v f. position_CASE EmptyPos v f = v) ∧ ∀a0 a1 v f. position_CASE (Pos a0 a1) v f = f a0 a1 -/
def position_CASE {α : Type} (x : position) (v : α) (f : Nat → position → α) : α :=
  match x with
  | .EmptyPos => v
  | .Pos a0 a1 => f a0 a1

/- HOL4: pmatchResult_CASE x v0 v1 v2: the branches are in constructor order -/
def pmatchResult_CASE {α : Type} (x : pmatchResult) (v0 v1 v2 : α) : α :=
  match x with
  | .PMatchSuccess => v0
  | .PMatchFailure => v1
  | .PTypeFailure => v2

/- HOL4: (∀a0 f v. matchResult_CASE (MatchSuccess a0) f v = f a0) ∧ ∀f v. matchResult_CASE MatchFailure f v = v -/
def matchResult_CASE {α : Type} (x : matchResult) (f : Nat → α) (v : α) : α :=
  match x with
  | .MatchSuccess a0 => f a0
  | .MatchFailure => v

/- HOL4: position_size EmptyPos = 0 ∧ ∀a0 a1. position_size (Pos a0 a1) = 1 + (a0 + position_size a1) -/
def position_size : position → Nat
  | .EmptyPos => 0
  | .Pos a0 a1 => 1 + (a0 + position_size a1)

/- HOL4: ∀x. pmatchResult_size x = 0 -/
def pmatchResult_size (_ : pmatchResult) : Nat := 0

/- HOL4: (∀a0. matchResult_size (MatchSuccess a0) = 1 + a0) ∧ matchResult_size MatchFailure = 0 -/
def matchResult_size : matchResult → Nat
  | .MatchSuccess a0 => 1 + a0
  | .MatchFailure => 0

end pattern_common
