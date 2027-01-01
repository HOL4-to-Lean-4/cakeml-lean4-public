import CakeML.Prelude.M23Library
import CakeML.Prelude.SemanticsSizes

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace scheme_values
open HOL

inductive v where
  | Pair (_ : v) (_ : v)
  | Num (_ : Int)
  | Bool (_ : Prop)
  | Word (_ : List char)
  | Nil
  deriving Inhabited

/- HOL4: head (Pair x y) = x ∧ head (Num v3) = Num v3 ∧ head (Bool v4) = Bool v4 ∧ head (Word v5) = Word v5 ∧ head Nil = Nil -/
def head : v → v
  | v.Pair x y => x
  | v.Num v3 => v.Num v3
  | v.Bool v4 => v.Bool v4
  | v.Word v5 => v.Word v5
  | v.Nil => v.Nil

/- HOL4: tail (Pair x y) = y ∧ tail (Num v3) = Num v3 ∧ tail (Bool v4) = Bool v4 ∧ tail (Word v5) = Word v5 ∧ tail Nil = Nil -/
def tail : v → v
  | v.Pair x y => y
  | v.Num v3 => v.Num v3
  | v.Bool v4 => v.Bool v4
  | v.Word v5 => v.Word v5
  | v.Nil => v.Nil

/- HOL4: ∀x y. cons x y = Pair x y -/
def cons (x : v) (y : v) : v := v.Pair x y

/- HOL4: (∀a0 a1. v_size (Pair a0 a1) = 1 + (v_size a0 + v_size a1)) ∧ (∀a0. v_size (Num a0) = 1) ∧
  (∀a0. v_size (Bool a0) = 1 + bool_size a0) ∧ (∀a0. v_size (Word a0) = 1 + string_size a0) ∧ v_size Nil = 0 -/
def v_size : v → Nat
  | v.Pair a0 a1 => 1 + (v_size a0 + v_size a1)
  | v.Num a0 => 1
  | v.Bool a0 => 1 + bool_size a0
  | v.Word a0 => 1 + list_size char_size a0
  | v.Nil => 0

end scheme_values
