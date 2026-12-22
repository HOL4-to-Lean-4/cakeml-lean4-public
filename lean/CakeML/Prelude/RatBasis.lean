import CakeML.Prelude.Real
import CakeML.Prelude.Int
noncomputable section
namespace HOL
/- HOL4: rat$rat -/
abbrev rat := Rat
/- HOL4: rat$RATN -/
def RATN (r : rat) := r.num
/- HOL4: rat$RATD -/
def RATD (r : rat) := r.den
/- HOL4: rat$rat_of_int -/
def rat_of_int (i : Int) : rat := i
/- HOL4: rat$rat_of_num -/
def rat_of_num (i : Nat) : rat := i
/- HOL4: rat$rat_0 -/
def rat_0 : rat := 0
/- HOL4: rat$rat_1 -/
def rat_1 : rat := 1
/- HOL4: rat$rat_min -/
def rat_min (x y : rat) := if x < y then x else y
/- HOL4: rat$rat_max -/
def rat_max (x y : rat) := if x > y then x else y
/- HOL4: rat$rat_minv at 0 uses abs_frac (0,0) -/
private structure ZeroInverse where
  value : rat
  deriving Nonempty
/- HOL4: rat$rat_minv -/
def rat_minv (x : rat) := if x = 0 then (Classical.choice (inferInstance : Nonempty ZeroInverse)).value else 1 / x
/- HOL4: rat$rat_div -/
def rat_div (x y : rat) := x * rat_minv y
/- HOL4: intreal$real_of_int -/
def real_of_int (i : Int) := real_of_rat (rat_of_int i)
/- HOL4: intreal$INT_FLOOR -/
def INT_FLOOR (x : real) := Classical.epsilon fun i : Int => real_of_int i ≤ x ∧ x < real_of_int (i+1)
/- HOL4: intreal$INT_CEILING -/
def INT_CEILING (x : real) := -INT_FLOOR (-x)
/- HOL4: intreal$is_int -/
def is_int (x : real) := x = real_of_int (INT_FLOOR x)
/- HOL4: frac$frac -/
abbrev frac := Int × {n : Nat // 0 < n}
/- HOL4: rat$abs_rat -/
def abs_rat (f : frac) : rat := (f.1 : Rat) / f.2.val
/- HOL4: intExtension$SGN -/
def SGN (i : Int) : Int := if i = 0 then 0 else if i < 0 then -1 else 1
/- HOL4: integer$int_divides -/
def int_divides (a b : Int) : Prop := ∃ k : Int, b = k*a
/- HOL4: gcd$coprime -/
def coprime (a b : Nat) := Nat.gcd a b = 1
/- HOL4: rat$rat_sgn -/
def rat_sgn (x : rat) := SGN x.num
end HOL
