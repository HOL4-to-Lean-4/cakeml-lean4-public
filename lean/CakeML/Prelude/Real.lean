/-
  HOL4 library: real numbers (realax / real), only what binary_ieee needs.
  Lean core and Batteries have no reals, so `HOL.real` is built here as Dedekind cuts of `Rat`:
  a real is the set of rationals strictly below it. Operations are given by their usual cut
  formulas; `Aux.mkReal S` packages a set `S` as a real (every formula used below always yields a
  cut, so the fallback branch of `Aux.mkReal` is never reached for these operations).
-/
import CakeML.Prelude.Core
open Classical

noncomputable section

namespace Aux
/-- A Dedekind cut: inhabited, bounded above, downward closed, without greatest element. -/
def IsCut (S : Rat → Prop) : Prop :=
  (∃ q, S q) ∧ (∃ q, ¬ S q) ∧ (∀ p q, S q → p < q → S p) ∧ (∀ q, S q → ∃ p, S p ∧ q < p)
theorem isCut_lt (r : Rat) : IsCut (fun q => q < r) := by
  refine ⟨⟨r - 1, by grind⟩, ⟨r, by grind⟩, fun p q h1 h2 => by grind,
    fun q h => ⟨(q + r) / 2, by grind, by grind⟩⟩
end Aux

namespace HOL

/- HOL4: realax$real (the type of real numbers) -/
structure real where
  cut : Rat → Prop
  isCut : Aux.IsCut cut

/-- Helper (not a HOL4 constant): the real number equal to a rational. -/
def real_of_rat (r : Rat) : real := ⟨fun q => q < r, Aux.isCut_lt r⟩

instance : Nonempty real := ⟨real_of_rat 0⟩

end HOL

namespace Aux
open HOL
/-- Package a set of rationals as a real (the set must be a cut; otherwise 0). -/
def mkReal (S : Rat → Prop) : real := if h : IsCut S then ⟨S, h⟩ else real_of_rat 0
end Aux

namespace HOL

/- HOL4: realax$real_of_num (written &n) -/
def real_of_num (n : Nat) : real := real_of_rat (n : Rat)
/- HOL4: realax$real_lt (<) -/
def real_lt (x y : real) : Prop := ∃ q, ¬ x.cut q ∧ y.cut q
/- HOL4: realax$real_lte (<=): real_lte x y = ~(real_lt y x) -/
def real_le (x y : real) : Prop := ¬ real_lt y x
/- HOL4: real$real_gt / real_ge -/
def real_gt (x y : real) : Prop := real_lt y x
def real_ge (x y : real) : Prop := real_le y x
/- HOL4: realax$real_add (+) -/
def real_add (x y : real) : real := Aux.mkReal (fun q => ∃ a b, x.cut a ∧ y.cut b ∧ q < a + b)
/- HOL4: realax$real_neg (unary -) -/
def real_neg (x : real) : real := Aux.mkReal (fun q => ∃ b, ¬ x.cut b ∧ q < -b)
/- HOL4: real$real_sub: x - y = x + -y -/
def real_sub (x y : real) : real := real_add x (real_neg y)
/- HOL4: realax$real_mul ( * ) -/
def real_mul (x y : real) : real :=
  Aux.mkReal (fun q => ∃ a b c d, x.cut a ∧ ¬ x.cut b ∧ y.cut c ∧ ¬ y.cut d ∧
    q < a * c ∧ q < a * d ∧ q < b * c ∧ q < b * d)
/- HOL4: realax$real_inv (written inv; inv 0 = 0) -/
def real_inv (x : real) : real :=
  if x = real_of_num 0 then real_of_num 0
  else if real_lt (real_of_num 0) x then
    Aux.mkReal (fun q => q ≤ 0 ∨ ∃ b, ¬ x.cut b ∧ 0 < b ∧ q < 1 / b)
  else real_neg (Aux.mkReal (fun q => q ≤ 0 ∨ ∃ b, ¬ (real_neg x).cut b ∧ 0 < b ∧ q < 1 / b))
/- HOL4: real$real_div: x / y = x * inv y -/
def real_div (x y : real) : real := real_mul x (real_inv y)
/- HOL4: real$abs: abs x = if 0 <= x then x else -x -/
def abs (x : real) : real := if real_le (real_of_num 0) x then x else real_neg x
/- HOL4: real$pow: (x pow 0 = 1) /\ (x pow SUC n = x * x pow n) -/
def pow (x : real) : Nat → real
  | 0 => real_of_num 1
  | n + 1 => real_mul x (pow x n)
/- HOL4: real$real_max / real_min (max, min) -/
def real_max (x y : real) : real := if real_le x y then y else x
def real_min (x y : real) : real := if real_le x y then x else y

instance : OfNat real n := ⟨real_of_num n⟩
instance : Add real := ⟨real_add⟩
instance : Sub real := ⟨real_sub⟩
instance : Mul real := ⟨real_mul⟩
instance : Div real := ⟨real_div⟩
instance : Neg real := ⟨real_neg⟩
instance : LT real := ⟨real_lt⟩
instance : LE real := ⟨real_le⟩

/- HOL4: real$sqrt: sqrt x = @u. (0 < x ==> 0 < u) /\ (u pow 2 = x) -/
def sqrt (x : real) : real := Classical.epsilon (fun u => (real_lt 0 x → real_lt 0 u) ∧ pow u 2 = x)

end HOL

end
