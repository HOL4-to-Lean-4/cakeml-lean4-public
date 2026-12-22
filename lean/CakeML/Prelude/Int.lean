/-
  HOL4 library: integer (int_div, int_mod, int_quot, int_rem, Num, ABS, ...).
  HOL4 int is Lean `Int`; `&n` is the coercion `(n : Int)`; +, -, *, <, <= are Lean's.
  HOL4 `/` and `%` on int are `int_div` / `int_mod` (floor division), `quot` / `rem` truncate.
  All four are unspecified (HOL4 new_specification) when the divisor is 0.
-/
import CakeML.Prelude.Core
open Classical

noncomputable section

namespace HOL

/-- Unspecified values of `i / 0`, `i % 0`, `i quot 0`, `i rem 0`. -/
opaque int_div_unspec : Int → Int
opaque int_mod_unspec : Int → Int
opaque int_quot_unspec : Int → Int
opaque int_rem_unspec : Int → Int

/- HOL4: integer$int_div (written /; specification for j <> 0, rounds towards negative infinity) -/
def int_div (i j : Int) : Int := if j = 0 then int_div_unspec i else Int.fdiv i j
/- HOL4: integer$int_mod (written %; specification): ~(j = 0) ==> (i % j = i - i / j * j) -/
def int_mod (i j : Int) : Int := if j = 0 then int_mod_unspec i else Int.fmod i j
/- HOL4: integer$int_quot (written quot; specification for j <> 0, rounds towards zero) -/
def int_quot (i j : Int) : Int := if j = 0 then int_quot_unspec i else Int.tdiv i j
/- HOL4: integer$int_rem (written rem; specification): ~(j = 0) ==> (i rem j = i - i quot j * j) -/
def int_rem (i j : Int) : Int := if j = 0 then int_rem_unspec i else Int.tmod i j
/- HOL4: integer$Num: Num i = @n. if 0 <= i then i = &n else i = -&n -/
def Num (i : Int) : Nat := Classical.epsilon (fun n : Nat => if 0 ≤ i then i = (n : Int) else i = -(n : Int))
/- HOL4: integer$ABS: ABS n = if n < 0 then ~n else n -/
def ABS (n : Int) : Int := if n < 0 then -n else n
/- HOL4: integer$int_of_num (written &) -/
abbrev int_of_num (n : Nat) : Int := n
/- HOL4: integer$int_exp (written **) -/
def int_exp (p : Int) : Nat → Int
  | 0 => 1
  | n + 1 => p * int_exp p n
/- HOL4: integer$int_max / int_min -/
def int_max (x y : Int) : Int := if x < y then y else x
def int_min (x y : Int) : Int := if x < y then x else y

end HOL

end
