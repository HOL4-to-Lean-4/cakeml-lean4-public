import CakeML.Prelude.Ieee
import CakeML.Prelude.RatBasis

open Classical
noncomputable section
namespace HOL

/- HOL4: binary_ieee$float_to_int mode x =
   case float_value x of
      Float r =>
       SOME (case mode of
                roundTiesToEven =>
                  let f = INT_FLOOR r in
                  let df = abs (r - real_of_int f) in
                  if (df < 1r / 2) \/ (df = 1r / 2) /\ EVEN (Num (ABS f)) then
                    f
                  else INT_CEILING r
              | roundTowardPositive => INT_CEILING r
              | roundTowardNegative => INT_FLOOR r
              | roundTowardZero =>
                  if x.Sign = 1w then INT_CEILING r else INT_FLOOR r)
    | _ => NONE -/
def float_to_int {τ ω : Type} (mode : rounding) (x : float τ ω) : Option Int :=
  match float_value_of x with
  | .Float r => some (match mode with
      | .roundTiesToEven =>
          let f := INT_FLOOR r
          let df := abs (r - real_of_int f)
          if df < (1 : real) / 2 ∨ df = (1 : real) / 2 ∧ f.natAbs % 2 = 0
          then f else INT_CEILING r
      | .roundTowardPositive => INT_CEILING r
      | .roundTowardNegative => INT_FLOOR r
      | .roundTowardZero => if x.Sign = 1 then INT_CEILING r else INT_FLOOR r)
  | _ => none

/- HOL4: machine_ieee$fp64_to_int mode = float_to_int mode o fp64_to_float -/
def fp64_to_int (mode : rounding) (x : word64) : Option Int :=
  float_to_int mode (fp64_to_float x)

/- HOL4: machine_ieee$real_to_fp64 mode = float_to_fp64 o real_to_float mode -/
def real_to_fp64 (mode : rounding) (r : real) : word64 :=
  float_to_fp64 (real_to_float (Fin 52) (Fin 11) mode r)

/- HOL4: machine_ieee$int_to_fp64 mode a = real_to_fp64 mode (real_of_int a) -/
def int_to_fp64 (mode : rounding) (a : Int) : word64 :=
  real_to_fp64 mode (real_of_int a)

/- HOL4: words$bit_field_insert h l a =
    word_modify (\i. COND (l <= i /\ i <= h) (a ' (i - l))) -/
def bit_field_insert {α β : Type} (h l : Nat) (a : word α) (b : word β) : word β :=
  n2w ((List.range (dimindex β)).foldl (fun n i =>
    n + if (if l ≤ i ∧ i ≤ h then fcp_index a (i - l) else fcp_index b i)
        then 2 ^ i else 0) 0)

end HOL
