/-
  HOL4 library: binary_ieee (IEEE-754 binary floating point, as in HOL4) and the 64-bit part of
  machine_ieee (fp64_* operations on word64 bit patterns).
  `float τ ω` is HOL4 `('t, 'w) float` (significand width τ, exponent width ω).
  The HOL4 datatype `float_compare` is `HOL.float_compare_t` here (its constructors are not
  exported: `float_compare_t.LT/EQ/GT/UN`), because the constant `float_compare` has the same name.
-/
import CakeML.Prelude.Words
import CakeML.Prelude.Real
open Classical

noncomputable section

namespace HOL

/- HOL4: binary_ieee$float: float = <| Sign : word1; Exponent : 'w word; Significand : 't word |> -/
structure float (τ ω : Type) where
  Sign : word1
  Exponent : word ω
  Significand : word τ
  deriving Inhabited

instance {τ ω : Type} : Nonempty (float τ ω) := ⟨default⟩

/- HOL4: binary_ieee$float_value: float_value = Float real | Infinity | NaN
   (constructors not exported, write `.Float r`, `.Infinity`, `.NaN`; the HOL4 constant float_value is
   `float_value_of` here because the type has that name) -/
inductive float_value where
  | Float : real → float_value
  | Infinity : float_value
  | NaN : float_value

/- HOL4: binary_ieee$float_to_real:
     float_to_real x = if x.Exponent = 0w
       then -1 pow (w2n x.Sign) * (2 / 2 pow (bias (:'w))) * (&(w2n x.Significand) / 2 pow (precision (:'t)))
       else -1 pow (w2n x.Sign) * (2 pow (w2n x.Exponent) / 2 pow (bias (:'w))) *
            (1 + &(w2n x.Significand) / 2 pow (precision (:'t)))
   (bias = INT_MAX, precision = dimindex) -/
def float_to_real {τ ω : Type} (x : float τ ω) : real :=
  if x.Exponent = 0 then
    pow (-1) (w2n x.Sign) * (2 / pow 2 (INT_MAX ω)) * (real_of_num (w2n x.Significand) / pow 2 (dimindex τ))
  else
    pow (-1) (w2n x.Sign) * (pow 2 (w2n x.Exponent) / pow 2 (INT_MAX ω)) *
      (1 + real_of_num (w2n x.Significand) / pow 2 (dimindex τ))

/- HOL4: binary_ieee$float_value: if x.Exponent = UINT_MAXw then (if x.Significand = 0w then .Infinity else .NaN)
     else .Float (float_to_real x) -/
def float_value_of {τ ω : Type} (x : float τ ω) : float_value :=
  if x.Exponent = UINT_MAXw then (if x.Significand = 0 then .Infinity else .NaN) else .Float (float_to_real x)

/- HOL4: binary_ieee$float_is_nan / float_is_signalling / float_is_infinite / float_is_normal /
   float_is_subnormal / float_is_zero / float_is_finite / is_integral / float_is_integral -/
def float_is_nan {τ ω : Type} (x : float τ ω) : Prop :=
  match float_value_of x with | .NaN => True | _ => False
def float_is_signalling {τ ω : Type} (x : float τ ω) : Prop := float_is_nan x ∧ ¬ word_msb x.Significand
def float_is_infinite {τ ω : Type} (x : float τ ω) : Prop :=
  match float_value_of x with | .Infinity => True | _ => False
def float_is_normal {τ ω : Type} (x : float τ ω) : Prop := x.Exponent ≠ 0 ∧ x.Exponent ≠ UINT_MAXw
def float_is_subnormal {τ ω : Type} (x : float τ ω) : Prop := x.Exponent = 0 ∧ x.Significand ≠ 0
def float_is_zero {τ ω : Type} (x : float τ ω) : Prop :=
  match float_value_of x with | .Float r => r = 0 | _ => False
def float_is_finite {τ ω : Type} (x : float τ ω) : Prop :=
  match float_value_of x with | .Float _ => True | _ => False
def is_integral (r : real) : Prop := ∃ n : Nat, abs r = real_of_num n
def float_is_integral {τ ω : Type} (x : float τ ω) : Prop :=
  match float_value_of x with | .Float r => is_integral r | _ => False

/- HOL4: binary_ieee$float_negate: float_negate x = x with Sign := ~x.Sign -/
def float_negate {τ ω : Type} (x : float τ ω) : float τ ω := { x with Sign := ~~~x.Sign }
/- HOL4: binary_ieee$float_abs: float_abs x = x with Sign := 0w -/
def float_abs {τ ω : Type} (x : float τ ω) : float τ ω := { x with Sign := 0 }

/- HOL4: binary_ieee$float_plus_infinity / float_plus_zero / float_top / float_plus_min /
   float_minus_infinity / float_minus_zero / float_bottom / float_minus_min (the itself argument (:'t # 'w)
   is the pair of explicit type arguments τ ω) -/
def float_plus_infinity (τ ω : Type) : float τ ω := ⟨0, UINT_MAXw, 0⟩
def float_plus_zero (τ ω : Type) : float τ ω := ⟨0, 0, 0⟩
def float_top (τ ω : Type) : float τ ω := ⟨0, UINT_MAXw - 1, UINT_MAXw⟩
def float_plus_min (τ ω : Type) : float τ ω := ⟨0, 0, 1⟩
def float_minus_infinity (τ ω : Type) : float τ ω := float_negate (float_plus_infinity τ ω)
def float_minus_zero (τ ω : Type) : float τ ω := float_negate (float_plus_zero τ ω)
def float_bottom (τ ω : Type) : float τ ω := float_negate (float_top τ ω)
def float_minus_min (τ ω : Type) : float τ ω := float_negate (float_plus_min τ ω)

/- HOL4: binary_ieee$flags -/
structure flags where
  DivideByZero : Prop
  InvalidOp : Prop
  Overflow : Prop
  Precision : Prop
  Underflow_BeforeRounding : Prop
  Underflow_AfterRounding : Prop

/- HOL4: binary_ieee$clear_flags / invalidop_flags / dividezero_flags -/
def clear_flags : flags := ⟨False, False, False, False, False, False⟩
def invalidop_flags : flags := { clear_flags with InvalidOp := True }
def dividezero_flags : flags := { clear_flags with DivideByZero := True }

/- HOL4: binary_ieee$rounding -/
inductive rounding where
  | roundTiesToEven | roundTowardPositive | roundTowardNegative | roundTowardZero

export rounding (roundTiesToEven roundTowardPositive roundTowardNegative roundTowardZero)

/- HOL4: binary_ieee$is_closest: is_closest s x a <=> a IN s /\
     !b. b IN s ==> abs (float_to_real a - x) <= abs (float_to_real b - x) -/
def is_closest {τ ω : Type} (s : set (float τ ω)) (x : real) (a : float τ ω) : Prop :=
  s a ∧ ∀ b, s b → abs (float_to_real a - x) ≤ abs (float_to_real b - x)
/- HOL4: binary_ieee$closest_such: closest_such p s x = @a. is_closest s x a /\ (!b. is_closest s x b /\ p b ==> p a) -/
def closest_such {τ ω : Type} (p : float τ ω → Prop) (s : set (float τ ω)) (x : real) : float τ ω :=
  Classical.epsilon (fun a => is_closest s x a ∧ ∀ b, is_closest s x b ∧ p b → p a)
/- HOL4: binary_ieee$closest: closest = closest_such (K T) -/
def closest {τ ω : Type} (s : set (float τ ω)) (x : real) : float τ ω := closest_such (fun _ => True) s x
/- HOL4: binary_ieee$largest: largest (:'t # 'w) = (2 pow (UINT_MAX (:'w) - 1) / 2 pow (INT_MAX (:'w))) * (2 - inv (2 pow dimindex(:'t))) -/
def largest (τ ω : Type) : real :=
  (pow 2 (UINT_MAX ω - 1) / pow 2 (INT_MAX ω)) * (2 - real_inv (pow 2 (dimindex τ)))
/- HOL4: binary_ieee$threshold: threshold (:'t # 'w) = (2 pow (UINT_MAX (:'w) - 1) / 2 pow (INT_MAX (:'w))) * (2 - inv (2 pow SUC (dimindex(:'t)))) -/
def threshold (τ ω : Type) : real :=
  (pow 2 (UINT_MAX ω - 1) / pow 2 (INT_MAX ω)) * (2 - real_inv (pow 2 (dimindex τ + 1)))

/- HOL4: binary_ieee$round (see source; four rounding modes) -/
def round (τ ω : Type) (mode : rounding) (x : real) : float τ ω :=
  match mode with
  | .roundTiesToEven =>
    let t := threshold τ ω
    if x ≤ -t then float_minus_infinity τ ω
    else if real_ge x t then float_plus_infinity τ ω
    else closest_such (fun a => ¬ word_lsb a.Significand) float_is_finite x
  | .roundTowardZero =>
    let t := largest τ ω
    if x < -t then float_bottom τ ω
    else if real_gt x t then float_top τ ω
    else closest (fun a => float_is_finite a ∧ abs (float_to_real a) ≤ abs x) x
  | .roundTowardPositive =>
    let t := largest τ ω
    if x < -t then float_bottom τ ω
    else if real_gt x t then float_plus_infinity τ ω
    else closest (fun a => float_is_finite a ∧ real_ge (float_to_real a) x) x
  | .roundTowardNegative =>
    let t := largest τ ω
    if x < -t then float_minus_infinity τ ω
    else if real_gt x t then float_top τ ω
    else closest (fun a => float_is_finite a ∧ float_to_real a ≤ x) x

/- HOL4: binary_ieee$fp_op -/
inductive fp_op (τ ω : Type) where
  | FP_Sqrt : rounding → float τ ω → fp_op τ ω
  | FP_Add : rounding → float τ ω → float τ ω → fp_op τ ω
  | FP_Sub : rounding → float τ ω → float τ ω → fp_op τ ω
  | FP_Mul : rounding → float τ ω → float τ ω → fp_op τ ω
  | FP_Div : rounding → float τ ω → float τ ω → fp_op τ ω
  | FP_MulAdd : rounding → float τ ω → float τ ω → float τ ω → fp_op τ ω
  | FP_MulSub : rounding → float τ ω → float τ ω → float τ ω → fp_op τ ω

/- HOL4: binary_ieee$float_some_qnan:
     float_some_qnan fp_op = (@f. let qnan = f fp_op in float_is_nan qnan /\ ~float_is_signalling qnan) fp_op -/
def float_some_qnan {τ ω : Type} (o : fp_op τ ω) : float τ ω :=
  (Classical.epsilon (fun f : fp_op τ ω → float τ ω =>
    let qnan := f o; float_is_nan qnan ∧ ¬ float_is_signalling qnan)) o

/- HOL4: binary_ieee$float_round: float_round mode toneg r = let x = round mode r in
     if float_is_zero x then (if toneg then float_minus_zero (:'t # 'w) else float_plus_zero (:'t # 'w)) else x -/
def float_round (τ ω : Type) (mode : rounding) (toneg : Prop) (r : real) : float τ ω :=
  let x := round τ ω mode r
  if float_is_zero x then (if toneg then float_minus_zero τ ω else float_plus_zero τ ω) else x

/- HOL4: binary_ieee$float_round_with_flags (the 'w + 1 exponent type is `Sum ω Unit`) -/
def float_round_with_flags (τ ω : Type) (mode : rounding) (to_neg : Prop) (r : real) : flags × float τ ω :=
  let x := float_round τ ω mode to_neg r
  let a := abs r
  let inexact := float_value_of x ≠ .Float r
  ({ clear_flags with
      Overflow := float_is_infinite x ∨ real_le (pow 2 (INT_MIN ω)) a
      Underflow_BeforeRounding := inexact ∧ real_lt a (2 / pow 2 (INT_MAX ω))
      Underflow_AfterRounding :=
        inexact ∧ word_ls (float_round τ (Sum ω Unit) mode to_neg r).Exponent (n2w (INT_MIN ω))
      Precision := inexact }, x)

/- HOL4: binary_ieee$check_for_signalling: check_for_signalling l = clear_flags with InvalidOp := EXISTS float_is_signalling l -/
def check_for_signalling {τ ω : Type} (l : List (float τ ω)) : flags :=
  { clear_flags with InvalidOp := EXISTS float_is_signalling l }

/- HOL4: binary_ieee$real_to_float: real_to_float m = float_round m (m = roundTowardNegative) -/
def real_to_float (τ ω : Type) (m : rounding) : real → float τ ω := float_round τ ω m (m = .roundTowardNegative)
/- HOL4: binary_ieee$real_to_float_with_flags -/
def real_to_float_with_flags (τ ω : Type) (m : rounding) : real → flags × float τ ω :=
  float_round_with_flags τ ω m (m = .roundTowardNegative)

/- HOL4: binary_ieee$float_sqrt -/
def float_sqrt {τ ω : Type} (mode : rounding) (x : float τ ω) : flags × float τ ω :=
  if x.Sign = 0 then
    match float_value_of x with
    | .NaN => (check_for_signalling [x], float_some_qnan (.FP_Sqrt mode x))
    | .Infinity => (clear_flags, float_plus_infinity τ ω)
    | .Float r => float_round_with_flags τ ω mode False (sqrt r)
  else if x = float_minus_zero τ ω then (clear_flags, float_minus_zero τ ω)
  else (invalidop_flags, float_some_qnan (.FP_Sqrt mode x))

/- HOL4: binary_ieee$float_add -/
def float_add {τ ω : Type} (mode : rounding) (x y : float τ ω) : flags × float τ ω :=
  match float_value_of x, float_value_of y with
  | .NaN, _ => (check_for_signalling [x, y], float_some_qnan (.FP_Add mode x y))
  | _, .NaN => (check_for_signalling [y], float_some_qnan (.FP_Add mode x y))
  | .Infinity, .Infinity =>
    if x.Sign = y.Sign then (clear_flags, x) else (invalidop_flags, float_some_qnan (.FP_Add mode x y))
  | .Infinity, _ => (clear_flags, x)
  | _, .Infinity => (clear_flags, y)
  | .Float r1, .Float r2 =>
    float_round_with_flags τ ω mode
      (if r1 = 0 ∧ r2 = 0 ∧ x.Sign = y.Sign then x.Sign = 1 else mode = .roundTowardNegative) (r1 + r2)

/- HOL4: binary_ieee$float_sub -/
def float_sub {τ ω : Type} (mode : rounding) (x y : float τ ω) : flags × float τ ω :=
  match float_value_of x, float_value_of y with
  | .NaN, _ => (check_for_signalling [x, y], float_some_qnan (.FP_Sub mode x y))
  | _, .NaN => (check_for_signalling [y], float_some_qnan (.FP_Sub mode x y))
  | .Infinity, .Infinity =>
    if x.Sign = y.Sign then (invalidop_flags, float_some_qnan (.FP_Sub mode x y)) else (clear_flags, x)
  | .Infinity, _ => (clear_flags, x)
  | _, .Infinity => (clear_flags, float_negate y)
  | .Float r1, .Float r2 =>
    float_round_with_flags τ ω mode
      (if r1 = 0 ∧ r2 = 0 ∧ x.Sign ≠ y.Sign then x.Sign = 1 else mode = .roundTowardNegative) (r1 - r2)

/- HOL4: binary_ieee$float_mul -/
def float_mul {τ ω : Type} (mode : rounding) (x y : float τ ω) : flags × float τ ω :=
  match float_value_of x, float_value_of y with
  | .NaN, _ => (check_for_signalling [x, y], float_some_qnan (.FP_Mul mode x y))
  | _, .NaN => (check_for_signalling [y], float_some_qnan (.FP_Mul mode x y))
  | .Infinity, .Float r =>
    if r = 0 then (invalidop_flags, float_some_qnan (.FP_Mul mode x y))
    else (clear_flags, if x.Sign = y.Sign then float_plus_infinity τ ω else float_minus_infinity τ ω)
  | .Float r, .Infinity =>
    if r = 0 then (invalidop_flags, float_some_qnan (.FP_Mul mode x y))
    else (clear_flags, if x.Sign = y.Sign then float_plus_infinity τ ω else float_minus_infinity τ ω)
  | .Infinity, .Infinity =>
    (clear_flags, if x.Sign = y.Sign then float_plus_infinity τ ω else float_minus_infinity τ ω)
  | .Float r1, .Float r2 => float_round_with_flags τ ω mode (x.Sign ≠ y.Sign) (r1 * r2)

/- HOL4: binary_ieee$float_div -/
def float_div {τ ω : Type} (mode : rounding) (x y : float τ ω) : flags × float τ ω :=
  match float_value_of x, float_value_of y with
  | .NaN, _ => (check_for_signalling [x, y], float_some_qnan (.FP_Div mode x y))
  | _, .NaN => (check_for_signalling [y], float_some_qnan (.FP_Div mode x y))
  | .Infinity, .Infinity => (invalidop_flags, float_some_qnan (.FP_Div mode x y))
  | .Infinity, _ =>
    (clear_flags, if x.Sign = y.Sign then float_plus_infinity τ ω else float_minus_infinity τ ω)
  | _, .Infinity =>
    (clear_flags, if x.Sign = y.Sign then float_plus_zero τ ω else float_minus_zero τ ω)
  | .Float r1, .Float r2 =>
    if r2 = 0 then
      (if r1 = 0 then (invalidop_flags, float_some_qnan (.FP_Div mode x y))
       else (dividezero_flags,
             if x.Sign = y.Sign then float_plus_infinity τ ω else float_minus_infinity τ ω))
    else float_round_with_flags τ ω mode (x.Sign ≠ y.Sign) (r1 / r2)

/- HOL4: binary_ieee$float_mul_add -/
def float_mul_add {τ ω : Type} (mode : rounding) (x y z : float τ ω) : flags × float τ ω :=
  let signP := x.Sign ^^^ y.Sign
  let infP := float_is_infinite x ∨ float_is_infinite y
  if float_is_nan x ∨ float_is_nan y ∨ float_is_nan z then
    (check_for_signalling [x, y, z], float_some_qnan (.FP_MulAdd mode x y z))
  else if float_is_infinite x ∧ float_is_zero y ∨ float_is_zero x ∧ float_is_infinite y ∨
          float_is_infinite z ∧ infP ∧ signP ≠ z.Sign then
    (invalidop_flags, float_some_qnan (.FP_MulAdd mode x y z))
  else if float_is_infinite z ∧ z.Sign = 0 ∨ infP ∧ signP = 0 then (clear_flags, float_plus_infinity τ ω)
  else if float_is_infinite z ∧ z.Sign = 1 ∨ infP ∧ signP = 1 then (clear_flags, float_minus_infinity τ ω)
  else
    let r1 := float_to_real x * float_to_real y
    let r2 := float_to_real z
    let r := r1 + r2
    float_round_with_flags τ ω mode
      ((r = 0) ∧ (if r1 = 0 ∧ r2 = 0 ∧ signP = z.Sign then signP = 1 else mode = .roundTowardNegative) ∨ r < 0)
      r

/- HOL4: binary_ieee$float_compare (datatype): float_compare = LT | EQ | GT | UN -/
inductive float_compare_t where
  | LT | EQ | GT | UN

/- HOL4: binary_ieee$float_compare (constant) -/
def float_compare {τ ω : Type} (x y : float τ ω) : float_compare_t :=
  match float_value_of x, float_value_of y with
  | .NaN, _ => .UN
  | _, .NaN => .UN
  | .Infinity, .Infinity => if x.Sign = y.Sign then .EQ else if x.Sign = 1 then .LT else .GT
  | .Infinity, _ => if x.Sign = 1 then .LT else .GT
  | _, .Infinity => if y.Sign = 1 then .GT else .LT
  | .Float r1, .Float r2 => if r1 < r2 then .LT else if r1 = r2 then .EQ else .GT

/- HOL4: binary_ieee$float_less_than / float_less_equal / float_greater_than / float_greater_equal /
   float_equal / float_unordered -/
def float_less_than {τ ω : Type} (x y : float τ ω) : Prop := float_compare x y = .LT
def float_less_equal {τ ω : Type} (x y : float τ ω) : Prop :=
  match float_compare x y with | .LT => True | .EQ => True | _ => False
def float_greater_than {τ ω : Type} (x y : float τ ω) : Prop := float_compare x y = .GT
def float_greater_equal {τ ω : Type} (x y : float τ ω) : Prop :=
  match float_compare x y with | .GT => True | .EQ => True | _ => False
def float_equal {τ ω : Type} (x y : float τ ω) : Prop := float_compare x y = .EQ
def float_unordered {τ ω : Type} (x y : float τ ω) : Prop := float_compare x y = .UN

/-! machine_ieee: 64-bit encoding (significand 52 bits, exponent 11 bits) -/

/- HOL4: machine_ieee$fp64_to_float:
     fp64_to_float w = <| Sign := (63 >< 63) w; Exponent := (62 >< 52) w; Significand := (51 >< 0) w |> -/
def fp64_to_float (w : word64) : float (Fin 52) (Fin 11) :=
  ⟨word_extract 63 63 w, word_extract 62 52 w, word_extract 51 0 w⟩
/- HOL4: machine_ieee$float_to_fp64: float_to_fp64 x = x.Sign @@ x.Exponent @@ x.Significand -/
def float_to_fp64 (x : float (Fin 52) (Fin 11)) : word64 :=
  word_concat (word_concat x.Sign x.Exponent : word (Fin 12)) x.Significand
/- HOL4: machine_ieee$fp64_abs / fp64_negate: fp64_abs = float_to_fp64 o float_abs o fp64_to_float -/
def fp64_abs (a : word64) : word64 := float_to_fp64 (float_abs (fp64_to_float a))
def fp64_negate (a : word64) : word64 := float_to_fp64 (float_negate (fp64_to_float a))
/- HOL4: machine_ieee$fp64_isNan: fp64_isNan = float_is_nan o fp64_to_float -/
def fp64_isNan (a : word64) : Prop := float_is_nan (fp64_to_float a)
/- HOL4: machine_ieee$fp64_sqrt: fp64_sqrt mode = float_to_fp64 o SND o float_sqrt mode o fp64_to_float -/
def fp64_sqrt (mode : rounding) (a : word64) : word64 := float_to_fp64 (float_sqrt mode (fp64_to_float a)).2
/- HOL4: machine_ieee$fp64_add / fp64_sub / fp64_mul / fp64_div:
     fp64_add mode a b = float_to_fp64 (SND (float_add mode (fp64_to_float a) (fp64_to_float b))) -/
def fp64_add (mode : rounding) (a b : word64) : word64 :=
  float_to_fp64 (float_add mode (fp64_to_float a) (fp64_to_float b)).2
def fp64_sub (mode : rounding) (a b : word64) : word64 :=
  float_to_fp64 (float_sub mode (fp64_to_float a) (fp64_to_float b)).2
def fp64_mul (mode : rounding) (a b : word64) : word64 :=
  float_to_fp64 (float_mul mode (fp64_to_float a) (fp64_to_float b)).2
def fp64_div (mode : rounding) (a b : word64) : word64 :=
  float_to_fp64 (float_div mode (fp64_to_float a) (fp64_to_float b)).2
/- HOL4: machine_ieee$fp64_mul_add: fp64_mul_add mode a b c =
     float_to_fp64 (SND (float_mul_add mode (fp64_to_float a) (fp64_to_float b) (fp64_to_float c))) -/
def fp64_mul_add (mode : rounding) (a b c : word64) : word64 :=
  float_to_fp64 (float_mul_add mode (fp64_to_float a) (fp64_to_float b) (fp64_to_float c)).2
/- HOL4: machine_ieee$fp64_equal / fp64_lessThan / fp64_lessEqual / fp64_greaterThan / fp64_greaterEqual:
     fp64_equal a b = float_equal (fp64_to_float a) (fp64_to_float b) -/
def fp64_equal (a b : word64) : Prop := float_equal (fp64_to_float a) (fp64_to_float b)
def fp64_lessThan (a b : word64) : Prop := float_less_than (fp64_to_float a) (fp64_to_float b)
def fp64_lessEqual (a b : word64) : Prop := float_less_equal (fp64_to_float a) (fp64_to_float b)
def fp64_greaterThan (a b : word64) : Prop := float_greater_than (fp64_to_float a) (fp64_to_float b)
def fp64_greaterEqual (a b : word64) : Prop := float_greater_equal (fp64_to_float a) (fp64_to_float b)

end HOL

end
