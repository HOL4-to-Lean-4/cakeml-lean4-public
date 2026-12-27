import CakeML.Prelude.IeeeConversions
import CakeML.Prelude.M16Library

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace machine_ieee
open HOL

/- HOL4: ∀x. float_to_fp32 x = x.Sign @@ x.Exponent @@ x.Significand -/
def _root_.HOL.float_to_fp32 (x : float (Fin 23) (Fin 8)) : word (Fin 32) :=
  word_concat (float.Sign x) (word_concat (float.Exponent x) (float.Significand x) : word (Fin 31))

/- HOL4: ∀w. fp32_to_float w = <|Sign := (31 >< 31) w; Exponent := (30 >< 23) w; Significand := (22 >< 0) w|> -/
def _root_.HOL.fp32_to_float (w : word (Fin 32)) : float (Fin 23) (Fin 8) :=
  { Significand := word_extract 22 0 w, Exponent := word_extract 30 23 w, Sign := word_extract 31 31 w :
    float (Fin 23) (Fin 8) }

/- HOL4: fp32_abs = float_to_fp32 ∘ float_abs ∘ fp32_to_float -/
def _root_.HOL.fp32_abs : word (Fin 32) → word (Fin 32) := float_to_fp32 ∘ float_abs ∘ fp32_to_float

/- HOL4: ∀mode a b. fp32_add mode a b = float_to_fp32 (SND (float_add mode (fp32_to_float a) (fp32_to_float b))) -/
def _root_.HOL.fp32_add (mode : rounding) (a : word (Fin 32)) (b : word (Fin 32)) : word (Fin 32) :=
  float_to_fp32 (Prod.snd (float_add mode (fp32_to_float a) (fp32_to_float b)))

/- HOL4: ∀a b. fp32_equal a b ⇔ float_equal (fp32_to_float a) (fp32_to_float b) -/
def _root_.HOL.fp32_equal (a : word (Fin 32)) (b : word (Fin 32)) : Prop :=
  float_equal (fp32_to_float a) (fp32_to_float b)

/- HOL4: fp32_isNan = float_is_nan ∘ fp32_to_float -/
def _root_.HOL.fp32_isNan : word (Fin 32) → Prop := float_is_nan ∘ fp32_to_float

/- HOL4: ∀a b. fp32_lessThan a b ⇔ float_less_than (fp32_to_float a) (fp32_to_float b) -/
def _root_.HOL.fp32_lessThan (a : word (Fin 32)) (b : word (Fin 32)) : Prop :=
  float_less_than (fp32_to_float a) (fp32_to_float b)

/- HOL4: ∀to_float from_float from_real_with_flags m w.
    convert to_float from_float from_real_with_flags m w =
    (let
       f = to_float w
     in
       case float_value f of
         Float r => from_real_with_flags m r
       | Infinity =>
         (clear_flags,from_float (if f.Sign = 0w then float_plus_infinity (:δ # ε) else float_minus_infinity (:δ # ε)))
       | NaN => (check_for_signalling [f],from_float (@fp. float_is_nan fp))) -/
def _root_.HOL.convert {β γ δ ε φ : Type} (to_float : word α → float β γ) (from_float : float δ ε → word φ) (from_real_with_flags : rounding → real → flags × word φ) (m : rounding) (w : word α) : flags × word φ :=
  let f := to_float w;
  match float_value_of f with
  | .Float r => from_real_with_flags m r
  | .Infinity =>
    (clear_flags, from_float (if float.Sign f = n2w 0 then float_plus_infinity δ ε else float_minus_infinity δ ε))
  | .NaN => (check_for_signalling [f], from_float (SELECT fun fp => float_is_nan fp))

/- HOL4: ∀mode. real_to_fp64_with_flags mode = (I ## float_to_fp64) ∘ real_to_float_with_flags mode -/
def _root_.HOL.real_to_fp64_with_flags (mode : rounding) : real → flags × word (Fin 64) :=
  PAIR_MAP I float_to_fp64 ∘ real_to_float_with_flags (Fin 52) (Fin 11) mode

/- HOL4: fp32_to_fp64_with_flags = convert fp32_to_float float_to_fp64 real_to_fp64_with_flags roundTiesToEven -/
def _root_.HOL.fp32_to_fp64_with_flags : word (Fin 32) → flags × word (Fin 64) :=
  convert fp32_to_float float_to_fp64 real_to_fp64_with_flags roundTiesToEven

/- HOL4: fp32_to_fp64 = SND ∘ fp32_to_fp64_with_flags -/
def _root_.HOL.fp32_to_fp64 : word (Fin 32) → word (Fin 64) := Prod.snd ∘ fp32_to_fp64_with_flags

/- HOL4: ∀mode. real_to_fp32_with_flags mode = (I ## float_to_fp32) ∘ real_to_float_with_flags mode -/
def _root_.HOL.real_to_fp32_with_flags (mode : rounding) : real → flags × word (Fin 32) :=
  PAIR_MAP I float_to_fp32 ∘ real_to_float_with_flags (Fin 23) (Fin 8) mode

/- HOL4: fp64_to_fp32_with_flags = convert fp64_to_float float_to_fp32 real_to_fp32_with_flags -/
def _root_.HOL.fp64_to_fp32_with_flags : rounding → word (Fin 64) → flags × word (Fin 32) :=
  convert fp64_to_float float_to_fp32 real_to_fp32_with_flags

/- HOL4: ∀m. fp64_to_fp32 m = SND ∘ fp64_to_fp32_with_flags m -/
def _root_.HOL.fp64_to_fp32 (m : rounding) : word (Fin 64) → word (Fin 32) :=
  Prod.snd ∘ fp64_to_fp32_with_flags m

/- HOL4: ∀mode. real_to_fp32 mode = float_to_fp32 ∘ real_to_float mode -/
def _root_.HOL.real_to_fp32 (mode : rounding) : real → word (Fin 32) :=
  float_to_fp32 ∘ real_to_float (Fin 23) (Fin 8) mode

/- HOL4: ∀mode a. int_to_fp32 mode a = real_to_fp32 mode (real_of_int a) -/
def _root_.HOL.int_to_fp32 (mode : rounding) (a : Int) : word (Fin 32) := real_to_fp32 mode (real_of_int a)

/- HOL4: ∀mode. fp32_to_int mode = float_to_int mode ∘ fp32_to_float -/
def _root_.HOL.fp32_to_int (mode : rounding) : word (Fin 32) → Option Int := float_to_int mode ∘ fp32_to_float

/- HOL4: ∀mode a b. fp32_div mode a b = float_to_fp32 (SND (float_div mode (fp32_to_float a) (fp32_to_float b))) -/
def _root_.HOL.fp32_div (mode : rounding) (a : word (Fin 32)) (b : word (Fin 32)) : word (Fin 32) :=
  float_to_fp32 (Prod.snd (float_div mode (fp32_to_float a) (fp32_to_float b)))

/- HOL4: ∀mode a b c.
    fp32_mul_add mode a b c =
    float_to_fp32 (SND (float_mul_add mode (fp32_to_float a) (fp32_to_float b) (fp32_to_float c))) -/
def _root_.HOL.fp32_mul_add (mode : rounding) (a : word (Fin 32)) (b : word (Fin 32)) (c : word (Fin 32)) : word (Fin 32) :=
  float_to_fp32 (Prod.snd (float_mul_add mode (fp32_to_float a) (fp32_to_float b) (fp32_to_float c)))

/- HOL4: fp32_negate = float_to_fp32 ∘ float_negate ∘ fp32_to_float -/
def _root_.HOL.fp32_negate : word (Fin 32) → word (Fin 32) := float_to_fp32 ∘ float_negate ∘ fp32_to_float

/- HOL4: ∀mode a b. fp32_mul mode a b = float_to_fp32 (SND (float_mul mode (fp32_to_float a) (fp32_to_float b))) -/
def _root_.HOL.fp32_mul (mode : rounding) (a : word (Fin 32)) (b : word (Fin 32)) : word (Fin 32) :=
  float_to_fp32 (Prod.snd (float_mul mode (fp32_to_float a) (fp32_to_float b)))

/- HOL4: ∀mode. fp32_sqrt mode = float_to_fp32 ∘ SND ∘ float_sqrt mode ∘ fp32_to_float -/
def _root_.HOL.fp32_sqrt (mode : rounding) : word (Fin 32) → word (Fin 32) :=
  float_to_fp32 ∘ Prod.snd ∘ float_sqrt mode ∘ fp32_to_float

/- HOL4: ∀mode a b. fp32_sub mode a b = float_to_fp32 (SND (float_sub mode (fp32_to_float a) (fp32_to_float b))) -/
def _root_.HOL.fp32_sub (mode : rounding) (a : word (Fin 32)) (b : word (Fin 32)) : word (Fin 32) :=
  float_to_fp32 (Prod.snd (float_sub mode (fp32_to_float a) (fp32_to_float b)))

/- HOL4: fp64_isSignallingNan = float_is_signalling ∘ fp64_to_float -/
def _root_.HOL.fp64_isSignallingNan : word (Fin 64) → Prop := float_is_signalling ∘ fp64_to_float

/- HOL4: ∀mode a b. fp64_add_with_flags mode a b = (I ## float_to_fp64) (float_add mode (fp64_to_float a) (fp64_to_float b)) -/
def _root_.HOL.fp64_add_with_flags (mode : rounding) (a : word (Fin 64)) (b : word (Fin 64)) : flags × word (Fin 64) :=
  PAIR_MAP I float_to_fp64 (float_add mode (fp64_to_float a) (fp64_to_float b))

/- HOL4: ∀mode a b. fp64_div_with_flags mode a b = (I ## float_to_fp64) (float_div mode (fp64_to_float a) (fp64_to_float b)) -/
def _root_.HOL.fp64_div_with_flags (mode : rounding) (a : word (Fin 64)) (b : word (Fin 64)) : flags × word (Fin 64) :=
  PAIR_MAP I float_to_fp64 (float_div mode (fp64_to_float a) (fp64_to_float b))

/- HOL4: fp64_isZero = float_is_zero ∘ fp64_to_float -/
def _root_.HOL.fp64_isZero : word (Fin 64) → Prop := float_is_zero ∘ fp64_to_float

/- HOL4: ∀mode a b c.
    fp64_mul_add_with_flags mode a b c =
    (I ## float_to_fp64) (float_mul_add mode (fp64_to_float a) (fp64_to_float b) (fp64_to_float c)) -/
def _root_.HOL.fp64_mul_add_with_flags (mode : rounding) (a : word (Fin 64)) (b : word (Fin 64)) (c : word (Fin 64)) : flags × word (Fin 64) :=
  PAIR_MAP I float_to_fp64 (float_mul_add mode (fp64_to_float a) (fp64_to_float b) (fp64_to_float c))

/- HOL4: fp64_posInf = float_to_fp64 (float_plus_infinity (:52 # 11)) -/
def _root_.HOL.fp64_posInf : word (Fin 64) := float_to_fp64 (float_plus_infinity (Fin 52) (Fin 11))

/- HOL4: ∀mode a b. fp64_mul_with_flags mode a b = (I ## float_to_fp64) (float_mul mode (fp64_to_float a) (fp64_to_float b)) -/
def _root_.HOL.fp64_mul_with_flags (mode : rounding) (a : word (Fin 64)) (b : word (Fin 64)) : flags × word (Fin 64) :=
  PAIR_MAP I float_to_fp64 (float_mul mode (fp64_to_float a) (fp64_to_float b))

/- HOL4: ∀mode. fp64_sqrt_with_flags mode = (I ## float_to_fp64) ∘ float_sqrt mode ∘ fp64_to_float -/
def _root_.HOL.fp64_sqrt_with_flags (mode : rounding) : word (Fin 64) → flags × word (Fin 64) :=
  PAIR_MAP I float_to_fp64 ∘ float_sqrt mode ∘ fp64_to_float

/- HOL4: ∀mode a b. fp64_sub_with_flags mode a b = (I ## float_to_fp64) (float_sub mode (fp64_to_float a) (fp64_to_float b)) -/
def _root_.HOL.fp64_sub_with_flags (mode : rounding) (a : word (Fin 64)) (b : word (Fin 64)) : flags × word (Fin 64) :=
  PAIR_MAP I float_to_fp64 (float_sub mode (fp64_to_float a) (fp64_to_float b))

/- HOL4: fp64_isSubnormal = float_is_subnormal ∘ fp64_to_float -/
def _root_.HOL.fp64_isSubnormal : word (Fin 64) → Prop := float_is_subnormal ∘ fp64_to_float

/- HOL4: fp32_isSubnormal = float_is_subnormal ∘ fp32_to_float -/
def _root_.HOL.fp32_isSubnormal : word (Fin 32) → Prop := float_is_subnormal ∘ fp32_to_float

/- HOL4: ∀a b. fp32_greaterEqual a b ⇔ float_greater_equal (fp32_to_float a) (fp32_to_float b) -/
def _root_.HOL.fp32_greaterEqual (a : word (Fin 32)) (b : word (Fin 32)) : Prop :=
  float_greater_equal (fp32_to_float a) (fp32_to_float b)

/- HOL4: ∀a b. fp32_greaterThan a b ⇔ float_greater_than (fp32_to_float a) (fp32_to_float b) -/
def _root_.HOL.fp32_greaterThan (a : word (Fin 32)) (b : word (Fin 32)) : Prop :=
  float_greater_than (fp32_to_float a) (fp32_to_float b)

/- HOL4: ∀a b. fp32_lessEqual a b ⇔ float_less_equal (fp32_to_float a) (fp32_to_float b) -/
def _root_.HOL.fp32_lessEqual (a : word (Fin 32)) (b : word (Fin 32)) : Prop :=
  float_less_equal (fp32_to_float a) (fp32_to_float b)

/- HOL4: fp64_isNormal = float_is_normal ∘ fp64_to_float -/
def _root_.HOL.fp64_isNormal : word (Fin 64) → Prop := float_is_normal ∘ fp64_to_float

/- HOL4: fp64_negInf = float_to_fp64 (float_minus_infinity (:52 # 11)) -/
def _root_.HOL.fp64_negInf : word (Fin 64) := float_to_fp64 (float_minus_infinity (Fin 52) (Fin 11))

/- HOL4: fp64_negZero = float_to_fp64 NEG0 -/
def _root_.HOL.fp64_negZero : word (Fin 64) := float_to_fp64 (float_minus_zero (Fin 52) (Fin 11))

/- HOL4: fp64_posZero = float_to_fp64 POS0 -/
def _root_.HOL.fp64_posZero : word (Fin 64) := float_to_fp64 (float_plus_zero (Fin 52) (Fin 11))

/- HOL4: fp32_isNormal = float_is_normal ∘ fp32_to_float -/
def _root_.HOL.fp32_isNormal : word (Fin 32) → Prop := float_is_normal ∘ fp32_to_float

/- HOL4: fp32_negInf = float_to_fp32 (float_minus_infinity (:23 # 8)) -/
def _root_.HOL.fp32_negInf : word (Fin 32) := float_to_fp32 (float_minus_infinity (Fin 23) (Fin 8))

/- HOL4: fp32_negZero = float_to_fp32 NEG0 -/
def _root_.HOL.fp32_negZero : word (Fin 32) := float_to_fp32 (float_minus_zero (Fin 23) (Fin 8))

/- HOL4: fp32_posInf = float_to_fp32 (float_plus_infinity (:23 # 8)) -/
def _root_.HOL.fp32_posInf : word (Fin 32) := float_to_fp32 (float_plus_infinity (Fin 23) (Fin 8))

/- HOL4: fp32_posZero = float_to_fp32 POS0 -/
def _root_.HOL.fp32_posZero : word (Fin 32) := float_to_fp32 (float_plus_zero (Fin 23) (Fin 8))

/- HOL4: ∀a b. fp64_compare a b = float_compare (fp64_to_float a) (fp64_to_float b) -/
def _root_.HOL.fp64_compare (a : word (Fin 64)) (b : word (Fin 64)) : float_compare_t :=
  float_compare (fp64_to_float a) (fp64_to_float b)

/- HOL4: ∀a b. fp32_compare a b = float_compare (fp32_to_float a) (fp32_to_float b) -/
def _root_.HOL.fp32_compare (a : word (Fin 32)) (b : word (Fin 32)) : float_compare_t :=
  float_compare (fp32_to_float a) (fp32_to_float b)

/- HOL4: fp32_isSignallingNan = float_is_signalling ∘ fp32_to_float -/
def _root_.HOL.fp32_isSignallingNan : word (Fin 32) → Prop := float_is_signalling ∘ fp32_to_float

/- HOL4: ∀mode. fp32_sqrt_with_flags mode = (I ## float_to_fp32) ∘ float_sqrt mode ∘ fp32_to_float -/
def _root_.HOL.fp32_sqrt_with_flags (mode : rounding) : word (Fin 32) → flags × word (Fin 32) :=
  PAIR_MAP I float_to_fp32 ∘ float_sqrt mode ∘ fp32_to_float

/- HOL4: ∀mode a b. fp32_add_with_flags mode a b = (I ## float_to_fp32) (float_add mode (fp32_to_float a) (fp32_to_float b)) -/
def _root_.HOL.fp32_add_with_flags (mode : rounding) (a : word (Fin 32)) (b : word (Fin 32)) : flags × word (Fin 32) :=
  PAIR_MAP I float_to_fp32 (float_add mode (fp32_to_float a) (fp32_to_float b))

/- HOL4: ∀mode a b. fp32_div_with_flags mode a b = (I ## float_to_fp32) (float_div mode (fp32_to_float a) (fp32_to_float b)) -/
def _root_.HOL.fp32_div_with_flags (mode : rounding) (a : word (Fin 32)) (b : word (Fin 32)) : flags × word (Fin 32) :=
  PAIR_MAP I float_to_fp32 (float_div mode (fp32_to_float a) (fp32_to_float b))

/- HOL4: ∀mode a b. fp32_mul_with_flags mode a b = (I ## float_to_fp32) (float_mul mode (fp32_to_float a) (fp32_to_float b)) -/
def _root_.HOL.fp32_mul_with_flags (mode : rounding) (a : word (Fin 32)) (b : word (Fin 32)) : flags × word (Fin 32) :=
  PAIR_MAP I float_to_fp32 (float_mul mode (fp32_to_float a) (fp32_to_float b))

/- HOL4: ∀mode a b. fp32_sub_with_flags mode a b = (I ## float_to_fp32) (float_sub mode (fp32_to_float a) (fp32_to_float b)) -/
def _root_.HOL.fp32_sub_with_flags (mode : rounding) (a : word (Fin 32)) (b : word (Fin 32)) : flags × word (Fin 32) :=
  PAIR_MAP I float_to_fp32 (float_sub mode (fp32_to_float a) (fp32_to_float b))

end machine_ieee
