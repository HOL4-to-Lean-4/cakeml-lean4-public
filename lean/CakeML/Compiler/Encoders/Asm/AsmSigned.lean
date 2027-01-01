import CakeML.Prelude.M22Library
import CakeML.Prelude.M19Library
import CakeML.Compiler.Encoders.Asm.AsmProps
import CakeML.Replay.EncoderProofsB3
import CakeML.Replay.LoadProofs

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace asmSigned
set_option autoImplicit false
open HOL

/- HOL4: dimindex (:α) ≤ dimindex (:β) ⇒ sw2sw w = i2w (w2i w) -/
theorem signed_extend_i2w {β α : Type} [Nonempty β] [Nonempty α] (w : word α) :
    dimindex α ≤ dimindex β → (sw2sw w : word β) = i2w (w2i w) := by replayed

/- HOL4: dimindex (:α) ≤ dimindex (:β) ∧ INT_MIN (:β) ≤ w2i a * w2i b ∧ w2i a * w2i b ≤ INT_MAX (:β) ⇒ w2i (sw2sw a * sw2sw b) = w2i a * w2i b -/
theorem signed_mul_wide_value {β α : Type} [Nonempty β] [Nonempty α] (a : word α) (b : word α) :
    dimindex α ≤ dimindex β ∧ integer_word.INT_MIN β ≤ w2i a * w2i b ∧ w2i a * w2i b ≤ integer_word.INT_MAX β →
      w2i (word_mul (sw2sw a) (sw2sw b) : word β) = w2i a * w2i b := by replayed

/- HOL4: INT_MIN (:128) ≤ w2i a * w2i b ∧ w2i a * w2i b ≤ INT_MAX (:128) -/
theorem signed_product_64_bounds (a : word (Fin 64)) (b : word (Fin 64)) :
    integer_word.INT_MIN (Fin 128) ≤ w2i a * w2i b ∧ w2i a * w2i b ≤ integer_word.INT_MAX (Fin 128) := by replayed

/- HOL4: INT_MIN (:64) ≤ w2i a * w2i b ∧ w2i a * w2i b ≤ INT_MAX (:64) -/
theorem signed_product_32_bounds (a : word (Fin 32)) (b : word (Fin 32)) :
    integer_word.INT_MIN (Fin 64) ≤ w2i a * w2i b ∧ w2i a * w2i b ≤ integer_word.INT_MAX (Fin 64) := by replayed

/- HOL4: (63 >< 0) (sw2sw w) = w -/
theorem signed_low_64 (w : word (Fin 64)) : word_extract 63 0 (sw2sw w : word (Fin 128)) = w := by replayed

/- HOL4: (31 >< 0) (sw2sw w) = w -/
theorem signed_low_32 (w : word (Fin 32)) : word_extract 31 0 (sw2sw w : word (Fin 64)) = w := by replayed

/- HOL4: (127 >< 64) w = (63 >< 0) w ≫ 63 ⇔ w = sw2sw ((63 >< 0) w) -/
theorem signed_high_fits_64 (w : word (Fin 128)) :
    ((word_extract 127 64 w : word (Fin 64)) = word_asr (word_extract 63 0 w) 63) =
      (w = sw2sw (word_extract 63 0 w : word (Fin 64))) := by replayed

/- HOL4: (63 >< 32) w = (31 >< 0) w ≫ 31 ⇔ w = sw2sw ((31 >< 0) w) -/
theorem signed_high_fits_32 (w : word (Fin 64)) :
    ((word_extract 63 32 w : word (Fin 32)) = word_asr (word_extract 31 0 w) 31) =
      (w = sw2sw (word_extract 31 0 w : word (Fin 32))) := by replayed

/- HOL4: (127 >< 64) (sw2sw a * sw2sw b) = (a * b) ≫ 63 ⇔ w2i (a * b) = w2i a * w2i b -/
theorem signed_mul_high_64 (a : word (Fin 64)) (b : word (Fin 64)) :
    (word_extract 127 64 (word_mul (sw2sw a) (sw2sw b) : word (Fin 128)) = word_asr (word_mul a b) 63) =
      (w2i (word_mul a b) = w2i a * w2i b) := by replayed

/- HOL4: (63 >< 32) (sw2sw a * sw2sw b) = (a * b) ≫ 31 ⇔ w2i (a * b) = w2i a * w2i b -/
theorem signed_mul_high_32 (a : word (Fin 32)) (b : word (Fin 32)) :
    (word_extract 63 32 (word_mul (sw2sw a) (sw2sw b) : word (Fin 64)) = word_asr (word_mul a b) 31) =
      (w2i (word_mul a b) = w2i a * w2i b) := by replayed

/- HOL4: w2i (w ≫ 63) * 18446744073709551616 + &w2n w = w2i w -/
theorem signed_dividend_parts_64 (w : word (Fin 64)) :
    w2i (word_asr w 63) * int_of_num 18446744073709551616 + int_of_num (w2n w) = w2i w := by replayed

end asmSigned
