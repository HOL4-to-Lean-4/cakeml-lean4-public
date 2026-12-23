/-
  Auxiliary (part C of the saved certificates): evaluation rules for words of size 8 and 64 and for
  floats, in the form the tactic `mc` uses (they are passed as hints).
-/
import CakeML.Aux.MCUPartC.Tactic

noncomputable section
open Classical
namespace Aux.MCUPartC
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog
open ml_translator hiding Eq And

variable {env : sem_env v} {a b : exp}

theorem lit64 (w : word64) : Eval env (Lit (Word64 w)) (WORD w) :=
  _root_.Aux.M5PartA.litEval ((_root_.Aux.M5PartA.word64Eq _ _).mpr rfl)
theorem lit8 (w : word8) : Eval env (Lit (Word8 w)) (WORD w) :=
  _root_.Aux.M5PartA.litEval ((_root_.Aux.M5PartA.word8Eq _ _).mpr rfl)

theorem d64 : ¬ dimindex (Fin 64) ≤ 8 := by rw [_root_.Aux.dimindex_64]; decide
theorem d8 : dimindex (Fin 8) ≤ 8 := by rw [_root_.Aux.dimindex_8]; decide

section
variable {x y : word64} (h : Eval env a (WORD x)) (g : Eval env b (WORD y))
include h g
theorem and64 : Eval env (App (Arith ast.And (WordT W64)) [a,b]) (WORD (word_and x y)) := by
  simpa only [d64, if_false] using Eval_word_and env a b x y ⟨h,g⟩
theorem or64 : Eval env (App (Arith ast.Or (WordT W64)) [a,b]) (WORD (word_or x y)) := by
  simpa only [d64, if_false] using Eval_word_or env a b x y ⟨h,g⟩
theorem xor64 : Eval env (App (Arith ast.Xor (WordT W64)) [a,b]) (WORD (word_xor x y)) := by
  simpa only [d64, if_false] using Eval_word_xor env a b x y ⟨h,g⟩
theorem add64 : Eval env (App (Arith ast.Add (WordT W64)) [a,b]) (WORD (word_add x y)) := by
  simpa only [d64, if_false] using Eval_word_add env a b x y ⟨h,g⟩
theorem sub64 : Eval env (App (Arith ast.Sub (WordT W64)) [a,b]) (WORD (word_sub x y)) := by
  simpa only [d64, if_false] using Eval_word_sub env a b x y ⟨h,g⟩
theorem eq64 : Eval env (App (Test ast.Equal (WordT W64)) [a,b]) (BOOL (x = y)) := by
  simpa only [d64, if_false] using Eval_word_eq env a b x y ⟨h,g⟩
theorem lsl64 : Eval env (App (Arith (Shift Lsl) (WordT W64)) [a,b]) (WORD (word_lsl x (w2n y))) :=
  Eval_var_shift64 env a b Lsl x y ⟨h,g⟩
theorem lsr64 : Eval env (App (Arith (Shift Lsr) (WordT W64)) [a,b]) (WORD (word_lsr x (w2n y))) :=
  Eval_var_shift64 env a b Lsr x y ⟨h,g⟩
theorem asr64 : Eval env (App (Arith (Shift Asr) (WordT W64)) [a,b]) (WORD (word_asr x (w2n y))) :=
  Eval_var_shift64 env a b Asr x y ⟨h,g⟩
theorem ror64 : Eval env (App (Arith (Shift Ror) (WordT W64)) [a,b]) (WORD (word_ror x (w2n y))) :=
  Eval_var_shift64 env a b Ror x y ⟨h,g⟩
end

theorem eq8 {x y : word8} (h : Eval env a (WORD x)) (g : Eval env b (WORD y)) :
    Eval env (App (Test ast.Equal (WordT W8)) [a,b]) (BOOL (x = y)) := by
  simpa only [d8, if_true] using Eval_word_eq env a b x y ⟨h,g⟩

theorem toInt64 {x : word64} (h : Eval env a (WORD x)) :
    Eval env (App (FromTo (WordT W64) IntT) [a]) (NUM (w2n x)) := by
  simpa [_root_.Aux.dimindex_64] using Eval_w2n env a x h
theorem toInt8 {x : word8} (h : Eval env a (WORD x)) :
    Eval env (App (FromTo (WordT W8) IntT) [a]) (NUM (w2n x)) := by
  simpa [_root_.Aux.dimindex_8] using Eval_w2n env a x h
theorem fromInt64 {n : Nat} (h : Eval env a (NUM n)) :
    Eval env (App (FromTo IntT (WordT W64)) [a]) (WORD (n2w n : word64)) := by
  have g := Eval_n2w (α := Fin 64) env a n (by rw [_root_.Aux.dimindex_64]; decide) h
  rwa [if_neg (by rw [_root_.Aux.dimindex_64]; decide), if_pos _root_.Aux.dimindex_64] at g
theorem fromInt8 {n : Nat} (h : Eval env a (NUM n)) :
    Eval env (App (FromTo IntT (WordT W8)) [a]) (WORD (n2w n : word8)) := by
  have g := Eval_n2w (α := Fin 8) env a n (by rw [_root_.Aux.dimindex_8]; decide) h
  rwa [if_pos _root_.Aux.dimindex_8] at g
theorem toChar8 {x : word8} (h : Eval env a (WORD x)) :
    Eval env (App (FromTo (WordT W8) CharT) [a]) (CHAR (word8_to_char x)) := Eval_word8_to_char env a x h
theorem fromChar8 {x : char} (h : Eval env a (CHAR x)) :
    Eval env (App (FromTo CharT (WordT W8)) [a]) (WORD (char_to_word8 x)) := Eval_char_to_word8 env a x h

/-! floats -/
section
variable {x y : F64}
theorem addF (h : Eval env a (FLOAT64 x)) (g : Eval env b (FLOAT64 y)) :
    Eval env (App (Arith ast.Add Float64T) [a,b]) (FLOAT64 (float64_add x y)) := Eval_FLOAT_ADD env a b x y h g
theorem subF (h : Eval env a (FLOAT64 x)) (g : Eval env b (FLOAT64 y)) :
    Eval env (App (Arith ast.Sub Float64T) [a,b]) (FLOAT64 (float64_sub x y)) := Eval_FLOAT_SUB env a b x y h g
theorem mulF (h : Eval env a (FLOAT64 x)) (g : Eval env b (FLOAT64 y)) :
    Eval env (App (Arith ast.Mul Float64T) [a,b]) (FLOAT64 (float64_mul x y)) := Eval_FLOAT_MULT env a b x y h g
theorem divF (h : Eval env a (FLOAT64 x)) (g : Eval env b (FLOAT64 y)) :
    Eval env (App (Arith (ast.Div RoundDown) Float64T) [a,b]) (FLOAT64 (float64_div x y)) :=
  Eval_FLOAT_DIV env a b x y h g
theorem ltF (h : Eval env a (FLOAT64 x)) (g : Eval env b (FLOAT64 y)) :
    Eval env (App (Test (Compare Lt) Float64T) [a,b]) (BOOL (float64_less x y)) := Eval_FLOAT_LESS env a b x y h g
theorem leF (h : Eval env a (FLOAT64 x)) (g : Eval env b (FLOAT64 y)) :
    Eval env (App (Test (Compare Leq) Float64T) [a,b]) (BOOL (float64_less_equal x y)) :=
  Eval_FLOAT_LESS_EQ env a b x y h g
theorem gtF (h : Eval env a (FLOAT64 x)) (g : Eval env b (FLOAT64 y)) :
    Eval env (App (Test (Compare Gt) Float64T) [a,b]) (BOOL (float64_greater x y)) :=
  Eval_FLOAT_GREATER env a b x y h g
theorem geF (h : Eval env a (FLOAT64 x)) (g : Eval env b (FLOAT64 y)) :
    Eval env (App (Test (Compare Geq) Float64T) [a,b]) (BOOL (float64_greater_equal x y)) :=
  Eval_FLOAT_GREATER_EQ env a b x y h g
theorem eqF (h : Eval env a (FLOAT64 x)) (g : Eval env b (FLOAT64 y)) :
    Eval env (App (Test ast.Equal Float64T) [a,b]) (BOOL (float64_equal x y)) := Eval_FLOAT_EQ env a b x y h g
theorem absF (h : Eval env a (FLOAT64 x)) :
    Eval env (App (Arith Absolute Float64T) [a]) (FLOAT64 (float64_abs x)) := Eval_FLOAT_ABS env a x h
theorem negF (h : Eval env a (FLOAT64 x)) :
    Eval env (App (Arith ast.Neg Float64T) [a]) (FLOAT64 (float64_neg x)) := Eval_FLOAT_NEG env a x h
theorem sqrtF (h : Eval env a (FLOAT64 x)) :
    Eval env (App (Arith Sqrt Float64T) [a]) (FLOAT64 (float64_sqrt x)) := Eval_FLOAT_SQRT env a x h
theorem fromWordF {w : word64} (h : Eval env a (WORD w)) :
    Eval env (App (FromTo (WordT W64) Float64T) [a]) (FLOAT64 (fp64_to_float w)) := Eval_FP_fromWord env a w h
theorem toWordF (h : Eval env a (FLOAT64 x)) :
    Eval env (App (FromTo Float64T (WordT W64)) [a]) (WORD (float_to_fp64 x)) := Eval_FP_toWord env a x h
end

macro "mcw" "[" hs:term,* "]" : tactic => `(tactic| mc [lit64, lit8, and64, or64, xor64, add64, sub64, eq64,
  lsl64, lsr64, asr64, ror64, eq8, toInt64, toInt8, fromInt64, fromInt8, toChar8, fromChar8, addF, subF, mulF, divF,
  ltF, leF, gtF, geF, eqF, absF, negF, sqrtF, fromWordF, toWordF, $hs,*])

theorem w2i64 (w : word64) : w2i w =
    if (w2n w : Int) < 9223372036854775808 then (w2n w : Int) else (w2n w : Int) - 18446744073709551616 := by
  have hm : word_msb w ↔ 2^63 ≤ w2n w := by
    unfold word_msb fcp_index
    rw [if_pos (by have := _root_.Aux.dimindex_pos (Fin 64); omega), ← BitVec.msb_eq_getLsbD_last,
      BitVec.msb_eq_decide]
    simp [w2n, _root_.Aux.dimindex_64]
  have hw : w2n w < 2^64 := by have := w.isLt; rwa [show 2^64 = 2^dimindex (Fin 64) by rw [_root_.Aux.dimindex_64]]
  unfold w2i
  by_cases h : word_msb w
  · have h2 := hm.mp h
    have h3 : w2n (-w) = 2^64 - w2n w := by
      have e : (2:Nat)^dimindex (Fin 64) = 2^64 := by rw [_root_.Aux.dimindex_64]
      have h4 : w2n (-w) = (2^dimindex (Fin 64) - w2n w) % 2^dimindex (Fin 64) := BitVec.toNat_neg w
      rw [h4, e]
      exact Nat.mod_eq_of_lt (by omega)
    rw [if_pos h, if_neg (by omega), h3]
    omega
  · have h2 : ¬ 2^63 ≤ w2n w := fun g => h (hm.mpr g)
    rw [if_neg h, if_pos (by omega)]

end Aux.MCUPartC
