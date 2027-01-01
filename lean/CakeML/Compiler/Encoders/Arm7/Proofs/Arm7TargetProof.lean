import CakeML.Prelude.M22Library
import CakeML.Compiler.Encoders.Arm7.Arm7Target
import CakeML.Compiler.Encoders.Asm.AsmSigned
import CakeML.L3MachineCode.Arm.Model.Arm
import CakeML.Compiler.Encoders.Asm.Asm
import CakeML.Compiler.Encoders.Asm.AsmProps
import CakeML.Compiler.Encoders.Asm.AsmSem
import CakeML.Misc.Misc
import CakeML.Aux.PartA.Basic
import CakeML.Replay.EncoderProofsK26
import CakeML.Replay.LoadProofs

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace arm7_targetProof
set_option autoImplicit false
open HOL
open arm (Architecture EncodeARMImmediate Extensions FP FPSCR PSR RName VFPExtension arm_state exception instruction)
open arm7_target (arm7_enc arm7_encode arm7_encode1 arm7_target valid_immediate)
open arm_step (GoodMode R_mode)
open asm (asm)
open asmProps (encoder_correct target target_ok target_state_rel)
open asmSem (asm_state)
open misc (bytes_in_memory)

/-! Helper lemmas about the carry of an addition, used by the `adc_lem` lemmas below. -/
theorem awc_carry_raw {α : Type} (x y : word α) (c : Prop) :
    (add_with_carry (x, y, c)).2.1 =
      (¬w2n (n2w (w2n x + w2n y + if c then 1 else 0) : word α) = w2n x + w2n y + if c then 1 else 0) := rfl

theorem awc_over_raw {α : Type} (x y : word α) (c : Prop) :
    (add_with_carry (x, y, c)).2.2 =
      (word_msb x = word_msb y ∧ ¬word_msb x = word_msb (n2w (w2n x + w2n y + if c then 1 else 0) : word α)) := rfl

theorem bit31 {n : Nat} (w : BitVec n) (h : n = 32) : (w.getLsbD 31 = true) = (2147483648 ≤ w.toNat) := by
  subst h
  have e : w.getLsbD 31 = w.msb := by rw [BitVec.msb_eq_getLsbD_last]
  rw [e, BitVec.msb_eq_decide, decide_eq_true_eq]

theorem awc_fst (x y : word (Fin 32)) (c : Prop) :
    (add_with_carry (x, y, c)).1 = n2w (w2n x + w2n y + if c then 1 else 0) := rfl

theorem awc_carry (x y : word (Fin 32)) (c : Prop) :
    (add_with_carry (x, y, c)).2.1 = (4294967296 ≤ w2n x + w2n y + if c then 1 else 0) := by
  have h : dimindex (Fin 32) = 32 := Aux.dimindex_fin 32 (by omega)
  have hx := x.isLt
  have hy := y.isLt
  simp only [h] at hx hy
  show (¬w2n (n2w (w2n x + w2n y + if c then 1 else 0) : word (Fin 32)) = w2n x + w2n y + if c then 1 else 0) = _
  apply propext
  simp only [BitVec.toNat_ofNat, h]
  split <;> omega

theorem carry_neg_one (r4 : word (Fin 32)) : (add_with_carry (r4, word_2comp (n2w 1), True)).2.1 = True := by
  have h : dimindex (Fin 32) = 32 := Aux.dimindex_fin 32 (by omega)
  have hm : w2n (word_2comp (n2w 1) : word (Fin 32)) = 4294967295 := by
    simp [w2n, word_2comp, n2w, BitVec.toNat_neg, h]
  rw [awc_carry, hm]
  apply eq_true
  rw [if_pos trivial]
  omega

/- HOL4:  [] ∀i. IS_SOME (EncodeARMImmediate i) ⇔ valid_immediate i -/
theorem valid_immediate (i : word (Fin 32)) : IS_SOME (EncodeARMImmediate i) = arm7_target.valid_immediate i := by replayed

/- HOL4:  [] ∀n m. n < 16 ∧ n ≠ 13 ∧ n ≠ 15 ⇒ RName_PC ≠ R_mode m (n2w n) ∧ n MOD 16 ≠ 15 -/
theorem lem1 (n : Nat) (m : word (Fin 5)) :
    n < 16 ∧ ¬n = 13 ∧ ¬n = 15 → ¬RName.RName_PC = R_mode m (n2w n) ∧ ¬n % 16 = 15 := by replayed

/- HOL4:  []
∀s state c n.
    target_state_rel arm7_target s state ∧ n < 16 ∧ n ≠ 13 ∧ n ≠ 15 ∧ aligned 2 (c + s.regs n) ⇒ aligned 2 (c + state.REG (R_mode state.CPSR.M (n2w n))) -/
theorem lem6 (s : asm_state (Fin 32)) (state : arm_state) (c : word (Fin 32)) (n : Nat) :
    target_state_rel arm7_target s state ∧ n < 16 ∧ ¬n = 13 ∧ ¬n = 15 ∧ aligned 2 (word_add c (asm_state.regs s n)) →
      aligned 2 (word_add c (arm_state.REG state (R_mode (PSR.M (arm_state.CPSR state)) (n2w n)))) := by replayed

/- HOL4:  [] ∀a. aligned 2 (sw2sw (a @@ 0w)) -/
theorem lem7 (a : word (Fin 24)) :
    aligned 2 (sw2sw (word_concat a (n2w 0 : word (Fin 2)) : word (Fin 26)) : word (Fin 32)) := by replayed

/- HOL4:  [] ∀x. aligned 2 x ⇒ ¬word_bit 1 x ∧ ¬word_bit 0 x -/
theorem lem12 (x : word (Fin 32)) : aligned 2 x → ¬word_bit 1 x ∧ ¬word_bit 0 x := by replayed

/- HOL4:  []
∀c. valid_immediate c ⇒
      (let
         imm12 = THE (EncodeARMImmediate c)
       in
         w2w (v2w [imm12 ' 7; imm12 ' 6; imm12 ' 5; imm12 ' 4; imm12 ' 3; imm12 ' 2; imm12 ' 1; imm12 ' 0]) ⇄
         w2n (v2w [imm12 ' 11; imm12 ' 10; imm12 ' 9; imm12 ' 8; F]) = c) -/
theorem decode_imm_thm (c : word (Fin 32)) :
    arm7_target.valid_immediate c →
      let imm12 := THE (EncodeARMImmediate c);
      word_ror
          (w2w
            (v2w
                [fcp_index imm12 7, fcp_index imm12 6, fcp_index imm12 5, fcp_index imm12 4, fcp_index imm12 3,
                  fcp_index imm12 2, fcp_index imm12 1, fcp_index imm12 0] :
              word (Fin 8)))
          (w2n
            (v2w [fcp_index imm12 11, fcp_index imm12 10, fcp_index imm12 9, fcp_index imm12 8, False] : word (Fin 5))) =
        c := by replayed

/- HOL4:  []
∀c d.
    0xFFFFF001w ≤ c ∧ ¬(0w ≤ c) ∧ Abbrev (d = -1w * c) ⇒
    -1w * w2w (v2w [d ' 11; d ' 10; d ' 9; d ' 8; d ' 7; d ' 6; d ' 5; d ' 4; d ' 3; d ' 2; d ' 1; d ' 0]) = c -/
theorem decode_neg_imm12_thm (c : word (Fin 32)) (d : word (Fin 32)) :
    word_le (n2w 4294963201) c ∧ ¬word_le (n2w 0) c ∧ Abbrev (d = word_mul (word_2comp (n2w 1)) c) →
      word_mul (word_2comp (n2w 1))
          (w2w
            (v2w
                [fcp_index d 11, fcp_index d 10, fcp_index d 9, fcp_index d 8, fcp_index d 7, fcp_index d 6,
                  fcp_index d 5, fcp_index d 4, fcp_index d 3, fcp_index d 2, fcp_index d 1, fcp_index d 0] :
              word (Fin 12))) =
        c := by replayed

/- HOL4:  [] ∀c. c ≤₊ 255w ⇒ w2w (v2w [c ' 7; c ' 6; c ' 5; c ' 4; c ' 3; c ' 2; c ' 1; c ' 0]) = c -/
theorem decode_imm8_thm (c : word (Fin 32)) :
    word_ls c (n2w 255) →
      w2w
          (v2w
              [fcp_index c 7, fcp_index c 6, fcp_index c 5, fcp_index c 4, fcp_index c 3, fcp_index c 2, fcp_index c 1,
                fcp_index c 0] :
            word (Fin 8)) =
        c := by replayed

/- HOL4:  [] c ≤₊ 255w ⇒ w2w (v2w [c ' 7; c ' 6; c ' 5; c ' 4] @@ v2w [c ' 3; c ' 2; c ' 1; c ' 0]) = c -/
theorem decode_imm8_thm0 (c : word (Fin 32)) :
    word_ls c (n2w 255) →
      w2w
          (word_concat (v2w [fcp_index c 7, fcp_index c 6, fcp_index c 5, fcp_index c 4] : word (Fin 4))
              (v2w [fcp_index c 3, fcp_index c 2, fcp_index c 1, fcp_index c 0] : word (Fin 4)) :
            word (Fin 8)) =
        c := by replayed

/- HOL4:  [] ∀c. 0xFFFFFF01w ≤ c ∧ ¬(0w ≤ c) ∧ Abbrev (d = -1w * c) ⇒ -1w * w2w (v2w [d ' 7; d ' 6; d ' 5; d ' 4] @@ v2w [d ' 3; d ' 2; d ' 1; d ' 0]) = c -/
theorem decode_neg_imm8_thm0 (d : word (Fin 32)) (c : word (Fin 32)) :
    word_le (n2w 4294967041) c ∧ ¬word_le (n2w 0) c ∧ Abbrev (d = word_mul (word_2comp (n2w 1)) c) →
      word_mul (word_2comp (n2w 1))
          (w2w
            (word_concat (v2w [fcp_index d 7, fcp_index d 6, fcp_index d 5, fcp_index d 4] : word (Fin 4))
                (v2w [fcp_index d 3, fcp_index d 2, fcp_index d 1, fcp_index d 0] : word (Fin 4)) :
              word (Fin 8))) =
        c := by replayed

/- HOL4:  [] ∀a b. a <₊ b ⇔ ¬CARRY_OUT a (¬b) T -/
theorem word_lo_not_carry {α : Type} [Nonempty α] (a : word α) (b : word α) :
    word_lo a b = ¬Prod.fst (Prod.snd (add_with_carry (a, word_1comp b, True))) := by
  have ha := a.isLt
  have hb := b.isLt
  rw [awc_carry_raw, if_pos trivial]
  apply propext
  show a.toNat < b.toNat ↔ _
  simp only [Classical.not_not, w2n, word_1comp, BitVec.toNat_not, BitVec.toNat_ofNat]
  by_cases h : a.toNat < b.toNat
  · rw [Nat.mod_eq_of_lt (by omega)]
    simp [h]
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

/- HOL4:  [] ∀a b. a < b ⇔ (word_bit 31 (a + -1w * b) ⇎ OVERFLOW a (¬b) T) -/
theorem word_lt_n_eq_v (a : word (Fin 32)) (b : word (Fin 32)) :
    word_lt a b =
      ¬word_bit 31 (word_add a (word_mul (word_2comp (n2w 1)) b)) =
          Prod.snd (Prod.snd (add_with_carry (a, word_1comp b, True))) := by
  have h : dimindex (Fin 32) = 32 := Aux.dimindex_fin 32 (by omega)
  have msb : ∀ w : word (Fin 32), word_msb w = (2147483648 ≤ w.toNat) := by
    intro w
    simp only [word_msb, fcp_index, h]
    rw [if_pos (show 32 - 1 < 32 by omega)]
    exact bit31 w h
  have ha := a.isLt
  have hb := b.isLt
  simp only [h] at ha hb
  have hr : word_add a (word_mul (word_2comp (n2w 1)) b) = a - b := by
    simp only [word_add, word_mul, word_2comp, n2w]
    rw [BitVec.neg_mul, BitVec.one_mul, ← BitVec.sub_eq_add_neg]
  have hn : (word_1comp b).toNat = 4294967295 - b.toNat := by
    simp only [word_1comp, BitVec.toNat_not, h]
  have hs : (n2w (w2n a + w2n (word_1comp b) + 1) : word (Fin 32)) = a - b := by
    apply BitVec.eq_of_toNat_eq
    simp only [w2n, hn, BitVec.toNat_ofNat, BitVec.toNat_sub, h]
    omega
  have hov : (add_with_carry (a, word_1comp b, True)).2.2 =
      (word_msb a = word_msb (word_1comp b) ∧ ¬word_msb a = word_msb (a - b)) := by
    rw [awc_over_raw, if_pos trivial, hs]
  have hbit : word_bit 31 (a - b) = word_msb (a - b) := by
    simp only [word_bit, word_msb, h]
    exact propext (and_iff_right (by omega))
  have hsub : (a - b).toNat = (4294967296 - b.toNat + a.toNat) % 4294967296 := by
    simp only [BitVec.toNat_sub, h]
  rw [hr, hov, hbit]
  apply propext
  simp only [word_lt, msb, hn, w2n, eq_iff_iff, hsub]
  by_cases p : 2147483648 ≤ a.toNat <;> by_cases q : 2147483648 ≤ b.toNat <;>
    by_cases r : 2147483648 ≤ (4294967296 - b.toNat + a.toNat) % 4294967296 <;>
    have q' : (2147483648 ≤ 4294967295 - b.toNat) = ¬2147483648 ≤ b.toNat := propext (by omega) <;>
    simp [p, q, r, q'] <;> omega

/- HOL4:  [] ∀m ms1 ms2. ms1.REG ∘ R_mode m = ms2.REG ∘ R_mode m ⇔ (∀i. ms1.REG (R_mode m (n2w i)) = ms2.REG (R_mode m (n2w i))) ∧ ms1.REG RName_PC = ms2.REG RName_PC -/
theorem reg_mode_eq (m : word (Fin 5)) (ms1 : arm_state) (ms2 : arm_state) :
    (arm_state.REG ms1 ∘ R_mode m = arm_state.REG ms2 ∘ R_mode m) =
      ((∀ (i : Nat), arm_state.REG ms1 (R_mode m (n2w i)) = arm_state.REG ms2 (R_mode m (n2w i))) ∧
        arm_state.REG ms1 RName.RName_PC = arm_state.REG ms2 RName.RName_PC) := by replayed

/- HOL4:  [] ∀p a b. aligned p a ⇒ (aligned p (a + b) ⇔ aligned p b) -/
theorem aligned_add {α : Type} [Nonempty α] (p : Nat) (a : word α) (b : word α) :
    aligned p a → aligned p (word_add a b) = aligned p b := by replayed

/- HOL4:  [] ∀r2 r3 r4. CARRY_OUT r2 r3 (CARRY_OUT r4 (-1w) T) ⇔ 4294967296 ≤ w2n r2 + (w2n r3 + 1) -/
theorem adc_lem1 (r2 : word (Fin 32)) (r3 : word (Fin 32)) (r4 : word (Fin 32)) :
    Prod.fst (Prod.snd (add_with_carry (r2, r3, Prod.fst (Prod.snd (add_with_carry (r4, word_2comp (n2w 1), True)))))) =
      (4294967296 ≤ w2n r2 + (w2n r3 + 1)) := by
  rw [carry_neg_one, awc_carry, if_pos trivial, Nat.add_assoc]

/- HOL4:  [] ∀r2 r3 r4. FST (add_with_carry (r2,r3,CARRY_OUT r4 (-1w) T)) = n2w (w2n r2 + (w2n r3 + 1)) -/
theorem adc_lem2 (r2 : word (Fin 32)) (r3 : word (Fin 32)) (r4 : word (Fin 32)) :
    Prod.fst (add_with_carry (r2, r3, Prod.fst (Prod.snd (add_with_carry (r4, word_2comp (n2w 1), True))))) =
      n2w (w2n r2 + (w2n r3 + 1)) := by
  rw [carry_neg_one, awc_fst, if_pos trivial, Nat.add_assoc]

/- HOL4:  [] ∀r2 r3. CARRY_OUT r2 r3 F ⇔ 4294967296 ≤ w2n r2 + w2n r3 -/
theorem adc_lem3 (r2 : word (Fin 32)) (r3 : word (Fin 32)) :
    Prod.fst (Prod.snd (add_with_carry (r2, r3, False))) = (4294967296 ≤ w2n r2 + w2n r3) := by
  rw [awc_carry, if_neg not_false, Nat.add_zero]

/- HOL4:  [] ∀r2 r3. FST (add_with_carry (r2,r3,F)) = n2w (w2n r2 + w2n r3) -/
theorem adc_lem4 (r2 : word (Fin 32)) (r3 : word (Fin 32)) :
    Prod.fst (add_with_carry (r2, r3, False)) = n2w (w2n r2 + w2n r3) := by
  rw [awc_fst, if_neg not_false, Nat.add_zero]

/- HOL4:  [] ∀a b. (31 >< 0) (w2w a * w2w b) = a * b -/
theorem mul_long_lem1 (a : word (Fin 32)) (b : word (Fin 32)) :
    word_extract 31 0 (word_mul (w2w a) (w2w b) : word (Fin 64)) = word_mul a b := by replayed

/- HOL4:  [] ∀a b. n2w (w2n a * w2n b DIV 4294967296) = (63 >< 32) (w2w a * w2w b) -/
theorem mul_long_lem2 (a : word (Fin 32)) (b : word (Fin 32)) :
    (n2w (w2n a * w2n b / (4294967296 : Nat)) : word (Fin 32)) =
      word_extract 63 32 (word_mul (w2w a) (w2w b) : word (Fin 64)) := by replayed

/- HOL4:  [] ∀r2 r3 r4. CARRY_OUT r2 r3 (CARRY_OUT r4 (-1w) T) ⇔ 4294967296 ≤ w2n r2 + (w2n r3 + 1) -/
theorem adc_lem1_2 (r2 : word (Fin 32)) (r3 : word (Fin 32)) (r4 : word (Fin 32)) :
    Prod.fst (Prod.snd (add_with_carry (r2, r3, Prod.fst (Prod.snd (add_with_carry (r4, word_2comp (n2w 1), True)))))) =
      (4294967296 ≤ w2n r2 + (w2n r3 + 1)) := by
  rw [carry_neg_one, awc_carry, if_pos trivial, Nat.add_assoc]

/- HOL4:  [] ∀r2 r3 r4. FST (add_with_carry (r2,r3,CARRY_OUT r4 (-1w) T)) = n2w (w2n r2 + (w2n r3 + 1)) -/
theorem adc_lem2_2 (r2 : word (Fin 32)) (r3 : word (Fin 32)) (r4 : word (Fin 32)) :
    Prod.fst (add_with_carry (r2, r3, Prod.fst (Prod.snd (add_with_carry (r4, word_2comp (n2w 1), True))))) =
      n2w (w2n r2 + (w2n r3 + 1)) := by
  rw [carry_neg_one, awc_fst, if_pos trivial, Nat.add_assoc]

/- HOL4:  [] ∀r2 r3. CARRY_OUT r2 r3 F ⇔ 4294967296 ≤ w2n r2 + w2n r3 -/
theorem adc_lem3_2 (r2 : word (Fin 32)) (r3 : word (Fin 32)) :
    Prod.fst (Prod.snd (add_with_carry (r2, r3, False))) = (4294967296 ≤ w2n r2 + w2n r3) := by
  rw [awc_carry, if_neg not_false, Nat.add_zero]

/- HOL4:  [] ∀r2 r3. FST (add_with_carry (r2,r3,F)) = n2w (w2n r2 + w2n r3) -/
theorem adc_lem4_2 (r2 : word (Fin 32)) (r3 : word (Fin 32)) :
    Prod.fst (add_with_carry (r2, r3, False)) = n2w (w2n r2 + w2n r3) := by
  rw [awc_fst, if_neg not_false, Nat.add_zero]

/- HOL4:  [] ∀x. float_is_nan x ⇔ float_value x = NaN -/
theorem float_is_nan {β α : Type} [Nonempty β] [Nonempty α] (x : float α β) :
    float_is_nan x = (float_value_of x = float_value.NaN) := by replayed

/- HOL4:  [] fp64_lessThan a b ⇒ ¬fp64_isNan a ∧ ¬fp64_isNan b ∧ ¬fp64_equal a b -/
theorem fp_lem1 (a : word (Fin 64)) (b : word (Fin 64)) :
    fp64_lessThan a b → ¬fp64_isNan a ∧ ¬fp64_isNan b ∧ ¬fp64_equal a b := by replayed

/- HOL4:  [] fp64_lessEqual a b ⇒ (fp64_equal a b ∨ fp64_lessThan a b) ∧ ¬fp64_isNan a ∧ ¬fp64_isNan b -/
theorem fp_lem2 (a : word (Fin 64)) (b : word (Fin 64)) :
    fp64_lessEqual a b → (fp64_equal a b ∨ fp64_lessThan a b) ∧ ¬fp64_isNan a ∧ ¬fp64_isNan b := by replayed

/- HOL4:  [] ¬fp64_lessEqual a b ⇒ ¬fp64_lessThan a b ∧ ¬fp64_equal a b -/
theorem fp_lem3 (a : word (Fin 64)) (b : word (Fin 64)) :
    ¬fp64_lessEqual a b → ¬fp64_lessThan a b ∧ ¬fp64_equal a b := by replayed

/- HOL4:  [] fp64_greaterThan a b ⇒ ¬fp64_lessThan a b ∧ ¬fp64_isNan a ∧ ¬fp64_isNan b ∧ ¬fp64_equal a b -/
theorem fp_lem4 (a : word (Fin 64)) (b : word (Fin 64)) :
    fp64_greaterThan a b → ¬fp64_lessThan a b ∧ ¬fp64_isNan a ∧ ¬fp64_isNan b ∧ ¬fp64_equal a b := by replayed

/- HOL4:  [] ¬fp64_greaterThan a b ⇒ fp64_equal a b ∨ fp64_lessThan a b ∨ fp64_isNan a ∨ fp64_isNan b -/
theorem fp_lem5 (a : word (Fin 64)) (b : word (Fin 64)) :
    ¬fp64_greaterThan a b → fp64_equal a b ∨ fp64_lessThan a b ∨ fp64_isNan a ∨ fp64_isNan b := by replayed

/- HOL4:  [] fp64_greaterEqual a b ⇒ ¬fp64_lessThan a b ∧ ¬fp64_isNan a ∧ ¬fp64_isNan b -/
theorem fp_lem6 (a : word (Fin 64)) (b : word (Fin 64)) :
    fp64_greaterEqual a b → ¬fp64_lessThan a b ∧ ¬fp64_isNan a ∧ ¬fp64_isNan b := by replayed

/- HOL4:  [] ¬fp64_greaterEqual a b ⇒ ¬fp64_equal a b ∧ (fp64_lessThan a b ∨ fp64_isNan a ∨ fp64_isNan b) -/
theorem fp_lem7 (a : word (Fin 64)) (b : word (Fin 64)) :
    ¬fp64_greaterEqual a b → ¬fp64_equal a b ∧ (fp64_lessThan a b ∨ fp64_isNan a ∨ fp64_isNan b) := by replayed

/- HOL4:  [] fp64_equal a b ⇒ ¬fp64_isNan a ∧ ¬fp64_isNan b -/
theorem fp_lem8 (a : word (Fin 64)) (b : word (Fin 64)) : fp64_equal a b → ¬fp64_isNan a ∧ ¬fp64_isNan b := by replayed

/- HOL4:  [] ∀i w. w2i w = i ⇒ -2147483648 ≤ i ∧ i ≤ 2147483647 -/
theorem fp_to_int_lem (i : Int) (w : word (Fin 32)) :
    w2i w = i → -int_of_num 2147483648 ≤ i ∧ i ≤ int_of_num 2147483647 := by replayed

/- HOL4:  [] ∀n. n < 32 ⇒ n DIV 2 < 32 -/
theorem fp_to_int_lem2 (n : Nat) : n < 32 → n / 2 < 32 := by replayed

/- HOL4:  []
∀s state a b c d.
    target_state_rel arm7_target s state ∧ bytes_in_memory s.pc [a; b; c; d] s.mem s.mem_domain ⇒
    state.exception = NoException ∧ state.Architecture = ARMv7_R ∧ ¬state.Extensions Extension_Security ∧ state.VFPExtension = VFPv4 ∧
    state.FP.FPSCR.RMode = 0w ∧ ¬state.CPSR.T ∧ ¬state.CPSR.J ∧ ¬state.CPSR.E ∧ GoodMode state.CPSR.M ∧ (1 >< 0) (state.REG RName_PC) = 0w ∧
    aligned 2 (state.REG RName_PC) ∧ state.MEM (state.REG RName_PC + 3w) = d ∧ state.MEM (state.REG RName_PC + 2w) = c ∧
    state.MEM (state.REG RName_PC + 1w) = b ∧ state.MEM (state.REG RName_PC) = a ∧ state.REG RName_PC + 3w ∈ s.mem_domain ∧
    state.REG RName_PC + 2w ∈ s.mem_domain ∧ state.REG RName_PC + 1w ∈ s.mem_domain ∧ state.REG RName_PC ∈ s.mem_domain -/
theorem bytes_in_memory_thm (s : asm_state (Fin 32)) (state : arm_state) (a : word (Fin 8)) (b : word (Fin 8)) (c : word (Fin 8)) (d : word (Fin 8)) :
    target_state_rel arm7_target s state ∧
        bytes_in_memory (asm_state.pc s) [a, b, c, d] (asm_state.mem s) (asm_state.mem_domain s) →
      arm_state.exception state = exception.NoException ∧
        arm_state.Architecture state = Architecture.ARMv7_R ∧
          ¬arm_state.Extensions state Extensions.Extension_Security ∧
            arm_state.VFPExtension state = VFPExtension.VFPv4 ∧
              FPSCR.RMode (FP.FPSCR (arm_state.FP state)) = n2w 0 ∧
                ¬PSR.T (arm_state.CPSR state) ∧
                  ¬PSR.J (arm_state.CPSR state) ∧
                    ¬PSR.E (arm_state.CPSR state) ∧
                      GoodMode (PSR.M (arm_state.CPSR state)) ∧
                        (word_extract 1 0 (arm_state.REG state RName.RName_PC) : word (Fin 32)) = n2w 0 ∧
                          aligned 2 (arm_state.REG state RName.RName_PC) ∧
                            arm_state.MEM state (word_add (arm_state.REG state RName.RName_PC) (n2w 3)) = d ∧
                              arm_state.MEM state (word_add (arm_state.REG state RName.RName_PC) (n2w 2)) = c ∧
                                arm_state.MEM state (word_add (arm_state.REG state RName.RName_PC) (n2w 1)) = b ∧
                                  arm_state.MEM state (arm_state.REG state RName.RName_PC) = a ∧
                                    IN (word_add (arm_state.REG state RName.RName_PC) (n2w 3)) (asm_state.mem_domain s) ∧
                                      IN (word_add (arm_state.REG state RName.RName_PC) (n2w 2))
                                          (asm_state.mem_domain s) ∧
                                        IN (word_add (arm_state.REG state RName.RName_PC) (n2w 1))
                                            (asm_state.mem_domain s) ∧
                                          IN (arm_state.REG state RName.RName_PC) (asm_state.mem_domain s) := by replayed

/- HOL4:  []
∀w s state a b c d.
    target_state_rel arm7_target s state ∧ bytes_in_memory (s.pc + w) [a; b; c; d] s.mem s.mem_domain ⇒
    state.MEM (state.REG RName_PC + w + 3w) = d ∧ state.MEM (state.REG RName_PC + w + 2w) = c ∧ state.MEM (state.REG RName_PC + w + 1w) = b ∧
    state.MEM (state.REG RName_PC + w) = a ∧ state.REG RName_PC + w + 3w ∈ s.mem_domain ∧ state.REG RName_PC + w + 2w ∈ s.mem_domain ∧
    state.REG RName_PC + w + 1w ∈ s.mem_domain ∧ state.REG RName_PC + w ∈ s.mem_domain -/
theorem bytes_in_memory_thm2 (w : word (Fin 32)) (s : asm_state (Fin 32)) (state : arm_state) (a : word (Fin 8)) (b : word (Fin 8)) (c : word (Fin 8)) (d : word (Fin 8)) :
    target_state_rel arm7_target s state ∧
        bytes_in_memory (word_add (asm_state.pc s) w) [a, b, c, d] (asm_state.mem s) (asm_state.mem_domain s) →
      arm_state.MEM state (word_add (word_add (arm_state.REG state RName.RName_PC) w) (n2w 3)) = d ∧
        arm_state.MEM state (word_add (word_add (arm_state.REG state RName.RName_PC) w) (n2w 2)) = c ∧
          arm_state.MEM state (word_add (word_add (arm_state.REG state RName.RName_PC) w) (n2w 1)) = b ∧
            arm_state.MEM state (word_add (arm_state.REG state RName.RName_PC) w) = a ∧
              IN (word_add (word_add (arm_state.REG state RName.RName_PC) w) (n2w 3)) (asm_state.mem_domain s) ∧
                IN (word_add (word_add (arm_state.REG state RName.RName_PC) w) (n2w 2)) (asm_state.mem_domain s) ∧
                  IN (word_add (word_add (arm_state.REG state RName.RName_PC) w) (n2w 1)) (asm_state.mem_domain s) ∧
                    IN (word_add (arm_state.REG state RName.RName_PC) w) (asm_state.mem_domain s) := by replayed

/- HOL4:  [] ∀r2 r3 r4. CARRY_OUT r2 r3 (CARRY_OUT r4 (-1w) T) ⇔ 4294967296 ≤ w2n r2 + (w2n r3 + 1) -/
theorem adc_lem1_3 (r2 : word (Fin 32)) (r3 : word (Fin 32)) (r4 : word (Fin 32)) :
    Prod.fst (Prod.snd (add_with_carry (r2, r3, Prod.fst (Prod.snd (add_with_carry (r4, word_2comp (n2w 1), True)))))) =
      (4294967296 ≤ w2n r2 + (w2n r3 + 1)) := by
  rw [carry_neg_one, awc_carry, if_pos trivial, Nat.add_assoc]

/- HOL4:  [] ∀r2 r3 r4. FST (add_with_carry (r2,r3,CARRY_OUT r4 (-1w) T)) = n2w (w2n r2 + (w2n r3 + 1)) -/
theorem adc_lem2_3 (r2 : word (Fin 32)) (r3 : word (Fin 32)) (r4 : word (Fin 32)) :
    Prod.fst (add_with_carry (r2, r3, Prod.fst (Prod.snd (add_with_carry (r4, word_2comp (n2w 1), True))))) =
      n2w (w2n r2 + (w2n r3 + 1)) := by
  rw [carry_neg_one, awc_fst, if_pos trivial, Nat.add_assoc]

/- HOL4:  [] ∀r2 r3. CARRY_OUT r2 r3 F ⇔ 4294967296 ≤ w2n r2 + w2n r3 -/
theorem adc_lem3_3 (r2 : word (Fin 32)) (r3 : word (Fin 32)) :
    Prod.fst (Prod.snd (add_with_carry (r2, r3, False))) = (4294967296 ≤ w2n r2 + w2n r3) := by
  rw [awc_carry, if_neg not_false, Nat.add_zero]

/- HOL4:  [] ∀r2 r3. FST (add_with_carry (r2,r3,F)) = n2w (w2n r2 + w2n r3) -/
theorem adc_lem4_3 (r2 : word (Fin 32)) (r3 : word (Fin 32)) :
    Prod.fst (add_with_carry (r2, r3, False)) = n2w (w2n r2 + w2n r3) := by
  rw [awc_fst, if_neg not_false, Nat.add_zero]

/- HOL4:  [] ∀c i. LENGTH (arm7_encode1 c i) = 4 -/
theorem length_arm7_encode1 (c : word (Fin 4)) (i : instruction) : LENGTH (arm7_encode1 c i) = 4 := by replayed

/- HOL4:  [] ∀l. LENGTH (arm7_encode l) = 4 * LENGTH l -/
theorem length_arm7_encode (l : List (word (Fin 4) × instruction)) : LENGTH (arm7_encode l) = 4 * LENGTH l := by replayed

/- HOL4:  [] (∀c i. arm7_encode1 c i ≠ []) ∧ ∀l. arm7_encode l ≠ [] ⇔ l ≠ [] -/
theorem arm7_encode_not_nil :
    (∀ (c : word (Fin 4)) (i : instruction), ¬arm7_encode1 c i = []) ∧
      ∀ (l : List (word (Fin 4) × instruction)), (¬arm7_encode l = []) = ¬l = [] := by replayed

/- HOL4:  [] ∀i. LENGTH (arm7_enc i) MOD 4 = 0 ∧ arm7_enc i ≠ [] -/
theorem arm7_encoding (i : asm) : LENGTH (arm7_enc i) % 4 = 0 ∧ ¬arm7_enc i = [] := by replayed

/- HOL4:  [] -2147483648 ≤ i ∧ i ≤ 2147483647 ⇒ w2i (i2w i) = i -/
theorem i2w_32_signed (i : Int) :
    -int_of_num 2147483648 ≤ i ∧ i ≤ int_of_num 2147483647 → w2i (i2w i : word (Fin 32)) = i := by replayed

/- HOL4:  [] target_ok arm7_target -/
theorem arm7_target_ok : target_ok arm7_target := by replayed

/- HOL4: w <₊ 32w ⇒ (7 >< 0) w = w2w w -/
theorem word_extract_8 (w : word (Fin 32)) :
    word_lo w (n2w 32) → (word_extract 7 0 w : word (Fin 8)) = w2w w := by replayed

/- HOL4:  [] ∀i. -4095 ≤ i ∧ i ≤ 4095 ⇒ 0xFFFFF001w ≤ i2w i ∧ i2w i ≤ 4095w -/
theorem imm12_lem (i : Int) :
    -int_of_num 4095 ≤ i ∧ i ≤ int_of_num 4095 →
      word_le (n2w 4294963201 : word (Fin 32)) (i2w i) ∧ word_le (i2w i : word (Fin 32)) (n2w 4095) := by replayed

/- HOL4:  [] ∀i. -255 ≤ i ∧ i ≤ 255 ⇒ 0xFFFFFF01w ≤ i2w i ∧ i2w i ≤ 255w -/
theorem imm8_lem (i : Int) :
    -int_of_num 255 ≤ i ∧ i ≤ int_of_num 255 →
      word_le (n2w 4294967041 : word (Fin 32)) (i2w i) ∧ word_le (i2w i : word (Fin 32)) (n2w 255) := by replayed

/- HOL4:  [] -1w * a + b = 0w ⇔ b = a -/
theorem mul_cmp_zero_32 (a : word (Fin 32)) (b : word (Fin 32)) :
    (word_add (word_mul (word_2comp (n2w 1)) a) b = n2w 0) = (b = a) := by replayed

/- HOL4: encoder_correct arm7_target -/
theorem arm7_encoder_correct : encoder_correct arm7_target := by replayed

/- HOL4:  [] 4 int_divides i ⇒ aligned 2 (i2w i) -/
theorem aligned_i2w (i : Int) : int_divides (int_of_num 4) i → aligned 2 (i2w i : word (Fin 32)) := by replayed

/- HOL4:  []
(-33554424 ≤ i ∧ i ≤ 33554439 ∧ 4 int_divides i ⇒ 0xFE000008w ≤ i2w i ∧ i2w i ≤ 0x2000007w ∧ aligned 2 (i2w i)) ∧
  (-33554420 ≤ i ∧ i ≤ 33554443 ∧ 4 int_divides i ⇒ 0xFE00000Cw ≤ i2w i ∧ i2w i ≤ 0x200000Bw ∧ aligned 2 (i2w i)) -/
theorem branch_offset_i2w (i : Int) :
    (-int_of_num 33554424 ≤ i ∧ i ≤ int_of_num 33554439 ∧ int_divides (int_of_num 4) i →
        word_le (n2w 4261412872 : word (Fin 32)) (i2w i) ∧
          word_le (i2w i : word (Fin 32)) (n2w 33554439) ∧ aligned 2 (i2w i : word (Fin 32))) ∧
      (-int_of_num 33554420 ≤ i ∧ i ≤ int_of_num 33554443 ∧ int_divides (int_of_num 4) i →
        word_le (n2w 4261412876 : word (Fin 32)) (i2w i) ∧
          word_le (i2w i : word (Fin 32)) (n2w 33554443) ∧ aligned 2 (i2w i : word (Fin 32))) := by replayed

end arm7_targetProof
