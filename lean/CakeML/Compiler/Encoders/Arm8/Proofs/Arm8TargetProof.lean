import CakeML.Prelude.M22Library
import CakeML.Compiler.Encoders.Arm8.Arm8Target
import CakeML.Compiler.Encoders.Asm.AsmSigned
import CakeML.L3MachineCode.Arm8.Model.Arm8
import CakeML.Compiler.Encoders.Asm.Asm
import CakeML.Compiler.Encoders.Asm.AsmProps
import CakeML.Aux.PartA.Basic
import CakeML.Replay.EncoderProofsJ64
import CakeML.Replay.LoadProofs

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace arm8_targetProof
set_option autoImplicit false
open HOL
open arm8 (DecodeBitMasks EncodeBitMask FPCompare64 FPNaNResult ProcState SCTLRType TCR_EL1 arm8_state exception instruction)
open arm8_target (arm8_ast arm8_config arm8_enc arm8_encode arm8_target)
open asm (Addr Inst Load8 Mem Store8 addr asm asm_config asm_ok inst memop)
open asmProps (encoder_correct target target_ok)

/- HOL4: (∀w n s r. EncodeBitMask w = SOME (n,s,r) ⇒ ∃v. DecodeBitMasks (n,s,r,T) = SOME (w,v)) ∧
  ∀w n s r. EncodeBitMask w = SOME (n,s,r) ⇒ ∃v. DecodeBitMasks (n,s,r,T) = SOME (w,v) -/
theorem Decode_EncodeBitMask :
    (∀ (w : word (Fin 32)) (n : word (Fin 1)) (s r : word (Fin 6)),
        EncodeBitMask w = some (n, s, r) → ∃ v, DecodeBitMasks (n, s, r, True) = some (w, v)) ∧
      ∀ (w : word (Fin 64)) (n : word (Fin 1)) (s r : word (Fin 6)),
        EncodeBitMask w = some (n, s, r) → ∃ v, DecodeBitMasks (n, s, r, True) = some (w, v) := by replayed

/- HOL4:  [] ∀w. (if v2n (field 5 0 (w2v w)) + 1 < 64 then 64 else v2n (field 5 0 (w2v w)) + 1) = 64 -/
theorem lsl_lem1 (w : word (Fin 6)) :
    (if v2n (field 5 0 (w2v w)) + 1 < 64 then 64 else v2n (field 5 0 (w2v w)) + 1) = 64 := by replayed

/- HOL4:  [] ∀w. (if w2n w + 1 < 64 then 64 else w2n w + 1) = 64 -/
theorem lsl_lem2 (w : word (Fin 6)) : (if w2n w + 1 < 64 then 64 else w2n w + 1) = 64 := by replayed

/- HOL4:  [] ∀n. n < 64 ⇒ (64 − n + 63) MOD 64 = 63 − n -/
theorem lsl_lem4 (n : Nat) : n < 64 → (64 - n + 63) % 64 = 63 - n := by replayed

/- HOL4:  [] ∀n. n < 64 ⇒ v2w (PAD_LEFT F 64 (PAD_LEFT T n [])) = FCP i. i < n -/
theorem lsl_lem5 (n : Nat) :
    n < 64 → (v2w (PAD_LEFT False 64 (PAD_LEFT True n [])) : word (Fin 64)) = FCP fun i => i < n := by
  intro hn
  have h : dimindex (Fin 64) = 64 := Aux.dimindex_fin 64 (by omega)
  have gen : ∀ {β : Type} (c : β) (k : Nat), GENLIST (K c) k = List.replicate k c := by
    intro β c k
    induction k with
    | zero => rfl
    | succ k ih =>
      have sn : ∀ l : List β, SNOC c l = l ++ [c] := by
        intro l
        induction l with
        | nil => rfl
        | cons x l ih => simp [SNOC, ih]
      rw [GENLIST, ih, List.replicate_succ']
      exact sn _
  have hl : PAD_LEFT False 64 (PAD_LEFT True n []) = List.replicate (64 - n) False ++ List.replicate n True := by
    have len : ∀ l : List Prop, LENGTH l = l.length := by
      intro l
      induction l with
      | nil => rfl
      | cons x l ih => simp [LENGTH, ih]
    simp [PAD_LEFT, gen, len]
  have zeros : ∀ k, (List.replicate k False).foldl (fun acc b => 2 * acc + (if b then 1 else 0)) 0 = 0 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => simpa [List.replicate_succ] using ih
  have ones : ∀ k, (List.replicate k True).foldl (fun acc b => 2 * acc + (if b then 1 else 0)) 0 = 2 ^ k - 1 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.replicate_succ', List.foldl_append, ih]
      have := Nat.one_le_two_pow (n := k)
      simp only [List.foldl_cons, List.foldl_nil, if_true, Nat.pow_succ]
      omega
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hf := FCP_BETA (α := Fin 64) (fun i => i < n) i hi
  simp only [fcp_index, hi, if_true] at hf
  rw [Bool.eq_iff_iff, hf, hl, v2w, List.foldl_append, zeros, ones]
  simp only [n2w, BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one, Bool.and_eq_true, decide_eq_true_eq]
  exact and_iff_right hi

/- HOL4: ∀r q n x wmask tmask.
    n < 64 ∧ Abbrev (r = n2w ((64 − n) MOD 64)) ∧ Abbrev (q = r + 63w) ∧ DecodeBitMasks (1w,q,r,F) = SOME (wmask,tmask) ⇒
    (tmask && wmask) && x ⇄ w2n r = x ≪ n -/
theorem lsl (r : word (Fin 6)) (q : word (Fin 6)) (n : Nat) (x : word (Fin 64)) (wmask : word (Fin 64)) (tmask : word (Fin 64)) :
    n < 64 ∧
        Abbrev (r = n2w ((64 - n) % 64)) ∧
          Abbrev (q = word_add r (n2w 63)) ∧ DecodeBitMasks (n2w 1, q, r, False) = some (wmask, tmask) →
      word_and (word_and tmask wmask) (word_ror x (w2n r)) = word_lsl x n := by replayed

/- HOL4:  [] ∀n. v2n (field 5 0 (w2v (n2w n))) = n MOD 64 -/
theorem lsr_lem1 (n : Nat) : v2n (field 5 0 (w2v (n2w n : word (Fin 6)))) = n % (64 : Nat) := by replayed

/- HOL4:  [] ∀n. v2w (rotate (PAD_LEFT F 64 (PAD_LEFT T 64 [])) n) = UINT_MAXw -/
theorem lsr_lem2 (n : Nat) :
    (v2w (rotate (PAD_LEFT False 64 (PAD_LEFT True 64 [])) n) : word (Fin 64)) = word_T := by replayed

/- HOL4: ∀n x wmask tmask. n < 64 ∧ DecodeBitMasks (1w,63w,n2w n,F) = SOME (wmask,tmask) ⇒ (tmask && wmask) && x ⇄ n = x ⋙ n -/
theorem lsr (n : Nat) (x : word (Fin 64)) (wmask : word (Fin 64)) (tmask : word (Fin 64)) :
    n < 64 ∧ DecodeBitMasks (n2w 1, n2w 63, n2w n, False) = some (wmask, tmask) →
      word_and (word_and tmask wmask) (word_ror x n) = word_lsr x n := by replayed

/- HOL4: ∀n w.
    w ≫ n =
    if word_bit 63 w then n2w (dimword (:64) − 2 ** (dimindex (:64) − MIN n (dimindex (:64)))) ‖ w ⋙ n else w ⋙ n -/
theorem asr (n : Nat) (w : word (Fin 64)) :
    word_asr w n =
      if word_bit 63 w then
        word_or (n2w (dimword (Fin 64) - 2 ^ (dimindex (Fin 64) - MIN n (dimindex (Fin 64))))) (word_lsr w n)
      else word_lsr w n := by replayed

/- HOL4:  [] ∀m. m < 64 ⇒ MIN m 64 = m -/
theorem asr_lem1 (m : Nat) : m < 64 → MIN m 64 = m := by replayed

/- HOL4: ∀n x wmask tmask.
    n < 64 ∧ DecodeBitMasks (1w,63w,n2w n,F) = SOME (wmask,tmask) ⇒
    n2w (18446744073709551616 − 2 ** (64 − MIN n 64)) = 0xFFFFFFFFFFFFFFFFw && ¬tmask -/
theorem asr2 {α : Type} [Nonempty α] (n : Nat) (x : α) (wmask : word (Fin 64)) (tmask : word (Fin 64)) :
    n < 64 ∧ DecodeBitMasks (n2w 1, n2w 63, n2w n, False) = some (wmask, tmask) →
      n2w (18446744073709551616 - 2 ^ (64 - MIN n 64)) = word_and (n2w 18446744073709551615) (word_1comp tmask) := by replayed

/- HOL4: ∀w n. n < 64 ⇒ v2w (shiftr (w2v w ++ w2v w) n) = w ⇄ n -/
theorem ror (w : word (Fin 64)) (n : Nat) : n < 64 → v2w (shiftr (APPEND (w2v w) (w2v w)) n) = word_ror w n := by replayed

/- HOL4: ∀a b. n2w (w2n a * w2n b DIV 18446744073709551616) = (127 >< 64) (w2w a * w2w b) -/
theorem mul_long (a : word (Fin 64)) (b : word (Fin 64)) :
    (n2w (w2n a * w2n b / (18446744073709551616 : Nat)) : word (Fin 64)) =
      word_extract 127 64 (word_mul (w2w a) (w2w b) : word (Fin 128)) := by replayed

/- HOL4:  [] ∀i. LENGTH (arm8_encode i) = 4 -/
theorem length_arm8_encode (i : instruction) : LENGTH (arm8_encode i) = 4 := by replayed

/- HOL4:  [] ∀l. LENGTH (LIST_BIND l arm8_encode) = 4 * LENGTH l -/
theorem length_arm8_enc (l : List instruction) : LENGTH (LIST_BIND l arm8_encode) = 4 * LENGTH l := by replayed

/- HOL4:  [] ∀i. arm8_encode i ≠ [] -/
theorem arm8_encode_not_nil (i : instruction) : ¬arm8_encode i = [] := by replayed

/- HOL4:  [] ∀i. (let l = arm8_enc i in LENGTH l MOD 4 = 0 ∧ l ≠ []) -/
theorem arm8_encoding (i : asm) :
    let l := arm8_enc i;
    LENGTH l % 4 = 0 ∧ ¬l = [] := by replayed

/- HOL4: ∀i. LENGTH (FLAT (MAP arm8_encode (arm8_ast i))) MOD 4 = 0 ∧ FLAT (MAP arm8_encode (arm8_ast i)) ≠ [] -/
theorem arm8_encoding_2 (i : asm) :
    LENGTH (FLAT (MAP arm8_encode (arm8_ast i))) % 4 = 0 ∧ ¬FLAT (MAP arm8_encode (arm8_ast i)) = [] := by replayed

/- HOL4:  [] -2147483648 ≤ i ∧ i ≤ 2147483647 ⇒ w2i (i2w i) = i -/
theorem offset_i2w_signed (i : Int) :
    -int_of_num 2147483648 ≤ i ∧ i ≤ int_of_num 2147483647 → w2i (i2w i : word (Fin 64)) = i := by replayed

/- HOL4:  [] target_ok arm8_target -/
theorem arm8_target_ok : target_ok arm8_target := by replayed

/- HOL4:  [] ∀i. -4351 ≤ i ∧ i ≤ 4350 ⇒ 0xFFFFFFFFFFFFEF01w ≤ i2w i ∧ i2w i ≤ 4350w -/
theorem addr_lem (i : Int) :
    -int_of_num 4351 ≤ i ∧ i ≤ int_of_num 4350 →
      word_le (n2w 18446744073709547265 : word (Fin 64)) (i2w i) ∧ word_le (i2w i : word (Fin 64)) (n2w 4350) := by replayed

/- HOL4:  [] ∀i. -256 ≤ i ∧ i ≤ 4095 ⇒ 0xFFFFFFFFFFFFFF00w ≤ i2w i ∧ i2w i ≤ 4095w -/
theorem byte_lem (i : Int) :
    -int_of_num 256 ≤ i ∧ i ≤ int_of_num 4095 →
      word_le (n2w 18446744073709551360 : word (Fin 64)) (i2w i) ∧ word_le (i2w i : word (Fin 64)) (n2w 4095) := by replayed

/- HOL4:  [] ∀m n n' i. asm_ok (Inst (Mem m n (Addr n' i))) arm8_config ⇒ 0xFFFFFFFFFFFFEF01w ≤ i2w i ∧ i2w i ≤ 4350w -/
theorem addr_bound_lem (m : memop) (n : Nat) (n' : Nat) (i : Int) :
    asm_ok (Inst (Mem m n (Addr n' i))) arm8_config →
      word_le (n2w 18446744073709547265 : word (Fin 64)) (i2w i) ∧ word_le (i2w i : word (Fin 64)) (n2w 4350) := by replayed

/- HOL4:  [] ∀m n n' i. (m = Load8 ∨ m = Store8) ∧ asm_ok (Inst (Mem m n (Addr n' i))) arm8_config ⇒ 0xFFFFFFFFFFFFFF00w ≤ i2w i ∧ i2w i ≤ 4095w -/
theorem byte_bound_lem (m : memop) (n : Nat) (n' : Nat) (i : Int) :
    (m = Load8 ∨ m = Store8) ∧ asm_ok (Inst (Mem m n (Addr n' i))) arm8_config →
      word_le (n2w 18446744073709551360 : word (Fin 64)) (i2w i) ∧ word_le (i2w i : word (Fin 64)) (n2w 4095) := by replayed

/- HOL4:  [] -1w * a + b = 0w ⇔ b = a -/
theorem mul_cmp_zero_64 (a : word (Fin 64)) (b : word (Fin 64)) :
    (word_add (word_mul (word_2comp (n2w 1)) a) b = n2w 0) = (b = a) := by replayed

/- HOL4:  [] b ≠ 0w ⇒ a + -1w * (i2w (w2i a quot w2i b) * b) = i2w (w2i a rem w2i b) -/
theorem signed_msub_rem_64 (b : word (Fin 64)) (a : word (Fin 64)) :
    ¬b = n2w 0 →
      word_add a (word_mul (word_2comp (n2w 1)) (word_mul (i2w (int_quot (w2i a) (w2i b))) b)) =
        i2w (int_rem (w2i a) (w2i b)) := by replayed

/- HOL4: ∀a b.
    (FPCompare64 (a,b) ' 3 ⇔ fp64_lessThan a b) ∧
    (¬FPCompare64 (a,b) ' 1 ∨ FPCompare64 (a,b) ' 2 ⇔ fp64_lessEqual a b) ∧ (FPCompare64 (a,b) ' 2 ⇔ fp64_equal a b) -/
theorem FPCompare64_tests (a : word (Fin 64)) (b : word (Fin 64)) :
    fcp_index (FPCompare64 (a, b)) 3 = fp64_lessThan a b ∧
      (¬fcp_index (FPCompare64 (a, b)) 1 ∨ fcp_index (FPCompare64 (a, b)) 2) = fp64_lessEqual a b ∧
        fcp_index (FPCompare64 (a, b)) 2 = fp64_equal a b := by replayed

/- HOL4: (∀m a. SND (fp64_sqrt_with_flags m a) = fp64_sqrt m a) ∧ (∀m a b. SND (fp64_add_with_flags m a b) = fp64_add m a b) ∧
  (∀m a b. SND (fp64_sub_with_flags m a b) = fp64_sub m a b) ∧
  (∀m a b. SND (fp64_mul_with_flags m a b) = fp64_mul m a b) ∧ ∀m a b. SND (fp64_div_with_flags m a b) = fp64_div m a b -/
theorem fp64_with_flags_results :
    (∀ (m : rounding) (a : word (Fin 64)), Prod.snd (fp64_sqrt_with_flags m a) = fp64_sqrt m a) ∧
      (∀ (m : rounding) (a b : word (Fin 64)), Prod.snd (fp64_add_with_flags m a b) = fp64_add m a b) ∧
        (∀ (m : rounding) (a b : word (Fin 64)), Prod.snd (fp64_sub_with_flags m a b) = fp64_sub m a b) ∧
          (∀ (m : rounding) (a b : word (Fin 64)), Prod.snd (fp64_mul_with_flags m a b) = fp64_mul m a b) ∧
            ∀ (m : rounding) (a b : word (Fin 64)), Prod.snd (fp64_div_with_flags m a b) = fp64_div m a b := by replayed

/- HOL4: (∀w. w2w (w2w w) = w) ∧ ∀w. w2w w = (31 >< 0) w -/
theorem word32_transfers :
    (∀ (w : word (Fin 32)), w2w (w2w w : word (Fin 64)) = w) ∧
      ∀ (w : word (Fin 64)), (w2w w : word (Fin 32)) = word_extract 31 0 w := by replayed

/- HOL4:  [] ∀value. FPCompare64 (value,value) = if fp64_isNan value then 3w else 6w -/
theorem FPCompare64_self (value : word (Fin 64)) :
    FPCompare64 (value, value) = if fp64_isNan value then n2w 3 else n2w 6 := by replayed

/- HOL4:  [] (fp64_isNan w ⇔ (62 >< 52) w = -1w ∧ (51 >< 0) w ≠ 0w) ∧ (fp64_isSignallingNan w ⇔ fp64_isNan w ∧ ¬word_bit 51 w) -/
theorem fp64_nan_bits (w : word (Fin 64)) :
    fp64_isNan w =
        ((word_extract 62 52 w : word (Fin 11)) = word_2comp (n2w 1) ∧ ¬(word_extract 51 0 w : word (Fin 52)) = n2w 0) ∧
      fp64_isSignallingNan w = (fp64_isNan w ∧ ¬word_bit 51 w) := by replayed

/- HOL4: (fp64_isNan (FPNaNResult (r,a,b,c)) ⇔ fp64_isNan r) ∧ (¬fp64_isNan r ⇒ FPNaNResult (r,a,b,c) = r) ∧
  ¬fp64_isSignallingNan (FPNaNResult (r,a,b,c)) -/
theorem FPNaNResult_nan (r : word (Fin 64)) (a : word (Fin 64)) (b : word (Fin 64)) (c : word (Fin 64)) :
    fp64_isNan (FPNaNResult (r, a, b, c)) = fp64_isNan r ∧
      (¬fp64_isNan r → FPNaNResult (r, a, b, c) = r) ∧ ¬fp64_isSignallingNan (FPNaNResult (r, a, b, c)) := by replayed

/- HOL4: encoder_correct arm8_target -/
theorem arm8_encoder_correct : encoder_correct arm8_target := by replayed

/- HOL4:  [] 4 int_divides i ⇒ aligned 2 (i2w i) -/
theorem aligned_i2w (i : Int) : int_divides (int_of_num 4) i → aligned 2 (i2w i : word (Fin 64)) := by replayed

/- HOL4:  []
(-134217728 ≤ i ∧ i ≤ 134217727 ∧ 4 int_divides i ⇒ 0xFFFFFFFFF8000000w ≤ i2w i ∧ i2w i ≤ 0x7FFFFFFw ∧ aligned 2 (i2w i)) ∧
  (-1048572 ≤ i ∧ i ≤ 1048579 ∧ 4 int_divides i ⇒ 0xFFFFFFFFFFF00004w ≤ i2w i ∧ i2w i ≤ 0x100003w ∧ aligned 2 (i2w i)) ∧
  (-2147483648 ≤ i ∧ i ≤ 2147483647 ∧ 4 int_divides i ⇒ 0xFFFFFFFF80000000w ≤ i2w i ∧ i2w i ≤ 0x7FFFFFFFw ∧ aligned 2 (i2w i)) -/
theorem branch_offset_i2w (i : Int) :
    (-int_of_num 134217728 ≤ i ∧ i ≤ int_of_num 134217727 ∧ int_divides (int_of_num 4) i →
        word_le (n2w 18446744073575333888 : word (Fin 64)) (i2w i) ∧
          word_le (i2w i : word (Fin 64)) (n2w 134217727) ∧ aligned 2 (i2w i : word (Fin 64))) ∧
      (-int_of_num 1048572 ≤ i ∧ i ≤ int_of_num 1048579 ∧ int_divides (int_of_num 4) i →
          word_le (n2w 18446744073708503044 : word (Fin 64)) (i2w i) ∧
            word_le (i2w i : word (Fin 64)) (n2w 1048579) ∧ aligned 2 (i2w i : word (Fin 64))) ∧
        (-int_of_num 2147483648 ≤ i ∧ i ≤ int_of_num 2147483647 ∧ int_divides (int_of_num 4) i →
          word_le (n2w 18446744071562067968 : word (Fin 64)) (i2w i) ∧
            word_le (i2w i : word (Fin 64)) (n2w 2147483647) ∧ aligned 2 (i2w i : word (Fin 64))) := by replayed

end arm8_targetProof
