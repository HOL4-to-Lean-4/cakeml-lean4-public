import CakeML.Hol4.Easy
import CakeML.Aux.PartA.Basic
import CakeML.Prelude.M18Library
import CakeML.Prelude.M19Library
import CakeML.Prelude.IntBitwise
open scoped Hol4
/-! Facts of HOL4's library about words, integers, bits, division, sparse trees and lists, under their HOL4 names.
The statements come from HOL4's own theorems. -/
open Classical HOL
set_option autoImplicit false
namespace Hol4Facts
private theorem dpos (α : Type) : 0 < dimindex α := by unfold dimindex; split <;> omega
private theorem msb_iff {α : Type} (w : word α) : word_msb w = (w.msb = true) := by
  have := dpos α
  unfold word_msb fcp_index; rw [if_pos (by omega), BitVec.msb_eq_getLsbD_last]
private theorem idx {α : Type} (w : word α) (i : Nat) (h : i ≤ dimindex α - 1) : fcp_index w i = (w.toNat.testBit i = true) := by
  have := dpos α
  unfold fcp_index; rw [if_pos (by omega)]; rfl
private theorem MIN_eq (a b : Nat) : MIN a b = min a b := by unfold MIN; split <;> omega
private theorem tb_BITS (h l n i : Nat) : (BITS h l n).testBit i = (decide (i < h + 1 - l) && n.testBit (l + i)) := by
  simp [BITS, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.add_comm]
private theorem mm (x a b : Nat) : x % 2 ^ a % 2 ^ b = x % 2 ^ min a b := by
  rcases Nat.le_total a b with h | h
  · rw [Nat.min_eq_left h, Nat.mod_eq_of_lt]
    exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos a)) (Nat.pow_le_pow_right (by omega) h)
  · rw [Nat.min_eq_right h, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 h)]
private theorem mmono (x a b : Nat) (h : a ≤ b) : x % 2 ^ a ≤ x % 2 ^ b := by
  have := Nat.mod_le (x % 2 ^ b) (2 ^ a)
  rwa [mm, Nat.min_eq_right h] at this
private theorem BITS_lt (h l n d : Nat) (hd : h + 1 - l ≤ d) : BITS h l n < 2 ^ d :=
  Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.pow_le_pow_right (by omega) hd)
private theorem BITS_mod (h l n d : Nat) (hd : 0 < d) : BITS h l (n % 2 ^ d) = BITS (min h (d - 1)) l n := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [tb_BITS, Nat.testBit_mod_two_pow]
  rw [Bool.eq_iff_iff]; simp; constructor
  · rintro ⟨a, b, c⟩; exact ⟨by omega, c⟩
  · rintro ⟨a, c⟩; exact ⟨by omega, by omega, c⟩
-- words
theorem LSL_ONE : ∀ {α : Type} (a : word α), word_lsl a 1 = a + a := by
  intro α a; apply BitVec.eq_of_toNat_eq
  simp [Nat.shiftLeft_eq]; congr 1; omega
-- words
theorem ONE_LT_dimword : ∀ {α : Type}, 1 < dimword α := by
  intro α; exact Nat.one_lt_two_pow (by have := dpos α; omega)
-- words
theorem WORD_ADD_OR : ∀ {α : Type} (a b : word α), a &&& b = n2w 0 → a + b = a ||| b := by
  intro α a b h; exact BitVec.add_eq_or_of_and_eq_zero a b (by simpa using h)
-- words
theorem WORD_ALL_BITS : ∀ {α : Type} (a : word α) (n : Nat), dimindex α - 1 ≤ n → word_bits n 0 a = a := by
  intro α a n h; apply BitVec.eq_of_toNat_eq
  have := dpos α
  have h2 : a.toNat < 2 ^ (n + 1 - 0) := Nat.lt_of_lt_of_le a.isLt (Nat.pow_le_pow_right (by omega) (by omega))
  simp only [word_bits, BITS, Nat.pow_zero, Nat.div_one, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt a.isLt]
-- words
theorem WORD_AND_EXP_SUB1 : ∀ {α : Type} (n m : Nat), (n2w m : word α) &&& n2w (2 ^ n - 1) = n2w (m % 2 ^ n) := by
  intro α n m; apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_ofNat, Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one, hi, decide_true, Bool.true_and, Bool.and_comm]
-- words
theorem WORD_LESS_OR_EQ : ∀ {α : Type} (a b : word α), word_le a b = (word_lt a b ∨ a = b) := by
  intro α a b; apply propext; unfold word_le word_lt
  by_cases h : a = b
  · subst h; simp
  · have : a.toNat ≠ b.toNat := fun e => h (BitVec.eq_of_toNat_eq e)
    have e : (a.toNat ≤ b.toNat) = (a.toNat < b.toNat) := propext (by omega)
    simp only [w2n, h, or_false, e]
-- words
theorem WORD_LESS_REFL : ∀ {α : Type} (a : word α), ¬word_lt a a := by
  intro α a; simp [word_lt]
-- words
theorem WORD_LOWER_NOT_EQ : ∀ {α : Type} (a b : word α), word_lo a b → ¬a = b := by
  intro α a b h e; subst e; simp [word_lo] at h
-- words
theorem WORD_LOWER_REFL : ∀ {α : Type} (a : word α), ¬word_lo a a := by
  intro α a; simp [word_lo]
-- words
theorem WORD_LO_word_0 : ∀ {α β : Type}, (∀ (a : word α), word_lo (n2w 0) a = ¬a = n2w 0) ∧ ∀ (a : word β), ¬word_lo a (n2w 0) := by
  intro α β; refine ⟨fun a => ?_, fun a => by simp [word_lo]⟩
  apply propext; simp [word_lo, BitVec.toNat_eq, Nat.pos_iff_ne_zero]
-- words
theorem WORD_LT : ∀ {α : Type} (a b : word α), word_lt a b = (word_msb a = word_msb b ∧ w2n a < w2n b ∨ word_msb a ∧ ¬word_msb b) := by
  intro α a b; apply propext; unfold word_lt
  by_cases ha : word_msb a <;> by_cases hb : word_msb b <;> simp [ha, hb]
-- words
theorem WORD_NEG : ∀ {α : Type} (a : word α), -a = ~~~a + n2w 1 := by
  intro α a; exact BitVec.neg_eq_not_add a
-- words
theorem WORD_NEG_1 : ∀ {α : Type}, -(n2w 1 : word α) = word_T := by
  intro α; apply BitVec.eq_of_toNat_eq
  have h : 1 < 2 ^ dimindex α := Nat.one_lt_two_pow (by have := dpos α; omega)
  simp only [word_T, UINT_MAX, dimword, BitVec.toNat_neg, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]
-- words
theorem WORD_NEG_1_T : ∀ {α : Type}, -(n2w 1 : word α) = word_T := by
  exact WORD_NEG_1
-- words
theorem WORD_NOT : ∀ {α : Type} (a : word α), ~~~a = -a - n2w 1 := by
  intro α a; rw [BitVec.neg_eq_not_add]; exact (BitVec.add_sub_cancel _ _).symm
-- words
theorem WORD_NOT_LESS : ∀ {α : Type} (a b : word α), (¬word_lt a b) = word_le b a := by
  intro α a b; apply propext; unfold word_lt word_le
  by_cases ha : word_msb a <;> by_cases hb : word_msb b <;> simp [ha, hb]
-- words
theorem WORD_NOT_LOWER : ∀ {α : Type} (a b : word α), (¬word_lo a b) = word_ls b a := by
  intro α a b; apply propext; simp [word_lo, word_ls]
-- words
theorem WORD_NOT_LOWER_EQUAL : ∀ {α : Type} (a b : word α), (¬word_ls a b) = word_lo b a := by
  intro α a b; apply propext; simp [word_lo, word_ls]
-- words
theorem WORD_w2w_OVER_ADD : ∀ {α β : Type} (a b : word α), (w2w (a + b) : word β) = word_bits (dimindex α - 1) 0 (w2w a + w2w b) := by
  intro α β a b; apply BitVec.eq_of_toNat_eq
  have := dpos α
  have e : dimindex α - 1 + 1 - 0 = dimindex α := by omega
  simp only [w2w, word_bits, BITS, e, Nat.pow_zero, Nat.div_one, BitVec.toNat_ofNat, BitVec.toNat_add, ← Nat.add_mod]
  simp only [mm]; congr 2; omega
-- words
theorem WORD_w2w_OVER_BITWISE : ∀ {α β : Type},
  (∀ (a b : word α), (w2w a : word β) &&& (w2w b : word β) = (w2w (a &&& b) : word β)) ∧
    (∀ (a b : word α), (w2w a : word β) ||| (w2w b : word β) = (w2w (a ||| b) : word β)) ∧
      ∀ (a b : word α), (w2w a : word β) ^^^ (w2w b : word β) = (w2w (a ^^^ b) : word β) := by
  intro α β
  refine ⟨fun a b => ?_, fun a b => ?_, fun a b => ?_⟩ <;>
  · apply BitVec.eq_of_toNat_eq
    simp [w2w, Nat.and_mod_two_pow, Nat.or_mod_two_pow, Nat.xor_mod_two_pow]
-- words
theorem dimindex_32 : dimindex (Fin 32) = 32 := by
  exact Aux.dimindex_32
-- words
theorem dimindex_64 : dimindex (Fin 64) = 64 := by
  exact Aux.dimindex_64
-- words
theorem dimindex_lt_dimword : ∀ {α : Type}, dimindex α < dimword α := by
  intro α; exact Nat.lt_two_pow_self
-- words
theorem dimword_IS_TWICE_INT_MIN : ∀ {α : Type}, dimword α = 2 * INT_MIN α := by
  intro α; have := dpos α
  unfold dimword HOL.INT_MIN
  rw [← Nat.pow_succ']; congr 1; omega
-- words
theorem lsl_lsr : ∀ {α : Type} (a : word α) (n : Nat), w2n a * 2 ^ n < dimword α → word_lsr (word_lsl a n) n = a := by
  intro α a n h; apply BitVec.eq_of_toNat_eq
  unfold dimword at h
  simp [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt h, Nat.mul_div_cancel _ (Nat.two_pow_pos n)]
-- words
theorem n2w_mod : ∀ {α : Type} (n : Nat), (n2w (n % dimword α) : word α) = n2w n := by
  intro α n; apply BitVec.eq_of_toNat_eq; simp [dimword]
-- words
theorem n2w_sub : ∀ {α : Type} (n m : Nat), m ≤ n → (n2w (n - m) : word α) = n2w n - n2w m := by
  intro α n m h
  have e : (n2w n : word α) = n2w (n - m) + n2w m := by
    rw [n2w, n2w, n2w, ← BitVec.ofNat_add, Nat.sub_add_cancel h]
  rw [e, BitVec.add_sub_cancel]
-- words
theorem w2n_lsr : ∀ {α : Type} (a : word α) (n : Nat), w2n (word_lsr a n) = w2n a / 2 ^ n := by
  intro α a n; simp [Nat.shiftRight_eq_div_pow]
-- words
theorem w2n_minus1 : ∀ {α : Type}, w2n (-(n2w 1 : word α)) = dimword α - 1 := by
  intro α
  have h : 1 < 2 ^ dimindex α := Nat.one_lt_two_pow (by have := dpos α; omega)
  simp only [dimword, w2n, BitVec.toNat_neg, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]
  exact Nat.mod_eq_of_lt (by omega)
-- words
theorem w2n_w2w : ∀ {α β : Type} (a : word α), w2n (w2w a : word β) = if dimindex α ≤ dimindex β then w2n a else w2n (word_bits (dimindex β - 1) 0 a) := by
  intro α β a
  have := dpos β
  have e : dimindex β - 1 + 1 - 0 = dimindex β := by omega
  split
  · rename_i h
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le a.isLt (Nat.pow_le_pow_right (by omega) h))
  · simp only [w2w, w2n, word_bits, BITS, e, Nat.pow_zero, Nat.div_one, BitVec.toNat_ofNat]
    rw [mm, Nat.min_eq_left (by omega)]
-- words
theorem w2w_n2w : ∀ {α β : Type} (n : Nat), (w2w (n2w n : word α) : word β) = if dimindex β ≤ dimindex α then n2w n else n2w (BITS (dimindex α - 1) 0 n) := by
  intro α β n
  have := dpos α
  have e : dimindex α - 1 + 1 - 0 = dimindex α := by omega
  have e2 : BITS (dimindex α - 1) 0 n = n % 2 ^ dimindex α := by simp only [BITS, e, Nat.pow_zero, Nat.div_one]
  split
  · rename_i h
    apply BitVec.eq_of_toNat_eq
    simp only [w2w, w2n, BitVec.toNat_ofNat]
    rw [mm, Nat.min_eq_right h]
  · rw [e2]; simp only [w2w, w2n, BitVec.toNat_ofNat]
-- words
theorem w2w_w2w : ∀ {α β γ : Type} (a : word α), (w2w (w2w a : word β) : word γ) = w2w (word_bits (dimindex β - 1) 0 a) := by
  intro α β γ a
  have := dpos β
  have e : dimindex β - 1 + 1 - 0 = dimindex β := by omega
  apply BitVec.eq_of_toNat_eq
  simp only [w2w, w2n, word_bits, BITS, e, Nat.pow_zero, Nat.div_one, BitVec.toNat_ofNat]
  congr 1
  rcases Nat.le_total (dimindex β) (dimindex α) with h | h
  · rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.pow_le_pow_right (by omega) h))]
  · rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le a.isLt (Nat.pow_le_pow_right (by omega) h)), Nat.mod_eq_of_lt a.isLt]
-- words
theorem word_1comp_n2w : ∀ {α : Type} (n : Nat), ~~~(n2w n : word α) = n2w (dimword α - 1 - n % dimword α) := by
  intro α n; apply BitVec.eq_of_toNat_eq
  have := Nat.two_pow_pos (dimindex α)
  simp only [dimword, BitVec.toNat_not, BitVec.toNat_ofNat]
  exact (Nat.mod_eq_of_lt (by omega)).symm
-- words
theorem word_and_lsl_eq_0 : ∀ {α : Type} (n : Nat) (a b : word α), w2n a < 2 ^ n → a &&& word_lsl b n = n2w 0 := by
  intro α n a b h; apply BitVec.eq_of_getLsbD_eq; intro i hi
  by_cases hn : i < n
  · simp [hn]
  · have : a.getLsbD i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by omega) (by omega)))
    simp [this]
-- words
theorem word_bit_n2w : ∀ {α : Type} (n m : Nat), word_bit n (n2w m : word α) = (n ≤ dimindex α - 1 ∧ BIT n m) := by
  intro α n m; apply propext; unfold word_bit
  apply and_congr_right; intro h
  have := dpos α
  rw [idx _ _ h, BitVec.toNat_ofNat, Nat.testBit_mod_two_pow]
  unfold BIT; simp [show n < dimindex α by omega, Nat.testBit_eq_decide_div_mod_eq]
-- words
theorem word_bit_or : ∀ {α : Type} (n : Nat) (a b : word α), word_bit n (a ||| b) = (word_bit n a ∨ word_bit n b) := by
  intro α n a b; apply propext; unfold word_bit
  by_cases h : n ≤ dimindex α - 1
  · simp [h, idx]
  · simp [h]
-- words
theorem word_bit_test : ∀ {α : Type} (n : Nat) (a : word α), word_bit n a = ¬a &&& n2w (2 ^ n) = n2w 0 := by
  intro α n a; apply propext
  have := dpos α
  have key : (a &&& n2w (2 ^ n) = n2w 0) ↔ ¬(n ≤ dimindex α - 1 ∧ a.toNat.testBit n = true) := by
    constructor
    · rintro h ⟨hn, ht⟩
      have := congrArg (fun w => BitVec.getLsbD w n) h
      simp [show n < dimindex α by omega, BitVec.getLsbD, ht] at this
    · intro h; apply BitVec.eq_of_getLsbD_eq; intro i hi
      by_cases e : n = i
      · subst e
        have : a.getLsbD n = false := by
          cases hb : a.getLsbD n
          · rfl
          · exact absurd ⟨by omega, hb⟩ h
        simp [this]
      · simp [BitVec.getLsbD_ofNat, Nat.testBit_two_pow, e]
  rw [key, Classical.not_not]; unfold word_bit
  exact and_congr_right fun hn => by rw [idx _ _ hn]
-- words
theorem word_bits_n2w : ∀ {α : Type} (n m k : Nat), word_bits n m (n2w k : word α) = n2w (BITS (MIN n (dimindex α - 1)) m k) := by
  intro α n m k
  unfold word_bits; rw [MIN_eq, show w2n (n2w k : word α) = k % 2 ^ dimindex α from BitVec.toNat_ofNat .., BITS_mod _ _ _ _ (dpos α)]
-- words
theorem word_extract_n2w : ∀ {α β : Type} (n m k : Nat),
  word_extract n m (n2w k : word α) =
    if dimindex β ≤ dimindex α then (n2w (BITS (MIN n (dimindex α - 1)) m k) : word β)
    else n2w (BITS (MIN (MIN n (dimindex α - 1)) (dimindex α - 1 + m)) m k) := by
  intro α β n m k
  have := dpos α
  have hlt : BITS (min n (dimindex α - 1)) m k < 2 ^ dimindex α := BITS_lt _ _ _ _ (by omega)
  have e : min (min n (dimindex α - 1)) (dimindex α - 1 + m) = min n (dimindex α - 1) := by omega
  simp only [word_extract, w2w, word_bits, w2n, MIN_eq, e, ite_self, BitVec.toNat_ofNat, BITS_mod _ _ _ _ (dpos α), Nat.mod_eq_of_lt hlt]
-- words
theorem word_lsl_n2w : ∀ {α : Type} (n m : Nat), word_lsl (n2w m : word α) n = if dimindex α - 1 < n then n2w 0 else n2w (m * 2 ^ n) := by
  intro α n m
  have := dpos α
  apply BitVec.eq_of_toNat_eq
  split
  · have : 2 ^ dimindex α ∣ 2 ^ n := Nat.pow_dvd_pow 2 (by omega)
    simp [Nat.shiftLeft_eq, Nat.mod_eq_zero_of_dvd (Nat.dvd_trans this (Nat.dvd_mul_left _ (m % 2 ^ dimindex α)))]
  · simp [Nat.shiftLeft_eq, Nat.mod_mul_mod]
-- words
theorem word_lsr_n2w : ∀ {α : Type} (a : word α) (n : Nat), word_lsr a n = word_bits (dimindex α - 1) n a := by
  intro α a n
  have := dpos α
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  unfold word_bits
  simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ofNat, tb_BITS, hi, decide_true, Bool.true_and, BitVec.testBit_toNat]
  by_cases h : i < dimindex α - 1 + 1 - n
  · simp [h]
  · simp [h, BitVec.getLsbD_of_ge a (n + i) (by omega)]
-- words
theorem word_msb_n2w_numeric : ∀ {α : Type} (n : Nat), word_msb (n2w n : word α) = (INT_MIN α ≤ n % dimword α) := by
  intro α n; apply propext
  have := dpos α
  have e : 2 ^ dimindex α = 2 * 2 ^ (dimindex α - 1) := by rw [← Nat.pow_succ']; congr 1; omega
  rw [msb_iff, BitVec.msb_eq_decide]; simp [HOL.INT_MIN, dimword]
-- words
theorem word_msb_neg : ∀ {α : Type} (a : word α), word_msb a = word_lt a (n2w 0) := by
  intro α a; apply propext
  have h0 : ¬word_msb (n2w 0 : word α) := by simp [msb_iff]
  unfold word_lt
  by_cases h : word_msb a <;> simp [h, h0]
-- words
theorem word_slice_n2w : ∀ {α : Type} (n m k : Nat), word_slice n m (n2w k : word α) = n2w (SLICE (MIN n (dimindex α - 1)) m k) := by
  intro α n m k
  have := dpos α
  unfold word_slice; rw [MIN_eq, show w2n (n2w k : word α) = k % 2 ^ dimindex α from BitVec.toNat_ofNat ..]
  congr 1; unfold SLICE MOD_2EXP
  rw [mm, mm]
  have e : min (dimindex α) (n + 1) = min n (dimindex α - 1) + 1 := by omega
  rw [e]
  by_cases h : m ≤ dimindex α
  · rw [Nat.min_eq_right h]
  · have h1 := mmono k (min n (dimindex α - 1) + 1) (min (dimindex α) m) (by omega)
    have h2 := mmono k (min n (dimindex α - 1) + 1) m (by omega)
    omega
-- words
theorem word_sub_w2n : ∀ {α : Type} (a b : word α), word_ls b a → w2n (a - b) = w2n a - w2n b := by
  intro α a b h; exact BitVec.toNat_sub_of_le h
-- HOL4 marks these with `[simp]`
attribute [hol_ss] ONE_LT_dimword WORD_LESS_REFL WORD_LOWER_REFL
end Hol4Facts
