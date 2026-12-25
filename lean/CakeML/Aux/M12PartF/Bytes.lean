import CakeML.Prelude.Words
import CakeML.Aux.PartA.Basic

open Classical
noncomputable section
namespace Aux.M12PartF

theorem dim8 : HOL.dimindex (Fin 8) = 8 := _root_.Aux.dimindex_8
theorem dim32 : HOL.dimindex (Fin 32) = 32 := _root_.Aux.dimindex_32

theorem slice_alt_bits {α : Type} (h l n : Nat) (w : HOL.word α) (hl : l ≤ h)
    (hn : n < HOL.dimindex α) :
    (HOL.word_slice_alt h l w).getLsbD n = (decide (l ≤ n ∧ n < h) && w.getLsbD n) := by
  have hm : w.toNat % 2^l = (w.toNat % 2^h) % 2^l :=
    (Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hl)).symm
  have he : w.toNat % 2^h - w.toNat % 2^l = 2^l * (w.toNat % 2^h / 2^l) := by
    have hd := Nat.div_add_mod (w.toNat % 2^h) (2^l)
    omega
  rw [HOL.word_slice_alt, BitVec.getLsbD_ofNat]
  simp only [HOL.MOD_2EXP, HOL.w2n]
  rw [he, Nat.testBit_two_pow_mul, Nat.testBit_div_two_pow]
  by_cases h1 : l ≤ n
  · rw [Nat.sub_add_cancel h1, Nat.testBit_mod_two_pow]
    simp [hn, h1, BitVec.getLsbD]
  · simp [h1]

theorem w2w_bits {α β : Type} (w : HOL.word α) (n : Nat) (hn : n < HOL.dimindex β) :
    (HOL.w2w w : HOL.word β).getLsbD n = w.getLsbD n := by
  rw [HOL.w2w, BitVec.getLsbD_ofNat]
  simp [hn, BitVec.getLsbD]

theorem byte_high (b : HOL.word8) (n : Nat) (hn : 8 ≤ n) : b.getLsbD n = false :=
  BitVec.getLsbD_of_ge b n (by rw [dim8]; exact hn)

theorem byte_index_32 (a : HOL.word32) (be : Prop) :
    HOL.byte_index a be = if be then 8 * (3 - a.toNat % 4) else 8 * (a.toNat % 4) := by
  simp only [HOL.byte_index, dim32, HOL.w2n]

theorem set_byte_bits (a : HOL.word32) (b : HOL.word8) (w : HOL.word32) (be : Prop) (n : Nat)
    (hn : n < 32) :
    (HOL.set_byte a b w be).getLsbD n =
      if HOL.byte_index a be ≤ n ∧ n < HOL.byte_index a be + 8
        then b.getLsbD (n - HOL.byte_index a be) else w.getLsbD n := by
  have hd : n < HOL.dimindex (Fin 32) := by rw [dim32]; exact hn
  have hi : HOL.byte_index a be + 8 ≤ HOL.dimindex (Fin 32) := by
    have h32 := dim32
    rw [byte_index_32]
    split <;> omega
  simp only [HOL.set_byte]
  generalize HOL.byte_index a be = i at *
  rw [BitVec.getLsbD_or, BitVec.getLsbD_or, slice_alt_bits _ _ _ _ hi hd,
    slice_alt_bits _ _ _ _ (Nat.zero_le _) hd, BitVec.getLsbD_shiftLeft,
    w2w_bits _ _ (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hd)]
  by_cases h1 : n < i
  · have h2 : ¬ (i ≤ n ∧ n < i + 8) := by omega
    have h3 : ¬ (i + 8 ≤ n) := by omega
    simp [h1, h2, h3]
  · by_cases h2 : n < i + 8
    · have h3 : i ≤ n ∧ n < i + 8 := by omega
      have h4 : ¬ (i + 8 ≤ n) := by omega
      simp [h1, h3, h4, hd]
    · have h3 : ¬ (i ≤ n ∧ n < i + 8) := by omega
      have h4 : i + 8 ≤ n := by omega
      simp [h1, h3, h4, hd, byte_high b (n - i) (by omega)]

theorem index0 (be : Prop) : HOL.byte_index (HOL.n2w 0 : HOL.word32) be = if be then 24 else 0 := by
  simp [byte_index_32, dim32]
theorem index1 (be : Prop) : HOL.byte_index (HOL.n2w 1 : HOL.word32) be = if be then 16 else 8 := by
  simp [byte_index_32, dim32]
theorem index2 (be : Prop) : HOL.byte_index (HOL.n2w 2 : HOL.word32) be = if be then 8 else 16 := by
  simp [byte_index_32, dim32]
theorem index3 (be : Prop) : HOL.byte_index (HOL.n2w 3 : HOL.word32) be = if be then 0 else 24 := by
  simp [byte_index_32, dim32]

theorem word_of_four_bytes (be : Prop) (b0 b1 b2 b3 : HOL.word8) :
    HOL.word_of_bytes be (HOL.n2w 0 : HOL.word32) [b0, b1, b2, b3] =
      if be then HOL.word_lsl (HOL.w2w b0) 24 ||| HOL.word_lsl (HOL.w2w b1) 16 |||
          HOL.word_lsl (HOL.w2w b2) 8 ||| HOL.w2w b3
        else HOL.w2w b0 ||| HOL.word_lsl (HOL.w2w b1) 8 ||| HOL.word_lsl (HOL.w2w b2) 16 |||
          HOL.word_lsl (HOL.w2w b3) 24 := by
  have e1 : (HOL.n2w 0 + 1 : HOL.word32) = HOL.n2w 1 := by simp
  have e2 : (HOL.n2w 1 + 1 : HOL.word32) = HOL.n2w 2 := (BitVec.ofNat_add 1 1).symm
  have e3 : (HOL.n2w 2 + 1 : HOL.word32) = HOL.n2w 3 := (BitVec.ofNat_add 2 1).symm
  simp only [HOL.word_of_bytes, e1, e2, e3]
  apply BitVec.eq_of_getLsbD_eq
  intro n hd
  have hn : n < 32 := by rw [← dim32]; exact hd
  have hs (k : Nat) : n - k < HOL.dimindex (Fin 32) := Nat.lt_of_le_of_lt (Nat.sub_le _ _) hd
  simp only [set_byte_bits _ _ _ _ _ hn, index0, index1, index2, index3]
  by_cases hbe : be
  all_goals simp only [hbe, ↓reduceIte, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
    w2w_bits _ _ hd, w2w_bits _ _ (hs _), hd, decide_true, Bool.true_and]
  all_goals
    by_cases h1 : n < 8
    · have h2 : n < 16 := by omega
      have h3 : n < 24 := by omega
      have g1 : ¬ 8 ≤ n := by omega
      have g2 : ¬ 16 ≤ n := by omega
      have g3 : ¬ 24 ≤ n := by omega
      simp [h1, h2, h3, g1, g2, g3]
    · have g1 : 8 ≤ n := by omega
      by_cases h2 : n < 16
      · have h3 : n < 24 := by omega
        have g2 : ¬ 16 ≤ n := by omega
        have g3 : ¬ 24 ≤ n := by omega
        simp [h1, h2, h3, g1, g2, g3, byte_high _ n g1]
      · have g2 : 16 ≤ n := by omega
        by_cases h3 : n < 24
        · have g3 : ¬ 24 ≤ n := by omega
          simp [h1, h2, h3, g1, g2, g3, byte_high _ n g1, byte_high _ (n - 8) (by omega)]
        · have g3 : 24 ≤ n := by omega
          simp [h1, h2, h3, g1, g2, g3, hn, byte_high _ n g1, byte_high _ (n - 8) (by omega),
            byte_high _ (n - 16) (by omega)]

theorem get_byte0 (w : HOL.word32) (be : Prop) : HOL.get_byte (HOL.n2w 0) w be =
    if be then HOL.w2w (HOL.word_lsr w 24) else HOL.w2w w := by
  rw [HOL.get_byte, index0]
  split <;> simp
theorem get_byte1 (w : HOL.word32) (be : Prop) : HOL.get_byte (HOL.n2w 1) w be =
    if be then HOL.w2w (HOL.word_lsr w 16) else HOL.w2w (HOL.word_lsr w 8) := by
  rw [HOL.get_byte, index1]
  split <;> rfl
theorem get_byte2 (w : HOL.word32) (be : Prop) : HOL.get_byte (HOL.n2w 2) w be =
    if be then HOL.w2w (HOL.word_lsr w 8) else HOL.w2w (HOL.word_lsr w 16) := by
  rw [HOL.get_byte, index2]
  split <;> rfl
theorem get_byte3 (w : HOL.word32) (be : Prop) : HOL.get_byte (HOL.n2w 3) w be =
    if be then HOL.w2w w else HOL.w2w (HOL.word_lsr w 24) := by
  rw [HOL.get_byte, index3]
  split <;> simp

end Aux.M12PartF
