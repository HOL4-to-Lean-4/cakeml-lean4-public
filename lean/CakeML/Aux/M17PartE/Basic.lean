import CakeML.Aux.PartA.Basic
import CakeML.Misc.Misc

namespace Aux.M17PartE
open HOL

theorem align_nat {α : Type} (k : Nat) (x : word α) :
    w2n (align k x) = w2n x - w2n x % 2 ^ k := by
  have hd := Aux.dimindex_pos α
  have hx := x.isLt
  unfold align word_slice SLICE MOD_2EXP w2n n2w
  rw [Nat.sub_add_cancel hd, Nat.mod_eq_of_lt hx, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega)]

theorem aligned_mod {α : Type} (k : Nat) (x : word α) :
    aligned k x ↔ w2n x % 2 ^ k = 0 := by
  unfold aligned
  rw [← BitVec.toNat_inj, show (align k x).toNat = _ from align_nat k x]
  have := Nat.mod_le (w2n x) (2 ^ k)
  change w2n x - w2n x % 2 ^ k = w2n x ↔ _
  omega

theorem byte32 {α : Type} (h : dimindex α = 32) (x : word α) :
    w2n (byte_align x) = w2n x - w2n x % 4 := by
  unfold byte_align
  rw [h, Aux.LOG2_eq (32 / 8) 2 (by decide) (by decide)]
  exact align_nat 2 x

theorem byte64 {α : Type} (h : dimindex α = 64) (x : word α) :
    w2n (byte_align x) = w2n x - w2n x % 8 := by
  unfold byte_align
  rw [h, Aux.LOG2_eq (64 / 8) 3 (by decide) (by decide)]
  exact align_nat 3 x

theorem add_nat {α : Type} (x : word α) (n : Nat) :
    w2n (word_add x (n2w n)) = (w2n x + n) % 2 ^ dimindex α := by
  simp only [word_add, n2w, w2n, BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.add_mod_mod]

theorem word_eq {α : Type} (x y : word α) : x = y ↔ w2n x = w2n y :=
  BitVec.toNat_inj.symm

theorem low_byte {α : Type} (x : word α) (i : Nat) (hi : i < dimindex α) :
    (w2w (w2w x : word (Fin 8)) : word α).getLsbD i =
      (decide (i < 8) && x.getLsbD i) := by
  simp only [w2w, w2n, n2w, BitVec.getLsbD_ofNat, BitVec.testBit_toNat,
    Aux.dimindex_8, decide_eq_true hi, Bool.true_and]

theorem shifted_byte {α : Type} (x : word α) (n i : Nat) (hi : i < dimindex α) :
    (word_lsl (w2w (w2w (word_lsr x n) : word (Fin 8)) : word α) n).getLsbD i =
      (decide (n ≤ i ∧ i < n + 8) && x.getLsbD i) := by
  unfold word_lsl word_lsr
  rw [BitVec.getLsbD_shiftLeft, low_byte _ _ (by omega), BitVec.getLsbD_ushiftRight]
  by_cases hn : i < n
  · simp [hn, Nat.not_le_of_lt hn]
  · have he : i - n < 8 ↔ i < n + 8 := by omega
    simp [hi, hn, Nat.le_of_not_lt hn, Nat.add_sub_of_le (Nat.le_of_not_lt hn), he]

theorem low_bit {α : Type} (x : word α) :
    word_and (n2w 1) x = n2w 0 ↔ w2n x % 2 = 0 := by
  have h : 1 < 2 ^ dimindex α := Nat.one_lt_two_pow (by have := Aux.dimindex_pos α; omega)
  rw [word_eq]
  simp only [word_and, n2w, w2n, BitVec.toNat_and, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt h, Nat.zero_mod, Nat.and_comm 1, Nat.and_one_is_mod]

theorem flat_replicate {α : Type} (n : Nat) (l : List α) :
    LENGTH (FLAT (REPLICATE n l)) = n * LENGTH l := by
  induction n with
  | zero => simp [REPLICATE, FLAT, LENGTH]
  | succ n ih =>
    simp only [REPLICATE, FLAT, LENGTH, List.length_append, Nat.succ_mul] at *
    omega

theorem find_mem {α : Type} [Nonempty α] (s : α) (ls : List α) (h : MEM s ls) :
    ∃ i, EL i ls = s ∧ ∀ n, misc.find_index s ls n = some (n + i) := by
  induction ls with
  | nil => simp [MEM] at h
  | cons a ls ih =>
    by_cases ha : a = s
    · exact ⟨0, by rw [Aux.EL_zero, ha], fun n => by simp [misc.find_index, ha]⟩
    · have hm : MEM s ls := by simpa [MEM, Ne.symm ha] using h
      obtain ⟨i, hi, hf⟩ := ih hm
      exact ⟨i + 1, by rw [Aux.EL_succ, hi], fun n => by
        rw [misc.find_index, if_neg ha, hf, Nat.add_right_comm, Nat.add_assoc]⟩

end Aux.M17PartE
