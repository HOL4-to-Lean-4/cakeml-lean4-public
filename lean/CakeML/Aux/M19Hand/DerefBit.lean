import CakeML.Compiler.Backend.Proofs.DataToWordAssignMemProofDefs
import CakeML.Aux.M12PartF.Bytes

/-! `deref_bit_lemma` of data_to_word_assign_memProof, proved directly. HOL4's proof is replayed, but it speaks about HOL4's update of general finite arrays,
and this library defines `FCP_UPDATE` with shifts on `BitVec`. The facts F1 to F4 say what the shifts and masks do to one bit. -/

namespace Aux.M19Hand
open Classical HOL
theorem F1 (d : Nat) (hd : d = 32 ∨ d = 64) (n : Nat) (hn : n < 2 ^ d / 4) : BitVec.ofNat d (2 * n) >>> 4 = BitVec.ofNat d (n / 8) := by
  apply BitVec.eq_of_toNat_eq
  rcases hd with rfl | rfl <;> simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow] <;> omega
theorem F2 (d : Nat) (hd : d = 32 ∨ d = 64) (n : Nat) (hn : n < 2 ^ d / 4) :
    (BitVec.ofNat d 7 &&& BitVec.ofNat d (2 * n) >>> 1).toNat = n % 8 := by
  have h (x : Nat) : 7 &&& x = x % 8 := by rw [Nat.and_comm]; exact Nat.and_two_pow_sub_one_eq_mod x 3
  rcases hd with rfl | rfl <;> simp only [BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow] <;>
    (rw [show 7 % _ = 7 from rfl, h]; omega)
theorem F3 (d e : Nat) (hd : d = 32 ∨ d = 64) (he : e = 8) (k : Nat) (_ : k < 8) (b : BitVec e) [i : Decidable (b.getLsbD k = true)] :
    BitVec.ofNat d 1 &&& BitVec.ofNat d b.toNat >>> k = BitVec.ofNat d (if b.getLsbD k = true then 1 else 0) := by
  have hb := b.isLt
  have hs : b.toNat < 2 ^ d := by subst he; rcases hd with rfl | rfl <;> omega
  have hd0 : 1 < 2 ^ d := by rcases hd with rfl | rfl <;> decide
  apply BitVec.eq_of_toNat_eq
  have hq : b.toNat / 2 ^ k < 2 ^ d := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hs
  have e1 : (if b.getLsbD k = true then 1 else 0 : Nat) = b.toNat / 2 ^ k % 2 := by
    have ht : b.getLsbD k = decide (b.toNat / 2 ^ k % 2 = 1) := by rw [← BitVec.testBit_toNat, Nat.testBit_eq_decide_div_mod_eq]
    split <;> rename_i h <;> rw [ht, decide_eq_true_eq] at h <;> omega
  have hm : b.toNat / 2 ^ k % 2 < 2 ^ d := Nat.lt_of_le_of_lt (Nat.mod_le _ _) hq
  rw [e1, BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt hd0,
    Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod, Nat.mod_eq_of_lt hm]
theorem F4 (d e : Nat) (hd : d = 32 ∨ d = 64) (he : e = 8) (k : Nat) (hk : k < 8) (b : BitVec e) (x : Prop) [Decidable x] :
    BitVec.ofNat e ((BitVec.ofNat d b.toNat &&& ~~~(BitVec.ofNat d 1 <<< k)) ||| BitVec.ofNat d (if x then 1 else 0) <<< k).toNat
      = if x then b ||| (1#e <<< k) else b &&& ~~~(1#e <<< k) := by
  have h8 : e ≤ d := by omega
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have hjd : j < d := by omega
  have t1 (m : Nat) (h : m < d) : (BitVec.ofNat d 1).getLsbD m = decide (m = 0) := by
    simp [h]
  have t2 (m : Nat) (h : m < e) : (1#e).getLsbD m = decide (m = 0) := by
    simp [h]
  have t3 : (BitVec.ofNat d b.toNat).getLsbD j = b.getLsbD j := by
    rw [BitVec.getLsbD_ofNat]; simp [hjd, BitVec.getLsbD]
  rw [BitVec.getLsbD_ofNat, BitVec.testBit_toNat]
  simp only [hj, decide_true, Bool.true_and]
  split <;>
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft, t3, hj, hjd, decide_true, Bool.true_and,
      t1 (j - k) (by omega), t2 (j - k) (by omega)] <;>
    by_cases h1 : j < k <;> by_cases h2 : j - k = 0 <;> simp [h1, h2]
theorem numDouble (n : Nat) : Num (int_of_num 2 * int_of_num n) = 2 * n := by
  have h := Classical.epsilon_spec (p := fun k : Nat => if 0 ≤ int_of_num 2 * int_of_num n then int_of_num 2 * int_of_num n = (k : Int) else int_of_num 2 * int_of_num n = -(k : Int))
    ⟨2 * n, by show ite _ _ _; rw [if_pos (by simp only [int_of_num]; omega)]; simp only [int_of_num]; omega⟩
  rw [if_pos (by simp only [int_of_num]; omega)] at h
  unfold Num
  simp only [int_of_num] at h ⊢
  omega
theorem deref_bit {α : Type} [Nonempty α] (n : Nat) :
    data_to_word.small_int (dimindex α) (int_of_num n) ∧ misc.good_dimindex α →
      (word_lsr (data_to_word_memoryProof.Smallnum (int_of_num n)) 4 : word α) = n2w (n / (8 : Nat)) ∧
        32 ≤ dimindex α ∧
          w2n (word_and (n2w 7) (word_lsr (data_to_word_memoryProof.Smallnum (int_of_num n)) 1) : word α) = n % (8 : Nat) ∧
            n % (8 : Nat) < dimindex α ∧
              (∀ (b : word (Fin 8)),
                  (word_and (n2w 1) (word_lsr (w2w b) (n % (8 : Nat))) : word α) = b2w (fcp_index b (n % (8 : Nat)))) ∧
                ∀ (b : word (Fin 8)) (x : Prop),
                  w2w
                      (word_or (word_and (w2w b) (word_1comp (word_lsl (n2w 1) (n % (8 : Nat)))))
                          (word_lsl (b2w x) (n % (8 : Nat))) :
                        word α) =
                    FCP_UPDATE (n % (8 : Nat)) x b := by
  rintro ⟨hs, hd⟩
  have h8 : dimindex (Fin 8) = 8 := Aux.dimindex_8
  have hk : n % 8 < 8 := Nat.mod_lt _ (by decide)
  have hk' : n % 8 < dimindex (Fin 8) := by omega
  have hn : n < 2 ^ dimindex α / 4 := by
    have := hs.2; exact Int.ofNat_lt.mp this
  have hS : (data_to_word_memoryProof.Smallnum (int_of_num n) : word α) = BitVec.ofNat (dimindex α) (2 * n) := by
    have h0 : ¬ (int_of_num n < int_of_num 0) := by simp only [int_of_num]; omega
    simp only [data_to_word_memoryProof.Smallnum, if_neg h0]
    congr 1; exact numDouble n
  have h32 : 32 ≤ dimindex α := by rcases hd with h | h <;> omega
  rw [hS]
  refine ⟨F1 _ hd n hn, h32, F2 _ hd n hn, by omega, fun b => ?_, fun b x => ?_⟩
  · have := F3 _ _ hd h8 _ hk b
    simp only [fcp_index, if_pos hk', w2w, b2w]
    exact this
  · have := F4 _ _ hd h8 _ hk b x
    simp only [FCP_UPDATE, if_pos hk', w2w, b2w]
    exact this

end Aux.M19Hand
