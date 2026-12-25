import CakeML.Compiler.Backend.WordSimp
open Classical
noncomputable section
namespace Aux.M12PartF

theorem num_natAbs (i : Int) : HOL.Num i = i.natAbs := by
  have he : ∃ n : Nat, if 0 ≤ i then i = (n : Int) else i = -(n : Int) := by
    cases i with
    | ofNat n => exact ⟨n, by simp⟩
    | negSucc n => exact ⟨n+1, by split <;> omega⟩
  have hh := Classical.epsilon_spec he
  change (if 0 ≤ i then i = (HOL.Num i : Int) else i = -(HOL.Num i : Int)) at hh
  cases i with
  | ofNat n =>
      simp only [Int.ofNat_eq_coe] at *
      rw [if_pos (Int.natCast_nonneg n)] at hh
      change HOL.Num (n : Int) = n
      exact Int.ofNat_inj.mp hh.symm
  | negSucc n =>
      rw [if_neg (by omega)] at hh
      change HOL.Num (Int.negSucc n) = n+1
      omega

theorem i2w_ofInt {α : Type} (i : Int) : (HOL.i2w i : HOL.word α) = BitVec.ofInt (HOL.dimindex α) i := by
  cases i with
  | ofNat n =>
      rw [Int.ofNat_eq_coe]
      rw [HOL.i2w, if_neg (Int.not_lt.mpr (Int.natCast_nonneg n)), num_natAbs]
      rfl
  | negSucc n =>
      rw [show Int.negSucc n = -(↑(n+1) : Int) from by omega]
      rw [BitVec.ofInt_neg, HOL.i2w, if_pos (by omega), Int.neg_neg, num_natAbs]
      rfl

theorem i2w_shiftLeft {α : Type} (i : Int) (n : Nat) :
    (HOL.i2w (i * (2^n : Nat)) : HOL.word α) = HOL.word_lsl (HOL.i2w i) n := by
  rw [i2w_ofInt, i2w_ofInt, BitVec.ofInt_mul, BitVec.ofInt_natCast, HOL.word_lsl,
    BitVec.shiftLeft_eq_mul_twoPow]
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_twoPow]

def readBits : List Prop → Prop → Nat → Prop
  | [], r, _ => r
  | b :: _, _, 0 => b
  | _ :: bs, r, n+1 => readBits bs r n

theorem readBits_not (bs : List Prop) (r : Prop) (n : Nat) :
    readBits (bs.map Not) (¬ r) n = ¬ readBits bs r n := by
  induction bs generalizing n with
  | nil => rfl
  | cons b bs ih => cases n <;> simp only [List.map, readBits, ih]

theorem readBits_num (bs : List Prop) (n : Nat) :
    readBits bs False n ↔ (int_bitwise.num_of_bits bs).testBit n = true := by
  induction bs generalizing n with
  | nil => simp [readBits, int_bitwise.num_of_bits]
  | cons b bs ih =>
      by_cases hb : b
      · cases n with
        | zero => simp [readBits, int_bitwise.num_of_bits, hb, Nat.testBit_zero]
        | succ n =>
            have hd : (1 + 2 * int_bitwise.num_of_bits bs) / 2 = int_bitwise.num_of_bits bs := by omega
            simpa [readBits, int_bitwise.num_of_bits, hb, Nat.testBit_succ, hd] using ih n
      · cases n with
        | zero => simp [readBits, int_bitwise.num_of_bits, hb, Nat.testBit_zero]
        | succ n => simpa [readBits, int_bitwise.num_of_bits, hb, Nat.testBit_succ] using ih n

theorem num_bits_inverse (n : Nat) : int_bitwise.num_of_bits (int_bitwise.bits_of_num n) = n := by
  fun_induction int_bitwise.bits_of_num n with
  | case1 => rfl
  | case2 n ih =>
      simp only [int_bitwise.bits_of_num, int_bitwise.num_of_bits, ih]
      split <;> omega

theorem int_bits_inverse (i : Int) : int_bitwise.int_of_bits (int_bitwise.bits_of_int i) = i := by
  cases i with
  | ofNat n =>
      simp [int_bitwise.bits_of_int, int_bitwise.int_of_bits, num_bits_inverse,
        Int.not_lt.mpr (Int.natCast_nonneg n)]
  | negSucc n =>
      have hn : int_bitwise.int_not (Int.negSucc n) = (n : Int) := by
        unfold int_bitwise.int_not
        omega
      have hnot : Not ∘ Not = (id : Prop → Prop) := by
        funext p
        exact propext Classical.not_not
      rw [int_bitwise.bits_of_int, if_pos (by omega), hn]
      simp [int_bitwise.int_of_bits, List.map_map, hnot, num_bits_inverse, int_bitwise.int_not]
      omega

theorem readBits_bitwise (f : Prop → Prop → Prop) (p q : List Prop × Prop) (n : Nat) :
    readBits (int_bitwise.bits_bitwise f p q).1 (int_bitwise.bits_bitwise f p q).2 n =
      f (readBits p.1 p.2 n) (readBits q.1 q.2 n) := by
  fun_induction int_bitwise.bits_bitwise f p q generalizing n
  all_goals cases n <;> simp_all [int_bitwise.bits_bitwise, readBits]

theorem getLsbD_int_of_bits {α : Type} (p : List Prop × Prop) (n : Nat)
    (hn : n < HOL.dimindex α) :
    (HOL.i2w (int_bitwise.int_of_bits p) : HOL.word α).getLsbD n = decide (readBits p.1 p.2 n) := by
  obtain ⟨bs,r⟩ := p
  by_cases hr : r
  · have hn' (k : Nat) : int_bitwise.int_not (k : Int) = Int.negSucc k := by
      unfold int_bitwise.int_not
      omega
    simp only [int_bitwise.int_of_bits, hr, ↓reduceIte, i2w_ofInt, hn',
      BitVec.ofInt_negSucc_eq_not_ofNat, BitVec.getLsbD_not, BitVec.getLsbD_ofNat,
      hn, decide_true, Bool.true_and]
    have hh := readBits_not bs True n
    simp only [not_true_eq_false] at hh
    have hx := (readBits_num (bs.map Not) n).symm
    rw [hh] at hx
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    cases he : (int_bitwise.num_of_bits (bs.map Not)).testBit n <;> simp_all
  · simp only [int_bitwise.int_of_bits, hr, ↓reduceIte, i2w_ofInt, BitVec.ofInt_natCast,
      BitVec.getLsbD_ofNat, hn, decide_true, Bool.true_and]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    simpa only [hr] using (readBits_num bs n).symm

theorem getLsbD_i2w_bits {α : Type} (i : Int) (n : Nat) (hn : n < HOL.dimindex α) :
    (HOL.i2w i : HOL.word α).getLsbD n =
      decide (readBits (int_bitwise.bits_of_int i).1 (int_bitwise.bits_of_int i).2 n) := by
  simpa only [int_bits_inverse] using getLsbD_int_of_bits (α := α) (int_bitwise.bits_of_int i) n hn

theorem getLsbD_bitwise {α : Type} (f : Prop → Prop → Prop) (i j : Int) (n : Nat)
    (hn : n < HOL.dimindex α) :
    (HOL.i2w (int_bitwise.int_bitwise f i j) : HOL.word α).getLsbD n =
      decide (f (readBits (int_bitwise.bits_of_int i).1 (int_bitwise.bits_of_int i).2 n)
        (readBits (int_bitwise.bits_of_int j).1 (int_bitwise.bits_of_int j).2 n)) := by
  rw [int_bitwise.int_bitwise, getLsbD_int_of_bits _ _ hn, readBits_bitwise]

theorem bits_bitwise_rest (f : Prop → Prop → Prop) (p q : List Prop × Prop) :
    (int_bitwise.bits_bitwise f p q).2 = f p.2 q.2 := by
  fun_induction int_bitwise.bits_bitwise f p q <;> simp_all [int_bitwise.bits_bitwise]

theorem int_and_natCast (m n : Nat) :
    int_bitwise.int_and (m : Int) (n : Int) = ((m &&& n : Nat) : Int) := by
  have hm : ¬(m : Int) < 0 := Int.not_lt.mpr (Int.natCast_nonneg m)
  have hn : ¬(n : Int) < 0 := Int.not_lt.mpr (Int.natCast_nonneg n)
  simp only [int_bitwise.int_and, int_bitwise.int_bitwise, int_bitwise.bits_of_int,
    hm, hn, ↓reduceIte, Int.natAbs_natCast]
  generalize hp : int_bitwise.bits_bitwise (fun a b => a ∧ b)
    (int_bitwise.bits_of_num m, False) (int_bitwise.bits_of_num n, False) = p
  have hr : p.2 = False := by
    rw [← hp, bits_bitwise_rest]
    simp
  simp only [int_bitwise.int_of_bits, hr, ↓reduceIte]
  congr 1
  apply Nat.eq_of_testBit_eq
  intro k
  apply Bool.eq_iff_iff.mpr
  rw [← readBits_num]
  have hh := readBits_bitwise (fun a b => a ∧ b)
    (int_bitwise.bits_of_num m, False) (int_bitwise.bits_of_num n, False) k
  rw [hp,hr] at hh
  simp only [Prod.fst, Prod.snd, readBits_num, num_bits_inverse] at hh
  rw [readBits_num, hh, Nat.testBit_and]
  simp

theorem rotate_nat {d : Nat} (w : BitVec d) (n : Nat) (hn : n < d) :
    BitVec.ofNat d (w.toNat / 2^n + (w.toNat % 2^n) * 2^(d-n)) = w.rotateRight n := by
  have hq : w.toNat / 2^n < 2^(d-n) := by
    apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos n)).mpr
    rw [← Nat.pow_add, Nat.sub_add_cancel (Nat.le_of_lt hn)]
    exact w.isLt
  have he : w.toNat / 2^n + (w.toNat % 2^n) * 2^(d-n) =
      2^(d-n) * (w.toNat % 2^n) + w.toNat / 2^n := by
    simp [Nat.add_comm, Nat.mul_comm]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_ofNat, he, Nat.testBit_two_pow_mul_add _ hq,
    BitVec.getLsbD_rotateRight]
  simp only [Nat.mod_eq_of_lt hn, hi, decide_true, Bool.true_and]
  by_cases hh : i < d-n
  · simp only [hh, ↓reduceIte, decide_true, cond_true, Nat.testBit_div_two_pow, Nat.add_comm]
    rfl
  · have hb : i - (d-n) < n := by omega
    simp only [hh, ↓reduceIte, decide_false, cond_false, Bool.true_and,
      Nat.testBit_mod_two_pow, hb, decide_true]
    rfl

end Aux.M12PartF
