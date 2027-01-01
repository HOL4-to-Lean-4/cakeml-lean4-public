import CakeML.Hol4.Easy
import CakeML.Aux.M12PartF.Words
import CakeML.Aux.M12PartF.Semantics
import CakeML.Prelude.Byte
import CakeML.Aux.M12PartF.Bytes
import CakeML.Prelude.M18Library
import CakeML.Prelude.M19Library
import CakeML.Prelude.IntBitwise
open scoped Hol4
/-! Facts of HOL4's library about words, integers, bits, division, sparse trees and lists, under their HOL4 names.
The statements come from HOL4's own theorems. -/
open Classical HOL
set_option autoImplicit false
namespace Hol4Facts

private theorem dim_pos (α : Type) : 0 < dimindex α := by unfold dimindex; split <;> omega
private theorem ofInt' {α : Type} (i : Int) : (i2w i : word α) = BitVec.ofInt (dimindex α) i := Aux.M12PartF.i2w_ofInt i
private theorem toInt' {α : Type} (w : word α) : w2i w = w.toInt := Aux.M12PartF.w2i_toInt w
private theorem msb' {α : Type} (w : word α) : word_msb w = (w.toInt < 0) := by
  have := dim_pos α
  rw [word_msb, fcp_index, if_pos (by omega), ← BitVec.msb_eq_getLsbD_last, BitVec.msb_eq_toInt]; simp
private theorem range' {α : Type} (i : Int) (h : integer_word.INT_MIN α ≤ i ∧ i ≤ integer_word.INT_MAX α) :
    -2 ^ (dimindex α - 1) ≤ i ∧ i < 2 ^ (dimindex α - 1) := by
  simp only [integer_word.INT_MIN, integer_word.INT_MAX, HOL.INT_MIN, Int.natCast_pow] at h
  change -((2:Int) ^ (dimindex α - 1) - 1) - 1 ≤ i ∧ i ≤ (2:Int) ^ (dimindex α - 1) - 1 at h
  omega
private theorem toInt_i2w {α : Type} (i : Int) (h : -2 ^ (dimindex α - 1) ≤ i ∧ i < 2 ^ (dimindex α - 1)) :
    (i2w i : word α).toInt = i := by
  rw [ofInt']; exact BitVec.toInt_ofInt_eq_self (dim_pos α) h.1 h.2
private theorem uniq (j q1 r1 q2 r2 : Int) (hj : j ≠ 0) (h : j * q1 + r1 = j * q2 + r2) (hr : (r1 - r2).natAbs < j.natAbs) :
    q1 = q2 ∧ r1 = r2 := by
  have e : r1 - r2 = j * (q2 - q1) := by rw [Int.mul_sub]; omega
  have : r1 - r2 = 0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ⟨_, e⟩ hr
  rw [this] at e
  rcases Int.mul_eq_zero.mp e.symm with h0 | h0
  · exact absurd h0 hj
  · omega
private theorem fm (a b : Int) (hb : b ≠ 0) : if b < 0 then b < a.fmod b ∧ a.fmod b ≤ 0 else 0 ≤ a.fmod b ∧ a.fmod b < b := by
  split
  · have h1 := Int.fmod_nonneg_of_pos (-a) (b := -b) (by omega)
    have h2 := Int.fmod_lt_of_pos (-a) (b := -b) (by omega)
    rw [Int.neg_fmod_neg] at h1 h2; omega
  · exact ⟨Int.fmod_nonneg_of_pos a (by omega), Int.fmod_lt_of_pos a (by omega)⟩
private theorem funiq (i j q r : Int) (hj : j ≠ 0) (h : i = q * j + r)
    (hr : if j < 0 then j < r ∧ r ≤ 0 else 0 ≤ r ∧ r < j) : i.fdiv j = q ∧ i.fmod j = r := by
  have h1 := fm i j hj
  have h2 := Int.mul_fdiv_add_fmod i j
  refine uniq j _ _ _ _ hj (by rw [h2, h, Int.mul_comm]) ?_
  split at h1 <;> simp_all <;> omega
private theorem tr (i j : Int) (hj : j ≠ 0) : (if 0 < i then 0 ≤ i.tmod j else i.tmod j ≤ 0) ∧ (i.tmod j).natAbs < j.natAbs := by
  constructor
  · split
    · exact Int.tmod_nonneg _ (by omega)
    · have := Int.tmod_nonneg (a := -i) j (by omega)
      rw [Int.neg_tmod] at this; omega
  · rw [Int.natAbs_tmod]; exact Nat.mod_lt _ (by omega)
private theorem tuniq (i j q r : Int) (hj : j ≠ 0) (h : i = q * j + r)
    (hs : if 0 < i then 0 ≤ r else r ≤ 0) (hr : r.natAbs < j.natAbs) : i.tdiv j = q ∧ i.tmod j = r := by
  have h1 := tr i j hj
  have h2 := Int.mul_tdiv_add_tmod i j
  refine uniq j _ _ _ _ hj (by rw [h2, h, Int.mul_comm]) ?_
  obtain ⟨h3, h4⟩ := h1
  by_cases h0 : 0 < i
  · rw [if_pos h0] at h3 hs; omega
  · rw [if_neg h0] at h3 hs; omega
private theorem ABS_natAbs (i : Int) : ABS i = (i.natAbs : Int) := by unfold ABS; split <;> omega
private theorem BIT_tb (b n : Nat) : BIT b n = (n.testBit b = true) := by simp only [BIT, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
private theorem BITS_testBit (h l n t : Nat) : (BITS h l n).testBit t = (decide (t < h + 1 - l) && n.testBit (l + t)) := by
  simp [BITS, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.add_comm]
private theorem int_bit_i2w (n : Nat) (i : Int) : int_bitwise.int_bit n i = ((i2w i : word (Fin (n+1))).getLsbD n = true) := by
  have hn : n < dimindex (Fin (n+1)) := by rw [_root_.Aux.dimindex_fin (n+1) (by omega)]; omega
  rw [ofInt', int_bitwise.int_bit]
  cases i with
  | ofNat k =>
    rw [if_neg (by simp), Aux.M12PartF.num_natAbs, BIT_tb]
    rw [Int.ofNat_eq_natCast, BitVec.ofInt_natCast, BitVec.getLsbD_ofNat, Int.natAbs_natCast]; simp [hn]
  | negSucc k =>
    rw [if_pos (by omega), Aux.M12PartF.num_natAbs, BIT_tb,
      show (int_bitwise.int_not (Int.negSucc k)).natAbs = k by unfold int_bitwise.int_not; omega,
      BitVec.ofInt_negSucc_eq_not_ofNat, BitVec.getLsbD_not, BitVec.getLsbD_ofNat]
    simp [hn]
-- integer
theorem INT_ABS_EQ_ID : ∀ (i : Int), (ABS i = i) = (int_of_num 0 ≤ i) := by
  intro i; apply propext; unfold ABS int_of_num; split <;> omega
-- integer
theorem INT_ABS_LE : ∀ (i j : Int), (ABS i ≤ j) = (i ≤ j ∧ -j ≤ i) ∧ (j ≤ ABS i) = (j ≤ i ∨ i ≤ -j) ∧ (-ABS i ≤ j) = (-j ≤ i ∨ i ≤ j) ∧ (j ≤ -ABS i) = (i ≤ -j ∧ j ≤ i) := by
  intro i j; unfold ABS; refine ⟨?_, ?_, ?_, ?_⟩ <;> apply propext <;> split <;> omega
-- integer
theorem INT_ABS_MUL : ∀ (i j : Int), ABS i * ABS j = ABS (i * j) := by
  intro i j; simp only [ABS_natAbs, Int.natAbs_mul, Int.natCast_mul]
-- integer
theorem INT_DIVISION : ∀ (i : Int),
  ¬i = int_of_num 0 →
    ∀ (j : Int),
      j = int_div j i * i + int_mod j i ∧
        if i < int_of_num 0 then i < int_mod j i ∧ int_mod j i ≤ int_of_num 0 else int_of_num 0 ≤ int_mod j i ∧ int_mod j i < i := by
  intro i hi j
  have hi' : i ≠ 0 := hi
  simp only [int_div, int_mod, if_neg hi']
  refine ⟨?_, fm j i hi'⟩
  rw [Int.mul_comm, Int.mul_fdiv_add_fmod]
-- integer
theorem INT_DIV_CALCULATE : (∀ (n m : Nat), ¬m = 0 → int_div (int_of_num n) (int_of_num m) = int_of_num (n / m)) ∧
  (∀ (i j : Int), ¬j = int_of_num 0 → int_div i (-j) = int_div (-i) j) ∧
    (∀ (n m : Nat), (int_of_num n = int_of_num m) = (n = m)) ∧ (∀ (i : Int), (-i = int_of_num 0) = (i = int_of_num 0)) ∧ ∀ (i : Int), - -i = i := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n m h
    have : (m : Int) ≠ 0 := by omega
    simp only [int_div, int_of_num, if_neg this, Int.natCast_ediv, Int.fdiv_eq_ediv_of_nonneg _ (Int.natCast_nonneg m)]
  · intro i j h
    have h' : j ≠ 0 := h
    have h'' : -j ≠ 0 := by omega
    simp only [int_div, if_neg h', if_neg h'']
    rw [← Int.neg_fdiv_neg, Int.neg_neg]
  · intro n m; apply propext; exact Int.ofNat_inj
  · intro i; apply propext; simp only [int_of_num]; omega
  · intro i; omega
-- integer
theorem INT_DIV_LMUL : ∀ (i j : Int), ¬i = int_of_num 0 → int_div (i * j) i = j := by
  intro i j h
  have h' : i ≠ 0 := h
  simp only [int_div, if_neg h', Int.mul_fdiv_cancel_left _ h']
-- integer
theorem INT_DIV_UNIQUE : ∀ (i j k : Int),
  (∃ (i1 : Int), i = k * j + i1 ∧ if j < int_of_num 0 then j < i1 ∧ i1 ≤ int_of_num 0 else int_of_num 0 ≤ i1 ∧ i1 < j) → int_div i j = k := by
  intro i j k ⟨r, h, hr⟩
  by_cases hj : j = 0
  · subst hj; simp [int_of_num] at hr; omega
  · rw [int_div, if_neg hj]; exact (funiq i j k r hj h hr).1
-- integer
theorem INT_MOD : ∀ (n m : Nat), ¬m = 0 → int_mod (int_of_num n) (int_of_num m) = int_of_num (n % m) := by
  intro n m h
  have : (m : Int) ≠ 0 := by omega
  simp only [int_mod, int_of_num, if_neg this, Int.natCast_emod, Int.fmod_eq_emod_of_nonneg _ (Int.natCast_nonneg m)]
-- integer
theorem INT_MOD0 : ∀ (i : Int), ¬i = int_of_num 0 → int_mod (int_of_num 0) i = int_of_num 0 := by
  intro i h
  have h' : i ≠ 0 := h
  simp [int_mod, int_of_num, if_neg h']
-- integer
theorem INT_MOD_ADD_MULTIPLES : ∀ (i j k : Int), ¬i = int_of_num 0 → int_mod (j * i + k) i = int_mod k i := by
  intro i j k h
  have h' : i ≠ 0 := h
  simp only [int_mod, if_neg h']
  rw [Int.add_comm, Int.add_mul_fmod_self_right]
-- integer
theorem INT_MOD_BOUNDS : ∀ (i j : Int),
  ¬j = int_of_num 0 → if j < int_of_num 0 then j < int_mod i j ∧ int_mod i j ≤ int_of_num 0 else int_of_num 0 ≤ int_mod i j ∧ int_mod i j < j := by
  intro i j h
  have h' : j ≠ 0 := h
  simp only [int_mod, if_neg h']; exact fm i j h'
-- integer
theorem INT_MOD_UNIQUE : ∀ (i j k : Int), (∃ (i1 : Int), i = i1 * j + k ∧ if j < int_of_num 0 then j < k ∧ k ≤ int_of_num 0 else int_of_num 0 ≤ k ∧ k < j) → int_mod i j = k := by
  intro i j k ⟨q, h, hr⟩
  by_cases hj : j = 0
  · subst hj; simp [int_of_num] at hr; omega
  · rw [int_mod, if_neg hj]; exact (funiq i j q k hj h hr).2
-- integer
theorem INT_QUOT : ∀ (n m : Nat), ¬m = 0 → int_quot (int_of_num n) (int_of_num m) = int_of_num (n / m) := by
  intro n m h
  have : (m : Int) ≠ 0 := by omega
  simp only [int_quot, int_of_num, if_neg this, Int.ofNat_tdiv]
-- integer
theorem INT_QUOT_NEG : ∀ (i j : Int), ¬j = int_of_num 0 → int_quot (-i) j = -int_quot i j ∧ int_quot i (-j) = -int_quot i j := by
  intro i j h
  have h' : j ≠ 0 := h
  have h'' : -j ≠ 0 := by omega
  simp only [int_quot, if_neg h', if_neg h'', Int.neg_tdiv, Int.tdiv_neg, and_self]
-- integer
theorem INT_QUOT_CALCULATE : (∀ (n m : Nat), ¬m = 0 → int_quot (int_of_num n) (int_of_num m) = int_of_num (n / m)) ∧
  (∀ (i j : Int), ¬j = int_of_num 0 → int_quot (-i) j = -int_quot i j ∧ int_quot i (-j) = -int_quot i j) ∧
    (∀ (n m : Nat), (int_of_num n = int_of_num m) = (n = m)) ∧ (∀ (i : Int), (-i = int_of_num 0) = (i = int_of_num 0)) ∧ ∀ (i : Int), - -i = i := by
  refine ⟨INT_QUOT, INT_QUOT_NEG, ?_, ?_, ?_⟩
  · intro n m; apply propext; exact Int.ofNat_inj
  · intro i; apply propext; simp only [int_of_num]; omega
  · intro i; omega
-- integer
theorem INT_QUOT_UNIQUE : ∀ (i j k : Int),
  (∃ (i1 : Int), i = k * j + i1 ∧ (if int_of_num 0 < i then int_of_num 0 ≤ i1 else i1 ≤ int_of_num 0) ∧ ABS i1 < ABS j) → int_quot i j = k := by
  intro i j k ⟨r, h, hs, hr⟩
  have hj : j ≠ 0 := by
    intro e; subst e; simp only [ABS_natAbs] at hr; omega
  rw [int_quot, if_neg hj]
  refine (tuniq i j k r hj h hs ?_).1
  simp only [ABS_natAbs] at hr; omega
-- integer
theorem INT_REMQUOT : ∀ (i : Int),
  ¬i = int_of_num 0 →
    ∀ (j : Int),
      j = int_quot j i * i + int_rem j i ∧
        (if int_of_num 0 < j then int_of_num 0 ≤ int_rem j i else int_rem j i ≤ int_of_num 0) ∧ ABS (int_rem j i) < ABS i := by
  intro i hi j
  have hi' : i ≠ 0 := hi
  simp only [int_quot, int_rem, if_neg hi', ABS_natAbs, Int.ofNat_lt]
  refine ⟨?_, tr j i hi'⟩
  rw [Int.mul_comm, Int.mul_tdiv_add_tmod]
-- integer
theorem INT_REM_CALCULATE : (∀ (n m : Nat), ¬m = 0 → int_rem (int_of_num n) (int_of_num m) = int_of_num (n % m)) ∧
  (∀ (i j : Int), ¬j = int_of_num 0 → int_rem (-i) j = -int_rem i j ∧ int_rem i (-j) = int_rem i j) ∧
    (∀ (i : Int), - -i = i) ∧ (∀ (n m : Nat), (int_of_num n = int_of_num m) = (n = m)) ∧ ∀ (i : Int), (-i = int_of_num 0) = (i = int_of_num 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n m h
    have : (m : Int) ≠ 0 := by omega
    simp only [int_rem, int_of_num, if_neg this, Int.ofNat_tmod]
  · intro i j h
    have h' : j ≠ 0 := h
    have h'' : -j ≠ 0 := by omega
    simp only [int_rem, if_neg h', if_neg h'', Int.neg_tmod, Int.tmod_neg, and_self]
  · intro i; omega
  · intro n m; apply propext; exact Int.ofNat_inj
  · intro i; apply propext; simp only [int_of_num]; omega
-- integer
theorem INT_REM_UNIQUE : ∀ (i j k : Int), (ABS k < ABS j ∧ (if int_of_num 0 < i then int_of_num 0 ≤ k else k ≤ int_of_num 0) ∧ ∃ (i1 : Int), i = i1 * j + k) → int_rem i j = k := by
  intro i j k ⟨hr, hs, q, h⟩
  have hj : j ≠ 0 := by
    intro e; subst e; simp only [ABS_natAbs] at hr; omega
  rw [int_rem, if_neg hj]
  refine (tuniq i j q k hj h hs ?_).2
  simp only [ABS_natAbs] at hr; omega
-- integer
theorem NUM_OF_INT : ∀ (n : Nat), Num (int_of_num n) = n := by
  intro n; rw [Aux.M12PartF.num_natAbs]; rfl
-- integer_word
theorem INT_ZERO_LE_INT_MAX : ∀ {α : Type}, int_of_num 0 ≤ integer_word.INT_MAX α := by
  intro α
  have : 0 < HOL.INT_MIN α := Nat.two_pow_pos _
  simp only [integer_word.INT_MAX, int_of_num]; omega
-- integer_word
theorem INT_ZERO_LT_INT_MIN : ∀ {α : Type}, integer_word.INT_MIN α < int_of_num 0 := by
  intro α
  have : 0 < HOL.INT_MIN α := Nat.two_pow_pos _
  simp only [integer_word.INT_MIN, integer_word.INT_MAX, int_of_num]; omega
-- integer_word
theorem MULT_MINUS_ONE : ∀ {α : Type} (i : Int), -(n2w 1 : word α) * i2w i = i2w (-i) := by
  intro α i
  rw [ofInt', ofInt', BitVec.ofInt_neg, BitVec.neg_mul]
  simp [n2w]
-- integer_word
theorem WORD_LTi : ∀ {α : Type} (a b : word α), word_lt a b = (w2i a < w2i b) := by
  intro α a b; exact propext (Aux.M12PartF.word_lt_w2i a b)
-- integer_word
theorem i2w_0 : ∀ {α : Type}, (i2w (int_of_num 0) : word α) = n2w 0 := by
  intro α; rw [ofInt']; simp [n2w, int_of_num]
-- integer_word
theorem i2w_DIV : ∀ {α : Type} (n : Nat) (i : Int),
  n < dimindex α ∧ integer_word.INT_MIN α ≤ i ∧ i ≤ integer_word.INT_MAX α →
    (i2w (int_div i (int_exp (int_of_num 2) n)) : word α) = word_asr (i2w i) n := by
  intro α n i ⟨_, h⟩
  have hr := range' i h
  have e : int_exp (int_of_num 2) n = 2 ^ n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [int_exp, ih (by omega), Int.pow_succ, Int.mul_comm]; rfl
  have hp : (0:Int) < 2 ^ n := Int.pow_pos (by omega)
  have hd : int_div i (2 ^ n) = i / 2 ^ n := by
    rw [int_div, if_neg (by omega), Int.fdiv_eq_ediv_of_nonneg _ (by omega)]
  have hm : (0:Int) < 2 ^ (dimindex α - 1) := Int.pow_pos (by omega)
  have hb : -2 ^ (dimindex α - 1) ≤ i / 2 ^ n ∧ i / 2 ^ n < 2 ^ (dimindex α - 1) := by
    have h1 : (1:Int) ≤ 2 ^ n := by omega
    have := Int.mul_le_mul_of_nonneg_left h1 (Int.le_of_lt hm)
    constructor
    · apply Int.le_ediv_of_mul_le hp
      rw [Int.neg_mul]; omega
    · apply Int.ediv_lt_of_lt_mul hp; omega
  apply BitVec.eq_of_toInt_eq
  rw [e, hd, word_asr, BitVec.toInt_sshiftRight, toInt_i2w _ hb, toInt_i2w _ hr, Int.shiftRight_eq_div_pow]
  simp
-- integer_word
theorem i2w_minus_1 : ∀ {α : Type}, (i2w (-int_of_num 1) : word α) = -n2w 1 := by
  intro α; rw [ofInt', BitVec.ofInt_neg]; simp [n2w, int_of_num]
-- integer_word
theorem i2w_pos : ∀ {α : Type} (n : Nat), (i2w (int_of_num n) : word α) = n2w n := by
  intro α n; rw [ofInt']; exact BitVec.ofInt_natCast _ _
-- integer_word
theorem w2i_11 : ∀ {α : Type} (a b : word α), (w2i a = w2i b) = (a = b) := by
  intro α a b; rw [toInt', toInt']; exact propext BitVec.toInt_inj
-- integer_word
theorem w2i_eq_0 : ∀ {α : Type} (a : word α), (w2i a = int_of_num 0) = (a = n2w 0) := by
  intro α a; rw [toInt']; apply propext
  rw [show int_of_num 0 = (n2w 0 : word α).toInt by simp [n2w, int_of_num]]; exact BitVec.toInt_inj
-- integer_word
theorem w2i_i2w : ∀ {α : Type} (i : Int), integer_word.INT_MIN α ≤ i ∧ i ≤ integer_word.INT_MAX α → w2i (i2w i : word α) = i := by
  intro α i h; rw [toInt']; exact toInt_i2w i (range' i h)
-- integer_word
theorem w2i_lt_0 : ∀ {α : Type} (a : word α), (w2i a < int_of_num 0) = word_lt a (n2w 0) := by
  intro α a; apply propext
  rw [Aux.M12PartF.word_lt_w2i, toInt' (n2w 0)]; simp [n2w, int_of_num]
-- integer_word
theorem w2i_n2w_pos : ∀ {α : Type} (n : Nat), n < INT_MIN α → w2i (n2w n : word α) = int_of_num n := by
  intro α n h
  have hd := dim_pos α
  have e : 2 ^ dimindex α = 2 ^ (dimindex α - 1) * 2 := by
    rw [← Nat.pow_succ]; congr 1; omega
  simp only [HOL.INT_MIN] at h
  rw [toInt', BitVec.toInt_eq_toNat_cond, n2w, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), if_pos (by omega)]
-- integer_word
theorem w2n_i2w : ∀ {α : Type} (i : Int), int_of_num (w2n (i2w i : word α)) = int_mod i (int_of_num (dimword α)) := by
  intro α i
  have hp : (0:Int) < (dimword α : Int) := by have := Nat.two_pow_pos (dimindex α); unfold dimword; omega
  rw [int_mod, int_of_num, int_of_num, if_neg (by omega), Int.fmod_eq_emod_of_nonneg _ (by omega), w2n, ofInt',
    BitVec.toNat_ofInt]
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by unfold dimword at hp; omega))
-- integer_word
theorem w2w_i2w : ∀ {α β : Type} (i : Int), dimindex α ≤ dimindex β → (w2w (i2w i : word β) : word α) = i2w i := by
  intro α β i h
  have hd : ((2 ^ dimindex α : Nat) : Int) ∣ ((2 ^ dimindex β : Nat) : Int) :=
    Int.ofNat_dvd.mpr (Nat.pow_dvd_pow 2 h)
  have nn (d : Nat) : 0 ≤ i % ((2 ^ d : Nat) : Int) :=
    Int.emod_nonneg _ (by have := Nat.two_pow_pos d; omega)
  apply BitVec.eq_of_toNat_eq
  rw [w2w, n2w, w2n, ofInt', ofInt', BitVec.toNat_ofNat, BitVec.toNat_ofInt, BitVec.toNat_ofInt]
  apply Int.ofNat_inj.mp
  rw [Int.natCast_emod, Int.toNat_of_nonneg (nn _), Int.toNat_of_nonneg (nn _), Int.emod_emod_of_dvd _ hd]
-- integer_word
theorem word_i2w_add : ∀ {α : Type} (i j : Int), (i2w i : word α) + i2w j = i2w (i + j) := by
  intro α i j; rw [ofInt', ofInt', ofInt', BitVec.ofInt_add]
-- integer_word
theorem word_i2w_mul : ∀ {α : Type} (i j : Int), (i2w i : word α) * i2w j = i2w (i * j) := by
  intro α i j; rw [ofInt', ofInt', ofInt', BitVec.ofInt_mul]
-- integer_word
theorem word_msb_i2w_lt_0 : ∀ {α : Type} (i : Int), integer_word.INT_MIN α ≤ i ∧ i ≤ integer_word.INT_MAX α → word_msb (i2w i : word α) = (i < int_of_num 0) := by
  intro α i h; rw [msb', toInt_i2w i (range' i h)]; rfl
-- int_bitwise
theorem int_bit_equiv : ∀ (i j : Int), (i = j) = ∀ (n : Nat), int_bitwise.int_bit n i = int_bitwise.int_bit n j := by
  intro i j; apply propext
  refine ⟨fun h n => h ▸ rfl, fun h => ?_⟩
  have key (k : Int) (n : Nat) (hn : k.natAbs < n) : int_bitwise.int_bit n k = (k < 0) := by
    have h2 := Nat.lt_two_pow_self (n := n)
    have f (m : Nat) (hm : m ≤ k.natAbs) : ¬ BIT n m := by
      rw [BIT_tb, Nat.testBit_lt_two_pow (by omega)]; simp
    rw [int_bitwise.int_bit, Aux.M12PartF.num_natAbs, Aux.M12PartF.num_natAbs]
    split
    · rename_i hk
      have := f (int_bitwise.int_not k).natAbs (by unfold int_bitwise.int_not; omega)
      simp [this, hk]
    · rename_i hk
      simp [f k.natAbs (Nat.le_refl _), hk]
  have hs : (i < 0) = (j < 0) := by
    have := h (i.natAbs + j.natAbs + 1)
    rwa [key i _ (by omega), key j _ (by omega)] at this
  have e : ∀ n, BIT n (if i < 0 then int_bitwise.int_not i else i).natAbs = BIT n (if i < 0 then int_bitwise.int_not j else j).natAbs := by
    intro n
    have := h n
    simp only [int_bitwise.int_bit, Aux.M12PartF.num_natAbs, ← hs] at this
    split at this <;> rename_i hi <;> simp only [hi, ↓reduceIte]
    · have := iff_of_eq this; apply propext; grind
    · exact this
  have : (if i < 0 then int_bitwise.int_not i else i).natAbs = (if i < 0 then int_bitwise.int_not j else j).natAbs := by
    apply Nat.eq_of_testBit_eq
    intro n
    have := e n
    rw [BIT_tb, BIT_tb] at this
    exact Bool.eq_iff_iff.mpr (iff_of_eq this)
  have hs' := iff_of_eq hs
  unfold int_bitwise.int_not at this
  split at this <;> omega
-- int_bitwise
theorem int_bit_or : ∀ (i j : Int) (n : Nat), int_bitwise.int_bit n (int_bitwise.int_or j i) = (int_bitwise.int_bit n j ∨ int_bitwise.int_bit n i) := by
  intro i j n
  have hn : n < dimindex (Fin (n+1)) := by rw [_root_.Aux.dimindex_fin (n+1) (by omega)]; omega
  simp only [int_bit_i2w, int_bitwise.int_or]
  rw [Aux.M12PartF.getLsbD_bitwise _ _ _ _ hn, Aux.M12PartF.getLsbD_i2w_bits j n hn, Aux.M12PartF.getLsbD_i2w_bits i n hn]
  simp
-- int_bitwise
theorem int_not_not : ∀ (i : Int), int_bitwise.int_not (int_bitwise.int_not i) = i := by
  intro i; unfold int_bitwise.int_not; omega
-- bit
theorem ADD_BIT0 : ∀ (n m : Nat), BIT 0 (n + m) = ¬BIT 0 n = BIT 0 m := by
  intro n m; apply propext
  simp only [BIT, Nat.pow_zero, Nat.div_one, eq_iff_iff]; omega
-- bit
theorem BITS_SUM : ∀ (n m k i : Nat), i < 2 ^ m → BITS n m (k * 2 ^ m + i) = BITS n m (k * 2 ^ m) := by
  intro n m k i h
  have hp := Nat.two_pow_pos m
  simp only [BITS]
  rw [Nat.mul_comm, Nat.mul_add_div hp, Nat.mul_div_cancel_left _ hp, Nat.div_eq_of_lt h, Nat.add_zero]
-- bit
theorem BITS_SUM2 : ∀ (n m k i : Nat), BITS n m (k * 2 ^ Nat.succ n + i) = BITS n m i := by
  intro n m k i
  apply Nat.eq_of_testBit_eq
  intro t
  rw [BITS_testBit, BITS_testBit]
  by_cases h : t < n + 1 - m
  · have e : (k * 2 ^ Nat.succ n + i) % 2 ^ (n+1) = i % 2 ^ (n+1) := Nat.mul_add_mod_self_right ..
    have := congrArg (fun x => x.testBit (m + t)) e
    simp only [Nat.testBit_mod_two_pow, show m + t < n + 1 by omega, decide_true, Bool.true_and] at this
    rw [this]
  · simp [h]
-- bit
theorem BITS_ZERO3 : ∀ (n m : Nat), BITS n 0 m = m % 2 ^ Nat.succ n := by
  intro n m; simp [BITS]
-- bit
theorem BITS_ZEROL : ∀ (n m : Nat), m < 2 ^ Nat.succ n → BITS n 0 m = m := by
  intro n m h; simp [BITS, Nat.mod_eq_of_lt h]
-- bit
theorem BIT_BITS_THM : ∀ (n m k i : Nat), (∀ (j : Nat), m ≤ j ∧ j ≤ n → BIT j k = BIT j i) = (BITS n m k = BITS n m i) := by
  intro n m k i; apply propext
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro t
    rw [BITS_testBit, BITS_testBit]
    by_cases ht : t < n + 1 - m
    · have := h (m + t) (by omega)
      rw [BIT_tb, BIT_tb] at this
      rw [Bool.eq_iff_iff.mpr (iff_of_eq this)]
    · simp [ht]
  · intro h j hj
    have := congrArg (fun x => x.testBit (j - m)) h
    simp only [BITS_testBit, show j - m < n + 1 - m by omega, show m + (j - m) = j by omega, decide_true, Bool.true_and] at this
    rw [BIT_tb, BIT_tb, this]
-- bit
theorem BIT_DIV2 : ∀ (n m : Nat), BIT n (m / 2) = BIT (Nat.succ n) m := by
  intro n m; simp only [BIT_tb, Nat.testBit_succ]
-- bit
theorem BIT_EXP_SUB1 : ∀ (n m : Nat), BIT n (2 ^ m - 1) = (n < m) := by
  intro n m; simp [BIT_tb, Nat.testBit_two_pow_sub_one]
-- bit
theorem BIT_TIMES2 : ∀ (n m : Nat), BIT m (2 * n) = (0 < m ∧ BIT (m - 1) n) := by
  intro n m
  cases m with
  | zero => simp [BIT]
  | succ m => simp [BIT_tb, Nat.testBit_succ]
-- bit
theorem BIT_TIMES2_1 : ∀ (n m : Nat), BIT m (2 * n + 1) = (m = 0 ∨ BIT m (2 * n)) := by
  intro n m
  cases m with
  | zero => simp [BIT]
  | succ m => simp [BIT_tb, Nat.testBit_succ, show (2 * n + 1) / 2 = n by omega]
-- bit
theorem LESS_MULT_MONO2 : ∀ (n m k i : Nat), n < k ∧ m < i → n * m < k * i := by
  intro n m k i h; exact Nat.mul_lt_mul'' h.1 h.2
-- bit
theorem NOT_BIT_GT_TWOEXP : ∀ (n m : Nat), m < 2 ^ n → ¬BIT n m := by
  intro n m h; rw [BIT_tb, Nat.testBit_lt_two_pow h]; simp
-- bit
theorem ODD_MOD2_LEM : ∀ (n : Nat), ODD n = (n % 2 = 1) := by
  intro n
  induction n with
  | zero => simp [ODD]
  | succ n ih => rw [ODD, ih]; apply propext; omega
-- bit
theorem SLICE_THM : ∀ (n m k : Nat), SLICE m k n = BITS m k n * 2 ^ k := by
  intro n m k
  simp only [SLICE, BITS, MOD_2EXP]
  by_cases h : k ≤ m + 1
  · have e : 2 ^ (m+1) = 2 ^ k * 2 ^ (m+1-k) := by rw [← Nat.pow_add]; congr 1; omega
    rw [e, Nat.mod_mul, Nat.add_sub_cancel_left, Nat.mul_comm]
  · have hd : 2 ^ (m+1) ∣ 2 ^ k := Nat.pow_dvd_pow 2 (by omega)
    have := Nat.mod_le (n % 2 ^ k) (2 ^ (m+1))
    rw [Nat.mod_mod_of_dvd _ hd] at this
    rw [show m + 1 - k = 0 by omega]
    simp [Nat.mod_one]; omega
-- bit
theorem TWOEXP_DIVISION : ∀ (n m : Nat), m = m / 2 ^ n * 2 ^ n + m % 2 ^ n := by
  intro n m; exact (Nat.div_add_mod' _ _).symm
-- bit
theorem TWOEXP_MONO2 : ∀ (n m : Nat), n ≤ m → 2 ^ n ≤ 2 ^ m := by
  intro n m h; exact Nat.pow_le_pow_right (by omega) h
-- byte
theorem bytes_to_word_eq : ∀ {α : Type} (a : word α) (b : word ((Fin 8))) (p : Prop) (l : List (word ((Fin 8)))) (n : Nat)
  (c : word α),
  bytes_to_word 0 a l c p = c ∧
    bytes_to_word n a [] c p = c ∧ bytes_to_word (Nat.succ n) a (b :: l) c p = set_byte a b (bytes_to_word n (a + n2w 1) l c p) p := by
  intro α a b p l n c
  refine ⟨?_, ?_, rfl⟩
  · simp [bytes_to_word]
  · cases n <;> simp [bytes_to_word]
-- byte
theorem word_eq_of_get_byte : ∀ {α : Type} (p : Prop) (a b : word α),
  8 ≤ dimindex α ∧ (∃ k, dimindex α = k * 8) → (∀ (n : Nat), n < dimindex α / 8 → get_byte (n2w n) a p = get_byte (n2w n) b p) → a = b := by
  intro α p a b ⟨h8, k, hk⟩ h
  apply BitVec.eq_of_getLsbD_eq
  intro t ht
  have hk8 : dimindex α / 8 = k := by omega
  have hbi (n : Nat) (hn : n < k) : byte_index (n2w n : word α) p = 8 * (if p then k - 1 - n else n) := by
    have h1 := Nat.lt_two_pow_self (n := dimindex α)
    have : w2n (n2w n : word α) % (dimindex α / 8) = n := by
      rw [w2n, n2w, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := n) (by omega), hk8, Nat.mod_eq_of_lt hn]
    simp only [byte_index]
    rw [this, hk8]
    split <;> rfl
  have hq : t / 8 < k := by omega
  have key : ∃ n < k, (if p then k - 1 - n else n) = t / 8 := by
    by_cases hp : p
    · exact ⟨k - 1 - t / 8, by omega, by rw [if_pos hp]; omega⟩
    · exact ⟨t / 8, hq, by rw [if_neg hp]⟩
  obtain ⟨n, hn, e⟩ := key
  have := congrArg (fun x : word8 => x.getLsbD (t % 8)) (h n (by omega))
  have h8' : t % 8 < dimindex (Fin 8) := by rw [Aux.M12PartF.dim8]; omega
  simp only [get_byte, Aux.M12PartF.w2w_bits _ _ h8', BitVec.getLsbD_ushiftRight, hbi n hn, e, Nat.div_add_mod] at this
  exact this
-- HOL4 marks these with `[simp]`
attribute [hol_ss] INT_ABS_EQ_ID INT_MOD INT_MOD0 INT_QUOT INT_QUOT_NEG NUM_OF_INT INT_ZERO_LT_INT_MIN w2i_11
-- the same for numerals
@[hol_ss] theorem Num_numeral (n : Nat) : Num (no_index (OfNat.ofNat n) : Int) = OfNat.ofNat n := NUM_OF_INT _
@[hol_ss] theorem i2w_numeral {α : Type} (n : Nat) : i2w (no_index (OfNat.ofNat n) : Int) = (n2w (OfNat.ofNat n) : word α) := i2w_pos _
@[hol_ss] theorem MIN_IDEM (n : Nat) : MIN n n = n := by simp [MIN]
@[hol_ss] theorem MAX_IDEM (n : Nat) : MAX n n = n := by simp [MAX]
end Hol4Facts
