import CakeML.Aux.M19PartB.Write

open Classical
noncomputable section
namespace Aux.M19PartB
open HOL wordSem data_to_word_assign_commonProof
open data_to_word (WordShift64_on_32 WordOp64_on_32 list_Seq ShiftVar)
open semanticPrimitivesProps (shift_lookup)
open sptree (lookup)
open ast (shift)
variable {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi]

abbrev lo (x : word (Fin 64)) : word α := word_extract 31 0 x
abbrev hi (x : word (Fin 64)) : word α := word_extract 63 32 x

theorem lo_val (hd : dimindex α = 32) (x : word (Fin 64)) :
    (lo x : word α).toNat = x.toNat % 2^32 := by
  simp only [lo, word_extract, word_bits, w2w, w2n, n2w, BitVec.toNat_ofNat, BITS, hd, Aux.dimindex_64]
  omega

theorem hi_val (hd : dimindex α = 32) (x : word (Fin 64)) :
    (hi x : word α).toNat = x.toNat / 2^32 := by
  have hx : x.toNat < 2^64 := by simpa only [Aux.dimindex_64] using x.isLt
  simp only [hi, word_extract, word_bits, w2w, w2n, n2w, BitVec.toNat_ofNat, BITS, hd, Aux.dimindex_64]
  omega

theorem lo_bit (hd : dimindex α = 32) (x : word (Fin 64)) (i : Nat) :
    (lo x : word α).getLsbD i = (decide (i < 32) && x.getLsbD i) := by
  have h : (lo x : word α) = BitVec.setWidth (dimindex α) x := by
    apply BitVec.eq_of_toNat_eq
    rw [lo_val hd, BitVec.toNat_setWidth, hd]
  simp only [h, BitVec.getLsbD_setWidth, hd]

theorem hi_bit (hd : dimindex α = 32) (x : word (Fin 64)) (i : Nat) :
    (hi x : word α).getLsbD i = (decide (i < 32) && x.getLsbD (32+i)) := by
  have hx : x.toNat < 2^64 := by simpa only [Aux.dimindex_64] using x.isLt
  have h : (hi x : word α) = BitVec.setWidth (dimindex α) (x >>> 32) := by
    apply BitVec.eq_of_toNat_eq
    rw [hi_val hd, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hd]
    omega
  simp only [h, BitVec.getLsbD_setWidth, hd, BitVec.getLsbD_ushiftRight]

theorem shift_pair (t : state α γ ffi) (e1 e2 : wordLang.exp) (x y : word α)
    (h1 : word_exp t e1 = some (Word x))
    (h2 : word_exp (set_var 33 (Word x) t) e2 = some (Word y)) :
    evaluate (.Seq (.Assign 33 e1) (.Assign 31 e2), t) =
    (none, set_var 31 (Word y) (set_var 33 (Word x) t)) := by
  rw [step_assign _ _ _ _ _ h1, evaluate, h2]

theorem or_eval (t : state α γ ffi) (e1 e2 : wordLang.exp) :
    word_exp t (.Op .Or [e1,e2]) =
    match word_exp t e1, word_exp t e2 with
    | some (.Word a), some (.Word b) => some (Word (word_or a b))
    | _, _ => none := by
  rw [word_exp]
  simp only [List.map_cons, List.map_nil]
  cases word_exp t e1 with
  | none => cases word_exp t e2 <;> rfl
  | some a =>
    cases a <;> cases word_exp t e2 with
    | none => rfl
    | some b => cases b <;> simp [the_words, word_op, word_or, n2w]

theorem halves0 (hd : dimindex α = 32) (w : word (Fin 64)) (n : Nat) (hn : n < 32) :
    (lo (shift_lookup .Lsl w n) : word α) = word_lsl (lo w) n ∧
    (hi (shift_lookup .Lsl w n) : word α) = word_or (word_lsr (lo w) (32-n)) (word_lsl (hi w) n) := by
  have outside (j : Nat) (hj : 64 ≤ j) : w.getLsbD j = false :=
    BitVec.getLsbD_of_ge w j (by rw [Aux.dimindex_64]; omega)
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi' <;> rw [hd] at hi'
  all_goals
    simp only [shift_lookup, word_lsl, word_lsr, word_asr, word_ror, word_or,
      lo_bit hd, hi_bit hd, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_sshiftRight, BitVec.getLsbD_rotateRight, BitVec.msb_eq_getLsbD_last,
      n2w, BitVec.getLsbD_ofNat, Nat.zero_testBit, hd, Aux.dimindex_64]
    grind

theorem halves1 (hd : dimindex α = 32) (w : word (Fin 64)) (n : Nat) (hn : n < 32) :
    (lo (shift_lookup .Lsr w n) : word α) = word_or (word_lsl (hi w) (32-n)) (word_lsr (lo w) n) ∧
    (hi (shift_lookup .Lsr w n) : word α) = word_lsr (hi w) n := by
  have outside (j : Nat) (hj : 64 ≤ j) : w.getLsbD j = false :=
    BitVec.getLsbD_of_ge w j (by rw [Aux.dimindex_64]; omega)
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi' <;> rw [hd] at hi'
  all_goals
    simp only [shift_lookup, word_lsl, word_lsr, word_asr, word_ror, word_or,
      lo_bit hd, hi_bit hd, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_sshiftRight, BitVec.getLsbD_rotateRight, BitVec.msb_eq_getLsbD_last,
      n2w, BitVec.getLsbD_ofNat, Nat.zero_testBit, hd, Aux.dimindex_64]
    grind

theorem halves2 (hd : dimindex α = 32) (w : word (Fin 64)) (n : Nat) (hn : n < 32) :
    (lo (shift_lookup .Asr w n) : word α) = word_or (word_lsl (hi w) (32-n)) (word_lsr (lo w) n) ∧
    (hi (shift_lookup .Asr w n) : word α) = word_asr (hi w) n := by
  have outside (j : Nat) (hj : 64 ≤ j) : w.getLsbD j = false :=
    BitVec.getLsbD_of_ge w j (by rw [Aux.dimindex_64]; omega)
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi' <;> rw [hd] at hi'
  all_goals
    simp only [shift_lookup, word_lsl, word_lsr, word_asr, word_ror, word_or,
      lo_bit hd, hi_bit hd, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_sshiftRight, BitVec.getLsbD_rotateRight, BitVec.msb_eq_getLsbD_last,
      n2w, BitVec.getLsbD_ofNat, Nat.zero_testBit, hd, Aux.dimindex_64]
    grind

theorem halves3 (hd : dimindex α = 32) (w : word (Fin 64)) (n : Nat) (hn : ¬ n < 32) :
    (lo (shift_lookup .Lsl w n) : word α) = n2w 0 ∧
    (hi (shift_lookup .Lsl w n) : word α) = word_lsl (lo w) (n-32) := by
  have outside (j : Nat) (hj : 64 ≤ j) : w.getLsbD j = false :=
    BitVec.getLsbD_of_ge w j (by rw [Aux.dimindex_64]; omega)
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi' <;> rw [hd] at hi'
  all_goals
    simp only [shift_lookup, word_lsl, word_lsr, word_asr, word_ror, word_or,
      lo_bit hd, hi_bit hd, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_sshiftRight, BitVec.getLsbD_rotateRight, BitVec.msb_eq_getLsbD_last,
      n2w, BitVec.getLsbD_ofNat, Nat.zero_testBit, hd, Aux.dimindex_64]
    grind

theorem halves4 (hd : dimindex α = 32) (w : word (Fin 64)) (n : Nat) (hn : ¬ n < 32) :
    (lo (shift_lookup .Lsr w n) : word α) = word_lsr (hi w) (n-32) ∧
    (hi (shift_lookup .Lsr w n) : word α) = n2w 0 := by
  have outside (j : Nat) (hj : 64 ≤ j) : w.getLsbD j = false :=
    BitVec.getLsbD_of_ge w j (by rw [Aux.dimindex_64]; omega)
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi' <;> rw [hd] at hi'
  all_goals
    simp only [shift_lookup, word_lsl, word_lsr, word_asr, word_ror, word_or,
      lo_bit hd, hi_bit hd, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_sshiftRight, BitVec.getLsbD_rotateRight, BitVec.msb_eq_getLsbD_last,
      n2w, BitVec.getLsbD_ofNat, Nat.zero_testBit, hd, Aux.dimindex_64]
    grind

theorem halves5 (hd : dimindex α = 32) (w : word (Fin 64)) (n : Nat) (hn : ¬ n < 32) :
    (lo (shift_lookup .Asr w n) : word α) = word_asr (hi w) (n-32) ∧
    (hi (shift_lookup .Asr w n) : word α) = word_asr (hi w) 32 := by
  have outside (j : Nat) (hj : 64 ≤ j) : w.getLsbD j = false :=
    BitVec.getLsbD_of_ge w j (by rw [Aux.dimindex_64]; omega)
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi' <;> rw [hd] at hi'
  all_goals
    simp only [shift_lookup, word_lsl, word_lsr, word_asr, word_ror, word_or,
      lo_bit hd, hi_bit hd, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_sshiftRight, BitVec.getLsbD_rotateRight, BitVec.msb_eq_getLsbD_last,
      n2w, BitVec.getLsbD_ofNat, Nat.zero_testBit, hd, Aux.dimindex_64]
    grind

theorem halves6 (hd : dimindex α = 32) (w : word (Fin 64)) (n : Nat) (hn : n%64 < 32) :
    (lo (shift_lookup .Ror w n) : word α) = word_or (word_lsl (hi w) (32-n%64)) (word_lsr (lo w) (n%64)) ∧
    (hi (shift_lookup .Ror w n) : word α) = word_or (word_lsl (lo w) (32-n%64)) (word_lsr (hi w) (n%64)) := by
  have outside (j : Nat) (hj : 64 ≤ j) : w.getLsbD j = false :=
    BitVec.getLsbD_of_ge w j (by rw [Aux.dimindex_64]; omega)
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi' <;> rw [hd] at hi'
  all_goals
    simp only [shift_lookup, word_lsl, word_lsr, word_asr, word_ror, word_or,
      lo_bit hd, hi_bit hd, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_sshiftRight, BitVec.getLsbD_rotateRight, BitVec.msb_eq_getLsbD_last,
      n2w, BitVec.getLsbD_ofNat, Nat.zero_testBit, hd, Aux.dimindex_64]
    grind

theorem halves7 (hd : dimindex α = 32) (w : word (Fin 64)) (n : Nat) (hn : ¬ n%64 < 32) :
    (lo (shift_lookup .Ror w n) : word α) = word_or (word_lsl (lo w) (64-n%64)) (word_lsr (hi w) (n%64-32)) ∧
    (hi (shift_lookup .Ror w n) : word α) = word_or (word_lsl (hi w) (64-n%64)) (word_lsr (lo w) (n%64-32)) := by
  have outside (j : Nat) (hj : 64 ≤ j) : w.getLsbD j = false :=
    BitVec.getLsbD_of_ge w j (by rw [Aux.dimindex_64]; omega)
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi' <;> rw [hd] at hi'
  all_goals
    simp only [shift_lookup, word_lsl, word_lsr, word_asr, word_ror, word_or,
      lo_bit hd, hi_bit hd, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_sshiftRight, BitVec.getLsbD_rotateRight, BitVec.msb_eq_getLsbD_last,
      n2w, BitVec.getLsbD_ofNat, Nat.zero_testBit, hd, Aux.dimindex_64]
    grind

theorem run_shift (t : state α γ ffi) (w : word (Fin 64)) (sh : shift) (n : Nat)
    (hd : dimindex α = 32)
    (h1 : lookup 11 t.locals = some (Word (hi w))) (h2 : lookup 13 t.locals = some (Word (lo w))) :
    evaluate (WordShift64_on_32 sh n, t) =
    (none, set_var 31 (Word (hi (shift_lookup sh w n)))
      (set_var 33 (Word (lo (shift_lookup sh w n))) t)) := by
  have zero (s : state α γ ffi) : word_exp s (.Const 0) = some (Word (n2w 0)) := by
    rw [word_exp, show (i2w 0 : word α) = n2w 0 from imm 0]
  cases sh
  case' Lsl =>
    by_cases h : n < 32
    case' pos =>
      simp [WordShift64_on_32, h, list_Seq]
      rw [(halves0 hd w n h).1, (halves0 hd w n h).2]
    case' neg =>
      simp [WordShift64_on_32, h, list_Seq]
      rw [(halves3 hd w n h).1, (halves3 hd w n h).2]
  case' Lsr =>
    by_cases h : n < 32
    case' pos =>
      simp [WordShift64_on_32, h, list_Seq]
      rw [(halves1 hd w n h).1, (halves1 hd w n h).2]
    case' neg =>
      simp [WordShift64_on_32, h, list_Seq]
      rw [(halves4 hd w n h).1, (halves4 hd w n h).2]
  case' Asr =>
    by_cases h : n < 32
    case' pos =>
      simp [WordShift64_on_32, h, list_Seq]
      rw [(halves2 hd w n h).1, (halves2 hd w n h).2]
    case' neg =>
      simp [WordShift64_on_32, h, list_Seq]
      rw [(halves5 hd w n h).1, (halves5 hd w n h).2]
  case' Ror =>
    by_cases h : n % 64 < 32
    case' pos =>
      simp [WordShift64_on_32, h, list_Seq]
      rw [(halves6 hd w n h).1, (halves6 hd w n h).2]
    case' neg =>
      simp [WordShift64_on_32, h, list_Seq]
      rw [(halves7 hd w n h).1, (halves7 hd w n h).2]
  all_goals
    apply shift_pair <;>
      simp [or_eval, zero, word_exp_ShiftVar_bits 32 _ _ _ _ hd.symm, set_var, Aux.lookup_insert,
        h1, h2, OPTION_MAP]

end Aux.M19PartB
