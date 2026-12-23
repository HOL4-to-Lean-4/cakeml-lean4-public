/-
  Auxiliary (certificates of the translated programs, part A): word functions of the translator test.
-/
import CakeML.Aux.MCUPartA.TestRules

noncomputable section
open Classical
namespace Aux.MCUPartA
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog
open ml_translator hiding Eq And
open Aux.M7PartE
open ml_translator_test (char_to_byte char_to_byte_v word_msb_v arith_shift_right_v any_word64_ror_v shift_test shift_test_v)
open misc (arith_shift_right any_word64_ror)
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem t_char_to_byte : Arrow CHAR (WORD (α := Fin 8)) char_to_byte char_to_byte_v := by
  refine clA fun x u h => ?_
  have := Eval_n2w (α := Fin 8) _ _ (ORD x) (by rw [Aux.dimindex_8]; decide) (ordE (varE (env := write (mlit "v1") u
    (merge_env ml_translator_test.ml_translator_test_env_30 init_env)) (n := Short (mlit "v1")) rfl h))
  rw [if_pos Aux.dimindex_8] at this
  exact this

theorem topBit : ∀ (n : Nat) (_ : n = 64) (w : BitVec n),
    w &&& BitVec.ofNat n 0x8000000000000000 = BitVec.ofNat n 0x8000000000000000 ↔ w.getLsbD (n - 1) = true := by
  rintro _ rfl w
  have key : ∀ i, (BitVec.ofNat 64 0x8000000000000000).getLsbD i = decide (i = 63) := by
    intro i
    by_cases h : i < 64
    · have : ∀ i : Fin 64, (BitVec.ofNat 64 0x8000000000000000).getLsbD i.val = decide (i.val = 63) := by decide
      exact this ⟨i, h⟩
    · rw [BitVec.getLsbD_of_ge _ _ (by omega), eq_comm, decide_eq_false_iff_not]; omega
  constructor
  · intro h
    have := congrArg (fun z => z.getLsbD 63) h
    simpa [key] using this
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_and, key]
    by_cases e : i = 63
    · subst e; simpa using h
    · simp [e]

theorem t_word_msb : Arrow (WORD (α := Fin 64)) BOOL (word_msb (α := Fin 64)) word_msb_v := by
  refine clA fun x u h => boolC (w64Eq (w64And (varE rfl h) (w64E _)) (w64E _)) ?_
  refine (topBit _ Aux.dimindex_64 x).trans ?_
  have := Aux.dimindex_64
  unfold word_msb fcp_index
  rw [if_pos (by omega)]

theorem minusOne : ∀ (n : Nat) (_ : n = 64), BitVec.ofNat n 0xFFFFFFFFFFFFFFFF = -1 := by
  rintro _ rfl; decide

theorem t_asr : ∀ (n : Nat) (x : word64), Ap (WORD x) (Ap (NUM n) (WORD (arith_shift_right x n))) arith_shift_right_v := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro x
    have hd : (n > dimindex (Fin 64)) = (n > 64) := by rw [Aux.dimindex_64]
    have h0 : (n2w 0 : word64) = 0 := rfl
    have h1 : (n2w 0xFFFFFFFFFFFFFFFF : word64) = -1 := minusOne _ Aux.dimindex_64
    unfold arith_shift_right_v
    refine recE rfl rfl fun u1 g1 => funE fun u2 g2 => ?_
    refine ifE (numEq (varE rfl g2) zeroE) (fun e => ?_) (fun e0 => ?_)
    · rw [arith_shift_right, dif_pos e]; exact varE rfl g1
    refine ifE (p := x = n2w 0 ∨ n > 64 ∧ ¬ word_msb x) (orE (w64Eq (varE rfl g1) (w64E _))
      (andE (numGt (varE rfl g2) (litNum 64 (by decide))) (notE (apE (varE rfl (arr1 t_word_msb)) (varE rfl g1)))))
      (fun e => ?_) (fun e1 => ?_)
    · rw [arith_shift_right, dif_neg e0, if_pos (by rw [hd]; exact e)]; exact w64E _
    refine ifE (p := x = n2w 0xFFFFFFFFFFFFFFFF ∨ n > 64 ∧ word_msb x) (orE (w64Eq (varE rfl g1) (w64E _))
      (andE (numGt (varE rfl g2) (litNum 64 (by decide))) (apE (varE rfl (arr1 t_word_msb)) (varE rfl g1))))
      (fun e => ?_) (fun e2 => ?_)
    · rw [h1] at e
      rw [arith_shift_right, dif_neg e0, if_neg (by rw [hd]; exact e1), if_pos (by rw [hd]; exact e)]
      exact congrE (w64E _) h1
    rw [h1] at e2
    rw [arith_shift_right, dif_neg e0, if_neg (by rw [hd]; exact e1), if_neg (by rw [hd]; exact e2)]
    refine ifE (p := n > 32) (numGt (varE rfl g2) (litNum 32 (by decide))) (fun e => ?_) (fun e3 => ?_)
    · rw [dif_pos e]
      exact apE (apE (varE (w := arith_shift_right_v) rfl (ih (n - 32) (by omega) _)) (w64Asr 32 (by decide) (varE rfl g1)))
        (numSub (n := 32) (by omega) (varE rfl g2) (litNum 32 (by decide)))
    rw [dif_neg e3]
    refine ifE (p := n > 16) (numGt (varE rfl g2) (litNum 16 (by decide))) (fun e => ?_) (fun e4 => ?_)
    · rw [dif_pos e]
      exact apE (apE (varE (w := arith_shift_right_v) rfl (ih (n - 16) (by omega) _)) (w64Asr 16 (by decide) (varE rfl g1)))
        (numSub (n := 16) (by omega) (varE rfl g2) (litNum 16 (by decide)))
    rw [dif_neg e4]
    refine ifE (p := n > 8) (numGt (varE rfl g2) (litNum 8 (by decide))) (fun e => ?_) (fun e5 => ?_)
    · rw [dif_pos e]
      exact apE (apE (varE (w := arith_shift_right_v) rfl (ih (n - 8) (by omega) _)) (w64Asr 8 (by decide) (varE rfl g1)))
        (numSub (n := 8) (by omega) (varE rfl g2) (litNum 8 (by decide)))
    rw [dif_neg e5]
    exact apE (apE (varE (w := arith_shift_right_v) rfl (ih (n - 1) (by omega) _)) (w64Asr 1 (by decide) (varE rfl g1)))
      (numSub (n := 1) (by omega) (varE rfl g2) (litNum 1 (by decide)))

theorem t_ror : ∀ (n : Nat) (x : word64), Ap (WORD x) (Ap (NUM n) (WORD (any_word64_ror x n))) any_word64_ror_v := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro x
    unfold any_word64_ror_v
    refine recE rfl rfl fun u1 g1 => funE fun u2 g2 => ?_
    rw [any_word64_ror]
    refine ifE (p := 64 ≤ n) (numLe (litNum 64 (by decide)) (varE rfl g2)) (fun e => ?_) (fun e1 => ?_)
    · rw [dif_pos e]
      exact apE (apE (varE (w := any_word64_ror_v) rfl (ih (n - 64) (by omega) _)) (varE rfl g1))
        (numSub (n := 64) (by omega) (varE rfl g2) (litNum 64 (by decide)))
    rw [dif_neg e1]
    refine ifE (p := 32 ≤ n) (numLe (litNum 32 (by decide)) (varE rfl g2)) (fun e => ?_) (fun e2 => ?_)
    · rw [dif_pos e]
      exact apE (apE (varE (w := any_word64_ror_v) rfl (ih (n - 32) (by omega) _)) (w64Ror 32 (by decide) (varE rfl g1)))
        (numSub (n := 32) (by omega) (varE rfl g2) (litNum 32 (by decide)))
    rw [dif_neg e2]
    refine ifE (p := 16 ≤ n) (numLe (litNum 16 (by decide)) (varE rfl g2)) (fun e => ?_) (fun e3 => ?_)
    · rw [dif_pos e]
      exact apE (apE (varE (w := any_word64_ror_v) rfl (ih (n - 16) (by omega) _)) (w64Ror 16 (by decide) (varE rfl g1)))
        (numSub (n := 16) (by omega) (varE rfl g2) (litNum 16 (by decide)))
    rw [dif_neg e3]
    refine ifE (p := 8 ≤ n) (numLe (litNum 8 (by decide)) (varE rfl g2)) (fun e => ?_) (fun e4 => ?_)
    · rw [dif_pos e]
      exact apE (apE (varE (w := any_word64_ror_v) rfl (ih (n - 8) (by omega) _)) (w64Ror 8 (by decide) (varE rfl g1)))
        (numSub (n := 8) (by omega) (varE rfl g2) (litNum 8 (by decide)))
    rw [dif_neg e4]
    refine ifE (p := 4 ≤ n) (numLe (litNum 4 (by decide)) (varE rfl g2)) (fun e => ?_) (fun e5 => ?_)
    · rw [dif_pos e]
      exact apE (apE (varE (w := any_word64_ror_v) rfl (ih (n - 4) (by omega) _)) (w64Ror 4 (by decide) (varE rfl g1)))
        (numSub (n := 4) (by omega) (varE rfl g2) (litNum 4 (by decide)))
    rw [dif_neg e5]
    refine ifE (p := 2 ≤ n) (numLe (litNum 2 (by decide)) (varE rfl g2)) (fun e => ?_) (fun e6 => ?_)
    · rw [dif_pos e]
      exact apE (apE (varE (w := any_word64_ror_v) rfl (ih (n - 2) (by omega) _)) (w64Ror 2 (by decide) (varE rfl g1)))
        (numSub (n := 2) (by omega) (varE rfl g2) (litNum 2 (by decide)))
    rw [dif_neg e6]
    exact ifD (p := 1 ≤ n) (numLe oneE (varE rfl g2)) (fun _ => w64Ror 1 (by decide) (varE rfl g1)) (fun _ => varE rfl g1)

theorem t_shift_test : Arrow (WORD (α := Fin 64)) (Arrow NUM (WORD (α := Fin 64))) shift_test shift_test_v :=
  clA fun x _ h1 => funA fun n _ h2 => apE (apE (varE rfl (t_asr n x)) (varE rfl h1)) (varE rfl h2)

end Aux.MCUPartA
