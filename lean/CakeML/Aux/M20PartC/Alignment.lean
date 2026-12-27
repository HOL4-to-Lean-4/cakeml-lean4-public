import CakeML.Compiler.Backend.Semantics.LabSem

namespace Aux.M20PartC
open HOL misc

theorem logPower (k : Nat) : LOG2 (2 ^ k) = k := by
  unfold LOG2 LOG
  rw [if_pos (by exact ⟨by decide, Nat.pow_pos (by decide)⟩)]
  let P := fun i : Nat => 2 ^ i ≤ 2 ^ k ∧ 2 ^ k < 2 ^ (i + 1)
  have h : P (Classical.epsilon P) :=
    Classical.epsilon_spec (show ∃ i, P i from
      ⟨k, Nat.le_refl _, Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self k)⟩)
  apply Nat.le_antisymm
  · exact Nat.le_of_not_gt fun e => Nat.not_lt_of_ge h.1 (Nat.pow_lt_pow_right (by decide) e)
  · exact Nat.le_of_not_gt fun e =>
      Nat.not_lt_of_ge (Nat.pow_le_pow_right (by decide) e) h.2

theorem alignedValue {α : Type} (x : word α) (h : good_dimindex α) :
    w2n (byte_align x) = w2n x - w2n x % (dimindex α / 8) := by
  have width : dimindex α - 1 + 1 = dimindex α := by unfold good_dimindex at h; omega
  have size : 2 ^ LOG2 (dimindex α / 8) = dimindex α / 8 := by
    rcases h with h | h
    · rw [h]; exact congrArg (fun n => 2 ^ n) (logPower 2)
    · rw [h]; exact congrArg (fun n => 2 ^ n) (logPower 3)
  unfold byte_align align word_slice SLICE MOD_2EXP n2w w2n
  rw [BitVec.toNat_ofNat, width, size, Nat.mod_eq_of_lt x.isLt,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le ..) x.isLt)]

theorem alignedIff {α : Type} (x : word α) (h : good_dimindex α) :
    byte_aligned x ↔ w2n x % (dimindex α / 8) = 0 := by
  change byte_align x = x ↔ _
  constructor
  · intro e
    have he := alignedValue x h
    rw [e] at he
    have := Nat.mod_le (w2n x) (dimindex α / 8)
    omega
  · intro e
    apply BitVec.eq_of_toNat_eq
    exact (alignedValue x h).trans (by rw [e, Nat.sub_zero])

theorem alignedByte {α : Type} (x : word α) (h : good_dimindex α) :
    byte_aligned (byte_align x) := by
  rw [alignedIff _ h, alignedValue _ h]
  rcases h with h | h <;> rw [h] <;> omega

theorem accessTest {α : Type} {D E : word α → Prop} (h : good_dimindex α)
    (he : ∀ x, (IN x D ∧ w2n x % (dimindex α / 8) = 0) = IN x E)
    (n : Nat) (v : word α) :
    (if n = 0 then w2n v % (dimindex α / 8) = 0 ∧ IN v E
      else IN (byte_align v) E) =
    (if n = 0 then w2n v % (dimindex α / 8) = 0 ∧ IN v D
      else IN (byte_align v) D) := by
  have hb := (alignedIff _ h).mp (alignedByte v h)
  simp only [← he, hb, and_true]
  split <;> first | rfl | exact propext (by grind)

end Aux.M20PartC
