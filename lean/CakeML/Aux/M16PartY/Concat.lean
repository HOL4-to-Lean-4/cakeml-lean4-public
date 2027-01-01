import CakeML.Aux.PartA.Concat

noncomputable section
namespace Aux.M16PartY
open HOL
variable {α β γ δ : Type}

/- `hj` holds for finite index types. Without it both statements are false, because the join of an infinite type has width 1. -/
theorem concatShift (a : word α) (b : word β)
    (hj : dimindex (Sum α β) = dimindex α + dimindex β) :
    (word_concat a b : word γ) =
      word_or (word_lsl (w2w a) (dimindex β)) (w2w b) := by
  rw [_root_.Aux.word_concat_eq a b hj]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  unfold word_or word_lsl w2w w2n n2w
  rw [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat,
      BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat, Nat.mul_comm,
      Nat.testBit_two_pow_mul_add _ b.isLt]
  have hsub : i - dimindex β < dimindex γ := by omega
  by_cases h : i < dimindex β
  · simp [hi, hsub, h]
  · have hb := Nat.testBit_mod_two_pow b.toNat (dimindex β) i
    rw [Nat.mod_eq_of_lt b.isLt] at hb
    simp [h] at hb
    simp [hi, hsub, h, hb]

theorem widenConcat (a : word α) (b : word β)
    (h : dimindex γ = dimindex α + dimindex β)
    (hj : dimindex (Sum α β) = dimindex α + dimindex β) :
    (w2w (word_concat a b : word γ) : word δ) =
      word_or (word_lsl (w2w a) (dimindex β)) (w2w b) := by
  rw [← concatShift a b hj, _root_.Aux.word_concat_eq a b hj,
    _root_.Aux.word_concat_eq a b hj]
  unfold w2w n2w w2n
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  rw [h, Nat.pow_add]
  have h1 := Nat.mul_le_mul_right (2 ^ dimindex β) (show a.toNat + 1 ≤ 2 ^ dimindex α from a.isLt)
  rw [Nat.add_mul, Nat.one_mul] at h1
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left b.isLt _) h1

/- The same for the numeric word types. -/
theorem concatShift_fin {n m : Nat} [NeZero n] [NeZero m]
    (a : word (Fin n)) (b : word (Fin m)) :
    (word_concat a b : word γ) =
      word_or (word_lsl (w2w a) (dimindex (Fin m))) (w2w b) :=
  concatShift a b (_root_.Aux.dimindex_sum_of_finite (_root_.Aux.finite_fin n) (_root_.Aux.finite_fin m))

theorem widenConcat_fin {n m : Nat} [NeZero n] [NeZero m]
    (a : word (Fin n)) (b : word (Fin m))
    (h : dimindex γ = dimindex (Fin n) + dimindex (Fin m)) :
    (w2w (word_concat a b : word γ) : word δ) =
      word_or (word_lsl (w2w a) (dimindex (Fin m))) (w2w b) :=
  widenConcat a b h (_root_.Aux.dimindex_sum_of_finite (_root_.Aux.finite_fin n) (_root_.Aux.finite_fin m))

theorem flagOne : word_lsl (w2w (n2w 1 : word (Fin 1))) 6 = (n2w 64 : word (Fin 7)) := by
  unfold word_lsl w2w n2w w2n word
  rw [Aux.dimindex_fin 1 (by decide), Aux.dimindex_fin 7 (by decide)]
  rfl

theorem flagZero (n : Nat) (v : word α) :
    word_or (word_lsl (w2w (n2w 0 : word (Fin 1))) n) v = v := by
  simp [word_or, word_lsl, w2w, n2w, w2n]

theorem pack (w a b : word (Fin 7)) (f : word (Fin 4)) (op : word (Fin 6)) :
    (word_concat w
      (word_concat (n2w 0 : word (Fin 1))
        (word_concat a
          (word_concat b (word_concat f op : word (Fin 10)) : word (Fin 17)) :
            word (Fin 24)) : word (Fin 25)) : word (Fin 32)) =
      word_or (word_lsl (w2w w) 25)
        (word_or (word_lsl (w2w a) 17)
          (word_or (word_lsl (w2w b) 10)
            (word_or (word_lsl (w2w f) 6) (w2w op)))) := by
  rw [concatShift_fin, widenConcat_fin, flagZero, widenConcat_fin, widenConcat_fin, widenConcat_fin]
  all_goals simp (disch := decide) only [Aux.dimindex_fin]
  all_goals decide

end Aux.M16PartY
