import CakeML.Aux.M12PartD.Big16
import CakeML.Aux.M12PartD.Big5

/-! Functional correctness of the `mc_multiword` routines: `mc_iop`. -/

open Classical
noncomputable section
namespace Aux.M12PartD
open HOL mc_multiword

section
variable {α : Type}

theorem b_iv_split (i : Int) : ∃ s, s ≤ 1 ∧ (s = 1 → i.natAbs ≠ 0) ∧ i = b_iv s i.natAbs := by
  by_cases h : i < 0
  · exact ⟨1, by omega, by omega, by unfold b_iv; rw [if_neg (by omega)]; omega⟩
  · exact ⟨0, by omega, by omega, by unfold b_iv; rw [if_pos rfl]; omega⟩

theorem b_iv_neg {t : Nat} (ht : t ≤ 1) (n : Nat) : b_iv (1 - t) n = - b_iv t n := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 ht with rfl | rfl <;> simp [b_iv]

/-- `mc_iop` computes the integer operation -/
theorem b_iop (i1 i2 : Int) (iop : multiword.mw_op) (zs : List (word α)) (l : Nat)
    (h0 : iop = .Div ∨ iop = .Mod → i2 ≠ 0)
    (hl : mc_div_max (i2mw (α := α) i1).2 (i2mw (α := α) i2).2 zs + 2 * zs.length + 2 ≤ l)
    (hz : (i2mw (α := α) i1).2.length + (i2mw (α := α) i2).2.length < zs.length)
    (hdim : 3 < dimindex α) (hD : zs.length < dimword α / 2)
    (n1 : iop ≠ .Lt) (n2 : iop ≠ .Eq) (n3 : iop ≠ .Dec) :
    ∃ (zs1 : List (word α)) (l2 : Nat),
      (mc_iop (l, mc_header (i2mw (α := α) i1), mc_header (i2mw (α := α) i2), int_op_rep iop, (i2mw (α := α) i1).2, (i2mw (α := α) i2).2, zs) =
        (l2, mc_header (i2mw (α := α) (multiword.int_op iop i1 i2)), (i2mw (α := α) i1).2, (i2mw (α := α) i2).2,
          (i2mw (α := α) (multiword.int_op iop i1 i2)).2 ++ zs1) ∧
       mc_iop_pre (l, mc_header (i2mw (α := α) i1), mc_header (i2mw (α := α) i2), int_op_rep iop, (i2mw (α := α) i1).2, (i2mw (α := α) i2).2, zs)) ∧
      ((i2mw (α := α) (multiword.int_op iop i1 i2)).2 ++ zs1).length = zs.length ∧
      l ≤ l2 + mc_div_max (i2mw (α := α) i1).2 (i2mw (α := α) i2).2 zs + 2 * zs.length + 2 := by
  have h10 := b_10 (α := α)
  have hD16 : 16 ≤ dimword α := by
    have : 2 ^ 4 ≤ 2 ^ dimindex α := Nat.pow_le_pow_right (by omega) hdim
    exact this
  have hD' : 2 * zs.length + 1 < dimword α := by
    have he : dimword α = 2 * 2 ^ (dimindex α - 1) := by
      rw [← Nat.pow_succ']; show 2 ^ _ = 2 ^ _; congr 1; omega
    omega
  obtain ⟨s, hs, hsm, e1⟩ := b_iv_split i1
  obtain ⟨t, ht, htn, e2⟩ := b_iv_split i2
  have h0' : iop = .Div ∨ iop = .Mod → i2.natAbs ≠ 0 := fun h => by have := h0 h; omega
  revert hsm htn e1 e2 h0'
  generalize i1.natAbs = m
  generalize i2.natAbs = n
  intro hsm e1 htn e2 h0'
  subst e1; subst e2
  obtain ⟨a1, a2⟩ := b_i2mw (α := α) hs hsm
  obtain ⟨b1, b2⟩ := b_i2mw (α := α) ht htn
  rw [a1, b1] at hl hz
  rw [a1, a2, b1, b2]
  have w2 : w2n (n2w 2 : word α) = 2 := b_w2n (by omega)
  have lo : ∀ k, k < dimword α → (word_lo (n2w k : word α) (n2w 2) ↔ k < 2) := by
    intro k hk; unfold word_lo; rw [b_w2n hk, w2]
  unfold mc_div_max at hl ⊢
  have hmul : (n2mw m : List (word α)).length * ((n2mw n : List (word α)).length + 2) ≤
      (n2mw m : List (word α)).length * (dimword α + 2 * (n2mw n : List (word α)).length + 4) := Nat.mul_le_mul_left _ (by omega)
  cases iop with
  | Lt => exact absurd rfl n1
  | Eq => exact absurd rfl n2
  | Dec => exact absurd rfl n3
  | Add =>
    obtain ⟨l', rest, k1, k2, k3, k4⟩ := b_iadd (α := α) s t m n zs l hs ht hsm hz hD' (by omega)
    have g1 : word_lo (n2w 0 : word α) (n2w 2) := (lo 0 (by omega)).2 (by omega)
    refine ⟨rest, l', b_done' ?_ ?_, k2, by omega⟩
    · simp only [int_op_rep, multiword.int_op, ↓reduceIte, g1, mc_isub_flip, k3]
    · simp only [int_op_rep, ↓reduceIte, g1, mc_isub_flip]; exact k4
  | Sub =>
    obtain ⟨l', rest, k1, k2, k3, k4⟩ := b_iadd (α := α) s (1 - t) m n zs l hs (by omega) hsm hz hD' (by omega)
    have g1 : word_lo (n2w 1 : word α) (n2w 2) := (lo 1 (by omega)).2 (by omega)
    have x := b_hd_xor (α := α) (k := (n2mw n : List (word α)).length) ht (by omega)
    rw [b_iv_neg ht, ← Int.sub_eq_add_neg] at k2 k3
    refine ⟨rest, l', b_done' ?_ ?_, k2, by omega⟩
    · simp only [int_op_rep, multiword.int_op, ↓reduceIte, g1, mc_isub_flip, h10, x, k3]
    · simp only [int_op_rep, ↓reduceIte, g1, mc_isub_flip, h10, x]; exact k4
  | Mul =>
    obtain ⟨l', rest, k1, k2, k3, k4⟩ := b_imul (α := α) s t m n zs l hs ht hsm htn hz hD' (by omega)
    have g1 : ¬ word_lo (n2w 4 : word α) (n2w 2) := fun h => absurd ((lo 4 (by omega)).1 h) (by omega)
    refine ⟨rest, l', b_done' ?_ ?_, k2, by omega⟩
    · simp only [int_op_rep, multiword.int_op, ↓reduceIte, g1, k3]
    · simp only [int_op_rep, ↓reduceIte, g1]; exact k4
  | Div =>
    have hn := h0' (.inl rfl)
    have hy := b_len_pos (α := α) hn
    have hK : b_idivK α (n2mw m : List (word α)).length (n2mw n : List (word α)).length zs.length ≤
        2 * (n2mw n : List (word α)).length + 2 * zs.length + 5 + dimindex α +
          (n2mw m : List (word α)).length * (dimword α + 2 * (n2mw n : List (word α)).length + 4) + 2 * zs.length + 2 := by
      unfold b_idivK b_divK; omega
    obtain ⟨l', rest, k1, k2, k3, k4⟩ := b_idiv (α := α) s t m n 0 zs l hs ht (.inl rfl) hn hz hD' (by omega)
    rw [if_pos rfl] at k2 k3
    have g1 : ¬ word_lo (n2w 5 : word α) (n2w 2) := fun h => absurd ((lo 5 (by omega)).1 h) (by omega)
    have g2 : (n2w 5 : word α) ≠ n2w 4 := b_ne (by omega) (by omega) (by omega)
    have g3 : (n2w 5 : word α) - n2w 5 = n2w 0 := b_sub' rfl
    refine ⟨rest, l', b_done' ?_ ?_, k2, by omega⟩
    · simp only [int_op_rep, multiword.int_op, ↓reduceIte, g1, g2, g3, k3]
    · simp only [int_op_rep, ↓reduceIte, g1, g2, g3]; exact k4
  | Mod =>
    have hn := h0' (.inr rfl)
    have hy := b_len_pos (α := α) hn
    have hK : b_idivK α (n2mw m : List (word α)).length (n2mw n : List (word α)).length zs.length ≤
        2 * (n2mw n : List (word α)).length + 2 * zs.length + 5 + dimindex α +
          (n2mw m : List (word α)).length * (dimword α + 2 * (n2mw n : List (word α)).length + 4) + 2 * zs.length + 2 := by
      unfold b_idivK b_divK; omega
    obtain ⟨l', rest, k1, k2, k3, k4⟩ := b_idiv (α := α) s t m n 1 zs l hs ht (.inr rfl) hn hz hD' (by omega)
    rw [if_neg (by omega)] at k2 k3
    have g1 : ¬ word_lo (n2w 6 : word α) (n2w 2) := fun h => absurd ((lo 6 (by omega)).1 h) (by omega)
    have g2 : (n2w 6 : word α) ≠ n2w 4 := b_ne (by omega) (by omega) (by omega)
    have g3 : (n2w 6 : word α) - n2w 5 = n2w 1 := b_sub' rfl
    refine ⟨rest, l', b_done' ?_ ?_, k2, by omega⟩
    · simp only [int_op_rep, multiword.int_op, ↓reduceIte, g1, g2, g3, k3]
    · simp only [int_op_rep, ↓reduceIte, g1, g2, g3]; exact k4

end
end Aux.M12PartD
