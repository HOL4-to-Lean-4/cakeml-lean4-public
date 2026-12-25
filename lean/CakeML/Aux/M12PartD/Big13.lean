import CakeML.Aux.M12PartD.Big12

/-! Functional correctness of the `mc_multiword` routines: `mc_div`, all cases. -/

open Classical
noncomputable section
namespace Aux.M12PartD
open HOL mc_multiword

section
variable {α : Type}

theorem b_div_long (X Y zs : List (word α)) (l e : Nat) (he : e = 0 ∨ e = 1) (cY : n2mw (b_val Y) = Y)
    (h2 : 2 ≤ Y.length) (hXY : Y.length ≤ X.length) (hz : X.length + Y.length < zs.length) (hD : zs.length + 1 < dimword α)
    (hl : b_divK α X.length Y.length ≤ l) : b_DivOK X Y zs l e := by
  obtain ⟨K, hK⟩ : ∃ K, Y.length = K + 2 := ⟨Y.length - 2, by omega⟩
  obtain ⟨Y0, y, rfl, hY0⟩ := b_snoc (n := K + 1) hK
  have hy : w2n y ≠ 0 := b_n2mw_last _ Y0 y cY
  have hw1 : w2n (n2w 1 : word α) = 1 := b_w2n (by omega)
  have hlo : ¬ word_lo (n2w X.length : word α) (n2w (K + 2)) := by
    unfold word_lo; rw [b_w2n (by omega), b_w2n (by omega)]; omega
  have h1 : (n2w (K + 2) : word α) ≠ n2w 1 := b_ne (by omega) (by omega) (by omega)
  have i1 : (n2w (K + 2) : word α) - n2w 1 = n2w (K + 1) := b_sub' (by omega)
  have w1 : w2n (n2w (K + 1) : word α) = K + 1 := b_w2n (by omega)
  have x1 : HOL.EL (K + 1) (Y0 ++ [y]) = y := b_EL (ys := []) rfl hY0.symm
  unfold b_DivOK
  unfold b_divK at hl ⊢
  rw [hK] at hz hl ⊢
  obtain ⟨j, hj⟩ : ∃ j, j = X.length - (K + 2) + 2 := ⟨_, rfl⟩
  have hjn : j * (dimword α + 2 * (K + 2) + 4) ≤ X.length * (dimword α + 2 * (K + 2) + 4) := Nat.mul_le_mul_right _ (by omega)
  obtain ⟨l1, d, d1, d2, d3, d4, d5⟩ := b_calc_d (w2n y) hy (dimindex α) (l - 1) 0 y (n2w 1)
    (by
      have : 1 * dimword α ≤ w2n y * dimword α := Nat.mul_le_mul_right _ (by omega)
      show dimword α ≤ 2 * (w2n y * dimword α)
      omega) (by rw [hw1]) (by rw [hw1, Nat.one_mul]) (by omega)
  obtain ⟨l', R, rest, k1, k2, k3, k4, k5, k6⟩ := b_div3 d d2 e K he X Y0 zs y l1 hY0 hy d3 (by omega) hz hD (by rw [← hj]; omega)
  rw [← hj] at k1
  refine ⟨l', R, rest, by omega, k2, k3, k4, b_done' ?_ ?_⟩
  · simp only [↓reduceIte, hlo, h1, i1, w1, x1, d4, k5]
  · simp only [↓reduceIte, hlo, h1, i1, w1, x1, d4]
    exact ⟨⟨by omega, d5, by omega⟩, k6⟩

theorem b_div (X Y zs : List (word α)) (l e : Nat) (he : e = 0 ∨ e = 1) (cX : n2mw (b_val X) = X) (cY : n2mw (b_val Y) = Y)
    (h0 : Y ≠ []) (hz : X.length + Y.length < zs.length) (hD : zs.length + 1 < dimword α)
    (hl : b_divK α X.length Y.length ≤ l) : b_DivOK X Y zs l e := by
  rcases Nat.lt_or_ge X.length Y.length with h | h
  · exact b_div_lt X Y zs l e he cX cY h hz hD hl
  · have h3 : Y.length ≠ 0 := fun e => h0 (List.length_eq_zero_iff.1 e)
    by_cases h1 : Y.length = 1
    · obtain ⟨Y0, y, rfl, hY0⟩ := b_snoc (n := 0) h1
      obtain rfl := List.length_eq_zero_iff.1 hY0
      exact b_div_one X zs y l e he (b_n2mw_last _ [] y cY) h hz hD hl
    · exact b_div_long X Y zs l e he cY (by omega) h hz hD hl

end
end Aux.M12PartD
