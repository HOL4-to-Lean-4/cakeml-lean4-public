import CakeML.Aux.M12PartD.Big7

/-! Functional correctness of the `mc_multiword` routines: the loop of long division. -/

open Classical
noncomputable section
namespace Aux.M12PartD
open HOL mc_multiword

/-- one digit of long division: the guess is at most one too large -/
theorem b_knuth {D P t U lo lv q W V : Nat} (hV : V = lv + P * t) (hlv : lv < P) (hW : W = lo + P * U) (hlo : lo < P)
    (ht : D ≤ t) (hq : q < D) (h1 : q * t ≤ U) (h2 : ∀ Q, Q < D → Q * t ≤ U → Q ≤ q) (hWV : W < D * V) :
    ∃ q', q' = (if W < q * V then q - 1 else q) ∧ q' * V ≤ W ∧ W < q' * V + V := by
  have hVpos : 0 < V := by
    have : P * 1 ≤ P * t := Nat.mul_le_mul_left _ (by omega)
    omega
  have hQ0 : W / V < D := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hWV)
  have hQ1 : W / V * V ≤ W := Nat.div_mul_le_self _ _
  have hQ2 : W < W / V * V + V := by
    have := Nat.lt_div_mul_add (a := W) hVpos
    omega
  have hQ3 : W / V ≤ q := by
    apply h2 _ hQ0
    rcases Nat.lt_or_ge U (W / V * t) with h | h
    · exfalso
      have e1 : P * (U + 1) ≤ P * (W / V * t) := Nat.mul_le_mul_left _ h
      have e2 : P * (W / V * t) ≤ W / V * V := by
        rw [show P * (W / V * t) = W / V * (P * t) by grind]
        exact Nat.mul_le_mul_left _ (by omega)
      rw [Nat.mul_add] at e1
      omega
    · exact h
  have hQ4 : W / V * V ≤ q * V := Nat.mul_le_mul_right _ hQ3
  refine ⟨_, rfl, ?_⟩
  by_cases h : W < q * V
  · rw [if_pos h]
    obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := by
      cases q with
      | zero => omega
      | succ p => exact ⟨p, rfl⟩
    rw [Nat.add_mul] at h h1
    simp only [Nat.add_sub_cancel]
    refine ⟨?_, by omega⟩
    have e1 : p * V ≤ p * (P + P * t) := Nat.mul_le_mul_left _ (by omega)
    have e2 : p * P ≤ t * P := Nat.mul_le_mul_right _ (by omega)
    have e3 : P * (p * t + 1 * t) ≤ P * U := Nat.mul_le_mul_left _ h1
    have e4 : p * (P + P * t) + t * P = p * P + P * (p * t + 1 * t) := by grind
    omega
  · rw [if_neg h]
    exact ⟨by omega, by omega⟩

section
variable {α : Type}

theorem b_sub_loop (d q : word α) : ∀ (n : Nat) (ys1 ys2 zs1 zs2 zs3 : List (word α)) (l c : Nat) (k1 k2 z : word α),
    ys2.length = n → zs2.length = n → ys1.length + n < dimword α → zs1.length + n + 1 < dimword α → c ≤ 1 → n ≤ l →
    ∃ (c' : Nat) (rs : List (word α)), c' ≤ 1 ∧ rs.length = n + 1 ∧
      b_val rs + dimword α ^ (n + 1) * c' + (w2n q * ((w2n d * b_val ys2 + w2n k1) % dimword α ^ n) + w2n k2) + 1 =
        b_val (zs2 ++ [z]) + dimword α ^ (n + 1) + c ∧
      b_Run mc_div_sub_loop_step (l, k1, d, q, n2w c, n2w (ys1.length + n), n2w zs1.length, n2w ys1.length, k2, ys1 ++ ys2, zs1 ++ zs2 ++ z :: zs3)
        (l - n, d, q, n2w (ys1.length + n), n2w (zs1.length + n + 1), n2w (ys1.length + n), ys1 ++ ys2, zs1 ++ rs ++ zs3)
  | 0, ys1, ys2, zs1, zs2, zs3, l, c, k1, k2, z, hy, hz, hD1, hD2, hc, hl => by
    obtain rfl := List.length_eq_zero_iff.1 hy
    obtain rfl := List.length_eq_zero_iff.1 hz
    have hw : w2n (n2w zs1.length : word α) = zs1.length := b_w2n (by omega)
    have h1 : HOL.EL zs1.length (zs1 ++ [] ++ z :: zs3) = z := b_EL (xs := zs1) (ys := zs3) (by simp) rfl
    obtain ⟨w, c', c1, e1, e2⟩ := b_ssub' z k2 hc
    have h3 : HOL.LUPDATE w zs1.length (zs1 ++ [] ++ z :: zs3) = zs1 ++ [w] ++ zs3 := by
      rw [b_LUP (xs := zs1) (x := z) (ys := zs3) (by simp) rfl]; simp
    refine ⟨c', [w], c1, rfl, ?_, b_done' ?_ ?_⟩
    · simp only [b_val, List.nil_append, Nat.pow_zero, Nat.mod_one, Nat.mul_zero, Nat.zero_add, Nat.add_zero, Nat.pow_one]
      omega
    · simp only [mc_div_sub_loop_step, mc_div_sub_A, Nat.add_zero, ↓reduceIte, hw, h1, e1, h3, b_add, Nat.sub_zero]
    · simp only [mc_div_sub_loop_step, Nat.add_zero, ↓reduceIte, hw]
      exact ⟨by simp, b_carry hc⟩
  | n + 1, ys1, ys2, zs1, zs2, zs3, l, c, k1, k2, z, hy, hz, hD1, hD2, hc, hl => by
    obtain ⟨y, ys2, rfl, hy'⟩ := b_cons hy
    obtain ⟨z0, zs2, rfl, hz'⟩ := b_cons hz
    obtain ⟨lo, hi, e1, e2⟩ := b_smul d k1 y
    obtain ⟨p, p', e3, e4⟩ := b_smul q k2 lo
    obtain ⟨w, c1, c11, e5, e6⟩ := b_ssub' z0 p hc
    have h0 : (n2w (ys1.length + (n + 1)) : word α) ≠ n2w ys1.length := b_ne (by omega) (by omega) (by omega)
    have hw : w2n (n2w zs1.length : word α) = zs1.length := b_w2n (by omega)
    have hw' : w2n (n2w ys1.length : word α) = ys1.length := b_w2n (by omega)
    have h1 : HOL.EL zs1.length (zs1 ++ z0 :: (zs2 ++ z :: zs3)) = z0 := b_EL (xs := zs1) (ys := zs2 ++ z :: zs3) (by simp) rfl
    have h2 : HOL.EL ys1.length (ys1 ++ y :: ys2) = y := b_EL (xs := ys1) (ys := ys2) (by simp) rfl
    have h3 : HOL.LUPDATE w zs1.length (zs1 ++ z0 :: (zs2 ++ z :: zs3)) = zs1 ++ w :: (zs2 ++ z :: zs3) := b_LUP (x := z0) rfl rfl
    obtain ⟨c', rs, k1', k2', k3, ih⟩ := b_sub_loop d q n (ys1 ++ [y]) ys2 (zs1 ++ [w]) zs2 zs3 (l - 1) c1 hi p' z hy' hz'
      (by simp; omega) (by simp; omega) c11 (by omega)
    have hX : w2n q * ((w2n d * b_val (y :: ys2) + w2n k1) % dimword α ^ (n + 1)) + w2n k2 =
        w2n p + dimword α * (w2n q * ((w2n d * b_val ys2 + w2n hi) % dimword α ^ n) + w2n p') := by
      have : w2n d * b_val (y :: ys2) + w2n k1 = w2n lo + dimword α * (w2n d * b_val ys2 + w2n hi) := by
        simp only [b_val]; grind
      rw [this, b_mod_step (b_lt lo)]
      grind
    simp only [List.length_append, List.length_singleton, List.append_assoc, List.nil_append, List.cons_append] at ih
    refine ⟨c', w :: rs, k1', by simp [k2'], ?_, ?_⟩
    · rw [hX]
      simp only [b_val, List.cons_append]
      rw [show dimword α ^ (n + 1 + 1) = dimword α ^ (n + 1) * dimword α from Nat.pow_succ _ _]
      exact b_ar_sub e6 k3
    · simp only [List.append_assoc, List.cons_append]
      rw [show l - (n + 1) = l - 1 - n by omega, show zs1.length + (n + 1) + 1 = zs1.length + 1 + n + 1 by omega,
        show ys1.length + (n + 1) = ys1.length + 1 + n by omega]
      rw [show ys1.length + (n + 1) = ys1.length + 1 + n by omega] at h0
      refine b_step' ?_ ?_ ih
      · simp only [mc_div_sub_loop_step, mc_div_sub_A, ↓reduceIte, h0, hw, hw', h1, h2, e1, e3, e5, h3, b_add]
      · simp only [mc_div_sub_loop_step, mc_div_sub_A, ↓reduceIte, h0, hw, hw', h2, e1, List.length_append, List.length_cons]
        exact ⟨⟨⟨⟨⟨by omega, trivial⟩, trivial⟩, by omega⟩, b_carry hc⟩, by omega⟩

/-- subtracting `q * V` from the window, when that is possible -/
theorem b_div_sub (d q z : word α) (ys zs1 zs2 zs3 : List (word α)) (l V : Nat) (hz : zs2.length = ys.length)
    (hD : zs1.length + ys.length + 1 < dimword α) (hl : ys.length ≤ l) (hVe : V = w2n d * b_val ys) (hV : V < dimword α ^ ys.length)
    (h1 : w2n q * V ≤ b_val (zs2 ++ [z])) (h2 : b_val (zs2 ++ [z]) < w2n q * V + V) :
    ∃ (B : List (word α)) (w : word α), B.length = ys.length ∧ b_val (zs2 ++ [z]) = w2n q * V + b_val B ∧
      b_Run mc_div_sub_loop_step (l, n2w 0, d, q, n2w 1, n2w ys.length, n2w zs1.length, n2w 0, n2w 0, ys, zs1 ++ zs2 ++ z :: zs3)
        (l - ys.length, d, q, n2w ys.length, n2w (zs1.length + ys.length + 1), n2w ys.length, ys, zs1 ++ B ++ w :: zs3) := by
  have hw0 : w2n (n2w 0 : word α) = 0 := b_w2n (by omega)
  obtain ⟨c', rs, k1, k2, k3, k4⟩ := b_sub_loop d q ys.length [] ys zs1 zs2 zs3 l 1 (n2w 0) (n2w 0) z rfl hz (by simp; omega) hD (by omega) hl
  simp only [List.length_nil, List.nil_append, Nat.zero_add] at k4
  rw [hw0, ← hVe] at k3
  simp only [Nat.add_zero, Nat.mod_eq_of_lt hV] at k3
  have hr := b_val_lt rs
  rw [k2] at hr
  have hc : c' = 1 := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 k1 with h | h
    · subst h; omega
    · exact h
  subst hc
  obtain ⟨B, w, rfl, hB⟩ := b_snoc k2
  refine ⟨B, w, hB, ?_, by simpa using k4⟩
  have hs : b_val (B ++ [w]) = b_val (zs2 ++ [z]) - w2n q * V := by omega
  rw [b_val_snoc, hB] at hs
  have hw : w2n w = 0 := by
    rcases Nat.eq_zero_or_pos (w2n w) with h | h
    · exact h
    · exfalso
      have : dimword α ^ ys.length * 1 ≤ dimword α ^ ys.length * w2n w := Nat.mul_le_mul_left _ h
      omega
  rw [hw] at hs
  omega

end
end Aux.M12PartD
