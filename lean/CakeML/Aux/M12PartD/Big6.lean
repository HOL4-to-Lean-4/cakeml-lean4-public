import CakeML.Aux.M12PartD.Big4

/-! Functional correctness of the `mc_multiword` routines: division by one word and the set-up of long division. -/

open Classical
noncomputable section
namespace Aux.M12PartD
open HOL mc_multiword

theorem b_ar_div {D P r2 x q r9 r1 v qs r : Nat} (h : r2 * D + x = q * r9 + r1) (h' : qs * r9 + r = r1 * P + v) :
    (qs + P * q) * r9 + r = r2 * (P * D) + (v + P * x) := by
  have : P * (r2 * D + x) = P * (q * r9 + r1) := by rw [h]
  grind

section
variable {α : Type}

theorem b_val_snoc (xs : List (word α)) (x : word α) : b_val (xs ++ [x]) = b_val xs + dimword α ^ xs.length * w2n x := by
  rw [b_val_append]; simp [b_val]

theorem b_simple_div (r9 : word α) : ∀ (n : Nat) (xs1 xs3 zs1 zs3 : List (word α)) (l : Nat) (r2 : word α),
    xs1.length = n → zs1.length = n → n < dimword α → n ≤ l → w2n r2 < w2n r9 →
    ∃ (r : word α) (qs : List (word α)), qs.length = n ∧ w2n r < w2n r9 ∧
      b_val qs * w2n r9 + w2n r = w2n r2 * dimword α ^ n + b_val xs1 ∧
      (mc_simple_div (l, r2, r9, n2w n, xs1 ++ xs3, zs1 ++ zs3) = (l - n, r, r9, n2w 0, xs1 ++ xs3, qs ++ zs3) ∧
       mc_simple_div_pre (l, r2, r9, n2w n, xs1 ++ xs3, zs1 ++ zs3))
  | 0, xs1, xs3, zs1, zs3, l, r2, hx, hz, _, _, hr => by
    obtain rfl := List.length_eq_zero_iff.1 hx
    obtain rfl := List.length_eq_zero_iff.1 hz
    exact ⟨r2, [], rfl, hr, by simp [b_val], b_done' (f := mc_simple_div_step) (by simp [mc_simple_div_step]) (by simp [mc_simple_div_step])⟩
  | n + 1, xs1, xs3, zs1, zs3, l, r2, hx, hz, hn, hl, hr => by
    obtain ⟨us, x, rfl, hu⟩ := b_snoc hx
    obtain ⟨vs, z, rfl, hv⟩ := b_snoc hz
    obtain ⟨p, q, r1, e1, e2, e3⟩ := b_sdiv x r2 r9 hr
    have hw : w2n (n2w n : word α) = n := b_w2n (by omega)
    have h0 : (n2w (n + 1) : word α) ≠ n2w 0 := b_ne hn (by omega) (by omega)
    have h1 : HOL.EL n (us ++ [x] ++ xs3) = x := b_EL (ys := xs3) (by simp) hu.symm
    have h2 : HOL.LUPDATE q n (vs ++ [z] ++ zs3) = vs ++ q :: zs3 := b_LUP (x := z) (by simp) hv.symm
    obtain ⟨r, qs, k1, k2, k3, k4⟩ := b_simple_div r9 n us (x :: xs3) vs (q :: zs3) (l - 1) r1 hu hv (by omega) (by omega) e2
    refine ⟨r, qs ++ [q], by simp [k1], k2, ?_, b_step' (f := mc_simple_div_step)
      (x' := (l - 1, r1, r9, n2w n, us ++ [x] ++ xs3, vs ++ q :: zs3)) ?_ ?_ ?_⟩
    · rw [b_val_snoc, b_val_snoc, k1, hu, Nat.pow_succ]; exact b_ar_div e3 k3
    · simp only [mc_simple_div_step, if_neg h0, b_sub, hw, h1, e1, h2]
    · simp only [mc_simple_div_step, if_neg h0, b_sub, hw, h1, e1, List.length_append, List.length_cons, hu, hv]
      exact ⟨⟨⟨by omega, p⟩, by omega⟩, by omega⟩
    · rw [show l - (n + 1) = l - 1 - n by omega]
      simp only [List.append_assoc, List.singleton_append]
      exact k4

theorem b_simple_div1 (r9 : word α) : ∀ (n : Nat) (zs1 zs3 : List (word α)) (l : Nat) (r2 : word α),
    zs1.length = n → n < dimword α → n ≤ l → w2n r2 < w2n r9 →
    ∃ (r : word α) (qs : List (word α)), qs.length = n ∧ w2n r < w2n r9 ∧
      b_val qs * w2n r9 + w2n r = w2n r2 * dimword α ^ n + b_val zs1 ∧
      (mc_simple_div1 (l, r2, r9, n2w n, zs1 ++ zs3) = (l - n, r, r9, n2w 0, qs ++ zs3) ∧
       mc_simple_div1_pre (l, r2, r9, n2w n, zs1 ++ zs3))
  | 0, zs1, zs3, l, r2, hz, _, _, hr => by
    obtain rfl := List.length_eq_zero_iff.1 hz
    exact ⟨r2, [], rfl, hr, by simp [b_val], b_done' (f := mc_simple_div1_step) (by simp [mc_simple_div1_step]) (by simp [mc_simple_div1_step])⟩
  | n + 1, zs1, zs3, l, r2, hz, hn, hl, hr => by
    obtain ⟨vs, z, rfl, hv⟩ := b_snoc hz
    obtain ⟨p, q, r1, e1, e2, e3⟩ := b_sdiv z r2 r9 hr
    have hw : w2n (n2w n : word α) = n := b_w2n (by omega)
    have h0 : (n2w (n + 1) : word α) ≠ n2w 0 := b_ne hn (by omega) (by omega)
    have h1 : HOL.EL n (vs ++ [z] ++ zs3) = z := b_EL (ys := zs3) (by simp) hv.symm
    have h2 : HOL.LUPDATE q n (vs ++ [z] ++ zs3) = vs ++ q :: zs3 := b_LUP (x := z) (by simp) hv.symm
    obtain ⟨r, qs, k1, k2, k3, k4⟩ := b_simple_div1 r9 n vs (q :: zs3) (l - 1) r1 hv (by omega) (by omega) e2
    refine ⟨r, qs ++ [q], by simp [k1], k2, ?_, b_step' (f := mc_simple_div1_step)
      (x' := (l - 1, r1, r9, n2w n, vs ++ q :: zs3)) ?_ ?_ ?_⟩
    · rw [b_val_snoc, b_val_snoc, k1, hv, Nat.pow_succ]; exact b_ar_div e3 k3
    · simp only [mc_simple_div1_step, if_neg h0, b_sub, hw, h1, e1, h2]
    · simp only [mc_simple_div1_step, if_neg h0, b_sub, hw, h1, List.length_append, List.length_cons, hv]
      exact ⟨⟨by omega, p⟩, by omega⟩
    · rw [show l - (n + 1) = l - 1 - n by omega]
      simp only [List.append_assoc, List.singleton_append]
      exact k4

/-! the normalising factor -/

theorem b_msb (w : word α) : word_lt w (n2w 0) ↔ dimword α ≤ 2 * w2n w := by
  have hp := _root_.Aux.dimindex_pos α
  have hD : dimword α = 2 * 2 ^ (dimindex α - 1) := by
    rw [← Nat.pow_succ']; show 2 ^ _ = 2 ^ _; congr 1; omega
  have key : ∀ x : word α, word_msb x ↔ dimword α ≤ 2 * w2n x := by
    intro x
    unfold word_msb fcp_index
    rw [if_pos (by omega), ← BitVec.msb_eq_getLsbD_last, BitVec.msb_eq_decide, decide_eq_true_iff, hD]
    exact ⟨fun h => Nat.mul_le_mul_left 2 h, fun h => Nat.le_of_mul_le_mul_left h (by omega)⟩
  have h0 : w2n (n2w 0 : word α) = 0 := b_w2n (by have := b_D (α := α); omega)
  have h1 : ¬ word_msb (n2w 0 : word α) := by
    rw [key, h0]; have := b_D (α := α); omega
  unfold word_lt
  by_cases h : word_msb w
  · rw [if_neg (fun e : word_msb w = word_msb (n2w 0 : word α) => h1 (e.mp h))]
    exact ⟨fun _ => (key w).1 h, fun _ => h⟩
  · rw [if_pos (by rw [eq_iff_iff]; exact ⟨fun x => absurd x h, fun x => absurd x h1⟩), h0]
    exact ⟨fun x => absurd x (by omega), fun x => absurd ((key w).2 x) h⟩

theorem b_calc_d (v : Nat) (hv : v ≠ 0) : ∀ (k l j : Nat) (a d : word α), dimword α ≤ 2 * (w2n a * 2 ^ k) →
    w2n d = 2 ^ j → w2n a = w2n d * v → k ≤ l →
    ∃ l' d', l ≤ l' + k ∧ w2n d' ≠ 0 ∧ w2n d' * (v + 1) ≤ dimword α ∧
      (mc_calc_d (l, a, d) = (l', d') ∧ mc_calc_d_pre (l, a, d)) := by
  have stop : ∀ (l j : Nat) (a d : word α), word_lt a (n2w 0) → w2n d = 2 ^ j → w2n a = w2n d * v →
      w2n d ≠ 0 ∧ w2n d * (v + 1) ≤ dimword α ∧ (mc_calc_d (l, a, d) = (l, d) ∧ mc_calc_d_pre (l, a, d)) := by
    intro l j a d h hd ha
    have ha' := b_lt a
    have hpos : 0 < 2 ^ j := Nat.pow_pos (by omega)
    refine ⟨by omega, ?_, b_done' (f := mc_calc_d_step) (by simp only [mc_calc_d_step, if_pos h]) (by simp only [mc_calc_d_step, if_pos h])⟩
    rw [ha, hd] at ha'
    rw [hd]
    have hj : j ≤ dimindex α := by
      rcases Nat.lt_or_ge (dimindex α) j with h1 | h1
      · have h2 : dimword α ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) (by omega)
        have h3 : 2 ^ j * 1 ≤ 2 ^ j * v := Nat.mul_le_mul_left _ (by omega)
        omega
      · exact h1
    have e : dimword α = 2 ^ j * 2 ^ (dimindex α - j) := by
      rw [← Nat.pow_add]; show 2 ^ _ = 2 ^ _; congr 1; omega
    rw [e] at ha' ⊢
    exact Nat.mul_le_mul_left _ (Nat.lt_of_mul_lt_mul_left ha')
  intro k
  induction k with
  | zero =>
    intro l j a d h hd ha hl
    obtain ⟨h1, h2, h3⟩ := stop l j a d ((b_msb a).2 (by simpa using h)) hd ha
    exact ⟨l, d, by omega, h1, h2, h3⟩
  | succ k ih =>
    intro l j a d h hd ha hl
    by_cases hs : word_lt a (n2w 0)
    · obtain ⟨h1, h2, h3⟩ := stop l j a d hs hd ha
      exact ⟨l, d, by omega, h1, h2, h3⟩
    · have h2a : 2 * w2n a < dimword α := Nat.lt_of_not_le (fun h => hs ((b_msb a).2 h))
      have h2d : 2 * w2n d < dimword α := by
        have : w2n d * 1 ≤ w2n d * v := Nat.mul_le_mul_left _ (by omega)
        omega
      have ea : w2n (a + a) = 2 * w2n a := by
        show (a + a).toNat = _
        rw [BitVec.toNat_add]
        show (w2n a + w2n a) % dimword α = _
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      have ed : w2n (d + d) = 2 * w2n d := by
        show (d + d).toNat = _
        rw [BitVec.toNat_add]
        show (w2n d + w2n d) % dimword α = _
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      obtain ⟨l', d', g1, g2, g3, g4⟩ := ih (l - 1) (j + 1) (a + a) (d + d) (by rw [ea]; rw [Nat.pow_succ] at h; grind)
        (by rw [ed, hd, Nat.pow_succ]; omega) (by rw [ea, ed, ha, Nat.mul_assoc]) (by omega)
      refine ⟨l', d', by omega, g2, g3, b_step' (f := mc_calc_d_step) (x' := (l - 1, a + a, d + d)) ?_ ?_ g4⟩
      · simp only [mc_calc_d_step, if_neg hs]
      · simp only [mc_calc_d_step, if_neg hs]; omega

/-! multiplying by the normalising factor -/

theorem b_mul_single (x : word α) : ∀ (n : Nat) (ys1 ys2 zs1 zs2 zs3 : List (word α)) (z0 : word α) (l : Nat) (k : word α),
    ys2.length = n → zs2.length = n → ys1.length + n + 1 < dimword α → zs1.length + n + 1 < dimword α → n ≤ l →
    ∃ (r1' : word α) (rs : List (word α)), rs.length = n + 1 ∧
      b_val rs = w2n x * b_val ys2 + w2n k ∧
      (mc_mul_by_single (l, k, x, n2w (ys1.length + n), n2w zs1.length, n2w ys1.length, ys1 ++ ys2, zs1 ++ zs2 ++ z0 :: zs3) =
        (l - n, r1', x, n2w (ys1.length + n), n2w (zs1.length + n + 1), ys1 ++ ys2, zs1 ++ rs ++ zs3) ∧
      mc_mul_by_single_pre (l, k, x, n2w (ys1.length + n), n2w zs1.length, n2w ys1.length, ys1 ++ ys2, zs1 ++ zs2 ++ z0 :: zs3))
  | 0, ys1, ys2, zs1, zs2, zs3, z0, l, k, hy, hz, hD1, hD2, hl => by
    obtain rfl := List.length_eq_zero_iff.1 hy
    obtain rfl := List.length_eq_zero_iff.1 hz
    have hw : w2n (n2w zs1.length : word α) = zs1.length := b_w2n (by omega)
    have h3 : HOL.LUPDATE k zs1.length (zs1 ++ [] ++ z0 :: zs3) = zs1 ++ [k] ++ zs3 := by
      rw [b_LUP (xs := zs1) (x := z0) (ys := zs3) (by simp) rfl]; simp
    refine ⟨k, [k], rfl, by simp [b_val], b_done' ?_ ?_⟩
    · simp only [Nat.add_zero, ↓reduceIte, hw, h3, b_add, Nat.sub_zero]
    · simp only [Nat.add_zero, ↓reduceIte, hw]
      simp
  | n + 1, ys1, ys2, zs1, zs2, zs3, z0, l, k, hy, hz, hD1, hD2, hl => by
    obtain ⟨y, ys2, rfl, hy'⟩ := b_cons hy
    obtain ⟨z, zs2, rfl, hz'⟩ := b_cons hz
    obtain ⟨lo, hi, e1, e2⟩ := b_smuladd x k y (n2w 0)
    have hw0 : w2n (n2w 0 : word α) = 0 := b_w2n (by omega)
    have h0 : (n2w (ys1.length + (n + 1)) : word α) ≠ n2w ys1.length := b_ne (by omega) (by omega) (by omega)
    have hw : w2n (n2w zs1.length : word α) = zs1.length := b_w2n (by omega)
    have hw' : w2n (n2w ys1.length : word α) = ys1.length := b_w2n (by omega)
    have h2 : HOL.EL ys1.length (ys1 ++ y :: ys2) = y := b_EL (xs := ys1) (ys := ys2) (by simp) rfl
    have h3 : HOL.LUPDATE lo zs1.length (zs1 ++ z :: zs2 ++ z0 :: zs3) = zs1 ++ lo :: (zs2 ++ z0 :: zs3) :=
      b_LUP (x := z) (by simp) rfl
    obtain ⟨r1', rs, k1, k2, k3⟩ := b_mul_single x n (ys1 ++ [y]) ys2 (zs1 ++ [lo]) zs2 zs3 z0 (l - 1) hi hy' hz'
      (by simp; omega) (by simp; omega) (by omega)
    refine ⟨r1', lo :: rs, by simp [k1], ?_, b_step' (x' := (l - 1, hi, x, n2w ((ys1 ++ [y]).length + n), n2w (zs1 ++ [lo]).length,
      n2w (ys1 ++ [y]).length, ys1 ++ [y] ++ ys2, zs1 ++ [lo] ++ zs2 ++ z0 :: zs3)) ?_ ?_ ?_⟩
    · simp only [b_val]; rw [k2]; grind
    · simp only [↓reduceIte, h0, hw, hw', h2, e1, h3, b_add]
      simp only [List.length_append, List.length_singleton, List.append_assoc, List.cons_append, List.nil_append,
        show ys1.length + (n + 1) = ys1.length + 1 + n by omega]
    · simp only [↓reduceIte, h0, hw, hw', h2, e1, List.length_append, List.length_cons]
      exact ⟨⟨⟨by omega, trivial⟩, by omega⟩, by omega⟩
    · simp only [List.length_append, List.length_singleton, List.append_assoc, List.singleton_append] at k3
      simp only [List.length_append, List.length_singleton, List.append_assoc, List.cons_append]
      rw [show l - (n + 1) = l - 1 - n by omega, show zs1.length + (n + 1) + 1 = zs1.length + 1 + n + 1 by omega,
        show ys1.length + (n + 1) = ys1.length + 1 + n by omega]
      exact k3

theorem b_top_two (x : word α) : ∀ (n : Nat) (ys1 ys2 ps qs : List (word α)) (l : Nat) (r0 r1 r3 : word α),
    ys2.length = n → ps.length = ys1.length → ys1.length + n < dimword α → n ≤ l →
    n2w 0 :: n2w 0 :: ps = qs ++ [r3, r0] →
    b_val ps + dimword α ^ ys1.length * w2n r1 = w2n x * b_val ys1 →
    ∃ (r0' r1' r3' : word α) (ps' qs' : List (word α)), ps'.length = ys1.length + n ∧ n2w 0 :: n2w 0 :: ps' = qs' ++ [r3', r0'] ∧
      b_val ps' + dimword α ^ (ys1.length + n) * w2n r1' = w2n x * b_val (ys1 ++ ys2) ∧
      (mc_top_two (l, r0, r1, r3, x, n2w (ys1.length + n), n2w ys1.length, ys1 ++ ys2) =
        (l - n, r0', r3', x, n2w (ys1.length + n), n2w (ys1.length + n), ys1 ++ ys2) ∧
       mc_top_two_pre (l, r0, r1, r3, x, n2w (ys1.length + n), n2w ys1.length, ys1 ++ ys2))
  | 0, ys1, ys2, ps, qs, l, r0, r1, r3, hy, hp, hD, hl, h1, h2 => by
    obtain rfl := List.length_eq_zero_iff.1 hy
    refine ⟨r0, r1, r3, ps, qs, hp, h1, by simpa using h2, b_done' ?_ ?_⟩
    · simp only [Nat.add_zero, ↓reduceIte, Nat.sub_zero]
    · simp only [Nat.add_zero, ↓reduceIte]
  | n + 1, ys1, ys2, ps, qs, l, r0, r1, r3, hy, hp, hD, hl, h1, h2 => by
    obtain ⟨y, ys2, rfl, hy'⟩ := b_cons hy
    obtain ⟨lo, hi, e1, e2⟩ := b_smul x r1 y
    have h0 : (n2w (ys1.length + (n + 1)) : word α) ≠ n2w ys1.length := b_ne (by omega) (by omega) (by omega)
    have hw' : w2n (n2w ys1.length : word α) = ys1.length := b_w2n (by omega)
    have h3 : HOL.EL ys1.length (ys1 ++ y :: ys2) = y := b_EL (xs := ys1) (ys := ys2) (by simp) rfl
    obtain ⟨r0', r1', r3', ps', qs', k1, k2, k3, k4⟩ := b_top_two x n (ys1 ++ [y]) ys2 (ps ++ [lo]) (qs ++ [r3]) (l - 1) lo hi r0 hy'
      (by simp [hp]) (by simp; omega) (by omega)
      (by rw [← List.cons_append, ← List.cons_append, h1]; simp)
      (by rw [b_val_snoc, b_val_snoc, hp, List.length_append, List.length_singleton, Nat.pow_succ]; grind)
    simp only [List.length_append, List.length_singleton, List.append_assoc, List.singleton_append] at k1 k3 k4
    rw [show ys1.length + 1 + n = ys1.length + (n + 1) by omega, show l - 1 - n = l - (n + 1) by omega] at k4
    rw [show ys1.length + 1 + n = ys1.length + (n + 1) by omega] at k1 k3
    refine ⟨r0', r1', r3', ps', qs', k1, k2, k3, b_step' ?_ ?_ k4⟩
    · simp only [↓reduceIte, h0, hw', h3, e1, b_add]
    · simp only [↓reduceIte, h0, hw', h3, List.length_append, List.length_cons]
      exact ⟨⟨by omega, trivial⟩, by omega⟩

end
end Aux.M12PartD
