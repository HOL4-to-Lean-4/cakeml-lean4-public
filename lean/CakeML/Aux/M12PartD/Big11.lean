import CakeML.Aux.M12PartD.Big10

/-! Functional correctness of the `mc_multiword` routines: long division with normalisation. -/

open Classical
noncomputable section
namespace Aux.M12PartD
open HOL mc_multiword

section
variable {α : Type}

theorem b_div2 (d : word α) (hd : w2n d ≠ 0) (n m e : Nat) (he : e = 0 ∨ e = 1) (xs ys Bf Qf rest : List (word α)) (l : Nat)
    (hB : Bf.length = n) (hn : n ≠ 0) (hQ : Qf.length = m) (hD : n + m + rest.length + 1 < dimword α) (hl : 2 * n + m + 3 ≤ l) :
    ∃ l' R rest', l ≤ l' + (2 * n + m + 3) ∧ (R ++ rest').length = n + m + rest.length ∧ (e = 0 → R = Qf) ∧
      (e = 1 → R.length = n ∧ b_val R = b_val Bf / w2n d) ∧
      (mc_div2 (l, d, n2w m, n2w n, n2w n, n2w e, xs, ys, Bf ++ Qf ++ rest) =
        (l', n2w R.length, n2w e, n2w (n2mw (b_val Bf / w2n d) : List (word α)).length, xs, ys, R ++ rest') ∧
       mc_div2_pre (l, d, n2w m, n2w n, n2w n, n2w e, xs, ys, Bf ++ Qf ++ rest)) := by
  rcases he with rfl | rfl
  · obtain ⟨l', junk, h1, h2, h3⟩ := b_div2_0 d hd n m xs ys Bf Qf rest l hB hn hQ hD hl
    refine ⟨l', Qf, junk, h1, by simp; omega, fun _ => rfl, fun h => absurd h (by omega), ?_⟩
    rw [hQ]; exact h3
  · obtain ⟨l', qs, h1, h2, h3, h4⟩ := b_div2_1 d hd n m xs ys Bf Qf rest l hB (by omega) (by omega)
    refine ⟨l', qs, Qf ++ rest, by omega, by simp; omega, fun h => absurd h (by omega), fun _ => ⟨h2, h3⟩, ?_⟩
    rw [h2]; exact h4

/-- bounds for the normalised divisor -/
theorem b_norm {D P d y v V : Nat} (hd : d ≠ 0) (hy : y ≠ 0) (h : d * (y + 1) ≤ D) (hv : v < P) (hV : V = d * (v + P * y)) :
    V < P * D ∧ P ≤ V := by
  have h1 : d * (v + P * y) + 1 ≤ d * (P * (y + 1)) := by
    have : d * (v + P * y + 1) ≤ d * (P * (y + 1)) := Nat.mul_le_mul_left _ (by rw [Nat.mul_add]; omega)
    rw [Nat.mul_add] at this; omega
  have h2 : P * (d * (y + 1)) ≤ P * D := Nat.mul_le_mul_left _ h
  have h3 : d * (P * (y + 1)) = P * (d * (y + 1)) := by grind
  have h4 : 1 * (P * 1) ≤ d * (P * y) := Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ (by omega))
  rw [Nat.mul_add] at hV h1
  omega

set_option maxHeartbeats 1000000 in
theorem b_div3 (d : word α) (hd : w2n d ≠ 0) (e K : Nat) (he : e = 0 ∨ e = 1) (X Y0 zs : List (word α)) (y : word α) (l : Nat)
    (hY : Y0.length = K + 1) (hy : w2n y ≠ 0) (hdy : w2n d * (w2n y + 1) ≤ dimword α) (hXY : K + 2 ≤ X.length)
    (hz : X.length + (K + 2) < zs.length) (hD : zs.length + 1 < dimword α)
    (hl : X.length + 3 * (K + 2) + 6 + (X.length - (K + 2) + 2) + (X.length - (K + 2) + 2) * (dimword α + 2 * (K + 2) + 4) ≤ l) :
    ∃ l' R rest, l ≤ l' + (X.length + 3 * (K + 2) + 6 + (X.length - (K + 2) + 2) + (X.length - (K + 2) + 2) * (dimword α + 2 * (K + 2) + 4)) ∧
      (R ++ rest).length = zs.length ∧ b_val R = (if e = 0 then b_val X / b_val (Y0 ++ [y]) else b_val X % b_val (Y0 ++ [y])) ∧
      (e = 1 → R.length = K + 2) ∧
      (mc_div3 (l, d, n2w (K + 2), n2w X.length, n2w e, n2w X.length, X, Y0 ++ [y], zs) =
        (l', n2w R.length, n2w e, n2w (n2mw (b_val X % b_val (Y0 ++ [y])) : List (word α)).length, X, Y0 ++ [y], R ++ rest) ∧
       mc_div3_pre (l, d, n2w (K + 2), n2w X.length, n2w e, n2w X.length, X, Y0 ++ [y], zs)) := by
  have hw0 : w2n (n2w 0 : word α) = 0 := b_w2n (by omega)
  have hDD := b_D (α := α)
  have hYl : (Y0 ++ [y]).length = K + 2 := by simp [hY]
  obtain ⟨j, hj⟩ : ∃ j, j = X.length - (K + 2) + 2 := ⟨_, rfl⟩
  rw [← hj] at hl ⊢
  -- the scaled dividend
  obtain ⟨zs2, zs2', zs3', rfl, hz2, hz2'⟩ := b_split zs X.length 2 (by omega)
  obtain ⟨z0, us, rfl, hus⟩ := b_cons (n := 1) hz2'
  obtain ⟨z1, us, rfl, hus'⟩ := b_cons (n := 0) hus
  obtain rfl := List.length_eq_zero_iff.1 hus'
  simp only [List.length_append, List.length_cons, List.length_nil] at hz hD
  obtain ⟨r1', rs, m1, m2, m3⟩ := b_mul_single d X.length [] X [] zs2 (z1 :: zs3') z0 (l - 1) (n2w 0) rfl hz2
    (by simp; omega) (by simp; omega) (by omega)
  simp only [List.length_nil, List.nil_append, Nat.zero_add] at m3
  rw [hw0, Nat.add_zero] at m2
  -- the leading digits of the scaled divisor
  obtain ⟨V, hVe⟩ : ∃ V, V = w2n d * b_val (Y0 ++ [y]) := ⟨_, rfl⟩
  have hY0 := b_val_lt Y0
  rw [hY] at hY0
  obtain ⟨hV1, hV2⟩ := b_norm (V := V) hd hy hdy hY0 (by rw [hVe, b_val_snoc, hY])
  obtain ⟨r0', r1'', r3', ps', qs', t1, t2, t3, t4⟩ := b_top_two d (K + 2) [] (Y0 ++ [y]) [] [] (l - 1 - X.length - 1) (n2w 0) (n2w 0) (n2w 0)
    hYl rfl (by simp; omega) (by omega) rfl (by simp [b_val, hw0])
  simp only [List.length_nil, List.nil_append, Nat.zero_add] at t1 t3 t4
  rw [← hVe] at t3
  have hr1 : w2n r1'' = 0 := by
    rcases Nat.eq_zero_or_pos (w2n r1'') with h | h
    · exact h
    · exfalso
      have : dimword α ^ (K + 2) * 1 ≤ dimword α ^ (K + 2) * w2n r1'' := Nat.mul_le_mul_left _ h
      rw [show dimword α ^ (K + 2) = dimword α ^ (K + 1) * dimword α from Nat.pow_succ _ _] at this t3
      omega
  rw [hr1, Nat.mul_zero, Nat.add_zero] at t3
  obtain ⟨S1, u1, rfl, hS1⟩ := b_snoc (n := K + 1) t1
  obtain ⟨S, u0, rfl, hS⟩ := b_snoc (n := K) hS1
  have hu : u0 = r3' ∧ u1 = r0' := by
    have h : (n2w 0 :: n2w 0 :: S) ++ [u0, u1] = qs' ++ [r3', r0'] := by rw [← t2]; simp
    have := (List.append_inj' h rfl).2
    simpa using this
  obtain ⟨rfl, rfl⟩ := hu
  have hVt : V = b_val S + dimword α ^ K * (w2n u0 + dimword α * w2n u1) := by
    rw [← t3, b_val_snoc, b_val_snoc, hS1, hS, Nat.pow_succ]; grind
  have hSl := b_val_lt S
  rw [hS] at hSl
  have ht : dimword α ≤ w2n u0 + dimword α * w2n u1 := by
    rcases Nat.lt_or_ge (w2n u0 + dimword α * w2n u1) (dimword α) with h | h
    · exfalso
      have h1 : dimword α ^ K * (w2n u0 + dimword α * w2n u1 + 1) ≤ dimword α ^ K * dimword α := Nat.mul_le_mul_left _ h
      rw [Nat.mul_add] at h1
      rw [show dimword α ^ (K + 1) = dimword α ^ K * dimword α from Nat.pow_succ _ _] at hV2
      omega
    · exact h
  -- the loop
  obtain ⟨A, B0, C, hAB, hA, hB0⟩ := b_split rs j (K + 1) (by omega)
  have hC : C = [] := by
    apply List.length_eq_zero_iff.1
    have := congrArg List.length hAB
    simp only [List.length_append] at this
    omega
  subst hC
  rw [List.append_nil] at hAB
  have hB0v : b_val (B0 ++ [n2w 0]) < V := by
    have := b_val_lt B0
    rw [b_val_snoc, hw0]
    rw [hB0] at this
    omega
  obtain ⟨l1, r11', Bf, Qf, k1, k2, k3, k4, k5, k6⟩ := b_div_loop d u0 u1 (Y0 ++ [y]) K V (b_val S) hYl hVe (by rw [hYl]; rw [show dimword α ^ (K + 2) = dimword α ^ (K + 1) * dimword α from Nat.pow_succ _ _]; exact hV1) hVt hSl ht j A (B0 ++ [n2w 0]) zs3'
    (l - 1 - X.length - 1 - (K + 2) - 1) (n2w (K + 2)) hA (by rw [hYl]; simp [hB0]) hB0v (by omega) (by rw [hYl]; omega)
  have k5' : w2n d * b_val X = b_val Qf * V + b_val Bf := by
    rw [← k5, ← List.append_assoc, ← hAB, b_val_snoc, hw0, m2]; omega
  rw [hYl] at k1 k3 k6
  have hVpos : 0 < V := by omega
  have hq : b_val Qf = b_val X / b_val (Y0 ++ [y]) := by
    rw [← Nat.mul_div_mul_left (b_val X) (b_val (Y0 ++ [y])) (Nat.pos_of_ne_zero hd), ← hVe, k5', Nat.mul_comm, Nat.mul_add_div hVpos, Nat.div_eq_of_lt k4,
      Nat.add_zero]
  have hr : b_val Bf / w2n d = b_val X % b_val (Y0 ++ [y]) := by
    have h1 : b_val Bf = w2n d * (b_val X % b_val (Y0 ++ [y])) := by
      rw [← Nat.mul_mod_mul_left, ← hVe, k5', Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt k4]
    rw [h1, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hd)]
  obtain ⟨l', R, rest', p1, p2, p3, p4, p5⟩ := b_div2 d hd (K + 2) j e he X (Y0 ++ [y]) Bf Qf zs3' l1 k3 (by omega) k2 (by omega) (by omega)
  rw [hr] at p4 p5
  replace k6 : mc_div_loop _ = _ ∧ mc_div_loop_pre _ := k6
  refine ⟨l', R, rest', by omega, by rw [p2]; simp only [List.length_append, List.length_cons, List.length_nil]; omega, ?_, fun h => (p4 h).1, b_done' ?_ ?_⟩
  · rcases he with rfl | rfl
    · rw [if_pos rfl, p3 rfl]; exact hq
    · rw [if_neg (by omega)]; exact (p4 rfl).2
  all_goals
    have w1 : w2n (n2w (X.length + 1) : word α) = X.length + 1 := b_w2n (by omega)
    have i1 : (n2w X.length : word α) - n2w (K + 2) = n2w (X.length - (K + 2)) := b_sub' (by omega)
    have x1 : HOL.LUPDATE (n2w 0) (X.length + 1) (rs ++ z1 :: zs3') = A ++ (B0 ++ [n2w 0]) ++ zs3' := by
      rw [b_LUP (xs := rs) (x := z1) (ys := zs3') rfl m1.symm, hAB]; simp
    have hzz : zs2 ++ [z0, z1] ++ zs3' = zs2 ++ z0 :: z1 :: zs3' := by simp
    rw [hzz]
  · simp only [m3.1, w1, x1, t4.1, i1, b_add, ← hj, k6.1, p5.1]
  · simp only [m3.1, w1, x1, t4.1, i1, b_add, ← hj, k6.1]
    exact ⟨⟨⟨⟨⟨m3.2, by omega⟩, by simp only [List.length_append, List.length_cons]; omega⟩, t4.2, by omega⟩, k6.2, by omega⟩, p5.2⟩

end
end Aux.M12PartD
