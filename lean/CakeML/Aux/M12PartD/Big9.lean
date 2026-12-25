import CakeML.Aux.M12PartD.Big8

/-! Functional correctness of the `mc_multiword` routines: long division. -/

open Classical
noncomputable section
namespace Aux.M12PartD
open HOL mc_multiword

section
variable {α : Type}

theorem b_ar_loop {a P W q V b qs bf : Nat} (h : W = q * V + b) (h' : a + P * b = qs * V + bf) :
    a + P * W = (qs + P * q) * V + bf := by
  subst h; grind

theorem b_div_loop (d v0 v1 : word α) (ys : List (word α)) (K V lv : Nat) (hys : ys.length = K + 2)
    (hVe : V = w2n d * b_val ys) (hV : V < dimword α ^ ys.length)
    (hVt : V = lv + dimword α ^ K * (w2n v0 + dimword α * w2n v1)) (hlv : lv < dimword α ^ K)
    (ht : dimword α ≤ w2n v0 + dimword α * w2n v1) :
    ∀ (j : Nat) (A B Q : List (word α)) (l : Nat) (r11 : word α), A.length = j → B.length = ys.length → b_val B < V →
      j + ys.length + 1 < dimword α → j * (dimword α + 2 * ys.length + 4) ≤ l →
      ∃ (l' : Nat) (r11' : word α) (Bf Qf : List (word α)), l ≤ l' + j * (dimword α + 2 * ys.length + 4) ∧ Qf.length = j ∧
        Bf.length = ys.length ∧ b_val Bf < V ∧ b_val (A ++ B) = b_val Qf * V + b_val Bf ∧
        b_Run mc_div_loop_step (l, d, n2w ys.length, n2w j, r11, v1, v0, ys, A ++ B ++ Q)
          (l', d, n2w ys.length, n2w 0, r11', v1, v0, ys, Bf ++ Qf ++ Q)
  | 0, A, B, Q, l, r11, hA, hB, hBV, hD, hl => by
    obtain rfl := List.length_eq_zero_iff.1 hA
    refine ⟨l, r11, B, [], by omega, rfl, hB, hBV, by simp [b_val], b_done' ?_ ?_⟩
    · simp only [mc_div_loop_step, ↓reduceIte, List.nil_append, List.append_nil]
    · simp only [mc_div_loop_step, ↓reduceIte]
  | j + 1, A, B, Q, l, r11, hA, hB, hBV, hD, hl => by
    obtain ⟨A, a, rfl, hA'⟩ := b_snoc hA
    obtain ⟨S2, u2, e2, hS2⟩ := b_snoc (n := K + 2) (ws := a :: B) (by simp; omega)
    obtain ⟨S1, u1, rfl, hS1⟩ := b_snoc (n := K + 1) (ws := S2) hS2
    obtain ⟨S, u0, rfl, hS⟩ := b_snoc (n := K) (ws := S1) hS1
    have hZ : A ++ [a] ++ B ++ Q = A ++ (S ++ [u0] ++ [u1]) ++ u2 :: Q := by
      rw [show A ++ [a] ++ B ++ Q = A ++ (a :: B) ++ Q by simp, e2]; simp
    have hW : b_val (S ++ [u0] ++ [u1] ++ [u2]) = b_val S + dimword α ^ K * (w2n u0 + dimword α * (w2n u1 + dimword α * w2n u2)) := by
      rw [b_val_snoc, b_val_snoc, b_val_snoc, hS2, hS1, hS, Nat.pow_succ, Nat.pow_succ]; grind
    have hWV : b_val (S ++ [u0] ++ [u1] ++ [u2]) < dimword α * V := by
      rw [← e2]
      have h1 := b_lt a
      have h2 : dimword α * (b_val B + 1) ≤ dimword α * V := Nat.mul_le_mul_left _ hBV
      rw [Nat.mul_add] at h2
      simp only [b_val]; omega
    have hlo : b_val S < dimword α ^ K := by have := b_val_lt S; rwa [hS] at this
    have hl' : j * (dimword α + 2 * ys.length + 4) + (dimword α + 2 * ys.length + 4) ≤ l := by
      rw [Nat.add_mul] at hl; omega
    obtain ⟨l1, q, g1, g2, g3, g4, g5⟩ := b_div_guess v0 v1 u0 u1 u2 _ _ l rfl rfl (by omega)
    obtain ⟨q', a1, a2, a3⟩ := b_div_adjust d q u2 ys A (S ++ [u0] ++ [u1]) Q l1 (by rw [hS2, hys]) (by omega) (by omega)
      (by rw [← hVe]; exact hV)
    rw [← hVe] at a1
    obtain ⟨q2, c1, c2, c3⟩ := b_knuth hVt hlv hW hlo ht (b_lt q) g2 g3 hWV
    rw [← c1] at a1
    subst a1
    obtain ⟨B', w, s1, s2, s3, s4⟩ := b_div_sub d q' u2 ys A (S ++ [u0] ++ [u1]) Q (l1 - 1 - ys.length - 1) V (by rw [hS2, hys])
      (by omega) (by omega) hVe hV c2 c3
    rw [hA'] at a2 a3 s3 s4
    replace s3 : mc_div_sub_loop _ = _ := s3
    obtain ⟨l', r11', Bf, Qf, k1, k2, k3, k4, k5, k6⟩ := b_div_loop d v0 v1 ys K V lv hys hVe hV hVt hlv ht j A B' (q' :: Q)
      (l1 - 1 - ys.length - 1 - ys.length - 1) (n2w ys.length) hA' s1 (by omega) (by omega) (by omega)
    refine ⟨l', r11', Bf, Qf ++ [q'], ?_, by simp [k2], k3, k4, ?_, ?_⟩
    · rw [Nat.add_mul]; omega
    · rw [show A ++ [a] ++ B = A ++ (a :: B) by simp, b_val_append, b_val_snoc, e2, hA', k2]
      rw [b_val_append, hA'] at k5
      exact b_ar_loop s2 k5
    · rw [hZ]
      have h0 : (n2w (j + 1) : word α) ≠ n2w 0 := b_ne (by omega) (by omega) (by omega)
      have i1 : (n2w (j + 1 + ys.length) : word α) - n2w 1 = n2w (j + K + 2) := b_sub' (by omega)
      have i2 : (n2w (j + K + 2) : word α) - n2w 1 = n2w (j + K + 1) := b_sub' (by omega)
      have i3 : (n2w (j + K + 1) : word α) - n2w 1 = n2w (j + K) := b_sub' (by omega)
      have i4 : (n2w (j + 1) : word α) - n2w 1 = n2w j := b_sub' (by omega)
      have i5 : (n2w (j + ys.length + 1) : word α) - n2w ys.length = n2w (j + 1) := b_sub' (by omega)
      have i6 : (n2w (j + ys.length + 1) : word α) - n2w 1 = n2w (j + ys.length) := b_sub' (by omega)
      have i7 : (n2w (j + ys.length) : word α) - n2w ys.length = n2w j := b_sub' (by omega)
      have w1 : w2n (n2w (j + K + 2) : word α) = j + K + 2 := b_w2n (by omega)
      have w2 : w2n (n2w (j + K + 1) : word α) = j + K + 1 := b_w2n (by omega)
      have w3 : w2n (n2w (j + K) : word α) = j + K := b_w2n (by omega)
      have w4 : w2n (n2w (j + ys.length) : word α) = j + ys.length := b_w2n (by omega)
      have x1 : HOL.EL (j + K + 2) (A ++ (S ++ [u0] ++ [u1]) ++ u2 :: Q) = u2 :=
        b_EL (xs := A ++ (S ++ [u0] ++ [u1])) (ys := Q) rfl (by simp; omega)
      have x2 : HOL.EL (j + K + 1) (A ++ (S ++ [u0] ++ [u1]) ++ u2 :: Q) = u1 :=
        b_EL (xs := A ++ (S ++ [u0])) (ys := u2 :: Q) (by simp) (by simp; omega)
      have x3 : HOL.EL (j + K) (A ++ (S ++ [u0] ++ [u1]) ++ u2 :: Q) = u0 :=
        b_EL (xs := A ++ S) (ys := u1 :: u2 :: Q) (by simp) (by simp; omega)
      have x4 : HOL.LUPDATE q' (j + ys.length) (A ++ B' ++ w :: Q) = A ++ B' ++ q' :: Q :=
        b_LUP (x := w) rfl (by simp; omega)
      rw [show Bf ++ (Qf ++ [q']) ++ Q = Bf ++ Qf ++ q' :: Q by simp]
      refine b_step' ?_ ?_ k6
      · simp only [mc_div_loop_step, ↓reduceIte, h0, b_add, i1, i2, i3, i4, i5, i6, i7, w1, w2, w3, w4, x1, x2, x3, g4, a2, s3, x4]
      · simp only [mc_div_loop_step, ↓reduceIte, h0, b_add, i1, i2, i3, i4, i5, i6, i7, w1, w2, w3, w4, x1, x2, x3, g4, a2, s3]
        refine ⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, g5⟩, a3⟩, s4, ?_⟩, ?_⟩, ?_⟩
        all_goals first | omega | (simp only [List.length_append, List.length_cons, List.length_nil]; omega)

end
end Aux.M12PartD
