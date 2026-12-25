import CakeML.Aux.M12PartD.Big2

/-! Functional correctness of the `mc_multiword` routines: addition and subtraction. -/

open Classical
noncomputable section
namespace Aux.M12PartD
open HOL mc_multiword

theorem b_ar_add {D P x y z c c1 c2 r u v : Nat} (h : z + D * c1 = x + y + c) (h' : r + P * c2 = u + v + c1) :
    (z + D * r) + P * D * c2 = (x + D * u) + (y + D * v) + c := by
  have : D * (r + P * c2) = D * (u + v + c1) := by rw [h']
  grind

theorem b_ar_sub {D P x y z c c1 c2 r u v : Nat} (h : z + D * c1 + y + 1 = x + D + c)
    (h' : r + P * c2 + v + 1 = u + P + c1) :
    (z + D * r) + P * D * c2 + (y + D * v) + 1 = (x + D * u) + P * D + c := by
  have : D * (r + P * c2 + v + 1) = D * (u + P + c1) := by rw [h']
  grind

theorem b_cons {β : Type} {ws : List β} {n : Nat} (h : ws.length = n + 1) :
    ∃ (w : β) (us : List β), ws = w :: us ∧ us.length = n := by
  cases ws with
  | nil => cases h
  | cons w us => exact ⟨w, us, rfl, by simpa using h⟩

section
variable {α : Type}

theorem b_0le : (n2w 0 : word α) ≠ n2w 0 → (n2w 0 : word α) = n2w 1 := fun h => absurd rfl h

theorem b_add1 : ∀ (n : Nat) (xs1 xs2 xs3 ys1 ys2 ys3 zs1 zs2 zs3 : List (word α)) (l c : Nat) (r8 r9 : word α),
    xs2.length = n → ys2.length = n → zs2.length = n → xs1.length = zs1.length → ys1.length = zs1.length →
    zs1.length + n + 1 < dimword α → c ≤ 1 → n ≤ l →
    ∃ (c' : Nat) (r8' r9' : word α) (rs : List (word α)), c' ≤ 1 ∧ rs.length = n ∧
      b_val rs + dimword α ^ n * c' = b_val xs2 + b_val ys2 + c ∧
      (mc_add_loop1 (l, n2w (n+1), n2w c, r8, r9, n2w zs1.length, xs1 ++ xs2 ++ xs3, ys1 ++ ys2 ++ ys3, zs1 ++ zs2 ++ zs3) =
        (l - n, n2w 0, n2w c', r8', r9', n2w (zs1.length + n), xs1 ++ xs2 ++ xs3, ys1 ++ ys2 ++ ys3, zs1 ++ rs ++ zs3) ∧
      mc_add_loop1_pre (l, n2w (n+1), n2w c, r8, r9, n2w zs1.length, xs1 ++ xs2 ++ xs3, ys1 ++ ys2 ++ ys3, zs1 ++ zs2 ++ zs3))
  | 0, xs1, xs2, xs3, ys1, ys2, ys3, zs1, zs2, zs3, l, c, r8, r9, hx, hy, hz, hx1, hy1, hD, hc, hl => by
    obtain rfl := List.length_eq_zero_iff.1 hx
    obtain rfl := List.length_eq_zero_iff.1 hy
    obtain rfl := List.length_eq_zero_iff.1 hz
    refine ⟨c, r8, r9, [], hc, rfl, by simp [b_val], b_done' (f := mc_add_loop1_step) ?_ ?_⟩
    · simp [mc_add_loop1_step]
    · simp [mc_add_loop1_step]
  | n + 1, xs1, xs2, xs3, ys1, ys2, ys3, zs1, zs2, zs3, l, c, r8, r9, hx, hy, hz, hx1, hy1, hD, hc, hl => by
    obtain ⟨x, xs2, rfl, hx'⟩ := b_cons hx
    replace hx := hx'
    obtain ⟨y, ys2, rfl, hy'⟩ := b_cons hy
    replace hy := hy'
    obtain ⟨z, zs2, rfl, hz'⟩ := b_cons hz
    replace hz := hz'
    obtain ⟨w, c1, c11, e1, e2⟩ := b_sadd x y hc
    have h0 : (n2w (n + 1 + 1) : word α) ≠ n2w 1 := b_ne (by omega) (by omega) (by omega)
    have hw : w2n (n2w zs1.length : word α) = zs1.length := b_w2n (by omega)
    have h1 : HOL.EL zs1.length (xs1 ++ x :: xs2 ++ xs3) = x := b_EL (xs := xs1) (ys := xs2 ++ xs3) (by simp) hx1.symm
    have h2 : HOL.EL zs1.length (ys1 ++ y :: ys2 ++ ys3) = y := b_EL (xs := ys1) (ys := ys2 ++ ys3) (by simp) hy1.symm
    have h3 : HOL.LUPDATE w zs1.length (zs1 ++ z :: zs2 ++ zs3) = zs1 ++ w :: (zs2 ++ zs3) :=
      b_LUP (x := z) (by simp) rfl
    obtain ⟨c', r8', r9', rs, k1, k2, k3, k4⟩ := b_add1 n (xs1 ++ [x]) xs2 xs3 (ys1 ++ [y]) ys2 ys3 (zs1 ++ [w]) zs2 zs3
      (l - 1) c1 w y hx hy hz (by simp [hx1]) (by simp [hy1]) (by simp; omega) c11 (by omega)
    refine ⟨c', r8', r9', w :: rs, k1, by simp [k2], ?_, b_step' (f := mc_add_loop1_step) (x' := (l - 1, n2w (n+1), n2w c1, w, y,
      n2w (zs1 ++ [w]).length, xs1 ++ [x] ++ xs2 ++ xs3, ys1 ++ [y] ++ ys2 ++ ys3, zs1 ++ [w] ++ zs2 ++ zs3)) ?_ ?_ ?_⟩
    · simp only [b_val, Nat.pow_succ]; exact b_ar_add e2 k3
    · simp only [mc_add_loop1_step, if_neg h0, b_sub, b_add, hw, h1, h2, e1, h3]
      simp
    · simp only [mc_add_loop1_step, if_neg h0, b_sub, b_add, hw, h1, h2, e1, h3, List.length_append, List.length_cons]
      exact ⟨⟨⟨⟨by omega, by omega⟩, b_carry hc⟩, by omega⟩, by omega⟩
    · simp only [List.length_append, List.length_singleton, List.append_assoc, List.singleton_append] at k4
      simp only [List.length_append, List.length_singleton, List.append_assoc, List.cons_append]
      rw [show l - (n + 1) = l - 1 - n by omega, show zs1.length + (n + 1) = zs1.length + 1 + n by omega]
      exact k4

theorem b_add2 : ∀ (n : Nat) (xs1 xs2 xs3 zs1 zs2 zs3 : List (word α)) (l c : Nat) (r8 : word α),
    xs2.length = n → zs2.length = n → xs1.length = zs1.length →
    zs1.length + n + 1 < dimword α → c ≤ 1 → n ≤ l →
    ∃ (c' : Nat) (r8' r9' : word α) (rs : List (word α)), c' ≤ 1 ∧ rs.length = n ∧
      b_val rs + dimword α ^ n * c' = b_val xs2 + c ∧
      (mc_add_loop2 (l, n2w (n+1), n2w c, r8, n2w 0, n2w zs1.length, xs1 ++ xs2 ++ xs3, zs1 ++ zs2 ++ zs3) =
        (l - n, n2w 0, n2w c', r8', r9', n2w (zs1.length + n), xs1 ++ xs2 ++ xs3, zs1 ++ rs ++ zs3) ∧
      mc_add_loop2_pre (l, n2w (n+1), n2w c, r8, n2w 0, n2w zs1.length, xs1 ++ xs2 ++ xs3, zs1 ++ zs2 ++ zs3))
  | 0, xs1, xs2, xs3, zs1, zs2, zs3, l, c, r8, hx, hz, hx1, hD, hc, hl => by
    obtain rfl := List.length_eq_zero_iff.1 hx
    obtain rfl := List.length_eq_zero_iff.1 hz
    refine ⟨c, r8, n2w 0, [], hc, rfl, by simp [b_val], b_done' (f := mc_add_loop2_step) ?_ ?_⟩
    · simp [mc_add_loop2_step]
    · simp [mc_add_loop2_step]
  | n + 1, xs1, xs2, xs3, zs1, zs2, zs3, l, c, r8, hx, hz, hx1, hD, hc, hl => by
    obtain ⟨x, xs2, rfl, hx'⟩ := b_cons hx
    replace hx := hx'
    obtain ⟨z, zs2, rfl, hz'⟩ := b_cons hz
    replace hz := hz'
    obtain ⟨w, c1, c11, e1, e2⟩ := b_sadd x (n2w 0) hc
    have h0 : (n2w (n + 1 + 1) : word α) ≠ n2w 1 := b_ne (by omega) (by omega) (by omega)
    have hw : w2n (n2w zs1.length : word α) = zs1.length := b_w2n (by omega)
    have hw0 : w2n (n2w 0 : word α) = 0 := b_w2n (by omega)
    have h1 : HOL.EL zs1.length (xs1 ++ x :: xs2 ++ xs3) = x := b_EL (xs := xs1) (ys := xs2 ++ xs3) (by simp) hx1.symm
    have h3 : HOL.LUPDATE w zs1.length (zs1 ++ z :: zs2 ++ zs3) = zs1 ++ w :: (zs2 ++ zs3) :=
      b_LUP (x := z) (by simp) rfl
    obtain ⟨c', r8', r9', rs, k1, k2, k3, k4⟩ := b_add2 n (xs1 ++ [x]) xs2 xs3 (zs1 ++ [w]) zs2 zs3
      (l - 1) c1 w hx hz (by simp [hx1]) (by simp; omega) c11 (by omega)
    refine ⟨c', r8', r9', w :: rs, k1, by simp [k2], ?_, b_step' (f := mc_add_loop2_step) (x' := (l - 1, n2w (n+1), n2w c1, w, n2w 0,
      n2w (zs1 ++ [w]).length, xs1 ++ [x] ++ xs2 ++ xs3, zs1 ++ [w] ++ zs2 ++ zs3)) ?_ ?_ ?_⟩
    · simp only [b_val, Nat.pow_succ]
      rw [hw0] at e2
      have := b_ar_add (y := 0) (v := 0) e2 k3
      omega
    · simp only [mc_add_loop2_step, if_neg h0, b_sub, b_add, hw, h1, e1, h3]
      simp
    · simp only [mc_add_loop2_step, if_neg h0, b_sub, b_add, hw, h1, e1, h3, List.length_append, List.length_cons]
      exact ⟨⟨⟨by omega, b_carry hc⟩, by omega⟩, by omega⟩
    · simp only [List.length_append, List.length_singleton, List.append_assoc, List.singleton_append] at k4
      simp only [List.length_append, List.length_singleton, List.append_assoc, List.cons_append]
      rw [show l - (n + 1) = l - 1 - n by omega, show zs1.length + (n + 1) = zs1.length + 1 + n by omega]
      exact k4

theorem b_sub1 : ∀ (n : Nat) (xs1 xs2 xs3 ys1 ys2 ys3 zs1 zs2 zs3 : List (word α)) (l c : Nat) (r8 r9 : word α),
    xs2.length = n → ys2.length = n → zs2.length = n → xs1.length = zs1.length → ys1.length = zs1.length →
    zs1.length + n + 1 < dimword α → c ≤ 1 → n ≤ l →
    ∃ (c' : Nat) (r8' r9' : word α) (rs : List (word α)), c' ≤ 1 ∧ rs.length = n ∧
      b_val rs + dimword α ^ n * c' + b_val ys2 + 1 = b_val xs2 + dimword α ^ n + c ∧
      (mc_sub_loop1 (l, n2w (n+1), n2w c, r8, r9, n2w zs1.length, xs1 ++ xs2 ++ xs3, ys1 ++ ys2 ++ ys3, zs1 ++ zs2 ++ zs3) =
        (l - n, n2w 0, n2w c', r8', r9', n2w (zs1.length + n), xs1 ++ xs2 ++ xs3, ys1 ++ ys2 ++ ys3, zs1 ++ rs ++ zs3) ∧
      mc_sub_loop1_pre (l, n2w (n+1), n2w c, r8, r9, n2w zs1.length, xs1 ++ xs2 ++ xs3, ys1 ++ ys2 ++ ys3, zs1 ++ zs2 ++ zs3))
  | 0, xs1, xs2, xs3, ys1, ys2, ys3, zs1, zs2, zs3, l, c, r8, r9, hx, hy, hz, hx1, hy1, hD, hc, hl => by
    obtain rfl := List.length_eq_zero_iff.1 hx
    obtain rfl := List.length_eq_zero_iff.1 hy
    obtain rfl := List.length_eq_zero_iff.1 hz
    refine ⟨c, r8, r9, [], hc, rfl, by simp [b_val]; omega, b_done' ?_ ?_⟩
    · simp
    · simp
  | n + 1, xs1, xs2, xs3, ys1, ys2, ys3, zs1, zs2, zs3, l, c, r8, r9, hx, hy, hz, hx1, hy1, hD, hc, hl => by
    obtain ⟨x, xs2, rfl, hx'⟩ := b_cons hx
    replace hx := hx'
    obtain ⟨y, ys2, rfl, hy'⟩ := b_cons hy
    replace hy := hy'
    obtain ⟨z, zs2, rfl, hz'⟩ := b_cons hz
    replace hz := hz'
    obtain ⟨w, c1, c11, e1, e2⟩ := b_ssub' x y hc
    have h0 : (n2w (n + 1 + 1) : word α) ≠ n2w 1 := b_ne (by omega) (by omega) (by omega)
    have hw : w2n (n2w zs1.length : word α) = zs1.length := b_w2n (by omega)
    have h1 : HOL.EL zs1.length (xs1 ++ x :: xs2 ++ xs3) = x := b_EL (xs := xs1) (ys := xs2 ++ xs3) (by simp) hx1.symm
    have h2 : HOL.EL zs1.length (ys1 ++ y :: ys2 ++ ys3) = y := b_EL (xs := ys1) (ys := ys2 ++ ys3) (by simp) hy1.symm
    have h3 : HOL.LUPDATE w zs1.length (zs1 ++ z :: zs2 ++ zs3) = zs1 ++ w :: (zs2 ++ zs3) :=
      b_LUP (x := z) (by simp) rfl
    obtain ⟨c', r8', r9', rs, k1, k2, k3, k4⟩ := b_sub1 n (xs1 ++ [x]) xs2 xs3 (ys1 ++ [y]) ys2 ys3 (zs1 ++ [w]) zs2 zs3
      (l - 1) c1 w y hx hy hz (by simp [hx1]) (by simp [hy1]) (by simp; omega) c11 (by omega)
    refine ⟨c', r8', r9', w :: rs, k1, by simp [k2], ?_, b_step' (x' := (l - 1, n2w (n+1), n2w c1, w, y,
      n2w (zs1 ++ [w]).length, xs1 ++ [x] ++ xs2 ++ xs3, ys1 ++ [y] ++ ys2 ++ ys3, zs1 ++ [w] ++ zs2 ++ zs3)) ?_ ?_ ?_⟩
    · simp only [b_val, Nat.pow_succ]; exact b_ar_sub e2 k3
    · simp only [if_neg h0, b_sub, b_add, hw, h1, h2, e1, h3]
      simp
    · simp only [if_neg h0, b_sub, b_add, hw, h1, h2, e1, h3, List.length_append, List.length_cons]
      exact ⟨⟨⟨⟨by omega, by omega⟩, b_carry hc⟩, by omega⟩, by omega⟩
    · simp only [List.length_append, List.length_singleton, List.append_assoc, List.singleton_append] at k4
      simp only [List.length_append, List.length_singleton, List.append_assoc, List.cons_append]
      rw [show l - (n + 1) = l - 1 - n by omega, show zs1.length + (n + 1) = zs1.length + 1 + n by omega]
      exact k4

theorem b_sub2 : ∀ (n : Nat) (xs1 xs2 xs3 zs1 zs2 zs3 : List (word α)) (l c : Nat) (r8 : word α),
    xs2.length = n → zs2.length = n → xs1.length = zs1.length →
    zs1.length + n + 1 < dimword α → c ≤ 1 → n ≤ l →
    ∃ (c' : Nat) (r8' r9' : word α) (rs : List (word α)), c' ≤ 1 ∧ rs.length = n ∧
      b_val rs + dimword α ^ n * c' + 1 = b_val xs2 + dimword α ^ n + c ∧
      (mc_sub_loop2 (l, n2w (n+1), n2w c, r8, n2w 0, n2w zs1.length, xs1 ++ xs2 ++ xs3, zs1 ++ zs2 ++ zs3) =
        (l - n, n2w 0, n2w c', r8', r9', n2w (zs1.length + n), xs1 ++ xs2 ++ xs3, zs1 ++ rs ++ zs3) ∧
      mc_sub_loop2_pre (l, n2w (n+1), n2w c, r8, n2w 0, n2w zs1.length, xs1 ++ xs2 ++ xs3, zs1 ++ zs2 ++ zs3))
  | 0, xs1, xs2, xs3, zs1, zs2, zs3, l, c, r8, hx, hz, hx1, hD, hc, hl => by
    obtain rfl := List.length_eq_zero_iff.1 hx
    obtain rfl := List.length_eq_zero_iff.1 hz
    refine ⟨c, r8, n2w 0, [], hc, rfl, by simp [b_val]; omega, b_done' ?_ ?_⟩
    · simp
    · simp
  | n + 1, xs1, xs2, xs3, zs1, zs2, zs3, l, c, r8, hx, hz, hx1, hD, hc, hl => by
    obtain ⟨x, xs2, rfl, hx'⟩ := b_cons hx
    replace hx := hx'
    obtain ⟨z, zs2, rfl, hz'⟩ := b_cons hz
    replace hz := hz'
    obtain ⟨w, c1, c11, e1, e2⟩ := b_ssub' x (n2w 0) hc
    have h0 : (n2w (n + 1 + 1) : word α) ≠ n2w 1 := b_ne (by omega) (by omega) (by omega)
    have hw : w2n (n2w zs1.length : word α) = zs1.length := b_w2n (by omega)
    have hw0 : w2n (n2w 0 : word α) = 0 := b_w2n (by omega)
    have h1 : HOL.EL zs1.length (xs1 ++ x :: xs2 ++ xs3) = x := b_EL (xs := xs1) (ys := xs2 ++ xs3) (by simp) hx1.symm
    have h3 : HOL.LUPDATE w zs1.length (zs1 ++ z :: zs2 ++ zs3) = zs1 ++ w :: (zs2 ++ zs3) :=
      b_LUP (x := z) (by simp) rfl
    obtain ⟨c', r8', r9', rs, k1, k2, k3, k4⟩ := b_sub2 n (xs1 ++ [x]) xs2 xs3 (zs1 ++ [w]) zs2 zs3
      (l - 1) c1 w hx hz (by simp [hx1]) (by simp; omega) c11 (by omega)
    refine ⟨c', r8', r9', w :: rs, k1, by simp [k2], ?_, b_step' (x' := (l - 1, n2w (n+1), n2w c1, w, n2w 0,
      n2w (zs1 ++ [w]).length, xs1 ++ [x] ++ xs2 ++ xs3, zs1 ++ [w] ++ zs2 ++ zs3)) ?_ ?_ ?_⟩
    · simp only [b_val, Nat.pow_succ]
      rw [hw0] at e2
      have := b_ar_sub (y := 0) (v := 0) e2 k3
      omega
    · simp only [if_neg h0, b_sub, b_add, hw, h1, e1, h3]
      simp
    · simp only [if_neg h0, b_sub, b_add, hw, h1, e1, h3, List.length_append, List.length_cons]
      exact ⟨⟨⟨by omega, b_carry hc⟩, by omega⟩, by omega⟩
    · simp only [List.length_append, List.length_singleton, List.append_assoc, List.singleton_append] at k4
      simp only [List.length_append, List.length_singleton, List.append_assoc, List.cons_append]
      rw [show l - (n + 1) = l - 1 - n by omega, show zs1.length + (n + 1) = zs1.length + 1 + n by omega]
      exact k4

/-- splitting a list at two places -/
theorem b_split {β : Type} (xs : List β) (n m : Nat) (h : n + m ≤ xs.length) :
    ∃ us vs ws, xs = us ++ vs ++ ws ∧ us.length = n ∧ vs.length = m := by
  refine ⟨xs.take n, (xs.drop n).take m, (xs.drop n).drop m, ?_, ?_, ?_⟩
  · rw [List.append_assoc, List.take_append_drop, List.take_append_drop]
  · rw [List.length_take]; omega
  · rw [List.length_take, List.length_drop]; omega

/-- `mc_add` adds: `ys` is the shorter number -/
theorem b_mc_add (xs ys zs : List (word α)) (l : Nat) (r8 r9 : word α) (cx : n2mw (b_val xs) = xs)
    (hy : ys.length ≤ xs.length) (hz : xs.length < zs.length) (hD : zs.length + 1 < dimword α)
    (hl : xs.length + 2 ≤ l) : ∃ l' r1' r2' r8' r9' rest, l ≤ l' + xs.length + 2 ∧
      (n2mw (b_val xs + b_val ys) ++ rest).length = zs.length ∧
      mc_add (l, n2w ys.length, n2w xs.length, r8, r9, n2w 0, xs, ys, zs) =
        (l', r1', r2', r8', r9', n2w (n2mw (b_val xs + b_val ys) : List (word α)).length, xs, ys, n2mw (b_val xs + b_val ys) ++ rest) ∧
      mc_add_pre (l, n2w ys.length, n2w xs.length, r8, r9, n2w 0, xs, ys, zs) := by
  obtain ⟨m, hm⟩ : ∃ m, xs.length = m + ys.length := ⟨xs.length - ys.length, by omega⟩
  obtain ⟨xs1, xs2, x3, ex, hx1, hx2⟩ := b_split xs ys.length m (by omega)
  have hx3 : x3 = [] := by
    have := congrArg List.length ex
    simp only [List.length_append] at this
    exact List.length_eq_zero_iff.1 (by omega)
  subst hx3
  rw [List.append_nil] at ex
  obtain ⟨zs1, zs2, zs3, ez, hz1, hz2⟩ := b_split zs ys.length m (by omega)
  have hz3 : 0 < zs3.length := by
    have := congrArg List.length ez
    simp only [List.length_append] at this
    omega
  obtain ⟨c1, a8, a9, rs1, g1, g2, g3, g4⟩ := b_add1 ys.length [] xs1 xs2 [] ys [] [] zs1 (zs2 ++ zs3) (l - 1) 0 r8 r9
    hx1 rfl hz1 rfl rfl (by simp; omega) (by omega) (by omega)
  obtain ⟨c2, b8, b9, rs2, h1, h2, h3, h4⟩ := b_add2 m xs1 xs2 [] rs1 zs2 zs3 (l - 1 - ys.length - 1) c1 a8
    hx2 hz2 (by omega) (by omega) g1 (by omega)
  have exs : [] ++ xs1 ++ xs2 = xs := by simp [ex]
  have eys : [] ++ ys ++ [] = ys := by simp
  have ezs : [] ++ zs1 ++ (zs2 ++ zs3) = zs := by simp [ez]
  rw [exs, eys, ezs] at g4
  have ex2 : xs1 ++ xs2 ++ [] = xs := by simp [ex]
  have ez2 : [] ++ rs1 ++ (zs2 ++ zs3) = rs1 ++ zs2 ++ zs3 := by simp
  rw [ex2, g2] at h4
  rw [ez2] at g4
  have e0 : ([] : List (word α)).length + ys.length = ys.length := by simp
  rw [e0] at g4
  have e00 : ([] : List (word α)).length = 0 := rfl
  rw [e00] at g4
  have s1 : (n2w xs.length : word α) - n2w ys.length = n2w m := b_sub' hm
  -- the value
  have hv : b_val (rs1 ++ rs2) + dimword α ^ xs.length * c2 = b_val xs + b_val ys := by
    have ev : b_val xs = b_val xs1 + dimword α ^ ys.length * b_val xs2 := by rw [ex, b_val_append, hx1]
    rw [b_val_append, g2, ev, hm, Nat.pow_add]
    have : dimword α ^ ys.length * (b_val rs2 + dimword α ^ m * c2) = dimword α ^ ys.length * (b_val xs2 + c1) := by rw [h3]
    grind
  have hrl : (rs1 ++ rs2).length = xs.length := by simp; omega
  by_cases hc : c2 = 0
  · subst hc
    have hR : n2mw (b_val xs + b_val ys) = rs1 ++ rs2 := by
      rw [← hv, Nat.mul_zero, Nat.add_zero]
      apply b_canon
      by_cases hx0 : xs = []
      · left; exact List.length_eq_zero_iff.1 (by rw [hrl, hx0]; rfl)
      · right
        have := b_canon_ge cx hx0
        rw [hrl]; omega
    rw [hR, hrl]
    refine ⟨l - 1 - ys.length - 1 - m, n2w 0, n2w (m + 1), b8, b9, zs3, by omega, ?_, ?_⟩
    · rw [ez]; simp only [List.length_append]; omega
    · have A : mc_add_loop (l, n2w ys.length, n2w m, r8, r9, n2w 0, xs, ys, zs) =
          (l - 1 - ys.length - 1 - m, n2w 0, n2w (m + 1), b8, b9, n2w xs.length, xs, ys, rs1 ++ rs2 ++ zs3) ∧
          mc_add_loop_pre (l, n2w ys.length, n2w m, r8, r9, n2w 0, xs, ys, zs) := by
        refine b_done' (f := mc_add_loop_step) ?_ ?_
        · simp only [mc_add_loop_step, b_add, g4.1, h4.1, if_true]
          rw [show ys.length + m = xs.length by omega]
        · simp only [mc_add_loop_step, b_add, g4.1, h4.1, if_true]
          exact ⟨⟨g4.2, by omega⟩, h4.2, by omega⟩
      refine b_done' (f := mc_add_step) ?_ ?_
      · simp only [mc_add_step, s1, A.1]
      · simp only [mc_add_step, s1, A.1]; exact A.2
  · have hc : c2 = 1 := by omega
    subst hc
    obtain ⟨z, zs4, rfl, hz4⟩ := b_cons (n := zs3.length - 1) (ws := zs3) (by omega)
    have hw1 : w2n (n2w 1 : word α) = 1 := b_w2n (by omega)
    have hR : n2mw (b_val xs + b_val ys) = rs1 ++ rs2 ++ [n2w 1] := by
      have e : b_val (rs1 ++ rs2 ++ [n2w 1]) = b_val xs + b_val ys := by
        rw [b_val_append, hrl, ← hv]; simp [b_val, hw1]
      rw [← e]
      apply b_canon
      right
      rw [b_val_append, hrl, List.length_append, hrl]; simp [b_val, hw1]
    rw [hR]
    have hu : HOL.LUPDATE (n2w 1) xs.length (rs1 ++ rs2 ++ z :: zs4) = rs1 ++ rs2 ++ n2w 1 :: zs4 :=
      b_LUP (xs := rs1 ++ rs2) (x := z) rfl hrl.symm
    refine ⟨l - 1 - ys.length - 1 - m, n2w 0, n2w (m + 1), n2w 1, b9, zs4, by omega, ?_, ?_⟩
    · rw [ez]; simp only [List.length_append, List.length_cons, List.length_nil]; omega
    · have A : mc_add_loop (l, n2w ys.length, n2w m, r8, r9, n2w 0, xs, ys, zs) =
          (l - 1 - ys.length - 1 - m, n2w 0, n2w (m + 1), n2w 1, b9, n2w (xs.length + 1), xs, ys, rs1 ++ rs2 ++ n2w 1 :: zs4) ∧
          mc_add_loop_pre (l, n2w ys.length, n2w m, r8, r9, n2w 0, xs, ys, zs) := by
        have hw : w2n (n2w xs.length : word α) = xs.length := b_w2n (by omega)
        refine b_done' (f := mc_add_loop_step) ?_ ?_
        · simp only [mc_add_loop_step, b_add, g4.1, h4.1, if_neg b_10]
          rw [show ys.length + m = xs.length by omega, hw, hu]
        · simp only [mc_add_loop_step, b_add, g4.1, h4.1, if_neg b_10]
          rw [show ys.length + m = xs.length by omega, hw]
          refine ⟨⟨⟨g4.2, by omega⟩, h4.2, by omega⟩, ?_⟩
          simp only [List.length_append, List.length_cons]; omega
      have el : (rs1 ++ rs2 ++ [n2w 1] : List (word α)).length = xs.length + 1 := by
        rw [List.length_append, hrl]; rfl
      rw [el, List.append_assoc (rs1 ++ rs2)]
      refine b_done' (f := mc_add_step) ?_ ?_
      · simp only [mc_add_step, s1, A.1]; rfl
      · simp only [mc_add_step, s1, A.1]; exact A.2

/-- `mc_sub` subtracts the smaller number `ys` from `xs` -/
theorem b_mc_sub (xs ys zs : List (word α)) (l : Nat) (r8 r9 : word α)
    (hy : ys.length ≤ xs.length) (hv : b_val ys ≤ b_val xs) (hz : xs.length ≤ zs.length) (hD : zs.length + 1 < dimword α)
    (hl : 2 * xs.length + 3 ≤ l) : ∃ l' r1' r2' r8' r9' rest, l ≤ l' + 2 * xs.length + 3 ∧
      (n2mw (b_val xs - b_val ys) ++ rest).length = zs.length ∧
      mc_sub (l, n2w ys.length, n2w xs.length, r8, r9, n2w 0, xs, ys, zs) =
        (l', r1', r2', r8', r9', n2w (n2mw (b_val xs - b_val ys) : List (word α)).length, xs, ys, n2mw (b_val xs - b_val ys) ++ rest) ∧
      mc_sub_pre (l, n2w ys.length, n2w xs.length, r8, r9, n2w 0, xs, ys, zs) := by
  obtain ⟨m, hm⟩ : ∃ m, xs.length = m + ys.length := ⟨xs.length - ys.length, by omega⟩
  obtain ⟨xs1, xs2, x3, ex, hx1, hx2⟩ := b_split xs ys.length m (by omega)
  have hx3 : x3 = [] := by
    have := congrArg List.length ex
    simp only [List.length_append] at this
    exact List.length_eq_zero_iff.1 (by omega)
  subst hx3
  rw [List.append_nil] at ex
  obtain ⟨zs1, zs2, zs3, ez, hz1, hz2⟩ := b_split zs ys.length m (by omega)
  obtain ⟨c1, a8, a9, rs1, g1, g2, g3, g4⟩ := b_sub1 ys.length [] xs1 xs2 [] ys [] [] zs1 (zs2 ++ zs3) (l - 1) 1 (r8 - n2w 0) r9
    hx1 rfl hz1 rfl rfl (by simp; omega) (by omega) (by omega)
  obtain ⟨c2, b8, b9, rs2, h1, h2, h3, h4⟩ := b_sub2 m xs1 xs2 [] rs1 zs2 zs3 (l - 1 - ys.length - 1) c1 a8
    hx2 hz2 (by omega) (by omega) g1 (by omega)
  have exs : [] ++ xs1 ++ xs2 = xs := by simp [ex]
  have eys : [] ++ ys ++ [] = ys := by simp
  have ezs : [] ++ zs1 ++ (zs2 ++ zs3) = zs := by simp [ez]
  rw [exs, eys, ezs] at g4
  have ex2 : xs1 ++ xs2 ++ [] = xs := by simp [ex]
  have ez2 : [] ++ rs1 ++ (zs2 ++ zs3) = rs1 ++ zs2 ++ zs3 := by simp
  rw [ex2, g2] at h4
  rw [ez2] at g4
  have e0 : ([] : List (word α)).length + ys.length = ys.length := by simp
  rw [e0] at g4
  have e00 : ([] : List (word α)).length = 0 := rfl
  rw [e00] at g4
  have s1 : (n2w xs.length : word α) - n2w ys.length = n2w m := b_sub' hm
  have hrl : (rs1 ++ rs2).length = xs.length := by simp; omega
  -- the value
  have hv' : b_val (rs1 ++ rs2) = b_val xs - b_val ys := by
    have ev : b_val xs = b_val xs1 + dimword α ^ ys.length * b_val xs2 := by rw [ex, b_val_append, hx1]
    have e : b_val (rs1 ++ rs2) + dimword α ^ xs.length * c2 + b_val ys = b_val xs + dimword α ^ xs.length := by
      rw [b_val_append, g2, ev, hm, Nat.pow_add]
      have : dimword α ^ ys.length * (b_val rs2 + dimword α ^ m * c2 + 1) = dimword α ^ ys.length * (b_val xs2 + dimword α ^ m + c1) := by rw [h3]
      grind
    have hb := b_val_lt (rs1 ++ rs2)
    rw [hrl] at hb
    have : c2 = 1 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h1 with h | h
      · subst h; omega
      · exact h
    subst this
    omega
  have A : mc_sub_loop (l, n2w ys.length, n2w m, r8, r9, n2w 0, xs, ys, zs) =
      (l - 1 - ys.length - 1 - m, n2w 0, n2w (m + 1), b8, b9, n2w xs.length, xs, ys, rs1 ++ rs2 ++ zs3) ∧
      mc_sub_loop_pre (l, n2w ys.length, n2w m, r8, r9, n2w 0, xs, ys, zs) := by
    refine b_done' ?_ ?_
    · simp only [b_add, g4.1, h4.1]
      rw [show ys.length + m = xs.length by omega]
    · simp only [b_add, g4.1]
      exact ⟨⟨g4.2, by omega⟩, h4.2, by omega⟩
  obtain ⟨l', r8', pad, k1, k2, k3⟩ := b_fix xs.length (rs1 ++ rs2) zs3 (l - 1 - ys.length - 1 - m - 1) b8 hrl (by omega) (by omega)
  rw [hv'] at k2 k3
  have k3' : mc_fix (l - 1 - ys.length - 1 - m - 1, b8, n2w xs.length, rs1 ++ rs2 ++ zs3) = _ ∧ mc_fix_pre _ := k3
  refine ⟨l', n2w 0, n2w (m + 1), r8', b9, pad ++ zs3, by omega, ?_, ?_⟩
  · rw [← List.append_assoc, ← k2, ez]; simp only [List.length_append]; omega
  · rw [← List.append_assoc, ← k2]
    refine b_done' ?_ ?_
    · simp only [s1, A.1, k3'.1]
    · simp only [s1, A.1]; exact ⟨A.2, k3'.2, by omega⟩

end
end Aux.M12PartD
