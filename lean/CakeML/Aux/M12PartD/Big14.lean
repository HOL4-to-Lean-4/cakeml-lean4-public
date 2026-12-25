import CakeML.Aux.M12PartD.Big13

/-! Functional correctness of the `mc_multiword` routines: rounding of signed division. -/

open Classical
noncomputable section
namespace Aux.M12PartD
open HOL mc_multiword

theorem b_floor {s t m n : Nat} (hs : s ≤ 1) (ht : t ≤ 1) (hn : n ≠ 0) :
    HOL.int_div (b_iv s m) (b_iv t n) = b_iv (b_sg s t) (if b_sg s t = 1 ∧ m % n ≠ 0 then m / n + 1 else m / n) ∧
    HOL.int_mod (b_iv s m) (b_iv t n) = b_iv t (if b_sg s t = 1 ∧ m % n ≠ 0 then n - m % n else m % n) := by
  have h0 : b_iv t n ≠ 0 := by unfold b_iv; split <;> omega
  unfold HOL.int_div HOL.int_mod
  rw [if_neg h0, if_neg h0]
  have hm := Nat.div_add_mod m n
  have hr := Nat.mod_lt m (Nat.pos_of_ne_zero hn)
  revert hm hr
  generalize m / n = q
  generalize m % n = r
  intro hm hr
  obtain ⟨k, rfl⟩ : ∃ k, n = r + k := ⟨n - r, by omega⟩
  have hm' : (m : Int) = ((r : Int) + k) * q + r := by rw [← hm]; push_cast; rfl
  have hk : (0 : Int) < k := by omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hs with rfl | rfl <;>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 ht with rfl | rfl <;>
    by_cases hz : r = 0 <;>
    simp only [b_iv, b_sg, hz, if_true, if_false, ne_eq, not_true_eq_false, not_false_eq_true, and_false, and_true,
      Nat.add_sub_cancel_left, Nat.one_ne_zero, Nat.zero_ne_one]
  all_goals first
    | (refine (Int.fdiv_fmod_unique (by omega)).2 ⟨?_, by omega, by omega⟩; rw [hm']; first | (subst hz; push_cast; grind) | (push_cast; grind))
    | (refine (Int.fdiv_fmod_unique' (by omega)).2 ⟨?_, by omega, by omega⟩; rw [hm']; first | (subst hz; push_cast; grind) | (push_cast; grind))

section
variable {α : Type}

/-- the header and the digits of a signed result -/
theorem b_hdr {s m : Nat} (hs : s ≤ 1) (h : 2 * (n2mw m : List (word α)).length + 1 < dimword α) :
    (i2mw (b_iv s m) : Prop × List (word α)).2 = n2mw m ∧
    mc_header (i2mw (b_iv s m) : Prop × List (word α)) =
      if (n2w (n2mw m : List (word α)).length : word α) = n2w 0 then n2w 0 else n2w (n2mw m : List (word α)).length <<< 1 + n2w s := by
  by_cases hm : m = 0
  · subst hm
    obtain ⟨i1, i2⟩ := b_i2mw0 (α := α)
    rw [b_iv0, i1, i2, b_n2mw0]
    exact ⟨rfl, by simp⟩
  · obtain ⟨i1, i2⟩ := b_i2mw (α := α) hs (fun _ => hm)
    have := b_len_pos (α := α) hm
    rw [i1, i2, if_neg (b_ne (by omega) (by omega) this), b_hd_shl (by omega)]
    exact ⟨rfl, rfl⟩

/-! adding one -/

theorem b_ones (w : word α) : w = ~~~(n2w 0) ↔ w2n w + 1 = dimword α := by
  have h := b_not (n2w 0 : word α)
  rw [b_w2n (by have := b_D (α := α); omega)] at h
  constructor
  · rintro rfl; omega
  · intro h1; apply b_ext; omega

theorem b_add1_loop : ∀ (ws zs1 rest : List (word α)) (z : word α) (l : Nat), zs1.length + ws.length + 1 < dimword α → ws.length ≤ l →
    ∃ l' rs rest', l ≤ l' + ws.length ∧ b_val rs = b_val ws + 1 ∧
      (rs.length = ws.length ∨ (rs.length = ws.length + 1 ∧ dimword α ^ ws.length ≤ b_val rs)) ∧
      (rs ++ rest').length = ws.length + 1 + rest.length ∧
      b_Run mc_add1_step (l, ~~~(n2w 0), n2w zs1.length, n2w (zs1.length + ws.length), zs1 ++ ws ++ z :: rest)
        (l', n2w (zs1.length + rs.length), zs1 ++ rs ++ rest')
  | [], zs1, rest, z, l, hD, hl => by
    have hw : w2n (n2w zs1.length : word α) = zs1.length := b_w2n (by omega)
    have h1 : w2n (n2w 1 : word α) = 1 := b_w2n (by omega)
    have x1 : HOL.LUPDATE (n2w 1) zs1.length (zs1 ++ [] ++ z :: rest) = zs1 ++ [n2w 1] ++ rest := by
      rw [b_LUP (xs := zs1) (x := z) (ys := rest) (by simp) rfl]; simp
    refine ⟨l, [n2w 1], rest, by omega, by simp [b_val, h1], .inr ⟨rfl, by simp [b_val, h1]⟩, by simp; omega, b_done' ?_ ?_⟩
    · simp only [mc_add1_step, List.length_nil, Nat.add_zero, ↓reduceIte, hw, x1, b_add, List.length_singleton]
    · simp only [mc_add1_step, List.length_nil, Nat.add_zero, ↓reduceIte, hw]; simp
  | w :: ws, zs1, rest, z, l, hD, hl => by
    simp only [List.length_cons] at hD hl
    have hw : w2n (n2w zs1.length : word α) = zs1.length := b_w2n (by omega)
    have hw0 : w2n (n2w 0 : word α) = 0 := b_w2n (by omega)
    have h0 : (n2w zs1.length : word α) ≠ n2w (zs1.length + (ws.length + 1)) := b_ne (by omega) (by omega) (by omega)
    have x0 : HOL.EL zs1.length (zs1 ++ w :: (ws ++ z :: rest)) = w := b_EL (xs := zs1) rfl rfl
    by_cases h : w = ~~~(n2w 0)
    · have h2 := (b_ones w).1 h
      subst h
      obtain ⟨l', rs, rest', k1, k2, k3, k4, k5⟩ := b_add1_loop ws (zs1 ++ [n2w 0]) rest z (l - 1) (by simp; omega) (by omega)
      simp only [List.length_append, List.length_singleton, List.append_assoc, List.cons_append, List.nil_append] at k5
      have x1 : HOL.LUPDATE (n2w 0) zs1.length (zs1 ++ ~~~(n2w 0) :: (ws ++ z :: rest)) = zs1 ++ n2w 0 :: (ws ++ z :: rest) :=
        b_LUP (x := ~~~(n2w 0)) rfl rfl
      have hv : b_val (n2w 0 :: rs) = b_val (~~~(n2w 0) :: ws) + 1 := by
        simp only [b_val, hw0, k2, Nat.mul_add]; omega
      refine ⟨l', n2w 0 :: rs, rest', by simp only [List.length_cons]; omega, hv, ?_, by simp only [List.cons_append, List.length_cons, k4]; omega, ?_⟩
      · rcases k3 with k3 | ⟨k3, k3'⟩
        · exact .inl (by simp [k3])
        · refine .inr ⟨by simp [k3], ?_⟩
          simp only [b_val, hw0, List.length_cons, Nat.pow_succ', Nat.zero_add]
          exact Nat.mul_le_mul_left _ k3'
      · simp only [List.append_assoc, List.cons_append, List.length_cons]
        rw [show zs1.length + (rs.length + 1) = zs1.length + 1 + rs.length by omega]
        rw [show zs1.length + 1 + ws.length = zs1.length + (ws.length + 1) by omega] at k5
        refine b_step' ?_ ?_ k5
        · simp only [mc_add1_step, ↓reduceIte, h0, hw, x0, x1, b_add]
        · simp only [mc_add1_step, ↓reduceIte, h0, hw, x0, List.length_append, List.length_cons]
          exact ⟨by omega, by omega⟩
    · have h2 : w2n w + 1 < dimword α := by
        have h3 := b_lt w
        have h4 : ¬ (w2n w + 1 = dimword α) := fun e => h ((b_ones w).2 e)
        omega
      have h5 : w2n (w + n2w 1) = w2n w + 1 := by
        rw [← b_n2w w, b_add, b_w2n h2, b_w2n (by omega)]
      have x1 : HOL.LUPDATE (w + n2w 1) zs1.length (zs1 ++ w :: (ws ++ z :: rest)) = zs1 ++ (w + n2w 1) :: (ws ++ z :: rest) := b_LUP (x := w) rfl rfl
      refine ⟨l, (w + n2w 1) :: ws, z :: rest, by omega, by simp only [b_val, h5]; omega, .inl rfl, by simp; omega, b_done' ?_ ?_⟩
      · simp only [mc_add1_step, List.length_cons, List.append_assoc, List.cons_append, ↓reduceIte, h0, hw, x0, h, x1]
      · simp only [mc_add1_step, List.length_cons, List.append_assoc, List.cons_append, ↓reduceIte, h0, hw, x0, h, List.length_append]
        omega

/-- the conditional increment of a digit list without leading zeros -/
theorem b_add1_call (e r N : Nat) (rest : List (word α)) (l : Nat) (he : e ≤ 1) (hr : r < dimword α)
    (hrest : rest ≠ []) (hD : (n2mw N : List (word α)).length + 1 < dimword α) (hl : (n2mw N : List (word α)).length + 1 ≤ l) :
    ∃ l' rest', l ≤ l' + (n2mw N : List (word α)).length + 1 ∧
      ((n2mw (if e = 1 ∧ r ≠ 0 then N + 1 else N) : List (word α)) ++ rest').length = (n2mw N : List (word α)).length + rest.length ∧
      (mc_add1_call (l, n2w e, n2w r, n2w (n2mw N : List (word α)).length, n2mw N ++ rest) =
        (l', n2w (n2mw (if e = 1 ∧ r ≠ 0 then N + 1 else N) : List (word α)).length, n2mw (if e = 1 ∧ r ≠ 0 then N + 1 else N) ++ rest') ∧
       mc_add1_call_pre (l, n2w e, n2w r, n2w (n2mw N : List (word α)).length, n2mw N ++ rest)) := by
  have h10 := b_10 (α := α)
  by_cases hc : e = 1 ∧ r ≠ 0
  · obtain ⟨rfl, hr0⟩ := hc
    have hr1 : (n2w r : word α) ≠ n2w 0 := b_ne hr (by omega) hr0
    rw [if_pos ⟨rfl, hr0⟩]
    obtain ⟨z, rest, rfl⟩ : ∃ z r', rest = z :: r' := by
      cases rest with
      | nil => exact absurd rfl hrest
      | cons z r' => exact ⟨z, r', rfl⟩
    obtain ⟨l', rs, rest', k1, k2, k3, k4, k5⟩ := b_add1_loop (n2mw N) [] rest z (l - 1) (by simp; omega) (by omega)
    simp only [List.length_nil, List.nil_append, Nat.zero_add] at k5
    replace k5 : mc_add1 _ = _ ∧ mc_add1_pre _ := k5
    have hrs : n2mw (N + 1) = rs := by
      rw [← b_val_n2mw (α := α) N, ← k2]
      apply b_canon
      rcases k3 with k3 | ⟨k3, k3'⟩
      · by_cases hN : (n2mw N : List (word α)) = []
        · rw [hN] at k3; exact .inl (List.length_eq_zero_iff.1 k3)
        · right
          have := b_canon_ge (b_canon_n2mw N) hN
          rw [k3, k2]; omega
      · right; rw [k3]; exact k3'
    rw [hrs]
    refine ⟨l', rest', by omega, by rw [k4]; simp; omega, b_done' (f := mc_add1_call_step) ?_ ?_⟩
    · simp only [mc_add1_call_step, ↓reduceIte, h10, hr1, k5.1]
    · simp only [mc_add1_call_step, ↓reduceIte, h10, hr1]
      exact ⟨k5.2, by omega⟩
  · rw [if_neg hc]
    refine ⟨l, rest, by omega, by simp, ?_⟩
    by_cases h1 : e = 0
    · subst h1
      exact b_done' (f := mc_add1_call_step) (by simp only [mc_add1_call_step, ↓reduceIte]) (by simp only [mc_add1_call_step, ↓reduceIte])
    · have h2 : e = 1 := by omega
      have h3 : r = 0 := Classical.byContradiction fun h => hc ⟨h2, h⟩
      subst h2; subst h3
      exact b_done' (f := mc_add1_call_step) (by simp only [mc_add1_call_step, ↓reduceIte, h10]) (by simp only [mc_add1_call_step, ↓reduceIte, h10])

end
end Aux.M12PartD
