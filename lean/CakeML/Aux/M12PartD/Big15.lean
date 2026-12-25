import CakeML.Aux.M12PartD.Big14

/-! Functional correctness of the `mc_multiword` routines: correcting the remainder of signed division. -/

open Classical
noncomputable section
namespace Aux.M12PartD
open HOL mc_multiword

section
variable {α : Type}

theorem b_len_zero (n : Nat) : ((n2mw n : List (word α)).length ≠ 0) = (n ≠ 0) := by
  apply propext
  constructor
  · intro h h0; subst h0; rw [b_n2mw0] at h; exact h rfl
  · exact b_len_pos

theorem b_pad (ws : List (word α)) (h : ws.length < dimword α) : ∃ pad, ws = n2mw (b_val ws) ++ pad := by
  obtain ⟨_, _, pad, _, h2, _⟩ := b_fix ws.length ws [] ws.length (n2w 0) rfl h (Nat.le_refl _)
  exact ⟨pad, h2⟩

theorem b_sub_aux1 : ∀ (n : Nat) (ys1 ys2 zs1 ws rest : List (word α)) (l c : Nat) (r8 r9 : word α), ys2.length = n → ws.length = n →
    ys1.length = zs1.length → zs1.length + n + 1 < dimword α → c ≤ 1 → n ≤ l →
    ∃ (c' : Nat) (rs : List (word α)) (r8' r9' : word α), c' ≤ 1 ∧ rs.length = n ∧
      b_val rs + dimword α ^ n * c' + b_val ws + 1 = b_val ys2 + dimword α ^ n + c ∧
      (mc_div_sub_aux1 (l, n2w (n + 1), n2w c, r8, r9, n2w zs1.length, ys1 ++ ys2, zs1 ++ ws ++ rest) =
        (l - n, n2w 0, n2w c', r8', r9', n2w (zs1.length + n), ys1 ++ ys2, zs1 ++ rs ++ rest) ∧
       mc_div_sub_aux1_pre (l, n2w (n + 1), n2w c, r8, r9, n2w zs1.length, ys1 ++ ys2, zs1 ++ ws ++ rest))
  | 0, ys1, ys2, zs1, ws, rest, l, c, r8, r9, hy, hw, h1, hD, hc, hl => by
    obtain rfl := List.length_eq_zero_iff.1 hy
    obtain rfl := List.length_eq_zero_iff.1 hw
    refine ⟨c, [], r8, r9, hc, rfl, by simp [b_val]; omega, b_done' ?_ ?_⟩
    · simp only [Nat.zero_add, ↓reduceIte, Nat.add_zero, Nat.sub_zero]
    · simp only [Nat.zero_add, ↓reduceIte]
  | n + 1, ys1, ys2, zs1, ws, rest, l, c, r8, r9, hy, hw, h1, hD, hc, hl => by
    obtain ⟨y, ys2, rfl, hy'⟩ := b_cons hy
    obtain ⟨w, ws, rfl, hw'⟩ := b_cons hw
    obtain ⟨z, c1, c11, e1, e2⟩ := b_ssub' y w hc
    have h0 : (n2w (n + 1 + 1) : word α) ≠ n2w 1 := b_ne (by omega) (by omega) (by omega)
    have i1 : (n2w (n + 1 + 1) : word α) - n2w 1 = n2w (n + 1) := b_sub' rfl
    have w1 : w2n (n2w zs1.length : word α) = zs1.length := b_w2n (by omega)
    have x1 : HOL.EL zs1.length (ys1 ++ y :: ys2) = y := b_EL (xs := ys1) rfl h1.symm
    have x2 : HOL.EL zs1.length (zs1 ++ w :: (ws ++ rest)) = w := b_EL (xs := zs1) rfl rfl
    have x3 : HOL.LUPDATE z zs1.length (zs1 ++ w :: (ws ++ rest)) = zs1 ++ z :: (ws ++ rest) := b_LUP (x := w) rfl rfl
    obtain ⟨c', rs, r8', r9', k1, k2, k3, k4⟩ := b_sub_aux1 n (ys1 ++ [y]) ys2 (zs1 ++ [z]) ws rest (l - 1) c1 z w hy' hw'
      (by simp [h1]) (by simp; omega) c11 (by omega)
    simp only [List.length_append, List.length_singleton, List.append_assoc, List.cons_append, List.nil_append] at k4
    refine ⟨c', z :: rs, r8', r9', k1, by simp [k2], ?_, ?_⟩
    · simp only [b_val]
      rw [show dimword α ^ (n + 1) = dimword α ^ n * dimword α from Nat.pow_succ _ _]
      exact b_ar_sub e2 k3
    · simp only [List.append_assoc, List.cons_append]
      rw [show l - (n + 1) = l - 1 - n by omega, show zs1.length + (n + 1) = zs1.length + 1 + n by omega]
      refine b_step' ?_ ?_ k4
      · simp only [↓reduceIte, h0, i1, w1, x1, x2, e1, x3, b_add]
      · simp only [↓reduceIte, h0, i1, w1, x1, x2, e1, List.length_append, List.length_cons]
        exact ⟨⟨⟨by omega, by omega⟩, b_carry hc⟩, by omega⟩

/-- correcting a remainder whose sign is wrong -/
theorem b_sub_call (E : Nat) (Y ws rest : List (word α)) (l : Nat) (hE : E ≤ 1) (hw : ws.length = Y.length)
    (hlt : b_val ws < b_val Y) (hD : Y.length + 2 < dimword α) (hl : 2 * Y.length + 2 ≤ l) :
    ∃ l' rest', l ≤ l' + (2 * Y.length + 2) ∧
      ((n2mw (if E = 1 ∧ b_val ws ≠ 0 then b_val Y - b_val ws else b_val ws) : List (word α)) ++ rest').length = ws.length + rest.length ∧
      (mc_div_sub_call (l, n2w Y.length, n2w E, n2w (n2mw (b_val ws) : List (word α)).length, Y, ws ++ rest) =
        (l', n2w (n2mw (if E = 1 ∧ b_val ws ≠ 0 then b_val Y - b_val ws else b_val ws) : List (word α)).length, Y,
          n2mw (if E = 1 ∧ b_val ws ≠ 0 then b_val Y - b_val ws else b_val ws) ++ rest') ∧
       mc_div_sub_call_pre (l, n2w Y.length, n2w E, n2w (n2mw (b_val ws) : List (word α)).length, Y, ws ++ rest)) := by
  have h10 := b_10 (α := α)
  have hle : (n2mw (b_val ws) : List (word α)).length ≤ Y.length := by
    rw [← hw]; exact b_n2mw_len _ _ (b_val_lt ws)
  by_cases hc : E = 1 ∧ b_val ws ≠ 0
  · obtain ⟨rfl, h0⟩ := hc
    rw [if_pos ⟨rfl, h0⟩]
    have hr1 : (n2w (n2mw (b_val ws) : List (word α)).length : word α) ≠ n2w 0 := b_ne (by omega) (by omega) (b_len_pos h0)
    obtain ⟨r6, hr6⟩ : ∃ r6, (n2w (n2mw (b_val ws) : List (word α)).length : word α) = r6 := ⟨_, rfl⟩
    rw [hr6] at hr1 ⊢
    obtain ⟨c', rs, r8', r9', k1, k2, k3, k4⟩ := b_sub_aux1 Y.length [] Y [] ws rest (l - 1) 1 r6 r6 rfl hw rfl (by simp; omega) (by omega) (by omega)
    simp only [List.length_nil, List.nil_append, Nat.zero_add] at k4
    have hrs := b_val_lt rs
    rw [k2] at hrs
    have hc : c' = 1 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 k1 with h | h
      · subst h; omega
      · exact h
    subst hc
    have hv : b_val rs = b_val Y - b_val ws := by omega
    obtain ⟨l1, r8'', pad, f1, f2, f3⟩ := b_fix Y.length rs rest (l - 1 - Y.length - 1) r8' k2 (by omega) (by omega)
    rw [hv] at f2 f3
    replace f3 : mc_fix _ = _ ∧ mc_fix_pre _ := f3
    have a1 : mc_div_sub_aux (l, n2w Y.length, r6, r6, Y, ws ++ rest) = (l - 1 - Y.length, n2w 0, n2w 1, r8', r9', n2w Y.length, Y, rs ++ rest) ∧
        mc_div_sub_aux_pre (l, n2w Y.length, r6, r6, Y, ws ++ rest) := by
      refine b_done' ?_ ?_
      · simp only [b_add, k4.1]
      · simp only [b_add]; exact ⟨k4.2, by omega⟩
    have a2 : mc_div_sub1 (l, n2w Y.length, r6, r6, Y, ws ++ rest) = (l - 1 - Y.length, n2w 0, r8', r9', n2w Y.length, Y, rs ++ rest) ∧
        mc_div_sub1_pre (l, n2w Y.length, r6, r6, Y, ws ++ rest) := by
      refine b_done' ?_ ?_
      · simp only [a1.1]
      · exact a1.2
    refine ⟨l1, pad ++ rest, by omega, by rw [← List.append_assoc, ← f2, List.length_append, k2, hw], ?_⟩
    rw [← List.append_assoc, ← f2]
    refine b_done' ?_ ?_
    · simp only [↓reduceIte, h10, hr1, a2.1, f3.1]
    · simp only [↓reduceIte, h10, hr1, a2.1]; exact ⟨a2.2, f3.2, by omega⟩
  · rw [if_neg hc]
    obtain ⟨pad, hp⟩ := b_pad ws (by omega)
    have hz : ws ++ rest = n2mw (b_val ws) ++ (pad ++ rest) := by rw [← List.append_assoc, ← hp]
    refine ⟨l, pad ++ rest, by omega, by rw [← hz, List.length_append], ?_⟩
    rw [← hz]
    by_cases h1 : E = 0
    · subst h1
      exact b_done' (by simp only [↓reduceIte]) (by simp only [↓reduceIte])
    · have h2 : E = 1 := by omega
      have h3 : b_val ws = 0 := Classical.byContradiction fun h => hc ⟨h2, h⟩
      subst h2
      rw [h3, b_n2mw0]
      exact b_done' (by simp only [↓reduceIte, h10, List.length_nil]) (by simp only [↓reduceIte, h10, List.length_nil])

end
end Aux.M12PartD
