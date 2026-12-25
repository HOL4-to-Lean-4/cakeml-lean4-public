import CakeML.Aux.M12PartD.Big4

/-! Functional correctness of the `mc_multiword` routines: signed addition. -/

open Classical
noncomputable section
namespace Aux.M12PartD
open HOL mc_multiword

section
variable {α : Type}

/-- `mc_iadd` returns the integer `i` -/
def b_AddOK (r1 r2 : word α) (X Y zs : List (word α)) (l K : Nat) (i : Int) : Prop :=
  ∃ l' rest, l ≤ l' + K ∧ ((i2mw i).2 ++ rest).length = zs.length ∧
    mc_iadd (l, r1, r2, X, Y, zs) = (l', mc_header (i2mw i : Prop × List (word α)), X, Y, (i2mw i).2 ++ rest) ∧
    mc_iadd_pre (l, r1, r2, X, Y, zs)

theorem b_iadd_same {s m n : Nat} {X Y zs : List (word α)} {l : Nat} (hs : s ≤ 1) (hsm : s = 1 → m ≠ 0)
    (cX : n2mw (b_val X) = X) (cY : n2mw (b_val Y) = Y) (vX : b_val X = m) (vY : b_val Y = n)
    (hz : X.length + Y.length < zs.length) (hD : 2 * zs.length + 1 < dimword α)
    (hl : 3 * X.length + 2 * Y.length + 4 ≤ l) :
    b_AddOK (n2w (2 * X.length + s)) (n2w (2 * Y.length + s)) X Y zs l (3 * X.length + 2 * Y.length + 4) (b_iv s m + b_iv s n) := by
  have a1 := b_hd_and (α := α) (k := X.length) hs (by omega)
  have a2 := b_hd_and (α := α) (k := Y.length) hs (by omega)
  have a3 := b_hd_shr (α := α) (k := X.length) hs (by omega)
  have a4 := b_hd_shr (α := α) (k := Y.length) hs (by omega)
  have e1 : word_lo (n2w X.length : word α) (n2w Y.length) ↔ X.length < Y.length := by
    unfold word_lo; rw [b_w2n (by omega), b_w2n (by omega)]
  have h10 := b_10 (α := α)
  have hsum : b_iv s m + b_iv s n = b_iv s (m + n) := by unfold b_iv; split <;> omega
  obtain ⟨i1, i2⟩ := b_i2mw (α := α) (s := s) (m := m + n) hs (fun h => by have := hsm h; omega)
  unfold b_AddOK
  rw [hsum, i1, i2]
  by_cases hlt : X.length < Y.length
  · obtain ⟨l', r1', r2', r8', r9', rest, k1, k2, k3, k4⟩ := b_mc_add Y X zs l (n2w 0) (n2w 0) cY (by omega) (by omega) (by omega) (by omega)
    rw [vX, vY, Nat.add_comm n m] at k2 k3
    have := b_len_le k2
    have a5 := b_hd_shl (α := α) (k := (n2mw (m + n) : List (word α)).length) (b := s) (by omega)
    refine ⟨l', rest, by omega, k2, b_done (c := mc_add_pre _) ?_ k4⟩
    simp only [↓reduceIte, a1, a2, a3, a4, b_iadd1a X Y (e1.2 hlt), k3, b_iadd3, h10, a5]
  · obtain ⟨l', r1', r2', r8', r9', rest, k1, k2, k3, k4⟩ := b_mc_add X Y zs l (n2w 0) (n2w 0) cX (by omega) (by omega) (by omega) (by omega)
    rw [vX, vY] at k2 k3
    have := b_len_le k2
    have a5 := b_hd_shl (α := α) (k := (n2mw (m + n) : List (word α)).length) (b := s) (by omega)
    refine ⟨l', rest, by omega, k2, b_done (c := mc_add_pre _) ?_ k4⟩
    simp only [↓reduceIte, a1, a2, a3, a4, b_iadd1b X Y (fun h => hlt (e1.1 h)), k3, b_iadd3, a5]

theorem b_iadd_lt {s t m n : Nat} {X Y zs : List (word α)} {l : Nat} (hs : s ≤ 1) (ht : t ≤ 1) (hst : s ≠ t) (hmn : m < n)
    (cX : n2mw (b_val X) = X) (cY : n2mw (b_val Y) = Y) (vX : b_val X = m) (vY : b_val Y = n) (hle : X.length ≤ Y.length)
    (hz : X.length + Y.length < zs.length) (hD : 2 * zs.length + 1 < dimword α)
    (hl : 3 * X.length + 2 * Y.length + 4 ≤ l) :
    b_AddOK (n2w (2 * X.length + s)) (n2w (2 * Y.length + t)) X Y zs l (3 * X.length + 2 * Y.length + 4) (b_iv s m + b_iv t n) := by
  have a1 := b_hd_and (α := α) (k := X.length) hs (by omega)
  have a2 := b_hd_and (α := α) (k := Y.length) ht (by omega)
  have a3 := b_hd_shr (α := α) (k := X.length) hs (by omega)
  have a4 := b_hd_shr (α := α) (k := Y.length) ht (by omega)
  have h10 := b_10 (α := α)
  have hne : (n2w s : word α) ≠ n2w t := b_ne (by omega) (by omega) hst
  obtain ⟨l1, q1, q2⟩ := b_compare cX cY (l := l) (by omega) (by omega) (by omega)
  replace q2 : mc_compare (l, n2w X.length, n2w Y.length, X, Y) = _ ∧ mc_compare_pre _ := q2
  rw [vX, vY, b_cmp_lt hmn] at q2
  have hsum : b_iv s m + b_iv t n = b_iv t (n - m) := by unfold b_iv; split <;> split <;> omega
  obtain ⟨i1, i2⟩ := b_i2mw (α := α) (s := t) (m := n - m) ht (by omega)
  unfold b_AddOK
  rw [hsum, i1, i2]
  obtain ⟨l', r1', r2', r8', r9', rest, k1, k2, k3, k4⟩ := b_mc_sub Y X zs l1 (n2w 0) (n2w 0) hle (by omega) (by omega) (by omega) (by omega)
  rw [vX, vY] at k2 k3
  have := b_len_le k2
  have a5 := b_hd_shl (α := α) (k := (n2mw (n - m) : List (word α)).length) (b := t) (by omega)
  have a6 : (n2w s : word α) ^^^ n2w 1 = n2w t := by
    have := b_hd_xor (α := α) (k := 0) hs (by omega)
    rw [show 2 * 0 + s = s by omega, show 2 * 0 + (1 - s) = t by omega] at this
    exact this
  refine ⟨l', rest, by omega, k2, b_done (c := mc_compare_pre _ ∧ mc_sub_pre _) ?_ ⟨q2.2, k4⟩⟩
  simp only [↓reduceIte, a1, a2, a3, a4, hne, q2.1, h10, b_iadd2a, a6, k3, b_iadd3, a5]

theorem b_iadd_gt {s t m n : Nat} {X Y zs : List (word α)} {l : Nat} (hs : s ≤ 1) (ht : t ≤ 1) (hst : s ≠ t) (hmn : n < m)
    (cX : n2mw (b_val X) = X) (cY : n2mw (b_val Y) = Y) (vX : b_val X = m) (vY : b_val Y = n) (hle : Y.length ≤ X.length)
    (hz : X.length + Y.length < zs.length) (hD : 2 * zs.length + 1 < dimword α)
    (hl : 3 * X.length + 2 * Y.length + 4 ≤ l) :
    b_AddOK (n2w (2 * X.length + s)) (n2w (2 * Y.length + t)) X Y zs l (3 * X.length + 2 * Y.length + 4) (b_iv s m + b_iv t n) := by
  have a1 := b_hd_and (α := α) (k := X.length) hs (by omega)
  have a2 := b_hd_and (α := α) (k := Y.length) ht (by omega)
  have a3 := b_hd_shr (α := α) (k := X.length) hs (by omega)
  have a4 := b_hd_shr (α := α) (k := Y.length) ht (by omega)
  have hne : (n2w s : word α) ≠ n2w t := b_ne (by omega) (by omega) hst
  obtain ⟨l1, q1, q2⟩ := b_compare cX cY (l := l) (by omega) (by omega) (by omega)
  replace q2 : mc_compare (l, n2w X.length, n2w Y.length, X, Y) = _ ∧ mc_compare_pre _ := q2
  rw [vX, vY, b_cmp_gt hmn] at q2
  have hsum : b_iv s m + b_iv t n = b_iv s (m - n) := by unfold b_iv; split <;> split <;> omega
  obtain ⟨i1, i2⟩ := b_i2mw (α := α) (s := s) (m := m - n) hs (by omega)
  unfold b_AddOK
  rw [hsum, i1, i2]
  obtain ⟨l', r1', r2', r8', r9', rest, k1, k2, k3, k4⟩ := b_mc_sub X Y zs l1 (n2w 0) (n2w 0) hle (by omega) (by omega) (by omega) (by omega)
  rw [vX, vY] at k2 k3
  have := b_len_le k2
  have a5 := b_hd_shl (α := α) (k := (n2mw (m - n) : List (word α)).length) (b := s) (by omega)
  have h20 : (n2w 2 : word α) ≠ n2w 0 := b_ne (by omega) (by omega) (by omega)
  have h21 : (n2w 2 : word α) ≠ n2w 1 := b_ne (by omega) (by omega) (by omega)
  refine ⟨l', rest, by omega, k2, b_done (c := mc_compare_pre _ ∧ mc_sub_pre _) ?_ ⟨q2.2, k4⟩⟩
  simp only [↓reduceIte, a1, a2, a3, a4, hne, q2.1, h20, b_iadd2b _ _ _ _ _ h21, k3, b_iadd3, a5]

theorem b_iadd (s t m n : Nat) (zs : List (word α)) (l : Nat) (hs : s ≤ 1) (ht : t ≤ 1) (hsm : s = 1 → m ≠ 0)
    (hz : (n2mw m : List (word α)).length + (n2mw n : List (word α)).length < zs.length)
    (hD : 2 * zs.length + 1 < dimword α)
    (hl : 3 * (n2mw m : List (word α)).length + 2 * (n2mw n : List (word α)).length + 4 ≤ l) :
    b_AddOK (n2w (2 * (n2mw m : List (word α)).length + s)) (n2w (2 * (n2mw n : List (word α)).length + t)) (n2mw m) (n2mw n) zs l
      (3 * (n2mw m : List (word α)).length + 2 * (n2mw n : List (word α)).length + 4) (b_iv s m + b_iv t n) := by
  have cX := b_canon_n2mw (α := α) m
  have cY := b_canon_n2mw (α := α) n
  have vX := b_val_n2mw (α := α) m
  have vY := b_val_n2mw (α := α) n
  by_cases hst : s = t
  · subst hst
    exact b_iadd_same hs hsm cX cY vX vY hz hD hl
  · rcases Nat.lt_trichotomy m n with hmn | hmn | hmn
    · exact b_iadd_lt hs ht hst hmn cX cY vX vY (b_len_mono (by omega)) hz hD hl
    · obtain ⟨l1, q1, q2⟩ := b_compare cX cY (l := l) (by omega) (by omega) (by omega)
      replace q2 : mc_compare (l, _, _, _, _) = _ ∧ mc_compare_pre _ := q2
      rw [vX, vY, b_cmp_eq hmn] at q2
      have a1 := b_hd_and (α := α) (k := (n2mw m : List (word α)).length) hs (by omega)
      have a2 := b_hd_and (α := α) (k := (n2mw n : List (word α)).length) ht (by omega)
      have a3 := b_hd_shr (α := α) (k := (n2mw m : List (word α)).length) hs (by omega)
      have a4 := b_hd_shr (α := α) (k := (n2mw n : List (word α)).length) ht (by omega)
      have hne : (n2w s : word α) ≠ n2w t := b_ne (by omega) (by omega) hst
      have hsum : b_iv s m + b_iv t n = 0 := by unfold b_iv; split <;> split <;> omega
      obtain ⟨i1, i2⟩ := b_i2mw0 (α := α)
      unfold b_AddOK
      rw [hsum, i1, i2]
      refine ⟨l1, zs, by omega, rfl, b_done (c := mc_compare_pre _) ?_ q2.2⟩
      simp only [↓reduceIte, a1, a2, a3, a4, hne, q2.1, List.nil_append]
    · exact b_iadd_gt hs ht hst hmn cX cY vX vY (b_len_mono (by omega)) hz hD hl

end
end Aux.M12PartD
