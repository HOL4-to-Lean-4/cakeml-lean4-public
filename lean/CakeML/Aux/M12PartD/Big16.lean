import CakeML.Aux.M12PartD.Big15

/-! Functional correctness of the `mc_multiword` routines: signed division. -/

open Classical
noncomputable section
namespace Aux.M12PartD
open HOL mc_multiword

section
variable {α : Type}

/-- rounding the quotient and setting its header -/
theorem b_idiv0_div (E rm : Nat) (X Y R rest : List (word α)) (r11 : word α) (l : Nat) (hE : E ≤ 1)
    (hrm : (n2mw rm : List (word α)).length < dimword α)
    (hX : (n2mw (b_val R) : List (word α)).length < (R ++ rest).length) (hD : 2 * (R ++ rest).length + 1 < dimword α)
    (hl : (R ++ rest).length + (n2mw (b_val R) : List (word α)).length + 2 ≤ l) :
    ∃ l' rest', l ≤ l' + ((R ++ rest).length + (n2mw (b_val R) : List (word α)).length + 2) ∧
      ((i2mw (b_iv E (if E = 1 ∧ rm ≠ 0 then b_val R + 1 else b_val R))).2 ++ rest').length = (R ++ rest).length ∧
      (mc_idiv0 (l, n2w R.length, n2w 0, n2w (n2mw rm : List (word α)).length, r11, n2w E, X, Y, R ++ rest) =
        (l', mc_header (i2mw (b_iv E (if E = 1 ∧ rm ≠ 0 then b_val R + 1 else b_val R)) : Prop × List (word α)), X, Y,
          (i2mw (b_iv E (if E = 1 ∧ rm ≠ 0 then b_val R + 1 else b_val R))).2 ++ rest') ∧
       mc_idiv0_pre (l, n2w R.length, n2w 0, n2w (n2mw rm : List (word α)).length, r11, n2w E, X, Y, R ++ rest)) := by
  rw [List.length_append] at hX hD hl ⊢
  obtain ⟨l1, r8', pad, f1, f2, f3⟩ := b_fix R.length R rest (l - 1) (n2w R.length) rfl (by omega) (by omega)
  replace f3 : mc_fix _ = _ ∧ mc_fix_pre _ := f3
  have hz : R ++ rest = n2mw (b_val R) ++ (pad ++ rest) := by rw [← List.append_assoc, ← f2]
  have hzl := congrArg List.length hz
  rw [List.length_append, List.length_append] at hzl
  have hne : pad ++ rest ≠ [] := fun e => by rw [e, List.length_nil] at hzl; omega
  obtain ⟨l2, rest', g1, g2, g3⟩ := b_add1_call E (n2mw rm : List (word α)).length (b_val R) (pad ++ rest) l1 hE hrm hne (by omega) (by omega)
  have hite : (if E = 1 ∧ (n2mw rm : List (word α)).length ≠ 0 then b_val R + 1 else b_val R) =
      if E = 1 ∧ rm ≠ 0 then b_val R + 1 else b_val R :=
    ite_congr (congrArg (E = 1 ∧ ·) (b_len_zero rm)) (fun _ => rfl) (fun _ => rfl)
  rw [hite] at g2 g3
  rw [← hz] at g3
  have hlen := g2
  rw [List.length_append] at hlen
  obtain ⟨i1, i2⟩ := b_hdr (α := α) (s := E) (m := if E = 1 ∧ rm ≠ 0 then b_val R + 1 else b_val R) hE (by omega)
  rw [i1, i2]
  refine ⟨l2, rest', by omega, by omega, ?_⟩
  by_cases h0 : (n2w (n2mw (if E = 1 ∧ rm ≠ 0 then b_val R + 1 else b_val R) : List (word α)).length : word α) = n2w 0
  · refine b_done' ?_ ?_
    · simp only [↓reduceIte, f3.1, g3.1, h0]
    · simp only [↓reduceIte, f3.1, g3.1, h0]
      exact ⟨⟨f3.2, by omega⟩, g3.2⟩
  · refine b_done' ?_ ?_
    · simp only [↓reduceIte, f3.1, g3.1, h0]
    · simp only [↓reduceIte, f3.1, g3.1, h0]
      exact ⟨⟨f3.2, by omega⟩, g3.2⟩

/-- correcting the remainder and setting its header -/
theorem b_idiv0_mod (E t : Nat) (X Y R rest : List (word α)) (l : Nat) (hE : E ≤ 1) (ht : t ≤ 1) (hR : R.length = Y.length)
    (hlt : b_val R < b_val Y) (hD : 2 * (R ++ rest).length + 1 < dimword α) (hD' : Y.length + 2 < dimword α)
    (hl : 2 * Y.length + 2 ≤ l) :
    ∃ l' rest', l ≤ l' + (2 * Y.length + 2) ∧
      ((i2mw (b_iv t (if E = 1 ∧ b_val R ≠ 0 then b_val Y - b_val R else b_val R))).2 ++ rest').length = (R ++ rest).length ∧
      (mc_idiv0 (l, n2w R.length, n2w 1, n2w (n2mw (b_val R) : List (word α)).length, n2w (2 * Y.length + t), n2w E, X, Y, R ++ rest) =
        (l', mc_header (i2mw (b_iv t (if E = 1 ∧ b_val R ≠ 0 then b_val Y - b_val R else b_val R)) : Prop × List (word α)), X, Y,
          (i2mw (b_iv t (if E = 1 ∧ b_val R ≠ 0 then b_val Y - b_val R else b_val R))).2 ++ rest') ∧
       mc_idiv0_pre (l, n2w R.length, n2w 1, n2w (n2mw (b_val R) : List (word α)).length, n2w (2 * Y.length + t), n2w E, X, Y, R ++ rest)) := by
  have h10 := b_10 (α := α)
  rw [List.length_append] at hD ⊢
  obtain ⟨l', rest', g1, g2, g3⟩ := b_sub_call E Y R rest l hE hR hlt hD' hl
  have hlen := g2
  rw [List.length_append] at hlen
  obtain ⟨i1, i2⟩ := b_hdr (α := α) (s := t) (m := if E = 1 ∧ b_val R ≠ 0 then b_val Y - b_val R else b_val R) ht (by omega)
  have s1 := b_hd_shr (α := α) (k := Y.length) ht (by omega)
  have s2 := b_hd_and (α := α) (k := Y.length) ht (by omega)
  have hh : ∀ r6 : word α, mc_idiv_mod_header (r6, n2w (2 * Y.length + t)) = if r6 = n2w 0 then n2w 0 else r6 <<< 1 + n2w t := by
    intro r6
    unfold mc_idiv_mod_header
    simp only [s2]
    by_cases h : r6 = n2w 0
    · rw [if_pos h, if_pos h, h]
    · rw [if_neg h, if_neg h]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 ht with e | e
      · subst e; rw [if_pos rfl]; exact (BitVec.add_zero _).symm
      · subst e; rw [if_neg h10]
  rw [i1, i2, ← hh]
  refine ⟨l', rest', g1, g2, b_done' ?_ ?_⟩
  · simp only [↓reduceIte, h10, s1, g3.1]
  · simp only [↓reduceIte, h10, s1]; exact g3.2

/-- the clock that `mc_idiv` needs -/
def b_idivK (α : Type) (n1 n2 n3 : Nat) : Nat := b_divK α n1 n2 + n3 + n1 + 2 * n2 + 2

theorem b_idiv (s t m n e : Nat) (zs : List (word α)) (l : Nat) (hs : s ≤ 1) (ht : t ≤ 1) (he : e = 0 ∨ e = 1) (hn : n ≠ 0)
    (hz : (n2mw m : List (word α)).length + (n2mw n : List (word α)).length < zs.length)
    (hD : 2 * zs.length + 1 < dimword α)
    (hl : b_idivK α (n2mw m : List (word α)).length (n2mw n : List (word α)).length zs.length ≤ l) :
    ∃ l' rest, l ≤ l' + b_idivK α (n2mw m : List (word α)).length (n2mw n : List (word α)).length zs.length ∧
      ((i2mw (if e = 0 then HOL.int_div (b_iv s m) (b_iv t n) else HOL.int_mod (b_iv s m) (b_iv t n))).2 ++ rest).length = zs.length ∧
      (mc_idiv (l, n2w e, n2w (2 * (n2mw m : List (word α)).length + s), n2w (2 * (n2mw n : List (word α)).length + t), n2mw m, n2mw n, zs) =
        (l', mc_header (i2mw (if e = 0 then HOL.int_div (b_iv s m) (b_iv t n) else HOL.int_mod (b_iv s m) (b_iv t n)) : Prop × List (word α)),
          n2mw m, n2mw n,
          (i2mw (if e = 0 then HOL.int_div (b_iv s m) (b_iv t n) else HOL.int_mod (b_iv s m) (b_iv t n))).2 ++ rest) ∧
       mc_idiv_pre (l, n2w e, n2w (2 * (n2mw m : List (word α)).length + s), n2w (2 * (n2mw n : List (word α)).length + t), n2mw m, n2mw n, zs)) := by
  have hE := b_sg_le s t
  obtain ⟨F1, F2⟩ := b_floor (m := m) hs ht hn
  rw [F1, F2]
  have hy0 := b_len_pos (α := α) hn
  have hml : (n2mw (m / n) : List (word α)).length ≤ (n2mw m : List (word α)).length := b_len_mono (Nat.div_le_self _ _)
  have hrl : (n2mw (m % n) : List (word α)).length ≤ (n2mw n : List (word α)).length :=
    b_len_mono (Nat.le_of_lt (Nat.mod_lt _ (Nat.pos_of_ne_zero hn)))
  have a1 := b_hd_shr (α := α) (k := (n2mw m : List (word α)).length) hs (by omega)
  have a2 := b_hd_shr (α := α) (k := (n2mw n : List (word α)).length) ht (by omega)
  have a3 := b_hd_xor2 (α := α) (k := (n2mw m : List (word α)).length) (j := (n2mw n : List (word α)).length) hs ht (by omega) (by omega)
  unfold b_idivK at hl ⊢
  obtain ⟨l1, R, rest, d1, d2, d3, d4, d5, d6⟩ := b_div (n2mw m) (n2mw n) zs l e he (b_canon_n2mw m) (b_canon_n2mw n)
    (fun h => hy0 (by rw [h]; rfl)) hz (by omega) (by omega)
  rw [b_val_n2mw, b_val_n2mw] at d3 d5
  have hmn := Nat.mod_lt m (Nat.pos_of_ne_zero hn)
  rcases he with rfl | rfl
  · rw [if_pos rfl] at d3 ⊢
    obtain ⟨l2, rest', k1, k2, k3, k4⟩ := b_idiv0_div (b_sg s t) (m % n) (n2mw m) (n2mw n) R rest (n2w (2 * (n2mw n : List (word α)).length + t)) l1 hE
      (by omega) (by rw [d3]; omega) (by omega) (by rw [d3]; omega)
    rw [d3] at k1 k2 k3
    refine ⟨l2, rest', by omega, by rw [k2, d2], b_done' ?_ ?_⟩
    · simp only [a1, a2, a3, d5, k3]
    · simp only [a1, a2, a3, d5]; exact ⟨d6, k4⟩
  · rw [if_neg (by omega)] at d3 ⊢
    obtain ⟨l2, rest', k1, k2, k3, k4⟩ := b_idiv0_mod (b_sg s t) t (n2mw m) (n2mw n) R rest l1 hE ht (d4 rfl)
      (by rw [d3, b_val_n2mw]; exact hmn) (by omega) (by omega) (by omega)
    rw [d3, b_val_n2mw] at k2 k3
    rw [d3] at k4
    refine ⟨l2, rest', by omega, by rw [k2, d2], b_done' ?_ ?_⟩
    · simp only [a1, a2, a3, d5, k3]
    · simp only [a1, a2, a3, d5]; exact ⟨d6, k4⟩

end
end Aux.M12PartD
