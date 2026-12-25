import CakeML.Aux.M12PartD.Big6

/-! Functional correctness of the `mc_multiword` routines: one step of long division. -/

open Classical
noncomputable section
namespace Aux.M12PartD
open HOL mc_multiword

theorem b_lex {D x y a c : Nat} (hx : x < D) (h : a < c) : x + D * a < y + D * c := by
  have : D * (a + 1) ≤ D * c := Nat.mul_le_mul_left _ h
  rw [Nat.mul_add] at this
  omega

section
variable {α : Type}

/-! guessing a quotient digit -/

theorem b_cmp3 (p0 p1 p2 u0 u1 u2 : word α) : ∃ c : word α, mc_cmp3 (p0, p1, p2, u0, u1, u2) = (c, p0, p1, p2, u0, u1, u2) ∧
    (c = n2w 0 ↔ w2n p0 + dimword α * (w2n p1 + dimword α * w2n p2) ≤ w2n u0 + dimword α * (w2n u1 + dimword α * w2n u2)) := by
  have h10 := b_10 (α := α)
  have ne : ∀ {x y : word α}, x ≠ y → w2n x ≠ w2n y := fun h e => h (b_ext e)
  have a0 := b_lt p0
  have a1 := b_lt p1
  have c0 := b_lt u0
  have c1 := b_lt u1
  by_cases e2 : p2 = u2
  · subst e2
    by_cases e1 : p1 = u1
    · subst e1
      by_cases e0 : p0 = u0
      · subst e0
        exact ⟨n2w 0, by simp only [mc_cmp3, ↓reduceIte], ⟨fun _ => Nat.le_refl _, fun _ => rfl⟩⟩
      · by_cases h : word_lo u0 p0
        · refine ⟨n2w 1, by simp only [mc_cmp3, ↓reduceIte, e0, h], ⟨fun e => absurd e h10, fun e => ?_⟩⟩
          have h' : w2n u0 < w2n p0 := h
          omega
        · refine ⟨n2w 0, by simp only [mc_cmp3, ↓reduceIte, e0, h], ⟨fun _ => ?_, fun _ => rfl⟩⟩
          have h' : ¬ w2n u0 < w2n p0 := h
          omega
    · have := ne e1
      by_cases h : word_lo u1 p1
      · refine ⟨n2w 1, by simp only [mc_cmp3, ↓reduceIte, e1, h], ⟨fun e => absurd e h10, fun e => ?_⟩⟩
        have h' : w2n u1 < w2n p1 := h
        have := b_lex (y := w2n p0) c0 (show w2n u1 + dimword α * w2n p2 < w2n p1 + dimword α * w2n p2 by omega)
        omega
      · refine ⟨n2w 0, by simp only [mc_cmp3, ↓reduceIte, e1, h], ⟨fun _ => ?_, fun _ => rfl⟩⟩
        have h' : ¬ w2n u1 < w2n p1 := h
        have := b_lex (y := w2n u0) a0 (show w2n p1 + dimword α * w2n p2 < w2n u1 + dimword α * w2n p2 by omega)
        omega
  · have := ne e2
    by_cases h : word_lo u2 p2
    · refine ⟨n2w 1, by simp only [mc_cmp3, ↓reduceIte, e2, h], ⟨fun e => absurd e h10, fun e => ?_⟩⟩
      have h' : w2n u2 < w2n p2 := h
      have := b_lex (y := w2n p0) c0 (b_lex (y := w2n p1) c1 h')
      omega
    · refine ⟨n2w 0, by simp only [mc_cmp3, ↓reduceIte, e2, h], ⟨fun _ => ?_, fun _ => rfl⟩⟩
      have h' : ¬ w2n u2 < w2n p2 := h
      have := b_lex (y := w2n u0) a0 (b_lex (y := w2n u1) a1 (show w2n p2 < w2n u2 by omega))
      omega

theorem b_cmp_mul2 (q v0 v1 u0 u1 u2 : word α) : ∃ c : word α, mc_cmp_mul2 (q, v0, v1, u0, u1, u2) = (c, q, v0, v1, u0, u1, u2) ∧
    (c = n2w 0 ↔ w2n q * (w2n v0 + dimword α * w2n v1) ≤ w2n u0 + dimword α * (w2n u1 + dimword α * w2n u2)) := by
  have hD := b_D (α := α)
  have h0 : w2n (n2w 0 : word α) = 0 := b_w2n (by omega)
  obtain ⟨p0, h, e1, e2⟩ := b_smul q (n2w 0) v0
  obtain ⟨p1, p2, e3, e4⟩ := b_smul q h v1
  obtain ⟨c, e5, e6⟩ := b_cmp3 p0 p1 p2 u0 u1 u2
  refine ⟨c, by simp only [mc_cmp_mul2, mc_mul_by_single2, e1, e3, e5], ?_⟩
  rw [e6, h0] at *
  have : w2n p0 + dimword α * (w2n p1 + dimword α * w2n p2) = w2n q * (w2n v0 + dimword α * w2n v1) := by
    rw [e4]; grind
  rw [this]

theorem b_cmp2 (r0 r2 r10 r11 : word α) : ∃ c : word α, mc_cmp2 (r0, r2, r10, r11) = (r0, c, r2, r10, r11) ∧
    (c = n2w 0 ↔ w2n r0 + dimword α * w2n r2 ≤ w2n r10 + dimword α * w2n r11) := by
  have h10 := b_10 (α := α)
  have ne : ∀ {x y : word α}, x ≠ y → w2n x ≠ w2n y := fun h e => h (b_ext e)
  have a0 := b_lt r0
  have c0 := b_lt r10
  by_cases e1 : r2 = r11
  · subst e1
    by_cases e0 : r0 = r10
    · subst e0
      exact ⟨n2w 0, by simp only [mc_cmp2, ↓reduceIte], ⟨fun _ => Nat.le_refl _, fun _ => rfl⟩⟩
    · by_cases h : word_lo r10 r0
      · refine ⟨n2w 1, by simp only [mc_cmp2, ↓reduceIte, e0, h], ⟨fun e => absurd e h10, fun e => ?_⟩⟩
        have h' : w2n r10 < w2n r0 := h
        omega
      · refine ⟨n2w 0, by simp only [mc_cmp2, ↓reduceIte, e0, h], ⟨fun _ => ?_, fun _ => rfl⟩⟩
        have h' : ¬ w2n r10 < w2n r0 := h
        omega
  · have := ne e1
    by_cases h : word_lo r11 r2
    · refine ⟨n2w 1, by simp only [mc_cmp2, ↓reduceIte, e1, h], ⟨fun e => absurd e h10, fun e => ?_⟩⟩
      have := b_lex (y := w2n r0) c0 (show w2n r11 < w2n r2 from h)
      omega
    · refine ⟨n2w 0, by simp only [mc_cmp2, ↓reduceIte, e1, h], ⟨fun _ => ?_, fun _ => rfl⟩⟩
      have h' : ¬ w2n r11 < w2n r2 := h
      have := b_lex (y := w2n r10) a0 (show w2n r2 < w2n r11 by omega)
      omega

theorem b_div_test (v0 v1 u0 u1 u2 : word α) (t U : Nat) (ht : t = w2n v0 + dimword α * w2n v1)
    (hU : U = w2n u0 + dimword α * (w2n u1 + dimword α * w2n u2)) :
    ∀ (n l : Nat) (q : word α), w2n q = n → (∀ Q, Q < dimword α → Q * t ≤ U → Q ≤ n) → n ≤ l →
    ∃ l' q', l ≤ l' + n ∧ w2n q' * t ≤ U ∧ (∀ Q, Q < dimword α → Q * t ≤ U → Q ≤ w2n q') ∧
      (mc_div_test (l, q, v0, v1, u0, u1, u2) = (l', q', v0, v1, u0, u1, u2) ∧
       mc_div_test_pre (l, q, v0, v1, u0, u1, u2)) := by
  have hD := b_D (α := α)
  have hw0 : w2n (n2w 0 : word α) = 0 := b_w2n (by omega)
  intro n
  induction n with
  | zero =>
    intro l q hq hQ hl
    obtain ⟨c, e1, e2⟩ := b_cmp_mul2 q v0 v1 u0 u1 u2
    rw [← ht, ← hU, hq, Nat.zero_mul] at e2
    have hc := e2.2 (Nat.zero_le _)
    subst hc
    refine ⟨l, q, by omega, by rw [hq, Nat.zero_mul]; exact Nat.zero_le _, by rw [hq]; exact hQ,
      b_done' (f := mc_div_test_step) ?_ ?_⟩
    · simp only [mc_div_test_step, e1, ↓reduceIte]
    · simp only [mc_div_test_step, e1, ↓reduceIte]; trivial
  | succ n ih =>
    intro l q hq hQ hl
    obtain ⟨c, e1, e2⟩ := b_cmp_mul2 q v0 v1 u0 u1 u2
    rw [← ht, ← hU] at e2
    by_cases hc : c = n2w 0
    · have h3 := e2.1 hc
      subst hc
      refine ⟨l, q, by omega, h3, by rw [hq]; exact hQ, b_done' (f := mc_div_test_step) ?_ ?_⟩
      · simp only [mc_div_test_step, e1, ↓reduceIte]
      · simp only [mc_div_test_step, e1, ↓reduceIte]; trivial
    · have h3 : ¬ w2n q * t ≤ U := fun h => hc (e2.2 h)
      have hq0 : q ≠ n2w 0 := fun e => by rw [e, hw0] at hq; omega
      have hs : mc_sub1 q = n2w n := by
        unfold mc_sub1
        rw [if_neg hq0, ← b_n2w q, hq, b_sub]
      have hqn : n + 1 < dimword α := by have := b_lt q; omega
      have hwn : w2n (n2w n : word α) = n := b_w2n (by omega)
      have hQ' : ∀ Q, Q < dimword α → Q * t ≤ U → Q ≤ n := by
        intro Q h1 h2
        have := hQ Q h1 h2
        rcases Nat.lt_or_ge n Q with h4 | h4
        · exfalso; apply h3; rw [hq, show n + 1 = Q by omega]; exact h2
        · exact h4
      obtain ⟨lo, hi, m1, m2⟩ := b_smuladd (n2w n) (n2w 0) v1 (n2w 0)
      rw [hw0, hwn] at m2
      have hv1 := b_lt v1
      have hlt := b_mul_lt (n2w n) v1
      rw [hwn] at hlt
      have hhi : w2n hi + 1 < dimword α := by
        rcases Nat.lt_or_ge (w2n hi + 1) (dimword α) with h | h
        · exact h
        · exfalso
          have : dimword α * dimword α ≤ dimword α * (w2n hi + 1) := Nat.mul_le_mul_left _ h
          rw [Nat.mul_add] at this
          omega
      have hhi' : w2n (hi + n2w 1) = w2n hi + 1 := by
        rw [← b_n2w hi, b_add, b_w2n hhi, b_w2n (by omega)]
      obtain ⟨c', f1, f2⟩ := b_cmp2 lo (hi + n2w 1) u1 u2
      rw [hhi'] at f2
      by_cases hc' : c' = n2w 0
      · have f3 := f2.1 hc'
        subst hc'
        refine ⟨l, n2w n, by omega, ?_, by rw [hwn]; exact hQ', b_done' (f := mc_div_test_step) ?_ ?_⟩
        · rw [hwn, ht, hU]
          have g1 : n * w2n v0 ≤ dimword α * dimword α := Nat.mul_le_mul (by omega) (Nat.le_of_lt (b_lt v0))
          have g2 : dimword α * (n * w2n v1 + dimword α) ≤ dimword α * (w2n u1 + dimword α * w2n u2) :=
            Nat.mul_le_mul_left _ (by rw [Nat.mul_add] at f3; omega)
          rw [Nat.mul_add] at g2
          rw [show n * (w2n v0 + dimword α * w2n v1) = n * w2n v0 + dimword α * (n * w2n v1) by grind]
          omega
        · simp only [mc_div_test_step, e1, ↓reduceIte, hc, hs, m1, f1]
        · simp only [mc_div_test_step, e1, ↓reduceIte, hc, hs, m1, f1]; exact ⟨trivial, trivial⟩
      · obtain ⟨l', q', g1, g2, g3, g4⟩ := ih (l - 1) (n2w n) hwn hQ' (by omega)
        refine ⟨l', q', by omega, g2, g3, b_step' (f := mc_div_test_step) (x' := (l - 1, n2w n, v0, v1, u0, u1, u2)) ?_ ?_ g4⟩
        · simp only [mc_div_test_step, e1, ↓reduceIte, hc, hs, m1, f1, hc']
        · simp only [mc_div_test_step, e1, ↓reduceIte, hc, hs, m1, f1, hc']; exact ⟨⟨trivial, trivial⟩, by omega⟩

theorem b_div_guess (v0 v1 u0 u1 u2 : word α) (t U l : Nat) (ht : t = w2n v0 + dimword α * w2n v1)
    (hU : U = w2n u0 + dimword α * (w2n u1 + dimword α * w2n u2)) (hl : dimword α ≤ l) :
    ∃ l' q', l ≤ l' + dimword α ∧ w2n q' * t ≤ U ∧ (∀ Q, Q < dimword α → Q * t ≤ U → Q ≤ w2n q') ∧
      (mc_div_guess (l, v0, v1, u0, u1, u2) = (l', q', v0, v1, u0, u1, u2) ∧
       mc_div_guess_pre (l, v0, v1, u0, u1, u2)) := by
  have hD := b_D (α := α)
  have key : ∃ q r, mc_div_r1 (u1, v1, u2) = (q, v1, r) ∧ mc_div_r1_pre (u1, v1, u2) ∧
      (∀ Q, Q < dimword α → Q * t ≤ U → Q ≤ w2n q) := by
    by_cases h : word_lo u2 v1
    · obtain ⟨p, q, r, e1, e2, e3⟩ := b_sdiv u1 u2 v1 h
      unfold mc_single_div at e1
      simp only [Prod.mk.injEq, and_true] at e1
      refine ⟨q, r, ?_, ?_, ?_⟩
      · simp only [mc_div_r1, ↓reduceIte, h, e1.1, e1.2]
      · unfold mc_div_r1_pre; rw [if_pos h]; exact p
      · intro Q _ hQ
        rcases Nat.lt_or_ge (w2n q) Q with h4 | h4
        · exfalso
          -- `Q * v1` is at most `u2 u1`
          have g1 : Q * w2n v1 ≤ w2n u2 * dimword α + w2n u1 := by
            rcases Nat.lt_or_ge (w2n u2 * dimword α + w2n u1) (Q * w2n v1) with g | g
            · exfalso
              have g2 := b_lex (y := Q * w2n v0) (b_lt u0) g
              rw [ht, hU] at hQ
              have : Q * (w2n v0 + dimword α * w2n v1) = Q * w2n v0 + dimword α * (Q * w2n v1) := by grind
              have : dimword α * (w2n u1 + dimword α * w2n u2) = dimword α * (w2n u2 * dimword α + w2n u1) := by grind
              omega
            · exact g
          have g2 : (w2n q + 1) * w2n v1 ≤ Q * w2n v1 := Nat.mul_le_mul_right _ h4
          rw [Nat.add_mul] at g2
          omega
        · exact h4
    · refine ⟨~~~(n2w 0), u2, ?_, ?_, ?_⟩
      · simp only [mc_div_r1, ↓reduceIte, h]
      · unfold mc_div_r1_pre; rw [if_neg h]; trivial
      · intro Q hQ _
        have := b_not (n2w 0 : word α)
        rw [b_w2n (show 0 < dimword α by omega)] at this
        omega
  obtain ⟨q, r, k1, k2, k3⟩ := key
  have hq := b_lt q
  obtain ⟨l', q', g1, g2, g3, g4⟩ := b_div_test v0 v1 u0 u1 u2 t U ht hU (w2n q) (l - 1) q rfl k3 (by omega)
  refine ⟨l', q', by omega, g2, g3, b_done' (f := mc_div_guess_step) ?_ ?_⟩
  · simp only [mc_div_guess_step, k1, g4.1]
  · simp only [mc_div_guess_step, k1]; exact ⟨k2, g4.2, by omega⟩

/-! correcting the guess -/

/-- the outcome of comparing from the least significant digit upwards -/
def b_adj (f : word α) (X Z : Nat) : word α := if X = Z then f else if Z < X then n2w 1 else n2w 0

theorem b_adj_cmp (p z f : word α) : mc_adj_cmp (p, z, f) = (p, z, b_adj f (w2n p) (w2n z)) := by
  unfold mc_adj_cmp b_adj
  by_cases h : p = z
  · subst h; simp only [↓reduceIte]
  · have h1 : w2n p ≠ w2n z := fun e => h (b_ext e)
    simp only [↓reduceIte, h, h1]
    by_cases h2 : w2n z < w2n p
    · rw [if_pos (show word_lo z p from h2), if_pos h2]
    · rw [if_neg (show ¬ word_lo z p from h2), if_neg h2]

theorem b_adj_adj (f p z : word α) (X Z : Nat) :
    b_adj (b_adj f (w2n p) (w2n z)) X Z = b_adj f (w2n p + dimword α * X) (w2n z + dimword α * Z) := by
  have hp := b_lt p
  have hz := b_lt z
  rcases Nat.lt_trichotomy X Z with h | h | h
  · have := b_lex (y := w2n z) hp h
    unfold b_adj
    rw [if_neg (show X ≠ Z by omega), if_neg (show ¬ Z < X by omega), if_neg (by omega), if_neg (by omega)]
  · subst h
    unfold b_adj
    simp only [↓reduceIte, Nat.add_right_cancel_iff, Nat.add_lt_add_iff_right]
  · have := b_lex (y := w2n p) hz h
    unfold b_adj
    rw [if_neg (show X ≠ Z by omega), if_pos (show Z < X by omega), if_neg (by omega), if_pos (by omega)]

theorem b_mod_step {D lo W n : Nat} (h : lo < D) : (lo + D * W) % D ^ (n + 1) = lo + D * (W % D ^ n) := by
  rw [Nat.pow_succ', Nat.mod_mul, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h, Nat.add_mul_div_left _ _ (by omega),
    Nat.div_eq_of_lt h, Nat.zero_add]

theorem b_adjust_aux (d q : word α) : ∀ (n : Nat) (ys1 ys2 zs1 zs2 zs3 : List (word α)) (l : Nat) (k1 k2 f z : word α),
    ys2.length = n → zs2.length = n → ys1.length + n < dimword α → zs1.length + n + 1 < dimword α → n ≤ l →
    (mc_adjust_aux (l, k1, d, q, f, n2w (ys1.length + n), n2w zs1.length, n2w ys1.length, k2, ys1 ++ ys2, zs1 ++ zs2 ++ z :: zs3) =
      (l - n, d, q, b_adj f (w2n q * ((w2n d * b_val ys2 + w2n k1) % dimword α ^ n) + w2n k2) (b_val zs2 + dimword α ^ n * w2n z),
        n2w (ys1.length + n), n2w (zs1.length + n + 1), n2w (ys1.length + n), ys1 ++ ys2, zs1 ++ zs2 ++ z :: zs3) ∧
     mc_adjust_aux_pre (l, k1, d, q, f, n2w (ys1.length + n), n2w zs1.length, n2w ys1.length, k2, ys1 ++ ys2, zs1 ++ zs2 ++ z :: zs3))
  | 0, ys1, ys2, zs1, zs2, zs3, l, k1, k2, f, z, hy, hz, hD1, hD2, hl => by
    obtain rfl := List.length_eq_zero_iff.1 hy
    obtain rfl := List.length_eq_zero_iff.1 hz
    have hw : w2n (n2w zs1.length : word α) = zs1.length := b_w2n (by omega)
    have h1 : HOL.EL zs1.length (zs1 ++ [] ++ z :: zs3) = z := b_EL (xs := zs1) (ys := zs3) (by simp) rfl
    refine b_done' (f := mc_adjust_aux_step) ?_ ?_
    · simp only [mc_adjust_aux_step, Nat.add_zero, ↓reduceIte, hw, h1, b_adj_cmp, b_add, Nat.pow_zero, Nat.mod_one, Nat.mul_zero,
        Nat.zero_add, b_val, Nat.one_mul, Nat.sub_zero]
    · simp only [mc_adjust_aux_step, Nat.add_zero, ↓reduceIte, hw]
      simp
  | n + 1, ys1, ys2, zs1, zs2, zs3, l, k1, k2, f, z, hy, hz, hD1, hD2, hl => by
    obtain ⟨y, ys2, rfl, hy'⟩ := b_cons hy
    obtain ⟨z0, zs2, rfl, hz'⟩ := b_cons hz
    obtain ⟨lo, hi, e1, e2⟩ := b_smul d k1 y
    obtain ⟨p, p', e3, e4⟩ := b_smul q k2 lo
    have h0 : (n2w (ys1.length + (n + 1)) : word α) ≠ n2w ys1.length := b_ne (by omega) (by omega) (by omega)
    have hw : w2n (n2w zs1.length : word α) = zs1.length := b_w2n (by omega)
    have hw' : w2n (n2w ys1.length : word α) = ys1.length := b_w2n (by omega)
    have h1 : HOL.EL zs1.length (zs1 ++ z0 :: zs2 ++ z :: zs3) = z0 := b_EL (xs := zs1) (ys := zs2 ++ z :: zs3) (by simp) rfl
    have h2 : HOL.EL ys1.length (ys1 ++ y :: ys2) = y := b_EL (xs := ys1) (ys := ys2) (by simp) rfl
    have ih := b_adjust_aux d q n (ys1 ++ [y]) ys2 (zs1 ++ [z0]) zs2 zs3 (l - 1) hi p' (b_adj f (w2n p) (w2n z0)) z hy' hz'
      (by simp; omega) (by simp; omega) (by omega)
    have hX : w2n q * ((w2n d * b_val (y :: ys2) + w2n k1) % dimword α ^ (n + 1)) + w2n k2 =
        w2n p + dimword α * (w2n q * ((w2n d * b_val ys2 + w2n hi) % dimword α ^ n) + w2n p') := by
      have : w2n d * b_val (y :: ys2) + w2n k1 = w2n lo + dimword α * (w2n d * b_val ys2 + w2n hi) := by
        simp only [b_val]; grind
      rw [this, b_mod_step (b_lt lo)]
      grind
    have hZ : b_val (z0 :: zs2) + dimword α ^ (n + 1) * w2n z = w2n z0 + dimword α * (b_val zs2 + dimword α ^ n * w2n z) := by
      simp only [b_val, Nat.pow_succ]; grind
    rw [hX, hZ, ← b_adj_adj]
    simp only [List.length_append, List.length_singleton, List.append_assoc, List.nil_append, List.cons_append] at ih
    simp only [List.append_assoc, List.cons_append]
    rw [show l - (n + 1) = l - 1 - n by omega, show zs1.length + (n + 1) + 1 = zs1.length + 1 + n + 1 by omega,
        show ys1.length + (n + 1) = ys1.length + 1 + n by omega]
    rw [show ys1.length + (n + 1) = ys1.length + 1 + n by omega] at h0
    simp only [List.append_assoc, List.cons_append] at h1
    refine b_step' (f := mc_adjust_aux_step) ?_ ?_ ih
    · simp only [mc_adjust_aux_step, ↓reduceIte, h0, hw, hw', h1, h2, e1, e3, b_adj_cmp, b_add]
    · simp only [mc_adjust_aux_step, ↓reduceIte, h0, hw, hw', h2, e1, List.length_append, List.length_cons]
      exact ⟨⟨⟨⟨by omega, trivial⟩, trivial⟩, by omega⟩, by omega⟩

theorem b_div_adjust (d q z : word α) (ys zs1 zs2 zs3 : List (word α)) (l : Nat) (hz : zs2.length = ys.length)
    (hD : zs1.length + ys.length + 1 < dimword α) (hl : ys.length + 1 ≤ l) (hV : w2n d * b_val ys < dimword α ^ ys.length) :
    ∃ q' : word α, w2n q' = (if b_val (zs2 ++ [z]) < w2n q * (w2n d * b_val ys) then w2n q - 1 else w2n q) ∧
    (mc_div_adjust (l, d, q, n2w ys.length, n2w zs1.length, ys, zs1 ++ zs2 ++ z :: zs3) =
      (l - 1 - ys.length, d, q', n2w ys.length, n2w (zs1.length + ys.length + 1), n2w ys.length, ys, zs1 ++ zs2 ++ z :: zs3) ∧
     mc_div_adjust_pre (l, d, q, n2w ys.length, n2w zs1.length, ys, zs1 ++ zs2 ++ z :: zs3)) := by
  have h10 := b_10 (α := α)
  have hw0 : w2n (n2w 0 : word α) = 0 := b_w2n (by omega)
  have A := b_adjust_aux d q ys.length [] ys zs1 zs2 zs3 (l - 1) (n2w 0) (n2w 0) (n2w 0) z rfl hz (by simp; omega) (by omega) (by omega)
  simp only [List.length_nil, List.nil_append, Nat.zero_add, hw0, Nat.add_zero, Nat.mod_eq_of_lt hV] at A
  rw [b_val_snoc, hz]
  revert A
  generalize b_val zs2 + dimword α ^ ys.length * w2n z = Z
  generalize hR : w2n d * b_val ys = V
  intro A
  by_cases hq : q = n2w 0
  · subst hq
    refine ⟨n2w 0, by rw [hw0, Nat.zero_mul, if_neg (by omega)], b_done' (f := mc_div_adjust_step) ?_ ?_⟩
    · simp only [mc_div_adjust_step, A.1, ↓reduceIte]
    · simp only [mc_div_adjust_step, A.1, ↓reduceIte]; exact ⟨A.2, by omega⟩
  · by_cases hlt : Z < w2n q * V
    · have hf : b_adj (n2w 0 : word α) (w2n q * V) Z = n2w 1 := by
        unfold b_adj; rw [if_neg (by omega), if_pos hlt]
      rw [hf] at A
      refine ⟨q - n2w 1, ?_, b_done' (f := mc_div_adjust_step) ?_ ?_⟩
      · rw [if_pos hlt]
        have h1 : w2n q ≠ 0 := fun e => hq (b_zero.2 e)
        have h2 := b_lt q
        rw [show q - n2w 1 = n2w (w2n q - 1) by
          conv => lhs; rw [← b_n2w q]
          exact b_sub' (by omega)]
        exact b_w2n (by omega)
      · simp only [mc_div_adjust_step, A.1, ↓reduceIte, hq, h10]
      · simp only [mc_div_adjust_step, A.1, ↓reduceIte, hq, h10]; exact ⟨A.2, by omega⟩
    · have hf : b_adj (n2w 0 : word α) (w2n q * V) Z = n2w 0 := by
        unfold b_adj; rw [if_neg hlt]; split <;> rfl
      rw [hf] at A
      refine ⟨q, by rw [if_neg hlt], b_done' (f := mc_div_adjust_step) ?_ ?_⟩
      · simp only [mc_div_adjust_step, A.1, ↓reduceIte, hq]
      · simp only [mc_div_adjust_step, A.1, ↓reduceIte, hq]; exact ⟨A.2, by omega⟩

end
end Aux.M12PartD
