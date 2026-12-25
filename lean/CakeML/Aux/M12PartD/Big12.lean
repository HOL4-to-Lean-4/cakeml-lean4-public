import CakeML.Aux.M12PartD.Big11

/-! Functional correctness of the `mc_multiword` routines: `mc_div`. -/

open Classical
noncomputable section
namespace Aux.M12PartD
open HOL mc_multiword

section
variable {α : Type}

/-- the clock that `mc_div` needs -/
def b_divK (α : Type) (n1 n2 : Nat) : Nat := 2 * n1 + 2 * n2 + 9 + dimindex α + n1 * (dimword α + 2 * n2 + 4)

/-- `mc_div` computes the quotient (`e = 0`) or the remainder (`e = 1`) -/
def b_DivOK (X Y zs : List (word α)) (l e : Nat) : Prop :=
  ∃ l' R rest, l ≤ l' + b_divK α X.length Y.length ∧ (R ++ rest).length = zs.length ∧
    b_val R = (if e = 0 then b_val X / b_val Y else b_val X % b_val Y) ∧ (e = 1 → R.length = Y.length) ∧
    (mc_div (l, n2w X.length, n2w Y.length, n2w e, X, Y, zs) =
      (l', n2w R.length, n2w e, n2w (n2mw (b_val X % b_val Y) : List (word α)).length, X, Y, R ++ rest) ∧
     mc_div_pre (l, n2w X.length, n2w Y.length, n2w e, X, Y, zs))

theorem b_div_lt (X Y zs : List (word α)) (l e : Nat) (he : e = 0 ∨ e = 1) (cX : n2mw (b_val X) = X) (cY : n2mw (b_val Y) = Y)
    (hXY : X.length < Y.length) (hz : X.length + Y.length < zs.length) (hD : zs.length + 1 < dimword α)
    (hl : b_divK α X.length Y.length ≤ l) : b_DivOK X Y zs l e := by
  have hlt := b_len_lt cY hXY
  have h10 := b_10 (α := α)
  unfold b_divK at hl
  have hlo : word_lo (n2w X.length : word α) (n2w Y.length) := by
    unfold word_lo; rw [b_w2n (by omega), b_w2n (by omega)]; exact hXY
  unfold b_DivOK
  rw [Nat.mod_eq_of_lt hlt, Nat.div_eq_of_lt hlt, cX]
  rcases he with rfl | rfl
  · refine ⟨l, [], zs, by omega, rfl, rfl, fun h => absurd h (by omega), ?_⟩
    have e0 : mc_div0 (l, n2w X.length, n2w Y.length, n2w 0, X, Y, zs) = (l, n2w 0, n2w 0, n2w X.length, X, Y, zs) ∧
        mc_div0_pre (l, n2w X.length, n2w Y.length, n2w 0, X, Y, zs) :=
      b_done' (f := mc_div0_step) (by simp only [mc_div0_step, ↓reduceIte]) (by simp only [mc_div0_step, ↓reduceIte])
    refine b_done' ?_ ?_
    · simp only [↓reduceIte, hlo, e0.1, List.length_nil, List.nil_append]
    · simp only [↓reduceIte, hlo]; exact e0.2
  · obtain ⟨ws, zs3, hzs, hw⟩ : ∃ ws zs3, zs = ws ++ zs3 ∧ ws.length = Y.length :=
      ⟨zs.take Y.length, zs.drop Y.length, (List.take_append_drop _ _).symm, by rw [List.length_take]; omega⟩
    subst hzs
    simp only [List.length_append] at hz hD
    have m1 := b_mul_zero Y.length ws zs3 (l - 1) hw (by omega) (by omega)
    replace m1 : mc_mul_zero _ = _ ∧ _ := m1
    have hr : List.replicate Y.length (n2w 0 : word α) = List.replicate X.length (n2w 0) ++ List.replicate (Y.length - X.length) (n2w 0) := by
      rw [List.replicate_append_replicate]; congr 1; omega
    have m2 := b_copy_over [] X.length X (List.replicate X.length (n2w 0)) (List.replicate (Y.length - X.length) (n2w 0) ++ zs3) []
      (l - 1 - Y.length - 1) rfl (by simp) (by omega) (by omega)
    rw [List.append_nil, ← List.append_assoc, ← hr] at m2
    replace m2 : mc_copy_over _ = _ ∧ mc_copy_over_pre _ := m2
    refine ⟨l - 1 - Y.length - 1 - X.length, X ++ List.replicate (Y.length - X.length) (n2w 0), zs3, by unfold b_divK; omega, by simp; omega, ?_,
      fun _ => by simp; omega, ?_⟩
    · rw [if_neg (by omega), b_val_append, b_val_zeros]; omega
    · have e0 : mc_div0 (l, n2w X.length, n2w Y.length, n2w 1, X, Y, ws ++ zs3) =
          (l - 1 - Y.length - 1 - X.length, n2w Y.length, n2w 1, n2w X.length, X, Y, X ++ (List.replicate (Y.length - X.length) (n2w 0) ++ zs3)) ∧
          mc_div0_pre (l, n2w X.length, n2w Y.length, n2w 1, X, Y, ws ++ zs3) := by
        refine b_done' (f := mc_div0_step) ?_ ?_
        · simp only [mc_div0_step, ↓reduceIte, h10, m1.1, m2.1]
        · simp only [mc_div0_step, ↓reduceIte, h10, m1.1]
          exact ⟨⟨m1.2, by omega⟩, m2.2, by omega⟩
      rw [show (X ++ List.replicate (Y.length - X.length) (n2w 0 : word α)).length = Y.length by simp; omega, List.append_assoc]
      refine b_done' ?_ ?_
      · simp only [↓reduceIte, hlo, e0.1]
      · simp only [↓reduceIte, hlo]; exact e0.2

theorem b_n2mw_word (r : word α) : (n2w (n2mw (w2n r) : List (word α)).length : word α) = if r = n2w 0 then n2w 0 else n2w 1 := by
  by_cases h : r = n2w 0
  · rw [if_pos h, b_zero.1 h, n2mw, if_pos rfl]; rfl
  · rw [if_neg h, n2mw, if_neg (fun e => h (b_zero.2 e)), Nat.div_eq_of_lt (b_lt r), n2mw, if_pos rfl]; rfl

theorem b_div_one (X zs : List (word α)) (y : word α) (l e : Nat) (he : e = 0 ∨ e = 1) (hy : w2n y ≠ 0)
    (hXY : 1 ≤ X.length) (hz : X.length + 1 < zs.length) (hD : zs.length + 1 < dimword α)
    (hl : b_divK α X.length 1 ≤ l) : b_DivOK X [y] zs l e := by
  have h10 := b_10 (α := α)
  unfold b_divK at hl
  have hw0 : w2n (n2w 0 : word α) = 0 := b_w2n (by omega)
  have hlo : ¬ word_lo (n2w X.length : word α) (n2w 1) := by
    unfold word_lo; rw [b_w2n (by omega), b_w2n (by omega)]; omega
  have hv : b_val [y] = w2n y := by simp [b_val]
  have hEL : HOL.EL 0 [y] = y := b_EL (xs := []) (ys := []) rfl rfl
  obtain ⟨ws, zs3, hzs, hw⟩ : ∃ ws zs3, zs = ws ++ zs3 ∧ ws.length = X.length :=
    ⟨zs.take X.length, zs.drop X.length, (List.take_append_drop _ _).symm, by rw [List.length_take]; omega⟩
  subst hzs
  obtain ⟨r, qs, a1, a2, a3, a4, a5⟩ := b_simple_div y X.length X [] ws zs3 (l - 1) (n2w 0) rfl hw (by omega) (by omega) (by omega)
  rw [List.append_nil] at a4 a5
  rw [hw0, Nat.zero_mul, Nat.zero_add] at a3
  have hq : b_val X / b_val [y] = b_val qs := by
    rw [hv, ← a3, Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt a2, Nat.add_zero]
  have hr : b_val X % b_val [y] = w2n r := by
    rw [hv, ← a3, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt a2]
  unfold b_DivOK
  rw [hq, hr, b_n2mw_word]
  simp only [List.length_append] at hz hD
  rcases he with rfl | rfl
  · refine ⟨l - 1 - X.length, qs, zs3, by unfold b_divK; omega, by simp; omega, by rw [if_pos rfl], fun h => absurd h (by omega), ?_⟩
    rw [a1]
    have e0 : mc_div1 (l, n2w X.length, n2w 1, n2w 0, X, [y], ws ++ zs3) =
        (l - 1 - X.length, n2w X.length, n2w 0, (if r = n2w 0 then n2w 0 else n2w 1), X, [y], qs ++ zs3) ∧
        mc_div1_pre (l, n2w X.length, n2w 1, n2w 0, X, [y], ws ++ zs3) := by
      by_cases h : r = n2w 0
      · subst h
        refine b_done' (f := mc_div1_step) ?_ ?_
        · simp only [mc_div1_step, ↓reduceIte, hw0, hEL, a4]
        · simp only [mc_div1_step, ↓reduceIte, hw0, hEL, a4]
          exact ⟨by simp, a5, by omega⟩
      · refine b_done' (f := mc_div1_step) ?_ ?_
        · simp only [mc_div1_step, ↓reduceIte, hw0, hEL, a4, h]
        · simp only [mc_div1_step, ↓reduceIte, hw0, hEL, a4, h]
          exact ⟨by simp, a5, by omega⟩
    refine b_done' ?_ ?_
    · simp only [List.length_singleton, ↓reduceIte, hlo, e0.1]
    · simp only [List.length_singleton, ↓reduceIte, hlo]; exact e0.2
  · obtain ⟨q, qs, rfl, a1'⟩ := b_cons (n := X.length - 1) (ws := qs) (by omega)
    have x1 : HOL.LUPDATE r 0 (q :: qs ++ zs3) = r :: (qs ++ zs3) := b_LUP (xs := []) (x := q) rfl rfl
    refine ⟨l - 1 - X.length, [r], qs ++ zs3, by unfold b_divK; omega, by simp; omega, by rw [if_neg (by omega)]; simp [b_val], fun h => rfl, ?_⟩
    have e0 : mc_div1 (l, n2w X.length, n2w 1, n2w 1, X, [y], ws ++ zs3) =
        (l - 1 - X.length, n2w 1, n2w 1, (if r = n2w 0 then n2w 0 else n2w 1), X, [y], r :: (qs ++ zs3)) ∧
        mc_div1_pre (l, n2w X.length, n2w 1, n2w 1, X, [y], ws ++ zs3) := by
      by_cases h : r = n2w 0
      · subst h
        refine b_done' (f := mc_div1_step) ?_ ?_
        · simp only [mc_div1_step, ↓reduceIte, hw0, hEL, a4, h10, x1]
        · simp only [mc_div1_step, ↓reduceIte, hw0, hEL, a4, h10]
          exact ⟨⟨by simp, a5, by omega⟩, by simp⟩
      · refine b_done' (f := mc_div1_step) ?_ ?_
        · simp only [mc_div1_step, ↓reduceIte, hw0, hEL, a4, h, h10, x1]
        · simp only [mc_div1_step, ↓reduceIte, hw0, hEL, a4, h, h10]
          exact ⟨⟨by simp, a5, by omega⟩, by simp⟩
    refine b_done' ?_ ?_
    · simp only [List.length_singleton, ↓reduceIte, hlo, e0.1, List.singleton_append]
    · simp only [List.length_singleton, ↓reduceIte, hlo]; exact e0.2

end
end Aux.M12PartD
