import CakeML.Aux.M12PartD.Big1

/-! Functional correctness of the `mc_multiword` routines: loops over digit lists. -/

open Classical
noncomputable section
namespace Aux.M12PartD
open HOL mc_multiword

theorem b_done' {τ σ : Type} [Nonempty τ] [Nonempty σ] {f : τ → Sum τ σ × Prop} {x : τ} {y : σ}
    (h : (f x).1 = .inr y) (hc : (f x).2) : b_Run f x y := b_done (Prod.ext h rfl) hc

theorem b_step' {τ σ : Type} [Nonempty τ] [Nonempty σ] {f : τ → Sum τ σ × Prop} {x x' : τ} {y : σ}
    (h : (f x).1 = .inl x') (hc : (f x).2) (r : b_Run f x' y) : b_Run f x y := b_step (Prod.ext h rfl) hc r

theorem b_snoc {β : Type} {ws : List β} {n : Nat} (h : ws.length = n + 1) :
    ∃ (us : List β) (w : β), ws = us ++ [w] ∧ us.length = n := by
  have hne : ws ≠ [] := fun e => by rw [e] at h; cases h
  refine ⟨ws.dropLast, ws.getLast hne, (List.dropLast_concat_getLast hne).symm, ?_⟩
  rw [List.length_dropLast, h]; rfl

section
variable {α : Type}

theorem b_canon {xs : List (word α)} (h : xs = [] ∨ dimword α ^ (xs.length - 1) ≤ b_val xs) : n2mw (b_val xs) = xs := by
  apply b_n2mw_val
  intro ys y e h0
  rcases h with h | h
  · rw [h] at e; cases ys <;> cases e
  · have := b_val_lt ys
    rw [e, b_val_append] at h
    simp [b_val, h0] at h
    omega

theorem b_canon_ge {xs : List (word α)} (h : n2mw (b_val xs) = xs) (hne : xs ≠ []) :
    dimword α ^ (xs.length - 1) ≤ b_val xs := by
  cases hl : xs.length with
  | zero => exact absurd (List.length_eq_zero_iff.1 hl) hne
  | succ n =>
    obtain ⟨us, w, e, hu⟩ := b_snoc hl
    have h1 := b_n2mw_last (b_val xs) us w (h.trans e)
    rw [e, b_val_append, hu]
    simp only [b_val, Nat.mul_zero, Nat.add_zero, Nat.add_sub_cancel]
    have : dimword α ^ n * 1 ≤ dimword α ^ n * w2n w := Nat.mul_le_mul_left _ (by omega)
    omega

theorem b_canon_n2mw (n : Nat) : n2mw (b_val (n2mw n : List (word α))) = (n2mw n : List (word α)) := by
  rw [b_val_n2mw]

/-- a shorter digit list has the smaller value -/
theorem b_len_lt {xs ys : List (word α)} (h : n2mw (b_val ys) = ys) (hl : xs.length < ys.length) :
    b_val xs < b_val ys := by
  have hD := b_D (α := α)
  have h1 := b_canon_ge h (fun e => by rw [e] at hl; simp at hl)
  have h2 := b_val_lt xs
  have h3 : dimword α ^ xs.length ≤ dimword α ^ (ys.length - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  omega

/-! filling and copying -/

theorem b_mul_zero : ∀ (n : Nat) (ws rest : List (word α)) (l : Nat), ws.length = n → n < dimword α → n ≤ l →
    b_Run mc_mul_zero_step (l, n2w 0, n2w n, ws ++ rest) (l - n, n2w 0, List.replicate n (n2w 0) ++ rest)
  | 0, ws, rest, l, h, _, _ => by
    have : ws = [] := List.length_eq_zero_iff.1 h
    subst this
    exact b_done' (by simp [mc_mul_zero_step]) (by simp [mc_mul_zero_step])
  | n + 1, ws, rest, l, h, hn, hl => by
    obtain ⟨us, w, rfl, hu⟩ := b_snoc h
    have hw : w2n (n2w n : word α) = n := b_w2n (by omega)
    have h0 : (n2w (n + 1) : word α) ≠ n2w 0 := b_ne hn (by omega) (by omega)
    have h1 : HOL.LUPDATE (n2w 0) n (us ++ [w] ++ rest) = us ++ n2w 0 :: rest :=
      b_LUP (x := w) (by simp) hu.symm
    refine b_step' (x' := (l - 1, n2w 0, n2w n, us ++ n2w 0 :: rest)) ?_ ?_ ?_
    · simp only [mc_mul_zero_step, if_neg h0, b_sub, hw, h1]
    · simp only [mc_mul_zero_step, if_neg h0, b_sub, hw, List.length_append, hu, List.length_cons]
      omega
    · have := b_mul_zero n us (n2w 0 :: rest) (l - 1) hu (by omega) (by omega)
      rw [show l - 1 - n = l - (n + 1) by omega] at this
      rw [List.replicate_succ', List.append_assoc]
      exact this

theorem b_copy_over (xs2 : List (word α)) : ∀ (n : Nat) (xs ws rest xs3 : List (word α)) (l : Nat), xs.length = n →
    ws.length = n → n < dimword α → n ≤ l →
    b_Run mc_copy_over_step (l, n2w n, xs ++ xs3, ws ++ rest) (l - n, xs ++ xs3, xs ++ rest)
  | 0, xs, ws, rest, xs3, l, hx, h, _, _ => by
    have : ws = [] := List.length_eq_zero_iff.1 h
    subst this
    have : xs = [] := List.length_eq_zero_iff.1 hx
    subst this
    exact b_done' (by simp [mc_copy_over_step]) (by simp [mc_copy_over_step])
  | n + 1, xs, ws, rest, xs3, l, hx, h, hn, hl => by
    obtain ⟨us, w, rfl, hu⟩ := b_snoc h
    obtain ⟨vs, x, rfl, hv⟩ := b_snoc hx
    have hw : w2n (n2w n : word α) = n := b_w2n (by omega)
    have h0 : (n2w (n + 1) : word α) ≠ n2w 0 := b_ne hn (by omega) (by omega)
    have h2 : HOL.EL n (vs ++ [x] ++ xs3) = x := b_EL (ys := xs3) (by simp) hv.symm
    have h1 : HOL.LUPDATE x n (us ++ [w] ++ rest) = us ++ x :: rest :=
      b_LUP (x := w) (by simp) hu.symm
    refine b_step' (x' := (l - 1, n2w n, vs ++ [x] ++ xs3, us ++ x :: rest)) ?_ ?_ ?_
    · simp only [mc_copy_over_step, if_neg h0, b_sub, hw, h2, h1]
    · simp only [mc_copy_over_step, if_neg h0, b_sub, hw, List.length_append, hu, hv, List.length_cons]
      omega
    · have := b_copy_over xs2 n vs us (x :: rest) (x :: xs3) (l - 1) hv hu (by omega) (by omega)
      rw [show l - 1 - n = l - (n + 1) by omega] at this
      simpa using this

theorem b_copy_down : ∀ (src : List (word α)) (as : List (word α)) (g : word α) (gs rest : List (word α)) (l : Nat),
    as.length + gs.length + 1 + src.length + rest.length < dimword α → src.length ≤ l →
    ∃ junk, b_Run mc_copy_down_step
      (l, n2w src.length, n2w (as.length + gs.length + 1), n2w as.length, as ++ (g :: gs) ++ src ++ rest)
      (l - src.length, as ++ src ++ junk) ∧ junk.length = gs.length + 1 + rest.length
  | [], as, g, gs, rest, l, h, hl => by
    refine ⟨g :: gs ++ rest, b_done' ?_ ?_, by simp; omega⟩
    · simp [mc_copy_down_step]
    · simp [mc_copy_down_step]
  | s :: src, as, g, gs, rest, l, h, hl => by
    simp only [List.length_cons] at h hl
    have h0 : (n2w (src.length + 1) : word α) ≠ n2w 0 := b_ne (by omega) (by omega) (by omega)
    have hw : w2n (n2w (as.length + gs.length + 1) : word α) = as.length + gs.length + 1 := b_w2n (by omega)
    have hw2 : w2n (n2w as.length : word α) = as.length := b_w2n (by omega)
    have h2 : HOL.EL (as.length + gs.length + 1) (as ++ (g :: gs) ++ (s :: src) ++ rest) = s :=
      b_EL (xs := as ++ g :: gs) (ys := src ++ rest) (by simp) (by simp; omega)
    have h1 : HOL.LUPDATE s as.length (as ++ (g :: gs) ++ (s :: src) ++ rest) = as ++ s :: (gs ++ (s :: src) ++ rest) :=
      b_LUP (x := g) (by simp) rfl
    -- the gap keeps its length
    obtain ⟨g', gs', hg, hgl⟩ : ∃ g' gs', gs ++ [s] = g' :: gs' ∧ gs'.length = gs.length := by
      cases gs with
      | nil => exact ⟨s, [], rfl, rfl⟩
      | cons a b => exact ⟨a, b ++ [s], rfl, by simp⟩
    obtain ⟨junk, r, hj⟩ := b_copy_down src (as ++ [s]) g' gs' rest (l - 1) (by simp; omega) (by omega)
    refine ⟨junk, b_step' (x' := (l - 1, n2w src.length, n2w ((as ++ [s]).length + gs'.length + 1), n2w (as ++ [s]).length,
        as ++ [s] ++ (g' :: gs') ++ src ++ rest)) ?_ ?_ ?_, by omega⟩
    · simp only [mc_copy_down_step, List.length_cons, if_neg h0, b_sub, b_add, hw, hw2, h2, h1]
      rw [← hg, hgl, List.length_append, List.length_singleton,
        show as.length + 1 + gs.length + 1 = as.length + gs.length + 1 + 1 by omega]
      simp
    · simp only [mc_copy_down_step, List.length_cons, if_neg h0, b_sub, b_add, hw, hw2, h2, h1, List.length_append]
      omega
    · rw [show l - 1 - src.length = l - (s :: src).length by simp; omega] at r
      simpa using r

/-! dropping leading zeros -/

theorem b_fix : ∀ (n : Nat) (ws rest : List (word α)) (l : Nat) (r8 : word α), ws.length = n → n < dimword α → n ≤ l →
    ∃ l' r8' pad, l ≤ l' + n ∧ ws = n2mw (b_val ws) ++ pad ∧
      b_Run mc_fix_step (l, r8, n2w n, ws ++ rest) (l', r8', n2w (n2mw (b_val ws) : List (word α)).length, ws ++ rest)
  | 0, ws, rest, l, r8, h, _, _ => by
    have : ws = [] := List.length_eq_zero_iff.1 h
    subst this
    have e : (n2mw (b_val ([] : List (word α))) : List (word α)) = [] := by rw [b_val, n2mw, if_pos rfl]
    rw [e]
    exact ⟨l, r8, [], by omega, rfl, b_done' (by simp [mc_fix_step]) (by simp [mc_fix_step])⟩
  | n + 1, ws, rest, l, r8, h, hn, hl => by
    obtain ⟨us, w, rfl, hu⟩ := b_snoc h
    have hw : w2n (n2w n : word α) = n := b_w2n (by omega)
    have h0 : (n2w (n + 1) : word α) ≠ n2w 0 := b_ne hn (by omega) (by omega)
    have h2 : HOL.EL n (us ++ [w] ++ rest) = w := b_EL (ys := rest) (by simp) hu.symm
    by_cases hz : w = n2w 0
    · have hv : b_val (us ++ [w]) = b_val us := by
        rw [b_val_append]; simp [b_val, b_zero.1 hz]
      obtain ⟨l', r8', pad, h3, h4, h5⟩ := b_fix n us (w :: rest) (l - 1) w hu (by omega) (by omega)
      rw [hv]
      refine ⟨l', r8', pad ++ [w], by omega, ?_, b_step' (x' := (l - 1, w, n2w n, us ++ [w] ++ rest)) ?_ ?_ ?_⟩
      · rw [← List.append_assoc, ← h4]
      · simp only [mc_fix_step, if_neg h0, b_sub, hw, h2, if_pos hz]
      · simp only [mc_fix_step, if_neg h0, b_sub, hw, h2, if_pos hz, List.length_append, hu, List.length_cons]
        omega
      · simpa using h5
    · have hc : n2mw (b_val (us ++ [w])) = us ++ [w] := by
        apply b_n2mw_val
        intro ys y e
        have := (List.append_inj' e rfl).2
        simp only [List.cons.injEq, and_true] at this
        rw [← this]
        exact fun e => hz (b_zero.2 e)
      rw [hc]
      refine ⟨l, w, [], by omega, by simp, b_done' ?_ ?_⟩
      · simp only [mc_fix_step, if_neg h0, b_sub, b_add, hw, h2, if_neg hz, h]
      · simp only [mc_fix_step, if_neg h0, b_sub, hw, h2, if_neg hz, List.length_append, hu, List.length_cons]
        omega

/-! comparison -/

/-- the result code of a comparison -/
def b_cmp (m n : Nat) : Nat := if m = n then 0 else if m < n then 1 else 2

theorem b_cmp_eq {m n : Nat} (h : m = n) : b_cmp m n = 0 := if_pos h
theorem b_cmp_lt {m n : Nat} (h : m < n) : b_cmp m n = 1 := by
  unfold b_cmp; rw [if_neg (by omega), if_pos h]
theorem b_cmp_gt {m n : Nat} (h : n < m) : b_cmp m n = 2 := by
  unfold b_cmp; rw [if_neg (by omega), if_neg (by omega)]

theorem b_top_lt {xs ys : List (word α)} {x y : word α} (hl : xs.length = ys.length) (h : w2n x < w2n y) :
    b_val (xs ++ [x]) < b_val (ys ++ [y]) := by
  have h1 := b_val_lt xs
  rw [b_val_append, b_val_append, ← hl]
  simp only [b_val, Nat.mul_zero, Nat.add_zero]
  have : dimword α ^ xs.length * (w2n x + 1) ≤ dimword α ^ xs.length * w2n y := Nat.mul_le_mul_left _ h
  rw [Nat.mul_add] at this
  omega

theorem b_cmp_loop : ∀ (n : Nat) (xs ys xs3 ys3 : List (word α)) (l : Nat), xs.length = n → ys.length = n →
    n < dimword α → n ≤ l →
    ∃ l', l ≤ l' + n ∧ b_Run mc_cmp_step (l, n2w n, xs ++ xs3, ys ++ ys3)
      (l', n2w (b_cmp (b_val xs) (b_val ys)), xs ++ xs3, ys ++ ys3)
  | 0, xs, ys, xs3, ys3, l, hx, hy, _, _ => by
    have : ys = [] := List.length_eq_zero_iff.1 hy
    subst this
    have : xs = [] := List.length_eq_zero_iff.1 hx
    subst this
    exact ⟨l, by omega, b_done' (by simp [mc_cmp_step, b_cmp]) (by simp [mc_cmp_step])⟩
  | n + 1, xs, ys, xs3, ys3, l, hx, hy, hn, hl => by
    obtain ⟨us, u, rfl, hu⟩ := b_snoc hx
    obtain ⟨vs, v, rfl, hv⟩ := b_snoc hy
    have hw : w2n (n2w n : word α) = n := b_w2n (by omega)
    have h0 : (n2w (n + 1) : word α) ≠ n2w 0 := b_ne hn (by omega) (by omega)
    have h1 : HOL.EL n (us ++ [u] ++ xs3) = u := b_EL (ys := xs3) (by simp) hu.symm
    have h2 : HOL.EL n (vs ++ [v] ++ ys3) = v := b_EL (ys := ys3) (by simp) hv.symm
    by_cases e : u = v
    · subst e
      obtain ⟨l', h3, h4⟩ := b_cmp_loop n us vs (u :: xs3) (u :: ys3) (l - 1) hu hv (by omega) (by omega)
      have hc : b_cmp (b_val (us ++ [u])) (b_val (vs ++ [u])) = b_cmp (b_val us) (b_val vs) := by
        rw [b_val_append, b_val_append, hu, hv]
        unfold b_cmp
        simp only [Nat.add_right_cancel_iff, Nat.add_lt_add_iff_right]
      rw [hc]
      refine ⟨l', by omega, b_step' (x' := (l - 1, n2w n, us ++ [u] ++ xs3, vs ++ [u] ++ ys3)) ?_ ?_ ?_⟩
      · simp only [mc_cmp_step, if_neg h0, b_sub, hw, h1, h2, if_true]
      · simp only [mc_cmp_step, if_neg h0, b_sub, hw, h1, h2, if_true, List.length_append, hu, hv, List.length_cons]
        omega
      · simpa using h4
    · by_cases hlt : w2n u < w2n v
      · have hlt' : word_lo u v := hlt
        rw [b_cmp_lt (b_top_lt (by omega) hlt)]
        refine ⟨l, by omega, b_done' ?_ ?_⟩
        · simp only [mc_cmp_step, if_neg h0, b_sub, hw, h1, h2, if_neg e, if_pos hlt']
        · simp only [mc_cmp_step, if_neg h0, b_sub, hw, h1, h2, if_neg e, if_pos hlt', List.length_append, hu, hv, List.length_cons]
          omega
      · have hlt' : ¬ word_lo u v := hlt
        have : w2n v < w2n u := by
          have : w2n u ≠ w2n v := fun h => e (b_ext h)
          omega
        rw [b_cmp_gt (b_top_lt (by omega) this)]
        refine ⟨l, by omega, b_done' ?_ ?_⟩
        · simp only [mc_cmp_step, if_neg h0, b_sub, hw, h1, h2, if_neg e, if_neg hlt']
        · simp only [mc_cmp_step, if_neg h0, b_sub, hw, h1, h2, if_neg e, if_neg hlt', List.length_append, hu, hv, List.length_cons]
          omega

theorem b_compare {xs ys : List (word α)} (cx : n2mw (b_val xs) = xs) (cy : n2mw (b_val ys) = ys) {l : Nat}
    (hx : xs.length < dimword α) (hy : ys.length < dimword α) (hl : xs.length + 1 ≤ l) :
    ∃ l', l ≤ l' + xs.length + 1 ∧ b_Run mc_compare_step (l, n2w xs.length, n2w ys.length, xs, ys)
      (l', n2w (b_cmp (b_val xs) (b_val ys)), xs, ys) := by
  have e1 : word_lo (n2w xs.length : word α) (n2w ys.length) ↔ xs.length < ys.length := by
    unfold word_lo; rw [b_w2n hx, b_w2n hy]
  have e2 : word_lo (n2w ys.length : word α) (n2w xs.length) ↔ ys.length < xs.length := by
    unfold word_lo; rw [b_w2n hx, b_w2n hy]
  rcases Nat.lt_trichotomy xs.length ys.length with h | h | h
  · rw [b_cmp_lt (b_len_lt cy h)]
    exact ⟨l, by omega, b_done' (by simp only [mc_compare_step, if_pos (e1.2 h)])
      (by simp only [mc_compare_step, if_pos (e1.2 h)])⟩
  · obtain ⟨l', h1, h2, h3⟩ := b_cmp_loop xs.length xs ys [] [] (l - 1) rfl h.symm hx (by omega)
    simp only [List.append_nil] at h2 h3
    refine ⟨l', by omega, b_done' ?_ ?_⟩
    · simp only [mc_compare_step, if_neg (fun h' => absurd (e1.1 h') (by omega)),
        if_neg (fun h' => absurd (e2.1 h') (by omega))]
      rw [show mc_cmp (l - 1, n2w xs.length, xs, ys) = _ from h2]
    · simp only [mc_compare_step, if_neg (fun h' => absurd (e1.1 h') (by omega)),
        if_neg (fun h' => absurd (e2.1 h') (by omega))]
      exact ⟨h3, by omega⟩
  · rw [b_cmp_gt (b_len_lt cx h)]
    exact ⟨l, by omega, b_done' (by simp only [mc_compare_step, if_neg (fun h' => absurd (e1.1 h') (by omega)), if_pos (e2.2 h)])
      (by simp only [mc_compare_step, if_neg (fun h' => absurd (e1.1 h') (by omega)), if_pos (e2.2 h)])⟩

end
end Aux.M12PartD
