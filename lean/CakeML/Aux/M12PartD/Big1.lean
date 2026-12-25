import CakeML.Prelude.McMultiwordMissing
import CakeML.Aux.PartA.Basic

/-! Functional correctness of the `mc_multiword` routines: basic facts. -/

open Classical
noncomputable section
namespace Aux.M12PartD
open HOL mc_multiword

/-! tail recursive runs -/

/-- the tail recursive function given by `f` is defined at `x` and returns `y` -/
def b_Run {τ σ : Type} [Nonempty τ] [Nonempty σ] (f : τ → Sum τ σ × Prop) (x : τ) (y : σ) : Prop :=
  tailrec.SHORT_TAILREC f x = y ∧ tailrec.SHORT_TAILREC_PRE f x

theorem b_while {α : Type} [Nonempty α] (p : α → Prop) (f : α → α) (x : α) :
    HOL.WHILE p f x = if p x then HOL.WHILE p f (f x) else x :=
  (HOL.Aux.whileModel α).step p f x

theorem b_done {τ σ : Type} [Nonempty τ] [Nonempty σ] {f : τ → Sum τ σ × Prop} {x : τ} {y : σ} {c : Prop}
    (h : f x = (.inr y, c)) (hc : c) : b_Run f x y := by
  refine ⟨?_, fun n hn => ?_, 0, ?_⟩
  · unfold tailrec.SHORT_TAILREC tailrec.TAILREC
    rw [b_while, if_neg (by simp [h, HOL.ISL])]
    simp [h, HOL.OUTR]
  · cases n with
    | zero => show (f x).2; rw [h]; exact hc
    | succ n =>
      have := hn 0 (Nat.succ_pos n)
      simp [HOL.FUNPOW, h, HOL.ISL] at this
  · simp [HOL.FUNPOW, h, HOL.ISL]

theorem b_step {τ σ : Type} [Nonempty τ] [Nonempty σ] {f : τ → Sum τ σ × Prop} {x x' : τ} {y : σ} {c : Prop}
    (h : f x = (.inl x', c)) (hc : c) (r : b_Run f x' y) : b_Run f x y := by
  obtain ⟨r1, r2, n, r3⟩ := r
  have e : HOL.OUTL (f x).1 = x' := by simp [h, HOL.OUTL]
  refine ⟨?_, fun k hk => ?_, n + 1, ?_⟩
  · rw [← r1]
    unfold tailrec.SHORT_TAILREC tailrec.TAILREC
    rw [b_while, if_pos (by simp [h, HOL.ISL])]
    simp [h, HOL.OUTL]
  · cases k with
    | zero => show (f x).2; rw [h]; exact hc
    | succ k =>
      have := r2 k (fun m hm => by simpa [HOL.FUNPOW, e] using hk (m+1) (by omega))
      simpa [HOL.FUNPOW, e] using this
  · simpa [HOL.FUNPOW, e] using r3

/-! words and numbers -/

section
variable {α : Type}

theorem b_D : 2 ≤ dimword α := by
  have := _root_.Aux.dimindex_pos α
  have h : 2 ^ 1 ≤ 2 ^ dimindex α := Nat.pow_le_pow_right (by omega) this
  exact h

theorem b_lt (x : word α) : w2n x < dimword α := x.isLt

theorem b_w2n {n : Nat} (h : n < dimword α) : w2n (n2w n : word α) = n := by
  show (BitVec.ofNat _ n).toNat = n
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h

theorem b_n2w (x : word α) : (n2w (w2n x) : word α) = x := by
  show BitVec.ofNat _ x.toNat = x
  simp

theorem b_ext {x y : word α} (h : w2n x = w2n y) : x = y := BitVec.eq_of_toNat_eq h

theorem b_add (a b : Nat) : (n2w a : word α) + n2w b = n2w (a + b) := (BitVec.ofNat_add a b).symm

theorem b_sub (a b : Nat) : (n2w (a + b) : word α) - n2w b = n2w a := by
  rw [← b_add]; exact BitVec.add_sub_cancel _ _

theorem b_sub' {a b c : Nat} (h : a = c + b) : (n2w a : word α) - n2w b = n2w c := by
  subst h; exact b_sub c b

theorem b_inj {a b : Nat} (ha : a < dimword α) (hb : b < dimword α) : (n2w a : word α) = n2w b ↔ a = b := by
  constructor
  · intro h; rw [← b_w2n ha, ← b_w2n hb, h]
  · rintro rfl; rfl

theorem b_ne {a b : Nat} (ha : a < dimword α) (hb : b < dimword α) (h : a ≠ b) : (n2w a : word α) ≠ n2w b :=
  fun e => h ((b_inj ha hb).1 e)

theorem b_zero {x : word α} : x = n2w 0 ↔ w2n x = 0 := by
  have := b_D (α := α)
  constructor
  · rintro rfl; exact b_w2n (by omega)
  · intro h; exact b_ext (h.trans (b_w2n (by omega)).symm)

theorem b_10 : (n2w 1 : word α) ≠ n2w 0 := by
  have := b_D (α := α)
  exact b_ne (by omega) (by omega) (by omega)

theorem b_carry {c : Nat} (h : c ≤ 1) : (n2w c : word α) ≠ n2w 0 → (n2w c : word α) = n2w 1 := by
  intro h1
  have : c = 1 := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h with h | h
    · exact absurd (by rw [h]) h1
    · exact h
  rw [this]

theorem b_sadd (x y : word α) {c : Nat} (hc : c ≤ 1) : ∃ (z : word α) (c' : Nat), c' ≤ 1 ∧
    HOL.single_add_word x y (n2w c) = (z, n2w c') ∧ w2n z + dimword α * c' = w2n x + w2n y + c := by
  have hD := b_D (α := α)
  have hx := b_lt x
  have hy := b_lt y
  have e : @ite Nat ((n2w c : word α) ≠ n2w 0) (Classical.propDecidable _) 1 0 = c := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hc with h | h
    · subst h; simp
    · subst h; rw [if_pos b_10]
  have hz : w2n (x + y + HOL.b2w ((n2w c : word α) ≠ n2w 0)) = (w2n x + w2n y + c) % dimword α := by
    unfold HOL.b2w
    rw [e]
    show ((x + y) + BitVec.ofNat _ c).toNat = _
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat]
    show ((w2n x + w2n y) % dimword α + c % dimword α) % dimword α = _
    rw [← Nat.add_mod]
  by_cases h : dimword α ≤ w2n x + w2n y + c
  · refine ⟨x + y + HOL.b2w ((n2w c : word α) ≠ n2w 0), 1, Nat.le_refl _, ?_, ?_⟩
    rotate_left
    · rw [hz, Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]; omega
    · unfold HOL.single_add_word HOL.single_add
      simp only [e]
      rw [show (HOL.b2w (dimword α ≤ w2n x + w2n y + c) : word α) = n2w 1 by unfold HOL.b2w; rw [if_pos h]]
  · refine ⟨x + y + HOL.b2w ((n2w c : word α) ≠ n2w 0), 0, Nat.zero_le _, ?_, ?_⟩
    rotate_left
    · rw [hz, Nat.mod_eq_of_lt (by omega)]; omega
    · unfold HOL.single_add_word HOL.single_add
      simp only [e]
      rw [show (HOL.b2w (dimword α ≤ w2n x + w2n y + c) : word α) = n2w 0 by unfold HOL.b2w; rw [if_neg h]]

theorem b_not (y : word α) : w2n (~~~y) + w2n y + 1 = dimword α := by
  have := b_lt y
  show (~~~y).toNat + _ + _ = _
  rw [BitVec.toNat_not]
  show dimword α - 1 - w2n y + w2n y + 1 = _
  omega

theorem b_ssub (x y : word α) {c : Nat} (hc : c ≤ 1) : ∃ (z : word α) (c' : Nat), c' ≤ 1 ∧
    HOL.single_sub_word x y (n2w c) = (z, n2w c') ∧
    w2n z + dimword α * c' + w2n y + 1 = w2n x + dimword α + c := by
  obtain ⟨z, c', h1, h2, h3⟩ := b_sadd x (~~~y) hc
  have := b_not y
  exact ⟨z, c', h1, h2, by omega⟩

theorem b_ssub' (x y : word α) {c : Nat} (hc : c ≤ 1) : ∃ (z : word α) (c' : Nat), c' ≤ 1 ∧
    mc_multiword.single_sub_word x y (n2w c) = (z, n2w c') ∧
    w2n z + dimword α * c' + w2n y + 1 = w2n x + dimword α + c := b_ssub x y hc

theorem b_divmod (n : Nat) (h : n < dimword α * dimword α) :
    w2n (n2w n : word α) + dimword α * w2n (n2w (n / dimword α) : word α) = n := by
  have h1 : w2n (n2w n : word α) = n % dimword α := by
    show (BitVec.ofNat _ n).toNat = _
    rw [BitVec.toNat_ofNat]; rfl
  rw [h1, b_w2n (Nat.div_lt_of_lt_mul h)]
  exact Nat.mod_add_div _ _

theorem b_mul_lt (x y : word α) : w2n x * w2n y + 2 * dimword α ≤ dimword α * dimword α + 1 := by
  have h1 : w2n x + 1 ≤ dimword α := b_lt x
  have h2 : w2n y + 1 ≤ dimword α := b_lt y
  have h4 : w2n x * w2n y ≤ (dimword α - 1) * (dimword α - 1) := Nat.mul_le_mul (by omega) (by omega)
  obtain ⟨d, hd⟩ : ∃ d, dimword α = d + 1 := ⟨dimword α - 1, by have := b_D (α := α); omega⟩
  rw [hd] at h4 ⊢
  simp only [Nat.add_sub_cancel] at h4
  grind

theorem b_smul0 (x y : word α) :
    w2n (HOL.single_mul x y (n2w 0)).1 + dimword α * w2n (HOL.single_mul x y (n2w 0)).2 = w2n x * w2n y := by
  have hD := b_D (α := α)
  have h := b_mul_lt x y
  have h1 : (HOL.single_mul x y (n2w 0)).1 = n2w (w2n x * w2n y) := by
    apply b_ext
    unfold HOL.single_mul
    simp
  have h2 : (HOL.single_mul x y (n2w 0)).2 = n2w (w2n x * w2n y / dimword α) := by
    unfold HOL.single_mul
    simp
  rw [h1, h2]
  exact b_divmod _ (by omega)

theorem b_smul (r0 r1 r2 : word α) : ∃ lo hi : word α, mc_single_mul (r0,r1,r2) = (lo,r1,hi) ∧
    w2n lo + dimword α * w2n hi = w2n r0 * w2n r2 + w2n r1 := by
  have hD := b_D (α := α)
  have h := b_mul_lt r0 r2
  have h0 := b_smul0 r0 r2
  obtain ⟨p, q, hp⟩ : ∃ p q, HOL.single_mul r0 r2 (n2w 0) = (p,q) := ⟨_, _, rfl⟩
  rw [hp] at h0
  obtain ⟨z, c, c1, z1, z2⟩ := b_sadd p r1 (Nat.zero_le 1)
  obtain ⟨z', c', c1', z1', z2'⟩ := b_sadd q (n2w 0) c1
  refine ⟨z, z', ?_, ?_⟩
  · unfold mc_single_mul
    simp only [hp, z1, z1']
  · have r1l := b_lt r1
    have zl := b_lt z
    rw [b_w2n (by omega)] at z2'
    simp only at h0
    have : c' = 0 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 c1' with e | e
      · exact e
      · exfalso
        subst e
        have : dimword α * dimword α ≤ dimword α * (w2n q + c) := Nat.mul_le_mul_left _ (by omega)
        rw [Nat.mul_add] at this
        omega
    subst this
    have : dimword α * w2n z' = dimword α * w2n q + dimword α * c := by
      rw [← Nat.mul_add, show w2n z' = w2n q + c by omega]
    omega

theorem b_smuladd (r0 r1 r2 r3 : word α) : ∃ lo hi : word α, mc_single_mul_add (r0,r1,r2,r3) = (lo,r1,hi,r3) ∧
    w2n lo + dimword α * w2n hi = w2n r0 * w2n r2 + w2n r1 + w2n r3 := by
  have hD := b_D (α := α)
  have h := b_mul_lt r0 r2
  obtain ⟨lo, hi, h1, h2⟩ := b_smul r0 r1 r2
  obtain ⟨z, c, c1, z1, z2⟩ := b_sadd lo r3 (Nat.zero_le 1)
  obtain ⟨z', c', c1', z1', z2'⟩ := b_sadd hi (n2w 0) c1
  refine ⟨z, z', ?_, ?_⟩
  · unfold mc_single_mul at h1
    unfold mc_single_mul_add
    simp only [Prod.mk.injEq, true_and] at h1
    obtain ⟨h3, h4⟩ := h1
    simp only [h3, h4, z1, z1']
  · have r1l := b_lt r1
    have r3l := b_lt r3
    have zl := b_lt z
    rw [b_w2n (by omega)] at z2'
    have : c' = 0 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 c1' with e | e
      · exact e
      · exfalso
        subst e
        have : dimword α * dimword α ≤ dimword α * (w2n hi + c) := Nat.mul_le_mul_left _ (by omega)
        rw [Nat.mul_add] at this
        omega
    subst this
    have : dimword α * w2n z' = dimword α * w2n hi + dimword α * c := by
      rw [← Nat.mul_add, show w2n z' = w2n hi + c by omega]
    omega

theorem b_sdiv (r0 r2 r9 : word α) (h : w2n r2 < w2n r9) : mc_single_div_pre (r0,r2,r9) ∧
    ∃ q r : word α, mc_single_div (r0,r2,r9) = (q,r,r9) ∧ w2n r < w2n r9 ∧
      w2n r2 * dimword α + w2n r0 = w2n q * w2n r9 + w2n r := by
  have h0 := b_lt r0
  have h9 := b_lt r9
  have hq : (w2n r2 * dimword α + w2n r0) / w2n r9 < dimword α := by
    apply Nat.div_lt_of_lt_mul
    have : (w2n r2 + 1) * dimword α ≤ w2n r9 * dimword α := Nat.mul_le_mul_right _ h
    rw [Nat.add_mul] at this; omega
  have hr : (w2n r2 * dimword α + w2n r0) % w2n r9 < w2n r9 := Nat.mod_lt _ (by omega)
  refine ⟨⟨fun e => by rw [b_zero.1 e] at h; omega, hq⟩, _, _, rfl, ?_, ?_⟩
  · show w2n (n2w _ : word α) < _
    rw [b_w2n (by omega)]; exact hr
  · show _ = w2n (n2w _ : word α) * _ + w2n (n2w _ : word α)
    rw [b_w2n hq, b_w2n (Nat.lt_trans hr h9), Nat.mul_comm _ (w2n r9)]
    exact (Nat.div_add_mod _ _).symm

/-! lists -/

theorem b_EL {β : Type} [Nonempty β] {xs ys zs : List β} {x : β} {k : Nat} (h : zs = xs ++ x :: ys)
    (hk : k = xs.length) : HOL.EL k zs = x := by
  subst h; subst hk
  rw [_root_.Aux.EL_eq _ _ (by simp)]
  simp

theorem b_LUP {β : Type} {xs ys zs : List β} {x y : β} {k : Nat} (h : zs = xs ++ x :: ys)
    (hk : k = xs.length) : HOL.LUPDATE y k zs = xs ++ y :: ys := by
  subst h; subst hk
  rw [_root_.Aux.LUPDATE_eq]
  simp

/-! values of digit lists, least significant digit first -/

def b_val : List (word α) → Nat
  | [] => 0
  | x :: xs => w2n x + dimword α * b_val xs

theorem b_val_append (xs ys : List (word α)) : b_val (xs ++ ys) = b_val xs + dimword α ^ xs.length * b_val ys := by
  induction xs with
  | nil => simp [b_val]
  | cons x xs ih =>
    simp only [List.cons_append, b_val, ih, List.length_cons, Nat.pow_succ]
    grind

theorem b_val_lt (xs : List (word α)) : b_val xs < dimword α ^ xs.length := by
  induction xs with
  | nil => simp [b_val]
  | cons x xs ih =>
    have h1 := b_lt x
    simp only [b_val, List.length_cons, Nat.pow_succ]
    have : dimword α * (b_val xs + 1) ≤ dimword α * dimword α ^ xs.length := Nat.mul_le_mul_left _ ih
    rw [Nat.mul_add] at this
    rw [Nat.mul_comm (dimword α ^ _)]
    omega

theorem b_val_n2mw (n : Nat) : b_val (n2mw n : List (word α)) = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have hD := b_D (α := α)
    rw [n2mw]
    split
    · rename_i h; rw [h]; rfl
    · rename_i h
      simp only [b_val]
      rw [ih _ (Nat.div_lt_self (by omega) (by omega)), b_w2n (Nat.mod_lt _ (by omega))]
      exact Nat.mod_add_div _ _

/-- a digit list without a leading zero is the digit list of its value -/
theorem b_n2mw_val (xs : List (word α)) (h : ∀ ys y, xs = ys ++ [y] → w2n y ≠ 0) : n2mw (b_val xs) = xs := by
  induction xs with
  | nil => rw [b_val, n2mw, if_pos rfl]
  | cons x xs ih =>
    have hD := b_D (α := α)
    have hx := b_lt x
    have h0 : b_val (x :: xs) ≠ 0 := by
      intro e
      simp only [b_val] at e
      have e1 : w2n x = 0 := by omega
      have e2 : b_val xs = 0 := by
        have : dimword α * b_val xs = 0 := by omega
        rcases Nat.mul_eq_zero.1 this with h | h
        · omega
        · exact h
      cases xs with
      | nil => exact h [] x rfl e1
      | cons y ys =>
        have := ih (fun ws w hw => h (x :: ws) w (by rw [hw]; rfl))
        rw [e2, n2mw, if_pos rfl] at this
        cases this
    rw [n2mw, if_neg h0]
    simp only [b_val]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx, Nat.add_mul_div_left _ _ (by omega : 0 < dimword α),
      Nat.div_eq_of_lt hx, Nat.zero_add, ih (fun ws w hw => h (x :: ws) w (by rw [hw]; rfl)), b_n2w]

theorem b_n2mw_last (n : Nat) (ys : List (word α)) (y : word α) (h : n2mw n = ys ++ [y]) : w2n y ≠ 0 := by
  induction n using Nat.strongRecOn generalizing ys with
  | ind n ih =>
    have hD := b_D (α := α)
    rw [n2mw] at h
    split at h
    · exact absurd h.symm (by simp)
    · rename_i h0
      cases ys with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at h
        obtain ⟨h1, h2⟩ := h
        have h3 : n / dimword α = 0 := by
          have := b_val_n2mw (α := α) (n / dimword α)
          rw [h2] at this; exact this.symm
        rw [← h1, b_w2n (Nat.mod_lt _ (by omega))]
        have := Nat.mod_add_div n (dimword α)
        rw [h3] at this
        omega
      | cons z zs =>
        simp only [List.cons_append, List.cons.injEq] at h
        exact ih _ (Nat.div_lt_self (by omega) (by omega)) _ h.2

theorem b_n2mw_len (n k : Nat) (h : n < dimword α ^ k) : (n2mw n : List (word α)).length ≤ k := by
  induction k generalizing n with
  | zero =>
    have : n = 0 := by simpa using h
    subst this; rw [n2mw, if_pos rfl]; exact Nat.zero_le _
  | succ k ih =>
    have hD := b_D (α := α)
    rw [n2mw]
    split
    · exact Nat.zero_le _
    · simp only [List.length_cons]
      have := ih (n / dimword α) (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h))
      omega

theorem b_val_zeros (n : Nat) : b_val (List.replicate n (n2w 0 : word α)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hD := b_D (α := α)
    simp only [List.replicate_succ, b_val, ih]
    rw [b_w2n (by omega)]; omega

end
end Aux.M12PartD
