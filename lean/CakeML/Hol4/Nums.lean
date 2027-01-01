import CakeML.Hol4.Easy
import CakeML.Prelude.M18Library
import CakeML.Prelude.M19Library
import CakeML.Prelude.IntBitwise
open scoped Hol4
/-! Facts of HOL4's library about words, integers, bits, division, sparse trees and lists, under their HOL4 names.
The statements come from HOL4's own theorems. -/
open Classical HOL
set_option autoImplicit false
namespace Hol4Facts
-- arithmetic
theorem ADD_DIV_ADD_DIV : ∀ (n : Nat), 0 < n → ∀ (m k : Nat), (m * n + k) / n = m + k / n := by
  intro n h m k; rw [Nat.add_comm, Nat.add_mul_div_right _ _ h, Nat.add_comm]
-- arithmetic
theorem ADD_DIV_RWT : ∀ (n : Nat), 0 < n → ∀ (m k : Nat), m % n = 0 ∨ k % n = 0 → (m + k) / n = m / n + k / n := by
  intro n h m k hm
  rcases hm with hm | hm <;> have := Nat.mod_lt m h <;> have := Nat.mod_lt k h <;> rw [Nat.add_div h, if_neg (by omega), Nat.add_zero]
-- arithmetic
theorem DIVISION : ∀ (n : Nat), 0 < n → ∀ (m : Nat), m = m / n * n + m % n ∧ m % n < n := fun n h m => ⟨by rw [Nat.mul_comm]; exact (Nat.div_add_mod m n).symm, Nat.mod_lt _ h⟩
-- arithmetic
theorem DIVMOD_UNIQ : ∀ (n m k i : Nat), n = k * m + i ∧ i < m → n / m = k ∧ n % m = i := by
  rintro n m k i ⟨rfl, h⟩
  have hm : 0 < m := by omega
  rw [Nat.mul_comm, Nat.mul_add_div hm, Nat.mul_add_mod, Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]; simp
-- arithmetic
theorem DIV_LESS : ∀ (n m : Nat), 0 < n ∧ 1 < m → n / m < n := fun n m h => Nat.div_lt_self h.1 h.2
-- arithmetic
theorem DIV_LESS_EQ : ∀ (n : Nat), 0 < n → ∀ (m : Nat), m / n ≤ m := fun n _ m => Nat.div_le_self m n
-- arithmetic
theorem DIV_LE_X : ∀ (n m k : Nat), 0 < k → (m / k ≤ n) = (m < (n + 1) * k) := by
  intro n m k h; apply propext; rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul h]
-- arithmetic
theorem DIV_MOD_MOD_DIV : ∀ (n m k : Nat), 0 < m ∧ 0 < k → n / m % k = n % (m * k) / m := by
  intro n m k _; rw [Nat.mod_mul_right_div_self]
-- arithmetic
theorem DIV_MULT : ∀ (n m : Nat), m < n → ∀ (k : Nat), (k * n + m) / n = k := by
  intro n m h k; rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt h]; rfl
-- arithmetic
theorem DIV_SUB : ∀ (n m k : Nat), 0 < m ∧ m * k ≤ n → (n - m * k) / m = n / m - k := fun n m k h => Nat.sub_mul_div_of_le n m k h.2
-- arithmetic
theorem EQ_MULT_LCANCEL : ∀ (n m k : Nat), (n * m = n * k) = (n = 0 ∨ m = k) := by
  intro n m k; apply propext
  rcases Nat.eq_zero_or_pos n with h | h
  · simp [h]
  · exact ⟨fun e => .inr (Nat.eq_of_mul_eq_mul_left h e), fun e => e.elim (fun e => by omega) (fun e => by rw [e])⟩
-- arithmetic
theorem EQ_MULT_RCANCEL : ∀ (n m k : Nat), (m * n = k * n) = (n = 0 ∨ m = k) := by
  intro n m k; apply propext
  rcases Nat.eq_zero_or_pos n with h | h
  · simp [h]
  · exact ⟨fun e => .inr (Nat.eq_of_mul_eq_mul_right h e), fun e => e.elim (fun e => by omega) (fun e => by rw [e])⟩
-- arithmetic
private theorem even_iff : ∀ n : Nat, EVEN n ↔ n % 2 = 0
  | 0 => by simp [EVEN]
  | n+1 => by simp only [EVEN, even_iff n]; omega
private theorem odd_iff : ∀ n : Nat, ODD n ↔ n % 2 = 1
  | 0 => by simp [ODD]
  | n+1 => by simp only [ODD, odd_iff n]; omega
private theorem even_mul' (n m : Nat) : EVEN (n * m) ↔ EVEN n ∨ EVEN m := by
  simp only [even_iff]
  rw [Nat.mul_mod]
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> rcases Nat.mod_two_eq_zero_or_one m with h' | h' <;> simp [h, h']
theorem EVEN_ADD : ∀ (n m : Nat), EVEN (n + m) = (EVEN n = EVEN m) := by
  intro n m; simp only [eq_iff_iff, even_iff]; omega
-- arithmetic
theorem EVEN_EXISTS : ∀ (n : Nat), EVEN n = ∃ (m : Nat), n = 2 * m := by
  intro n; simp only [eq_iff_iff, even_iff]
  exact ⟨fun h => ⟨n/2, by omega⟩, fun ⟨m, h⟩ => by omega⟩
-- arithmetic
theorem EVEN_EXP_IFF : ∀ (n m : Nat), EVEN (m ^ n) = (0 < n ∧ EVEN m) := by
  intro n m; simp only [eq_iff_iff]
  induction n with
  | zero => simp [even_iff]
  | succ n ih =>
    rw [Nat.pow_succ, even_mul', ih]
    exact ⟨fun h => ⟨by omega, h.elim (·.2) id⟩, fun h => .inr h.2⟩
-- arithmetic
theorem EVEN_MOD2 : ∀ (n : Nat), EVEN n = (n % 2 = 0) := fun n => propext (even_iff n)
-- arithmetic
theorem EVEN_MULT : ∀ (n m : Nat), EVEN (n * m) = (EVEN n ∨ EVEN m) := by
  intro n m; exact propext (even_mul' n m)
-- arithmetic
theorem EVEN_ODD : ∀ (n : Nat), EVEN n = ¬ODD n := by
  intro n; simp only [eq_iff_iff, even_iff, odd_iff]; omega
-- arithmetic
theorem EVEN_ODD_EXISTS : ∀ (n : Nat), (EVEN n → ∃ (m : Nat), n = 2 * m) ∧ (ODD n → ∃ (m : Nat), n = Nat.succ (2 * m)) := by
  intro n; simp only [even_iff, odd_iff]
  exact ⟨fun h => ⟨n/2, by omega⟩, fun h => ⟨n/2, by omega⟩⟩
-- arithmetic
theorem EXP_BASE_LEQ_MONO_IMP : ∀ (n m k : Nat), 0 < k ∧ m ≤ n → k ^ m ≤ k ^ n := fun _ _ _ h => Nat.pow_le_pow_right h.1 h.2
-- arithmetic
theorem EXP_BASE_LE_MONO : ∀ (n : Nat), 1 < n → ∀ (m k : Nat), (n ^ k ≤ n ^ m) = (k ≤ m) := fun _ h _ _ => propext (Nat.pow_le_pow_iff_right h)
-- arithmetic
theorem EXP_SUB : ∀ (n m k : Nat), 0 < k ∧ m ≤ n → k ^ (n - m) = k ^ n / k ^ m := fun _ _ _ h => (Nat.pow_div h.2 h.1).symm
-- arithmetic
theorem FORALL_NUM : ∀ (f : Nat → Prop), (∀ (n : Nat), f n) = (f 0 ∧ ∀ (n : Nat), f (Nat.succ n)) := by
  intro f; apply propext
  refine ⟨fun h => ⟨h 0, fun n => h _⟩, fun h n => ?_⟩
  cases n with
  | zero => exact h.1
  | succ n => exact h.2 n
-- arithmetic
theorem LESS_EQ_ADD_EXISTS : ∀ (n m : Nat), m ≤ n → ∃ (k : Nat), k + m = n := fun n m h => ⟨n - m, by omega⟩
-- arithmetic
theorem LE_MULT_RCANCEL : ∀ (n m k : Nat), (n * m ≤ k * m) = (m = 0 ∨ n ≤ k) := by
  intro n m k; apply propext
  rcases Nat.eq_zero_or_pos m with h | h
  · simp [h]
  · rw [Nat.mul_le_mul_right_iff h]; omega
-- arithmetic
theorem LT_MULT_RCANCEL : ∀ (n m k : Nat), (n * m < k * m) = (0 < m ∧ n < k) := by
  intro n m k; apply propext
  rcases Nat.eq_zero_or_pos m with h | h
  · simp [h]
  · rw [Nat.mul_lt_mul_right h]; simp [h]
-- arithmetic
theorem MOD_COMMON_FACTOR : ∀ (n m k : Nat), 0 < n ∧ 0 < k → n * (m % k) = n * m % (n * k) := fun n m k _ => (Nat.mul_mod_mul_left n m k).symm
-- arithmetic
theorem MOD_EQ_0_DIVISOR : ∀ (n m : Nat), 0 < m → (n % m = 0) = ∃ (k : Nat), n = k * m := by
  intro n m _; apply propext
  rw [← Nat.dvd_iff_mod_eq_zero]
  exact ⟨fun ⟨k, h⟩ => ⟨k, by rw [Nat.mul_comm]; exact h⟩, fun ⟨k, h⟩ => ⟨k, by rw [Nat.mul_comm]; exact h⟩⟩
-- arithmetic
theorem MOD_LESS : ∀ (n m : Nat), 0 < m → n % m < m := fun n _ h => Nat.mod_lt n h
-- arithmetic
theorem ODD_EVEN : ∀ (n : Nat), ODD n = ¬EVEN n := by
  intro n; simp only [eq_iff_iff, even_iff, odd_iff]; omega
-- arithmetic
theorem ONE_LT_EXP : ∀ (n m : Nat), (1 < n ^ m) = (1 < n ∧ 0 < m) := by
  intro n m; apply propext
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  refine ⟨fun h => ⟨Classical.byContradiction fun hn => ?_, hm⟩, fun h => Nat.one_lt_pow (by omega) h.1⟩
  have : n ^ m ≤ 1 ^ m := Nat.pow_le_pow_left (by omega) m
  rw [Nat.one_pow] at this; omega
-- arithmetic
theorem RIGHT_SUB_DISTRIB : ∀ (n m k : Nat), (n - m) * k = n * k - m * k := fun n m k => Nat.sub_mul n m k
-- arithmetic
theorem RTC_eq_NRC : ∀ {α : Type} (f : α → α → Prop) (x y : α), RTC f x y = ∃ (n : Nat), NRC f n x y := by
  intro α f x y; apply propext
  constructor
  · intro h
    induction h with
    | refl x => exact ⟨0, rfl⟩
    | step x y z h _ ih =>
      obtain ⟨n, hn⟩ := ih
      exact ⟨n+1, y, h, hn⟩
  · rintro ⟨n, h⟩
    induction n generalizing x with
    | zero => cases h; exact .refl _
    | succ n ih =>
      obtain ⟨z, hz, h⟩ := h
      exact .step _ _ _ hz (ih _ h)
-- arithmetic
private theorem wop' (f : Nat → Prop) (h : Exists f) : ∃ n, f n ∧ ∀ m, m < n → ¬f m := by
  obtain ⟨k, hk⟩ := h
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases h : ∃ m, m < k ∧ f m
    · obtain ⟨m, hm, hf⟩ := h; exact ih m hm hf
    · exact ⟨k, hk, fun m hm hf => h ⟨m, hm, hf⟩⟩
private theorem least_spec (f : Nat → Prop) (h : Exists f) : f (LEAST f) ∧ ∀ m, m < LEAST f → ¬f m := by
  unfold LEAST; rw [if_pos (show ∃ n, f n from h)]
  exact Classical.epsilon_spec (p := fun n => f n ∧ ∀ m, m < n → ¬f m) (wop' f h)
theorem WOP : ∀ (f : Nat → Prop), Exists f → ∃ (n : Nat), f n ∧ ∀ (m : Nat), m < n → ¬f m := fun f h => wop' f h
-- arithmetic
theorem X_MOD_Y_EQ_X : ∀ (n m : Nat), 0 < m → (n % m = n) = (n < m) := by
  intro n m h; apply propext
  exact ⟨fun e => e ▸ Nat.mod_lt n h, Nat.mod_eq_of_lt⟩
-- multiword
theorem DIV_thm1 : ∀ (n m k : Nat), 0 < m ∧ m ≤ k → n / k ≤ n / m := fun _ _ _ h => Nat.div_le_div_left h.2 h.1
-- multiword
private theorem dimindex_pos (α : Type) : 0 < dimindex α := by
  unfold dimindex; split <;> omega
private theorem two_le_dimword (α : Type) : 2 ≤ dimword α :=
  Nat.pow_le_pow_right (n := 2) (by omega) (dimindex_pos α)
private theorem toNat_lt_dimword {α : Type} (w : word α) : w.toNat < dimword α := w.isLt
private theorem toNat_n2w {α : Type} (n : Nat) : (n2w n : word α).toNat = n % dimword α := BitVec.toNat_ofNat ..
private theorem n2mw_zero {α : Type} : (n2mw 0 : List (word α)) = [] := by rw [n2mw, if_pos rfl]
theorem LENGTH_n2mw_LESS_LENGTH_n2mw : ∀ {α : Type} (n m : Nat), n ≤ m → LENGTH (n2mw n : List (word α)) ≤ LENGTH (n2mw m : List (word α)) := by
  intro α n m h
  induction m using Nat.strongRecOn generalizing n with
  | ind m ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [n2mw_zero]
    have := two_le_dimword α
    conv => lhs; rw [n2mw, if_neg (show n ≠ 0 by omega)]
    conv => rhs; rw [n2mw, if_neg (show m ≠ 0 by omega)]
    simp only [LENGTH, List.length_cons]
    exact Nat.succ_le_succ (ih _ (Nat.div_lt_self (by omega) (by omega)) _ (Nat.div_le_div_right h))
-- multiword
theorem REPLICATE_SNOC : ∀ {α : Type} (n : Nat) (x : α), REPLICATE (Nat.succ n) x = SNOC x (REPLICATE n x) := by
  intro α n x
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (x :: ·) ih
-- multiword
theorem mw2n_n2mw : ∀ {α : Type} (n : Nat), multiword.mw2n (n2mw n : List (word α)) = n := by
  intro α n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have := two_le_dimword α
    rw [n2mw]; split
    · simp [multiword.mw2n, *]
    · simp only [multiword.mw2n, w2n, toNat_n2w, Nat.mod_mod]
      rw [ih _ (Nat.div_lt_self (by omega) (by omega))]
      exact Nat.mod_add_div _ _
-- multiword
private theorem snoc_cases {α : Type} (l : List α) : l = [] ∨ ∃ xs x, l = xs ++ [x] := by
  rcases List.eq_nil_or_concat l with h | ⟨xs, x, h⟩
  · exact .inl h
  · exact .inr ⟨xs, x, by simpa using h⟩
private theorem front_snoc {α : Type} (xs : List α) (x : α) : FRONT (xs ++ [x]) = xs := by
  induction xs with
  | nil => rfl
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b t => simp only [List.cons_append, FRONT] at ih ⊢; rw [ih]
private theorem last_snoc {α : Type} [Nonempty α] (xs : List α) (x : α) : LAST (xs ++ [x]) = x := by
  induction xs with
  | nil => rfl
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b t => simp only [List.cons_append, LAST] at ih ⊢; rw [ih]
private theorem mw2n_lt {α : Type} : ∀ l : List (word α), multiword.mw2n l < dimword α ^ l.length
  | [] => by simp [multiword.mw2n]
  | x :: xs => by
    have h1 := mw2n_lt xs
    have h2 := toNat_lt_dimword x
    have h3 := Nat.mul_le_mul_left (dimword α) (Nat.succ_le_of_lt h1)
    rw [Nat.mul_succ] at h3
    simp only [multiword.mw2n, w2n, List.length_cons, Nat.pow_succ']; omega
private theorem mw2n_snoc {α : Type} (x : word α) : ∀ l : List (word α),
    multiword.mw2n (l ++ [x]) = multiword.mw2n l + dimword α ^ l.length * x.toNat
  | [] => by simp [multiword.mw2n, w2n]
  | a :: t => by
    simp only [List.cons_append, multiword.mw2n, mw2n_snoc x t, List.length_cons, Nat.pow_succ', Nat.mul_add, Nat.mul_assoc]
    omega
private theorem digit_lt {B a b x y : Nat} (ha : a < B) (h : x < y) : a + B * x < b + B * y := by
  have := Nat.mul_le_mul_left B (Nat.succ_le_of_lt h)
  rw [Nat.mul_succ] at this; omega
theorem mw_cmp_ind : ∀ {α : Type} (f : List (word α) → List (word α) → Prop),
  (∀ (l l₁ : List (word α)), (¬l = [] ∧ LAST l = LAST l₁ → f (FRONT l) (FRONT l₁)) → f l l₁) →
    ∀ (l l₁ : List (word α)), f l l₁ := by
  intro α f h l
  induction hn : l.length using Nat.strongRecOn generalizing l with
  | ind n ih =>
    intro l₁
    refine h l l₁ fun hh => ?_
    exact ih _ (hn ▸ multiword.FRONT_length_lt _ hh.1) _ rfl _
-- multiword
theorem mw_cmp_thm : ∀ {α : Type} (l l₁ : List (word α)),
  LENGTH l₁ = LENGTH l → multiword.mw_cmp l l₁ = if multiword.mw2n l = multiword.mw2n l₁ then none else some (multiword.mw2n l < multiword.mw2n l₁) := by
  intro α l
  induction hn : l.length generalizing l with
  | zero =>
    intro l₁ h
    have h1 : l = [] := List.eq_nil_of_length_eq_zero hn
    have h2 : l₁ = [] := List.eq_nil_of_length_eq_zero (by simpa [LENGTH, hn] using h)
    subst h1 h2
    rw [multiword.mw_cmp, if_pos rfl, if_pos rfl]
  | succ n ih =>
    intro l₁ h
    rcases snoc_cases l with rfl | ⟨xs, x, rfl⟩
    · simp at hn
    rcases snoc_cases l₁ with rfl | ⟨ys, y, rfl⟩
    · simp [LENGTH] at h
    have hx : xs.length = n := by simpa using hn
    have hy : ys.length = n := by simpa [LENGTH, hx] using h
    rw [multiword.mw_cmp, if_neg (by simp), last_snoc, last_snoc, front_snoc, front_snoc, mw2n_snoc, mw2n_snoc, hx, hy]
    have bx := mw2n_lt xs; rw [hx] at bx
    have by' := mw2n_lt ys; rw [hy] at by'
    by_cases e : x = y
    · subst e
      rw [if_pos rfl, ih xs hx ys (show ys.length = xs.length by omega)]
      simp only [Nat.add_right_cancel_iff, Nat.add_lt_add_iff_right]
    · rw [if_neg e]
      have ne : x.toNat ≠ y.toNat := fun h => e (BitVec.eq_of_toNat_eq h)
      rcases Nat.lt_or_gt_of_ne ne with c | c
      · have d := digit_lt (b := multiword.mw2n ys) bx c
        rw [if_neg (Nat.ne_of_lt d)]; exact congrArg some (propext ⟨fun _ => d, fun _ => c⟩)
      · have d := digit_lt (b := multiword.mw2n xs) by' c
        rw [if_neg (Nat.ne_of_gt d)]
        exact congrArg some (propext ⟨fun h : x.toNat < y.toNat => by omega, fun h => by omega⟩)
-- multiword
theorem n2mw_NIL : ∀ {α : Type} (n : Nat), ((n2mw n : List (word α)) = []) = (n = 0) := by
  intro α n; apply propext
  rw [n2mw]; split <;> simp [*]
-- multiword
theorem n2mw_ind : ∀ {α : Type} (f : Nat → Prop), (∀ (n : Nat), (¬n = 0 → f (n / dimword α)) → f n) → ∀ (n : Nat), f n := by
  intro α f h n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have := two_le_dimword α
    exact h n fun hn => ih _ (Nat.div_lt_self (by omega) (by omega))
-- multiword
private theorem single_add_val {α : Type} (x y : word α) (c : Prop) :
    (single_add x y c).1.toNat + dimword α * (if (single_add x y c).2 then 1 else 0)
      = x.toNat + y.toNat + (if c then 1 else 0) := by
  have hx := toNat_lt_dimword x
  have hy := toNat_lt_dimword y
  have h2 := two_le_dimword α
  have e : (single_add x y c).1.toNat = (x.toNat + y.toNat + (if c then 1 else 0)) % dimword α := by
    have : (b2w c : word α).toNat = (if c then 1 else 0) := by
      unfold b2w; rw [toNat_n2w]; exact Nat.mod_eq_of_lt (by split <;> omega)
    simp only [single_add, BitVec.toNat_add, this]
    exact Nat.mod_add_mod ..
  have hc : (if c then 1 else 0) ≤ 1 := by split <;> omega
  rw [e]
  simp only [single_add, w2n]
  by_cases h : dimword α ≤ x.toNat + y.toNat + (if c then 1 else 0)
  · rw [if_pos h, Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]; omega
  · rw [if_neg h, Nat.mod_eq_of_lt (by omega)]; omega
private theorem mw_sub_two {α : Type} (a0 a1 b0 b1 : word α)
    (h : multiword.mw2n [b0, b1] ≤ multiword.mw2n [a0, a1]) :
    ∃ z0 z1, (multiword.mw_sub [a0, a1] [b0, b1] True).1 = [z0, z1] ∧
      multiword.mw2n [z0, z1] + multiword.mw2n [b0, b1] = multiword.mw2n [a0, a1] := by
  refine ⟨(single_add a0 (~~~b0) True).1, (single_add a1 (~~~b1) (single_add a0 (~~~b0) True).2).1, rfl, ?_⟩
  have e0 := single_add_val a0 (~~~b0) True
  have e1 := single_add_val a1 (~~~b1) (single_add a0 (~~~b0) True).2
  have l := mw2n_lt [(single_sub a0 b0 True).1, (single_sub a1 b1 (single_sub a0 b0 True).2).1]
  have la := mw2n_lt [a0, a1]
  simp only [single_sub, multiword.mw2n, w2n, List.length, Nat.mul_zero, Nat.add_zero, Nat.zero_add, Nat.pow_succ, Nat.pow_zero, Nat.one_mul] at l la h e0 e1 ⊢
  generalize single_add a0 (~~~b0) True = r0 at *
  generalize single_add a1 (~~~b1) r0.2 = r1 at *
  have n0 : (~~~b0).toNat = dimword α - 1 - b0.toNat := BitVec.toNat_not
  have n1 : (~~~b1).toNat = dimword α - 1 - b1.toNat := BitVec.toNat_not
  have h0 := toNat_lt_dimword b0
  have h1 := toNat_lt_dimword b1
  rw [n0] at e0; rw [n1] at e1
  rw [if_pos trivial] at e0
  have q1 : (if r0.2 then 1 else 0) ≤ 1 := by split <;> omega
  have q2 : (if r1.2 then 1 else 0) ≤ 1 := by split <;> omega
  generalize (if r0.2 then 1 else 0) = k0 at *
  generalize (if r1.2 then 1 else 0) = k1 at *
  have E1 := congrArg (dimword α * ·) e1
  simp only [Nat.mul_add] at E1
  have S : dimword α * (dimword α - 1 - b1.toNat) + dimword α * b1.toNat + dimword α = dimword α * dimword α := by
    rw [← Nat.mul_add, ← Nat.mul_succ]; congr 1; omega
  rcases (show k1 = 0 ∨ k1 = 1 by omega) with rfl | rfl
  · simp only [Nat.mul_zero] at E1; omega
  · simp only [Nat.mul_one] at E1; omega
private theorem shift_two {α : Type} (x y : word α) :
    ∃ z0 z1, multiword.mw_shift [x, y] = [z0, z1] ∧ multiword.mw2n [z0, z1] = multiword.mw2n [x, y] / 2 := by
  refine ⟨_, _, rfl, ?_⟩
  have hd := dimindex_pos α
  have hD : dimword α = 2 * 2 ^ (dimindex α - 1) := by
    unfold dimword; rw [← Nat.pow_succ']; congr 1; omega
  have hx := toNat_lt_dimword x
  have e : (word_or (word_lsr x 1) (word_lsl y (dimindex α - 1))).toNat
      = x.toNat / 2 + 2 ^ (dimindex α - 1) * (y.toNat % 2) := by
    show (x >>> 1 ||| y <<< (dimindex α - 1)).toNat = _
    rw [BitVec.toNat_or, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
    have : y.toNat * 2 ^ (dimindex α - 1) % 2 ^ dimindex α = 2 ^ (dimindex α - 1) * (y.toNat % 2) := by
      rw [show 2 ^ dimindex α = 2 * 2 ^ (dimindex α - 1) from hD, Nat.mul_mod_mul_right, Nat.mul_comm]
    rw [this, Nat.or_comm, ← Nat.two_pow_add_eq_or_of_lt (by omega), Nat.add_comm, Nat.pow_one]
  have e2 : (word_lsr y 1).toNat = y.toNat / 2 := by
    show (y >>> 1).toNat = _
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one]
  simp only [multiword.mw2n, w2n, Nat.mul_zero, Nat.add_zero, e, e2]
  have key : dimword α * y.toNat = 2 * (2 ^ (dimindex α - 1) * (y.toNat % 2) + dimword α * (y.toNat / 2)) := by
    conv => lhs; rw [← Nat.div_add_mod y.toNat 2]
    rw [Nat.mul_add, Nat.mul_add, hD]
    simp only [Nat.mul_assoc, Nat.mul_left_comm]; omega
  rw [key, Nat.add_mul_div_left _ _ (by omega : 0 < 2)]; omega
private theorem loop_spec {α : Type} (c N : Nat) : ∀ (k : Nat) (K x0 x1 m i0 i1 : word α),
    K.toNat = k → k ≤ dimindex α → multiword.mw2n [x0, x1] = c * 2 ^ k →
    multiword.mw2n [i0, i1] < c * 2 ^ k → m.toNat * (c * 2 ^ k) + multiword.mw2n [i0, i1] = N →
    m.toNat < 2 ^ (dimindex α - k) →
    ∃ q r0 r1, multiword.single_div_loop (K, [x0, x1], m, [i0, i1]) = (q, [r0, r1]) ∧
      multiword.mw2n [r0, r1] < c ∧ q.toNat * c + multiword.mw2n [r0, r1] = N := by
  intro k
  induction k with
  | zero =>
    intro K x0 x1 m i0 i1 hK _ _ hi hN _
    have : K = n2w 0 := BitVec.eq_of_toNat_eq (by rw [toNat_n2w, hK, Nat.zero_mod])
    rw [multiword.single_div_loop, if_pos this]
    exact ⟨_, _, _, rfl, by simpa using hi, by simpa using hN⟩
  | succ k ih =>
    intro K x0 x1 m i0 i1 hK hk hx hi hN hm
    have h2 := two_le_dimword α
    have : K ≠ n2w 0 := fun h => by rw [h, toNat_n2w, Nat.zero_mod] at hK; omega
    rw [multiword.single_div_loop, if_neg this]
    obtain ⟨y0, y1, hs, hv⟩ := shift_two x0 x1
    have hP : c * 2 ^ (k+1) = 2 * (c * 2 ^ k) := by rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm]
    have hv' : multiword.mw2n [y0, y1] = c * 2 ^ k := by rw [hv, hx, hP]; omega
    have hK' : (word_sub K (n2w 1)).toNat = k := by
      show (K - n2w 1).toNat = k
      rw [BitVec.toNat_sub_of_le] <;> simp only [BitVec.le_def, toNat_n2w, Nat.mod_eq_of_lt (show 1 < dimword α by omega)] <;> omega
    have hdd : dimindex α - k = (dimindex α - (k+1)) + 1 := by omega
    have hm2 : 2 * m.toNat + 1 < 2 ^ (dimindex α - k) := by rw [hdd, Nat.pow_succ]; omega
    have hle : 2 ^ (dimindex α - k) ≤ dimword α := Nat.pow_le_pow_right (by omega) (by omega)
    have hm' : (word_lsl m 1).toNat = 2 * m.toNat := by
      show (m <<< 1).toNat = _
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm]
      exact Nat.mod_eq_of_lt (show 2 * m.toNat < dimword α by omega)
    have hN' : (2 * m.toNat) * (c * 2 ^ k) + multiword.mw2n [i0, i1] = N := by
      rw [← hN, hP, Nat.mul_comm 2 m.toNat, Nat.mul_assoc]
    simp only [hs]
    have hcmp := mw_cmp_thm [i0, i1] [y0, y1] rfl
    by_cases hlt : multiword.mw2n [i0, i1] < c * 2 ^ k
    · have : multiword.mw_cmp [i0, i1] [y0, y1] = some True := by
        rw [hcmp, hv', if_neg (Nat.ne_of_lt hlt)]; simp [hlt]
      rw [if_pos this]
      exact ih _ _ _ _ _ _ hK' (by omega) hv' hlt (by rw [hm']; exact hN') (by rw [hm']; omega)
    · have : multiword.mw_cmp [i0, i1] [y0, y1] ≠ some True := by
        rw [hcmp, hv']; split
        · simp
        · simp [hlt]
      rw [if_neg this]
      obtain ⟨z0, z1, hz, hzv⟩ := mw_sub_two i0 i1 y0 y1 (by omega)
      have hm'' : (word_add (word_lsl m 1) (n2w 1)).toNat = 2 * m.toNat + 1 := by
        show (word_lsl m 1 + n2w 1).toNat = _
        rw [BitVec.toNat_add, hm', toNat_n2w, Nat.mod_eq_of_lt (show 1 < dimword α by omega)]
        exact Nat.mod_eq_of_lt (show 2 * m.toNat + 1 < dimword α by omega)
      have hsub : multiword.mw_sub [i0, i1] [y0, y1] True = ([z0, z1], (multiword.mw_sub [i0, i1] [y0, y1] True).2) := by
        rw [← hz]
      rw [hsub]
      refine ih _ _ _ _ _ _ hK' (by omega) hv' (by omega) ?_ (by rw [hm'']; exact hm2)
      rw [hm'', Nat.add_mul, Nat.one_mul]; omega
theorem single_div_full_thm : ∀ {α : Type} (a b c : word α), multiword.mw2n [b, a] < multiword.mw2n [n2w 0, c] → multiword.single_div_full a b c = single_div a b c := by
  intro α a b c h
  have h2 := two_le_dimword α
  have hd : dimindex α < dimword α := Nat.lt_two_pow_self
  have h0 : multiword.mw2n [n2w 0, c] = c.toNat * 2 ^ dimindex α := by
    simp only [multiword.mw2n, w2n, toNat_n2w, Nat.zero_mod, Nat.mul_zero, Nat.add_zero, Nat.zero_add]
    exact Nat.mul_comm _ _
  rw [h0] at h
  obtain ⟨q, r0, r1, e, hr, hq⟩ := loop_spec c.toNat (multiword.mw2n [b, a]) (dimindex α) (n2w (dimindex α)) (n2w 0) c (n2w 0) b a
    (by rw [toNat_n2w, Nat.mod_eq_of_lt hd]) (Nat.le_refl _) h0 h (by simp [toNat_n2w]) (by simp [toNat_n2w])
  have hc : 0 < c.toNat := by omega
  have hN : multiword.mw2n [b, a] = a.toNat * dimword α + b.toNat := by
    simp only [multiword.mw2n, w2n, Nat.mul_zero, Nat.add_zero, Nat.mul_comm a.toNat]; omega
  have u := DIVMOD_UNIQ (multiword.mw2n [b, a]) c.toNat q.toNat (multiword.mw2n [r0, r1]) ⟨hq.symm, hr⟩
  have hr0 : multiword.mw2n [r0, r1] = r0.toNat := by
    have hcD := toNat_lt_dimword c
    have : r1.toNat = 0 := by
      rcases Nat.eq_zero_or_pos r1.toNat with h | h
      · exact h
      · have := Nat.le_mul_of_pos_right (dimword α) h
        simp only [multiword.mw2n, w2n, Nat.mul_zero, Nat.add_zero] at hr; omega
    simp [multiword.mw2n, w2n, this]
  unfold multiword.single_div_full
  rw [e]
  simp only [single_div, w2n, ← hN, u.1, u.2, hr0, HD]
  simp
-- alignment
private theorem toNat_align {α : Type} (p : Nat) (w : word α) : (align p w).toNat = w.toNat / 2 ^ p * 2 ^ p := by
  have hd := dimindex_pos α
  have hw := toNat_lt_dimword w
  have e : dimindex α - 1 + 1 = dimindex α := by omega
  have hm : w.toNat % 2 ^ dimindex α = w.toNat := Nat.mod_eq_of_lt hw
  have h1 := Nat.div_add_mod w.toNat (2 ^ p)
  rw [Nat.mul_comm] at h1
  unfold align word_slice SLICE MOD_2EXP
  rw [toNat_n2w, e, w2n, hm, Nat.mod_eq_of_lt (by omega)]; omega
private theorem align_shift' {α : Type} (n : Nat) (a : word α) : align n a = word_lsl (word_lsr a n) n := by
  apply BitVec.eq_of_toNat_eq
  have := toNat_lt_dimword a
  have := Nat.div_mul_le_self a.toNat (2 ^ n)
  rw [toNat_align]
  simp only [word_lsl, word_lsr, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  exact (Nat.mod_eq_of_lt (show _ < dimword α by omega)).symm
private theorem aligned_iff {α : Type} (n : Nat) (w : word α) : aligned n w ↔ w.toNat % 2 ^ n = 0 := by
  have h1 := Nat.div_add_mod w.toNat (2 ^ n)
  rw [Nat.mul_comm] at h1
  unfold aligned
  rw [← BitVec.toNat_inj, toNat_align]; omega
private theorem aligned_add_mul {α : Type} (n m : Nat) (a : word α) : aligned n (a + n2w (m * 2 ^ n)) ↔ aligned n a := by
  rw [aligned_iff, aligned_iff, BitVec.toNat_add, toNat_n2w]
  change (a.toNat + m * 2 ^ n % dimword α) % dimword α % 2 ^ n = 0 ↔ _
  rw [Nat.add_mod_mod]
  by_cases h : n ≤ dimindex α
  · have hd : 2 ^ n ∣ dimword α := Nat.pow_dvd_pow 2 h
    rw [Nat.mod_mod_of_dvd _ hd, Nat.add_mul_mod_self_right]
  · have hd : dimword α ∣ 2 ^ n := Nat.pow_dvd_pow 2 (by omega)
    have : (a.toNat + m * 2 ^ n) % dimword α = a.toNat := by
      obtain ⟨k, hk⟩ := hd
      rw [hk, show m * (dimword α * k) = dimword α * (m * k) from Nat.mul_left_comm .., Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt (toNat_lt_dimword a)
    rw [this]
theorem MOD_0_aligned : ∀ {α : Type} (n m : Nat), n % 2 ^ m = 0 → aligned m (n2w n : word α) := by
  intro α n m h
  have := (aligned_add_mul (α := α) m (n / 2 ^ m) (n2w 0)).2 (by simp [aligned_iff, toNat_n2w])
  rwa [show n / 2 ^ m * 2 ^ m = n from Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h),
    show (n2w 0 : word α) + n2w n = n2w n from BitVec.zero_add _] at this
-- alignment
theorem align_add_aligned : ∀ {α : Type} (n : Nat) (a b : word α), aligned n a ∧ w2n b < 2 ^ n → align n (a + b) = a := by
  intro α n a b ⟨ha, hb⟩
  rw [aligned_iff] at ha
  apply BitVec.eq_of_toNat_eq
  rw [toNat_align]
  have hal := toNat_lt_dimword a
  have hbl := toNat_lt_dimword b
  have key : a.toNat + b.toNat < dimword α := by
    by_cases h : n ≤ dimindex α
    · obtain ⟨k, hk⟩ : 2 ^ n ∣ dimword α := Nat.pow_dvd_pow 2 h
      obtain ⟨j, hj⟩ := Nat.dvd_of_mod_eq_zero ha
      rw [hk, hj] at hal
      have := Nat.mul_le_mul_left (2 ^ n) (Nat.succ_le_of_lt (Nat.lt_of_mul_lt_mul_left hal))
      rw [Nat.mul_succ] at this
      simp only [w2n] at hb; omega
    · have : dimword α ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) (by omega)
      have : a.toNat = 0 := by rwa [Nat.mod_eq_of_lt (by omega)] at ha
      omega
  rw [BitVec.toNat_add, show (a.toNat + b.toNat) % 2 ^ dimindex α = a.toNat + b.toNat from Nat.mod_eq_of_lt key]
  obtain ⟨j, hj⟩ := Nat.dvd_of_mod_eq_zero ha
  simp only [w2n] at hb
  rw [hj, Nat.mul_add_div (Nat.two_pow_pos n), Nat.div_eq_of_lt hb, Nat.add_zero, Nat.mul_comm]
-- alignment
theorem align_aligned : ∀ {α : Type} (n : Nat) (a : word α), aligned n a → align n a = a := fun _ _ h => h
-- alignment
theorem align_bitwise_and : ∀ {α : Type} (n : Nat) (a : word α), align n a = a &&& word_lsl word_T n := by
  intro α n a
  rw [align_shift']
  have : (word_T : word α) = BitVec.allOnes _ := by
    apply BitVec.eq_of_toNat_eq
    have := two_le_dimword α
    unfold word_T UINT_MAX
    rw [toNat_n2w, BitVec.toNat_allOnes, Nat.mod_eq_of_lt (by omega)]; rfl
  rw [this]
  ext i hi
  simp only [word_lsl, word_lsr, BitVec.getElem_and, BitVec.getElem_shiftLeft, BitVec.getElem_ushiftRight, BitVec.getElem_allOnes]
  by_cases h : i < n
  · simp [h]
  · simp [h, show n + (i - n) = i by omega, BitVec.getLsbD_eq_getElem hi]
-- alignment
theorem align_shift : ∀ {α : Type} (n : Nat) (a : word α), align n a = word_lsl (word_lsr a n) n := fun n a => align_shift' n a
-- alignment
theorem align_w2n : ∀ {α : Type} (n : Nat) (a : word α), align n a = n2w (w2n a / 2 ^ n * 2 ^ n) := by
  intro α n a
  apply BitVec.eq_of_toNat_eq
  have := toNat_lt_dimword a
  have := Nat.div_mul_le_self a.toNat (2 ^ n)
  rw [toNat_align, toNat_n2w]
  exact (Nat.mod_eq_of_lt (show _ < dimword α by omega)).symm
-- alignment
theorem aligned_0 : ∀ {α β : Type}, (∀ (n : Nat), aligned n (n2w 0 : word α)) ∧ ∀ (a : word β), aligned 0 a := by
  intro α β
  exact ⟨fun n => by simp [aligned_iff, toNat_n2w], fun a => by simp [aligned_iff, Nat.mod_one]⟩
-- alignment
theorem aligned_add_pow : ∀ {α : Type},
  (∀ (a : word α) (n : Nat), aligned n (a + n2w (2 ^ n)) = aligned n a) ∧
    ∀ (n m : Nat) (a : word α), aligned n (a + n2w (m * 2 ^ n)) = aligned n a := by
  intro α
  refine ⟨fun a n => ?_, fun n m a => propext (aligned_add_mul n m a)⟩
  have := propext (aligned_add_mul n 1 a)
  rwa [Nat.one_mul] at this
-- alignment
theorem aligned_align : ∀ {α : Type} (n : Nat) (a : word α), aligned n (align n a) := by
  intro α n a
  rw [aligned_iff, toNat_align]; exact Nat.mul_mod_left _ _
-- alignment
theorem aligned_bitwise_and : ∀ {α : Type} (n : Nat) (a : word α), aligned n a = (a &&& n2w (2 ^ n - 1) = n2w 0) := by
  intro α n a
  apply propext
  rw [aligned_iff, ← BitVec.toNat_inj, BitVec.toNat_and, toNat_n2w, toNat_n2w, Nat.zero_mod]
  have : a.toNat &&& ((2 ^ n - 1) % dimword α) = a.toNat % 2 ^ n := by
    apply Nat.eq_of_testBit_eq
    intro i
    unfold dimword
    rw [Nat.testBit_and, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one]
    by_cases h : i < dimindex α
    · simp [h, Bool.and_comm]
    · have : a.toNat.testBit i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le a.isLt (Nat.pow_le_pow_right (by omega) (by omega)))
      simp [this]
  rw [this]
-- alignment
theorem aligned_w2n : ∀ {α : Type} (n : Nat) (a : word α), aligned n a = (w2n a % 2 ^ n = 0) := fun n a => propext (aligned_iff n a)
-- alignment
theorem byte_aligned_add : ∀ {α : Type} (a b : word α), byte_aligned a ∧ byte_aligned b → byte_aligned (a + b) := by
  intro α a b ⟨ha, hb⟩
  unfold byte_aligned at *
  rw [aligned_iff] at *
  generalize LOG2 (dimindex α / 8) = n at *
  rw [BitVec.toNat_add]
  by_cases h : n ≤ dimindex α
  · rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 h), Nat.add_mod, ha, hb]; simp
  · have hle : dimword α ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) (by omega)
    have := toNat_lt_dimword a
    have := toNat_lt_dimword b
    rw [Nat.mod_eq_of_lt (by omega)] at ha hb
    simp [ha, hb]
-- address
theorem word_LSL_n2w : ∀ {α : Type} (n m : Nat), word_lsl (n2w n : word α) m = n2w (n * 2 ^ m) := by
  intro α n m
  apply BitVec.eq_of_toNat_eq
  simp only [word_lsl, BitVec.toNat_shiftLeft, toNat_n2w, Nat.shiftLeft_eq]
  show n % dimword α * 2 ^ m % dimword α = _
  rw [Nat.mod_mul_mod]
-- address
theorem word_arith_lemma1 : ∀ {α : Type} (a : word α) (n m : Nat),
  (n2w n : word α) + n2w m = n2w (n + m) ∧ a + n2w n + n2w m = a + n2w (n + m) ∧ a - n2w n - n2w m = a - n2w (n + m) := by
  intro α a n m
  have e : (n2w n : word α) + n2w m = n2w (n + m) := (BitVec.ofNat_add ..).symm
  refine ⟨e, by rw [BitVec.add_assoc, e], ?_⟩
  rw [← e]
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.add_assoc]
-- address
private theorem n2w_sub_le {α : Type} (n m : Nat) (h : m ≤ n) : (n2w (n - m) : word α) = n2w n - n2w m := by
  have : (n2w n : word α) = n2w (n - m) + n2w m := by
    rw [n2w, n2w, n2w, ← BitVec.ofNat_add, Nat.sub_add_cancel h]
  rw [this, BitVec.add_sub_cancel]
theorem word_arith_lemma2 : ∀ {α : Type} (n m : Nat), (n2w n : word α) - n2w m = if n < m then -n2w (m - n) else n2w (n - m) := by
  intro α n m
  split
  · rw [n2w_sub_le _ _ (by omega), BitVec.neg_sub]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_comm]
  · rw [n2w_sub_le _ _ (by omega)]
-- address
theorem word_arith_lemma4 : ∀ {α : Type} (a : word α) (n m : Nat), a + n2w n - n2w m = if n < m then a - n2w (m - n) else a + n2w (n - m) := by
  intro α a n m
  split
  · rw [n2w_sub_le m n (by omega)]; grind
  · rw [n2w_sub_le n m (by omega)]; grind
-- While
theorem FULL_LEAST_INTRO : ∀ (f : Nat → Prop) (n : Nat), f n → f (LEAST f) ∧ LEAST f ≤ n := by
  intro f n h
  have s := least_spec f ⟨n, h⟩
  exact ⟨s.1, Nat.le_of_not_lt fun c => s.2 n c h⟩
-- While
theorem LEAST_EXISTS : ∀ (f : Nat → Prop), Exists f = (f (LEAST f) ∧ ∀ (n : Nat), n < LEAST f → ¬f n) := by
  intro f; apply propext
  exact ⟨least_spec f, fun h => ⟨_, h.1⟩⟩
-- While
theorem LEAST_INTRO : ∀ (f : Nat → Prop) (n : Nat), f n → f (LEAST f) := fun f n h => (least_spec f ⟨n, h⟩).1
-- While
theorem LESS_LEAST : ∀ (f : Nat → Prop) (n : Nat), n < LEAST f → ¬f n := by
  intro f n h hf
  exact (least_spec f ⟨n, hf⟩).2 n h hf
-- HOL4 marks these with `[simp]`
attribute [hol_ss] EQ_MULT_LCANCEL EQ_MULT_RCANCEL ONE_LT_EXP
end Hol4Facts
