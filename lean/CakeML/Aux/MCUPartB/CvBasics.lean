/-
  Auxiliary (part B of the saved certificates): computation lemmas for the `cv` translations of the basis functions.
-/
import CakeML.Basis.Pure.BasisCv
import CakeML.Aux.M7PartE.IntCerts

noncomputable section
open Classical
namespace Aux.MCUPartB
open HOL mlstring misc mlsexp basis_cv
open mlint (toChar num_to_chars exp_for_dec_enc)
set_option maxHeartbeats 1000000

theorem cT (i j : Nat) : c2b (cv_lt (.Num i) (.Num j)) ↔ i < j := Aux.M7PartC.cvTest i j
theorem cTp1 (a b c : cv) : c2b (cv_lt (.Pair a b) c) ↔ False := by
  simp only [cv_lt, c2b]; simp
theorem cTp2 (a b c : cv) : c2b (cv_lt c (.Pair a b)) ↔ False := by
  cases c <;> simp only [cv_lt, c2b] <;> simp
theorem cN (n : Nat) : c2b (cv.Num n) ↔ n ≠ 0 := basis_cv.Aux.c2b_Num n
theorem cPP (a b : cv) : c2b (.Pair a b) ↔ False := by simp [c2b]
theorem cPair (a b : cv) : c2b (cv_ispair (.Pair a b)) ↔ True := by simp [cv_ispair, c2b]
theorem cNum (n : Nat) : c2b (cv_ispair (.Num n)) ↔ False := by simp [cv_ispair, c2b]
theorem cB (p : Prop) : c2b (b2c p) ↔ p := by
  by_cases h : p <;> simp [b2c, h, c2b]
theorem cIf (p q r : cv) : cv_if p q r = if c2b p then q else r := rfl
theorem cEq (p q : cv) : c2b (cv_eq p q) ↔ p = q := cB _
theorem cFst (a b : cv) : cv_fst (.Pair a b) = a := rfl
theorem cSnd (a b : cv) : cv_snd (.Pair a b) = b := rfl
theorem cFstN (n : Nat) : cv_fst (.Num n) = .Num 0 := rfl
theorem cSndN (n : Nat) : cv_snd (.Num n) = .Num 0 := rfl
theorem cAdd (m n : Nat) : cv_add (.Num m) (.Num n) = .Num (m + n) := rfl
theorem cSub (m n : Nat) : cv_sub (.Num m) (.Num n) = .Num (m - n) := rfl
theorem cDiv (m n : Nat) : cv_div (.Num m) (.Num n) = .Num (m / n) := rfl
theorem cMod (m n : Nat) : cv_mod (.Num m) (.Num n) = .Num (m % n) := rfl

/-- compute with constructors of `cv` -/
macro "cvs" : tactic => `(tactic| simp only [cT, cTp1, cTp2, cN, cPP, cPair, cNum, cB, cIf, cEq, cFst, cSnd, cFstN,
  cSndN, cAdd, cSub, cDiv, cMod, dite_eq_ite, if_true, if_false, dif_pos, not_false_eq_true, ne_eq, not_true,
  Nat.lt_irrefl, Nat.zero_lt_one, Nat.not_lt_zero, Nat.lt_add_one])

theorem even_iff (k : Nat) : EVEN k ↔ k % 2 = 0 := by
  induction k with
  | zero => simp [EVEN]
  | succ n ih => rw [EVEN, ih]; omega

theorem cEven (k : Nat) : c2b (cv_sub (.Num 1) (cv_mod (.Num k) (.Num 2))) ↔ EVEN k := by
  rw [cMod, cSub, cN, even_iff]; omega

section
variable {α : Type}

theorem cvAppend (f : α → cv) (xs ys : List α) :
    cv_APPEND (from_list f xs) (from_list f ys) = from_list f (xs ++ ys) := by
  induction xs with
  | nil => rw [cv_APPEND, from_list]; cvs; rfl
  | cons x xs ih => rw [cv_APPEND, from_list]; cvs; rw [ih]; rfl

theorem cvLen (f : α → cv) (xs : List α) : ∀ n, cv_LEN (from_list f xs) (.Num n) = .Num (xs.length + n) := by
  induction xs with
  | nil => intro n; rw [cv_LEN, from_list]; cvs; simp
  | cons x xs ih =>
    intro n
    rw [cv_LEN, from_list]; cvs; rw [ih]
    simp only [List.length_cons]; congr 1; omega

theorem cvFlat (f : α → cv) (xs : List (List α)) :
    cv_FLAT (from_list (from_list f) xs) = from_list f (FLAT xs) := by
  induction xs with
  | nil => rw [cv_FLAT, from_list]; cvs; rfl
  | cons x xs ih => rw [cv_FLAT, from_list]; cvs; rw [ih, cvAppend]; rfl

theorem cvEl [Nonempty α] (f : α → cv) : ∀ (n : Nat) (xs : List α), n < xs.length →
    cv_EL (.Num n) (from_list f xs) = f (EL n xs) := by
  intro n
  induction n with
  | zero =>
    intro xs h
    cases xs with
    | nil => cases h
    | cons x xs => rw [cv_EL, from_list]; cvs; rfl
  | succ n ih =>
    intro xs h
    cases xs with
    | nil => cases h
    | cons x xs =>
      rw [cv_EL, from_list, dif_pos ((cT _ _).mpr (Nat.succ_pos n))]; cvs
      exact ih xs (Nat.lt_of_succ_lt_succ h)

theorem cvInsert (f : α → cv) (a : α) (k : Nat) : ∀ t : spt α,
    cv_insert (.Num k) (f a) (from_sptree_sptree_spt f t) = from_sptree_sptree_spt f (sptree.insert k a t) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro t
    by_cases hk : k = 0
    · subst hk
      cases t <;> rw [cv_insert, sptree.insert] <;> simp only [from_sptree_sptree_spt] <;> cvs <;> simp [from_sptree_sptree_spt]
    · have h0 : 0 < k := Nat.pos_of_ne_zero hk
      have ih' := ih ((k - 1) / 2) (by omega)
      have hl := ih' .LN
      simp only [from_sptree_sptree_spt] at hl
      cases t <;> rw [cv_insert, sptree.insert] <;> simp only [from_sptree_sptree_spt] <;>
        simp only [cIf, cEven] <;> cvs <;> simp only [h0, hk, if_true, if_false, dif_pos] <;>
        by_cases he : EVEN k <;> simp [he, from_sptree_sptree_spt, ih', hl]

theorem cvLookup (f : α → cv) (k : Nat) : ∀ t : spt α,
    cv_lookup (.Num k) (from_sptree_sptree_spt f t) = from_option f (sptree.lookup k t) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro t
    by_cases hk : k = 0
    · subst hk
      cases t <;> rw [cv_lookup, sptree.lookup] <;> simp only [from_sptree_sptree_spt] <;> cvs <;> simp [from_option]
    · have h0 : 0 < k := Nat.pos_of_ne_zero hk
      have ih' := ih ((k - 1) / 2) (by omega)
      cases t <;> rw [cv_lookup, sptree.lookup] <;> simp only [from_sptree_sptree_spt] <;>
        simp only [cIf, cEven] <;> cvs <;> (try simp only [h0, hk, if_true, if_false]) <;>
        first
          | rfl
          | (by_cases he : EVEN k <;> simp [he, ih'])
end

/-! decimal digits -/

theorem ntc0 (i k : Nat) (acc : string) :
    num_to_chars i 0 k acc = num_to_chars (i / 100000000) 8 (i % 100000000 + k) acc := by
  refine congrArg (fun m => num_to_dec_string m ++ acc) ?_
  show k + i * 1 = i % 100000000 + k + i / 100000000 * 100000000
  omega

theorem ntcS1 (n k : Nat) (acc : string) (hk : k < 10) : num_to_chars 0 (n + 1) k acc = toChar k :: acc := by
  rw [num_to_chars, Nat.zero_mul, Nat.add_zero, Aux.M7PartE.dec_small hk]; rfl

theorem ntcS2 (i n k : Nat) (acc : string) (h : ¬(k < 10 ∧ i = 0)) :
    num_to_chars i (n + 1) k acc = num_to_chars i n (k / 10) (toChar (k % 10) :: acc) := by
  have hp : i * 10 ^ (n + 1) = 10 * (i * 10 ^ n) := by
    rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm]
  have hx : i ≠ 0 → 1 ≤ i * 10 ^ n := fun h =>
    Nat.mul_pos (Nat.pos_of_ne_zero h) (Nat.pow_pos (by decide))
  simp only [num_to_chars]
  rw [hp]
  generalize i * 10 ^ n = x at *
  have hn : 10 ≤ k + 10 * x := by
    by_cases hi : i = 0
    · have : ¬ k < 10 := fun h' => h ⟨h', hi⟩
      omega
    · have := hx hi
      omega
  rw [Aux.M7PartE.dec_step hn, show (k + 10 * x) / 10 = k / 10 + x by omega,
    show (k + 10 * x) % 10 = k % 10 by omega]
  simp

theorem k_toChar (d : Nat) (h : mlint_toChar_pre d) : from_char (toChar d) = cv_mlint_toChar (.Num d) := by
  have h0 : ORD (chr '0') = 48 := by decide
  have hA : ORD (chr 'A') = 65 := by decide
  have hp : (d < 10 → 48 + d < 256) ∧ (¬d < 10 → 65 + d < 266) := by
    cases h with
    | rule h => rw [h0, hA] at h; exact h
  have ho : ∀ n, n < 256 → ORD (CHR n) = n := by
    intro n hn
    simp only [CHR, dif_pos hn, ORD]
  unfold cv_mlint_toChar toChar
  cvs
  rw [h0, hA]
  split <;> simp only [from_char] <;> rw [ho _ (by omega)]

theorem cvToChar (d : Nat) (h : d < 16) : from_char (toChar d) = cv_mlint_toChar (.Num d) :=
  k_toChar d (IMP_toChar_pre d h)

theorem cvDigits (i v k : Nat) (acc : string) (h : mlint_num_to_chars_pre i v k acc) :
    from_list from_char (num_to_chars i v k acc) =
    cv_mlint_num_to_chars (.Num i) (.Num v) (.Num k) (from_list from_char acc) := by
  induction h with
  | rule i v k acc h1 h2 h3 h4 ih1 ih2 =>
    rw [cv_mlint_num_to_chars]
    cases v with
    | zero =>
      cvs
      rw [ntc0]
      exact ih1 rfl
    | succ n =>
      rw [dif_pos ((cT _ _).mpr (Nat.succ_pos n))]
      cvs
      by_cases hk : k < 10
      · by_cases hi : i = 0
        · subst hi
          rw [ntcS1 _ _ _ hk]
          simp only [hk, if_true, cEq]
          rw [← cvToChar k (by omega)]; rfl
        · rw [ntcS2 _ _ _ _ (fun h => hi h.2)]
          simp only [hk, if_true, cEq, cv.Num.injEq, hi, if_false, Nat.add_sub_cancel]
          rw [← cvToChar (k % 10) (by omega)]
          exact ih2 n rfl (fun e => (hi e).elim)
      · rw [ntcS2 _ _ _ _ (fun h => hk h.1)]
        simp only [hk, if_false, cN, ne_eq, not_true, Nat.add_sub_cancel]
        rw [← cvToChar (k % 10) (by omega)]
        exact ih2 n rfl (fun _ => hk)

theorem num_natAbs (i : Int) : HOL.Num i = i.natAbs := by
  rw [← basis_cv.Num_ABS, Aux.M3PartC.num_abs]

end Aux.MCUPartB
