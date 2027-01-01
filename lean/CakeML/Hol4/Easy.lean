import CakeML.Hol4.Maps
import CakeML.Prelude.M18Library
import CakeML.Prelude.M19Library
import CakeML.Prelude.IntBitwise
open scoped Hol4
/-! Facts of HOL4's library about words, integers, bits, division, sparse trees and lists, under their HOL4 names.
The statements come from HOL4's own theorems. -/
open Classical HOL
set_option autoImplicit false
namespace Hol4Facts
-- address
theorem WORD_EQ_ADD_CANCEL : ∀ {α : Type} (a b c : word α),
  (a + b = c + b) = (a = c) ∧
    (b + a = c + b) = (a = c) ∧
      (a + b = b + c) = (a = c) ∧
        (b + a = b + c) = (a = c) ∧ (b = c + b) = (c = n2w 0) ∧ (a + b = b) = (a = n2w 0) ∧ (b = b + c) = (c = n2w 0) ∧ (b + a = b) = (a = n2w 0) := by (intros; repeat' apply And.intro) <;> (intros; first | omega | grind | (simp_all; done))
-- address
theorem WORD_EQ_XOR_ZERO : ∀ {α : Type} (a b : word α), (a ^^^ b = n2w 0) = (a = b) := by simp
-- alignment
theorem byte_align_aligned : ∀ {α : Type} (a : word α), byte_aligned a = (byte_align a = a) := by (intros; ac_rfl)
-- arithmetic
theorem EXP_POS : ∀ (m n : Nat), 0 < m → 0 < m ^ n := by grind
-- arithmetic
theorem GREATER_DEF : ∀ (n m : Nat), (n > m) = (m < n) := by simp
-- arithmetic
theorem GREATER_EQ : ∀ (n m : Nat), (n ≥ m) = (m ≤ n) := by simp
-- arithmetic
theorem LESS_EQUAL_ANTISYM : ∀ (n m : Nat), n ≤ m ∧ m ≤ n → n = m := by omega
-- arithmetic
theorem LESS_MOD : ∀ (n m : Nat), m < n → m % n = m := by (intro l; induction l <;> simp_all <;> done)
-- arithmetic
theorem LESS_MONO_EQ : ∀ (n m : Nat), (Nat.succ n < Nat.succ m) = (n < m) := by simp
-- arithmetic
theorem LESS_OR_EQ : ∀ (n m : Nat), (n ≤ m) = (n < m ∨ n = m) := by grind
-- arithmetic
theorem LE_MULT_LCANCEL : ∀ (n m k : Nat), (n * m ≤ n * k) = (n = 0 ∨ m ≤ k) := by (intro l; induction l <;> grind)
-- arithmetic
theorem LT_MULT_LCANCEL : ∀ (n m k : Nat), (n * m < n * k) = (0 < n ∧ m < k) := by (intro l; induction l <;> simp_all <;> done)
-- arithmetic
theorem MOD_MOD_LESS_EQ : ∀ (n m k : Nat), 0 < m ∧ m ≤ k → n % m % k = n % m := by intro n m k h; exact Nat.mod_eq_of_lt (by have := Nat.mod_lt n h.1; omega)
-- arithmetic
theorem MOD_MULT : ∀ (n m : Nat), m < n → ∀ (k : Nat), (k * n + m) % n = m := by (intro l; induction l <;> simp_all <;> done)
-- arithmetic
theorem MOD_MULT_MOD : ∀ (n m : Nat), 0 < m ∧ 0 < n → ∀ (k : Nat), k % (m * n) % m = k % m := by simp
-- arithmetic
theorem MOD_PLUS : ∀ (n m k : Nat), (m % n + k % n) % n = (m + k) % n := by simp
-- arithmetic
theorem MOD_TIMES : ∀ (n m k : Nat), (m * n + k) % n = k % n := by simp
-- arithmetic
theorem MOD_UNIQUE : ∀ (n m k : Nat), (∃ (i : Nat), m = i * n + k ∧ k < n) → m % n = k := by (intro l; induction l <;> simp_all <;> done)
-- arithmetic
theorem MULT_DIV_2 : ∀ (n : Nat), 2 * n / 2 = n := by omega
-- arithmetic
theorem MULT_EQ_0 : ∀ (n m : Nat), (n * m = 0) = (n = 0 ∨ m = 0) := by (intro l; induction l <;> grind)
-- arithmetic
theorem MULT_SUC : ∀ (n m : Nat), n * Nat.succ m = n + n * m := by grind
-- arithmetic
theorem MULT_TO_DIV : ∀ (n m : Nat), 0 < m → m * n / m = n := by simp_all
-- arithmetic
theorem NOT_ZERO_LT_ZERO : ∀ (n : Nat), (¬n = 0) = (0 < n) := by grind
-- arithmetic
theorem ONE : 1 = Nat.succ 0 := by rfl
-- arithmetic
theorem PRE_SUB1 : ∀ (n : Nat), PRE n = n - 1 := by (intros; ac_rfl)
-- arithmetic
theorem SUB_0 : ∀ (n : Nat), 0 - n = 0 ∧ n - 0 = n := by omega
-- arithmetic
theorem SUB_LEFT_ADD : ∀ (n m k : Nat), n + (m - k) = if m ≤ k then n else n + m - k := by grind
-- arithmetic
theorem SUB_SUB : ∀ (n m : Nat), m ≤ n → ∀ (k : Nat), k - (n - m) = k + m - n := by omega
-- arithmetic
theorem SUC_POS : ∀ (n : Nat), 0 < Nat.succ n := by omega
-- arithmetic
theorem TIMES2 : ∀ (n : Nat), 2 * n = n + n := by omega
-- arithmetic
theorem TWO : 2 = Nat.succ 1 := by rfl
-- arithmetic
theorem ZERO_LESS_EQ : ∀ (n : Nat), 0 ≤ n := by omega
-- arithmetic
theorem ZERO_LESS_MULT : ∀ (n m : Nat), (0 < n * m) = (0 < n ∧ 0 < m) := by (intro l; induction l <;> simp_all <;> done)
-- arithmetic
theorem ZERO_MOD : ∀ (n : Nat), 0 < n → 0 % n = 0 := by simp
-- bit
theorem BIT_DEF : ∀ (n m : Nat), BIT n m = (m / 2 ^ n % 2 = 1) := by (intros; ac_rfl)
-- bit
theorem DIV_GT0 : ∀ (n m : Nat), m ≤ n ∧ 0 < m → 0 < n / m := by simp_all
-- bool
theorem COND_RATOR : ∀ {α β : Type} (p : Prop) (f g : α → β) (x : α), (if p then f else g) x = if p then f x else g x := by grind
-- bool
theorem CONJ_SYM : ∀ (p q : Prop), (p ∧ q) = (q ∧ p) := by grind
-- bool
theorem EQ_IMP_THM : ∀ (p q : Prop), (p = q) = ((p → q) ∧ (q → p)) := by grind
-- bool
theorem ETA_AX : ∀ {α β : Type} (f : α → β), f = f := by simp
-- bool
theorem ETA_THM : ∀ {α β : Type} (f : α → β), (fun x => f x) = f := by simp
-- bool
theorem EXISTS_OR_THM : ∀ {α : Type} (f g : α → Prop), (∃ (x : α), f x ∨ g x) = (Exists f ∨ Exists g) := by grind
-- bool
theorem IMP_EQ_DISJ : ∀ (p q : Prop), (p → q) = (¬p ∨ q) := by grind
-- bool
theorem LET_DEF : ∀ {α β : Type}, (fun (f : α → β) => f) = fun (f : α → β) => f := by simp
-- combin
theorem o_ABS_R : ∀ {α β γ : Type} (f : γ → β) (g : α → γ), f ∘ g = fun (x : α) => f (g x) := by grind
-- combin
theorem o_THM : ∀ {α β γ : Type} (f : α → β) (g : γ → α) (x : γ), (f ∘ g) x = f (g x) := by simp
-- finite_map
theorem FLOOKUP_DRESTRICT : ∀ {α β : Type} (x : fmap α β) (f : α → Prop) (y : α), FLOOKUP (DRESTRICT x f) y = if IN y f then FLOOKUP x y else none := by (intros; ac_rfl)
-- integer
theorem INT_ABS : ∀ (i : Int), ABS i = if i < int_of_num 0 then -i else i := by (intros; ac_rfl)
-- integer
theorem INT_ABS_NUM : ∀ (n : Nat), ABS (int_of_num n) = int_of_num n := by (intros; ac_rfl)
-- integer
theorem INT_ADD : ∀ (n m : Nat), int_of_num n + int_of_num m = int_of_num (n + m) := by simp
-- integer
theorem INT_ADD_COMM : ∀ (i j : Int), j + i = i + j := by omega
-- integer
theorem INT_EQ_RADD : ∀ (i j k : Int), (i + k = j + k) = (i = j) := by simp
-- integer
theorem INT_LE : ∀ (n m : Nat), (int_of_num n ≤ int_of_num m) = (n ≤ m) := by simp
-- integer
theorem INT_LE_TRANS : ∀ (i j k : Int), i ≤ j ∧ j ≤ k → i ≤ k := by omega
-- integer
theorem INT_LT : ∀ (n m : Nat), (int_of_num n < int_of_num m) = (n < m) := by simp
-- integer
theorem INT_MUL : ∀ (n m : Nat), int_of_num n * int_of_num m = int_of_num (n * m) := by simp
-- integer
theorem INT_MUL_COMM : ∀ (i j : Int), j * i = i * j := by grind
-- integer
theorem INT_MUL_RNEG : ∀ (i j : Int), i * -j = -(i * j) := by grind
-- integer
theorem INT_NEG_ADD : ∀ (i j : Int), -(i + j) = -i + -j := by omega
-- integer
theorem INT_POS : ∀ (n : Nat), int_of_num 0 ≤ int_of_num n := by simp
-- integer
theorem INT_SUB_LDISTRIB : ∀ (i j k : Int), i * (j - k) = i * j - i * k := by grind
-- integer
theorem INT_SUB_RDISTRIB : ∀ (i j k : Int), (i - j) * k = i * k - j * k := by grind
-- integer
theorem int_ge : ∀ (i j : Int), (i ≥ j) = (j ≤ i) := by simp
-- integer
theorem int_gt : ∀ (i j : Int), (i > j) = (j < i) := by simp
-- list
theorem LENGTH_APPEND : ∀ {α : Type} (l l₁ : List α), LENGTH (APPEND l l₁) = LENGTH l + LENGTH l₁ := by simp
-- list
theorem LENGTH_DROP : ∀ {α : Type} (n : Nat) (l : List α), LENGTH (DROP n l) = LENGTH l - n := by simp
-- list
theorem LENGTH_NIL_SYM : ∀ {α : Type} (l : List α), (0 = LENGTH l) = (l = []) := by grind
-- list
theorem LENGTH_TAKE : ∀ {α : Type} (n : Nat) (l : List α), n ≤ LENGTH l → LENGTH (TAKE n l) = n := by simp_all
-- list
theorem LENGTH_TAKE_EQ : ∀ {α : Type} (n : Nat) (l : List α), LENGTH (TAKE n l) = if n ≤ LENGTH l then n else LENGTH l := by grind
-- list
theorem MAP_APPEND : ∀ {α β : Type} (f : α → β) (l l₁ : List α), MAP f (APPEND l l₁) = APPEND (MAP f l) (MAP f l₁) := by simp
-- list
theorem MAP_EQ_NIL : ∀ {α β : Type} (l : List α) (f : α → β), (MAP f l = []) = (l = []) ∧ ([] = MAP f l) = (l = []) := by simp
-- list
theorem REVERSE_APPEND : ∀ {α : Type} (l l₁ : List α), REVERSE (APPEND l l₁) = APPEND (REVERSE l₁) (REVERSE l) := by simp
-- list
theorem TAKE_DROP : ∀ {α : Type} (n : Nat) (l : List α), APPEND (TAKE n l) (DROP n l) = l := by simp
-- pair
theorem ELIM_UNCURRY : ∀ {α β γ : Type} (f : α → β → γ), UNCURRY f = fun (x : α × β) => f (Prod.fst x) (Prod.snd x) := by (intros; ac_rfl)
-- pair
theorem o_UNCURRY_R : ∀ {α β γ δ : Type} (f : δ → γ) (g : α → β → δ), f ∘ UNCURRY g = UNCURRY (Function.comp f ∘ g) := by (intros; ac_rfl)
-- prim_rec
theorem LESS_REFL : ∀ (n : Nat), ¬n < n := by omega
-- prim_rec
theorem LESS_SUC : ∀ (n m : Nat), n < m → n < Nat.succ m := by omega
-- rich_list
theorem APPEND_ASSOC_CONS : ∀ {α : Type} (l : List α) (x : α) (l₁ l₂ : List α), APPEND (APPEND l (x :: l₁)) l₂ = APPEND l (x :: APPEND l₁ l₂) := by simp
-- rich_list
theorem DROP_DROP_T : ∀ {α : Type} (n m : Nat) (l : List α), DROP n (DROP m l) = DROP (n + m) l := by (intros; ext i; simp <;> grind)
-- rich_list
theorem DROP_LENGTH_NIL_rwt : ∀ {α : Type} (l : List α) (m : Nat), m = LENGTH l → DROP m l = [] := by simp
-- rich_list
theorem FOLDL_APPEND : ∀ {α β : Type} (f : α → β → α) (x : α) (l l₁ : List β), FOLDL f x (APPEND l l₁) = FOLDL f (FOLDL f x l) l₁ := by simp
-- rich_list
theorem TAKE_LENGTH_APPEND : ∀ {α : Type} (l l₁ : List α), TAKE (LENGTH l) (APPEND l l₁) = l := by simp
-- words
theorem LSL_ADD : ∀ {α : Type} (a : word α) (n m : Nat), word_lsl (word_lsl a n) m = word_lsl a (n + m) := by grind
-- words
theorem LSL_BITWISE : ∀ {α : Type},
  (∀ (n : Nat) (a b : word α), word_lsl b n &&& word_lsl a n = word_lsl (b &&& a) n) ∧
    (∀ (n : Nat) (a b : word α), word_lsl b n ||| word_lsl a n = word_lsl (b ||| a) n) ∧
      ∀ (n : Nat) (a b : word α), word_lsl b n ^^^ word_lsl a n = word_lsl (b ^^^ a) n := by grind
-- words
theorem LSR_ADD : ∀ {α : Type} (a : word α) (n m : Nat), word_lsr (word_lsr a n) m = word_lsr a (n + m) := by grind
-- words
theorem LSR_BITWISE : ∀ {α : Type},
  (∀ (n : Nat) (a b : word α), word_lsr b n &&& word_lsr a n = word_lsr (b &&& a) n) ∧
    (∀ (n : Nat) (a b : word α), word_lsr b n ||| word_lsr a n = word_lsr (b ||| a) n) ∧
      ∀ (n : Nat) (a b : word α), word_lsr b n ^^^ word_lsr a n = word_lsr (b ^^^ a) n := by grind
-- words
theorem WORD_2COMP_LSL : ∀ {α : Type} (n : Nat) (a : word α), word_lsl (-a) n = -word_lsl a n := by grind
-- words
theorem WORD_ADD_0 : ∀ {α : Type}, (∀ (a : word α), a + n2w 0 = a) ∧ ∀ (a : word α), n2w 0 + a = a := by simp
-- words
theorem WORD_ADD_INV_0_EQ : ∀ {α : Type} (a b : word α), (a + b = a) = (b = n2w 0) := by simp
-- words
theorem WORD_ADD_LSL : ∀ {α : Type} (n : Nat) (a b : word α), word_lsl (a + b) n = word_lsl a n + word_lsl b n := by simp
-- words
theorem WORD_ADD_RINV : ∀ {α : Type} (a : word α), a + -a = n2w 0 := by grind
-- words
theorem WORD_ADD_SUB : ∀ {α : Type} (a b : word α), a + b - b = a := by grind
-- words
theorem WORD_ADD_SUB2 : ∀ {α : Type} (a b : word α), b + a - b = a := by grind
-- words
theorem WORD_ADD_SUB_ASSOC : ∀ {α : Type} (a b c : word α), a + b - c = a + (b - c) := by grind
-- words
theorem WORD_ADD_SUB_SYM : ∀ {α : Type} (a b c : word α), a + b - c = a - c + b := by grind
-- words
theorem WORD_AND_ASSOC : ∀ {α : Type} (a b c : word α), a &&& b &&& c = a &&& (b &&& c) := by grind
-- words
theorem WORD_AND_COMM : ∀ {α : Type} (a b : word α), a &&& b = b &&& a := by grind
-- words
theorem WORD_EQ_ADD_LCANCEL : ∀ {α : Type} (a b c : word α), (a + b = a + c) = (b = c) := by simp
-- words
theorem WORD_EQ_ADD_RCANCEL : ∀ {α : Type} (a b c : word α), (a + b = c + b) = (a = c) := by simp
-- words
theorem WORD_EQ_NEG : ∀ {α : Type} (a b : word α), (-a = -b) = (a = b) := by simp
-- words
theorem WORD_EQ_SUB_LADD : ∀ {α : Type} (a b c : word α), (a = b - c) = (a + c = b) := by grind
-- words
theorem WORD_EQ_SUB_RADD : ∀ {α : Type} (a b c : word α), (a - b = c) = (a = c + b) := by grind
-- words
theorem WORD_MULT_ASSOC : ∀ {α : Type} (a b c : word α), a * (b * c) = a * b * c := by grind
-- words
theorem WORD_MULT_CLAUSES : ∀ {α : Type} (a b : word α),
  n2w 0 * a = n2w 0 ∧ a * n2w 0 = n2w 0 ∧ n2w 1 * a = a ∧ a * n2w 1 = a ∧ (a + n2w 1) * b = a * b + b ∧ a * (b + n2w 1) = a + a * b := by (intros; repeat' apply And.intro) <;> (intros; first | omega | grind | (simp_all; done))
-- words
theorem WORD_MULT_COMM : ∀ {α : Type} (a b : word α), a * b = b * a := by grind
-- words
theorem WORD_NEG_LMUL : ∀ {α : Type} (a b : word α), -(a * b) = -a * b := by simp
-- words
theorem WORD_NEG_NEG : ∀ {α : Type} (a : word α), - -a = a := by simp
-- words
theorem WORD_NEG_RMUL : ∀ {α : Type} (a b : word α), -(a * b) = a * -b := by simp
-- words
theorem WORD_NEG_SUB : ∀ {α : Type} (a b : word α), -(b - a) = a - b := by grind
-- words
theorem WORD_OR_ASSOC : ∀ {α : Type} (a b c : word α), a ||| b ||| c = a ||| (b ||| c) := by grind
-- words
theorem WORD_OR_COMM : ∀ {α : Type} (a b : word α), a ||| b = b ||| a := by grind
-- words
theorem WORD_SUB : ∀ {α : Type} (a b : word α), -b + a = a - b := by grind
-- words
theorem WORD_SUB_ADD2 : ∀ {α : Type} (a b : word α), a + (b - a) = b := by grind
-- words
theorem WORD_SUB_INTRO : ∀ {α β : Type},
  (∀ (a b : word α), -b + a = a - b) ∧
    (∀ (a b : word α), a + -b = a - b) ∧
      (∀ (a b c : word α), -a * b + c = c - a * b) ∧
        (∀ (a b c : word α), c + -a * b = c - a * b) ∧
          (∀ (a : word β), -n2w 1 * a = -a) ∧
            (∀ (a b c : word α), c - -a * b = c + a * b) ∧ ∀ (a b c : word α), -a * b - c = -(a * b + c) := by grind
-- words
theorem WORD_SUB_REFL : ∀ {α : Type} (a : word α), a - a = n2w 0 := by simp
-- words
theorem WORD_XOR_COMM : ∀ {α : Type} (a b : word α), a ^^^ b = b ^^^ a := by grind
-- words
theorem n2w_SUC : ∀ {α : Type} (n : Nat), (n2w (Nat.succ n) : word α) = n2w n + n2w 1 := by (intros; simp [n2w, w2n, word_lsl, word_lsr, dimword, BitVec.ofNat_add, BitVec.ofNat_mul]; done)
-- words
theorem n2w_w2n : ∀ {α : Type} (a : word α), n2w (w2n a) = a := by simp
-- words
theorem w2n_11 : ∀ {α : Type} (a b : word α), (w2n a = w2n b) = (a = b) := by (intros; bv_omega)
-- words
theorem w2w_0 : ∀ {α β : Type}, (w2w (n2w 0 : word β) : word α) = n2w 0 := by (intros; ac_rfl)
-- words
theorem word_2comp_n2w : ∀ {α : Type} (n : Nat), -(n2w n : word α) = n2w (dimword α - n % dimword α) := by (intros; ac_rfl)
-- words
theorem word_lo_n2w : ∀ {α : Type} (n m : Nat), word_lo (n2w n : word α) (n2w m) = (n % dimword α < m % dimword α) := by (intros; ac_rfl)
-- words
theorem word_ls_n2w : ∀ {α : Type} (n m : Nat), word_ls (n2w n : word α) (n2w m) = (n % dimword α ≤ m % dimword α) := by (intros; ac_rfl)
-- HOL4 marks these with `[simp]`
attribute [hol_ss] ZERO_LESS_MULT INT_ABS_NUM INT_EQ_RADD LENGTH_APPEND LENGTH_DROP LENGTH_NIL_SYM LENGTH_TAKE MAP_APPEND MAP_EQ_NIL TAKE_DROP WORD_EQ_ADD_LCANCEL WORD_EQ_ADD_RCANCEL WORD_EQ_NEG WORD_NEG_NEG
end Hol4Facts
