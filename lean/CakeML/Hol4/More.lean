import CakeML.Hol4.Easy
import CakeML.Hol4.Trees
import CakeML.Hol4.Words
import CakeML.Hol4.Sets
import CakeML.Prelude.SetSep
import CakeML.Prelude.Numerals
open scoped Hol4
/-! Rules for the simplifier that HOL4 has built in (arithmetic with literals, bits of literals, equal trees), and the case rules for words and integers.
None of them is marked `[hol_ss]` here: a script switches them on with `hol4_add_simps`, so that theories converted earlier keep their simplifier set. -/
open Classical HOL
set_option autoImplicit false
namespace Hol4Facts
theorem more_dimindex_pos (α : Type) : (0 < dimindex α) = True := by simp only [eq_iff_iff, iff_true]; unfold dimindex; split <;> omega
theorem more_dimindex_ne (α : Type) : (dimindex α = 0) = False := by simp only [eq_iff_iff, iff_false]; have := of_eq_true (more_dimindex_pos α); omega
theorem more_dimword_pos (α : Type) : (0 < dimword α) = True := by simp only [eq_iff_iff, iff_true]; exact Nat.two_pow_pos _
theorem more_w2n_lt {α : Type} (w : word α) : (w2n w < dimword α) = True := by simp only [eq_iff_iff, iff_true]; exact w.isLt
theorem more_w2n_mod {α : Type} (w : word α) : w2n w % dimword α = w2n w := Nat.mod_eq_of_lt w.isLt
theorem more_mod_dim {α : Type} (n : Nat) (h : n < dimword α) : n % 2 ^ dimindex α = n := Nat.mod_eq_of_lt h
theorem more_mod_dimword {α : Type} (n : Nat) (h : n < dimword α) : n % dimword α = n := Nat.mod_eq_of_lt h
theorem more_mod_dim_lt {α : Type} (n : Nat) : (n % 2 ^ dimindex α < dimword α) = True := by simp only [eq_iff_iff, iff_true]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
theorem more_word_cases {α : Type} (w : word α) : ∃ n, w = n2w n ∧ n < dimword α := ⟨w2n w, by simp, w.isLt⟩
theorem more_int_cases (i : Int) : (∃ n, i = int_of_num n ∧ n ≠ 0) ∨ (∃ n, i = -int_of_num n ∧ n ≠ 0) ∨ i = 0 := by
  rcases Int.lt_trichotomy i 0 with h | h | h
  · exact .inr (.inl ⟨i.natAbs, by simp only [int_of_num]; omega, by omega⟩)
  · exact .inr (.inr h)
  · exact .inl ⟨i.natAbs, by simp only [int_of_num]; omega, by omega⟩
theorem more_EVEN_add_two (n : Nat) : EVEN (n + 2) = EVEN n := by simp [EVEN]
theorem more_EVEN_zero : EVEN 0 = True := by simp [EVEN]
theorem more_EVEN_one : EVEN 1 = False := by simp [EVEN]
theorem more_ODD_add_two (n : Nat) : ODD (n + 2) = ODD n := by simp [ODD]
theorem more_ODD_zero : ODD 0 = False := by simp [ODD]
theorem more_ODD_one : ODD 1 = True := by simp [ODD]
theorem more_even_iff : ∀ n : Nat, EVEN n = (n % 2 = 0)
  | 0 => by simp [EVEN]
  | 1 => by simp [EVEN]
  | n + 2 => by rw [more_EVEN_add_two, more_even_iff n, Nat.add_mod_right]
theorem more_odd_iff : ∀ n : Nat, ODD n = (n % 2 = 1)
  | 0 => by simp [ODD]
  | 1 => by simp [ODD]
  | n + 2 => by rw [more_ODD_add_two, more_odd_iff n, Nat.add_mod_right]
theorem more_BIT_one (i : Nat) : BIT i 1 = (i = 0) := by
  cases i with
  | zero => simp [BIT]
  | succ n => simp [BIT, Nat.div_eq_of_lt (Nat.one_lt_two_pow (Nat.succ_ne_zero n))]
theorem more_BIT_zero (i : Nat) : BIT i 0 = False := by simp [BIT]
theorem more_index_zero {α : Type} (i : Nat) : fcp_index (n2w 0 : word α) i = False := by unfold fcp_index; split <;> simp
theorem more_or_lit {α : Type} (a b : Nat) : (n2w a ||| n2w b : word α) = n2w (a ||| b) := by simp
theorem more_and_lit {α : Type} (a b : Nat) : (n2w a &&& n2w b : word α) = n2w (a &&& b) := by simp
theorem more_int_neg (n : Nat) : (int_of_num n < 0) = False := by simp only [int_of_num, eq_iff_iff, iff_false]; omega
theorem more_int_inj (a b : Nat) : (int_of_num a = int_of_num b) = (a = b) := by simp only [int_of_num, eq_iff_iff]; omega
theorem more_w2n_inj {α : Type} (a b : word α) : (w2n a = w2n b) = (a = b) := by simp only [w2n, eq_iff_iff]; exact BitVec.toNat_inj
theorem more_div_mul_le (n k : Nat) : (n / k * k ≤ n) = True := by simp only [eq_iff_iff, iff_true]; exact Nat.div_mul_le_self n k
theorem more_IS_SOME {α : Type} (o : Option α) : IS_SOME o = ∃ x, o = some x := by cases o <;> simp [IS_SOME]
theorem more_LASTN_zero {α : Type} (l : List α) : LASTN 0 l = [] := by simp [LASTN]
theorem more_LASTN_nil {α : Type} (n : Nat) : LASTN n ([] : List α) = [] := by simp [LASTN]
theorem more_inter_eq {α β γ : Type} (t1 : spt α) (t2 : spt β) (t3 : spt α) (t4 : spt γ) : (sptree.inter t1 t2 = sptree.inter t3 t4) = ∀ x, sptree.lookup x (sptree.inter t1 t2) = sptree.lookup x (sptree.inter t3 t4) :=
  spt_eq_thm _ _ ⟨wf_inter _ _, wf_inter _ _⟩
/-- `Sep a x p`: every heap with the property `p` has the value `x` at the address `a`. `SEP_R_TAC` builds it from the parts of `p`. -/
def Sep {α β : Type} (a : α) (x : β) (p : set (set (α × β))) : Prop := ∀ s, p s → s (a, x)
theorem Sep.here {α β : Type} (a : α) (x : β) : Sep a x (set_sep.one (a, x)) := by
  intro s h; rw [show s = _ from h]; exact .inl rfl
theorem Sep.left {α β : Type} {a : α} {x : β} {p q : set (set (α × β))} (h : Sep a x p) : Sep a x (set_sep.STAR p q) := by
  rintro s ⟨u, v, ⟨rfl, -⟩, hu, -⟩; exact .inl (h u hu)
theorem Sep.right {α β : Type} {a : α} {x : β} {p q : set (set (α × β))} (h : Sep a x q) : Sep a x (set_sep.STAR p q) := by
  rintro s ⟨u, v, ⟨rfl, -⟩, -, hv⟩; exact .inr (h v hv)
theorem Sep.read {α β : Type} {a : α} {x : β} {p : set (set (α × β))} {m : α → β} {d : set α} (h : Sep a x p) (hp : p (set_sep.fun2set (m, d))) : m a = x ∧ d a := by
  obtain ⟨b, e, hb⟩ := h _ hp; cases e; exact ⟨rfl, hb⟩
end Hol4Facts
