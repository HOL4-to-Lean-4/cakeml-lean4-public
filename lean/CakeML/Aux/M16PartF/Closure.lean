import CakeML.Prelude.Sptree

namespace Aux.M16PartF
open HOL sptree

-- The capacity of the full binary tree of the same height.
def capacity : spt Unit → Nat
  | LN => 0
  | LS _ => 1
  | BN l r | BS l _ r => 2 * max (capacity l) (capacity r) + 1

theorem size_bound (x : spt Unit) : size x ≤ capacity x := by
  induction x <;> simp only [capacity, size] <;> omega

theorem union_bound (x y : spt Unit) :
    capacity (union x y) ≤ max (capacity x) (capacity y) := by
  induction x generalizing y with
  | LN | LS => cases y <;> simp [union, capacity] <;> omega
  | BN l r hl hr | BS l _ r hl hr =>
    cases y with
    | LN | LS => simp [union, capacity]
    | BN a b | BS a _ b =>
      have := hl a
      have := hr b
      simp only [union, capacity]
      omega

theorem empty_sub (y : spt Unit) (h : size y = 0) : subspt y LN := by
  induction y <;> simp_all [size, subspt, spt_left, spt_right]

theorem union_growth (x y : spt Unit) :
    size x ≤ size (union x y) ∧ (size (union x y) ≤ size x → subspt y x) := by
  induction y generalizing x with
  | LN | LS => cases x <;> simp [size, union, subspt, spt_center]
  | BN l r hl hr | BS l _ r hl hr =>
    cases x with
    | LN | LS =>
      simp only [union, size, subspt, spt_center, spt_left, spt_right]
      grind [empty_sub]
    | BN a b | BS a _ b =>
      have := hl a
      have := hr b
      simp only [union, size, subspt, spt_center, spt_left, spt_right]
      grind

def limit : spt (spt Unit) → Nat
  | LN => 0
  | LS v => capacity v
  | BN l r => max (limit l) (limit r)
  | BS l v r => max (capacity v) (max (limit l) (limit r))

theorem inter_bound (t : spt (spt Unit)) (r : spt Unit) : limit (inter t r) ≤ limit t := by
  have bn (a b : spt (spt Unit)) : limit (mk_BN a b) = max (limit a) (limit b) := by
    unfold mk_BN
    split <;> simp [limit]
  have bs (a : spt (spt Unit)) (v : spt Unit) (b : spt (spt Unit)) : limit (mk_BS a v b) = max (capacity v) (max (limit a) (limit b)) := by
    unfold mk_BS
    split <;> simp [limit]
  induction t generalizing r with
  | LN | LS => cases r <;> simp [inter, limit]
  | BN l u hl hu | BS l _ u hl hu =>
    cases r with
    | LN | LS => simp [inter, limit] <;> omega
    | BN a b | BS a _ b =>
      have := hl a
      have := hu b
      simp only [inter, bn, bs, limit]
      omega

theorem fold_bound (t : spt (spt Unit)) (a : spt Unit) :
    capacity (spt_fold union a t) ≤ max (capacity a) (limit t) := by
  induction t generalizing a with
  | LN => simp [spt_fold, limit]
  | LS v =>
    rw [spt_fold, limit, Nat.max_comm]
    exact union_bound _ _
  | BN l r hl hr =>
    rw [spt_fold, limit]
    apply Nat.le_trans (hr _)
    have := hl a
    omega
  | BS l v r hl hr =>
    rw [spt_fold, limit]
    apply Nat.le_trans (hr _)
    have := hl a
    have := union_bound v (spt_fold union a l)
    omega

end Aux.M16PartF
