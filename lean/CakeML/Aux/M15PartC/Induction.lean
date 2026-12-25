import CakeML.Candle.Prover.Compute.ComputeSyntax

namespace Aux.M15PartC
open compute_syntax

theorem exp_induction (P : compute_exp → Prop)
    (hPair : ∀ p q, P p → P q → P (.Pair p q))
    (hNum : ∀ n, P (.Num n))
    (hVar : ∀ s, P (.Var s))
    (hApp : ∀ f cs, (∀ c ∈ cs, P c) → P (.App f cs))
    (hIf : ∀ p q r, P p → P q → P r → P (.If p q r))
    (hLet : ∀ s p q, P p → P q → P (.Let s p q))
    (hUop : ∀ op p, P p → P (.Uop op p))
    (hBinop : ∀ op p q, P p → P q → P (.Binop op p q)) : ∀ e, P e := by
  intro e
  induction e using compute_exp.rec (motive_2 := fun cs => ∀ c ∈ cs, P c) with
  | Pair p q hp hq => exact hPair p q hp hq
  | Num n => exact hNum n
  | Var s => exact hVar s
  | App f cs ih => exact hApp f cs ih
  | If p q r hp hq hr => exact hIf p q r hp hq hr
  | Let s p q hp hq => exact hLet s p q hp hq
  | Uop op p hp => exact hUop op p hp
  | Binop op p q hp hq => exact hBinop op p q hp hq
  | nil => contradiction
  | cons c cs hc hcs =>
    rename_i e he
    exact (List.mem_cons.mp he).elim (fun h => h ▸ hc) (hcs e)

theorem every_iff {α : Type} (P : α → Prop) (xs : List α) :
    HOL.EVERY P xs ↔ ∀ x ∈ xs, P x := by
  induction xs with
  | nil => simp [HOL.EVERY]
  | cons x xs ih => simp [HOL.EVERY, ih]

theorem bigunion_map {α β : Type} (f : α → HOL.set β) (xs : List α) (x : β) :
    HOL.BIGUNION (HOL.LIST_TO_SET (xs.map f)) x ↔ ∃ a ∈ xs, f a x := by
  constructor
  · rintro ⟨s,hs,hx⟩
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hs
    exact ⟨a,ha,hx⟩
  · rintro ⟨a,ha,hx⟩
    exact ⟨f a, List.mem_map.mpr ⟨a,ha,rfl⟩, hx⟩

theorem filter_mem {α : Type} (P : α → Prop) (xs : List α) (x : α) :
    x ∈ HOL.FILTER P xs ↔ x ∈ xs ∧ P x := by
  classical
  induction xs with
  | nil => simp [HOL.FILTER]
  | cons y ys ih =>
    by_cases h : P y <;> simp [HOL.FILTER, h, ih] <;> grind

end Aux.M15PartC
