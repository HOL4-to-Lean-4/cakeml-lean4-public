import CakeML.Compiler.Backend.WordLang

open Classical
noncomputable section
namespace Aux.M12PartF
open HOL wordLang

theorem every_iff {α : Type} (P : α → Prop) (xs : List α) :
    HOL.EVERY P xs ↔ ∀ x ∈ xs, P x := by
  induction xs with
  | nil => simp [HOL.EVERY]
  | cons x xs ih => simp [HOL.EVERY, ih]

theorem every_conj {α : Type} (P Q : α → Prop) (xs : List α) :
    HOL.EVERY P xs ∧ HOL.EVERY Q xs ↔ HOL.EVERY (fun x => P x ∧ Q x) xs := by
  simp only [every_iff]
  grind

theorem imm_mono (P Q : Nat → Prop) (h : ∀ x, P x → Q x) (i : asm.reg_imm) :
    every_var_imm P i → every_var_imm Q i := by
  cases i <;> simp_all [every_var_imm]

theorem imm_conj (P Q : Nat → Prop) (i : asm.reg_imm) :
    every_var_imm P i ∧ every_var_imm Q i ↔ every_var_imm (fun x => P x ∧ Q x) i := by
  cases i <;> simp [every_var_imm]

theorem stack_mono (P Q : Nat → Prop) (h : ∀ x, P x → Q x) (p : prog) :
    every_stack_var P p → every_stack_var Q p := by
  fun_induction every_stack_var P p <;>
    simp_all [every_stack_var, every_name, every_iff]
  all_goals try (split at * <;> simp_all [every_stack_var, every_name, every_iff])
  all_goals grind

theorem distinct_iff {α : Type} (xs : List α) : HOL.ALL_DISTINCT xs ↔ xs.Nodup := by
  induction xs with
  | nil => simp [HOL.ALL_DISTINCT]
  | cons x xs ih => simp [HOL.ALL_DISTINCT, ih]

theorem filter_eq {α : Type} (P : α → Prop) (xs : List α) :
    HOL.FILTER P xs = xs.filter (fun x => decide (P x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => by_cases hx : P x <;> simp [HOL.FILTER, hx, ih]

theorem perm_iff {α : Type} (xs ys : List α) : HOL.PERM xs ys ↔ xs.Perm ys := by
  classical
  constructor
  · intro h
    apply List.perm_iff_count.mpr
    intro x
    have hx := congrArg List.length (h x)
    have hh : (fun y => decide (x = y)) = (fun y => y == x) := by
      funext y
      by_cases hy : y = x
      · subst y
        simp
      · simp [hy, Ne.symm hy]
    simpa only [filter_eq, hh, List.count_eq_length_filter] using hx
  · intro h x
    have hx : (fun y => decide (x = y)) = (fun y => decide (y = x)) := by
      funext y
      simp [eq_comm]
    simp only [filter_eq, hx, List.filter_eq, h.count_eq x]

end Aux.M12PartF
