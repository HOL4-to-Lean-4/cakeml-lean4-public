import CakeML.Prelude.Cv
/-!
Recursion through `to_list`, `to_option` and `to_pair`: a decoder of a nested type, such as `to_pat v = … to_list to_pat (cv_snd v) …`, calls itself
only on parts of its argument. The versions with a proof (`…P`) make this visible to Lean's termination checker.
-/
namespace HOL
open Classical
noncomputable section
def to_listP {α : Type} : (w : cv) → ((x : cv) → sizeOf x < sizeOf w → α) → List α
  | .Num _, _ => []
  | .Pair x y, f => f x (by simp; omega) :: to_listP y fun z h => f z (by simp; omega)
theorem to_listP_eq {α : Type} (f : cv → α) (w : cv) : to_listP w (fun x _ => f x) = to_list f w := by
  induction w with
  | Num n => rfl
  | Pair x y _ ih => simp only [to_listP, to_list, ih]
@[wf_preprocess] theorem to_list_wf {α : Type} (f : cv → α) (w : cv) : to_list f w = to_listP w fun x _ => f (wfParam x) := (to_listP_eq f w).symm
def to_optionP {α : Type} : (w : cv) → ((x : cv) → sizeOf x < sizeOf w → α) → Option α
  | .Num _, _ => none
  | .Pair _ y, f => some (f y (by simp; omega))
@[wf_preprocess] theorem to_option_wf {α : Type} (f : cv → α) (w : cv) : to_option f w = to_optionP w fun x _ => f (wfParam x) := by
  cases w <;> rfl
def to_pairP {α β : Type} [Nonempty α] [Nonempty β] : (w : cv) → ((x : cv) → sizeOf x < sizeOf w → α) → ((x : cv) → sizeOf x < sizeOf w → β) → α × β
  | .Num _, _, _ => ARB
  | .Pair x y, f, g => (f x (by simp; omega), g y (by simp; omega))
@[wf_preprocess] theorem to_pair_wf {α β : Type} [Nonempty α] [Nonempty β] (f : cv → α) (g : cv → β) (w : cv) :
    to_pair f g w = to_pairP w (fun x _ => f (wfParam x)) fun x _ => g (wfParam x) := by
  cases w <;> rfl
end

/-- a part of a value is smaller than the value: by one of the facts in the context, then along the projections -/
macro "cv_nested" : tactic => `(tactic| (
  first
    | cv_smaller
    | (repeat (first
        | cv_smaller
        | (refine Nat.lt_of_lt_of_le (by assumption) ?_)
        | (refine Nat.lt_trans (by assumption) ?_)
        | exact Nat.le_refl _
        | (refine Nat.le_trans (Nat.le_of_lt (by assumption)) ?_)
        | (refine Nat.le_trans (Aux.cv_snd_le _) ?_)
        | (refine Nat.le_trans (Aux.cv_fst_le _) ?_)))))
end HOL
