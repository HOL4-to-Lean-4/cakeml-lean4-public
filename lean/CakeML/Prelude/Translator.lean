import CakeML.Prelude.List

noncomputable section
open Classical
namespace HOL
variable {α β : Type}

/- HOL4: bool$LET f x = f x -/
def LET (f : α → β) (x : α) := f x

/- HOL4: pair$pair_CASE (x,y) f = f x y -/
def pair_CASE {γ : Type} (p : α × β) (f : α → β → γ) := f p.1 p.2

/- HOL4: num$num_CASE = (λn b f. if n = 0 then b else f (n − 1)) -/
def num_CASE (n : Nat) (b : α) (f : Nat → α) := if n = 0 then b else f (n-1)

/- HOL4: alist_tree$option_choice_f f g = (\x. OPTION_CHOICE (f x) (g x)) -/
def option_choice_f (f g : α → Option β) (x : α) := OPTION_CHOICE (f x) (g x)

namespace Aux
theorem part_lengths (p : α → Prop) (xs a b : List α) :
    (PART p xs a b).1.length + (PART p xs a b).2.length = xs.length + a.length + b.length := by
  induction xs generalizing a b with
  | nil => simp [PART]
  | cons x xs ih => simp only [PART]; split <;> rw [ih] <;> simp <;> omega
end Aux

/- HOL4: sorting$QSORT ord [] = []
   QSORT ord (h::t) = let (l1,l2) = PARTITION (\y. ord y h) t in QSORT ord l1 ++ [h] ++ QSORT ord l2 -/
def QSORT (ord : α → α → Prop) : List α → List α
  | [] => []
  | h::t =>
    let r := PARTITION (fun y => ord y h) t
    QSORT ord r.1 ++ [h] ++ QSORT ord r.2
termination_by xs => xs.length
decreasing_by
  all_goals
    have := Aux.part_lengths (fun y => ord y h) t [] []
    simp [PARTITION] at *
    omega

end HOL
