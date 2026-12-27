import CakeML.Prelude.M16Library

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace cv_std
open HOL

/- HOL4: (∀i f. list_mapi i f [] = []) ∧ ∀i f x xs. list_mapi i f (x::xs) = f i x::list_mapi (i + 1) f xs -/
def list_mapi {β α : Type} : Nat → (Nat → β → α) → List β → List α
  | i, f, [] => []
  | i, f, x :: xs => f i x :: list_mapi (i + 1) f xs

/- HOL4: (∀v0. cv_right_depth (cv$Num v0) = 0) ∧ ∀x y. cv_right_depth (cv$Pair x y) = cv_right_depth y + 1 -/
def _root_.HOL.cv_right_depth : cv → Nat
  | cv.Num v0 => 0
  | cv.Pair x y => cv_right_depth y + 1

/- HOL4: ∀cv_v cv_n.
    cv_TAKE cv_n cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_lt (cv$Num 0) cv_n) (cv$Pair (cv_fst cv_v) (cv_TAKE (cv_sub cv_n (cv$Num 1)) (cv_snd cv_v))) (cv$Num 0))
      (cv$Num 0) -/
def _root_.HOL.cv_TAKE : cv → cv → cv
  | cv_n, cv_v =>
    cv_if (cv_ispair cv_v)
      (cv_if (cv_lt (cv.Num 0) cv_n) (cv.Pair (cv_fst cv_v) (cv_TAKE (cv_sub cv_n (cv.Num 1)) (cv_snd cv_v))) (cv.Num 0))
      (cv.Num 0)
  termination_by _ v => sizeOf v
  decreasing_by exact cv_snd_lt (by assumption)

/- HOL4: ∀cv_n cv_v.
    cv_DROP cv_n cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_lt (cv$Num 0) cv_n) (cv_DROP (cv_sub cv_n (cv$Num 1)) (cv_snd cv_v))
         (cv$Pair (cv_fst cv_v) (cv_snd cv_v))) (cv$Num 0) -/
def _root_.HOL.cv_DROP : cv → cv → cv
  | cv_n, cv_v =>
    cv_if (cv_ispair cv_v)
      (cv_if (cv_lt (cv.Num 0) cv_n) (cv_DROP (cv_sub cv_n (cv.Num 1)) (cv_snd cv_v))
        (cv.Pair (cv_fst cv_v) (cv_snd cv_v)))
      (cv.Num 0)
  termination_by _ v => sizeOf v
  decreasing_by exact cv_snd_lt (by assumption)

/- HOL4: ∀cv_v.
    cv_LAST cv_v =
    cv_if (cv_ispair cv_v) (cv_if (cv_ispair (cv_snd cv_v)) (cv_LAST (cv_snd cv_v)) (cv_fst cv_v)) (cv$Num 0) -/
def _root_.HOL.cv_LAST : cv → cv
  | cv_v =>
    cv_if (cv_ispair cv_v) (cv_if (cv_ispair (cv_snd cv_v)) (cv_LAST (cv_snd cv_v)) (cv_fst cv_v)) (cv.Num 0)
  termination_by v => sizeOf v
  decreasing_by exact cv_snd_lt (by assumption)

/- HOL4: ∀cv_v.
    cv_FRONT cv_v =
    cv_if (cv_ispair cv_v) (cv_if (cv_ispair (cv_snd cv_v)) (cv$Pair (cv_fst cv_v) (cv_FRONT (cv_snd cv_v))) (cv$Num 0))
      (cv$Num 0) -/
def _root_.HOL.cv_FRONT : cv → cv
  | cv_v =>
    cv_if (cv_ispair cv_v) (cv_if (cv_ispair (cv_snd cv_v)) (cv.Pair (cv_fst cv_v) (cv_FRONT (cv_snd cv_v))) (cv.Num 0))
      (cv.Num 0)
  termination_by v => sizeOf v
  decreasing_by exact cv_snd_lt (by assumption)

end cv_std
