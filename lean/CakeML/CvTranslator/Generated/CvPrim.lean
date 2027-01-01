import CakeML.CvTranslator.Generated.CvLess
/-! HOL4's `cv_prim` (HOL/src/num/theories/cv_compute/automation/cv_primScript.sml): arithmetic on integers and bit operations on `cv`, as far as the
evaluator theorems of milestone 16 use them. `cv_int_lt`, `cv_abs`, `cv_min` and `cv_max` are in `CakeML/Prelude/Cv.lean`. -/
noncomputable section
open Classical
namespace HOL
/- HOL4: cv_prim$cv_int_neg_def -/
def cv_int_neg (x : cv) : cv := cv_if (cv_eq x (.Num 0)) x (cv_if (cv_ispair x) (cv_fst x) (.Pair x (.Num 0)))
/- HOL4: cv_prim$cv_int_add_def -/
def cv_int_add (i j : cv) : cv :=
  cv_if (cv_ispair i)
    (cv_if (cv_ispair j) (.Pair (cv_add (cv_fst i) (cv_fst j)) (.Num 0))
      (cv_if (cv_int_lt j (cv_fst i)) (.Pair (cv_sub (cv_fst i) j) (.Num 0)) (cv_sub j (cv_fst i))))
    (cv_if (cv_ispair j)
      (cv_if (cv_int_lt i (cv_fst j)) (.Pair (cv_sub (cv_fst j) i) (.Num 0)) (cv_sub i (cv_fst j)))
      (cv_add i j))
/- HOL4: cv_prim$cv_int_div_def -/
def cv_int_div (i j : cv) : cv :=
  cv_if (cv_ispair j)
    (cv_if (cv_ispair i) (cv_div (cv_fst i) (cv_fst j))
      (cv_int_add (.Pair (cv_div i (cv_fst j)) (.Num 0)) (cv_if (cv_mod i (cv_fst j)) (.Pair (.Num 1) (.Num 0)) (.Num 0))))
    (cv_if (cv_ispair i)
      (cv_int_add (.Pair (cv_div (cv_fst i) j) (.Num 0)) (cv_if (cv_mod (cv_fst i) j) (.Pair (.Num 1) (.Num 0)) (.Num 0)))
      (cv_div i j))
/- HOL4: cv_prim$cv_int_mul_def -/
def cv_int_mul (i j : cv) : cv :=
  cv_if (cv_eq i (.Num 0)) (.Num 0) (cv_if (cv_eq j (.Num 0)) (.Num 0)
    (cv_if (cv_ispair i)
      (cv_if (cv_ispair j) (cv_mul (cv_fst i) (cv_fst j)) (.Pair (cv_mul (cv_fst i) j) (.Num 0)))
      (cv_if (cv_ispair j) (.Pair (cv_mul i (cv_fst j)) (.Num 0)) (cv_mul i j))))
/- HOL4: cv_prim$cv_int_mod_def -/
def cv_int_mod (i j : cv) : cv := cv_int_add i (cv_int_neg (cv_int_mul (cv_int_div i j) j))
/- HOL4: cv_prim$cv_word_or_loop_def -/
def cv_word_or_loop (x y : cv) : cv :=
  if h : c2b (cv_lt (.Num 0) x) then
    cv_add (cv_mul (.Num 2) (cv_word_or_loop (cv_div x (.Num 2)) (cv_div y (.Num 2)))) (cv_max (cv_mod x (.Num 2)) (cv_mod y (.Num 2)))
  else y
  termination_by sizeOf x
  decreasing_by cv_less
/- HOL4: cv_prim$cv_word_or_def -/
def cv_word_or (x y : cv) : cv := cv_if (cv_lt x y) (cv_word_or_loop x y) (cv_word_or_loop y x)
/- HOL4: cv_prim$cv_word_and_loop_def -/
def cv_word_and_loop (x y : cv) : cv :=
  if h : c2b (cv_lt (.Num 0) x) then
    cv_add (cv_mul (.Num 2) (cv_word_and_loop (cv_div x (.Num 2)) (cv_div y (.Num 2)))) (cv_div (cv_add (cv_mod x (.Num 2)) (cv_mod y (.Num 2))) (.Num 2))
  else .Num 0
  termination_by sizeOf x
  decreasing_by cv_less
/- HOL4: cv_prim$cv_word_and_def -/
def cv_word_and (x y : cv) : cv := cv_if (cv_lt x y) (cv_word_and_loop x y) (cv_word_and_loop y x)
/- HOL4: cv_prim$cv_word_sub_def -/
def cv_word_sub (x y d : cv) : cv := cv_if (cv_lt x y) (cv_sub (cv_add x d) y) (cv_sub x y)
end HOL
