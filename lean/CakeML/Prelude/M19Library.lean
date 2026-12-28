import CakeML.Prelude.M16Library
import CakeML.Prelude.Multiword
import CakeML.Prelude.Int
/-! Functions of HOL4 libraries that the statements of milestones 18 and 19 use: `combin$FAIL`, `integer_word$INT_MAX` and `INT_MIN` (integers; the constants of the
same name in HOL4's theory `words` are natural numbers, `HOL.INT_MAX` and `HOL.INT_MIN`), and the long division of `multiword`.
Written by a program from HOL4's exported terms and proved equal to HOL4's equations. -/

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace combin
open HOL

/- HOL4: FAIL = (λx y. x) -/
def FAIL {α β : Type} : α → β → α := fun x y => x

end combin

namespace integer_word
open HOL

/- HOL4: INT_MAX (:α) = &INT_MIN (:α) − 1 -/
def INT_MAX (α : Type) : Int := (HOL.INT_MIN α : Int) - 1

/- HOL4: INT_MIN (:α) = -INT_MAX (:α) − 1 -/
def INT_MIN (α : Type) : Int := -INT_MAX α - 1

end integer_word

namespace multiword
open HOL

/- HOL4: ∀ys xs.
    mw_cmp xs ys =
    if xs = [] then NONE else if LAST xs = LAST ys then mw_cmp (FRONT xs) (FRONT ys) else SOME (LAST xs <₊ LAST ys) -/
theorem FRONT_length_lt {α : Type} : ∀ (l : List α), l ≠ [] → (FRONT l).length < l.length
  | [], h => absurd rfl h
  | [_], _ => by simp [FRONT]
  | _ :: y :: t, _ => by
    have := FRONT_length_lt (y :: t) (by simp)
    simp only [FRONT, List.length_cons] at this ⊢; omega
def mw_cmp {α : Type} (xs : List (word α)) (ys : List (word α)) : Option Prop :=
  if xs = [] then none
  else if LAST xs = LAST ys then mw_cmp (FRONT xs) (FRONT ys) else some (word_lo (LAST xs) (LAST ys))
  termination_by xs.length
  decreasing_by exact FRONT_length_lt _ (by assumption)

/- HOL4: mw_shift [] = [] ∧ (∀w. mw_shift [w] = [w ⋙ 1]) ∧
  ∀xs x w. mw_shift (w::x::xs) = (w ⋙ 1 ‖ x ≪ (dimindex (:α) − 1))::mw_shift (x::xs) -/
def mw_shift {α : Type} : List (word α) → List (word α)
  | [] => []
  | [w] => [word_lsr w 1]
  | w :: x :: xs => word_or (word_lsr w 1) (word_lsl x (dimindex α - 1)) :: mw_shift (x :: xs)

/- HOL4: (∀ys c. mw_sub [] ys c = ([],c)) ∧
  (∀xs x c. mw_sub (x::xs) [] c = (let (z,c1) = single_sub x 0w c; (zs,c2) = mw_sub xs [] c1 in (z::zs,c2))) ∧
  ∀ys y xs x c. mw_sub (x::xs) (y::ys) c = (let (z,c1) = single_sub x y c; (zs,c2) = mw_sub xs ys c1 in (z::zs,c2)) -/
def mw_sub {α : Type} : List (word α) → List (word α) → Prop → List (word α) × Prop
  | [], ys, c => ([], c)
  | x :: xs, [], c =>
    let (z, c1) := single_sub x (n2w 0) c;
    let (zs, c2) := mw_sub xs [] c1;
    (z :: zs, c2)
  | x :: xs, y :: ys, c =>
    let (z, c1) := single_sub x y c;
    let (zs, c2) := mw_sub xs ys c1;
    (z :: zs, c2)

/- HOL4: ∀ns m k is.
    single_div_loop (k,ns,m,is) =
    if k = 0w then (m,is)
    else
      (let
         ns' = mw_shift ns;
         m' = m ≪ 1
       in
         if mw_cmp is ns' = SOME T then single_div_loop (k − 1w,ns',m',is)
         else (let m'' = m' + 1w; (is',_0) = mw_sub is ns' T in single_div_loop (k − 1w,ns',m'',is'))) -/
def single_div_loop {α : Type} : word α × List (word α) × word α × List (word α) → word α × List (word α)
  | (k, ns, m, is) =>
    if k = n2w 0 then (m, is)
    else
      let ns' := mw_shift ns;
      let m' := word_lsl m 1;
      if mw_cmp is ns' = some True then single_div_loop (word_sub k (n2w 1), ns', m', is)
      else
        let m'' := word_add m' (n2w 1);
        let (is', _) := mw_sub is ns' True;
        single_div_loop (word_sub k (n2w 1), ns', m'', is')
  termination_by x => w2n x.1
  decreasing_by all_goals exact w2n_pred_lt _ (by assumption)

/- HOL4: ∀m2 m1 n.
    single_div_full m2 m1 n = (let (m,is) = single_div_loop (n2w (dimindex (:α)),[0w; n],0w,[m1; m2]) in (m,HD is)) -/
def single_div_full {α : Type} (m2 : word α) (m1 : word α) (n : word α) : word α × word α :=
  let (m, is) := single_div_loop (n2w (dimindex α), [n2w 0, n], n2w 0, [m1, m2]);
  (m, HD is)

/- HOL4: mw2n [] = 0 ∧ ∀x xs. mw2n (x::xs) = w2n x + dimword (:α) * mw2n xs -/
def mw2n {α : Type} : List (word α) → Nat
  | [] => 0
  | x :: xs => w2n x + dimword α * mw2n xs

end multiword
