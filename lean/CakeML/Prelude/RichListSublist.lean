import CakeML.Prelude.List

namespace HOL

/- HOL4: rich_list$IS_SUBLIST
  (!l:'a list. IS_SUBLIST l [] <=> T) /\
  (!x: 'a l. IS_SUBLIST [] (CONS x l) <=> F) /\
  (!x1 l1 x2 l2.
     IS_SUBLIST (CONS x1 l1) (CONS x2 l2) <=>
     (x1 = x2) /\ isPREFIX l2 l1 \/ IS_SUBLIST l1 (CONS x2 l2)) -/
def IS_SUBLIST {α : Type} : List α → List α → Prop
  | _, [] => True
  | [], _ :: _ => False
  | x :: xs, y :: ys => (x = y ∧ isPREFIX ys xs) ∨ IS_SUBLIST xs (y :: ys)

end HOL
