import CakeML.Prelude.List

namespace HOL

/- HOL4: indexedLists$LIST_RELi
  LIST_RELi R [] [] /\
  (!h1 h2 l1 l2.
     R (LENGTH l1) h1 h2 /\ LIST_RELi R l1 l2 ==>
     LIST_RELi R (l1 ++ [h1]) (l2 ++ [h2])) -/
inductive LIST_RELi {α β : Type} (R : Nat → α → β → Prop) : List α → List β → Prop
  | nil : LIST_RELi R [] []
  | snoc {h1 h2 l1 l2} : R l1.length h1 h2 → LIST_RELi R l1 l2 →
      LIST_RELi R (l1 ++ [h1]) (l2 ++ [h2])

end HOL
