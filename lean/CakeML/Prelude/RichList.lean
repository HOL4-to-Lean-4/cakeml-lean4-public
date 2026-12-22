import CakeML.Prelude.List

namespace HOL

/- HOL4: rich_list$IS_SUFFIX l1 l2 = ∃l. l1 = APPEND l l2 -/
def IS_SUFFIX (l1 l2 : List α) : Prop := ∃ l, l1 = l ++ l2

end HOL
