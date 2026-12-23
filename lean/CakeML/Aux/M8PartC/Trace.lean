import CakeML.Semantics.Proofs.SemanticsProps

namespace Aux.M8PartC
open HOL

theorem uniqueTrace {α : Type} {s : set (llist α)} {x y : llist α}
    (hx : lprefix_lub s x) (hy : lprefix_lub s y) : x = y := by
  have a := (Aux.M5PartC.belowIff x y).mp (hx.2 y hy.1)
  have b := (Aux.M5PartC.belowIff y x).mp (hy.2 x hx.1)
  apply Aux.M5PartC.lext
  intro n
  cases hx' : x.rep n with
  | some v => exact (a n v hx').symm
  | none =>
    cases hy' : y.rep n with
    | some v => exact hx'.symm.trans (b n v hy')
    | none => rfl

end Aux.M8PartC
