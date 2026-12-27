import CakeML.Compiler.Backend.Semantics.DataSem
import CakeML.Aux.M17PartP.MatchCases

namespace Aux.M17PartP
open dataSem

/-- `space_consumed` depends on neither the clock nor the pointer oracle. -/
theorem space {α β : Type} (z : Nat) (f : Nat → Nat → Prop) (s : state α β) (op : closLang.op) (vs : List v) :
    space_consumed { s with clock := z, ptr_eq_oracle := f } op vs = space_consumed s op vs := by
  m17p_match_cases

end Aux.M17PartP
