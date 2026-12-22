import CakeML.Aux.M6PartC.Calls
import CakeML.Basis.Marshalling

namespace Aux.M7PartB
open HOL Marshalling

theorem insertBytes (n off : Nat) (b : List word8) (h : off + 2 ≤ b.length) :
    misc.insert_atI (n2w2 n) off b =
      LUPDATE (n2w n) (off+1) (LUPDATE (n2w (n / 256)) off b) := by
  rw [n2w2, misc.insert_atI_CONS _ _ _ _ (by simp [LENGTH]; omega),
    misc.insert_atI_CONS _ _ _ _ (by simp [LENGTH]; omega), misc.insert_atI_NIL,
    misc.LUPDATE_commutes _ _ _ _ _ (by omega)]

end Aux.M7PartB
