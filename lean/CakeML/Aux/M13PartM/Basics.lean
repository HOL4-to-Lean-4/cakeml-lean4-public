/-
  Small word and list facts.
-/
import CakeML.Aux.M13PartM.StackEval
import CakeML.Aux.M12PartF.Words
import CakeML.Aux.M12PartE.Basic

open Classical
noncomputable section
namespace Aux.M13PartM
open HOL stackLang stackSem wordSem

theorem i2w_zero {α : Type} : (i2w 0 : word α) = 0 := by
  rw [Aux.M12PartF.i2w_ofInt]; simp

theorem biw_succ {α : Type} (a b : word α) (n : Nat) : a + b + b * n2w n = a + b * n2w (n+1) := by
  show a + b + b * BitVec.ofNat _ n = a + b * BitVec.ofNat _ (n+1)
  rw [BitVec.ofNat_add, BitVec.mul_add, BitVec.add_assoc, BitVec.add_comm b]
  congr 2
  exact (BitVec.mul_one b).symm

end Aux.M13PartM
