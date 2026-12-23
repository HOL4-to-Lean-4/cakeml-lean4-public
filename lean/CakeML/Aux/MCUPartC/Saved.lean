/-
  Auxiliary (part C of the saved certificates): `mc_saved` closes a statement `T x V` about a program
  value `V` with the certificate `Aux.MCUPartC.c_<name of V>`.
-/
import CakeML.Aux.MCUPartC.Tactic

namespace Aux.MCUPartC.Meta
open Lean Lean.Meta Lean.Elab Lean.Elab.Tactic

elab "mc_saved" : tactic => do
  let (_, g) ← (← getMainGoal).intros
  replaceMainGoal [g]
  withMainContext do
    let t := (← instantiateMVars (← getMainTarget)).consumeMData
    unless t.isApp do throwError "mc_saved: no program value"
    let .const n _ := t.appArg! | throwError "mc_saved: no program value"
    let c := `Aux.MCUPartC ++ Name.mkSimple ("c_" ++ "_".intercalate (n.components.map (·.toString)))
    unless (← getEnv).contains c do throwError "mc_saved: no certificate {c}"
    let c := mkIdent (`_root_ ++ c)
    let fin ← `(tactic| (apply $c <;> first
      | assumption | exact And.left ‹_› | exact And.right ‹_› | (simp_all <;> done)))
    evalTactic (← `(tactic| first
      | $fin:tactic
      | (apply eqA1; $fin:tactic)
      | (apply eqA2; $fin:tactic)
      | (apply eqA3; $fin:tactic)
      | (apply eqA4; $fin:tactic)
      | (apply eqA5; $fin:tactic)))

end Aux.MCUPartC.Meta
