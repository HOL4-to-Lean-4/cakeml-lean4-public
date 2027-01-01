import CakeML.Replay.LoadProofs
open Lean Elab

/-- `replayed`, with the comparison left to Lean's kernel. The elaborator does not open two different functions that Lean made for a `match` when the
term under the `match` is a variable; the kernel does, and it checks the theorem in any case. -/
elab "replayed_kernel" : tactic => Tactic.withMainContext do
  let some n ← Term.getDeclName? | throwError "replayed_kernel: no theorem"
  let k := `Replayed ++ n.replacePrefix `_private .anonymous
  unless (← getEnv).contains k do throwError "there is no replayed proof {k}"
  let mut e : Expr := mkConst k
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    if (← Meta.whnf (← Meta.inferType e)) matches .forallE .. then e := .app e d.toExpr
  let g ← Tactic.getMainGoal
  let t ← instantiateMVars (← g.getType)
  let .ok true := Kernel.isDefEq (← getEnv) (← getLCtx) (← Meta.inferType e) t | throwError "{k} proves{indentExpr (← Meta.inferType e)}"
  g.assign e
  Tactic.replaceMainGoal []
