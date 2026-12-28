import CakeML.Replay.LoadProofs
open Lean Elab Tactic
/-- like `replayed`, but Lean's kernel alone compares the replayed statement with this one. For statements with a `match`: the replayed theorem
has its own copies of the functions that Lean makes for `match`, which are equal by definition; the elaborator does not look into them. -/
elab "replayed_by_kernel" : tactic => Tactic.withMainContext do
  let some n ← Term.getDeclName? | throwError "replayed_by_kernel: no theorem"
  let k := `Replayed ++ n.replacePrefix `_private .anonymous
  unless (← getEnv).contains k do throwError "there is no replayed proof {k}"
  let mut e : Expr := mkConst k
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    if (← Meta.whnf (← Meta.inferType e)) matches .forallE .. then e := .app e d.toExpr
  (← Tactic.getMainGoal).assign e
  Tactic.replaceMainGoal []
