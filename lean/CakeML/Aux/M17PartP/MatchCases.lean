import Lean
namespace Aux.M17PartP
open Lean Meta Elab Tactic

/-- the variable on which the evaluation of a term is stuck -/
def MatchCases.stuck : Nat → Expr → MetaM (Option FVarId)
  | 0, _ => return none
  | k + 1, e => do
  match e.getAppFn with
  | .fvar f => return if e.getAppNumArgs == 0 then some f else none
  | .const n _ =>
    let some (.recInfo r) := (← getEnv).find? n | return none
    let some m := e.getAppArgs[r.getMajorIdx]? | return none
    stuck k (← ofExceptKernelException (Kernel.whnf (← getEnv) (← getLCtx) m))
  | .proj _ _ s => stuck k s
  | _ => return none

def MatchCases.go : Nat → MVarId → MetaM Unit
  | 0, _ => throwError "too deep"
  | k + 1, g => g.withContext do
  let some (_, l, r) := (← instantiateMVars (← g.getType)).eq? | throwError "not an equation"
  let e ← ofExceptKernelException (Kernel.whnf (← getEnv) (← getLCtx) l)
  let s ← if e.isFVar then pure none else stuck 100 e
  match s with
  | some f =>
    let r' ← ofExceptKernelException (Kernel.whnf (← getEnv) (← getLCtx) r)
    let r := if (← stuck 100 r') == some f then r' else r   -- the right side can be the same function
    let g ← g.replaceTargetDefEq (← mkEq e r)           -- so that the next step starts from the remaining cases
    for x in ← g.cases f do go k x.mvarId
  | none =>
    if ← ofExceptKernelException (Kernel.isDefEq (← getEnv) (← getLCtx) l r) then g.assign (← mkEqRefl l)
    else throwError "different: {l} = {r}"

/-- Proves `f x = t` for a function defined by a large `match`: it splits only the variables on which the match is stuck,
and lets the kernel compare the sides. `rfl` tries every branch before it fails, which takes minutes with 160 cases. -/
elab "m17p_match_cases" : tactic => liftMetaTactic fun g => do MatchCases.go 1000 g; return []

end Aux.M17PartP
