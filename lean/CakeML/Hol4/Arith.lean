import CakeML.Hol4.Maps
open scoped Hol4
/-! HOL4's simplifier decides linear arithmetic with the facts in the goal (`ARITH_ss`). These procedures do the same for comparisons of integers: `omega` proves the comparison or its negation. Only theories that compute with integers import this file. -/
open Lean Meta Simp

/-- `e` is one of the conjuncts of `t`, perhaps negated. -/
partial def Hol4.isPart (e t : Expr) : Bool := match t.consumeMData.and? with
  | some (a, b) => isPart e a || isPart e b
  | none => t.consumeMData == e || t.consumeMData.not? == some e

/-- Replaces the proposition `e` by `True` or `False` when `omega` can decide it from the hypotheses. -/
def Hol4.decideByOmega (e : Expr) : SimpM Step := do
  if e.hasMVar then return .continue
  -- A hypothesis would prove itself and disappear, so a fact that the goal already has stays as it is.
  for h in ← getLocalHyps do if isPart e (← instantiateMVars (← inferType h)) then return .continue
  let prove (p : Expr) : MetaM (Option Expr) := do
    let s ← saveState
    try
      let m ← mkFreshExprMVar p
      let some g ← m.mvarId!.falseOrByContra | return some (← instantiateMVars m)
      g.withContext do Lean.Elab.Tactic.Omega.omega (← getLocalHyps).toList g
      return some (← instantiateMVars m)
    catch _ => s.restore; return none
  if let some h ← prove e then return .done { expr := mkConst ``True, proof? := ← mkAppM ``eq_true #[h] }
  if let some h ← prove (mkNot e) then return .done { expr := mkConst ``False, proof? := ← mkAppM ``eq_false #[h] }
  return .continue

simproc [hol_ss] intLeDecide (@LE.le Int _ _ _) := Hol4.decideByOmega
simproc [hol_ss] intLtDecide (@LT.lt Int _ _ _) := Hol4.decideByOmega
simproc [hol_ss] intEqDecide (@Eq Int _ _) := Hol4.decideByOmega
