import Lean
import CakeML.Prelude.Specification
import CakeML.Aux.PartA.Basic
import CakeML.Translator.MlProg
open Lean Meta Elab Command Term

/-- `pf : R` to a proof of `goal`, where `R` states the same about HOL4's copy of the word types -/
def transport (pf goal : Expr) : MetaM Expr := do
  let R ← instantiateMVars (← inferType pf)
  let R := R.replace fun e =>
    if e.isAppOfArity `K4t.fcp.cart 4 then some (mkApp2 (.const `Replayed.LeaK.HolW.Raw []) (e.getArg! 2) (e.getArg! 3)) else none
  let pf ← mkExpectedTypeHint pf R
  let G0 := Expr.forallE `H R goal .default
  let proofs ← IO.mkRef (#[] : Array Expr)
  let types ← IO.mkRef (#[] : Array Expr)
  let insts ← IO.mkRef (#[] : Array Expr)
  R.forEach' fun e => do
    if e.hasLooseBVars then return true
    if e.isAppOf `Replayed.LeaK.HolW.cw && e.getAppNumArgs ≥ 4 then
      let h := e.getAppArgs[3]!
      unless h.hasLooseBVars || (← proofs.get).contains h do proofs.modify (·.push h)
    return true
  for h in ← proofs.get do
    if let some (_, _, b) := (← inferType h).eq? then
      if b.isAppOfArity `K4t.fcp.bit0 2 then
        unless (← types.get).contains b do types.modify (·.push b)
  R.forEach' fun e => do
    if !e.hasLooseBVars && e.isAppOfArity `K4t.fcp.bit0.inst 2 then
      let T := (← inferType e).appArg!
      if (← types.get).contains T then
        unless (← insts.get).contains e do insts.modify (·.push e)
        return false
    return true
  let abs := (← proofs.get) ++ (← insts.get) ++ (← types.get) ++ #[Expr.const `Replayed.LeaK.HolW.Raw []]
  let rec go (i : Nat) (G : Expr) : MetaM Expr := do
    if h : i < abs.size then
      let e := abs[i]
      let ty ← instantiateMVars (← inferType e)
      let body ← kabstract G e
      let G' := Expr.forallE (Name.mkSimple s!"g{i}") ty body .default
      -- the later ones also occur in the type of an earlier variable
      let m ← go (i+1) G'
      return mkApp m e
    else
      let m ← mkFreshExprSyntheticOpaqueMVar G
      let (_, g) ← m.mvarId!.introNP abs.size
      let mut g := g
      for d in (← g.getDecl).lctx do
        if d.isImplementationDetail then continue
        let some d := (← g.getDecl).lctx.find? d.fvarId | continue
        let t ← g.withContext do instantiateMVars d.type
        if t.isAppOfArity ``Eq 3 && (t.appArg!.isFVar || t.appFn!.appArg!.isFVar) then
          if let some g' ← observing? (subst g d.fvarId) then g := g'
      g.withContext do
        let t ← instantiateMVars (← g.getType)
        unless t.isForall do throwError "no implication: {t}"
        g.assign (.lam `H t.bindingDomain! (.bvar 0) .default)
      instantiateMVars m
  let f ← go 0 G0
  return mkApp f pf

/-- `value_take x_v rel ev`: `M22S.x_v : P x_v` from the relation theorem `rel` and the evaluation half of `ev` -/
def takeOne (n rel ev : Name) : TermElabM Unit := do
  let env ← getEnv
  let some v := (env.find? n).bind (·.value?) | throwError "no value {n}"
  let some pick := v.find? (fun e => e.isAppOf ``HOL.Aux.specPick) | throwError "not specPick: {n}"
  let ty := (mkApp pick.appArg! (mkConst n)).headBeta
  let some (a, b) := ty.and? | throwError "shape"
  let inst (c : Name) (right : Bool) (goal : Expr) : TermElabM Expr := do
    let e ← mkConstWithFreshMVarLevels c
    let (args, _, t) ← forallMetaTelescope (← inferType e)
    let mut e := mkAppN e args
    let mut t := t
    if right then
      let some (x, y) := (← whnfR t).and? | throwError "{c}: no conjunction"
      e := mkApp3 (.const ``And.right []) x y e
      return ← transport e goal
    unless ← isDefEq t goal do throwError "{c} does not fit{indentExpr t}\nwanted{indentExpr goal}"
    synthesizeSyntheticMVarsNoPostponing
    for m in args do
      let m ← instantiateMVars m
      if m.isMVar then
        let mt ← instantiateMVars (← inferType m)
        unless ← isDefEq m (← synthInstance mt) do throwError "arg"
    instantiateMVars e
  let ra ← inst rel false a
  let rb ← inst ev true b
  let pf ← instantiateMVars (mkApp4 (.const ``And.intro []) a b ra rb)
  if pf.hasExprMVar then throwError "unsolved {pf}"
  addDecl <| .thmDecl { name := `M22S ++ n, levelParams := [], type := ty, value := pf }

elab "value_take " x:ident r:ident e:ident : command => liftTermElabM do
  takeOne (← realizeGlobalConstNoOverload x) (← realizeGlobalConstNoOverload r) (← realizeGlobalConstNoOverload e)
