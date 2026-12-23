/-
  Auxiliary (part C of the saved certificates): the tactic `mc`, a syntax directed evaluator of
  translated code.  `mc [hints]` proves `Eval env e (T x)` (or `Arrow A B f (Closure env n e)`) by
  the rules of `CakeML.Aux.MCUPartC.Rules`; matches split the representation hypotheses.
  Side conditions and the final equations between results that are not trivial remain as goals.
-/
import Lean
import CakeML.Aux.MCUPartC.Rules

namespace Aux.MCUPartC.Meta
open Lean Lean.Meta Lean.Elab Lean.Elab.Tactic

abbrev MC := StateT (Array MVarId) MetaM

/-- reduction by the kernel, which is fast on lookups -/
def kwhnf (e : Expr) : MetaM Expr := do
  let e ← instantiateMVars e
  if e.hasExprMVar then whnf e
  else match Kernel.whnf (← getEnv) (← getLCtx) e with
    | .ok r => pure r
    | .error _ => whnf e

def attempt (x : MC Unit) : MC (Option MessageData) := fun side => do
  let s ← Lean.Meta.saveState
  try
    let (_, side) ← x side
    pure (none, side)
  catch ex =>
    s.restore
    pure (some ex.toMessageData, side)

def headName (e : Expr) : Name := e.getAppFn.constName?.getD .anonymous

/-- unify representation predicates (or facts), without unfolding unrelated ones -/
def unifyP (p q : Expr) : MetaM Bool := do
  if ← withReducible (isDefEq p q) then return true
  let p := (← instantiateMVars p).headBeta
  let q := (← instantiateMVars q).headBeta
  let a := headName p
  let b := headName q
  let num := [``ml_translator.NUM, ``ml_translator.INT]
  if a == b || a == .anonymous || b == .anonymous || (num.contains a && num.contains b) then isDefEq p q
  else return false

/-- the arguments of `Eval env e P`, the expression in weak head normal form -/
def evalArgs (g : MVarId) : MetaM (Expr × Expr × Expr) := do
  let t ← instantiateMVars (← g.getType)
  let t := t.consumeMData.headBeta
  let #[env,e,p] := t.getAppArgs | throwError "mc: not an evaluation{indentExpr t}"
  unless t.isAppOf ``ml_translator.Eval do throwError "mc: not an evaluation{indentExpr t}"
  return (env, ← withReducible (whnf e), p)

/-- instantiate a rule; the explicit premises are returned -/
def applyRule (g : MVarId) (rule : Expr) : MetaM (Array MVarId) := g.withContext do
  let (ms, bis, c) ← withReducible (forallMetaTelescopeReducing (← inferType rule))
  let (env, e, p) ← evalArgs g
  let #[env',e',p'] := c.getAppArgs | throwError "mc: not a rule{indentExpr c}"
  unless c.isAppOf ``ml_translator.Eval do throwError "mc: not a rule{indentExpr c}"
  unless ← withReducible (isDefEq e' e) do throwError "mc: rule does not match"
  unless ← withReducible (isDefEq env' env) do throwError "mc: rule does not match the environment"
  unless ← unifyP p' p do throwError "mc: rule proves{indentExpr p'}\nbut expected{indentExpr p}"
  let mut res := #[]
  for m in ms, bi in bis do
    let m' := m.mvarId!
    unless ← m'.isAssigned do
      if bi.isInstImplicit then
        unless ← (try let i ← synthInstance (← inferType m); isDefEq m i catch _ => pure false) do
          res := res.push m'
      else if ← isProp (← inferType m) then res := res.push m'
  g.assign (mkAppN rule ms)
  return res

/-- reduce the lookup of a variable -/
def lookup (env n : Expr) : MetaM Expr := do
  let r ← kwhnf (← mkAppM ``M7PartE.getName #[← mkAppM ``semanticPrimitives.sem_env.v #[env], n])
  unless r.isAppOfArity ``Option.some 2 do throwError "mc: unknown variable{indentExpr n}"
  let w := r.appArg!.headBeta
  if w.isFVar || w.getAppFn.isConst then return w else whnfCore w

def ruleNames : Array Name := #[
  ``M7PartE.trueE, ``M7PartE.falseE,
  ``M7PartE.numAdd, ``M7PartE.numMul, ``M7PartE.numSub, ``M7PartE.divE, ``M7PartE.modE,
  ``M7PartE.numLe, ``M7PartE.numLt, ``M7PartE.numGe, ``M7PartE.numGt, ``M7PartE.numEq,
  ``intAdd, ``intMul, ``M7PartE.intSub, ``intDiv, ``intMod, ``intQuot, ``intRem,
  ``M7PartE.intLe, ``M7PartE.intLt, ``intGe, ``intGt, ``intEq,
  ``M7PartE.ordE, ``M7PartE.chrE, ``M7PartE.charEq, ``M7PartE.charLe, ``charLt,
  ``M7PartE.strlenE, ``M7PartE.strsubE, ``M7PartE.substrE, ``M7PartE.implodeE,
  ``explodeE, ``M7PartE.concatE, ``M7PartE.strEq, ``M7PartE.appendE, ``M7PartE.notE,
  ``boolEq, ``andG, ``orG, ``eqG, ``vsubE, ``vlenE, ``vecE]

def arrNames : Array Name := #[``M7PartE.arr1, ``M7PartE.arr2, ``M7PartE.arr3,
  ``M7PartE.arr4, ``M7PartE.arr5, ``M7PartE.arr6]

/-- names of constructors that are not usable in lemma names -/
def conName (s : String) : String :=
  if s == "[]" then "nil" else if s == "::" then "cons" else s

/-- the string of `Short (mlit "s")` or `Long m (..)` -/
def idString : Nat → Expr → Option String
  | 0, _ => none
  | k+1, e =>
    match e with
    | .lit (.strVal s) => some s
    | .app _ e' => idString k e'
    | _ => none

/-- facts about the value `w`: hypotheses, hints, and the certificate of a constant -/
def candidates (hints : Array Expr) (w : Expr) : MetaM (Array Expr) := do
  let mut res := #[]
  for d in (← getLCtx) do
    unless d.isImplementationDetail do
      if ← isProp d.type then res := res.push d.toExpr
  res := res.reverse ++ hints
  if let .const n _ := w then
    let c := `Aux.MCUPartC ++ Name.mkSimple ("c_" ++ "_".intercalate (n.components.map (·.toString)))
    if (← getEnv).contains c then res := res.push (mkConst c)
  return res

def closeProps (ms : Array Expr) : MC Unit := do
  for m in ms do
    let m' := m.mvarId!
    unless ← m'.isAssigned do
      let t ← instantiateMVars (← m'.getType)
      if (← isClass? t).isSome then
        unless ← (try let i ← synthInstance t; isDefEq m i catch _ => pure false) do modify (·.push m')
      else if ← isProp t then modify (·.push m')

/-- prove `P w` from a fact; `k` is the number of arguments the value is applied to -/
def useFact (g : MVarId) (w fact : Expr) (k : Nat) (hint : Bool := false) : MC Unit := do
  let (ms, _, c) ← withReducible (forallMetaTelescopeReducing (← inferType fact))
  let c := (← instantiateMVars c).headBeta
  unless c.isApp do throwError "mc: no fact"
  let last := c.appArg!
  unless last == w || (last.getAppFn.isMVar && (hint || !last.isMVar)) do throwError "mc: other value"
  let t := (← instantiateMVars (← g.getType)).headBeta
  let pr := mkAppN fact ms
  if k > 0 && c.isAppOf ``ml_translator.Arrow then
    let arr := mkConst arrNames[k-1]!
    let (ns, _, d) ← withReducible (forallMetaTelescopeReducing (← inferType arr))
    let h := ns.back!
    unless ← withReducible (isDefEq (← inferType h) c) do throwError "mc: arity"
    unless ← isDefEq h pr do throwError "mc: arity"
    unless t.isAppOfArity ``M7PartE.Ap 3 do throwError "mc: not a function goal{indentExpr t}"
    let d := (← instantiateMVars d)
    unless ← unifyP (d.getArg! 0) (t.getArg! 0) do throwError "mc: argument type"
    unless ← unifyP (d.getArg! 1) (t.getArg! 1) do
      throwError "mc: result type{indentExpr (d.getArg! 1)}\nbut expected{indentExpr (t.getArg! 1)}"
    g.assign (mkAppN arr ns)
    closeProps (ms ++ ns.pop)
  else if last.isMVar then
    -- a conversion: another fact about the same value is an assumption
    unless t.isApp && t.appArg! == w && !t.appFn!.hasLooseBVars do throwError "mc: other type"
    unless ← isDefEq last w do throwError "mc: other value"
    unless ← unifyP c.appFn! t.appFn! do throwError "mc: other type"
    for m in ms do
      unless ← m.mvarId!.isAssigned do
        let ty ← instantiateMVars (← inferType m)
        if ty.isApp && ty.appArg! == w then m.mvarId!.assumption
    g.assign pr
    closeProps ms
  else
    if t.isApp && t.appArg! == w && !t.appFn!.hasLooseBVars then
      unless ← unifyP c.appFn! t.appFn! do throwError "mc: other type{indentExpr c}\nexpected{indentExpr t}"
    else unless ← unifyP c t do throwError "mc: other type"
    g.assign pr
    closeProps ms

inductive Job where
  | syn (k : Nat) (g : MVarId)
  | go (g : MVarId)
  | pick (g : MVarId)
  | prem (tail : Bool) (g : MVarId)

/-- split the hypothesis that represents `w` (a variable) -/
def invert (g : MVarId) (w : Expr) : MetaM (Array MVarId) := g.withContext do
  for d in (← getLCtx) do
    unless d.isImplementationDetail do
      let t ← instantiateMVars d.type
      if t.isApp && t.appArg! == w then
        let .str _ s := headName t | continue
        let c := `Aux.MCUPartC ++ Name.mkSimple ("inv_" ++ s)
        if (← getEnv).contains c then
          let h := d.fvarId
          return ← g.withContext do
            let t ← instantiateMVars (← h.getType)
            let x := t.appFn!.appArg!
            if x.isFVar then
              let pr ← mkAppM c #[mkFVar h]
              let g ← g.assert `hinv (← inferType pr) pr
              let (h', g) ← g.intro1P
              let g ← g.tryClear h
              let gs ← g.cases h'
              return gs.map (·.mvarId)
            else
              -- `T x w` with a compound `x`: use the statement generalized over `x`
              let ty ← inferType x
              let T := t.appFn!.appFn!
              let tgt ← g.getType
              let g2 ← withLocalDeclD `val ty fun y => do
                let e1 ← mkEq x y
                let stmt ← mkArrow e1 (← mkArrow (mkApp2 T y w) tgt)
                let stmt ← mkForallFVars #[y] stmt
                let m ← mkFreshExprSyntheticOpaqueMVar stmt
                pure m
              g.assign (mkApp3 g2 x (← mkEqRefl x) (mkFVar h))
              let g ← g2.mvarId!.tryClear h
              let (fv, g) ← g.introNP 3
              g.withContext do
                let pr ← mkAppM c #[mkFVar fv[2]!]
                let g ← g.assert `hinv (← inferType pr) pr
                let (h', g) ← g.intro1P
                let g ← g.tryClear fv[2]!
                let gs ← g.cases h'
                return gs.map (·.mvarId)
  throwError "mc: no representation of the value{indentExpr w}"

/-- first variable inside a value that can be split -/
def splitVar (w : Expr) : MetaM (Option Expr) := do
  let w ← instantiateMVars w
  if w.isFVar then return some w
  for d in (← getLCtx) do
    unless d.isImplementationDetail do
      let t ← instantiateMVars d.type
      if t.isApp && t.appArg!.isFVar && w.containsFVar t.appArg!.fvarId! then
        let .str _ s := headName t | continue
        if (← getEnv).contains (`Aux.MCUPartC ++ Name.mkSimple ("inv_" ++ s)) then return some t.appArg!
  return none

/-- a match with the single pattern `(x,y)` -/
def isPairMatch (e : Expr) : MetaM Bool := do
  let ps ← withReducible (whnf (e.getArg! 1))
  unless ps.isAppOfArity ``List.cons 3 do return false
  unless (← withReducible (whnf (ps.getArg! 2))).isAppOf ``List.nil do return false
  let c ← withReducible (whnf (ps.getArg! 1))
  unless c.isAppOfArity ``Prod.mk 4 do return false
  let p ← withReducible (whnf (c.getArg! 2))
  unless p.isAppOf ``ast.pat.Pcon do return false
  return (← withReducible (whnf (p.getArg! 0))).isAppOf ``Option.none

def run (hints : Array Expr) : Nat → Job → MC Unit
  | 0, _ => throwError "mc: out of fuel"
  | fuel+1, .prem tail g => do
    if ← g.isAssigned then return
    let t ← instantiateMVars (← g.getType)
    if t.isForall then
      let (_, g') ← g.intros
      let t' := (← instantiateMVars (← g'.getType)).headBeta
      if t'.isAppOf ``ml_translator.Eval then
        let g' ← g'.replaceTargetDefEq t'
        if tail then run hints fuel (.go g') else run hints fuel (.syn 0 g')
      else if t'.isAppOf ``Exists then
        run hints fuel (.pick (← g'.replaceTargetDefEq t'))
      else modify (·.push g)
    else if t.isAppOf ``Exists then run hints fuel (.pick g)
    else if t.isAppOf ``ml_translator.Eval then
      if tail then run hints fuel (.go g) else run hints fuel (.syn 0 g)
    else if t.isAppOf ``Eq && (t.getArg! 1).isAppOf ``M7PartE.getName then
      g.withContext do
        let r ← kwhnf (t.getArg! 1)
        unless ← isDefEq (t.getArg! 2) r do throwError "mc: lookup{indentExpr t}"
        g.assign (← mkExpectedTypeHint (← mkEqRefl r) (← instantiateMVars t))
    else modify (·.push g)
  | fuel+1, .pick g => g.withContext do
    let t ← instantiateMVars (← g.getType)
    -- ∃ bs d, pick env.c w ps = some (bs,d) ∧ Eval (bindAll bs env) d Q
    let inner := t.appArg!.bindingBody!.appArg!.bindingBody!
    let pickE := (inner.appFn!.appArg!).getArg! 1
    let w := pickE.getArg! 1
    let r ← kwhnf pickE
    if r.isAppOfArity ``Option.some 2 then
      let p ← whnfCore r.appArg!
      let bs := p.getArg! 2
      let d := p.getArg! 3
      let (ms, _, c) ← forallMetaTelescope (← inferType (mkConst ``pickG))
      unless ← isDefEq c t do throwError "mc: pick"
      -- explicit arguments: bs d h g
      let n := ms.size
      unless ← isDefEq ms[n-4]! bs do throwError "mc: pick"
      unless ← isDefEq ms[n-3]! d do throwError "mc: pick"
      let h := ms[n-2]!
      h.mvarId!.assign (← mkExpectedTypeHint (← mkEqRefl r) (← instantiateMVars (← inferType h)))
      let g' := ms[n-1]!.mvarId!
      g.assign (mkAppN (mkConst ``pickG) ms)
      g'.setType (← instantiateMVars (← g'.getType))
      run hints fuel (.go g')
    else
      let some u ← splitVar w | throwError "mc: the match is stuck{indentExpr r}"
      for g' in ← invert g u do run hints fuel (.pick g')
  | fuel+1, .go g => g.withContext do
    let (_env, e, p) ← evalArgs g
    let step (rule : Name) : MC Unit := do
      let gs ← applyRule g (mkConst rule)
      for g' in gs do run hints fuel (.prem false g')
    match headName e with
    | ``ast.exp.Mat =>
      let s ← withReducible (whnf (e.getArg! 0))
      if hints.any (·.isConstOf ``pairProj) && (← isPairMatch e) then
        let con := s.isAppOf ``ast.exp.Con
        let gs ← applyRule g (mkConst (if con then ``matPairC else ``matPair))
        for g' in gs do run hints fuel (.prem false g')
      else if s.isAppOf ``ast.exp.Ident then
        let gs ← applyRule g (mkConst ``matG)
        for g' in gs do run hints fuel (.prem true g')
        -- `matG` leaves the existential as a premise
      else
        let gs ← applyRule g (mkConst ``M7PartE.matE)
        for g' in gs do run hints fuel (.prem false g')
    | ``ast.exp.If =>
      let gs ← applyRule g (mkConst ``M7PartE.ifE)
      run hints fuel (.prem false gs[0]!)
      run hints fuel (.prem true gs[1]!)
      run hints fuel (.prem true gs[2]!)
    | ``ast.exp.Let =>
      let tail (rule : Name) : MC Unit := do
        let gs ← applyRule g (mkConst rule)
        run hints fuel (.prem false gs[0]!)
        run hints fuel (.prem true gs[1]!)
      if (e.getArg! 0).isAppOf ``Option.none then tail ``letN
      else
        let congr : MC Unit := do
          unless p.isApp do throwError "mc: predicate"
          let (ms, _, c) ← forallMetaTelescope (← inferType (mkConst ``M7PartE.congrE))
          unless ← isDefEq (c.getArg! 0) (← evalArgs g).1 do throwError "mc: congr"
          unless ← isDefEq (c.getArg! 1) e do throwError "mc: congr"
          let q := c.getArg! 2
          unless ← isDefEq q.appFn! p.appFn! do throwError "mc: congr"
          unless ← isDefEq q.appArg! p.appArg! do throwError "mc: congr"
          let n := ms.size
          let gs ← applyRule ms[n-2]!.mvarId! (mkConst ``subCheck) <|>
            applyRule ms[n-2]!.mvarId! (mkConst ``M7PartE.absE)
          for g' in gs do run hints fuel (.prem false g')
          g.assign (mkAppN (mkConst ``M7PartE.congrE) ms)
          modify (·.push ms[n-1]!.mvarId!)
        if (← attempt congr).isSome then tail ``M7PartE.letE
    | ``ast.exp.Fun =>
      let p' ← withReducible (whnf p)
      if p'.isAppOf ``ml_translator.Arrow then
        let gs ← applyRule g (mkConst ``M7PartE.funA)
        for g' in gs do run hints fuel (.prem true g')
      else step ``M7PartE.funE
    | ``ast.exp.Raise => modify (·.push g)
    | _ =>
      if p.isApp && !p.appArg!.getAppFn.isMVar && !p.isAppOf ``M7PartE.Ap then
        let (ms, _, c) ← forallMetaTelescope (← inferType (mkConst ``M7PartE.congrE))
        unless ← isDefEq (c.getArg! 0) (← evalArgs g).1 do throwError "mc: congr"
        unless ← isDefEq (c.getArg! 1) e do throwError "mc: congr"
        let q := c.getArg! 2
        unless ← isDefEq q.appFn! p.appFn! do throwError "mc: congr"
        unless ← isDefEq q.appArg! p.appArg! do throwError "mc: congr"
        let n := ms.size
        run hints fuel (.syn 0 ms[n-2]!.mvarId!)
        g.assign (mkAppN (mkConst ``M7PartE.congrE) ms)
        modify (·.push ms[n-1]!.mvarId!)
      else run hints fuel (.syn 0 g)
  | fuel+1, .syn k g => g.withContext do
    let (env, e, p) ← evalArgs g
    let step (rule : Expr) : MC Unit := do
      let gs ← applyRule g rule
      -- lookups, then evaluations, then side conditions
      let mut late := #[]
      for g' in gs do
        let t ← instantiateMVars (← g'.getType)
        if t.isAppOf ``Eq then
          if (t.getArg! 1).isAppOf ``M7PartE.getName then run hints fuel (.prem false g')
          else late := late.push g'
        else if t.isForall || t.isAppOf ``ml_translator.Eval || t.isAppOf ``Exists then run hints fuel (.prem false g')
        else late := late.push g'
      modify (· ++ late)
    let tryAll (rules : Array Expr) : MC Unit := do
      let mut err : MessageData := "no rule"
      for r in rules do
        match ← attempt (step r) with
        | none => return
        | some m =>
          let s ← m.toString
          unless s == "mc: rule does not match" || s.startsWith "mc: not a rule" do err := m
      throwError "mc: cannot evaluate{indentExpr e}\nas{indentExpr p}\n{err}"
    match headName e with
    | ``ast.exp.Ident =>
      let w ← lookup env (e.getArg! 0)
      let (ms, _, c) ← forallMetaTelescope (← inferType (mkConst ``M7PartE.varE))
      unless ← isDefEq (c.getArg! 0) env do throwError "mc: var"
      unless ← isDefEq (c.getArg! 1) e do throwError "mc: var"
      unless ← isDefEq (c.getArg! 2) p do throwError "mc: var"
      let n := ms.size
      let h := ms[n-2]!
      let ht ← instantiateMVars (← inferType h)
      unless ← isDefEq (ht.getArg! 2).appArg! w do throwError "mc: var"
      h.mvarId!.assign (← mkExpectedTypeHint (← mkEqRefl (ht.getArg! 2)) (← instantiateMVars ht))
      let g' := ms[n-1]!.mvarId!
      g'.setType ((← instantiateMVars (← g'.getType)).headBeta)
      let mut err : MessageData := "no fact"
      let mut done := false
      for f in ← candidates hints w do
        match ← attempt (useFact g' w f k (hints.contains f)) with
        | none => done := true; break
        | some m =>
          let s ← m.toString
          unless s == "mc: no fact" || s == "mc: other value" do err := m
      unless done do throwError "mc: nothing is known about the value{indentExpr w}\nfor{indentExpr p}\n{err}"
      g.assign (mkAppN (mkConst ``M7PartE.varE) ms)
    | ``ast.exp.App =>
      let op ← withReducible (whnf (e.getArg! 0))
      if op.isAppOf ``ast.op.Opapp then
        let gs ← applyRule g (mkConst ``M7PartE.apE)
        let f := (← evalArgs gs[0]!).2.1
        if f.isAppOf ``ast.exp.Mat || f.isAppOf ``ast.exp.Fun || f.isAppOf ``ast.exp.Let then
          run hints fuel (.syn 0 gs[1]!)
          run hints fuel (.syn (k+1) gs[0]!)
        else
          run hints fuel (.syn (k+1) gs[0]!)
          run hints fuel (.syn 0 gs[1]!)
      else tryAll (hints ++ ruleNames.map mkConst)
    | ``ast.exp.Fun =>
      let p' ← withReducible (whnf p)
      if p'.isAppOf ``ml_translator.Arrow then
        for g' in ← applyRule g (mkConst ``M7PartE.funA) do run hints fuel (.prem false g')
      else
        for g' in ← applyRule g (mkConst ``M7PartE.funE) do run hints fuel (.prem false g')
    | ``ast.exp.Con =>
      let o ← withReducible (whnf (e.getArg! 0))
      if o.isAppOf ``Option.none then
        tryAll (#[mkConst ``M7PartE.pairE, mkConst ``M7PartE.unitE] ++ hints)
      else
        let some s := idString 4 o.appArg! | throwError "mc: constructor{indentExpr o}"
        let c := `Aux.MCUPartC ++ Name.mkSimple ("con_" ++ conName s)
        let rs := if (← getEnv).contains c then #[mkConst c] else #[]
        tryAll (hints ++ rs)
    | ``ast.exp.Lit =>
      let l ← withReducible (whnf (e.getArg! 0))
      match headName l with
      | ``ast.lit.IntLit =>
        let i := l.appArg!
        let int := applyRule g (mkConst ``M7PartE.intE)
        if p.getAppFn.isConst && headName p == ``ml_translator.INT then discard int
        else
          match (← whnf i) with
          | .app (.const ``Int.ofNat _) m =>
            let some v ← (do let m ← whnf m; pure m.rawNatLit?) | throwError "mc: literal"
            let gs ← applyRule g (mkConst ``litN)
            for g' in gs do
              let t ← instantiateMVars (← g'.getType)
              let nv := (t.getArg! 1).appArg!
              discard <| isDefEq nv (mkNatLit v)
              g'.assign (← mkExpectedTypeHint (← mkEqRefl i) (← instantiateMVars t))
          | _ => discard int
      | ``ast.lit.Char => discard <| applyRule g (mkConst ``M7PartE.charE)
      | ``ast.lit.StrLit => discard <| applyRule g (mkConst ``M7PartE.strE)
      | _ => tryAll hints
    | ``ast.exp.Let =>
      match ← attempt (tryAll #[mkConst ``subCheck, mkConst ``M7PartE.absE]) with
      | none => return
      | some _ =>
        if (e.getArg! 0).isAppOf ``Option.none then step (mkConst ``letN)
        else step (mkConst ``M7PartE.letE)
    | ``ast.exp.Mat =>
      unless ← isPairMatch e do
        tryAll hints
        return
      let s ← withReducible (whnf (e.getArg! 0))
      let con := s.isAppOf ``ast.exp.Con
      let gs ← applyRule g (mkConst (if con then ``matPairC else ``matPair))
      for g' in gs do run hints fuel (.prem false g')
    | ``ast.exp.If => tryAll (hints.push (mkConst ``ifG))
    | ``ast.exp.Raise => modify (·.push g)
    | _ => tryAll (hints ++ ruleNames.map mkConst)

/-- start: a closure is entered -/
def start (g : MVarId) : MetaM MVarId := do
  let (_, g) ← g.intros
  g.withContext do
    let t := (← instantiateMVars (← g.getType)).consumeMData
    if t.isAppOf ``ml_translator.Arrow || t.isAppOf ``M7PartE.Ap then
      let u := t.appArg!
      let u' ← (do if u.isConst then return (← unfoldDefinition? u).getD u else return u)
      if u'.isAppOf ``semanticPrimitives.v.Closure then
        let g ← g.replaceTargetDefEq (mkApp t.appFn! u')
        let r := if t.isAppOf ``ml_translator.Arrow then ``M7PartE.clA else ``M7PartE.clE
        let [g] ← g.apply (mkConst r) | throwError "mc: closure"
        let (_, g) ← g.intros
        return g
    return g

syntax "mc_side" : tactic
macro_rules
  | `(tactic| mc_side) => `(tactic| first
    | with_reducible rfl
    | assumption
    | exact trivial
    | contradiction
    | omega
    | rfl
    | (simp <;> done)
    | (simp <;> omega)
    | (simp at * <;> omega)
    | (exfalso; simp_all <;> done)
    | (simp_all <;> done))

macro "mc_eqty" : tactic => `(tactic| (repeat' first
    | assumption | exact eqty_NUM | exact eqty_INT | exact eqty_BOOL | exact eqty_CHAR | exact eqty_STRING_TYPE
    | exact eqty_ORDERING_TYPE | exact eqty_WORD | apply eqty_LIST_TYPE | apply eqty_PAIR_TYPE
    | apply eqty_OPTION_TYPE))

elab "mc_core" "[" hs:term,* "]" : tactic => do
  let g ← start (← getMainGoal)
  let hints ← hs.getElems.mapM fun h => g.withContext do
    if h.raw.isIdent then Term.withSynthesize <| Term.elabTerm (← `(@$(⟨h.raw⟩):ident)) none
    else instantiateMVars (← Term.withSynthesize <| Term.elabTerm h none)
  let ((), side) ← (run hints 400 (.go g)).run #[]
  let mut rest := #[]
  for s in side do
    unless ← s.isAssigned do rest := rest.push s
  let mut left := #[]
  for s in rest do
    if ← s.isAssigned then continue
    let t := (← instantiateMVars (← s.getType)).headBeta
    s.setType t
    let mut s := s
    unless t.isAppOf ``ml_translator.Eval do
      -- the values and their representation facts are not needed any more
      for d in (← s.getDecl).lctx.decls.toList.reverse.reduceOption do
        let drop ← s.withContext do
          let ty ← instantiateMVars d.type
          if ty.isAppOf ``semanticPrimitives.v then return true
          unless ← isProp ty do return false
          let mut c := ty
          while c.isForall do c := c.bindingBody!
          if c.isAppOf ``ml_translator.EqualityType then return !t.isAppOf ``ml_translator.EqualityType
          if c.isAppOf ``M7PartE.Ap || c.isAppOf ``ml_translator.Arrow then return true
          if ty.isApp && ty.appArg!.isFVar then
            return (← inferType ty.appArg!).isAppOf ``semanticPrimitives.v
          if ty.isApp && !ty.appArg!.hasLooseBVars && !ty.isAppOf ``Eq then
            return (← inferType ty.appArg!).isAppOf ``semanticPrimitives.v
          return false
        if drop then s ← s.tryClear d.fvarId
    left := left.push s
  replaceMainGoal left.toList

/-- evaluate, and solve the simple side conditions -/
macro "mc" "[" hs:term,* "]" : tactic =>
  `(tactic| (mc_core [$hs,*] <;> try (first | (mc_eqty; done) | mc_side)))

end Aux.MCUPartC.Meta
