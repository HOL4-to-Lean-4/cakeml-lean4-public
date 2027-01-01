import CakeML.Hol4.Attr
/-! HOL4's proof commands as Lean tactics, so that a translated proof reads like HOL4's script.
Names of facts are looked up as HOL4 knows them; `X_def` falls back to the definition `X`. -/
open Lean Meta Elab Tactic

namespace Hol4
/-- `h : … ∧ v = t ∧ …` for one of the variables `vs`: the number of `v`, `t` and a proof of `v = t` -/
partial def givesValue (vs : Array Expr) (h t : Expr) : MetaM (Option (Nat × Expr × Expr)) := do
  if t.isAppOfArity ``And 2 then
    if let some r ← givesValue vs (.proj ``And 0 h) (t.getArg! 0) then return some r
    givesValue vs (.proj ``And 1 h) (t.getArg! 1)
  else if t.isAppOfArity ``Eq 3 then
    let (a, b) := (t.getArg! 1, t.getArg! 2)
    for (v, i) in vs.zipIdx do
      -- the types of the other variables must not depend on `v`
      if ← vs.anyM fun w => return (← inferType w).containsFVar v.fvarId! then continue
      if a == v && !b.containsFVar v.fvarId! then return some (i, b, h)
      if b == v && !a.containsFVar v.fvarId! then return some (i, a, ← mkEqSymm h)
    return none
  else return none
/-- `∀ x y, x = a ∧ Q x y → P x y` is `∀ y, a = a ∧ Q a y → P a y` -/
def unwind (e : Expr) : MetaM (Option (Expr × Expr)) := forallTelescope e fun xs b => do
  let mut k := 0
  while k < xs.size && !(← isProp (← inferType xs[k]!)) do k := k + 1
  if k == 0 || k == xs.size then return none
  unless ← isProp b do return none
  let (vs, hs) := (xs.extract 0 k, xs.extract k xs.size)
  for h in hs do
    let some (i, t, eq) ← givesValue vs h (← inferType h) | continue
    if hs.any fun h => t.containsFVar h.fvarId! then continue
    let v := vs[i]!
    let body ← mkForallFVars hs b
    -- `t` may use later variables, so `v` goes last
    let others := vs.eraseIdx! i
    let e' ← mkForallFVars others (body.replaceFVar v t)
    let p ← withLocalDeclD `f e fun f => withLocalDeclD `g e' fun g => do
      let mp ← mkLambdaFVars (#[f] ++ others) (mkAppN f (vs.set! i t))
      let r ← mkEqNDRec (← mkLambdaFVars #[v] body) (mkAppN g others) (← mkEqSymm eq)
      let mpr ← mkLambdaFVars (#[g] ++ xs) (mkAppN r hs)
      mkPropExt (← mkAppM ``Iff.intro #[mp, mpr])
    return some (e', p)
  return none
/-- `h : … ∧ x = a ∧ …`, also `x ↔ a`, `x` and `¬x`: the value of `x` and a proof of `x = a` -/
partial def valueOf (x h t : Expr) : MetaM (Option (Expr × Expr)) := do
  if t.isAppOfArity ``And 2 then
    if let some r ← valueOf x (.proj ``And 0 h) (t.getArg! 0) then return some r
    return ← valueOf x (.proj ``And 1 h) (t.getArg! 1)
  if t.isAppOfArity ``Exists 2 then
    let .lam n ty b _ := t.getArg! 1 | return none
    return ← withLocalDeclD n ty fun y => withLocalDeclD `hy (b.instantiate1 y) fun hy => do
      let some (a, pf) ← valueOf x hy (b.instantiate1 y) | return none
      if a.containsFVar y.fvarId! then return none
      return some (a, ← mkAppM ``Exists.elim #[h, ← mkLambdaFVars #[y, hy] pf])
  let free (a : Expr) := !a.containsFVar x.fvarId!
  if t == x then return some (mkConst ``True, ← mkEqTrue h)
  if t.isAppOfArity ``Not 1 && t.getArg! 0 == x then return some (mkConst ``False, ← mkEqFalse h)
  let (a, b, h) ← if t.isAppOfArity ``Eq 3 then pure (t.getArg! 1, t.getArg! 2, h)
    else if t.isAppOfArity ``Iff 2 then pure (t.getArg! 0, t.getArg! 1, ← mkPropExt h) else return none
  if a == x && free b then return some (b, h)
  if b == x && free a then return some (a, ← mkEqSymm h)
  return none
/-- `∃ x, x = a ∧ P x` is `a = a ∧ P a` -/
simproc [hol_ss] unwindExists (Exists _) := fun e => do
  let_expr Exists α p := e | return .continue
  let .lam n _ b _ := p | return .continue
  let r ← withLocalDeclD n α fun x => do
    let t := b.instantiate1 x
    withLocalDeclD `h t fun h => do
      let some (a, eq) ← (try valueOf x h t catch _ => pure none) | return none
      let motive ← mkLambdaFVars #[x] t
      let mp ← mkLambdaFVars #[x, h] (← mkEqNDRec motive h eq)
      let e' := b.instantiate1 a
      let mp ← withLocalDeclD `g e fun g => do mkLambdaFVars #[g] (← mkAppM ``Exists.elim #[g, mp])
      let mpr ← withLocalDeclD `g e' fun g => do mkLambdaFVars #[g] (← mkAppOptM ``Exists.intro #[α, p, a, g])
      return some (e', ← mkPropExt (mkApp4 (mkConst ``Iff.intro) e e' mp mpr))
  let some (e', pf) := r | return .continue
  return .visit { expr := e', proof? := some pf }
/-- arithmetic with the assumptions: a proof of `c` -/
def byArith (c : Expr) : MetaM (Option Expr) := do
  let mut fs := []
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let t := d.type.consumeMData
    let t := if t.isAppOfArity ``Not 1 then t.getArg! 0 else t
    if (t.isAppOfArity ``LT.lt 4 || t.isAppOfArity ``LE.le 4 || t.isAppOfArity ``Eq 3) && (t.getArg! 0).isConstOf ``Nat then fs := d.toExpr :: fs
  try
    withLocalDeclD `h (mkNot c) fun h => do
      let g ← mkFreshExprMVar (mkConst ``False)
      Lean.Elab.Tactic.Omega.omega (h :: fs) g.mvarId!
      return some (← mkAppM ``Classical.byContradiction #[← mkLambdaFVars #[h] (← instantiateMVars g)])
  catch _ => return none
/-- `a < b` and `a ≤ b` on numbers when an assumption decides them: HOL4's simplifier asks its arithmetic procedure -/
def natOrder (e : Expr) (a b : Expr) (lt : Bool) : MetaM (Option (Expr × Expr)) := do
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let t := d.type.consumeMData
    if t.isAppOfArity ``LT.lt 4 then
      if !lt && t.getArg! 2 == b && t.getArg! 3 == a then
        return some (mkConst ``False, ← mkEqFalse (← mkAppM ``Nat.not_le_of_gt #[d.toExpr]))
      if !lt && t.getArg! 2 == a && t.getArg! 3 == b then return some (mkConst ``True, ← mkEqTrue (← mkAppM ``Nat.le_of_lt #[d.toExpr]))
    else if t.isAppOfArity ``LE.le 4 then
      if lt && t.getArg! 2 == b && t.getArg! 3 == a then
        return some (mkConst ``False, ← mkEqFalse (← mkAppM ``Nat.not_lt_of_ge #[d.toExpr]))
  return none
simproc [hol_ss] natLt ((_ : Nat) < _) := fun e => do
  let some (r, p) ← natOrder e (e.getArg! 2) (e.getArg! 3) true | return .continue
  return .visit { expr := r, proof? := some p }
simproc [hol_ss] natLe ((_ : Nat) ≤ _) := fun e => do
  let some (r, p) ← natOrder e (e.getArg! 2) (e.getArg! 3) false | return .continue
  return .visit { expr := r, proof? := some p }
/-- The same with the arithmetic procedure, when an assumption compares one of the two numbers. For goals only: an assumption would decide itself. -/
def natArith (e : Expr) (a b : Expr) : MetaM (Option (Expr × Expr)) := do
  -- the arithmetic procedure, when an assumption compares one of the two numbers
  if e.hasLooseBVars then return none
  let near ← (← getLCtx).anyM fun d => do
    if d.isImplementationDetail then return false
    let t := d.type.consumeMData
    return (t.isAppOfArity ``LT.lt 4 || t.isAppOfArity ``LE.le 4) && #[t.getArg! 2, t.getArg! 3].any fun x => !x.isRawNatLit && !x.isAppOf ``OfNat.ofNat && (x == a || x == b)
  if near || (e.find? (·.isAppOf ``HSub.hSub)).isSome then
    if let some p ← byArith e then return some (mkConst ``True, ← mkEqTrue p)
    if let some p ← byArith (mkNot e) then return some (mkConst ``False, ← mkEqFalse p)
  return none
simproc [hol_arith] natLtArith ((_ : Nat) < _) := fun e => do
  let some (r, p) ← natArith e (e.getArg! 2) (e.getArg! 3) | return .continue
  return .visit { expr := r, proof? := some p }
simproc [hol_arith] natLeArith ((_ : Nat) ≤ _) := fun e => do
  let some (r, p) ← natArith e (e.getArg! 2) (e.getArg! 3) | return .continue
  return .visit { expr := r, proof? := some p }
/-- `if c then a else b` where arithmetic decides `c` -/
simproc [hol_ss] iteArith (ite _ _ _) := fun e => do
  if e.getAppNumArgs != 5 then return .continue
  let c := e.getArg! 1
  let t := if c.isAppOfArity ``Not 1 then c.getArg! 0 else c
  unless (t.isAppOfArity ``LT.lt 4 || t.isAppOfArity ``LE.le 4 || t.isAppOfArity ``Eq 3) && (t.getArg! 0).isConstOf ``Nat do return .continue
  if c.hasLooseBVars then return .continue
  if let some p ← byArith c then return .visit { expr := e.getArg! 3, proof? := some (← mkAppOptM ``if_pos #[c, e.getArg! 2, p, none, e.getArg! 3, e.getArg! 4]) }
  if let some p ← byArith (mkNot c) then return .visit { expr := e.getArg! 4, proof? := some (← mkAppOptM ``if_neg #[c, e.getArg! 2, p, none, e.getArg! 3, e.getArg! 4]) }
  return .continue
/-- a quick look first: is there an equation with a quantified variable on one side? -/
partial def mayUnwind (e : Expr) (n : Nat := 0) : Bool := match e with
  | .forallE _ t b _ => eqs t n || mayUnwind b (n + 1)
  | _ => false
where eqs (t : Expr) (n : Nat) : Bool :=
  if t.isAppOfArity ``And 2 then eqs (t.getArg! 0) n || eqs (t.getArg! 1) n
  else t.isAppOfArity ``Eq 3 && ((t.getArg! 1).isBVar && (t.getArg! 1).bvarIdx! < n || (t.getArg! 2).isBVar && (t.getArg! 2).bvarIdx! < n)
/-- HOL4's simplifier replaces a quantified variable that has a known value. -/
simproc [hol_ss] unwindForall (∀ _, _) := fun e => do
  if !mayUnwind e then return .continue
  let r : Option (Expr × Expr) ← try unwind e catch _ => pure none
  match r with
  | some (e', p) => return .visit { expr := e', proof? := some p }
  | none => return .continue
initialize names : IO.Ref (Array Name) ← IO.mkRef #[`Hol4Facts, `gen_gc_partial, `gen_gc, `gc_shared, `HOL]

/-! HOL4's infix operators, with its precedences -/
scoped macro:50 a:term:51 " ∈ₕ " b:term:51 : term => `($(mkIdent `HOL.IN) $a $b)
scoped macro:50 a:term:51 " ∉ₕ " b:term:51 : term => `(¬ $(mkIdent `HOL.IN) $a $b)
scoped macro:50 a:term:51 " ⊆ₕ " b:term:51 : term => `($(mkIdent `HOL.SUBSET) $a $b)
scoped macro:65 a:term:65 " ∪ₕ " b:term:66 : term => `($(mkIdent `HOL.UNION) $a $b)
scoped macro:70 a:term:70 " ∩ₕ " b:term:71 : term => `($(mkIdent `HOL.INTER) $a $b)
scoped macro:62 a:term:63 " ⨭ₕ " b:term:62 : term => `($(mkIdent `HOL.INSERT) $a $b)
scoped macro:65 a:term:65 " ∖ₕ " b:term:66 : term => `($(mkIdent `HOL.DELETE) $a $b)
scoped macro:65 a:term:65 " −ₕ " b:term:66 : term => `($(mkIdent `HOL.DIFF) $a $b)
/-- HOL4's `'` is both the lookup in a finite map and the bit of a word: the type of the left side decides -/
scoped syntax:100 term:100 " ixₕ " term:101 : term
elab_rules : term <= ty | `($a ixₕ $b) => do
  let e ← Term.elabTerm a none
  let t ← instantiateMVars (← inferType e)
  if t.getAppFn.isMVar then Term.tryPostpone
  let f := if t.isAppOf ``BitVec || t.isAppOf `HOL.word then `HOL.fcp_index else `HOL.FAPPLY
  Term.elabTermEnsuringType (← `($(mkIdent f) $(← Term.exprToSyntax e) $b)) ty
scoped macro:70 a:term:70 " remₕ " b:term:71 : term => `($(mkIdent `HOL.int_rem) $a $b)
scoped macro:70 a:term:70 " quotₕ " b:term:71 : term => `($(mkIdent `HOL.int_quot) $a $b)
scoped macro:50 a:term:51 " <ₕ " b:term:51 : term => `($(mkIdent `HOL.word_lo) $a $b)
scoped macro:50 a:term:51 " ≤ₕ " b:term:51 : term => `($(mkIdent `HOL.word_ls) $a $b)
scoped macro:50 a:term:51 " ⊑ₕ " b:term:51 : term => `($(mkIdent `HOL.SUBMAP) $a $b)
scoped macro:70 a:term:70 " ∗ₕ " b:term:71 : term => `($(mkIdent `set_sep.STAR) $a $b)
scoped macro:62 a:term:62 " |+ₕ " b:term:63 : term => `($(mkIdent `HOL.FUPDATE) $a $b)
declare_syntax_cat hol_fact
scoped syntax ident : hol_fact
scoped syntax "GSYM" ident : hol_fact
scoped syntax "Once" ident : hol_fact
scoped syntax "oneline" ident : hol_fact
scoped syntax "Once" "(" "GSYM" ident ")" : hol_fact
/-- a small fact that the script states and HOL4 decides on the spot -/
scoped syntax "DECIDE" "(" withoutPosition(term) ")" : hol_fact
scoped syntax "GSYM" "DECIDE" "(" withoutPosition(term) ")" : hol_fact
scoped syntax "Once" "DECIDE" "(" withoutPosition(term) ")" : hol_fact
syntax holFacts := "[" hol_fact,* "]"

/-- a statement of the translator in ordinary Lean: `HolRaw.All` is `∀`, numerals are literals, and so on. The result is the same by definition. -/
partial def rawNum (e : Expr) : Option Nat := match e.getAppFnArgs with
  | (`HolRaw.NUMERAL, #[x]) => rawNum x
  | (`HolRaw.BIT1, #[x]) => (rawNum x).map (2 * · + 1)
  | (`HolRaw.BIT2, #[x]) => (rawNum x).map (2 * · + 2)
  | (`HolRaw.ZERO, #[]) => some 0
  | (``OfNat.ofNat, #[_, .lit (.natVal n), _]) => some n
  | _ => none
def cleanStmt (e : Expr) : MetaM Expr := do
  let env ← getEnv
  let r ← Core.transform e (pre := fun e => do
    if e.isAppOf `HolRaw.NUMERAL then if let some n := rawNum e then return .done (mkNatLit n)
    -- keep HOL4's variable names
    if let (`HolRaw.All, #[_, .lam n t b _]) := e.getAppFnArgs then return .visit (.forallE n t b .default)
    if let (`HOL.UNCURRY, as) := e.getAppFnArgs then if h : as.size ≥ 5 then
      if let .lam a t (.lam b u y i) j := as[3] then
        let some (.defnInfo d) := env.find? `Hol4.pairMatch | pure ()
        let m := d.value.beta (as.extract 0 5)      -- `match_1 motive p alt`
        let v := m.getAppArgs
        if v.size > 0 then return .visit (mkAppN (mkAppN m.getAppFn (v.set! (v.size - 1) (.lam a t (.lam b u y i) j))) (as.extract 5 as.size))
    if let .const c us := e.getAppFn then
      if ((`HolRaw).isPrefixOf c || (`HOL).isPrefixOf c) && (isReducibleCore env c || c == `HOL.UNCURRY) || c.toString.endsWith "_CASE" && c.getRoot != `H4c && c.getRoot != `H4m then
        if let some (.defnInfo d) := env.find? c then
          return .visit ((d.value.instantiateLevelParams d.levelParams us).beta e.getAppArgs)
    return .continue) (post := fun e => return .done (if e.isLambda then e.eta else e.headBeta))
  return r
where isReducibleCore (env : Environment) (c : Name) : Bool := getReducibilityStatusCore env c matches .reducible
partial def implicitTypes : Expr → Expr
  | .forallE n t b i => if t.isSort then .forallE n t (implicitTypes b) .implicit else if i.isInstImplicit then .forallE n t (implicitTypes b) i else .forallE n t b i
  | e => e
/-- set by a module that knows the translator: a statement about HOL4's word type as one about bit vectors, with a proof that both are equal -/
initialize unword : IO.Ref (Expr → MetaM (Option (Expr × Expr))) ← IO.mkRef fun _ => return none
/-- HOL4's theorem `thy.n` in HOL4's own form, as a Lean theorem -/
def h4 (thy n : Name) : CoreM (Option Name) := do
  let m := `H4N ++ thy ++ n
  if (← getEnv).contains m then return some m
  let some i := (← getEnv).find? (`H4 ++ thy ++ n) | return none
  try
    let c := Expr.const i.name (i.levelParams.map .param)
    let (t, v) ← (do
      match ← try (← unword.get) i.type catch _ => pure none with
      | some (t, p) => return (← cleanStmt t, ← mkAppM ``Eq.mp #[p, c])
      | none => return (← cleanStmt i.type, c) : MetaM (Expr × Expr)).run'
    addDecl (.thmDecl { name := m, levelParams := i.levelParams, type := implicitTypes t, value := v })
    return some m
  catch _ => return none
scoped elab "hol4_all_simps " f:str : command => do
  let mut n := 0
  for l in (← IO.FS.lines f.getString) do
    let [k, _, x] := l.splitOn "\t" | continue
    if k != "ADD" then continue
    let [a, b] := x.splitOn "." | continue
    let s ← get
    try
      if let some m ← Command.liftCoreM (h4 (.mkSimple a) (.mkSimple b)) then
        Command.liftTermElabM (do discard <| Attribute.add m `hol_ss (← `(attr| hol_ss)) .global); n := n + 1
    catch e => set s; logInfo m!"{x}: {e.toMessageData}"
  logInfo m!"{n} facts"

partial def fillRule (g : MVarId) (fuel : Nat) : MetaM Unit := g.withContext do
  if fuel == 0 then throwError "fill"
  let t ← whnfR (← instantiateMVars (← g.getType))
  if t.isAppOf ``Exists then
    let w ← mkFreshExprMVar t.getAppArgs[0]!
    let b ← mkFreshExprSyntheticOpaqueMVar (t.getAppArgs[1]!.beta #[w])
    g.assign (← mkAppOptM ``Exists.intro #[none, t.getAppArgs[1]!, w, b]); fillRule b.mvarId! (fuel - 1)
  else if t.isAppOf ``And then
    let x ← mkFreshExprSyntheticOpaqueMVar t.getAppArgs[0]!; let y ← mkFreshExprSyntheticOpaqueMVar t.getAppArgs[1]!
    g.assign (← mkAppM ``And.intro #[x, y]); fillRule x.mvarId! (fuel - 1); fillRule y.mvarId! (fuel - 1)
  else if ← (if t.isAppOf ``Eq then do
      let s ← saveState
      try (try g.refl catch _ => g.assumption); pure true
      catch e => if hol4.v5.get (← getOptions) then s.restore; pure false else throw e
    else pure false) then return
  else if t.isAppOf ``True then g.assign (mkConst ``True.intro)
  else if ← (do let s ← saveState; try g.assumption; pure true catch _ => s.restore; pure false) then return
  else
    -- a premise that is a conjunction itself
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let mut ps : Array Expr := #[d.toExpr]
      while !ps.isEmpty do
        let p := ps.back!; ps := ps.pop
        let ty ← whnfR (← instantiateMVars (← inferType p))
        if ty.isAppOfArity ``And 2 then ps := (ps.push (mkApp3 (mkConst ``And.right) ty.appFn!.appArg! ty.appArg! p)).push (mkApp3 (mkConst ``And.left) ty.appFn!.appArg! ty.appArg! p)
        else if ← withReducible (isDefEq ty t) then g.assign p; return
    throwError "no premise"
partial def takeRule (g : MVarId) (h : FVarId) (fuel : Nat) : MetaM (Array MVarId) := g.withContext do
  if fuel == 0 then throwError "take"
  let t ← whnfR (← instantiateMVars (← h.getType))
  if t.isAppOf ``Or || t.isAppOf ``Exists || t.isAppOf ``And then
    let mut r := #[]
    for s in ← g.cases h do
      let mut gs := #[s.mvarId]
      for f in s.fields do
        if let .fvar f := f then
          let mut gs' := #[]
          for g in gs do
            let prop ← g.withContext do if (← getLCtx).contains f then isProp (← f.getType) else pure false
            gs' := gs' ++ (← if prop then takeRule g f (fuel - 1) else pure #[g])
          gs := gs'
      r := r ++ gs
    return r
  else if t.isAppOf ``False then g.cases h >>= fun _ => return #[]
  else return #[g]
partial def plainBinders : Expr → Expr
  | .lam n t b _ => .lam n (plainBinders t) (plainBinders b) .default
  | .forallE n t b i => .forallE n (plainBinders t) (plainBinders b) (if i.isInstImplicit then i else .default)
  | .app f a => .app (plainBinders f) (plainBinders a)
  | .mdata _ e => plainBinders e
  | e => e
/-- HOL4 proves `r_cases` for every inductive relation `r`: `r` holds exactly when one of its rules gives it. Lean has no such equation, so it is made here. -/
partial def casesRule0 (r : Name) : MetaM (Option Name) := do
  let nm := `H4C0 ++ (← getEnv).mainModule ++ r ++ `cases
  if (← getEnv).contains nm then return some nm
  let some (.inductInfo i) := (← getEnv).find? r | return none
  let us := i.levelParams.map Level.param
  let ty ← forallTelescope i.type fun xs s => do
    unless s.isProp do throwError "not a relation"
    let ps := xs.extract 0 i.numParams; let ix := xs.extract i.numParams xs.size
    let mut alts := #[]
    for c in i.ctors do
      let ct ← instantiateForall (← inferType (.const c us)) ps
      alts := alts.push (← forallTelescope ct fun ys res => do
        let ts := res.getAppArgs.extract i.numParams res.getAppNumArgs
        let mut cs := #[]
        for (x, t) in ix.zip ts do cs := cs.push (← mkEq x t)
        let mut vs := #[]
        for y in ys do
          let yt ← inferType y
          if ← isProp yt then
            if (← isClass? yt).isNone then cs := cs.push yt
          else vs := vs.push y
        let b := if cs.isEmpty then mkConst ``True else cs.pop.foldr (fun a b => mkAnd a b) cs.back!
        vs.foldrM (fun v b => do mkAppM ``Exists #[← mkLambdaFVars #[v] b]) b)
    let rhs := if alts.isEmpty then mkConst ``False else alts.pop.foldr (fun a b => mkOr a b) alts.back!
    return plainBinders (← mkForallFVars xs (← mkEq (mkAppN (.const r us) xs) rhs))
  let n := i.ctors.length
  let g ← mkFreshExprSyntheticOpaqueMVar ty
  let (_, g1) ← g.mvarId!.intros
  let [a, b] ← g1.apply (mkConst ``propext) >>= fun gs => gs.head!.apply (mkConst ``Iff.intro) | throwError "iff"
  -- from the relation to its rule
  let (h, a) ← a.intro1
  let sub ← a.cases h
  for s in sub do
    let some k := i.ctors.findIdx? (fun c => some c == s.ctorName) | throwError "rule"
    let mut g := s.mvarId
    let one (g : MVarId) (c : Name) : MetaM MVarId := do
      match ← g.apply (mkConst c) with | [g'] => return g' | _ => throwError "or"
    for _ in [0:k] do g ← one g ``Or.inr
    if k + 1 < n then g ← one g ``Or.inl
    fillRule g 200
  -- from a rule to the relation
  let (h, b) ← b.intro1
  for g in ← takeRule b h 200 do
    let some g ← (do try pure (some (← substVars' g)) catch _ => pure (some g)) | continue
    let ok ← i.ctors.anyM fun c => do
      let s ← saveState
      try for x in ← g.apply (.const c (← us.mapM fun _ => mkFreshLevelMVar)) do unless ← x.isAssigned do if hol4.v5.get (← getOptions) then fillRule x 200 else x.assumption
          return true
      catch _ => s.restore; return false
    unless ok do throwError "rule {r}"
  addDecl (.thmDecl { name := nm, levelParams := i.levelParams, type := ← instantiateMVars ty, value := ← instantiateMVars g })
  return some nm
where substVars' (g : MVarId) : MetaM MVarId := do
  let mut g := g
  for _ in [0:50] do
    let g? ← g.withContext do
      for d in ← getLCtx do
        if d.isImplementationDetail then continue
        if (← instantiateMVars d.type).isAppOf ``Eq then
          if let some g' ← observing? (subst g d.fvarId) then return some g'
      return none
    let some g' := g? | return g
    g := g'
  return g

/-- our release splits `LIST_REL r` off as a relation of its own when `r` is inductive; this proves that both are the same -/
def listRel (vs : Name) : MetaM (Option Name) := do
  let nm := `H4C ++ (← getEnv).mainModule ++ vs ++ `list_rel
  if (← getEnv).contains nm then return some nm
  let some (.inductInfo i) := (← getEnv).find? vs | return none
  let some cons := i.ctors.find? (·.getString! == "cons") | return none
  unless i.ctors.length == 2 && i.levelParams.isEmpty do return none
  let ty ← forallTelescope (← inferType (.const cons [])) fun ys res => do
    let #[x, xs, y, zs] := #[res.appFn!.appArg!.getAppArgs[1]!, res.appFn!.appArg!.getAppArgs[2]!, res.appArg!.getAppArgs[1]!, res.appArg!.getAppArgs[2]!] | throwError "cons"
    let mut rel := none
    for h in ys do
      let t ← inferType h
      if (← isProp t) && !(t.isAppOf vs) then rel := some t
    let some rt := rel | throwError "rel"
    let l := mkApp2 res.appFn!.appFn! xs zs
    let r ← mkAppM `HOL.LIST_REL #[(← mkLambdaFVars #[x, y] rt).eta, xs, zs]
    let others := ys.filter fun v => v != x && v != y && v != xs && v != zs
    let mut keep := #[]
    for v in others do unless ← isProp (← inferType v) do keep := keep.push v
    return plainBinders (← mkForallFVars (keep ++ #[xs, zs]) (← mkEq l r))
  let some c ← casesRule0 vs | return none
  let g ← mkFreshExprSyntheticOpaqueMVar ty
  let n ← forallTelescope ty fun v _ => return v.size
  let (fs, g1) ← g.mvarId!.introN n
  let stx ← g1.withContext do
    let a ← (do return mkIdent (← fs[n-2]!.getUserName) : MetaM Ident); let b ← (do return mkIdent (← fs[n-1]!.getUserName) : MetaM Ident)
    `(tactic| (induction $a:ident generalizing $b:ident <;> cases $b:ident <;> rw [$(mkIdent (`_root_ ++ c)):ident] <;> first | (simp_all [HOL.LIST_REL]; done) | (simp_all [HOL.LIST_REL] <;> grind)))
  let gs ← (Tactic.run g1 (Tactic.evalTactic stx)).run'
  unless gs.isEmpty do throwError "open {gs}"
  addDecl (.thmDecl { name := nm, levelParams := [], type := ty, value := ← instantiateMVars g })
  return some nm
def casesRule (r : Name) : MetaM (Option Name) := do
  let nm := `H4C ++ (← getEnv).mainModule ++ r ++ `cases
  if (← getEnv).contains nm then return some nm
  let some n0 ← casesRule0 r | return none
  let i ← getConstInfo n0
  let mut th : SimpTheorems := {}; let mut any := false
  for c in i.type.getUsedConstants do
    if c != r && c.getString! == "vs" then
      if let some l ← (try listRel c catch _ => pure none) then th ← th.addConst l; any := true
  unless any do return some n0
  let ctx ← Simp.mkContext (simpTheorems := #[th]) (congrTheorems := ← getSimpCongrTheorems)
  let (res, _) ← simp i.type ctx
  addDecl (.thmDecl { name := nm, levelParams := i.levelParams, type := res.expr, value := ← instantiateMVars (← mkEqMP (← res.getProof) (.const n0 (i.levelParams.map .param))) })
  return some nm

def implicitN : Nat → Expr → Expr
  | n + 1, .forallE x t b _ => .forallE x t (implicitN n b) .implicit
  | _, e => e
/-- HOL4's `X_component_equality` for the record type `X`. Lean's own `ext` makes helper definitions under a global name, and two modules that both have them can't be imported together; this makes one theorem only. -/
def componentEq (x : Name) : MetaM (Option Name) := do
  let nm := `H4C ++ (← getEnv).mainModule ++ x ++ `component_equality
  if (← getEnv).contains nm then return some nm
  let some (.inductInfo i) := (← getEnv).find? x | return none
  let some c := i.ctors.head? | return none
  let us := i.levelParams.map Level.param
  let r ← forallTelescope i.type fun ps _ => do
    let ty := mkAppN (.const x us) ps
    withLocalDeclD `x ty fun a => withLocalDeclD `y ty fun b => do
      let fs := (getStructureFields (← getEnv) x)
      let eqs ← fs.mapM fun f => do mkEq (← mkProjection a f) (← mkProjection b f)
      let rhs := if eqs.isEmpty then mkConst ``True else eqs.pop.foldr (fun p q => mkAnd p q) eqs.back!
      let xs := ps ++ #[a, b]
      return implicitN xs.size (← mkForallFVars xs (mkApp2 (mkConst ``Iff) (← mkEq a b) rhs))
  let g ← mkFreshExprSyntheticOpaqueMVar r
  let (vs, g1) ← g.mvarId!.introN (i.numParams + 2)
  let a := vs[i.numParams]!; let b := vs[i.numParams + 1]!
  let #[s1] ← g1.cases a | return none
  let some (.fvar b) := s1.subst.find? b |>.orElse (fun _ => some (.fvar b)) | return none
  let #[s2] ← s1.mvarId.cases b | return none
  s2.mvarId.withContext do
    let (r, _) ← simpGoal s2.mvarId (← Simp.mkContext (simpTheorems := #[← ({} : SimpTheorems).addConst (c ++ `injEq)]) (congrTheorems := ← getSimpCongrTheorems)) #[]
    if let some (_, g) := r then g.refl <|> g.applyRfl
  let v ← instantiateMVars g
  if v.hasExprMVar then return none
  addDecl (.thmDecl { name := nm, levelParams := i.levelParams, type := ← instantiateMVars r, value := v })
  return some nm

/-- constructors by their last name -/
initialize ctors : IO.Ref (Std.HashMap String (Array Name)) ← IO.mkRef {}
/-- the constant that HOL4 calls `n` -/
def find (n : Name) : TacticM (Option Name) := do
  let env ← getEnv
  if env.contains ((← getCurrNamespace) ++ n) then return some ((← getCurrNamespace) ++ n)
  let theirs : TacticM (Option Name) := do
    match n with
    | .str .anonymous _ => for p in ← names.get do if let some m ← h4 p n then return some m
    | .str (.str .anonymous p) x => if let some m ← h4 (.mkSimple p) (.mkSimple x) then return some m
    | _ => pure ()
    return none
  -- induction rules in HOL4's form, other facts only when the released files don't have them
  if n.toString.endsWith "_ind" || n.toString.endsWith "_INDUCT" || n.toString.endsWith "_induct" || n.toString.endsWith "_induction" then if let some m ← theirs then return some m
  let ns := #[← getCurrNamespace] ++ (← names.get)
  for p in ns do if env.contains (p ++ n) then return some (p ++ n)
  if env.contains n then return some n
  -- what the file opens
  let res (n : Name) : TacticM (Option Name) := do return (← try resolveGlobalConst (mkIdent n) catch _ => pure [])[0]?
  if let some r ← res n then return some r
  let s := n.toString
  -- HOL4 makes `X_component_equality` for every record type `X`
  if s.endsWith "_component_equality" then
    let b := (s.dropEnd 19).toString.toName
    for p in ns do if isStructure env (p ++ b) then
      if let some m ← (try componentEq (p ++ b) catch _ => pure none) then return some m
      try
        unless env.contains (p ++ b ++ `ext_iff) do liftCommandElabM (do Command.elabCommand (← `(attribute [ext (flat := false)] $(mkIdent (`_root_ ++ p ++ b)))))
        if (← getEnv).contains (p ++ b ++ `ext_iff) then return some (p ++ b ++ `ext_iff)
      catch _ => pure ()
  if s.endsWith "_cases" || s.endsWith "_CASES" then
    let b := (s.dropEnd 6).toString.toName
    for p in ns do if env.contains (p ++ b) then
      if let some r ← (try casesRule (p ++ b) catch _ => pure none) then return some r
      if let some (.defnInfo _) := env.find? (p ++ b) then return some (p ++ b)
  if s.endsWith "_eq" && hol4.v4.get (← getOptions) then
    let b := (s.dropEnd 3).toString.toName
    for p in ns do if let some (.defnInfo _) := env.find? (p ++ b) then return some (p ++ b)
  if s.endsWith "_def" then
    let b := (s.dropEnd 4).toName
    for p in ns do if env.contains (p ++ b) then return some (p ++ b)
    if let some r ← res b then return some r
  -- `listTheory.X`: a theory that has no namespace of its own here
  if let .str p l := n then if !p.isAnonymous then
    if l.endsWith "_component_equality" then
      let b := (l.dropEnd 19).toString.toName
      if isStructure env (p ++ b) then
        if let some m ← (try componentEq (p ++ b) catch _ => pure none) then return some m
        try
          unless env.contains (p ++ b ++ `ext_iff) do liftCommandElabM (do Command.elabCommand (← `(attribute [ext (flat := false)] $(mkIdent (`_root_ ++ p ++ b)))))
          if (← getEnv).contains (p ++ b ++ `ext_iff) then return some (p ++ b ++ `ext_iff)
        catch _ => pure ()
    let n := Name.mkSimple l
    for p in ns do if env.contains (p ++ n) then return some (p ++ n)
    if l.endsWith "_def" then for p in ns do if env.contains (p ++ (l.dropEnd 4).toString.toName) then return some (p ++ (l.dropEnd 4).toString.toName)
  if let some r ← theirs then return some r
  -- a constructor that the file doesn't open: `VarLhs` for `dafny_ast.lhs_exp.VarLhs`
  let .str .anonymous c := n | return none
  if !(c.front.isUpper) || !hol4.v2.get (← getOptions) then return none
  if (← ctors.get).isEmpty then
    ctors.set <| env.constants.map₁.fold (init := {}) fun m k i => match k, i with
      | .str (.str (.str .anonymous t) y) c, .ctorInfo _ => m.insert c (((m.getD c #[]).push (.str (.str (.str .anonymous t) y) c)))
      | _, _ => m
  return ((← ctors.get).getD c #[]).find? fun k => ns.contains k.getRoot

/-- a theorem without the variables that it quantifies but doesn't use: Lean could not find values for them -/
def usedVars (n : Name) : TacticM Name := do
  let some (.thmInfo i) := (← getEnv).find? n | return n
  let m := `H4V ++ (← getEnv).mainModule ++ n
  if (← getEnv).contains m then return m
  let r ← forallTelescope i.type fun xs b => do
    let mut need : Array Expr := #[]
    let mut fs := (collectFVars {} b).fvarSet
    for x in xs.reverse do
      let t ← inferType x
      let cls := (← isClass? t).isSome
      if fs.contains x.fvarId! || (← isProp t) && !cls || cls && (collectFVars {} t).fvarIds.all fs.contains then
        need := need.push x; fs := (collectFVars {} t).fvarIds.foldl (·.insert ·) fs
    if need.size == xs.size then return none
    let keep := need.reverse
    let mut v := mkConst n (i.levelParams.map .param)
    let mut sub : Array (Expr × Expr) := #[]
    for x in xs do
      if keep.contains x then v := mkApp v x
      else
        let t := (← inferType x).replaceFVars (sub.map (·.1)) (sub.map (·.2))
        let e ← if t.isSort then pure (mkConst ``Unit) else if (← isClass? t).isSome then synthInstance t else mkAppM ``Classical.choice #[← synthInstance (← mkAppM ``Nonempty #[t])]
        sub := sub.push (x, e); v := mkApp v e
    return some (← mkForallFVars keep b, ← mkLambdaFVars keep v)
  let some (t, v) := r | return n
  addDecl (.thmDecl { name := m, levelParams := i.levelParams, type := t, value := v })
  return m
/-- the same theorem with `s x` for `x ∈ s`, as the simplifier writes it -/
def appliedSets (n : Name) : TacticM (Option Name) := do
  let some (.thmInfo i) := (← getEnv).find? n | return none
  let m := `H4A ++ (← getEnv).mainModule ++ n
  if (← getEnv).contains m then return some m
  let t ← Meta.transform i.type (post := fun e => do
    let e' ← if e.isAppOfArity ``Membership.mem 5 then pure (Expr.app (e.getArg! 3) (e.getArg! 4))
      else if e.isAppOfArity `HOL.IN 3 then pure (Expr.app (e.getArg! 2) (e.getArg! 1)) else return .done e
    if (e.find? (·.isAppOfArity ``List 1)).isSome && !(← isTypeCorrect e') then return .done e
    if (← isTypeCorrect e') && (← withReducibleAndInstances (isDefEq e e') <||> isDefEq e e') then return .done e' else return .done e)
  if t == i.type then return none
  addDecl (.thmDecl { name := m, levelParams := i.levelParams, type := t, value := mkConst n (i.levelParams.map .param) })
  return some m
def fact (n : Ident) : TacticM Name := do
  match ← find n.getId with
  | some x => usedVars x
  | none => throwError "unknown {n}"

def note (s : String) : TacticM Unit := do holLog.modify (·.push s)

/-- functions that our translation split off from `n` and that HOL4 doesn't have: `f_sing` and the like -/
partial def helpers (n : Name) (seen : Array Name := #[]) : TacticM (Array Name) := do
  let some (.defnInfo i) := (← getEnv).find? n | return seen
  let mut r := seen
  for c in i.value.getUsedConstants do
    if c != n && !r.contains c && c.getPrefix == n.getPrefix && (seen.push n).any (fun m => (m.toString ++ "_").isPrefixOf c.toString || (m.toString ++ "1").isPrefixOf c.toString) then
      if let some (.defnInfo d) := (← getEnv).find? c then unless ← isProp d.type do unless isPrivateName c || c.isInternal || (← isMatcher c) do r := r.push c; r ← helpers c r
  return r
/-- the cases of `match d with | p₁ ys => e₁ | …`: `(match d with …) = r ↔ (∃ ys, d = p₁ ∧ e₁ = r) ∨ …`, with its proof.
Not for an alternative that depends on the earlier ones (a wildcard after a constructor). -/
def caseEq (m : MatcherApp) (r : Expr) : MetaM (Option (Expr × Expr)) := do
  let info ← getConstInfo m.matcherName
  let some mi ← getMatcherInfo? m.matcherName | return none
  if !m.remaining.isEmpty then return none
  let β ← inferType r
  if ← isProp r then return none
  let us := m.matcherLevels.toList
  let ty ← instantiateForall (info.type.instantiateLevelParams info.levelParams us) m.params
  -- the statement for any discriminants, alternatives and `r`
  let stmt ← forallBoundedTelescope ty (some 1) fun mot rest => do
    let motTy ← inferType mot[0]!
    forallBoundedTelescope rest (some mi.numDiscrs) fun ds rest => do
      let motV ← mkLambdaFVars ds β
      unless ← isDefEq motTy (← inferType motV) do return none
      -- the patterns, read off the types of the alternatives
      let pats ← forallBoundedTelescope rest (some mi.numAlts) fun as _ => as.mapIdxM fun i a => do
        let t ← inferType a
        let np := mi.altNumParams[i]!
        forallTelescope t fun ys b => do
          let thunk ← if h : ys.size = 1 then pure ((← inferType ys[0]).isConstOf ``Unit) else pure false
          let ys' := if thunk then #[] else ys
          if b.getAppFn != mot[0]! then return none
          let unit := thunk
          if ys.size != np && !unit then return none
          let ps := b.getAppArgs
          -- a pattern that is a variable on its own is a wildcard
          return some (ys', unit, (← mkLambdaFVars ys (← mkProdMany ps)))
      if pats.any (·.isNone) then return none
      let altTys ← m.alts.mapM inferType
      withLocalDeclsD (altTys.mapIdx fun i t => (Name.mkSimple s!"f{i}", fun _ => pure t)) fun fs => withLocalDeclD `r β fun r' => do
        let lhs := mkAppN (mkConst m.matcherName us) (m.params ++ #[motV] ++ ds ++ fs)
        let mut ors := #[]
        for h : i in [0:pats.size] do
          let some (_, unit, lam) := pats[i]! | return none
          let or ← lambdaTelescope lam fun ys p => do
            let ps ← unMany p ds.size
            let body ← mkEq (if unit then .app fs[i]! (mkConst ``Unit.unit) else mkAppN fs[i]! ys) r'
            let mut c := body
            for (d, p) in (ds.zip ps).reverse do c := mkAnd (← mkEq d p) c
            -- a pattern that an earlier alternative also fits: none of those fits here
            for j in (List.range i).reverse do
              let some (_, unit', lam') := pats[j]! | continue
              let over ← withoutModifyingState do
                let (_, _, q) ← lambdaMetaTelescope lam'; let (_, _, q0) ← lambdaMetaTelescope lam
                (← unMany q ds.size).zip (← unMany q0 ds.size) |>.allM fun (a, b) => isDefEq a b
              if over then
                c := mkAnd (← lambdaTelescope lam' fun zs q => do
                  let qs ← unMany q ds.size
                  let mut n := mkNot (mkAndN' ((← (ds.zip qs).mapM fun (d, q) => mkEq d q)))
                  if unit' then return n.replaceFVar zs[0]! (mkConst ``Unit.unit)
                  mkForallFVars zs n) c
            if unit then return c.replaceFVar ys[0]! (mkConst ``Unit.unit)
            for y in ys.reverse do c ← mkAppM ``Exists #[← mkLambdaFVars #[y] c]
            return c
          ors := ors.push or
        let some last := ors.back? | return none
        let rhs := ors.pop.foldr mkOr last
        let t ← mkForallFVars (ds ++ fs ++ #[r']) (← mkEq (← mkEq lhs r') rhs)
        return some (← instantiateMVars t)
  let some stmt := stmt | return none
  let xs := m.params
  let g ← mkFreshExprSyntheticOpaqueMVar stmt
  let (_, g') ← g.mvarId!.intros
  let left ← (Term.TermElabM.run' <| Term.withoutErrToSorry <| Tactic.run g' <| Tactic.withoutRecover do
    evalTactic (← `(tactic| (apply propext; split <;> first | (simp [and_assoc]; done) | (simp; done) | (simp_all; done) | grind (verbose := false)))) : MetaM (List MVarId))
  unless left.isEmpty do return none
  let _ := xs
  let p := mkAppN (← instantiateMVars g) (m.discrs ++ m.alts ++ #[r])
  let t ← inferType p
  let some (_, _, rhs) := t.eq? | return none
  return some (rhs, p)
where
  mkAndN' (ts : Array Expr) : Expr := ts.pop.foldr mkAnd ts.back!
  mkProdMany (ps : Array Expr) : MetaM Expr := do
    let mut r := mkConst ``True.intro
    for p in ps.reverse do r := mkApp2 (mkConst `_many) p r
    return r
  unMany (e : Expr) (n : Nat) : MetaM (Array Expr) := do
    let mut e := e; let mut r := #[]
    for _ in [0:n] do r := r.push e.appFn!.appArg!; e := e.appArg!
    return r
theorem ite_eq_cases {α : Sort _} (b : Prop) [Decidable b] (x y z : α) : ((if b then x else y) = z) = (b ∧ x = z ∨ ¬b ∧ y = z) := by
  apply propext; split <;> simp_all
/-- HOL4's `AllCaseEqs()`: a `match` that is equal to something becomes the list of its cases -/
simproc_decl AllCaseEqs (_ = _) := fun e => do
  let some (_, l, r) := e.eq? | return .continue
  let some m ← matchMatcherApp? l.consumeMData | return .continue
  if ← m.discrs.allM fun d => do return (← isConstructorApp? d).isSome then return .continue
  let some (t, p) ← (try caseEq m r catch _ => pure none) | return .continue
  return .visit { expr := t.headBeta, proof? := some p }
initialize inlineFacts : IO.Ref Nat ← IO.mkRef 0
/-- a theorem for the statement `t`: its free names become variables (numbers, or whatever fits), and a decision procedure proves it -/
def inlineFact (t : Term) : TacticM Name := do
  let mut xs : Array Ident := #[]
  let l := {}
  for i in t.raw.topDown do
    if i.isIdent && i.getId.isAtomic && !xs.any (·.getId == i.getId) then
      if (← try resolveGlobalConst i catch _ => pure []).isEmpty && (← find i.getId).isNone then xs := xs.push ⟨i⟩
  let gs ← getGoals
  let try1 (q : Term) : TacticM (Option Name) := do
    let s ← saveState
    try
      let r ← withLCtx l {} do
        let ty ← Term.withoutErrToSorry <| Term.withSynthesize <| Term.elabType q
        let ty ← instantiateMVars ty
        if ty.hasMVar then throwError "open statement"
        let g ← mkFreshExprSyntheticOpaqueMVar ty
        setGoals [g.mvarId!]
        evalTactic (← `(tactic| first | (intros; omega) | grind (verbose := false) | (intros; simp_all; done) | (intros; simp; omega)))
        unless (← getUnsolvedGoals).isEmpty do throwError "open"
        return (ty, ← instantiateMVars g)
      let k ← inlineFacts.get; inlineFacts.set (k + 1)
      let n := `H4I ++ (← getEnv).mainModule ++ Name.mkSimple s!"fact{k}"
      setGoals gs
      let lv := (collectLevelParams {} r.1).params.toList
      addDecl (.thmDecl { name := n, levelParams := lv, type := r.1, value := r.2 })
      return some n
    catch _ => s.restore; return none
  if xs.isEmpty then if let some n ← try1 t then return n
  if !xs.isEmpty then
    if let some n ← try1 (← `(∀ $[$xs:ident]* : Nat, $t)) then return n
    if let some n ← try1 (← `(∀ $[$xs:ident]*, $t)) then return n
  throwError "undecided fact"
def facts (s : TSyntax ``holFacts) : TacticM (Array (Bool × Name)) := do
  let mut r := #[]
  if let `(holFacts| [$fs,*]) := s then
    for f in fs.getElems do
      if let `(hol_fact| $i:ident) := f then if i.getId == `AllCaseEqs then r := (r.push (false, `Hol4.AllCaseEqs)).push (false, `Hol4.ite_eq_cases); continue
      let d : Option (Bool × Term) := match f with | `(hol_fact| DECIDE ($t)) => some (false, t) | `(hol_fact| GSYM DECIDE ($t)) => some (true, t) | `(hol_fact| Once DECIDE ($t)) => some (false, t) | _ => none
      if let some (g, t) := d then
        try r := r.push (g, ← inlineFact t) catch _ => note s!"unknown DECIDE"
        continue
      if let `(hol_fact| oneline $i:ident) := f then
        if let some n ← find i.getId then if let some (.defnInfo _) := (← getEnv).find? n then unless ← isRecursiveDefinition n do
          if let some e ← getUnfoldEqnFor? n (nonRec := true) then r := r.push (false, e); continue
      let (g, i) := match f with | `(hol_fact| GSYM $i:ident) => (true, some i) | `(hol_fact| Once $i:ident) => (false, some i) | `(hol_fact| oneline $i:ident) => (false, some i) | `(hol_fact| Once (GSYM $i:ident)) => (true, some i) | `(hol_fact| $i:ident) => (false, some i) | _ => (false, none)
      if let some i := i then match ← find i.getId with
        | some n =>
          let n ← usedVars n
          r := r.push (g, n)
          if let some n' := (← try appliedSets n catch _ => pure none) then r := r.push (g, n')
          unless g do for h in ← helpers n do unless r.contains (false, h) do r := r.push (false, h)
          -- the same fact for functions that are not written as sets, or for applied sets
          if let some n' := (if (← getEnv).contains (n.appendAfter "'") && (`Hol4Facts).isPrefixOf n then some (n.appendAfter "'") else none) then r := r.push (g, n')
        | none => note s!"unknown {i.getId}"
  return r

def mk (n : Name) : Ident := mkIdent (`_root_ ++ n)
def isThm (n : Name) : TacticM Bool := do return match (← getEnv).find? n with | some (.thmInfo _) => true | some (.axiomInfo _) => true | _ => false

partial def firstConj (b : Expr) : Expr := if b.isAppOfArity ``And 2 then firstConj b.appFn!.appArg! else b
/-- does HOL4 define `n` by clauses (`f [] = …`, `f (x::t) = …`)? Then its simplifier waits for a clause that fits, where `simp [n]` unfolds
every use of a function that is not recursive and leaves a `match`. -/
def clauses (n : Name) : CoreM (Array Name) := do
  let env ← getEnv
  let some (.defnInfo _) := env.find? n | return #[]
  let .str (.str .anonymous t) x := n | return #[]
  let r ← (do
    if ← Meta.isMatcher n then return #[]
    let some es ← getEqnsFor? n | return #[]
    if es.size < 2 then return #[]
    if ← isRecursiveDefinition n then return #[]
    if t == "HOL" then return es
    let some m ← h4 (.mkSimple t) (.mkSimple (x ++ "_def")) | return #[]
    let ok ← forallTelescope ((← getConstInfo m).type) fun _ b => do
      forallTelescope (firstConj b) fun _ b => do
        let some (_, l, _) := b.eq? | return false
        return l.getAppArgs.any fun a => a.isApp && a.getAppFn.isConst || (a.isConst && !a.isSort)
    return if ok then es else #[] : MetaM (Array Name)).run'
  return r
/-- constants that the file doesn't open, by their bare names -/
def outside (p : Term) : TacticM Term := withMainContext do
  unless hol4.v3.get (← getOptions) do return p
  let l ← getLCtx
  -- several theories can have a constant of this name: the one that the goal talks about is meant
  let v5 := hol4.v5.get (← getOptions)
  let here ← if v5 then do
      let mut cs := (← instantiateMVars (← getMainTarget)).getUsedConstants
      for d in l do unless d.isImplementationDetail do cs := cs ++ (← instantiateMVars d.type).getUsedConstants
      pure cs
    else pure #[]
  -- names that the term binds itself, and the fields in `{ s with f := v }`
  let mut own : Array Name := #[]
  if v5 then
    for t in p.raw.topDown do
      let k := t.getKind
      let b? := if k == ``Lean.Parser.Term.forall || k == `«term∃_,_» then some t[1] else if k == ``Lean.Parser.Term.basicFun then some t[0]
        else if k == ``Lean.Parser.Term.matchAlt then some t[1] else if k == ``Lean.Parser.Term.letDecl then some t[0] else if k == ``Lean.Parser.Term.structInstLVal then some t else none
      if let some b := b? then for x in b.topDown do if x.isIdent then own := own.push x.getId
  let r ← p.raw.replaceM fun t => do
    unless t.isIdent && t.getId.isAtomic && (l.findFromUserName? t.getId).isNone do return none
    if own.contains t.getId then return none
    if v5 then
      let cs := (here.filter fun c => (match c, t.getId with | .str _ a, .str _ b => a == b | _, _ => false) && !c.isInternal).toList.eraseDups
      if let [c] := cs then
        -- a field is never meant by its bare name
        let ok := !(← isThm c) && !(← isProjectionFn c)
        if ok then return some (mkIdent (`_root_ ++ c))
    if v5 && (t.getId.toString.front.isUpper) then
      let mut cs : List Name := ← try resolveGlobalConst t catch _ => pure []
      for p in ← names.get do
        let c := p ++ t.getId
        if (← getEnv).contains c && !cs.contains c then cs := cs ++ [c]
      let env ← getEnv
      cs := cs.filter fun c => match env.find? c with | some (.ctorInfo _) => true | some (.defnInfo i) => i.hints.isAbbrev | _ => false
      -- Lean takes the one whose type fits
      if cs.length > 1 && cs.any (fun c => env.isConstructor c) then return some (.ident .none t.getId.toString.toRawSubstring t.getId (cs.map fun c => .decl c []))
    unless (← try resolveGlobalConst t catch _ => pure []).isEmpty do return none
    let some n ← find t.getId | return none
    if hol4.v4.get (← getOptions) && (← isThm n) then
      for p in (← names.get) ++ #[`HOL] do if (← getEnv).contains (p ++ t.getId) && !(← isThm (p ++ t.getId)) then return some (mkIdent (p ++ t.getId))
      return none
    return some (mkIdent n)
  return ⟨r⟩
/-- the functions that are defined together with `n` -/
def together (env : Environment) (n : Name) : Array Name :=
  match Lean.Elab.WF.eqnInfoExt.find? env n with
  | some i => i.declNames
  | none => match Lean.Elab.Structural.eqnInfoExt.find? env n with | some i => i.declNames | none => #[]
initialize simpFormCache : IO.Ref (Std.HashMap (Bool × Name) (Array Name)) ← IO.mkRef {}
/-- The simplifier has already rewritten the goal when it meets the left side of a fact. So it also gets each fact with its left side simplified:
`(ALOOKUP l k).isSome = …` for `IS_SOME (ALOOKUP l k) = …`. -/
def simpForms (g : Bool) (n : Name) : TacticM (Array Name) := do
  unless hol4.v4.get (← getOptions) do return #[]
  if let some r := (← simpFormCache.get)[(g, n)]? then if r.all ((← getEnv).contains ·) then return r
  let some (.thmInfo i) := (← getEnv).find? n | return #[]
  let r ← try limited' 20000 do
      let { ctx, simprocs, .. } ← withMainContext do mkSimpContext (← `(tactic| simp (etaStruct := .none) [-List.append_assoc, -and_imp, -forall_exists_index, hol_ss])) false
      forallTelescope i.type fun xs b => do
        let mut ps : Array (Expr × Expr) := #[(b, mkAppN (.const n (i.levelParams.map .param)) xs)]
        let mut r := #[]
        while !ps.isEmpty do
          let (p, e) := ps.back!; ps := ps.pop
          let p ← instantiateMVars p
          if p.isAppOfArity ``And 2 then
            ps := (ps.push (p.appArg!, mkApp3 (mkConst ``And.right) p.appFn!.appArg! p.appArg! e)).push (p.appFn!.appArg!, mkApp3 (mkConst ``And.left) p.appFn!.appArg! p.appArg! e); continue
          if p.isForall then
            let (ys, _, b) ← forallMetaTelescope p
            if ys.size > 0 then
              let (ty, v) ← forallTelescope p fun ys b => do
                let q := mkAppN e ys
                let some (ty, v) ← one b q ctx simprocs | return (mkConst ``True, mkConst ``True.intro)
                return (← mkForallFVars ys ty, ← mkLambdaFVars ys v)
              let _ := b
              unless ty.isConstOf ``True do r := r.push (← mkForallFVars xs ty, ← mkLambdaFVars xs v)
            continue
          if let some (ty, v) ← one p e ctx simprocs then r := r.push (← mkForallFVars xs ty, ← mkLambdaFVars xs v)
        let mut out := #[]
        for ((ty, v), k) in r.zipIdx do
          let m := `H4L ++ (← getEnv).mainModule ++ n ++ Name.mkSimple s!"{if g then "sym" else "form"}{k}"
          unless (← getEnv).contains m do addDecl (.thmDecl { name := m, levelParams := i.levelParams, type := ty, value := v })
          out := out.push m
        return some out
    catch _ => pure none
  let some r := r | return #[]
  simpFormCache.modify (·.insert (g, n) r)
  return r
where
  limited' {α : Type} (hb : Nat) (t : TacticM α) : TacticM α := withTheReader Core.Context (fun c => { c with initHeartbeats := 0, maxHeartbeats := 0 }) do
    let start ← IO.getNumHeartbeats
    withTheReader Core.Context (fun c => { c with initHeartbeats := start, maxHeartbeats := hb * 1000 }) t
  one (p e : Expr) (ctx : Simp.Context) (procs : Simp.SimprocsArray) : MetaM (Option (Expr × Expr)) := do
    let some (_, l, r) := p.eq? <|> (p.iff?.map fun (a, b) => (mkSort levelZero, a, b)) | return none
    let e ← if p.iff?.isSome then mkAppM ``propext #[e] else pure e
    let (l, r, e) ← if g then pure (r, l, ← mkEqSymm e) else pure (l, r, e)
    let (s, _) ← simp l ctx procs
    let l' ← instantiateMVars s.expr
    if l' == l || !l'.isApp || l' == r || l'.getAppFn.isFVar then return none
    if l'.isAppOf ``Not || l'.isAppOf ``And || l'.isAppOf ``Or || l'.isAppOf ``Exists then return none
    return some (← mkEq l' r, ← mkEqTrans (← mkEqSymm (← s.getProof)) e)
def simpArgs (fs : Array (Bool × Name)) : TacticM (Array (TSyntax ``Lean.Parser.Tactic.simpLemma)) := do
  let mut fs := fs
  -- Lean reads a rule like `(fun x => f x) = f` as `f = f`, and then the whole step fails
  if hol4.v5.get (← getOptions) then
    fs ← fs.filterM fun (_, n) => do
      let some (.thmInfo i) := (← getEnv).find? n | return true
      try forallTelescope i.type fun _ b => do
        match b.eq?, b.iff? with
        | some (_, l, r), _ | _, some (l, r) => return !(← withReducible (isDefEq l r))
        | _, _ => return true
      catch _ => return true
  if hol4.v3.get (← getOptions) then
    for (g, n) in fs do unless g do for m in together (← getEnv) n do unless fs.any (·.2 == m) do fs := fs.push (false, m)
  let mut r := #[]
  for (g, n) in fs do
    let es ← if g then pure #[] else try clauses n catch _ => pure #[]
    if g then r := r.push (← `(Lean.Parser.Tactic.simpLemma| ← $(mk n):ident))
    else if es.isEmpty then r := r.push (← `(Lean.Parser.Tactic.simpLemma| $(mk n):ident))
    else for e in es do r := r.push (← `(Lean.Parser.Tactic.simpLemma| $(mk e):ident))
  for (g, n) in fs do for m in ← simpForms g n do r := r.push (← `(Lean.Parser.Tactic.simpLemma| $(mk m):ident))
  -- Lean's simplifier moves `∃` inwards and would undo these
  if hol4.v3.get (← getOptions) && fs.any fun (_, n) => n == `Hol4Facts.PULL_EXISTS || n == `Hol4Facts.DNF_ss then
    r := #[← `(Lean.Parser.Tactic.simpLemma| $(mk `Hol4Facts.PULL_EXISTS_r):ident)] ++ r
    for n in [``exists_and_left, ``exists_and_right] do r := r.push ⟨← `(Lean.Parser.Tactic.simpErase| - $(mkIdent n):ident)⟩
  return r

/-- the facts and all assumptions -/
def withAsms (a : Array (TSyntax ``Lean.Parser.Tactic.simpLemma)) : Array (TSyntax ``Lean.Parser.Tactic.simpLemma) :=
  a.push ⟨.node .none ``Lean.Parser.Tactic.simpStar #[mkAtom "*"]⟩
initialize inRpt : IO.Ref Bool ← IO.mkRef false
initialize deadline : IO.Ref Nat ← IO.mkRef 0
/-- only in tests: when a step fails, look for another proof -/
initialize search : IO.Ref Bool ← IO.mkRef false
def onTime : TacticM Unit := do let d ← deadline.get; if d > 0 && (← IO.monoMsNow) > d then throwError "out of time"
def attempt (t : TacticM Unit) : TacticM Bool := do
  let s ← saveState
  tryCatchRuntimeEx (do t; return true) (fun _ => do s.restore; return false)
def try' (t : TacticM Unit) : TacticM Unit := discard <| attempt t
def limited (hb : Nat) (t : TacticM Unit) : TacticM Unit := do
  withOptions (fun o => Lean.maxRecDepth.set (Lean.maxHeartbeats.set o hb) 3000) <| withCurrHeartbeats <| withTheReader Core.Context (fun c => { c with maxHeartbeats := hb * 1000 }) t

/-- run on every goal, collect the goals -/
def each (t : TacticM Unit) : TacticM Unit := do
  let mut r := #[]
  for g in ← getGoals do
    unless ← g.isAssigned do setGoals [g]; t; r := r ++ (← getUnsolvedGoals).toArray
  setGoals r.toList

def isAsm (t : Expr) : MetaM Bool := do return (← isProp t) && (← isClass? t).isNone
/-- a fresh name that a script can refer to: HOL4 adds primes -/
partial def prime (n : Name) (l : LocalContext) : Name := if l.findFromUserName? n |>.isSome then prime (n.appendAfter "'") l else n

partial def prime2 (n : Name) (l m : LocalContext) : Name := if (l.findFromUserName? n |>.isSome) || (m.findFromUserName? n |>.isSome) then prime2 (n.appendAfter "'") l m else n
/-- HOL4's name for a new variable of a type -/
def typeName (t : Expr) : MetaM Name := do
  let t ← whnfR t
  if hol4.v4.get (← getOptions) then
    if t.isProp || t.isConstOf ``Bool then return `b
    if t.isAppOf ``BitVec then return `c      -- HOL4's type of words is called `cart`
    if let .const c _ := t.getAppFn then
      if !(c == ``List || c == ``Nat || c == ``Prod || c == ``Option) then return Name.mkSimple ((c.getString!.take 1).toString.toLower)
  match t.getAppFn with
  | .const ``List _ => return `l | .const ``Nat _ => return `n | .const ``Prod _ => return `p | .const ``Option _ => return `o
  | .const c _ => return Name.mkSimple ((c.getString!.take 1).toString)
  | .fvar f => return Name.mkSimple (match (← f.getUserName).toString with | "α" => "a" | "β" => "b" | "γ" => "c" | "δ" => "d" | s => s)
  | _ => return `f

/-- cases on a local variable with HOL4's names -/
def casesVar (g : MVarId) (f : FVarId) : TacticM (List MVarId) := g.withContext do
  let ty ← whnfR (← f.getType)
  -- HOL4 splits a word into `n2w n` and an integer into `&n`, `-&n` and `0`
  if hol4.v5.get (← getOptions) && (ty.isAppOf ``BitVec || ty.isConstOf ``Int) then
    let gs0 ← getGoals
    let s ← saveState
    let n := mkIdent (prime `n (← getLCtx)); let h := mkIdent (← mkFreshUserName `h)
    let x ← Term.exprToSyntax (.fvar f)
    let e := mkIdent `rfl      -- the pattern that puts the value in place of the variable
    setGoals [g]
    if ← attempt (evalTactic (← if ty.isConstOf ``Int
        then `(tactic| rcases $(mk `Hol4Facts.more_int_cases):ident $x with ⟨$n:ident, $e:ident, $h:ident⟩ | ⟨$n:ident, $e:ident, $h:ident⟩ | $e:ident)
        else `(tactic| rcases $(mk `Hol4Facts.more_word_cases):ident $x with ⟨$n:ident, $e:ident, $h:ident⟩))) then
      let r ← getUnsolvedGoals; setGoals gs0; return r
    s.restore; setGoals gs0
  let l0 ← getLCtx
  let gs ← g.cases f
  let mut r := []
  for c in gs do
    let mut g := c.mvarId
    let k := c.fields.size
    let v4 := hol4.v4.get (← getOptions)
    -- names of this constructor's fields so far: HOL4 writes `n`, `n0`, `n1` for fields of one type
    let mut seen : List Name := []
    for i in [0:k] do
      if let .fvar x := c.fields[i]! then
        let (g', n?) ← g.withContext do
          unless (← getLCtx).contains x do return (g, none)
          if ← isProp (← x.getType) then return (g, none)
          let n ← match ty.getAppFn.constName? with
            | some ``List => pure (if i == 0 then `h else `t)
            | some ``Option => pure `x
            | some ``Prod => pure (if i == 0 then `q else `r)
            | some ``Nat => pure `n
            | _ => typeName (← x.getType)
          let n := if v4 && seen.contains n then (((List.range k).map fun j => n.appendAfter (toString j)).find? (!seen.contains ·)).getD n else n
          return (← g.rename x (prime2 n l0 (← getLCtx)), some n)
        g := g'
        if let some n := n? then seen := n :: seen
    r := g :: r
  return r.reverse

/-- take conjunctions and existentials in the assumptions apart; close the goal on `False` -/
partial def strip : TacticM Unit := do
  onTime
  let g ← getMainGoal
  let r ← g.withContext do
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let t ← whnfR (← instantiateMVars d.type)
      if t.isAppOfArity ``And 2 || t.isAppOfArity ``Exists 2 then
        let nm := if t.isAppOfArity ``Exists 2 then (match t.appArg! with | .lam n .. => n | _ => `x) else `h
        let gs ← g.cases d.fvarId
        let some s := gs[0]? | return none
        let mut g := s.mvarId
        if t.isAppOfArity ``Exists 2 then if let .fvar x := s.fields[0]! then g ← g.withContext do g.rename x (prime nm.eraseMacroScopes (← getLCtx))
        return some g
      if t.isConstOf ``False then g.assign (← mkFalseElim (← g.getType) d.toExpr); return none
    return some g
  match r with
  | none => replaceMainGoal []
  | some g' => if g' != g then replaceMainGoal [g']; strip

def substAll : TacticM Unit := try' do evalTactic (← `(tactic| subst_vars))
def lastFVar (g : MVarId) : TacticM FVarId := g.withContext do
  let mut r := none
  for d in ← getLCtx do unless d.isImplementationDetail do r := some d.fvarId
  match r with | some f => return f | none => throwError "no assumption"
def arith : TacticM Unit := do
  try' <| limited 40000 do evalTactic (← `(tactic| omega)); done
  if hol4.v5.get (← getOptions) then unless (← getUnsolvedGoals).isEmpty do
    let t0 ← withMainContext do instantiateMVars (← getMainTarget)
    let used := t0.getUsedConstants
    -- a word has at least one bit
    if used.contains `HOL.dimindex then
      let ds := (t0.find? fun e => e.isAppOfArity `HOL.dimindex 1 && !e.hasLooseBVars)
      if let some d := ds then try' <| limited 40000 do
        withMainContext do
          let g ← (← getMainGoal).assert (← mkFreshUserName `h) (← mkAppM ``LT.lt #[mkNatLit 0, d]) (← mkAppM ``of_eq_true #[← mkAppM `Hol4Facts.more_dimindex_pos #[d.appArg!]])
          replaceMainGoal [(← g.intro1P).2]
        evalTactic (← `(tactic| (intros; omega))); done
    if (← getUnsolvedGoals).isEmpty then return
    if used.any (#[`HOL.MAX, `HOL.MIN, `HOL.EVEN, `HOL.ODD].contains ·) then
      try' <| limited 40000 do evalTactic (← `(tactic| (simp only [$(mk `HOL.MAX):ident, $(mk `HOL.MIN):ident, $(mk `Hol4Facts.more_even_iff):ident, $(mk `Hol4Facts.more_odd_iff):ident] at *; omega))); done

def dropTrue : TacticM Unit := pure ()

/-- cases for every new assumption `a ∨ b`: HOL4's `strip_tac` makes them -/
partial def stripOr (old : Array FVarId) : TacticM Unit := do
  onTime
  let g ← getMainGoal
  let r ← g.withContext do
    for d in ← getLCtx do
      if d.isImplementationDetail || old.contains d.fvarId then continue
      if (← whnfR (← instantiateMVars d.type)).isAppOfArity ``Or 2 then
        return some ((← g.cases d.fvarId).toList.map (·.mvarId))
    return none
  if let some gs := r then replaceMainGoal gs; each do strip; each (stripOr old)

/-- `simp_all` can use an assumption `∀ x, A → B` to rewrite that same assumption to `True`, and then it is gone. Put such an assumption back, simplified with the others. -/
def keepRules (a : Array (TSyntax ``Lean.Parser.Tactic.simpLemma)) (t : TacticM Unit) : TacticM Unit := do
  unless hol4.v3.get (← getOptions) do return ← t
  let mut g ← getMainGoal
  let mut ns : Array (Name × Name) := #[]
  for d in ← g.withContext getLCtx do
    unless d.isImplementationDetail do
      let ty ← instantiateMVars d.type
      if ← (if ty.isForall then g.withContext (isAsm ty) else pure false) then
        let n ← mkFreshUserName `keep
        let (_, g') ← g.withContext do (← g.assert n (← mkAppM ``PLift #[ty]) (← mkAppM ``PLift.up #[.fvar d.fvarId])).intro1P
        ns := ns.push (d.userName, n); g := g'
  if ns.isEmpty then return ← t
  replaceMainGoal [g]
  t
  each do
    for (h, n) in ns do
      let g ← getMainGoal
      let g ← g.withContext do
        let l ← getLCtx
        let some k := l.findFromUserName? n | return g
        let g ← if (l.findFromUserName? h).isSome then pure g else do
          let ty ← instantiateMVars k.type
          let (f, g) ← (← g.assert h ty.appArg! (← mkAppM ``PLift.down #[k.toExpr])).intro1P
          setGoals [g]
          try' <| limited 100000 <| withMainContext do
            let r ← mkSimpContext (← `(tactic| simp (etaStruct := .none) [-List.append_assoc, -and_imp, -forall_exists_index, *, hol_ss, $a,*])) false
            let (r, _) ← simpGoal g (r.ctx.setSimpTheorems (r.ctx.simpTheorems.eraseTheorem (.fvar f))) r.simprocs (simplifyTarget := false) (fvarIdsToSimp := #[f])
            match r with | none => setGoals [] | some (_, g) => setGoals [g]
          if (← getUnsolvedGoals).isEmpty then return none
          try' <| limited 100000 do evalTactic (← `(tactic| simp (etaStruct := .none) [-List.append_assoc, -and_imp, -forall_exists_index, *, hol_ss, $a,*]))
          let g :: _ ← getUnsolvedGoals | return none
          pure g
        g.withContext do
          let some k := (← getLCtx).findFromUserName? n | return g
          return some (← g.tryClear k.fvarId)
      match g with | none => setGoals []; return | some g => setGoals [g]
/-- the number of assumptions `a ∨ b` -/
def ors : TacticM Nat := withMainContext do
  let mut k := 0
  for d in ← getLCtx do unless d.isImplementationDetail do if (← whnfR (← instantiateMVars d.type)).isAppOfArity ``Or 2 then k := k + 1
  return k
/-- HOL4's `fs`: simplify the assumptions with each other and the goal -/
partial def fsCore (fs : Array (Bool × Name)) (sub : Bool) (n : Nat := 4) : TacticM Unit := do
  let a ← simpArgs fs
  each do
    strip
    unless (← getUnsolvedGoals).isEmpty do
      each <| keepRules a do try' <| limited 200000 do evalTactic (← `(tactic| simp_all (etaStruct := .none) [-List.append_assoc, -and_imp, -forall_exists_index, hol_ss, $a,*]))
      each do
        if ← attempt (evalTactic (← `(tactic| simp (etaStruct := .none) only [hol_arith]))) then each do
          try' <| limited 200000 do evalTactic (← `(tactic| simp_all (etaStruct := .none) [-List.append_assoc, -and_imp, -forall_exists_index, hol_ss, $a,*]))
      each do
        strip
        each do
          if sub then
            let g := (← getUnsolvedGoals)
            substAll
            if hol4.v3.get (← getOptions) then unless (← getUnsolvedGoals) == g do each do
              try' <| limited 200000 do evalTactic (← `(tactic| simp_all (etaStruct := .none) [-List.append_assoc, -and_imp, -forall_exists_index, hol_ss, $a,*]))
          each arith
        -- the cases of a `match` become goals of their own
        let all := fs.any (·.2 == `Hol4.AllCaseEqs)
        if n > 0 && (all || hol4.v5.get (← getOptions)) then each do
          -- HOL4 makes cases from every `a ∨ b` among the assumptions; more than four of them would take too long here
          unless all do if (← ors) == 0 || (← ors) > 4 then return
          let g ← getMainGoal; stripOr #[]
          unless (← getUnsolvedGoals) == [g] do each (fsCore fs sub (if all then n - 1 else min (n - 1) 1))

def strip1 : TacticM Unit := do
  let g ← getMainGoal
  g.withContext do
    let t ← whnfR (← instantiateMVars (← g.getType))
    if t.isForall then
      let old := (← getLCtx).getFVarIds
      let nm ← if ← isProp t.bindingDomain! then mkFreshUserName `h else pure (prime t.bindingName!.eraseMacroScopes (← getLCtx))
      let (_, g) ← g.intro nm; replaceMainGoal [g]; strip; each (stripOr old)
    else if t.isAppOfArity ``And 2 then evalTactic (← `(tactic| constructor))
    else if t.isAppOfArity ``Not 1 then let (_, g) ← g.intro (← mkFreshUserName `h); replaceMainGoal [g]; strip
    else throwError "strip_tac"
partial def stripGoal : TacticM Unit := do
  onTime
  if (← getUnsolvedGoals).isEmpty then return
  if ← withMainContext do return (← whnfR (← instantiateMVars (← (← getMainGoal).getType))).isForall then strip1; each stripGoal

def splitGoal : TacticM Unit := do evalTactic (← `(tactic| split))
partial def splitAll (hyps : Bool) (n : Nat := 6) : TacticM Unit := do
  onTime
  if n == 0 then return
  let ok ← attempt splitGoal
  let ok ← if ok || !hyps then pure ok else attempt do evalTactic (← `(tactic| split at *))
  if ok then each do
    try' do evalTactic (← `(tactic| simp_all (etaStruct := .none) only []))
    each (splitAll hyps (n - 1))

/-- HOL4's `rw` makes cases only from `if`, not from `case`, and also where the goal still has its hypotheses in front -/
partial def splitIfs (n : Nat := 8) : TacticM Unit := do
  onTime
  if n == 0 || (← getUnsolvedGoals).isEmpty then return
  let c? ← withMainContext do
    let t ← instantiateMVars (← getMainTarget)
    return (t.find? fun e => (e.isAppOf ``ite || e.isAppOf ``dite) && e.getAppNumArgs ≥ 2 && !(e.getArg! 1).hasLooseBVars && !((e.getArg! 1).find? fun x => (x.isAppOf ``ite || x.isAppOf ``dite)).isSome).map (·.getArg! 1)
  let some c := c? | return
  let ok ← attempt do
    let (h, g) ← (← (← getMainGoal).assert (← mkFreshUserName `h) (mkOr c (mkNot c)) (mkApp (mkConst ``Classical.em) c)).intro1P
    let gs ← g.cases h #[]
    setGoals (gs.toList.map (·.mvarId))
  if ok then each do
    try' do evalTactic (← `(tactic| simp (etaStruct := .none) only [*, if_true, if_false, ite_true, ite_false, dite_true, dite_false, not_true_eq_false, not_false_eq_true]))
    each (splitIfs (n - 1))

/-- use the equation `h` in the goal and in all other assumptions, and keep it -/
def rwOthers (h : FVarId) : TacticM Unit := try' do
  let g ← getMainGoal
  g.withContext do
    let hs ← Term.exprToSyntax (.fvar h)
    let r ← mkSimpContext (← `(tactic| simp (etaStruct := .none) only [$hs:term])) false
    let mut os := #[]
    for d in ← getLCtx do if !d.isImplementationDetail && d.fvarId != h then if ← isProp d.type then os := os.push d.fvarId
    let (r, _) ← simpGoal g r.ctx r.simprocs (fvarIdsToSimp := os)
    match r with | none => replaceMainGoal [] | some (_, g) => replaceMainGoal [g]
/-- the number of components of a tuple type -/
partial def tupleSize (t : Expr) : MetaM Nat := do
  let t ← whnfR t
  if t.isAppOfArity ``Prod 2 then return 1 + (← tupleSize t.appArg!) else return 1
def takeApart (d : Expr) (ns : Array Name) : TacticM Unit := do
  let l ← getLCtx
  let k ← tupleSize (← inferType d)
  let k := if ns.size ≥ 2 then min k ns.size else k
  let mut l' := #[]
  for i in [0:k] do
    let mut n := prime ((ns[i]?).getD (if i == 0 then `x else `y)).eraseMacroScopes l
    while l'.contains n do n := n.appendAfter "'"
    l' := l'.push n
  let ids := l'.map mkIdent
  let ds ← Term.exprToSyntax d
  let ps ← ids.mapM fun i => `(Lean.Parser.Tactic.rcasesPatLo| $i:ident)
  evalTactic (← `(tactic| rcases $(mkIdent `heq):ident : $ds:term with ⟨$ps,*⟩))
  let g ← getMainGoal
  let some f := (← g.withContext getLCtx).findFromUserName? `heq | return
  rwOthers f.fvarId
/-- the `let (x, y) = e in …` that HOL4's `pairarg_tac` looks for -/
def pairarg : TacticM Unit := do
  let g ← getMainGoal
  g.withContext do
    let mut es := #[← instantiateMVars (← g.getType)]
    for d in ← getLCtx do unless d.isImplementationDetail do es := es.push (← instantiateMVars d.type)
    let l0 ← getLCtx
    for e in es do
      let r ← IO.mkRef (none : Option (Expr × Array Name))
      discard <| Meta.transform e (post := fun x => do
        if (← r.get).isSome then return .done x
        if let some i := (← getMatcherInfo? (x.getAppFn.constName?.getD .anonymous)) then
          let as := x.getAppArgs
          if i.numDiscrs == 1 && i.numAlts == 1 && as.size ≥ i.arity then
            let d := as[i.getFirstDiscrPos]!
            unless d.hasLooseBVars || d.hasFVar && false do
              if (← whnfR (← inferType d)).isAppOf ``Prod && !d.isAppOf ``Prod.mk && fvarsSubset d l0 then
                r.set (some (d, lams as[i.getFirstAltPos]!))
        return .continue)
      if let some (d, as') := ← r.get then
        takeApart d as'
        return
    -- Lean's simplifier writes such a `let` with projections
    for e in es do
      let r ← IO.mkRef (none : Option Expr)
      discard <| Meta.transform e (post := fun x => do
        if (← r.get).isSome then return .done x
        let d? := if x.isAppOfArity ``Prod.fst 3 || x.isAppOfArity ``Prod.snd 3 then some x.appArg! else match x with | .proj ``Prod _ d => some d | _ => none
        if let some d := d? then if d.isApp && !d.hasLooseBVars && fvarsSubset d l0 && !d.isAppOf ``Prod.mk then r.set (some d)
        return .continue)
      if let some d := ← r.get then
        takeApart d #[]
        return
    throwError "pairarg_tac"
where
  lams : Expr → Array Name | .lam a _ b _ => #[a] ++ lams b | _ => #[]
  fvarsSubset (e : Expr) (l : LocalContext) : Bool := (collectFVars {} e).fvarIds.all l.contains

/-- instantiate the first hypothesis of `p : A → B` (or `A ∧ A' → B`) with an assumption -/
partial def resolve1 (p : Expr) (h : LocalDecl) : MetaM (Option Expr) := do
  let t ← whnfR (← instantiateMVars (← inferType p))
  let .forallE _ d b _ := t | return none
  -- an instance argument can be unused, so it can look like a hypothesis
  if b.hasLooseBVars || (← isClass? d).isSome || !(← isProp d) then
    let m ← mkFreshExprMVar d
    if (← isClass? d).isSome then
      let some i ← (if d.hasExprMVar then pure none else try synthInstance? d catch _ => pure none) | resolve1 (Expr.app p m) h
      resolve1 (Expr.app p i) h
    else resolve1 (Expr.app p m) h
  else
    let d ← whnfR d
    if ← isDefEq d h.type then return some (Expr.app p h.toExpr)
    if d.isAppOfArity ``And 2 then
      let a := d.appFn!.appArg!; let c := d.appArg!
      let q ← withLocalDeclD `x a fun x => withLocalDeclD `y c fun y => do mkLambdaFVars #[x, y] (Expr.app p (← mkAppM ``And.intro #[x, y]))
      return ← resolve1' q h
    return none
where resolve1' (q : Expr) (h : LocalDecl) : MetaM (Option Expr) := do
  let .lam _ d _ _ := q | return none
  if ← isDefEq d h.type then return some (Expr.app q h.toExpr).headBeta
  if d.isAppOfArity ``And 2 then return none
  return none

def closeMVars (e : Expr) : MetaM Expr := do
  for m in ← getMVars e do
    let t ← instantiateMVars (← m.getType)
    if (← isClass? t).isSome then if let some i ← (try synthInstance? t catch _ => pure none) then m.assign i
  let e ← instantiateMVars e
  -- a variable that the result doesn't mention may have any value
  let ms ← getMVars (← instantiateMVars (← inferType e))
  for m in ← getMVars e do unless ms.contains m do
    let t ← instantiateMVars (← m.getType)
    if t.isSort then unless t.isProp do m.assign (mkConst ``Unit)
    else unless t.hasExprMVar || (← isProp t) do
      if let some i ← (try synthInstance? (← mkAppM ``Nonempty #[t]) catch _ => pure none) then m.assign (← mkAppM ``Classical.choice #[i])
  for m in ← getMVars (← instantiateMVars e) do
    let t ← instantiateMVars (← m.getType)
    if (← isClass? t).isSome then if let some i ← (try synthInstance? t catch _ => pure none) then m.assign i
  let r ← abstractMVars (← instantiateMVars e)
  return r.expr

/-- all ways to give the hypotheses of `p` by assumptions -/
partial def resolveAll (p : Expr) (n : Nat := 4) : MetaM (Array Expr) := do
  let mut out := #[]
  if n == 0 then return #[]
  for d in ← getLCtx do
    let dl ← deadline.get; if dl > 0 && (← IO.monoMsNow) > dl then throwError "out of time"
    if d.isImplementationDetail then continue
    unless ← isAsm d.type do continue
    let s ← Meta.saveState
    if let some q ← (try resolve1 p d catch _ => pure none) then
      let t ← whnfR (← instantiateMVars (← inferType q))
      let more ← if t.isForall && !t.bindingBody!.hasLooseBVars then isProp t.bindingDomain! else pure false
      if more then out := out ++ (← resolveAll q (n - 1)) else out := out.push (← closeMVars q)
    s.restore
    if out.size > 6 then break
  return out

/-- the parts of a conjunction as new goals -/
partial def openConj (m : Expr) : MetaM (Array Expr) := do
  let t ← whnfR (← instantiateMVars (← inferType m))
  if t.isAppOfArity ``And 2 then
    let a ← mkFreshExprMVar t.appFn!.appArg!; let b ← mkFreshExprMVar t.appArg!
    m.mvarId!.assign (← mkAppM ``And.intro #[a, b])
    return (← openConj a) ++ (← openConj b)
  return #[m]

/-- When not all hypotheses of `p` are assumptions: use the ones that are, and keep the others as hypotheses of the result,
as HOL4 does. The result must have no open variables. -/
def resolvePart (p : Expr) : MetaM (Array Expr) := do
  let n := (← forallMetaTelescope (← inferType p)).1.size
  let mut out := #[]
  let asms ← (← getLCtx).decls.toArray.filterMapM fun d? => do
    let some d := d? | return none
    if d.isImplementationDetail || !(← isAsm d.type) then return none
    return some d
  let find1 (m : Expr) : MetaM Bool := do
    let t ← instantiateMVars (← inferType m)
    if t.getAppFn.isMVar then return false
    for d in asms do
      if ← isDefEq t d.type then m.mvarId!.assign d.toExpr; return true
    return false
  for i in [0:n * 4] do
    let s ← Meta.saveState
    let (ms, _, _) ← forallMetaTelescope (← inferType p)
    let mut ls := #[]
    for m in ms do if ← isAsm (← inferType m) then ls := ls ++ (← openConj m)
    if h : i < ls.size then
      if ls.size > 1 && (← instantiateMVars (← inferType ls[i])).hasExprMVar && (← find1 ls[i]) then
        let mut rest := #[]
        for m in ls do unless (← m.mvarId!.isAssigned) || (← find1 m) do rest := rest.push m
        let ok ← rest.allM fun m => return !(← instantiateMVars (← inferType m)).hasExprMVar
        if ok && !rest.isEmpty then
          let q ← closeMVars (← mkLambdaFVars rest (← instantiateMVars (mkAppN p ms)))
          unless (← inferType q).hasExprMVar do unless ← out.anyM (fun o => return (← inferType o) == (← inferType q)) do out := out.push q
      s.restore
    else s.restore; break
  return out

def thmExpr (n : Name) : TacticM Expr := do mkConstWithFreshMVarLevels n

/-- `IN x s` and `x ∈ s` are both `s x` -/
def member (t : Expr) : Expr :=
  if t.isAppOfArity `HOL.IN 3 then (mkApp (t.getArg! 2) (t.getArg! 1)).headBeta
  else if t.isAppOfArity ``Membership.mem 5 && (t.getArg! 1).isAppOf `HOL.set then (mkApp (t.getArg! 3) (t.getArg! 4)).headBeta
  else t
def assertAll (ps : Array Expr) (toGoal : Bool) : TacticM Unit := do
  let mut g ← getMainGoal
  for p in ps do
    let t ← g.withContext do instantiateMVars (← inferType p)
    -- HOL4 closes the goal when the new assumption is the goal
    if !toGoal then if ← g.withContext do withReducible (isDefEq (member t) (member (← instantiateMVars (← g.getType)))) then g.assign p; replaceMainGoal []; return
    g ← g.assert (← mkFreshUserName `h) t p
    unless toGoal do
      let (h, g') ← g.introNP 1
      g := g'
      -- HOL4 also takes `c` from `∀ b, c ∧ Q b`
      let all ← g.withContext do if t.isForall then return !(← isProp t.bindingDomain!) else return false
      if all then
        replaceMainGoal [g]
        try' do g.withContext do
          let r ← mkSimpContext (← `(tactic| simp (etaStruct := .none) only [forall_and, forall_const])) false
          let (r, _) ← simpGoal g r.ctx r.simprocs (fvarIdsToSimp := h) (simplifyTarget := false)
          if let some (_, g) := r then replaceMainGoal [g]
        g ← getMainGoal
  replaceMainGoal [g]
  unless toGoal do strip

/-- the parts of a theorem `A ∧ B`, also below quantifiers: each of them can be the rule -/
partial def rules (e : Expr) : MetaM (Array Expr) := do
  unless hol4.v2.get (← getOptions) do return #[e]
  let t ← whnfR (← instantiateMVars (← inferType e))
  if t.isAppOfArity ``And 2 then return (← rules (.proj ``And 0 e)) ++ (← rules (.proj ``And 1 e))
  unless t.isForall do return #[e]
  forallTelescope t fun xs b => do
    unless (← whnfR b).isAppOfArity ``And 2 do return #[e]
    (← rules (mkAppN e xs)).mapM (mkLambdaFVars xs ·)
def impRes (n : Name) : TacticM Unit := withMainContext do
  let rs ← rules (← thmExpr n)
  let mut ps := #[]
  for r in rs do ps := ps ++ (← resolveAll r)
  if ps.isEmpty then for r in rs do ps := ps ++ (← resolvePart r)
  assertAll ps false

/-- the assumptions, the newest first; the oldest first in `last_x_assum`, `rev_drule` and `rev_dxrule` -/
initialize oldest : IO.Ref Bool ← IO.mkRef false
def asmList (l : LocalContext) : TacticM (List LocalDecl) := do
  let ds := l.decls.toList.reduceOption
  return if ← oldest.get then ds else ds.reverse
def fromOldest (t : TacticM α) : TacticM α := do
  oldest.set true
  try t finally oldest.set false
def druleThm (n : Name) (remove : Bool := false) : TacticM Unit := withMainContext do
  for p in ← rules (← thmExpr n) do
   for d in ← asmList (← getLCtx) do
    if d.isImplementationDetail then continue
    unless ← isAsm d.type do continue
    let s ← Meta.saveState
    if let some q ← (try resolve1 p d catch _ => pure none) then
      assertAll #[← closeMVars q] true
      if remove then replaceMainGoal [← (← getMainGoal).tryClear d.fvarId]
      return
    s.restore
  throwError "drule {n}"

/-- whether `grind` accepts a fact: the test is the same each time -/
initialize grindOk : IO.Ref (Std.HashMap Name Bool) ← IO.mkRef {}
/-- the facts that `grind` can use -/
def grindArgs (fs : Array (Bool × Name)) : TacticM (Array (TSyntax ``Lean.Parser.Tactic.grindParam)) := do
  let known ← grindOk.get
  let mut ps := #[]
  for (_, n) in fs do
    if n == `Hol4.AllCaseEqs then continue
    if let some ok := known[n]? then
      if ok then ps := ps.push (← `(Lean.Parser.Tactic.grindParam| $(mk n):ident))
      continue
    let p ← `(Lean.Parser.Tactic.grindParam| $(mk n):ident)
    let s ← saveState
    let ok ← attempt do
      let g ← mkFreshExprMVar (mkConst ``True); setGoals [g.mvarId!]
      evalTactic (← `(tactic| grind (verbose := false) [$p]))
    s.restore
    -- a refusal can also be a timeout, so only `true` is kept
    if ok then grindOk.modify (·.insert n ok)
    if ok then ps := ps.push p
  return ps
/-- what is left when HOL4's step does not fit: search with the facts of the step -/
def finish (fs : Array (Bool × Name)) : TacticM Unit := do
  onTime
  if ← inRpt.get then
    limited 50000 do evalTactic (← `(tactic| (intros; simp_all (etaStruct := .none) [-List.append_assoc, -and_imp, -forall_exists_index, hol_ss]; done)))
    return
  let ps ← grindArgs fs
  limited 200000 do evalTactic (← `(tactic| (intros; first | (simp_all (etaStruct := .none) [-List.append_assoc, -and_imp, -forall_exists_index, hol_ss, $(← simpArgs fs),*]; done) | grind (verbose := false) (splits := 12) [$ps,*] | (simp (etaStruct := .none) only [Hol4Facts.forall_or2, Hol4Facts.forall_or1, Hol4Facts.forall_or3, or_imp, forall_and, and_imp, forall_eq] at *; grind (verbose := false) (splits := 12) [$ps,*]))))
  done

def failAt (s : String) : TacticM Unit := do
  note s!"goal at {s}: {(← (← getMainGoal).withContext do ppGoal (← getMainGoal)).pretty.take 1500}"

/-- the facts named so far in this proof -/
initialize used : IO.Ref (Array (Bool × Name)) ← IO.mkRef #[]
def use (fs : Array (Bool × Name)) : TacticM Unit := used.modify fun u => fs.foldl (fun u f => if u.contains f then u else u.push f) u

/-- Keep the steps that work: with `keepGoing`, a goal at which a step fails stays open (`sorry`, written down in `openGoals`)
and the proof goes on with the other goals. Inside `TRY`, `rpt` and other attempts a failure stays a failure. -/
initialize keepGoing : IO.Ref Bool ← IO.mkRef false
initialize openGoals : IO.Ref (Array String) ← IO.mkRef #[]
initialize goodSteps : IO.Ref (Array Nat) ← IO.mkRef #[]
def strictly {α : Type} (t : TacticM α) : TacticM α := do
  let k ← keepGoing.get; keepGoing.set false
  try t finally keepGoing.set k
def parts0 : Array Name := #[`Hol4.hrecT, `Hol4.thenT, `Hol4.then1T, `Hol4.thenLT, `Hol4.byT, ``Lean.Parser.Tactic.paren, ``Lean.Parser.Tactic.tacticSeq, ``Lean.Parser.Tactic.tacticSeq1Indented, `null]
initialize lastStep : IO.Ref Nat ← IO.mkRef 0
initialize stepLog : IO.Ref (Array String) ← IO.mkRef #[]
def slog (t : Syntax) (r : String) (e : String := "") : TacticM Unit := do
  if !parts0.contains t.getKind || t.getKind == `Hol4.byT then
    let now ← IO.monoMsNow; let ms := now - (← lastStep.get); lastStep.set now
    stepLog.modify (·.push s!"{ms}ms {((t.reprint.getD "").replace "\n" " ").take 200}\t{r}\t{((e.replace "\n" "⏎").replace "\t" " ").take 700}")
def searchAllowed : TacticM Unit := do unless ← search.get do throwError "no search"
def leaveOpen (at_ : String) (e : Exception) : TacticM Unit := do
  unless ← keepGoing.get do throw e
  let g ← getMainGoal
  let t ← g.withContext do return (← ppGoal g).pretty
  openGoals.modify (·.push s!"{at_} ## {t}")
  admitGoal g; replaceMainGoal []
def parts : Array Name := parts0
def partsOld : Array Name := #[`Hol4.thenT, `Hol4.then1T, `Hol4.thenLT, `Hol4.byT, ``Lean.Parser.Tactic.paren, ``Lean.Parser.Tactic.tacticSeq, ``Lean.Parser.Tactic.tacticSeq1Indented, `null]
/-- the single steps of a script -/
partial def leaves (t : Syntax) : Array Syntax :=
  if parts.contains t.getKind then
    if t.getKind == `Hol4.hrecT then leaves t[2] else if t.getKind == `Hol4.byT then #[t[0]] ++ leaves t[3] else t.getArgs.foldl (fun a x => if x.isAtom || x.isMissing || x.getArgs.isEmpty then a else a ++ leaves x) #[]
  else #[t]
def good (t : Syntax) : TacticM Unit := do
  if let some p := t.getPos? then goodSteps.modify fun a => if a.contains p.byteIdx then a else a.push p.byteIdx
/-- the script names a constant that this file doesn't open: put its full name -/
def openName (t : Syntax) (e : Exception) : TacticM (Option Syntax) := do
  -- writing out the report of a failed `grind` can take minutes, and it never names an unknown constant
  if (`Lean.Parser.Tactic).isPrefixOf e.getRef.getKind || (`Hol4).isPrefixOf e.getRef.getKind then return none
  let m ← e.toMessageData.toString
  let ["Unknown identifier ", n, _] := (m.splitOn "`").take 3 | return none
  let some f ← find n.toName | return none
  if f == n.toName || f.toString.endsWith "_def" then return none
  return some (← t.replaceM fun x => return if x.isIdent && x.getId == n.toName then some (mkIdent f).raw else none)
partial def evalNamed (t : Syntax) (n : Nat := 5) : TacticM Unit := do
  let s ← saveState
  tryCatchRuntimeEx (evalTactic t) fun e => do
    if n == 0 then throw e
    s.restore
    match ← openName t e with | some t => evalNamed t (n - 1) | none => throw e
def step (t : Syntax) : TacticM Unit := do
  try onTime catch e => slog t "TIME"; leaveOpen "out of time" e; return
  let s ← saveState
  tryCatchRuntimeEx (do (if parts.contains t.getKind then evalTactic t else evalNamed t); if !parts.contains t.getKind || t.getKind == `Hol4.byT then good t; slog t "ok") fun e => do
    unless (← keepGoing.get) || (← search.get) do throw e
    let em ← e.toMessageData.toString
    s.restore
    let txt := ((t.reprint.getD "").replace "\n" " ").trimAscii.toString
    tryCatchRuntimeEx (do searchAllowed; finish (← used.get); note s!"search {txt}"; slog t "search" em) fun _ => do
      s.restore; failAt txt; slog t "FAIL" (em ++ " ## " ++ (← (← getMainGoal).withContext do ppGoal (← getMainGoal)).pretty); leaveOpen txt e

scoped syntax:1 (name := thenT) tactic:1 ppDedent(ppLine) " \\\\ " tactic:2 : tactic
scoped syntax:1 (name := then1T) tactic:1 ppDedent(ppLine) " >- " tactic:2 : tactic
scoped syntax:2 (name := byT) "hol_have " term " by_ " tactic:2 : tactic
scoped syntax:max "rpt " tactic:max : tactic
scoped syntax:max "TRY " tactic:max : tactic
scoped syntax:max "reverse " tactic:max : tactic
scoped syntax:1 (name := thenLT) tactic:1 ppDedent(ppLine) " >| " "[" tactic,* "]" : tactic
scoped syntax:max (name := hrecT) "hrec " num tactic:max : tactic
def showGoal (g : MVarId) : MetaM String := g.withContext do
  let mut ns := #[]; let mut hs := 0
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    if ← isProp d.type then hs := hs + 1 else unless d.type.isSort do ns := ns.push d.userName.eraseMacroScopes.toString
  return s!"{" ".intercalate (ns.qsort (· < ·)).toList} ## {hs} ## {((← ppGoal g).pretty.take 1500).toString}"
initialize goalPaths : IO.Ref (Std.HashMap MVarId String) ← IO.mkRef {}
@[tactic hrecT] def evalHrec : Tactic := fun s => do
  let o := (← openGoals.get).size; let k := s[1].reprint.get!.trimAscii.toString
  let p := ((← goalPaths.get)[← getMainGoal]?).getD ("/" ++ k)
  step s[2]
  let gs ← getUnsolvedGoals
  for (g, i) in gs.zipIdx do goalPaths.modify (·.insert g s!"{p}.{i}")
  let l ← gs.mapM fun g => showGoal g
  let f := if (← openGoals.get).size > o then "F" else ""
  stepLog.modify (·.push (("@" ++ k ++ s!"\t{p}\t{gs.length}{f}\t" ++ "\t".intercalate (l.map fun x => (x.replace "\n" "⏎").replace "\t" " "))))
@[tactic thenLT] def evalThenL : Tactic := fun s => do
  step s[0]
  let ts := s[3].getSepArgs; let gs ← getUnsolvedGoals
  if ts.size != gs.length then throwError "THENL"
  let mut r := []
  for (g, t) in gs.zip ts.toList do setGoals [g]; step t; r := r ++ (← getUnsolvedGoals)
  setGoals r
@[tactic thenT] def evalThen : Tactic := fun s => do step s[0]; each (step s[2])
@[tactic then1T] def evalThen1 : Tactic := fun s => do
  step s[0]
  match ← getUnsolvedGoals with
  | [] => return
  | g :: gs =>
    let u ← used.get
    setGoals [g]; step s[2]
    unless (← getUnsolvedGoals).isEmpty do
      each do let st ← saveState; tryCatchRuntimeEx (finish (← used.get)) fun e => do st.restore; failAt "end of >-"; leaveOpen "end of >-" e
    used.set u  -- what one branch used is not worth trying in the next
    setGoals gs
/-- inside `rpt` a step that doesn't fit is not worth a long search: HOL4 stops there -/
def repeated (t : TacticM Unit) : TacticM Unit := do
  let k ← inRpt.get; inRpt.set true
  -- `finally`, because a `catch` doesn't see a timeout, and the flag would stay set for the rest of the file
  try t finally inRpt.set k
partial def rptE (t : Syntax) (n : Nat) : TacticM Unit := do
  onTime
  if n == 0 || (← getUnsolvedGoals).isEmpty then return
  let g ← getMainGoal
  if ← attempt (repeated (strictly (evalTactic t))) then
    unless (← getUnsolvedGoals) == [g] do each (rptE t (n - 1))
elab_rules : tactic
  | `(tactic| rpt $t) => rptE t 40
  | `(tactic| TRY $t) => try' (strictly (evalTactic t))
  | `(tactic| reverse $t) => do evalTactic t; setGoals (← getUnsolvedGoals).reverse
  | `(tactic| hol_have $q by_ $t) => do
      let q ← outside q
      withoutRecover (evalTactic (← `(tactic| have h : $q := ?hh))); let gs ← getUnsolvedGoals
      let (a, b) := (gs[0]!, gs.drop 1)
      -- the side goal comes last
      let u ← used.get; setGoals [gs.getLast!]; step t; each (do let st ← saveState; tryCatchRuntimeEx (do finish (← used.get)) fun e => do st.restore; leaveOpen "end of by" e); used.set u
      setGoals (a :: b.dropLast); strip

scoped elab "fs " l:holFacts : tactic => do let f ← facts l; use f; fsCore f false
scoped elab "rfs " l:holFacts : tactic => do let f ← facts l; use f; fsCore f false
scoped elab "gvs " l:holFacts : tactic => do let f ← facts l; use f; fsCore f true
/-- `Once f` in a list of facts: rewrite the first place only, and take `f` off the list -/
def doOnce (l : TSyntax ``holFacts) : TacticM (TSyntax ``holFacts) := do
  if (l.raw.find? fun s => s.isToken "Once").isNone then return l
  let `(holFacts| [$fs,*]) := l | return l
  let mut r := #[]
  for f in fs.getElems do
    if let `(hol_fact| Once $i:ident) := f then
      if let some n ← find i.getId then
        let n' ← usedVars n
        if ← attempt (do evalTactic (← `(tactic| rw [$(mk n'):ident])) <|> evalTactic (← `(tactic| rw [$(mk n):ident]))) then use #[(false, n')]; continue
    if let `(hol_fact| Once (GSYM $i:ident)) := f then
      if let some n ← find i.getId then
        if ← attempt (evalTactic (← `(tactic| rw [← $(mk n):ident]))) then continue
    r := r.push f
  `(holFacts| [$r,*])
scoped elab "simp_ " l:holFacts : tactic => do
  let l ← doOnce l; if (← getUnsolvedGoals).isEmpty then return
  let f ← facts l; use f; let a ← simpArgs f
  try' <| limited 200000 do evalTactic (← `(tactic| simp (etaStruct := .none) [-List.append_assoc, -and_imp, -forall_exists_index, hol_ss, $(withAsms a),*]))
  each arith
/-- without the assumptions, as HOL4's `simp_tac` -/
scoped elab "simp_tac " l:holFacts : tactic => do
  let l ← doOnce l; if (← getUnsolvedGoals).isEmpty then return
  let f ← facts l; use f; let a ← simpArgs f
  try' <| limited 200000 do evalTactic (← `(tactic| simp (etaStruct := .none) [-List.append_assoc, -and_imp, -forall_exists_index, hol_ss, $a,*]))
scoped elab "rw_ " l:holFacts : tactic => do
  let l ← doOnce l; if (← getUnsolvedGoals).isEmpty then return
  let f ← facts l; use f; let a ← simpArgs f
  -- what was an assumption `a ∨ b` before the step stays one
  let split ← if hol4.v5.get (← getOptions) then pure ((← ors) == 0) else pure false
  -- variables first; the hypotheses stay in the goal until its `if`s are split
  for _ in [0:60] do
    let g ← getMainGoal
    let t ← g.withContext do whnfR (← instantiateMVars (← g.getType))
    unless t.isForall do break
    if ← g.withContext do isProp t.bindingDomain! then break
    let (_, g) ← g.intro (prime t.bindingName!.eraseMacroScopes (← g.withContext getLCtx)); replaceMainGoal [g]
  if (← withMainContext do return ((← instantiateMVars (← getMainTarget)).find? (fun e => e.isAppOf ``ite || e.isAppOf ``dite)).isSome) then
    try' <| limited 200000 do evalTactic (← `(tactic| simp (etaStruct := .none) [-List.append_assoc, -and_imp, -forall_exists_index, hol_ss, $(withAsms a),*]))
    each splitIfs
  each do
   stripGoal
   each do
    substAll
    each do
      try' <| limited 200000 do evalTactic (← `(tactic| simp (etaStruct := .none) [-List.append_assoc, -and_imp, -forall_exists_index, hol_ss, $(withAsms a),*]))
      each do stripGoal; each do splitIfs; each do try' (limited 200000 do evalTactic (← `(tactic| simp_all (etaStruct := .none) [-List.append_assoc, -and_imp, -forall_exists_index, hol_ss, $a,*]))); each do strip; each (do if split && (← ors) ≤ 4 then stripOr #[]); each arith
scoped elab "metis_tac " l:holFacts : tactic => do
  let f ← facts l
  stripGoal
  each do
    let ps ← grindArgs f
    try' do evalTactic (← `(tactic| simp (etaStruct := .none) only [Hol4Facts.forall_or2, Hol4Facts.forall_or1, Hol4Facts.forall_or3, or_imp, forall_and, and_imp, forall_eq] at *))
    if (← getUnsolvedGoals).isEmpty then return
    if ← attempt (limited 300000 <| evalTactic (← `(tactic| first | (simp_all (etaStruct := .none) [-List.append_assoc, -and_imp, -forall_exists_index, hol_ss]; done) | grind (verbose := false) (splits := 12) [$ps,*] | grind (verbose := false) (splits := 12) | (simp_all (etaStruct := .none) [-List.append_assoc, -and_imp, -forall_exists_index, hol_ss, $(← simpArgs f),*]; done) | (simp_all (etaStruct := .none) [-List.append_assoc, -and_imp, -forall_exists_index, hol_ss]; grind (verbose := false) (splits := 12) [$ps,*])))) then return
    -- first use the facts on the assumptions; `c'` as an assumption stands for `c' = True`
    try' do evalTactic (← `(tactic| simp_all (etaStruct := .none) only [and_true, true_and]))
    for (_, n) in f do if ← isThm n then try' (impRes n)
    limited 300000 do evalTactic (← `(tactic| first | (simp_all (etaStruct := .none) [-List.append_assoc, -and_imp, -forall_exists_index, hol_ss]; done) | grind (verbose := false) (splits := 12)))
/-- HOL4's `ONCE_REWRITE_CONV`: from the outside in, each place is rewritten at most once, also below `∃` and `∀`, and also with `a ∧ b = b ∧ a` -/
def rwOnceAll (rules : Array Expr) : TacticM Unit := do
  let g ← getMainGoal
  g.withContext do
    let t ← instantiateMVars (← g.getType)
    let used ← IO.mkRef false
    let pre (e : Expr) : SimpM Simp.Step := do
      for r in rules do
        let s ← Meta.saveState
        let (ms, _, c) ← forallMetaTelescopeReducing (← instantiateMVars (← inferType r))
        let p := mkAppN r ms
        let (l, rhs, pf) ← match c.eq?, c.iff? with
          | some (_, l, x), _ => pure (l, x, p)
          | _, some (l, x) => pure (l, x, ← mkPropExt p)
          | _, _ => match c.not? with
            | some a => pure (a, mkConst ``False, ← mkEqFalse p)
            | none => pure (c, mkConst ``True, ← mkEqTrue p)
        unless l.getAppFn.isMVar do
          if ← withReducible (isDefEq l e) then
            for m in ms do
              if !(← m.mvarId!.isAssigned) then
                let ty ← instantiateMVars (← inferType m)
                if (← isClass? ty).isSome then if let some i ← (try synthInstance? ty catch _ => pure none) then m.mvarId!.assign i
            let rhs ← instantiateMVars rhs; let pf ← instantiateMVars pf
            unless rhs.hasExprMVar || pf.hasExprMVar || rhs == e do used.set true; return .done { expr := rhs, proof? := some pf }
        s.restore
      return .continue
    let ctx ← Simp.mkContext { etaStruct := .none } (congrTheorems := ← getSimpCongrTheorems)
    let (r, _) ← Simp.main t ctx (methods := { pre := pre })
    if r.expr == t || !(← used.get) then throwError "nothing to rewrite"
    let g ← applySimpResultToTarget g t r
    replaceMainGoal [g]
  -- HOL4's basic rewrites belong to the step
  try' do evalTactic (← `(tactic| simp (etaStruct := .none) only [eq_self, and_true, true_and, and_false, false_and, or_true, true_or, or_false, false_or, not_true_eq_false, not_false_eq_true, if_true, if_false, true_implies, false_implies, implies_true]))
scoped elab "once_rewrite_tac " l:holFacts : tactic => do
  let f ← facts l
  if hol4.v5.get (← getOptions) then
    -- a definition is used through its equation
    let f' ← f.mapM fun (g, n) => do
      if g || (← isThm n) then return (g, n)
      return (g, (← (try getUnfoldEqnFor? n (nonRec := true) catch _ => pure none)).getD n)
    if ← f'.allM fun (_, n) => isThm n then
      use (← f.filterM fun (_, n) => isThm n)
      let rules ← f'.mapM fun (g, n) => do
        let e ← mkConstWithFreshMVarLevels n
        if !g then pure e else
          forallTelescopeReducing (← inferType e) fun xs t => do
            let p := mkAppN e xs
            mkLambdaFVars xs (← if t.isAppOfArity ``Iff 2 then mkAppM ``Iff.symm #[p] else mkAppM ``Eq.symm #[p])
      if ← attempt (rwOnceAll rules) then return
  -- a recursive definition would unfold for ever in a later search
  use (← f.filterM fun (_, n) => isThm n)
  -- in HOL4 this step never fails
  let quiet := hol4.v5.get (← getOptions)
  let run (t : TacticM Unit) : TacticM Unit := if quiet then try' t else t
  for (g, n) in f do run do
    if g then evalTactic (← `(tactic| rw [← $(mk n):ident]))
    else if ← isThm n then evalTactic (← `(tactic| first | rw [$(mk n):ident] | simp +singlePass (etaStruct := .none) only [$(mk n):ident]))
    else evalTactic (← `(tactic| first | rw [$(mk n):ident] | simp +singlePass (etaStruct := .none) only [$(mk n):ident] | unfold $(mk n) | simp +singlePass (etaStruct := .none) only [$(mk (n ++ `eq_def)):ident]))
scoped elab "rewrite_tac " l:holFacts : tactic => do
  let f ← facts l; use f; let a ← simpArgs f; try' do evalTactic (← `(tactic| simp (etaStruct := .none) only [$a,*]))
  if hol4.v4.get (← getOptions) then each do discard <| attempt (limited 50000 do evalTactic (← `(tactic| (simp (etaStruct := .none) [-List.append_assoc, -and_imp, -forall_exists_index, hol_ss, $a,*]; done))))
scoped elab "strip_tac" : tactic => try' strip1
scoped elab "gen_tac" : tactic => do
  let g ← getMainGoal
  g.withContext do
    let t ← whnfR (← instantiateMVars (← g.getType))
    unless t.isForall do return
    if ← isProp t.bindingDomain! then return
    let (_, g) ← g.intro (prime t.bindingName!.eraseMacroScopes (← getLCtx)); replaceMainGoal [g]
scoped elab "rveq" : tactic => do try' do evalTactic (← `(tactic| simp (etaStruct := .none) only [Prod.mk.injEq, Option.some.injEq, List.cons.injEq] at *)); each do strip; each substAll
scoped elab "conj_tac" : tactic => do evalTactic (← `(tactic| constructor))
scoped elab "eq_tac" : tactic => do
  -- our simplifier may have turned `a ∧ b ↔ a ∧ c` into `a → (b ↔ c)`
  if hol4.v4.get (← getOptions) then
    let g ← getMainGoal
    let t ← g.withContext do whnfR (← instantiateMVars (← g.getType))
    if t.isForall then
      evalTactic (← `(tactic| intros))
      let ok ← withMainContext do
        let t ← whnfR (← instantiateMVars (← getMainTarget))
        if t.isAppOf ``Iff then return true
        let some (ty, _, _) := t.eq? | return false
        return ty.isProp
      unless ok do throwError "eq_tac"
  evalTactic (← `(tactic| first | constructor | (apply propext; constructor)))
scoped elab "disj1_tac" : tactic => do evalTactic (← `(tactic| left))
scoped elab "disj2_tac" : tactic => do evalTactic (← `(tactic| right))
scoped elab "all_tac" : tactic => return
scoped elab "decide_tac" : tactic => do
  if ← inRpt.get then evalTactic (← `(tactic| omega)); return
  evalTactic (← `(tactic| first | omega | (simp_all (etaStruct := .none) [-List.append_assoc, -and_imp, -forall_exists_index, hol_ss]; done) | grind (verbose := false)))
scoped elab "EVAL_TAC" : tactic => withMainContext do
  if ← attempt do evalTactic (← `(tactic| first | (intros; rfl) | decide)); done then return
  for _ in [0:4] do
    if (← getUnsolvedGoals).isEmpty then return
    let old ← instantiateMVars (← (← getMainGoal).getType)
    let t ← instantiateMVars (← (← getMainGoal).getType)
    let mut fs := #[]
    for c in t.getUsedConstants do
      if let some (.defnInfo i) := (← getEnv).find? c then
        if !#[`HOL.dimindex, `HOL.FINITE, `HOL.CARD].contains c && (← names.get).any (·.isPrefixOf c) && !(← isInstance c) && !(← isProjectionFn c) && !i.type.getForallBody.isSort || i.type.getForallBody.isProp then fs := fs.push (false, c)
    if fs.isEmpty then return
    use fs; fsCore fs false
    if (← getUnsolvedGoals).isEmpty then return
    if (← instantiateMVars (← (← getMainGoal).getType)) == old then return
/-- the theories that the script builds on, nearest first: their definitions and facts are known by name -/
scoped elab "hol4_ancestors" ns:ident* : command => names.modify fun a => a ++ (ns.map (·.getId)).filter (!a.contains ·)
/-- HOL4's simplifier set grows with every theory: the facts that the ancestors mark with `[simp]`, and their record fields -/
scoped elab "hol4_simps" ns:ident* : command => do
  let anc ← names.get
  let recs := (← getEnv).constants.fold (init := #[]) fun a c i => match c with
    | .str (.str p "seldef") _ | .str (.str p "fupd") _ => if i.isUnsafe || !anc.any (·.isPrefixOf p) || c.isInternal then a else a.push c
    | _ => a
  for n in ns.map (·.getId) ++ recs do
    let env ← getEnv
    let n? := if env.contains n then some n else let s := n.toString; if s.endsWith "_def" && env.contains (s.dropEnd 4).toString.toName then some (s.dropEnd 4).toString.toName else none
    let some n := n? | continue
    let s ← get
    try
      let es ← Command.liftCoreM (try clauses n catch _ => pure #[])
      Command.liftTermElabM (do for n in (if es.isEmpty then #[n] else es) do discard <| Attribute.add n `hol_ss (← `(attr| hol_ss)) .global)
    catch _ => set s
def findNow (n : Name) : Command.CommandElabM (Option Name) := Command.liftTermElabM do
  let g ← mkFreshExprMVar (mkConst ``True); let r ← IO.mkRef none
  discard <| Tactic.run g.mvarId! (do r.set (← try find n catch _ => pure none); (← getMainGoal).assign (mkConst ``True.intro); setGoals [])
  r.get
/-- `augment_srw_ss [rewrites […]]`: from here on the simplifier uses these facts by itself -/
scoped elab "hol4_add_simps" ns:ident* : command => do
  for n in ns do
    let some n ← findNow n.getId | continue
    let s ← get
    try
      let es ← Command.liftCoreM (try clauses n catch _ => pure #[])
      Command.liftTermElabM (do for n in (if es.isEmpty then #[n] else es) do discard <| Attribute.add n `hol_ss (← `(attr| hol_ss)) .global)
    catch _ => set s
/-- `temp_delsimps […]`: and no longer these -/
scoped elab "hol4_del_simps" ns:ident* : command => do
  for n in ns do
    let some n ← findNow n.getId | continue
    let es ← Command.liftCoreM (try clauses n catch _ => pure #[])
    for n in #[n] ++ es do
      let s ← get
      try Command.elabCommand (← `(attribute [-hol_ss] $(mk n):ident)) catch _ => set s
/-- HOL4's `srw_tac [WORD_BIT_EQ_ss]`: compare words bit by bit -/
scoped elab "word_bit_eq " l:holFacts : tactic => do
  let f ← facts l; use f; let a ← simpArgs f
  let w := #["CART_EQ", "word_index", "word_and_def", "word_or_def", "word_xor_def", "word_lsl_def", "word_lsr_def", "word_w2w_def", "word_slice_alt_def", "word_slice_def", "word_bits_def", "BIT_1", "BIT_ZERO"].map fun n => (false, `Hol4Facts ++ n.toName)
  let v5 := hol4.v5.get (← getOptions)
  let w := if v5 then w ++ #["more_index_zero", "more_BIT_one", "more_BIT_zero", "more_dimindex_pos", "more_dimindex_ne"].map fun n => (false, `Hol4Facts ++ n.toName) else w
  let b ← simpArgs (← if v5 then w.filterM fun (_, n) => return (← getEnv).contains n else pure w)
  let unfoldOps : TacticM Unit := if v5 then try' do evalTactic (← `(tactic| simp (etaStruct := .none) only [$(mk `HOL.word_and):ident, $(mk `HOL.word_or):ident, $(mk `HOL.word_xor):ident, $(mk `HOL.word_lsl):ident, $(mk `HOL.word_lsr):ident, $(mk `HOL.word_add):ident] at *)) else pure ()
  unfoldOps
  try' <| limited 200000 do evalTactic (← `(tactic| simp_all (etaStruct := .none) [-List.append_assoc, -and_imp, -forall_exists_index, hol_ss, $a,*]))
  each do stripGoal; each do
    try' <| limited 400000 do evalTactic (← `(tactic| simp (etaStruct := .none) only [$b,*]))
    each do stripGoal; each do
      -- `∀ i, i < 32 → …`: the bound of `i` counts as a condition as well
      if v5 then try' <| limited 400000 do evalTactic (← `(tactic| simp +contextual (disch := omega) only [$b,*]))
      else try' <| limited 400000 do evalTactic (← `(tactic| simp (disch := omega) only [$b,*]))
      if (← getUnsolvedGoals).isEmpty then return
      each do try' <| limited 400000 do evalTactic (← `(tactic| (first | (simp_all (etaStruct := .none) [hol_ss, $a,*]; done) | grind (verbose := false))))
scoped elab "CASE_TAC" : tactic => try' do splitGoal; each do try' do evalTactic (← `(tactic| simp (etaStruct := .none) only [*]))
scoped elab "every_case_tac" : tactic => splitAll true
scoped elab "pairarg_tac" : tactic => try' pairarg
scoped elab "res_tac" : tactic => withMainContext do
  let mut ps := #[]
  for d in ← getLCtx do unless d.isImplementationDetail do if ← isAsm d.type then ps := ps ++ (← resolveAll d.toExpr)
  assertAll ps false
scoped elab "imp_res_tac " n:ident : tactic => withMainContext do
  if let some n ← find n.getId then use #[(false, n)]; impRes n
scoped elab "drule " n:ident : tactic => do let n' ← fact n; use #[(false, n')]; druleThm n'
scoped elab "rev_drule " n:ident : tactic => do let n' ← fact n; use #[(false, n')]; fromOldest (druleThm n')
scoped elab "dxrule " n:ident : tactic => do let n' ← fact n; use #[(false, n')]; druleThm n' true
scoped elab "rev_dxrule " n:ident : tactic => do let n' ← fact n; use #[(false, n')]; fromOldest (druleThm n' true)
scoped elab "mp_tac " n:ident : tactic => do let n' ← fact n; use #[(false, n')]; assertAll #[← thmExpr n'] true
scoped elab "assume_tac " n:ident : tactic => do let n' ← fact n; use #[(false, n')]; assertAll #[← thmExpr n'] false
partial def conjuncts (t : Expr) : Array Expr := if t.isAppOfArity ``And 2 then conjuncts t.appFn!.appArg! ++ conjuncts t.appArg! else #[t]
def mkAnds (ts : Array Expr) : Expr := if ts.isEmpty then mkConst ``True else ts.pop.foldr (fun a b => mkApp2 (mkConst ``And) a b) ts.back!
/-- from a proof of a conjunction to the proofs of its `n` parts -/
def tupleProjs (ts : Array Expr) (h : Expr) : Array Expr := Id.run do
  let mut r := #[]; let mut h := h
  for i in [0:ts.size] do
    if i + 1 == ts.size then r := r.push h else
      let a := ts[i]!; let b := mkAnds (ts.extract (i + 1) ts.size)
      r := r.push (mkApp3 (mkConst ``And.left) a b h); h := mkApp3 (mkConst ``And.right) a b h
  return r
/-- `pf` has open variables `fr` and open hypotheses `hs`: one new goal `∃ fr, hs` -/
partial def packGoal (fr hs : Array Expr) (pf : Expr) : MetaM (Expr × MVarId) := do
  let hs ← hs.filterM fun h => return (← instantiateMVars h).isMVar
  let pf ← instantiateMVars pf
  let l0 ← getLCtx; let li0 ← getLocalInstances
  let tys ← hs.mapM fun h => do instantiateMVars (← inferType h)
  let decls ← fr.mapM fun m => do return (((← m.mvarId!.getDecl).userName.eraseMacroScopes), (← instantiateMVars (← inferType m)))
  withLocalDeclsDND (decls.map fun (n, t) => (if n.isAnonymous then `x else n, t)) fun xs => do
    let sub (e : Expr) := e.replace fun x => if let some i := fr.findIdx? (· == x) then some xs[i]! else none
    let tys := tys.map sub
    let mut T := mkAnds tys
    let mut Ts := #[T]
    for x in xs.reverse do T ← mkAppM ``Exists #[← mkLambdaFVars #[x] T]; Ts := Ts.push T
    let G ← mkFreshExprMVarAt l0 li0 T .syntheticOpaque
    let rec go (i : Nat) (h : Expr) (fuel : Nat) : MetaM Expr := do
      if i == xs.size || fuel == 0 then
        let ps := tupleProjs tys h
        return (sub pf).replace fun x => if let some j := hs.findIdx? (· == x) then ps[j]? else none
      withLocalDeclD `h Ts[xs.size - i - 1]! fun h' => do
        mkAppM ``Exists.elim #[h, ← mkLambdaFVars #[xs[i]!, h'] (← go (i + 1) h' (fuel - 1))]
    -- the body is built under the variables, so it is closed again by the lambdas of `go`
    return (← go 0 G (xs.size + 1), G.mvarId!)
/-- open hypotheses and variables of a term that proves the goal; `split`: one goal for each conjunct -/
def closeWith (g : MVarId) (ms : Array Expr) (pf : Expr) (split : Bool) : TacticM Unit := do
  let mut fr := #[]; let mut hs := #[]
  for m in ms do
    let m' ← instantiateMVars m
    unless m'.isMVar do continue
    let t ← instantiateMVars (← inferType m')
    if (← isClass? t).isSome then if let some i ← (try synthInstance? t catch _ => pure none) then m'.mvarId!.assign i; continue
    if ← isProp t then hs := hs.push m' else fr := fr.push m'
  let tys ← hs.mapM fun h => do instantiateMVars (← inferType h)
  -- variables that no hypothesis mentions get any value
  let fr0 := fr
  fr ← fr0.filterM fun m => do
    if tys.any (fun t => (t.find? (· == m)).isSome) then return true
    let i ← try some <$> mkAppOptM ``Classical.choice #[← inferType m, none] catch _ => pure none
    if let some i := i then m.mvarId!.assign (← instantiateMVars i)
    return false
  if fr.isEmpty && hs.isEmpty then g.assign (← instantiateMVars pf); replaceMainGoal []; return
  if fr.isEmpty then
    let gs ← hs.toList.mapM fun h => do let n ← mkFreshExprSyntheticOpaqueMVar (← instantiateMVars (← inferType h)); h.mvarId!.assign n; return n.mvarId!
    g.assign (← instantiateMVars pf); replaceMainGoal gs
    if split then each (do evalTactic (← `(tactic| repeat' apply And.intro)))
    return
  let (p, G) ← packGoal fr hs pf
  g.assign p; replaceMainGoal [G]
  -- HOL4 keeps `∃ x` only around the parts that mention `x`
  if split then try' do evalTactic (← `(tactic| simp (etaStruct := .none) only [exists_and_left, exists_and_right]))
def irThm (e : Expr) (split : Bool) : TacticM Unit := do
  let g ← getMainGoal
  g.withContext do
    let s ← saveState
    -- HOL4's `match_mp_tac` takes off one premise only
    if !split && hol4.v3.get (← getOptions) then
      let ty ← instantiateMVars (← inferType e)
      let n ← forallTelescope ty fun xs _ => do
        let mut n := 0
        for x in xs do
          n := n + 1
          if ← isProp (← inferType x) then break
        return n
      if ← (try
          let (ms, _, c) ← forallMetaBoundedTelescope ty n
          if ← pure c.isForall <&&> withReducible (isDefEq (← g.getType) c) then closeWith g ms (mkAppN e ms) split; pure true else pure false
        catch _ => pure false) then return
      s.restore
    let ok ← try
        let (ms, _, c) ← forallMetaTelescope (← instantiateMVars (← inferType e))
        if ← isDefEq (← g.getType) c then closeWith g ms (mkAppN e ms) split; pure true else pure false
      catch _ => pure false
    unless ok do
      s.restore
      unless hol4.v5.get (← getOptions) do replaceMainGoal (← g.apply e); return
      if ← attempt (do replaceMainGoal (← g.apply e)) then return
      -- the same equation the other way round, or `=` between statements for `↔`
      for c in [``Eq.symm, ``Iff.symm, ``propext, ``Iff.of_eq] do
        s.restore
        if ← attempt (do
            let [g'] ← g.apply (← mkConstWithFreshMVarLevels c) | throwError "irule"
            replaceMainGoal [g']
            g'.withContext do
              let (ms, _, t) ← forallMetaTelescope (← instantiateMVars (← inferType e))
              unless ← isDefEq (← g'.getType) t do throwError "irule"
              closeWith g' ms (mkAppN e ms) split) then return
      s.restore; throwError "irule"
/-- the goal `∃ xs, A ∧ B ∧ …`: prove one part with one of the facts `es` -/
partial def existsAt (es : Array Expr) (anyPart : Bool) : TacticM Unit := do
  let g ← getMainGoal
  g.withContext do
    let t0 ← instantiateMVars (← g.getType)
    for e in es do
      let n := if anyPart then 8 else 1
      for i in [0:n] do
        let s ← saveState
        let ok ← attempt do
          let mut t := t0; let mut xs := #[]; let mut mk : Array (Expr × Expr × Expr) := #[]
          for _ in [0:20] do
            t ← whnfR t
            if t.isAppOfArity ``Exists 2 then
              let .lam n ty b _ := t.appArg! | break
              let m ← mkFreshExprMVar ty (userName := n); xs := xs.push m; mk := mk.push (ty, t.appArg!, m)
              t := b.instantiate1 m
          let ps := conjuncts t
          unless i < ps.size do throwError "no part"
          let (ms, _, c) ← forallMetaTelescope (← instantiateMVars (← inferType e))
          unless ← isDefEq ps[i]! c do throwError "no"
          let hs ← ps.mapM fun p => mkFreshExprMVar (some p)
          hs[i]!.mvarId!.assign (mkAppN e ms)
          let rec conj (t : Expr) (k : Nat) (fuel : Nat) : MetaM (Expr × Nat) := do
            if fuel > 0 && t.isAppOfArity ``And 2 then
              let (a, k) ← conj t.appFn!.appArg! k (fuel - 1); let (b, k) ← conj t.appArg! k (fuel - 1)
              return (mkApp4 (mkConst ``And.intro) t.appFn!.appArg! t.appArg! a b, k)
            return (hs[k]!, k + 1)
          let (p, _) ← conj t 0 50
          let pf ← mk.foldrM (fun (_, f, m) p => mkAppOptM ``Exists.intro #[none, f, m, p]) p
          closeWith g (ms ++ xs ++ hs) pf false
        if ok then return
        s.restore
    throwError "irule_at"
def asms : TacticM (Array Expr) := withMainContext do
  let mut r := #[]
  for d in (← getLCtx).decls.toList.reduceOption.reverse do unless d.isImplementationDetail do if ← isAsm d.type then r := r.push d.toExpr
  return r
/-- the parts of a goal `∃ x, A ∧ ∃ y, B` in one row, as HOL4 has them -/
def pullExists : TacticM Unit := do
  if hol4.v5.get (← getOptions) then
    try' do evalTactic (← `(tactic| simp (etaStruct := .none) only [← exists_and_left, ← exists_and_right, and_assoc]))
def existsIn (es : Array Expr) (anyPart : Bool) : TacticM Unit := do
  if ← attempt (existsAt es anyPart) then return
  unless hol4.v5.get (← getOptions) do throwError "irule_at"
  if !anyPart then if ← attempt (existsAt es true) then return
  let s ← saveState
  pullExists
  if (← getUnsolvedGoals).isEmpty then return
  try existsAt es true catch e => s.restore; throw e
scoped elab "asm_exists_tac" : tactic => do existsIn (← asms) false
scoped elab "asm_exists_any" : tactic => do existsIn (← asms) true
scoped elab "irule " n:ident : tactic => do let n' ← fact n; use #[(false, n')]; irThm (← thmExpr n') true
/-- when the goal is `a ∧ b` and the step fits only one of them, the other one is left over from the simplifier -/
partial def onConjunct (k : TacticM Unit) : TacticM Unit := do
  let s ← saveState
  try k catch e =>
    s.restore
    unless (← withMainContext do whnfR (← instantiateMVars (← getMainTarget))).isAppOfArity ``And 2 do throw e
    let [a, b] ← (← getMainGoal).apply (mkConst ``And.intro) | throw e
    let s ← saveState
    for (x, y) in [(a, b), (b, a)] do
      s.restore
      if ← attempt do
          setGoals [x]; onConjunct k; let gs ← getUnsolvedGoals
          setGoals [y]; finish (← used.get); setGoals gs
        then return
    throw e
scoped elab "match_mp_tac " n:ident : tactic => do let n' ← fact n; use #[(false, n')]; onConjunct do irThm (← thmExpr n') false
scoped elab "irule_at " n:ident : tactic => do let n' ← fact n; use #[(false, n')]; existsIn #[← thmExpr n'] true
def lastAsm (g : MVarId) : TacticM FVarId := g.withContext do
  for d in (← getLCtx).decls.toList.reduceOption.reverse do
    if !d.isImplementationDetail && (← isAsm d.type) then return d.fvarId
  throwError "no assumption"
scoped elab "pop_mp" : tactic => do
  -- Lean's induction rule also has the cases without an induction hypothesis, where HOL4 has one case for all
  if hol4.v4.get (← getOptions) then
    let g ← getMainGoal
    unless ← attempt (do discard <| g.withContext (lastAsm g)) do return
  let g ← getMainGoal; g.withContext do
    let (_, g) ← g.revert #[← lastAsm g]; replaceMainGoal [g]
/-- from `hol4.v5` on, a term that Lean can't read makes the step fail; before, it became `sorry` -/
def strict (t : TacticM Unit) : TacticM Unit := do
  if hol4.v5.get (← getOptions) then Tactic.withoutRecover (Term.withoutErrToSorry t) else t
scoped elab "qexists_tac " t:term : tactic => strict do let t ← outside t; evalTactic (← `(tactic| refine ⟨$t, ?_⟩))
/-- bring a quantified variable of the goal into the context -/
partial def introTo (n : Name) (k : Nat := 12) : TacticM (Array FVarId) := do
  let g ← getMainGoal
  g.withContext do
    if ((← getLCtx).findFromUserName? n).isSome || k == 0 then return #[]
    let t ← whnfR (← instantiateMVars (← g.getType))
    unless t.isForall do return #[]
    let (f, g') ← g.intro (prime t.bindingName!.eraseMacroScopes (← getLCtx)); replaceMainGoal [g']
    return #[f] ++ (← introTo n (k - 1))
partial def idents (t : Syntax) : Array Name := match t with
  | .ident _ _ n _ => #[n.getRoot]
  | .node _ _ as => as.foldl (fun r a => r ++ idents a) #[]
  | _ => #[]
partial def binders : Expr → List Name
  | .forallE n _ b _ => n :: binders b
  | .mdata _ e => binders e
  | _ => []
def introAll (t : Syntax) : TacticM Unit := do
  for r in idents t do
    -- a variable of the goal wins over a constant of the same name
    let isVar ← withMainContext do return (binders (← instantiateMVars (← getMainTarget))).contains r
    if !isVar && (← find r).isSome then continue
    let s ← saveState
    discard <| introTo r
    let ok ← withMainContext do return ((← getLCtx).findFromUserName? r).isSome
    unless ok do s.restore
declare_syntax_cat thm_tac
scoped syntax "mp_tac" : thm_tac
scoped syntax "assume_tac" : thm_tac
scoped syntax "strip_assume_tac" : thm_tac
scoped syntax "kall_tac" : thm_tac
scoped syntax "drule" : thm_tac
scoped syntax "dxrule" : thm_tac
scoped syntax "rev_drule" : thm_tac
scoped syntax "rev_dxrule" : thm_tac
scoped syntax "irule" : thm_tac
scoped syntax "match_mp_tac" : thm_tac
scoped syntax "irule_at" : thm_tac
scoped syntax "drule_all" : thm_tac
scoped syntax "subst_all" : thm_tac
scoped syntax "rewrite_with" : thm_tac
scoped syntax "(" "gsym " thm_tac ")" : thm_tac
scoped syntax "(" "also " thm_tac thm_tac ")" : thm_tac
scoped syntax "(" "plain " tactic ")" : thm_tac
scoped syntax "(" "choose " ident thm_tac ")" : thm_tac
scoped syntax "(" "simped " holFacts thm_tac ")" : thm_tac
scoped syntax "(" "qspecl_then " "[" withoutPosition(term,*) "]" thm_tac ")" : thm_tac
/-- `fn th => simp [th, …]` and `fn th => fs [th, …]` -/
scoped syntax "(" "simp_with " holFacts ")" : thm_tac
scoped syntax "(" "fs_with " holFacts ")" : thm_tac
/-- `CONJUNCTS_THEN2` -/
scoped syntax "(" "then_both " thm_tac thm_tac ")" : thm_tac
/-- `k o MATCH_MP THM`, `k o AP_TERM f`, `k o CONJUNCT1`, `k o INST` -/
scoped syntax "(" "then_into " ident thm_tac ")" : thm_tac
scoped syntax "(" "then_ap " "(" withoutPosition(term) ")" thm_tac ")" : thm_tac
scoped syntax "(" "then_part " num thm_tac ")" : thm_tac
syntax holInst := ident " := " term
scoped syntax "(" "then_inst " "[" withoutPosition(holInst,*) "]" thm_tac ")" : thm_tac
def clearIt' (f : FVarId) : TacticM Unit := each do try' do replaceMainGoal [← (← getMainGoal).clear f]
/-- Rewrite once with `e : ∀ xs, f a = … f b …`: the `f` on the right is hidden meanwhile, so that the rewriting stops. -/
def rwOnce (e : Expr) : TacticM Unit := withMainContext do
  let ty ← instantiateMVars (← inferType e)
  let rest := (← getGoals).tail
  let hd ← forallTelescope ty fun xs t => do
    let some (_, l, r) := t.eq? | throwError "no equation"
    let some k := (← getFunInfo l.getAppFn).paramInfo.findIdx? (·.isExplicit) | throwError "no function"
    let hd := mkAppN l.getAppFn (l.getAppArgs.extract 0 k)
    if xs.any (fun x => hd.containsFVar x.fvarId!) || (r.find? (· == hd)).isNone then throwError "not recursive"
    return hd
  let α ← inferType hd
  let ex ← withLocalDeclD `f α fun f => do mkAppM ``Exists #[← mkLambdaFVars #[f] (← mkEq f hd)]
  let pf ← withLocalDeclD `f α fun f => do mkAppOptM ``Exists.intro #[none, ← mkLambdaFVars #[f] (← mkEq f hd), hd, ← mkEqRefl hd]
  let (h, g) ← (← (← getMainGoal).assert `hf ex pf).intro1
  let #[s] ← g.cases h | throwError "cases"
  let f := s.fields[0]!; let hf := s.fields[1]!
  let e := s.subst.apply e
  setGoals (s.mvarId :: rest)
  withMainContext do
    let motive ← withLocalDeclD `f α fun x => do
      let b ← forallTelescope ty fun xs t => do
        let some (_, l, r) := t.eq? | throwError "no equation"
        mkForallFVars xs (← mkEq l (r.replace fun y => if y == hd then some x else none))
      mkLambdaFVars #[x] b
    let e' ← mkEqNDRec motive e (← mkEqSymm hf)
    let t := (mkApp motive f).headBeta
    let (h', g) ← (← (← getMainGoal).assert `h' t e').intro1
    setGoals (g :: rest)
    let r ← g.withContext do mkSimpContext (← `(tactic| simp (etaStruct := .none) only [$(← Term.exprToSyntax (.fvar h')):term])) false
    let (r, _) ← simpGoal g r.ctx r.simprocs
    let some (_, g) := r | setGoals rest; return
    let g ← g.clear h'
    let (_, g) ← substCore g hf.fvarId! (symm := false)
    setGoals (g :: rest)

/-- what a theorem continuation does with the theorem `e` -/
partial def thmTac (k : TSyntax `thm_tac) (e : Expr) : TacticM Unit := withMainContext do
  match k with
  | `(thm_tac| mp_tac) => assertAll #[e] true
  | `(thm_tac| assume_tac) => assertAll #[e] false
  | `(thm_tac| strip_assume_tac) => do
    let old := (← getLCtx).getFVarIds
    assertAll #[e] false
    if hol4.v5.get (← getOptions) then each (stripOr old)
  | `(thm_tac| kall_tac) => return
  | `(thm_tac| irule) => irThm e true
  | `(thm_tac| match_mp_tac) => irThm e false
  | `(thm_tac| irule_at) => existsIn #[e] true
  | `(thm_tac| rev_drule) => fromOldest (thmTac (← `(thm_tac| drule)) e)
  | `(thm_tac| rev_dxrule) => fromOldest (thmTac (← `(thm_tac| dxrule)) e)
  | `(thm_tac| dxrule) =>
    for d in ← asmList (← getLCtx) do
      if d.isImplementationDetail || d.toExpr == e then continue
      unless ← isAsm d.type do continue
      let s ← Meta.saveState
      if let some q ← (try resolve1 e d catch _ => pure none) then
        assertAll #[← closeMVars q] true; replaceMainGoal [← (← getMainGoal).tryClear d.fvarId]; return
      s.restore
    throwError "dxrule"
  | `(thm_tac| drule) =>
    for d in ← asmList (← getLCtx) do
      if d.isImplementationDetail || d.toExpr == e then continue
      unless ← isAsm d.type do continue
      let s ← Meta.saveState
      if let some q ← (try resolve1 e d catch _ => pure none) then assertAll #[← closeMVars q] true; return
      s.restore
    throwError "drule"
  | `(thm_tac| (qspecl_then [$ts,*] $k)) =>
    if hol4.v5.get (← getOptions) then
      let s ← saveState
      let e0 := e
      -- first the variables in their order; when a term doesn't fit, each term goes to the first free variable that it fits
      let r ← try
          for t in ts.getElems do introAll t
          (← getMainGoal).withContext do
            let mut e := e0
            for t in ts.getElems do
              let mut ty ← whnfR (← instantiateMVars (← inferType e))
              while ty.isForall && !ty.bindingInfo!.isExplicit do
                e := .app e (← mkFreshExprMVar ty.bindingDomain!); ty ← whnfR (← instantiateMVars (← inferType e))
              let .forallE _ d _ _ := ty | throwError "qspecl_then"
              if ← isProp d then throwError "qspecl_then"
              e := .app e (← Term.withoutErrToSorry (Tactic.elabTermEnsuringType (← outside t) (some d)))
          pure true
        catch _ => pure false
      s.restore
      unless r do
        for t in ts.getElems do introAll t
        let e' ← (← getMainGoal).withContext do
          let (ms, _, _) ← forallMetaTelescope (← instantiateMVars (← inferType e0))
          for t in ts.getElems do
            let mut found := false
            for m in ms do
              if found then break
              if ← m.mvarId!.isAssigned then continue
              let d ← instantiateMVars (← inferType m)
              if (← isProp d) || d.isSort || (← isClass? d).isSome then continue
              let s ← saveState
              try
                let v ← Term.withoutErrToSorry (Tactic.elabTermEnsuringType (← outside t) (some d))
                unless ← isDefEq m v do throwError "no"
                found := true
              catch _ => s.restore
            unless found do throwError "qspecl_then"
          -- what stands before the last term that fitted stays open, and so does everything after it
          let mut k := 0
          for (m, i) in ms.zipIdx do if ← m.mvarId!.isAssigned then k := i + 1
          closeMVars (← instantiateMVars (mkAppN e0 (ms.extract 0 k)))
        return ← thmTac k e'
    let mut e := e
    for t in ts.getElems do
      introAll t
      let mut ty ← whnfR (← instantiateMVars (← inferType e))
      while ty.isForall && !ty.bindingInfo!.isExplicit do
        e := .app e (← mkFreshExprMVar ty.bindingDomain!); ty ← whnfR (← instantiateMVars (← inferType e))
      let .forallE _ d _ _ := ty | throwError "qspecl_then"
      e := .app e (← (← getMainGoal).withContext <| Term.withoutErrToSorry (Tactic.elabTermEnsuringType (← outside t) (some d)))
    -- a type that the theorem leaves open may be any type
    for m in ← getMVars e do if (← instantiateMVars (← m.getType)).isSort then m.assign (mkConst ``Unit)
    for m in ← getMVars e do
      let t ← instantiateMVars (← m.getType)
      if (← isClass? t).isSome then if let some i ← (try synthInstance? t catch _ => pure none) then m.assign i
    thmTac k (← instantiateMVars e)
  | `(thm_tac| drule_all) =>
    let r ← resolveAll e (if hol4.v3.get (← getOptions) then 9 else 4); if r.isEmpty then throwError "drule_all"
    assertAll #[r[0]!] true
  | `(thm_tac| subst_all) | `(thm_tac| rewrite_with) => do
    if ← attempt (rwOnce e) then return
    let t ← Term.exprToSyntax e
    evalTactic (← `(tactic| first | simp +singlePass (etaStruct := .none) only [$t:term] | rw [$t:term] | simp (etaStruct := .none) only [$t:term] | (simp (etaStruct := .none) only [$t:term] at *)))
  | `(thm_tac| (simp_with $l)) | `(thm_tac| (fs_with $l)) => do
    let whole := k.raw.isOfKind (← `(thm_tac| (fs_with $l))).raw.getKind
    let n := prime `hw (← getLCtx)
    let (_, g) ← (← (← getMainGoal).assert n (← instantiateMVars (← inferType e)) e).intro1P
    replaceMainGoal [g]
    evalTactic (← if whole then `(tactic| fs $l) else `(tactic| simp_ $l))
    each do if let some d := (← (← getMainGoal).withContext getLCtx).findFromUserName? n then clearIt' d.fvarId
  | `(thm_tac| (then_both $a $b)) => do
    let x ← mkAppM ``And.left #[e]; let y ← mkAppM ``And.right #[e]
    thmTac a x; each (thmTac b y)
  | `(thm_tac| (then_into $n $k)) => do
    let n' ← fact n; use #[(false, n')]
    let (h, g) ← (← (← getMainGoal).assert `hi (← instantiateMVars (← inferType e)) e).intro1
    replaceMainGoal [g]
    g.withContext do
      let some d := (← getLCtx).find? h | throwError "into"
      let mut done := false
      for r in ← rules (← thmExpr n') do
        let s ← saveState
        try
          let some q ← resolve1 r d | throwError "into"
          thmTac k (← closeMVars q); done := true; break
        catch _ => s.restore
      unless done do throwError "into"
      clearIt' h
  | `(thm_tac| (then_ap ($f) $k)) => do
    let x ← Term.exprToSyntax e
    thmTac k (← Tactic.elabTerm (← `(congrArg $(← outside f) $x)) none)
  | `(thm_tac| (then_part $i $k)) => do thmTac k (← mkAppM (if i.getNat == 1 then ``And.left else ``And.right) #[e])
  | `(thm_tac| (then_inst [$ts,*] $k)) => do
    let vs ← ts.getElems.mapM fun t => return (t.raw[0].getId, (⟨t.raw[2]⟩ : Term))
    let e' ← forallTelescope (← instantiateMVars (← inferType e)) fun xs _ => do
      let mut sub := #[]; let mut keep := #[]
      for x in xs do
        let d ← x.fvarId!.getDecl
        match vs.find? (·.1 == d.userName) with
        | some (_, t) => sub := sub.push (← Term.withoutErrToSorry (Tactic.elabTermEnsuringType (← outside t) (some (d.type.replaceFVars (keep.map (·.1)) (keep.map (·.2))))))
                         keep := keep.push (x, sub.back!)
        | none => sub := sub.push x
      mkLambdaFVars (xs.filter fun x => sub.contains x) (mkAppN e sub)
    thmTac k e'
  | `(thm_tac| (also $a $b)) => do thmTac a e; each (thmTac b e)
  | `(thm_tac| (plain $t)) => evalTactic t
  | `(thm_tac| (choose $x $k)) => do
    let (h, g) ← (← (← getMainGoal).assert `hc (← instantiateMVars (← inferType e)) e).intro1
    let s ← g.cases h #[{ varNames := [x.getId, `h] }]
    let some r := s[0]? | throwError "choose"
    replaceMainGoal [r.mvarId]
    let some f := r.fields[1]? | throwError "choose"
    thmTac k f; clearIt' f.fvarId!
  | `(thm_tac| (gsym $k)) => do
    let e' ← forallTelescopeReducing (← instantiateMVars (← inferType e)) fun xs t => do
      let p := mkAppN e xs
      let q ← if t.isAppOfArity ``Iff 2 then mkAppM ``Iff.symm #[p] else mkAppM ``Eq.symm #[p]
      mkLambdaFVars xs q
    thmTac k e'
  | `(thm_tac| (simped $l $k)) => do
    let f ← facts l; use f; let a ← simpArgs f
    let g ← getMainGoal
    let (h, g) ← (← g.assert `hs (← instantiateMVars (← inferType e)) e).intro1
    replaceMainGoal [g]; g.withContext do
      let n := mkIdent (prime `hs' (← getLCtx)); let g ← g.rename h n.getId; replaceMainGoal [g]
      try' do evalTactic (← `(tactic| simp (etaStruct := .none) only [$a,*] at $n:ident))
      g.withContext do
      match (← (← getMainGoal).withContext getLCtx).findFromUserName? n.getId with
      | some d => thmTac k d.toExpr; clearIt' d.fvarId
      | none => return
  | _ => throwError "theorem tactic"
def clearIt (f : FVarId) : TacticM Unit := each do try' do replaceMainGoal [← (← getMainGoal).clear f]
scoped elab "first_x_assum " k:thm_tac : tactic => withMainContext do
  for d in (← getLCtx).decls.toList.reduceOption.reverse do
    if d.isImplementationDetail then continue
    unless ← isAsm d.type do continue
    if ← attempt (thmTac k d.toExpr) then clearIt d.fvarId; return
  throwError "first_x_assum"
scoped elab "last_x_assum " k:thm_tac : tactic => withMainContext do
  for d in (← getLCtx).decls.toList.reduceOption do
    if d.isImplementationDetail then continue
    unless ← isAsm d.type do continue
    if ← attempt (thmTac k d.toExpr) then clearIt d.fvarId; return
  throwError "last_x_assum"
scoped elab "pop_assum " k:thm_tac : tactic => do let f ← lastAsm (← getMainGoal); thmTac k (.fvar f); clearIt f
scoped elab "disch_then " k:thm_tac : tactic => do
  let (f, g) ← (← getMainGoal).intro1; replaceMainGoal [g]; thmTac k (.fvar f); clearIt f
/-- in HOL4's pattern `∀ i j, bbb`, the unknown name `bbb` stands for anything -/
def openPattern (p : Term) : TacticM Term := withMainContext do
  let p : Term := match p with | `(($q)) => q | _ => p
  let l ← getLCtx
  let mut bound : Array Name := #[]
  for t in p.raw.topDown do
    if t.getKind == ``Lean.Parser.Term.forall || t.getKind == `«term∃_,_» || t.getKind == ``Lean.Parser.Term.basicFun then
      for x in t[if t.getKind == ``Lean.Parser.Term.basicFun then 0 else 1].topDown do if x.isIdent then bound := bound.push x.getId
  let p ← outside p
  let r ← p.raw.replaceM fun t => do
    unless t.isIdent do return none
    let n := t.getId
    if bound.contains n || (l.findFromUserName? n).isSome then return none
    let g ← try resolveGlobalConst t catch _ => pure []
    if g.isEmpty && n.isAtomic then return some (← `(_)) else return none
  -- `∀ x y, …`: the bound variables have the types that these names have in the goal
  if r.getKind == ``Lean.Parser.Term.forall && r[1].getArgs.all (·.isIdent) then
    let mut b : Term := ⟨r[4]⟩
    for x in r[1].getArgs.reverse do
      let x : Ident := ⟨x⟩
      if let some d := l.findFromUserName? x.getId then b ← `(∀ $x:ident : $(← Term.exprToSyntax d.type), $b) else b ← `(∀ $x:ident, $b)
    return b
  return ⟨r⟩
scoped elab "qpat_x_assum " p:term:max k:thm_tac : tactic => withMainContext do
  for d in (← getLCtx).decls.toList.reduceOption.reverse do
    if d.isImplementationDetail then continue
    unless ← isAsm d.type do continue
    let s ← saveState
    if ← attempt do
      let e ← Term.withSynthesize <| Term.elabTerm (← openPattern p) none
      unless ← withReducible (isDefEq e d.type) do throwError "no"
    then s.restore; thmTac k d.toExpr; clearIt d.fvarId; return
  -- our simplifier may have turned an equation round: hand it on the way HOL4 has it
  if hol4.v4.get (← getOptions) then
    for d in (← getLCtx).decls.toList.reduceOption.reverse do
      if d.isImplementationDetail then continue
      let some (_, a, b) := (← instantiateMVars d.type).eq? | continue
      let s ← saveState
      if ← attempt do
        let e ← Term.withSynthesize <| Term.elabTerm (← openPattern p) none
        unless ← withReducible (isDefEq e (← mkEq b a)) do throwError "no"
      then s.restore; thmTac k (← mkEqSymm d.toExpr); clearIt d.fvarId; return
  throwError "qpat_x_assum"
scoped elab "mp_tac_spec " n:ident "[" ts:term,* "]" k:thm_tac : tactic => do
  let n' ← fact n; use #[(false, n')]
  thmTac (← `(thm_tac| (qspecl_then [$ts,*] $k))) (← thmExpr n')
scoped elab "metis_goal" : tactic => do finish (← used.get)
/-- HOL4's statement has free variables where ours quantifies in every conjunct: make a goal of each conjunct that has the variables of `t` -/
def splitFree (t : Syntax) : TacticM Bool := do
  let missing ← withMainContext do ((idents t).filter (!·.isAnonymous)).filterM fun r => return ((← getLCtx).findFromUserName? r).isNone && (← find r).isNone
  if missing.isEmpty then return false
  let isAnd ← withMainContext do return (← whnfR (← instantiateMVars (← getMainTarget))).isAppOf ``And
  unless isAnd do return false
  evalTactic (← `(tactic| repeat' (with_reducible apply And.intro)))
  return true
scoped syntax "Cases_on " term:max : tactic
/-- cases on a term, with HOL4's names -/
elab_rules : tactic | `(tactic| Cases_on $t) => do
  introAll t
  -- HOL4 and Lean count primes differently: `t` may be `t'` here
  if hol4.v4.get (← getOptions) && t.raw.isIdent then
    let l ← withMainContext getLCtx
    let x := t.raw.getId
    if x.isAtomic && (l.findFromUserName? x).isNone then
      let b := (x.toString.dropEndWhile (· == '\'')).toString
      for k in ["", "'", "''", "'''"] do
        if (l.findFromUserName? (.mkSimple (b ++ k))).isSome then evalTactic (← `(tactic| Cases_on $(mkIdent (.mkSimple (b ++ k))))); return
      -- a constant of that name is never meant
      if x.toString.length == 1 then throwError "unknown {x}"
  -- a name that stands for nothing in this case (`n0` in a case without such a field) is a new variable for HOL4, and the split says nothing about the goal
  if hol4.v4.get (← getOptions) && !t.raw.isIdent then
    let isAnd ← withMainContext do return (← whnfR (← instantiateMVars (← getMainTarget))).isAppOf ``And
    unless isAnd do
      let unknown ← withMainContext do ((idents t).filter (!·.isAnonymous)).anyM fun r => return ((← getLCtx).findFromUserName? r.getRoot).isNone && (← find r).isNone
      -- `idents` also gives bound variables, so the term has to fail as well
      if unknown then
        let st ← saveState
        let bad ← try discard <| withMainContext (Term.withoutErrToSorry (Tactic.elabTerm t none)); pure false catch _ => pure true
        st.restore
        if bad then return
  if ← splitFree t then
    each do
      if ← attempt (do introAll t; if ← (← getMainGoal).withContext (do ((idents t).filter (!·.isAnonymous)).anyM fun r => return ((← getLCtx).findFromUserName? r).isNone && (← find r).isNone) then throwError "none" else evalTactic (← `(tactic| Cases_on $t))) then pure ()
    return
  let g ← getMainGoal
  g.withContext do
    let t ← if hol4.v5.get (← getOptions) && !t.raw.isIdent then outside t else pure t
    let e ← Term.withoutErrToSorry (Tactic.elabTerm t none)
    let ty ← whnfR (← inferType e)
    if ty.isProp then let hn := prime `h (← getLCtx); evalTactic (← `(tactic| by_cases $(mkIdent hn) : $t)); (each do if let some f := (← (← getMainGoal).withContext getLCtx).findFromUserName? hn then rwOthers f.fvarId); return
    if e.isFVar then replaceMainGoal (← casesVar g e.fvarId!) else
      let (_, fs, g) ← g.generalizeHyp #[{ expr := e, xName? := `x', hName? := `heq }] ((← getLCtx).getFVarIds.filter fun f => !(e.containsFVar f))
      replaceMainGoal (← casesVar g fs[0]!)
scoped elab "Cases" : tactic => do
  evalTactic (← `(tactic| gen_tac))
  let g ← getMainGoal
  let f ← lastFVar g
  -- the simplifier has already split a pair that HOL4 splits here
  if hol4.v4.get (← getOptions) then
    let t ← g.withContext do whnfR (← instantiateMVars (← f.getType))
    if t.isFVar || t.isForall then return
  replaceMainGoal (← casesVar g f)
def isNested (f : FVarId) : MetaM Bool := do
  match (← whnfR (← f.getType)).getAppFn.constName? with
  | some c => match (← getEnv).find? c with | some (.inductInfo i) => return i.isNested | _ => return false
  | none => return false
/-- what an induction on `T` gives for a value `e` that contains values of `T`: `P` for each of them -/
partial def within (T P : Expr) (e : Expr) : MetaM (Option Expr) := do
  let D ← whnfR (← inferType e)
  if ← isDefEq D T then return some (P.beta #[e])
  match D.getAppFnArgs with
  | (``List, #[A]) => withLocalDeclD `x A fun x => do
      let some r ← within T P x | return none
      return some (← mkForallFVars #[x] (← mkArrow (← mkAppM ``Membership.mem #[e, x]) r))
  | (``Option, #[A]) => withLocalDeclD `x A fun x => do
      let some r ← within T P x | return none
      return some (← mkForallFVars #[x] (← mkArrow (← mkEq e (← mkAppM ``Option.some #[x])) r))
  | (``Prod, _) => do
      match ← within T P (← mkAppM ``Prod.fst #[e]), ← within T P (← mkAppM ``Prod.snd #[e]) with
      | some a, some b => return some (mkAnd a b)
      | some a, none | none, some a => return some a
      | none, none => return none
  | _ => return none
partial def conjs (t : Expr) (n : Nat) : MetaM (Array Expr) := do
  let t ← whnfR t
  if n > 0 && t.isAppOf ``And then return (← conjs t.getAppArgs[0]! (n-1)) ++ (← conjs t.getAppArgs[1]! (n-1)) else return #[t]
def recConst (n : Name) : MetaM Expr := do
  let .const _ (_ :: ls) ← mkConstWithFreshMVarLevels n | throwError "recursor"
  return .const n (levelZero :: ls)
/-- induction on a type whose constructors hold lists, options or pairs of the type. The goal is `∀ x, P x`, or a conjunction that has one such part for some of the types -/
def nestedInduct (g : MVarId) : TacticM Unit := do
  let gs ← g.withContext do
    let ps ← conjs (← instantiateMVars (← g.getType)) 5
    let mut Ds := #[]
    for p in ps do
      let .forallE n d b _ := p | throwError "not quantified"
      Ds := Ds.push (← whnfR d, Expr.lam n d b .default)
    let own (d : Expr) : Bool := match d.getAppFn.constName? with
      | some c => c != ``List && c != ``Option && c != ``Prod
      | none => false
    let some (T, P0) := Ds.find? (own ·.1) | throwError "no type"
    let c := T.getAppFn.constName!
    let .inductInfo info ← getConstInfo c | throwError "no type"
    let main ← recConst (c ++ `rec)
    let rule := mkAppN main (T.getAppArgs.extract 0 info.numParams)
    let nm := (← getConstInfoRec (c ++ `rec)).numMotives
    let nmin := (← getConstInfoRec (c ++ `rec)).numMinors
    let (ms, _, _) ← forallMetaBoundedTelescope (← inferType rule) nm
    let mut given := #[]
    for m in ms do
      let D ← whnfR (← inferType m).bindingDomain!
      let own ← Ds.findM? fun (d, _) => isDefEq d D
      let v ← match own with
        | some (_, p) => pure p
        | none => withLocalDeclD `x D fun x => do mkLambdaFVars #[x] ((← within T P0 x).getD (mkConst ``True))
      unless ← isDefEq m v do throwError "motive"
      given := given.push own.isSome
    let (mins, _, _) ← forallMetaBoundedTelescope (← instantiateForall (← inferType rule) ms) nmin .syntheticOpaque
    let mut open_ := #[]
    for m in mins do
      let i := m.mvarId!
      let ty ← instantiateMVars (← i.getType)
      let k ← forallTelescope ty fun _ b => return ms.findIdx? (· == b.getAppFn)
      let k ← match k with | some k => pure (some k) | none => forallTelescopeReducing (← inferType m) fun _ _ => pure none
      let _ := k
      open_ := open_.push i
    -- the parts, in the order of the goal
    let args := ms ++ mins
    let mut pfs := #[]
    for (d, _) in Ds do
      let mut pf : Option Expr := none
      for j in [0:nm] do
        let D ← whnfR (← inferType ms[j]!).bindingDomain!
        if pf.isNone then if ← isDefEq d D then
          let r ← if j == 0 then pure main else recConst (c ++ Name.mkSimple s!"rec_{j}")
          let r := mkAppN (mkAppN r (T.getAppArgs.extract 0 info.numParams)) args
          discard <| isDefEq (mkSort levelZero) (mkSort levelZero)
          pf := some r
      let some q := pf | throwError "no part"
      pfs := pfs.push q
    let mut pf := pfs.back!
    for q in pfs.pop.reverse do pf ← mkAppM ``And.intro #[q, pf]
    unless ← isDefEq (← inferType pf) (← instantiateMVars (← g.getType)) do throwError "shape"
    g.assign (← instantiateMVars pf)
    let mut out := []
    for i in open_ do
      i.setType (← Core.betaReduce (← instantiateMVars (← i.getType)))
      out := out ++ [i]
    return (out, given)
  -- the cases of the containers prove themselves
  let mut r := []
  for i in gs.1 do
    setGoals [i]
    if gs.2.all id then r := r ++ [i] else
      if ← attempt (do limited 20000 (evalTactic (← `(tactic| first | (intros; trivial) | (intro _ _ h1 h2 y hy; rcases List.mem_cons.1 hy with rfl | hy; exact h1; exact h2 _ hy) | (intros; simp_all (etaStruct := .none) only [List.not_mem_nil, false_implies, implies_true, reduceCtorEq, Option.some.injEq, forall_eq', and_self]; done) | (intros; simp_all; done)))); done) then pure () else r := r ++ [i]
  setGoals r
def induct (g : MVarId) (f : FVarId) : TacticM Unit := do
  let (n, isL) ← g.withContext do return ((← f.getUserName), (← whnfR (← f.getType)).isAppOf ``List)
  setGoals [g]
  let i := mkIdent n
  if isL then
    let l ← g.withContext getLCtx
    let h := mkIdent (prime `h l); let t := mkIdent n; let ih := mkIdent (prime `ih l)
    evalTactic (← `(tactic| induction $i:ident with | nil => ?_ | cons $h $t $ih => ?_))
    let gs ← getUnsolvedGoals
    let mut r := #[]
    for g in gs do
      let g' ← g.withContext do
        match (← getLCtx).findFromUserName? h.getId, (← getLCtx).findFromUserName? ih.getId with
        | some d, some _ => if l.contains d.fvarId then pure g else return (← g.revert #[d.fvarId]).2
        | _, _ => pure g
      r := r.push g'
    setGoals r.toList
  else if ← g.withContext (isNested f) then
    let (_, g) ← g.revert #[f]; nestedInduct g
  else evalTactic (← `(tactic| induction $i:ident))
scoped elab "Induct" : tactic => do
  -- `(∀ x, P x) ∧ (∀ xs, Q xs)`: induction on a type together with its lists
  let g ← getMainGoal
  let both ← g.withContext do return (← whnfR (← instantiateMVars (← g.getType))).isAppOf ``And
  if both then nestedInduct g; return
  evalTactic (← `(tactic| gen_tac))
  let g ← getMainGoal
  let f ← lastFVar g
  induct g f
scoped elab "Induct_on " t:ident : tactic => do
  let fs ← introTo t.getId
  let g ← getMainGoal
  let f ← g.withContext do return (← getLocalDeclFromUserName t.getId).fvarId
  let (_, g) ← g.revert (fs.filter (· != f)) (preserveOrder := false)
  induct g f
partial def comps (e : Expr) : MetaM (Array Expr) := do match e.getAppFnArgs with
  | (``Prod.mk, #[_, _, a, b]) => return (← comps a) ++ (← comps b)
  | _ => return #[e]
partial def pairProjs (e q : Expr) : MetaM (Array Expr) := do match e.getAppFnArgs with
  | (``Prod.mk, #[_, _, a, b]) => return (← pairProjs a (← mkAppM ``Prod.fst #[q])) ++ (← pairProjs b (← mkAppM ``Prod.snd #[q]))
  | _ => return #[q]
/-- `(a, b).1` is `a` -/
def reduceProjs (e : Expr) : CoreM Expr := do
  let e ← Core.transform e (pre := fun e => do
    if let .letE _ _ v b _ := e then return .visit (b.instantiate1 v)
    return .continue)
  Core.transform (← Core.betaReduce e) (post := fun e => do
    match e.getAppFnArgs with
    | (``Prod.fst, #[_, _, p]) => if let (``Prod.mk, #[_, _, a, _]) := p.getAppFnArgs then return .done a
    | (``Prod.snd, #[_, _, p]) => if let (``Prod.mk, #[_, _, _, b]) := p.getAppFnArgs then return .done b
    | _ => pure ()
    return .done e)
/-- the function whose induction rule HOL4 names -/
def applyInduct (f r : Name) : TacticM Unit := do
  -- all quantified variables into the context
  let mut fs : Array FVarId := #[]
  let mut go := true
  while go do
    let g ← getMainGoal
    let r ← g.withContext do
      let t ← whnfR (← instantiateMVars (← g.getType))
      if t.isForall then
        if ← isProp t.bindingDomain! then return none
        let (f, g) ← g.intro (prime t.bindingName!.eraseMacroScopes (← getLCtx)); replaceMainGoal [g]; return some f
      return none
    match r with | some f => fs := fs.push f | none => go := false
  let g ← getMainGoal
  let gs ← g.withContext do
    let rule ← mkConstWithFreshMVarLevels r
    let (ms, _, concl) ← forallMetaTelescope (← inferType rule)
    let .mvar motive := concl.getAppFn | throwError "no motive"
    let k := concl.getAppNumArgs
    -- a call of the function on different variables
    let found ← IO.mkRef (none : Option (Array Expr × Array Expr))
    let tgt ← instantiateMVars (← g.getType)
    let info ← getFunIndInfo? false false f
    let tpos : Option (Array Nat) := info.map fun i => (Array.range i.params.size).filter fun j => i.params[j]! == .target
    discard <| Meta.transform tgt (pre := fun e => do
      if (← found.get).isNone && e.isAppOf f && !e.hasLooseBVars then
        let as := e.getAppArgs
        if as.size ≥ k then
          let ys := match tpos with
            | some ps => if ps.size == k && ps.all (· < as.size) then ps.map (as[·]!) else as.extract (as.size - k) as.size
            | none => as.extract (as.size - k) as.size
          if ys.all (·.isFVar) && ys.toList.eraseDups.length == k then found.set (some (as, ys))
          else if k == 1 then      -- a function of a tuple
            let cs ← comps ys[0]!
            if cs.all (·.isFVar) && cs.toList.eraseDups.length == cs.size then found.set (some (as, ys))
      return .continue)
    let some (as, ys) := ← found.get | throwError "no call with variables"
    let vs ← if ys.all (·.isFVar) then pure ys else comps ys[0]!
    -- arguments that never change are parameters of the rule
    let fixed := match info with | some i => ((Array.range i.params.size).filter fun j => i.params[j]! == FunIndParamKind.param && j < as.size).map (as[·]!) | none => #[]
    for (x, m) in fixed.zip ms do unless ← isDefEq m x do throwError "parameter"
    let others := fs.filter fun f => !vs.contains (.fvar f) && !fixed.contains (.fvar f)
    -- the other variables stay quantified
    let g' ← mkForallFVars (others.map .fvar) tgt
    let m ← if ys.all (·.isFVar) then mkLambdaFVars ys g' else
      withLocalDeclD `x (← inferType ys[0]!) fun x => do mkLambdaFVars #[x] (g'.replaceFVars vs (← pairProjs ys[0]! x))
    let zs := concl.getAppArgs
    for (z, y) in zs.zip ys do unless ← isDefEq z y do throwError "arguments"
    unless ← isDefEq (.mvar motive) m do throwError "motive"
    let pf ← instantiateMVars (mkAppN rule ms)
    g.assign (mkAppN pf (others.map .fvar))
    let mut out := #[]
    for m in ms do
      let m ← instantiateMVars m
      if let .mvar i := m then
        unless ← i.isAssigned do
          i.setType (← reduceProjs (← instantiateMVars (← i.getType))); out := out.push (← i.tryClearMany (vs.map (·.fvarId!) ++ others))
    return out.toList
  setGoals gs
/-- an induction rule that is a theorem in HOL4's form, `∀ P, premises → ∀ x, P x`; `x` may be a tuple -/
def applyIndThm (f r : Name) : TacticM Unit := do
  let mut fs : Array FVarId := #[]
  let mut go := true
  while go do
    let g ← getMainGoal
    let r ← g.withContext do
      let t ← whnfR (← instantiateMVars (← g.getType))
      if t.isForall then
        if ← isProp t.bindingDomain! then return none
        let (f, g) ← g.intro (prime t.bindingName!.eraseMacroScopes (← getLCtx)); replaceMainGoal [g]; return some f
      return none
    match r with | some f => fs := fs.push f | none => go := false
  let g ← getMainGoal
  let g' ← g.withContext do
    let tgt ← instantiateMVars (← g.getType)
    let found ← IO.mkRef (none : Option (Expr × Array Expr))
    discard <| Meta.transform tgt (pre := fun e => do
      if (← found.get).isNone && e.isApp && e.isAppOf f && !e.hasLooseBVars then
        let ys ← comps e.appArg!
        if ys.all (·.isFVar) && ys.toList.eraseDups.length == ys.size then found.set (some (e.appArg!, ys))
      return .continue)
    let some (x, ys) := ← found.get | throwError "no call with variables"
    let others := (fs.filter fun f => !ys.contains (.fvar f)).map Expr.fvar
    let body ← mkForallFVars others tgt
    let m ← withLocalDeclD `p (← inferType x) fun p => do
      mkLambdaFVars #[p] (body.replaceFVars ys (← pairProjs x p))
    let rule ← mkConstWithFreshMVarLevels r
    let (ms, _, concl) ← forallMetaTelescope (← inferType rule)
    let .mvar motive := concl.getAppFn | throwError "no motive"
    unless ← isDefEq concl.appArg! x do throwError "arguments"
    unless ← isDefEq (.mvar motive) m do throwError "motive"
    let mut out := #[]
    for m in ms do if let .mvar i := ← instantiateMVars m then
      unless ← i.isAssigned do
        if ← isProp (← i.getType) then out := out.push i else
          try i.assign (← synthInstance (← i.getType)) catch _ => out := out.push i
    g.assign (mkAppN (← instantiateMVars (mkAppN rule ms)) others)
    out.toList.mapM fun i => do i.tryClearMany (ys.map (·.fvarId!) ++ others.map (·.fvarId!))
  setGoals g'
  each do try' do evalTactic (← `(tactic| dsimp only))
def compsAll (as : Array Expr) : MetaM (Array Expr) := do
  let mut r := #[]
  for a in as do r := r ++ (← comps a)
  return r
/-- HOL4's rule `∀ P, premises → ∀ x₁ … xₖ, P …` on a goal `∀ x₁ … xₖ, …`. First as `ho_match_mp_tac` does it, with the first `k` variables;
otherwise, as `recInduct` does it, with the variables of a call of `f`. -/
def applyInd4 (f : Option Name) (r : Name) : TacticM Unit := do
  let (k, first) ← do
    let (_, _, concl) ← forallMetaTelescope (← inferType (← mkConstWithFreshMVarLevels r))
    pure ((← compsAll concl.getAppArgs).size, f.isNone)
  let mut fs : Array FVarId := #[]
  while !first || fs.size < k do
    let g ← getMainGoal
    let some (x, g) ← g.withContext do
      let t ← whnfR (← instantiateMVars (← g.getType))
      if t.isForall && !(← isProp t.bindingDomain!) then
        return some (← g.intro (prime t.bindingName!.eraseMacroScopes (← getLCtx))) else return none | break
    replaceMainGoal [g]; fs := fs.push x
  let g ← getMainGoal
  let g' ← g.withContext do
    let rule ← mkConstWithFreshMVarLevels r
    let (ms, _, concl) ← forallMetaTelescope (← inferType rule)
    let .mvar motive := concl.getAppFn | throwError "no motive"
    let zs ← compsAll concl.getAppArgs
    let tgt ← instantiateMVars (← g.getType)
    let ys ← match f with
      | none => pure (fs.map Expr.fvar)
      | some f => do
        let found ← IO.mkRef (none : Option (Array Expr))
        discard <| Meta.transform tgt (pre := fun e => do
          if (← found.get).isNone && e.isApp && e.isAppOf f && !e.hasLooseBVars then
            let ys ← compsAll e.getAppArgs
            let ys := ys.extract (ys.size - k) ys.size
            if ys.size == k && ys.all (·.isFVar) && ys.toList.eraseDups.length == k then found.set (some ys)
          return .continue)
        let some ys := ← found.get | throwError "no call with variables"
        pure ys
    unless ys.size == k do throwError "too few variables"
    let others := (fs.map Expr.fvar).filter (!ys.contains ·)
    for (z, y) in zs.zip ys do unless ← isDefEq z y do throwError "arguments"
    let mut mot ← mkForallFVars others tgt
    for a in (← concl.getAppArgs.mapM fun a => instantiateMVars a).reverse do
      let m0 := mot
      mot ← withLocalDeclD `p (← inferType a) fun p => do
        let c ← comps a
        let q ← pairProjs a p
        mkLambdaFVars #[p] (m0.replaceFVars c q)
    unless ← isDefEq (.mvar motive) mot do throwError "motive"
    let mut out := #[]
    for m in ms do if let .mvar i := ← instantiateMVars m then
      unless ← i.isAssigned do
        if ← isProp (← i.getType) then i.setType (← Core.betaReduce (← instantiateMVars (← i.getType))); out := out.push i
        else i.assign (← synthInstance (← i.getType))
    g.assign (mkAppN (← instantiateMVars (mkAppN rule ms)) others)
    out.toList.mapM fun i => i.tryClearMany (fs)
  setGoals g'
  each do try' do evalTactic (← `(tactic| dsimp only))
/-- the rule of functions that call each other, `∀ P₀ … Pₙ, premises → (∀ xs, P₀ xs) ∧ … ∧ (∀ xs, Pₙ xs)`, on a goal with as many parts -/
def applyMutual (r : Name) : TacticM Unit := do
  let g ← getMainGoal
  let gs ← g.withContext do
    let rule ← mkConstWithFreshMVarLevels r
    let (ms, _, concl) ← forallMetaTelescope (← inferType rule)
    let rec go (c t : Expr) (n : Nat) : MetaM Unit := do match n with
      | 0 => throwError "too many parts"
      | n + 1 =>
      if c.isAppOfArity ``And 2 then
        let t ← whnfR t
        unless t.isAppOfArity ``And 2 do throwError "fewer parts than the rule"
        go c.appFn!.appArg! t.appFn!.appArg! n; go c.appArg! t.appArg! n
      else forallTelescope c fun xs b => do
        let .mvar m := b.getAppFn | throwError "no motive"
        unless b.getAppArgs == xs do throwError "arguments"
        m.assign (← mkLambdaFVars xs (← instantiateForall t xs))
    unless concl.isAppOfArity ``And 2 do throwError "one function"
    go (← instantiateMVars concl) (← instantiateMVars (← g.getType)) 20
    let mut out := #[]
    for m in ms do if let .mvar i := m then
      unless ← i.isAssigned do
        if ← isProp (← i.getType) then i.setType (← Core.betaReduce (← instantiateMVars (← i.getType))); out := out.push i
        else i.assign (← synthInstance (← i.getType))
    g.assign (← instantiateMVars (mkAppN rule ms))
    pure out.toList
  setGoals gs
  each do try' do evalTactic (← `(tactic| dsimp only))
/-- `recInduct`: the induction rule of a function, on the variables of one of its calls -/
scoped elab "ho_match_mp_tac " n:ident : tactic => do
  let n' ← fact n; use #[(false, n')]
  if hol4.v2.get (← getOptions) then if ← attempt (applyMutual n') then return
  if ← attempt (applyInd4 none n') then return
  -- the first instance of the rule, from the left, that is the goal
  let g ← getMainGoal
  let gs ← g.withContext do
    let goal ← instantiateMVars (← g.getType)
    let mut e ← thmExpr n'
    let mut ty ← instantiateMVars (← inferType e)
    let mut ms := #[]
    while !(← withReducible (isDefEq ty goal)) do
      let .forallE _ d _ _ := ty | throwError "ho_match_mp_tac"
      let m ← mkFreshExprSyntheticOpaqueMVar d
      let m ← if ← isProp d then pure m else mkFreshExprMVar d
      ms := ms.push m; e := .app e m; ty := (← instantiateMVars (← inferType e))
    g.assign e
    ms.filterMapM fun m => do if ← m.mvarId!.isAssigned then return none else return if ← isProp (← inferType m) then some m.mvarId! else none
  replaceMainGoal gs.toList
scoped elab "recInduct " n:ident : tactic => do
  let s := n.getId.toString
  let b := ((s.dropEnd 4).toString).toName      -- without _ind
  let f0 ← match ← find b with | some f => pure f | none => throwError "no function"
  -- several theories have a function of that name: the goal shows which one is meant
  let used' := (← instantiateMVars (← (← getMainGoal).getType)).getUsedConstants
  let f := if hol4.v4.get (← getOptions) && b.isAtomic && !used'.contains f0 then
      (used'.find? fun c => !c.isAtomic && c.getString! == b.toString).getD f0
    else f0
  let sameThy (r : Name) : Bool := !(b.isAtomic && r.getPrefix != f.getPrefix && f.getString! == b.toString) || !r.toString.endsWith (f.getString! ++ "_ind")
  let v4 := hol4.v4.get (← getOptions)
  if let some r := (← find n.getId).filter (fun r => r.toString.endsWith "_ind" && (!v4 || sameThy r)) then
    if hol4.v2.get (← getOptions) then if ← attempt (applyMutual r) then return
    if ← attempt (applyInd4 none r) then return
    if ← attempt (applyInd4 (some f) r) then return
    if ← attempt (applyIndThm f r) then return
  if hol4.v2.get (← getOptions) then
    if let some r ← (try some <$> realizeGlobalConstNoOverload (mkIdent (f ++ `mutual_induct)) catch _ => pure none) then
      if ← attempt (applyMutual r) then return
  let r ← try realizeGlobalConstNoOverload (mkIdent (f ++ `induct)) catch e => do
    -- not recursive: the cases of its definition
    try realizeGlobalConstNoOverload (mkIdent (f ++ `fun_cases)) catch _ => throw e
  if ← attempt (applyInduct f r) then return
  evalTactic (← `(tactic| first | refine $(mk r) _ ?_ | (refine $(mk r) _ ?_ ?_) | (refine $(mk r) _ ?_ ?_ ?_) | (refine $(mk r) _ ?_ ?_ ?_ ?_) | (refine $(mk r) _ ?_ ?_ ?_ ?_ ?_) | (intro conf; refine $(mk r) conf _ ?_ ?_) | (intro conf; refine $(mk r) conf _ ?_ ?_ ?_) | (intro conf; refine $(mk r) conf _ ?_ ?_ ?_ ?_)| (intro conf; refine $(mk r) conf _ ?_ ?_ ?_ ?_ ?_)))

/-- induction on the size of a term: the goal `∀ xs, t = n → P` with the hypothesis for all smaller `n` -/
scoped elab "completeInduct_on " t:term:max : tactic => do
  introAll t
  -- on a variable: Lean's own rule, without an equation `v = x`
  if hol4.v5.get (← getOptions) then
    let x? ← withMainContext do
      let e ← instantiateMVars (← Tactic.elabTerm t (some (mkConst ``Nat)))
      if let .fvar f := e.consumeMData then return some (← f.getUserName) else return none
    if let some x := x? then
      let n := mkIdent x
      evalTactic (← `(tactic| (induction $n:ident using Nat.strongRecOn with | ind $n:ident ih => ?_)))
      return
  let g ← getMainGoal
  g.withContext do
    let e ← instantiateMVars (← Tactic.elabTerm t (some (mkConst ``Nat)))
    let fv := (collectFVars {} e).fvarIds
    let lctx ← getLCtx
    let ty ← g.getType
    -- variables of the term, without those that types need
    let xs ← fv.filterM fun f => do let d ← f.getDecl; return !(← isProp d.type) && !d.type.isSort
    let mut xs' := #[]
    for d in lctx do if !d.isImplementationDetail && xs.contains d.fvarId then xs' := xs'.push d.fvarId
    let (all, g) ← g.revert xs' (preserveOrder := true)
    let _ := ty; let _ := all
    g.withContext do
      let G ← instantiateMVars (← g.getType)
      -- G = ∀ xs, P
      let stmt ← withLocalDeclD `v (mkConst ``Nat) fun v => do
        let b ← forallBoundedTelescope G all.size fun ys P => do
          let map := all.zip ys
          let e' := e.replaceFVars (map.map fun (a, _) => .fvar a) (map.map (·.2))
          mkForallFVars ys (← mkArrow (← mkEq v e') P)
        mkForallFVars #[v] b
      let m ← mkFreshExprSyntheticOpaqueMVar stmt
      let pf ← forallBoundedTelescope G all.size fun ys _ => do
        let map := all.zip ys
        let e' := e.replaceFVars (map.map fun (a, _) => .fvar a) (map.map (·.2))
        mkLambdaFVars ys (mkAppN (.app m e') (ys.push (← mkEqRefl e')))
      g.assign pf
      replaceMainGoal [m.mvarId!]
  evalTactic (← `(tactic| (refine fun v => Nat.strongRecOn v ?_; clear v; intro v ih)))
scoped elab "revert_var " n:ident : tactic => do
  let g ← getMainGoal; g.withContext do
    let d ← getLocalDeclFromUserName n.getId; replaceMainGoal [(← g.revert #[d.fvarId]).2]
scoped elab "qspec_tac " "(" t:term "," x:ident ")" : tactic => do
  let g ← getMainGoal; g.withContext do
    let e ← instantiateMVars (← Tactic.elabTerm t none)
    if e.isFVar then
      -- the assumptions about it stay as they are
      let t ← instantiateMVars (← g.getType)
      let n ← mkFreshExprSyntheticOpaqueMVar (.forallE x.getId (← inferType e) (t.abstract #[e]) .default)
      g.assign (.app n e)
      replaceMainGoal [n.mvarId!]
    else
      let (fs, g) ← g.generalize #[{ expr := e, xName? := x.getId }]
      replaceMainGoal [(← g.revert fs).2]
scoped elab "qsuff_tac " q:term : tactic => strict do let q ← (if hol4.v5.get (← getOptions) then outside q else pure q); evalTactic (← `(tactic| refine (?_ : $q → _) ?_))
scoped elab "sg " q:term : tactic => strict do let q ← (if hol4.v5.get (← getOptions) then outside q else pure q); evalTactic (← `(tactic| refine (fun x => ?_ : $q → _) ?_)); let gs ← getUnsolvedGoals; setGoals gs.reverse
scoped elab "impl_tac" : tactic => do
  let (h, g) ← (← getMainGoal).intro `h; replaceMainGoal [g]
  g.withContext do evalTactic (← `(tactic| refine (?_ : _ → _) ($(← Term.exprToSyntax (.fvar h)) ?_)))
  let gs ← getUnsolvedGoals; setGoals (← gs.reverse.mapM (·.tryClear h))
scoped elab "conj_asm1_tac" : tactic => do evalTactic (← `(tactic| refine (fun x => ⟨x, ?_⟩ : _ → _ ∧ _) ?_)); let gs ← getUnsolvedGoals; setGoals gs.reverse
scoped elab "CCONTR_TAC" : tactic => do evalTactic (← `(tactic| (refine Classical.byContradiction fun hc => ?_))); try' do evalTactic (← `(tactic| simp (etaStruct := .none) only [Classical.not_not, Classical.not_imp] at *)); strip
scoped elab "AP_TERM_TAC" : tactic => do evalTactic (← `(tactic| refine congrArg _ ?_))
scoped elab "AP_THM_TAC" : tactic => withMainContext do
  -- as in HOL4, the arguments have to be the same text; `st` and `{ st with x := st.x }` differ
  if hol4.v3.get (← getOptions) then
    if let some (_, l, r) := (← instantiateMVars (← (← getMainGoal).getType)).eq? then
      unless l.isApp && r.isApp && l.appArg! == r.appArg! do throwError "AP_THM_TAC"
  evalTactic (← `(tactic| refine congrFun ?_ _))
scoped elab "qexistsl_tac " "[" ts:term,* "]" : tactic => strict do
  for t in ts.getElems do
    let t ← if hol4.v5.get (← getOptions) then outside t else pure t
    evalTactic (← `(tactic| refine ⟨$t, ?_⟩))
scoped elab "PairCases_on " x:ident : tactic => do
  introAll x
  if hol4.v4.get (← getOptions) && ((← withMainContext getLCtx).findFromUserName? x.getId).isNone then return
  let g ← getMainGoal; g.withContext do
    let d ← getLocalDeclFromUserName x.getId
    let k ← tupleSize d.type
    let ids := (Array.range k).map fun i => mkIdent (x.getId.appendAfter (toString i))
    let ps ← ids.mapM fun i => `(Lean.Parser.Tactic.rcasesPatLo| $i:ident)
    evalTactic (← `(tactic| rcases $x:ident with ⟨$ps,*⟩))
/-- HOL4's abbreviation: a new variable and its equation -/
def abbr (x : Name) (e : Expr) : TacticM Unit := do
  let g ← getMainGoal; g.withContext do
    let t ← Term.exprToSyntax e; let i := mkIdent x; let h := mkIdent (`Abbrev ++ x)
    evalTactic (← `(tactic| obtain ⟨$i:ident, $h:ident⟩ : ∃ y, $t = y := ⟨_, rfl⟩))
    let g ← getMainGoal
    let some d := (← g.withContext getLCtx).findFromUserName? (`Abbrev ++ x) | return
    rwOthers d.fvarId
scoped elab "qabbrev_tac " x:ident " = " t:term : tactic => do
  let g ← getMainGoal; g.withContext do abbr x.getId (← instantiateMVars (← Tactic.elabTerm t none))
scoped elab "unabbrev " x:ident : tactic => do
  let h := mkIdent (`Abbrev ++ x.getId); try' do evalTactic (← `(tactic| subst $h:ident))
scoped elab "unabbrev_all_tac" : tactic => substAll
/-- a pattern: names that mean nothing here stand for any term -/
partial def holes (l : LocalContext) (bound : List Name) (s : Syntax) : TacticM Syntax := do match s with
  | .ident _ _ n _ =>
    let r := n.getRoot
    if bound.contains r || (l.findFromUserName? r).isSome && !(n.isAtomic && false) then return s
    unless hol4.v2.get (← getOptions) do
      if (← find n).isSome || !(← try resolveGlobalConst (mkIdent n) catch _ => pure []).isEmpty then return s
    if !(← try resolveGlobalConst (mkIdent n) catch _ => pure []).isEmpty then return s
    -- a constant that this file doesn't open
    if let some c ← find n then return (mkIdent c).raw
    if !n.isAtomic then return s
    return (← `(?$(mkIdent n))).raw
  | .node i k as => return .node i k (← as.mapM (holes l bound))
  | s => return s
def matchPat1 (p : Term) (asms goal whole : Bool) (abbrevs : Bool) (fixed : Bool) : TacticM Unit := do
  let v2 := hol4.v2.get (← getOptions)
  let v5 := hol4.v5.get (← getOptions)
  let asg (k : MetaM Bool) : MetaM Bool := if v2 then withConfig (fun c => { c with assignSyntheticOpaque := true }) k else k
  let g ← getMainGoal
  g.withContext do
    let l ← getLCtx
    let mut l' := l
    -- a variable of the pattern may have the name of something else in the goal; names of functions are kept
    unless fixed do for d in l do unless (← whnfR d.type).isForall && !(← isProp d.type) do l' := l'.erase d.fvarId
    let p' ← holes l' [] p
    let mut ts := #[]
    if goal then ts := ts.push (← instantiateMVars (← g.getType))
    if asms then for d in l.decls.toList.reduceOption.reverse do unless d.isImplementationDetail do if ← isAsm d.type then ts := ts.push (← instantiateMVars d.type)
    for t in ts do
      let s ← saveState
      let e ← Term.withoutErrToSorry do
        let e ← Term.elabTerm p' none
        Term.synthesizeSyntheticMVars (postpone := .yes)
        -- a name of the goal with the wrong type
        let pend := (← getThe Term.State).syntheticMVars
        if v2 then for m in ← getMVars e do if let some d := pend.get? m then if d.kind matches .coe .. then throwError "the pattern has a type error"
        return e
      let ok ← IO.mkRef false
      if whole then ok.set (← withReducible <| asg (isDefEq e t))
      else discard <| Meta.transform t (pre := fun x => do
        if (← ok.get) then return .done x
        let k := e.getAppNumArgs
        if v5 && !x.isFVar && x.getAppNumArgs > k && (e.isApp || e.isConst) && !(collectFVars {} x).fvarIds.all l.contains then
          let y := x.getAppPrefix k
          if (collectFVars {} y).fvarIds.all l.contains then if ← withReducible (asg (isDefEq e y)) then ok.set true; return .done x
        if !x.hasLooseBVars && (collectFVars {} x).fvarIds.all l.contains && !x.isFVar then
          if v2 then if ← withReducible (asg (isDefEq e x)) then ok.set true; return .done x
          let x := if x.getAppNumArgs > k && (e.isApp || v2 && e.isConst) then x.getAppPrefix k else x
          if ← withReducible (asg (isDefEq e x)) then ok.set true; return .done x
        return .continue)
      if ← ok.get then
        -- the names of the pattern
        let mut found : Array (Name × Expr) := #[]
        for (n, m) in (← getMCtx).userNames.toList do
          if n.isAtomic && (p.raw.find? fun x => x.isIdent && x.getId == n).isSome then
            let v ← instantiateMVars (.mvar m)
            unless v.hasExprMVar || found.any (·.1 == n) do found := found.push (n, v)
        for (n, v) in found do
          match v with
          | .fvar f => let g ← getMainGoal; if (← g.withContext do return (← getLCtx).contains f) then replaceMainGoal [← g.rename f n]
          | _ => if abbrevs then abbr n v
        return
      s.restore
    throwError "no match"
/-- first with the names of the goal as they are, then, as HOL4 does it, with every name of the pattern as a variable -/
def matchPat (p : Term) (asms goal whole : Bool) (abbrevs : Bool) : TacticM Unit := do
  if hol4.v2.get (← getOptions) then if ← attempt (matchPat1 p asms goal whole abbrevs true) then return
  matchPat1 p asms goal whole abbrevs !(hol4.v2.get (← getOptions))
scoped elab "qmatch_goalsub_abbrev_tac " p:term : tactic => matchPat p false true false true
scoped elab "qmatch_asmsub_abbrev_tac " p:term : tactic => matchPat p true false false true
scoped elab "qmatch_assum_abbrev_tac " p:term : tactic => matchPat p true false true true
scoped elab "qmatch_goalsub_rename_tac " p:term : tactic => matchPat p false true false false
scoped elab "qmatch_assum_rename_tac " p:term : tactic => matchPat p true false true false
scoped elab "rename1 " p:term : tactic => matchPat p true true false false
scoped elab "qpat_abbrev_tac " x:ident " = " p:term : tactic => do
  let g ← getMainGoal; g.withContext do
    let l ← getLCtx
    let p' ← holes l [] p
    let e ← Term.withoutErrToSorry <| Term.elabTerm p' none
    Term.synthesizeSyntheticMVars (postpone := .yes)
    let mut ts := #[← instantiateMVars (← g.getType)]
    for d in l do unless d.isImplementationDetail do if ← isAsm d.type then ts := ts.push (← instantiateMVars d.type)
    let r ← IO.mkRef (none : Option Expr)
    for t in ts do
      discard <| Meta.transform t (pre := fun y => do
        if (← r.get).isSome then return .done y
        if !y.hasLooseBVars && (collectFVars {} y).fvarIds.all l.contains && !y.isFVar then if ← withReducible (isDefEq e y) then r.set (some (← instantiateMVars y)); return .done y
        return .continue)
    match ← r.get with | some y => abbr x.getId y | none => throwError "no match"
/-- `>~ [patterns]`: the first goal that has the patterns comes first -/
scoped syntax:1 (name := selectT) tactic:1 ppDedent(ppLine) " >~ " "[" term,* "]" : tactic
@[tactic selectT] def evalSelect : Tactic := fun s => do
  step s[0]
  let ps := s[3].getSepArgs; let gs ← getUnsolvedGoals
  for g in gs do
    let st ← saveState
    setGoals [g]
    if ← attempt (for p in ps do matchPat ⟨p⟩ true true false false) then
      setGoals ((← getUnsolvedGoals) ++ gs.filter (· != g)); return
    st.restore
  throwError "no goal has the pattern"
scoped elab "qx_gen_tac " x:ident : tactic => do
  let g ← getMainGoal
  let t ← g.withContext do whnfR (← instantiateMVars (← g.getType))
  unless t.isForall do throwError "qx_gen_tac"
  replaceMainGoal [(← g.intro x.getId).2]
/-- the names that `namedCases` gives to the arguments of each constructor -/
def nameNew (old : LocalContext) (ns : Array String) : TacticM Unit := do
  let mut out := []
  for (g, i) in (← getUnsolvedGoals).zipIdx do
    let some n := ns[i]? | out := out ++ [g]; continue
    let mut g := g
    let new ← g.withContext do (← getLCtx).decls.toList.reduceOption.filterM fun d => do return !d.isImplementationDetail && !old.contains d.fvarId && !(← isProp d.type)
    for (d, x) in new.zip ((n.splitOn " ").filter (· != "")) do g ← g.rename d.fvarId x.toName
    out := out ++ [g]
  setGoals out
scoped elab "namedCases_on " t:term:max "[" ns:str,* "]" : tactic => do
  let old ← withMainContext getLCtx
  evalTactic (← `(tactic| Cases_on $t)); nameNew old (ns.getElems.map (·.getString))
scoped elab "namedCases " "[" ns:str,* "]" : tactic => do
  let old ← withMainContext getLCtx
  evalTactic (← `(tactic| Cases)); nameNew old (ns.getElems.map (·.getString))
/-- `DEP_REWRITE_TAC`: the conditions of the equation and the new goal, as one conjunction -/
scoped elab "dep_rewrite " l:holFacts : tactic => do
  let f ← facts l; use f
  for (g, n) in f do
    evalTactic (← if g then `(tactic| rw [← $(mk n):ident]) else `(tactic| rw [$(mk n):ident]))
    let gs ← getUnsolvedGoals
    if gs.length > 1 then
      let main :: conds := gs | continue
      let ctx := (← main.getDecl).lctx
      if ← conds.allM fun c => return (← c.getDecl).lctx.size == ctx.size then main.withContext do
        let ts ← conds.mapM (·.getType)
        let ty := ts.foldr (init := ← main.getType) fun a b => mkAnd a b
        let m ← mkFreshExprSyntheticOpaqueMVar ty
        let mut p := m
        for (c, i) in conds.zipIdx do
          c.assign (← mkAppM ``And.left #[p]); p ← mkAppM ``And.right #[p]
          if i > 1000 then break
        main.assign p; setGoals [m.mvarId!]
/-- the first assumption with this head constant -/
scoped elab "qhdtm_x_assum " "(" c:term ")" k:thm_tac : tactic => withMainContext do
  let n ← do
    if c.raw.isIdent then if let some n ← find c.raw.getId then pure n else throwError "unknown {c}"
    else
      let e ← Term.withSynthesize <| Term.elabTerm (← outside c) none
      match (← instantiateMVars e).getAppFn with | .const n _ => pure n | _ => throwError "no constant"
  for d in (← getLCtx).decls.toList.reduceOption.reverse do
    if d.isImplementationDetail then continue
    let t ← instantiateMVars d.type
    let ok := t.getAppFn.isConstOf n || hol4.v5.get (← getOptions) && (match t.eq?, t.iff? with
      | some (_, l, _), _ | _, some (l, _) => l.getAppFn.isConstOf n
      | _, _ => false)
    unless ok do continue
    if ← attempt (thmTac k d.toExpr) then clearIt d.fvarId; return
  throwError "qhdtm_x_assum"
scoped elab "BETA_TAC" : tactic => try' do liftMetaTactic1 fun g => do g.change (← Core.betaReduce (← instantiateMVars (← g.getType)))
/-- every `one (a, x)` in `p`, with the proof that a heap with the property `p` has `x` at `a` -/
partial def sepParts (p : Expr) (k : Nat := 40) : MetaM (Array Expr) := do
  if k == 0 then return #[]
  let p ← whnfR p
  if p.isAppOfArity `set_sep.one 2 then
    let .app (.app (.app (.app (.const ``Prod.mk _) _) _) a) x := ← whnfR p.appArg! | return #[]
    return #[← mkAppM `Hol4Facts.Sep.here #[a, x]]
  if p.isAppOfArity `set_sep.STAR 3 then
    let l := p.appFn!.appArg!; let r := p.appArg!
    let a ← (← sepParts l (k - 1)).mapM fun h => do mkAppOptM `Hol4Facts.Sep.left #[none, none, none, none, none, some r, some h]
    let b ← (← sepParts r (k - 1)).mapM fun h => do mkAppOptM `Hol4Facts.Sep.right #[none, none, none, none, some l, none, some h]
    return a ++ b
  return #[]
/-- read the memory: `m a = x` and `a ∈ dm` for every part `one (a, x)` of an assumption `(… * one (a, x) * …) (fun2set (m, dm))` -/
scoped elab "SEP_R_TAC" : tactic => do
  unless hol4.v5.get (← getOptions) do throwError "separation logic"
  let hs ← withMainContext do
    let mut r := #[]
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let t ← instantiateMVars d.type
      unless t.isApp && t.appArg!.isAppOf `set_sep.fun2set do continue
      for h in ← sepParts t.appFn! do
        r := r.push (← mkAppM `Hol4Facts.Sep.read #[h, d.toExpr])
    pure r
  if hs.isEmpty then throwError "separation logic"
  withMainContext do
    let ls ← hs.mapM fun h => do `(Lean.Parser.Tactic.simpLemma| $(← Term.exprToSyntax h):term)
    evalTactic (← `(tactic| simp (etaStruct := .none) only [$ls,*]))
/-- the tactics of HOL4's separation logic about memory have no counterpart yet: the search may still close the goal -/
scoped elab "SEP_F_TAC" : tactic => throwError "separation logic"
scoped elab "SEP_W_TAC" : tactic => throwError "separation logic"
scoped elab "SEP_NEQ_TAC" : tactic => throwError "separation logic"
scoped elab "REFL_TAC" : tactic => do evalTactic (← `(tactic| rfl))
scoped elab "AC_TAC" : tactic => do evalTactic (← `(tactic| (intros; ac_rfl)))
scoped elab "conj_asm2_tac" : tactic => do evalTactic (← `(tactic| refine (fun x => ⟨?_, x⟩ : _ → _ ∧ _) ?_)); let gs ← getUnsolvedGoals; setGoals gs.reverse
/-- `t >>~- [pats] (tac)`: `tac` closes every goal that has the patterns -/
scoped syntax:1 (name := selectAllT) tactic:1 ppDedent(ppLine) " >>~- " "[" term,* "]" "(" tactic ")" : tactic
@[tactic selectAllT] def evalSelectAll : Tactic := fun s => do
  step s[0]
  let ps := s[3].getSepArgs; let mut rest := #[]
  for g in ← getUnsolvedGoals do
    let st ← saveState
    setGoals [g]
    if ← attempt (for p in ps do matchPat ⟨p⟩ true true false false) then
      each (do step s[6]; each (finish (← used.get)))
      rest := rest ++ (← getUnsolvedGoals).toArray
    else st.restore; rest := rest.push g
  setGoals rest.toList
/-- `rpt_drule`: use the assumptions as long as they fit -/
scoped elab "rpt_drule " n:ident : tactic => do
  let n' ← fact n; use #[(false, n')]; druleThm n'
  for _ in [0:4] do
    let ok ← attempt do let (f, g) ← (← getMainGoal).intro1; replaceMainGoal [g]; thmTac (← `(thm_tac| drule)) (.fvar f); clearIt f
    unless ok do return
scoped elab "drule_all " n:ident : tactic => do
  let n' ← fact n; use #[(false, n')]; let e ← thmExpr n'
  if hol4.v3.get (← getOptions) then
    let rs ← withMainContext do rules e
    if rs.size > 1 then for r in rs do if ← attempt (thmTac (← `(thm_tac| drule_all)) r) then return
  thmTac (← `(thm_tac| drule_all)) e
scoped elab "with_thm " n:ident k:thm_tac : tactic => do
  let n' ← fact n; use #[(false, n')]
  if hol4.v3.get (← getOptions) then
    let rs ← withMainContext do rules (← thmExpr n')
    if rs.size > 1 then for r in rs do if ← attempt (thmTac k r) then return
  thmTac k (← thmExpr n')

/-- the start of a proof: bring back the variables that HOL4's statement quantifies -/
scoped elab "hol4 " "⟨" xs:ident* "⟩" t:tactic : tactic => do
  used.set #[]; holLog.set #[]; inRpt.set false; oldest.set false
  let g ← getMainGoal
  let g ← g.withContext do
    let mut fs := #[]
    for x in xs do if let some d := (← getLCtx).findFromUserName? x.getId then fs := fs.push d.fvarId
    return (← g.revert fs (preserveOrder := false)).2
  let g ← g.withContext do
    return g
  replaceMainGoal [g]
  goalPaths.modify (·.insert g "")
  step t
  each do
    let s ← saveState
    tryCatchRuntimeEx (finish (← used.get)) fun e => do s.restore; failAt "the end"; leaveOpen "the end" e
end Hol4
