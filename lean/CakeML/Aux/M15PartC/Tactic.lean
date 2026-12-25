/-
  Auxiliary (part M15C): the tactic `mv`, a syntax directed evaluator of translated code.  It extends the tactic `mc`
  of `CakeML.Aux.MCUPartC.Tactic` with monadic code, by the rules of `CakeML.Aux.M15PartC.Rules`.
  Certificates, constructors, inversions and equality types are found by name in `Aux.M15PartC` and `Aux.MCUPartC`.
  Equations between results that are not trivial remain as goals.
-/
import CakeML.Aux.M15PartC.Rules
import CakeML.Aux.M15PartC.Literals
import CakeML.Aux.MCUPartC.ListCerts
import CakeML.Aux.MCUPartC.OptionCerts
import CakeML.Basis.StringProgSaved
import CakeML.Basis.MlbasicsProgSaved

noncomputable section
open Classical
namespace Aux.M15PartC
open HOL cfHeapsBase set_sep semanticPrimitives mlstring ast «namespace» evaluate ml_monadBase
open ml_monad_translatorBase ml_monad_translator cfStore ml_prog
open ml_translator hiding Eq And write_list
open _root_.Aux.M7PartE (getName getName_eq pick Ap ap_mono recEnv findR nodup)
set_option maxHeartbeats 1000000

variable {α β γ δ ε σ φ : Type} {H : (σ → hprop) × ffi_proj φ} {env : sem_env v} {st : σ}
  {a b e : exp} {P : v → Prop} {A : α → v → Prop} {B : β → v → Prop} {C : γ → v → Prop} {E : ε → v → Prop}
  {Q : σ × result (List v) v → Prop} {u : v}

/-- a function on the members of a list -/
def MemF (l : List α) (A : α → v → Prop) (B : β → v → Prop) (f : α → β) (u : v) : Prop :=
  ∀ x ∈ l, Ap (A x) (B (f x)) u

theorem funMem {n : mlstring} {l : List α} {f : α → β}
    (h : ∀ x u, x ∈ l → A x u → ml_translator.Eval (write n u env) e (B (f x))) :
    ml_translator.Eval env (Fun n e) (MemF l A B f) :=
  _root_.Aux.M5PartA.funIff.mpr fun x hx =>
    _root_.Aux.M5PartA.funIff.mp (_root_.Aux.M7PartE.funE fun u hu => h x u hx hu)

/-- `map` with a function that is only known on the members of the list -/
theorem mapMem {l : List α} {f : α → β} :
    Ap (MemF l A B f) (Ap (LIST_TYPE A l) (LIST_TYPE B (MAP f l))) ListProg.map_1_v := by
  have mem : ∀ (xs : List α), (∀ x ∈ xs, x ∈ l) → ∀ w, LIST_TYPE A xs w →
      LIST_TYPE (fun x w => x ∈ l ∧ A x w) xs w := by
    intro xs
    induction xs with
    | nil => intro _ w hw; exact hw
    | cons x xs ih =>
      rintro h w ⟨y,z,rfl,h1,h2⟩
      exact ⟨y,z,rfl,⟨h x (List.mem_cons_self ..),h1⟩,ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) z h2⟩
  have key := _root_.Aux.MCUPartC.c_ListProg_map_1_v B (fun x w => x ∈ l ∧ A x w) f
  intro w hw rs po
  obtain ⟨e,a,m,p,z,h1,h2,h3⟩ := key w (fun x w' hx => hw x hx.1 w' hx.2) rs po
  exact ⟨e,a,m,p,z,h1,h2,fun w hl => h3 l w (mem l (fun _ h => h) w hl)⟩

theorem pickEv {w : v} {ps : List (pat × exp)} (bs : List (varN × v)) (d : exp)
    (h : pick env.c w ps = some (bs,d)) (g : Ev H (_root_.Aux.M7PartE.bindAll bs env) st d Q) :
    ∃ bs d, pick env.c w ps = some (bs,d) ∧ Ev H (_root_.Aux.M7PartE.bindAll bs env) st d Q := ⟨bs,d,h,g⟩

theorem ev_convR {o o' : exc α ε × σ} (h : Ev H env st e (Out A E o)) (g : o' = o) :
    Ev H env st e (Out A E o') := g ▸ h

/-- `andalso` whose second part is evaluated for the known result (only used as a hint) -/
theorem andT {p r : Prop} (h : ml_translator.Eval env a (BOOL p)) (g : p → ml_translator.Eval env b (BOOL r))
    (k : ¬p → ¬r) : ml_translator.Eval env (Log Andalso a b) (BOOL r) := by
  have := _root_.Aux.MCUPartC.andG h g
  rwa [show (p ∧ r) = r from propext ⟨fun h => h.2,fun h => ⟨Classical.byContradiction fun hp => k hp h,h⟩⟩] at this

/-- as a hint: known results are unified with the results of the rules, so functions in arguments are known -/
theorem direct : True := trivial

/-! shapes: every value of the relation has the shape -/

def Shp (c : «namespace» mlstring mlstring (Nat × stamp)) (sa : shape_assert) (A : α → v → Prop) : Prop :=
  ∀ x w, A x w → check_shape c sa w
theorem shp_STRING_TYPE {c} : Shp c (PrimA StrT) STRING_TYPE := fun _ _ h => shape_str h
theorem shp_LIST_TYPE {c sa} (h : Shp c sa A) : Shp c (ListA sa) (LIST_TYPE A) := fun _ _ g => shape_list h g
theorem shp_PAIR_TYPE {c sa sb} (h : Shp c sa A) (g : Shp c sb B) : Shp c (TupleA [sa,sb]) (PAIR_TYPE A B) :=
  fun _ _ k => shape_pair h g k
theorem shp_INT {c} : Shp c (PrimA IntT) INT := fun _ _ h => by cases h; exact ⟨_,rfl⟩
theorem shp_NUM {c} : Shp c (PrimA IntT) NUM := fun _ _ h => by cases h; exact ⟨_,rfl⟩
end Aux.M15PartC
end

namespace Aux.M15PartC.Meta
open Lean Lean.Meta Lean.Elab Lean.Elab.Tactic
open Aux.MCUPartC.Meta (MC kwhnf attempt headName unifyP evalArgs applyRule lookup ruleNames arrNames conName idString
  closeProps useFact isPairMatch)

/-- a lemma by the last part of its name -/
def named (s : String) : MetaM (Option Name) := do
  for ns in [`Aux.M15PartC, `Aux.MCUPartC] do
    let n := ns ++ Name.mkSimple s
    if (← getEnv).contains n then return some n
  return none

def last : Name → String
  | .str _ s => s
  | _ => ""

def certNames (n : Name) : List Name :=
  let own := match n with
    | .str (.str .anonymous "overloading_ml_hol_kernel_funsProg") s => [`Aux.M15PartC ++ Name.mkSimple ("c_" ++ s)]
    | .str (.str .anonymous "overloading_ml_hol_kernelProg") s => [`Aux.M15PartC ++ Name.mkSimple ("k_" ++ s)]
    | .str (.str .anonymous "overloading_candle_kernelProg") s => [`Aux.M15PartC ++ Name.mkSimple ("l_" ++ s)]
    | .str p s => [`Aux.MCUPartC ++ Name.mkSimple ("c_" ++ "_".intercalate (n.components.map (·.toString))),
        .str p (s ++ "_thm")]
    | _ => []
  own

/-- facts about the value `w`: hypotheses, hints, and the certificate of a constant -/
def candidates (hints : Array Expr) (w : Expr) : MetaM (Array Expr) := do
  let mut res := #[]
  for d in (← getLCtx) do
    unless d.isImplementationDetail do
      if ← isProp d.type then res := res.push d.toExpr
  res := res.reverse ++ hints
  if let .const n _ := w then
    for c in certNames n do
      if (← getEnv).contains c then res := res.push (mkConst c)
  return res

inductive Job where
  | syn (k : Nat) (g : MVarId)
  | go (g : MVarId)
  | ev (g : MVarId)
  | call (g : MVarId)
  | pick (g : MVarId)
  /-- matching with string literals; the outcomes of the comparisons so far -/
  | lit (os : Array (Bool × Expr)) (g : MVarId)
  | prem (tail : Bool) (g : MVarId)

/-- split the hypothesis that represents `w` (a variable) -/
def invert (g : MVarId) (w : Expr) : MetaM (Array MVarId) := g.withContext do
  for d in (← getLCtx) do
    unless d.isImplementationDetail do
      let t ← instantiateMVars d.type
      if t.isApp && t.appArg! == w then
        let some c ← named ("inv_" ++ last (headName t)) | continue
        let h := d.fvarId
        let x := t.appFn!.appArg!
        if x.isFVar then
          let pr ← mkAppM c #[mkFVar h]
          let g ← g.assert `hinv (← inferType pr) pr
          let (h', g) ← g.intro1P
          let gs ← g.cases h'
          return gs.map (·.mvarId)
        else
          let ty ← inferType x
          let T := t.appFn!.appFn!
          let tgt ← g.getType
          let g2 ← withLocalDeclD `val ty fun y => do
            let e1 ← mkEq x y
            let stmt ← mkArrow e1 (← mkArrow (mkApp2 T y w) tgt)
            mkFreshExprSyntheticOpaqueMVar (← mkForallFVars #[y] stmt)
          g.assign (mkApp3 g2 x (← mkEqRefl x) (mkFVar h))
          let g ← g2.mvarId!.tryClear h
          let (fv, g) ← g.introNP 3
          return ← g.withContext do
            let pr ← mkAppM c #[mkFVar fv[2]!]
            let g ← g.assert `hinv (← inferType pr) pr
            let (h', g) ← g.intro1P
            let gs ← g.cases h'
            return gs.map (·.mvarId)
  throwError "mv: no representation of the value{indentExpr w}"

/-- the variable that stops the evaluation of a term -/
def stuckVar : Nat → Expr → MetaM (Option Expr)
  | 0, _ => return none
  | n+1, e => do
    let e ← kwhnf e
    if e.isFVar then return some e
    match e.getAppFn with
    | .const c _ =>
      match (← getEnv).find? c with
      | some (.recInfo r) =>
        if r.getMajorIdx < e.getAppNumArgs then stuckVar n (e.getArg! r.getMajorIdx) else return none
      | _ => return none
    | .proj _ _ s => stuckVar n s
    | _ => return none

/-- the outcome of the comparison of two strings, with a proof, if it is known -/
def knownCmp (a b : Expr) : MetaM (Option (Bool × Expr)) := do
  unless b.hasFVar || b.hasMVar || a.hasFVar || a.hasMVar do
    let r ← kwhnf (mkApp2 (mkConst ``M7PartE.eqs) a b)
    if r.isConstOf ``Bool.true then return some (true, ← mkAppOptM ``cmpT #[a, b, ← mkEqRefl r])
    if r.isConstOf ``Bool.false then return some (false, ← mkAppOptM ``cmpF #[a, b, ← mkEqRefl r])
  let eq ← mkEq b a
  for d in (← getLCtx) do
    unless d.isImplementationDetail do
      let t ← instantiateMVars d.type
      if t == eq then return some (true, ← mkAppOptM ``symT #[a, b, d.toExpr])
      if t == mkNot eq then return some (false, ← mkAppOptM ``symF #[a, b, d.toExpr])
  return none

/-- the string of `mlit "..."` -/
def litString : Expr → Option String
  | .app _ (.lit (.strVal s)) => some s
  | _ => none

/-- the value of a variable; the local part of the environment is searched syntactically -/
def peel (target : Option String) : Nat → Expr → Expr ⊕ Expr
  | 0, env => .inr env
  | k+1, env =>
    -- search a list of pairs: `none` if a name is not a literal
    let search (l : Expr) : Option (Option Expr) :=
      match l.listLit? with
      | none => none
      | some (_, bs) => bs.foldr (fun b r =>
          if b.isAppOfArity ``Prod.mk 4 then
            match litString (b.getArg! 2) with
            | some m => if some m == target then some (some b) else r
            | none => none
          else none) (some none)
    if env.isAppOfArity ``ml_prog.write 3 then
      match litString (env.getArg! 0) with
      | some m => if some m == target then .inl (env.getArg! 1) else peel target k (env.getArg! 2)
      | none => .inr env
    else if env.isAppOfArity ``M7PartE.bindAll 2 then
      match search (env.getArg! 0) with
      | some (some b) => .inl (b.getArg! 3)
      | some none => peel target k (env.getArg! 1)
      | none => .inr env
    else if env.isAppOfArity ``M7PartE.recEnv 2 then
      match search (env.getArg! 0) with
      | some (some b) =>
        .inl (mkApp3 (mkConst ``semanticPrimitives.v.Recclosure) (env.getArg! 1) (env.getArg! 0) (b.getArg! 2))
      | some none => peel target k (env.getArg! 1)
      | none => .inr env
    else .inr env

/-- the names that are already found in an environment -/
abbrev Table := IO.Ref (Std.HashMap (Expr × Expr) Expr)

def cached (tab : Table) (env n : Expr) (x : MetaM Expr) : MetaM Expr := do
  if env.hasFVar || env.hasMVar || n.hasFVar || n.hasMVar then return ← x
  match (← tab.get)[(env, n)]? with
  | some r => return r
  | none =>
    let r ← x
    tab.modify (·.insert (env, n) r)
    return r

def lookupN (tab : Table) (k : Nat) (env n : Expr) : MetaM Expr := do
  let env ← instantiateMVars env
  let n ← instantiateMVars n
  let short := n.isAppOf ``«namespace».id.Short
  let target := if short then litString n.appArg! else none
  if short && target.isNone then lookup env n
  else match peel target k env with
    | .inl w => return w
    | .inr env => cached tab env n (lookup env n)

/-- the constructor names of an environment do not depend on its local variables -/
def baseC : Nat → Expr → Expr
  | 0, env => env
  | k+1, env =>
    if env.isAppOfArity ``ml_prog.write 3 then baseC k (env.getArg! 2)
    else if env.isAppOfArity ``M7PartE.bindAll 2 || env.isAppOfArity ``M7PartE.recEnv 2 then
      baseC k (env.getArg! 1)
    else env

def lookupC (tab : Table) (env n : Expr) : MetaM Expr := do
  let env := baseC 200 (← instantiateMVars env)
  let n ← instantiateMVars n
  -- the pair marks a constructor name
  cached tab env (mkApp (mkConst ``Option.some) n) do
    kwhnf (← mkAppM ``M7PartE.getName #[← mkAppM ``semanticPrimitives.sem_env.c #[env], n])

inductive MRes where
  /-- the pattern fits, with these bindings -/
  | yes (bs : List Expr)
  | no | unknown
  /-- the match selects this expression -/
  | found (bs : List Expr) (d : Expr)
  | split (u : Expr)
  | cmp (a b : Expr)

def listElems : Nat → Expr → MetaM (Option (List Expr))
  | 0, _ => return none
  | k+1, e => do
    let e ← whnf e
    if e.isAppOf ``List.nil then return some []
    unless e.isAppOfArity ``List.cons 3 do return none
    let some l ← listElems k (e.getArg! 2) | return none
    return some (e.getArg! 1 :: l)

/-- match a value with a pattern, as the function `pmO` does; it only finds out what has to be split -/
def matchP : Nat → Expr → Expr → List Expr → Array (Bool × Expr) → MetaM (MRes × Array (Bool × Expr))
  | 0, _, _, _, os => return (.unknown, os)
  | k+1, p, w, bs, os => do
    let p ← whnf p
    let sub (ps vs : Expr) : MetaM (MRes × Array (Bool × Expr)) := do
      let some ps ← listElems 20 ps | return (.unknown, os)
      let some vs ← listElems 20 vs | return (.unknown, os)
      unless ps.length == vs.length do return (.unknown, os)
      let mut os := os
      let mut bs := bs
      let mut fits := true
      for (p, w) in ps.zip vs do
        let (r, os') ← matchP k p w bs os
        os := os'
        match r with
        | .yes bs' => if fits then bs := bs'
        | .no => fits := false
        | r => return (r, os)
      return (if fits then .yes bs else .no, os)
    match headName p with
    | ``ast.pat.Pany => return (.yes bs, os)
    | ``ast.pat.Pvar =>
      return (.yes (mkApp4 (mkConst ``Prod.mk [0, 0]) (mkConst ``ast.varN) (mkConst ``semanticPrimitives.v) p.appArg! w :: bs), os)
    | ``ast.pat.Plit =>
      if w.isFVar then return (.split w, os)
      unless w.isAppOf ``semanticPrimitives.v.Litv do return (.unknown, os)
      let l ← withReducible (whnf p.appArg!)
      let m ← withReducible (whnf w.appArg!)
      unless l.isAppOf ``ast.lit.StrLit && m.isAppOf ``ast.lit.StrLit do return (.unknown, os)
      match ← knownCmp l.appArg! m.appArg! with
      | some c => return (if c.1 then .yes bs else .no, os.push c)
      | none => return (.cmp l.appArg! m.appArg!, os)
    | ``ast.pat.Pcon =>
      if w.isFVar then return (.split w, os)
      unless w.isAppOf ``semanticPrimitives.v.Conv do return (.unknown, os)
      let o ← withReducible (whnf (p.getArg! 0))
      let t ← withReducible (whnf (w.getArg! 0))
      if o.isAppOf ``Option.none then
        if t.isAppOf ``Option.none then return ← sub (p.getArg! 1) (w.getArg! 1)
        return (.unknown, os)
      if t.isAppOf ``Option.none then return (.unknown, os)
      let some s := idString 4 o.appArg! | return (.unknown, os)
      unless t.appArg!.isAppOf ``semanticPrimitives.stamp.TypeStamp do return (.unknown, os)
      let some r := litString (t.appArg!.getArg! 0) | return (.unknown, os)
      if s == r || last s.toName == r then return ← sub (p.getArg! 1) (w.getArg! 1)
      return (.no, os)
    | _ => return (.unknown, os)

/-- all patterns of a match -/
def matchAll (ps w : Expr) : MetaM (MRes × Array (Bool × Expr)) := do
  let some ps ← listElems 60 ps | return (.unknown, #[])
  let mut os := #[]
  let mut res := MRes.unknown
  let mut found := false
  for p in ps do
    let p ← whnf p
    unless p.isAppOfArity ``Prod.mk 4 do return (.unknown, os)
    let (r, os') ← matchP 20 (p.getArg! 2) w [] os
    os := os'
    match r with
    | .yes bs =>
      unless found do
        found := true
        res := .found bs (p.getArg! 3)
    | .no => pure ()
    | r => return (r, os)
  return (res, os)

/-- `Ev H env st e Q` -/
structure EvGoal where
  H : Expr
  env : Expr
  st : Expr
  e : Expr
  Q : Expr

def evParts (t : Expr) : MetaM EvGoal := do
  let t := t.consumeMData.headBeta
  unless t.isAppOf ``Ev do throwError "mv: not a monadic evaluation{indentExpr t}"
  let a := t.getAppArgs
  let n := a.size
  return ⟨a[n-5]!, a[n-4]!, a[n-3]!, a[n-2]!, a[n-1]!⟩

def evGoal (g : MVarId) : MetaM EvGoal := do
  let p ← evParts (← instantiateMVars (← g.getType))
  return {p with e := ← withReducible (whnf p.e)}

/-- unify the conclusion of a rule with a monadic goal; all premises are returned -/
def evRule (g : MVarId) (rule : Name) : MetaM (Array Expr) := g.withContext do
  let (ms, _, c) ← forallMetaTelescope (← inferType (mkConst rule))
  let p ← evParts c
  let q ← evGoal g
  unless ← withReducible (isDefEq p.e q.e) do throwError "mv: rule {rule} does not match{indentExpr q.e}"
  unless ← isDefEq p.H q.H do throwError "mv: {rule}: store"
  unless ← isDefEq p.env q.env do throwError "mv: {rule}: environment"
  unless ← isDefEq p.st q.st do throwError "mv: {rule}: state"
  unless ← isDefEq p.Q q.Q do throwError "mv: {rule}: result{indentExpr p.Q}\nbut expected{indentExpr q.Q}"
  g.assign (mkAppN (mkConst rule) ms)
  return ms

/-- the function name, the arguments of an application -/
def appPartsN : Nat → Expr → List Expr → MetaM (Option (Expr × List Expr))
  | 0, _, _ => return none
  | n+1, e, acc => do
    let e ← withReducible (whnf e)
    if e.isAppOf ``ast.exp.Ident then return some (e, acc)
    unless e.isAppOf ``ast.exp.App do return none
    unless (← withReducible (whnf (e.getArg! 0))).isAppOf ``ast.op.Opapp do return none
    let l ← withReducible (whnf (e.getArg! 1))
    unless l.isAppOfArity ``List.cons 3 do return none
    let l2 ← withReducible (whnf (l.getArg! 2))
    unless l2.isAppOfArity ``List.cons 3 do return none
    appPartsN n (l.getArg! 1) (l2.getArg! 1 :: acc)

def appParts (e : Expr) : MetaM (Option (Expr × List Expr)) := appPartsN 20 e []

def mapNames : Array Name := #[``MAp, ``MAp2, ``MAp3, ``MAp4]
def marrNames : Array Name := #[``marr1, ``marr2, ``marr3]
def callNames : Array Name := #[``ev_app1, ``ev_app2, ``ev_app3, ``ev_app4]

/-- is the fact about a monadic function -/
def isMonadicFact (w fact : Expr) : MetaM Bool := do
  let (_, _, c) ← withReducible (forallMetaTelescopeReducing (← inferType fact))
  let c := (← instantiateMVars c).headBeta
  unless c.isApp && c.appArg! == w do return false
  return c.isAppOf ``ml_monad_translator.ArrowP || mapNames.any (c.isAppOf ·)

/-- is the bound expression monadic -/
def isMonadic (tab : Table) (hints : Array Expr) (env e : Expr) : MetaM Bool := do
  let e ← withReducible (whnf e)
  if e.isAppOf ``ast.exp.Raise || e.isAppOf ``ast.exp.Handle then return true
  if e.isAppOf ``ast.exp.App then
    let op ← withReducible (whnf (e.getArg! 0))
    if op.isAppOf ``ast.op.Opassign || op.isAppOf ``ast.op.Opderef then return true
    let some (f, _) ← appParts e | return false
    let w ← lookupN tab 200 env (f.getArg! 0)
    for c in ← candidates hints w do
      if ← isMonadicFact w c then return true
  return false

/-- assign the premise `getName .. n = some _` -/
def closeLookup (m : Expr) : MetaM Unit := do
  let t ← instantiateMVars (← inferType m)
  unless t.isAppOf ``Eq do throwError "mv: not a lookup{indentExpr t}"
  unless t.hasExprMVar do
    -- the result is known, the kernel checks it
    m.mvarId!.assign (← mkExpectedTypeHint (← mkEqRefl (t.getArg! 2)) t)
    return
  let r ← kwhnf (t.getArg! 1)
  unless ← isDefEq (t.getArg! 2) r do throwError "mv: lookup{indentExpr t}\nis{indentExpr r}"
  m.mvarId!.assign (← mkExpectedTypeHint (← mkEqRefl r) (← instantiateMVars t))

/-- a result that is already computed -/
def knownResult (o : Expr) : MetaM (Option (Expr × Expr)) := do
  let o ← whnfCore (← instantiateMVars o)
  unless o.isAppOfArity ``Prod.mk 4 do return none
  let r ← whnfCore (o.getArg! 2)
  let r ← withReducible (whnf r)
  unless r.isAppOf ``ml_monadBase.exc.M_success do return none
  return some (r.appArg!, o.getArg! 3)

/-- use the result of a match -/
def takePick (g : MVarId) (t : Expr) (monadic : Bool) (bs d h : Expr) : MetaM MVarId := do
  let rule := if monadic then ``pickEv else ``MCUPartC.pickG
  let (ms, _, c) ← forallMetaTelescope (← inferType (mkConst rule))
  unless ← isDefEq c t do throwError "mv: pick"
  let n := ms.size
  unless ← isDefEq ms[n-4]! bs do throwError "mv: pick"
  unless ← isDefEq ms[n-3]! d do throwError "mv: pick"
  let hm := ms[n-2]!
  hm.mvarId!.assign (← mkExpectedTypeHint h (← instantiateMVars (← inferType hm)))
  let g' := ms[n-1]!.mvarId!
  g.assign (mkAppN (mkConst rule) ms)
  g'.setType (← instantiateMVars (← g'.getType))
  return g'

def run (tab : Table) (hints : Array Expr) : Nat → Job → MC Unit
  | 0, _ => throwError "mv: out of fuel"
  | fuel+1, .prem tail g => do
    if ← g.isAssigned then return
    let t ← instantiateMVars (← g.getType)
    if t.isForall then
      let (_, g') ← g.intros
      let t' := (← instantiateMVars (← g'.getType)).headBeta
      let g' ← g'.replaceTargetDefEq t'
      if t'.isAppOf ``ml_translator.Eval then
        if tail then run tab hints fuel (.go g') else run tab hints fuel (.syn 0 g')
      else if t'.isAppOf ``Ev then run tab hints fuel (.ev g')
      else if t'.isAppOf ``Exists then run tab hints fuel (.pick g')
      else modify (·.push g)
    else if t.isAppOf ``Exists then run tab hints fuel (.pick g)
    else if t.isAppOf ``Ev then run tab hints fuel (.ev g)
    else if t.isAppOf ``ml_translator.Eval then
      if tail then run tab hints fuel (.go g) else run tab hints fuel (.syn 0 g)
    else if t.isAppOf ``Eq && (t.getArg! 1).isAppOf ``M7PartE.getName then
      g.withContext (closeLookup (mkMVar g))
    else modify (·.push g)
  | fuel+1, .pick g => g.withContext do
    let t ← instantiateMVars (← g.getType)
    let inner := t.appArg!.bindingBody!.appArg!.bindingBody!
    let monadic := inner.appArg!.isAppOf ``Ev
    let pickE := (inner.appFn!.appArg!).getArg! 1
    let (what, os) ← matchAll (pickE.getArg! 2) (pickE.getArg! 1)
    match what with
    | .split u =>
      if (← inferType u).isConstOf ``semanticPrimitives.v then
        for g' in ← invert g u do run tab hints fuel (.pick g')
        return
    | .cmp a b =>
      let (g1, g2) ← g.byCases (← mkEq b a) `hlit
      run tab hints fuel (.pick g1.mvarId)
      run tab hints fuel (.pick g2.mvarId)
      return
    | .found bs d =>
      let bs ← mkListLit (← mkAppM ``Prod #[mkConst ``ast.varN, mkConst ``semanticPrimitives.v]) bs
      let h ← (do
        if os.isEmpty then mkEqRefl (← mkAppM ``Option.some #[← mkAppM ``Prod.mk #[bs, d]])
        else
          let mut pf := mkConst ``True.intro
          for (b, h) in os do pf ← mkAppM (if b then ``litT else ``litF) #[h, pf]
          let conds ← inferType pf
          let osE ← mkListLit (mkConst ``Bool) (os.toList.map fun p => mkConst (if p.1 then ``Bool.true else ``Bool.false))
          let r := mkApp3 (mkConst ``PickO.ok) bs d conds
          let l := mkAppN (mkConst ``pickO) #[pickE.getArg! 0, pickE.getArg! 1, pickE.getArg! 2, osE, mkConst ``True]
          mkAppM ``pick_lit #[osE, ← mkExpectedTypeHint (← mkEqRefl r) (← mkEq l r), pf])
      let g' ← takePick g t monadic bs d h
      return ← run tab hints fuel (if monadic then .ev g' else .go g')
    | _ => unless os.isEmpty do return ← run tab hints fuel (.lit os g)
    let r ← kwhnf pickE
    if r.isAppOfArity ``Option.some 2 then
      let p ← whnfCore r.appArg!
      let g' ← takePick g t monadic (p.getArg! 2) (p.getArg! 3) (← mkEqRefl r)
      run tab hints fuel (if monadic then .ev g' else .go g')
    else
      if r.isAppOf ``Option.none then throwError "mv: no pattern matches{indentExpr (pickE.getArg! 1)}"
      match ← stuckVar 60 r with
      | some u =>
        if (← inferType u).isConstOf ``semanticPrimitives.v then
          for g' in ← invert g u do run tab hints fuel (.pick g')
        else run tab hints fuel (.lit #[] g)
      | none => run tab hints fuel (.lit #[] g)
  | fuel+1, .lit os g => g.withContext do
    let t ← instantiateMVars (← g.getType)
    let inner := t.appArg!.bindingBody!.appArg!.bindingBody!
    let monadic := inner.appArg!.isAppOf ``Ev
    let pickE := (inner.appFn!.appArg!).getArg! 1
    let osE ← mkListLit (mkConst ``Bool) (os.toList.map fun p => mkConst (if p.1 then ``Bool.true else ``Bool.false))
    let r ← kwhnf (mkAppN (mkConst ``pickO) #[pickE.getArg! 0, pickE.getArg! 1, pickE.getArg! 2, osE, mkConst ``True])
    if r.isAppOfArity ``PickO.ok 3 then
      let mut pf := mkConst ``True.intro
      for (b, h) in os do pf ← mkAppM (if b then ``litT else ``litF) #[h, pf]
      let run' ← mkExpectedTypeHint (← mkEqRefl r) (← mkEq
        (mkAppN (mkConst ``pickO) #[pickE.getArg! 0, pickE.getArg! 1, pickE.getArg! 2, osE, mkConst ``True]) r)
      let conds ← mkExpectedTypeHint pf (r.getArg! 2)
      let h ← mkAppM ``pick_lit #[osE, run', conds]
      let g' ← takePick g t monadic (r.getArg! 0) (r.getArg! 1) h
      run tab hints fuel (if monadic then .ev g' else .go g')
    else if r.isAppOfArity ``PickO.more 2 then
      let a := r.getArg! 0
      let b := r.getArg! 1
      match ← knownCmp a b with
      | some p => run tab hints fuel (.lit (os.push p) g)
      | none =>
        let (g1, g2) ← g.byCases (← mkEq b a) `hlit
        run tab hints fuel (.lit os g1.mvarId)
        run tab hints fuel (.lit os g2.mvarId)
    else
      match ← stuckVar 60 r with
      | some u =>
        unless (← inferType u).isConstOf ``semanticPrimitives.v do
          throwError "mv: the match is stuck on {u}"
        for g' in ← invert g u do run tab hints fuel (.pick g')
      | none => throwError "mv: the match of{indentExpr (pickE.getArg! 1)}\nis stuck"
  | fuel+1, .ev g => g.withContext do
    let p ← evGoal g
    let prems (rule : Name) : MC Unit := do
      for m in ← evRule g rule do
        unless ← m.mvarId!.isAssigned do
          if ← isProp (← inferType m) then run tab hints fuel (.prem false m.mvarId!)
    match headName p.e with
    | ``ast.exp.Mat =>
      let s ← withReducible (whnf (p.e.getArg! 0))
      if s.isAppOf ``ast.exp.Ident then prems ``ev_matV
      else if s.isAppOf ``ast.exp.Con && (← withReducible (whnf (s.getArg! 0))).isAppOf ``Option.none then
        prems ``ev_matC
      else prems ``ev_mat
    | ``ast.exp.If => prems ``ev_if
    | ``ast.exp.Raise =>
      let some rule ← (do
        let c ← withReducible (whnf (p.e.getArg! 0))
        let n ← withReducible (whnf (c.getArg! 0))
        let r ← lookupC tab p.env n.appArg!
        let k ← whnf (← whnf r.appArg!).appArg!
        let some k := (← whnf k.appArg!).rawNatLit? | return none
        named s!"raise_{k}") | throwError "mv: unknown exception"
      prems rule
    | ``ast.exp.Handle => modify (·.push g)
    | ``ast.exp.Fun => modify (·.push g)
    | ``ast.exp.Let =>
      let a ← withReducible (whnf (p.e.getArg! 1))
      let anon := (← withReducible (whnf (p.e.getArg! 0))).isAppOf ``Option.none
      if a.isAppOf ``ast.exp.Assert then prems ``ev_assert
      else if ← isMonadic tab hints p.env a then
        -- first the bound computation, with an unknown result
        let ms ← evRule g (if anon then ``ev_letN else ``ev_let)
        let n := ms.size
        let h := ms[n-3]!.mvarId!
        h.setType (← instantiateMVars (← h.getType))
        run tab hints fuel (.call h)
        let q ← evGoal h
        let o1 ← instantiateMVars q.Q.appArg!
        match ← knownResult o1 with
        | some _ =>
          -- the result is computed: no case distinction
          let cont := ms[n-2]!.mvarId!
          let (fvs, c) ← cont.introNP 5
          let gs ← c.withContext do c.cases fvs[3]!
          for s in gs do
            run tab hints fuel (.ev s.mvarId)
          let bad := ms[n-1]!.mvarId!
          let (fvs, c) ← bad.introNP 3
          let gs ← c.withContext do c.cases fvs[2]!
          unless gs.isEmpty do throwError "mv: failure of a computation that succeeds"
        | none =>
          run tab hints fuel (.prem true ms[n-2]!.mvarId!)
          modify (·.push ms[n-1]!.mvarId!)
      else
        prems (if anon then ``ev_letP else ``ev_letQ)
    | _ =>
      if ← isMonadic tab hints p.env p.e then
        let ms ← evRule g ``ev_convR
        let n := ms.size
        let h := ms[n-2]!.mvarId!
        h.setType (← instantiateMVars (← h.getType))
        run tab hints fuel (.call h)
        modify (·.push ms[n-1]!.mvarId!)
      else
        let ms ← evRule g ``ev_ret
        let n := ms.size
        run tab hints fuel (.syn 0 ms[n-2]!.mvarId!)
        modify (·.push ms[n-1]!.mvarId!)
  | fuel+1, .call g => g.withContext do
    let p ← evGoal g
    let prems (rule : Name) : MC Unit := do
      for m in ← evRule g rule do
        unless ← m.mvarId!.isAssigned do
          if ← isProp (← inferType m) then run tab hints fuel (.prem false m.mvarId!)
    let some (f, args) ← appParts p.e | (do
      let l ← withReducible (whnf (p.e.getArg! 1))
      let i ← withReducible (whnf (l.getArg! 1))
      let w ← lookupN tab 200 p.env (i.getArg! 0)
      let op ← withReducible (whnf (p.e.getArg! 0))
      let pre := if op.isAppOf ``ast.op.Opassign then "assign_" else "deref_"
      let some rule ← named (pre ++ last (headName w)) | throwError "mv: unknown reference{indentExpr w}"
      prems rule)
    let w ← lookupN tab 200 p.env (f.getArg! 0)
    let k := args.length
    if k == 0 || k > 4 then throwError "mv: call with {k} arguments"
    let mut err : MessageData := "no fact"
    let mut done := false
    for fact in ← candidates hints w do
      let step : MC Unit := do
        let (fs, _, c) ← withReducible (forallMetaTelescopeReducing (← inferType fact))
        let c := (← instantiateMVars c).headBeta
        unless c.isApp && c.appArg! == w do throwError "other value"
        let pr := mkAppN fact fs
        let (ms, _, cc) ← forallMetaTelescope (← inferType (mkConst callNames[k-1]!))
        let n := ms.size
        let q ← evParts cc
        unless ← isDefEq q.H p.H do throwError "mv: store"
        unless ← isDefEq q.env p.env do throwError "mv: environment"
        unless ← isDefEq q.st p.st do throwError "mv: state"
        unless ← withReducible (isDefEq q.e p.e) do throwError "mv: call"
        let hm := ms[n-k-1]!
        if c.isAppOf ``ml_monad_translator.ArrowP then
          if k > 3 then throwError "mv: arity"
          let (ns, _, _) ← forallMetaTelescope (← inferType (mkConst marrNames[k-1]!))
          unless ← isDefEq (← inferType ns.back!) c do throwError "mv: other function type{indentExpr c}"
          unless ← isDefEq ns.back! pr do throwError "mv: fact"
          let h := mkAppN (mkConst marrNames[k-1]!) ns
          unless ← isDefEq (← inferType hm) (← instantiateMVars (← inferType h)) do throwError "mv: function type"
          unless ← isDefEq hm h do throwError "mv: function"
        else if c.isAppOf mapNames[k-1]! then
          unless ← isDefEq (← inferType hm) c do throwError "mv: function type"
          unless ← isDefEq hm pr do throwError "mv: function"
        else throwError "other value"
        let r := (← instantiateMVars q.Q).headBeta
        unless ← isDefEq r p.Q do throwError "mv: result{indentExpr r}\nbut expected{indentExpr p.Q}"
        closeLookup ms[n-k-2]!
        g.assign (mkAppN (mkConst callNames[k-1]!) ms)
        -- functions as arguments come last
        let mut late := #[]
        for m in ms[n-k:n] do
          let m' := m.mvarId!
          m'.setType (← instantiateMVars (← m'.getType))
          let (_, a, _) ← evalArgs m'
          if a.isAppOf ``ast.exp.Fun then late := late.push m' else run tab hints fuel (.syn 0 m')
        for m in late do
          m.setType (← instantiateMVars (← m.getType))
          run tab hints fuel (.syn 0 m)
        closeProps fs
      match ← attempt step with
      | none => done := true; break
      | some m =>
        unless (← m.toString) == "other value" do err := m
    unless done do throwError "mv: call of{indentExpr w}\n{err}"
  | fuel+1, .go g => g.withContext do
    let (_env, e, p) ← evalArgs g
    let step (rule : Name) : MC Unit := do
      let gs ← applyRule g (mkConst rule)
      for g' in gs do run tab hints fuel (.prem false g')
    let congr (inner : MVarId → MC Unit) : MC Unit := do
      unless p.isApp do throwError "mv: predicate"
      let (ms, _, c) ← forallMetaTelescope (← inferType (mkConst ``M7PartE.congrE))
      unless ← isDefEq (c.getArg! 0) (← evalArgs g).1 do throwError "mv: congr"
      unless ← isDefEq (c.getArg! 1) e do throwError "mv: congr"
      let q := c.getArg! 2
      unless ← isDefEq q.appFn! p.appFn! do throwError "mv: congr"
      unless ← isDefEq q.appArg! p.appArg! do throwError "mv: congr"
      let n := ms.size
      inner ms[n-2]!.mvarId!
      g.assign (mkAppN (mkConst ``M7PartE.congrE) ms)
      modify (·.push ms[n-1]!.mvarId!)
    match headName e with
    | ``ast.exp.Mat =>
      let s ← withReducible (whnf (e.getArg! 0))
      if hints.any (·.isConstOf ``MCUPartC.pairProj) && (← isPairMatch e) then
        let con := s.isAppOf ``ast.exp.Con
        let gs ← applyRule g (mkConst (if con then ``MCUPartC.matPairC else ``MCUPartC.matPair))
        for g' in gs do run tab hints fuel (.prem false g')
      else if s.isAppOf ``ast.exp.Ident then
        let gs ← applyRule g (mkConst ``MCUPartC.matG)
        for g' in gs do run tab hints fuel (.prem true g')
      else if s.isAppOf ``ast.exp.Con && (← withReducible (whnf (s.getArg! 0))).isAppOf ``Option.none &&
          (← withReducible (whnf (← withReducible (whnf (s.getArg! 1))).appArg!)).isAppOf ``List.cons then
        let gs ← applyRule g (mkConst ``MCUPartC.matPairC)
        for g' in gs do run tab hints fuel (.prem false g')
      else
        let gs ← applyRule g (mkConst ``M7PartE.matE)
        for g' in gs do run tab hints fuel (.prem false g')
    | ``ast.exp.If =>
      if hints.any (·.isConstOf ``direct) then
        if (← attempt (run tab hints fuel (.syn 0 g))).isNone then return
      let gs ← applyRule g (mkConst ``M7PartE.ifE)
      run tab hints fuel (.prem false gs[0]!)
      run tab hints fuel (.prem true gs[1]!)
      run tab hints fuel (.prem true gs[2]!)
    | ``ast.exp.Let =>
      let a ← withReducible (whnf (e.getArg! 1))
      let tail (rule : Name) : MC Unit := do
        let gs ← applyRule g (mkConst rule)
        run tab hints fuel (.prem false gs[0]!)
        run tab hints fuel (.prem true gs[1]!)
      if a.isAppOf ``ast.exp.Assert then
        let gs ← applyRule g (mkConst ``assertE)
        for g' in gs do run tab hints fuel (.prem true g')
      else if (e.getArg! 0).isAppOf ``Option.none then tail ``MCUPartC.letN
      else
        let abs := congr fun m => do
          let gs ← applyRule m (mkConst ``MCUPartC.subCheck) <|> applyRule m (mkConst ``M7PartE.absE)
          for g' in gs do run tab hints fuel (.prem false g')
        if (← attempt abs).isSome then tail ``M7PartE.letE
    | ``ast.exp.Fun =>
      let p' ← withReducible (whnf p)
      if p'.isAppOf ``ml_translator.Arrow then
        let gs ← applyRule g (mkConst ``M7PartE.funA)
        for g' in gs do run tab hints fuel (.prem true g')
      else if p'.isAppOf ``ml_monad_translator.ArrowP then run tab hints fuel (.syn 0 g)
      else step ``M7PartE.funE
    | ``ast.exp.Raise => modify (·.push g)
    | c =>
      if c == ``ast.exp.Log && hints.any (·.isConstOf ``andT) then
        let gs ← applyRule g (mkConst ``andT)
        run tab hints fuel (.prem false gs[0]!)
        run tab hints fuel (.prem true gs[1]!)
        modify (·.push gs[2]!)
      else if hints.any (·.isConstOf ``direct) then
        match ← attempt (run tab hints fuel (.syn 0 g)) with
        | none => return
        | some m1 =>
          unless p.isApp && !p.appArg!.getAppFn.isMVar && !p.isAppOf ``M7PartE.Ap do throwError m1
          match ← attempt (congr fun m => run tab hints fuel (.syn 0 m)) with
          | none => return
          | some _ => throwError m1
      else if p.isApp && !p.appArg!.getAppFn.isMVar && !p.isAppOf ``M7PartE.Ap then
        congr fun m => run tab hints fuel (.syn 0 m)
      else run tab hints fuel (.syn 0 g)
  | fuel+1, .syn k g => g.withContext do
    let (env, e, p) ← evalArgs g
    let step (rule : Expr) : MC Unit := do
      let gs ← applyRule g rule
      let mut late := #[]
      for g' in gs do
        let t ← instantiateMVars (← g'.getType)
        if t.isAppOf ``Eq then
          if (t.getArg! 1).isAppOf ``M7PartE.getName then run tab hints fuel (.prem false g')
          else late := late.push g'
        else if t.isForall || t.isAppOf ``ml_translator.Eval || t.isAppOf ``Exists then run tab hints fuel (.prem false g')
        else late := late.push g'
      modify (· ++ late)
    let tryAll (rules : Array Expr) : MC Unit := do
      let mut err : MessageData := "no rule"
      for r in rules do
        if r.isConstOf ``andT || r.isConstOf ``direct then continue
        match ← attempt (step r) with
        | none => return
        | some m =>
          let s ← m.toString
          unless s == "mc: rule does not match" || s.startsWith "mc: not a rule" do err := m
      throwError "mv: cannot evaluate{indentExpr e}\nas{indentExpr p}\n{err}"
    match headName e with
    | ``ast.exp.Ident =>
      let w ← lookupN tab 200 env (e.getArg! 0)
      let (ms, _, c) ← forallMetaTelescope (← inferType (mkConst ``M7PartE.varE))
      unless ← isDefEq (c.getArg! 0) env do throwError "mv: var"
      unless ← isDefEq (c.getArg! 1) e do throwError "mv: var"
      unless ← isDefEq (c.getArg! 2) p do throwError "mv: var"
      let n := ms.size
      let h := ms[n-2]!
      let ht ← instantiateMVars (← inferType h)
      unless ← isDefEq (ht.getArg! 2).appArg! w do throwError "mv: var"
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
      unless done do throwError "mv: nothing is known about the value{indentExpr w}\nfor{indentExpr p}\n{err}"
      g.assign (mkAppN (mkConst ``M7PartE.varE) ms)
    | ``ast.exp.App =>
      let op ← withReducible (whnf (e.getArg! 0))
      if op.isAppOf ``ast.op.Opapp then
        let gs ← applyRule g (mkConst ``M7PartE.apE)
        let f := (← evalArgs gs[0]!).2.1
        -- with known results: first an argument that is local data, it determines the types
        let early ← (do
          unless hints.any (·.isConstOf ``direct) do return false
          let a := (← evalArgs gs[1]!).2.1
          if a.isAppOf ``ast.exp.Ident then return (← lookupN tab 200 env (a.getArg! 0)).isFVar
          let some (_, as) ← appParts a | return false
          return !as.isEmpty && !(← as.anyM fun x => return (← withReducible (whnf x)).isAppOf ``ast.exp.Fun))
        if early || f.isAppOf ``ast.exp.Mat || f.isAppOf ``ast.exp.Fun || f.isAppOf ``ast.exp.Let then
          run tab hints fuel (.syn 0 gs[1]!)
          run tab hints fuel (.syn (k+1) gs[0]!)
        else
          run tab hints fuel (.syn (k+1) gs[0]!)
          run tab hints fuel (.syn 0 gs[1]!)
      else tryAll (hints ++ ruleNames.map mkConst)
    | ``ast.exp.Fun =>
      let p' ← withReducible (whnf p)
      let rule :=
        if p'.isAppOf ``ml_translator.Arrow then ``M7PartE.funA
        else if p'.isAppOf ``MemF then ``funMem
        else if p'.isAppOf ``ml_monad_translator.ArrowP then ``funMP
        else ``M7PartE.funE
      if rule == ``funMP then
        let [g'] ← g.apply (mkConst ``funMP) | throwError "mv: function argument"
        run tab hints fuel (.prem true g')
      else
        let known := rule == ``M7PartE.funA && hints.any (·.isConstOf ``direct) && !(← instantiateMVars p').appArg!.hasExprMVar
        for g' in ← applyRule g (mkConst rule) do run tab hints fuel (.prem known g')
    | ``ast.exp.Con =>
      let o ← withReducible (whnf (e.getArg! 0))
      if o.isAppOf ``Option.none then
        tryAll (#[mkConst ``M7PartE.pairE, mkConst ``M7PartE.unitE] ++ hints)
      else
        let some s := idString 4 o.appArg! | throwError "mv: constructor{indentExpr o}"
        let rs := match ← named ("con_" ++ conName s) with
          | some c => #[mkConst c]
          | none => #[]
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
            let some v ← (do let m ← whnf m; pure m.rawNatLit?) | throwError "mv: literal"
            let gs ← applyRule g (mkConst ``MCUPartC.litN)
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
      match ← attempt (tryAll #[mkConst ``MCUPartC.subCheck, mkConst ``M7PartE.absE]) with
      | none => return
      | some _ =>
        if (e.getArg! 0).isAppOf ``Option.none then step (mkConst ``MCUPartC.letN)
        else step (mkConst ``M7PartE.letE)
    | ``ast.exp.Mat =>
      unless ← isPairMatch e do
        if k == 0 && hints.any (·.isConstOf ``direct) && !(← instantiateMVars p).hasExprMVar then
          if (← attempt (tryAll hints)).isNone then return
          return ← run tab hints fuel (.go g)
        tryAll hints
        return
      let s ← withReducible (whnf (e.getArg! 0))
      let con := s.isAppOf ``ast.exp.Con
      let gs ← applyRule g (mkConst (if con then ``MCUPartC.matPairC else ``MCUPartC.matPair))
      for g' in gs do run tab hints fuel (.prem false g')
    | ``ast.exp.If => tryAll (hints.push (mkConst ``MCUPartC.ifG))
    | ``ast.exp.Raise => modify (·.push g)
    | _ => tryAll (hints ++ ruleNames.map mkConst)

/-- start: a closure is entered -/
def start (g : MVarId) : MetaM MVarId := do
  let (_, g) ← g.intros
  g.withContext do
    let t := (← instantiateMVars (← g.getType)).consumeMData
    let u := t.appArg!
    let u' ← (do if u.isConst then return (← unfoldDefinition? u).getD u else return u)
    unless u'.isAppOf ``semanticPrimitives.v.Closure do return g
    let enter (r : Name) : MetaM MVarId := do
      let g ← g.replaceTargetDefEq (mkApp t.appFn! u')
      let [g] ← g.apply (mkConst r) | throwError "mv: closure"
      return (← g.intros).2
    if t.isAppOf ``ml_translator.Arrow then enter ``M7PartE.clA
    else if t.isAppOf ``M7PartE.Ap then enter ``M7PartE.clE
    else if t.isAppOf ``ml_monad_translator.ArrowP then
      -- the number of arguments
      let rec arity (t : Expr) : Nat → Nat
        | 0 => 0
        | n+1 =>
          let a := t.getAppArgs
          if t.isAppOf ``ml_monad_translator.ArrowP then 1 + arity a[a.size-3]! n
          else if t.isAppOf ``ml_monad_translator.ArrowM then 1 + arity a[a.size-1]! n
          else 0
      let k := arity t 5
      let some r := #[``mcl1, ``mcl2, ``mcl3][k-1]? | throwError "mv: {k} arguments"
      enter r
    else return g

/-- equality types and shapes, by the name of the relation -/
def byName (pre : String) : Nat → MVarId → MetaM (List MVarId)
  | 0, g => return [g]
  | n+1, g => g.withContext do
    if ← (try g.assumption; pure true catch _ => pure false) then return []
    let t := (← instantiateMVars (← g.getType)).headBeta
    let mut T := t.appArg!
    if T.isLambda then T := T.eta
    let some r ← named (pre ++ last (headName T)) | return [g]
    let gs ← g.apply (mkConst r)
    let mut res := []
    for g in gs do
      let t := (← instantiateMVars (← g.getType)).headBeta
      if t.isAppOf ``Eq then g.withContext (closeLookup (mkMVar g))
      else res := res ++ (← byName pre n g)
    return res

elab "mv_eqty" : tactic => liftMetaTactic (byName "eqty_" 20)

/-- `check_shape c sa u` from a hypothesis `T x u` -/
elab "mv_shape" : tactic => liftMetaTactic fun g => g.withContext do
  let t := (← instantiateMVars (← g.getType)).headBeta
  let u := t.appArg!
  for d in ← getLCtx do
    unless d.isImplementationDetail do
      let h ← instantiateMVars d.type
      if h.isApp && h.appArg! == u then
        let s ← saveState
        try
          let c := t.getAppArgs
          let stmt ← mkAppM ``Shp #[c[c.size-3]!, c[c.size-2]!, h.appFn!.appFn!]
          let m ← mkFreshExprSyntheticOpaqueMVar stmt
          let [] ← byName "shp_" 20 m.mvarId! | throwError "mv_shape"
          g.assign (mkApp3 m h.appFn!.appArg! u d.toExpr)
          return []
        catch _ => restoreState s
  throwError "mv_shape: no shape{indentExpr t}"

elab "mv_core" "[" hs:term,* "]" : tactic => do
  let g ← start (← getMainGoal)
  let hints ← hs.getElems.mapM fun h => g.withContext do
    if h.raw.isIdent then Term.withSynthesize <| Term.elabTerm (← `(@$(⟨h.raw⟩):ident)) none
    else instantiateMVars (← Term.withSynthesize <| Term.elabTerm h none)
  let t := (← instantiateMVars (← g.getType)).consumeMData.headBeta
  let g ← g.replaceTargetDefEq t
  let tab : Table ← IO.mkRef {}
  let ((), side) ← (run tab hints 400 (.prem true g)).run #[]
  let mut rest := #[]
  for s in side do
    unless ← s.isAssigned do rest := rest.push s
  let mut left := #[]
  for s in rest do
    if ← s.isAssigned then continue
    let t := (← instantiateMVars (← s.getType)).headBeta
    s.setType t
    let mut s := s
    unless t.isAppOf ``ml_translator.Eval || t.isAppOf ``Ev || t.isAppOf ``semanticPrimitives.check_shape do
      for d in (← s.getDecl).lctx.decls.toList.reverse.reduceOption do
        let drop ← s.withContext do
          let ty ← instantiateMVars d.type
          if ty.isAppOf ``semanticPrimitives.v then return true
          unless ← isProp ty do return false
          let mut c := ty
          while c.isForall do c := c.bindingBody!
          if c.isAppOf ``ml_translator.EqualityType then return !t.isAppOf ``ml_translator.EqualityType
          if c.isAppOf ``M7PartE.Ap || c.isAppOf ``ml_translator.Arrow || c.isAppOf ``ml_monad_translator.ArrowP ||
            mapNames.any (c.isAppOf ·) then return true
          if ty.isApp && !ty.appArg!.hasLooseBVars && !ty.isAppOf ``Eq then
            return (← inferType ty.appArg!).isAppOf ``semanticPrimitives.v
          return false
        if drop then s ← s.tryClear d.fvarId
    left := left.push s
  replaceMainGoal left.toList

/-- side conditions by their form -/
elab "mv_side" : tactic => do
  let t := (← instantiateMVars (← getMainTarget)).consumeMData
  if t.isAppOf ``semanticPrimitives.check_shape then evalTactic (← `(tactic| mv_shape))
  else if t.isAppOf ``ml_translator.EqualityType then evalTactic (← `(tactic| (mv_eqty; done)))
  else if t.isAppOf ``ml_translator.Eval || t.isAppOf ``Ev then throwError "mv: evaluation"
  else evalTactic (← `(tactic| mc_side))

/-- evaluate, and solve the simple side conditions -/
macro "mv" "[" hs:term,* "]" : tactic => `(tactic| (mv_core [$hs,*] <;> try mv_side))


/-- the certificate of a function by its name: theorem `foo_v_thm` follows from `Aux.M15PartC.c_foo_v` -/
elab "mv_cert" : tactic => do
  let some (.str _ s) ← Term.getDeclName? | throwError "mv_cert: no name"
  let n := mkIdent (`_root_.Aux.M15PartC ++ Name.mkSimple ("c_" ++ (s.dropEnd 4).toString))
  evalTactic (← `(tactic| first | exact $n | (intro h; exact $n h)))
end Aux.M15PartC.Meta
