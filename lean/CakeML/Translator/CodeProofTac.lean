import Lean.Meta.Tactic.Unfold
import CakeML.Translator.CodeProof
/-! # `code_proof`: a proof that a closure computes its HOL function

The tactic walks through the code. The kind of expression chooses the lemma of `CodeProof.lean`; the function is unfolded only as far as the code asks for it. A `Mat` splits the value
into the constructors of its type, so that the `match` of the function reduces; a call uses the theorem `c_v_thm` of the called constant `c_v`. Whatever can't be decided so is left as a goal. -/
open Lean Meta Elab Tactic
initialize registerTraceClass `code_proof
namespace Aux.CodeProof.Tac

initialize relExt : SimplePersistentEnvExtension (Name × Name) (Array (Name × Name)) ←
  registerSimplePersistentEnvExtension {addEntryFn := .push, addImportedFn := fun a => a.foldl (·  ++ ·) #[]}
/-- `code_rel T R`: values of type `T` are represented by `R` (with one relation for each type argument that `R` takes) -/
elab "code_rel " t:ident r:ident : command => Command.liftCoreM do
  modifyEnv (relExt.addEntry · (← realizeGlobalConstNoOverload t, ← realizeGlobalConstNoOverload r))

initialize eqExt : SimplePersistentEnvExtension (Name × Name) (Array (Name × Name)) ←
  registerSimplePersistentEnvExtension {addEntryFn := .push, addImportedFn := fun a => a.foldl (·  ++ ·) #[]}
/-- `code_eq h`: the relation on the left of `h : A = B` is written as `B` -/
elab "code_eq " t:ident : command => Command.liftCoreM do
  let n ← realizeGlobalConstNoOverload t
  let some (_, a, _) := (← getConstInfo n).type.eq? | throwError "not an equation"
  modifyEnv (eqExt.addEntry · (a.constName!, n))
/-- `A = B` for a relation `A` with such an equation -/
def relEq? (A : Expr) : MetaM (Option (Expr × Expr)) := do
  let some c := A.constName? | return none
  let some (_, n) := (eqExt.getState (← getEnv)).find? (·.1 == c) | return none
  let p := Expr.const n []
  let some (_, _, b) := (← inferType p).eq? | return none
  return some (b, p)

/-- `…_TYPE` constants of the translation: type ↦ relation -/
initialize autoRef : IO.Ref (Option (NameMap Name)) ← IO.mkRef none
def mkAutoRel (env : Environment) : NameMap Name := Id.run do
  let mut m : NameMap Name := {}
  for (n, c) in env.constants.map₁.toList do
    if n.isInternal then continue
    let .str _ s := n | continue
    if s.endsWith "_TYPE" then
      let mut l : Array Expr := #[]; let mut t := c.type
      while t.isForall do l := l.push t.bindingDomain!; t := t.bindingBody!
      if t.isProp && l.size ≥ 2 && l.back!.isConstOf ``semanticPrimitives.v then
        if let some h := l[l.size-2]!.getAppFn.constName? then unless m.contains h do m := m.insert h n
  return m

structure Ctx where
  E : Expr
  T : Expr       -- table of constructors
  ok : Expr      -- its proof
  facts : Std.HashMap Name Name   -- value constant ↦ its theorem
  eqs : Bool := false             -- keep an equation for the result of each call (for termination)
structure St where
  look : Std.HashMap Expr (Option (Expr × Expr)) := {}
  left : Array MVarId := #[]
abbrev M := ReaderT Ctx (StateRefT St TacticM)

def ns (n : Name) : Name := `Aux.CodeProof ++ n
/-- weak head normal form by the kernel (quick for lookups in large environments) -/
def kwhnf (e : Expr) : MetaM Expr := do ofExceptKernelException (Kernel.whnf (← getEnv) (← getLCtx) (← instantiateMVars e))
def note (s : String) : MetaM Unit := do
  if let some f ← IO.getEnv "CP_DBG" then
    let h ← IO.FS.Handle.mk f .append
    h.putStrLn s!"  {← IO.monoMsNow} {s}"
def rflOf (t a : Expr) : Expr := mkApp2 (.const ``Eq.refl [1]) t a

/-- an auxiliary theorem `a = b` (closed terms) that the kernel checks at once -/
def auxEq (t a b : Expr) : MetaM Expr := do
  let ty := mkApp3 (.const ``Eq [1]) t a b
  let nm ← mkAuxDeclName `code
  addDecl (.thmDecl {name := nm, levelParams := [], type := ty, value := rflOf t a})
  return .const nm []

def nameLit? (e : Expr) : Option String := match e.find? (·.isStringLit) with
  | some (.lit (.strVal s)) => some s
  | _ => none
/-- an identifier as text, however its type is written -/
partial def idText (i : Expr) : String :=
  if i.isAppOfArity ``«namespace».id.Long 4 then (nameLit? i.appFn!.appArg!).getD "?" ++ "." ++ idText i.appArg! else (nameLit? i.appArg!).getD "?"
/-- Modules that keep shared tables of lookups. Two modules that don't import each other may both need a table, so each name ends with the module that made it. -/
def tableMods : List Name := [`CodeLookups, `CompilerCodeLookups, `CompilerCodeRules, `CompilerCommonProgThms1, `CompilerCommonProgThms2, `CompilerCommonProgThms3, `CompilerCommonProgThms4, `CompilerCommonProgThms5, `FrontCodeRules]
/-- the name of a stored table or lookup: the one that exists already, or a new one of this module -/
def stored (env : Environment) (n : Name) : Name :=
  let mine := n ++ (match env.mainModule with | .str _ s => .str .anonymous s | m => m)
  if env.contains mine then mine else match tableMods.find? fun m => env.contains (n ++ m) with | some m => n ++ m | none => mine
/-- the name under which the lookup of `i` in `E` is stored, so that other theorems can use it -/
def lkName (env : Environment) (E : Expr) (cons : Bool) (i : Expr) : Name :=
  stored env (ns (.str `lk s!"{if cons then "c" else "v"}_{hash (toString E)}_{idText i}"))

/-- what the definition of the environment `E` says about `i`, read from its text (a hint, the kernel proves it afterwards) -/
partial def scan (E : Expr) (cons : Bool) (i : Expr) : MetaM (Option Expr) := do
  let some n := nameLit? i.appArg! | return none     -- the last name
  let mut E := E; let mut i := i
  repeat
    let long := i.isAppOfArity ``«namespace».id.Long 4
    let key := if long then nameLit? i.appFn!.appArg! else nameLit? i.appArg!
    let a := E.getAppArgs
    if E.isAppOfArity ``ml_prog.write 3 then
      if !cons && !long && nameLit? a[0]! == key then return some a[1]!
      E := a[2]!
    else if E.isAppOfArity ``ml_prog.write_cons 3 then
      if cons && !long && nameLit? a[0]! == key then return some a[1]!
      E := a[2]!
    else if E.isAppOfArity ``ml_prog.write_mod 3 then
      if long && nameLit? a[0]! == key then E := a[1]!; i := i.appArg! else E := a[2]!
    else if E.isAppOfArity ``ml_prog.merge_env 2 then
      if let some r ← scan a[0]! cons i then return some r
      E := a[1]!
    else
      let _ := n
      let some E' := (← getEnv).find? (E.getAppFn.constName?.getD .anonymous) |>.bind (·.value?) | return none
      if E'.isAppOf ``semanticPrimitives.sem_env.mk || !E.isConst then break
      E := E'
  -- the initial environment
  let f ← mkAppM (if cons then ``semanticPrimitives.sem_env.c else ``semanticPrimitives.sem_env.v) #[E]
  let w ← kwhnf (← mkAppM (ns `look) #[f, i])
  return if w.isAppOfArity ``Option.some 2 then some w.appArg! else none

/-- the name `Short (implode (lit "…"))` as a number, its characters as digits to the base 256 -/
def nameNat (s : String) : Nat := s.toList.reverse.foldl (fun n c => 256 * n + c.toNat) 0
/-- the values (or constructors) that `E` binds, in their order; `none` if `E` is built in a way not known here -/
partial def writes (E : Expr) (cons := false) : MetaM (Option (Array (String × Expr))) := do
  let mut E := E; let mut r := #[]
  repeat
    let a := E.getAppArgs
    if E.isAppOfArity ``ml_prog.write 3 || E.isAppOfArity ``ml_prog.write_cons 3 then
      if E.isAppOf ``ml_prog.write_cons == cons then
        let some n := nameLit? a[0]! | return none
        r := r.push (n, a[1]!)
      E := a[2]!
    else if E.isAppOfArity ``ml_prog.write_mod 3 then E := a[2]!
    else if E.isAppOfArity ``ml_prog.merge_env 2 then
      let some x ← writes a[0]! cons | return none
      r := r ++ x; E := a[1]!
    else if E.isConst then
      if E.isConstOf ``ml_prog.empty_env then return some r
      if E.isConstOf ``ml_prog.init_env then return if cons then none else some r
      let some E' := (← getEnv).find? E.constName! |>.bind (·.value?) | return none
      E := E'
    else return none
  return none
/-- lookups in an environment that is a chain of `write`s: one table with numbers in place of the names. With `miss` the names that aren't bound are stored too -/
def storeTab (E : Expr) (is : Array Expr) (cons := false) (miss := false) : MetaM Bool := do
  let some t ← writes E cons | return false
  let e ← mkAppM (if cons then ``semanticPrimitives.sem_env.c else ``semanticPrimitives.sem_env.v) #[E]
  let vT := (← whnfR (← inferType e)).appArg!
  let pT := mkApp2 (.const ``Prod [0, 0]) (.const ``Nat []) vT
  let tb := t.foldr (fun (n, x) l => mkApp3 (.const ``List.cons [0]) pT (mkApp4 (.const ``Prod.mk [0, 0]) (.const ``Nat []) vT (mkRawNatLit (nameNat n)) x) l) (.app (.const ``List.nil [0]) pT)
  let tn := stored (← getEnv) (ns (.str `tbl s!"{if cons then "c" else "v"}_{hash (toString E)}")); let hnm := tn ++ `eq
  unless (← getEnv).contains tn do addDecl (.defnDecl {name := tn, levelParams := [], type := .app (.const ``List [0]) pT, value := tb, hints := .abbrev, safety := .safe})
  let w ← kwhnf e
  unless w.isAppOfArity ``«namespace».«namespace».Bind 5 do return false
  let bd := mkApp2 w.appFn!.appFn! (← mkAppM (ns `tab) #[.const tn []]) w.appArg!
  unless (← getEnv).contains hnm do
    let t ← inferType e
    addDecl (.thmDecl {name := hnm, levelParams := [], type := mkApp3 (.const ``Eq [1]) t e bd, value := rflOf t e})
  let hn := Expr.const hnm []
  let tr := rflOf (.const ``Bool []) (.const ``Bool.true [])
  for i in is do
    if (← getEnv).contains (lkName (← getEnv) E cons i) then continue
    let some n := nameLit? i | continue
    let k := mkRawNatLit (nameNat n)
    let l ← mkAppM (ns `look) #[e, i]
    match t.find? (·.1 == n) with
    | none =>
      if miss then
        let pf := mkAppN (.const (ns `look_miss) []) #[vT, e, .const tn [], w.appArg!, hn, k, tr, tr]
        addDecl (.thmDecl {name := lkName (← getEnv) E cons i, levelParams := [], type := ← mkEq l (.app (.const ``Option.none [0]) vT), value := pf})
    | some (_, x) =>
      let x ← if cons then do
          let p ← kwhnf x
          pure (mkApp2 p.appFn!.appFn! (← kwhnf p.appFn!.appArg!) (← kwhnf p.appArg!))
        else pure x
      let some' ← mkAppM ``Option.some #[x]
      let pf := mkAppN (.const (ns `look_tab) []) #[vT, e, .const tn [], w.appArg!, hn, k, x, tr, rflOf (← inferType some') some']
      addDecl (.thmDecl {name := lkName (← getEnv) E cons i, levelParams := [], type := ← mkEq l some', value := pf})
  return true

/-- the environment of module `m` in `E` -/
partial def scanMod (E : Expr) (m : Expr) : MetaM (Option Expr) := do
  let mut E := E
  repeat
    let a := E.getAppArgs
    if E.isAppOfArity ``ml_prog.write_mod 3 then
      if nameLit? a[0]! == nameLit? m then return some a[1]! else E := a[2]!
    else if E.isAppOfArity ``ml_prog.write 3 || E.isAppOfArity ``ml_prog.write_cons 3 then E := a[2]!
    else if E.isAppOfArity ``ml_prog.merge_env 2 then
      if let some r ← scanMod a[0]! m then return some r
      E := a[1]!
    else
      let some E' := (← getEnv).find? (E.getAppFn.constName?.getD .anonymous) |>.bind (·.value?) | return none
      if E'.isAppOf ``semanticPrimitives.sem_env.mk || !E.isConst then break
      E := E'
  return none

/-- several lookups in one environment: one declaration for all of them, so that the kernel reads the text of the environment once -/
def storeIn (cons : Bool) (E : Expr) (is : Array Expr) : MetaM Unit := do
  let f ← mkAppM (if cons then ``semanticPrimitives.sem_env.c else ``semanticPrimitives.sem_env.v) #[E]
  let mut eqs : Array (Expr × Expr × Expr × Expr) := #[]
  for i in is do
    if (← getEnv).contains (lkName (← getEnv) E cons i) then continue
    let some x ← scan E cons i | logWarning m!"{i} isn't bound"; continue
    let x ← if cons then do
        let p ← kwhnf x
        pure (mkApp2 p.appFn!.appFn! (← kwhnf p.appFn!.appArg!) (← kwhnf p.appArg!))
      else pure x
    let lhs ← mkAppM (ns `look) #[f, i]
    eqs := eqs.push (i, ← inferType lhs, lhs, ← mkAppM ``Option.some #[x])
  let mut ty := Expr.const ``True []; let mut pf := Expr.const ``True.intro []
  for (_, t, a, b) in eqs.reverse do
    let e := mkApp3 (.const ``Eq [1]) t a b
    pf := mkApp4 (.const ``And.intro []) e ty (rflOf t a) pf
    ty := mkApp2 (.const ``And []) e ty
  let t0 ← IO.monoMsNow
  let nm ← mkAuxDeclName `lookups
  addDecl (.thmDecl {name := nm, levelParams := [], type := ty, value := pf})
  let mut p := Expr.const nm []
  for (i, t, a, b) in eqs do
    let e := mkApp3 (.const ``Eq [1]) t a b
    let r := ty.appArg!
    addDecl (.thmDecl {name := lkName (← getEnv) E cons i, levelParams := [], type := e, value := mkApp3 (.const ``And.left []) e r p})
    p := mkApp3 (.const ``And.right []) e r p; ty := r

/-- the lookups `Long m j` go through the environment `M` of the module: `look E.v (Long m j) = look M.v j` for every `j` -/
def storeMod (cons : Bool) (E : Expr) (m : Expr) (is : Array Expr) : MetaM Unit := do
  let some M ← scanMod E m | logWarning m!"no module {m}"
  let p := if cons then ``semanticPrimitives.sem_env.c else ``semanticPrimitives.sem_env.v
  let f ← mkAppM p #[E]; let g ← mkAppM p #[M]
  let js := is.map (·.appArg!)
  if !(← storeTab M js cons) then storeIn cons M js
  let t0 ← IO.monoMsNow
  let some i0 := is[0]? | return
  let nm ← mkAuxDeclName `module
  let ty ← withLocalDeclD `j (← inferType i0.appArg!) fun j => do
    mkForallFVars #[j] (← mkEq (← mkAppM (ns `look) #[f, .app i0.appFn! j]) (← mkAppM (ns `look) #[g, j]))
  let pf ← withLocalDeclD `j (← inferType i0.appArg!) fun j => do
    let l ← mkAppM (ns `look) #[g, j]; mkLambdaFVars #[j] (rflOf (← inferType l) l)
  addDecl (.thmDecl {name := nm, levelParams := [], type := ty, value := pf})
  for i in is do
    let some (.thmInfo c) := (← getEnv).find? (lkName (← getEnv) M cons i.appArg!) | continue
    let pf ← mkEqTrans (.app (.const nm []) i.appArg!) (.const c.name [])
    let l ← mkAppM (ns `look) #[f, i]
    addDecl (.thmDecl {name := lkName (← getEnv) E cons i, levelParams := [], type := ← mkEq l c.type.appArg!, value := pf})

/-- the lookup of `i` in `E.v` or `E.c`: value and proof. A merged environment is split, because the parts are shared by many closures -/
partial def lookIn (E : Expr) (cons : Bool) (i : Expr) : MetaM (Option (Expr × Expr)) := do
  let env ← getEnv
  let nm := lkName (← getEnv) E cons i
  if let some c := env.find? nm then
    return if c.type.appArg!.isAppOfArity ``Option.some 2 then some (c.type.appArg!.appArg!, .const nm []) else none
  let f ← mkAppM (if cons then ``semanticPrimitives.sem_env.c else ``semanticPrimitives.sem_env.v) #[E]
  let lhs ← mkAppM (ns `look) #[f, i]
  if i.isAppOfArity ``«namespace».id.Long 4 then
    storeMod cons E i.appFn!.appArg! #[i]
    if let some c := (← getEnv).find? nm then return some (c.type.appArg!.appArg!, .const nm [])
  if E.isAppOfArity ``ml_prog.merge_env 2 then
    let a := E.appFn!.appArg!; let b := E.appArg!
    let fa ← mkAppM (if cons then ``semanticPrimitives.sem_env.c else ``semanticPrimitives.sem_env.v) #[a]
    let la ← mkAppM (ns `look) #[fa, i]
    let mut h1? := none
    let mut w := la
    if i.isAppOfArity ``«namespace».id.Short 3 then
      if ← (storeTab a #[i] cons (miss := true) <|> pure false) then
        if let some c := (← getEnv).find? (lkName (← getEnv) a cons i) then w := c.type.appArg!; h1? := some (Expr.const c.name [])
    if h1?.isNone then w ← kwhnf la
    if w.isAppOfArity ``Option.some 2 then
      let some (x, p) ← lookIn a cons i | return none
      return some (x, mkAppN (.const (ns (if cons then `mc_l else `mv_l)) []) #[a, b, i, x, p])
    let some (x, p) ← lookIn b cons i | return none
    let bo := Expr.const ``Bool []
    let h1 := h1?.getD (rflOf (← inferType la) w)
    let h2 := rflOf bo (.const ``Bool.false [])
    return some (x, mkAppN (.const (ns (if cons then `mc_r else `mv_r)) []) #[a, b, i, x, h1, h2, p])
  if i.isAppOfArity ``«namespace».id.Short 3 then
    if ← (storeTab E #[i] cons <|> pure false) then
      if let some c := (← getEnv).find? nm then return some (c.type.appArg!.appArg!, .const nm [])
  let w ← kwhnf lhs
  if w.isAppOfArity ``Option.some 2 then
    let x := w.appArg!
    let x ← if cons then do
        let p ← kwhnf x    -- (l, stamp)
        let l ← kwhnf p.appFn!.appArg!; let s ← kwhnf p.appArg!
        pure (mkApp2 p.appFn!.appFn! l s)
      else pure x
    return some (x, ← auxEq (← inferType lhs) lhs (mkApp w.appFn! x))
  return none

def global (E : Expr) (cons : Bool) (i : Expr) : StateRefT St TacticM (Option (Expr × Expr)) := do
  let k := mkApp (.const (if cons then `c else `v) []) i
  if let some r := (← get).look[k]? then return r
  note s!"look {k}"
  let r ← lookIn E cons i
  note "found"
  modify fun s => {s with look := s.look.insert k r}
  return r

/-- `code_lookup_con E [i, …]`: these lookups are stored for later theorems -/
def storeLookups (cons : Bool) (E : Term) (is : Syntax.TSepArray `term ",") : Command.CommandElabM Unit := Command.liftTermElabM do
  let E ← instantiateMVars (← Term.elabTermEnsuringType E (some (← mkAppM ``semanticPrimitives.sem_env #[.const ``semanticPrimitives.v []])))
  let mut top := #[]; let mut mods : Array (Expr × Array Expr) := #[]
  for i in is.getElems do
    let i ← instantiateMVars (← Term.elabTermAndSynthesize i none)
    if (← getEnv).contains (lkName (← getEnv) E cons i) then continue
    if i.isAppOfArity ``«namespace».id.Long 4 then
      let m := i.appFn!.appArg!
      match mods.findIdx? (·.1 == m) with
      | some k => mods := mods.modify k fun (a, b) => (a, b.push i)
      | none => mods := mods.push (m, #[i])
    else top := top.push i
  if !top.isEmpty then unless ← storeTab E top cons do storeIn cons E top
  for (m, l) in mods do storeMod cons E m l

elab "code_lookup_con " E:term:max "[" is:term,* "]" : command => storeLookups true E is
elab "code_lookup_val " E:term:max "[" is:term,* "]" : command => storeLookups false E is

partial def conIds (e : Expr) (acc : Std.HashSet Expr := {}) : Std.HashSet Expr := Id.run do
  let mut a := acc
  if e.isAppOf ``ast.pat.Pcon && e.getAppNumArgs == 2 then
    let o := e.appFn!.appArg!
    if o.isAppOfArity ``Option.some 2 then a := a.insert o.appArg!
  match e with
  | .app f x => return conIds x (conIds f a)
  | .lam _ _ b _ => return conIds b a
  | _ => return a

/-- the relation for values of type `t` -/
partial def relOf (t : Expr) : MetaM Expr := do
  let t ← instantiateMVars t
  let try1 (t : Expr) : MetaM (Option Expr) := do
    let some h := t.getAppFn.constName? | return none
    let env ← getEnv
    let o ← match (relExt.getState env).reverse.find? (·.1 == h) with
      | some (_, r) => pure (some r)
      | none => do
        if (← autoRef.get).isNone then autoRef.set (some (mkAutoRel env))
        pure ((← autoRef.get).get!.find? h)
    let some r := o | return none
    let rc ← mkConstWithFreshMVarLevels r
    let (ms, _, _) ← forallMetaTelescopeReducing (← inferType rc)
    -- type arguments first, then a relation for each of them, then value and representation
    let mut e := rc
    for m in ms do
      let ty ← inferType m
      if ty.isSort then e := mkApp e m
      else if ← isProp ty then e := mkApp e m
      else if (← instantiateMVars ty).isArrow && (ms.size - (← instantiateMVars e).getAppNumArgs > 2) then e := mkApp e m
      else break
    let ety ← inferType e
    let .forallE _ d _ _ ← whnf ety | return none
    unless ← isDefEq d t do return none
    let mut args := #[]
    for a in (← instantiateMVars e).getAppArgs do
      if a.isMVar then
        let .forallE _ d _ _ ← whnf (← inferType a) | return none
        args := args.push (← relOf d)
      else args := args.push a
    return some (mkAppN (← instantiateMVars e).getAppFn args)
  if let some r ← try1 t then return r
  if t.isFVar then
    for d in ← getLCtx do
      if let .forallE _ a (.forallE _ b (.sort .zero) _) _ := d.type then
        if a == t && b.isConstOf ``semanticPrimitives.v then return d.toExpr
  match t with
  | .forallE _ a b _ => mkAppM ``ml_translator.Arrow #[← relOf a, ← relOf b]
  | _ =>
    let t' ← withReducible (whnf t)
    if t' != t then relOf t' else
      if let some t' ← unfoldDefinition? t then relOf t' else throwError "no relation is known for the type {t}"

def splitP (P : Expr) : MetaM (Expr × Expr) := do
  let P ← instantiateMVars P
  match P with
  | .app T r => return (T, r)
  | _ => throwError "unexpected postcondition {P}"

/-- beta, `match` on constructors and projections at the head, but no `let` and no definition -/
partial def headR (r : Expr) : MetaM Expr := do
  let r ← instantiateMVars r
  let r ← withConfig (fun c => {c with zeta := false, zetaDelta := false, etaStruct := .none}) (whnfCore r)
  -- another name for a variable
  if let .letE _ _ v b _ := r then if v.isFVar then return ← headR (b.instantiate1 v)
  -- `(a, b).2`
  if let some n := r.getAppFn.constName? then if let some i := (← getEnv).getProjectionFnInfo? n then
    if let some a := r.getAppArgs[i.numParams]? then
      let a ← headR a
      if let some cv ← isConstructorApp? a then
        return ← headR ((a.getAppArgs[cv.numParams + i.i]!).beta (r.getAppArgs.extract (i.numParams + 1) r.getAppNumArgs))
  return r

/-- `(a, b).2` is `b`; nothing else is changed -/
def projR (r : Expr) : MetaM Expr := do
  let r ← instantiateMVars r
  let some n := r.getAppFn.constName? | return r
  let some i := (← getEnv).getProjectionFnInfo? n | return r
  let some a := r.getAppArgs[i.numParams]? | return r
  if (← isConstructorApp? (← headR a)).isSome then headR r else return r
def isCtl (r : Expr) : MetaM Bool := do
  if r.isLet || r.isAppOf ``_root_.ite then return true
  let some n := r.getAppFn.constName? | return false
  return (← isMatcher n) || n.isStr && n.getString! == "casesOn" || (← isConstructorApp? r).isSome
/-- one definition at the head is unfolded -/
def step? (r : Expr) : MetaM (Option Expr) := do
  if r.isLet || !r.getAppFn.isConst then return none
  if ← isCtl r then return none
  let some r' := (← getEnv).find? r.getAppFn.constName! |>.bind fun c => if c.hasValue then some ((c.instantiateValueLevelParams! r.getAppFn.constLevels!).beta r.getAppArgs) else none | return none
  return some (← headR r'.headBeta)
/-- the function's head as a `let`, a `match`, an `if` or a constructor -/
partial def ctl (r : Expr) : MetaM Expr := do
  let r ← headR r
  match ← step? r with
  | some r' => ctl r'
  | none => return r

def primLemmas : List Name := [``Aux.CodeProof.Eval_n2w64, ``ml_translator.Eval_NUM_ADD, ``ml_translator.Eval_NUM_SUB, ``ml_translator.Eval_NUM_MULT, ``ml_translator.Eval_NUM_DIV, ``ml_translator.Eval_NUM_MOD,
  ``ml_translator.Eval_NUM_EQ, ``ml_translator.Eval_NUM_LESS, ``ml_translator.Eval_NUM_LESS_EQ, ``ml_translator.Eval_NUM_GREATER, ``ml_translator.Eval_INT_ADD, ``ml_translator.Eval_INT_EQ,
  ``ml_translator.Eval_INT_LESS, ``ml_translator.Eval_str_eq, ``ml_translator.Eval_char_eq, ``ml_translator.Eval_BOOL_EQ, ``ml_translator.Eval_Bool_Not, ``ml_translator.Eval_Equality,
  ``ml_translator.Eval_mlstring_lt, ``ml_translator.Eval_vector, ``ml_translator.Eval_Ord, ``ml_translator.Eval_Chr, ``ml_translator.Eval_strsub, ``ml_translator.Eval_strlen]

def leave (g : MVarId) : M Unit := modify fun s => {s with left := s.left.push g}

/-- close `a = b`: by computation or by simplification with what is known about conditions -/
def eqGoal (g : MVarId) : M Unit := g.withContext do
  let some (_, a, b) := (← g.getType).eq? | leave g
  let ok ← try withTransparency .instances (isDefEq a b) catch _ => pure false
  if ok then g.assign (← mkEqRefl a); return
  trace[code_proof] "equation {a}\n = {b}"
  let ok ← tryCatchRuntimeEx (withTheReader Core.Context (fun c => {c with maxHeartbeats := 20000000}) (withCurrHeartbeats (withTransparency .default (isDefEq a b)))) fun _ => pure false
  if ok then g.assign (← mkEqRefl a) else leave g

/-- open `h : A x w`: existentials and conjunctions, and `w := …` -/
partial def openH (g : MVarId) (h : FVarId) (top := true) : MetaM MVarId := g.withContext do
  -- only the constructor of the value itself is opened, the relations of its parts stay
  let t ← instantiateMVars (← h.getType)
  let t0 := t
  let t ← if top then whnfD t else pure t
  if t.isApp && t.appFn!.isApp then
    if let some (b, p) ← relEq? t.appFn!.appFn! then
      let x := t.appFn!.appArg!; let w := t.appArg!
      return (← g.replaceLocalDecl h (mkApp2 b x w) (← mkCongrFun (← mkCongrFun p x) w)).mvarId
  -- a relation of a recursive type can be defined by recursion on the size, which `whnfD` doesn't unfold
  if top && !(t.isAppOf ``Exists || t.isAppOf ``And || t.isAppOf ``Eq) then
    if let some c := t0.getAppFn.constName? then
      let r ← Lean.Meta.unfold t0 c
      if let some pf := r.proof? then
        let q ← g.replaceLocalDecl h r.expr pf
        return ← openH q.mvarId q.fvarId false
  if t.isAppOf ``Exists || t.isAppOf ``And then
    let #[s] ← g.cases h | throwError "cases"
    let mut g := s.mvarId
    for f in s.fields do
      if f.isFVar then
        let isP ← g.withContext do isProp (← inferType f)
        if isP then g ← openH g f.fvarId! false
    return g
  if let some (_, a, b) := t.eq? then
    if a.isFVar || b.isFVar then
      let (h', g) ← do
        let g' ← g.replaceLocalDeclDefEq h t
        pure (h, g')
      try let (_, g) ← substCore g h' (symm := !a.isFVar |> not) (clearH := true); return g
      catch _ => return (← subst g h')
  return g

/-- development: each step on the error output -/
initialize dbgRef : IO.Ref Bool ← do IO.mkRef ((← IO.getEnv "CP_DBG").isSome)

mutual
/-- prove `Eval (EV L E) e P`; `P` may contain metavariables, which the proof determines -/
partial def chk (g : MVarId) : M Unit := g.withContext do
  if ← dbgRef.get then
    let #[_, e, P] := (← instantiateMVars (← g.getType)).getAppArgs | pure ()
    let f ← ppExpr (← instantiateMVars P)
    let h ← IO.FS.Handle.mk ((← IO.getEnv "CP_DBG").getD "/tmp/cp.log") .append
    h.putStrLn s!"{← IO.monoMsNow} {e.getAppFn} {if e.isAppOf ``ast.exp.App then toString (e.appArg!.appFn!) |>.take 300 |>.toString else ""} : {(toString f).take 300}"
  let ty ← instantiateMVars (← g.getType)
  let #[env, e, P] := ty.getAppArgs | throwError "no Eval goal: {ty}"
  let L := env.appFn!.appArg!
  let e ← whnfR e
  let (T, r) ← splitP P
  if let some (b, p) ← relEq? T then
    let m ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``ml_translator.Eval #[env, e, mkApp b r])
    g.assign (← mkAppM (ns `castP) #[m, ← mkEqSymm (← mkCongrFun p r)])
    chk m.mvarId!; return
  match e.getAppFn.constName? with
  | some ``ast.exp.Fun => do
    let r ← instantiateMVars r
    let T ← whnfR T
    let #[_, _, a, b] := T.getAppArgs | throwError "a function has relation {T}"
    -- `Eq a y`: the function is only known at `y`
    let known := if a.isAppOfArity ``ml_translator.Eq 3 then some a.appArg! else none
    let [g1] ← (← g.replaceTargetDefEq (mkApp ty.appFn! (mkApp T r))).apply (← mkConstWithFreshMVarLevels (ns (if known.isSome then `fnEq else `fn))) | throwError "fn"
    let (x, g1) ← match known with
      | some y => pure (y, g1)
      | none => do let (x, g1) ← g1.intro `x; pure (.fvar x, g1)
    let (_, g1) ← g1.intro `w; let (_, g1) ← g1.intro `h
    g1.withContext do
      let f ← headR (r.beta #[x])
      let g1 ← g1.replaceTargetDefEq (mkApp (← instantiateMVars (← g1.getType)).appFn! (mkApp b f))
      chk g1
  | some ``ast.exp.Let => do
    if let some pf ← oom? env e T r then g.assign pf; return
    if (← whnfR T).isConstOf ``ml_translator.NUM then
      if let some pf ← subCode? env e r then
        let s := (← inferType pf).appArg!.appArg!
        let r ← instantiateMVars r
        if ← withTransparency .instances (isDefEq s r) then g.assign pf else
          let h ← mkFreshExprSyntheticOpaqueMVar (← mkEq s r)
          g.assign (← mkAppM (ns `cast) #[pf, h]); eqGoal h.mvarId!
        return
      if let some pf ← absCode? env e then
        let some r' := (← inferType pf).getAppArgs[2]?.map (·.appArg!) | throwError "abs"
        let h ← mkFreshExprSyntheticOpaqueMVar (← mkEq r' r)
        g.assign (← mkAppM (ns `cast) #[pf, h]); if r.getAppFn.isMVar then h.mvarId!.assign (← do discard <| isDefEq r r'; mkEqRefl r') else eqGoal h.mvarId!
        return
    let r ← ctl r
    let e1 := e.appFn!.appArg!
    let (A, s, pf, F) ← do
      match r with
      | .letE n t v b _ => do
        let F := Expr.lam n t (mkApp T b) .default
        match e1.getAppFn.constName? with
        | some ``ast.exp.App | some ``ast.exp.Ident =>
          let (A, s, pf) ← syn env e1 (some (← mkFreshExprMVar (some (← mkArrow t (← mkArrow (.const ``semanticPrimitives.v []) (mkSort 0)))), v))
          if s.isAppOf ``mlstring.empty_ffi && !v.isAppOf ``mlstring.empty_ffi then
            -- the function has lost this unused `let`
            pure (A, s, pf, .lam `x (← inferType s) (mkApp T r) .default)
          else if ← withTransparency .instances (isDefEq s v) then pure (A, s, pf, F) else
            let h ← mkFreshExprSyntheticOpaqueMVar (← mkEq s v); eqGoal h.mvarId!
            pure (A, v, ← mkAppM (ns `cast) #[pf, h], F)
        | _ =>
          let A ← relOf t
          let m ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``ml_translator.Eval #[env, e1, mkApp A v])
          chk m.mvarId!
          pure (A, v, m, F)
      | _ => do
        let (A, s, pf) ← synAny env e1
        let b ← kabstract r s
        pure (A, s, pf, .lam `x (← inferType s) (mkApp T b) .default)
    let pr := mkAppN (.const (ns (if (← read).eqs then `letEE else `letE)) []) #[← inferType s, A, F, s, L, (← read).E, e.getAppArgs[0]!.appArg!, e1, e.appArg!, pf]
    let .forallE _ d _ _ ← inferType pr | throwError "letE"
    let m ← mkFreshExprSyntheticOpaqueMVar d
    g.assign (← mkExpectedTypeHint (mkApp pr m) ty)
    let (_, g1) ← m.mvarId!.introN 3 [`x, `w, `h]
    let g1 ← if (← read).eqs then pure (← g1.intro `he).2 else pure g1
    chk (← tidy g1)
  | some ``ast.exp.Mat => do
    -- for variables the function isn't unfolded yet: the code may only repeat a test
    let r0 ← headR r
    let a := e.appFn!.appArg!; let rows := e.appArg!
    let c ← read
    let k := rflOf (.const ``Bool []) (.const ``Bool.true [])
    -- a local variable: its value is split where it stands
    if a.isAppOf ``ast.exp.Ident && a.appArg!.isAppOfArity ``«namespace».id.Short 3 then
      let n := a.appArg!.appArg!
      let l := mkApp3 (.const (ns `alook) []) (.const ``semanticPrimitives.v []) L n
      let w ← kwhnf l
      if w.isAppOfArity ``Option.some 2 then
        let w := w.appArg!
        let (_, x, pf) ← syn env a
        let x ← whnfR (← instantiateMVars x)
        if x.isFVar || (← isConstructorApp? x).isSome then
          let pr := mkAppN (.const (ns `matV) []) #[L, c.E, n, w, rows, mkApp T r0, c.T, c.ok, k, rflOf (mkApp (.const ``Option [0]) (.const ``semanticPrimitives.v [])) l]
          let .forallE _ d _ _ ← inferType pr | throwError "matV"
          let m ← mkFreshExprSyntheticOpaqueMVar d
          g.assign (← mkExpectedTypeHint (mkApp pr m) ty)
          if x.isFVar then
            -- the hypothesis about the value
            let some h := pf.getAppArgs.back?.bind (·.fvarId?) | throwError "hypothesis"
            split1 m.mvarId! x.fvarId! h
          else row1 m.mvarId!
          return
    -- a tuple of variables that the function matches one by one
    if let some (w, pf, xs) ← tuple? env a then
      let pr := mkAppN (.const (ns `matT) []) #[L, c.E, a, w, rows, mkApp T r0, c.T, c.ok, k, pf]
      let .forallE _ d _ _ ← inferType pr | throwError "matT"
      let m ← mkFreshExprSyntheticOpaqueMVar d
      g.assign (← mkExpectedTypeHint (mkApp pr m) ty)
      splitAll m.mvarId! xs
      return
    let r ← ctl r
    let known : Option Expr ← match a.getAppFn.constName? with
      | some ``ast.exp.App | some ``ast.exp.Ident => pure none
      | _ => do
        let some m ← matchMatcherApp? r | pure none
        pure (if m.discrs.size == 1 then some m.discrs[0]! else none)
    let (A, s, pf) ← match known with
      | some d => do
        let A ← relOf (← inferType d)
        let m ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``ml_translator.Eval #[env, a, mkApp A d])
        chk m.mvarId!; pure (A, d, m)
      | none => synAny env a
    let F := Expr.lam `x (← inferType s) (mkApp T (← kabstract r s)) .default
    let pr := mkAppN (.const (ns (if c.eqs then `matE else `mat)) []) #[← inferType s, A, F, s, L, c.E, a, rows, c.T, c.ok, k, pf]
    let .forallE _ d _ _ ← inferType pr | throwError "mat"
    let m ← mkFreshExprSyntheticOpaqueMVar d
    g.assign (← mkExpectedTypeHint (mkApp pr m) ty)
    let (fs, g1) ← m.mvarId!.introN 3 [`x, `w, `h]
    let g1 ← if c.eqs then pure (← g1.intro `he).2 else pure g1
    split1 g1 fs[0]! fs[2]!
  | some ``ast.exp.If => do
    let #[a, _, _] := e.getAppArgs | throwError "If"
    let r ← headR r
    if r.getAppFn.isMVar then
      let (_, s, pf) ← synIf env e (some T)
      unless ← isDefEq r s do throwError "value"
      g.assign pf; return
    let r ← ctl r
    if r.isAppOfArity ``_root_.ite 5 then
      let ra := r.getAppArgs
      let m ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``ml_translator.Eval #[env, a, mkApp (.const ``ml_translator.BOOL []) ra[1]!])
      chk m.mvarId!
      let #[a, b, c] := e.getAppArgs | throwError "If"
      let p := ra[1]!
      let side (first : Bool) : M Expr := withLocalDeclD `hc (if first then p else mkNot p) fun h => do
        let eqn := mkApp6 (.const (if first then ``if_pos else ``if_neg) r.getAppFn.constLevels!) p ra[2]! h ra[0]! ra[3]! ra[4]!
        let q ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``ml_translator.Eval #[env, if first then b else c, mkApp T (if first then ra[3]! else ra[4]!)])
        chk q.mvarId!
        mkLambdaFVars #[h] (← mkAppM (ns `cast) #[q, ← mkEqSymm eqn])
      let s1 ← side true; let s2 ← side false
      g.assign (mkAppN (.const (ns `ite) []) #[p, P, L, (← read).E, a, b, c, m, s1, s2])
    else
      -- the code repeats a test that the function has made before: one branch is impossible
      let p ← mkFreshExprMVar (some (mkSort 0))
      let m ← arg env a (.const ``ml_translator.BOOL []) p
      let p ← instantiateMVars p
      let #[a, b, c] := e.getAppArgs | throwError "If"
      let P := mkApp T r
      let find (q : Expr) : M (Option Expr) := do
        for d in ← getLCtx do
          if !d.isImplementationDetail then if ← isProp d.type then if ← withTransparency .instances (isDefEq d.type q) then return some d.toExpr
        return none
      let side (q nq c : Expr) (pos : Bool) : M Expr := do
        let known ← find nq
        withLocalDeclD `hc q fun h => do
          let gt ← mkAppM ``ml_translator.Eval #[env, c, P]
          match known with
          | some k => mkLambdaFVars #[h] (← mkAppOptM ``absurd #[none, some gt, if pos then h else k, if pos then k else h])
          | none =>
            let q ← mkFreshExprSyntheticOpaqueMVar gt
            chk q.mvarId!; mkLambdaFVars #[h] q
      let s1 ← side p (mkNot p) b true; let s2 ← side (mkNot p) p c false
      g.assign (mkAppN (.const (ns `ite) []) #[p, P, L, (← read).E, a, b, c, m, s1, s2])
  | some ``ast.exp.App => do
    -- a `match` or `fun` that is applied at once
    if (← whnfR e.appFn!.appArg!).isConstOf ``ast.op.Opapp then
      if let some (_, [f, x]) := e.appArg!.listLit? then
        if f.isAppOf ``ast.exp.Mat || f.isAppOf ``ast.exp.Fun then
          let (B, y, py) ← synAny env x
          let y ← projR y
          let ty ← inferType y
          let b ← kabstract (← instantiateMVars r) y
          let F := Expr.lam `z ty b .default
          let m ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``ml_translator.Eval #[env, f, ← mkAppM ``ml_translator.Arrow #[B, T, F]])
          chk m.mvarId!
          let pf ← mkAppOptM (ns `app) #[none, none, B, T, F, y, none, none, none, none, m, py]
          g.assign (← mkExpectedTypeHint pf (← instantiateMVars (← g.getType)))
          return
    leaf g env e T r
  | _ => leaf g env e T r

/-- the value of a pair of variables (or of such pairs), the proof, and the variables with the facts about their values -/
partial def tuple? (env a : Expr) (top := true) : M (Option (Expr × Expr × List (FVarId × FVarId))) := do
  let L := env.appFn!.appArg!; let E := (← read).E
  if !top && a.isAppOf ``ast.exp.Ident && a.appArg!.isAppOfArity ``«namespace».id.Short 3 then
    let n := a.appArg!.appArg!
    let l := mkApp3 (.const (ns `alook) []) (.const ``semanticPrimitives.v []) L n
    let w ← kwhnf l
    unless w.isAppOfArity ``Option.some 2 do return none
    let (_, x, pf) ← syn env a
    let x ← whnfR (← instantiateMVars x)
    unless x.isFVar || (← isConstructorApp? x).isSome do return none
    let some h := pf.getAppArgs.back?.bind (·.fvarId?) | return none
    return some (w.appArg!, mkAppN (.const (ns `tvVar) []) #[L, E, n, w.appArg!, rflOf (mkApp (.const ``Option [0]) (.const ``semanticPrimitives.v [])) l], if x.isFVar then [(x.fvarId!, h)] else [])
  unless a.isAppOfArity ``ast.exp.Con 2 && a.appFn!.appArg!.isAppOf ``Option.none do return none
  let some (_, [a1, a2]) := a.appArg!.listLit? | return none
  let some (w, p, xs) ← tuple? env a1 false | return none
  let some (u, q, ys) ← tuple? env a2 false | return none
  let vT := Expr.const ``semanticPrimitives.v []
  let some (_, _, W) := (← inferType (mkAppN (.const (ns `tvPair) []) #[L, E, a1, a2, w, u, p, q])).appArg!.bindingBody!.eq? | return none
  let _ := vT
  return some (W, mkAppN (.const (ns `tvPair) []) #[L, E, a1, a2, w, u, p, q], xs ++ ys)

/-- one goal for each constructor of `x`, where `h : A x w`; the same for each further pair -/
partial def splitAll (g : MVarId) : List (FVarId × FVarId) → M Unit
  | [] => row1 g
  | (x, h) :: r => do
    for s in ← g.cases x do
      let f (y : FVarId) := (s.subst.apply (.fvar y)).fvarId!
      let h := f h
      -- the fact about the whole value stays, for later uses of the same variable
      let g2 ← s.mvarId.withContext do s.mvarId.assert `hw (← h.getType) (.fvar h)
      let (h2, g2) ← g2.intro1P
      splitAll (← openH g2 h2) (r.map fun (a, b) => (f a, f b))
partial def split1 (g : MVarId) (x h : FVarId) : M Unit := splitAll g [(x, h)]

/-- the row for a value whose constructor is known -/
partial def row1 (g : MVarId) : M Unit := do
  let g2 ← tidy g
  let c ← read
  g2.withContext do
    let t ← instantiateMVars (← g2.getType)      -- ∃ L' d, sel T w r = some (L', d) ∧ Eval (EV (L' ++ L) E) d Q
    let body := t.appArg!.bindingBody!.appArg!.bindingBody!
    let sl := body.appFn!.appArg!.appFn!.appArg!  -- sel …
    let L1 := body.appArg!.appFn!.appFn!.appArg!.appFn!.appArg!.appArg!
    let Q := body.appArg!.appArg!
    let w ← kwhnf sl
    unless w.isAppOfArity ``Option.some 2 do throwError "no row matches: {sl.getAppArgs[1]!}"
    let p ← kwhnf w.appArg!
    let L' ← forceList p.appFn!.appArg!; let d ← kwhnf p.appArg!
    let L2 ← appendL L' L1
    let q ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``ml_translator.Eval #[← mkAppM (ns `EV) #[L2, c.E], d, Q])
    g2.assign (mkAppN (.const (ns `row) []) #[c.T, sl.getAppArgs[1]!, sl.getAppArgs[2]!, L1, L', L2, d, c.E, Q, rflOf (← inferType sl) sl, rflOf (← inferType L1) L2, q])
    chk q.mvarId!

/-- goals after a new variable: the target in beta normal form with the function's head reduced -/
partial def tidy (g : MVarId) : M MVarId := g.withContext do
  let t ← instantiateMVars (← g.getType)
  g.replaceTargetDefEq (← Core.betaReduce t)

partial def forceList (l : Expr) : MetaM Expr := do
  let l ← kwhnf l
  if l.isAppOfArity ``List.cons 3 then
    let p ← kwhnf l.appFn!.appArg!
    return mkApp2 l.appFn!.appFn! p (← forceList l.appArg!)
  return l
partial def appendL (a b : Expr) : MetaM Expr := do
  if a.isAppOfArity ``List.cons 3 then return mkApp a.appFn! (← appendL a.appArg! b) else return b

/-- the code for `m - n`, which is 0 for `m < n` -/
partial def subCode? (env e r : Expr) : M (Option Expr) := do
  let s ← Meta.saveState
  let m ← mkFreshExprMVar (some (.const ``Nat [])); let n ← mkFreshExprMVar (some (.const ``Nat []))
  let c := Expr.const ``ml_translator.Eval_NUM_SUB_check' []
  let (ms, _, t) ← forallMetaTelescope (← inferType c)
  let #[env', e', Q] := t.getAppArgs | return none
  unless (← isDefEq env' env) && (← isDefEq e' e) do s.restore; return none
  unless ← isDefEq Q.appArg! (← mkAppM ``HSub.hSub #[m, n]) do s.restore; return none
  discard <| withTransparency .instances (isDefEq Q.appArg! r)
  for x in ms do unless ← x.mvarId!.isAssigned do prem env x.mvarId!
  return some (← instantiateMVars (mkAppN c ms))
/-- the code for `Num (ABS i)` -/
partial def absCode? (env e : Expr) : M (Option Expr) := do
  let i ← mkFreshExprMVar (some (.const ``Int []))
  let e1 := e.appFn!.appArg!
  let p ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``ml_translator.Eval #[env, e1, mkApp (.const ``ml_translator.INT []) i])
  let pf ← mkAppM ``ml_translator.Eval_Num_ABS #[env, e1, i, p]
  let t ← inferType pf
  unless ← isDefEq t.getAppArgs[1]! e do return none
  chk p.mvarId!
  instantiateMVars pf

/-- `force_out_of_memory_error` has code of its own -/
partial def oom? (env e T r : Expr) : M (Option Expr) := do
  unless (e.find? (·.isConstOf ``ast.op.Aalloc)).isSome && !(e.find? (·.isAppOf ``ast.exp.Mat)).isSome do return none
  let x ← mkFreshExprMVar (some (← inferType r))
  let e1 := e.appFn!.appArg!
  let p ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``ml_translator.Eval #[env, e1, mkApp T x])
  let pf ← mkAppM ``ml_translator.Eval_force_out_of_memory_error #[env, e1, T, x, p]
  let t ← inferType pf
  unless ← isDefEq t.getAppArgs[1]! e do return none
  let r' ← ctl r
  unless ← isDefEq t.appArg!.appArg! r <||> isDefEq t.appArg!.appArg! r' do return none
  chk p.mvarId!
  return pf

/-- the value of an expression that the function doesn't show -/
partial def synAny (env e : Expr) : M (Expr × Expr × Expr) := do
  match e.getAppFn.constName? with
  | some ``ast.exp.App | some ``ast.exp.Ident => syn env e
  | some ``ast.exp.If => synIf env e none
  | some ``ast.exp.Con =>
    let m ← mkAppM ``ml_translator.UNIT_TYPE #[.const ``PUnit.unit [1]]
    let q ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``ml_translator.Eval #[env, e, m])
    chk q.mvarId!
    pure (m.appFn!, m.appArg!, q)
  | some ``ast.exp.Lit =>
    let l ← whnfR e.appArg!
    let r ← match l.getAppFn.constName? with
      | some ``ast.lit.StrLit => mkAppM ``ml_translator.STRING_TYPE #[l.appArg!]
      | _ => throwError "literal {l}"
    let m ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``ml_translator.Eval #[env, e, r])
    chk m.mvarId!
    pure (r.appFn!, l.appArg!, m)
  | _ => throwError "the value of this expression isn't known: {e}"

/-- `Eval env e (A s)` for a variable or an application; `A` and `s` are found from the theorems about the constants -/
partial def syn (env e : Expr) (goal : Option (Expr × Expr) := none) : M (Expr × Expr × Expr) := do
  let c ← read
  let L := env.appFn!.appArg!
  match e.getAppFn.constName? with
  | some ``ast.exp.Ident => do
    let i := e.appArg!
    if i.isAppOfArity ``«namespace».id.Short 3 then
      let n := i.appArg!
      let a := mkApp3 (.const (ns `alook) []) (.const ``semanticPrimitives.v []) L n
      let w ← kwhnf a
      let ot := mkApp (.const ``Option [0]) (.const ``semanticPrimitives.v [])
      if w.isAppOfArity ``Option.some 2 then
        let w := w.appArg!
        let rf := rflOf ot a
        -- a hypothesis about this value
        for d in (← getLCtx).decls.toArray.reverse do
          if let some d := d then
            unless d.isImplementationDetail do
              let t ← instantiateMVars d.type
              if t.isApp && t.appArg! == w && t.appFn!.isApp then
                if (← isProp t) && !(t.isAppOf ``Eq) then
                  let P := t.appFn!
                  return (P.appFn!, P.appArg!, mkAppN (.const (ns `loc) []) #[P, L, c.E, n, w, rf, .fvar d.fvarId])
              -- the induction hypothesis about a recursive function
              if t.isForall && w.isConst && t.getForallBody.isApp && t.getForallBody.appArg! == w then
                let (ms, _, ty) ← forallMetaTelescope t
                for m in ms do if ← isProp (← inferType m) then
                  m.mvarId!.setKind .syntheticOpaque; leave m.mvarId!
                let P := ty.appFn!
                return (P.appFn!, P.appArg!, mkAppN (.const (ns `loc) []) #[P, L, c.E, n, w, rf, mkAppN (.fvar d.fvarId) ms])
        throwError "nothing is known about the variable {n} = {w}"
      else
        let some (w, k) ← global c.E false i | throwError "{i} isn't bound"
        let (A, s, pf) ← fact w
        return (A, s, mkAppN (.const (ns `glob) []) #[mkApp A s, L, c.E, n, w, rflOf ot (mkApp (.const ``Option.none [0]) (.const ``semanticPrimitives.v [])), k, pf])
    else
      let some (w, k) ← global c.E false i | throwError "{i} isn't bound"
      let (A, s, pf) ← fact w
      return (A, s, mkAppN (.const (ns `globL) []) #[mkApp A s, L, c.E, i.appFn!.appArg!, i.appArg!, w, k, pf])
  | some ``ast.exp.App => do
    let o ← whnfR e.appFn!.appArg!
    unless o.isConstOf ``ast.op.Opapp do
      return ← prim env e o goal
    -- head and arguments
    let mut f := e; let mut as := #[]
    while f.isAppOf ``ast.exp.App do
      let l := f.appArg!
      as := as.push l.appArg!.appFn!.appArg!   -- [f, x]
      f := l.appFn!.appArg!
    as := as.reverse
    let (A0, s0, p0) ← syn env f
    let mut A := A0; let mut s := s0; let mut p := p0
    let mut todo := #[]
    for _ in as do
      let A' ← whnfR (← instantiateMVars A)
      unless A'.isAppOfArity ``ml_translator.Arrow 4 do throwError "{A'} isn't a function relation"
      let #[ta, _, a, b] := A'.getAppArgs | throwError "Arrow"
      let x ← mkFreshExprMVar ta
      let m ← mkFreshExprSyntheticOpaqueMVar (mkConst ``True)   -- type is set below
      let _ := m
      todo := todo.push (a, x)
      s := (← instantiateMVars s).beta #[x]
      A := b
    -- what the goal says about the result decides the arguments
    let toInt := if let some (T0, _) := goal then T0.isConstOf ``ml_translator.INT && A.isConstOf ``ml_translator.NUM else false
    if let some (T0, r) := if toInt then none else goal then
      let r ← projR r
      if T0.isMVar then unless (← isDefEq (← inferType T0) (← inferType A)) do throwError "relation {A} for a value {r}"
      unless ← isDefEq T0 A do throwError "relation {A} for {T0}\n{← inferType A}\n{← inferType T0}"
      if T0.isMVar && (← instantiateMVars A).hasExprMVar then
        let t ← instantiateMVars (← inferType r)
        unless t.hasExprMVar do discard <| isDefEq A (← relOf t)
      unless r.getAppFn.isMVar do
        let ok ← withTransparency .instances (isDefEq s r)
        unless ok || T0.isMVar do
          let mut r' ← headR r
          repeat
            if ← withTransparency .instances (isDefEq s r') then break
            let some q ← step? r' | break
            r' := q
    -- the arguments
    let mut A1 := A0; let mut i := 0; s := s0
    -- a function comes last: the other arguments determine the types
    let mut pfs := Array.replicate as.size (Expr.bvar 0)
    for late in [false, true] do
      for j in [0:as.size] do
        if as[j]!.isAppOf ``ast.exp.Fun == late then
          let (a, x) := todo[j]!
          -- constructors show no relation for their parts, so the type decides
          if as[j]!.isAppOf ``ast.exp.Con && (← instantiateMVars a).hasExprMVar then
            let t ← instantiateMVars (← inferType x)
            unless t.hasExprMVar do discard <| isDefEq a (← relOf t)
          pfs := pfs.set! j (← arg env as[j]! (← instantiateMVars a) (← instantiateMVars x))
    for (a, x) in todo do
      let a ← instantiateMVars a
      let x ← instantiateMVars x
      let pf ← instantiateMVars pfs[i]!
      let A' ← whnfR (← instantiateMVars A1)
      let b := A'.appArg!
      p ← mkAppOptM (ns `app) #[none, none, a, b, s, x, none, none, none, none, p, pf]
      s := (← instantiateMVars s).beta #[← instantiateMVars x]
      A1 := b; i := i + 1
    return (← instantiateMVars A1, ← instantiateMVars s, p)
  | _ => throwError "syn {e}"

/-- `Eval env e (a x)`; `x` can be a metavariable -/
partial def arg (env e a x : Expr) : M Expr := do
  -- `Eq a y x`: the function is only known at the value `y`
  if a.isAppOfArity ``ml_translator.Eq 3 then
    let y := a.appArg!; let a' := a.appFn!.appArg!
    let m ← arg env e a' x
    unless ← isDefEq y x do throwError "value {y} for {x}"
    return ← mkAppM ``ml_translator.Eval_Eq #[env, e, a', ← instantiateMVars x, m]
  let m ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``ml_translator.Eval #[env, e, mkApp a x])
  chk m.mvarId!
  return m

/-- the theorem about a constant value -/
partial def fact (w : Expr) : M (Expr × Expr × Expr) := do
  let some n := w.getAppFn.constName? | throwError "a value without a name: {w}"
  let some t := (← read).facts[n]? | throwError "no theorem about {n}"
  note s!"fact {t}"
  let c ← mkConstWithFreshMVarLevels t
  let (ms, _, ty) ← forallMetaTelescope (← inferType c)
  for m in ms do
    if ← isProp (← inferType m) then leave m.mvarId!
    else if (← inferType m).isAppOf ``Nonempty then
      if let some i ← try? (synthInstance (← inferType m)) then m.mvarId!.assign i
  unless ← isDefEq ty.appArg! w do throwError "{t} isn't about {w}"
  return (ty.appFn!.appFn!, ty.appFn!.appArg!, mkAppN c ms)
where try? {α} (x : MetaM α) : MetaM (Option α) := do try some <$> x catch _ => pure none

partial def prim (env e o : Expr) (goal : Option (Expr × Expr)) : M (Expr × Expr × Expr) := do
  -- false is written `0 < 0`
  let l := e.appArg!
  let lits : MetaM Bool := do
    let some (_, xs) := l.listLit? | return false
    return xs.all (·.isAppOf ``ast.exp.Lit)
  if o.isAppOf ``ast.op.Test then
    let pf ← mkAppM ``ml_translator.Eval_Val_BOOL_F #[env]
    let t ← inferType pf
    if (← lits) && (← isDefEq t.getAppArgs[1]! e) then return (.const ``ml_translator.BOOL [], .const ``False [], pf)
    let pf ← mkAppM ``ml_translator.Eval_Val_BOOL_T #[env]
    let t ← inferType pf
    if (← lits) && (← isDefEq t.getAppArgs[1]! e) then return (.const ``ml_translator.BOOL [], .const ``True [], pf)
  if o.isConstOf ``ast.op.Strcat then
    let x ← mkFreshExprMVar (← mkAppM ``List #[.const ``mlstring.mlstring []])
    let a ← mkAppM ``ml_translator.LIST_TYPE #[.const ``ml_translator.STRING_TYPE []]
    let pf ← arg env l.appFn!.appArg! a x
    let p ← mkAppM ``ml_translator.Eval_concat #[env, l.appFn!.appArg!, x, pf]
    return (.const ``ml_translator.STRING_TYPE [], ← mkAppM ``mlstring.concat #[← instantiateMVars x], p)
  let some (_, xs) := l.listLit? | throwError "arguments"
  let strT := Expr.const ``ml_translator.STRING_TYPE []
  if o.isConstOf ``ast.op.Implode then
    let x ← mkFreshExprMVar (some (mkApp (.const ``List [0]) (.const ``HOL.char [])))
    let pf ← arg env xs[0]! (← mkAppM ``ml_translator.LIST_TYPE #[.const ``ml_translator.CHAR []]) x
    return (strT, ← mkAppM ``mlstring.mlstring.implode #[← instantiateMVars x], ← mkAppM ``ml_translator.Eval_implode #[env, xs[0]!, x, pf])
  if o.isConstOf ``ast.op.Explode then
    let x ← mkFreshExprMVar (some (.const ``mlstring.mlstring []))
    let pf ← arg env xs[0]! strT x
    let pf := mkAppN (.const ``ml_translator.Eval_explode []) #[.const ``Unit [], ← instantiateMVars x, env, xs[0]!, .const ``Unit.unit [], pf]
    return (← mkAppM ``ml_translator.LIST_TYPE #[.const ``ml_translator.CHAR []], ← mkAppM ``mlstring.explode #[← instantiateMVars x], pf)
  if o.isAppOf ``ast.op.FFI then
    let x ← mkFreshExprMVar (some (.const ``mlstring.mlstring []))
    let pf ← arg env xs[0]! strT x
    let pf ← mkAppM ``ml_translator.Eval_empty_ffi #[env, xs[0]!, ← instantiateMVars x, pf]
    let Q := (← inferType pf).appArg!
    return (Q.appFn!, Q.appArg!, pf)
  if o.isConstOf ``ast.op.ListAppend then
    -- both parts are known from the function
    if let some (T, r) := goal then
      let r ← headR r
      if (r.isAppOfArity ``HAppend.hAppend 6 || r.isAppOfArity ``HOL.APPEND 3) && xs[0]!.isAppOf ``ast.exp.App then
        let n := r.getAppNumArgs
        let x0 := r.getAppArgs[n-2]!; let y0 := r.getAppArgs[n-1]!
        let T ← instantiateMVars T
        let T ← if T.hasExprMVar then do
            let R ← relOf (← inferType r); discard <| isDefEq T R; pure R
          else pure T
        let p ← arg env xs[0]! T x0
        let q ← arg env xs[1]! T y0
        let pf ← mkAppM ``ml_translator.Eval_ListAppend #[env, xs[1]!, xs[0]!, T.appArg!, x0, y0, p, q]
        let Q := (← inferType pf).appArg!
        return (Q.appFn!, Q.appArg!, pf)
    -- the element relation comes from the first list
    let (A, x, p) ← match goal with
      | some (T, _) => do
        let T ← instantiateMVars T
        if xs[0]!.isAppOf ``ast.exp.Ident || T.getAppFn.isMVar && xs[0]!.isAppOf ``ast.exp.App then syn env xs[0]! else
          let x ← mkFreshExprMVar (some (← inferType T).bindingDomain!)
          let p ← arg env xs[0]! T x
          pure (T, ← instantiateMVars x, p)
      | none => syn env xs[0]!
    let y ← mkFreshExprMVar (some (← inferType x))
    let q ← arg env xs[1]! A y
    let pf ← mkAppM ``ml_translator.Eval_ListAppend #[env, xs[1]!, xs[0]!, A.appArg!, x, ← instantiateMVars y, p, q]
    let Q := (← inferType pf).appArg!
    return (Q.appFn!, Q.appArg!, pf)
  for n in primLemmas do
    let s ← Meta.saveState; let st ← get
    let c ← mkConstWithFreshMVarLevels n
    let (ms, _, ty) ← forallMetaTelescope (← inferType c)
    let #[env', e', Q] := ty.getAppArgs | continue
    if ← (pure (e'.appFn!.appArg!.getAppFn == o.getAppFn) <&&> withReducible (isDefEq e e')) then
      if ← isDefEq env env' then
        let good ← match goal with
          | some (T, r) => do
            if ← isDefEq Q.appFn! T then
              unless (← instantiateMVars r).getAppFn.isMVar do discard <| withTransparency .instances (isDefEq Q.appArg! r)
              pure true
            else pure false
          | none => pure true
        if good then
          let r ← try
              for m in ms do unless ← m.mvarId!.isAssigned do prem env m.mvarId!
              pure true
            catch e => trace[code_proof] "{n}: {e.toMessageData}"; pure false
          if r then
            let Q ← instantiateMVars Q
            return (Q.appFn!, Q.appArg!, mkAppN c ms)
    s.restore; set st
  throwError "operation {o}"

/-- a premise of a lemma about a primitive operation -/
partial def prem (env : Expr) (g : MVarId) : M Unit := g.withContext do
  let t ← instantiateMVars (← g.getType)
  if t.isAppOf ``ml_translator.Eval then chk g
  else if t.isAppOfArity ``And 2 then
    let a ← mkFreshExprSyntheticOpaqueMVar t.appFn!.appArg!; let b ← mkFreshExprSyntheticOpaqueMVar t.appArg!
    g.assign (mkApp4 (.const ``And.intro []) t.appFn!.appArg! t.appArg! a b)
    prem env a.mvarId!; prem env b.mvarId!
  else if ← isProp t then leave g

/-- `if p then a else b` with the test that the function uses, if it does -/
partial def mkIte (p a b : Expr) : M Expr := do
  let t ← inferType a
  return mkApp5 (.const ``_root_.ite [1]) t p (mkApp (.const ``Classical.propDecidable []) p) a b

partial def synIf (env e : Expr) (T0 : Option Expr) : M (Expr × Expr × Expr) := do
  let #[a, b, c] := e.getAppArgs | throwError "If"
  let p ← mkFreshExprMVar (some (mkSort 0))
  let h ← arg env a (.const ``ml_translator.BOOL []) p
  let p ← instantiateMVars p
  let branch (c : Expr) : M (Expr × Expr × Expr) := match T0 with
    | none => synAny env c
    | some T => do
      let x ← mkFreshExprMVar (some (← inferType T).bindingDomain!)
      let m ← arg env c T x
      return (T, ← instantiateMVars x, m)
  let (A, x, q1) ← branch b
  let (_, y, q2) ← branch c
  let r ← mkIte p x y
  let P := mkApp A r
  let L := env.appFn!.appArg!
  let side (p' v q lem : Expr) := do
    withLocalDeclD `hc p' fun h => do
      -- eq : ite = v
      let eqn ← mkEqSymm (mkApp5 lem r.getAppArgs[2]! h r.getAppArgs[0]! x y |> fun e => e)
      let pf ← mkAppM (ns `cast) #[q, eqn]
      let _ := v
      mkLambdaFVars #[h] (← mkExpectedTypeHint pf (← mkAppM ``ml_translator.Eval #[env, if p' == p then b else c, P]))
  let np := mkNot p
  let s1 ← side p x q1 (mkApp (.const ``if_pos [1]) p)
  let s2 ← side np y q2 (mkApp (.const ``if_neg [1]) p)
  let pf := mkAppN (.const (ns `ite) []) #[p, P, L, (← read).E, a, b, c, h, s1, s2]
  return (A, r, pf)

partial def leaf (g : MVarId) (env e T r : Expr) : M Unit := g.withContext do
  match e.getAppFn.constName? with
  | some ``ast.exp.App | some ``ast.exp.Ident =>
    let (A, s, pf) ← syn env e (some (T, r))
    -- a natural number as an integer
    let (A, s, pf) := if T.isConstOf ``ml_translator.INT && A.isConstOf ``ml_translator.NUM then (T, mkApp (.const ``Int.ofNat []) s, pf) else (A, s, pf)
    unless ← isDefEq A T do throwError "relation {A} for {T}"
    let r ← instantiateMVars r
    if r.isMVar then
      unless ← isDefEq r s do throwError "value"
      g.assign pf
    else if ← withTransparency .instances (isDefEq s r) then g.assign pf
    else
      let h ← mkFreshExprSyntheticOpaqueMVar (← mkEq s r)
      g.assign (← mkAppM (ns `cast) #[pf, h])
      eqGoal h.mvarId!
  | some ``ast.exp.Lit =>
    let l ← whnfR e.appArg!
    let pf ← match l.getAppFn.constName? with
      | some ``ast.lit.StrLit => mkAppM ``ml_translator.Eval_Val_STRING #[env, l.appArg!]
      | some ``ast.lit.Char => mkAppM ``ml_translator.Eval_Val_CHAR #[env, l.appArg!]
      | some ``ast.lit.Word8 => pure (mkApp2 (.const (ns `word8) []) env l.appArg!)
      | some ``ast.lit.IntLit => if T.isConstOf ``ml_translator.INT then mkAppM ``ml_translator.Eval_Val_INT #[env, l.appArg!] else do
          let n ← mkFreshExprMVar (some (.const ``Nat []))
          let p ← mkAppM ``ml_translator.Eval_Val_NUM #[env, n]
          discard <| isDefEq n r; pure p
      | _ => throwError "literal {l}"
    let t ← inferType pf
    if ← isDefEq t (← g.getType) then g.assign pf else
      -- a constant with this literal as its definition
      let r ← headR r
      let Q := t.appArg!; let q := Q.appArg!
      unless ← isDefEq Q.appFn! T do throwError "literal {l}: {t} for {T} {r}"
      let u := (← unfoldDefinition? r).getD r
      let tx := u.find? fun x => x.isAppOfArity ``HOL.lit 1 && x.appArg!.isStringLit
      let lt : Option Expr := if T.isConstOf ``ml_translator.STRING_TYPE then tx.map Expr.appArg! else none
      let eqn ← match lt with
        | some (.lit (.strVal s)) => do
          let ch := Expr.const ``Char []
          let l := s.toList.foldr (fun c l => mkApp3 (.const ``List.cons [0]) ch (mkApp (.const ``Char.ofNat []) (mkRawNatLit c.toNat)) l) (mkApp (.const ``List.nil [0]) ch)
          let ty ← mkEq q r
          let nm ← mkAuxDeclName `code
          addDecl (.thmDecl {name := nm, levelParams := [], type := ty, value := mkApp3 (.const (ns `lit_eq) []) l q.appArg! (rflOf (.const ``Bool []) (.const ``Bool.true []))})
          pure (.const nm [])
        | _ => auxEq (← inferType r) q r
      let pf ← mkAppM (ns `cast) #[pf, eqn]
      g.assign (← mkExpectedTypeHint pf (← instantiateMVars (← g.getType)))
  | some ``ast.exp.Log =>
    let r ← headR r
    let o := e.getAppArgs[0]!
    let (l, op) := if o.isConstOf ``ast.lop.Orelse then (`orE, ``Or) else (`andE, ``And)
    if r.getAppFn.isMVar then
      let a ← mkFreshExprMVar (some (mkSort 0)); let b ← mkFreshExprMVar (some (mkSort 0))
      unless ← isDefEq r (mkApp2 (.const op []) a b) do throwError "{o} for {r}"
    let r ← instantiateMVars r
    if let some (r', h) ← logR o op e r then
      let m ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``ml_translator.Eval #[env, e, mkApp T r'])
      g.assign (← mkAppM (ns `cast) #[m, h]); chk m.mvarId!; return
    unless r.isAppOfArity op 2 do throwError "{o} for {r}"
    let gs ← (← g.replaceTargetDefEq (mkApp (← instantiateMVars (← g.getType)).appFn! (mkApp T r))).apply (← mkConstWithFreshMVarLevels (ns l))
    chk gs[0]!
    let (_, g2) ← gs[1]!.intro `hc
    chk g2
  | some ``ast.exp.Raise =>
    let h ← mkFreshExprSyntheticOpaqueMVar (.const ``False [])
    g.assign (mkApp4 (.const (ns `raiseF) []) env e.appArg! (mkApp T r) h); leave h.mvarId!
  | some ``ast.exp.Con => conR g env e T r
  | _ => throwError "no rule for {e}"

/-- the conditions `a ∧ b ∧ c` in the shape of the code `(a && b) && c`, or `MEM c "…"` as a chain of tests: the new form `r'` and a proof of `r' = r` -/
partial def logR (o : Expr) (op : Name) (e r : Expr) : M (Option (Expr × Expr)) := do
  let isL (e : Expr) := e.isAppOfArity ``ast.exp.Log 3 && e.getAppArgs[0]! == o
  if r.isAppOfArity op 2 then
    let rec leaves (e : Expr) : Nat := if isL e then leaves e.getAppArgs[1]! + leaves e.getAppArgs[2]! else 1
    let rec parts (r : Expr) : List Expr := if r.isAppOfArity op 2 then parts r.appFn!.appArg! ++ parts r.appArg! else [r]
    let rec shape (r : Expr) : List Nat := if r.isAppOfArity op 2 then 0 :: shape r.appFn!.appArg! ++ shape r.appArg! else [1]
    let rec shapeE (e : Expr) : List Nat := if isL e then 0 :: shapeE e.getAppArgs[1]! ++ shapeE e.getAppArgs[2]! else [1]
    let ps := parts r
    if ps.length != leaves e || shape r == shapeE e then return none
    let rec build (e : Expr) (ps : List Expr) : Expr × List Expr :=
      if isL e then
        let (a, ps) := build e.getAppArgs[1]! ps; let (b, ps) := build e.getAppArgs[2]! ps
        (mkApp2 (.const op []) a b, ps)
      else (ps.head!, ps.tail!)
    let r' := (build e ps).1
    let h ← mkFreshExprSyntheticOpaqueMVar (← mkEq r' r)
    unless (← Tactic.run h.mvarId! (Tactic.evalTactic (← `(tactic| simp only [and_assoc, or_assoc])))).isEmpty do throwError "shape of {r}"
    return some (r', ← instantiateMVars h)
  -- `MEM c "…"`
  if r.isAppOfArity ``HOL.MEM 3 && r.appArg!.isAppOfArity ``HOL.lit 1 then
    if let .lit (.strVal s) := r.appArg!.appArg! then
      let ch := Expr.const ``HOL.char []; let c := r.appFn!.appArg!
      let l ← mkListLit (.const ``Char []) (s.toList.map fun c => mkApp (.const ``Char.ofNat []) (mkRawNatLit c.toNat))
      let ms := s.toList.map fun c => mkApp (.const ``HOL.CHR []) (mkNatLit c.toNat)
      let some last := ms.getLast? | return none
      let eq (x : Expr) := mkApp3 (.const ``Eq [1]) ch c x
      let r' := ms.dropLast.foldr (fun x q => mkApp2 (.const ``Or []) (eq x) q) (eq last)
      let nm ← mkAuxDeclName `code
      let fv := (← getLCtx).getFVars.filter fun x => r.containsFVar x.fvarId!
      let ty ← mkForallFVars fv (← mkEq r' r)
      let v ← mkLambdaFVars fv (mkApp4 (.const (ns `memLit) []) c l (← mkListLit ch ms) (rflOf (.const ``Bool []) (.const ``Bool.true [])))
      addDecl (.thmDecl {name := nm, levelParams := [], type := ty, value := v})
      return some (r', mkAppN (.const nm []) fv)
  -- a set or another definition at the head
  let some r' ← step? r | return none
  return some (r', ← mkExpectedTypeHint (← mkEqRefl r) (← mkEq r' r))

/-- a constructor: open the relation, prove each argument, put the value together -/
partial def conR (g : MVarId) (env e T r : Expr) : M Unit := g.withContext do
  let c ← read
  let nm := e.appFn!.appArg!; let es := e.appArg!
  let L := env.appFn!.appArg!
  let r0 ← headR r
  -- a relation that Lean defines by well-founded recursion is opened with its equation
  if let some n := T.getAppFn.constName? then if !r0.isMVar && (← isIrreducible n) then
    let r1 ← whnfCon r0
    let res ← withLocalDeclD `v (.const ``semanticPrimitives.v []) fun v => do
      for q in (← getEqnsFor? n).getD #[] do
        let s ← Meta.saveState
        let c ← mkConstWithFreshMVarLevels q
        let (ms, _, t) ← forallMetaTelescope (← inferType c)
        let some (_, a, b) := t.eq? | continue
        if ← isDefEq a (mkApp2 T r1 v) then
          let b ← instantiateMVars b
          return some (← mkLambdaFVars #[v] b, ← mkFunExt (← mkLambdaFVars #[v] (← mkEqSymm (← instantiateMVars (mkAppN c ms)))))
        s.restore
      return none
    if let some (Q, h) := res then
      let m ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``ml_translator.Eval #[env, e, Q])
      g.assign (← mkExpectedTypeHint (← mkAppM (ns `castP) #[m, h]) (← instantiateMVars (← g.getType)))
      conQ m.mvarId! env e Q; return
  conQ g env e (mkApp T r)

/-- the same with the relation and the value in one -/
partial def conQ (g : MVarId) (env e Q : Expr) : M Unit := g.withContext do
  let c ← read
  let nm := e.appFn!.appArg!; let es := e.appArg!
  let L := env.appFn!.appArg!
  let (T, r) := match Q with | .app T r => (T, r) | _ => (Q, Q)
  let pr ← if nm.isAppOfArity ``Option.some 2 then do
      let some (x, k) ← global c.E true nm.appArg! | throwError "constructor {nm} isn't bound"
      pure (mkAppN (.const (ns `con) []) #[L, c.E, nm.appArg!, es, x.appArg!, Q, k])
    else pure (mkAppN (.const (ns `tup) []) #[L, c.E, es, Q])
  let .forallE _ d _ _ ← inferType pr | throwError "con"
  let m ← mkFreshExprSyntheticOpaqueMVar d
  g.assign (mkApp pr m)
  let g1 := m.mvarId!
  -- the value of the function as a constructor
  let r0 ← headR r
  let rr ← instantiateMVars r
  if Q.isLambda then args g1 (T := T) (r := r); return
  let r ← if r0.isMVar then pickCon g1 T r0 else whnfCon r0
  let g1 ← if r0.isMVar then pure g1 else do
    -- r0 = r by computation
    let t ← instantiateMVars (← g1.getType)
    pure (← g1.change (t.replace fun x => if x == mkApp T r0 || x == mkApp T rr then some (mkApp T r) else none) (checkDefEq := false))
  args g1 (T := T) (r := r)

partial def whnfCon (r : Expr) : MetaM Expr := do
  let w ← whnf r
  let w ← instantiateMVars w
  if (← isConstructorApp? w).isSome then return w
  -- a pair or a record: eta
  let t ← whnf (← inferType w)
  let some I := t.getAppFn.constName? | throwError "not a constructor: {w}"
  if isStructureLike (← getEnv) I then
    let .inductInfo iv ← getConstInfo I | throwError "structure"
    let .ctorInfo cv ← getConstInfo iv.ctors.head! | throwError "structure"
    let mut e := mkAppN (.const cv.name t.getAppFn.constLevels!) (t.getAppArgs.extract 0 cv.numParams)
    for i in [0:cv.numFields] do e := mkApp e (.proj I i w)
    return e
  -- a text as a list of characters: `HOL.lit` is irreducible
  let u ← withTransparency .all (whnf w)
  if (← isConstructorApp? u).isSome then return u
  throwError "not a constructor: {w}"

/-- the constructor of the type whose representation has the stamp of the goal -/
partial def pickCon (g : MVarId) (T r : Expr) : M Expr := g.withContext do
  let t ← whnf (← inferType r)
  let some I := t.getAppFn.constName? | throwError "type {t}"
  let .inductInfo iv ← getConstInfo I | throwError "type {t}"
  let gt ← instantiateMVars (← g.getType)         -- Args env es (fun l => T r (Conv o l))
  let es := gt.getAppArgs[1]!
  let n := (es.listLit?.map (·.2.length)).getD 0
  for cn in iv.ctors do
    let .ctorInfo cv ← getConstInfo cn | continue
    let s ← Meta.saveState
    let mut e := mkAppN (.const cn t.getAppFn.constLevels!) (t.getAppArgs.extract 0 cv.numParams)
    let (ms, _, _) ← forallMetaTelescope (← inferType e)
    e := mkAppN e ms
    -- compare the stamp
    let vs ← (List.range n).mapM fun _ => mkFreshExprMVar (some (.const ``semanticPrimitives.v []))
    let q := gt.appArg!.beta #[← mkListLit (.const ``semanticPrimitives.v []) vs]
    if let some (_, a, b) := (← eqnOf (mkApp2 T e q.appArg!)) then
      if ← sameStamp a b then
        s.restore
        let e0 := mkAppN (.const cn t.getAppFn.constLevels!) (t.getAppArgs.extract 0 cv.numParams)
        let (ms, _, _) ← forallMetaTelescope (← inferType e0)
        unless ← isDefEq r (mkAppN e0 ms) do throwError "constructor"
        return mkAppN e0 ms
    s.restore
  throwError "no constructor of {t} for {gt.appArg!}"
where
  sameStamp (a b : Expr) : MetaM Bool := do
    let a ← whnf a; let b ← whnf b
    unless a.isAppOfArity ``semanticPrimitives.v.Conv 2 && b.isAppOfArity ``semanticPrimitives.v.Conv 2 do return false
    let s ← whnf a.appFn!.appArg!; let t ← whnf b.appFn!.appArg!
    if s.isAppOf ``Option.none && t.isAppOf ``Option.none then return true
    unless s.isAppOf ``Option.some && t.isAppOf ``Option.some do return false
    let s := (← whnf s.appArg!).getAppArgs; let t := (← whnf t.appArg!).getAppArgs
    unless s.size == 3 && t.size == 3 do return false
    let n (e : Expr) : MetaM (Option Nat) := do let e ← instantiateMVars (← whnf e); return e.rawNatLit? <|> e.nat?
    return (← n s[1]!) == (← n t[1]!) && (← n s[2]!) == (← n t[2]!) && (← n s[1]!).isSome && (← n s[2]!).isSome
  eqnOf (p : Expr) : MetaM (Option (Expr × Expr × Expr)) := do
    let mut p ← whnfD p
    repeat
      if p.isAppOfArity ``Exists 2 then
        let .lam _ d b _ := p.appArg! | return none
        p ← whnfD (b.instantiate1 (← mkFreshExprMVar d))
      else if p.isAppOfArity ``And 2 then p ← whnfD p.appFn!.appArg!
      else break
    return p.eq?

/-- goal `Args env es Q` with `Q l = T r (Conv o l)` -/
partial def args (g : MVarId) (T r : Expr) : M Unit := g.withContext do
  let gt ← instantiateMVars (← g.getType)
  let ga := gt.getAppArgs                          -- env es Q
  let some (_, es) := ga[1]!.listLit? | throwError "arguments"
  let vt := Expr.const ``semanticPrimitives.v []
  let r ← instantiateMVars r
  let parts ← partsOf (ga[2]!) es.length
  let mut g := g
  let mut i := 0
  for ei in es do
    let P := parts[i]!
    let g0 := g
    let #[aenv, l, q0] := (← instantiateMVars (← g0.getType)).getAppArgs | throwError "args"
    let pr := mkAppN (.const (ns `Args.cons) []) #[aenv, ei, l.appArg!, P, q0]
    let .forallE _ d1 d2 _ ← inferType pr | throwError "args"
    let .forallE _ d2 _ _ ← whnfR d2 | throwError "args"
    let m1 ← mkFreshExprSyntheticOpaqueMVar d1; let m2 ← mkFreshExprSyntheticOpaqueMVar d2
    g0.assign (mkApp2 pr m1 m2)
    let g1 := m1.mvarId!; let g2 := m2.mvarId!
    chk g1
    g := (← g2.change (← Core.betaReduce (← instantiateMVars (← g2.getType))) (checkDefEq := false))
    let _ := ei
    i := i + 1
  let #[aenv, _, q0] := (← instantiateMVars (← g.getType)).getAppArgs | throwError "args"
  let m ← mkFreshExprSyntheticOpaqueMVar (q0.beta #[← mkListLit vt []])
  g.assign (mkAppN (.const (ns `Args.nil) []) #[aenv, q0, m])
  let g1 := m.mvarId!
  let (hs, g1) ← (← g1.change (← Core.betaReduce (← instantiateMVars (← g1.getType))) (checkDefEq := false)).introN (2 * es.length)
  let _ := hs
  build g1
where
  /-- `∃ v1 …, Conv o [w1, …] = Conv o' [v1, …] ∧ P1 v1 ∧ …` gives `[P1, …]` as functions of the value -/
  partsOf (Q : Expr) (n : Nat) : MetaM (Array Expr) := do
    let vt := Expr.const ``semanticPrimitives.v []
    withLocalDeclsD ((Array.range n).map fun i => (Name.mkSimple s!"v{i}", fun _ => pure vt)) fun vs => do
      let q := Q.beta #[← mkListLit vt vs.toList]
      let mut out := Array.replicate n (Expr.lam `v vt (.const ``True []) .default)
      let mut stack := [q]
      while !stack.isEmpty do
        let p0 ← instantiateMVars stack.head!; stack := stack.tail!
        let j? := vs.findIdx? fun v => p0.isApp && p0.appArg! == v
        if let some j := j? then
          if !p0.isAppOf ``Eq then
            if (out[j]!).bindingBody!.isConstOf ``True then
              out := out.set! j (← if p0.appFn!.containsFVar vs[j]!.fvarId! then mkLambdaFVars #[vs[j]!] p0 else pure p0.appFn!)
              continue
        let p ← whnfD p0
        if p.isAppOfArity ``Exists 2 then
          let .lam _ d b _ := p.appArg! | throwError "exists"
          stack := b.instantiate1 (← mkFreshExprMVar d) :: stack
        else if p.isAppOfArity ``And 2 then stack := p.appFn!.appArg! :: p.appArg! :: stack
        else if let some (_, a, b) := p.eq? then unless ← isDefEq b a do throwError "constructor {a} for {b}"
        else if p.isConstOf ``True then pure ()
        else throwError "relation {p0}"
      return out
  build (g : MVarId) : M Unit := g.withContext do
    let t ← instantiateMVars (← g.getType)
    for d in ← getLCtx do
      if !d.isImplementationDetail && d.type == t then g.assign d.toExpr; return
    let p ← whnfD t
    if p.isAppOfArity ``Exists 2 then
      let m ← mkFreshExprMVar p.getAppArgs[0]!
      let q ← mkFreshExprSyntheticOpaqueMVar (p.appArg!.beta #[m])
      let u := p.getAppFn.constLevels!
      g.assign (mkApp4 (.const ``Exists.intro u) p.getAppArgs[0]! p.appArg! m q)
      build q.mvarId!
    else if p.isAppOfArity ``And 2 then
      let a ← mkFreshExprSyntheticOpaqueMVar p.appFn!.appArg!; let b ← mkFreshExprSyntheticOpaqueMVar p.appArg!
      g.assign (mkApp4 (.const ``And.intro []) p.appFn!.appArg! p.appArg! a b)
      build a.mvarId!; build b.mvarId!
    else if let some (_, a, b) := p.eq? then
      unless ← isDefEq a b do throwError "value {a} for {b}"
      g.assign (← mkEqRefl a)
    else if p.isConstOf ``True then g.assign (.const ``True.intro [])
    else
      for d in ← getLCtx do
        if !d.isImplementationDetail then if ← isProp d.type then if ← isDefEq d.type t then g.assign d.toExpr; return
      throwError "open: {t}"
end

/-- all theorems about constant values: value constant ↦ theorem -/
def factTable : CoreM (Std.HashMap Name Name) := do
  let env ← getEnv
  let mut m := {}
  for (n, c) in env.constants.map₁.toList ++ env.constants.map₂.toList do
    if let .thmInfo c := c then
      if n.isInternal then continue
      let .str _ s := n | continue
      if s.endsWith "_thm" then
        let mut t := c.type
        while t.isForall do t := t.bindingBody!
        if t.isApp then
          if let some v := t.appArg!.getAppFn.constName? then
            if v == n.getPrefix ++ Name.mkSimple ((s.dropEnd 4).toString) || !m.contains v then m := m.insert v n
  return m

/-- the constructors in the patterns of `b`, looked up in `E`: a table and its proof, as constants -/
def conTable (E b : Expr) : StateRefT St TacticM (Expr × Expr) := do
  let mut rows : Array Expr := #[]; let mut prf : Array Expr := #[]
  for i in (conIds b).toArray do
    let some (x, k) ← global E true i | throwError "constructor {i} isn't bound"
    let l := x.appFn!.appArg!; let s := x.appArg!
    let #[a, t, q] := s.getAppArgs | throwError "stamp {s}"
    rows := rows.push (← mkAppM ``Prod.mk #[i, ← mkAppM ``Prod.mk #[l, ← mkAppM ``Prod.mk #[a, ← mkAppM ``Prod.mk #[t, q]]]])
    prf := prf.push k
  let c ← mkAppM ``semanticPrimitives.sem_env.c #[E]
  let ety ← if h : 0 < rows.size then inferType rows[0] else pure ((← unfoldDefinition? (.const (ns `Tbl) [])).get!.appArg!)
  let T ← mkListLit ety rows.toList
  let mut p := Expr.const ``True.intro []
  for k in prf.reverse do p ← mkAppM ``And.intro #[k, p]
  -- table and proof as constants
  let tn ← mkAuxDeclName `tbl
  let tt := Expr.const (ns `Tbl) []
  addDecl (.defnDecl {name := tn, levelParams := [], type := tt, value := T, hints := .abbrev, safety := .safe})
  let on ← mkAuxDeclName `ok
  let ot := mkApp2 (.const (ns `Ok) []) c (.const tn [])
  addDecl (.thmDecl {name := on, levelParams := [], type := ot, value := p})
  return (.const tn [], .const on [])
/-- `code_rec`: like `code_proof` for the goal `Arrow (Eq a x) … f V`, where `V` is a recursive function. The context has the induction hypotheses
`∀ y …, … → Arrow (Eq a y) … g W`, one for each function of the group; their premises are left as goals. -/
elab "code_rec" : tactic => do
  let g ← getMainGoal
  let left ← g.withContext do
    let ty ← instantiateMVars (← g.getType)
    let v := ty.appArg!; let P := ty.appFn!
    let some cl ← unfoldDefinition? v | throwError "no definition of {v}"
    let cl ← whnfR cl
    unless cl.isAppOfArity ``semanticPrimitives.v.Recclosure 3 do throwError "{v} isn't a recursive function"
    let #[E, funs, n] := cl.getAppArgs | throwError "Recclosure"
    let facts ← factTable
    -- the values of the group: short names, as the hypotheses write them
    let mut names : Std.HashMap String Expr := {}
    for d in (← getLCtx) do
      let t ← instantiateMVars d.type
      let c := t.getForallBody
      if c.isApp && c.appArg!.isConst then
        if let some u ← unfoldDefinition? c.appArg! then
          if u.isAppOfArity ``semanticPrimitives.v.Recclosure 3 then names := names.insert (idText u.appArg!) c.appArg!
    names := names.insert (idText n) v
    let some (_, fs) := funs.listLit? | throwError "functions"
    let mut es := #[]
    for f in fs do
      let m := f.appFn!.appArg!
      es := es.push (← mkAppM ``Prod.mk #[m, names.getD (idText m) (mkApp3 cl.getAppFn E funs m)])
    let L ← mkListLit (← mkAppM ``Prod #[← inferType n, ← inferType v]) es.toList
    let ((), st) ← (do
      let w ← kwhnf (mkApp2 (.const (ns `frec) []) funs n)
      let some xe := (if w.isAppOfArity ``Option.some 2 then some w.appArg! else none) | throwError "function {n}"
      let xe ← kwhnf xe
      let x := xe.appFn!.appArg!; let b := xe.appArg!
      let (tn, on) ← conTable E b
      let T ← whnfR P.appFn!
      let #[α, β, a, Q] := T.getAppArgs | throwError "a function has relation {T}"
      let f := P.appArg!
      let tr := Expr.const ``Bool.true []; let k := rflOf (.const ``Bool []) tr
      let k2 := rflOf (← inferType w) w
      let k3 := rflOf (← inferType L) L
      let known := if a.isAppOfArity ``ml_translator.Eq 3 then some a.appArg! else none
      let pr := match known with
        | some y => mkAppN (.const (ns `recurEq) []) #[α, β, a.appFn!.appArg!, Q, f, E, funs, n, x, b, y, L, k, k2, k3]
        | none => mkAppN (.const (ns `recur) []) #[α, β, a, Q, f, E, funs, n, x, b, L, k, k2, k3]
      let .forallE _ d _ _ ← whnf (← inferType pr) | throwError "recur"
      let m ← mkFreshExprSyntheticOpaqueMVar d
      g.assign (← mkExpectedTypeHint (mkApp pr m) ty)
      let mut g1 := m.mvarId!
      let mut y := known
      if known.isNone then
        let (y', g') ← g1.intro `x; y := some (.fvar y'); g1 := g'
      let (_, g2) ← g1.intro `w; let (_, g2) ← g2.intro `h
      g1 := g2
      let mut T := Q; let mut r := mkApp f y.get!; let mut e ← whnfR b
      -- the other arguments
      while e.isAppOf ``ast.exp.Fun && (← whnfR T).isAppOfArity ``ml_translator.Arrow 4 do
        T ← whnfR T
        let #[α, β, a, Q] := T.getAppArgs | throwError "Arrow"
        let #[z, e'] := e.getAppArgs | throwError "Fun"
        let (z1, g2) ← g1.withContext do
          let env := (← instantiateMVars (← g1.getType)).getAppArgs[0]!
          let L := env.appFn!.appArg!
          let known := if a.isAppOfArity ``ml_translator.Eq 3 then some a.appArg! else none
          let pr := match known with
            | some y => mkAppN (.const (ns `fnEq) []) #[α, β, a.appFn!.appArg!, Q, r, y, L, E, z, e']
            | none => mkAppN (.const (ns `fn) []) #[α, β, a, Q, r, L, E, z, e']
          let .forallE _ d _ _ ← whnf (← inferType pr) | throwError "fn"
          let m ← mkFreshExprSyntheticOpaqueMVar d
          g1.assign (← mkExpectedTypeHint (mkApp pr m) (← g1.getType))
          match known with
          | some y => pure (y, m.mvarId!)
          | none => do let (y, g) ← m.mvarId!.intro `x; pure (.fvar y, g)
        let (_, g2) ← g2.intro `w; let (_, g2) ← g2.intro `h
        g1 := g2; T := Q; r := mkApp r z1; e ← whnfR e'
      -- the equation of the function
      g1.withContext do
        let r1 ← instantiateMVars r
        let some fn := r1.getAppFn.constName? | throwError "function {r1}"
        let some eqn ← getUnfoldEqnFor? fn (nonRec := false) | throwError "no equation for {fn}"
        let c := Expr.const eqn r1.getAppFn.constLevels!
        let (ms, _, t) ← forallMetaTelescope (← inferType c)
        let some (_, l, u) := t.eq? | throwError "equation {t}"
        let n := l.getAppNumArgs
        let r0 := mkAppN r1.getAppFn (r1.getAppArgs.extract 0 n)
        unless ← isDefEq l r0 do throwError "equation {t} for {r1}"
        let mut u ← instantiateMVars u; let mut pf ← instantiateMVars (mkAppN c ms)
        for a in r1.getAppArgs.extract n r1.getAppNumArgs do
          u := mkApp u a; pf ← mkCongrFun pf a
        let env := (← instantiateMVars (← g1.getType)).getAppArgs[0]!
        let q ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``ml_translator.Eval #[env, e, mkApp T u.headBeta])
        g1.assign (← mkExpectedTypeHint (← mkAppM (ns `cast) #[q, ← mkEqSymm pf]) (← g1.getType))
        ReaderT.run (chk q.mvarId!) {E, T := tn, ok := on, facts, eqs := true}
      let done ← instantiateMVars (.mvar g)
      for m in (← getMVarsNoDelayed done) do
        unless (← get).left.contains m do
          if ← m.withContext do isProp (← m.getType) then modify (fun s => {s with left := s.left.push m}) else throwError "not solved: {m}" : StateRefT St TacticM Unit).run {}
    st.left.filterM fun m => return !(← m.isAssigned)
  replaceMainGoal left.toList

/-- `code_proof`; `code_proof eqs` keeps an equation for each result of a call -/
elab "code_proof" q:(&" eqs")? : tactic => do
  let g ← getMainGoal
  let left ← g.withContext do
    let ty ← instantiateMVars (← g.getType)
    let v := ty.appArg!; let P := ty.appFn!
    let some vn := v.getAppFn.constName? | throwError "the value isn't a constant"
    let some cl ← unfoldDefinition? v | throwError "no definition of {vn}"
    let cl ← whnfR cl
    unless cl.isAppOfArity ``semanticPrimitives.v.Closure 3 do throwError "{vn} isn't a closure"
    let #[E, n, b] := cl.getAppArgs | throwError "closure"
    let facts ← factTable
    let ((), st) ← (do
      let (tn, on) ← conTable E b
      let nilL ← mkListLit (← inferType (← mkAppM ``Prod.mk #[n, v])) []
      let env ← mkAppM (ns `EV) #[nilL, E]
      let m ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``ml_translator.Eval #[env, ← mkAppM ``ast.exp.Fun #[n, b], P])
      let pf ← mkAppM (ns `closure) #[m]
      -- unfold the function
      ReaderT.run (chk m.mvarId!) {E, T := tn, ok := on, facts, eqs := q.isSome}
      let done ← instantiateMVars pf
      for m in (← getMVarsNoDelayed done) do
        unless (← get).left.contains m do
          if ← m.withContext do isProp (← m.getType) then modify (fun s => {s with left := s.left.push m}) else throwError "not solved: {m}"
      g.assign (← mkExpectedTypeHint done ty) : StateRefT St TacticM Unit).run {}
    st.left.filterM fun m => return !(← m.isAssigned)
  replaceMainGoal left.toList
/-- the value of code without variables, and the proof that it has this value in every state -/
partial def evalC (E e : Expr) : StateRefT St TacticM (Expr × Expr) := do
  let e ← whnfR e
  match e.getAppFn.constName? with
  | some ``ast.exp.Lit => return (← mkAppM ``semanticPrimitives.v.Litv #[e.appArg!], mkApp2 (.const (ns `evLit) []) E e.appArg!)
  | some ``ast.exp.Ident =>
    let some (w, k) ← global E false e.appArg! | throwError "{e} isn't bound"
    return (w, mkAppN (.const (ns `evVar) []) #[E, e.appArg!, w, k])
  | some ``ast.exp.App =>
    let p := mkApp (.const (ns `evFalse) []) E
    let t ← inferType p
    unless ← isDefEq t.appFn!.appArg! e do
      let t := (← whnfR t); throwError "the value of {e} isn't known ({t})"
    return (t.appArg!, p)
  | some ``ast.exp.Con =>
    let some (_, es) := e.appArg!.listLit? | throwError "arguments"
    let vT := Expr.const ``semanticPrimitives.v []
    let mut ws := mkApp (.const ``List.nil [0]) vT; let mut p := mkApp (.const (ns `EvL.nil) []) E
    let eT := Expr.const ``ast.exp []; let mut el := mkApp (.const ``List.nil [0]) eT
    for x in es.toArray.reverse do
      let (w, q) ← evalC E x
      p := mkAppN (.const (ns `EvL.cons) []) #[E, x, w, el, ws, q, p]
      el := mkApp3 (.const ``List.cons [0]) eT x el; ws := mkApp3 (.const ``List.cons [0]) vT w ws
    let c := e.appFn!.appArg!
    if c.isAppOfArity ``Option.some 2 then
      let i := c.appArg!
      let some (x, k) ← global E true i | throwError "constructor {i} isn't bound"
      let a := x.appFn!.appArg!; let st := x.appArg!
      let w ← mkAppM ``semanticPrimitives.v.Conv #[← mkAppM ``Option.some #[st], ws]
      return (w, mkAppN (.const (ns `evCon) []) #[E, i, st, el, ws, a, k, p, rflOf (.const ``Nat []) a])
    else
      let w ← mkAppM ``semanticPrimitives.v.Conv #[c.replace fun x => if x.isAppOfArity ``Option.none 1 then some (mkApp (.const ``Option.none [0]) (.const ``semanticPrimitives.stamp [])) else none, ws]
      return (w, mkAppN (.const (ns `evTup) []) #[E, el, ws, p])
  | _ => throwError "the value of {e} isn't known"

/-- the same for a constant value `HOL.Aux.specPick …`; its code has no parameters -/
elab "code_value" : tactic => do
  let g ← getMainGoal
  let left ← g.withContext do
    let ty ← instantiateMVars (← g.getType)
    let v := ty.appArg!; let P := ty.appFn!
    let some cl ← unfoldDefinition? v | throwError "no definition of {v}"
    let some sp := cl.find? (·.isAppOf ``HOL.Aux.specPick) | throwError "no `specPick`"
    let p := sp.appArg!
    let some er := p.find? (·.isAppOf ``ml_prog.eval_rel) | throwError "no code"
    let #[_, _, E, e, _, _] := er.getAppArgs | throwError "eval_rel"
    let some nc := p.find? (·.isAppOf ``ml_translator.no_change_refs) | throwError "no_change_refs"
    let N := nc
    let facts ← factTable
    let (_, st) ← (do
      let nilL ← mkListLit (← mkAppM ``Prod #[.const ``mlstring.mlstring [], .const ``semanticPrimitives.v []]) []
      let env ← mkAppM (ns `EV) #[nilL, E]
      let m ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``ml_translator.Eval #[env, e, P])
      let tt := Expr.const (ns `Tbl) []
      let ok ← mkFreshExprMVar none
      ReaderT.run (chk m.mvarId!) {E, T := tt, ok, facts}
      let (w, k) ← evalC E e
      let hp ← withLocalDeclD `x (.const ``semanticPrimitives.v []) fun x => do
        let b := (p.beta #[x])
        mkLambdaFVars #[x] (mkApp2 (.const ``Eq.refl [1]) (mkSort 0) b)
      let part (e : Expr) (what : String) : TacticM Expr := do
        let e ← instantiateMVars e
        if e.hasExprMVar then return e
        let nm ← mkAuxDeclName `code
        note what
        addDecl (.thmDecl {name := nm, levelParams := [], type := ← instantiateMVars (← inferType e), value := e})
        note "checked"
        return .const nm []
      let m ← part m "Eval"; let k ← part k "value"; let hp ← part hp "property"
      let done ← instantiateMVars (mkAppN (.const (ns `const) []) #[E, e, P, w, p, N, m, k, hp])
      note "all"
      if ← dbgRef.get then
        let .forallE _ d _ _ ← whnfR (← inferType done.appFn!) | pure ()
        note (toString ((← ppExpr d).pretty |>.take 900))
        note (toString ((← ppExpr (← inferType hp)).pretty |>.take 900))
      for m in (← getMVarsNoDelayed done) do
        unless (← get).left.contains m do modify fun s => {s with left := s.left.push m}
      g.assign (← mkExpectedTypeHint done ty) : StateRefT St TacticM Unit).run {}
    st.left.filterM fun m => return !(← m.isAssigned)
  replaceMainGoal left.toList
end Aux.CodeProof.Tac
