/-
  Auxiliary (kernel functions, part C): the tactic `hk`, a syntax directed evaluator of translated code, pure
  (`Eval env e (T x)`) and monadic (`EvalM ro env st e Q H`).  It extends `mc` of `CakeML.Aux.MCUPartC.Tactic`:
  shape assertions, monadic calls, exceptions, and string literals in patterns.
  The certificate of the value `f_v` is found under the name `c_f_v` or `f_v_thm`.
-/
import Lean
import CakeML.Aux.M24PartC.Shadow
import CakeML.Aux.M24PartC.MonadRules

noncomputable section
open Classical
namespace Aux.M24PartC
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog set_sep cfHeapsBase
open ml_monad_translatorBase ml_monad_translator
open ml_translator hiding Eq And write_list
open _root_.Aux.M7PartE

theorem varMA {σ φ : Type} {ro : Prop} {H : (σ → hprop) × ffi_proj φ} {env : sem_env v} {st : σ}
    {P : v → Prop} {R : σ → σ × result (List v) v → Prop} {k : «namespace».id mlstring mlstring} {w : v}
    (hn : getName env.v k = some w) (hw : MA ro H P R w) :
    EvalM ro env st (ast.Ident k) (PV (MA ro H P R)) H := varK hn hw

theorem funArr {α β σ φ : Type} {ro : Prop} {H : (σ → hprop) × ffi_proj φ} {env : sem_env v} {st : σ}
    {a : α → v → Prop} {R : ml_monad_translator.H β σ} {f : α → β} {n : mlstring} {e : exp}
    (h : ∀ x u, a x u → ∀ st, EvalM ro (write n u env) st e (R (f x)) H) :
    EvalM ro env st (Fun n e) (PURE (ArrowP ro H (PURE a) R) f) H :=
  _root_.Aux.MCUPartD.funM fun st w x hw => h x w hw st

/-- a hint: the function that an anonymous function of the program implements -/
def Use {α : Type} (_ : α) : Prop := True
theorem use {α : Type} (f : α) : Use f := trivial

/-- the shape assertion `sa` holds for the values of the relation `T` -/
def ShOK {α : Type} (c : «namespace» mlstring mlstring (Nat × stamp)) (sa : shape_assert) (T : α → v → Prop) : Prop :=
  ∀ x w, T x w → check_shape c sa w

theorem sh_use {α : Type} {c : «namespace» mlstring mlstring (Nat × stamp)} {sa : shape_assert} {T : α → v → Prop}
    {x : α} {w : v} (h : ShOK c sa T) (g : T x w) : check_shape c sa w := h x w g

/-! functions that are applied only to the elements of a list -/

def On {α : Type} (l : List α) (A : α → v → Prop) (x : α) (u : v) : Prop := x ∈ l ∧ A x u

theorem On.mem {α : Type} {l : List α} {A : α → v → Prop} {x : α} {u : v} (h : On l A x u) : x ∈ l := h.1
theorem On.rel {α : Type} {l : List α} {A : α → v → Prop} {x : α} {u : v} (h : On l A x u) : A x u := h.2

theorem listOn {α : Type} {A : α → v → Prop} (l : List α) (w : v) (h : LIST_TYPE A l w) : LIST_TYPE (On l A) l w := by
  suffices g : ∀ k : List α, (∀ x ∈ k, x ∈ l) → ∀ w, LIST_TYPE A k w → LIST_TYPE (On l A) k w from g l (fun _ h => h) w h
  intro k
  induction k with
  | nil => exact fun _ _ h => h
  | cons x k ih =>
    rintro hk _ ⟨u,z,rfl,h1,h2⟩
    exact ⟨u,z,rfl,⟨hk x (.head _),h1⟩,ih (fun y hy => hk y (.tail _ hy)) z h2⟩

theorem apPre {P P' Q : v → Prop} {u : v} (h : Ap P Q u) (g : ∀ w, P' w → P w) : Ap P' Q u :=
  fun w hw => h w (g w hw)

/-- a certificate `f` of a function on lists, used for a function that is certified only on the list -/
theorem onList {α : Type} {A : α → v → Prop} {F Q : v → Prop} {l : List α} {u : v}
    (h : Ap F (Ap (LIST_TYPE (On l A) l) Q) u) : Ap F (Ap (LIST_TYPE A l) Q) u :=
  ap_mono h fun _ g => apPre g (listOn l)

/-! two mutually recursive functions of two arguments -/

theorem recMut {α β γ α' β' γ' : Type} {A : α → v → Prop} {B : β → v → Prop} {C : γ → v → Prop}
    {A' : α' → v → Prop} {B' : β' → v → Prop} {C' : γ' → v → Prop}
    {fs : List (mlstring × mlstring × exp)} {env : sem_env v} {k k' n1 n2 m1 m2 : mlstring} {e e' : exp}
    {f : α → β → γ} {f' : α' → β' → γ'} (μ : α → Nat) (μ' : α' → Nat)
    (h1 : nodup (fs.map Prod.fst) = true) (h2 : findR k fs = some (n1,Fun n2 e)) (h3 : findR k' fs = some (m1,Fun m2 e'))
    (g : ∀ x y, (∀ x' y', μ x' < μ x → Ap (A x') (Ap (B y') (C (f x' y'))) (Recclosure env fs k)) →
        (∀ x' y', μ' x' < μ x → Ap (A' x') (Ap (B' y') (C' (f' x' y'))) (Recclosure env fs k')) →
        ∀ u1 u2, A x u1 → B y u2 → ml_translator.Eval (write n2 u2 (write n1 u1 (recEnv fs env))) e (C (f x y)))
    (g' : ∀ x y, (∀ x' y', μ x' < μ' x → Ap (A x') (Ap (B y') (C (f x' y'))) (Recclosure env fs k)) →
        (∀ x' y', μ' x' < μ' x → Ap (A' x') (Ap (B' y') (C' (f' x' y'))) (Recclosure env fs k')) →
        ∀ u1 u2, A' x u1 → B' y u2 → ml_translator.Eval (write m2 u2 (write m1 u1 (recEnv fs env))) e' (C' (f' x y))) :
    Arrow A (Arrow B C) f (Recclosure env fs k) ∧ Arrow A' (Arrow B' C') f' (Recclosure env fs k') := by
  have key : ∀ m, (∀ x y, μ x = m → ∀ u1 u2, A x u1 → B y u2 →
        ml_translator.Eval (write n2 u2 (write n1 u1 (recEnv fs env))) e (C (f x y))) ∧
      (∀ x y, μ' x = m → ∀ u1 u2, A' x u1 → B' y u2 →
        ml_translator.Eval (write m2 u2 (write m1 u1 (recEnv fs env))) e' (C' (f' x y))) := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      constructor
      · rintro x y rfl
        exact g x y
          (fun x' y' hl => recE h1 h2 fun u1 hu1 => funE fun u2 hu2 => (ih _ hl).1 x' y' rfl u1 u2 hu1 hu2)
          (fun x' y' hl => recE h1 h3 fun u1 hu1 => funE fun u2 hu2 => (ih _ hl).2 x' y' rfl u1 u2 hu1 hu2)
      · rintro x y rfl
        exact g' x y
          (fun x' y' hl => recE h1 h2 fun u1 hu1 => funE fun u2 hu2 => (ih _ hl).1 x' y' rfl u1 u2 hu1 hu2)
          (fun x' y' hl => recE h1 h3 fun u1 hu1 => funE fun u2 hu2 => (ih _ hl).2 x' y' rfl u1 u2 hu1 hu2)
  exact ⟨fun x => recE h1 h2 fun u1 hu1 => funA fun y u2 hu2 => (key _).1 x y rfl u1 u2 hu1 hu2,
    fun x => recE h1 h3 fun u1 hu1 => funA fun y u2 hu2 => (key _).2 x y rfl u1 u2 hu1 hu2⟩

end Aux.M24PartC
end

namespace Aux.M24PartC.Meta
open Lean Lean.Meta Lean.Elab Lean.Elab.Tactic
open Aux.MCUPartC.Meta (MC kwhnf attempt headName unifyP evalArgs applyRule lookup ruleNames conName idString
  closeProps useFact isPairMatch)

def spaces : List Name := [`Aux.M24PartC, `Aux.MCUPartC]

def findAux (s : String) : MetaM (Option Name) := do
  for n in spaces do
    let c := n ++ Name.mkSimple s
    if (← getEnv).contains c then return some c
  return none

def lastStr : Name → String
  | .str _ s => s
  | _ => ""

def mainThm (n : Name) : Name :=
  match n with
  | .str p s => .str p (s ++ "_thm")
  | n => n

def candidates (hints : Array Expr) (w : Expr) : MetaM (Array Expr) := do
  let mut res := #[]
  for d in (← getLCtx) do
    unless d.isImplementationDetail do
      if ← isProp d.type then res := res.push d.toExpr
  res := res.reverse ++ hints
  if let .const n _ := w then
    if let some c ← findAux ("c_" ++ lastStr n) then res := res.push (← mkConstWithFreshMVarLevels c)
    let c := `Aux.MCUPartC ++ Name.mkSimple ("c_" ++ "_".intercalate (n.components.map (·.toString)))
    if (← getEnv).contains c then res := res.push (mkConst c)
    -- the theorems about the kernel functions are proved from certificates `c_f_v`, not the other way round
    unless n.getPrefix == `ml_hol_kernel_funsProg do
      if (← getEnv).contains (mainThm n) then res := res.push (mkConst (mainThm n))
  return res

inductive Job where
  | syn (k : Nat) (g : MVarId)
  | go (g : MVarId)
  | goM (g : MVarId)
  | mon (g : MVarId)
  | pick (g : MVarId)
  | prem (tail : Bool) (g : MVarId)

/-! goals about `EvalM` -/

structure MArgs where
  ro : Expr
  env : Expr
  st : Expr
  e : Expr
  p : Expr
  h : Expr

def mArgs (t : Expr) : MetaM MArgs := do
  let t := (← instantiateMVars t).consumeMData.headBeta
  unless t.isAppOf ``ml_monad_translator.EvalM do throwError "hk: not a monadic evaluation{indentExpr t}"
  let a := t.getAppArgs
  let n := a.size
  return ⟨a[n-6]!, a[n-5]!, a[n-4]!, ← withReducible (whnf a[n-3]!), a[n-2]!, a[n-1]!⟩

def betaType (g : MVarId) : MetaM Unit := do
  g.setType (← Core.betaReduce (← instantiateMVars (← g.getType)))

/-- instantiate a rule for `EvalM`; the explicit premises are returned -/
def applyRuleM (g : MVarId) (rule : Name) : MetaM (Array MVarId) := g.withContext do
  let (ms, bis, c) ← withReducible (forallMetaTelescopeReducing (← inferType (mkConst rule)))
  let a ← mArgs (← g.getType)
  let b ← mArgs c
  unless ← withReducible (isDefEq b.e a.e) do throwError "hk: rule {rule} does not match"
  unless ← withReducible (isDefEq b.env a.env) do throwError "hk: environment of {rule}"
  unless ← isDefEq b.h a.h do throwError "hk: heap of {rule}"
  unless ← isDefEq b.ro a.ro do throwError "hk: flag of {rule}"
  unless ← isDefEq b.st a.st do throwError "hk: state of {rule}"
  unless ← isDefEq b.p a.p do throwError "hk: {rule} proves{indentExpr b.p}\nexpected{indentExpr a.p}"
  let mut res := #[]
  for m in ms, bi in bis do
    let m' := m.mvarId!
    unless ← m'.isAssigned do
      if bi.isInstImplicit then
        unless ← (try let i ← synthInstance (← inferType m); isDefEq m i catch _ => pure false) do
          res := res.push m'
      else if ← isProp (← inferType m) then
        betaType m'
        res := res.push m'
  g.assign (mkAppN (mkConst rule) ms)
  return res

/-- the function variable at the head of an application -/
def appHead : Nat → Expr → MetaM (Option Expr)
  | 0, _ => return none
  | k+1, e => do
    let e ← withReducible (whnf e)
    if e.isAppOf ``ast.exp.Ident then return some (e.getArg! 0)
    if e.isAppOf ``ast.exp.App && (← withReducible (whnf (e.getArg! 0))).isAppOf ``ast.op.Opapp then
      let some (_, cs) := (← instantiateMVars (e.getArg! 1)).listLit? | return none
      match cs with
      | f :: _ => appHead k f
      | [] => return none
    else return none

/-- is `e` a call of a monadic function (or an operation on a reference)? -/
def isMon (hints : Array Expr) (env e : Expr) : MetaM Bool := do
  let e ← withReducible (whnf e)
  unless e.isAppOf ``ast.exp.App do return false
  let o ← withReducible (whnf (e.getArg! 0))
  if o.isAppOf ``ast.op.Opderef || o.isAppOf ``ast.op.Opassign then return true
  unless o.isAppOf ``ast.op.Opapp do return false
  let some n ← appHead 10 e | return false
  let w ← lookup env n
  for f in ← candidates hints w do
    let (_, _, c) ← withReducible (forallMetaTelescopeReducing (← inferType f))
    let c := (← instantiateMVars c).headBeta
    if (c.isAppOf ``ml_monad_translator.ArrowP || c.isAppOf ``Aux.M24PartC.MA) && c.appArg! == w then return true
  return false

/-! shapes -/

def shapeOf : Nat → Expr → MetaM Expr
  | 0, _ => throwError "hk: shape"
  | k+1, T => do
    let some c ← findAux ("sh_" ++ lastStr (headName T)) | throwError "hk: no shape lemma for{indentExpr T}"
    match headName T with
    | ``ml_translator.LIST_TYPE => mkAppM c #[← shapeOf k T.appArg!]
    | ``ml_translator.PAIR_TYPE => mkAppM c #[← shapeOf k T.appFn!.appArg!, ← shapeOf k T.appArg!]
    | _ => mkConstWithFreshMVarLevels c

def proveShape (g : MVarId) : MetaM Unit := g.withContext do
  let t ← instantiateMVars (← g.getType)
  let w := t.appArg!
  for d in (← getLCtx) do
    unless d.isImplementationDetail do
      let s ← instantiateMVars d.type
      if s.isApp && s.appArg! == w && s.appFn!.isApp then
        let ok ← try
            let pr ← mkAppM ``Aux.M24PartC.sh_use #[← shapeOf 10 s.appFn!.appFn!, d.toExpr]
            g.assign (← mkExpectedTypeHint pr t)
            pure true
          catch _ => pure false
        if ok then return
  throwError "hk: shape of{indentExpr t}"

/-! splitting values -/

/-- split the hypothesis that represents `w` (a variable) -/
def invert (g : MVarId) (w : Expr) : MetaM (Array MVarId) := g.withContext do
  for d in (← getLCtx) do
    unless d.isImplementationDetail do
      let t ← instantiateMVars d.type
      if t.isApp && t.appArg! == w then
        let .str _ s := headName t | continue
        if let some c ← findAux ("inv_" ++ s) then
          let h := d.fvarId
          let x := t.appFn!.appArg!
          if x.isFVar then
            let pr ← mkAppM c #[mkFVar h]
            let g ← g.assert `hinv (← inferType pr) pr
            let (h', g) ← g.intro1P
            -- the hypothesis is kept: the code may use the whole value again
            let gs ← g.cases h'
            return gs.map (·.mvarId)
          else
            let ty ← inferType x
            let T := t.appFn!.appFn!
            let tgt ← g.getType
            let g2 ← withLocalDeclD `val ty fun y => do
              let e1 ← mkEq x y
              let stmt ← mkArrow e1 (← mkArrow (mkApp2 T y w) tgt)
              let stmt ← mkForallFVars #[y] stmt
              mkFreshExprSyntheticOpaqueMVar stmt
            g.assign (mkApp3 g2 x (← mkEqRefl x) (mkFVar h))
            let g ← g2.mvarId!.tryClear h
            let (fv, g) ← g.introNP 3
            return ← g.withContext do
              let pr ← mkAppM c #[mkFVar fv[2]!]
              let g ← g.assert `hinv (← inferType pr) pr
              let (h', g) ← g.intro1P
              let gs ← g.cases h'
              return gs.map (·.mvarId)
  throwError "hk: no representation of the value{indentExpr w}\n{g}"

/-- the variable on which the evaluation of `e` is stuck -/
def stuckVar : Nat → Expr → MetaM (Option Expr)
  | 0, _ => return none
  | k+1, e => do
    let e ← kwhnf e
    let f := e.getAppFn
    if f.isFVar then return some f
    match f with
    | .proj _ _ s => stuckVar k s
    | .const n _ =>
      match (← getEnv).find? n with
      | some (.recInfo r) =>
        if r.getMajorIdx < e.getAppNumArgs then stuckVar k (e.getArg! r.getMajorIdx) else return none
      | _ => return none
    | _ => return none

/-- the literals to which the hypotheses say that `x` is not equal -/
def unequal (x : Expr) : MetaM (Array (Expr × Expr)) := do
  let mut r := #[]
  for d in (← getLCtx) do
    unless d.isImplementationDetail do
      let t ← instantiateMVars d.type
      let e := if t.isAppOfArity ``Not 1 then t.appArg! else if t.isAppOfArity ``Ne 3 then
        mkApp3 (mkConst ``Eq [1]) (t.getArg! 0) (t.getArg! 1) (t.getArg! 2) else t
      if e.isAppOfArity ``Eq 3 && !(e == t) && e.getArg! 1 == x then r := r.push (e.getArg! 2, d.toExpr)
  return r

/-- the string literals of the patterns -/
def patLits (ps : Expr) : MetaM (Array Expr) := do
  let mut r := #[]
  let mut l ← withReducible (whnf (← instantiateMVars ps))
  while l.isAppOfArity ``List.cons 3 do
    let c ← withReducible (whnf (l.getArg! 1))
    let p ← instantiateMVars (c.getArg! 2)
    let q := p.replace fun s =>
      if s.isAppOfArity ``ast.pat.Plit 1 then some s else none
    let ls := collect q #[]
    r := r ++ ls
    l ← withReducible (whnf (l.getArg! 2))
  return r
where
  collect (e : Expr) (r : Array Expr) : Array Expr :=
    match e with
    | .app f a =>
      if e.isAppOfArity ``ast.pat.Plit 1 then
        if a.isAppOfArity ``ast.lit.StrLit 1 then r.push a.appArg! else r
      else collect a (collect f r)
    | .mdata _ e => collect e r
    | _ => r

/-- the shadow of a value, a proof of `good`, and whether there are marks -/
def shadow : Nat → Expr → MetaM (Expr × Expr × Bool)
  | 0, _ => throwError "hk: shadow"
  | k+1, w => do
    let w ← withReducible (whnf w)
    if w.isAppOfArity ``semanticPrimitives.v.Litv 1 then
      let l := w.appArg!
      if l.isAppOfArity ``ast.lit.StrLit 1 then
        if let some (s, h) := (← unequal l.appArg!)[0]? then
          return (mkApp2 (mkConst ``SV.ne) l.appArg! s, mkApp3 (mkConst ``good_ne) l.appArg! s h, true)
    if w.isAppOfArity ``semanticPrimitives.v.Conv 2 then
      if let some (_, us) := w.appArg!.listLit? then
        let mut xs := mkConst ``SVs.nil
        let mut pr := mkConst ``goods_nil
        let mut any := false
        for u in us.reverse do
          let (s, p, a) ← shadow k u
          pr := mkApp4 (mkConst ``goods_cons) s xs p pr
          xs := mkApp2 (mkConst ``SVs.cons) s xs
          any := any || a
        if any then
          let o := w.appFn!.appArg!
          return (mkApp2 (mkConst ``SV.con) o xs, mkApp3 (mkConst ``good_con) o xs pr, true)
    return (mkApp (mkConst ``SV.val) w, mkApp (mkConst ``good_val) w, false)

def run (hints : Array Expr) : Nat → Job → MC Unit
  | 0, _ => throwError "hk: out of fuel"
  | fuel+1, .prem tail g => do
    if ← g.isAssigned then return
    betaType g
    let (fs, g) ← g.intros
    let g ← fs.foldlM (init := g) fun g f => g.withContext do
      if (← instantiateMVars (← f.getType)).isAppOf ``On then
        let p1 ← mkAppM ``On.mem #[mkFVar f]
        let p2 ← mkAppM ``On.rel #[mkFVar f]
        let (_, g) ← (← g.assert `hmem (← inferType p1) p1).intro1P
        let (_, g) ← (← g.assert `hrel (← inferType p2) p2).intro1P
        pure g
      else pure g
    let t := (← instantiateMVars (← g.getType)).headBeta
    if t.isAppOf ``ml_translator.Eval then
      if tail then run hints fuel (.go g) else run hints fuel (.syn 0 g)
    else if t.isAppOf ``ml_monad_translator.EvalM then
      if tail then run hints fuel (.goM g) else run hints fuel (.mon g)
    else if t.isAppOf ``Exists then run hints fuel (.pick g)
    else if t.isAppOf ``And then
      for g' in ← g.constructor do run hints fuel (.prem tail g')
    else if t.isAppOf ``semanticPrimitives.check_shape then
      if (← attempt (proveShape g)).isSome then modify (·.push g)
    else if t.isAppOf ``Eq && (t.getArg! 1).isAppOf ``Aux.M7PartE.getName then
      g.withContext do
        let r ← kwhnf (t.getArg! 1)
        unless ← isDefEq (t.getArg! 2) r do throwError "hk: lookup{indentExpr t}"
        g.assign (← mkExpectedTypeHint (← mkEqRefl r) (← instantiateMVars t))
    else modify (·.push g)
  | fuel+1, .pick g => g.withContext do
    let t ← instantiateMVars (← g.getType)
    -- ∃ bs d, pick c w ps = some (bs,d) ∧ body
    let l1 := t.appArg!
    let l2 := l1.bindingBody!.appArg!
    let body := l2.bindingBody!.appArg!
    let pickE := l2.bindingBody!.appFn!.appArg!.getArg! 1
    let c := pickE.getArg! 0
    let w := pickE.getArg! 1
    let ps := pickE.getArg! 2
    let P := mkLambda `bs .default l1.bindingDomain! (mkLambda `d .default l2.bindingDomain! body)
    let finish (r lhs : Expr) (shad : Option (Expr × Expr)) : MC Unit := do
      let p ← whnfCore r.appArg!
      let bs := p.getArg! 2
      let d := p.getArg! 3
      let some' := mkApp2 (mkConst ``Option.some [0]) (r.getArg! 0) (mkAppN p.getAppFn #[p.getArg! 0, p.getArg! 1, bs, d])
      let h ← mkExpectedTypeHint (← mkEqRefl some') (← mkEq lhs some')
      let g' ← mkFreshExprSyntheticOpaqueMVar ((body.instantiateRev #[bs, d]).headBeta)
      let pr := match shad with
        | none => mkAppN (mkConst ``pickX) #[c, w, ps, P, bs, d, h, g']
        | some (s, hs) => mkAppN (mkConst ``pickS) #[c, ps, P, s, hs, bs, d, h, g']
      g.assign (← mkExpectedTypeHint pr t)
      run hints fuel (.prem true g'.mvarId!)
    let mut r ← kwhnf pickE
    if r.isAppOfArity ``Option.some 2 then finish r pickE none; return
    let (s, hs, any) ← shadow 50 w
    if any then
      let pickE' := mkApp3 (mkConst ``picks) c s ps
      r ← kwhnf pickE'
      if r.isAppOfArity ``Option.some 2 then finish r pickE' (some (s, hs)); return
    let some u ← stuckVar 200 r | throwError "hk: the match is stuck{indentExpr r}"
    if (← inferType u).isConstOf ``mlstring.mlstring then
      let no := (← unequal u).map (·.1)
      let some l := (← patLits ps).find? (fun l => !no.contains l)
        | throwError "hk: the match is stuck on the string {u}{indentExpr r}"
      let (g1, g2) ← g.byCases (← mkEq u l) `hstr
      let (_, g1') ← g1.mvarId.withContext (substCore g1.mvarId g1.fvarId (symm := true) <|> substCore g1.mvarId g1.fvarId)
      run hints fuel (.pick g1')
      run hints fuel (.pick g2.mvarId)
    else
      for g' in ← invert g u do run hints fuel (.pick g')
  | fuel+1, .go g => g.withContext do
    let (_env, e, p) ← evalArgs g
    let rule (r : Name) (tails : Array Bool) : MC Unit := do
      let gs ← applyRule g (mkConst r)
      for i in [0:gs.size] do run hints fuel (.prem (tails.getD i true) gs[i]!)
    match headName e with
    | ``ast.exp.Mat =>
      let s ← withReducible (whnf (e.getArg! 0))
      if s.isAppOf ``ast.exp.Ident then rule ``Aux.MCUPartC.matG #[false, true]
      else if s.isAppOf ``ast.exp.Con && (← isPairCon s) then rule ``Aux.MCUPartC.matPairC #[false, false, true]
      else rule ``Aux.M7PartE.matE #[false, true]
    | ``ast.exp.If => rule ``Aux.M7PartE.ifE #[false, true, true]
    | ``ast.exp.Let =>
      if (e.getArg! 0).isAppOf ``Option.none then
        if (← withReducible (whnf (e.getArg! 1))).isAppOf ``ast.exp.Assert then rule ``asE #[false, false, true]
        else rule ``Aux.MCUPartC.letN #[false, true]
      else rule ``Aux.M7PartE.letE #[false, true]
    | ``ast.exp.Fun =>
      let p' ← withReducible (whnf p)
      if p'.isAppOf ``ml_translator.Arrow then rule ``Aux.M7PartE.funA #[true]
      else rule ``Aux.M7PartE.funE #[true]
    | _ =>
      if p.isApp && !p.appArg!.getAppFn.isMVar && !p.isAppOf ``Aux.M7PartE.Ap then
        let (ms, _, c) ← forallMetaTelescope (← inferType (mkConst ``Aux.M7PartE.congrE))
        unless ← isDefEq (c.getArg! 0) (← evalArgs g).1 do throwError "hk: congr"
        unless ← isDefEq (c.getArg! 1) e do throwError "hk: congr"
        let q := c.getArg! 2
        unless ← isDefEq q.appFn! p.appFn! do throwError "hk: congr"
        unless ← isDefEq q.appArg! p.appArg! do throwError "hk: congr"
        let n := ms.size
        run hints fuel (.syn 0 ms[n-2]!.mvarId!)
        g.assign (mkAppN (mkConst ``Aux.M7PartE.congrE) ms)
        modify (·.push ms[n-1]!.mvarId!)
      else run hints fuel (.syn 0 g)
  | fuel+1, .goM g => g.withContext do
    let a ← mArgs (← g.getType)
    let e := a.e
    let p ← instantiateMVars a.p
    if p.isAppOf ``ml_monad_translator.MONAD then
      for g' in ← applyRuleM g ``pStart do run hints fuel (.goM g')
      return
    let rule (r : Name) (tails : Array Bool) : MC Unit := do
      let gs ← applyRuleM g r
      for i in [0:gs.size] do run hints fuel (.prem (tails.getD i true) gs[i]!)
    match headName e with
    | ``ast.exp.Mat =>
      let s ← withReducible (whnf (e.getArg! 0))
      if s.isAppOf ``ast.exp.Ident then rule ``pMat #[false, true]
      else if ← isPairCon s then rule ``pMatPair #[false, false, true]
      else rule ``Aux.M7PartE.matM #[false, true]
    | ``ast.exp.If => rule ``pIf #[false, true, true]
    | ``ast.exp.Let =>
      let e1 ← withReducible (whnf (e.getArg! 1))
      if (e.getArg! 0).isAppOf ``Option.none then
        if e1.isAppOf ``ast.exp.Assert then rule ``asM #[false, false, true]
        else throwError "hk: sequence{indentExpr e}"
      else if ← isMon hints a.env e1 then rule ``pBind #[false, true, true]
      else if [``ast.exp.Mat, ``ast.exp.If, ``ast.exp.Let, ``ast.exp.Handle, ``ast.exp.Raise].contains (headName e1) then
        if (← attempt (do
            let gs ← applyRuleM g ``letPM
            run hints fuel (.prem false gs[0]!)
            unless (← instantiateMVars (← gs[0]!.getType)).hasExprMVar do pure ()
            run hints fuel (.prem true gs[1]!))).isSome then rule ``pBindC #[true]
      else rule ``letPM #[false, true]
    | ``ast.exp.Raise =>
      let c ← withReducible (whnf (e.getArg! 0))
      let some s := idString 4 (← withReducible (whnf (c.getArg! 0))).appArg! | throwError "hk: raise"
      let some r ← findAux ("rl_" ++ s) | throwError "hk: exception {s}"
      rule r #[false, false, true]
    | ``ast.exp.Handle =>
      if (← attempt (rule ``pHandle #[true])).isSome then
        let some r ← findAux "hl_Clash" | throwError "hk: handle"
        rule r #[true]
    | _ =>
      if ← isMon hints a.env e then rule ``pCall #[false, true, true]
      else rule ``pRet #[false, true]
  | fuel+1, .mon g => g.withContext do
    let t ← instantiateMVars (← g.getType)
    let a ← mArgs t
    let e := a.e
    match headName e with
    | ``ast.exp.App =>
      let o ← withReducible (whnf (e.getArg! 0))
      let some (_, cs) := (← instantiateMVars (e.getArg! 1)).listLit? | throwError "hk: call"
      if o.isAppOf ``ast.op.Opapp then
        let [f, x] := cs | throwError "hk: call"
        let Qf ← mkFreshExprMVar (← inferType a.p)
        let mk (e p : Expr) : MetaM Expr := do
          let as := t.getAppArgs
          let n := as.size
          return mkAppN t.getAppFn ((as.set! (n-3) e).set! (n-2) p)
        let gf ← mkFreshExprSyntheticOpaqueMVar (← mk f Qf)
        run hints fuel (.mon gf.mvarId!)
        let Qf ← withReducible (whnf (← instantiateMVars Qf))
        if Qf.isAppOf ``ml_monad_translator.ArrowM then
          let as := Qf.getAppArgs
          let n := as.size
          let A ← withReducible (whnf as[n-3]!)
          let B := as[n-2]!
          let fn := as[n-1]!
          let (.forallE _ dom _ _) ← whnf (← inferType fn) | throwError "hk: function"
          let y ← mkFreshExprMVar dom
          let (P, pure?) ← if A.isAppOf ``ml_monad_translator.PURE then pure (A.appArg!, true)
            else if A.isAppOf ``ml_monad_translator.ArrowM then do
              let bs := A.getAppArgs
              let m := bs.size
              pure (← mkAppM ``ml_monad_translator.ArrowP #[bs[m-4]!, bs[m-3]!, bs[m-2]!, bs[m-1]!], false)
            else throwError "hk: argument{indentExpr A}"
          let hP := mkAppN (← mkAppOptM ``ml_monad_translator.PURE #[none, some (← inferType a.st), some P]) #[]
          let hf ← mkExpectedTypeHint gf (← mk f (← mkAppM ``ml_monad_translator.ArrowM #[a.ro, a.h, hP, B, fn]))
          -- the result is known before the argument
          let res := (mkApp B (mkApp fn y)).headBeta
          unless ← isDefEq res a.p do throwError "hk: the call gives{indentExpr res}\nexpected{indentExpr a.p}"
          let gx ← mkFreshExprSyntheticOpaqueMVar (← mk x (mkApp hP y))
          let pr ← mkAppM ``appA #[hf, gx]
          g.assign (← mkExpectedTypeHint pr t)
          if pure? then
            let gy ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``ml_translator.Eval #[a.env, x, (mkApp P y).headBeta])
            run hints fuel (.syn 0 gy.mvarId!)
            gx.mvarId!.assign (← argProof gy (← gx.mvarId!.getType))
          else
            let x' ← withReducible (whnf x)
            if x'.isAppOf ``ast.exp.Fun then
              -- a monadic program cannot be read off the code: it is given by a hint `Use f`
              for f in hints do
                let s ← instantiateMVars (← inferType f)
                if s.isAppOf ``Use && !(← y.mvarId!.isAssigned) then discard <| isDefEq y s.appArg!
              if (← instantiateMVars A).getAppArgs[A.getAppNumArgs-2]!.hasExprMVar then modify (·.push gx.mvarId!)
              else for g' in ← applyRuleM gx.mvarId! ``funArr do run hints fuel (.prem true g')
            else run hints fuel (.mon gx.mvarId!)
          -- functions whose argument type is known now
          for g' in (← get) do
            unless ← g'.isAssigned do
              let t ← instantiateMVars (← g'.getType)
              if t.isAppOf ``ml_monad_translator.EvalM then
                let q := (← mArgs t).p
                -- `PURE (ArrowP ro H A B) f`
                let r := if q.isAppOf ``ml_monad_translator.PURE then q.appFn!.appArg! else q
                if r.isAppOf ``ml_monad_translator.ArrowP && !(r.getAppArgs[r.getAppNumArgs-2]!).hasExprMVar then
                  for g2 in ← applyRuleM g' ``funArr do run hints fuel (.prem true g2)
        else if Qf.isAppOf ``PV then
          let M := Qf.appArg!
          unless M.isAppOf ``MA do throwError "hk: function value{indentExpr M}"
          let P := M.appFn!.appArg!
          let R := M.appArg!
          unless ← isDefEq R a.p do throwError "hk: the call gives{indentExpr R}\nexpected{indentExpr a.p}"
          let gy ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``ml_translator.Eval #[a.env, x, P])
          let hf ← mkExpectedTypeHint gf (← mk f Qf)
          g.assign (← mkExpectedTypeHint (← mkAppM ``appK #[hf, gy]) t)
          run hints fuel (.syn 0 gy.mvarId!)
        else throwError "hk: not a monadic function{indentExpr Qf}"
      else
        let s := if o.isAppOf ``ast.op.Opderef then "rd_" else "wr_"
        let n ← withReducible (whnf cs.head!)
        let w ← lookup a.env (n.getArg! 0)
        let some r ← findAux (s ++ lastStr (headName w)) | throwError "hk: reference{indentExpr w}"
        for g' in ← applyRuleM g r do run hints fuel (.prem false g')
    | ``ast.exp.Ident =>
      let n := e.getArg! 0
      let w ← lookup a.env n
      let gn ← mkAppM ``Aux.M7PartE.getName #[← mkAppM ``semanticPrimitives.sem_env.v #[a.env], n]
      let sm ← mkAppM ``Option.some #[w]
      let hn ← mkExpectedTypeHint (← mkEqRefl sm) (← mkEq gn sm)
      let mut err : MessageData := "no fact"
      for f in ← candidates hints w do
        let r ← attempt do
          let (ms, _, c) ← withReducible (forallMetaTelescopeReducing (← inferType f))
          let c := (← instantiateMVars c).headBeta
          unless c.isApp && c.appArg! == w do throwError "hk: other value"
          let pr := mkAppN f ms
          let mkVar (rule : Name) (q : Expr) : MetaM Unit := do
            unless ← isDefEq q a.p do throwError "hk: the function has{indentExpr q}\nexpected{indentExpr a.p}"
            let (rs, _, c') ← forallMetaTelescope (← inferType (mkConst rule))
            unless ← isDefEq (← inferType rs[rs.size-2]!) (← inferType hn) do throwError "hk: var"
            unless ← isDefEq (← inferType rs[rs.size-1]!) c do throwError "hk: var"
            unless ← isDefEq c' t do throwError "hk: var"
            rs[rs.size-2]!.mvarId!.assign hn
            rs[rs.size-1]!.mvarId!.assign pr
            g.assign (mkAppN (mkConst rule) rs)
          if c.isAppOf ``ml_monad_translator.ArrowP then
            let as := c.getAppArgs
            let k := as.size
            let q ← mkAppM ``ml_monad_translator.ArrowM #[as[k-6]!, as[k-5]!, as[k-4]!, as[k-3]!, as[k-2]!]
            unless ← isDefEq as[k-5]! a.h do throwError "hk: heap"
            mkVar ``varA (← instantiateMVars q)
          else if c.isAppOf ``MA then
            unless ← isDefEq (c.getAppArgs[c.getAppNumArgs-4]!) a.h do throwError "hk: heap"
            mkVar ``varMA (← mkAppOptM ``PV #[some (← inferType a.st), some c.appFn!])
          else throwError "hk: other type"
          closeProps ms
        match r with
        | none => return
        | some m =>
          unless (← m.toString) == "hk: other value" do err := m
      throwError "hk: nothing is known about{indentExpr w}\n{err}"
    | _ =>
      let q ← instantiateMVars a.p
      throwError "hk: no monadic call{indentExpr e}\nfor{indentExpr q}"
  | fuel+1, .syn k g => g.withContext do
    let (env, e, p) ← evalArgs g
    let step (rule : Expr) : MC Unit := do
      let gs ← applyRule g rule
      let mut late := #[]
      for g' in gs do
        let t ← instantiateMVars (← g'.getType)
        if t.isAppOf ``Eq then
          if (t.getArg! 1).isAppOf ``Aux.M7PartE.getName then run hints fuel (.prem false g')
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
      throwError "hk: cannot evaluate{indentExpr e}\nas{indentExpr p}\n{err}"
    match headName e with
    | ``ast.exp.Ident =>
      let w ← lookup env (e.getArg! 0)
      let (ms, _, c) ← forallMetaTelescope (← inferType (mkConst ``Aux.M7PartE.varE))
      unless ← isDefEq (c.getArg! 0) env do throwError "hk: var"
      unless ← isDefEq (c.getArg! 1) e do throwError "hk: var"
      unless ← isDefEq (c.getArg! 2) p do throwError "hk: var"
      let n := ms.size
      let h := ms[n-2]!
      let ht ← instantiateMVars (← inferType h)
      unless ← isDefEq (ht.getArg! 2).appArg! w do throwError "hk: var"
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
      unless done do throwError "hk: nothing is known about the value{indentExpr w}\nfor{indentExpr p}\n{err}"
      g.assign (mkAppN (mkConst ``Aux.M7PartE.varE) ms)
    | ``ast.exp.App =>
      let op ← withReducible (whnf (e.getArg! 0))
      if op.isAppOf ``ast.op.Opapp then
        let gs ← applyRule g (mkConst ``Aux.M7PartE.apE)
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
        for g' in ← applyRule g (mkConst ``Aux.M7PartE.funA) do run hints fuel (.prem p'.appArg!.getAppFn.isFVar g')
      else
        for g' in ← applyRule g (mkConst ``Aux.M7PartE.funE) do run hints fuel (.prem false g')
    | ``ast.exp.Con =>
      let o ← withReducible (whnf (e.getArg! 0))
      if o.isAppOf ``Option.none then
        tryAll (#[mkConst ``Aux.M7PartE.pairE, mkConst ``Aux.M7PartE.unitE] ++ hints)
      else
        let some s := idString 4 o.appArg! | throwError "hk: constructor{indentExpr o}"
        let rs := match ← findAux ("con_" ++ conName s) with
          | some c => #[mkConst c]
          | none => #[]
        tryAll (hints ++ rs)
    | ``ast.exp.Lit =>
      let l ← withReducible (whnf (e.getArg! 0))
      match headName l with
      | ``ast.lit.IntLit =>
        let i := l.appArg!
        let int := applyRule g (mkConst ``Aux.M7PartE.intE)
        if p.getAppFn.isConst && headName p == ``ml_translator.INT then discard int
        else
          match (← whnf i) with
          | .app (.const ``Int.ofNat _) m =>
            let some v ← (do let m ← whnf m; pure m.rawNatLit?) | throwError "hk: literal"
            let gs ← applyRule g (mkConst ``Aux.MCUPartC.litN)
            for g' in gs do
              let t ← instantiateMVars (← g'.getType)
              let nv := (t.getArg! 1).appArg!
              discard <| isDefEq nv (mkNatLit v)
              g'.assign (← mkExpectedTypeHint (← mkEqRefl i) (← instantiateMVars t))
          | _ => discard int
      | ``ast.lit.Char => discard <| applyRule g (mkConst ``Aux.M7PartE.charE)
      | ``ast.lit.StrLit => discard <| applyRule g (mkConst ``Aux.M7PartE.strE)
      | _ => tryAll hints
    | ``ast.exp.Let =>
      if (e.getArg! 0).isAppOf ``Option.none then step (mkConst ``Aux.MCUPartC.letN)
      else step (mkConst ``Aux.M7PartE.letE)
    | ``ast.exp.Mat =>
      unless ← isPairMatch e do
        tryAll hints
        return
      let s ← withReducible (whnf (e.getArg! 0))
      let gs ← applyRule g (mkConst (if s.isAppOf ``ast.exp.Con then ``Aux.MCUPartC.matPairC else ``Aux.MCUPartC.matPair))
      for g' in gs do run hints fuel (.prem false g')
    | ``ast.exp.If => tryAll (hints.push (mkConst ``Aux.MCUPartC.ifG))
    | _ => tryAll (hints ++ ruleNames.map mkConst)
where
  isPairCon (s : Expr) : MetaM Bool := do
    unless s.isAppOf ``ast.exp.Con do return false
    unless (← withReducible (whnf (s.getArg! 0))).isAppOf ``Option.none do return false
    let some (_, cs) := (← instantiateMVars (s.getArg! 1)).listLit? | return false
    return cs.length == 2
  argProof (h ty : Expr) : MetaM Expr := do
    let (ms, _, c) ← forallMetaTelescope (← inferType (mkConst ``argP))
    unless ← isDefEq c ty do throwError "hk: argument"
    unless ← isDefEq ms.back! h do throwError "hk: argument"
    return mkAppN (mkConst ``argP) ms

/-- enter a closure -/
def start (g : MVarId) : MetaM MVarId := do
  let (_, g) ← g.intros
  g.withContext do
    let t := (← instantiateMVars (← g.getType)).consumeMData
    unless t.isAppOf ``ml_monad_translator.ArrowP do return ← Aux.MCUPartC.Meta.start g
    let u := t.appArg!
    let u' ← if u.isConst then pure ((← unfoldDefinition? u).getD u) else pure u
    unless u'.isAppOf ``semanticPrimitives.v.Closure do return g
    let g ← g.replaceTargetDefEq (mkApp t.appFn! u')
    let as := t.getAppArgs
    let b := as[as.size-3]!
    let r := if b.isAppOf ``ml_monad_translator.ArrowM then
        let bs := b.getAppArgs
        if bs[bs.size-1]!.isAppOf ``ml_monad_translator.ArrowM then ``mcl3 else ``mcl2
      else ``mcl1
    let [g] ← g.apply (mkConst r) | throwError "hk: closure"
    return (← g.intros).2

elab "hk_core" "[" hs:term,* "]" : tactic => do
  let g ← start (← getMainGoal)
  let hints ← hs.getElems.mapM fun h => g.withContext do
    if h.raw.isIdent then Term.withSynthesize <| Term.elabTerm (← `(@$(⟨h.raw⟩):ident)) none
    else instantiateMVars (← Term.withSynthesize <| Term.elabTerm h none)
  let ((), side) ← (run hints 1000 (.prem true g)).run #[]
  let mut left := #[]
  for s in side do
    if ← s.isAssigned then continue
    let t := (← instantiateMVars (← s.getType)).headBeta
    s.setType t
    if ← s.withContext do
        if (← isClass? t).isSome then
          (try let i ← synthInstance t; s.assign i; pure true catch _ => pure false)
        else pure false
      then continue
    let mut s := s
    for d in (← s.getDecl).lctx.decls.toList.reverse.reduceOption do
      let drop ← s.withContext do
        let ty ← instantiateMVars d.type
        if ty.isAppOf ``semanticPrimitives.v then return true
        unless ← isProp ty do return false
        let mut c := ty
        while c.isForall do c := c.bindingBody!
        if c.isAppOf ``ml_translator.EqualityType then return !t.isAppOf ``ml_translator.EqualityType
        if t.isAppOf ``semanticPrimitives.check_shape then return false
        if [``Aux.M7PartE.Ap, ``ml_translator.Arrow, ``ml_monad_translator.ArrowP, ``MA].contains (headName c) then
          return true
        if ty.isApp && !ty.appArg!.hasLooseBVars && !ty.isAppOf ``Eq then
          return (← inferType ty.appArg!).isAppOf ``semanticPrimitives.v
        return false
      if drop then s ← s.tryClear d.fvarId
    left := left.push s
  replaceMainGoal left.toList

end Aux.M24PartC.Meta
