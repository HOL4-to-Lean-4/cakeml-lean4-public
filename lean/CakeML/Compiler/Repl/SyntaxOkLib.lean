import CakeML.Translator.MlProg
import CakeML.Translator.CodeProof
/-!
A program that proves `prog_syntax_ok p` for a closed list `p` of declarations: every constructor in an expression is known at that place and has the right number of arguments.
`check_cons_dec_list` computes this, but its definition isn't made for the kernel to run. `walkE` and `walkL` follow the program instead and prove one theorem for each named part and
each set of known constructors with the lemmas below. The kernel checks each of them.
-/
open Lean Meta Elab
open HOL ast semanticPrimitives «namespace» evaluate_dec
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000
namespace Aux.SyntaxOk
abbrev Env := «namespace».namespace mlstring.mlstring mlstring.mlstring (Nat × stamp)

open Aux.CodeProof (look hasMod look_l look_r look_eq)
def cval (c : HOL.char) : Nat := c.val
def ch (n : Nat) : HOL.char := ⟨n % 256, Nat.mod_lt _ (by decide)⟩
/-- A name from its character codes. The kernel needs about 13 ms to compare two names written as strings, because it decodes them each time. -/
def nm (l : List Nat) : mlstring.mlstring := .implode (l.map ch)
/-- the constructor `i` is known and has `n` arguments -/
abbrev Con' (c : Env) (i : id mlstring.mlstring mlstring.mlstring) (n : Nat) : Prop := ∃ s, look c i = some (n, s)
theorem Con_here (a c : Env) (i) (n : Nat) (s) (h : look a i = some (n, s)) : Con' (nsAppend a c) i n := ⟨s, look_l h⟩
theorem Con_there (a c : Env) (i) (n : Nat) (h : look a i = none) (k : hasMod a i = false) (g : Con' c i n) : Con' (nsAppend a c) i n :=
  let ⟨s, g⟩ := g; ⟨s, look_r h k g⟩
theorem Con_init (c : Env) (i) (n : Nat) (s) (h : look c i = some (n, s)) : Con' c i n := ⟨s, h⟩
abbrev S (c : Env) (e : exp) : Prop := check_exp_constructors c e
abbrev SL (c : Env) (l : List exp) : Prop := EVERY (check_exp_constructors c) l
abbrev SP (c : Env) (l : List (pat × exp)) : Prop := EVERY (fun pe => check_exp_constructors c pe.2) l
abbrev SF (c : Env) (l : List (mlstring.mlstring × mlstring.mlstring × exp)) : Prop := EVERY (fun f => check_exp_constructors c f.2.2) l
abbrev D (c : Env) (d : dec) (a : Env) : Prop := check_cons_dec c d = some a
abbrev DL (c : Env) (l : List dec) (a : Env) : Prop := check_cons_dec_list c l = some a
variable (c : Env)
theorem SL_nil : SL c [] := trivial
theorem SL_cons (a l) (h : S c a) (t : SL c l) : SL c (a :: l) := ⟨h, t⟩
theorem SP_nil : SP c [] := trivial
theorem SP_cons (p a l) (h : S c a) (t : SP c l) : SP c ((p, a) :: l) := ⟨h, t⟩
theorem SF_nil : SF c [] := trivial
theorem SF_cons (f x a l) (h : S c a) (t : SF c l) : SF c ((f, x, a) :: l) := ⟨h, t⟩
local macro "go" : tactic => `(tactic| (simp only [S, SL, SP, SF, check_exp_constructors] at *))
theorem Raise_ (e) (h : S c e) : S c (Raise e) := by go; exact h
theorem Handle_ (e p) (h : S c e) (h2 : SP c p) : S c (Handle e p) := by go; exact ⟨h, h2⟩
theorem Lit_ (l) : S c (Lit l) := by go
theorem ConN (es) (h : SL c es) : S c (Con none es) := by go; exact ⟨trivial, h⟩
theorem ConS (i es) (n : Nat) (hi : Con' c i n) (hn : es.length = n) (h : SL c es) : S c (Con (some i) es) := by
  go; refine ⟨?_, h⟩
  obtain ⟨s, hi⟩ := hi
  unfold do_con_check; dsimp only; rw [look_eq, hi]; exact hn
theorem Ident_ (l) : S c (Ident l) := by go
theorem Fun_ (n e) (h : S c e) : S c (Fun n e) := by go; exact h
theorem App_ (o es) (h : SL c es) : S c (App o es) := by go; exact h
theorem Log_ (l a b) (h : S c a) (h2 : S c b) : S c (Log l a b) := by go; exact ⟨h, h2⟩
theorem If_ (a b d) (h : S c a) (h2 : S c b) (h3 : S c d) : S c (If a b d) := by go; exact ⟨h, h2, h3⟩
theorem Mat_ (e p) (h : S c e) (h2 : SP c p) : S c (Mat e p) := by go; exact ⟨h, h2⟩
theorem Let_ (n a b) (h : S c a) (h2 : S c b) : S c (Let n a b) := by go; exact ⟨h, h2⟩
theorem Letrec_ (f e) (h2 : SF c f) (h : S c e) : S c (Letrec f e) := by go; exact ⟨h2, h⟩
theorem Tannot_ (e t) (h : S c e) : S c (Tannot e t) := by go; exact h
theorem Lannot_ (e t) (h : S c e) : S c (Lannot e t) := by go; exact h
theorem Assert_ (e t) (h : S c e) : S c (Assert e t) := by go; exact h
theorem app_nil (a : Env) : nsAppend a nsEmpty = a := by cases a; simp [nsAppend, nsEmpty]
theorem nil_app (a : Env) : nsAppend nsEmpty a = a := by cases a; simp [nsAppend, nsEmpty]
theorem DL_nil : DL c [] nsEmpty := by simp [DL, check_cons_dec_list]
theorem DL_cons (d l) (a b r : Env) (h : D c d a) (t : DL (nsAppend a c) l b) (e : nsAppend b a = r) : DL c (d :: l) r := by
  subst e; simp only [DL, D, check_cons_dec_list] at *; rw [h]; simp [t]
/-- a declaration without new constructors -/
theorem DL_cons0 (d l) (b : Env) (h : D c d nsEmpty) (t : DL c l b) : DL c (d :: l) b := by
  have := DL_cons c d l nsEmpty b _ h (by rw [nil_app]; exact t) rfl
  rwa [app_nil] at this
theorem Dlet_ (l p e) (h : S c e) : D c (Dlet l p e) nsEmpty := by simp only [D, check_cons_dec]; exact if_pos h
theorem Dletrec_ (l f) (h : SF c f) : D c (Dletrec l f) nsEmpty := by simp only [D, check_cons_dec]; exact if_pos h
theorem Dtype_ (l t) (r : Env) (e : build_tdefs 0 t = r) : D c (Dtype l t) r := by subst e; simp only [D, check_cons_dec]
theorem Dtabbrev_ (l x y z) : D c (Dtabbrev l x y z) nsEmpty := by simp only [D, check_cons_dec]
theorem Denv_ (l) : D c (Denv l) nsEmpty := by simp only [D, check_cons_dec]
theorem Dexn_ (l n ts) (r : Env) (e : nsSing n (ts.length, ExnStamp 0) = r) : D c (Dexn l n ts) r := by subst e; simp only [D, check_cons_dec]
theorem Dmod_ (n ds) (a : Env) (h : DL c ds a) : D c (Dmod n ds) (nsLift n a) := by simp only [D, DL, check_cons_dec] at *; rw [h]; rfl
theorem Dlocal_ (l ds) (a b : Env) (h : DL c l a) (h2 : DL (nsAppend a c) ds b) : D c (Dlocal l ds) b := by
  simp only [D, DL, check_cons_dec] at *; rw [h]; exact h2
theorem ok_of (p : List dec) (a : Env) (h : DL ml_prog.init_env.c p a) : ml_prog.prog_syntax_ok p := by
  unfold ml_prog.prog_syntax_ok; rw [h]; trivial

/-- Adds a declaration after the kernel's full check, without the bookkeeping of `addDecl`, which costs more than the check when there are thousands. -/
def kernelAdd (d : Declaration) : MetaM Unit := do
  match (← getEnv).addDeclCore 0 d none with
  | .ok env => setEnv env
  | .error _ => throwError "the kernel refuses {d.getNames}"

structure St where
  parts : Std.HashMap (Expr × Name × Expr) Name := {}
  ids : Std.HashMap Expr Expr := {}
  envs : Std.HashMap Expr (Expr × Expr) := {}   -- a set of constructors ↦ its newest ones and the set before
abbrev M := StateRefT St MetaM
def P := `Aux.SyntaxOk
def envT : Expr := mkConst (P ++ `Env)
def app (l : Name) (xs : Array Expr) : Expr := mkAppN (mkConst (P ++ l)) xs
def tt : Expr := mkConst ``true

partial def head (e : Expr) : Expr := match e with
  | .letE _ _ v b _ => head (b.instantiate1 v)
  | .mdata _ b => head b
  | _ => if e.isHeadBetaTarget then head e.headBeta else e

def reflOf (t x : Expr) : Expr := mkApp2 (mkConst ``Eq.refl [1]) t x
def kwhnf (e : Expr) : MetaM Expr := do
  match Kernel.whnf (← getEnv) {} e with | .ok r => return r | .error _ => throwError "whnf"

/-- a name written with `nm`; the kernel compares it with the string once -/
partial def nameLit (e : Expr) : MetaM Expr := do
  let e ← kwhnf e
  let rec cs (l : Expr) : MetaM (List Nat) := do
    let l ← kwhnf l
    if l.isAppOfArity ``List.nil 1 then return []
    let v := app `cval #[l.appFn!.appArg!]
    let .lit (.natVal n) ← kwhnf (← mkAppM ``Nat.add #[v, mkRawNatLit 0]) | throwError "character"
    return n :: (← cs l.appArg!)
  return app `nm #[← mkListLit (mkConst ``Nat) ((← cs e.appArg!).map mkRawNatLit)]
partial def idLit (i : Expr) : MetaM Expr := do
  let i := i.consumeMData
  if i.isAppOfArity ``«namespace».id.Short 3 then return .app i.appFn! (← nameLit i.appArg!)
  if i.isAppOfArity ``«namespace».id.Long 4 then return mkApp2 i.appFn!.appFn! (← nameLit i.appFn!.appArg!) (← idLit i.appArg!)
  idLit (← kwhnf i)

/-- the constructor `i` with `k` arguments is in `E`: looked up in the newest constructors first, then in the set before -/
partial def con (E i : Expr) (k : Nat) : M Expr := do
  let key := (i, Name.mkSimple s!"con{k}", E)
  if let some t := (← get).parts[key]? then return mkConst t
  let lk (a : Expr) : MetaM (Option Expr × Expr) := do   -- the stamp, and the type of the equation
    let l ← mkAppM ``Aux.CodeProof.look #[a, i]
    let r ← kwhnf l
    if r.isAppOf ``Option.none then return (none, r)
    let q ← kwhnf r.appArg!
    return (some q.appArg!, r)
  let oT ← mkAppM ``Option #[← mkAppM ``Prod #[mkConst ``Nat, mkConst ``stamp]]
  let some' (s : Expr) : MetaM Expr := do mkAppM ``Option.some #[← mkAppM ``Prod.mk #[mkRawNatLit k, s]]
  let pr ← match (← get).envs[E]? with
    | none => do
      let (some s, _) ← lk E | throwError "unknown constructor {i}"
      pure (app `Con_init #[E, i, mkRawNatLit k, s, reflOf oT (← some' s)])
    | some (a, F) => do
      match ← lk a with
      | (some s, _) => pure (app `Con_here #[a, F, i, mkRawNatLit k, s, reflOf oT (← some' s)])
      | (none, r) => pure (app `Con_there #[a, F, i, mkRawNatLit k, reflOf oT r, reflOf (mkConst ``Bool) (mkConst ``false), ← con F i k])
  let t := P ++ `con ++ Name.mkSimple s!"c{(← get).parts.size}"
  kernelAdd <| .thmDecl { name := t, levelParams := [], type := app `Con' #[E, i, mkRawNatLit k], value := pr }
  modify fun s => { s with parts := s.parts.insert key t }
  return mkConst t

/-- the parts of a pair `(a, b)` computed by `f` and `g` -/
def pairLit (f g : Expr → MetaM Expr) (e : Expr) : MetaM Expr := do
  let e ← kwhnf e
  return mkApp2 e.appFn!.appFn! (← f e.appFn!.appArg!) (← g e.appArg!)
/-- a closed list written out, and each element computed by `f` -/
partial def listLit (f : Expr → MetaM Expr) (l : Expr) : MetaM Expr := do
  let l ← kwhnf l
  if l.isAppOfArity ``List.cons 3 then return mkApp2 l.appFn!.appFn! (← f l.appFn!.appArg!) (← listLit f l.appArg!) else return l
def natLit (e : Expr) : MetaM Expr := do
  let .lit l ← kwhnf (← mkAppM ``Nat.add #[e, mkRawNatLit 0]) | throwError "number"
  return .lit l
/-- a closed set of constructors written out as `Bind [...] [...]`: with the definitions left in it, the kernel computes each part again and again -/
partial def envLit (e : Expr) : MetaM Expr := do
  let e ← kwhnf e
  return mkApp2 e.appFn!.appFn! (← listLit (pairLit nameLit (pairLit natLit kwhnf)) e.appFn!.appArg!) (← listLit (pairLit nameLit envLit) e.appArg!)

/-- an expression, or a list of expressions, rows or functions, with the constructors of `E` -/
partial def walkE (E e : Expr) (ty : Name) : M Expr := do
  let e := head e
  let f := e.getAppFn; let a := e.getAppArgs
  let .const n _ := f | throwError "not a constructor"
  let some ci := (← getEnv).find? n | throwError "unknown {n}"
  if let .defnInfo d := ci then
    if a.size != 0 then return ← walkE E (d.value.beta a) ty
    let key := (mkConst n, ty, E)
    if let some t := (← get).parts[key]? then return mkConst t
    let pr ← walkE E d.value ty
    let t := P ++ `part ++ Name.mkSimple s!"p{(← get).parts.size}"
    kernelAdd <| .thmDecl { name := t, levelParams := [], type := app ty #[E, mkConst n], value := pr }
    modify fun s => { s with parts := s.parts.insert key t }
    return mkConst t
  let c (l : Name) (xs : Array Expr) := app l (#[E] ++ xs)
  let w (i : Nat) (t : Name) := walkE E a[i]! t
  match n with
  | ``List.nil => return c (ty.appendAfter "_nil") #[]
  | ``List.cons =>
    let h := head a[1]!; let t := a[2]!
    let pt ← walkE E t ty
    match ty with
    | `SL => return c `SL_cons #[h, t, ← walkE E h `S, pt]
    | `SP => let x := h.getAppArgs; return c `SP_cons #[x[2]!, x[3]!, t, ← walkE E x[3]! `S, pt]
    | _ => let x := h.getAppArgs; let y := (head x[3]!).getAppArgs; return c `SF_cons #[x[2]!, y[2]!, y[3]!, t, ← walkE E y[3]! `S, pt]
  | ``Raise => return c `Raise_ (a ++ #[← w 0 `S])
  | ``Handle => return c `Handle_ (a ++ #[← w 0 `S, ← w 1 `SP])
  | ``Lit => return c `Lit_ a
  | ``Con =>
    let p ← w 1 `SL
    let o := head a[0]!
    if o.isAppOf ``Option.none then return c `ConN #[a[1]!, p]
    let i := o.appArg!
    let k ← length a[1]!
    let i' ← match (← get).ids[i]? with
      | some r => pure r
      | none => do let r ← idLit i; modify (fun s => { s with ids := s.ids.insert i r }); pure r
    let t ← con E i' k
    return c `ConS #[i, a[1]!, mkRawNatLit k, t, mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) (mkRawNatLit k), p]
  | ``ast.exp.Ident => return c `Ident_ a
  | ``Fun => return c `Fun_ (a ++ #[← w 1 `S])
  | ``App => return c `App_ (a ++ #[← w 1 `SL])
  | ``Log => return c `Log_ (a ++ #[← w 1 `S, ← w 2 `S])
  | ``If => return c `If_ (a ++ #[← w 0 `S, ← w 1 `S, ← w 2 `S])
  | ``Mat => return c `Mat_ (a ++ #[← w 0 `S, ← w 1 `SP])
  | ``Let => return c `Let_ (a ++ #[← w 1 `S, ← w 2 `S])
  | ``Letrec => return c `Letrec_ (a ++ #[← w 0 `SF, ← w 1 `S])
  | ``Tannot => return c `Tannot_ (a ++ #[← w 0 `S])
  | ``Lannot => return c `Lannot_ (a ++ #[← w 0 `S])
  | ``Assert => return c `Assert_ (a ++ #[← w 0 `S])
  | _ => throwError "unexpected {n}"
where
  length (l : Expr) : MetaM Nat := do
    let l := head l
    if l.isAppOfArity ``List.cons 3 then return (← length l.appArg!) + 1
    if l.isAppOfArity ``List.nil 1 then return 0
    let .const n _ := l.getAppFn | throwError "length"
    let some (.defnInfo d) := (← getEnv).find? n | throwError "length"
    length (d.value.beta l.getAppArgs)

/-- the constructors `a` in front of those of `E`, under a name of their own -/
def newEnv (a E : Expr) : M Expr := do
  let t := P ++ `env ++ Name.mkSimple s!"e{(← get).envs.size}"
  modify fun s => { s with envs := s.envs.insert (mkConst t) (a, E) }
  kernelAdd <| .defnDecl { name := t, levelParams := [], type := envT, value := ← mkAppM ``nsAppend #[a, E], hints := .abbrev, safety := .safe }
  return mkConst t

/-- all definitions at the head are opened -/
partial def openD (e : Expr) : MetaM Expr := do
  let e := head e
  let .const n _ := e.getAppFn | throwError "not a constructor"
  let some (.defnInfo d) := (← getEnv).find? n | return e
  openD (d.value.beta e.getAppArgs)

mutual
/-- a declaration: its new constructors (`none` if there aren't any) and the proof -/
partial def walkD (E d : Expr) : M (Option Expr × Expr) := do
  let d ← openD d
  let a := d.getAppArgs
  let c (l : Name) (xs : Array Expr) := app l (#[E] ++ xs)
  match d.getAppFn.constName! with
  | ``Dlet => return (none, c `Dlet_ (a ++ #[← walkE E a[2]! `S]))
  | ``Dletrec => return (none, c `Dletrec_ (a ++ #[← walkE E a[1]! `SF]))
  | ``Dtype =>
    let r ← envLit (← mkAppM ``build_tdefs #[mkNatLit 0, a[1]!])
    return (some r, c `Dtype_ (a ++ #[r, reflOf envT r]))
  | ``Dtabbrev => return (none, c `Dtabbrev_ a)
  | ``Denv => return (none, c `Denv_ a)
  | ``Dexn =>
    let r ← envLit (← mkAppOptM ``nsSing #[mkConst ``mlstring.mlstring, none, none, some a[1]!, some (← mkAppM ``Prod.mk #[← mkAppM ``List.length #[a[2]!], ← mkAppM ``ExnStamp #[mkNatLit 0]])])
    return (some r, c `Dexn_ (a ++ #[r, reflOf envT r]))
  | ``Dmod =>
    let (o, p) ← walkL E a[1]!
    return (some (← envLit (← mkAppM ``nsLift #[a[0]!, o])), c `Dmod_ #[a[0]!, a[1]!, o, p])
  | ``Dlocal =>
    let (o, p) ← walkL E a[0]!
    let (o2, p2) ← walkL (← newEnv o E) a[1]!
    return (some o2, c `Dlocal_ #[a[0]!, a[1]!, o, o2, p, p2])
  | n => throwError "unexpected {n}"
/-- a list of declarations -/
partial def walkL (E l : Expr) : M (Expr × Expr) := do
  let l ← openD l
  let nil ← mkAppOptM ``nsEmpty #[mkConst ``mlstring.mlstring, mkConst ``mlstring.mlstring, some (← mkAppM ``Prod #[mkConst ``Nat, mkConst ``stamp])]
  if l.isAppOfArity ``List.nil 1 then return (nil, app `DL_nil #[E])
  let d := l.appFn!.appArg!; let t := l.appArg!
  match ← walkD E d with
  | (none, p) =>
    let (b, q) ← walkL E t
    return (b, app `DL_cons0 #[E, d, t, b, p, q])
  | (some a, p) =>
    let (b, q) ← walkL (← newEnv a E) t
    let r ← envLit (← mkAppM ``nsAppend #[b, a])
    return (r, app `DL_cons #[E, d, t, a, b, r, p, q, reflOf envT r])
end

/-- `syntax_ok p`: `prog_syntax_ok p` for a constant `p` -/
elab "syntax_ok" : tactic => do
  let g ← Tactic.getMainGoal
  let t ← instantiateMVars (← g.getType)
  let p := t.appArg!
  let E := P ++ `env ++ `e
  kernelAdd <| .defnDecl { name := E, levelParams := [], type := envT, value := ← mkAppM ``semanticPrimitives.sem_env.c #[mkConst ``ml_prog.init_env], hints := .abbrev, safety := .safe }
  let ((o, pr), s) ← (walkL (mkConst E) p).run {}
  logInfo m!"{s.parts.size} parts, {s.envs.size + 1} sets of constructors"
  g.assign (app `ok_of #[p, o, pr])
end Aux.SyntaxOk
