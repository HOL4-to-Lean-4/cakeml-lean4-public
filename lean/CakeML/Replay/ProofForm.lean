import Lean
/-! The second compact form of a proof file, and what its reader and its writer have in common.

A proof term repeats what Lean can compute. `Eq.trans (α) (a) (b) (c) (h₁) (h₂)` names both sides of both equations, although the types of
`h₁` and `h₂` hold them; and each internal step of a proof is closed over all variables and hypotheses of its goal and applied to all of
them again. This form stores neither: an argument that stands in the type of another argument is left out, and variables have an identity
of their own in the file, so a step used under its own variables needs no arguments. The reader computes what is missing. Nothing here is
trusted: the kernel checks each declaration that comes out. -/
open Lean
namespace ProofForm

/-- what an entry refers to -/
inductive Arg | node (i : Nat) | const (i : Nat) | fvar (i : Nat) | bvar (i : Nat)
deriving Inhabited, BEq, Hashable, Repr

/-- the type of an entry, computed when someone asks for it -/
inductive Ty
  | none
  | known (e : Expr)
  | app (head : Expr) (args : Array Expr)      -- the type of the function, and what it is applied to
  | lam (v : Nat) (body : Arg)
deriving Inhabited

/-- where an argument can be read off: in the type of argument `j`, along a path -/
structure Src where
  j : Nat
  path : Array UInt8
deriving Inhabited

structure Head where
  type : Expr
  src : Array (Option Src)
deriving Inhabited

structure St where
  consts : Array Expr := #[]
  heads : Array Head := #[]
  fvars : Array Expr := #[]
  fvarTypes : Array Expr := #[]
  fvarIds : Std.HashMap FVarId Nat := {}
  nodes : Array Expr := #[]
  types : Array Ty := #[]
  /-- the steps of this file: their variables, and their statement about them -/
  steps : Std.HashMap Name (Array Nat × Expr) := {}
deriving Inhabited

abbrev M := StateRefT St IO

/-- the path to the variable `i` in `e`: 0 the function, 1 the argument, 2 the domain, 3 the body, 4 the body as a function of its variable -/
partial def findPath (e : Expr) (i : Nat) (path : Array UInt8) : Option (Array UInt8) :=
  if e.looseBVarRange ≤ i then none else
  match e with
  | .bvar j => if j == i then some path else none
  | .app f a => findPath f i (path.push 0) <|> findPath a i (path.push 1)
  | .forallE _ d b _ => findPath d i (path.push 2) <|> inBody b
  | _ => none
where
  inBody (b : Expr) : Option (Array UInt8) :=
    -- `f x` under the binder of `x`
    let rec go (b : Expr) (p : Array UInt8) : Option (Array UInt8) := match b with
      | .app (.bvar j) (.bvar 0) => if j == i + 1 then some (path.push 4 ++ p) else none
      | .app f a => go f (p.push 0) <|> go a (p.push 1)
      | _ => none
    (if b.hasLooseBVar 0 then none else findPath (b.lowerLooseBVars 1 1) i (path.push 3)) <|> go b #[]

def walk (e : Expr) (path : Array UInt8) : Option Expr := Id.run do
  let mut e := e; let mut dom : Option Expr := none
  for s in path do
    match e, s with
    | .app f _, 0 => e := f
    | .app _ a, 1 => e := a
    | .forallE _ d _ _, 2 => e := d
    | .forallE _ _ b _, 3 => if b.hasLooseBVar 0 then return none else e := b.lowerLooseBVars 1 1
    | .forallE _ d b _, 4 => dom := some d; e := b
    | _, _ => return none
  let some d := dom | return some e
  if let .app f (.bvar 0) := e then if !f.hasLooseBVar 0 then return some (f.lowerLooseBVars 1 1)
  return some (.lam `x d e .default)

/-- stands in a type for a part that nobody computed -/
def unknown : Expr := .const `_unknown []

def mkHead (type : Expr) : Head := Id.run do
  let mut doms : Array Expr := #[]
  let mut t := type
  while t.isForall do doms := doms.push t.bindingDomain!; t := t.bindingBody!
  -- a step under many variables: looking for each of them in the type of each would take longer than the proof
  if doms.size > 100 then return { type, src := doms.map fun _ => none }
  let mut src : Array (Option Src) := #[]
  for i in [0:doms.size] do
    let mut r := none
    for j in [i+1:doms.size] do
      if let some p := findPath doms[j]! (j - 1 - i) #[] then r := some ⟨j, p⟩; break
    src := src.push r
  -- an argument that others are read off from must stand there itself
  for i in [0:doms.size] do if let some s := src[i]! then if s.path.size > 0 then src := src.set! s.j none
  for i in [0:doms.size] do if let some s := src[i]! then if src[s.j]!.isSome then src := src.set! i none
  return { type, src }

/-- `e` is HOL4's mark `HolRaw.<s>` with `k` arguments. The packs of some milestones have their own copies, with another first letter,
because Lean can't import two modules that declare the same name. -/
def isMark (e : Expr) (s : String) (k : Nat) : Bool :=
  e.getAppNumArgs == k && match e.getAppFn with
    | .const (.str (.str .anonymous r) x) _ => x == s && r.length == 6 && r.endsWith "olRaw"
    | _ => false

/-- the type of a function of type `t` applied to `args`; HOL4's marks for implications and quantifiers count as what they stand for -/
partial def instType (t : Expr) (args : Array Expr) (i : Nat) : Option Expr := Id.run do
  if i ≥ args.size then return some t
  let mut k := 0; let mut b := t
  while i + k < args.size && b.isForall do b := b.bindingBody!; k := k + 1
  if k > 0 then return instType (b.instantiateRevRange i (i + k) args) args (i + k)
  if isMark t "Imp" 2 then return instType t.appArg! args (i + 1)
  if isMark t "All" 2 then return instType (Expr.app t.appArg! args[i]!).headBeta args (i + 1)
  return none

def expr (a : Arg) : M Expr := do
  match a with
  | .node i => return (← get).nodes[i]!
  | .const i => return (← get).consts[i]!
  | .fvar i => return (← get).fvars[i]!
  | .bvar i => return .bvar i

partial def typeOf (a : Arg) : M (Option Expr) := do
  match a with
  | .const i => return some (← get).heads[i]!.type
  | .fvar i => return some (← get).fvarTypes[i]!
  | .bvar _ => return none
  | .node i =>
    let r ← match (← get).types[i]! with
      | .none => return none
      | .known e => return some e
      | .app h args => pure (instType h args 0)
      | .lam v b => match ← typeOf b with
        | none => pure none
        | some t => let d := (← get).fvarTypes[v]!; let x := (← get).fvars[v]!; pure (some (.forallE `x d (t.abstract #[x]) .default))
    modify fun s => { s with types := s.types.set! i (match r with | some t => .known t | none => .none) }
    return r

def push (e : Expr) (t : Ty) : M Arg := do
  modifyGet fun s => (.node s.nodes.size, { s with nodes := s.nodes.push e, types := s.types.push t })

/-- the argument `i` of the constant `h`, read off from the others -/
def predict (h : Head) (args : Array Arg) (i : Nat) : M (Option Expr) := do
  let some s := (h.src[i]?).join | return none
  let some a := args[s.j]? | return none
  let some t ← typeOf a | return none
  return walk t s.path

def pushConst (type : Expr) (c : Expr) : M Unit := modify fun s => { s with consts := s.consts.push c, heads := s.heads.push (mkHead type) }

def pushFVar (type : Expr) (id : FVarId) : M Unit := modify fun s =>
  { s with fvars := s.fvars.push (.fvar id), fvarTypes := s.fvarTypes.push type, fvarIds := s.fvarIds.insert id s.fvarIds.size }

/-- the variables of a step: those in its proof and statement, those in the types of these, and so on; in the order of the file -/
def stepVars (es : Array Expr) : M (Array Nat) := do
  let s ← get
  let mut st : CollectFVars.State := {}
  -- equal terms as one object, or the comparison of large ones takes most of the time
  for e in ShareCommon.shareCommon' es do if e.hasFVar then st := collectFVars st e
  let mut i := 0
  while i < st.fvarIds.size do
    let t := s.fvarTypes[s.fvarIds[st.fvarIds[i]!]!]!
    if t.hasFVar then st := collectFVars st t
    i := i + 1
  return (st.fvarIds.map fun v => s.fvarIds[v]!).qsort (· < ·)

/-- close an expression over variables, with `lam` or `forallE` -/
def close (vs : Array Nat) (pi : Bool) (e : Expr) : M Expr := do
  if vs.isEmpty then return e
  let s ← get
  let fs := vs.map (s.fvars[·]!)
  let mut r := e.abstract fs
  for i in [0:vs.size] do
    let i := vs.size - 1 - i
    let t := s.fvarTypes[vs[i]!]!.abstractRange i fs
    r := if pi then .forallE `x t r .default else .lam `x t r .default
  return r

/-- the number of different terms in `e`, counted up to `cap` -/
partial def dagSize (e : Expr) (cap : Nat) : Nat := (go e {}).size
where go (e : Expr) (s : Std.HashSet Expr) : Std.HashSet Expr :=
  if s.size ≥ cap || s.contains e then s else
  let s := s.insert e
  match e with
  | .app f a => go a (go f s) | .lam _ t b _ | .forallE _ t b _ => go b (go t s)
  | .letE _ t v b _ => go b (go v (go t s)) | .mdata _ b | .proj _ _ b => go b s | _ => s

end ProofForm
