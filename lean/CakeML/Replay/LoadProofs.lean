import CakeML.Replay.ProofForm
/-! `load_proofs "FILE"` reads HOL4's proofs, translated by a program, and gives them to Lean's kernel. Nothing is trusted: the kernel
checks each declaration, and the form of the file has no entry for an axiom. -/
open Lean Elab Command ProofForm

/-- The first compact form, which a program writes: a list of names, universe levels, expressions and declarations, each referring
to earlier ones by number. An expression is built with Lean's own functions, and the kernel checks each declaration when it is read. -/
partial def readProofs (f : System.FilePath) : CommandElabM Nat := do
  let d ← IO.FS.readBinFile f
  unless d.extract 0 11 == "HOL4proofs1".toUTF8 do throwError "{f} is no file of proofs"
  let pos ← IO.mkRef 11
  let rec go (p : Nat) (shift : Nat) (r : Nat) : Nat × Nat :=
    let b := d.get! p
    if b < 128 then (p + 1, r + (b.toNat <<< shift)) else go (p + 1) (shift + 7) (r + ((b.toNat - 128) <<< shift))
  let num : CommandElabM Nat := do let (p, r) := go (← pos.get) 0 0; pos.set p; return r
  let str : CommandElabM String := do
    let n ← num; let p ← pos.get; pos.set (p + n)
    let some x := String.fromUTF8? (d.extract p (p + n)) | throwError "{f}: no text"
    return x
  let nums : CommandElabM (List Nat) := do
    let mut r := #[]
    for _ in [0:← num] do r := r.push (← num)
    return r.toList
  let mut names : Array Name := #[.anonymous]
  let mut levels : Array Level := #[levelZero]
  let mut es : Array Expr := #[]
  let mut env ← getEnv
  let mut n := 0
  -- Lean makes some constants of a library definition only when a proof asks for them, such as `f.induct` and `f.eq_def`. A file brings its own copies, without argument names.
  -- They get a name of their own: under Lean's name they would take the place of the real ones, and a module that has the real one could not be imported beside this one.
  let own (x : Name) : Bool := let r := x.getRoot.toString; r.startsWith "H4" || r.startsWith "_" || ["Replayed", "align", "HolRaw"].contains r
  let copy (x : Name) : Name := `Replayed.Lean ++ x
  let known (env : Environment) (x : Name) : Name := if !own x && env.contains (copy x) then copy x else x
  while (← pos.get) < d.size do
    let tag := d.get! (← pos.get); pos.modify (· + 1)
    match tag with
    | 1 => let p ← num; names := names.push (.str names[p]! (← str))
    | 2 => let p ← num; names := names.push (.num names[p]! (← num))
    | 3 => levels := levels.push (.succ levels[← num]!)
    | 4 => let a ← num; levels := levels.push (.max levels[a]! levels[← num]!)
    | 5 => let a ← num; levels := levels.push (.imax levels[a]! levels[← num]!)
    | 6 => levels := levels.push (.param names[← num]!)
    | 10 => es := es.push (.bvar (← num))
    | 11 => es := es.push (.sort levels[← num]!)
    | 12 => let c ← num; es := es.push (.const (known env names[c]!) ((← nums).map (levels[·]!)))
    | 13 => let a ← num; let b ← num; es := es.push (.app es[es.size - a]! es[es.size - b]!)
    | 14 => let a ← num; let b ← num; es := es.push (.lam `x es[es.size - a]! es[es.size - b]! .default)
    | 15 => let a ← num; let b ← num; es := es.push (.forallE `x es[es.size - a]! es[es.size - b]! .default)
    | 16 => let a ← num; let b ← num; let c ← num; es := es.push (.letE `x es[es.size - a]! es[es.size - b]! es[es.size - c]! false)
    | 17 => es := es.push (.lit (.natVal (← num)))
    | 18 => es := es.push (.lit (.strVal (← str)))
    | 19 => let c ← num; let i ← num; es := es.push (.proj (known env names[c]!) i es[es.size - (← num)]!)
    | _ =>
      let name0 := names[← num]!; let name := if own name0 || env.contains name0 then name0 else copy name0; let levelParams := (← nums).map (names[·]!); let type := es[es.size - (← num)]!
      let decl : Declaration ← match tag with
        | 20 => pure (.thmDecl { name, levelParams, type, value := es[es.size - (← num)]! })
        | 21 =>
          let value := es[es.size - (← num)]!
          let hints := match ← num with | 0 => .opaque | 1 => .abbrev | h => .regular (h - 2).toUInt32
          pure (.defnDecl { name, levelParams, type, value, hints, safety := .safe })
        | 22 => pure (.opaqueDecl { name, levelParams, type, value := es[es.size - (← num)]!, isUnsafe := false })
        | 23 =>
          let k ← num
          let mut ctors := #[]
          for _ in [0:← num] do
            let c ← num; ctors := ctors.push { name := names[c]!, type := es[es.size - (← num)]! }
          pure (.inductDecl levelParams k [{ name, type, ctors := ctors.toList }] false)
        | _ => throwError "{f}: unknown entry {tag}"
      if env.contains name then continue
      match env.addDeclCore 0 decl none with
      | .ok e => env := e; n := n + 1
      | .error e => throwError "the kernel rejects {name}: {e.toMessageData (← getOptions)}"
  setEnv env
  return n

/-! The second form, which a program writes; see ProofForm.lean. -/

inductive Event | decl (d : Declaration) | byTac (n : Name) (t : Expr) (how : Nat) | eof

/-- the numbers of a file, one after the other -/
structure Rd where
  d : ByteArray
  pos : IO.Ref Nat
  names : IO.Ref (Array Name)
  levels : IO.Ref (Array Level)
  shapes : IO.Ref (Array (Nat × Nat × Array UInt8))

/-- read up to the next declaration -/
partial def nextDecl (r : Rd) (env : Environment) : M Event := do
  let d := r.d
  let rec go (p : Nat) (shift : Nat) (x : Nat) : Nat × Nat :=
    let b := d.get! p
    if b < 128 then (p + 1, x + (b.toNat <<< shift)) else go (p + 1) (shift + 7) (x + ((b.toNat - 128) <<< shift))
  let num : M Nat := do let (p, x) := go (← r.pos.get) 0 0; r.pos.set p; return x
  let byte : M UInt8 := do let p ← r.pos.get; r.pos.set (p + 1); return d.get! p
  let str : M String := do
    let n ← num; let p ← r.pos.get; r.pos.set (p + n)
    let some x := String.fromUTF8? (d.extract p (p + n)) | throw (IO.userError "no text")
    return x
  let arg : M Arg := do
    let x ← num
    match x % 4 with
    | 0 => return .node ((← get).nodes.size - x / 4)
    | 1 => return .const (x / 4)
    | 2 => return .fvar ((← get).fvars.size - x / 4)
    | _ => return .bvar (x / 4)
  let ex : M Expr := do expr (← arg)
  let argE : M (Arg × Expr) := do let a ← arg; return (a, ← expr a)
  let nm : M Name := do return (← r.names.get)[← num]!
  let lv : M Level := do return (← r.levels.get)[← num]!
  let nms : M (List Name) := do let mut l := #[]; for _ in [0:← num] do l := l.push (← nm)
                                return l.toList
  let shaped (c n : Nat) (mask : Array UInt8) : M Unit := do
    -- no name for the whole state here: a second owner makes each change copy the lists
    let h := (← get).heads[c]!
    let f := (← get).consts[c]!
    let gone (i : Nat) : Bool := (mask[i / 8]?.getD 0) >>> (i % 8).toUInt8 &&& 1 == 1
    let mut as : Array Arg := #[]; let mut es : Array Expr := #[]
    for i in [0:n] do
      if gone i then as := as.push (.bvar 0); es := es.push unknown
      else let (a, e) ← argE; as := as.push a; es := es.push e
    if mask.size > 0 then for i in [0:n] do if gone i then
      let some e ← predict h as i | throw (IO.userError s!"argument {i} of {f} is unknown")
      es := es.set! i e
    discard <| push (mkAppN f es) (.app h.type es)
  while (← r.pos.get) < d.size do
    let tag ← byte
    if tag ≥ 128 then
      let i ← if tag == 255 then do let i ← num; pure (127 + i) else pure (tag.toNat - 128)
      let (c, n, m) := (← r.shapes.get)[i]!
      shaped c n m
    else if tag ≥ 64 then
      let n ← if tag == 64 then num else pure (tag.toNat - 64)
      let (h, f) ← argE
      let mut es : Array Expr := #[]
      for _ in [0:n] do es := es.push (← ex)
      let t ← match h with | .const _ => pure Ty.none | _ => do match ← typeOf h with | some t => pure (Ty.app t es) | none => pure Ty.none
      discard <| push (mkAppN f es) t
    else match tag with
    | 1 => let p := (← nm); let s ← str; r.names.modify (·.push (.str p s))
    | 2 => let p := (← nm); let s ← num; r.names.modify (·.push (.num p s))
    | 3 => let a ← lv; r.levels.modify (·.push (.succ a))
    | 4 => let a ← lv; let b ← lv; r.levels.modify (·.push (.max a b))
    | 5 => let a ← lv; let b ← lv; r.levels.modify (·.push (.imax a b))
    | 6 => let n ← nm; r.levels.modify (·.push (.param n))
    | 7 =>
      let n ← nm; let mut ls := #[]
      for _ in [0:← num] do ls := ls.push (← lv)
      let some i := env.find? n | throw (IO.userError s!"unknown constant {n}")
      pushConst (i.instantiateTypeLevelParams ls.toList) (.const n ls.toList)
    | 8 => let t ← ex; pushFVar t ⟨.num `x (← get).fvars.size⟩
    | 9 =>
      let c ← num; let n ← num; let mut m := #[]
      for _ in [0:← num] do m := m.push (← byte)
      r.shapes.modify (·.push (c, n, m))
    | 11 => discard <| push (.sort (← lv)) .none
    | 14 => let t ← ex; let b ← ex; discard <| push (.lam `x t b .default) (.known (.forallE `x t unknown .default))
    | 15 => let t ← ex; let b ← ex; discard <| push (.forallE `x t b .default) .none
    | 16 => let t ← ex; let v ← ex; let b ← ex; discard <| push (.letE `x t v b false) .none
    | 17 => discard <| push (.lit (.natVal (← num))) .none
    | 18 => discard <| push (.lit (.strVal (← str))) .none
    | 19 => let n ← nm; let i ← num; let b ← ex; discard <| push (.proj n i b) .none
    | 24 =>
      let .fvar v ← arg | throw (IO.userError "variable")
      let (b, e) ← argE
      let t := (← get).fvarTypes[v]!; let x := (← get).fvars[v]!
      discard <| push (.lam `x t (e.abstract #[x]) .default) (.lam v b)
    | 27 | 28 =>
      let c ← num
      let f := (← get).consts[c]!
      let some (vs, t) := (← get).steps[f.constName!]? | throw (IO.userError "step")
      let mut es := (fun (f : Array Expr) => vs.map (f[·]!)) (← get).fvars
      if tag == 27 then discard <| push (mkAppN f es) (.known t)
      else
        let k ← num; let m ← num; let mut last := 0
        for _ in [0:k] do last := last + (← num); es := es.set! last (← ex)
        for _ in [0:m] do es := es.push (← ex)
        let ft := (← get).heads[c]!.type
        discard <| push (mkAppN f es) (.app ft es)
    | 20 =>
      let name ← nm; let levelParams ← nms; let (a, v) ← argE
      let t ← if (← num) == 1 then ex else do
        let some t ← typeOf a | throw (IO.userError s!"{name}: no statement")
        pure t
      let vt := ShareCommon.shareCommon' #[v, t]
      let v := vt[0]!; let t := vt[1]!
      let ws ← stepVars #[v, t]
      if !ws.isEmpty || name matches .num (.str (.str _ "s") "s") _ then modify fun s => { s with steps := s.steps.insert name (ws, t) }
      return .decl (.thmDecl { name, levelParams, type := ← close ws true t, value := ← close ws false v })
    | 30 =>
      let n ← nm; let t ← ex; let how ← num
      return .byTac n t how
    | 21 =>
      let name ← nm; let levelParams ← nms; let value ← ex; let type ← ex
      let hints := match ← num with | 0 => .opaque | 1 => .abbrev | h => .regular (h - 2).toUInt32
      return .decl (.defnDecl { name, levelParams, type, value, hints, safety := .safe })
    | 22 => let name ← nm; let levelParams ← nms; let value ← ex; let type ← ex; return .decl (.opaqueDecl { name, levelParams, type, value, isUnsafe := false })
    | 23 =>
      let name ← nm; let levelParams ← nms; let type ← ex; let k ← num
      let mut ctors := #[]
      for _ in [0:← num] do let c ← nm; ctors := ctors.push { name := c, type := ← ex }
      return .decl (.inductDecl levelParams k [{ name, type, ctors := ctors.toList }] false)
    | _ => throw (IO.userError s!"unknown entry {tag}")
  return .eof

/-- a numeral as HOL4 writes it, in binary with the digits 1 and 2 -/
partial def numeral? (e : Expr) : Option Nat :=
  if e.isAppOfArity `HolRaw.NUMERAL 1 then numeral? e.appArg! else if e.isAppOfArity `HolRaw.BIT1 1 then (numeral? e.appArg!).map (2 * · + 1)
  else if e.isAppOfArity `HolRaw.BIT2 1 then (numeral? e.appArg!).map (2 * · + 2) else e.nat?

/-- unfold HOL4's marks, so that Lean's tactics see ordinary numerals, implications, quantifiers and conditions -/
def unmark (e : Expr) : MetaM Expr := Core.transform e (pre := fun e => do
  if let .const n _ := e.getAppFn then
    if e.isApp && [`HolRaw.NUMERAL, `HolRaw.BIT1, `HolRaw.BIT2, `HolRaw.Imp, `HolRaw.iiSUC, `HolRaw.Cong, `HolRaw.Cond, `HolRaw.Let, `HolRaw.All, `HolRaw.BOUNDED].contains n then
      if let some k := numeral? e then return .done (mkNatLit k)
      if let some v := (← getConstInfo n).value? then return .visit (mkAppN v e.getAppArgs).headBeta
  return .continue)

/-- a fact that HOL4 settled with a decision procedure, proved again by Lean's: 0 `omega`, 1 `grind` -/
def proveByTactic (name : Name) (type : Expr) (how : Nat) : TermElabM Expr := Term.withDeclName name do
  let g ← Meta.mkFreshExprMVar (← unmark type)
  let (_, g') ← g.mvarId!.intros
  let t ← if how == 0 then `(tactic| ((try simp only [eq_iff_iff, iff_false, iff_true, false_iff, true_iff, not_false_eq_true]); try omega)) else `(tactic| grind (splits := 12))
  let gs ← Tactic.run g' (Tactic.evalTactic t)
  unless gs.isEmpty do throwError "{name}: the tactic leaves a goal"
  instantiateMVars g

def readProofs2 (f : System.FilePath) : CommandElabM Nat := do
  let d ← IO.FS.readBinFile f
  unless d.extract 0 11 == "HOL4proofs2".toUTF8 do throwError "{f} is no file of proofs"
  let r : Rd := { d, pos := ← IO.mkRef 11, names := ← IO.mkRef #[.anonymous], levels := ← IO.mkRef #[levelZero], shapes := ← IO.mkRef #[] }
  let mut s : St := {}
  let mut env ← getEnv
  let mut n := 0
  repeat
    let (e, s') ← (nextDecl r env).run s
    s := s'
    match e with
    | .eof => break
    | .byTac name type how =>
      setEnv env
      let value ← try withScope (fun s => { s with opts := maxHeartbeats.set (maxRecDepth.set s.opts 10000) 2000000 }) <| liftTermElabM (proveByTactic name type how) catch e => throwError "{name}: {e.toMessageData}"
      env ← getEnv
      match env.addDeclCore 0 (.thmDecl { name, levelParams := [], type, value }) none with
      | .ok e => env := e; n := n + 1
      | .error e => throwError "the kernel rejects {name}: {e.toMessageData (← getOptions)}"
    | .decl decl =>
      match env.addDeclCore 0 decl none with
      | .ok e => env := e; n := n + 1
      | .error e => throwError "the kernel rejects {decl.getNames}: {e.toMessageData (← getOptions)}"
  setEnv env
  return n

/-- `load_proofs "FILE" CHECKSUM`: the number is the checksum of FILE (a program writes it). Lake builds a module again only
when its Lean file changes, so the number has to change with the proofs. -/
elab "load_proofs " s:str n:num : command => do
  let mut f : System.FilePath := s.getString
  if f.isRelative then if let some d := (System.FilePath.mk (← getFileName)).parent then if ← (d / f).pathExists then f := d / f
  let sum := (← IO.FS.readBinFile f).hash.toNat
  unless sum == n.getNat do throwErrorAt n "{f} has the checksum {sum}: it isn't the file that this module was written for"
  let h ← IO.FS.withFile f .read fun h => h.read 11
  logInfo m!"{← if h == "HOL4proofs2".toUTF8 then readProofs2 f else readProofs f} declarations checked"

/-- `theorem X … : statement := by replayed`: the proof is the checked declaration `Replayed.X` -/
elab "replayed" : tactic => Tactic.withMainContext do
  let some n ← Term.getDeclName? | throwError "replayed: no theorem"
  let k := `Replayed ++ n.replacePrefix `_private .anonymous
  unless (← getEnv).contains k do throwError "there is no replayed proof {k}"
  let mut e : Expr := mkConst k
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    if (← Meta.whnf (← Meta.inferType e)) matches .forallE .. then e := .app e d.toExpr
  let g ← Tactic.getMainGoal
  unless ← Meta.isDefEq (← Meta.inferType e) (← g.getType) do throwError "{k} proves{indentExpr (← Meta.inferType e)}"
  g.assign e
  Tactic.replaceMainGoal []
