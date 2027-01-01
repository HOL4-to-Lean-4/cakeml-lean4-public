import CakeML.CvTranslator.NativeEval
import CakeML.Semantics.Proofs.SourceCv
import CakeML.Aux.PartA.Basic

/-!
Values for the evaluator from HOL4 terms: `cv_quote v := t` defines `v : V` and proves `v_ok : v.den = t`, for a closed term `t` of type `cv`.
Every constant that `t` uses below a conversion function gets a value and a proof of its own, so that nothing is worked out twice.
-/
open Lean Meta Elab Command
namespace CvNative
open HOL

theorem den_pair {a b : V} {x y : cv} (ha : a.den = x) (hb : b.den = y) : (V.pair a b).den = .Pair x y := by rw [V.den, ha, hb]

theorem word_num (N k : Nat) (h : k < 2 ^ N ∧ N ≠ 0) : (V.num k).den = .Num (w2n (n2w k : word (Fin N))) := by
  have e : dimindex (Fin N) = N := Aux.dimindex_fin N (by omega)
  show cv.Num k = cv.Num (BitVec.toNat (BitVec.ofNat (dimindex (Fin N)) k))
  rw [BitVec.toNat_ofNat, e, Nat.mod_eq_of_lt h.1]

theorem int_num (i : Int) : (V.num i.natAbs).den = .Num (HOL.Num i) := by
  have h : if 0 ≤ i then i = ((HOL.Num i : Nat) : Int) else i = -((HOL.Num i : Nat) : Int) :=
    Classical.epsilon_spec (p := fun n : Nat => if 0 ≤ i then i = (n : Int) else i = -(n : Int)) ⟨i.natAbs, by split <;> omega⟩
  show cv.Num i.natAbs = cv.Num (HOL.Num i)
  congr 1; split at h <;> omega

theorem b2c_true : (V.num 1).den = b2c True := (if_pos trivial).symm
theorem b2c_false : (V.num 0).den = b2c False := (if_neg not_false).symm

structure QState where
  memo : Std.HashMap Expr (Expr × Expr) := {}
  next : Nat := 0
  stem : Name

abbrev QM := StateRefT QState MetaM

/-- the part of a conversion that is shared: its last argument is a constant, or it converts a string -/
def shared (e : Expr) : Bool :=
  e.isApp && (e.appArg!.isConst && !e.appArg!.isConstOf ``Nat.zero || e.isAppOf ``basis_cv.from_mlstring_mlstring_mlstring) && !e.isAppOf ``cv.Num

/-- The values that earlier modules made for constants of the library: key (`known`) and the prefix of the names of the value and its proof.
Each prefix ends with the module that made it, so two modules that don't import each other never declare one name twice. -/
initialize knownValues : SimplePersistentEnvExtension (Name × Name) (NameMap Name) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun m (k, n) => m.insert k n
    addImportedFn := fun as => as.foldl (fun m a => a.foldl (fun m (k, n) => if m.contains k then m else m.insert k n) m) {} }

/-- the key under which the value of a library constant is kept, so that later files find it -/
def known (e : Expr) : Option Name :=
  match e with
  | .app (.const f _) (.const c _) => some (`CvNative.Q ++ f ++ c)
  | _ => none

/-- a number, from a term that Lean's kernel can work out; a word needs `word_num` -/
def number (n : Expr) : MetaM (Expr × Expr) := do
  let n' ← instantiateMVars n
  if n'.isAppOf ``w2n then
    let w := n'.appArg!
    let w ← if w.isAppOf ``n2w then pure w else match ← unfoldDefinition? w with | some w => pure w | none => throwError "no word: {w}"
    unless w.isAppOf ``n2w do throwError "no word: {w}"
    let N := w.getAppArgs[0]!.appArg!
    let some k ← (evalNat w.appArg!).run | throwError "no literal: {w}"
    let l ← mkAppM ``word_num #[N, w.appArg!]
    let some (_, h, _) := (← whnf (← inferType l)).arrow?.map fun (a, b) => ((), a, b) | throwError "word_num"
    let p := mkApp l (mkApp2 (mkConst ``of_decide_eq_true) h (← synthInstance (mkApp (mkConst ``Decidable) h)) |> (mkApp · (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``true))))
    return (mkApp (mkConst ``V.num) (mkRawNatLit k), p)
  if n'.isAppOf ``HOL.Num then
    let i := n'.appArg!
    let k := mkApp (mkConst ``Int.natAbs) i
    let .lit (.natVal m) ← ofExceptKernelException (Kernel.whnf (← getEnv) {} k) | throwError "no integer: {i}"
    let v := mkApp (mkConst ``V.num) (mkRawNatLit m)
    return (v, ← mkExpectedTypeHint (mkApp (mkConst ``int_num) i) (← mkEq (mkApp (mkConst ``V.den) v) (mkApp (mkConst ``cv.Num) n)))
  match ← ofExceptKernelException (Kernel.whnf (← getEnv) {} n) with
  | k@(.lit (.natVal _)) => return (mkApp (mkConst ``V.num) k, ← mkEqRefl (mkApp (mkConst ``cv.Num) k))
  | k => match ← (evalNat k).run with
    | some m => return (mkApp (mkConst ``V.num) (mkRawNatLit m), ← mkEqRefl (mkApp (mkConst ``cv.Num) (mkRawNatLit m)))
    | none => throwError "no number: {n}\n{k}"

partial def quote (e : Expr) : QM (Expr × Expr) := do
  if let some r := (← getThe QState).memo[e]? then return r
  if let some n := known e then
    if let some q := (knownValues.getState (← getEnv)).find? n then return (mkConst (q ++ `v), mkConst (q ++ `p))
  let r ← go e
  let r ← if shared e then
      let s ← getThe QState
      let mod ← getMainModule
      let (v, p) := match known e with
        | some n => (n ++ mod ++ `v, n ++ mod ++ `p)
        | none => (s.stem ++ .mkSimple s!"v{s.next}", s.stem ++ .mkSimple s!"p{s.next}")
      set { s with next := s.next + 1 }
      let d := Declaration.defnDecl { name := v, levelParams := [], type := mkConst ``V, value := r.1, hints := .regular 0, safety := .safe }
      addDecl d
      compileDecl d
      addDecl (.thmDecl { name := p, levelParams := [], type := ← mkEq (mkApp (mkConst ``V.den) (mkConst v)) e, value := r.2 })
      if let some n := known e then modifyEnv (knownValues.addEntry · (n, n ++ mod))
      pure (mkConst v, mkConst p)
    else pure r
  if shared e then modify fun s => { s with memo := s.memo.insert e r }
  return r
where
  go (e : Expr) : QM (Expr × Expr) := do
    if e.isAppOf ``b2c then
      let w ← ofExceptKernelException (Kernel.whnf (← getEnv) {} e.appArg!)
      let (v, p) ← if w.isConstOf ``True then pure (1, ``b2c_true) else if w.isConstOf ``False then pure (0, ``b2c_false) else throwError "no truth value: {w}"
      let v := mkApp (mkConst ``V.num) (mkRawNatLit v)
      return (v, ← mkExpectedTypeHint (mkConst p) (← mkEq (mkApp (mkConst ``V.den) v) e))
    let w ← whnf e
    match w.getAppFnArgs with
    | (``cv.Pair, #[a, b]) =>
      let (va, pa) ← quote a
      let (vb, pb) ← quote b
      return (mkApp2 (mkConst ``V.pair) va vb, mkAppN (mkConst ``den_pair) #[va, vb, a, b, pa, pb])
    | (``cv.Num, #[n]) => number n
    | _ => throwError "no value: {e}\n{w}"

elab "cv_quote " n:ident " := " t:term : command => liftTermElabM do
  let e ← Term.elabTermEnsuringType t (mkConst ``cv)
  Term.synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  let ns ← getCurrNamespace
  let ((v, p), s) ← (quote e).run { stem := ns ++ n.getId }
  let nm := ns ++ n.getId
  let d := Declaration.defnDecl { name := nm, levelParams := [], type := mkConst ``V, value := v, hints := .regular 1, safety := .safe }
  addDecl d; compileDecl d
  addDecl (.thmDecl { name := nm.appendAfter "_ok", levelParams := [], type := ← mkEq (mkApp (mkConst ``V.den) (mkConst nm)) e, value := p })
  logInfo m!"{nm}: {s.next} shared values"

/-- values for all declarations and expressions of a program file, named `dec_…` and `exp_…` -/
elab "cv_quote_all " n:ident " from " m:ident : command => liftTermElabM do
  let env ← getEnv
  let some i := env.getModuleIdx? m.getId | throwError "no module"
  let mut es := #[]
  for c in env.header.moduleData[i]!.constNames do
    let some (.defnInfo d) := env.find? c | continue
    if d.type.isConstOf ``ast.dec then es := es.push (mkApp (mkConst ``source_cv.from_ast_ast_dec) (mkConst c))
    else if d.type.isConstOf ``ast.exp then es := es.push (mkApp (mkConst ``source_cv.from_ast_ast_exp) (mkConst c))
  let ((), s) ← (es.forM fun e => discard (quote e)).run { stem := (← getCurrNamespace) ++ n.getId }
  logInfo m!"{es.size} constants, {s.next} shared values"

end CvNative
