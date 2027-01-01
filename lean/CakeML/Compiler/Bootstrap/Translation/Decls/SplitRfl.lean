import Lean
import CakeML.Translator.CodeProof
/-! `split_rfl` proves a large equation between two constructor terms in pieces: each piece is a theorem of its own,
so Lean's kernel drops its caches between them -/
open Lean Meta Elab Tactic

namespace SplitRfl
/-- the constructor form of a term -/
partial def head (e : Expr) : MetaM Expr := do
  let e ← instantiateMVars e
  if e.isLit then return e
  if (← isConstructorApp? e).isSome then return e
  let e' ← withTransparency .all (whnfCore e)
  if (← isConstructorApp? e').isSome then return e'
  match ← withTransparency .all (unfoldDefinition? e') with
  | some e'' => head e''
  | none => return e'

/-- `x` is `mlit` of a long literal and `y` is `implode m` -/
def long (x y : Expr) : MetaM (Option (String × Expr)) := do
  unless x.isAppOfArity `mlstring.mlit 1 && y.isAppOfArity `mlstring.mlstring.implode 1 do return none
  let .lit (.strVal s) := x.appArg! | return none
  if s.length < 60 || y.appArg!.isAppOf `HOL.lit then return none
  return some (s, y.appArg!)

/-- `implode m = implode (lit "…")` without `String.toList` in the kernel -/
def litEq (s : String) (m : Expr) : Expr :=
  let ch := Expr.const `Char []
  let l := s.toList.foldr (fun c l => mkApp3 (.const ``List.cons [0]) ch (mkApp (.const ``Char.ofNat []) (mkRawNatLit c.toNat)) l) (mkApp (.const ``List.nil [0]) ch)
  mkApp3 (.const `Aux.CodeProof.lit_eq []) l m (mkApp2 (.const ``Eq.refl [1]) (.const ``Bool []) (.const ``Bool.true []))

mutual
/-- a proof of `a = b` and the number of nodes in it since the last theorem -/
partial def eq (a b : Expr) (count : IO.Ref Nat) (memo : IO.Ref (Std.HashMap (Expr × Expr) (Option Expr × Nat))) : MetaM (Option Expr × Nat) := do
  if a == b then return (none, 0)
  if let some r := (← memo.get)[(a, b)]? then return r
  let r ← work a b count memo
  memo.modify (·.insert (a, b) r)
  return r
partial def work (a b : Expr) (count : IO.Ref Nat) (memo : IO.Ref (Std.HashMap (Expr × Expr) (Option Expr × Nat))) : MetaM (Option Expr × Nat) := do
  -- names: one theorem for each pair
  if (← inferType a).isConstOf `mlstring.mlstring then
    let ty ← mkEq a b
    let nm ← mkAuxDeclName `name
    let pf ← match ← long a b with
      | some (str, m) => pure (← mkEqSymm (litEq str m))
      | none => match ← long b a with
        | some (str, m) => pure (litEq str m)
        | none => mkEqRefl a
    addDecl (.thmDecl { name := nm, levelParams := [], type := ty, value := ← mkExpectedTypeHint pf ty })
    return (some (.const nm []), 1)
  let a' ← head a; let b' ← head b
  if a' == b' then return (none, 0)
  let f := a'.getAppFn; let g := b'.getAppFn
  let asIs : MetaM (Option Expr × Nat) := do
    return (some (← mkExpectedTypeHint (← mkEqRefl a) (← mkEq a b)), 1)
  if !(f.isConst && f == g && a'.getAppNumArgs == b'.getAppNumArgs && (← isConstructorApp? a').isSome) then return ← asIs
  let some ci ← isConstructorApp? a' | asIs
  if [``Fin.mk, ``BitVec.ofFin, ``Subtype.mk, ``Char.mk].contains ci.name then return ← asIs
  let xs := a'.getAppArgs; let ys := b'.getAppArgs
  let mut pf ← mkEqRefl f
  let mut size := 1
  for i in [0:xs.size] do
    let (p, n) ← if i < ci.numParams then pure (none, 0) else eq xs[i]! ys[i]! count memo
    size := size + n
    let q ← observing? (match p with
      | some p => mkCongr pf p
      | none => mkCongrFun pf xs[i]!)
    let some q := q | return ← asIs
    pf := q
  let ty ← mkEq a b
  let res ← mkExpectedTypeHint pf ty
  if size > 200 then
    let nm ← mkAuxDeclName `part
    addDecl (.thmDecl { name := nm, levelParams := [], type := ty, value := ← instantiateMVars res })
    count.modify (· + 1)
    return (some (.const nm []), 1)
  return (some res, size)

end

elab "split_rfl" : tactic => do
  let g ← getMainGoal
  let some (_, a, b) := (← instantiateMVars (← g.getType)).eq? | throwError "not an equation"
  let count ← IO.mkRef 0
  let (p, _) ← eq a b count (← IO.mkRef {})
  logInfo m!"{← count.get} pieces"
  g.assign (← match p with | some p => pure p | none => mkEqRefl a)
  replaceMainGoal []
/-- `codeOf% thm`: the expression that the theorem `thm` of a value evaluates -/
elab "codeOf% " x:ident : term => do
  let n ← realizeGlobalConstNoOverload x
  let ty := (← getConstInfo n).type
  let some er := ty.find? (·.isAppOfArity `ml_prog.eval_rel 6) | throwError "no eval_rel"
  return er.getArg! 3
/-- `dec = Dlet l (Pvar n) (Lit (StrLit (implode chars)))`, where `dec` has the same text as `mlit "…"` -/
elab "lit_dec" : tactic => do
  let g ← getMainGoal
  let some (_, a, b) := (← instantiateMVars (← g.getType)).eq? | throwError "not an equation"
  let some v := (← getConstInfo a.constName!).value? | throwError "no value"
  let .app pre lit := v | throwError "shape"
  let some m := b.find? (·.isAppOfArity `mlstring.mlstring.implode 1) | throwError "no implode in {b}"
  let some x := lit.find? (·.isAppOfArity `mlstring.mlit 1) | throwError "no mlit"
  let .lit (.strVal s) := x.appArg! | throwError "no literal"
  let f := Expr.lam `x (← inferType x) (mkApp pre (lit.replace fun t => if t == x then some (.bvar 0) else none)) .default
  let h ← mkEqSymm (litEq s m.appArg!)
  g.assign (← mkCongrArg f h)
  replaceMainGoal []
end SplitRfl
