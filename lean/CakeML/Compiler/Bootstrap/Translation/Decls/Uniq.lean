import CakeML.Compiler.Bootstrap.Translation.Decls.Prove
import CakeML.Compiler.Bootstrap.Translation.Decls.Fun
import Lean.Meta.Tactic.Subst
open Lean Meta Elab Command Tactic
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog evaluate ml_translator
open Aux.CodeProof
open Aux.CodeProof.Tac
open Aux.CodeProof.Tac
namespace M22P
elab "value_decl2" : tactic => do
  let g ← getMainGoal
  let (s, g) ← g.intro `s
  g.withContext do
    let ty ← instantiateMVars (← g.getType)
    let a := ty.getAppArgs
    let n := a.size
    let env := a[n-5]!; let ds := a[n-3]!; let res := a[n-2]!
    let some (_, [d]) := (← whnfR ds).listLit? | throwError "decs"
    let d ← whnf d
    let e := d.appArg!
    let v := (← whnfR res).getAppArgs[1]!
    let some c := v.getAppFn.constName? | throwError "value {v}"
    let spec := Expr.const (c ++ `spec) []
    let ((w, k), _) ← (evalX env e).run {}
    let pw ← mkFreshExprSyntheticOpaqueMVar (mkApp spec w)
    let some sp ← unfoldDefinition? (mkApp spec w) | throwError "spec"
    -- a computed HOL value is replaced by its known form
    let known (t : Expr) : MetaM (Expr × Expr) := do
      if let some ci := (← getEnv).find? ``_root_.repl_init_types.Short.repl_init_types_eq then
        let some (_, lhs, rhs) := ci.type.eq? | throwError "eq"
        let abs ← kabstract t lhs
        if abs.hasLooseBVars then
          let motive := Expr.lam `y (← inferType lhs) (← mkEq t abs) .default
          let pf ← mkEqNDRec motive (← mkEqRefl t) (← mkEqSymm (.const ci.name [])) 
          let _ := pf
          let eqp ← mkCongrArg (.lam `y (← inferType lhs) abs .default) (.const ci.name [])
          return (abs.instantiate1 rhs, ← mkExpectedTypeHint eqp (← mkEq t (abs.instantiate1 rhs)))
      return (t, ← mkEqRefl t)
    let (sp', eq1) ← known sp.headBeta
    let m ← mkFreshExprSyntheticOpaqueMVar sp'
    solve m.mvarId! 0
    pw.mvarId!.assign (← mkEqMPR eq1 m)
    let wit := Expr.const (c ++ `witness) []
    let hex ← mkAppM ``Exists.intro #[w, pw]
    let hv ← mkExpectedTypeHint (mkApp (← mkAppM ``Subtype.property #[wit]) hex) (mkApp spec v)
    let eqT ← mkEq v w
    let eqm ← mkFreshExprSyntheticOpaqueMVar eqT
    -- v = w: the relation relates a HOL value to one CakeML value only
    let hol := sp.headBeta.appFn!.appArg!
    eqm.mvarId!.assign (mkAppN (.app (.const ``M22U.top []) hol) #[v, w, hv, pw])
    let nm ← mkAuxDeclName `eq
    let eqp ← instantiateMVars eqm
    addDecl (.thmDecl {name := nm, levelParams := [], type := eqT, value := eqp})
    let g' ← g.replaceTargetEq ((← kabstract ty v).instantiate1 w) (← mkCongrArg (← mkLambdaFVars #[] (.lam `y (.const ``semanticPrimitives.v []) (← kabstract ty v) .default)) (.const nm []))
    let l := d.appFn!.appFn!.appArg!
    let nameE := (← whnfR res).getAppArgs[0]!
    let hn ← mkAppM ``M22P.purePtr #[← pureOf e]
    let st := mkApp (.const ``ml_translator.build_state []) (.const ``Unit [])
    let _ := st; let _ := nameE; let _ := l; let _ := s
    let [gp] ← do
      let stx ← `(tactic| refine M22V.valStep (ψ := Unit) ?_ ?_ ?_ _)
      Lean.Elab.Tactic.run g' (Lean.Elab.Tactic.evalTactic stx) >>= fun gs => pure [gs.head!]
      | throwError "step"
    gp.assign (← pureOf e)
    let rest := (← getMVarsNoDelayed (.mvar g'))
    for r in rest do
      r.withContext do
        let rt ← instantiateMVars (← r.getType)
        if rt.isAppOf ``evaluateProps.no_ptr_eq then r.assign hn
        else if rt.isAppOf ``_root_.Exists then
          let h ← withLocalDeclD `st (mkApp (.const ``semanticPrimitives.state []) (.const ``Unit [])) fun st => pure st.fvarId!
          let _ := h
          let thm ← mkAppM ``M22P.anyRun #[k]
          r.assign thm
  replaceMainGoal []
end M22P
