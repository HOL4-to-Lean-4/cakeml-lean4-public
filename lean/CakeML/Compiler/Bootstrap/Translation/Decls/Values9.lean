import CakeML.Compiler.Repl.ReplInitEnvProg
import CakeML.Compiler.Bootstrap.Translation.CompilerPrograms
import CakeML.Compiler.Bootstrap.Translation.CompilerCommonProgLast
import CakeML.Compiler.Bootstrap.Translation.CompilerMainProgDefs
import CakeML.Compiler.Bootstrap.Translation.Decls.Prove
open Lean Meta Elab Command Term Tactic
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog evaluate ml_translator

/-- the equation holds by computation: left to the kernel -/
elab "krfl" : tactic => do
  let g ← getMainGoal
  let some (_, a, _) := (← instantiateMVars (← g.getType)).eq? | throwError "not an equation"
  g.assign (← mkEqRefl a)
  replaceMainGoal []

/-- the string literal of `help_string` as a list of characters; `String.toList` is slow in the kernel -/
elab "help_rel" : tactic => do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let some (_, a, _) := t.eq? | throwError "not an equation"
  let some im := a.find? (·.isAppOfArity ``mlstring.implode 1) | throwError "no implode"
  let some c := (← getEnv).find? ``compiler.help_string | throwError "help_string"
  let some tx := c.value!.find? (fun x => x.isAppOfArity ``HOL.lit 1 && x.appArg!.isStringLit) | throwError "no literal"
  let .lit (.strVal str) := tx.appArg! | throwError "no literal"
  let ch := Expr.const `Char []
  let l := str.toList.foldr (fun c l => mkApp3 (.const ``List.cons [0]) ch (mkApp (.const ``Char.ofNat []) (mkRawNatLit c.toNat)) l) (mkApp (.const ``List.nil [0]) ch)
  let h ← mkExpectedTypeHint (← mkEqRefl (.const ``Bool.true [])) (← mkEq (.const ``Bool.true []) (.const ``Bool.true []))
  let pf := mkApp3 (.const ``Aux.CodeProof.lit_eq []) l im.appArg! h
  let pf' ← mkCongrArg (.lam `m (.const ``mlstring.mlstring []) (mkApp (.const ``semanticPrimitives.v.Litv []) (mkApp (.const ``ast.lit.StrLit []) (.bvar 0))) .default) pf
  g.assign pf'
  replaceMainGoal []

theorem M22P.vecRel (l : List mlstring) (ws : List v) (h : ws = l.map STRING_v) :
    VECTOR_TYPE STRING_TYPE (.Vector l) (Vectorv ws) := by
  refine ⟨ws, rfl, by simp [h], ?_⟩
  subst h
  induction l with
  | nil => exact True.intro
  | cons a l ih => exact ⟨rfl, ih⟩

noncomputable def M22P.byteStr (n : Nat) : mlstring :=
  implode (HOL.APPEND (HOL.APPEND (HOL.lit "0x") [HOL.EL (n / 16) (HOL.lit "0123456789ABCDEF")]) [HOL.EL (n % 16) (HOL.lit "0123456789ABCDEF")])

theorem M22P.byteStr_eq : (fun n => «export».byte_to_string (HOL.n2w n)) = fun n => M22P.byteStr (n % 256) := by
  funext n
  have h : HOL.w2n (HOL.n2w n : HOL.word (Fin 8)) = n % 256 := by
    have d : HOL.dimindex (Fin 8) = 8 := _root_.Aux.dimindex_8
    show (BitVec.ofNat (HOL.dimindex (Fin 8)) n).toNat = n % 256
    rw [BitVec.toNat_ofNat, d]
  unfold «export».byte_to_string M22P.byteStr
  rw [h]

/-- `value_run x_v => tac`: the value is computed by `evalX`, `tac` proves the relation for it -/
def runOne (n : Name) (tac : Syntax) : TermElabM Unit := do
  let env ← getEnv
  let some v := (env.find? n).bind (·.value?) | throwError "no value {n}"
  let some pick := v.find? (fun e => e.isAppOf ``HOL.Aux.specPick) | throwError "not specPick: {n}"
  let p := pick.appArg!
  let ty := (mkApp p (mkConst n)).headBeta
  let some er := p.find? (·.isAppOf ``ml_prog.eval_rel) | throwError "no code"
  let #[_, _, E, e, _, _] := er.getAppArgs | throwError "eval_rel"
  let some nc := p.find? (·.isAppOf ``ml_translator.no_change_refs) | throwError "no_change_refs"
  let P ← lambdaTelescope p fun xs b => do
    let some (a, _) := b.and? | throwError "not a conjunction"
    pure (← mkLambdaFVars xs a).eta
  let dummy ← mkFreshExprSyntheticOpaqueMVar (.const ``True [])
  let ref ← IO.mkRef (none : Option (Expr × Expr))
  discard <| Tactic.run dummy.mvarId! do
    let ((w, k), _) ← (M22P.evalX E e).run {}
    ref.set (some (w, k))
  let some (w, k) := ← ref.get | throwError "no value"
  let m ← mkFreshExprSyntheticOpaqueMVar (P.beta #[w])
  let rest ← Tactic.run m.mvarId! (evalTactic tac)
  unless rest.isEmpty do throwError "goals left"
  let m ← instantiateMVars m
  let hp ← withLocalDeclD `x (.const ``semanticPrimitives.v []) fun x => do
    mkLambdaFVars #[x] (mkApp2 (.const ``Eq.refl [1]) (mkSort 0) (p.beta #[x]))
  let some bs := p.find? (·.isAppOf ``ml_prog.eval_rel) | throwError "er"
  let st := bs.getAppArgs[1]!
  let R := st.getAppArgs[st.getAppNumArgs - 2]!
  unless R.hasLooseBVars do throwError "fixed references"
  let ex := mkAppN (.const ``M22P.d1 []) #[E, e, P, w, p, nc, m, ← instantiateMVars k, hp]
  let prop ← mkAppM ``Subtype.property #[mkApp pick.appFn! p]
  addDecl <| .thmDecl { name := `M22S ++ n, levelParams := [], type := ty, value := ← instantiateMVars (mkApp prop ex) }

syntax "value_run " ident " => " tacticSeq : command
elab_rules : command
  | `(value_run $x => $t) => liftTermElabM do runOne (← realizeGlobalConstNoOverload x) t

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
value_run from_wordProg.export_all_bytes_v =>
  unfold «export».all_bytes
  rw [M22P.byteStr_eq]
  apply M22P.vecRel
  krfl
value_run compiler_commonProg.compiler_help_string_v =>
  unfold STRING_TYPE STRING_v compiler.help_string
  help_rel
