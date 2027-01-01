import CakeML.Translator.CodeProofTac
import Lean.Meta.Tactic.Refl
import Lean.Meta.Tactic.Constructor
import Lean.Meta.Tactic.Unfold
import CakeML.Aux.PartA.Basic
import CakeML.Compiler.Backend.Backend
import Lean.Meta.Tactic.Rewrite
import Lean.Elab.SyntheticMVars
import CakeML.Compiler.Repl.ReplInitTypesEq
import CakeML.Compiler.Bootstrap.Translation.Decls.V
import CakeML.Basis.Pure.Mlstring
import CakeML.Basis.Pure.Mlmap
import Lean.Meta.Tactic.Simp
/-! `value_prove x_v` adds `M22S.x_v : P x_v` for `x_v := (specPick P).val` -/
open Lean Meta Elab Command Tactic
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog evaluate ml_translator

namespace M22P
open Aux.CodeProof

theorem ex {E : sem_env v} {e : exp} {P : v → Prop} {w : v} {p : v → Prop} {N : Prop} (h : Eval (EV [] E) e P) (g : Ev E e w)
    (hp : ∀ x, p x = (P x ∧ ∀ refs po, ∃ refs' po', eval_rel (build_state refs po) E e (build_state (HOL.APPEND refs refs') po') x ∧ (N → refs' = []))) :
    ∃ x, p x := ⟨w, by
    rw [hp]
    refine ⟨value h g, fun refs po => ⟨[], po, ⟨rfl, 0, 0, ?_⟩, fun _ => rfl⟩⟩
    have e : HOL.APPEND refs [] = refs := by simp [HOL.APPEND]
    rw [e]; exact g _⟩

def plain : op → Bool
  | Opapp => false
  | ThunkOp ForceThunk => false
  | .Eval => false
  | PtrEq => false
  | _ => true

/-- an operation that only computes -/
theorem evApp {E : sem_env v} {o es ws w} (g : EvL E es ws)
    (h : ∀ (r : List (store_v v)) (f : ffi_state Unit), do_app (r, f) o ws = some ((r, f), Rval w))
    (n : plain o = true) : Ev E (App o es) w := by
  have n1 : o ≠ Opapp := by rintro rfl; cases n
  have n2 : o ≠ ThunkOp ForceThunk := by rintro rfl; cases n
  have n3 : o ≠ op.Eval := by rintro rfl; cases n
  have n4 : o ≠ PtrEq := by rintro rfl; cases n
  intro st
  rw [(evaluate.evaluate_def (φ := Unit)).2.2.2.2.2.2.2.2.1]
  simp [g.rev.run st, HOL.REVERSE, h, n1, n2, n3, n4, list_result]

theorem ex2 {E : sem_env v} {e : exp} {P : v → Prop} {w : v} {p : v → Prop} {N : Prop} {R : List (store_v v)} (h : Eval (EV [] E) e P) (g : Ev E e w)
    (hp : ∀ x, p x = (P x ∧ ∀ po, ∃ refs' po', eval_rel (build_state R po) E e (build_state (HOL.APPEND R refs') po') x ∧ (N → refs' = []))) :
    ∃ x, p x := ⟨w, by
    rw [hp]
    refine ⟨value h g, fun po => ⟨[], po, ⟨rfl, 0, 0, ?_⟩, fun _ => rfl⟩⟩
    have e : HOL.APPEND R [] = R := by simp [HOL.APPEND]
    rw [e]; exact g _⟩

theorem evArith {E : sem_env v} {a b : exp} {o : arith} {i j k : Int} (ha : Ev E a (Litv (IntLit i))) (hb : Ev E b (Litv (IntLit j)))
    (h : ∀ (r : List (store_v v)) (f : ffi_state Unit), do_app (r, f) (op.Arith o IntT) [Litv (IntLit i), Litv (IntLit j)] = some ((r, f), Rval (Litv (IntLit k)))) :
    Ev E (App (op.Arith o IntT) [a, b]) (Litv (IntLit k)) := evApp (.cons ha (.cons hb .nil)) h rfl

theorem evAdd {E : sem_env v} {a b : exp} {i j : Int} (ha : Ev E a (Litv (IntLit i))) (hb : Ev E b (Litv (IntLit j))) :
    Ev E (App (op.Arith ast.arith.Add IntT) [a, b]) (Litv (IntLit (i + j))) :=
  evArith ha hb (fun r f => by
    unfold do_app; dsimp only
    rw [if_pos (show HOL.EVERY (check_type IntT) [Litv (IntLit i), Litv (IntLit j)] by simp [HOL.EVERY, check_type])]
    rfl)
theorem evMul {E : sem_env v} {a b : exp} {i j : Int} (ha : Ev E a (Litv (IntLit i))) (hb : Ev E b (Litv (IntLit j))) :
    Ev E (App (op.Arith ast.arith.Mul IntT) [a, b]) (Litv (IntLit (i * j))) :=
  evArith ha hb (fun r f => by
    unfold do_app; dsimp only
    rw [if_pos (show HOL.EVERY (check_type IntT) [Litv (IntLit i), Litv (IntLit j)] by simp [HOL.EVERY, check_type])]
    rfl)

theorem d1 {E : sem_env v} {e : exp} {P : v → Prop} {w : v} {p : v → Prop} {N : Prop} (hw : P w) (g : Ev E e w)
    (hp : ∀ x, p x = (P x ∧ ∀ refs po, ∃ refs' po', eval_rel (build_state refs po) E e (build_state (HOL.APPEND refs refs') po') x ∧ (N → refs' = []))) :
    ∃ x, p x := ⟨w, by
    rw [hp]
    refine ⟨hw, fun refs po => ⟨[], po, ⟨rfl, 0, 0, ?_⟩, fun _ => rfl⟩⟩
    have e : HOL.APPEND refs [] = refs := by simp [HOL.APPEND]
    rw [e]; exact g _⟩

theorem d2 {E : sem_env v} {e : exp} {P : v → Prop} {w : v} {p : v → Prop} {N : Prop} {R : List (store_v v)} (hw : P w) (g : Ev E e w)
    (hp : ∀ x, p x = (P x ∧ ∀ po, ∃ refs' po', eval_rel (build_state R po) E e (build_state (HOL.APPEND R refs') po') x ∧ (N → refs' = []))) :
    ∃ x, p x := ⟨w, by
    rw [hp]
    refine ⟨hw, fun po => ⟨[], po, ⟨rfl, 0, 0, ?_⟩, fun _ => rfl⟩⟩
    have e : HOL.APPEND R [] = R := by simp [HOL.APPEND]
    rw [e]; exact g _⟩

theorem subEv {E : sem_env v} {e : exp} {w w' : v} (g : Ev E e w) (h : w = w') : Ev E e w' := h ▸ g

theorem evSubK {E : sem_env v} {a : exp} {i j : Int} {k : mlstring} (ha : Ev E a (Litv (IntLit i))) :
    Ev E (exp.Let (some k) (App (op.Arith ast.arith.Sub IntT) [a, Lit (IntLit j)])
      (exp.If (App (Test (Compare Lt) IntT) [Ident (.Short k), Lit (IntLit 0)]) (Lit (IntLit 0)) (Ident (.Short k))))
      (Litv (IntLit (if i - j < 0 then 0 else i - j))) := by
  have h1 : Ev E (App (op.Arith ast.arith.Sub IntT) [a, Lit (IntLit j)]) (Litv (IntLit (i - j))) :=
    evArith ha evLit (fun r f => by
      unfold do_app; dsimp only
      rw [if_pos (show HOL.EVERY (check_type IntT) [Litv (IntLit i), Litv (IntLit j)] by simp [HOL.EVERY, check_type])]
      rfl)
  have h2 : ∀ (F : sem_env v), look F.v (.Short k) = some (Litv (IntLit (i - j))) →
      Ev F (exp.If (App (Test (Compare Lt) IntT) [Ident (.Short k), Lit (IntLit 0)]) (Lit (IntLit 0)) (Ident (.Short k)))
        (Litv (IntLit (if i - j < 0 then 0 else i - j))) := by
    intro F hF st
    have t : Ev F (App (Test (Compare Lt) IntT) [Ident (.Short k), Lit (IntLit 0)]) (Boolv (i - j < 0)) :=
      evApp (.cons (evVar hF) (.cons evLit .nil)) (fun r f => by
        unfold do_app; rfl) rfl
    rw [evaluate, t st]
    by_cases p : i - j < 0
    · have e : do_if (Boolv (i - j < 0)) (Lit (IntLit 0)) (Ident (.Short k)) = some (Lit (IntLit 0)) := by simp [do_if, p]
      simp only [fix_clock, HOL.HD]
      split
      · rename_i h; simp [do_if, p] at h
      · rename_i h; simp [do_if, p] at h; subst h; simp [p, evLit st]
    · have e : do_if (Boolv (i - j < 0)) (Lit (IntLit 0)) (Ident (.Short k)) = some (Ident (.Short k)) := by simp [do_if, p, Boolv]
      simp only [fix_clock, HOL.HD]
      split
      · rename_i h; simp [do_if, p, Boolv] at h
      · rename_i h; simp [do_if, p, Boolv] at h; subst h; simp [p, evVar hF st]
  intro st
  rw [evaluate, h1 st]
  have hF : look (nsOptBind (some k) (Litv (IntLit (i - j))) E.v) (.Short k) = some (Litv (IntLit (i - j))) := by
    cases hv : E.v; simp [nsOptBind, nsBind, look, alook, (Aux.CodeProof.eqS_iff k k).2 rfl]
  simp [fix_clock, HOL.HD, h2 { v := nsOptBind (some k) (Litv (IntLit (i - j))) E.v, c := E.c } hF st]
theorem anyRun {E : sem_env v} {e : exp} {w : v} (g : Ev E e w) :
    ∃ (s1 s2 : state Unit), eval_rel s1 E e s2 w :=
  let s := build_state [] (fun _ _ => False)
  ⟨s, s, rfl, 0, 0, g _⟩

theorem byteEq (x y : HOL.word (Fin 8)) (h : x = y) : Litv (Word8 y) = WORD_v x := by
  subst h
  have d : HOL.dimindex (Fin 8) = 8 := _root_.Aux.dimindex_8
  unfold WORD_v
  rw [if_pos (by rw [d]; decide), show 8 - HOL.dimindex (Fin 8) = 0 by rw [d]]
  simp [HOL.w2w, HOL.w2n, HOL.n2w]
theorem dimLe (n : Nat) (h : 1 ≤ n) (h' : n ≤ 64) : HOL.dimindex (Fin n) ≤ 64 := by
  rw [_root_.Aux.dimindex_fin n h]; exact h'
theorem zero5 : Litv (Word8 (HOL.n2w 0)) = WORD_v (0 : HOL.word (Fin 5)) := by
  have d : HOL.dimindex (Fin 5) = 5 := _root_.Aux.dimindex_fin 5 (by decide)
  unfold WORD_v
  rw [if_pos (by rw [d]; decide), show 8 - HOL.dimindex (Fin 5) = 3 by rw [d]]
  simp [HOL.w2w, HOL.w2n, HOL.n2w]

theorem byte5 (x : HOL.word (Fin 5)) (b : HOL.word (Fin 8)) (h : b = HOL.w2w x <<< 3) : Litv (Word8 b) = WORD_v x := by
  have d : HOL.dimindex (Fin 5) = 5 := _root_.Aux.dimindex_fin 5 (by decide)
  unfold WORD_v
  rw [if_pos (by rw [d]; decide), show 8 - HOL.dimindex (Fin 5) = 3 by rw [d], h]
theorem evVfrom {E : sem_env v} {a : exp} {x : v} {l : List v} (g : Ev E a x) (h : v_to_list x = some l) :
    Ev E (App VfromList [a]) (Vectorv l) :=
  evApp (.cons g .nil) (fun r f => by unfold do_app; dsimp only; rw [h]) rfl

theorem numEq (n m : Nat) (h : n = m) : Litv (IntLit (m : Int)) = NUM_v n := by subst h; rfl

open Aux.CodeProof.Tac

initialize factsRef : IO.Ref (Option (Std.HashMap Name Name)) ← IO.mkRef none

def wordEq (h : MVarId) : MetaM Expr := h.withContext do
  let ty ← instantiateMVars (← h.getType)
  let m ← mkFreshExprSyntheticOpaqueMVar ty
  try m.mvarId!.refl; return ← instantiateMVars m catch _ => pure ()
  let [g] ← m.mvarId!.apply (← mkConstWithFreshMVarLevels ``BitVec.eq_of_toNat_eq) | throwError "word equation {ty}"
  let mut th : Meta.SimpTheorems ← Meta.getSimpTheorems
  for c in [``HOL.w2w, ``HOL.w2n, ``HOL.n2w, ``HOL.word_extract, ``HOL.word_concat, ``HOL.word_join, ``HOL.word_bits, ``HOL.BITS, ``HOL.v2w] do th ← th.addDeclToUnfold c
  th ← th.addConst ``_root_.Aux.dimindex_fin
  let ctx ← Meta.Simp.mkContext (simpTheorems := #[th]) (congrTheorems := ← Meta.getSimpCongrTheorems)
  let (r, _) ← Meta.simpTarget g ctx (simprocs := #[← Meta.Simp.getSimprocs])
  if let some g' := r then throwError "word equation {← g'.getType}"
  instantiateMVars m

/-- a relation between a given HOL value and a given CakeML value, by its structure -/
partial def solve (g : MVarId) (depth : Nat) : MetaM Unit := g.withContext do
  if depth > 3000 then throwError "too deep"
  Core.checkSystem "solve"
  let t ← instantiateMVars (← g.getType)
  if t.isApp then
    let x ← instantiateMVars t.appArg!
    if let some c := x.getAppFn.constName? then
      if let some f := ((← factsRef.get).getD {})[c]? then
        let s ← saveState
        try
          let gs ← g.apply (← mkConstWithFreshMVarLevels f)
          if gs.isEmpty then return
          s.restore
        catch _ => s.restore
  let eqGoal (g : MVarId) (t : Expr) : MetaM Unit := do
    let some (_, a, b) := t.eq? | throwError "eq"
    if let some c := a.getAppFn.constName? then
      if (← getEnv).contains (`M22P.eqn ++ c) then
        let r ← g.rewrite t (.const (`M22P.eqn ++ c) [])
        (← g.replaceTargetEq r.eNew r.eqProof).refl
        return
    if b.isAppOf ``ml_translator.WORD_v then
      let a' ← whnfR a
      if a'.isAppOf ``semanticPrimitives.v.Litv then
        let l ← whnfR a'.appArg!
        if (b.find? (·.isAppOfArity ``Fin 1)).any (fun f => f.appArg!.nat? == some 5) then
          let gs ← g.apply (mkApp (.const ``M22P.byte5 []) b.appArg!)
          for h in gs do
            h.assign (← wordEq h)
          return
        if l.isAppOf ``ast.lit.Word8 then
          let gs ← g.apply (mkApp2 (.const ``M22P.byteEq []) b.appArg! l.appArg!)
          for h in gs do
            let ht ← instantiateMVars (← h.getType)
            if ← isDefEq ht.appFn!.appArg! ht.appArg! then h.assign (← mkEqRefl ht.appArg!)
            else h.assign (← wordEq h)
          return
    if b.isAppOf ``ml_translator.NUM_v then
      let a' ← whnfR a
      if a'.isAppOf ``semanticPrimitives.v.Litv then
        if let some m := (a'.find? (·.isRawNatLit)) then
          unless ← isDefEq a b do
            g.assign (← mkAppM ``M22P.numEq #[b.appArg!, m, ← mkDecideProof (← mkEq b.appArg! m)])
            return
    g.refl
  if t.isAppOf ``_root_.Eq then eqGoal g t; return
  if t.isApp && t.getAppNumArgs ≥ 2 then
    if let some ci := (← getEnv).find? ``_root_.repl_init_types.Short.repl_init_types_eq then
      let some (_, lhs, _) := ci.type.eq? | throwError "eq"
      let a := t.getAppArgs[t.getAppNumArgs - 2]!
      if a == lhs then
        let r ← g.rewrite t (.const ci.name [])
        let g ← g.replaceTargetEq r.eNew r.eqProof
        solve g (depth + 1); return
  if t.isAppOf ``TotOrd then
    let t ← instantiateMVars t
    let c ← whnfR t.appArg!
    if c.isConstOf ``mlstring.fast_compare then g.assign (.const ``mlstring.TotOrd_fast_compare []); return
    if c.isConstOf ``mlstring.compare then g.assign (.const ``mlstring.TotOrd_compare []); return
  if t.isApp && t.getAppNumArgs ≥ 2 then
    if t.getAppArgs[t.getAppNumArgs - 2]!.isConstOf ``backend.prim_src_config then
      let r ← g.rewrite t (.const ``backend.prim_src_config_eq [])
      let g ← g.replaceTargetEq r.eNew r.eqProof
      solve g (depth + 1); return
  let t' ← whnf t
  if t'.isAppOf ``_root_.Eq then eqGoal (← g.replaceTargetDefEq t') t' 
  else if t'.isAppOf ``_root_.True then g.assign (.const ``_root_.True.intro [])
  else if t'.isAppOf ``_root_.And || t'.isAppOf ``_root_.Exists then
    let g ← g.replaceTargetDefEq t'
    let mapDom? ← if t'.isAppOf ``_root_.Exists then
        let d ← whnfR t'.getAppArgs[0]!
        pure (if d.isAppOf ``mlmap.map then some d else none)
      else pure none
    let gs ← if let some d := mapDom? then do
        let (args, _, _) ← forallMetaTelescope (← inferType (mkAppN (.const ``mlmap.map.Map d.getAppFn.constLevels!) d.getAppArgs))
        let wit := mkAppN (mkAppN (.const ``mlmap.map.Map d.getAppFn.constLevels!) d.getAppArgs) args
        let body0 := (t'.getAppArgs[1]!).beta #[wit]
        if let some q := body0.find? (fun x => x.isAppOfArity ``_root_.Eq 3 && x.appFn!.appArg!.isAppOf ``mlmap.cmp_of) then
          discard <| isDefEq args[0]! q.appArg!
        discard <| isDefEq args[1]! (← mkAppOptM ``balanced_map.balanced_map.Tip #[some d.getAppArgs[0]!, some d.getAppArgs[1]!])
        let body ← mkFreshExprSyntheticOpaqueMVar ((t'.getAppArgs[1]!).beta #[wit])
        g.assign (← mkAppOptM ``Exists.intro #[some d, some t'.getAppArgs[1]!, some wit, some body])
        pure [body.mvarId!]
      else g.constructor
    let mut todo := []
    for h in gs do
      unless ← h.isAssigned do
        if ← h.withContext do isProp (← h.getType) then todo := todo ++ [h]
    -- equations first: they determine the witnesses
    let mut eqs := []; let mut others := []; let mut last := []
    for h in todo do
      let ht ← instantiateMVars (← h.getType)
      if ht.isAppOf ``_root_.Eq && !(ht.find? (·.isConstOf ``mlmap.to_fmap)).isSome then eqs := eqs ++ [h]
      else if (ht.find? (·.isConstOf ``mlmap.to_fmap)).isSome then last := last ++ [h]
      else if ht.isForall then last := last ++ [h]
      else if (ht.find? fun x => x.constName?.any fun c => (c.toString.splitOn "invariant").length > 1 || (c.toString.splitOn "map_ok").length > 1 || (c.toString.splitOn "TotOrd").length > 1).isSome then last := last ++ [h]
      else others := others ++ [h]
    for h in eqs ++ others ++ last do
      unless ← h.isAssigned do solve h (depth + 1)
  else if t'.isAppOf ``LE.le || t'.isAppOf ``Nat.le then
    if let some f := t.find? (·.isAppOfArity ``Fin 1) then
      let n := f.appArg!
      let gs ← g.apply (mkApp (.const ``M22P.dimLe []) n)
      for h in gs do h.assign (← mkDecideProof (← h.getType))
    else g.assign (← mkDecideProof t)
  else
    let some c := t.getAppFn.constName? | throwError "cannot show {t'}"
    let x := t.getAppArgs
    if x.size < 2 then throwError "cannot show {t'}"
    let r ← whnf x[x.size - 2]!
    let g ← if r == x[x.size - 2]! then pure g else g.replaceTargetDefEq (mkAppN t.getAppFn (x.set! (x.size - 2) r))
    let u ← try Meta.unfoldTarget g c catch _ => do
      let ctx ← Meta.Simp.mkContext (simpTheorems := #[← ({} : Meta.SimpTheorems).addDeclToUnfold c])
      let (some u, _) ← Meta.simpTarget g ctx | throwError "closed by simp"
      pure u
    let ut ← instantiateMVars (← u.getType)
    if ut == t then throwError "cannot show {t'}"
    solve u (depth + 1)

/-- value of an expression without variables, with operations -/
partial def evalX (E e : Expr) : StateRefT Aux.CodeProof.Tac.St TacticM (Expr × Expr) := do
  let mut e ← whnfR e
  if let some c := e.getAppFn.constName? then
    if (← inferType e).isConstOf ``ast.exp && !(← isConstructorApp? e).isSome then
      if let some e' ← unfoldDefinition? e then
        let _ := c
        return ← evalX E e'
  let vT := Expr.const ``semanticPrimitives.v []
  let eT := Expr.const ``ast.exp []
  let list (es : Array Expr) : StateRefT Aux.CodeProof.Tac.St TacticM (Expr × Expr × Expr) := do
    let mut ws := mkApp (.const ``List.nil [0]) vT; let mut p := mkApp (.const ``Aux.CodeProof.EvL.nil []) E
    let mut el := mkApp (.const ``List.nil [0]) eT
    for x in es.reverse do
      let (w, q) ← evalX E x
      p := mkAppN (.const ``Aux.CodeProof.EvL.cons []) #[E, x, w, el, ws, q, p]
      el := mkApp3 (.const ``List.cons [0]) eT x el; ws := mkApp3 (.const ``List.cons [0]) vT w ws
    return (el, ws, p)
  match e.getAppFn.constName? with
  | some ``ast.exp.Lit => evalC E e
  | some ``ast.exp.Ident => do
    let (w, k) ← evalC E e
    -- a constant proved before whose relation says what it is
    if let some c := w.getAppFn.constName? then
      if let some f := ((← factsRef.get).getD {})[c]? then
        if let some ci := (← getEnv).find? f then
          if ci.levelParams.isEmpty then
            let t ← whnf ci.type
            if let some (_, a, b) := t.eq? then
              if a == w then
                let h ← mkExpectedTypeHint (.const f []) t
                return (b, ← mkAppM ``M22P.subEv #[k, h])
    return (w, k)
  | some ``ast.exp.Let =>
    let a := e.getAppArgs
    let n := a.size
    let e1 ← whnfR a[n-2]!
    unless e1.isAppOf ``ast.exp.App && a[n-3]!.isAppOfArity ``Option.some 2 do throwError "let {e}"
    let some (_, [x, y]) := e1.appArg!.listLit? | throwError "let {e}"
    unless (e1.appFn!.appArg!.find? (·.isConstOf ``ast.arith.Sub)).isSome && y.isAppOf ``ast.exp.Lit do throwError "let {e}"
    let (_, kx) ← evalX E x
    let j := y.appArg!.appArg!
    let k := a[n-3]!.appArg!
    let prf ← mkAppOptM ``M22P.evSubK #[some E, some x, none, some j, some k, some kx]
    let t ← inferType prf
    unless ← isDefEq t.appFn!.appArg! e do throwError "let shape {e}"
    return (t.appArg!, prf)
  | some ``ast.exp.Con =>
    let some (_, es) := e.appArg!.listLit? | throwError "arguments {e}"
    let (el, ws, p) ← list es.toArray
    let c := e.appFn!.appArg!
    if c.isAppOfArity ``Option.some 2 then
      let i := c.appArg!
      let some (x, k) ← global E true i | throwError "constructor {i} isn't bound"
      let a := x.appFn!.appArg!; let st := x.appArg!
      let w ← mkAppM ``semanticPrimitives.v.Conv #[← mkAppM ``Option.some #[st], ws]
      return (w, mkAppN (.const ``Aux.CodeProof.evCon []) #[E, i, st, el, ws, a, k, p, mkApp2 (.const ``Eq.refl [1]) (.const ``Nat []) a])
    else
      let w ← mkAppM ``semanticPrimitives.v.Conv #[mkApp (.const ``Option.none [0]) (.const ``semanticPrimitives.stamp []), ws]
      return (w, mkAppN (.const ``Aux.CodeProof.evTup []) #[E, el, ws, p])
  | some ``ast.exp.App =>
    let o := e.appFn!.appArg!
    if o.isConstOf ``ast.op.VfromList then
      let some (_, [a]) := e.appArg!.listLit? | throwError "arguments {e}"
      let (wa, ka) ← evalX E a
      let lm ← mkFreshExprMVar (some (← mkAppM ``List #[vT]))
      let h ← mkFreshExprSyntheticOpaqueMVar (← mkEq (← mkAppM ``semanticPrimitives.v_to_list #[wa]) (mkApp2 (.const ``Option.some [0]) (← mkAppM ``List #[vT]) lm))
      let ctx ← Meta.Simp.mkContext (config := {maxSteps := 10000000}) (simpTheorems := #[← (← (← Meta.getSimpTheorems).addDeclToUnfold ``semanticPrimitives.v_to_list).addDeclToUnfold ``semanticPrimitives.list_type_num]) (congrTheorems := ← Meta.getSimpCongrTheorems)
      let (r, _) ← Meta.simp (← mkAppM ``semanticPrimitives.v_to_list #[wa]) ctx (simprocs := #[← Meta.Simp.getSimprocs])
      unless r.expr.isAppOfArity ``Option.some 2 do throwError "v_to_list: {r.expr}"
      unless ← isDefEq lm r.expr.appArg! do throwError "list"
      h.mvarId!.assign (← r.getProof)
      let prf ← mkAppM ``M22P.evVfrom #[ka, h]
      let t ← inferType prf
      return (← instantiateMVars t.appArg!, ← instantiateMVars prf)
    if o.isAppOf ``ast.op.Arith then
      let ar := o.appFn!.appArg!
      if ar.isConstOf ``ast.arith.Add || ar.isConstOf ``ast.arith.Mul then
        let some (_, [a, b]) := e.appArg!.listLit? | throwError "arguments {e}"
        let (wa, ka) ← evalX E a
        let (wb, kb) ← evalX E b
        let lem := if ar.isConstOf ``ast.arith.Add then ``M22P.evAdd else ``M22P.evMul
        let prf ← mkAppM lem #[ka, kb]
        let t ← inferType prf
        return (t.appArg!, prf)
    let some (_, es) := e.appArg!.listLit? | throwError "arguments {e}"
    let (el, ws, p) ← list es.toArray
    let ffiT := mkApp (.const ``ffi.ffi_state []) (.const ``Unit [])
    let storeT ← mkAppM ``List #[← mkAppM ``semanticPrimitives.store_v #[vT]]
    let (w, h) ← withLocalDeclD `r storeT fun r => withLocalDeclD `f ffiT fun f => do
      let app ← mkAppM ``semanticPrimitives.do_app #[← mkAppM ``Prod.mk #[r, f], o, ws]
      let res ← kwhnf app
      unless res.isAppOfArity ``Option.some 2 do throwError "do_app gives {res} for {e}"
      let pr ← kwhnf res.appArg!
      let rv ← kwhnf pr.appArg!
      unless rv.getAppFn.constName? == some ``semanticPrimitives.result.Rval do throwError "do_app raises {rv}"
      let w := rv.appArg!
      let w ← instantiateMVars w
      if w.hasFVar then throwError "value depends on the state: {w}"
      let rhs ← mkAppM ``Option.some #[← mkAppM ``Prod.mk #[← mkAppM ``Prod.mk #[r, f], ← mkAppOptM ``semanticPrimitives.result.Rval #[some vT, some vT, some w]]]
      let h ← mkExpectedTypeHint (← mkEqRefl app) (← mkEq app rhs)
      return (w, ← mkLambdaFVars #[r, f] h)
    let tr := mkApp2 (.const ``Eq.refl [1]) (.const ``Bool []) (.const ``Bool.true [])
    let prf ← mkAppM ``M22P.evApp #[p, h, tr]
    return (w, prf)
  | _ => throwError "the value of {e} isn't known"

/-- prove `∃ x, p x` -/
def proveEx (p : Expr) : TacticM Expr := do
  let some er := p.find? (·.isAppOf ``ml_prog.eval_rel) | throwError "no code"
  let #[_, _, E, e, _, _] := er.getAppArgs | throwError "eval_rel"
  let some nc := p.find? (·.isAppOf ``ml_translator.no_change_refs) | throwError "no_change_refs"
  let P ← lambdaTelescope p fun xs b => do
    let some (a, _) := b.and? | throwError "not a conjunction"
    pure (← mkLambdaFVars xs a).eta
  if (← factsRef.get).isNone then factsRef.set (some (← factTable))
  let facts := (← factsRef.get).get!
  if (← factsRef.get).isNone then factsRef.set (some (← factTable))
  let shape (E e P w nc m k hp : Expr) (direct : Bool) : TacticM Expr := do
    let some bs := p.find? (·.isAppOf ``ml_prog.eval_rel) | throwError "er"
    let st := bs.getAppArgs[1]!
    let R := st.getAppArgs[st.getAppNumArgs - 2]!
    let one := if direct then ``M22P.d1 else ``M22P.ex
    let two := if direct then ``M22P.d2 else ``M22P.ex2
    if R.hasLooseBVars then return mkAppN (.const one []) #[E, e, P, w, p, nc, m, k, hp]
    else return mkAppN (.const two []) #[E, e, P, w, p, nc, R, m, k, hp]
  let hpOf : TacticM Expr := withLocalDeclD `x (.const ``semanticPrimitives.v []) fun x => do
    mkLambdaFVars #[x] (mkApp2 (.const ``Eq.refl [1]) (mkSort 0) (p.beta #[x]))
  let saved ← Tactic.saveState
  let mut why := ""
  let directWhy ← IO.mkRef ""
  let d? ← tryCatchRuntimeEx (do
    let ((w, k), _) ← (evalX E e).run {}
    let m ← mkFreshExprSyntheticOpaqueMVar (P.beta #[w])
    solve m.mvarId! 0
    let m ← instantiateMVars m
    if m.hasExprMVar then throwError "unsolved"
    let k ← instantiateMVars k
    return some (← shape E e P w nc m k (← hpOf) true)) (fun ex => do
      let msg ← (← addMessageContext ex.toMessageData).toString
      saved.restore
      directWhy.set msg
      return none)
  if let some d := d? then return d
  why ← directWhy.get
  try
  let (r, _) ← (do
    let nilL ← mkListLit (← mkAppM ``Prod #[.const ``mlstring.mlstring [], .const ``semanticPrimitives.v []]) []
    let env ← mkAppM ``Aux.CodeProof.EV #[nilL, E]
    let m ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``ml_translator.Eval #[env, e, P])
    ReaderT.run (chk m.mvarId!) {E, T := .const ``Aux.CodeProof.Tbl [], ok := ← mkFreshExprMVar none, facts}
    for g in (← get).left do
      unless ← g.isAssigned do throwError "open goal of chk: {← g.getType}"
    let (w, k) ← evalX E e
    let hp ← withLocalDeclD `x (.const ``semanticPrimitives.v []) fun x => do
      mkLambdaFVars #[x] (mkApp2 (.const ``Eq.refl [1]) (mkSort 0) (p.beta #[x]))
    let part (e : Expr) : TacticM Expr := do
      let e ← instantiateMVars e
      if e.hasExprMVar then throwError "unsolved {e}"
      let nm ← mkAuxDeclName `code
      addDecl (.thmDecl {name := nm, levelParams := [], type := ← instantiateMVars (← inferType e), value := e})
      return .const nm []
    let m ← part m; let k ← part k; let hp ← part hp
    shape E e P w nc m k hp false
      : StateRefT Aux.CodeProof.Tac.St TacticM Expr).run {}
  return r
  catch ex => throwError "direct: {(why.take 450).toString} || chk: {ex.toMessageData}"

def proveOne (n : Name) : TermElabM Unit := do
  let env ← getEnv
  let some v := (env.find? n).bind (·.value?) | throwError "no value {n}"
  let some pick := v.find? (fun e => e.isAppOf ``HOL.Aux.specPick) | throwError "not specPick: {n}"
  let p := pick.appArg!
  let ty := (mkApp p (mkConst n)).headBeta
  let dummy ← mkFreshExprSyntheticOpaqueMVar (.const ``True [])
  let ref ← IO.mkRef (none : Option Expr)
  discard <| Tactic.run dummy.mvarId! do ref.set (some (← proveEx p))
  let some hex := ← ref.get | throwError "no proof"
  let sub := mkApp pick.appFn! p
  let prop ← mkAppM ``Subtype.property #[sub]
  let pf ← instantiateMVars (mkApp prop hex)
  addDecl <| .thmDecl { name := `M22S ++ n, levelParams := [], type := ty, value := pf }
  let some a := ty.and? | throwError "shape"
  let fn := `M22P.fact ++ n.appendAfter "_thm"
  addDecl <| .thmDecl { name := fn, levelParams := [], type := a.1, value := mkApp3 (.const ``And.left []) a.1 a.2 (.const (`M22S ++ n) []) }
  factsRef.modify (·.map (·.insert n fn))

/-- `value_prove x_v` proves the value of `x_v`. A value that can't be proved is an error; one that is proved already is skipped -/
syntax "value_prove " ident : command
elab_rules : command
  | `(value_prove $x) => do
    let n ← liftTermElabM <| realizeGlobalConstNoOverloadWithInfo x
    if (← getEnv).contains (`M22S ++ n) then return
    liftTermElabM (proveOne n)
    unless (← getEnv).contains (`M22S ++ n) do throwError "value_prove: no theorem for {n}"
theorem nilP : ∀ e ∈ ([] : List exp), M22V.Pure e := by simp
theorem consP {a : exp} {l : List exp} (h : M22V.Pure a) (t : ∀ e ∈ l, M22V.Pure e) : ∀ e ∈ a :: l, M22V.Pure e :=
  List.forall_mem_cons.2 ⟨h, t⟩

theorem purePtr {e : exp} (h : M22V.Pure e) : evaluateProps.no_ptr_eq e := by
  have ev : ∀ l : List exp, (∀ e ∈ l, evaluateProps.no_ptr_eq e) → HOL.EVERY evaluateProps.no_ptr_eq l := by
    intro l; induction l <;> simp_all [HOL.EVERY]
  induction h <;> simp_all [evaluateProps.no_ptr_eq]

partial def pureOf (e : Expr) : MetaM Expr := do
  let e ← whnf e
  let list (l : Expr) : MetaM Expr := do
    let some (_, es) := (← whnfR l).listLit? | throwError "list {l}"
    let mut p := Expr.const ``M22P.nilP []
    for a in es.reverse do p ← mkAppM ``M22P.consP #[← pureOf a, p]
    return p
  match e.getAppFn.constName? with
  | some ``ast.exp.Lit => mkAppM ``M22V.Pure.lit #[e.appArg!]
  | some ``ast.exp.Ident => mkAppM ``M22V.Pure.ident #[e.appArg!]
  | some ``ast.exp.Con => mkAppM ``M22V.Pure.con #[e.appFn!.appArg!, e.appArg!, ← list e.appArg!]
  | _ => throwError "not pure {e}"

/-- take apart the hypotheses of a relation with a given HOL value: afterwards the CakeML value is known -/
partial def det (g : MVarId) (fuel : Nat) : MetaM Unit := g.withContext do
  if fuel = 0 then throwError "det: fuel"
  Core.checkSystem "det"
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let t0 ← instantiateMVars d.type
    unless ← isProp t0 do continue
    let t ← whnf t0
    if t.isAppOf ``_root_.And || t.isAppOf ``_root_.Exists then
      let g ← g.replaceLocalDeclDefEq d.fvarId t
      let #[s] ← g.cases d.fvarId | throwError "cases"
      return ← det s.mvarId (fuel - 1)
    if let some (_, a, b) := t.eq? then
      if (a.isFVar && !(b.hasAnyFVar (· == a.fvarId!))) || (b.isFVar && !(a.hasAnyFVar (· == b.fvarId!))) then
        let g ← g.replaceLocalDeclDefEq d.fvarId t
        let g ← subst g d.fvarId
        return ← det g (fuel - 1)
  let some (_, _, w) := (← instantiateMVars (← g.getType)).eq? | throwError "det: goal"
  g.assign (← mkEqRefl w)

elab "value_decl" : tactic => do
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
    -- v = w from the relation
    let q ← withLocalDeclD `x (.const ``semanticPrimitives.v []) fun x => do
      let some sx ← unfoldDefinition? (mkApp spec x) | throwError "spec"
      let (sx', eqx) ← known sx.headBeta
      withLocalDeclD `h sx' fun h => do
        let goal ← mkFreshExprSyntheticOpaqueMVar (← mkEq x w)
        det goal.mvarId! 100000
        let f ← mkLambdaFVars #[h] goal
        withLocalDeclD `h0 (mkApp spec x) fun h0 => do
          mkLambdaFVars #[x, h0] (mkApp f (← mkEqMP eqx (← mkExpectedTypeHint h0 sx.headBeta)))
    eqm.mvarId!.assign (mkApp2 q v hv)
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
