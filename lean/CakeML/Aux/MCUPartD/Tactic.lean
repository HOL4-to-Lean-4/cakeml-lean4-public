/-
  Auxiliary (part D): a syntax directed evaluator for translation certificates.
  `mcx [h, ..]` proves `Eval env e P` for an expression without control flow; the certificate of the value
  `Ns.f_v` is found by its name `c_Ns_f_v`, other facts about function values are given as hints.
  `mcf [h, ..]` follows matches, conditionals and lets and leaves the equations between results.
-/
import CakeML.Aux.M7PartE.Cert
import CakeML.Translator.StdPrelude

noncomputable section
open Classical
namespace Aux.MCUPartD
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog std_prelude
open ml_translator hiding Eq And
open Aux.M7PartE
variable {α β γ : Type} {env : sem_env v} {a b c : exp} {A : α → v → Prop} {B : β → v → Prop}

/-! constructors: the rule for the constructor `C` has the name `con_C` -/

theorem con_None (h : getName env.c (Short (mlit "None")) = some (0, TypeStamp (mlit "None") 2 0)) :
    Eval env (ast.Con (some (Short (mlit "None"))) []) (OPTION_TYPE A none) := con0 h rfl

theorem con_Some {x : α} (h : getName env.c (Short (mlit "Some")) = some (1, TypeStamp (mlit "Some") 2 1))
    (ha : Eval env a (A x)) : Eval env (ast.Con (some (Short (mlit "Some"))) [a]) (OPTION_TYPE A (some x)) :=
  con1 h ha fun u hu => ⟨u, rfl, hu⟩

theorem con_Less (h : getName env.c (Short (mlit "Less")) = some (0, TypeStamp (mlit "Less") 3 0)) :
    Eval env (ast.Con (some (Short (mlit "Less"))) []) (ORDERING_TYPE .LESS) := con0 h rfl
theorem con_Equal (h : getName env.c (Short (mlit "Equal")) = some (0, TypeStamp (mlit "Equal") 3 1)) :
    Eval env (ast.Con (some (Short (mlit "Equal"))) []) (ORDERING_TYPE .EQUAL) := con0 h rfl
theorem con_Greater (h : getName env.c (Short (mlit "Greater")) = some (0, TypeStamp (mlit "Greater") 3 2)) :
    Eval env (ast.Con (some (Short (mlit "Greater"))) []) (ORDERING_TYPE .GREATER) := con0 h rfl

theorem con_nil (h : getName env.c (Short (mlit "[]")) = some (0,TypeStamp (mlit "[]") 1 0)) :
    Eval env (ast.Con (some (Short (mlit "[]"))) []) (LIST_TYPE A []) := con0 h rfl
theorem con_cons {x : α} {xs : List α}
    (h : getName env.c (Short (mlit "::")) = some (2,TypeStamp (mlit "::") 1 1))
    (ha : Eval env a (A x)) (hb : Eval env b (LIST_TYPE A xs)) :
    Eval env (ast.Con (some (Short (mlit "::"))) [a,b]) (LIST_TYPE A (x :: xs)) := consE h ha hb

theorem ord_eqtype : EqualityType ORDERING_TYPE := by
  apply EqualityType_from_ONTO (fun n => if n = 0 then .LESS else if n = 1 then .EQUAL else .GREATER) 3
    _ _ [mlit "Less", mlit "Equal", mlit "Greater"] 3 rfl (by exact nodup_ok _ rfl)
  intro o
  cases o
  · exact ⟨0, rfl, by decide⟩
  · exact ⟨1, rfl, by decide⟩
  · exact ⟨2, rfl, by decide⟩

theorem eqE {x y : α} (ha : Eval env a (A x)) (hb : Eval env b (A y)) (h : EqualityType A) :
    Eval env (ast.App ast.Equality [a, b]) (BOOL (x = y)) := Eval_Equality _ _ _ A x y ⟨ha, hb⟩ h

theorem numSubE {m n k : Nat} (h : Eval env a (NUM m)) (g : Eval env b (NUM n)) (e : m - n = k) (hn : n ≤ m) :
    Eval env (ast.App (ast.Arith ast.Sub ast.IntT) [a,b]) (NUM k) := e ▸ numSub hn h g

/-! inversion of values:the rule for the relation `T` has the name `inv_T` -/

theorem inv_OPTION_TYPE {x : Option α} {w : v} (h : OPTION_TYPE A x w) :
    (x = none ∧ w = Conv (some (TypeStamp (mlit "None") 2 0)) []) ∨
    ∃ y u, x = some y ∧ w = Conv (some (TypeStamp (mlit "Some") 2 1)) [u] ∧ A y u := by
  cases x with
  | none => exact .inl ⟨rfl, h⟩
  | some y => obtain ⟨u, h1, h2⟩ := h; exact .inr ⟨y, u, rfl, h1, h2⟩

theorem inv_LIST_TYPE {x : List α} {w : v} (h : LIST_TYPE A x w) :
    (x = [] ∧ w = Conv (some (TypeStamp (mlit "[]") 1 0)) []) ∨
    ∃ y ys u z, x = y :: ys ∧ w = Conv (some (TypeStamp (mlit "::") 1 1)) [u, z] ∧ A y u ∧ LIST_TYPE A ys z := by
  cases x with
  | nil => exact .inl ⟨rfl, h⟩
  | cons y ys => obtain ⟨u, z, h1, h2, h3⟩ := h; exact .inr ⟨y, ys, u, z, rfl, h1, h2, h3⟩

theorem inv_ORDERING_TYPE {x : ordering} {w : v} (h : ORDERING_TYPE x w) :
    (x = .LESS ∧ w = Conv (some (TypeStamp (mlit "Less") 3 0)) []) ∨
    (x = .EQUAL ∧ w = Conv (some (TypeStamp (mlit "Equal") 3 1)) []) ∨
    (x = .GREATER ∧ w = Conv (some (TypeStamp (mlit "Greater") 3 2)) []) := by
  cases x
  · exact .inl ⟨rfl, h⟩
  · exact .inr (.inl ⟨rfl, h⟩)
  · exact .inr (.inr ⟨rfl, h⟩)

theorem inv_PAIR_TYPE {x : α × β} {w : v} (h : PAIR_TYPE A B x w) :
    ∃ u z, w = Conv none [u, z] ∧ A x.1 u ∧ B x.2 z := h

theorem inv_UNIT_TYPE {x : Unit} {w : v} (h : UNIT_TYPE x w) : w = Conv none [] := h

/-! from certificates for fixed arguments to arrows: evaluation is deterministic -/

theorem ap_all {ι : Type} [Nonempty ι] {P : v → Prop} {Q : ι → v → Prop} {u : v} (h : ∀ i, Ap P (Q i) u) :
    Ap P (fun w => ∀ i, Q i w) u := by
  intro w hw rs po
  obtain ⟨e, a, m, p, z, h1, h2, -⟩ := h (Classical.choice inferInstance) w hw rs po
  refine ⟨e, a, m, p, z, h1, h2, fun i => ?_⟩
  obtain ⟨e', a', m', p', z', g1, g2, g3⟩ := h i w hw rs po
  rw [h1] at g1
  cases g1
  rw [(eval_rel_11 _ _ _ _ _ _ _ ⟨h2, g2⟩).2]
  exact g3

section Arrows
variable {δ ε ζ η : Type} [Nonempty β] [Nonempty γ] [Nonempty δ] [Nonempty ε] [Nonempty ζ]
  {C : γ → v → Prop} {D : δ → v → Prop} {E : ε → v → Prop} {F : ζ → v → Prop} {G : η → v → Prop} {u : v}
omit [Nonempty γ] [Nonempty δ] [Nonempty ε] [Nonempty ζ] in
theorem arrow2 {f : α → β → γ} (h : ∀ x y, Ap (A x) (Ap (B y) (C (f x y))) u) : Arrow A (Arrow B C) f u :=
  fun x => ap_all (h x)
omit [Nonempty δ] [Nonempty ε] [Nonempty ζ] in
theorem arrow3 {f : α → β → γ → δ} (h : ∀ x y z, Ap (A x) (Ap (B y) (Ap (C z) (D (f x y z)))) u) :
    Arrow A (Arrow B (Arrow C D)) f u :=
  fun x => ap_mono (ap_all fun i : β × γ => h x i.1 i.2) fun _ hw => arrow2 fun y z => hw (y, z)
omit [Nonempty ε] [Nonempty ζ] in
theorem arrow4 {f : α → β → γ → δ → ε}
    (h : ∀ x y z t, Ap (A x) (Ap (B y) (Ap (C z) (Ap (D t) (E (f x y z t))))) u) :
    Arrow A (Arrow B (Arrow C (Arrow D E))) f u :=
  fun x => ap_mono (ap_all fun i : β × γ × δ => h x i.1 i.2.1 i.2.2) fun _ hw => arrow3 fun y z t => hw (y, z, t)
omit [Nonempty ζ] in
theorem arrow5 {f : α → β → γ → δ → ε → ζ}
    (h : ∀ x y z t s, Ap (A x) (Ap (B y) (Ap (C z) (Ap (D t) (Ap (E s) (F (f x y z t s)))))) u) :
    Arrow A (Arrow B (Arrow C (Arrow D (Arrow E F)))) f u :=
  fun x => ap_mono (ap_all fun i : β × γ × δ × ε => h x i.1 i.2.1 i.2.2.1 i.2.2.2) fun _ hw =>
    arrow4 fun y z t s => hw (y, z, t, s)
theorem arrow6 {f : α → β → γ → δ → ε → ζ → η}
    (h : ∀ x y z t s r, Ap (A x) (Ap (B y) (Ap (C z) (Ap (D t) (Ap (E s) (Ap (F r) (G (f x y z t s r))))))) u) :
    Arrow A (Arrow B (Arrow C (Arrow D (Arrow E (Arrow F G))))) f u :=
  fun x => ap_mono (ap_all fun i : β × γ × δ × ε × ζ => h x i.1 i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2) fun _ hw =>
    arrow5 fun y z t s r => hw (y, z, t, s, r)
end Arrows

/-! arrows for given arguments -/
theorem eqArr1 {f : α → β} {x : α} {u : v} (h : Ap (A x) (B (f x)) u) :
    Arrow (ml_translator.Eq A x) B f u := by
  rintro x' w ⟨rfl, hx⟩
  exact h w hx

theorem eqArr2 {C : γ → v → Prop} {f : α → β → γ} {x : α} {y : β} {u : v}
    (h : Ap (A x) (Ap (B y) (C (f x y))) u) :
    Arrow (ml_translator.Eq A x) (Arrow (ml_translator.Eq B y) C) f u := by
  rintro x' w ⟨rfl, hx⟩
  refine ap_mono h (fun w hw => ?_) w hx
  exact eqArr1 hw

theorem eqArr3 {δ : Type} {C : γ → v → Prop} {D : δ → v → Prop} {f : α → β → γ → δ} {x : α} {y : β} {z : γ} {u : v}
    (h : Ap (A x) (Ap (B y) (Ap (C z) (D (f x y z)))) u) :
    Arrow (ml_translator.Eq A x) (Arrow (ml_translator.Eq B y) (Arrow (ml_translator.Eq C z) D)) f u := by
  rintro x' w ⟨rfl, hx⟩
  refine ap_mono h (fun w hw => ?_) w hx
  exact eqArr2 hw

theorem eqArr4 {δ ε : Type} {C : γ → v → Prop} {D : δ → v → Prop} {E : ε → v → Prop} {f : α → β → γ → δ → ε}
    {x : α} {y : β} {z : γ} {t : δ} {u : v} (h : Ap (A x) (Ap (B y) (Ap (C z) (Ap (D t) (E (f x y z t))))) u) :
    Arrow (ml_translator.Eq A x) (Arrow (ml_translator.Eq B y) (Arrow (ml_translator.Eq C z)
      (Arrow (ml_translator.Eq D t) E))) f u := by
  rintro x' w ⟨rfl, hx⟩
  refine ap_mono h (fun w hw => ?_) w hx
  exact eqArr3 hw

theorem eqArr5 {δ ε ζ : Type} {C : γ → v → Prop} {D : δ → v → Prop} {E : ε → v → Prop} {F : ζ → v → Prop}
    {f : α → β → γ → δ → ε → ζ} {x : α} {y : β} {z : γ} {t : δ} {s : ε} {u : v}
    (h : Ap (A x) (Ap (B y) (Ap (C z) (Ap (D t) (Ap (E s) (F (f x y z t s)))))) u) :
    Arrow (ml_translator.Eq A x) (Arrow (ml_translator.Eq B y) (Arrow (ml_translator.Eq C z)
      (Arrow (ml_translator.Eq D t) (Arrow (ml_translator.Eq E s) F)))) f u := by
  rintro x' w ⟨rfl, hx⟩
  refine ap_mono h (fun w hw => ?_) w hx
  exact eqArr4 hw

theorem eqArr6 {δ ε ζ η : Type} {C : γ → v → Prop} {D : δ → v → Prop} {E : ε → v → Prop} {F : ζ → v → Prop}
    {G : η → v → Prop} {f : α → β → γ → δ → ε → ζ → η} {x : α} {y : β} {z : γ} {t : δ} {s : ε} {r : ζ} {u : v}
    (h : Ap (A x) (Ap (B y) (Ap (C z) (Ap (D t) (Ap (E s) (Ap (F r) (G (f x y z t s r))))))) u) :
    Arrow (ml_translator.Eq A x) (Arrow (ml_translator.Eq B y) (Arrow (ml_translator.Eq C z)
      (Arrow (ml_translator.Eq D t) (Arrow (ml_translator.Eq E s) (Arrow (ml_translator.Eq F r) G))))) f u := by
  rintro x' w ⟨rfl, hx⟩
  refine ap_mono h (fun w hw => ?_) w hx
  exact eqArr5 hw

end Aux.MCUPartD
end

/-! the tactics -/

namespace Aux.MCUPartD
open Aux.M7PartE
open Lean Elab Tactic Meta

/-- the last component of the head constant -/
def headName (e : Expr) : String :=
  match e.getAppFn.constName? with
  | some (.str _ s) => s
  | _ => ""

/-- the constructor name in `some (Short (mlit "C"))` or `some (Long _ (Short (mlit "C")))` -/
def conName (e : Expr) : MetaM String := do
  let n := e.appArg!
  let s := if headName n == "Long" then n.appArg!.appArg! else n.appArg!
  match s with
  | .app _ (.lit (.strVal s)) => return s
  | _ => throwError "mcx: not a constructor name {e}"

/-- hypotheses about the value `w` -/
def factsOf (w : Expr) : MetaM (Array FVarId) := do
  let mut r := #[]
  for d in ← getLCtx do
    unless d.isImplementationDetail do
      let t ← instantiateMVars d.type
      if t.isApp && t.appArg! == w then r := r.push d.fvarId
  return r.reverse

/-- the parts `env`, `e`, `P` of a goal `Eval env e P` (or `EvalM ro env st e P H`) -/
def goalParts : TacticM (Expr × Expr × Expr) := withMainContext do
  let t := (← instantiateMVars (← (← getMainGoal).getType)).consumeMData
  let args := t.getAppArgs
  unless t.getAppFn.isConstOf ``ml_translator.Eval && args.size == 3 do throwError "mcx: not Eval: {t}"
  return (args[0]!, ← whnf args[1]!, args[2]!)

/-- the value of a name in the environment -/
def valueOf (env n : Expr) : MetaM Expr := do
  let vs ← mkAppM ``semanticPrimitives.sem_env.v #[env]
  let r ← whnf (← mkAppM ``Aux.M7PartE.getName #[vs, n])
  unless r.isAppOfArity ``Option.some 2 do throwError "mcx: unbound name {n}"
  instantiateMVars r.appArg!

syntax "mcx" "[" term,* "]" : tactic
syntax "mcf" "[" term,* "]" : tactic
/-- side conditions -/
syntax "mcx_side" : tactic
macro_rules | `(tactic| mcx_side) => `(tactic| first | assumption | omega | skip)

/-- a premise of an operator rule: an expression or a side condition -/
elab "mcx_arg" "[" hs:term,* "]" : tactic => withMainContext do
  if (← instantiateMVars (← (← getMainGoal).getType)).getAppFn.isConstOf ``ml_translator.Eval then
    evalTactic (← `(tactic| mcx [$hs,*]))
  else evalTactic (← `(tactic| mcx_side))

/-- the hypotheses of an impossible branch -/
macro "mcx_absurd" : tactic => `(tactic| (exfalso; first
  | contradiction
  | exact absurd rfl (by assumption)
  | exact Nat.succ_ne_zero _ (by assumption)
  | omega))

/-- use the fact `h` for a function value -/
macro "mcx_fact" h:term : tactic => `(tactic| first
  | exact $h | cert_exact $h | cert_exact (arr1 $h :) | cert_exact (arr2 $h :) | cert_exact (arr3 $h :)
  | cert_exact (arr4 $h :) | cert_exact (arr5 $h :) | cert_exact (arr6 $h :))

def certName (n : Name) : Name :=
  `Aux.MCUPartD ++ Name.mkSimple ("c_" ++ "_".intercalate (n.components.map toString))

/-- a variable; the goal `P w` that remains is proved by a certificate, a hypothesis or a hint -/
elab "mcx_var" "[" hs:term,* "]" : tactic => withMainContext do withoutRecover do
  let (env, e, _) ← goalParts
  let w ← valueOf env e.appArg!
  evalTactic (← `(tactic| apply Aux.M7PartE.varE rfl))
  let g ← getMainGoal
  let s ← saveState
  if let some n := w.constName? then
    let c := certName n
    if (← getEnv).contains c then
      try
        evalTactic (← `(tactic| mcx_fact $(mkIdent c)))
        return
      catch _ => restoreState s; setGoals [g]
  for h in ← factsOf w do
    let h ← Term.exprToSyntax (mkFVar h)
    try
      evalTactic (← `(tactic| mcx_fact $h))
      return
    catch _ => restoreState s; setGoals [g]
  for h in hs.getElems do
    try
      evalTactic (← `(tactic| mcx_fact $h))
      return
    catch _ => restoreState s; setGoals [g]
  throwError "mcx: nothing is known about the variable {e.appArg!}{indentD (mkMVar g)}"

/-- an application whose function variable is explained by the fact `c` -/
syntax "mcx_app" "(" term ")" "[" term,* "]" : tactic
elab_rules : tactic
  | `(tactic| mcx_app ($c) [$hs,*]) => withMainContext do withoutRecover do
    let (_, e, _) ← goalParts
    if headName e == "Ident" then
      evalTactic (← `(tactic| (apply Aux.M7PartE.varE rfl; cert_exact $c)))
    else
      evalTactic (← `(tactic| (apply Aux.M7PartE.apE; (focus mcx_app ($c) [$hs,*]); mcx [$hs,*])))

/-- the variable at the head of an application -/
def appHead : Nat → Nat → Expr → MetaM (Option (Expr × Nat))
  | 0, _, _ => return none
  | n + 1, k, e => do
    let e ← whnf e
    if headName e == "Ident" then return some (e, k)
    if headName e == "App" && headName (← whnf e.appFn!.appArg!) == "Opapp" then
      let some (_, cs) := e.appArg!.listLit? | return none
      match cs with
      | f :: _ => appHead n (k + 1) f
      | [] => return none
    else return none

/-- the forms in which the fact `c` can explain an application to `n` arguments -/
def factForms (w : Expr) (c : TSyntax `term) (n : Nat) : TacticM (Array (TSyntax `term)) := do
  let s ← saveState
  let t ← try
      let e ← withoutRecover (elabTerm c none true)
      whnfR (← instantiateMVars (← inferType e))
    catch _ => pure (mkConst ``True)
  restoreState s
  if t.isForall then return #[]
  if t.isApp then
    -- facts about other named values
    if let some m := t.appArg!.constName? then
      if w.constName? != some m then return #[]
  if t.getAppFn.isConstOf ``ml_translator.Arrow then
    let r := mkIdent (`Aux.M7PartE ++ Name.mkSimple s!"arr{n}")
    return #[← `(($r $c :)), ← `($r $c)]
  else return #[c]

/-- an application; all known facts about the function are tried until the arguments fit -/
elab "mcx_call" "[" hs:term,* "]" : tactic => withMainContext do
  let (env, e, _) ← goalParts
  let some (f, n) ← appHead 20 0 e | throwError "mcx: the function of {e}"
  let w ← valueOf env f.appArg!
  let g ← getMainGoal
  let s ← saveState
  let mut cs : Array (TSyntax `term) := #[]
  if let some n := w.constName? then
    if (← getEnv).contains (certName n) then cs := cs.push ⟨(mkIdent (certName n)).raw⟩
  for h in ← factsOf w do cs := cs.push (← Term.exprToSyntax (mkFVar h))
  cs := cs ++ hs.getElems
  let mut fs := #[]
  for c in cs do fs := fs ++ (← factForms w c n)
  let mut err : MessageData := m!"no facts"
  for c in fs do
    try
      evalTactic (← `(tactic| mcx_app ($c) [$hs,*]))
      return
    catch x => err := x.toMessageData; restoreState s; setGoals [g]
  throwError "mcx: application of {f.appArg!}{indentD (mkMVar g)}\nlast error: {err}"

elab_rules : tactic
  | `(tactic| mcx [$hs,*]) => withMainContext do
    let (_, e, _) ← goalParts
    match headName e with
    | "Ident" => evalTactic (← `(tactic| mcx_var [$hs,*]))
    | "Lit" => evalTactic (← `(tactic| first
        | exact litNum _ (by decide) | exact strE _ | exact intE _ | exact charE _))
    | "Con" =>
      let o := e.appFn!.appArg!
      let some (_, cs) := e.appArg!.listLit? | throwError "mcx: constructor {e}"
      if headName o == "none" then
        if cs.isEmpty then evalTactic (← `(tactic| exact unitE))
        else evalTactic (← `(tactic| (apply pairE <;> mcx [$hs,*])))
      else
        let s ← conName o
        let s := if s == "[]" then "nil" else if s == "::" then "cons" else s
        let r := mkIdent (`Aux.MCUPartD ++ Name.mkSimple ("con_" ++ s))
        if cs.isEmpty then evalTactic (← `(tactic| exact $r rfl))
        else evalTactic (← `(tactic| (apply $r rfl <;> mcx [$hs,*])))
    | "Fun" => evalTactic (← `(tactic| (refine funA fun x u hu => ?_; mcf [$hs,*]; all_goals try rfl)))
    | "Log" =>
      match headName e.appFn!.appFn!.appArg! with
      | "Andalso" => evalTactic (← `(tactic| (apply andE <;> mcx [$hs,*])))
      | _ => evalTactic (← `(tactic| (apply orE <;> mcx [$hs,*])))
    | "If" => evalTactic (← `(tactic| (apply ifT <;> mcx [$hs,*])))
    | "App" =>
      let o ← whnf e.appFn!.appArg!
      match headName o with
      | "Opapp" => evalTactic (← `(tactic| mcx_call [$hs,*]))
      | "Equality" =>
        evalTactic (← `(tactic| (apply eqE; (focus mcx [$hs,*]); (focus mcx [$hs,*]); first | assumption | exact ord_eqtype)))
      | "Arith" =>
        match headName (← whnf o.appFn!.appArg!) with
        | "Add" => evalTactic (← `(tactic| (apply numAdd <;> mcx [$hs,*])))
        | "Mul" => evalTactic (← `(tactic| (apply numMul <;> mcx [$hs,*])))
        | "Sub" => evalTactic (← `(tactic|
            (apply numSubE; (focus mcx [$hs,*]); (focus mcx [$hs,*]); (focus (first | exact rfl | omega)); mcx_side)))
        | "Not" => evalTactic (← `(tactic| (apply notE <;> mcx [$hs,*])))
        | s => throwError "mcx: arithmetic {s}"
      | "Test" =>
        let t ← whnf o.appFn!.appArg!
        let s ← if headName t == "Compare" then (do pure (headName (← whnf t.appArg!))) else pure "Equal"
        let r := match s with
          | "Lt" => ``numLt | "Leq" => ``numLe | "Gt" => ``numGt | "Geq" => ``numGe | _ => ``numEq
        let g ← getMainGoal
        let st ← saveState
        try evalTactic (← `(tactic| first | exact trueE | exact falseE))
        catch _ =>
          restoreState st
          setGoals [g]
          evalTactic (← `(tactic| (apply $(mkIdent r) <;> mcx [$hs,*])))
      | "ListAppend" => evalTactic (← `(tactic| (apply appendE <;> mcx [$hs,*])))
      | s =>
        let r := mkIdent (`Aux.MCUPartD ++ Name.mkSimple ("op_" ++ s))
        evalTactic (← `(tactic| (apply $r <;> mcx_arg [$hs,*])))
    | s => throwError "mcx: expression {s}"

/-- the certificate of the value of the goal, up to the form of its preconditions -/
elab "mcd_saved" : tactic => do
  evalTactic (← `(tactic| intros))
  withMainContext do
    let t := (← instantiateMVars (← (← getMainGoal).getType)).consumeMData
    let some n := t.appArg!.constName? | throwError "mcd_saved: {t}"
    let c := mkIdent (certName n)
    evalTactic (← `(tactic| first
      | exact $c
      | exact $c (by assumption)
      | exact eqArr1 $c | exact eqArr2 $c | exact eqArr3 $c | exact eqArr4 $c | exact eqArr5 $c | exact eqArr6 $c
      | exact eqArr1 ($c (by assumption)) | exact eqArr2 ($c (by assumption)) | exact eqArr3 ($c (by assumption))
      | exact eqArr4 ($c (by assumption)) | exact eqArr5 ($c (by assumption)) | exact eqArr6 ($c (by assumption))
      | exact fun _ => $c | exact arrow2 fun _ _ => $c | exact arrow3 fun _ _ _ => $c
      | exact arrow4 fun _ _ _ _ => $c | exact arrow5 fun _ _ _ _ _ => $c | exact arrow6 fun _ _ _ _ _ _ => $c))

/-- take the value `w` apart using the fact `h : T x w` -/
def invert (h : FVarId) : TacticM Unit := withMainContext do
  let t ← instantiateMVars (← h.getType)
  let r := `Aux.MCUPartD ++ Name.mkSimple ("inv_" ++ headName t)
  unless (← getEnv).contains r do throwError "mcf: no inversion for {t}"
  let hs ← Term.exprToSyntax (mkFVar h)
  let r := mkIdent r
  match headName t with
  | "OPTION_TYPE" => evalTactic (← `(tactic|
      (have h0 := $hs
       rcases $r $hs with ⟨hx, hw⟩ | ⟨y1, u1, hx, hw, h1⟩ <;> subst hw <;>
         first | subst hx | cases hx | (rw [hx] at h0))))
  | "ORDERING_TYPE" => evalTactic (← `(tactic|
      (have h0 := $hs
       rcases $r $hs with ⟨hx, hw⟩ | ⟨hx, hw⟩ | ⟨hx, hw⟩ <;> subst hw <;>
         first | subst hx | cases hx | (rw [hx] at h0))))
  | "LIST_TYPE" => evalTactic (← `(tactic|
      (have h0 := $hs
       rcases $r $hs with ⟨hx, hw⟩ | ⟨y1, y2, u1, u2, hx, hw, h1, h2⟩ <;> subst hw <;>
         first | subst hx | cases hx | (rw [hx] at h0))))
  | "BALANCED_MAP_TYPE" => evalTactic (← `(tactic|
      (have h0 := $hs
       rcases $r $hs with ⟨hx, hw⟩ | ⟨y1, y2, y3, y4, y5, u1, u2, u3, u4, u5, hx, hw, h1, h2, h3, h4, h5⟩ <;>
         subst hw <;> first | subst hx | cases hx | (rw [hx] at h0))))
  | "UNIT_TYPE" => evalTactic (← `(tactic| (have hw := $r $hs; subst hw)))
  | _ => evalTactic (← `(tactic|
      (have h0 := $hs
       obtain ⟨u1, u2, hw, h1, h2⟩ := $r $hs
       subst hw
       try dsimp only at h1 h2)))

elab "mcf_invert" h:ident : tactic => withMainContext do invert (← getFVarId h)

elab_rules : tactic
  | `(tactic| mcf [$hs,*]) => withMainContext do
    let (env, e, P) ← goalParts
    match headName e with
    | "Mat" =>
      let s ← whnf e.appFn!.appArg!
      if headName s == "Ident" then
        let w ← valueOf env s.appArg!
        if w.isFVar then
          let some h := (← factsOf w)[0]? | throwError "mcf: nothing is known about {s}"
          invert h
          evalTactic (← `(tactic| all_goals mcf [$hs,*]))
        else
          evalTactic (← `(tactic| (refine matV rfl rfl ?_; mcf [$hs,*])))
      else
        evalTactic (← `(tactic| (apply matE; (focus mcx [$hs,*]))))
        let (fvs, g) ← (← getMainGoal).introNP 2
        replaceMainGoal [g]
        invert fvs[1]!
        evalTactic (← `(tactic| all_goals (refine ⟨_, _, rfl, ?_⟩; mcf [$hs,*])))
    | "If" =>
      evalTactic (← `(tactic| (apply ifE; (focus mcx [$hs,*])
                               all_goals (intro hcond; first | mcx_absurd | mcf [$hs,*]))))
    | "Let" =>
      -- a bound expression with control flow is left to the user
      if headName (← whnf e.appFn!.appArg!) == "Mat" then return
      evalTactic (← `(tactic| (apply letE; (focus mcx [$hs,*]); intro wlet hlet; mcf [$hs,*])))
    | "Fun" =>
      if P.isAppOf ``Aux.M7PartE.Ap then
        evalTactic (← `(tactic| (refine funE fun warg harg => ?_; mcf [$hs,*])))
      else evalTactic (← `(tactic| mcx [$hs,*]))
    | "App" =>
      -- `(case x of p => fn y => ..) a`
      let some (_, cs) := e.appArg!.listLit? | throwError "mcf: {e}"
      if cs.length == 2 && headName (← whnf cs.head!) == "Mat" then
        evalTactic (← `(tactic| (apply apE; rotate_left 1; (focus mcx [$hs,*]); mcf [$hs,*])))
      else
        evalTactic (← `(tactic| (apply congrE; (focus mcx [$hs,*]); all_goals try with_reducible rfl)))
    | _ => evalTactic (← `(tactic| (apply congrE; (focus mcx [$hs,*]); all_goals try with_reducible rfl)))

end Aux.MCUPartD
