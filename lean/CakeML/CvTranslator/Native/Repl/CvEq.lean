import Lean
import CakeML.CvTranslator.Generated.CvLess
import CakeML.CvTranslator.Native.Hand
import CakeML.CvTranslator.NativeEval
open Lean Meta Elab Tactic
namespace CvNative.ReplRun
theorem ispair_p (a b : HOL.cv) : HOL.cv_ispair (.Pair a b) = .Num 1 := rfl
theorem ispair_n (n : Nat) : HOL.cv_ispair (.Num n) = .Num 0 := rfl
theorem fst_p (a b : HOL.cv) : HOL.cv_fst (.Pair a b) = a := rfl
theorem fst_n (n : Nat) : HOL.cv_fst (.Num n) = .Num 0 := rfl
theorem snd_p (a b : HOL.cv) : HOL.cv_snd (.Pair a b) = b := rfl
theorem snd_n (n : Nat) : HOL.cv_snd (.Num n) = .Num 0 := rfl

theorem if_ite (p : Prop) [Decidable p] (a b : HOL.cv) : HOL.cv_if (.Num (if p then 1 else 0)) a b = if p then a else b := by
  by_cases h : p <;> simp [h, if_one, if_num0]
theorem if_ite' (p : Prop) [Decidable p] (a b : HOL.cv) : HOL.cv_if (if p then .Num 1 else .Num 0) a b = if p then a else b := by
  by_cases h : p <;> simp [h, if_one, if_num0]
theorem c2b_ite (p : Prop) [Decidable p] : HOL.c2b (.Num (if p then 1 else 0)) = p := by
  by_cases h : p <;> simp [h, HOL.c2b]
theorem lt_nn (a b : Nat) : HOL.cv_lt (.Num a) (.Num b) = .Num (if a < b then 1 else 0) := rfl
theorem lt_np (a : Nat) (x y : HOL.cv) : HOL.cv_lt (.Num a) (.Pair x y) = .Num 0 := rfl
theorem and_cond (p q : Prop) {_ : Decidable p} {_ : Decidable q} {_ : Decidable (HOL.c2b (.Num (if p then 1 else 0)) ∧ q)} (x y : HOL.cv) :
    (if HOL.c2b (.Num (if p then 1 else 0)) ∧ q then x else y) = HOL.cv_if (if p then if q then .Num 1 else .Num 0 else .Num 0) x y := by
  by_cases h : p <;> by_cases h' : q <;> simp [h, h', HOL.c2b, if_one, if_num0]
theorem sub_nn (a b : Nat) : HOL.cv_sub (.Num a) (.Num b) = .Num (a - b) := rfl

open Lean Meta Elab Tactic in
/-- unfolds the loop function of a tail-recursive definition, which is private in its module -/
elab "delta_run " f:ident : tactic => do
  let n ← realizeGlobalConstNoOverload f
  let some v := (← getConstInfo n).value? | throwError "no value"
  let run ← lambdaTelescope v fun _ b => do
    let (``HOL.TAILREC, args) := b.getAppFnArgs | throwError "no TAILREC {b}"
    let some r := args[args.size - 2]!.getAppFn.constName? | throwError "no run"
    pure r
  replaceMainGoal [← (← getMainGoal).deltaTarget (· == run)]
/-- one step of a tail-recursive function, from the outermost `if` inwards; the conditions stay as they are -/
theorem elim_if {α γ : Type _} {f : α → HOL.cv} {g : γ → HOL.cv} (c : HOL.cv) {_ : Decidable (HOL.c2b c)} (x y : α ⊕ γ) (a b : HOL.cv)
    (hx : Sum.elim f g x = a) (hy : Sum.elim f g y = b) :
    Sum.elim f g (if HOL.c2b c then x else y) = HOL.cv_if c a b := by
  unfold HOL.cv_if; by_cases h : HOL.c2b c <;> simp [h, hx, hy]

open HOL in
/-- a term of type `cv` that the goal takes apart -/
def stuck? (e : Expr) : Option Expr :=
  ((e.find? fun t => (t.isAppOfArity ``cv_ispair 1 || t.isAppOfArity ``cv_fst 1 || t.isAppOfArity ``cv_snd 1 || t.isAppOfArity ``cv_lt 2) && t.appArg!.isFVar).map (·.appArg!)) <|>
  ((e.find? fun t => (t.getAppFn.constName?.any fun n => (n.toString.splitOn "match_").length > 1) && t.getAppNumArgs ≥ 3 && t.appArg!.isFVar).map (·.appArg!)) <|>
  (e.find? fun t => (t.isAppOfArity ``cv_ispair 1 || t.isAppOfArity ``cv_fst 1 || t.isAppOfArity ``cv_snd 1) && !t.appArg!.hasLooseBVars
      && !(t.appArg!.isAppOf ``cv_fst) && !(t.appArg!.isAppOf ``cv_snd)
    || t.isAppOfArity ``cv_lt 2 && t.appArg!.isFVar).map (·.appArg!)

/-- a number variable that is compared with 0 -/
def stuckNat? (e : Expr) : Option FVarId :=
  (e.find? fun t => (t.isAppOfArity ``LT.lt 4 && t.appArg!.isFVar && t.appFn!.appArg!.nat? == some 0)
      || (t.isAppOfArity ``Eq 3 && t.appFn!.appArg!.isFVar && t.appArg!.nat? == some 0)).map fun t =>
    if t.appArg!.isFVar then t.appArg!.fvarId! else t.appFn!.appArg!.fvarId!

/-- take the variables apart until both sides agree -/
partial def destruct (simpS : Syntax) (depth : Nat) (g : MVarId) : TacticM Unit := do
  setGoals [g]
  evalTactic simpS
  for g in ← getGoals do
    g.withContext do
      let t ← instantiateMVars (← g.getType)
      let gen ← match stuck? t with
        | some (.fvar x) => pure (some (.fvar x))
        | some x => try
              let s ← saveState
              let _ ← g.generalize #[{ expr := x }]
              s.restore
              pure (some x)
            catch _ => pure none
        | none => pure none
      match gen, stuckNat? t with
      | some x, _ =>
        if depth = 0 then throwError "too deep {g}"
        let (x, g) ← match x with
          | .fvar x => pure (x, g)
          | _ =>
            let (xs, g) ← g.generalize #[{ expr := x }]
            pure (xs[0]!, g)
        for s in ← g.cases x do destruct simpS (depth - 1) s.mvarId
      | none, some n =>
        if depth = 0 then throwError "too deep {g}"
        for s in ← g.cases n do destruct simpS (depth - 1) s.mvarId
      | none, none => setGoals [g]; evalTactic (← `(tactic| first | rfl | (split <;> simp_all <;> done) | (simp_all; done) | (simp_all [c2b_ite]; (repeat' split) <;> simp_all <;> done) | ((repeat' split) <;> simp_all [HOL.c2b, if_one, if_num0] <;> (try omega) <;> done) | (intro h; exact absurd h not_c2b_zero) | exact and_cond _ _ _ _ | fail "open goal"))

/-- HOL4's equation of a recursive evaluator function: unfold the function once on the left; both sides then differ only in `if h : c` for `if c`. -/
elab "cv_eq" : tactic => do
  evalTactic (← `(tactic| repeat' first | apply And.intro | intro _))
  let gs ← getUnsolvedGoals
  for g in gs do
    setGoals [g]
    let some (_, l, _) := (← instantiateMVars (← g.getType)).consumeMData.eq? | throwError "no equation"
    let some f := l.getAppFn.constName? | throwError "head"
    let i := mkIdent f
    try
      evalTactic (← `(tactic| first | rfl | (rw [$i:ident]; done) | (rw [$i:ident]; rfl) | (conv => lhs; unfold $i:ident) <;> rfl | (unfold $i:ident; rw [HOL.CvLess.tailrec_eq]; delta_run $i; simp only [HOL.cv_if]; (repeat' first | rfl | split); done) | (unfold $i:ident; rw [HOL.CvLess.tailrec_eq]; delta_run $i; dsimp only; (repeat' first | with_reducible rfl | refine elim_if _ _ _ _ _ ?_ ?_ | rfl); done)))
    catch _ =>
      let simpS ← `(tactic| try simp [$i:ident, ispair_p, ispair_n, fst_p, fst_n, snd_p, snd_n, if_num0, if_num1, if_one, if_pair, eq_true', lt_nn, lt_np, sub_nn, if_ite, if_ite', c2b_ite])
      let [g] ← getUnsolvedGoals | throwError "goals"
      destruct simpS 12 g
  setGoals []


/-- closes the goal with a proof of a statement that only differs by unfolding; Lean's kernel compares the two, because the elaborator needs too long on large terms -/
elab "kernel_exact " t:term : tactic => do
  let g ← getMainGoal
  let e ← Tactic.elabTerm t none
  g.assign (← instantiateMVars e)

/-- `code% "…"`: a term of the evaluator in prefix notation (`n 5`, `v 0`, `1 e`, `+ e e`, `i e e e`, `l e e`, `a chunk number count e …`), for bodies that are too large for Lean's parser -/
partial def readCode : List String → MetaM (Expr × List String)
  | "n" :: k :: r => return (mkApp (mkConst ``E.num) (mkRawNatLit k.toNat!), r)
  | "v" :: k :: r => return (mkApp (mkConst ``E.var) (mkRawNatLit k.toNat!), r)
  | "i" :: r => do
    let (a, r) ← readCode r; let (b, r) ← readCode r; let (c, r) ← readCode r
    return (mkApp3 (mkConst ``E.cond) a b c, r)
  | "l" :: r => do
    let (a, r) ← readCode r; let (b, r) ← readCode r
    return (mkApp2 (mkConst ``E.lets) a b, r)
  | "a" :: c :: i :: n :: r => do
    let mut as := #[]; let mut r := r
    for _ in [0:n.toNat!] do
      let (a, r') ← readCode r
      as := as.push a; r := r'
    return (mkApp3 (mkConst ``E.app) (mkRawNatLit c.toNat!) (mkRawNatLit i.toNat!) (as.foldr (mkApp2 (mkConst ``Args.cons)) (mkConst ``Args.nil)), r)
  | o :: r => do
    match [("1", ``Op1.fst), ("2", ``Op1.snd), ("3", ``Op1.ispair)].lookup o with
    | some k => let (a, r) ← readCode r; return (mkApp2 (mkConst ``E.un) (mkConst k) a, r)
    | none =>
      let some k := [("+", ``Op2.add), ("-", ``Op2.sub), ("*", ``Op2.mul), ("/", ``Op2.div), ("%", ``Op2.mod), ("<", ``Op2.lt), ("=", ``Op2.eq), ("p", ``Op2.pair)].lookup o
        | throwError "unknown token {o}"
      let (a, r) ← readCode r; let (b, r) ← readCode r
      return (mkApp3 (mkConst ``E.bin) (mkConst k) a b, r)
  | [] => throwError "the text ends too early"
elab "code% " s:str : term => do return (← readCode (s.getString.splitOn " ")).1
/-- `a = b` where the two sides only differ by unfolding, checked by Lean's kernel alone -/
elab "kernel_rfl" : tactic => do
  let g ← getMainGoal
  let some (_, l, _) := (← instantiateMVars (← g.getType)).consumeMData.eq? | throwError "no equation"
  g.assign (← mkEqRefl l)

/-- a `let` whose value is used many times: compare the value once, and the rest with a variable in its place -/
theorem let_den {F : Nat → Nat → List HOL.cv → HOL.cv} {env : List HOL.cv} {a b : E} (A : HOL.cv) (B : HOL.cv → HOL.cv)
    (ha : A = a.den F env) (hb : ∀ x, B x = b.den F (x :: env)) : (let x := A; B x) = (E.lets a b).den F env := by
  show B A = b.den F (a.den F env :: env)
  rw [← ha]; exact hb A

elab "kernel_let" : tactic => do
  let g ← getMainGoal
  let some (_, l, _) := (← instantiateMVars (← g.getType)).consumeMData.eq? | throwError "no equation"
  let .letE n t a b _ := l.consumeMData | throwError "no let: {l}"
  let (ms, _, _) ← forallMetaBoundedTelescope (← inferType (mkConst ``let_den)) 4
  let gs ← g.apply (mkAppN (mkConst ``let_den) (ms ++ #[a, Expr.lam n t b .default]))
  let gs := gs.filter fun h => !ms.contains (mkMVar h)
  replaceMainGoal gs

end CvNative.ReplRun
