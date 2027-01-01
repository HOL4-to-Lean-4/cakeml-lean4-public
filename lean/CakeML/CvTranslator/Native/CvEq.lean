import Lean
import CakeML.CvTranslator.Generated.CvLess
import CakeML.CvTranslator.NativeEval
open Lean Meta Elab Tactic
namespace CvNative
/-- one step of a tail-recursive function, from the outermost `if` inwards; the conditions stay as they are -/
theorem elim_if {α γ : Type _} {f : α → HOL.cv} {g : γ → HOL.cv} (c : HOL.cv) {_ : Decidable (HOL.c2b c)} (x y : α ⊕ γ) (a b : HOL.cv)
    (hx : Sum.elim f g x = a) (hy : Sum.elim f g y = b) :
    Sum.elim f g (if HOL.c2b c then x else y) = HOL.cv_if c a b := by
  unfold HOL.cv_if; by_cases h : HOL.c2b c <;> simp [h, hx, hy]

/-- HOL4's equation of a recursive evaluator function: unfold the function once on the left; both sides then differ only in `if h : c` for `if c`. -/
elab "cv_eq" : tactic => do
  evalTactic (← `(tactic| repeat' first | apply And.intro | intro _))
  let gs ← getUnsolvedGoals
  for g in gs do
    setGoals [g]
    let some (_, l, _) := (← instantiateMVars (← g.getType)).consumeMData.eq? | throwError "no equation"
    let some f := l.getAppFn.constName? | throwError "head"
    let i := mkIdent f
    let r := mkIdent (f.getPrefix ++ .mkSimple ("run_" ++ f.getString!))
    evalTactic (← `(tactic| first | rfl | (rw [$i:ident]; done) | (rw [$i:ident]; rfl) | (conv => lhs; unfold $i:ident) <;> rfl | (unfold $i:ident; rw [HOL.CvLess.tailrec_eq]; simp only [$r:ident, HOL.cv_if]; (repeat' first | rfl | split); done) | (unfold $i:ident; rw [HOL.CvLess.tailrec_eq]; simp only [$r:ident]; (repeat' first | with_reducible rfl | refine elim_if _ _ _ _ _ ?_ ?_ | rfl); done)))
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

end CvNative
