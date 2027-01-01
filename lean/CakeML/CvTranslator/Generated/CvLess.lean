import Lean.Elab.Tactic
import CakeML.Prelude.CvInference
import CakeML.Prelude.Cv
import CakeML.Prelude.Recursion
/-!
`cv_less`: the termination tactic for the functions on `cv` that HOL4's cv translator generates.
Such a function calls itself on parts of an argument (`cv_fst`, `cv_snd`, a pair rebuilt from parts) or on a smaller number (`cv_sub`, `cv_div`), below tests
like `cv_ispair` and `cv_lt`. The tactic writes sizes, numbers and tests as facts about natural numbers and leaves them to `omega`.
-/
open Classical
namespace HOL

/-- 1 for a pair, 0 for a number -/
def cvp : cv → Nat | .Pair _ _ => 1 | .Num _ => 0

namespace CvLess
theorem c2b_ispair (x : cv) : c2b (cv_ispair x) = (cvp x = 1) := by cases x <;> simp [c2b, cv_ispair, cvp]
theorem c2b_lt (x y : cv) : c2b (cv_lt x y) = (c2n x < c2n y ∧ cvp x = 0 ∧ cvp y = 0) := by
  cases x <;> cases y <;> simp [c2b, cv_lt, cvp, c2n]
  split <;> simp_all
theorem c2b_eq_num (x : cv) (n : Nat) : c2b (cv_eq x (.Num n)) = (cvp x = 0 ∧ c2n x = n) := by
  cases x <;> simp [c2b, cv_eq, b2c, cvp, c2n] <;> split <;> simp_all
theorem size_num (n : Nat) : sizeOf (cv.Num n) = 1 + n := by simp
theorem size_pair (x y : cv) : sizeOf (cv.Pair x y) = 1 + sizeOf x + sizeOf y := by simp
theorem n_num (n : Nat) : c2n (.Num n) = n := rfl
theorem n_pair (x y : cv) : c2n (.Pair x y) = 0 := rfl
theorem p_num (n : Nat) : cvp (.Num n) = 0 := rfl
theorem p_pair (x y : cv) : cvp (.Pair x y) = 1 := rfl
theorem fact (x : cv) : (cvp x = 0 ∧ sizeOf x = 1 + c2n x) ∨ (cvp x = 1 ∧ c2n x = 0 ∧ 3 ≤ sizeOf x) := by
  cases x with
  | Num n => simp [cvp, c2n]
  | Pair a b => right; have : 1 ≤ sizeOf a := by cases a <;> simp <;> omega
                have : 1 ≤ sizeOf b := by cases b <;> simp <;> omega
                simp [cvp, c2n]; omega
theorem parts (x : cv) : (cvp x = 0 ∧ sizeOf (cv_fst x) = 1 ∧ sizeOf (cv_snd x) = 1) ∨
    (cvp x = 1 ∧ sizeOf x = 1 + sizeOf (cv_fst x) + sizeOf (cv_snd x)) := by
  cases x <;> simp [cvp, cv_fst, cv_snd]
theorem of_some {α : Type} [SizeOf α] {o : Option α} {x : α} (h : o = some x) : sizeOf o = 1 + sizeOf x := by subst h; simp
theorem parts_pair {α β : Type} [SizeOf α] [SizeOf β] (p : α × β) : sizeOf p = 1 + sizeOf p.1 + sizeOf p.2 := by cases p; simp
theorem fst_pair (x y : cv) : cv_fst (.Pair x y) = x := rfl
theorem snd_pair (x y : cv) : cv_snd (.Pair x y) = y := rfl
theorem fst_num (n : Nat) : cv_fst (.Num n) = .Num 0 := rfl
theorem snd_num (n : Nat) : cv_snd (.Num n) = .Num 0 := rfl
theorem c2b_not_lt (a b : cv) : c2b (cv_sub (.Num 1) (cv_lt a b)) = ¬ c2b (cv_lt a b) := by
  cases a <;> cases b <;> simp only [cv_lt] <;> (try split) <;> simp [cv_sub, c2b, c2n, *]
theorem c2b_not_eq (a b : cv) : c2b (cv_sub (.Num 1) (cv_eq a b)) = ¬ c2b (cv_eq a b) := by
  by_cases h : a = b <;> simp [cv_eq, b2c, cv_sub, c2b, c2n, h]
theorem c2b_not_ispair (a : cv) : c2b (cv_sub (.Num 1) (cv_ispair a)) = ¬ c2b (cv_ispair a) := by
  cases a <;> simp [cv_ispair, cv_sub, c2b, c2n]
theorem c2b_or (a b : cv) : c2b (cv_if a (.Num 1) b) = (c2b a ∨ c2b b) := by
  by_cases h : c2b a <;> simp only [cv_if, h, if_true, if_false, true_or, false_or] <;> simp [c2b]
theorem c2b_and (a b : cv) : c2b (cv_if a b (.Num 0)) = (c2b a ∧ c2b b) := by
  by_cases h : c2b a <;> simp only [cv_if, h, if_true, if_false, true_and, false_and] <;> simp [c2b]
theorem c2b_num (n : Nat) : c2b (.Num n) = (0 < n) := by simp [c2b]
theorem c2b_or' (p : Prop) [Decidable p] (b : cv) : c2b (if _ : p then .Num 1 else b) = (p ∨ c2b b) := by
  by_cases h : p <;> simp only [h, dite_true, dite_false, true_or, false_or] <;> simp [c2b]
theorem c2b_and' (p : Prop) [Decidable p] (b : cv) : c2b (if _ : p then b else .Num 0) = (p ∧ c2b b) := by
  by_cases h : p <;> simp only [h, dite_true, dite_false, true_and, false_and] <;> simp [c2b]
theorem num_ne (m n : Nat) : (cv.Num m = cv.Num n) = (m = n) := by simp
end CvLess

open Lean Meta Elab Tactic in
/-- the facts about every `cv` term and every pair that occurs in the goal -/
elab "cv_less_facts" : tactic => withMainContext do
  let mut es := #[← instantiateMVars (← getMainTarget)]
  for d in ← getLCtx do unless d.isImplementationDetail do if ← isProp d.type then es := es.push (← instantiateMVars d.type)
  let mut seen : Std.HashSet Expr := {}
  let mut fs : Array Expr := #[]
  for e in es do
    let ts ← IO.mkRef (#[] : Array Expr)
    Meta.forEachExpr' e fun x => do if !x.hasLooseBVars then ts.modify (·.push x)
                                    return true
    for x in ← ts.get do
      if seen.contains x then continue
      seen := seen.insert x
      -- a function `f` with a theorem `f_le` about the size of its result
      if let .const n _ := x.getAppFn then if (← getEnv).contains (n.appendAfter "_le") then
        try let f ← mkAppM (n.appendAfter "_le") x.getAppArgs; unless fs.contains f do fs := fs.push f catch _ => pure ()
      match x.getAppFnArgs with
      | (``HOL.cv_fst, #[a]) | (``HOL.cv_snd, #[a]) =>
        for f in [← mkAppM ``CvLess.parts #[a], ← mkAppM ``CvLess.fact #[a], ← mkAppM ``CvLess.fact #[x]] do unless fs.contains f do fs := fs.push f
      | (``SizeOf.sizeOf, #[α, _, a]) =>
        if α.isConstOf ``HOL.cv then let f ← mkAppM ``CvLess.fact #[a]; unless fs.contains f do fs := fs.push f
      | (``HOL.c2n, #[a]) | (``HOL.cvp, #[a]) => let f ← mkAppM ``CvLess.fact #[a]; unless fs.contains f do fs := fs.push f
      | (``Prod.fst, #[_, _, a]) | (``Prod.snd, #[_, _, a]) =>
        try let f ← mkAppM ``CvLess.parts_pair #[a]; unless fs.contains f do fs := fs.push f catch _ => pure ()
      | (``Eq, #[α, _, b]) =>
        if α.isAppOf ``Option && b.isAppOf ``Option.some then
          for d in ← getLCtx do if d.type == x then try let f ← mkAppM ``CvLess.of_some #[d.toExpr]; fs := fs.push f catch _ => pure ()
      | (``Membership.mem, #[_, _, _, l, a]) =>
        if (← whnfR (← inferType l)).isAppOf ``List then
          for d in ← getLCtx do if d.type == x then try let f ← mkAppM ``List.sizeOf_lt_of_mem #[d.toExpr]; fs := fs.push f catch _ => pure ()
        let _ := a
      | _ => pure ()
  let mut g ← getMainGoal
  for f in fs do
    let (_, g') ← (← g.assert `hf (← inferType f) f).intro1P
    g := g'
  replaceMainGoal [g]

open Lean Meta Elab Tactic in
/-- forgets the function itself, which Lean puts in the context, and the tests that call it -/
elab "cv_less_clear" : tactic => do
  let g ← getMainGoal
  let g ← g.withContext do
    let mut fs : Array FVarId := #[]
    for d in ← getLCtx do unless d.isImplementationDetail do
      if (← whnfR d.type).isForall && !(← isProp d.type) then fs := fs.push d.fvarId
      else if fs.any fun f => d.type.containsFVar f || (d.value?.map (·.containsFVar f)).getD false then fs := fs.push d.fvarId
    let mut g := g
    for f in fs.reverse do g ← (try g.clear f catch _ => pure g)
    return g
  replaceMainGoal [g]

open Lean Meta Elab Tactic in
/-- forgets the local definitions (`let`) that the goal does not need, with the tests about them: a first attempt without them is much faster -/
elab "cv_less_prune" : tactic => do
  let g ← getMainGoal
  let g ← g.withContext do
    let t ← instantiateMVars (← g.getType)
    let mut need : FVarIdSet := {}
    let ds := (← getLCtx).foldr (init := []) fun d l => d :: l
    let mentions (e : Expr) (f : FVarId) : Bool := e.containsFVar f
    for d in ds.reverse do
      if d.isImplementationDetail then continue
      let inNeed := ds.any fun d' => need.contains d'.fvarId && (mentions d'.type d.fvarId || (d'.value?.map (mentions · d.fvarId)).getD false)
      if mentions t d.fvarId || inNeed then need := need.insert d.fvarId
    let mut drop : Array FVarId := #[]
    for d in ds do
      if d.isImplementationDetail then continue
      if (d.isLet && !need.contains d.fvarId) || drop.any fun f => mentions d.type f || (d.value?.map (mentions · f)).getD false then drop := drop.push d.fvarId
    if drop.isEmpty then throwError "nothing to forget"
    let mut g := g
    for f in drop.reverse do g ← (try g.clear f catch _ => pure g)
    return g
  replaceMainGoal [g]

/-- the tests of a `cv_if`, also negated and joined by "and" and "or", as propositions -/
macro "cv_less_tests" : tactic => `(tactic| (try simp +zetaDelta only [CvLess.c2b_not_lt, CvLess.c2b_not_eq, CvLess.c2b_not_ispair, CvLess.c2b_or, CvLess.c2b_and, not_or, Classical.not_not, CvLess.c2b_or', CvLess.c2b_and'] at *))
macro "cv_less_simp" : tactic => `(tactic| ((try cv_less_tests); try (simp +zetaDelta only [CvLess.c2b_ispair, CvLess.c2b_num, CvLess.c2b_lt, CvLess.c2b_eq_num, CvLess.size_num, CvLess.size_pair, CvLess.n_num, CvLess.n_pair, CvLess.p_num, CvLess.p_pair, CvLess.fst_pair, CvLess.snd_pair, CvLess.fst_num, CvLess.snd_num,
    cv_sub, cv_div, cv_add, cv_mod, cv_mul, cv_exp, Nat.reducePow, sizeOf_nat, and_true, true_and, not_true_eq_false, false_and, and_false] at *)))
macro "cv_less" : tactic => `(tactic| (cv_less_clear; first | (cv_less_prune; cv_less_simp; done) | (cv_less_prune; cv_less_simp; cv_less_facts; cv_less_simp; omega) | (cv_less_simp; done) | (cv_less_simp; cv_less_facts; cv_less_simp; omega)))

/-- proves such a theorem `f_le` by all cases of the definition of `f` -/
macro "cv_le" "[" ds:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  (simp only [$ds,*, cv_if]; (repeat' split) <;> cv_less))

/-! Recursion through `from_list`, `from_pair` and `from_option`: Lean needs to know that the function is only used on members. -/
@[wf_preprocess] theorem from_list_wfParam {α : Type} {xs : List α} {f : α → cv} : from_list f (wfParam xs) = from_list f xs.attach.unattach := by simp [wfParam]
@[wf_preprocess] theorem from_list_unattach {α : Type} {P : α → Prop} {xs : List (Subtype P)} {f : α → cv} :
    from_list f xs.unattach = from_list (fun ⟨x, h⟩ => binderNameHint x f <| binderNameHint h () <| f (wfParam x)) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.unattach_cons, from_list, wfParam]; exact congrArg _ ih
@[wf_preprocess] theorem from_pair_wfParam {α β : Type} {p : α × β} {f : α → cv} {g : β → cv} :
    from_pair f g (wfParam p) = cv.Pair (f (wfParam p.1)) (g (wfParam p.2)) := by cases p; rfl
@[wf_preprocess] theorem from_option_wfParam {α : Type} {o : Option α} {f : α → cv} :
    from_option f (wfParam o) = from_option f o.attach.unattach := by cases o <;> simp [wfParam, from_option]
@[wf_preprocess] theorem from_option_unattach {α : Type} {P : α → Prop} {o : Option (Subtype P)} {f : α → cv} :
    from_option f o.unattach = from_option (fun ⟨x, h⟩ => binderNameHint x f <| binderNameHint h () <| f (wfParam x)) o := by cases o <;> rfl
/-! ### Sizes of the results of `cv_REVERSE` and `cv_LENGTH` -/
theorem cv_REV_le (x a : cv) : sizeOf (cv_REV x a) + 1 ≤ sizeOf x + sizeOf a := by
  induction x generalizing a with
  | Num n => simp only [cv_REV, CvLess.size_num]; omega
  | Pair h t _ ih => have := ih (.Pair h a); simp only [cv_REV, cv.Pair.sizeOf_spec] at *; omega
theorem cv_REVERSE_le (x : cv) : sizeOf (cv_REVERSE x) ≤ sizeOf x := by have := cv_REV_le x (.Num 0); simp only [cv_REVERSE, CvLess.size_num] at *; omega
theorem cv_LEN_num (k : Nat) (n : cv) : cv_LEN (.Num k) n = n := by rw [cv_LEN]; simp [CvLess.c2b_ispair, cvp]
theorem cv_LEN_pair (h t n : cv) : cv_LEN (.Pair h t) n = cv_LEN t (cv_add n (.Num 1)) := by rw [cv_LEN]; simp [CvLess.c2b_ispair, cvp, cv_snd]
theorem cv_LEN_eq (x : cv) (n : cv) (hn : cvp n = 0) : c2n (cv_LEN x n) = c2n (cv_LEN x (.Num 0)) + c2n n ∧ cvp (cv_LEN x n) = 0 := by
  induction x generalizing n with
  | Num k => simp only [cv_LEN_num]; exact ⟨(Nat.zero_add _).symm, hn⟩
  | Pair h t _ ih =>
    have h1 := ih (cv_add n (.Num 1)) rfl; have h2 := ih (cv_add (.Num 0) (.Num 1)) rfl
    have a1 : c2n (cv_add n (.Num 1)) = c2n n + 1 := rfl
    have a2 : c2n (cv_add (.Num 0) (.Num 1)) = 1 := rfl
    simp only [cv_LEN_pair]; omega
theorem cv_LENGTH_num (n : Nat) : cv_LENGTH (.Num n) = .Num 0 := by rw [cv_LENGTH, cv_LEN_num]
theorem cv_LENGTH_pair (h t : cv) : c2n (cv_LENGTH (.Pair h t)) = c2n (cv_LENGTH t) + 1 := by
  rw [cv_LENGTH, cv_LEN_pair]; exact (cv_LEN_eq t _ rfl).1
theorem cv_map_snd_le (x : cv) : sizeOf (cv_map_snd x) ≤ sizeOf x := by
  induction x with
  | Num n => simp [cv_map_snd]
  | Pair a b iha ihb => have := CvLess.fact (cv_snd a); have := CvLess.parts a; cases a <;> simp only [cv_map_snd, cv_snd, CvLess.size_pair, CvLess.size_num] at * <;> omega
theorem cv_map_fst_le (x : cv) : sizeOf (cv_map_fst x) ≤ sizeOf x := by
  induction x with
  | Num n => simp [cv_map_fst]
  | Pair a b iha ihb => cases a <;> simp only [cv_map_fst, cv_fst, CvLess.size_pair, CvLess.size_num] at * <;> omega
theorem cv_LENGTH_le (x : cv) : cvp (cv_LENGTH x) = 0 := (cv_LEN_eq x _ rfl).2

/-! A tail-recursive function that need not stop on every value of `cv` is written with `TAILREC`, as HOL4's `tailrec_define` does. -/
theorem CvLess.tailrec_eq {α β : Type} [Nonempty β] (f : α → α ⊕ β) (x : α) : TAILREC f x = (f x).elim (TAILREC f) id := (TAILREC_pick f).property x
theorem CvLess.elim_ite {α β : Type} (c : Prop) [Decidable c] (a b : α ⊕ β) (k : α → β) :
    (if c then a else b).elim k id = if c then a.elim k id else b.elim k id := by split <;> rfl
/-- `cv_tail f, run_f`: the equation of such a function -/
macro "cv_tail" "[" f:ident "," r:ident "]" : tactic => `(tactic|
  (intros; conv => lhs; rw [$f:ident, CvLess.tailrec_eq, $r:ident]
   simp only [CvLess.elim_ite, Sum.elim_inl, Sum.elim_inr, id, cv_if, $f:ident]))

macro_rules | `(tactic| decreasing_trivial) => `(tactic| cv_less)
end HOL
