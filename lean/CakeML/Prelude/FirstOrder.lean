import CakeML.Prelude.BagOrder
import CakeML.Prelude.FiniteMap

noncomputable section
open Classical HOL

namespace term

/- HOL4: term$term = Var num | Pair term term | Const 'a -/
inductive term (α : Type) where
  | Var (n : Nat)
  | Pair (l r : term α)
  | Const (c : α)
  deriving Inhabited

export term (Var Pair Const)

/- HOL4: (pair_count (Var v) = 0) /\
  (pair_count (Const c) = 0) /\
  (pair_count (Pair t1 t2) = 1 + pair_count t1 + pair_count t2) -/
def pair_count : term α → Nat
  | .Var _ | .Const _ => 0
  | .Pair l r => 1 + pair_count l + pair_count r

/- HOL4: (vars (Var x) = {x}) /\
  (vars (Pair t1 t2) = vars t1 UNION vars t2) /\
  (vars (Const _) = {}) -/
def vars : term α → set Nat
  | .Var n => fun k => k = n
  | .Pair l r => UNION (vars l) (vars r)
  | .Const _ => EMPTY

/- HOL4: (varb (Var s) = {| s |}) /\
  (varb (Pair t1 t2) = BAG_UNION (varb t1) (varb t2)) /\
  (varb (Const c) = {||}) -/
def varb : term α → bag Nat
  | .Var n => BAG_INSERT n EMPTY_BAG
  | .Pair l r => BAG_UNION (varb l) (varb r)
  | .Const _ => EMPTY_BAG

end term

namespace subst
open term

/- HOL4: subst$subst = num |-> 'a term -/
abbrev subst (α : Type) := fmap Nat (term.term α)

/- HOL4: rangevars s = BIGUNION (IMAGE vars (FRANGE s)) -/
def rangevars (s : fmap κ (term.term α)) := BIGUNION (IMAGE vars (FRANGE s))

/- HOL4: substvars s = FDOM s UNION rangevars s -/
def substvars (s : subst α) := UNION (FDOM s) (rangevars s)

/- HOL4: vR s y x = case FLOOKUP s x of SOME t => y IN vars t | _ => F -/
def vR (s : fmap κ (term.term α)) (y : Nat) (x : κ) : Prop :=
  match FLOOKUP s x with
  | some t => vars t y
  | none => False

/- HOL4: wfs s = WF (vR s) -/
def wfs (s : subst α) := WF (vR s)

/- HOL4: (subst_APPLY s (Var v) = case FLOOKUP s v of NONE => Var v | SOME t => t) /\
  (subst_APPLY s (Pair t1 t2) = Pair (subst_APPLY s t1) (subst_APPLY s t2)) /\
  (subst_APPLY s (Const c) = Const c) -/
def subst_APPLY (s : subst α) : term.term α → term.term α
  | .Var v => (FLOOKUP s v).getD (.Var v)
  | .Pair l r => .Pair (subst_APPLY s l) (subst_APPLY s r)
  | .Const c => .Const c

end subst

namespace walkstar
open term subst

/- HOL4: walkstar$walkstarR s =
   inv_image ((LEX) (mlt1 (vR s)^+)^+ (measure pair_count)) (\t. (varb t, t)) -/
def walkstarR (s : subst.subst α) : term.term β → term.term β → Prop :=
  inv_image (LEX (mlt (TC (vR s))) (measure pair_count)) (fun t => (varb t, t))

end walkstar
end
