/-
  HOL4 library: llist (possibly infinite lazy lists) and the lprefix_lub example theory.
  `HOL.llist α` is represented, as in HOL4, by its function `rep : num -> 'a option`;
  HOL4's representation predicate `lrep_ok` (coinductive) is stated here in its equivalent
  form "once NONE, always NONE".
  `llist.fromList` / `llist.toList` are HOL4 llist$fromList / llist$toList.
-/
import CakeML.Prelude.PredSet
open Classical

noncomputable section

namespace HOL

/- HOL4: llist$llist (new_type_definition from lrep_ok, with llist_abs / llist_rep) -/
structure llist (α : Type) where
  rep : Nat → Option α
  ok : ∀ n, rep n = none → rep (n + 1) = none

instance {α : Type} : Nonempty (llist α) := ⟨⟨fun _ => none, fun _ _ => rfl⟩⟩

/-- Unspecified value of `llist_abs f` for an `f` outside the representing set. -/
opaque llist_abs_unspec {α : Type} : (Nat → Option α) → llist α
/- HOL4: llist$llist_abs (abstraction function of the type definition) -/
def llist_abs {α : Type} (f : Nat → Option α) : llist α :=
  if h : ∀ n, f n = none → f (n + 1) = none then ⟨f, h⟩ else llist_abs_unspec f
/- HOL4: llist$llist_rep (representation function) -/
def llist_rep {α : Type} (l : llist α) : Nat → Option α := l.rep

/- HOL4: llist$LNIL (written [||]): LNIL = llist_abs (λn. NONE) -/
def LNIL {α : Type} : llist α := llist_abs (fun _ => none)
/- HOL4: llist$LCONS (written h:::t): LCONS h t = llist_abs (λn. if n = 0 then SOME h else llist_rep t (n - 1)) -/
def LCONS {α : Type} (h : α) (t : llist α) : llist α :=
  llist_abs (fun n => if n = 0 then some h else llist_rep t (n - 1))
/- HOL4: llist$LHD: LHD ll = llist_rep ll 0 -/
def LHD {α : Type} (ll : llist α) : Option α := llist_rep ll 0
/- HOL4: llist$LTL: LTL ll = case LHD ll of NONE => NONE | SOME _ => SOME (llist_abs (\n. llist_rep ll (n + 1))) -/
def LTL {α : Type} (ll : llist α) : Option (llist α) :=
  match LHD ll with
  | none => none
  | some _ => some (llist_abs (fun n => llist_rep ll (n + 1)))
/- HOL4: llist$LNTH: (LNTH 0 ll = LHD ll) /\ (LNTH (SUC n) ll = OPTION_JOIN (OPTION_MAP (LNTH n) (LTL ll))) -/
def LNTH {α : Type} : Nat → llist α → Option α
  | 0, ll => LHD ll
  | n + 1, ll => OPTION_JOIN (OPTION_MAP (LNTH n) (LTL ll))
/- HOL4: llist$LUNFOLD: LUNFOLD f z = llist_abs (\n. OPTION_MAP SND (FUNPOW (\m. OPTION_BIND m (UNCURRY (K o f))) n (f z))) -/
def LUNFOLD {α β : Type} (f : β → Option (β × α)) (z : β) : llist α :=
  llist_abs (fun n => OPTION_MAP Prod.snd (FUNPOW (fun m => OPTION_BIND m (fun p => f p.1)) n (f z)))
/- HOL4: llist$LTAKE -/
def LTAKE {α : Type} : Nat → llist α → Option (List α)
  | 0, _ => some []
  | n + 1, ll =>
    match LHD ll with
    | none => none
    | some hd =>
      match LTAKE n (THE (LTL ll)) with
      | none => none
      | some tl => some (hd :: tl)
/- HOL4: llist$LFINITE: LFINITE [||] /\ (!h t. LFINITE t ==> LFINITE (h:::t)) -/
inductive LFINITE {α : Type} : llist α → Prop
  | nil : LFINITE LNIL
  | cons (h : α) (t : llist α) : LFINITE t → LFINITE (LCONS h t)
/- HOL4: llist$llength_rel: llength_rel [||] 0 /\ (!h n t. llength_rel t n ==> llength_rel (h:::t) (SUC n)) -/
inductive llength_rel {α : Type} : llist α → Nat → Prop
  | nil : llength_rel LNIL 0
  | cons (h : α) (n : Nat) (t : llist α) : llength_rel t n → llength_rel (LCONS h t) (n + 1)
/- HOL4: llist$LLENGTH: LLENGTH ll = if LFINITE ll then SOME (@n. llength_rel ll n) else NONE -/
def LLENGTH {α : Type} (ll : llist α) : Option Nat :=
  if LFINITE ll then some (Classical.epsilon (fun n => llength_rel ll n)) else none

namespace llist
/- HOL4: llist$toList: toList ll = if LFINITE ll then LTAKE (THE (LLENGTH ll)) ll else NONE -/
def toList {α : Type} (ll : llist α) : Option (List α) :=
  if LFINITE ll then LTAKE (THE (LLENGTH ll)) ll else none
/- HOL4: llist$fromList: (fromList [] = LNIL) /\ (fromList (h::t) = LCONS h (fromList t)) -/
def fromList {α : Type} : List α → llist α
  | [] => LNIL
  | h :: t => LCONS h (fromList t)
end llist

/- HOL4: llist$LPREFIX:
     LPREFIX l1 l2 = case toList l1 of
       NONE => (l1 = l2)
     | SOME xs => case toList l2 of NONE => LTAKE (LENGTH xs) l2 = SOME xs | SOME ys => isPREFIX xs ys -/
def LPREFIX {α : Type} (l1 l2 : llist α) : Prop :=
  match llist.toList l1 with
  | none => l1 = l2
  | some xs =>
    match llist.toList l2 with
    | none => LTAKE xs.length l2 = some xs
    | some ys => isPREFIX xs ys
/- HOL4: llist$eventually: (!ll. P ll ==> eventually P ll) /\ (!h t. eventually P t ==> eventually P (h:::t)) -/
inductive eventually {α : Type} (P : llist α → Prop) : llist α → Prop
  | now (ll : llist α) : P ll → eventually P ll
  | later (h : α) (t : llist α) : eventually P t → eventually P (LCONS h t)

/- HOL4 (examples/lprefix_lub): lprefix_lub$lprefix_lub:
     lprefix_lub ls lub <=> (!ll. ll IN ls ==> LPREFIX ll lub) /\
                            (!ub. (!ll. ll IN ls ==> LPREFIX ll ub) ==> LPREFIX lub ub) -/
def lprefix_lub {α : Type} (ls : set (llist α)) (lub : llist α) : Prop :=
  (∀ ll, ls ll → LPREFIX ll lub) ∧ (∀ ub, (∀ ll, ls ll → LPREFIX ll ub) → LPREFIX lub ub)
/- HOL4: lprefix_lub$lprefix_chain: lprefix_chain ls <=> !ll1 ll2. ll1 IN ls /\ ll2 IN ls ==> LPREFIX ll1 ll2 \/ LPREFIX ll2 ll1 -/
def lprefix_chain {α : Type} (ls : set (llist α)) : Prop :=
  ∀ ll1 ll2, ls ll1 → ls ll2 → LPREFIX ll1 ll2 ∨ LPREFIX ll2 ll1

end HOL

end
