import CakeML.Prelude.Rmfmap
import CakeML.Prelude.Recursion

noncomputable section
open Classical HOL term subst

namespace term
/- HOL4: term$term_CASE (Var n) vf pf cf = vf n ∧
  term_CASE (Pair l r) vf pf cf = pf l r ∧ term_CASE (Const c) vf pf cf = cf c -/
def term_CASE (t : term α) (vf : Nat → β) (pf : term α → term α → β) (cf : α → β) :=
  match t with
  | .Var n => vf n
  | .Pair l r => pf l r
  | .Const c => cf c
end term

namespace walk

/- HOL4: walk$vwalk v = case FLOOKUP s v of
     SOME (Var u) => vwalk u | SOME t => t | NONE => Var v -/
def vwalk (s : subst.subst α) : Nat → term.term α :=
  let R := SELECT (fun r : Nat → Nat → Prop =>
    WF r ∧ ∀ v u, FLOOKUP s v = some (.Var u) → r u v)
  WFREC R fun recur v =>
    match FLOOKUP s v with
    | some (.Var u) => recur u
    | some t => t
    | none => .Var v

/- HOL4: walk$walk s t = case t of Var v => vwalk s v | t => t -/
def walk (s : subst.subst α) : term.term α → term.term α
  | .Var v => vwalk s v
  | t => t

end walk
namespace walkstar

/- HOL4: walkstar$walkstar t = case walk s t of
  Pair t1 t2 => Pair (walkstar t1) (walkstar t2) | w => w -/
def walkstar (s : subst.subst α) : term.term α → term.term α :=
  let R := SELECT (fun r : term.term α → term.term α → Prop =>
    WF r ∧ ∀ t l h, walk.walk s t = .Pair l h → r l t ∧ r h t)
  WFREC R fun recur t =>
    match walk.walk s t with
    | .Pair l h => .Pair (recur l) (recur h)
    | w => w

/- HOL4: walkstar$oc
  (!t v. v IN vars t /\ v NOTIN FDOM s ==> oc s t v) /\
  (!t v u t'. u IN vars t /\ (vwalk s u = t') /\ oc s t' v ==> oc s t v) -/
inductive oc (s : subst.subst α) : term.term α → Nat → Prop where
  | free : vars t v → ¬ FDOM s v → oc s t v
  | via : vars t u → walk.vwalk s u = t' → oc s t' v → oc s t v

end walkstar
namespace collapse

/- HOL4: collapse$collapse s = FUN_FMAP (λv. walkstar s (Var v)) (FDOM s) -/
def collapse (s : subst.subst α) := FUN_FMAP (fun v => walkstar.walkstar s (.Var v)) (FDOM s)

end collapse
namespace unifDef

/- HOL4: unifDef$allvars s (t1:'a term) (t2:'a term) = vars t1 ∪ vars t2 ∪ substvars s -/
def allvars (s : subst.subst α) (l r : term.term β) :=
  UNION (UNION (vars l) (vars r)) (substvars s)

/- HOL4: unifDef$uR (sx,c1,c2) (s,t1,t2) <=>
  wfs sx ∧ s SUBMAP sx ∧ allvars sx c1 c2 SUBSET allvars s t1 t2 ∧
  measure (pair_count o (walkstar sx)) c1 t1 -/
def uR (p q : subst.subst α × term.term α × term.term α) : Prop :=
  let (sx, c₁, c₂) := p
  let (s, t₁, t₂) := q
  wfs sx ∧ SUBMAP s sx ∧ SUBSET (allvars sx c₁ c₂) (allvars s t₁ t₂) ∧
    pair_count (walkstar.walkstar sx c₁) < pair_count (walkstar.walkstar sx t₁)

/- HOL4: unifDef$ext_s_check s v t = if oc s t v then NONE else SOME (s |+ (v,t)) -/
def ext_s_check (s : subst.subst α) (v : Nat) (t : term.term α) :=
  if walkstar.oc s t v then none else some (FUPDATE s (v, t))

/- HOL4: unifDef$unify, specified for wfs s. -/
opaque unify_unspec (s : subst.subst α) (l r : term.term α) : Option (subst.subst α)

/- HOL4: wfs s ==> (unify s t1 t2 =
    case (walk s t1, walk s t2) of
      (Var v1, Var v2) => SOME if (v1 = v2) then s else (s |+ (v1,Var v2))
    | (Var v1, t2) => ext_s_check s v1 t2
    | (t1, Var v2) => ext_s_check s v2 t1
    | (Pair t1a t1d, Pair t2a t2d) =>
        do sx <- unify s t1a t2a; unify sx t1d t2d od
    | (Const c1, Const c2) => if (c1 = c2) then SOME s else NONE
    | _ => NONE) -/
def unify (s : subst.subst α) (t₁ t₂ : term.term α) : Option (subst.subst α) :=
  WFREC uR (fun recur (m, l, r) =>
    if wfs m then
      match walk.walk m l, walk.walk m r with
      | .Var x, .Var y => some (if x = y then m else FUPDATE m (x, .Var y))
      | .Var x, t | t, .Var x => ext_s_check m x t
      | .Pair a b, .Pair c d => (recur (m, a, c)).bind (fun m' => recur (m', b, d))
      | .Const c, .Const d => if c = d then some m else none
      | _, _ => none
    else unify_unspec m l r) (s, t₁, t₂)

end unifDef
namespace rmfmap

/- HOL4: rmfmap$svwalk sp t = vwalk (sp2fm sp) t -/
def svwalk (sp : spt (term.term α)) := walk.vwalk (fmsp.sp2fm sp)

/- HOL4: rmfmap$swalk sp t = walk (sp2fm sp) t -/
def swalk (sp : spt (term.term α)) := walk.walk (fmsp.sp2fm sp)

/- HOL4: rmfmap$soc sp t v = oc (sp2fm sp) t v -/
def soc (sp : spt (term.term α)) := walkstar.oc (fmsp.sp2fm sp)

/- HOL4: rmfmap$sunify sp t1 t2 = OPTION_MAP fm2sp (unify (sp2fm sp) t1 t2) -/
def sunify (sp : spt (term.term α)) (l r : term.term α) :=
  (unifDef.unify (fmsp.sp2fm sp) l r).map fmsp.fm2sp

end rmfmap
end
