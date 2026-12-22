import CakeML.Aux.M3PartA.PegWellformed
import Lean

noncomputable section
namespace Aux.M3PartA
open HOL peg

def tableExprs : List (κ × pegsym α β γ δ) → HOL.set (pegsym α β γ δ)
  | [] => EMPTY
  | (_,v)::xs => UNION (subexprs v) (tableExprs xs)

theorem table_spec (xs : List (κ × pegsym α β γ δ)) (x) :
    tableExprs xs x ↔ ∃ p ∈ xs, subexprs p.2 x := by
  induction xs with
  | nil => simp [tableExprs,EMPTY]
  | cons p xs ih => cases p; simp [tableExprs,UNION,ih]

theorem lookup_unique [DecidableEq κ] (xs : List (κ × ν)) (h : (xs.map Prod.fst).Nodup)
    {p : κ × ν} (hp : p ∈ xs) (m : fmap κ ν) : FLOOKUP (FUPDATE_LIST m xs) p.1 = some p.2 := by
  induction xs generalizing m with
  | nil => cases hp
  | cons a l ih =>
    rcases a with ⟨k,v⟩
    simp only [List.map_cons,List.nodup_cons] at h
    rcases List.mem_cons.mp hp with rfl | hp
    · rw [show FUPDATE_LIST m ((k,v)::l) = FUPDATE_LIST (FUPDATE m (k,v)) l from rfl]
      have stay (L : List (κ × ν)) (n : fmap κ ν) (hn : k ∉ L.map Prod.fst) :
          FLOOKUP (FUPDATE_LIST n L) k = FLOOKUP n k := by
        induction L generalizing n with
        | nil => rfl
        | cons z L ih =>
          simp only [List.map_cons,List.mem_cons,not_or] at hn
          rw [show FUPDATE_LIST n (z::L) = FUPDATE_LIST (FUPDATE n z) L from rfl,ih _ hn.2]
          simp [FLOOKUP,FUPDATE,hn.1]
      simpa [FLOOKUP,FUPDATE] using stay l (FUPDATE m (k,v)) h.1
    · exact ih h.2 hp _

theorem expr_table (G : peg.peg α β γ δ) [DecidableEq (grammar.inf β)]
    (xs : List (grammar.inf β × pegsym α β γ δ)) (hr : G.rules = FUPDATE_LIST FEMPTY xs)
    (hd : (xs.map Prod.fst).Nodup) :
    Gexprs G = UNION (subexprs G.start) (tableExprs xs) := by
  funext x
  apply propext
  constructor
  · rintro ⟨_,⟨v,rfl,h⟩,hv⟩
    rcases h with rfl | ⟨k,hk⟩
    · exact Or.inl hv
    · rw [hr] at hk
      rcases lookup_mem hk with h | h
      · exact Or.inr ((table_spec _ _).2 ⟨(k,v),h,hv⟩)
      · cases h
  · rintro (h | h)
    · exact ⟨_,⟨_,rfl,Or.inl rfl⟩,h⟩
    · obtain ⟨p,hp,hv⟩ := (table_spec _ _).1 h
      exact ⟨_,⟨_,rfl,Or.inr ⟨p.1,hr ▸ lookup_unique xs hd hp _⟩⟩,hv⟩

inductive Formula where
  | no
  | atom (i : Nat)
  | either (a b : Formula)

def denote (p : Nat → Prop) : Formula → Prop
  | .no => False
  | .atom n => p n
  | .either a b => denote p a ∨ denote p b

def keys : Formula → List Nat
  | .no => []
  | .atom n => [n]
  | .either a b => keys a ++ keys b

theorem formula_keys (p : Nat → Prop) (a : Formula) : denote p a ↔ ∃ k ∈ keys a, p k := by
  induction a with
  | no => simp [denote,keys]
  | atom => simp [denote,keys]
  | either a b ia ib => simp [denote,keys,ia,ib,List.mem_append,or_and_right,exists_or]

def mask : Formula → Nat
  | .no => 0
  | .atom i => 2 ^ i
  | .either a b => mask a ||| mask b

theorem mask_mem (a : Formula) (i : Nat) : (mask a).testBit i = true ↔ i ∈ keys a := by
  induction a with
  | no => simp [mask,keys]
  | atom j => simp [mask,keys,Nat.testBit_two_pow,eq_comm]
  | either a b ia ib => simp [mask,keys,Nat.testBit_or,ia,ib]

theorem formula_equiv (p : Nat → Prop) (a b : Formula)
    (h : mask a = mask b) : denote p a = denote p b := by
  apply propext
  simp only [formula_keys,← mask_mem,h]

open Lean Meta Elab Tactic

structure AtomTable where
  ids : Std.HashMap Expr Nat := {}
  terms : Array Expr := #[]

def reifyFormula (fuel : Nat) (e : Expr) (s : AtomTable) : MetaM (Formula × AtomTable) := do
  match fuel with
  | 0 => throwError "expression nesting limit"
  | n+1 =>
    let e := e.consumeMData
    if e.isConstOf ``False then return (.no,s)
    if e.isAppOfArity ``Or 2 then
      let (a,s) ← reifyFormula n e.appFn!.appArg! s
      let (b,s) ← reifyFormula n e.appArg! s
      return (.either a b,s)
    if let some i := s.ids[e]? then return (.atom i,s)
    let i := s.terms.size
    return (.atom i,⟨s.ids.insert e i,s.terms.push e⟩)

def formulaExpr (ids : Array Nat) : Formula → Expr
  | .no => mkConst ``Formula.no
  | .atom i => mkApp (mkConst ``Formula.atom) (mkNatLit ids[i]!)
  | .either a b => mkApp2 (mkConst ``Formula.either) (formulaExpr ids a) (formulaExpr ids b)

meta def normalizeAction (g : MVarId) (name : Name) (simple : Expr) : TacticM Unit := g.withContext do
  let ty ← whnf (← instantiateMVars (← g.getType))
  let some (_,_,rhs) := ty.eq? | throwError "expected set equality, got {ty.getAppFn}"
  let some f := rhs.find? fun e => e.isLambda && e.bindingBody!.isLambda && !e.hasLooseBVars &&
    (e.find? (·.isConstOf name)).isSome | throwError "action missing"
  let h ← mkFreshExprSyntheticOpaqueMVar (← mkEq f simple)
  setGoals [h.mvarId!]
  evalTactic (← `(tactic| (funext xs ys; cases xs with | nil => rfl | cons a xs => cases xs <;> rfl)))
  let rr ← g.rewrite (← g.getType) (← instantiateMVars h)
  setGoals [← g.replaceTargetEq rr.eNew rr.eqProof]

meta def closeFormula (g : MVarId) : MetaM Unit := g.withContext do
  let target ← instantiateMVars (← g.getType)
  let some (_,lhs,rhs) := target.eq? | throwError "expected equality"
  let (a,s) ← reifyFormula 10000 lhs {}
  let (b,s) ← reifyFormula 10000 rhs s
  let la := (keys a).toArray
  let lb := (keys b).toArray
  let mut ids := Array.range s.terms.size
  let mut missing := #[]
  let root := fun (u : Array Nat) (i : Nat) => Nat.repeat (fun j => u[j]!) u.size i
  for i in Array.range s.terms.size do
    if la.contains i && lb.contains i then continue
    let other := if la.contains i then lb else la
    let mut found := false
    for j in other.toList.eraseDups do
      if ← isDefEq s.terms[i]! s.terms[j]! then
        let lo := root ids i
        let hi := root ids j
        ids := ids.set! (max lo hi) (min lo hi)
        found := true
        break
    unless found do missing := missing.push i
  unless missing.isEmpty do
    throwError "Unmatched subexpression among {missing.size} entries: {s.terms[missing[0]!]!}"
  let arr ← mkListLit (mkSort .zero) s.terms.toList
  let p ← withLocalDeclD `i (mkConst ``Nat) fun i => do
    let val ← mkAppM ``List.getD #[arr,i,mkConst ``False]
    mkLambdaFVars #[i] val
  ids := (Array.range ids.size).map (root ids)
  let a' := formulaExpr ids a
  let b' := formulaExpr ids b
  let h := mkApp4 (mkConst ``formula_equiv) p a' b' (← mkEqRefl (mkApp (mkConst ``mask) a'))
  g.assign h

end Aux.M3PartA
end
