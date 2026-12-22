/-
  Translation of CakeML `candle/standard/syntax/holSyntaxExtraScript.sml` (milestone 2).
  Everything of HOL4 theory `holSyntaxExtra` is in namespace `holSyntaxExtra`; the constructors of
  `dbterm_t` are exported.
  Ancestors: toto comparison ternaryComparisons mlstring holSyntaxLib holSyntax (and misc).
  Notes (details in CONVENTIONS.md, milestone 2):
  * The HOL4 type `dbterm` is `dbterm_t`: the constant `dbterm` has the same name.
  * The overloads `subtype` (`RTC subtype1`), `subterm` (`RTC subterm1`) and `ConstDef` are `abbrev`s;
    `ty1 subtype ty2` is `subtype ty1 ty2`.
  * `fresh` and `fresh_term` are HOL4 `new_specification`s whose specification does not determine
    the value: they are the values of the opaque functions `fresh_pick` and `fresh_term_pick`, which
    give, for each argument, some value that satisfies the specification at that argument whenever
    some value does (nothing else is known about them; ALLOW_OPAQUE.txt).
-/
import CakeML.Candle.Standard.Syntax.HolSyntax
import CakeML.Misc.Misc
import CakeML.Prelude.PredSetExtra
open Classical
set_option linter.unusedVariables false

noncomputable section

namespace holSyntaxExtra
open HOL mlstring holSyntaxLib holSyntax

/- HOL4: Inductive subtype1:
  MEM a args ⇒ subtype1 a (Tyapp name args) -/
inductive subtype1 : type → type → Prop
  | rule {a : type} {args : List type} {name : mlstring} : MEM a args → subtype1 a (Tyapp name args)

/- HOL4: Overload subtype =``RTC subtype1``   (infix subtype) -/
abbrev subtype : type → type → Prop := RTC subtype1

/- HOL4: Inductive subterm1:
  subterm1 t1 (Comb t1 t2) ∧
  subterm1 t2 (Comb t1 t2) ∧
  subterm1 tm (Abs v tm) ∧
  subterm1 v (Abs v tm) -/
inductive subterm1 : term → term → Prop
  | comb1 {t1 t2 : term} : subterm1 t1 (Comb t1 t2)
  | comb2 {t1 t2 : term} : subterm1 t2 (Comb t1 t2)
  | abs_body {tm v : term} : subterm1 tm (Abs v tm)
  | abs_var {tm v : term} : subterm1 v (Abs v tm)

/- HOL4: Overload subterm = ``RTC subterm1``   (infix subterm) -/
abbrev subterm : term → term → Prop := RTC subterm1

/- HOL4: Datatype:
  dbterm =
    dbVar mlstring type
  | dbBound num
  | dbConst mlstring type
  | dbComb dbterm dbterm
  | dbAbs type dbterm
   (Lean name `dbterm_t`: the constant `dbterm` below has the same name) -/
inductive dbterm_t where
  | dbVar : mlstring → type → dbterm_t
  | dbBound : Nat → dbterm_t
  | dbConst : mlstring → type → dbterm_t
  | dbComb : dbterm_t → dbterm_t → dbterm_t
  | dbAbs : type → dbterm_t → dbterm_t
  deriving Inhabited

export dbterm_t (dbVar dbBound dbConst dbComb dbAbs)

/- HOL4: Definition bind_def[simp]:
  (bind v n (dbVar x ty) = if v = (x,ty) then dbBound n else dbVar x ty) ∧
  bind v n (dbBound m) = dbBound m ∧
  bind v n (dbConst x ty) = dbConst x ty ∧
  bind v n (dbComb t1 t2) = dbComb (bind v n t1) (bind v n t2) ∧
  bind v n (dbAbs ty tm) = dbAbs ty (bind v (n+1) tm) -/
def bind (v : mlstring × type) : Nat → dbterm_t → dbterm_t
  | n, dbVar x ty => if v = (x, ty) then dbBound n else dbVar x ty
  | _, dbBound m => dbBound m
  | _, dbConst x ty => dbConst x ty
  | n, dbComb t1 t2 => dbComb (bind v n t1) (bind v n t2)
  | n, dbAbs ty tm => dbAbs ty (bind v (n + 1) tm)

/- HOL4: Definition db_def[simp]:
  db (Var x ty) = dbVar x ty ∧
  db (Const x ty) = dbConst x ty ∧
  db (Comb t1 t2) = dbComb (db t1) (db t2) ∧
  db (Abs v tm) = dbAbs (typeof v) (bind (dest_var v) 0 (db tm)) -/
def db : term → dbterm_t
  | Var x ty => dbVar x ty
  | Const x ty => dbConst x ty
  | Comb t1 t2 => dbComb (db t1) (db t2)
  | Abs v tm => dbAbs (typeof v) (bind (dest_var v) 0 (db tm))

/- HOL4: Definition dbVSUBST_def[simp]:
  dbVSUBST ilist (dbVar x ty) = REV_ASSOCD (dbVar x ty) ilist (dbVar x ty) ∧
  dbVSUBST ilist (dbBound m) = dbBound m ∧
  dbVSUBST ilist (dbConst x ty) = dbConst x ty ∧
  dbVSUBST ilist (dbComb t1 t2) = dbComb (dbVSUBST ilist t1) (dbVSUBST ilist t2) ∧
  dbVSUBST ilist (dbAbs ty t) = dbAbs ty (dbVSUBST ilist t) -/
def dbVSUBST (ilist : List (dbterm_t × dbterm_t)) : dbterm_t → dbterm_t
  | dbVar x ty => REV_ASSOCD (dbVar x ty) ilist (dbVar x ty)
  | dbBound m => dbBound m
  | dbConst x ty => dbConst x ty
  | dbComb t1 t2 => dbComb (dbVSUBST ilist t1) (dbVSUBST ilist t2)
  | dbAbs ty t => dbAbs ty (dbVSUBST ilist t)

/- HOL4: Definition dbVFREE_IN_def[simp]:
  (dbVFREE_IN v (dbVar x ty) ⇔ dbVar x ty = v) ∧
  (dbVFREE_IN v (dbBound n) ⇔ F) ∧
  (dbVFREE_IN v (dbConst x ty) ⇔ dbConst x ty = v) ∧
  (dbVFREE_IN v (dbComb t1 t2) ⇔ (dbVFREE_IN v t1 ∨ dbVFREE_IN v t2)) ∧
  (dbVFREE_IN v (dbAbs ty t) ⇔ dbVFREE_IN v t) -/
def dbVFREE_IN (v : dbterm_t) : dbterm_t → Prop
  | dbVar x ty => dbVar x ty = v
  | dbBound _ => False
  | dbConst x ty => dbConst x ty = v
  | dbComb t1 t2 => dbVFREE_IN v t1 ∨ dbVFREE_IN v t2
  | dbAbs _ t => dbVFREE_IN v t

/- HOL4: Definition dbINST_def[simp]:
  dbINST tyin (dbVar x ty) = dbVar x (TYPE_SUBST tyin ty) ∧
  dbINST tyin (dbBound n) = dbBound n ∧
  dbINST tyin (dbConst x ty) = dbConst x (TYPE_SUBST tyin ty) ∧
  dbINST tyin (dbComb t1 t2) = dbComb (dbINST tyin t1) (dbINST tyin t2) ∧
  dbINST tyin (dbAbs ty t) = dbAbs (TYPE_SUBST tyin ty) (dbINST tyin t) -/
def dbINST (tyin : List (type × type)) : dbterm_t → dbterm_t
  | dbVar x ty => dbVar x (TYPE_SUBST tyin ty)
  | dbBound n => dbBound n
  | dbConst x ty => dbConst x (TYPE_SUBST tyin ty)
  | dbComb t1 t2 => dbComb (dbINST tyin t1) (dbINST tyin t2)
  | dbAbs ty t => dbAbs (TYPE_SUBST tyin ty) (dbINST tyin t)

/- HOL4: Definition dbterm_def[simp]:
  (dbterm env (Var s ty) =
     case find_index (s,ty) env 0 of SOME n => dbBound n | NONE => dbVar s ty) ∧
  (dbterm env (Const s ty) = dbConst s ty) ∧
  (dbterm env (Comb t1 t2) = dbComb (dbterm env t1) (dbterm env t2)) ∧
  (dbterm env (Abs v t) = dbAbs (typeof v) (dbterm ((dest_var v)::env) t)) -/
def dbterm : List (mlstring × type) → term → dbterm_t
  | env, Var s ty =>
    match misc.find_index (s, ty) env 0 with
    | some n => dbBound n
    | none => dbVar s ty
  | _, Const s ty => dbConst s ty
  | env, Comb t1 t2 => dbComb (dbterm env t1) (dbterm env t2)
  | env, Abs v t => dbAbs (typeof v) (dbterm (dest_var v :: env) t)

/- HOL4: Definition bind_list_aux_def[simp]:
  bind_list_aux n [] tm = tm ∧
  bind_list_aux n (v::vs) tm = bind_list_aux (n+1) vs (bind v n tm) -/
def bind_list_aux : Nat → List (mlstring × type) → dbterm_t → dbterm_t
  | _, [], tm => tm
  | n, v :: vs, tm => bind_list_aux (n + 1) vs (bind v n tm)

/- HOL4: Definition bv_names_def[simp]:
  bv_names (Var _ _) = [] ∧
  bv_names (Const _ _) = [] ∧
  bv_names (Comb s t) = bv_names s ++ bv_names t ∧
  bv_names (Abs v t) = (FST(dest_var v))::bv_names t -/
def bv_names : term → List mlstring
  | Var _ _ => []
  | Const _ _ => []
  | Comb s t => bv_names s ++ bv_names t
  | Abs v t => (dest_var v).1 :: bv_names t

/- HOL4: Definition simple_subst_def[simp]:
  (simple_subst ilist (Var x ty) = REV_ASSOCD (Var x ty) ilist (Var x ty)) ∧
  (simple_subst ilist (Const x ty) = Const x ty) ∧
  (simple_subst ilist (Comb t1 t2) = Comb (simple_subst ilist t1) (simple_subst ilist t2)) ∧
  (simple_subst ilist (Abs v tm) =
    Abs v (simple_subst (FILTER (λ(s',s). (s ≠ v)) ilist) tm)) -/
def simple_subst : List (term × term) → term → term
  | ilist, Var x ty => REV_ASSOCD (Var x ty) ilist (Var x ty)
  | _, Const x ty => Const x ty
  | ilist, Comb t1 t2 => Comb (simple_subst ilist t1) (simple_subst ilist t2)
  | ilist, Abs v tm => Abs v (simple_subst (FILTER (fun p => p.2 ≠ v) ilist) tm)

/- HOL4: Definition simple_inst_def[simp]:
  simple_inst tyin (Var x ty) = Var x (TYPE_SUBST tyin ty) ∧
  simple_inst tyin (Const x ty) = Const x (TYPE_SUBST tyin ty) ∧
  simple_inst tyin (Comb s t) = Comb (simple_inst tyin s) (simple_inst tyin t) ∧
  simple_inst tyin (Abs v t) = Abs (simple_inst tyin v) (simple_inst tyin t) -/
def simple_inst (tyin : List (type × type)) : term → term
  | Var x ty => Var x (TYPE_SUBST tyin ty)
  | Const x ty => Const x (TYPE_SUBST tyin ty)
  | Comb s t => Comb (simple_inst tyin s) (simple_inst tyin t)
  | Abs v t => Abs (simple_inst tyin v) (simple_inst tyin t)

/- HOL4: Definition rename_bvars_def:
  rename_bvars names env (Var s ty) = (names, Var (REV_ASSOCD (s,ty) env s) ty) ∧
  rename_bvars names env (Const s ty) = (names, Const s ty) ∧
  (rename_bvars names env (Comb t1 t2) =
     let (names,t1) = rename_bvars names env t1 in
     let (names,t2) = rename_bvars names env t2 in
     (names, Comb t1 t2)) ∧
  (rename_bvars [] env (Abs v tm) =
     let (names, tm) = rename_bvars [] env tm in
     (names, Abs v tm)) ∧
  (rename_bvars (s'::names) env (Abs v tm) =
     let (names,tm) = rename_bvars names ((s',dest_var v)::env) tm in
     (names, Abs (Var s' (typeof v)) tm)) -/
def rename_bvars :
    List mlstring → List (mlstring × (mlstring × type)) → term → List mlstring × term
  | names, env, Var s ty => (names, Var (REV_ASSOCD (s, ty) env s) ty)
  | names, _, Const s ty => (names, Const s ty)
  | names, env, Comb t1 t2 =>
    let (names', t1') := rename_bvars names env t1
    let (names'', t2') := rename_bvars names' env t2
    (names'', Comb t1' t2')
  | [], env, Abs v tm =>
    let (names', tm') := rename_bvars [] env tm
    (names', Abs v tm')
  | s' :: names, env, Abs v tm =>
    let (names', tm') := rename_bvars names ((s', dest_var v) :: env) tm
    (names', Abs (Var s' (typeof v)) tm')

/-- The value of `fresh s`: some string that is not in `s` when `s` is finite, whenever such a
    string exists (opaque: one unknown value per set; see `fresh`). -/
opaque fresh_pick (s : set string) :
    {x : string // (∃ y : string, FINITE s → y ∉ s) → (FINITE s → x ∉ s)} :=
  ⟨Classical.epsilon (fun x : string => FINITE s → x ∉ s), fun h => Classical.epsilon_spec h⟩

/- HOL4: new_specification fresh_def ["fresh"]:
  ⊢ ∀s. FINITE s ⇒ fresh s ∉ s
   (`fresh : string set -> string`; the specification does not fix the value) -/
def fresh (s : set string) : string := (fresh_pick s).val

/-- The value of `fresh_term s tm`: some term satisfying the specification of `fresh_term` at
    `s` and `tm`, whenever one exists (opaque: one unknown value per argument pair). -/
opaque fresh_term_pick (s : set mlstring) (tm : term) :
    {t : term // (∃ t' : term, FINITE s → welltyped tm →
                    welltyped t' ∧ ACONV tm t' ∧ ALL_DISTINCT (bv_names t') ∧
                    DISJOINT (LIST_TO_SET (bv_names t')) s) →
                 (FINITE s → welltyped tm →
                    welltyped t ∧ ACONV tm t ∧ ALL_DISTINCT (bv_names t) ∧
                    DISJOINT (LIST_TO_SET (bv_names t)) s)} :=
  ⟨Classical.epsilon (fun t : term => FINITE s → welltyped tm →
      welltyped t ∧ ACONV tm t ∧ ALL_DISTINCT (bv_names t) ∧ DISJOINT (LIST_TO_SET (bv_names t)) s),
   fun h => Classical.epsilon_spec h⟩

/- HOL4: new_specification fresh_term_def ["fresh_term"]:
  ⊢ ∀s tm.
      FINITE s ⇒
      welltyped tm ⇒
      welltyped (fresh_term s tm) ∧ ACONV tm (fresh_term s tm) ∧
      ALL_DISTINCT (bv_names (fresh_term s tm)) ∧
      DISJOINT (set (bv_names (fresh_term s tm))) s
   (`fresh_term : mlstring set -> term -> term`; the specification does not fix the value) -/
def fresh_term (s : set mlstring) (tm : term) : term := (fresh_term_pick s tm).val

/- HOL4: Definition vfree_in_def:
  vfree_in v tm =
    case tm of
      Abs bv bod => v <> bv /\ vfree_in v bod
    | Comb s t => vfree_in v s \/ vfree_in v t
    | _ => (tm = v) -/
def vfree_in (v : term) : term → Prop
  | Abs bv bod => v ≠ bv ∧ vfree_in v bod
  | Comb s t => vfree_in v s ∨ vfree_in v t
  | Var x ty => Var x ty = v
  | Const x ty => Const x ty = v

end holSyntaxExtra

/-! Termination support for `variant` and `tymatch` (not HOL4 constants). -/
namespace Aux
open HOL mlstring holSyntaxLib holSyntax holSyntaxExtra

/-- The longest name of a variable that occurs in a term. -/
def var_len : term → Nat
  | Var x _ => strlen x
  | Const _ _ => 0
  | Comb s t => max (var_len s) (var_len t)
  | Abs v t => max (var_len v) (var_len t)

/-- The longest name of a variable that occurs in a list of terms. -/
def var_len_list : List term → Nat
  | [] => 0
  | a :: l => max (var_len a) (var_len_list l)

/-- The length of the name of a variable (0 for other terms). -/
def var_name_len : term → Nat
  | Var x _ => strlen x
  | _ => 0

theorem vfree_in_var_len {s : mlstring} {ty : type} :
    ∀ (t : term), vfree_in (Var s ty) t → strlen s ≤ var_len t
  | Var x ty', h => by
    simp only [vfree_in] at h
    injection h with h1 h2
    rw [h1]; simp [var_len]
  | Const x ty', h => by simp [vfree_in] at h
  | Comb a b, h => by
    simp only [vfree_in] at h
    simp only [var_len]
    rcases h with h | h
    · exact Nat.le_trans (vfree_in_var_len a h) (Nat.le_max_left _ _)
    · exact Nat.le_trans (vfree_in_var_len b h) (Nat.le_max_right _ _)
  | Abs v b, h => by
    simp only [vfree_in] at h
    simp only [var_len]
    exact Nat.le_trans (vfree_in_var_len b h.2) (Nat.le_max_right _ _)

theorem EXISTS_vfree_in_var_len {s : mlstring} {ty : type} :
    ∀ (avoid : List term), EXISTS (vfree_in (Var s ty)) avoid → strlen s ≤ var_len_list avoid
  | [], h => by simp [EXISTS] at h
  | a :: l, h => by
    simp only [EXISTS] at h
    simp only [var_len_list]
    rcases h with h | h
    · exact Nat.le_trans (vfree_in_var_len a h) (Nat.le_max_left _ _)
    · exact Nat.le_trans (EXISTS_vfree_in_var_len l h) (Nat.le_max_right _ _)

theorem strlen_mlit_prime : strlen (mlit "'") = 1 := by
  simp [mlit, strlen, HOL.lit]
  decide

mutual
/-- Size of a type (number of type constructors and variables). -/
def type_sz : type → Nat
  | Tyvar _ => 1
  | Tyapp _ args => 1 + types_sz args
/-- Size of a list of types. -/
def types_sz : List type → Nat
  | [] => 0
  | t :: ts => type_sz t + types_sz ts
end

theorem types_sz_append : ∀ (l1 l2 : List type), types_sz (l1 ++ l2) = types_sz l1 + types_sz l2
  | [], l2 => by simp [types_sz]
  | t :: l1, l2 => by
    simp only [List.cons_append, types_sz, types_sz_append l1 l2]
    omega

theorem types_sz_lt_cons (t : type) (l : List type) : types_sz l < types_sz (t :: l) := by
  cases t <;> simp only [types_sz, type_sz] <;> omega

end Aux

namespace holSyntaxExtra
open HOL mlstring holSyntaxLib holSyntax

/- HOL4: Definition variant_def:
  variant avoid v =
    if EXISTS (vfree_in v) avoid then
    case v of
       Var s ty => variant avoid (Var(s ^ «'») ty)
    | _ => v else v
   Lean termination measure: `Aux.var_len_list avoid + 1 - Aux.var_name_len v` (a variable that is
   free in some term of `avoid` has a name no longer than `Aux.var_len_list avoid`). -/
def variant (avoid : List term) (v : term) : term :=
  if h : EXISTS (vfree_in v) avoid then
    match hv : v with
    | Var s ty => variant avoid (Var (strcat s (mlit "'")) ty)
    | Const _ _ => v
    | Comb _ _ => v
    | Abs _ _ => v
  else v
termination_by Aux.var_len_list avoid + 1 - Aux.var_name_len v
decreasing_by
  subst hv
  have h1 := Aux.EXISTS_vfree_in_var_len avoid h
  simp only [Aux.var_name_len, strlen_strcat, Aux.strlen_mlit_prime]
  omega

/- HOL4: Definition subtract_def:
  subtract l1 l2 = FILTER (\t. ~(MEM t l2)) l1 -/
def subtract {α : Type} (l1 l2 : List α) : List α := FILTER (fun t => ¬ MEM t l2) l1

/- HOL4: Definition insert_def:
  insert x l = if MEM x l then l else x::l -/
def insert {α : Type} (x : α) (l : List α) : List α := if MEM x l then l else x :: l

/- HOL4: Definition itlist_def:
  itlist f l b =
    case l of
      [] => b
    | (h::t) => f h (itlist f t b) -/
def itlist {α β : Type} (f : α → β → β) : List α → β → β
  | [], b => b
  | h :: t, b => f h (itlist f t b)

/- HOL4: Definition union_def:
  union l1 l2 = itlist insert l1 l2 -/
def union {α : Type} (l1 l2 : List α) : List α := itlist holSyntaxExtra.insert l1 l2

/- HOL4: Definition frees_def:
  frees tm =
    case tm of
      Var _ _ => [tm]
    | Const _ _ => []
    | Abs bv bod => subtract (frees bod) [bv]
    | Comb s t => union (frees s) (frees t) -/
def frees : term → List term
  | Var x ty => [Var x ty]
  | Const _ _ => []
  | Abs bv bod => subtract (frees bod) [bv]
  | Comb s t => holSyntaxExtra.union (frees s) (frees t)

/- HOL4: Overload ConstDef = ``λx t. ConstSpec [(x,t)] (Var x (typeof t) === t)`` -/
abbrev ConstDef (x : mlstring) (t : term) : update := ConstSpec [(x, t)] (equation (Var x (typeof t)) t)

/- HOL4: Definition types_in_def[simp]:
  types_in (Var x ty) = {ty} ∧
  types_in (Const c ty) = {ty} ∧
  types_in (Comb t1 t2) = types_in t1 ∪ types_in t2 ∧
  types_in (Abs v t) = types_in v ∪ types_in t -/
def types_in : term → set type
  | Var _ ty => INSERT ty EMPTY
  | Const _ ty => INSERT ty EMPTY
  | Comb t1 t2 => UNION (types_in t1) (types_in t2)
  | Abs v t => UNION (types_in v) (types_in t)

/- HOL4: Definition tymatch_def:
  (tymatch [] [] sids = SOME sids) ∧
  (tymatch [] _ _ = NONE) ∧
  (tymatch _ [] _ = NONE) ∧
  (tymatch (Tyvar name::ps) (ty::obs) sids =
   let (s,ids) = sids in
   let v = REV_ASSOCD (Tyvar name) s (Tyvar name) in
   case if v = Tyvar name then
          if MEM name ids then SOME v else NONE
        else SOME v
   of NONE => if v=ty then tymatch ps obs (s,name::ids) else tymatch ps obs ((ty,v)::s,ids)
    | SOME ty1 => if ty1=ty then tymatch ps obs sids else NONE) ∧
  (tymatch (Tyapp c1 a1::ps) (Tyapp c2 a2::obs) sids =
   if c1=c2 then tymatch (a1++ps) (a2++obs) sids else NONE) ∧
  (tymatch _ _ _ = NONE)
   Lean termination measure: `Aux.types_sz` of the first argument. -/
def tymatch :
    List type → List type → List (type × type) × List mlstring →
      Option (List (type × type) × List mlstring)
  | [], [], sids => some sids
  | [], _, _ => none
  | _, [], _ => none
  | Tyvar name :: ps, ty :: obs, sids =>
    let s := sids.1
    let ids := sids.2
    let v := REV_ASSOCD (Tyvar name) s (Tyvar name)
    match (if v = Tyvar name then (if MEM name ids then some v else none) else some v) with
    | none => if v = ty then tymatch ps obs (s, name :: ids) else tymatch ps obs ((ty, v) :: s, ids)
    | some ty1 => if ty1 = ty then tymatch ps obs sids else none
  | Tyapp c1 a1 :: ps, Tyapp c2 a2 :: obs, sids =>
    if c1 = c2 then tymatch (a1 ++ ps) (a2 ++ obs) sids else none
  | _, _, _ => none
termination_by l1 _ _ => Aux.types_sz l1
decreasing_by
  all_goals simp_wf
  all_goals simp only [Aux.types_sz, Aux.type_sz, Aux.types_sz_append]
  all_goals omega

/- HOL4: Definition arities_match_def:
  (arities_match [] [] ⇔ T) ∧
  (arities_match [] _ ⇔ F) ∧
  (arities_match _ [] ⇔ F) ∧
  (arities_match (Tyapp c1 a1::xs) (Tyapp c2 a2::ys) ⇔
   ((c1 = c2) ⇒ arities_match a1 a2) ∧ arities_match xs ys) ∧
  (arities_match (_::xs) (_::ys) ⇔ arities_match xs ys)
   Lean termination measure: `Aux.types_sz` of the first argument. -/
def arities_match : List type → List type → Prop
  | [], [] => True
  | [], _ => False
  | _, [] => False
  | Tyapp c1 a1 :: xs, Tyapp c2 a2 :: ys => (c1 = c2 → arities_match a1 a2) ∧ arities_match xs ys
  | _ :: xs, _ :: ys => arities_match xs ys
termination_by l1 _ => Aux.types_sz l1
decreasing_by
  all_goals simp_wf
  all_goals first
    | exact Aux.types_sz_lt_cons _ _
    | (simp only [Aux.types_sz, Aux.type_sz]; omega)

/- HOL4: Definition match_type_def:
  match_type ty1 ty2 = OPTION_MAP FST (tymatch [ty1] [ty2] ([],[])) -/
def match_type (ty1 ty2 : type) : Option (List (type × type)) :=
  OPTION_MAP Prod.fst (tymatch [ty1] [ty2] ([], []))

end holSyntaxExtra

namespace Aux.PartA
open HOL
theorem rtcAppend {α : Type} {R : α → α → Prop} {x y z : α}
    (h : RTC R x y) (k : RTC R y z) : RTC R x z := by
  induction h with
  | refl => exact k
  | step a b c hab _ ih => exact .step a b z hab (ih k)

theorem rtcLast {α : Type} {R : α → α → Prop} {x z : α} :
    RTC R x z ↔ x = z ∨ ∃ y, RTC R x y ∧ R y z := by
  constructor
  · intro h
    induction h with
    | refl => exact Or.inl rfl
    | step a b c hab _ ih =>
      rcases ih with rfl | ⟨y, hy, hc⟩
      · exact Or.inr ⟨a, .refl _, hab⟩
      · exact Or.inr ⟨y, .step _ _ _ hab hy, hc⟩
  · rintro (rfl | ⟨y, h, k⟩)
    · exact .refl _
    · exact rtcAppend h (.step _ _ _ k (.refl _))

theorem everyMem {α : Type} {P : α → Prop} {l : List α} :
    EVERY P l ↔ ∀ x ∈ l, P x := by
  induction l <;> simp_all [EVERY]

theorem existsMem {α : Type} {P : α → Prop} {l : List α} :
    EXISTS P l ↔ ∃ x ∈ l, P x := by
  induction l <;> simp_all [EXISTS]

open holSyntax mlstring holSyntaxExtra holSyntaxLib

theorem alphaRefl {α : Type} (t : α) {e : List (α × α)}
    (h : EVERY (UNCURRY (fun a b => a = b)) e) : ALPHAVARS e (t,t) := by
  induction e with
  | nil => rfl
  | cons p e ih =>
    rcases p with ⟨a,b⟩
    have he : a = b := h.1
    subst b
    by_cases ha : a = t
    · subst a; exact Or.inl rfl
    · exact Or.inr ⟨ha,ha,ih h.2⟩

theorem alphaSwap {α : Type} (e : List (α × α)) (a b : α) (h : ALPHAVARS e (a,b)) :
    ALPHAVARS (MAP (fun p : α × α => (p.2,p.1)) e) (b,a) := by
  induction e with
  | nil => exact Eq.symm h
  | cons p e ih =>
    rcases h with hp | ⟨h1,h2,ht⟩
    · subst p; exact Or.inl rfl
    · exact Or.inr ⟨h2,h1,ih ht⟩

theorem alphaCompose (e : List (term × term)) (a b c : term) (vs : List term)
    (len : vs.length = e.length) (h1 : ALPHAVARS e (a,b))
    (h2 : ALPHAVARS (ZIP (MAP Prod.snd e,vs)) (b,c)) :
    ALPHAVARS (ZIP (MAP Prod.fst e,vs)) (a,c) := by
  induction e generalizing vs with
  | nil =>
    have : vs = [] := List.length_eq_zero_iff.mp len
    subst vs; simp only [ZIP, MAP, List.map_nil, ALPHAVARS] at *; exact h1.trans h2
  | cons p e ih =>
    rcases p with ⟨x,y⟩
    cases vs with
    | nil => simp at len
    | cons z vs =>
      simp only [ZIP, MAP, List.map_cons, ALPHAVARS, Prod.mk.injEq] at *
      grind

theorem submapLookup {α β : Type} [Nonempty β] {f g : fmap α β}
    (h : SUBMAP f g) {k v} (hv : FLOOKUP f k = some v) : FLOOKUP g k = some v := by
  change f.look k = some v at hv
  have hf : FDOM f k := by simp [FDOM, hv]
  obtain ⟨hg,eq⟩ := h k hf
  cases he : FLOOKUP g k <;> simp_all [FDOM, FAPPLY, FLOOKUP]

theorem totOrdLT {α : Type} {r : α → α → Prop} (h : StrongLinearOrder r) :
    TotOrd (TO_of_LinearOrder r) := by
  rcases h with ⟨⟨hi,ht⟩,hc⟩
  unfold TotOrd TO_of_LinearOrder
  simp only [irreflexive] at hi
  simp only [transitive] at ht
  simp only [trichotomous] at hc
  grind

theorem filterMem {α : Type} (p : α → Prop) (l : List α) (x : α) :
    MEM x (FILTER p l) ↔ MEM x l ∧ p x := by
  induction l with
  | nil => simp [FILTER, MEM]
  | cons a l ih =>
    rw [FILTER]; split <;> simp_all [MEM] <;> grind

theorem congrTwo {α β γ : Type} (f : α → β → γ) {a a' b b'} (h : a = a') (k : b = b') :
    f a b = f a' b' := by cases h; cases k; rfl

theorem fmapDomList {α β : Type} (l : List (α × β)) (x : α) :
    x ∈ FDOM (alist_to_fmap l) ↔ x ∈ l.map Prod.fst := by
  change ((alist_to_fmap l).look x).isSome = true ↔ _
  induction l with
  | nil => simp [alist_to_fmap,FEMPTY]
  | cons p l ih =>
    by_cases h : x = p.1 <;> simp_all [alist_to_fmap, FUPDATE]

theorem disjointForall {α : Type} (s t : set α) :
    DISJOINT s t ↔ ∀ x, s x → ¬ t x := by
  constructor
  · intro h x hs ht
    exact Eq.mp (congrFun h x) ⟨hs,ht⟩
  · intro h
    funext x
    apply propext
    exact ⟨fun hh => h x hh.1 hh.2, False.elim⟩

theorem alistSub {α β : Type} [Nonempty β] (l m : List (α × β))
    (h : DISJOINT (FDOM (alist_to_fmap l)) (FDOM (alist_to_fmap m))) :
    SUBMAP (alist_to_fmap m) (alist_to_fmap (l ++ m)) := by
  intro x hx
  have hn : x ∉ l.map Prod.fst :=
    fun he => (disjointForall _ _).mp h _ ((fmapDomList ..).mpr he) hx
  have keep : (alist_to_fmap (l ++ m)).look x = (alist_to_fmap m).look x := by
    induction l with
    | nil => rfl
    | cons p l ih =>
      have hh : x ≠ p.1 ∧ x ∉ l.map Prod.fst := by simpa using hn
      simp only [List.cons_append, alist_to_fmap, List.foldr_cons, FUPDATE, if_neg hh.1]
      apply ih
      · apply (disjointForall _ _).mpr
        intro k hk
        exact (disjointForall _ _).mp h k ((fmapDomList ..).mpr
          (List.mem_cons_of_mem _ ((fmapDomList ..).mp hk)))
      · exact hh.2
  exact ⟨by simpa [FDOM,keep] using hx, by simp [FAPPLY,keep]⟩

theorem updateSubmaps {u : update} {c : List update}
    (h : DISJOINT (FDOM (alist_to_fmap (consts_of_upd u))) (FDOM (ctxt_tmsof c)) ∧
         DISJOINT (FDOM (alist_to_fmap (types_of_upd u))) (FDOM (ctxt_tysof c))) :
    SUBMAP (ctxt_tmsof c) (ctxt_tmsof (u::c)) ∧ SUBMAP (ctxt_tysof c) (ctxt_tysof (u::c)) :=
  ⟨alistSub _ _ h.1, alistSub _ _ h.2⟩

theorem revMapSub (i j : List (type × type)) (x : mlstring) :
    TYPE_SUBST j (REV_ASSOCD (Tyvar x) i (Tyvar x)) =
    REV_ASSOCD (Tyvar x) (MAP (PAIR_MAP (TYPE_SUBST j) I) i ++ j) (Tyvar x) := by
  induction i with
  | nil => simp [TYPE_SUBST,REV_ASSOCD]
  | cons p i ih =>
    by_cases h : p.2 = Tyvar x <;> simp_all [REV_ASSOCD,MAP,PAIR_MAP,I]

theorem tyvarsAppMem (c : mlstring) (args : List type) (x : mlstring) :
    MEM x (tyvars (Tyapp c args)) ↔ ∃ t ∈ args, MEM x (tyvars t) := by
  rw [tyvars, MEM_FOLDR_LIST_UNION]
  simp [MEM]

theorem dbVarEq (t : term) (x : mlstring) (ty : type) : db t = dbVar x ty ↔ t = Var x ty := by
  cases t <;> simp [db]

theorem dbConstEq (t : term) (x : mlstring) (ty : type) : db t = dbConst x ty ↔ t = Const x ty := by
  cases t <;> simp [db]

theorem ltLists (l m : List type) : type_lt_LLEX l m ↔ LLEX type_lt l m := by
  induction l generalizing m with
  | nil =>
    cases m with
    | nil => constructor <;> intro h; cases h; exact (h rfl).elim
    | cons => exact ⟨fun _ => by simp [LLEX], fun _ => .nil⟩
  | cons a l ih =>
    cases m with
    | nil => constructor <;> intro h <;> cases h
    | cons b m =>
      constructor
      · intro h
        cases h with
        | head h => simp [LLEX,h]
        | tail h => simp [LLEX,(ih _).mp h]
      · intro h
        by_cases ha : type_lt a b
        · exact .head ha
        · by_cases he : a = b
          · subst b; exact .tail ((ih _).mpr (by simpa [LLEX,ha] using h))
          · simp [LLEX,ha,he] at h

theorem nameIrrefl (x : mlstring) : ¬ mlstring_lt x x := by
  have hh : ∀ n k, compare_aux x x EQUAL k n = EQUAL := by
    intro n
    induction n with
    | zero => intro k; rw [compare_aux]; simp
    | succ n ih => intro k; rw [compare_aux]; simp [char_lt,ih]
  simp [mlstring_lt,mlstring.compare,hh]

theorem submapTrans {α β : Type} [Nonempty β] {f g k : fmap α β}
    (h : SUBMAP f g) (j : SUBMAP g k) : SUBMAP f k := by
  intro x hx
  obtain ⟨hg,he⟩ := h _ hx
  obtain ⟨hk,he'⟩ := j _ hg
  exact ⟨hk,he.trans he'⟩

theorem okFun {s : tysig} (hf : FLOOKUP s (mlit "fun") = some 2) (a b : holSyntax.type) :
    type_ok s (Fun a b) ↔ type_ok s a ∧ type_ok s b := by
  simp [Fun,type_ok,hf,EVERY,LENGTH]

theorem okEqual {s : sig} (hs : is_std_sig s) (t : holSyntax.type) :
    term_ok s (holSyntax.Equal t) ↔ type_ok s.1 t := by
  constructor
  · rintro ⟨_,_,ht,_⟩
    exact ((okFun hs.1 ..).mp ht).1
  · intro ht
    refine ⟨_, hs.2.2, (okFun hs.1 ..).mpr ⟨ht, (okFun hs.1 ..).mpr ⟨ht, ?_⟩⟩, ?_⟩
    · simp [holSyntax.Bool,type_ok,hs.2.1,EVERY,LENGTH]
    · refine ⟨[(t,Tyvar (mlit "A"))], ?_⟩
      simp [Fun,holSyntax.Bool,TYPE_SUBST,REV_ASSOCD,MAP]

theorem elGet {α : Type} [Nonempty α] (l : List α) (i : Nat) (h : i < l.length) :
    EL i l = l[i] := by
  induction l generalizing i with
  | nil => simp at h
  | cons a l ih => cases i with
    | zero => rfl
    | succ i => exact ih _ (by simpa using h)

theorem finiteWithin {α : Type} (s : set α) (l : List α) (h : ∀ x, s x → x ∈ l) :
    FINITE s := by
  apply Aux.FINITE_of_list (FILTER s l)
  intro x
  rw [show (x ∈ FILTER s l) ↔ _ from filterMem s l x]
  exact ⟨fun hx => ⟨h x hx,hx⟩,And.right⟩

theorem finiteNames (s : set string) (h : FINITE s) : ∃ x, x ∉ s := by
  obtain ⟨l, hl⟩ := (Aux.FINITE_iff _).mp h
  let n := (l.map List.length).sum + 1
  refine ⟨List.replicate n default, fun hx => ?_⟩
  have hm := (hl _).mp hx
  have bound : ∀ (s : string) (l : List string), s ∈ l → s.length ≤ (l.map List.length).sum := by
    intro s l
    induction l with
    | nil => simp
    | cons a l ih => simp; rintro (rfl|hm) <;> first | omega | exact Nat.le_trans (ih hm) (Nat.le_add_left ..)
  have := bound _ _ hm
  simp [n] at this
  omega

theorem freshOut {s : set string} (h : FINITE s) : fresh s ∉ s :=
  (fresh_pick s).property (let ⟨x,hx⟩ := finiteNames s h; ⟨x,fun _ => hx⟩) h

theorem pairVars (l : List term) : FINITE (fun p : mlstring × holSyntax.type =>
    ∃ x ty, (x,ty) = p ∧ MEM (Var x ty) l) := by
  apply finiteWithin _ (l.map dest_var)
  rintro _ ⟨x,ty,rfl,h⟩
  exact List.mem_map.mpr ⟨Var x ty,h,rfl⟩

theorem zipFree {e : List (term × term)} {a b v : term} (h : ALPHAVARS e (a,b)) :
    (a = v ∧ ¬ ∃ y, MEM (v,y) e) ↔ (b = v ∧ ¬ ∃ y, MEM (y,v) e) := by
  induction e with
  | nil => change a = b at h; simp [h,MEM]
  | cons p e ih =>
    rcases p with ⟨s,t⟩
    rcases h with he | ⟨hs,ht,h⟩
    · cases he; simp [MEM]; grind
    · specialize ih h
      simp only [MEM,List.mem_cons,Prod.mk.injEq] at *
      grind

theorem noCompareSelf {α : Type} (cmp : α → α → ordering) (h : TotOrd cmp) (x y : α) :
    flip_ord (cmp x y) = cmp y x := by
  have he := h.1 x y
  have he' := h.1 y x
  have hg := h.2.1 x y
  have hg' := h.2.1 y x
  cases c : cmp x y <;> cases d : cmp y x <;> simp_all [flip_ord,invert_comparison] <;> grind

theorem typedSub (l : List (term × term))
    (h : ∀ s s', MEM (s',s) l → ∃ x ty, s = Var x ty ∧ has_type s' ty) (x : mlstring) (ty : holSyntax.type) :
    has_type (REV_ASSOCD (Var x ty) l (Var x ty)) ty := by
  rcases REV_ASSOCD_MEM l (Var x ty) (Var x ty) with hm|he
  · obtain ⟨_,_,he,ht⟩ := h _ _ hm
    cases he; exact ht
  · rw [he]; exact .var

theorem typedSubFilter {l : List (term × term)} (p : term × term → Prop)
    (h : ∀ s s', MEM (s',s) l → ∃ x ty, s = Var x ty ∧ has_type s' ty) :
    ∀ s s', MEM (s',s) (FILTER p l) → ∃ x ty, s = Var x ty ∧ has_type s' ty :=
  fun _ _ hm => h _ _ ((filterMem ..).mp hm).1

theorem disjointAppendDistinct {α : Type} (l m : List α) (hl : ALL_DISTINCT l) (hm : ALL_DISTINCT m)
    (hd : DISJOINT (LIST_TO_SET l) (LIST_TO_SET m)) : ALL_DISTINCT (l ++ m) := by
  induction l with
  | nil => exact hm
  | cons x l ih =>
    have hh := (disjointForall ..).mp hd
    exact ⟨fun h => (List.mem_append.mp h).elim hl.1 (hh x (List.mem_cons_self ..)),
      ih hl.2 ((disjointForall ..).mpr fun y hy => hh y (List.mem_cons_of_mem _ hy))⟩

theorem disjointUpdate :
    ∀ (upd : update) (ctxt : List update), updates upd ctxt →
      DISJOINT (FDOM (alist_to_fmap (consts_of_upd upd))) (FDOM (ctxt_tmsof ctxt)) ∧
      DISJOINT (FDOM (alist_to_fmap (types_of_upd upd))) (FDOM (ctxt_tysof ctxt)) := by
  intro u ctx h
  cases h <;> constructor <;> apply (Aux.PartA.disjointForall ..).mpr <;> intro x hx hx' <;>
    have hx := (Aux.PartA.fmapDomList ..).mp hx <;>
    change _ ∈ FDOM _ at hx' <;>
    simp_all [types_of_upd,consts_of_upd,MAP,MEM,List.map_map, Function.comp_def] <;> grind

theorem distinctUpdate :
    ∀ (upd : update) (ctxt : List update), updates upd ctxt →
      ALL_DISTINCT (MAP Prod.fst (consts_of_upd upd)) ∧ ALL_DISTINCT (MAP Prod.fst (types_of_upd upd)) := by
  intro u ctx hu
  cases hu <;> simp_all [types_of_upd,consts_of_upd,ALL_DISTINCT,MAP,List.map_map,Function.comp_def]

theorem disjointKeys :
    ∀ (upd : update) (ctxt : List update), updates upd ctxt →
      DISJOINT (LIST_TO_SET (MAP Prod.fst (types_of_upd upd))) (LIST_TO_SET (MAP Prod.fst (type_list ctxt))) ∧
      DISJOINT (LIST_TO_SET (MAP Prod.fst (consts_of_upd upd))) (LIST_TO_SET (MAP Prod.fst (const_list ctxt))) := by
  intro u ctx h
  obtain ⟨hc,ht⟩ := disjointUpdate u ctx h
  constructor <;> apply (Aux.PartA.disjointForall ..).mpr <;> intro x hx hx'
  · exact (Aux.PartA.disjointForall ..).mp ht x ((Aux.PartA.fmapDomList ..).mpr hx) ((Aux.PartA.fmapDomList ..).mpr hx')
  · exact (Aux.PartA.disjointForall ..).mp hc x ((Aux.PartA.fmapDomList ..).mpr hx) ((Aux.PartA.fmapDomList ..).mpr hx')

theorem llexTri {α : Type} {r : α → α → Prop} (l m : List α)
    (h : ∀ a ∈ l, ∀ b, r a b ∨ r b a ∨ a = b) :
    LLEX r l m ∨ LLEX r m l ∨ l = m := by
  induction l generalizing m with
  | nil => cases m <;> simp [LLEX]
  | cons a l ih =>
    cases m with
    | nil => simp [LLEX]
    | cons b m =>
      have hh := h a (List.mem_cons_self ..) b
      have ht := ih m (fun x hx => h x (List.mem_cons_of_mem _ hx))
      simp only [LLEX,List.cons.injEq]; grind

theorem llexTrans {α : Type} {r : α → α → Prop} (l m n : List α)
    (h : ∀ a ∈ l, ∀ b c, r a b → r b c → r a c) :
    LLEX r l m → LLEX r m n → LLEX r l n := by
  induction l generalizing m n with
  | nil => cases m <;> cases n <;> simp [LLEX]
  | cons a l ih =>
    cases m with
    | nil => simp [LLEX]
    | cons b m =>
      cases n with
      | nil => simp [LLEX]
      | cons c n =>
        have hh := h a (List.mem_cons_self ..) b c
        have ht := ih m n (fun x hx => h x (List.mem_cons_of_mem _ hx))
        simp only [LLEX]; grind

theorem cmpEqLess (a b : ordering) (he : a = EQUAL ↔ b = EQUAL) (hl : a = LESS ↔ b = LESS) : a = b := by
  cases a <;> cases b <;> simp_all

theorem cmpSpec {α : Type} (r : α → α → Prop) (h : irreflexive r) (x y : α) :
    (TO_of_LinearOrder r x y = EQUAL ↔ x = y) ∧ (TO_of_LinearOrder r x y = LESS ↔ r x y) := by
  by_cases he : x = y
  · subst y; simp [TO_of_LinearOrder,h x]
  · by_cases hr : r x y <;> simp [TO_of_LinearOrder,he,hr]

theorem listCmpSpec {α : Type} {r : α → α → Prop} {c : α → α → ordering}
    (h : ∀ x y, (c x y = EQUAL ↔ x = y) ∧ (c x y = LESS ↔ r x y)) (l m : List α) :
    (list_cmp c l m = EQUAL ↔ l = m) ∧ (list_cmp c l m = LESS ↔ LLEX r l m) := by
  induction l generalizing m with
  | nil => cases m <;> simp [list_cmp,list_compare,LLEX]
  | cons a l ih =>
    cases m with
    | nil => simp [list_cmp,list_compare,LLEX]
    | cons b m =>
      have hh := h a b
      have ht := ih m
      cases he : c a b <;> simp only [list_cmp,list_compare,he,LLEX,List.cons.injEq] <;> grind

theorem pairCmpSpec {α β : Type} {r : α → α → Prop} {s : β → β → Prop}
    {c : α → α → ordering} {d : β → β → ordering}
    (h : ∀ x y, (c x y = EQUAL ↔ x = y) ∧ (c x y = LESS ↔ r x y))
    (k : ∀ x y, (d x y = EQUAL ↔ x = y) ∧ (d x y = LESS ↔ s x y)) (a b : α × β) :
    (pair_cmp c d a b = EQUAL ↔ a = b) ∧ (pair_cmp c d a b = LESS ↔ LEX r s a b) := by
  rcases a with ⟨x,u⟩; rcases b with ⟨y,v⟩
  have hh := h x y
  have ht := k u v
  cases he : c x y <;> simp only [pair_cmp,pair_compare,he,LEX,Prod.mk.injEq] <;> grind

theorem stringCmpSpec (x y : mlstring) :
    (mlstring.compare x y = EQUAL ↔ x = y) ∧ (mlstring.compare x y = LESS ↔ mlstring_lt x y) :=
  ⟨TotOrd_compare.1 x y,Iff.rfl⟩

theorem termCmpReflOrder {α : Type} (c : α → α → ordering) (h : TotOrd c) (a b d : α)
    (h1 : c a b ≠ GREATER) (h2 : c b d ≠ GREATER) :
    c a d ≠ GREATER ∧ (c a b = LESS ∨ c b d = LESS → c a d = LESS) := by
  have he := h.1 a b
  have he' := h.1 b d
  have ht := h.2.2 a b d
  cases ha : c a b <;> cases hb : c b d <;> simp_all <;> grind

theorem ordaCases (refl : ∀ e t, EVERY (UNCURRY (fun a b : term => a = b)) e → orda e t t = EQUAL) :
    ∀ (env : List (term × term)) (t1 t2 : term), orda env t1 t2 =
      match t1, t2 with
      | Var _ _, Var _ _ => ordav env t1 t2
      | Var _ _, Const _ _ => LESS
      | Var _ _, Comb _ _ => LESS
      | Var _ _, Abs _ _ => LESS
      | Const _ _, Var _ _ => GREATER
      | Const _ _, Const _ _ => term_cmp t1 t2
      | Const _ _, Comb _ _ => LESS
      | Const _ _, Abs _ _ => LESS
      | Comb _ _, Var _ _ => GREATER
      | Comb _ _, Const _ _ => GREATER
      | Comb s1 t1', Comb s2 t2' =>
        let c := orda env s1 s2
        if c ≠ EQUAL then c else orda env t1' t2'
      | Comb _ _, Abs _ _ => LESS
      | Abs _ _, Var _ _ => GREATER
      | Abs _ _, Const _ _ => GREATER
      | Abs _ _, Comb _ _ => GREATER
      | Abs s1 t1', Abs s2 t2' =>
        let c := type_cmp (typeof s1) (typeof s2)
        if c ≠ EQUAL then c else orda ((s1, s2) :: env) t1' t2' := by
  intro e t u
  rw [orda.eq_def]
  split
  · rename_i h
    rcases h with ⟨rfl,rfl⟩
    cases t <;> simp [ordav,term_cmp,type_cmp,TO_of_LinearOrder]
    all_goals try split
    all_goals symm; apply refl; first | trivial | exact ⟨rfl,trivial⟩
  · cases t <;> cases u <;> rfl

theorem originMono {a b : term} (h : subterm a b) (u : holSyntax.type) :
    u ∈ types_in a → u ∈ types_in b := by
  induction h with
  | refl => exact id
  | step a b c hab _ ih =>
    intro hu
    apply ih
    cases hab <;> first | exact Or.inl hu | exact Or.inr hu

theorem primeVariant (t : term) (avoid : List term) (x : mlstring) (ty : holSyntax.type)
    (he : ∀ n, EXISTS (vfree_in (Var n ty)) avoid ↔ VFREE_IN (Var n ty) t) :
    variant avoid (Var x ty) = Var (VARIANT t (explode x) ty) ty := by
  let name := fun k => implode (explode x ++ GENLIST (K (chr '\'')) k)
  let n := VARIANT_PRIMES t (explode x) ty
  have hz : name 0 = x := by simp [name,GENLIST,implode_explode]
  have hs (k) : strcat (name k) (mlit "'") = name (k+1) := by
    have sn : ∀ l : string, SNOC (chr '\'') l = l ++ [chr '\''] := by
      intro l; induction l <;> simp_all [SNOC]
    simp [name,mlit,Aux.PD_strcat_implode,GENLIST,K,sn,List.append_assoc]
    rfl
  have spec : ¬VFREE_IN (Var (name n) ty) t ∧
      ∀ m, m < n → ¬¬ VFREE_IN (Var (name m) ty) t :=
    Aux.PD_LEAST_spec _ (PRIMED_NAME_EXISTS (explode x) ty t)
  suffices ∀ j k, k+j = n → variant avoid (Var (name k) ty) = Var (name n) ty by
    simpa only [hz] using this n 0 (Nat.zero_add _)
  intro j
  induction j with
  | zero =>
    rintro k hk; have hh : k = n := by omega
    subst k
    rw [variant]
    simp [show ¬ EXISTS (vfree_in (Var (name n) ty)) avoid from fun hh => spec.1 ((he _).mp hh)]
  | succ j ih =>
    intro k hk
    have hv := (he _).mpr (Classical.byContradiction (spec.2 k (by omega)))
    rw [variant]
    simpa [hv,hs] using ih (k+1) (by omega)

theorem fuelEnumerates {α : Type} [Nonempty α] (n : Nat) (s : set α) (l : List α)
    (hl : l.length = n) (hn : l.Nodup) (hm : ∀ x, s x ↔ x ∈ l) :
    (Aux.SET_TO_LIST_fuel n s).Perm l := by
  classical
  induction n generalizing s l with
  | zero => obtain rfl := List.length_eq_zero_iff.mp hl; exact .nil
  | succ n ih =>
    have hs : s ≠ EMPTY := by
      rintro rfl
      cases l with
      | nil => simp at hl
      | cons a l => exact (hm a).mpr (List.mem_cons_self ..)
    let a := CHOICE s
    have ha : a ∈ l := (hm _).mp ((CHOICE_pick s).property hs)
    rw [Aux.SET_TO_LIST_fuel,if_neg hs]
    apply List.Perm.trans _ (List.perm_cons_erase ha).symm
    apply List.Perm.cons a
    apply ih (REST s) (l.erase a) (by rw [List.length_erase_of_mem ha,hl]; rfl) (hn.erase _)
    intro x
    rw [hn.mem_erase_iff]
    exact ⟨fun h => ⟨h.2,(hm _).mp h.1⟩,fun h => ⟨(hm _).mpr h.2,h.1⟩⟩

def cmpChain (a b c : ordering) : Prop :=
  a ≠ GREATER ∧ b ≠ GREATER → c ≠ GREATER ∧ (a = LESS ∨ b = LESS → c = LESS)

theorem chainLex {a b c x y z : ordering} (h : cmpChain a b c) (k : cmpChain x y z) :
    cmpChain (if a ≠ EQUAL then a else x) (if b ≠ EQUAL then b else y) (if c ≠ EQUAL then c else z) := by
  cases a <;> cases b <;> cases c <;> simp_all [cmpChain] <;> grind

theorem congrVarSub {l : List (term × term)} {sig : sig}
    (h : ∀ s s', MEM (s',s) l → ∃ x ty, s = Var x ty ∧ has_type s' ty ∧ term_ok sig s') :
    ∀ s s', MEM (s',s) l → ∃ x ty, s = Var x ty ∧ has_type s' ty := by
  intro s v hm
  obtain ⟨x,ty,hv,ht,_⟩ := h s v hm
  exact ⟨x,ty,hv,ht⟩

def indexedVar (env : List (mlstring × holSyntax.type)) (n : Nat) (p : mlstring × holSyntax.type) :=
  match misc.find_index p env n with
  | some i => dbBound i
  | none => dbVar p.1 p.2

theorem indexLower (p : mlstring × holSyntax.type) (l : List (mlstring × holSyntax.type)) (n i : Nat)
    (h : misc.find_index p l n = some i) : n ≤ i := by
  induction l generalizing n with
  | nil => simp [misc.find_index] at h
  | cons a l ih =>
    rw [misc.find_index] at h
    split at h
    · simp_all
    · have := ih _ h; omega

theorem boundNeNext (env : List (mlstring × holSyntax.type)) (n : Nat) (p : mlstring × holSyntax.type) :
    dbBound n ≠ indexedVar env (n+1) p := by
  unfold indexedVar
  split
  · rename_i i he
    have := indexLower _ _ _ _ he
    simp; omega
  · intro h; cases h

theorem indexAlpha (l m : List (mlstring × holSyntax.type)) (p q : mlstring × holSyntax.type) (n : Nat)
    (hl : l.length = m.length) :
    (indexedVar l n p = indexedVar m n q) ↔
      ALPHAVARS (ZIP (MAP (UNCURRY Var) l,MAP (UNCURRY Var) m)) (UNCURRY Var p,UNCURRY Var q) := by
  induction l generalizing m n with
  | nil =>
    cases m <;> simp_all [indexedVar,misc.find_index,ALPHAVARS,ZIP,UNCURRY,MAP]
  | cons a l ih =>
    cases m with
    | nil => simp at hl
    | cons b m =>
      have ht := ih m (n+1) (by simpa using hl)
      have step (a p : mlstring × holSyntax.type) (xs : List (mlstring × holSyntax.type)) :
          indexedVar (a::xs) n p = if a = p then dbBound n else indexedVar xs (n+1) p := by
        by_cases he : a = p <;> simp [indexedVar,misc.find_index,he]
      have inj (p q : mlstring × holSyntax.type) : UNCURRY Var p = UNCURRY Var q ↔ p=q := by
        rcases p with ⟨_,_⟩; rcases q with ⟨_,_⟩; simp [UNCURRY]
      by_cases ha : a = p <;> by_cases hb : b = q <;>
        simp_all only [step, if_true, if_false, MAP, List.map_cons, ZIP, ALPHAVARS, Prod.mk.injEq,
          inj, boundNeNext, Ne.symm (boundNeNext _ _ _)] <;> grind

theorem envZip (e : List (term × term))
    (he : ∀ p ∈ e, (∃ x ty, p.1 = Var x ty) ∧ (∃ x ty, p.2 = Var x ty)) :
    ZIP (MAP (UNCURRY Var) (MAP (dest_var ∘ Prod.fst) e),
         MAP (UNCURRY Var) (MAP (dest_var ∘ Prod.snd) e)) = e := by
  induction e with
  | nil => simp [ZIP,MAP]
  | cons p e ih =>
    rcases p with ⟨s,t⟩
    obtain ⟨⟨x,tx,hx⟩,⟨y,ty,hy⟩⟩ := he (s,t) (List.mem_cons_self ..)
    change s = _ at hx; change t = _ at hy
    subst s; subst t
    simpa only [MAP,List.map_cons,Function.comp_apply,dest_var,UNCURRY,ZIP,List.cons.injEq,true_and] using
      ih (fun p hp => he p (List.mem_cons_of_mem _ hp))

theorem filterLookup {α β : Type} (p : β → Prop) (l : List (α × β)) (k : β) (d : α) :
    REV_ASSOCD k (FILTER (fun v : α × β => p v.2) l) d = if p k then REV_ASSOCD k l d else d := by
  induction l with
  | nil => simp [FILTER,REV_ASSOCD]
  | cons v l ih =>
    by_cases hk : v.2 = k <;> by_cases hp : p v.2 <;> simp_all [REV_ASSOCD,FILTER]

theorem substFreeAbs (v z u : term) (t : term) (l l' : List (term × term))
    (zv : ∃ n ty, z = Var n ty)
    (lookup : ∀ k, REV_ASSOCD k l' k = if k = v then z else REV_ASSOCD k l k)
    (avoid : ∀ n ty, Var n ty ≠ v → VFREE_IN (Var n ty) t → ¬VFREE_IN z (REV_ASSOCD (Var n ty) l (Var n ty))) :
    (z ≠ u ∧ ∃ n ty, VFREE_IN (Var n ty) t ∧ VFREE_IN u (REV_ASSOCD (Var n ty) l' (Var n ty))) ↔
      ∃ n ty, VFREE_IN (Var n ty) (Abs v t) ∧ VFREE_IN u (REV_ASSOCD (Var n ty) l (Var n ty)) := by
  obtain ⟨zn,zt,rfl⟩ := zv
  constructor
  · rintro ⟨hzu,n,ty,ht,hq⟩
    rw [lookup] at hq
    split at hq
    · exact False.elim (hzu hq)
    · rename_i hne; exact ⟨n,ty,⟨Ne.symm hne,ht⟩,hq⟩
  · rintro ⟨n,ty,⟨hne,ht⟩,hu⟩
    refine ⟨fun he => avoid n ty (Ne.symm hne) ht (he ▸ hu),n,ty,ht,?_⟩
    rwa [lookup,if_neg (Ne.symm hne)]

theorem envInstCons (e : List (term × term)) (i : List (holSyntax.type × holSyntax.type)) (x : mlstring) (ty : holSyntax.type)
    (h : ∀ s u, MEM (s,u) e → ∃ n t, s = Var n t ∧ u = Var n (TYPE_SUBST i t)) :
    ∀ s u, MEM (s,u) ((Var x ty,Var x (TYPE_SUBST i ty))::e) → ∃ n t, s = Var n t ∧ u = Var n (TYPE_SUBST i t) := by
  intro s u hm
  rcases List.mem_cons.mp hm with he|hm
  · cases he; exact ⟨_,_,rfl,rfl⟩
  · exact h _ _ hm

theorem renameVarAlpha (e : List (mlstring × (mlstring × holSyntax.type))) (s : mlstring) (ty : holSyntax.type)
    (hn : (MAP Prod.fst e).Nodup) (hs : s ∉ MAP Prod.fst e) :
    ALPHAVARS (MAP (fun p : mlstring × (mlstring × holSyntax.type) => (Var p.2.1 p.2.2, Var p.1 p.2.2)) e)
      (Var s ty, Var (REV_ASSOCD (s,ty) e s) ty) := by
  induction e with
  | nil => rfl
  | cons p e ih =>
    rcases p with ⟨z,x,vt⟩
    by_cases he : (x,vt) = (s,ty)
    · cases he; simp [MAP,ALPHAVARS,REV_ASSOCD]
    · have h1 : s ≠ z ∧ s ∉ MAP Prod.fst e := by simpa [MAP] using hs
      obtain ⟨h2,h3⟩ := List.nodup_cons.mp hn
      have hne : REV_ASSOCD (s,ty) e s ≠ z := by
        rcases REV_ASSOCD_MEM e (s,ty) s with hm|h
        · have hmem : REV_ASSOCD (s,ty) e s ∈ MAP Prod.fst e := List.mem_map.mpr ⟨(_, (s,ty)),hm,rfl⟩
          exact fun he => h2 (he ▸ hmem)
        · rw [h]; exact h1.1
      simp only [MAP,List.map_cons,REV_ASSOCD,if_neg he,ALPHAVARS]
      exact Or.inr ⟨fun h => he (by simpa using h),fun h => hne (term.Var.inj h).1.symm,ih h3 h1.2⟩

theorem mergeMembers (l m : List term)
    (compat : ∀ a ∈ l, ∀ b ∈ m, orda [] a b = EQUAL → a = b) (x : term) :
    MEM x (term_union l m) ↔ MEM x l ∨ MEM x m := by
  induction l,m using term_union.induct with
  | case1 => simp [term_union,MEM]
  | case2 => simp [term_union,MEM]
  | case3 a l b m c he ih =>
    change orda [] a b = EQUAL at he
    have eq := compat a (List.mem_cons_self ..) b (List.mem_cons_self ..) he
    have hh := ih (fun u hu v hv => compat _ (List.mem_cons_of_mem _ hu) _ (List.mem_cons_of_mem _ hv))
    rw [term_union]; simp only [he,if_true,MEM,List.mem_cons] at *; grind
  | case4 a l b m c hn he ih =>
    change orda [] a b = LESS at he
    have hh := ih (fun u hu => compat _ (List.mem_cons_of_mem _ hu))
    rw [term_union]; simp only [he,reduceCtorEq,if_false,if_true,MEM,List.mem_cons] at *; grind
  | case5 a l b m c hn hl ih =>
    change orda [] a b ≠ EQUAL at hn
    change orda [] a b ≠ LESS at hl
    have hh := ih (fun u hu v hv => compat _ hu _ (List.mem_cons_of_mem _ hv))
    rw [term_union]; simp only [hn,hl,if_false,MEM,List.mem_cons] at *; grind

theorem lookupHere {α β : Type} (l : List (α × β)) (k : β) (d : α) (h : k ∈ MAP Prod.snd l) :
    (REV_ASSOCD k l d,k) ∈ l := by
  induction l with
  | nil => simp [MAP] at h
  | cons p l ih =>
    rcases p with ⟨a,b⟩
    by_cases he : b = k
    · subst b; simp [REV_ASSOCD]
    · simp only [REV_ASSOCD,if_neg he]
      exact List.mem_cons_of_mem _ (ih ((List.mem_cons.mp h).resolve_left (Ne.symm he)))

theorem lookupUnique {α β : Type} (l : List (α × β)) (a : α) (b : β) (d : α)
    (hd : ALL_DISTINCT (MAP Prod.snd l)) (hm : (a,b) ∈ l) : REV_ASSOCD b l d = a := by
  induction l with
  | nil => simp at hm
  | cons p l ih =>
    rcases List.mem_cons.mp hm with he|hm
    · subst p; simp [REV_ASSOCD]
    · have hn : p.2 ≠ b := fun he => hd.1 (he ▸ List.mem_map_of_mem (f := Prod.snd) hm)
      simp [REV_ASSOCD,hn,ih hd.2 hm]

theorem lookupMissing {α β : Type} (l : List (α × β)) (k : β) (d : α) (h : k ∉ MAP Prod.snd l) :
    REV_ASSOCD k l d = d := by
  rcases REV_ASSOCD_MEM l k d with hm|he
  · exact False.elim (h (List.mem_map_of_mem (f := Prod.snd) hm))
  · exact he

theorem dbRenamedInst (t : dbterm_t) (i : List (holSyntax.type × holSyntax.type)) (x z : mlstring) (ty : holSyntax.type)
    (hf : ∀ vt, dbVFREE_IN (dbVar z vt) t → TYPE_SUBST i vt ≠ TYPE_SUBST i ty) (n : Nat) :
    holSyntaxExtra.bind (z,TYPE_SUBST i ty) n (dbINST i (dbVSUBST [(dbVar z ty,dbVar x ty)] t)) =
      dbINST i (holSyntaxExtra.bind (x,ty) n t) := by
  induction t generalizing n with
  | dbBound => rfl
  | dbConst => rfl
  | dbVar a vt =>
    by_cases h : dbVar x ty = dbVar a vt
    · cases h; simp [dbVSUBST,REV_ASSOCD,dbINST,holSyntaxExtra.bind]
    · simp only [dbVSUBST,REV_ASSOCD,if_neg h,dbINST,holSyntaxExtra.bind]
      have hk : (x,ty) ≠ (a,vt) := by simpa using h
      have hz : (z,TYPE_SUBST i ty) ≠ (a,TYPE_SUBST i vt) := by
        intro he
        have he1 := (Prod.mk.inj he).1
        subst a
        exact hf vt rfl (Prod.mk.inj he).2.symm
      simp [hk,hz,dbINST]
  | dbComb a b ih ik => exact congrTwo dbComb (ih (fun v h => hf _ (.inl h)) n) (ik (fun v h => hf _ (.inr h)) n)
  | dbAbs ty t ih => exact congrArg (dbAbs _) (ih hf (n+1))

def instInfo (e : List (term × term)) (i : List (holSyntax.type × holSyntax.type)) (t : term) : result term → Prop
  | Clash w => ∃ x ty, w = Var x (TYPE_SUBST i ty) ∧ VFREE_IN (Var x ty) t ∧
      REV_ASSOCD (Var x (TYPE_SUBST i ty)) e (Var x ty) ≠ Var x ty
  | Result u =>
      (∀ x ty, VFREE_IN (Var x ty) t → REV_ASSOCD (Var x (TYPE_SUBST i ty)) e (Var x ty) = Var x ty) ∧
      has_type u (TYPE_SUBST i (typeof t)) ∧
      ∀ x ty, VFREE_IN (Var x ty) u ↔ ∃ vt, VFREE_IN (Var x vt) t ∧ ty = TYPE_SUBST i vt

theorem instInfoAbs (e : List (term × term)) (i : List (holSyntax.type × holSyntax.type))
    (x : mlstring) (ty : holSyntax.type) (t : term) (r : result term)
    (h : instInfo ((Var x ty,Var x (TYPE_SUBST i ty))::e) i t r)
    (hc : ∀ w, r = Clash w → w ≠ Var x (TYPE_SUBST i ty)) :
    instInfo e i (Abs (Var x ty) t)
      (if IS_RESULT r then Result (Abs (Var x (TYPE_SUBST i ty)) (RESULT r)) else r) := by
  cases r with
  | Clash w =>
    simp only [IS_RESULT,if_false]
    obtain ⟨n,vt,rfl,hf,hl⟩ := h
    have hn := hc _ rfl
    have hn' : Var x ty ≠ Var n vt := by rintro he; cases he; exact hn rfl
    exact ⟨n,vt,rfl,⟨hn',hf⟩,by simpa [REV_ASSOCD,Ne.symm hn] using hl⟩
  | Result u =>
    simp only [IS_RESULT,if_true,RESULT]
    obtain ⟨hs,ht,hf⟩ := h
    have different (n vt) (hv : VFREE_IN (Var n vt) t) (hn : Var x ty ≠ Var n vt) :
        Var x (TYPE_SUBST i ty) ≠ Var n (TYPE_SUBST i vt) := by
      intro he
      have hl := hs n vt hv
      rw [REV_ASSOCD,if_pos he] at hl
      exact hn hl
    refine ⟨?_,?_,?_⟩
    · rintro n vt ⟨hn,hv⟩
      have hl := hs n vt hv
      rwa [REV_ASSOCD,if_neg (different n vt hv hn)] at hl
    · simpa only [typeof,Fun,TYPE_SUBST,MAP,List.map_cons,List.map_nil] using
        (has_type.abs (n := x) (dty := TYPE_SUBST i ty) ht)
    · intro n vt
      change (Var x (TYPE_SUBST i ty) ≠ Var n vt ∧ VFREE_IN (Var n vt) u) ↔ _
      rw [hf]
      constructor
      · rintro ⟨hn,k,hk,rfl⟩
        exact ⟨k,⟨fun he => by cases he; exact hn rfl,hk⟩,rfl⟩
      · rintro ⟨k,⟨hn,hk⟩,rfl⟩
        exact ⟨different n k hk hn,k,hk,rfl⟩

theorem instInfoCongr (e : List (term × term)) (i : List (holSyntax.type × holSyntax.type))
    (t u : term) (r : result term) (ht : typeof t = typeof u)
    (hf : ∀ n ty, VFREE_IN (Var n ty) t ↔ VFREE_IN (Var n ty) u) :
    instInfo e i t r → instInfo e i u r := by
  cases r <;> simp only [instInfo,ht,hf,imp_self]

theorem instInfoClash {e : List (term × term)} {i : List (holSyntax.type × holSyntax.type)}
    {s t w : term} (h : instInfo e i s (Clash w))
    (hf : ∀ n ty, VFREE_IN (Var n ty) s → VFREE_IN (Var n ty) t) :
    instInfo e i t (Clash w) := by
  obtain ⟨n,ty,hw,hv,hl⟩ := h
  exact ⟨n,ty,hw,hf n ty hv,hl⟩

theorem rangeHead {α β : Type} [Nonempty β] (l m : List (α × β)) (v : β)
    (h : v ∈ FRANGE (alist_to_fmap (l ++ m))) :
    (∃ k, (k,v) ∈ l) ∨ v ∈ FRANGE (alist_to_fmap m) := by
  obtain ⟨x,hx,he⟩ := h
  induction l with
  | nil => exact Or.inr ⟨x,hx,he⟩
  | cons p l ih =>
    by_cases hp : x = p.1
    · have hv : p.2 = v := by simpa [FAPPLY,alist_to_fmap,FUPDATE,hp] using he
      exact Or.inl ⟨p.1,by rw [← hv]; exact List.mem_cons_self⟩
    · have hlook : (alist_to_fmap ((p::l) ++ m)).look x = (alist_to_fmap (l ++ m)).look x := by
        simp [alist_to_fmap,FUPDATE,hp]
      have hh := ih (by simpa only [FDOM,hlook] using hx) (by simpa only [FAPPLY,hlook] using he)
      exact hh.imp (fun ⟨k,hk⟩ => ⟨k,List.mem_cons_of_mem _ hk⟩) id

theorem headLookup {α β : Type} (l m : List (α × β)) {k v}
    (hd : ALL_DISTINCT (MAP Prod.fst l)) (hm : (k,v) ∈ l) :
    FLOOKUP (alist_to_fmap (l ++ m)) k = some v := by
  induction l with
  | nil => cases hm
  | cons p l ih =>
    rcases List.mem_cons.mp hm with he | ht
    · cases he; simp [FLOOKUP,alist_to_fmap,FUPDATE]
    · have hn : k ≠ p.1 := by
        intro he
        apply hd.1
        exact he ▸ List.mem_map_of_mem (f := Prod.fst) ht
      simpa only [List.cons_append,FLOOKUP,alist_to_fmap,List.foldr_cons,FUPDATE,if_neg hn] using ih hd.2 ht
end Aux.PartA

/-! Theorems of `holSyntaxExtra`, in HOL4 source order.
    The theorem `holSyntaxExtra.RACONV` has the name of the relation `holSyntax.RACONV`, so every
    statement writes the relation as `holSyntax.RACONV`. `holSyntax.Equal`, `holSyntax.Bool`,
    `holSyntaxExtra.union` and `mlstring.compare` are written qualified (CONVENTIONS.md). -/
namespace holSyntaxExtra
open HOL mlstring holSyntaxLib holSyntax

/- HOL4: Theorem extends_ind:
   ∀P. (∀upd ctxt. upd updates ctxt ∧ P ctxt ⇒ P (upd::ctxt)) ⇒
    ∀ctxt1 ctxt2. ctxt2 extends ctxt1 ⇒ P ctxt1 ⇒ P ctxt2 -/
theorem extends_ind :
    ∀ (P : List update → Prop),
      (∀ (upd : update) (ctxt : List update), updates upd ctxt ∧ P ctxt → P (upd :: ctxt)) →
      ∀ (ctxt1 ctxt2 : List update), holSyntax.«extends» ctxt2 ctxt1 → P ctxt1 → P ctxt2 := by
  intro P step a b h
  induction h with
  | refl => exact id
  | step _ _ _ he _ ih =>
    obtain ⟨u, rfl, hu⟩ := he
    exact fun hp => step _ _ ⟨hu, ih hp⟩

/- HOL4: Theorem ALOOKUP_MAP_dest_var:
   ∀ls f x ty.
      EVERY (λs. ∃x ty. s = Var x ty) (MAP FST ls) ⇒
      ALOOKUP (MAP (dest_var ## f) ls) (x,ty) =
      OPTION_MAP f (ALOOKUP ls (Var x ty)) -/
theorem ALOOKUP_MAP_dest_var {α β : Type} :
    ∀ (ls : List (term × α)) (f : α → β) (x : mlstring) (ty : type),
      EVERY (fun s => ∃ x ty, s = Var x ty) (MAP Prod.fst ls) →
      ALOOKUP (MAP (PAIR_MAP dest_var f) ls) (x, ty) =
        OPTION_MAP f (ALOOKUP ls (Var x ty)) := by
  intro ls
  induction ls with
  | nil => intros; rfl
  | cons p ls ih =>
    rcases p with ⟨v, a⟩
    intro f x ty h
    obtain ⟨n, t, rfl⟩ := h.1
    simp only [MAP, List.map_cons, PAIR_MAP, dest_var, ALOOKUP]
    split <;> simp_all [OPTION_MAP, EVERY, MAP, Prod.mk.injEq, dest_var]
    grind

/- HOL4: Theorem TYPE_SUBST_NIL[simp]:
   ∀ty. TYPE_SUBST [] ty = ty -/
theorem TYPE_SUBST_NIL : ∀ (ty : type), TYPE_SUBST [] ty = ty := by
  intro ty
  induction ty using TYPE_SUBST.induct with
  | case1 => simp [TYPE_SUBST, REV_ASSOCD]
  | case2 v tys ih =>
    simp only [TYPE_SUBST, type.Tyapp.injEq, true_and, MAP]
    simpa using (List.map_congr_left (g := id) ih)

/- HOL4: Theorem TYPE_SUBST_Bool:
   ∀tyin. TYPE_SUBST tyin Bool = Bool -/
theorem TYPE_SUBST_Bool :
    ∀ (tyin : List (type × type)), TYPE_SUBST tyin holSyntax.Bool = holSyntax.Bool := by
  intro i
  simp [holSyntax.Bool, TYPE_SUBST]

/- HOL4: Theorem is_instance_refl[simp]:
   ∀ty. is_instance ty ty -/
theorem is_instance_refl : ∀ (ty : type), is_instance ty ty := by
  exact fun ty => ⟨[], (TYPE_SUBST_NIL ty).symm⟩

/- HOL4: Theorem swap_ff:
   ∀f g. (λ(x,y). (y,x)) o (f ## g) = (g ## f) o (λ(x,y). (y,x)) -/
theorem swap_ff {α β γ δ : Type} :
    ∀ (f : α → γ) (g : β → δ),
      (fun p : γ × δ => (p.2, p.1)) ∘ PAIR_MAP f g = PAIR_MAP g f ∘ (fun p : α × β => (p.2, p.1)) := by
  intros; rfl

/- HOL4: Theorem ff_def:
   ∀f g. (f ## g) = λ(x,y). (f x, g y) -/
theorem ff_def {α β γ δ : Type} :
    ∀ (f : α → γ) (g : β → δ), PAIR_MAP f g = fun p : α × β => (f p.1, g p.2) := by
  intros; rfl

/- HOL4: Theorem TYPE_SUBST_compose:
   ∀tyin1 ty tyin2.
    TYPE_SUBST tyin2 (TYPE_SUBST tyin1 ty) =
    TYPE_SUBST ((MAP (TYPE_SUBST tyin2 ## I) tyin1) ++ tyin2) ty -/
theorem TYPE_SUBST_compose :
    ∀ (tyin1 : List (type × type)) (ty : type) (tyin2 : List (type × type)),
      TYPE_SUBST tyin2 (TYPE_SUBST tyin1 ty) =
        TYPE_SUBST (MAP (PAIR_MAP (TYPE_SUBST tyin2) I) tyin1 ++ tyin2) ty := by
  intro i t
  induction t using TYPE_SUBST.induct with
  | case1 x => intro j; simpa only [TYPE_SUBST] using Aux.PartA.revMapSub i j x
  | case2 c args ih =>
    intro j
    simp only [TYPE_SUBST,MAP,List.map_map,type.Tyapp.injEq,true_and]
    exact List.map_congr_left fun t ht => ih t ht j

/- HOL4: Theorem TYPE_SUBST_tyvars:
   ∀ty tyin tyin'.
    (TYPE_SUBST tyin ty = TYPE_SUBST tyin' ty) ⇔
    ∀x. MEM x (tyvars ty) ⇒
        REV_ASSOCD (Tyvar x) tyin' (Tyvar x) =
        REV_ASSOCD (Tyvar x) tyin  (Tyvar x) -/
theorem TYPE_SUBST_tyvars :
    ∀ (ty : type) (tyin tyin' : List (type × type)),
      (TYPE_SUBST tyin ty = TYPE_SUBST tyin' ty) ↔
        ∀ x, MEM x (tyvars ty) →
          REV_ASSOCD (Tyvar x) tyin' (Tyvar x) = REV_ASSOCD (Tyvar x) tyin (Tyvar x) := by
  intro t
  induction t using TYPE_SUBST.induct with
  | case1 v => simp [tyvars,MEM,TYPE_SUBST,eq_comm]
  | case2 c args ih =>
    intro i j
    simp only [TYPE_SUBST,type.Tyapp.injEq,true_and,MAP,List.map_inj_left,Aux.PartA.tyvarsAppMem]
    constructor
    · rintro h x ⟨t,ht,hx⟩
      exact (ih t ht i j).mp (h t ht) x hx
    · intro h t ht
      exact (ih t ht i j).mpr fun x hx => h x ⟨t,ht,hx⟩

/- HOL4: Theorem WELLTYPED_LEMMA:
   ∀tm ty. tm has_type ty ⇒ (typeof tm = ty) -/
theorem WELLTYPED_LEMMA : ∀ (tm : term) (ty : type), has_type tm ty → typeof tm = ty := by
  intro tm ty h
  induction h <;> simp_all [typeof, codomain]

/- HOL4: Theorem WELLTYPED:
   ∀tm. welltyped tm ⇔ tm has_type (typeof tm) -/
theorem WELLTYPED : ∀ (tm : term), welltyped tm ↔ has_type tm (typeof tm) := by
  intro tm
  constructor
  · rintro ⟨ty, h⟩
    exact (WELLTYPED_LEMMA _ _ h).symm ▸ h
  · exact fun h => ⟨_, h⟩

/- HOL4: Theorem WELLTYPED_CLAUSES[simp]:
  (!n ty. welltyped(Var n ty)) /\
   (!n ty. welltyped(Const n ty)) /\
   (!s t. welltyped (Comb s t) <=>
            welltyped s /\ welltyped t /\
            ?rty. typeof s = Fun (typeof t) rty) /\
   (!v t. welltyped (Abs v t) = ∃n ty. v = Var n ty ∧ welltyped t) -/
theorem WELLTYPED_CLAUSES :
    (∀ (n : mlstring) (ty : type), welltyped (Var n ty)) ∧
    (∀ (n : mlstring) (ty : type), welltyped (Const n ty)) ∧
    (∀ (s t : term), welltyped (Comb s t) ↔
      welltyped s ∧ welltyped t ∧ ∃ rty, typeof s = Fun (typeof t) rty) ∧
    (∀ (v t : term), welltyped (Abs v t) ↔ ∃ n ty, v = Var n ty ∧ welltyped t) := by
  refine ⟨fun _ _ => ⟨_, .var⟩, fun _ _ => ⟨_, .const⟩, ?_, ?_⟩
  · intro s t
    constructor
    · rintro ⟨ty, h⟩
      cases h with
      | comb hs ht => exact ⟨⟨_, hs⟩, ⟨_, ht⟩, _, by rw [WELLTYPED_LEMMA _ _ hs, WELLTYPED_LEMMA _ _ ht]⟩
    · rintro ⟨hs, ht, r, hr⟩
      exact ⟨r, .comb (hr ▸ (WELLTYPED s).mp hs) ((WELLTYPED t).mp ht)⟩
  · intro v t
    constructor
    · rintro ⟨ty, h⟩
      cases h with
      | abs ht => exact ⟨_, _, rfl, _, ht⟩
    · rintro ⟨_, _, rfl, _, ht⟩
      exact ⟨_, .abs ht⟩

/- HOL4: Theorem RACONV:
  (RACONV env (Var x1 ty1,Var x2 ty2) <=>
        ALPHAVARS env (Var x1 ty1,Var x2 ty2)) /\
   (RACONV env (Var x1 ty1,Const x2 ty2) <=> F) /\
   (RACONV env (Var x1 ty1,Comb l2 r2) <=> F) /\
   (RACONV env (Var x1 ty1,Abs v2 t2) <=> F) /\
   (RACONV env (Const x1 ty1,Var x2 ty2) <=> F) /\
   (RACONV env (Const x1 ty1,Const x2 ty2) <=> (x1 = x2) /\ (ty1 = ty2)) /\
   (RACONV env (Const x1 ty1,Comb l2 r2) <=> F) /\
   (RACONV env (Const x1 ty1,Abs v2 t2) <=> F) /\
   (RACONV env (Comb l1 r1,Var x2 ty2) <=> F) /\
   (RACONV env (Comb l1 r1,Const x2 ty2) <=> F) /\
   (RACONV env (Comb l1 r1,Comb l2 r2) <=>
        RACONV env (l1,l2) /\ RACONV env (r1,r2)) /\
   (RACONV env (Comb l1 r1,Abs v2 t2) <=> F) /\
   (RACONV env (Abs v1 t1,Var x2 ty2) <=> F) /\
   (RACONV env (Abs v1 t1,Const x2 ty2) <=> F) /\
   (RACONV env (Abs v1 t1,Comb l2 r2) <=> F) /\
   (RACONV env (Abs v1 t1,Abs v2 t2) <=>
          typeof v1 = typeof v2 /\
          RACONV (CONS (v1,v2) env) (t1,t2))
   (theorem name = name of the relation `holSyntax.RACONV`; the relation is written qualified) -/
theorem RACONV (env : List (term × term)) (x1 x2 : mlstring) (ty1 ty2 : type)
    (l1 r1 l2 r2 v1 t1 v2 t2 : term) :
    (holSyntax.RACONV env (Var x1 ty1, Var x2 ty2) ↔ ALPHAVARS env (Var x1 ty1, Var x2 ty2)) ∧
    (holSyntax.RACONV env (Var x1 ty1, Const x2 ty2) ↔ False) ∧
    (holSyntax.RACONV env (Var x1 ty1, Comb l2 r2) ↔ False) ∧
    (holSyntax.RACONV env (Var x1 ty1, Abs v2 t2) ↔ False) ∧
    (holSyntax.RACONV env (Const x1 ty1, Var x2 ty2) ↔ False) ∧
    (holSyntax.RACONV env (Const x1 ty1, Const x2 ty2) ↔ x1 = x2 ∧ ty1 = ty2) ∧
    (holSyntax.RACONV env (Const x1 ty1, Comb l2 r2) ↔ False) ∧
    (holSyntax.RACONV env (Const x1 ty1, Abs v2 t2) ↔ False) ∧
    (holSyntax.RACONV env (Comb l1 r1, Var x2 ty2) ↔ False) ∧
    (holSyntax.RACONV env (Comb l1 r1, Const x2 ty2) ↔ False) ∧
    (holSyntax.RACONV env (Comb l1 r1, Comb l2 r2) ↔
      holSyntax.RACONV env (l1, l2) ∧ holSyntax.RACONV env (r1, r2)) ∧
    (holSyntax.RACONV env (Comb l1 r1, Abs v2 t2) ↔ False) ∧
    (holSyntax.RACONV env (Abs v1 t1, Var x2 ty2) ↔ False) ∧
    (holSyntax.RACONV env (Abs v1 t1, Const x2 ty2) ↔ False) ∧
    (holSyntax.RACONV env (Abs v1 t1, Comb l2 r2) ↔ False) ∧
    (holSyntax.RACONV env (Abs v1 t1, Abs v2 t2) ↔
      typeof v1 = typeof v2 ∧ holSyntax.RACONV ((v1, v2) :: env) (t1, t2)) := by
  repeat' apply And.intro
  all_goals constructor
  all_goals first | (solve | intro h; cases h <;> simp_all) | (rintro ⟨rfl,rfl⟩; exact .const) | (intro h; exact .var h) | (intro h; exact .comb h.1 h.2) | (intro h; exact .abs h.1 h.2)

/- HOL4: Theorem RACONV_REFL:
   ∀t env. EVERY (UNCURRY $=) env ⇒ RACONV env (t,t) -/
theorem RACONV_REFL :
    ∀ (t : term) (env : List (term × term)),
      EVERY (UNCURRY (fun a b : term => a = b)) env → holSyntax.RACONV env (t, t) := by
  intro t
  induction t with
  | Var => exact fun env h => .var (Aux.PartA.alphaRefl _ h)
  | Const => exact fun _ _ => .const
  | Comb _ _ ih ik => exact fun env h => .comb (ih env h) (ik env h)
  | Abs v t _ ih => exact fun env h => .abs rfl (ih _ ⟨rfl, h⟩)

/- HOL4: Theorem ACONV_REFL[simp]:
   ∀t. ACONV t t -/
theorem ACONV_REFL : ∀ (t : term), ACONV t t := by
  exact fun t => RACONV_REFL t [] trivial

/- HOL4: Theorem RACONV_TRANS:
   ∀env tp. RACONV env tp ⇒ ∀vs t. LENGTH vs = LENGTH env ∧ RACONV (ZIP(MAP SND env,vs)) (SND tp,t) ⇒ RACONV (ZIP(MAP FST env,vs)) (FST tp, t) -/
theorem RACONV_TRANS :
    ∀ (env : List (term × term)) (tp : term × term), holSyntax.RACONV env tp →
      ∀ (vs : List term) (t : term),
        LENGTH vs = LENGTH env ∧ holSyntax.RACONV (ZIP (MAP Prod.snd env, vs)) (tp.2, t) →
        holSyntax.RACONV (ZIP (MAP Prod.fst env, vs)) (tp.1, t) := by
  intro e p h
  induction h with
  | var hv =>
    rintro vs t ⟨hl, ht⟩
    cases ht with | var h => exact .var (Aux.PartA.alphaCompose _ _ _ _ _ hl hv h)
  | const =>
    rintro vs t ⟨_, ht⟩; cases ht; exact .const
  | comb _ _ ih ik =>
    rintro vs t ⟨hl,ht⟩
    cases ht with | comb hs ht => exact .comb (ih _ _ ⟨hl,hs⟩) (ik _ _ ⟨hl,ht⟩)
  | abs hv _ ih =>
    rintro vs t ⟨hl,ht⟩
    cases ht with
    | @abs _ _ w _ u hw h =>
      apply holSyntax.RACONV.abs (hv.trans hw)
      simpa only [MAP, List.map_cons, ZIP] using (ih (w :: vs) u ⟨by simp_all [LENGTH], by simpa [MAP, ZIP] using h⟩)

/- HOL4: Theorem ACONV_TRANS:
   ∀t1 t2 t3. ACONV t1 t2 ∧ ACONV t2 t3 ⇒ ACONV t1 t3 -/
theorem ACONV_TRANS : ∀ (t1 t2 t3 : term), ACONV t1 t2 ∧ ACONV t2 t3 → ACONV t1 t3 := by
  intro a b c h
  simpa [ZIP, MAP, ACONV] using RACONV_TRANS [] (a,b) h.1 [] c ⟨rfl, by simpa [ZIP, MAP] using h.2⟩

/- HOL4: Theorem RACONV_SYM:
   ∀env tp. RACONV env tp ⇒ RACONV (MAP (λ(x,y). (y,x)) env) (SND tp,FST tp) -/
theorem RACONV_SYM :
    ∀ (env : List (term × term)) (tp : term × term), holSyntax.RACONV env tp →
      holSyntax.RACONV (MAP (fun p : term × term => (p.2, p.1)) env) (tp.2, tp.1) := by
  intro e p h
  induction h with
  | var h => exact .var (Aux.PartA.alphaSwap _ _ _ h)
  | const => exact .const
  | comb _ _ ih ik => exact .comb ih ik
  | abs ht _ ih => exact .abs ht.symm ih

/- HOL4: Theorem ACONV_SYM:
   ∀t1 t2. ACONV t1 t2 ⇒ ACONV t2 t1 -/
theorem ACONV_SYM : ∀ (t1 t2 : term), ACONV t1 t2 → ACONV t2 t1 := by
  exact fun a b h => RACONV_SYM [] (a,b) h

/- HOL4: Theorem ALPHAVARS_TYPE:
   ∀env s t. ALPHAVARS env (s,t) ∧
              EVERY (λ(x,y). welltyped x ∧ welltyped y
                             ∧ (typeof x = typeof y)) env ∧
              welltyped s ∧ welltyped t
              ⇒ typeof s = typeof t -/
theorem ALPHAVARS_TYPE :
    ∀ (env : List (term × term)) (s t : term),
      ALPHAVARS env (s, t) ∧
      EVERY (fun p : term × term => welltyped p.1 ∧ welltyped p.2 ∧ typeof p.1 = typeof p.2) env ∧
      welltyped s ∧ welltyped t →
      typeof s = typeof t := by
  intro env
  induction env with
  | nil => rintro s t ⟨h, _⟩; exact congrArg typeof h
  | cons p env ih =>
    rintro s t ⟨(h | ⟨_, _, h⟩), he, hs, ht⟩
    · subst p; exact he.1.2.2
    · exact ih s t ⟨h, he.2, hs, ht⟩

/- HOL4: Theorem RACONV_TYPE:
   ∀env p. RACONV env p
            ⇒ EVERY (λ(x,y). welltyped x ∧ welltyped y
                             ∧ (typeof x = typeof y)) env ∧
              welltyped (FST p) ∧ welltyped (SND p)
              ⇒ typeof (FST p) = typeof (SND p) -/
theorem RACONV_TYPE :
    ∀ (env : List (term × term)) (p : term × term), holSyntax.RACONV env p →
      EVERY (fun q : term × term => welltyped q.1 ∧ welltyped q.2 ∧ typeof q.1 = typeof q.2) env ∧
      welltyped p.1 ∧ welltyped p.2 →
      typeof p.1 = typeof p.2 := by
  intro e p h
  induction h with
  | var hv => exact fun h => ALPHAVARS_TYPE _ _ _ ⟨hv,h⟩
  | const => exact fun _ => rfl
  | comb _ _ ih ik =>
    rintro ⟨he, hs, ht⟩
    have h1 := (WELLTYPED_CLAUSES.2.2.1 _ _).mp hs
    have h2 := (WELLTYPED_CLAUSES.2.2.1 _ _).mp ht
    exact congrArg codomain (ih ⟨he,h1.1,h2.1⟩)
  | abs hv _ ih =>
    rintro ⟨he, hs, ht⟩
    obtain ⟨_,_,rfl,h1⟩ := (WELLTYPED_CLAUSES.2.2.2 _ _).mp hs
    obtain ⟨_,_,rfl,h2⟩ := (WELLTYPED_CLAUSES.2.2.2 _ _).mp ht
    exact Aux.PartA.congrTwo Fun hv (ih ⟨⟨⟨⟨_,.var⟩, ⟨_,.var⟩, hv⟩, he⟩,h1,h2⟩)

/- HOL4: Theorem ACONV_TYPE:
   ∀s t. ACONV s t ⇒ welltyped s ∧ welltyped t ⇒ (typeof s = typeof t) -/
theorem ACONV_TYPE :
    ∀ (s t : term), ACONV s t → welltyped s ∧ welltyped t → typeof s = typeof t := by
  exact fun s t h ht => RACONV_TYPE [] (s,t) h ⟨trivial,ht⟩

/- HOL4: Theorem subtype_Tyvar[simp] (statement as stored):
   ⊢ ty subtype Tyvar x ⇔ ty = Tyvar x -/
theorem subtype_Tyvar (ty : type) (x : mlstring) : subtype ty (Tyvar x) ↔ ty = Tyvar x := by
  rw [subtype, Aux.PartA.rtcLast]
  constructor
  · rintro (h | ⟨u, _, h⟩)
    · exact h
    · cases h
  · exact Or.inl

/- HOL4: Theorem subtype_Tyapp (statement as stored):
   ⊢ ty subtype Tyapp name args ⇔ ty = Tyapp name args ∨ ∃u. ty subtype u ∧ MEM u args -/
theorem subtype_Tyapp (ty : type) (name : mlstring) (args : List type) :
    subtype ty (Tyapp name args) ↔ ty = Tyapp name args ∨ ∃ u, subtype ty u ∧ MEM u args := by
  rw [subtype, Aux.PartA.rtcLast]
  constructor
  · rintro (h | ⟨u, hu, h⟩)
    · exact Or.inl h
    · cases h with | rule hm => exact Or.inr ⟨u, hu, hm⟩
  · rintro (h | ⟨u, hu, hm⟩)
    · exact Or.inl h
    · exact Or.inr ⟨u, hu, .rule hm⟩

/- HOL4: Theorem subtype_type_ok:
   ∀tysig ty1 ty2. type_ok tysig ty2 ∧ ty1 subtype ty2 ⇒ type_ok tysig ty1 -/
theorem subtype_type_ok :
    ∀ (tysig : tysig) (ty1 ty2 : type), type_ok tysig ty2 ∧ subtype ty1 ty2 → type_ok tysig ty1 := by
  rintro tys a b ⟨hb,h⟩
  induction h with
  | refl => exact hb
  | step a b c h _ ih =>
    cases h with
    | rule hm =>
      have ok := ih hb
      rw [type_ok] at ok
      exact Aux.PartA.everyMem.mp ok.2 _ hm

/- HOL4: Theorem subterm_Var[simp] (statement as stored):
   ⊢ tm subterm Var x ty ⇔ tm = Var x ty -/
theorem subterm_Var (tm : term) (x : mlstring) (ty : type) :
    subterm tm (Var x ty) ↔ tm = Var x ty := by
  rw [subterm, Aux.PartA.rtcLast]
  constructor
  · rintro (h | ⟨u, _, h⟩)
    · exact h
    · cases h
  · exact Or.inl

/- HOL4: Theorem subterm_Const[simp] (statement as stored):
   ⊢ tm subterm Const x ty ⇔ tm = Const x ty -/
theorem subterm_Const (tm : term) (x : mlstring) (ty : type) :
    subterm tm (Const x ty) ↔ tm = Const x ty := by
  rw [subterm, Aux.PartA.rtcLast]
  constructor
  · rintro (h | ⟨u, _, h⟩)
    · exact h
    · cases h
  · exact Or.inl

/- HOL4: Theorem subterm_Comb (statement as stored):
   ⊢ tm subterm Comb t1 t2 ⇔ tm = Comb t1 t2 ∨ tm subterm t1 ∨ tm subterm t2 -/
theorem subterm_Comb (tm t1 t2 : term) :
    subterm tm (Comb t1 t2) ↔ tm = Comb t1 t2 ∨ subterm tm t1 ∨ subterm tm t2 := by
  rw [subterm, Aux.PartA.rtcLast]
  constructor
  · rintro (h | ⟨u, hu, h⟩)
    · exact Or.inl h
    · cases h <;> simp_all [subterm]
  · rintro (h | h | h)
    · exact Or.inl h
    · exact Or.inr ⟨_, h, .comb1⟩
    · exact Or.inr ⟨_, h, .comb2⟩

/- HOL4: Theorem subterm_Abs (statement as stored):
   ⊢ tm subterm Abs v t ⇔ tm = Abs v t ∨ tm subterm t ∨ tm subterm v -/
theorem subterm_Abs (tm v t : term) :
    subterm tm (Abs v t) ↔ tm = Abs v t ∨ subterm tm t ∨ subterm tm v := by
  rw [subterm, Aux.PartA.rtcLast]
  constructor
  · rintro (h | ⟨u, hu, h⟩)
    · exact Or.inl h
    · cases h <;> simp_all [subterm]
  · rintro (h | h | h)
    · exact Or.inl h
    · exact Or.inr ⟨_, h, .abs_body⟩
    · exact Or.inr ⟨_, h, .abs_var⟩

/- HOL4: Theorem subterm_welltyped_helper[local]:
  ∀tm ty. tm has_type ty ⇒ ∀t. t subterm tm ⇒ welltyped t -/
theorem subterm_welltyped_helper :
    ∀ (tm : term) (ty : type), has_type tm ty → ∀ (t : term), subterm t tm → welltyped t := by
  intro tm ty h
  induction h with
  | var => intro t ht; obtain rfl := (subterm_Var ..).mp ht; exact ⟨_,.var⟩
  | const => intro t ht; obtain rfl := (subterm_Const ..).mp ht; exact ⟨_,.const⟩
  | comb hs ht ih ik =>
    intro t h
    rcases (subterm_Comb ..).mp h with rfl | h | h
    · exact ⟨_,.comb hs ht⟩
    · exact ih _ h
    · exact ik _ h
  | abs ht ih =>
    intro t h
    rcases (subterm_Abs ..).mp h with rfl | h | h
    · exact ⟨_,.abs ht⟩
    · exact ih _ h
    · obtain rfl := (subterm_Var ..).mp h; exact ⟨_,.var⟩

/- HOL4: Theorem subterm_welltyped (statement):
    ``∀t tm. welltyped tm ∧ t subterm tm ⇒ welltyped t`` -/
theorem subterm_welltyped : ∀ (t tm : term), welltyped tm ∧ subterm t tm → welltyped t := by
  rintro t tm ⟨⟨ty, h⟩, ht⟩
  exact subterm_welltyped_helper _ _ h t ht

/- HOL4: Theorem type_lt_thm (statement; each conjunct generalised over its free variables):
  `(type_lt (Tyvar x1) (Tyvar x2) ⇔ mlstring_lt x1 x2) ∧
    (type_lt (Tyvar _) (Tyapp _ _) ⇔ T) ∧
    (type_lt (Tyapp _ _) (Tyvar _) ⇔ F) ∧
    (type_lt (Tyapp x1 args1) (Tyapp x2 args2) ⇔
       (mlstring_lt LEX LLEX type_lt)
         (x1,args1) (x2,args2))` -/
theorem type_lt_thm :
    (∀ (x2 x1 : mlstring), type_lt (Tyvar x1) (Tyvar x2) ↔ mlstring_lt x1 x2) ∧
    (∀ (a2 : List type) (a1 a0 : mlstring), type_lt (Tyvar a0) (Tyapp a1 a2) ↔ True) ∧
    (∀ (a5 : mlstring) (a4 : List type) (a3 : mlstring), type_lt (Tyapp a3 a4) (Tyvar a5) ↔ False) ∧
    (∀ (x2 x1 : mlstring) (args2 args1 : List type),
      type_lt (Tyapp x1 args1) (Tyapp x2 args2) ↔
        LEX mlstring_lt (LLEX type_lt) (x1, args1) (x2, args2)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intros; constructor; intro h; cases h; assumption; exact type_lt.tyvar
  · intros; exact ⟨fun _ => trivial, fun _ => .tyvar_tyapp⟩
  · intros; constructor <;> intro h <;> cases h
  · intros
    constructor
    · intro h
      cases h with
      | tyapp_name h => exact Or.inl h
      | tyapp_args h => exact Or.inr ⟨rfl,(Aux.PartA.ltLists ..).mp h⟩
    · rintro (h | ⟨h,k⟩)
      · exact .tyapp_name h
      · cases h; exact .tyapp_args ((Aux.PartA.ltLists ..).mpr k)

/- HOL4: Theorem term_lt_thm (statement; each conjunct generalised over its free variables):
  `(term_lt (Var x1 ty1) (Var x2 ty2) ⇔
     (mlstring_lt LEX type_lt) (x1,ty1) (x2,ty2)) ∧
  (term_lt (Var _ _) (Const _ _) ⇔ T) ∧
  (term_lt (Var _ _) (Comb _ _) ⇔ T) ∧
  (term_lt (Var _ _) (Abs _ _) ⇔ T) ∧
  (term_lt (Const _ _) (Var _ _) ⇔ F) ∧
  (term_lt (Const x1 ty1) (Const x2 ty2) ⇔
     (mlstring_lt LEX type_lt) (x1,ty1) (x2,ty2)) ∧
  (term_lt (Const _ _) (Comb _ _) ⇔ T) ∧
  (term_lt (Const _ _) (Abs _ _) ⇔ T) ∧
  (term_lt (Comb _ _) (Var _ _) ⇔ F) ∧
  (term_lt (Comb _ _) (Const _ _) ⇔ F) ∧
  (term_lt (Comb s1 s2) (Comb t1 t2) ⇔
     (term_lt LEX term_lt) (s1,s2) (t1,t2)) ∧
  (term_lt (Comb _ _) (Abs _ _) ⇔ T) ∧
  (term_lt (Abs _ _) (Var _ _) ⇔ F) ∧
  (term_lt (Abs _ _) (Const _ _) ⇔ F) ∧
  (term_lt (Abs _ _) (Comb _ _) ⇔ F) ∧
  (term_lt (Abs s1 s2) (Abs t1 t2) ⇔
    (term_lt LEX term_lt) (s1,s2) (t1,t2))` -/
theorem term_lt_thm :
    (∀ (x2 x1 : mlstring) (ty2 ty1 : type),
      term_lt (Var x1 ty1) (Var x2 ty2) ↔ LEX mlstring_lt type_lt (x1, ty1) (x2, ty2)) ∧
    (∀ (a3 : type) (a2 : mlstring) (a1 : type) (a0 : mlstring),
      term_lt (Var a0 a1) (Const a2 a3) ↔ True) ∧
    (∀ (a7 a6 : term) (a5 : type) (a4 : mlstring), term_lt (Var a4 a5) (Comb a6 a7) ↔ True) ∧
    (∀ (a9 : type) (a8 : mlstring) (a11 a10 : term), term_lt (Var a8 a9) (Abs a10 a11) ↔ True) ∧
    (∀ (a15 : type) (a14 : mlstring) (a13 : type) (a12 : mlstring),
      term_lt (Const a12 a13) (Var a14 a15) ↔ False) ∧
    (∀ (x2 x1 : mlstring) (ty2 ty1 : type),
      term_lt (Const x1 ty1) (Const x2 ty2) ↔ LEX mlstring_lt type_lt (x1, ty1) (x2, ty2)) ∧
    (∀ (a19 a18 : term) (a17 : type) (a16 : mlstring), term_lt (Const a16 a17) (Comb a18 a19) ↔ True) ∧
    (∀ (a23 a22 : term) (a21 : type) (a20 : mlstring), term_lt (Const a20 a21) (Abs a22 a23) ↔ True) ∧
    (∀ (a27 : type) (a26 : mlstring) (a25 a24 : term), term_lt (Comb a24 a25) (Var a26 a27) ↔ False) ∧
    (∀ (a31 : type) (a30 : mlstring) (a29 a28 : term), term_lt (Comb a28 a29) (Const a30 a31) ↔ False) ∧
    (∀ (t2 t1 s2 s1 : term),
      term_lt (Comb s1 s2) (Comb t1 t2) ↔ LEX term_lt term_lt (s1, s2) (t1, t2)) ∧
    (∀ (a35 a34 a33 a32 : term), term_lt (Comb a32 a33) (Abs a34 a35) ↔ True) ∧
    (∀ (a39 : type) (a38 : mlstring) (a37 a36 : term), term_lt (Abs a36 a37) (Var a38 a39) ↔ False) ∧
    (∀ (a43 : type) (a42 : mlstring) (a41 a40 : term), term_lt (Abs a40 a41) (Const a42 a43) ↔ False) ∧
    (∀ (a47 a46 a45 a44 : term), term_lt (Abs a44 a45) (Comb a46 a47) ↔ False) ∧
    (∀ (t2 t1 s2 s1 : term),
      term_lt (Abs s1 s2) (Abs t1 t2) ↔ LEX term_lt term_lt (s1, s2) (t1, t2)) := by
  repeat' apply And.intro
  all_goals intros; constructor
  all_goals first | (solve | intro h; cases h <;> first | assumption | trivial | exact Or.inl ‹_› | exact Or.inr ⟨rfl, ‹_›⟩) | (solve | intro h; constructor <;> assumption) | (solve | rintro (h | ⟨h,k⟩); exact .comb_fst h; cases h; exact .comb_snd k) | (solve | rintro (h | ⟨h,k⟩); exact .abs_fst h; cases h; exact .abs_snd k) | (intro h; cases h)

/- HOL4: Theorem type_cmp_refl[simp]:
   type_cmp t t = EQUAL -/
theorem type_cmp_refl (t : type) : type_cmp t t = EQUAL := by
  simp [type_cmp, TO_of_LinearOrder]

/- HOL4: Theorem term_cmp_refl[simp]:
   term_cmp t t = EQUAL -/
theorem term_cmp_refl (t : term) : term_cmp t t = EQUAL := by
  simp [term_cmp, TO_of_LinearOrder]

/- HOL4: Theorem irreflexive_type_lt[local]:
  irreflexive type_lt -/
theorem irreflexive_type_lt : irreflexive type_lt := by
  intro t
  induction t using TYPE_SUBST.induct with
  | case1 x => exact fun h => Aux.PartA.nameIrrefl _ ((type_lt_thm.1 ..).mp h)
  | case2 c l ih =>
    intro h
    rcases (type_lt_thm.2.2.2 ..).mp h with h | ⟨_,h⟩
    · exact Aux.PartA.nameIrrefl _ h
    · suffices ¬ LLEX type_lt l l from this h
      revert ih
      generalize l = ls
      intro ih
      induction ls with
      | nil => simp [LLEX]
      | cons x l ik =>
        have hx := ih x (List.mem_cons_self ..)
        have hl := ik (fun t ht => ih t (List.mem_cons_of_mem _ ht))
        simp [LLEX,hx,hl]

/- HOL4: Theorem trichotomous_type_lt[local]:
  trichotomous type_lt -/
theorem trichotomous_type_lt : trichotomous type_lt := by
  intro t
  induction t using TYPE_SUBST.induct with
  | case1 x =>
    intro u; cases u with
    | Tyvar y => simpa [type_lt_thm,or_comm,or_left_comm,or_assoc] using mlstring_lt_cases x y
    | Tyapp => exact .inl .tyvar_tyapp
  | case2 c l ih =>
    intro u
    cases u with
    | Tyvar => exact .inr (.inl .tyvar_tyapp)
    | Tyapp d m =>
      have hn := mlstring_lt_cases c d
      have hl := Aux.PartA.llexTri l m ih
      simp [type_lt_thm,LEX]; grind

/- HOL4: Theorem transitive_type_lt[local]:
  ∀x y. type_lt x y ⇒ ∀z. type_lt y z ⇒ type_lt x z -/
theorem transitive_type_lt :
    ∀ (x y : type), type_lt x y → ∀ (z : type), type_lt y z → type_lt x z := by
  intro x
  induction x using TYPE_SUBST.induct with
  | case1 a =>
    intro y h z k
    cases y <;> cases z <;> simp_all [type_lt_thm,LEX] <;> grind [mlstring_lt_trans]
  | case2 a l ih =>
    intro y h z k
    cases y with
    | Tyvar => simp [type_lt_thm] at h
    | Tyapp b m =>
      cases z with
      | Tyvar => simp [type_lt_thm] at k
      | Tyapp c n =>
        have hl := Aux.PartA.llexTrans l m n (fun u hu v w hv hw => ih u hu v hv w hw)
        simp only [type_lt_thm,LEX] at *
        grind [mlstring_lt_trans]

/- HOL4: Theorem StrongLinearOrder_type_lt:
   StrongLinearOrder type_lt -/
theorem StrongLinearOrder_type_lt : StrongLinearOrder type_lt := by
  exact ⟨⟨irreflexive_type_lt, fun x y z h => transitive_type_lt x y h z⟩, trichotomous_type_lt⟩

/- HOL4: Theorem TotOrd_type_cmp:
   TotOrd type_cmp -/
theorem TotOrd_type_cmp : TotOrd type_cmp := by
  exact Aux.PartA.totOrdLT StrongLinearOrder_type_lt

/- HOL4: Theorem irreflexive_term_lt[local]:
  irreflexive term_lt -/
theorem irreflexive_term_lt : irreflexive term_lt := by
  intro t
  induction t with
  | Var => rw [term_lt_thm.1]; exact fun h => h.elim (Aux.PartA.nameIrrefl _) (fun k => irreflexive_type_lt _ k.2)
  | Const => intro h; cases h with | const_const h => exact h.elim (Aux.PartA.nameIrrefl _) (fun k => irreflexive_type_lt _ k.2)
  | Comb a b ih ik => intro h; cases h <;> contradiction
  | Abs a b ih ik => intro h; cases h <;> contradiction

/- HOL4: Theorem trichotomous_term_lt[local]:
  trichotomous term_lt -/
theorem trichotomous_term_lt : trichotomous term_lt := by
  have htri : ∀ x y, type_lt x y ∨ type_lt y x ∨ x = y := trichotomous_type_lt
  intro t
  induction t with
  | Var x tx =>
    intro u; cases u <;> simp [term_lt_thm,LEX] <;> grind [mlstring_lt_cases]
  | Const x tx =>
    intro u; cases u <;> simp [term_lt_thm,LEX] <;> grind [mlstring_lt_cases]
  | Comb a b ih ik => intro u; cases u <;> simp [term_lt_thm,LEX] <;> grind
  | Abs a b ih ik => intro u; cases u <;> simp [term_lt_thm,LEX] <;> grind

/- HOL4: Theorem transitive_term_lt[local]:
  ∀x y. term_lt x y ⇒ ∀z. term_lt y z ⇒ term_lt x z -/
theorem transitive_term_lt :
    ∀ (x y : term), term_lt x y → ∀ (z : term), term_lt y z → term_lt x z := by
  intro t
  induction t <;> intro u h v k <;> cases u <;> cases v <;> simp_all [term_lt_thm,LEX] <;>
    grind [mlstring_lt_trans,transitive_type_lt]

/- HOL4: Theorem StrongLinearOrder_term_lt:
   StrongLinearOrder term_lt -/
theorem StrongLinearOrder_term_lt : StrongLinearOrder term_lt := by
  exact ⟨⟨irreflexive_term_lt, fun x y z h => transitive_term_lt x y h z⟩, trichotomous_term_lt⟩

/- HOL4: Theorem TotOrd_term_cmp:
   TotOrd term_cmp -/
theorem TotOrd_term_cmp : TotOrd term_cmp := by
  exact Aux.PartA.totOrdLT StrongLinearOrder_term_lt

/- HOL4: Theorem StrongLinearOrder_irreflexive[local]:
  StrongLinearOrder R ⇒ irreflexive R -/
theorem StrongLinearOrder_irreflexive {α : Type} (R : α → α → Prop) :
    StrongLinearOrder R → irreflexive R := by
  exact fun h => h.1.1

/- HOL4: Theorem irreflexive_mlstring_lt[local] (statement):
   irreflexive mlstring_lt -/
theorem irreflexive_mlstring_lt : irreflexive mlstring_lt := by
  exact Aux.PartA.nameIrrefl

/- HOL4: Theorem LLEX_irreflexive[local]:
  ∀R. irreflexive R ⇒ irreflexive (LLEX R) -/
theorem LLEX_irreflexive {α : Type} : ∀ (R : α → α → Prop), irreflexive R → irreflexive (LLEX R) := by
  intro R h l
  induction l <;> simp_all [LLEX, irreflexive]

/- HOL4: Theorem irreflexive_LLEX_type_lt[local] (statement):
   irreflexive (LLEX type_lt) -/
theorem irreflexive_LLEX_type_lt : irreflexive (LLEX type_lt) := by
  exact LLEX_irreflexive _ irreflexive_type_lt

/- HOL4: Theorem type_cmp_thm:
   ∀t1 t2.  type_cmp t1 t2 =
    case (t1,t2) of
    | (Tyvar x1, Tyvar x2) => mlstring$compare x1 x2
    | (Tyvar _, _) => LESS
    | (_, Tyvar _) => GREATER
    | (Tyapp x1 a1, Tyapp x2 a2) => pair_cmp mlstring$compare (list_cmp type_cmp) (x1,a1) (x2,a2) -/
theorem type_cmp_thm :
    ∀ (t1 t2 : type), type_cmp t1 t2 =
      match t1, t2 with
      | Tyvar x1, Tyvar x2 => mlstring.compare x1 x2
      | Tyvar _, Tyapp _ _ => LESS
      | Tyapp _ _, Tyvar _ => GREATER
      | Tyapp x1 a1, Tyapp x2 a2 => pair_cmp mlstring.compare (list_cmp type_cmp) (x1, a1) (x2, a2) := by
  intro t u
  have hs : ∀ a b, (type_cmp a b = EQUAL ↔ a = b) ∧ (type_cmp a b = LESS ↔ type_lt a b) :=
    Aux.PartA.cmpSpec _ irreflexive_type_lt
  cases t <;> cases u <;> apply Aux.PartA.cmpEqLess <;>
    simp [hs,Aux.PartA.pairCmpSpec Aux.PartA.stringCmpSpec (Aux.PartA.listCmpSpec hs),Aux.PartA.stringCmpSpec,type_lt_thm,LEX]

/- HOL4: Theorem type_cmp_ind:
   ∀P.
      (∀t1 t2.
        (∀x1 a1 x2 a2 x y.
          t1 = Tyapp x1 a1 ∧
          t2 = Tyapp x2 a2 ∧
          MEM x a1 ∧ MEM y a2 ⇒
          P x y)
        ⇒ P t1 t2)
      ⇒ ∀t1 t2. P t1 t2 -/
theorem type_cmp_ind :
    ∀ (P : type → type → Prop),
      (∀ (t1 t2 : type),
        (∀ (x1 : mlstring) (a1 : List type) (x2 : mlstring) (a2 : List type) (x y : type),
          t1 = Tyapp x1 a1 ∧ t2 = Tyapp x2 a2 ∧ MEM x a1 ∧ MEM y a2 → P x y) →
        P t1 t2) →
      ∀ (t1 t2 : type), P t1 t2 := by
  intro P step t
  induction t using TYPE_SUBST.induct with
  | case1 => intro u; apply step; simp
  | case2 c args ih =>
    intro u
    apply step
    rintro _ _ _ _ x y ⟨he, _, hx, _⟩
    cases he
    exact ih x hx y

/- HOL4: Theorem term_cmp_thm:
   ∀t1 t2. term_cmp t1 t2 =
    case (t1,t2) of
    | (Var x1 ty1, Var x2 ty2) => pair_cmp mlstring$compare type_cmp (x1,ty1) (x2,ty2)
    | (Var _ _, _) => LESS
    | (_, Var _ _) => GREATER
    | (Const x1 ty1, Const x2 ty2) => pair_cmp mlstring$compare type_cmp (x1,ty1) (x2,ty2)
    | (Const _ _, _) => LESS
    | (_, Const _ _) => GREATER
    | (Comb s1 t1, Comb s2 t2) => pair_cmp term_cmp term_cmp (s1,t1) (s2,t2)
    | (Comb _ _, _) => LESS
    | (_, Comb _ _) => GREATER
    | (Abs s1 t1, Abs s2 t2) => pair_cmp term_cmp term_cmp (s1,t1) (s2,t2)
    | (Abs _ _, _) => LESS
    | (_, Abs _ _) => GREATER
   (the wildcard rows are written out for all 16 constructor pairs, as in the stored theorem) -/
theorem term_cmp_thm :
    ∀ (t1 t2 : term), term_cmp t1 t2 =
      match t1, t2 with
      | Var x1 ty1, Var x2 ty2 => pair_cmp mlstring.compare type_cmp (x1, ty1) (x2, ty2)
      | Var _ _, Const _ _ => LESS
      | Var _ _, Comb _ _ => LESS
      | Var _ _, Abs _ _ => LESS
      | Const _ _, Var _ _ => GREATER
      | Const x1 ty1, Const x2 ty2 => pair_cmp mlstring.compare type_cmp (x1, ty1) (x2, ty2)
      | Const _ _, Comb _ _ => LESS
      | Const _ _, Abs _ _ => LESS
      | Comb _ _, Var _ _ => GREATER
      | Comb _ _, Const _ _ => GREATER
      | Comb s1 t1, Comb s2 t2 => pair_cmp term_cmp term_cmp (s1, t1) (s2, t2)
      | Comb _ _, Abs _ _ => LESS
      | Abs _ _, Var _ _ => GREATER
      | Abs _ _, Const _ _ => GREATER
      | Abs _ _, Comb _ _ => GREATER
      | Abs s1 t1, Abs s2 t2 => pair_cmp term_cmp term_cmp (s1, t1) (s2, t2) := by
  intro t u
  have hs : ∀ a b, (type_cmp a b = EQUAL ↔ a = b) ∧ (type_cmp a b = LESS ↔ type_lt a b) :=
    Aux.PartA.cmpSpec _ irreflexive_type_lt
  have ht : ∀ a b, (term_cmp a b = EQUAL ↔ a = b) ∧ (term_cmp a b = LESS ↔ term_lt a b) :=
    Aux.PartA.cmpSpec _ irreflexive_term_lt
  cases t <;> cases u <;> apply Aux.PartA.cmpEqLess <;>
    simp [ht,Aux.PartA.pairCmpSpec Aux.PartA.stringCmpSpec hs,Aux.PartA.pairCmpSpec ht ht,term_lt_thm,LEX]

/- HOL4: Theorem term_cmp_ind:
   ∀P.
      (∀t1 t2.
        (∀x1 y1 x2 y2.
          t1 = Comb x1 y1 ∧ t2 = Comb x2 y2 ⇒
            P x1 x2) ∧
        (∀x1 y1 x2 y2.
          t1 = Comb x1 y1 ∧ t2 = Comb x2 y2 ⇒
            P y1 y2) ∧
        (∀x1 y1 x2 y2.
          t1 = Abs x1 y1 ∧ t2 = Abs x2 y2 ⇒
            P x1 x2) ∧
        (∀x1 y1 x2 y2.
          t1 = Abs x1 y1 ∧ t2 = Abs x2 y2 ⇒
            P y1 y2)
        ⇒ P t1 t2)
      ⇒ ∀t1 t2. P t1 t2 -/
theorem term_cmp_ind :
    ∀ (P : term → term → Prop),
      (∀ (t1 t2 : term),
        (∀ (x1 y1 x2 y2 : term), t1 = Comb x1 y1 ∧ t2 = Comb x2 y2 → P x1 x2) ∧
        (∀ (x1 y1 x2 y2 : term), t1 = Comb x1 y1 ∧ t2 = Comb x2 y2 → P y1 y2) ∧
        (∀ (x1 y1 x2 y2 : term), t1 = Abs x1 y1 ∧ t2 = Abs x2 y2 → P x1 x2) ∧
        (∀ (x1 y1 x2 y2 : term), t1 = Abs x1 y1 ∧ t2 = Abs x2 y2 → P y1 y2) →
        P t1 t2) →
      ∀ (t1 t2 : term), P t1 t2 := by
  intro P step t
  induction t with
  | Var => intro u; apply step; simp
  | Const => intro u; apply step; simp
  | Comb s t ih ik => intro u; apply step; simp; grind
  | Abs s t ih ik => intro u; apply step; simp; grind

/- HOL4: Theorem ALPHAVARS_ordav[local]:
  ∀env tp. ALPHAVARS env tp ⇒ ordav env (FST tp) (SND tp) = EQUAL -/
theorem ALPHAVARS_ordav :
    ∀ (env : List (term × term)) (tp : term × term),
      ALPHAVARS env tp → ordav env tp.1 tp.2 = EQUAL := by
  intro e
  induction e with
  | nil => rintro ⟨a,b⟩ h; change a = b at h; subst b; exact term_cmp_refl _
  | cons p e ih =>
    rcases p with ⟨u,v⟩
    rintro ⟨a,b⟩ (h | ⟨h1,h2,h⟩)
    · cases h; simp [ordav]
    · simp [ordav, Ne.symm h1, Ne.symm h2, ih (a,b) h]

/- HOL4: Theorem ordav_ALPHAVARS[local]:
  ∀env t1 t2. ordav env t1 t2 = EQUAL ⇒ ALPHAVARS env (t1,t2) -/
theorem ordav_ALPHAVARS :
    ∀ (env : List (term × term)) (t1 t2 : term), ordav env t1 t2 = EQUAL → ALPHAVARS env (t1, t2) := by
  intro e
  induction e with
  | nil => exact fun a b h => (TotOrd_term_cmp.1 a b).mp h
  | cons p e ih =>
    rcases p with ⟨u,v⟩
    intro a b h
    by_cases ha : a = u <;> by_cases hb : b = v <;>
      simp_all [ALPHAVARS, ordav, eq_comm]

/- HOL4: Theorem ALPHAVARS_eq_ordav:
   ∀env t1 t2. ALPHAVARS env (t1,t2) ⇔ ordav env t1 t2 = EQUAL -/
theorem ALPHAVARS_eq_ordav :
    ∀ (env : List (term × term)) (t1 t2 : term), ALPHAVARS env (t1, t2) ↔ ordav env t1 t2 = EQUAL := by
  exact fun e x y => ⟨ALPHAVARS_ordav e (x,y), ordav_ALPHAVARS e x y⟩

/- HOL4: Theorem RACONV_orda[local]:
  ∀env tp. RACONV env tp ⇒ orda env (FST tp) (SND tp) = EQUAL -/
theorem RACONV_orda :
    ∀ (env : List (term × term)) (tp : term × term),
      holSyntax.RACONV env tp → orda env tp.1 tp.2 = EQUAL := by
  intro e p h
  induction h with
  | var ha => rw [orda.eq_def]; split <;> first | rfl | exact ALPHAVARS_ordav _ _ ha
  | const => rw [orda.eq_def]; split <;> first | rfl | exact term_cmp_refl _
  | comb _ _ ih ik => rw [orda.eq_def]; split <;> simp_all
  | abs ht _ ih => rw [orda.eq_def]; split <;> simp_all [type_cmp_refl]

/- HOL4: Theorem orda_RACONV[local]:
  ∀env t1 t2. orda env t1 t2 = EQUAL ⇒ RACONV env (t1,t2) -/
theorem orda_RACONV :
    ∀ (env : List (term × term)) (t1 t2 : term), orda env t1 t2 = EQUAL → holSyntax.RACONV env (t1, t2) := by
  intro e a
  induction a generalizing e with
  | Var x ty =>
    intro b h; rw [orda.eq_def] at h
    split at h
    · rename_i he; rcases he with ⟨rfl,rfl⟩; exact ACONV_REFL _
    · cases b <;> simp_all <;> exact .var (ordav_ALPHAVARS _ _ _ h)
  | Const x ty =>
    intro b h; rw [orda.eq_def] at h
    split at h
    · rename_i he; rcases he with ⟨rfl,rfl⟩; exact ACONV_REFL _
    · cases b <;> simp_all
      obtain he := (TotOrd_term_cmp.1 ..).mp h; cases he; exact .const
  | Comb s t ih ik =>
    intro b h; rw [orda.eq_def] at h
    split at h
    · rename_i he; rcases he with ⟨rfl,rfl⟩; exact ACONV_REFL _
    · cases b <;> simp_all
      split at h <;> first | contradiction | exact .comb (ih _ _ (by assumption)) (ik _ _ h)
  | Abs v t _ ih =>
    intro b h; rw [orda.eq_def] at h
    split at h
    · rename_i he; rcases he with ⟨rfl,rfl⟩; exact ACONV_REFL _
    · cases b <;> simp_all
      split at h <;> first | contradiction | exact .abs ((TotOrd_type_cmp.1 ..).mp (by assumption)) (ih _ _ h)

/- HOL4: Theorem RACONV_eq_orda:
   ∀env t1 t2. RACONV env (t1,t2) ⇔ orda env t1 t2 = EQUAL -/
theorem RACONV_eq_orda :
    ∀ (env : List (term × term)) (t1 t2 : term),
      holSyntax.RACONV env (t1, t2) ↔ orda env t1 t2 = EQUAL := by
  exact fun e x y => ⟨RACONV_orda e (x,y), orda_RACONV e x y⟩

/- HOL4: Theorem ACONV_eq_orda:
   ∀t1 t2. ACONV t1 t2 = (orda [] t1 t2 = EQUAL) -/
theorem ACONV_eq_orda : ∀ (t1 t2 : term), ACONV t1 t2 ↔ orda [] t1 t2 = EQUAL := by
  exact RACONV_eq_orda []

/- HOL4: Theorem ordav_FILTER:
   ∀env x y. ordav env x y =
      case FILTER (λ(x',y'). x' = x ∨ y' = y) env of
      | [] => term_cmp x y
      | ((x',y')::_) => if x' = x then if y' = y then EQUAL else LESS else GREATER -/
theorem ordav_FILTER :
    ∀ (env : List (term × term)) (x y : term), ordav env x y =
      match FILTER (fun p : term × term => p.1 = x ∨ p.2 = y) env with
      | [] => term_cmp x y
      | (x', y') :: _ => if x' = x then (if y' = y then EQUAL else LESS) else GREATER := by
  intro e
  induction e with
  | nil => intros; simp [ordav, FILTER]
  | cons p e ih =>
    rcases p with ⟨a,b⟩
    intro x y
    by_cases hx : x = a <;> by_cases hy : y = b <;>
      simp_all [ordav, FILTER, eq_comm]

/- HOL4: Theorem ordav_sym:
   ∀env v1 v2. flip_ord (ordav env v1 v2) = ordav (MAP (λ(x,y). (y,x)) env) v2 v1 -/
theorem ordav_sym :
    ∀ (env : List (term × term)) (v1 v2 : term),
      flip_ord (ordav env v1 v2) = ordav (MAP (fun p : term × term => (p.2, p.1)) env) v2 v1 := by
  intro e
  induction e with
  | nil => exact fun a b => Aux.PartA.noCompareSelf _ TotOrd_term_cmp a b
  | cons p e ih =>
    rcases p with ⟨x,y⟩
    intro a b
    by_cases ha : a = x <;> by_cases hb : b = y <;> simp_all [MAP,ordav,flip_ord,invert_comparison]

/- HOL4: Theorem orda_sym:
   ∀env t1 t2. flip_ord (orda env t1 t2) = orda (MAP (λ(x,y). (y,x)) env) t2 t1 -/
theorem orda_sym :
    ∀ (env : List (term × term)) (t1 t2 : term),
      flip_ord (orda env t1 t2) = orda (MAP (fun p : term × term => (p.2, p.1)) env) t2 t1 := by
  have unfoldOrd := Aux.PartA.ordaCases fun e t h => RACONV_orda e (t,t) (RACONV_REFL t e h)
  intro e a
  induction a generalizing e with
  | Var => intro b; cases b <;> rw [unfoldOrd,unfoldOrd] <;> first | rfl | exact ordav_sym _ _ _
  | Const => intro b; cases b <;> rw [unfoldOrd,unfoldOrd] <;> first | rfl | exact Aux.PartA.noCompareSelf _ TotOrd_term_cmp _ _
  | Comb a b ih ik =>
    intro u; cases u <;> rw [unfoldOrd,unfoldOrd] <;> first | rfl | (simp only; rw [← ih,← ik]; cases orda e a _ <;> rfl)
  | Abs v t _ ih =>
    intro u; cases u <;> rw [unfoldOrd,unfoldOrd] <;> try rfl
    rename_i w b
    have hh := ih ((v,w)::e) b
    simp only [MAP,List.map_cons] at hh
    have ht := Aux.PartA.noCompareSelf _ TotOrd_type_cmp (typeof v) (typeof w)
    simp only
    rw [← ht,← hh]
    cases type_cmp (typeof v) (typeof w) <;> rfl

/- HOL4: Theorem antisymmetric_alpha_lt:
   antisymmetric alpha_lt -/
theorem antisymmetric_alpha_lt : antisymmetric alpha_lt := by
  intro x y h k
  have hh := orda_sym [] x y
  change orda [] x y = LESS at h
  change orda [] y x = LESS at k
  simp [h, k, MAP, flip_ord, invert_comparison] at hh

/- HOL4: Theorem orda_thm[local]:
  ∀env t1 t2. orda env t1 t2 = <the `else` branch of the right-hand side of orda_def>
   i.e. (orda_def as stored)
      case (t1,t2) of
        (Var v26 v27,Var v42 v43) => ordav env t1 t2
      | (Var v26 v27,Const v44 v45) => Less
      | (Var v26 v27,Comb v46 v47) => Less
      | (Var v26 v27,Abs v48 v49) => Less
      | (Const v28 v29,Var v58 v59) => Greater
      | (Const v28 v29,Const v60 v61) => term_cmp t1 t2
      | (Const v28 v29,Comb v62 v63) => Less
      | (Const v28 v29,Abs v64 v65) => Less
      | (Comb v30 v31,Var v74 v75) => Greater
      | (Comb v30 v31,Const v76 v77) => Greater
      | (Comb v30 v31,Comb v78 v79) => (let c = orda env v30 v78 in if c ≠ Equal then c else orda env v31 v79)
      | (Comb v30 v31,Abs v80 v81) => Less
      | (Abs v32 v33,Var v82 v83) => Greater
      | (Abs v32 v33,Const v84 v85) => Greater
      | (Abs v32 v33,Comb v86 v87) => Greater
      | (Abs v32 v33,Abs v88 v89) =>
        (let c = type_cmp (typeof v32) (typeof v88) in if c ≠ Equal then c else orda ((v32,v88)::env) v33 v89) -/
theorem orda_thm :
    ∀ (env : List (term × term)) (t1 t2 : term), orda env t1 t2 =
      match t1, t2 with
      | Var _ _, Var _ _ => ordav env t1 t2
      | Var _ _, Const _ _ => LESS
      | Var _ _, Comb _ _ => LESS
      | Var _ _, Abs _ _ => LESS
      | Const _ _, Var _ _ => GREATER
      | Const _ _, Const _ _ => term_cmp t1 t2
      | Const _ _, Comb _ _ => LESS
      | Const _ _, Abs _ _ => LESS
      | Comb _ _, Var _ _ => GREATER
      | Comb _ _, Const _ _ => GREATER
      | Comb s1 t1', Comb s2 t2' =>
        let c := orda env s1 s2
        if c ≠ EQUAL then c else orda env t1' t2'
      | Comb _ _, Abs _ _ => LESS
      | Abs _ _, Var _ _ => GREATER
      | Abs _ _, Const _ _ => GREATER
      | Abs _ _, Comb _ _ => GREATER
      | Abs s1 t1', Abs s2 t2' =>
        let c := type_cmp (typeof s1) (typeof s2)
        if c ≠ EQUAL then c else orda ((s1, s2) :: env) t1' t2' := by
  exact Aux.PartA.ordaCases fun e t h => RACONV_orda e (t,t) (RACONV_REFL t e h)

/- HOL4: Theorem ordav_lx_trans[local]:
  ∀t1 t2 t3 env1 env2.
    ordav env1 t1 t2 ≠ GREATER ∧
    ordav env2 t2 t3 ≠ GREATER ∧
    MAP SND env1 = MAP FST env2
    ⇒ ordav (ZIP (MAP FST env1, MAP SND env2)) t1 t3 ≠ GREATER ∧
      (ordav env1 t1 t2 = LESS ∨ ordav env2 t2 t3 = LESS ⇒
       ordav (ZIP (MAP FST env1, MAP SND env2)) t1 t3 = LESS) -/
theorem ordav_lx_trans :
    ∀ (t1 t2 t3 : term) (env1 env2 : List (term × term)),
      ordav env1 t1 t2 ≠ GREATER ∧ ordav env2 t2 t3 ≠ GREATER ∧
      MAP Prod.snd env1 = MAP Prod.fst env2 →
      ordav (ZIP (MAP Prod.fst env1, MAP Prod.snd env2)) t1 t3 ≠ GREATER ∧
      (ordav env1 t1 t2 = LESS ∨ ordav env2 t2 t3 = LESS →
        ordav (ZIP (MAP Prod.fst env1, MAP Prod.snd env2)) t1 t3 = LESS) := by
  intro a b c e f
  induction e generalizing f with
  | nil =>
    rintro ⟨h1,h2,hm⟩
    cases f with
    | nil => simpa [ordav,ZIP,MAP] using Aux.PartA.termCmpReflOrder _ TotOrd_term_cmp a b c h1 h2
    | cons => simp [MAP] at hm
  | cons p e ih =>
    rcases p with ⟨x,y⟩
    cases f with
    | nil => simp [MAP]
    | cons q f =>
      rcases q with ⟨v,w⟩
      simp only [MAP,List.map_cons,List.cons.injEq,ZIP,ordav]
      rintro ⟨h1,h2,he,hf⟩
      subst v
      by_cases hx : a = x <;> by_cases hy : b = y <;> by_cases hw : c = w <;> simp_all

/- HOL4: Theorem undo_zip_map_fst[local]:
  p::ZIP(MAP FST l1,MAP SND l2) =
    ZIP (MAP FST ((FST p,v2)::l1), MAP SND ((v2,SND p)::l2)) -/
theorem undo_zip_map_fst {α β γ : Type} (p : α × β) (l1 : List (α × γ)) (l2 : List (γ × β)) (v2 : γ) :
    p :: ZIP (MAP Prod.fst l1, MAP Prod.snd l2) =
      ZIP (MAP Prod.fst ((p.1, v2) :: l1), MAP Prod.snd ((v2, p.2) :: l2)) := by
  simp [ZIP, MAP]

/- HOL4: Theorem orda_lx_trans[local]:
  ∀env1 t1 t2 env2 t3.
    orda env1 t1 t2 ≠ GREATER ∧
    orda env2 t2 t3 ≠ GREATER ∧
    MAP SND env1 = MAP FST env2
    ⇒ orda (ZIP (MAP FST env1, MAP SND env2)) t1 t3 ≠ GREATER ∧
      (orda env1 t1 t2 = LESS ∨ orda env2 t2 t3 = LESS ⇒
       orda (ZIP (MAP FST env1, MAP SND env2)) t1 t3 = LESS) -/
theorem orda_lx_trans :
    ∀ (env1 : List (term × term)) (t1 t2 : term) (env2 : List (term × term)) (t3 : term),
      orda env1 t1 t2 ≠ GREATER ∧ orda env2 t2 t3 ≠ GREATER ∧
      MAP Prod.snd env1 = MAP Prod.fst env2 →
      orda (ZIP (MAP Prod.fst env1, MAP Prod.snd env2)) t1 t3 ≠ GREATER ∧
      (orda env1 t1 t2 = LESS ∨ orda env2 t2 t3 = LESS →
        orda (ZIP (MAP Prod.fst env1, MAP Prod.snd env2)) t1 t3 = LESS) := by
  intro e a
  induction a generalizing e with
  | Var x ty =>
    intro b f c; cases b <;> cases c <;> rw [orda_thm e,orda_thm f,orda_thm (ZIP _)] <;> simp only <;>
      first | exact ordav_lx_trans _ _ _ _ _ | simp
  | Const x ty =>
    intro b f c; cases b <;> cases c <;> rw [orda_thm e,orda_thm f,orda_thm (ZIP _)] <;> simp only <;>
      first | (exact fun h => Aux.PartA.termCmpReflOrder _ TotOrd_term_cmp _ _ _ h.1 h.2.1) | simp
  | Comb a b ih ik =>
    intro s f t; cases s <;> cases t <;> rw [orda_thm e,orda_thm f,orda_thm (ZIP _)] <;> simp only <;> try (solve | simp)
    rename_i a' b' a'' b''
    rintro ⟨h,k,hm⟩
    apply Aux.PartA.chainLex (a := orda e a a') (b := orda f a' a'') (c := orda (ZIP (MAP Prod.fst e,MAP Prod.snd f)) a a'') _ _ ⟨h,k⟩
    · exact fun p => ih e a' f a'' ⟨p.1,p.2,hm⟩
    · exact fun p => ik e b' f b'' ⟨p.1,p.2,hm⟩
  | Abs v a _ ih =>
    intro s f t; cases s <;> cases t <;> rw [orda_thm e,orda_thm f,orda_thm (ZIP _)] <;> simp only <;> try (solve | simp)
    rename_i w b u c
    rintro ⟨h,k,hm⟩
    apply Aux.PartA.chainLex (a := type_cmp (typeof v) (typeof w)) (b := type_cmp (typeof w) (typeof u)) (c := type_cmp (typeof v) (typeof u)) _ _ ⟨h,k⟩
    · exact fun p => Aux.PartA.termCmpReflOrder _ TotOrd_type_cmp _ _ _ p.1 p.2
    · intro p
      simpa [MAP,ZIP] using ih ((v,w)::e) b ((w,u)::f) c ⟨p.1,p.2,by simp_all [MAP]⟩

/- HOL4: Theorem transitive_alpha_lt:
   transitive alpha_lt -/
theorem transitive_alpha_lt : transitive alpha_lt := by
  intro x y z h k
  simpa [ZIP, MAP, alpha_lt] using (orda_lx_trans [] x y [] z ⟨by rw [show orda [] x y = LESS from h]; decide, by rw [show orda [] y z = LESS from k]; decide, rfl⟩).2 (.inl h)

/- HOL4: Theorem alpha_lt_trans_ACONV:
   ∀x y z.
    (ACONV x y ∧ alpha_lt y z ⇒ alpha_lt x z) ∧
    (alpha_lt x y ∧ ACONV y z ⇒ alpha_lt x z) -/
theorem alpha_lt_trans_ACONV :
    ∀ (x y z : term),
      (ACONV x y ∧ alpha_lt y z → alpha_lt x z) ∧ (alpha_lt x y ∧ ACONV y z → alpha_lt x z) := by
  intro x y z
  constructor <;> rintro ⟨h,k⟩
  · have h := (ACONV_eq_orda _ _).mp h
    change orda [] y z = LESS at k
    simpa [ZIP, MAP, alpha_lt] using (orda_lx_trans [] x y [] z ⟨by simp [h],by simp [k],rfl⟩).2 (.inr k)
  · have k := (ACONV_eq_orda _ _).mp k
    change orda [] x y = LESS at h
    simpa [ZIP, MAP, alpha_lt] using (orda_lx_trans [] x y [] z ⟨by simp [h],by simp [k],rfl⟩).2 (.inl h)

/- HOL4: Theorem alpha_lt_not_refl[simp]:
   ∀x. ¬alpha_lt x x -/
theorem alpha_lt_not_refl : ∀ (x : term), ¬ alpha_lt x x := by
  intro x
  unfold alpha_lt
  rw [orda.eq_def]
  simp

/- HOL4: Theorem VFREE_IN_RACONV:
   ∀env p. RACONV env p
            ⇒ ∀x ty. VFREE_IN (Var x ty) (FST p) ∧
                     ¬(∃y. MEM (Var x ty,y) env) ⇔
                     VFREE_IN (Var x ty) (SND p) ∧
                     ¬(∃y. MEM (y,Var x ty) env) -/
theorem VFREE_IN_RACONV :
    ∀ (env : List (term × term)) (p : term × term), holSyntax.RACONV env p →
      ∀ (x : mlstring) (ty : type),
        (VFREE_IN (Var x ty) p.1 ∧ ¬ (∃ y, MEM (Var x ty, y) env) ↔
          VFREE_IN (Var x ty) p.2 ∧ ¬ (∃ y, MEM (y, Var x ty) env)) := by
  intro e p h
  induction h with
  | var hv => exact fun x ty => Aux.PartA.zipFree hv
  | const => intros; simp [VFREE_IN]
  | comb hs ht ih ik =>
    intro x ty
    have h1 := ih x ty
    have h2 := ik x ty
    simp only [VFREE_IN]
    grind
  | abs hv hs ih =>
    intro x ty
    have h := ih x ty
    simp only [VFREE_IN,MEM,List.mem_cons,Prod.mk.injEq] at *
    grind

/- HOL4: Theorem VFREE_IN_ACONV:
   ∀s t x ty. ACONV s t ⇒ (VFREE_IN (Var x ty) s ⇔ VFREE_IN (Var x ty) t) -/
theorem VFREE_IN_ACONV :
    ∀ (s t : term) (x : mlstring) (ty : type),
      ACONV s t → (VFREE_IN (Var x ty) s ↔ VFREE_IN (Var x ty) t) := by
  intro s t x ty h
  simpa [MEM] using VFREE_IN_RACONV [] (s,t) h x ty

/- HOL4: Theorem VFREE_IN_subterm:
   ∀t1 t2. VFREE_IN t1 t2 ⇒ t1 subterm t2 -/
theorem VFREE_IN_subterm : ∀ (t1 t2 : term), VFREE_IN t1 t2 → subterm t1 t2 := by
  intro a b
  induction b with
  | Var => rintro h; cases h; exact .refl _
  | Const => rintro h; cases h; exact .refl _
  | Comb s t ih ik =>
    rintro (h|h)
    · exact (subterm_Comb ..).mpr (.inr (.inl (ih h)))
    · exact (subterm_Comb ..).mpr (.inr (.inr (ik h)))
  | Abs v t _ ih => exact fun h => (subterm_Abs ..).mpr (.inr (.inl (ih h.2)))

/- HOL4: Theorem hypset_ok_nil[simp]:
   hypset_ok [] -/
theorem hypset_ok_nil : hypset_ok [] := by
  trivial

/- HOL4: Theorem hypset_ok_sing[simp]:
   ∀p. hypset_ok [p] -/
theorem hypset_ok_sing : ∀ (p : term), hypset_ok [p] := by
  intro; trivial

/- HOL4: Theorem hypset_ok_cons:
   hypset_ok (h::hs) ⇔
    EVERY (alpha_lt h) hs ∧ hypset_ok hs -/
theorem hypset_ok_cons (h : term) (hs : List term) :
    hypset_ok (h :: hs) ↔ EVERY (alpha_lt h) hs ∧ hypset_ok hs := by
  induction hs generalizing h with
  | nil => simp [hypset_ok,SORTED,EVERY]
  | cons x l ih =>
    change (alpha_lt h x ∧ hypset_ok (x::l)) ↔ (alpha_lt h x ∧ EVERY (alpha_lt h) l) ∧ hypset_ok (x::l)
    constructor
    · rintro ⟨hh, hx⟩
      exact ⟨⟨hh, Aux.PartA.everyMem.mpr fun y hy => transitive_alpha_lt h x y hh (Aux.PartA.everyMem.mp ((ih x).mp hx).1 y hy)⟩, hx⟩
    · exact fun h => ⟨h.1.1,h.2⟩

/- HOL4: Theorem hypset_ok_ALL_DISTINCT:
   ∀h. hypset_ok h ⇒ ALL_DISTINCT h -/
theorem hypset_ok_ALL_DISTINCT : ∀ (h : List term), hypset_ok h → ALL_DISTINCT h := by
  intro l
  induction l with
  | nil => exact fun _ => trivial
  | cons x l ih =>
    intro h
    obtain ⟨he,hs⟩ := (hypset_ok_cons ..).mp h
    exact ⟨fun hx => alpha_lt_not_refl x (Aux.PartA.everyMem.mp he _ hx), ih hs⟩

/- HOL4: Theorem hypset_ok_eq:
   ∀h1 h2.  hypset_ok h1 ∧ hypset_ok h2 ⇒
            ((h1 = h2) ⇔ (set h1 = set h2)) -/
theorem hypset_ok_eq :
    ∀ (h1 h2 : List term), hypset_ok h1 ∧ hypset_ok h2 →
      (h1 = h2 ↔ LIST_TO_SET h1 = LIST_TO_SET h2) := by
  intro l
  induction l with
  | nil =>
    intro m _
    cases m with
    | nil => simp
    | cons y m => constructor; intro h; cases h; intro h; exact False.elim (List.not_mem_nil (Eq.mpr (congrFun h y) (List.mem_cons_self ..) : y ∈ ([] : List term)))
  | cons x l ih =>
    intro m h
    constructor
    · rintro rfl; rfl
    · intro he
      have hm : ∀ a, a ∈ x::l ↔ a ∈ m := fun a => Iff.of_eq (congrFun he a)
      cases m with
      | nil => exact False.elim (List.not_mem_nil ((hm x).mp (List.mem_cons_self ..)))
      | cons y m =>
        obtain ⟨hx,hl⟩ := (hypset_ok_cons ..).mp h.1
        obtain ⟨hy,hk⟩ := (hypset_ok_cons ..).mp h.2
        have heq : x = y := by
          apply Classical.byContradiction
          intro hn
          have h1 := (hm x).mp (List.mem_cons_self ..)
          have h2 := (hm y).mpr (List.mem_cons_self ..)
          obtain hx' := Aux.PartA.everyMem.mp hy x ((List.mem_cons.mp h1).resolve_left hn)
          obtain hy' := Aux.PartA.everyMem.mp hx y ((List.mem_cons.mp h2).resolve_left (Ne.symm hn))
          exact hn (antisymmetric_alpha_lt x y hy' hx')
        subst y
        apply congrArg (List.cons x)
        apply (ih _ ⟨hl,hk⟩).mpr
        funext a; apply propext
        change a ∈ l ↔ a ∈ m
        by_cases ha : a = x
        · subst a
          have h1 := (hypset_ok_ALL_DISTINCT _ h.1).1
          have h2 := (hypset_ok_ALL_DISTINCT _ h.2).1
          simp [h1,h2]
        · simpa [ha] using hm a

/- HOL4: Theorem hypset_ok_append (statement as stored):
   ⊢ ∀L1 L2. hypset_ok (L1 ++ L2) ⇔ hypset_ok L1 ∧ hypset_ok L2 ∧ (L1 = [] ∨ L2 = [] ∨ alpha_lt (LAST L1) (HD L2)) -/
theorem hypset_ok_append :
    ∀ (L1 L2 : List term), hypset_ok (L1 ++ L2) ↔
      hypset_ok L1 ∧ hypset_ok L2 ∧ (L1 = [] ∨ L2 = [] ∨ alpha_lt (LAST L1) (HD L2)) := by
  intro l
  induction l with
  | nil => intro m; simp [hypset_ok_nil]
  | cons a l ih =>
    intro m
    cases l with
    | nil =>
      cases m with
      | nil => simp [hypset_ok_nil,hypset_ok_sing]
      | cons b m => simp [hypset_ok,SORTED,LAST,HD,and_comm]
    | cons b l =>
      change (alpha_lt a b ∧ hypset_ok ((b::l)++m)) ↔ _
      rw [ih]
      change _ ↔ (alpha_lt a b ∧ hypset_ok (b::l)) ∧ hypset_ok m ∧ _
      simp [LAST]; grind

/- HOL4: Theorem hypset_ok_el_less (statement as stored):
   ⊢ ∀ls. hypset_ok ls ⇔ ∀m n. m < n ∧ n < LENGTH ls ⇒ alpha_lt ls❲m❳ ls❲n❳
   (`ls❲m❳` is `EL m ls`) -/
theorem hypset_ok_el_less :
    ∀ (ls : List term), hypset_ok ls ↔
      ∀ (m n : Nat), m < n ∧ n < LENGTH ls → alpha_lt (EL m ls) (EL n ls) := by
  intro l
  have hp : hypset_ok l ↔ l.Pairwise alpha_lt := by
    induction l with
    | nil => simp [hypset_ok_nil]
    | cons x l ih => simp [hypset_ok_cons,Aux.PartA.everyMem,List.pairwise_cons,ih]
  rw [hp,List.pairwise_iff_getElem]
  constructor
  · intro h i j k
    have hi : i < l.length := Nat.lt_trans k.1 k.2
    rw [Aux.PartA.elGet _ i hi,Aux.PartA.elGet _ j k.2]
    exact h _ _ hi k.2 k.1
  · intro h i j hi hj hij
    simpa [Aux.PartA.elGet l i hi,Aux.PartA.elGet l j hj] using h i j ⟨hij,hj⟩

/- HOL4: Theorem term_union_idem[simp]:
   ∀ls. term_union ls ls = ls -/
theorem term_union_idem : ∀ (ls : List term), term_union ls ls = ls := by
  intro l
  induction l with
  | nil => simp [term_union]
  | cons x l ih =>
    have hc : orda [] x x = EQUAL := by rw [orda.eq_def]; simp
    rw [term_union]
    simp [hc, ih]

/- HOL4: Theorem term_union_thm:
   (∀l2. term_union [] l2 = l2) ∧
    (∀l1. term_union l1 [] = l1) ∧
    (∀h1 t1 h2 t2.
          term_union (h1::t1) (h2::t2) =
          case orda [] h1 h2 of
          | EQUAL =>   h1::term_union t1 t2
          | LESS =>    h1::term_union t1 (h2::t2)
          | GREATER => h2::term_union (h1::t1) t2) -/
theorem term_union_thm :
    (∀ (l2 : List term), term_union [] l2 = l2) ∧
    (∀ (l1 : List term), term_union l1 [] = l1) ∧
    (∀ (h1 : term) (t1 : List term) (h2 : term) (t2 : List term),
      term_union (h1 :: t1) (h2 :: t2) =
        match orda [] h1 h2 with
        | .EQUAL => h1 :: term_union t1 t2
        | .LESS => h1 :: term_union t1 (h2 :: t2)
        | .GREATER => h2 :: term_union (h1 :: t1) t2) := by
  refine ⟨fun l => by simp [term_union], ?_, ?_⟩
  · intro l; cases l <;> simp [term_union]
  · intro x l y m; rw [term_union]; cases hc : orda [] x y <;> simp [hc]

/- HOL4: Theorem MEM_term_union_imp:
   ∀l1 l2 x. MEM x (term_union l1 l2) ⇒ MEM x l1 ∨ MEM x l2 -/
theorem MEM_term_union_imp :
    ∀ (l1 l2 : List term) (x : term), MEM x (term_union l1 l2) → MEM x l1 ∨ MEM x l2 := by
  intro a b
  induction a,b using term_union.induct <;> intro x h <;>
    simp_all [term_union_thm.1,term_union_thm.2.1,term_union_thm.2.2,MEM] <;>
    first | grind | (rename_i k; cases hc : orda [] _ _ <;> simp_all <;> grind)

/- HOL4: Theorem hypset_ok_term_union[simp]:
   ∀l1 l2. hypset_ok l1 ∧ hypset_ok l2 ⇒
            hypset_ok (term_union l1 l2) -/
theorem hypset_ok_term_union :
    ∀ (l1 l2 : List term), hypset_ok l1 ∧ hypset_ok l2 → hypset_ok (term_union l1 l2) := by
  intro a b
  induction a,b using term_union.induct with
  | case1 => intro h; simpa [term_union_thm.1] using h.2
  | case2 => intro h; simpa [term_union_thm.2.1] using h.1
  | case3 x xs y ys c he ih =>
    rintro ⟨hx,hy⟩
    try dsimp only [c] at he
    rw [term_union_thm.2.2,he]
    obtain ⟨ha,hs⟩ := (hypset_ok_cons ..).mp hx
    obtain ⟨hb,ht⟩ := (hypset_ok_cons ..).mp hy
    have hk := (ACONV_eq_orda x y).mpr he
    apply (hypset_ok_cons ..).mpr
    exact ⟨Aux.PartA.everyMem.mpr (fun z hz => (MEM_term_union_imp _ _ _ hz).elim (Aux.PartA.everyMem.mp ha _) (fun hz =>
      (alpha_lt_trans_ACONV ..).1 ⟨hk,Aux.PartA.everyMem.mp hb _ hz⟩)),ih ⟨hs,ht⟩⟩
  | case4 x xs y ys c _ he ih =>
    rintro ⟨hx,hy⟩
    try dsimp only [c] at he
    rw [term_union_thm.2.2,he]
    obtain ⟨ha,hs⟩ := (hypset_ok_cons ..).mp hx
    obtain ⟨hb,ht⟩ := (hypset_ok_cons ..).mp hy
    apply (hypset_ok_cons ..).mpr
    exact ⟨Aux.PartA.everyMem.mpr (fun z hz => (MEM_term_union_imp _ _ _ hz).elim
      (Aux.PartA.everyMem.mp ha z) (fun h => (List.mem_cons.mp h).elim (fun e => e ▸ he)
        (fun h => transitive_alpha_lt x y z he (Aux.PartA.everyMem.mp hb _ h)))),ih ⟨hs,hy⟩⟩
  | case5 x xs y ys c hne hnl ih =>
    have he : orda [] x y = GREATER := by dsimp only [c] at hne hnl; cases h : orda [] x y <;> simp_all
    have hlt : alpha_lt y x := by simpa [alpha_lt,MAP,he,flip_ord,invert_comparison] using (orda_sym [] x y).symm
    rintro ⟨hx,hy⟩
    try dsimp only [c] at he
    rw [term_union_thm.2.2,he]
    obtain ⟨ha,hs⟩ := (hypset_ok_cons ..).mp hx
    obtain ⟨hb,ht⟩ := (hypset_ok_cons ..).mp hy
    apply (hypset_ok_cons ..).mpr
    exact ⟨Aux.PartA.everyMem.mpr (fun z hz => (MEM_term_union_imp _ _ _ hz).elim
      (fun h => (List.mem_cons.mp h).elim (fun e => e ▸ hlt)
        (fun h => transitive_alpha_lt y x z hlt (Aux.PartA.everyMem.mp ha _ h)))
      (Aux.PartA.everyMem.mp hb z)),ih ⟨hx,ht⟩⟩

/- HOL4: Theorem EVERY_term_union:
   EVERY P l1 ∧ EVERY P l2 ⇒ EVERY P (term_union l1 l2) -/
theorem EVERY_term_union (P : term → Prop) (l1 l2 : List term) :
    EVERY P l1 ∧ EVERY P l2 → EVERY P (term_union l1 l2) := by
  rintro ⟨h,k⟩
  apply Aux.PartA.everyMem.mpr
  intro x hx
  rcases MEM_term_union_imp _ _ _ hx with hx | hx
  · exact Aux.PartA.everyMem.mp h x hx
  · exact Aux.PartA.everyMem.mp k x hx

/- HOL4: Theorem MEM_term_union:
   ∀h1 h2 t. hypset_ok h1 ∧ hypset_ok h2 ∧ (MEM t h1 ∨ MEM t h2) ⇒
      ∃y. MEM y (term_union h1 h2) ∧ ACONV t y -/
theorem MEM_term_union :
    ∀ (h1 h2 : List term) (t : term), hypset_ok h1 ∧ hypset_ok h2 ∧ (MEM t h1 ∨ MEM t h2) →
      ∃ y, MEM y (term_union h1 h2) ∧ ACONV t y := by
  intro a b
  induction a,b using term_union.induct with
  | case1 l => rintro t ⟨_,_,hm⟩; exact ⟨t,by simpa [MEM,term_union_thm.1] using hm, ACONV_REFL _⟩
  | case2 l _ => rintro t ⟨_,_,hm⟩; exact ⟨t,by simpa [MEM,term_union_thm.2.1] using hm, ACONV_REFL _⟩
  | case3 x xs y ys c he ih =>
    dsimp only [c] at he
    rintro t ⟨ha,hb,hm⟩
    rw [term_union_thm.2.2,he]
    have hcase : t = x ∨ t = y ∨ MEM t xs ∨ MEM t ys := by simpa [MEM,or_assoc,or_left_comm,or_comm] using hm
    rcases hcase with rfl|rfl|hl
    · exact ⟨_,List.mem_cons_self ..,ACONV_REFL _⟩
    · exact ⟨_,List.mem_cons_self ..,ACONV_SYM _ _ ((ACONV_eq_orda ..).mpr he)⟩
    · obtain ⟨z,hz,h⟩ := ih t ⟨((hypset_ok_cons ..).mp ha).2,((hypset_ok_cons ..).mp hb).2,hl⟩
      exact ⟨z,List.mem_cons_of_mem _ hz,h⟩
  | case4 x xs y ys c _ he ih =>
    dsimp only [c] at he
    rintro t ⟨ha,hb,hm⟩
    rw [term_union_thm.2.2,he]
    have hh : t = x ∨ MEM t xs ∨ MEM t (y::ys) := by simpa only [MEM,List.mem_cons,or_assoc] using hm
    rcases hh with rfl|hm
    · exact ⟨_,List.mem_cons_self ..,ACONV_REFL _⟩
    · obtain ⟨z,hz,h⟩ := ih t ⟨((hypset_ok_cons ..).mp ha).2,hb,hm⟩; exact ⟨z,List.mem_cons_of_mem _ hz,h⟩
  | case5 x xs y ys c hn hl ih =>
    have he : orda [] x y = GREATER := by dsimp only [c] at hn hl; cases h : orda [] x y <;> simp_all
    rintro t ⟨ha,hb,hm⟩
    rw [term_union_thm.2.2,he]
    have hh : t = y ∨ MEM t (x::xs) ∨ MEM t ys := by simpa [MEM,or_assoc,or_left_comm,or_comm] using hm
    rcases hh with rfl|hm
    · exact ⟨_,List.mem_cons_self ..,ACONV_REFL _⟩
    · obtain ⟨z,hz,h⟩ := ih t ⟨ha,((hypset_ok_cons ..).mp hb).2,hm⟩; exact ⟨z,List.mem_cons_of_mem _ hz,h⟩

/- HOL4: Theorem term_union_sing_lt[local]:
  ∀ys x. EVERY (λy. alpha_lt x y) ys ⇒ (term_union [x] ys = x::ys) -/
theorem term_union_sing_lt :
    ∀ (ys : List term) (x : term), EVERY (fun y => alpha_lt x y) ys → term_union [x] ys = x :: ys := by
  intro l x h
  cases l with
  | nil => exact term_union_thm.2.1 _
  | cons a l =>
    have hh : orda [] x a = LESS := h.1
    simp [term_union_thm.2.2, hh, term_union_thm.1]

/- HOL4: Theorem term_union_insert:
   ∀ys x zs.
    EVERY (λy. alpha_lt y x) ys ∧
    EVERY (λz. alpha_lt x z) zs
    ⇒ (term_union [x] (ys ++ zs) = ys ++ x::zs) -/
theorem term_union_insert :
    ∀ (ys : List term) (x : term) (zs : List term),
      EVERY (fun y => alpha_lt y x) ys ∧ EVERY (fun z => alpha_lt x z) zs →
      term_union [x] (ys ++ zs) = ys ++ x :: zs := by
  intro ys
  induction ys with
  | nil => exact fun x zs h => term_union_sing_lt zs x h.2
  | cons y ys ih =>
    rintro x zs ⟨⟨hy,ht⟩,hz⟩
    have eq := orda_sym [] y x
    change orda [] y x = LESS at hy
    simp only [hy, MAP, List.map_nil] at eq
    simp only [List.cons_append, term_union_thm.2.2, ← eq]
    exact congrArg _ (ih x zs ⟨ht,hz⟩)

/- HOL4: Theorem term_union_replace:
   ∀ys x x' zs.
    EVERY (λy. alpha_lt y x) ys ∧ ACONV x x' ∧
    EVERY (λz. alpha_lt x z) zs
    ⇒
    term_union [x] (ys ++ x'::zs) = ys ++ x::zs -/
theorem term_union_replace :
    ∀ (ys : List term) (x x' : term) (zs : List term),
      EVERY (fun y => alpha_lt y x) ys ∧ ACONV x x' ∧ EVERY (fun z => alpha_lt x z) zs →
      term_union [x] (ys ++ x' :: zs) = ys ++ x :: zs := by
  intro ys
  induction ys with
  | nil =>
    rintro x x' zs ⟨_,ha,_⟩
    simp [term_union_thm.2.2,(ACONV_eq_orda _ _).mp ha,term_union_thm.1]
  | cons y ys ih =>
    rintro x x' zs ⟨⟨hy,ht⟩,ha,hz⟩
    have eq := orda_sym [] y x
    change orda [] y x = LESS at hy
    simp only [hy, MAP, List.map_nil] at eq
    simp only [List.cons_append, term_union_thm.2.2, ← eq]
    exact congrArg _ (ih x x' zs ⟨ht,ha,hz⟩)

/- HOL4: Theorem MEM_term_union_first:
   ∀h1 h2 t. hypset_ok h1 ∧ hypset_ok h2 ∧ MEM t h1 ⇒ MEM t (term_union h1 h2) -/
theorem MEM_term_union_first :
    ∀ (h1 h2 : List term) (t : term),
      hypset_ok h1 ∧ hypset_ok h2 ∧ MEM t h1 → MEM t (term_union h1 h2) := by
  intro a b
  induction a,b using term_union.induct with
  | case1 => simp [MEM]
  | case2 => simp [term_union_thm.2.1]
  | case3 x xs y ys c h ih =>
    rintro t ⟨ha,hb,hm⟩
    dsimp only [c] at h
    simp only [term_union_thm.2.2,h,MEM,List.mem_cons] at *
    rcases hm with rfl|hm
    · exact Or.inl rfl
    · exact Or.inr (ih _ ⟨((hypset_ok_cons ..).mp ha).2,((hypset_ok_cons ..).mp hb).2,hm⟩)
  | case4 x xs y ys c _ h ih =>
    rintro t ⟨ha,hb,hm⟩
    dsimp only [c] at h
    simp only [term_union_thm.2.2,h,MEM,List.mem_cons] at *
    rcases hm with rfl|hm
    · exact Or.inl rfl
    · exact Or.inr (ih _ ⟨((hypset_ok_cons ..).mp ha).2,hb,hm⟩)
  | case5 x xs y ys c hn hl ih =>
    have h : orda [] x y = GREATER := by dsimp only [c] at hn hl; cases he : orda [] x y <;> simp_all
    rintro t ⟨ha,hb,hm⟩
    rw [term_union_thm.2.2,h]
    exact List.mem_cons_of_mem _ (ih _ ⟨ha,((hypset_ok_cons ..).mp hb).2,hm⟩)

/- HOL4: Theorem term_union_insert_mem:
   ∀c h. hypset_ok h ∧ MEM c h ⇒ (term_union [c] h = h) -/
theorem term_union_insert_mem :
    ∀ (c : term) (h : List term), hypset_ok h ∧ MEM c h → term_union [c] h = h := by
  intro c h
  induction h with
  | nil => simp [MEM]
  | cons x l ih =>
    rintro ⟨hs,hm⟩
    rcases List.mem_cons.mp hm with rfl|hm
    · have he := (ACONV_eq_orda ..).mp (ACONV_REFL c)
      simp [term_union_thm.2.2, he, term_union_thm.1]
    · obtain ⟨ha,hl⟩ := (hypset_ok_cons ..).mp hs
      have hh : orda [] x c = LESS := Aux.PartA.everyMem.mp ha _ hm
      have he := orda_sym [] x c
      simp [hh,MAP,flip_ord,invert_comparison] at he
      simp [term_union_thm.2.2,← he,ih ⟨hl,hm⟩]

/- HOL4: Theorem term_union_insert_remove:
   ∀c h. hypset_ok h ∧ MEM c h ∧ ACONV c' c ⇒ (term_union [c] (term_remove c' h) = h) -/
theorem term_union_insert_remove (c' : term) :
    ∀ (c : term) (h : List term),
      hypset_ok h ∧ MEM c h ∧ ACONV c' c → term_union [c] (term_remove c' h) = h := by
  intro c h
  induction h with
  | nil => simp [MEM]
  | cons a l ih =>
    rintro ⟨hs,hm,ha⟩
    obtain ⟨hall,hl⟩ := (hypset_ok_cons ..).mp hs
    rcases List.mem_cons.mp hm with he|hm
    · subst c
      have he := (ACONV_eq_orda ..).mp ha
      simpa [term_remove,he] using term_union_sing_lt l a hall
    · have hac : alpha_lt a c := Aux.PartA.everyMem.mp hall _ hm
      have hac' := (alpha_lt_trans_ACONV ..).2 ⟨hac,ACONV_SYM _ _ ha⟩
      have hcg : orda [] c a = GREATER := by
        simpa [show orda [] a c = LESS from hac,MAP,flip_ord,invert_comparison] using (orda_sym [] a c).symm
      have hcg' : orda [] c' a = GREATER := by
        simpa [show orda [] a c' = LESS from hac',MAP,flip_ord,invert_comparison] using (orda_sym [] a c').symm
      rw [term_remove]
      simp only [hcg',if_true]
      by_cases he : term_remove c' l = l
      · simp [he,term_union_thm.2.2,hcg,term_union_insert_mem c l ⟨hl,hm⟩]
      · simp [he,term_union_thm.2.2,hcg,ih ⟨hl,hm,ha⟩]

/- HOL4: Theorem term_remove_nil[simp]:
   ∀a. term_remove a [] = [] -/
theorem term_remove_nil : ∀ (a : term), term_remove a [] = [] := by
  intro; rfl

/- HOL4: Theorem MEM_term_remove_imp:
   ∀ls x t. MEM t (term_remove x ls) ⇒
      MEM t ls ∧ (hypset_ok ls ⇒ ¬ACONV x t) -/
theorem MEM_term_remove_imp :
    ∀ (ls : List term) (x t : term), MEM t (term_remove x ls) →
      MEM t ls ∧ (hypset_ok ls → ¬ ACONV x t) := by
  intro l
  induction l with
  | nil => simp [term_remove,MEM]
  | cons a l ih =>
    intro x t
    rw [term_remove]
    cases he : orda [] x a with
    | EQUAL =>
      simp only [reduceCtorEq,if_false,if_true]
      intro ht
      refine ⟨List.mem_cons_of_mem _ ht, fun hs ha => ?_⟩
      have hk := Aux.PartA.everyMem.mp ((hypset_ok_cons ..).mp hs).1 _ ht
      have hax := ACONV_SYM _ _ ((ACONV_eq_orda ..).mpr he)
      have hta := ACONV_TRANS _ _ _ ⟨ACONV_SYM _ _ ha,(ACONV_eq_orda ..).mpr he⟩
      exact alpha_lt_not_refl a ((alpha_lt_trans_ACONV ..).2 ⟨hk,hta⟩)
    | LESS =>
      simp only [reduceCtorEq,if_false]
      intro ht
      refine ⟨ht,fun hs ha => ?_⟩
      rcases List.mem_cons.mp ht with rfl|hm
      · have hh := (ACONV_eq_orda ..).mp ha; simp_all
      · have hk := Aux.PartA.everyMem.mp ((hypset_ok_cons ..).mp hs).1 _ hm
        exact alpha_lt_not_refl t ((alpha_lt_trans_ACONV ..).1 ⟨ACONV_SYM _ _ ha,transitive_alpha_lt _ _ _ he hk⟩)
    | GREATER =>
      simp only [if_true]
      intro ht
      have hm : t ∈ a :: term_remove x l := by split at ht <;> simp_all [MEM]
      rcases List.mem_cons.mp hm with rfl|ht
      · refine ⟨List.mem_cons_self ..,fun _ ha => ?_⟩
        have hh := (ACONV_eq_orda ..).mp ha; simp_all
      · obtain ⟨h1,h2⟩ := ih _ _ ht
        exact ⟨List.mem_cons_of_mem _ h1,fun h => h2 ((hypset_ok_cons ..).mp h).2⟩

/- HOL4: Theorem hypset_ok_term_remove[simp]:
   ∀ls. hypset_ok ls ⇒ ∀t. hypset_ok (term_remove t ls) -/
theorem hypset_ok_term_remove :
    ∀ (ls : List term), hypset_ok ls → ∀ (t : term), hypset_ok (term_remove t ls) := by
  intro l
  induction l with
  | nil => intro _ x; exact hypset_ok_nil
  | cons a l ih =>
    intro hs x
    obtain ⟨ha,hl⟩ := (hypset_ok_cons ..).mp hs
    rw [term_remove]
    split
    · dsimp only; split
      · exact hs
      · exact (hypset_ok_cons ..).mpr ⟨Aux.PartA.everyMem.mpr fun y hy => Aux.PartA.everyMem.mp ha y (MEM_term_remove_imp _ _ _ hy).1,ih hl x⟩
    · split <;> assumption

/- HOL4: Theorem EVERY_term_remove:
   EVERY P ls ⇒ EVERY P (term_remove t ls) -/
theorem EVERY_term_remove (P : term → Prop) (ls : List term) (t : term) :
    EVERY P ls → EVERY P (term_remove t ls) := by
  intro h
  exact Aux.PartA.everyMem.mpr fun x hx => Aux.PartA.everyMem.mp h x (MEM_term_remove_imp _ _ _ hx).1

/- HOL4: Theorem MEM_term_remove:
   ∀h x t. MEM t h ∧ ¬ACONV x t ∧ hypset_ok h
    ⇒ MEM t (term_remove x h) -/
theorem MEM_term_remove :
    ∀ (h : List term) (x t : term), MEM t h ∧ ¬ ACONV x t ∧ hypset_ok h → MEM t (term_remove x h) := by
  intro h
  induction h with
  | nil => simp [term_remove,MEM]
  | cons a l ih =>
    rintro x t ⟨hm,ha,hs⟩
    obtain ⟨hall,hl⟩ := (hypset_ok_cons ..).mp hs
    rw [term_remove]
    cases he : orda [] x a <;> simp only [he, reduceCtorEq, if_false, if_true]
    · exact hm
    · rcases List.mem_cons.mp hm with rfl | ht
      · exact False.elim (ha ((ACONV_eq_orda _ _).mpr he))
      · exact ht
    · split
      · exact hm
      · rcases List.mem_cons.mp hm with rfl | ht
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (ih x t ⟨ht,ha,hl⟩)

/- HOL4: Theorem term_remove_exists:
   ∀c h. term_remove c h ≠ h ⇒ ∃c'. MEM c' h ∧ ACONV c c' -/
theorem term_remove_exists :
    ∀ (c : term) (h : List term), term_remove c h ≠ h → ∃ c', MEM c' h ∧ ACONV c c' := by
  intro c h
  induction h with
  | nil => simp [term_remove]
  | cons a l ih =>
    rw [term_remove]
    cases he : orda [] c a <;> simp [he, MEM]
    · exact Or.inl ((ACONV_eq_orda _ _).mpr he)
    · exact fun h => Or.inr (ih h)

/- HOL4: Theorem term_image_nil[simp]:
   term_image f [] = [] -/
theorem term_image_nil (f : term → term) : term_image f [] = [] := by
  rfl

/- HOL4: Theorem MEM_term_image_imp:
   ∀ls f t. MEM t (term_image f ls) ⇒ ∃x. MEM x ls ∧ t = f x -/
theorem MEM_term_image_imp :
    ∀ (ls : List term) (f : term → term) (t : term), MEM t (term_image f ls) → ∃ x, MEM x ls ∧ t = f x := by
  intro l
  induction l with
  | nil => simp [term_image,MEM]
  | cons a l ih =>
    intro f t
    rw [term_image]
    split
    · rename_i he
      rintro hm
      rcases List.mem_cons.mp hm with rfl|hm
      · exact ⟨t,List.mem_cons_self ..,he.1.symm⟩
      · obtain ⟨x,hx,ht⟩ := ih f t (by rw [he.2]; exact hm)
        exact ⟨x,List.mem_cons_of_mem _ hx,ht⟩
    · intro hm
      rcases MEM_term_union_imp _ _ _ hm with hm|hm
      · exact ⟨a,List.mem_cons_self ..,List.mem_singleton.mp hm⟩
      · obtain ⟨x,hx,ht⟩ := ih f t hm
        exact ⟨x,List.mem_cons_of_mem _ hx,ht⟩

/- HOL4: Theorem hypset_ok_term_image:
   ∀ls f. hypset_ok ls ⇒ hypset_ok (term_image f ls) -/
theorem hypset_ok_term_image :
    ∀ (ls : List term) (f : term → term), hypset_ok ls → hypset_ok (term_image f ls) := by
  intro l
  induction l with
  | nil => exact fun _ _ => hypset_ok_nil
  | cons a l ih =>
    intro f hs
    rw [term_image]; split
    · exact hs
    · exact hypset_ok_term_union _ _ ⟨hypset_ok_sing _,ih f ((hypset_ok_cons ..).mp hs).2⟩

/- HOL4: Theorem MEM_term_image:
   ∀ls f t. MEM t ls ∧ hypset_ok ls ⇒ ∃y. MEM y (term_image f ls) ∧ ACONV (f t) y -/
theorem MEM_term_image :
    ∀ (ls : List term) (f : term → term) (t : term), MEM t ls ∧ hypset_ok ls →
      ∃ y, MEM y (term_image f ls) ∧ ACONV (f t) y := by
  intro l
  induction l with
  | nil => simp [MEM]
  | cons a l ih =>
    rintro f t ⟨hm,hs⟩
    have hl := ((hypset_ok_cons ..).mp hs).2
    rw [term_image]
    split
    · rename_i he
      rcases List.mem_cons.mp hm with h|h
      · subst t; exact ⟨a,List.mem_cons_self ..,by rw [he.1]; exact ACONV_REFL _⟩
      · obtain ⟨y,hy,ha⟩ := ih f t ⟨h,hl⟩; exact ⟨y,List.mem_cons_of_mem _ (he.2 ▸ hy),ha⟩
    · rcases List.mem_cons.mp hm with h|h
      · subst t; exact MEM_term_union _ _ _ ⟨hypset_ok_sing _,hypset_ok_term_image l f hl,.inl (List.mem_cons_self ..)⟩
      · obtain ⟨y,hy,ha⟩ := ih f t ⟨h,hl⟩
        obtain ⟨z,hz,hb⟩ := MEM_term_union [f a] (term_image f l) y ⟨hypset_ok_sing _,hypset_ok_term_image l f hl,.inr hy⟩
        exact ⟨z,hz,ACONV_TRANS _ _ _ ⟨ha,hb⟩⟩

/- HOL4: Theorem VSUBST_HAS_TYPE:
   ∀tm ty ilist.
      tm has_type ty ∧
      (∀s s'. MEM (s',s) ilist ⇒ ∃x ty. (s = Var x ty) ∧ s' has_type ty)
      ⇒ (VSUBST ilist tm) has_type ty -/
theorem VSUBST_HAS_TYPE :
    ∀ (tm : term) (ty : type) (ilist : List (term × term)),
      has_type tm ty ∧ (∀ s s', MEM (s', s) ilist → ∃ x ty, s = Var x ty ∧ has_type s' ty) →
      has_type (VSUBST ilist tm) ty := by
  rintro tm ty i ⟨h,hi⟩
  induction h generalizing i with
  | var => exact Aux.PartA.typedSub _ hi _ _
  | const => exact .const
  | comb _ _ ih ik => exact .comb (ih i hi) (ik i hi)
  | @abs t x ty r ht ih =>
    rw [VSUBST]
    split
    · apply has_type.abs
      apply ih
      intro s s' hm
      rcases List.mem_cons.mp hm with he|hm
      · cases he; exact ⟨_,_,rfl,.var⟩
      · exact Aux.PartA.typedSubFilter _ hi s s' hm
    · exact .abs (ih _ (Aux.PartA.typedSubFilter _ hi))

/- HOL4: Theorem VSUBST_WELLTYPED:
   ∀tm ty ilist.
      welltyped tm ∧
      (∀s s'. MEM (s',s) ilist ⇒ ∃x ty. (s = Var x ty) ∧ s' has_type ty)
      ⇒ welltyped (VSUBST ilist tm)
   (the outer `ty` is not used, so HOL4 gives it the type variable `'a`, here `α`) -/
theorem VSUBST_WELLTYPED {α : Type} :
    ∀ (tm : term) (ty : α) (ilist : List (term × term)),
      welltyped tm ∧ (∀ s s', MEM (s', s) ilist → ∃ x ty, s = Var x ty ∧ has_type s' ty) →
      welltyped (VSUBST ilist tm) := by
  rintro tm _ il ⟨⟨ty,h⟩,k⟩
  exact ⟨_, VSUBST_HAS_TYPE tm ty il ⟨h,k⟩⟩

/- HOL4: Theorem VFREE_IN_VSUBST:
   ∀tm u uty ilist.
      welltyped tm ⇒
      (VFREE_IN (Var u uty) (VSUBST ilist tm) ⇔
       ∃y ty. VFREE_IN (Var y ty) tm ∧
              VFREE_IN (Var u uty) (REV_ASSOCD (Var y ty) ilist (Var y ty))) -/
theorem VFREE_IN_VSUBST :
    ∀ (tm : term) (u : mlstring) (uty : type) (ilist : List (term × term)),
      welltyped tm →
      (VFREE_IN (Var u uty) (VSUBST ilist tm) ↔
        ∃ y ty, VFREE_IN (Var y ty) tm ∧ VFREE_IN (Var u uty) (REV_ASSOCD (Var y ty) ilist (Var y ty))) := by
  intro t
  induction t with
  | Var x ty => intros; simp [VSUBST,VFREE_IN]; grind
  | Const => intros; simp [VSUBST,VFREE_IN]
  | Comb s t ih ik =>
    intro u ut l hw
    obtain ⟨hs,ht,_⟩ := (WELLTYPED_CLAUSES.2.2.1 ..).mp hw
    simp only [VSUBST,VFREE_IN,ih u ut l hs,ik u ut l ht]; grind
  | Abs v t _ ih =>
    intro u ut l hw
    obtain ⟨x,ty,rfl,ht⟩ := (WELLTYPED_CLAUSES.2.2.2 ..).mp hw
    let v := Var x ty
    let l' := FILTER (fun p : term × term => p.2 ≠ v) l
    have hl (k : term) : REV_ASSOCD k l' k = if k ≠ v then REV_ASSOCD k l k else k := by
      by_cases h : k ≠ v <;> simpa [l',h] using Aux.PartA.filterLookup (· ≠ v) l k k
    rw [VSUBST]
    split
    · let zn := VARIANT (VSUBST l' t) (explode x) ty
      let z := Var zn ty
      change (z ≠ Var u ut ∧ VFREE_IN (Var u ut) (VSUBST ((z,v)::l') t)) ↔ _
      rw [ih _ _ _ ht]
      apply Aux.PartA.substFreeAbs v z _ t l _ ⟨_,_,rfl⟩
      · intro k; by_cases he : k = v <;> simp_all [REV_ASSOCD,hl,Ne.symm]
      · intro k kt hn hf hk
        have hfree := (ih zn ty l' ht).mpr ⟨k,kt,hf, by simpa [hl,hn] using hk⟩
        exact VARIANT_THM (VSUBST l' t) (explode x) ty hfree
    · rename_i hc
      change (v ≠ Var u ut ∧ VFREE_IN (Var u ut) (VSUBST l' t)) ↔ _
      rw [ih _ _ _ ht]
      apply Aux.PartA.substFreeAbs v v _ t l l' ⟨_,_,rfl⟩
      · intro k; by_cases he : k=v <;> simp_all [hl]
      · intro k kt hn hf hk
        have hk' : VFREE_IN v (REV_ASSOCD (Var k kt) l' (Var k kt)) := by simpa [hl,hn] using hk
        rcases REV_ASSOCD_MEM l' (Var k kt) (Var k kt) with hm|he
        · exact hc (Aux.PartA.existsMem.mpr ⟨_,hm,hk',hf⟩)
        · rw [he] at hk'; exact hn hk'

/- HOL4: Theorem VSUBST_NIL[simp]:
   ∀tm. VSUBST [] tm = tm -/
theorem VSUBST_NIL : ∀ (tm : term), VSUBST [] tm = tm := by
  intro tm
  induction tm <;> simp_all [VSUBST, REV_ASSOCD, FILTER, EXISTS]

/- HOL4: Theorem INST_CORE_HAS_TYPE:
   ∀n tm env tyin.
      welltyped tm ∧ (sizeof tm = n) ∧
      (∀s s'. MEM (s,s') env ⇒
              ∃x ty. (s = Var x ty) ∧
                     (s' = Var x (TYPE_SUBST tyin ty)))
      ⇒ (∃x ty. (INST_CORE env tyin tm = Clash(Var x (TYPE_SUBST tyin ty))) ∧
                VFREE_IN (Var x ty) tm ∧
                REV_ASSOCD (Var x (TYPE_SUBST tyin ty))
                  env (Var x ty) ≠ Var x ty)
      ∨ (∀x ty. VFREE_IN (Var x ty) tm
                ⇒ REV_ASSOCD (Var x (TYPE_SUBST tyin ty))
                    env (Var x ty) = Var x ty) ∧
        (∃tm'. INST_CORE env tyin tm = Result tm' ∧
               tm' has_type (TYPE_SUBST tyin (typeof tm)) ∧
               (∀u uty. VFREE_IN (Var u uty) tm' ⇔
                        ∃oty. VFREE_IN (Var u oty) tm ∧
                              uty = TYPE_SUBST tyin oty)) -/
theorem INST_CORE_HAS_TYPE :
    ∀ (n : Nat) (tm : term) (env : List (term × term)) (tyin : List (type × type)),
      welltyped tm ∧ holSyntax.sizeof tm = n ∧
      (∀ s s', MEM (s, s') env → ∃ x ty, s = Var x ty ∧ s' = Var x (TYPE_SUBST tyin ty)) →
      (∃ x ty, INST_CORE env tyin tm = Clash (Var x (TYPE_SUBST tyin ty)) ∧
        VFREE_IN (Var x ty) tm ∧
        REV_ASSOCD (Var x (TYPE_SUBST tyin ty)) env (Var x ty) ≠ Var x ty) ∨
      ((∀ x ty, VFREE_IN (Var x ty) tm →
          REV_ASSOCD (Var x (TYPE_SUBST tyin ty)) env (Var x ty) = Var x ty) ∧
        (∃ tm', INST_CORE env tyin tm = Result tm' ∧
          has_type tm' (TYPE_SUBST tyin (typeof tm)) ∧
          (∀ u uty, VFREE_IN (Var u uty) tm' ↔
            ∃ oty, VFREE_IN (Var u oty) tm ∧ uty = TYPE_SUBST tyin oty))) := by
  rintro n t e i ⟨hw,_,_⟩
  have retry (env : List (term × term)) (x : mlstring) (ty : type) (body : term)
      (hwt : welltyped body)
      (h0 : Aux.PartA.instInfo [] i body (INST_CORE [] i body)) :
      let z := VARIANT (RESULT (INST_CORE [] i body)) (explode x) (TYPE_SUBST i ty)
      let b := VSUBST [(Var z ty,Var x ty)] body
      ∀ r, Aux.PartA.instInfo ((Var z ty,Var z (TYPE_SUBST i ty))::env) i b r →
        Aux.PartA.instInfo env i (Abs (Var x ty) body)
          (if IS_RESULT r then Result (Abs (Var z (TYPE_SUBST i ty)) (RESULT r)) else r) := by
    dsimp only
    let z := VARIANT (RESULT (INST_CORE [] i body)) (explode x) (TYPE_SUBST i ty)
    let b := VSUBST [(Var z ty,Var x ty)] body
    have fresh (vt : type) (hv : VFREE_IN (Var z vt) body) : TYPE_SUBST i vt ≠ TYPE_SUBST i ty := by
      intro he
      have hn := VARIANT_THM (RESULT (INST_CORE [] i body)) (explode x) (TYPE_SUBST i ty)
      change ¬ VFREE_IN (Var z (TYPE_SUBST i ty)) (RESULT (INST_CORE [] i body)) at hn
      cases hc : INST_CORE [] i body with
      | Clash w => rw [hc] at h0; obtain ⟨_,_,_,_,hk⟩ := h0; exact hk rfl
      | Result u =>
        rw [hc] at h0 hn
        exact hn ((h0.2.2 z _).mpr ⟨vt,hv,he.symm⟩)
    have fv (n vt) : VFREE_IN (Var n vt) b ↔
        (Var z ty = Var n vt ∧ VFREE_IN (Var x ty) body) ∨
        (Var x ty ≠ Var n vt ∧ VFREE_IN (Var n vt) body) := by
      rw [show b = VSUBST [(Var z ty, Var x ty)] body from rfl, VFREE_IN_VSUBST _ _ _ _ hwt]
      constructor
      · rintro ⟨k,kt,hk,hv⟩
        simp only [REV_ASSOCD] at hv
        split at hv
        · rename_i he; cases he; exact .inl ⟨hv,hk⟩
        · rename_i he
          change Var k kt = Var n vt at hv; cases hv
          exact .inr ⟨he,hk⟩
      · rintro (⟨he,hk⟩|⟨he,hk⟩)
        · cases he; exact ⟨x,ty,hk,by simp [REV_ASSOCD,VFREE_IN]⟩
        · exact ⟨n,vt,hk,by simp [REV_ASSOCD,he,VFREE_IN]⟩
    have hty : typeof b = typeof body := WELLTYPED_LEMMA _ _ (VSUBST_HAS_TYPE body (typeof body) _ ⟨(WELLTYPED _).mp hwt,by
      intro s u h; cases List.mem_singleton.mp h; exact ⟨_,_,rfl,.var⟩⟩)
    intro r hr
    change Aux.PartA.instInfo ((Var z ty,Var z (TYPE_SUBST i ty))::env) i b r at hr
    apply Aux.PartA.instInfoCongr env i (Abs (Var z ty) b) (Abs (Var x ty) body) _ (congrArg (Fun ty) hty)
    · intro n vt
      change (Var z ty ≠ Var n vt ∧ VFREE_IN (Var n vt) b) ↔ _
      rw [fv]
      constructor
      · rintro ⟨h,⟨he,_⟩|hk⟩
        · exact (h he).elim
        · exact hk
      · rintro ⟨h,hv⟩
        exact ⟨fun he => by cases he; exact fresh ty hv rfl,.inr ⟨h,hv⟩⟩
    · apply Aux.PartA.instInfoAbs _ _ _ _ _ _ hr
      rintro w he hw'; subst r
      obtain ⟨n,vt,he,hv,hn⟩ := hr
      obtain ⟨hz,ht⟩ := term.Var.inj (he.symm.trans hw')
      subst n
      rcases (fv z vt).mp hv with ⟨eq,_⟩|⟨_,hf⟩
      · cases eq; exact hn (by simp [REV_ASSOCD])
      · exact fresh vt hf ht
  have core (env : List (term × term)) (tm : term) (hw : welltyped tm) :
      Aux.PartA.instInfo env i tm (INST_CORE env i tm) := by
    induction env,tm using INST_CORE.induct i with
    | case1 env x ty tm tm' h =>
      rw [INST_CORE]; change Aux.PartA.instInfo _ _ _ (if REV_ASSOCD tm' env tm = tm then _ else _)
      rw [if_pos h]
      refine ⟨?_,.var,?_⟩
      · intro n vt hf; cases hf; exact h
      · intro n vt; simp [VFREE_IN,typeof]; grind
    | case2 env x ty tm tm' h =>
      rw [INST_CORE]; change Aux.PartA.instInfo _ _ _ (if REV_ASSOCD tm' env tm = tm then _ else _)
      rw [if_neg h]; exact ⟨x,ty,rfl,rfl,h⟩
    | case3 => rw [INST_CORE]; exact ⟨by intros; contradiction,.const,by intros; simp [VFREE_IN]⟩
    | case4 env s t sr hc ih =>
      obtain ⟨u,hu⟩ := NOT_IS_RESULT_IMP_Clash _ ((NOT_IS_CLASH_IS_RESULT _).mp hc)
      obtain ⟨hs,ht,_⟩ := (WELLTYPED_CLAUSES.2.2.1 ..).mp hw
      have hh := ih hs
      rw [INST_CORE]
      change Aux.PartA.instInfo _ _ _ (if IS_CLASH sr then sr else _)
      rw [if_pos hc,hu]
      apply Aux.PartA.instInfoClash (s := s) (t := Comb s t) _ (fun _ _ h => Or.inl h)
      exact hu ▸ (show Aux.PartA.instInfo env i s sr from hh)
    | case5 env s t sr ha tr hc ih ik =>
      obtain ⟨u,hu⟩ := NOT_IS_RESULT_IMP_Clash _ ((NOT_IS_CLASH_IS_RESULT _).mp hc)
      obtain ⟨hs,ht,_⟩ := (WELLTYPED_CLAUSES.2.2.1 ..).mp hw
      rw [INST_CORE]
      change Aux.PartA.instInfo _ _ _ (if IS_CLASH sr then _ else if IS_CLASH tr then tr else _)
      rw [if_neg ha,if_pos hc,hu]
      apply Aux.PartA.instInfoClash (s := t) (t := Comb s t) _ (fun _ _ h => Or.inr h)
      exact hu ▸ (show Aux.PartA.instInfo env i t tr from ik ht)
    | case6 env s t sr ha tr hb ih ik =>
      obtain ⟨hs,ht,r,he⟩ := (WELLTYPED_CLAUSES.2.2.1 ..).mp hw
      obtain ⟨u,hu⟩ := NOT_IS_CLASH_IMP_Result _ ha
      obtain ⟨v,hv⟩ := NOT_IS_CLASH_IMP_Result _ hb
      have h1 : Aux.PartA.instInfo env i s sr := ih hs
      have h2 : Aux.PartA.instInfo env i t tr := ik ht
      rw [hu] at h1; rw [hv] at h2
      rw [INST_CORE]
      change Aux.PartA.instInfo _ _ _ (if IS_CLASH sr then _ else if IS_CLASH tr then _ else Result (Comb (RESULT sr) (RESULT tr)))
      rw [if_neg ha,if_neg hb,hu,hv]
      refine ⟨fun n vt hf => hf.elim (h1.1 n vt) (h2.1 n vt),?_,?_⟩
      · have hu := h1.2.1
        rw [he] at hu
        simpa [typeof,he,codomain] using has_type.comb (by simpa [Fun,TYPE_SUBST,MAP] using hu) h2.2.1
      · intro n vt
        change (VFREE_IN _ u ∨ VFREE_IN _ v) ↔ ∃ k, (VFREE_IN _ s ∨ VFREE_IN _ t) ∧ _
        rw [h1.2.2,h2.2.2]; grind
    | case7 env s t x ty ty' v' e' tr hr ih =>
      obtain ⟨n,vt,rfl,ht⟩ := (WELLTYPED_CLAUSES.2.2.2 ..).mp hw
      rw [INST_CORE]
      change Aux.PartA.instInfo _ _ _ (if IS_RESULT tr then Result (Abs v' (RESULT tr)) else _)
      rw [if_pos hr]
      simpa only [if_pos hr] using Aux.PartA.instInfoAbs env i n vt t tr (ih ht) (fun w he => by rw [he] at hr; exact hr.elim)
    | case8 env s t x ty ty' v' e' tr hr w hw' ih =>
      obtain ⟨n,vt,rfl,ht⟩ := (WELLTYPED_CLAUSES.2.2.2 ..).mp hw
      rw [INST_CORE]
      change Aux.PartA.instInfo _ _ _ (if IS_RESULT tr then _ else if w ≠ v' then tr else _)
      rw [if_neg hr,if_pos hw']
      apply (show Aux.PartA.instInfo _ _ _ tr from ?_)
      simpa only [if_neg hr] using Aux.PartA.instInfoAbs env i n vt t tr (ih ht) (fun w' he => by
        change CLASH tr ≠ v' at hw'
        rw [he] at hw'; exact hw')
    | case9 env s t x ty ty' v' e' tr hr w hw' z sub ty'' ez rz hgood ih ik im =>
      obtain ⟨n,vt,rfl,ht⟩ := (WELLTYPED_CLAUSES.2.2.2 ..).mp hw
      have wh : welltyped sub := VSUBST_WELLTYPED t () _ ⟨ht,by
        intro s u h; cases List.mem_singleton.mp h; exact ⟨_,_,rfl,.var⟩⟩
      rw [INST_CORE]
      change Aux.PartA.instInfo _ _ _ (if IS_RESULT tr then _ else if w ≠ v' then _ else _)
      rw [if_neg hr,if_neg hw']
      exact retry env n vt t ht (ik ht) rz (im wh)
    | case10 env s t x ty ty' v' e' tr hr w hw' z sub ty'' ez rz hn ih ik im =>
      obtain ⟨n,vt,rfl,ht⟩ := (WELLTYPED_CLAUSES.2.2.2 ..).mp hw
      have wh : welltyped sub := VSUBST_WELLTYPED t () _ ⟨ht,by
        intro s u h; cases List.mem_singleton.mp h; exact ⟨_,_,rfl,.var⟩⟩
      rw [INST_CORE]
      change Aux.PartA.instInfo _ _ _ (if IS_RESULT tr then _ else if w ≠ v' then _ else _)
      rw [if_neg hr,if_neg hw']
      exact retry env n vt t ht (ik ht) rz (im wh)
  have h := core e t hw
  cases he : INST_CORE e i t with
  | Clash w =>
    rw [he] at h; obtain ⟨x,ty,rfl,hf,hl⟩ := h
    exact Or.inl ⟨x,ty,rfl,hf,hl⟩
  | Result u => rw [he] at h; exact Or.inr ⟨h.1,u,rfl,h.2⟩

/- HOL4: Theorem INST_CORE_NIL_IS_RESULT:
   ∀tyin tm. welltyped tm ⇒ IS_RESULT (INST_CORE [] tyin tm) -/
theorem INST_CORE_NIL_IS_RESULT :
    ∀ (tyin : List (type × type)) (tm : term), welltyped tm → IS_RESULT (INST_CORE [] tyin tm) := by
  intro i t h
  rcases INST_CORE_HAS_TYPE _ t [] i ⟨h,rfl,by simp [MEM]⟩ with ⟨_,_,_,_,hn⟩ | ⟨_,u,hu,_⟩
  · exact False.elim (hn rfl)
  · rw [hu]; trivial

/- HOL4: Theorem INST_HAS_TYPE:
   ∀tm ty tyin ty'. tm has_type ty ∧ ty' = TYPE_SUBST tyin ty ⇒ INST tyin tm has_type ty' -/
theorem INST_HAS_TYPE :
    ∀ (tm : term) (ty : type) (tyin : List (type × type)) (ty' : type),
      has_type tm ty ∧ ty' = TYPE_SUBST tyin ty → has_type (INST tyin tm) ty' := by
  rintro t ty i _ ⟨h,rfl⟩
  rcases INST_CORE_HAS_TYPE _ t [] i ⟨⟨ty,h⟩,rfl,by simp [MEM]⟩ with ⟨_,_,_,_,hn⟩ | ⟨_,u,hu,ht,_⟩
  · exact False.elim (hn rfl)
  · simpa [INST,hu,RESULT,WELLTYPED_LEMMA _ _ h] using ht

/- HOL4: Theorem INST_WELLTYPED:
   ∀tm tyin.  welltyped tm ⇒ welltyped (INST tyin tm) -/
theorem INST_WELLTYPED :
    ∀ (tm : term) (tyin : List (type × type)), welltyped tm → welltyped (INST tyin tm) := by
  rintro tm i ⟨ty,h⟩
  exact ⟨_, INST_HAS_TYPE tm ty i _ ⟨h,rfl⟩⟩

/- HOL4: Theorem INST_CORE_NIL:
   ∀env tyin tm. welltyped tm ∧ tyin = [] ∧
      (∀x ty. VFREE_IN (Var x ty) tm ⇒ REV_ASSOCD (Var x (TYPE_SUBST tyin ty)) env (Var x ty) = Var x ty) ⇒
      INST_CORE env tyin tm = Result tm -/
theorem INST_CORE_NIL :
    ∀ (env : List (term × term)) (tyin : List (type × type)) (tm : term),
      welltyped tm ∧ tyin = [] ∧
      (∀ x ty, VFREE_IN (Var x ty) tm → REV_ASSOCD (Var x (TYPE_SUBST tyin ty)) env (Var x ty) = Var x ty) →
      INST_CORE env tyin tm = Result tm := by
  rintro e _ t ⟨hw,rfl,h⟩
  induction t generalizing e with
  | Var n ty =>
    have he := h n ty rfl
    simp [INST_CORE,TYPE_SUBST_NIL] at he ⊢
    exact he
  | Const => simp [INST_CORE,TYPE_SUBST_NIL]
  | Comb s t ih ik =>
    obtain ⟨hs,ht,_⟩ := (WELLTYPED_CLAUSES.2.2.1 ..).mp hw
    rw [INST_CORE]
    simp [ih e hs (fun n ty hn => h n ty (.inl hn)),ik e ht (fun n ty hn => h n ty (.inr hn)),IS_CLASH,RESULT]
  | Abs v t _ ih =>
    obtain ⟨n,ty,rfl,ht⟩ := (WELLTYPED_CLAUSES.2.2.2 ..).mp hw
    have he : INST_CORE ((Var n ty, Var n ty)::e) [] t = Result t := by
      apply ih _ ht
      intro x tx hf
      simp only [TYPE_SUBST_NIL,REV_ASSOCD]
      split
      · assumption
      · rename_i hn
        simpa only [TYPE_SUBST_NIL] using h x tx ⟨hn,hf⟩
    rw [INST_CORE]
    simp [dest_var,TYPE_SUBST_NIL,he,IS_RESULT,RESULT]

/- HOL4: Theorem INST_nil:
   welltyped tm ⇒ (INST [] tm = tm) -/
theorem INST_nil (tm : term) : welltyped tm → INST [] tm = tm := by
  intro h
  unfold INST
  rw [INST_CORE_NIL [] [] tm ⟨h, rfl, by intros; rfl⟩]
  rfl

/- HOL4: Theorem tyvars_ALL_DISTINCT[simp]:
   ∀ty. ALL_DISTINCT (tyvars ty) -/
theorem tyvars_ALL_DISTINCT : ∀ (ty : type), ALL_DISTINCT (tyvars ty) := by
  intro ty
  cases ty with
  | Tyvar => simp [tyvars, ALL_DISTINCT]
  | Tyapp x l =>
    rw [tyvars]
    induction l with
    | nil => trivial
    | cons a l ih => exact ALL_DISTINCT_LIST_UNION _ _ ih

/- HOL4: Theorem tvars_ALL_DISTINCT[simp]:
   ∀tm. ALL_DISTINCT (tvars tm) -/
theorem tvars_ALL_DISTINCT : ∀ (tm : term), ALL_DISTINCT (tvars tm) := by
  intro t
  induction t <;> first | exact tyvars_ALL_DISTINCT _ | apply ALL_DISTINCT_LIST_UNION; assumption

/- HOL4: Theorem tyvars_TYPE_SUBST:
   ∀ty tyin. set (tyvars (TYPE_SUBST tyin ty)) =
      { v | ∃x. MEM x (tyvars ty) ∧ MEM v (tyvars (REV_ASSOCD (Tyvar x) tyin (Tyvar x))) } -/
theorem tyvars_TYPE_SUBST :
    ∀ (ty : type) (tyin : List (type × type)),
      LIST_TO_SET (tyvars (TYPE_SUBST tyin ty)) =
        fun v => ∃ x, MEM x (tyvars ty) ∧ MEM v (tyvars (REV_ASSOCD (Tyvar x) tyin (Tyvar x))) := by
  intro t
  induction t using TYPE_SUBST.induct with
  | case1 v => intro i; funext x; simp [TYPE_SUBST,tyvars,LIST_TO_SET,MEM]
  | case2 c args ih =>
    intro i; funext x; apply propext
    change MEM x (tyvars (TYPE_SUBST i (Tyapp c args))) ↔ _
    simp only [TYPE_SUBST, Aux.PartA.tyvarsAppMem, MAP, List.mem_map]
    constructor
    · rintro ⟨_,⟨t,ht,rfl⟩,hx⟩
      obtain ⟨v,hv,hx⟩ := Eq.mp (congrFun (ih t ht i) x) hx
      exact ⟨v,⟨t,ht,hv⟩,hx⟩
    · rintro ⟨v,⟨t,ht,hv⟩,hx⟩
      exact ⟨_,⟨t,ht,rfl⟩, Eq.mpr (congrFun (ih t ht i) x) ⟨v,hv,hx⟩⟩

/- HOL4: Theorem tyvars_typeof_subset_tvars:
   ∀tm ty. tm has_type ty ⇒ set (tyvars ty) ⊆ set (tvars tm) -/
theorem tyvars_typeof_subset_tvars :
    ∀ (tm : term) (ty : type), has_type tm ty →
      SUBSET (LIST_TO_SET (tyvars ty)) (LIST_TO_SET (tvars tm)) := by
  intro t ty h
  induction h with
  | var => exact fun _ h => h
  | const => exact fun _ h => h
  | @comb s t d r hs ht ih ik =>
    intro x hx
    change MEM x (tvars (Comb s t))
    rw [tvars]
    apply Eq.mpr (congrFun (MEM_LIST_UNION ..) x)
    exact Or.inl (ih x ((Aux.PartA.tyvarsAppMem ..).mpr ⟨r,by simp,hx⟩))
  | @abs t n d r ht ih =>
    intro x hx
    obtain ⟨u,hu,hmem⟩ := (Aux.PartA.tyvarsAppMem ..).mp hx
    change MEM x (LIST_UNION (tyvars d) (tvars t))
    apply Eq.mpr (congrFun (MEM_LIST_UNION ..) x)
    rcases List.mem_cons.mp hu with rfl|hm
    · exact Or.inl hmem
    · obtain rfl := List.mem_singleton.mp hm; exact Or.inr (ih x hmem)

/- HOL4: Theorem tyvars_Tyapp_MAP_Tyvar:
   ∀x ls. ALL_DISTINCT ls ⇒ (tyvars (Tyapp x (MAP Tyvar ls)) = LIST_UNION [] ls) -/
theorem tyvars_Tyapp_MAP_Tyvar :
    ∀ (x : mlstring) (ls : List mlstring), ALL_DISTINCT ls →
      tyvars (Tyapp x (MAP Tyvar ls)) = LIST_UNION [] ls := by
  intro c l h
  rw [tyvars]
  simp only [LIST_UNION,FOLDR,MAP,List.foldr_map,List.foldr_nil]
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.foldr_cons,tyvars,List.foldr_nil] at ih ⊢
    change LIST_INSERT x (List.foldr (fun v y => LIST_INSERT v y) [] l) = x :: l
    rw [ih h.2, LIST_INSERT, if_neg h.1]

/- HOL4: Theorem STRING_SORT_SET_TO_LIST_set_tvars:
   ∀tm. STRING_SORT (MAP explode (SET_TO_LIST (set (tvars tm)))) =
         STRING_SORT (MAP explode (tvars tm)) -/
theorem STRING_SORT_SET_TO_LIST_set_tvars :
    ∀ (tm : term), STRING_SORT (MAP explode (SET_TO_LIST (LIST_TO_SET (tvars tm)))) =
      STRING_SORT (MAP explode (tvars tm)) := by
  intro t
  let l := tvars t
  have ha : l.Nodup := (Aux.ALL_DISTINCT_iff _).mp (tvars_ALL_DISTINCT t)
  have hp : (SET_TO_LIST (LIST_TO_SET l)).Perm l := by
    rw [SET_TO_LIST, if_pos (Aux.FINITE_of_list l (LIST_TO_SET l) (fun _ => Iff.rfl)), Aux.CARD_eq (LIST_TO_SET l) l ha (fun _ => Iff.rfl)]
    exact Aux.PartA.fuelEnumerates _ _ _ rfl ha (fun _ => Iff.rfl)
  have hd := Aux.PD_ALL_DISTINCT_MAP_inj explode (fun a b => (explode_11 a b).mp)
  apply (STRING_SORT_EQ _ _ ⟨(hd _).mpr ((Aux.ALL_DISTINCT_iff _).mpr (hp.nodup_iff.mpr ha)),(hd _).mpr (tvars_ALL_DISTINCT t)⟩).mpr
  exact (Aux.PERM_iff ..).mpr (hp.map _)

/- HOL4: Theorem mlstring_sort_SET_TO_LIST_set_tvars:
   mlstring_sort (SET_TO_LIST (set (tvars tm))) = mlstring_sort (tvars tm) -/
theorem mlstring_sort_SET_TO_LIST_set_tvars (tm : term) :
    mlstring_sort (SET_TO_LIST (LIST_TO_SET (tvars tm))) = mlstring_sort (tvars tm) := by
  exact congrArg (MAP implode) (STRING_SORT_SET_TO_LIST_set_tvars tm)

/- HOL4: Theorem EQUATION_HAS_TYPE_BOOL:
   ∀s t. (s === t) has_type Bool
          ⇔ welltyped s ∧ welltyped t ∧ (typeof s = typeof t) -/
theorem EQUATION_HAS_TYPE_BOOL :
    ∀ (s t : term), has_type (s === t) holSyntax.Bool ↔
      welltyped s ∧ welltyped t ∧ typeof s = typeof t := by
  intro s t
  constructor
  · intro h
    cases h with | comb hf ht =>
      cases hf with | comb he hs =>
        cases he
        exact ⟨⟨_,hs⟩, ⟨_,ht⟩, (WELLTYPED_LEMMA _ _ ht).symm⟩
  · rintro ⟨hs, ht, he⟩
    exact .comb (.comb .const ((WELLTYPED _).mp hs)) (he ▸ (WELLTYPED _).mp ht)

/- HOL4: Theorem welltyped_equation:
   ∀s t. welltyped (s === t) ⇔ s === t has_type Bool -/
theorem welltyped_equation :
    ∀ (s t : term), welltyped (s === t) ↔ has_type (s === t) holSyntax.Bool := by
  intro s t
  exact WELLTYPED _

/- HOL4: Theorem typeof_equation:
   welltyped (l === r) ⇒ (typeof (l === r)) = Bool -/
theorem typeof_equation (l r : term) : welltyped (l === r) → typeof (l === r) = holSyntax.Bool := by
  intro; rfl

/- HOL4: Theorem vfree_in_equation:
   VFREE_IN v (s === t) ⇔ (v = Equal (typeof s)) ∨ VFREE_IN v s ∨ VFREE_IN v t -/
theorem vfree_in_equation (v s t : term) :
    VFREE_IN v (s === t) ↔ v = holSyntax.Equal (typeof s) ∨ VFREE_IN v s ∨ VFREE_IN v t := by
  simp only [equation, VFREE_IN]
  grind

/- HOL4: Theorem equation_intro:
   (ty = typeof p) ⇒ (Comb (Comb (Equal ty) p) q = p === q) -/
theorem equation_intro (ty : type) (p q : term) :
    ty = typeof p → Comb (Comb (holSyntax.Equal ty) p) q = (p === q) := by
  rintro rfl; rfl

/- HOL4: Theorem type_ok_TYPE_SUBST:
   ∀s tyin ty.
      type_ok s ty ∧
      EVERY (type_ok s) (MAP FST tyin)
    ⇒ type_ok s (TYPE_SUBST tyin ty) -/
theorem type_ok_TYPE_SUBST :
    ∀ (s : tysig) (tyin : List (type × type)) (ty : type),
      type_ok s ty ∧ EVERY (type_ok s) (MAP Prod.fst tyin) → type_ok s (TYPE_SUBST tyin ty) := by
  intro s i t
  induction t using TYPE_SUBST.induct with
  | case1 v =>
    rintro ⟨_,hi⟩
    rw [TYPE_SUBST]
    rcases Aux.REV_ASSOCD_cases (Tyvar v) i (Tyvar v) with ⟨p,hp,he⟩|he
    · rw [he]; exact Aux.PartA.everyMem.mp hi _ (List.mem_map_of_mem hp)
    · rw [he]; simp [type_ok]
  | case2 c args ih =>
    rintro ⟨ht,hi⟩
    rw [type_ok] at ht
    simp only [TYPE_SUBST,type_ok,MAP,LENGTH,List.length_map,ht.1,true_and,Aux.PartA.everyMem,List.forall_mem_map]
    exact fun t h => ih t h ⟨Aux.PartA.everyMem.mp ht.2 _ h,hi⟩

/- HOL4: Theorem type_ok_TYPE_SUBST_imp:
   ∀s tyin ty. type_ok s (TYPE_SUBST tyin ty) ⇒
                ∀x. MEM x (tyvars ty) ⇒ type_ok s (TYPE_SUBST tyin (Tyvar x)) -/
theorem type_ok_TYPE_SUBST_imp :
    ∀ (s : tysig) (tyin : List (type × type)) (ty : type), type_ok s (TYPE_SUBST tyin ty) →
      ∀ x, MEM x (tyvars ty) → type_ok s (TYPE_SUBST tyin (Tyvar x)) := by
  intro s i t
  induction t using TYPE_SUBST.induct with
  | case1 v => intro h x hx; simp [tyvars,MEM] at hx; subst x; exact h
  | case2 c args ih =>
    intro h x hx
    obtain ⟨t,ht,hx⟩ := (Aux.PartA.tyvarsAppMem ..).mp hx
    rw [TYPE_SUBST,type_ok] at h
    exact ih _ ht (Aux.PartA.everyMem.mp h.2 _ (List.mem_map_of_mem ht)) x hx

/- HOL4: Theorem term_ok_welltyped:
   ∀sig t. term_ok sig t ⇒ welltyped t -/
theorem term_ok_welltyped : ∀ (sig : sig) (t : term), term_ok sig t → welltyped t := by
  intro sig t
  induction t with
  | Var => exact fun _ => ⟨_, .var⟩
  | Const => exact fun _ => ⟨_, .const⟩
  | Comb => exact fun h => h.2.2
  | Abs v t _ ih =>
    rintro ⟨x, ty, rfl, _, ht⟩
    obtain ⟨_, h⟩ := ih ht
    exact ⟨_, .abs h⟩

/- HOL4: Theorem term_ok_type_ok:
   ∀sig t. is_std_sig sig ∧ term_ok sig t
          ⇒ type_ok (FST sig) (typeof t) -/
theorem term_ok_type_ok :
    ∀ (sig : sig) (t : term), is_std_sig sig ∧ term_ok sig t → type_ok sig.1 (typeof t) := by
  intro sig t
  induction t with
  | Var => exact fun h => h.2
  | Const => rintro ⟨_,_,_,h,_⟩; exact h
  | Comb s t ih ik =>
    rintro ⟨hstd, hs, ht, hw⟩
    obtain ⟨_,_,r,he⟩ := (WELLTYPED_CLAUSES.2.2.1 ..).mp hw
    have hok := ih ⟨hstd,hs⟩
    rw [he,type_ok] at hok
    simpa [typeof, he,codomain] using hok.2.2.1
  | Abs v t _ ih =>
    rintro ⟨hstd,x,ty,rfl,hv,ht⟩
    simp only [typeof,Fun,type_ok,EVERY]
    exact ⟨hstd.1,hv,ih ⟨hstd,ht⟩,trivial⟩

/- HOL4: Theorem term_ok_equation:
   is_std_sig sig ⇒
      (term_ok sig (s === t) ⇔
        term_ok sig s ∧ term_ok sig t ∧
        typeof t = typeof s) -/
theorem term_ok_equation (sig : sig) (s t : term) :
    is_std_sig sig →
      (term_ok sig (s === t) ↔ term_ok sig s ∧ term_ok sig t ∧ typeof t = typeof s) := by
  intro h
  constructor
  · rintro ⟨⟨_,hs,_⟩,ht,hw⟩
    obtain ⟨_,_,he⟩ := (EQUATION_HAS_TYPE_BOOL ..).mp ((welltyped_equation ..).mp hw)
    exact ⟨hs,ht,he.symm⟩
  · rintro ⟨hs,ht,he⟩
    have hw := ((welltyped_equation ..).mpr ((EQUATION_HAS_TYPE_BOOL ..).mpr
      ⟨term_ok_welltyped _ _ hs,term_ok_welltyped _ _ ht,he.symm⟩))
    exact ⟨⟨(Aux.PartA.okEqual h _).mpr (term_ok_type_ok _ _ ⟨h,hs⟩), hs,
      ((WELLTYPED_CLAUSES.2.2.1 ..).mp hw).1⟩,ht,hw⟩

/- HOL4: Theorem term_ok_clauses:
   is_std_sig sig ⇒
    (term_ok sig (Var s ty) ⇔ type_ok (tysof sig) ty) ∧
    (type_ok (tysof sig) (Tyvar a) ⇔ T) ∧
    (type_ok (tysof sig) Bool ⇔ T) ∧
    (type_ok (tysof sig) (Fun ty1 ty2) ⇔ type_ok (tysof sig) ty1 ∧ type_ok (tysof sig) ty2) ∧
    (term_ok sig (Comb t1 t2) ⇔ term_ok sig t1 ∧ term_ok sig t2 ∧ welltyped (Comb t1 t2)) ∧
    (term_ok sig (Equal ty) ⇔ type_ok (tysof sig) ty) ∧
    (term_ok sig (t1 === t2) ⇔ term_ok sig t1 ∧ term_ok sig t2 ∧ typeof t1 = typeof t2) ∧
    (term_ok sig (Abs (Var s ty) t) ⇔ type_ok (tysof sig) ty ∧ term_ok sig t) -/
theorem term_ok_clauses (sig : sig) (s : mlstring) (ty : type) (a : mlstring) (ty1 ty2 : type)
    (t1 t2 t : term) :
    is_std_sig sig →
      (term_ok sig (Var s ty) ↔ type_ok (tysof sig) ty) ∧
      (type_ok (tysof sig) (Tyvar a) ↔ True) ∧
      (type_ok (tysof sig) holSyntax.Bool ↔ True) ∧
      (type_ok (tysof sig) (Fun ty1 ty2) ↔ type_ok (tysof sig) ty1 ∧ type_ok (tysof sig) ty2) ∧
      (term_ok sig (Comb t1 t2) ↔ term_ok sig t1 ∧ term_ok sig t2 ∧ welltyped (Comb t1 t2)) ∧
      (term_ok sig (holSyntax.Equal ty) ↔ type_ok (tysof sig) ty) ∧
      (term_ok sig (t1 === t2) ↔ term_ok sig t1 ∧ term_ok sig t2 ∧ typeof t1 = typeof t2) ∧
      (term_ok sig (Abs (Var s ty) t) ↔ type_ok (tysof sig) ty ∧ term_ok sig t) := by
  intro h
  refine ⟨Iff.rfl, ?_, ?_, Aux.PartA.okFun h.1 _ _, Iff.rfl, Aux.PartA.okEqual h _, ?_, ?_⟩
  · simp [type_ok]
  · simp [holSyntax.Bool,type_ok,EVERY,LENGTH,h.2.1]
  · rw [term_ok_equation _ _ _ h, eq_comm (a := typeof t2)]
  · simp [term_ok]; grind

/- HOL4: Theorem term_ok_VSUBST:
   ∀sig tm ilist.
    term_ok sig tm ∧
    (∀s s'. MEM (s',s) ilist ⇒ ∃x ty. s = Var x ty ∧ s' has_type ty ∧ term_ok sig s')
    ⇒
    term_ok sig (VSUBST ilist tm) -/
theorem term_ok_VSUBST :
    ∀ (sig : sig) (tm : term) (ilist : List (term × term)),
      term_ok sig tm ∧
      (∀ s s', MEM (s', s) ilist → ∃ x ty, s = Var x ty ∧ has_type s' ty ∧ term_ok sig s') →
      term_ok sig (VSUBST ilist tm) := by
  intro sig tm
  induction tm with
  | Var x ty =>
    rintro l ⟨ht,h⟩
    rw [VSUBST]
    rcases REV_ASSOCD_MEM l (Var x ty) (Var x ty) with hm|he
    · obtain ⟨_,_,_,_,hok⟩ := h _ _ hm; exact hok
    · rw [he]; exact ht
  | Const => exact fun _ h => h.1
  | Comb s t ih ik =>
    rintro l ⟨⟨hs,ht,hw⟩,hh⟩
    have hp := VSUBST_WELLTYPED (Comb s t) () l ⟨hw,by
      intro s v h
      obtain ⟨x,ty,he,hv,_⟩ := hh _ _ h
      exact ⟨x,ty,he,hv⟩⟩
    exact ⟨ih l ⟨hs,hh⟩,ik l ⟨ht,hh⟩,hp⟩
  | Abs v t _ ih =>
    rintro l ⟨⟨x,ty,rfl,hk,ht⟩,hh⟩
    rw [VSUBST]
    split
    · refine ⟨_,ty,rfl,hk,ih _ ⟨ht,?_⟩⟩
      intro s v hm
      rcases List.mem_cons.mp hm with he|hm
      · cases he; exact ⟨_,_,rfl,.var,hk⟩
      · exact hh _ _ ((Aux.PartA.filterMem ..).mp hm).1
    · exact ⟨x,ty,rfl,hk,ih _ ⟨ht,fun s v hm => hh _ _ ((Aux.PartA.filterMem ..).mp hm).1⟩⟩

/- HOL4: Theorem term_ok_INST_CORE:
   ∀sig env tyin tm.
      term_ok sig tm ∧
      EVERY (type_ok (FST sig)) (MAP FST tyin) ∧
      (∀s s'. MEM (s,s') env ⇒ ∃x ty. s = Var x ty ∧ s' = Var x (TYPE_SUBST tyin ty)) ∧
      IS_RESULT (INST_CORE env tyin tm)
      ⇒
      term_ok sig (RESULT (INST_CORE env tyin tm)) -/
theorem term_ok_INST_CORE :
    ∀ (sig : sig) (env : List (term × term)) (tyin : List (type × type)) (tm : term),
      term_ok sig tm ∧ EVERY (type_ok sig.1) (MAP Prod.fst tyin) ∧
      (∀ s s', MEM (s, s') env → ∃ x ty, s = Var x ty ∧ s' = Var x (TYPE_SUBST tyin ty)) ∧
      IS_RESULT (INST_CORE env tyin tm) →
      term_ok sig (RESULT (INST_CORE env tyin tm)) := by
  intro sig e i t
  induction e,t using INST_CORE.induct i with
  | case1 env x ty tm tm' hv =>
    dsimp only [tm,tm'] at hv
    rintro ⟨ht,hi,_,_⟩
    rw [INST_CORE]; simp only [hv,if_true,RESULT]
    exact type_ok_TYPE_SUBST _ _ _ ⟨ht,hi⟩
  | case2 env x ty tm tm' hv =>
    dsimp only [tm,tm'] at hv
    rintro ⟨_,_,_,h⟩; simp [INST_CORE,hv,IS_RESULT] at h
  | case3 =>
    rintro ⟨⟨ty0,hk,ht,j,he⟩,hi,_,_⟩
    rw [INST_CORE]
    refine ⟨ty0,hk,type_ok_TYPE_SUBST _ _ _ ⟨ht,hi⟩,MAP (PAIR_MAP (TYPE_SUBST i) I) j ++ i,?_⟩
    rw [he,TYPE_SUBST_compose]
  | case4 env s t sr hcl ih =>
    dsimp only [sr] at hcl
    rintro ⟨_,_,_,hr⟩
    rw [INST_CORE] at hr
    simp only [hcl,if_true] at hr
    exact False.elim ((NOT_IS_CLASH_IS_RESULT _).mp hcl hr)
  | case5 env s t sr hnc tr hcl ih ik =>
    dsimp only [sr,tr] at hnc hcl
    rintro ⟨_,_,_,hr⟩
    rw [INST_CORE] at hr
    simp only [hnc,hcl,if_false,if_true] at hr
    exact False.elim ((NOT_IS_CLASH_IS_RESULT _).mp hcl hr)
  | case6 env s t sr hnc tr hnc' ih ik =>
    dsimp only [sr,tr] at hnc hnc' ih ik
    rintro ⟨⟨hs,ht,hw⟩,hi,he,_⟩
    obtain ⟨s',h1⟩ := NOT_IS_CLASH_IMP_Result _ hnc
    obtain ⟨t',h2⟩ := NOT_IS_CLASH_IMP_Result _ hnc'
    have h3 := INST_CORE_HAS_TYPE _ (Comb s t) env i ⟨hw,rfl,he⟩
    rw [INST_CORE] at h3 ⊢
    simp only [h1,h2,IS_CLASH,if_false,RESULT,reduceCtorEq,false_and,exists_const,false_or,result.Result.injEq] at h3 ⊢
    obtain ⟨_,v,hv,hvty,_⟩ := h3
    cases hv
    exact ⟨by simpa [h1,RESULT] using ih ⟨hs,hi,he,by simp [h1,IS_RESULT]⟩,
      by simpa [h2,RESULT] using ik ⟨ht,hi,he,by simp [h2,IS_RESULT]⟩,_,hvty⟩
  | case7 env s t x ty ty' v' e' tr hr ih =>
    rintro ⟨⟨n,vt,rfl,hv,ht⟩,hi,he,_⟩
    rw [INST_CORE]
    change term_ok sig (RESULT (if IS_RESULT tr then Result (Abs v' (RESULT tr)) else _))
    rw [if_pos hr]
    exact ⟨_,_,rfl,type_ok_TYPE_SUBST _ _ _ ⟨hv,hi⟩,ih ⟨ht,hi,Aux.PartA.envInstCons _ _ _ _ he,hr⟩⟩
  | case8 env s t x ty ty' v' e' tr hr w hw ih =>
    rintro ⟨_,_,_,h⟩
    rw [INST_CORE] at h
    change IS_RESULT (if IS_RESULT tr then _ else if w ≠ v' then tr else _) at h
    rw [if_neg hr, if_pos hw] at h
    exact (hr h).elim
  | case9 env s t x ty ty' v' e' tr hr w hw x' t' ty'' e'' tr' hr' ih ik im =>
    rintro ⟨⟨n,vt,rfl,hv,ht⟩,hi,he,_⟩
    rw [INST_CORE]
    change term_ok sig (RESULT (if IS_RESULT tr then _ else if w ≠ v' then _ else if IS_RESULT tr' then Result (Abs (Var x' ty'') (RESULT tr')) else _))
    simp only [hr,hw,hr',if_true,if_false,RESULT]
    refine ⟨_,_,rfl,type_ok_TYPE_SUBST _ _ _ ⟨hv,hi⟩, im ⟨?_,hi,Aux.PartA.envInstCons _ _ _ _ he,hr'⟩⟩
    refine term_ok_VSUBST _ _ _ ⟨ht,?_⟩
    intro k v hm
    cases List.mem_singleton.mp hm
    exact ⟨_,_,rfl,.var,hv⟩
  | case10 env s t x ty ty' v' e' tr hr w hw x' t' ty'' e'' tr' hr' ih ik im =>
    rintro ⟨_,_,_,h⟩
    rw [INST_CORE] at h
    change IS_RESULT (if IS_RESULT tr then _ else if w ≠ v' then _ else if IS_RESULT tr' then _ else tr') at h
    simp only [hr,hw,hr',if_false] at h
    done

/- HOL4: Theorem term_ok_INST:
   ∀sig tyin tm.
    term_ok sig tm ∧
    EVERY (type_ok (FST sig)) (MAP FST tyin) ⇒
    term_ok sig (INST tyin tm) -/
theorem term_ok_INST :
    ∀ (sig : sig) (tyin : List (type × type)) (tm : term),
      term_ok sig tm ∧ EVERY (type_ok sig.1) (MAP Prod.fst tyin) → term_ok sig (INST tyin tm) := by
  rintro sig i t ⟨ht,hi⟩
  exact term_ok_INST_CORE sig [] i t ⟨ht,hi,by simp [MEM],INST_CORE_NIL_IS_RESULT _ _ (term_ok_welltyped _ _ ht)⟩

/- HOL4: Theorem term_ok_raconv:
   ∀env tp. RACONV env tp ⇒
      ∀sig.
      EVERY (λ(s,s'). welltyped s ∧ welltyped s' ∧ typeof s = typeof s' ∧ type_ok (FST sig) (typeof s)) env ⇒
      term_ok sig (FST tp) ∧ welltyped (SND tp) ⇒ term_ok sig (SND tp) -/
theorem term_ok_raconv :
    ∀ (env : List (term × term)) (tp : term × term), holSyntax.RACONV env tp →
      ∀ (sig : sig),
        EVERY (fun p : term × term => welltyped p.1 ∧ welltyped p.2 ∧ typeof p.1 = typeof p.2 ∧
          type_ok sig.1 (typeof p.1)) env →
        term_ok sig tp.1 ∧ welltyped tp.2 → term_ok sig tp.2 := by
  intro e p ha
  induction ha with
  | var hv =>
    rintro sig he ⟨ht,hw⟩
    have ht' := ALPHAVARS_TYPE _ _ _ ⟨hv, Aux.PartA.everyMem.mpr (fun q hq =>
      let h := Aux.PartA.everyMem.mp he q hq
      ⟨h.1,h.2.1,h.2.2.1⟩),term_ok_welltyped _ _ ht,hw⟩
    exact Eq.mp (congrArg (type_ok sig.1) ht') ht
  | const => exact fun _ _ h => h.1
  | comb _ _ ih ik =>
    rintro sig he ⟨h,hw⟩
    have hh := (WELLTYPED_CLAUSES.2.2.1 ..).mp hw
    exact ⟨ih _ he ⟨h.1,hh.1⟩,ik _ he ⟨h.2.1,hh.2.1⟩,hw⟩
  | abs hty _ ih =>
    rintro sig he ⟨⟨x,ty,hv,hok,ht⟩,hw⟩
    obtain ⟨y,ty',hv',hwt⟩ := (WELLTYPED_CLAUSES.2.2.2 ..).mp hw
    cases hv; cases hv'
    change ty = ty' at hty
    subst ty'
    exact ⟨y,ty,rfl,hok,ih _ ⟨⟨⟨_,.var⟩,⟨_,.var⟩,rfl,hok⟩,he⟩ ⟨ht,hwt⟩⟩

/- HOL4: Theorem term_ok_aconv:
   ∀sig t1 t2. ACONV t1 t2 ∧ term_ok sig t1 ∧ welltyped t2 ⇒ term_ok sig t2 -/
theorem term_ok_aconv :
    ∀ (sig : sig) (t1 t2 : term), ACONV t1 t2 ∧ term_ok sig t1 ∧ welltyped t2 → term_ok sig t2 := by
  rintro sig t u ⟨h, ht, hu⟩
  exact term_ok_raconv [] (t,u) h sig trivial ⟨ht,hu⟩

/- HOL4: Theorem term_ok_VFREE_IN:
   ∀sig t x. VFREE_IN x t ∧ term_ok sig t ⇒ term_ok sig x -/
theorem term_ok_VFREE_IN :
    ∀ (sig : sig) (t x : term), VFREE_IN x t ∧ term_ok sig t → term_ok sig x := by
  intro sig t
  induction t with
  | Var => rintro x ⟨h,k⟩; exact h ▸ k
  | Const => rintro x ⟨h,k⟩; exact h ▸ k
  | Comb _ _ ih ik => rintro x ⟨h,k⟩; exact h.elim (fun f => ih x ⟨f,k.1⟩) (fun f => ik x ⟨f,k.2.1⟩)
  | Abs _ _ _ ih => rintro x ⟨h,_,_,_,_,k⟩; exact ih x ⟨h.2,k⟩

/- HOL4: Theorem bind_not_free:
   ∀t n v. ¬dbVFREE_IN (UNCURRY dbVar v) t ⇒ bind v n t = t -/
theorem bind_not_free :
    ∀ (t : dbterm_t) (n : Nat) (v : mlstring × type), ¬ dbVFREE_IN (UNCURRY dbVar v) t → bind v n t = t := by
  intro t
  induction t with
  | dbVar x ty =>
    rintro n ⟨v,vt⟩ h
    simp_all [bind, dbVFREE_IN, UNCURRY, eq_comm]
  | dbBound => intros; rfl
  | dbConst => intros; rfl
  | dbComb a b ih ik =>
    intro n v h
    exact Aux.PartA.congrTwo dbComb (ih n v fun ha => h (.inl ha)) (ik n v fun hb => h (.inr hb))
  | dbAbs ty t ih => exact fun n v h => congrArg (dbAbs ty) (ih (n+1) v h)

/- HOL4: Theorem bind_dbVSUBST:
   ∀tm v n ls.
    (UNCURRY dbVar v) ∉ set (MAP SND ls) ∧
    (∀k. dbVFREE_IN k tm ∧ MEM k (MAP SND ls) ⇒
        ¬dbVFREE_IN (UNCURRY dbVar v) (REV_ASSOCD k ls k))
    ⇒
    bind v n (dbVSUBST ls tm) = dbVSUBST ls (bind v n tm) -/
theorem bind_dbVSUBST :
    ∀ (tm : dbterm_t) (v : mlstring × type) (n : Nat) (ls : List (dbterm_t × dbterm_t)),
      UNCURRY dbVar v ∉ LIST_TO_SET (MAP Prod.snd ls) ∧
      (∀ k, dbVFREE_IN k tm ∧ MEM k (MAP Prod.snd ls) → ¬ dbVFREE_IN (UNCURRY dbVar v) (REV_ASSOCD k ls k)) →
      bind v n (dbVSUBST ls tm) = dbVSUBST ls (bind v n tm) := by
  intro t
  induction t with
  | dbVar x ty =>
    rintro ⟨v,vt⟩ n l ⟨hn,hh⟩
    change dbVar v vt ∉ MAP Prod.snd l at hn
    by_cases hm : dbVar x ty ∈ MAP Prod.snd l
    · have hne : (v,vt) ≠ (x,ty) := by rintro he; cases he; exact hn hm
      simp only [dbVSUBST,bind,if_neg hne]
      exact bind_not_free _ _ _ (hh _ ⟨rfl,hm⟩)
    · have hr : REV_ASSOCD (dbVar x ty) l (dbVar x ty) = dbVar x ty := by
        rcases Aux.REV_ASSOCD_cases (dbVar x ty) l (dbVar x ty) with ⟨p,hp,he⟩|he
        · rcases REV_ASSOCD_MEM l (dbVar x ty) (dbVar x ty) with k|k
          · exact False.elim (hm (List.mem_map_of_mem k))
          · exact k
        · exact he
      by_cases he : (v,vt) = (x,ty) <;> simp [dbVSUBST,bind,hr,he]
  | dbBound => intros; rfl
  | dbConst => intros; rfl
  | dbComb a b ih ik =>
    rintro v n l ⟨hn,hh⟩
    exact Aux.PartA.congrTwo dbComb (ih v n l ⟨hn,fun k h => hh k ⟨.inl h.1,h.2⟩⟩)
      (ik v n l ⟨hn,fun k h => hh k ⟨.inr h.1,h.2⟩⟩)
  | dbAbs ty t ih => exact fun v n l h => congrArg (dbAbs _) (ih v (n+1) l h)

/- HOL4: Theorem bind_dbVSUBST_cons:
   ∀tm z x n ls.
    ¬dbVFREE_IN (UNCURRY dbVar z) (dbVSUBST ls (bind x n tm))
    ⇒
    bind z n (dbVSUBST ((UNCURRY dbVar z,UNCURRY dbVar x)::ls) tm) = dbVSUBST ls (bind x n tm) -/
theorem bind_dbVSUBST_cons :
    ∀ (tm : dbterm_t) (z x : mlstring × type) (n : Nat) (ls : List (dbterm_t × dbterm_t)),
      ¬ dbVFREE_IN (UNCURRY dbVar z) (dbVSUBST ls (bind x n tm)) →
      bind z n (dbVSUBST ((UNCURRY dbVar z, UNCURRY dbVar x) :: ls) tm) = dbVSUBST ls (bind x n tm) := by
  intro t
  induction t with
  | dbVar a ty =>
    rintro ⟨z,zt⟩ ⟨x,xt⟩ n l h
    by_cases he : (x,xt) = (a,ty)
    · cases he; simp [UNCURRY,bind,dbVSUBST,REV_ASSOCD]
    · have hk : dbVar x xt ≠ dbVar a ty := by simpa using he
      simp only [bind,if_neg he,dbVSUBST] at h ⊢
      simp only [UNCURRY,REV_ASSOCD,if_neg hk]
      exact bind_not_free _ _ _ h
  | dbBound => intros; rfl
  | dbConst => intros; rfl
  | dbComb a b ih ik =>
    intro z x n l h
    exact Aux.PartA.congrTwo dbComb (ih z x n l fun k => h (.inl k)) (ik z x n l fun k => h (.inr k))
  | dbAbs ty t ih => exact fun z x n l h => congrArg (dbAbs ty) (ih z x (n+1) l h)

/- HOL4: Theorem dbVSUBST_frees:
   ∀tm ls ls'.
    (∀k. dbVFREE_IN k tm ⇒ REV_ASSOCD k ls k = REV_ASSOCD k ls' k)
     ⇒
      dbVSUBST ls tm = dbVSUBST ls' tm -/
theorem dbVSUBST_frees :
    ∀ (tm : dbterm_t) (ls ls' : List (dbterm_t × dbterm_t)),
      (∀ k, dbVFREE_IN k tm → REV_ASSOCD k ls k = REV_ASSOCD k ls' k) →
      dbVSUBST ls tm = dbVSUBST ls' tm := by
  intro t
  induction t with
  | dbVar x ty => intro n m h; exact h _ rfl
  | dbBound => intros; rfl
  | dbConst => intros; rfl
  | dbComb a b ih ik =>
    intro n m h
    exact Aux.PartA.congrTwo dbComb (ih n m fun x hx => h _ (.inl hx)) (ik n m fun x hx => h _ (.inr hx))
  | dbAbs ty t ih => exact fun n m h => congrArg (dbAbs ty) (ih n m h)

/- HOL4: Theorem dbVFREE_IN_bind:
   ∀tm x v n b. dbVFREE_IN x (bind v n tm) ⇔ (x ≠ UNCURRY dbVar v) ∧ dbVFREE_IN x tm
   (`b` is not used, so HOL4 gives it the type variable `'a`, here `α`) -/
theorem dbVFREE_IN_bind {α : Type} :
    ∀ (tm x : dbterm_t) (v : mlstring × type) (n : Nat) (b : α),
      dbVFREE_IN x (bind v n tm) ↔ x ≠ UNCURRY dbVar v ∧ dbVFREE_IN x tm := by
  intro t
  induction t with
  | dbVar x ty =>
    rintro u ⟨v,vt⟩ n b
    rw [bind]
    split <;> simp_all [dbVFREE_IN, UNCURRY] <;> grind
  | dbBound => intros; simp [bind,dbVFREE_IN]
  | dbConst => rintro u ⟨v,vt⟩ n b; simp [bind,dbVFREE_IN,UNCURRY]; grind
  | dbComb a c ih ik =>
    intro x v n b
    simp only [bind, dbVFREE_IN, ih x v n b, ik x v n b]
    grind
  | dbAbs _ _ ih => exact fun x v n b => ih x v (n+1) b

/- HOL4: Theorem dbVFREE_IN_VFREE_IN:
   ∀tm x. welltyped tm ⇒ (dbVFREE_IN (db x) (db tm) ⇔ VFREE_IN x tm) -/
theorem dbVFREE_IN_VFREE_IN :
    ∀ (tm x : term), welltyped tm → (dbVFREE_IN (db x) (db tm) ↔ VFREE_IN x tm) := by
  intro t x ht
  induction t with
  | Var a ty =>
    change dbVar a ty = db x ↔ Var a ty = x
    rw [eq_comm,Aux.PartA.dbVarEq,eq_comm]
  | Const a ty =>
    change dbConst a ty = db x ↔ Const a ty = x
    rw [eq_comm,Aux.PartA.dbConstEq,eq_comm]
  | Comb s t ih ik =>
    obtain ⟨hs,ht,_⟩ := (WELLTYPED_CLAUSES.2.2.1 ..).mp ht
    exact or_congr (ih hs) (ik ht)
  | Abs v t _ ih =>
    obtain ⟨n,ty,rfl,hbody⟩ := (WELLTYPED_CLAUSES.2.2.2 ..).mp ht
    change dbVFREE_IN (db x) (bind (n,ty) 0 (db t)) ↔ _
    rw [dbVFREE_IN_bind (α := Unit) _ _ _ _ (),ih hbody]
    change (db x ≠ dbVar n ty ∧ _) ↔ (Var n ty ≠ x ∧ _)
    simp only [ne_eq, Aux.PartA.dbVarEq, eq_comm (a := Var n ty)]

/- HOL4: Theorem MAP_db_FILTER_neq:
   ∀ls z ty. MAP (λ(x,y). (db x, db y)) (FILTER (λ(x,y). y ≠ Var z ty) ls) = FILTER (λ(x,y). y ≠ dbVar z ty) (MAP (λ(x,y). (db x, db y)) ls) -/
theorem MAP_db_FILTER_neq :
    ∀ (ls : List (term × term)) (z : mlstring) (ty : type),
      MAP (fun p : term × term => (db p.1, db p.2)) (FILTER (fun p : term × term => p.2 ≠ Var z ty) ls) =
        FILTER (fun p : dbterm_t × dbterm_t => p.2 ≠ dbVar z ty)
          (MAP (fun p : term × term => (db p.1, db p.2)) ls) := by
  intro l z ty
  induction l with
  | nil => rfl
  | cons p l ih =>
    by_cases h : p.2 = Var z ty <;> simp_all [FILTER,MAP,Aux.PartA.dbVarEq,db]

/- HOL4: Theorem REV_ASSOCD_MAP_db:
   ∀ls k ky.
    (∀k v. MEM (v,k) ls ⇒ ∃x ty. k = Var x ty)
    ⇒
    REV_ASSOCD (dbVar k ky) (MAP (λ(x,y). (db x, db y)) ls) (dbVar k ky) = db (REV_ASSOCD (Var k ky) ls (Var k ky)) -/
theorem REV_ASSOCD_MAP_db :
    ∀ (ls : List (term × term)) (k : mlstring) (ky : type),
      (∀ (k v : term), MEM (v, k) ls → ∃ x ty, k = Var x ty) →
      REV_ASSOCD (dbVar k ky) (MAP (fun p : term × term => (db p.1, db p.2)) ls) (dbVar k ky) =
        db (REV_ASSOCD (Var k ky) ls (Var k ky)) := by
  intro l
  induction l with
  | nil => intros; rfl
  | cons p l ih =>
    rcases p with ⟨v,k⟩
    intro x ty h
    simp only [MAP,List.map_cons,REV_ASSOCD,Aux.PartA.dbVarEq]
    split
    · rfl
    · exact ih x ty fun a b hm => h a b (List.mem_cons_of_mem _ hm)

/- HOL4: Theorem dbVFREE_IN_dbVSUBST:
   ∀tm u uty ilist.
      dbVFREE_IN (dbVar u uty) (dbVSUBST ilist tm) ⇔
      ∃y ty. dbVFREE_IN (dbVar y ty) tm ∧
             dbVFREE_IN (dbVar u uty)
               (REV_ASSOCD (dbVar y ty) ilist (dbVar y ty)) -/
theorem dbVFREE_IN_dbVSUBST :
    ∀ (tm : dbterm_t) (u : mlstring) (uty : type) (ilist : List (dbterm_t × dbterm_t)),
      dbVFREE_IN (dbVar u uty) (dbVSUBST ilist tm) ↔
        ∃ y ty, dbVFREE_IN (dbVar y ty) tm ∧
          dbVFREE_IN (dbVar u uty) (REV_ASSOCD (dbVar y ty) ilist (dbVar y ty)) := by
  intro t
  induction t with
  | dbVar => intros; simp [dbVSUBST,dbVFREE_IN]; grind
  | dbBound => intros; simp [dbVSUBST,dbVFREE_IN]
  | dbConst => intros; simp [dbVSUBST,dbVFREE_IN]
  | dbComb a b ih ik => intros; simp only [dbVSUBST,dbVFREE_IN,ih,ik]; grind
  | dbAbs _ t ih => exact ih

/- HOL4: Theorem VSUBST_dbVSUBST:
   ∀tm ilist.
    welltyped tm ∧
    (∀k v. MEM (v,k) ilist ⇒ welltyped v ∧ ∃x ty. k = Var x ty)
    ⇒
    db (VSUBST ilist tm) = dbVSUBST (MAP (λ(x,y). (db x, db y)) ilist) (db tm) -/
theorem VSUBST_dbVSUBST :
    ∀ (tm : term) (ilist : List (term × term)),
      welltyped tm ∧ (∀ (k v : term), MEM (v, k) ilist → welltyped v ∧ ∃ x ty, k = Var x ty) →
      db (VSUBST ilist tm) = dbVSUBST (MAP (fun p : term × term => (db p.1, db p.2)) ilist) (db tm) := by
  intro t
  induction t with
  | Var x ty =>
    rintro l ⟨_,hl⟩
    exact (REV_ASSOCD_MAP_db l x ty (fun k v h => (hl k v h).2)).symm
  | Const => intros; rfl
  | Comb s t ih ik =>
    rintro l ⟨hw,hl⟩
    obtain ⟨hs,ht,_⟩ := (WELLTYPED_CLAUSES.2.2.1 ..).mp hw
    exact Aux.PartA.congrTwo dbComb (ih l ⟨hs,hl⟩) (ik l ⟨ht,hl⟩)
  | Abs v t _ ih =>
    rintro l ⟨hw,hl⟩
    obtain ⟨x,ty,rfl,ht⟩ := (WELLTYPED_CLAUSES.2.2.2 ..).mp hw
    let v := Var x ty
    let l' := FILTER (fun p : term × term => p.2 ≠ v) l
    let pairs := fun (ls : List (term × term)) => MAP (fun p : term × term => (db p.1,db p.2)) ls
    have hfil (k s : term) (h : MEM (s,k) l') := hl k s ((Aux.PartA.filterMem ..).mp h).1
    have hlookup (n nt) := REV_ASSOCD_MAP_db l' n nt (fun k s h => (hfil k s h).2)
    have hwt (n nt) : welltyped (REV_ASSOCD (Var n nt) l' (Var n nt)) := by
      rcases REV_ASSOCD_MEM l' (Var n nt) (Var n nt) with hm|he
      · exact (hfil _ _ hm).1
      · rw [he]; exact ⟨_,.var⟩
    have hfilt : pairs l' = FILTER (fun p : dbterm_t × dbterm_t => p.2 ≠ dbVar x ty) (pairs l) :=
      MAP_db_FILTER_neq l x ty
    have hdrop : dbVSUBST (pairs l') (bind (x,ty) 0 (db t)) = dbVSUBST (pairs l) (bind (x,ty) 0 (db t)) := by
      apply dbVSUBST_frees
      intro k hk
      obtain ⟨hne,_⟩ := (dbVFREE_IN_bind _ _ _ _ ()).mp hk
      change k ≠ dbVar x ty at hne
      rw [hfilt]
      simpa [hne] using Aux.PartA.filterLookup (· ≠ dbVar x ty) (pairs l) k k
    rw [VSUBST]
    split
    · let zn := VARIANT (VSUBST l' t) (explode x) ty
      let z := Var zn ty
      change dbAbs ty (bind (zn,ty) 0 (db (VSUBST ((z,v)::l') t))) = dbAbs ty (dbVSUBST (pairs l) (bind (x,ty) 0 (db t)))
      apply congrArg (dbAbs ty)
      rw [ih ((z,v)::l') ⟨ht,by
        intro k s hm
        rcases List.mem_cons.mp hm with he|hm
        · cases he; exact ⟨⟨_,.var⟩,_,_,rfl⟩
        · exact hfil _ _ hm⟩,← hdrop]
      apply bind_dbVSUBST_cons (db t) (zn,ty) (x,ty) 0 (pairs l')
      intro hf
      obtain ⟨n,nt,hk,hz⟩ := (dbVFREE_IN_dbVSUBST _ zn ty (pairs l')).mp hf
      have hfree := ((dbVFREE_IN_bind _ _ _ _ ()).mp hk).2
      have htfree := (dbVFREE_IN_VFREE_IN t (Var n nt) ht).mp hfree
      rw [show REV_ASSOCD (dbVar n nt) (pairs l') (dbVar n nt) = _ from hlookup n nt] at hz
      have hzf := (dbVFREE_IN_VFREE_IN _ z (hwt n nt)).mp hz
      exact VARIANT_THM (VSUBST l' t) (explode x) ty ((VFREE_IN_VSUBST t zn ty l' ht).mpr ⟨n,nt,htfree,hzf⟩)
    · rename_i hc
      change dbAbs ty (bind (x,ty) 0 (db (VSUBST l' t))) = dbAbs ty (dbVSUBST (pairs l) (bind (x,ty) 0 (db t)))
      apply congrArg (dbAbs ty)
      rw [ih l' ⟨ht,hfil⟩,← hdrop]
      apply bind_dbVSUBST
      have notKey : dbVar x ty ∉ MAP Prod.snd (pairs l') := by
        rw [hfilt]
        intro hm
        obtain ⟨p,hp,h⟩ := List.mem_map.mp hm
        exact ((Aux.PartA.filterMem ..).mp hp).2 h
      refine ⟨notKey,?_⟩
      rintro k ⟨hf,hm⟩ hcap
      obtain ⟨_,hkv,rfl⟩ := List.mem_map.mp hm
      obtain ⟨⟨s,u⟩,hp,rfl⟩ := List.mem_map.mp hkv
      obtain ⟨n,nt,rfl⟩ := (hfil _ _ hp).2
      change dbVFREE_IN (dbVar x ty) (REV_ASSOCD (dbVar n nt) (pairs l') (dbVar n nt)) at hcap
      rw [show REV_ASSOCD (dbVar n nt) (pairs l') (dbVar n nt) = _ from hlookup n nt] at hcap
      have hcf := (dbVFREE_IN_VFREE_IN _ v (hwt n nt)).mp hcap
      have htf := (dbVFREE_IN_VFREE_IN t (Var n nt) ht).mp hf
      rcases REV_ASSOCD_MEM l' (Var n nt) (Var n nt) with hmem|he
      · exact hc (Aux.PartA.existsMem.mpr ⟨_,hmem,hcf,htf⟩)
      · rw [he] at hcf
        exact ((Aux.PartA.filterMem ..).mp hp).2 hcf

/- HOL4: Theorem dbINST_bind:
   ∀tm v n ls.
      (∀ty. dbVFREE_IN (dbVar (FST v) ty) tm ∧ (TYPE_SUBST ls ty = TYPE_SUBST ls (SND v)) ⇒ ty = SND v)
      ⇒ dbINST ls (bind v n tm) = bind (FST v,TYPE_SUBST ls (SND v)) n (dbINST ls tm) -/
theorem dbINST_bind :
    ∀ (tm : dbterm_t) (v : mlstring × type) (n : Nat) (ls : List (type × type)),
      (∀ ty, dbVFREE_IN (dbVar v.1 ty) tm ∧ TYPE_SUBST ls ty = TYPE_SUBST ls v.2 → ty = v.2) →
      dbINST ls (bind v n tm) = bind (v.1, TYPE_SUBST ls v.2) n (dbINST ls tm) := by
  intro t
  induction t with
  | dbVar x ty =>
    rintro ⟨v,vt⟩ n i h
    have k : x = v → TYPE_SUBST i ty = TYPE_SUBST i vt → ty = vt := by
      rintro rfl he; exact h ty ⟨rfl,he⟩
    by_cases hn : x = v <;> by_cases ht : ty = vt <;> by_cases he : TYPE_SUBST i ty = TYPE_SUBST i vt <;>
      simp_all [bind, dbINST,eq_comm]
  | dbConst => intros; rfl
  | dbBound => intros; rfl
  | dbComb a b ih ik =>
    intro v n i h
    exact Aux.PartA.congrTwo dbComb (ih v n i fun t p => h t ⟨.inl p.1,p.2⟩) (ik v n i fun t p => h t ⟨.inr p.1,p.2⟩)
  | dbAbs ty t ih => exact fun v n i h => congrArg (dbAbs _) (ih v (n+1) i h)

/- HOL4: Theorem dbVSUBST_nil[simp]:
   ∀tm. dbVSUBST [] tm = tm -/
theorem dbVSUBST_nil : ∀ (tm : dbterm_t), dbVSUBST [] tm = tm := by
  intro t
  induction t <;> simp_all [dbVSUBST, REV_ASSOCD]

/- HOL4: Theorem INST_CORE_dbINST:
   ∀tm tyin env tmi.
      welltyped tm ∧ (∀s s'. MEM (s,s') env ⇒ ∃x ty. s = Var x ty ∧ s' = Var x (TYPE_SUBST tyin ty)) ∧
      INST_CORE env tyin tm = Result tmi ⇒
        db tmi = dbINST tyin (db tm) -/
theorem INST_CORE_dbINST :
    ∀ (tm : term) (tyin : List (type × type)) (env : List (term × term)) (tmi : term),
      welltyped tm ∧ (∀ s s', MEM (s, s') env → ∃ x ty, s = Var x ty ∧ s' = Var x (TYPE_SUBST tyin ty)) ∧
      INST_CORE env tyin tm = Result tmi →
      db tmi = dbINST tyin (db tm) := by
  intro t i e
  induction e,t using INST_CORE.induct i with
  | case1 e x ty t u h =>
    rintro res ⟨_,_,he⟩
    dsimp only [t,u] at h
    rw [INST_CORE,if_pos h] at he
    cases he; rfl
  | case2 e x ty t u h =>
    rintro res ⟨_,_,he⟩
    dsimp only [t,u] at h
    rw [INST_CORE,if_neg h] at he; cases he
  | case3 => rintro res ⟨_,_,he⟩; rw [INST_CORE] at he; cases he; rfl
  | case4 e a b ar hc ih =>
    rintro res ⟨_,_,he⟩
    rw [INST_CORE] at he
    change (if IS_CLASH ar then ar else _) = _ at he
    rw [if_pos hc] at he
    rw [he] at hc; exact hc.elim
  | case5 e a b ar ha br hb ih ik =>
    rintro res ⟨_,_,he⟩
    rw [INST_CORE] at he
    change (if IS_CLASH ar then ar else if IS_CLASH br then br else _) = _ at he
    rw [if_neg ha,if_pos hb] at he
    rw [he] at hb; exact hb.elim
  | case6 e a b ar ha br hb ih ik =>
    rintro res ⟨hw,hv,he⟩
    obtain ⟨ha',hb',_⟩ := (WELLTYPED_CLAUSES.2.2.1 ..).mp hw
    obtain ⟨s,hs⟩ := NOT_IS_CLASH_IMP_Result _ ha
    obtain ⟨t,ht⟩ := NOT_IS_CLASH_IMP_Result _ hb
    rw [INST_CORE] at he
    change (if IS_CLASH ar then ar else if IS_CLASH br then br else Result (Comb (RESULT ar) (RESULT br))) = _ at he
    rw [if_neg ha,if_neg hb,hs,ht] at he
    cases he
    exact Aux.PartA.congrTwo dbComb (ih s ⟨ha',hv,hs⟩) (ik t ⟨hb',hv,ht⟩)
  | case7 e s t x ty ty' v' e' tr hr ih =>
    rintro res ⟨hw,he,hres⟩
    obtain ⟨n,vt,rfl,ht⟩ := (WELLTYPED_CLAUSES.2.2.2 ..).mp hw
    have henv : ∀ s u, MEM (s,u) e' → ∃ x ty, s = Var x ty ∧ u = Var x (TYPE_SUBST i ty) := Aux.PartA.envInstCons e i n vt he
    obtain ⟨u,hu⟩ := IS_RESULT_IMP_Result tr hr
    have hsafe := INST_CORE_HAS_TYPE _ t e' i ⟨ht,rfl,henv⟩
    rcases hsafe with ⟨_,_,hc,_⟩ | ⟨hsafe,_⟩
    · change tr = _ at hc; rw [hu] at hc; cases hc
    · rw [INST_CORE] at hres
      change (if IS_RESULT tr then Result (Abs v' (RESULT tr)) else _) = _ at hres
      rw [if_pos hr,hu] at hres; cases hres
      change dbAbs (TYPE_SUBST i vt) (bind (n,TYPE_SUBST i vt) 0 (db u)) =
        dbAbs (TYPE_SUBST i vt) (dbINST i (bind (n,vt) 0 (db t)))
      apply congrArg
      rw [ih _ ⟨ht,henv,hu⟩, dbINST_bind]
      intro vt' h
      have has := hsafe n vt' ((dbVFREE_IN_VFREE_IN t (Var n vt') ht).mp h.1)
      have hty : TYPE_SUBST i vt' = TYPE_SUBST i vt := h.2
      simpa [e',v',x,ty,ty',dest_var,REV_ASSOCD,hty,eq_comm] using has
  | case8 e s t x ty ty' v' e' tr hr w hw ih =>
    rintro res ⟨_,_,he⟩
    rw [INST_CORE] at he
    change (if IS_RESULT tr then _ else if w ≠ v' then tr else _) = _ at he
    rw [if_neg hr,if_pos hw] at he
    exact (hr (he ▸ (show IS_RESULT (Result res) from trivial))).elim
  | case9 e s t x ty ty' v' e' tr hr w hw z sub ty'' ez rz hgood ih ik im =>
    rintro res ⟨hwt,henv,he⟩
    obtain ⟨n,vt,rfl,ht⟩ := (WELLTYPED_CLAUSES.2.2.2 ..).mp hwt
    obtain ⟨u,hu⟩ := IS_RESULT_IMP_Result rz hgood
    rw [INST_CORE] at he
    change (if IS_RESULT tr then _ else if w ≠ v' then _ else if IS_RESULT rz then Result (Abs (Var z ty'') (RESULT rz)) else _) = _ at he
    rw [if_neg hr,if_neg hw,if_pos hgood,hu] at he
    cases he
    have hsub : welltyped sub := VSUBST_WELLTYPED t () _ ⟨ht,by
      intro k s h; cases List.mem_singleton.mp h; exact ⟨_,_,rfl,.var⟩⟩
    have heq := im u ⟨hsub,Aux.PartA.envInstCons _ _ _ _ henv,hu⟩
    have hdb : db sub = dbVSUBST [(dbVar z vt,dbVar n vt)] (db t) := VSUBST_dbVSUBST t _ ⟨ht,by
      intro k s h; cases List.mem_singleton.mp h; exact ⟨⟨_,.var⟩,_,_,rfl⟩⟩
    change dbAbs (TYPE_SUBST i vt) (bind (z,TYPE_SUBST i vt) 0 (db u)) =
      dbAbs (TYPE_SUBST i vt) (dbINST i (bind (n,vt) 0 (db t)))
    apply congrArg
    rw [heq,hdb]
    apply Aux.PartA.dbRenamedInst
    intro vt' hf heq
    have hfree := (dbVFREE_IN_VFREE_IN t (Var z vt') ht).mp hf
    rcases INST_CORE_HAS_TYPE _ t [] i ⟨ht,rfl,by simp [MEM]⟩ with ⟨_,_,_,_,hn⟩|⟨_,u,hu,_,h⟩
    · exact hn rfl
    · have h1 := (h z (TYPE_SUBST i vt)).mpr ⟨vt',hfree,heq.symm⟩
      have h2 := VARIANT_THM (RESULT (INST_CORE [] i t)) (explode n) (TYPE_SUBST i vt)
      change ¬VFREE_IN (Var z (TYPE_SUBST i vt)) (RESULT (INST_CORE [] i t)) at h2
      exact h2 (by simpa only [hu,RESULT] using h1)
  | case10 e s t x ty ty' v' e' tr hr w hw z sub ty'' ez rz hn ih ik im =>
    rintro res ⟨_,_,he⟩
    rw [INST_CORE] at he
    change (if IS_RESULT tr then _ else if w ≠ v' then _ else if IS_RESULT rz then _ else rz) = _ at he
    rw [if_neg hr,if_neg hw,if_neg hn] at he
    exact (hn (he ▸ (show IS_RESULT (Result res) from trivial))).elim

/- HOL4: Theorem INST_dbINST:
   ∀tm tyin.
      welltyped tm ⇒
      db (INST tyin tm) = dbINST tyin (db tm) -/
theorem INST_dbINST :
    ∀ (tm : term) (tyin : List (type × type)), welltyped tm → db (INST tyin tm) = dbINST tyin (db tm) := by
  intro t i ht
  obtain ⟨u,hu⟩ := IS_RESULT_IMP_Result _ (INST_CORE_NIL_IS_RESULT i t ht)
  simpa [INST, hu, RESULT] using INST_CORE_dbINST t i [] u ⟨ht,by simp [MEM],hu⟩

/- HOL4: Theorem bind_list_aux_clauses:
   (∀env m. bind_list_aux m env (dbBound n) = dbBound n) ∧
    (∀env m. bind_list_aux m env (dbConst x ty) = dbConst x ty) ∧
    (∀env m t1 t2. bind_list_aux m env (dbComb t1 t2) = dbComb (bind_list_aux m env t1) (bind_list_aux m env t2)) ∧
    (∀env m ty tm. bind_list_aux m env (dbAbs ty tm) = dbAbs ty (bind_list_aux (m+1) env tm)) -/
theorem bind_list_aux_clauses (n : Nat) (x : mlstring) (ty : type) :
    (∀ (env : List (mlstring × type)) (m : Nat), bind_list_aux m env (dbBound n) = dbBound n) ∧
    (∀ (env : List (mlstring × type)) (m : Nat), bind_list_aux m env (dbConst x ty) = dbConst x ty) ∧
    (∀ (env : List (mlstring × type)) (m : Nat) (t1 t2 : dbterm_t),
      bind_list_aux m env (dbComb t1 t2) = dbComb (bind_list_aux m env t1) (bind_list_aux m env t2)) ∧
    (∀ (env : List (mlstring × type)) (m : Nat) (ty : type) (tm : dbterm_t),
      bind_list_aux m env (dbAbs ty tm) = dbAbs ty (bind_list_aux (m + 1) env tm)) := by
  repeat' apply And.intro
  all_goals intro env; induction env <;> intros <;> simp_all [bind_list_aux,bind,Nat.add_assoc]

/- HOL4: Theorem dbterm_bind:
   ∀tm env. dbterm env tm = bind_list_aux 0 env (db tm) -/
theorem dbterm_bind :
    ∀ (tm : term) (env : List (mlstring × type)), dbterm env tm = bind_list_aux 0 env (db tm) := by
  intro t
  induction t with
  | Var x ty =>
    intro env
    suffices ∀ m, (match misc.find_index (x,ty) env m with | some n => dbBound n | none => dbVar x ty) = bind_list_aux m env (dbVar x ty) from this 0
    induction env with
    | nil => intros; rfl
    | cons a l ih =>
      intro m
      by_cases h : a = (x,ty)
      · simp [misc.find_index,h,bind_list_aux,bind,(bind_list_aux_clauses m x ty).1]
      · simp [misc.find_index,h,bind_list_aux,bind,ih]
  | Const x ty => intro e; exact ((bind_list_aux_clauses 0 x ty).2.1 e 0).symm
  | Comb a b ih ik =>
    intro e
    simp [dbterm,db,(bind_list_aux_clauses 0 default default).2.2.1,ih,ik]
  | Abs v t _ ih =>
    intro e
    simp [dbterm,db,(bind_list_aux_clauses 0 default default).2.2.2,ih,bind_list_aux]

/- HOL4: Theorem dbterm_db:
   ∀tm. dbterm [] tm = db tm -/
theorem dbterm_db : ∀ (tm : term), dbterm [] tm = db tm := by
  exact fun t => dbterm_bind t []

/- HOL4: Theorem dbterm_RACONV:
   ∀t1 env1 t2 env2. welltyped t1 ∧ welltyped t2 ∧ dbterm env1 t1 = dbterm env2 t2 ∧ LENGTH env1 = LENGTH env2 ⇒
      RACONV (ZIP(MAP (UNCURRY Var) env1,MAP (UNCURRY Var) env2)) (t1,t2) -/
theorem dbterm_RACONV :
    ∀ (t1 : term) (env1 : List (mlstring × type)) (t2 : term) (env2 : List (mlstring × type)),
      welltyped t1 ∧ welltyped t2 ∧ dbterm env1 t1 = dbterm env2 t2 ∧ LENGTH env1 = LENGTH env2 →
      holSyntax.RACONV (ZIP (MAP (UNCURRY Var) env1, MAP (UNCURRY Var) env2)) (t1, t2) := by
  intro a
  induction a with
  | Var x ty =>
    intro e b f; rintro ⟨ha,hb,he,hl⟩
    cases b with
    | Var y yt => exact .var ((Aux.PartA.indexAlpha e f (x,ty) (y,yt) 0 hl).mp he)
    | Const => simp only [dbterm] at he; split at he <;> contradiction
    | Comb => simp only [dbterm] at he; split at he <;> contradiction
    | Abs => simp only [dbterm] at he; split at he <;> contradiction
  | Const x ty =>
    intro e b f; rintro ⟨ha,hb,he,hl⟩
    cases b <;> simp only [dbterm,dbterm_t.dbConst.injEq,reduceCtorEq] at he
    · split at he <;> contradiction
    · rcases he with ⟨rfl,rfl⟩; exact .const
  | Comb s t ih ik =>
    intro e b f; rintro ⟨ha,hb,he,hl⟩
    cases b <;> simp only [dbterm,dbterm_t.dbComb.injEq,reduceCtorEq] at he
    · split at he <;> contradiction
    · obtain ⟨hs,ht,_⟩ := (WELLTYPED_CLAUSES.2.2.1 ..).mp ha
      obtain ⟨hs',ht',_⟩ := (WELLTYPED_CLAUSES.2.2.1 ..).mp hb
      exact .comb (ih _ _ _ ⟨hs,hs',he.1,hl⟩) (ik _ _ _ ⟨ht,ht',he.2,hl⟩)
  | Abs v t _ ih =>
    intro e b f; rintro ⟨ha,hb,he,hl⟩
    cases b <;> simp only [dbterm,dbterm_t.dbAbs.injEq,reduceCtorEq] at he
    · split at he <;> contradiction
    · obtain ⟨x,ty,rfl,ht⟩ := (WELLTYPED_CLAUSES.2.2.2 ..).mp ha
      obtain ⟨y,yt,rfl,ht'⟩ := (WELLTYPED_CLAUSES.2.2.2 ..).mp hb
      apply holSyntax.RACONV.abs he.1
      simpa [MAP,UNCURRY,ZIP] using ih ((x,ty)::e) _ ((y,yt)::f) ⟨ht,ht',he.2,congrArg Nat.succ hl⟩

/- HOL4: Theorem RACONV_dbterm:
   ∀env tp. RACONV env tp ⇒
    welltyped (FST tp) ∧ welltyped (SND tp) ∧
    (∀vp. MEM vp env ⇒ (∃x ty. (FST vp = Var x ty)) ∧ (∃x ty. (SND vp = Var x ty)))
     ⇒ dbterm (MAP (dest_var o FST) env) (FST tp) = dbterm (MAP (dest_var o SND) env) (SND tp) -/
theorem RACONV_dbterm :
    ∀ (env : List (term × term)) (tp : term × term), holSyntax.RACONV env tp →
      welltyped tp.1 ∧ welltyped tp.2 ∧
      (∀ vp, MEM vp env → (∃ x ty, vp.1 = Var x ty) ∧ (∃ x ty, vp.2 = Var x ty)) →
      dbterm (MAP (dest_var ∘ Prod.fst) env) tp.1 = dbterm (MAP (dest_var ∘ Prod.snd) env) tp.2 := by
  intro e p h
  induction h with
  | @var e x y tx ty hv =>
    rintro ⟨_,_,he⟩
    apply (Aux.PartA.indexAlpha _ _ (x,tx) (y,ty) 0 (by simp [MAP])).mpr
    rw [Aux.PartA.envZip _ he]; exact hv
  | const => exact fun _ => rfl
  | comb hs ht ih ik =>
    rintro ⟨hw,hw',he⟩
    obtain ⟨hs,ht,_⟩ := (WELLTYPED_CLAUSES.2.2.1 ..).mp hw
    obtain ⟨hs',ht',_⟩ := (WELLTYPED_CLAUSES.2.2.1 ..).mp hw'
    exact Aux.PartA.congrTwo dbComb (ih ⟨hs,hs',he⟩) (ik ⟨ht,ht',he⟩)
  | abs hv ht ih =>
    rintro ⟨hw,hw',he⟩
    obtain ⟨x,ty,hv1,wt⟩ := (WELLTYPED_CLAUSES.2.2.2 ..).mp hw
    obtain ⟨y,yt,hv2,wt'⟩ := (WELLTYPED_CLAUSES.2.2.2 ..).mp hw'
    cases hv1; cases hv2
    apply Aux.PartA.congrTwo dbAbs hv
    apply ih ⟨wt,wt',?_⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl|hm
    · exact ⟨⟨_,_,rfl⟩,_,_,rfl⟩
    · exact he p hm

/- HOL4: Theorem dbterm_ACONV:
   ∀t1 t2. welltyped t1 ∧ welltyped t2 ⇒ (ACONV t1 t2 ⇔ dbterm [] t1 = dbterm [] t2) -/
theorem dbterm_ACONV :
    ∀ (t1 t2 : term), welltyped t1 ∧ welltyped t2 → (ACONV t1 t2 ↔ dbterm [] t1 = dbterm [] t2) := by
  intro t u h
  constructor
  · intro ha
    exact RACONV_dbterm [] (t,u) ha ⟨h.1,h.2,by simp [MEM]⟩
  · intro he
    simpa [ZIP, MAP, ACONV] using dbterm_RACONV t [] u [] ⟨h.1,h.2,he,rfl⟩

/- HOL4: Theorem ACONV_db:
   ∀t1 t2. welltyped t1 ∧ welltyped t2 ⇒ (ACONV t1 t2 ⇔ db t1 = db t2) -/
theorem ACONV_db :
    ∀ (t1 t2 : term), welltyped t1 ∧ welltyped t2 → (ACONV t1 t2 ↔ db t1 = db t2) := by
  intro t u h
  simpa only [dbterm_db] using dbterm_ACONV t u h

/- HOL4: Theorem ACONV_VSUBST:
   ∀t1 t2 ilist.
    welltyped t1 ∧ welltyped t2 ∧
    (∀k v. MEM (v,k) ilist ⇒ ∃x ty. k = Var x ty ∧ v has_type ty) ∧
    ACONV t1 t2 ⇒
    ACONV (VSUBST ilist t1) (VSUBST ilist t2) -/
theorem ACONV_VSUBST :
    ∀ (t1 t2 : term) (ilist : List (term × term)),
      welltyped t1 ∧ welltyped t2 ∧
      (∀ (k v : term), MEM (v, k) ilist → ∃ x ty, k = Var x ty ∧ has_type v ty) ∧ ACONV t1 t2 →
      ACONV (VSUBST ilist t1) (VSUBST ilist t2) := by
  rintro t u i ⟨ht,hu,hi,ha⟩
  have hk : ∀ k v, MEM (v,k) i → welltyped v ∧ ∃ x ty, k = Var x ty := by
    intro k v hm
    obtain ⟨x,ty,h,hv⟩ := hi k v hm
    exact ⟨⟨_,hv⟩,x,ty,h⟩
  apply (ACONV_db _ _ ⟨VSUBST_WELLTYPED t () i ⟨ht,hi⟩,VSUBST_WELLTYPED u () i ⟨hu,hi⟩⟩).mpr
  rw [VSUBST_dbVSUBST _ _ ⟨ht,hk⟩,VSUBST_dbVSUBST _ _ ⟨hu,hk⟩,(ACONV_db t u ⟨ht,hu⟩).mp ha]

/- HOL4: Theorem ACONV_INST:
   ∀t1 t2 tyin. welltyped t1 ∧ welltyped t2 ∧ ACONV t1 t2 ⇒ ACONV (INST tyin t1) (INST tyin t2) -/
theorem ACONV_INST :
    ∀ (t1 t2 : term) (tyin : List (type × type)),
      welltyped t1 ∧ welltyped t2 ∧ ACONV t1 t2 → ACONV (INST tyin t1) (INST tyin t2) := by
  rintro t u i ⟨ht,hu,h⟩
  apply (ACONV_db _ _ ⟨INST_WELLTYPED _ _ ht, INST_WELLTYPED _ _ hu⟩).mpr
  rw [INST_dbINST t i ht, INST_dbINST u i hu, (ACONV_db _ _ ⟨ht,hu⟩).mp h]

/- HOL4: Theorem VSUBST_simple_subst:
   ∀tm ilist. DISJOINT (set (bv_names tm)) {y | ∃ty u. VFREE_IN (Var y ty) u ∧ MEM u (MAP FST ilist)} ∧
               (∀s s'. MEM (s',s) ilist ⇒ ∃x ty. s = Var x ty) ∧
               welltyped tm
               ⇒ VSUBST ilist tm = simple_subst ilist tm -/
theorem VSUBST_simple_subst :
    ∀ (tm : term) (ilist : List (term × term)),
      DISJOINT (LIST_TO_SET (bv_names tm))
        (fun y => ∃ ty u, VFREE_IN (Var y ty) u ∧ MEM u (MAP Prod.fst ilist)) ∧
      (∀ s s', MEM (s', s) ilist → ∃ x ty, s = Var x ty) ∧ welltyped tm →
      VSUBST ilist tm = simple_subst ilist tm := by
  intro t
  induction t with
  | Var => intros; rfl
  | Const => intros; rfl
  | Comb a b ih ik =>
    rintro l ⟨hd,hl,hw⟩
    obtain ⟨ha,hb,_⟩ := (WELLTYPED_CLAUSES.2.2.1 ..).mp hw
    have hf := (Aux.PartA.disjointForall ..).mp hd
    exact Aux.PartA.congrTwo Comb
      (ih l ⟨(Aux.PartA.disjointForall ..).mpr (fun x hx => hf x (List.mem_append_left _ hx)),hl,ha⟩)
      (ik l ⟨(Aux.PartA.disjointForall ..).mpr (fun x hx => hf x (List.mem_append_right _ hx)),hl,hb⟩)
  | Abs v t _ ih =>
    rintro l ⟨hd,hl,hw⟩
    obtain ⟨x,ty,rfl,ht⟩ := (WELLTYPED_CLAUSES.2.2.2 ..).mp hw
    let l' := FILTER (fun p : term × term => p.2 ≠ Var x ty) l
    have hf := (Aux.PartA.disjointForall ..).mp hd
    have hm : ∀ p ∈ l', p ∈ l := fun p h => ((Aux.PartA.filterMem ..).mp h).1
    have h1 : ¬ EXISTS (fun p : term × term => VFREE_IN (Var x ty) p.1 ∧ VFREE_IN p.2 t) l' := by
      intro h
      obtain ⟨p,hp,hv,_⟩ := Aux.PartA.existsMem.mp h
      exact hf x (List.mem_cons_self ..) ⟨ty,p.1,hv,List.mem_map_of_mem (hm p hp)⟩
    have h2 := ih l' ⟨(Aux.PartA.disjointForall ..).mpr (by
      rintro y hy ⟨ty,u,hv,hu⟩
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hu
      exact hf y (List.mem_cons_of_mem _ hy) ⟨ty,p.1,hv,List.mem_map_of_mem (hm _ hp)⟩),
      fun s v hp => hl s v (hm _ hp),ht⟩
    simpa only [VSUBST,simple_subst,show FILTER (fun p : term × term => ¬p.2 = Var x ty) l = l' from rfl,if_neg h1] using congrArg (Abs (Var x ty)) h2

/- HOL4: Theorem INST_CORE_simple_inst:
   ∀env tyin tm.
      ALL_DISTINCT (bv_names tm ++ (MAP (FST o dest_var o SND) env)) ∧
      DISJOINT (set(bv_names tm)) {x | ∃ty. VFREE_IN (Var x ty) tm} ∧
      (∀s s'. MEM (s,s') env ⇒ ∃x ty. s = Var x ty ∧ s' = Var x (TYPE_SUBST tyin ty)) ∧
      (∀x ty ty'. VFREE_IN (Var x ty) tm ∧ MEM (Var x ty') (MAP FST env) ⇒ ty' = ty) ∧
      welltyped tm
      ⇒ INST_CORE env tyin tm = Result (simple_inst tyin tm) -/
theorem INST_CORE_simple_inst :
    ∀ (env : List (term × term)) (tyin : List (type × type)) (tm : term),
      ALL_DISTINCT (bv_names tm ++ MAP (Prod.fst ∘ dest_var ∘ Prod.snd) env) ∧
      DISJOINT (LIST_TO_SET (bv_names tm)) (fun x => ∃ ty, VFREE_IN (Var x ty) tm) ∧
      (∀ s s', MEM (s, s') env → ∃ x ty, s = Var x ty ∧ s' = Var x (TYPE_SUBST tyin ty)) ∧
      (∀ x ty ty', VFREE_IN (Var x ty) tm ∧ MEM (Var x ty') (MAP Prod.fst env) → ty' = ty) ∧
      welltyped tm →
      INST_CORE env tyin tm = Result (simple_inst tyin tm) := by
  intro e i t
  induction t generalizing e with
  | Var x ty =>
    rintro ⟨hd,hf,he,hv,hw⟩
    have hh : REV_ASSOCD (Var x (TYPE_SUBST i ty)) e (Var x ty) = Var x ty := by
      rcases REV_ASSOCD_MEM e (Var x (TYPE_SUBST i ty)) (Var x ty) with hm|hh
      · obtain ⟨n,vt,h1,h2⟩ := he _ _ hm
        obtain ⟨hn,_⟩ := term.Var.inj h2
        subst n
        have hk := List.mem_map_of_mem (f := Prod.fst) hm
        change REV_ASSOCD _ _ _ ∈ MAP Prod.fst e at hk
        rw [h1] at hk
        rw [h1,hv x ty vt ⟨rfl,hk⟩]
      · exact hh
    simp [INST_CORE,hh,simple_inst]
  | Const => intros; rw [INST_CORE]; rfl
  | Comb a b ih ik =>
    rintro ⟨hd,hf,he,hv,hw⟩
    obtain ⟨ha,hb,_⟩ := (WELLTYPED_CLAUSES.2.2.1 ..).mp hw
    have hn := (Aux.ALL_DISTINCT_iff _).mp hd
    have dis := (Aux.PartA.disjointForall ..).mp hf
    have h1 := ih e ⟨(Aux.ALL_DISTINCT_iff _).mpr
        (hn.sublist ((List.sublist_append_left (bv_names a) (bv_names b)).append_right _)),
      (Aux.PartA.disjointForall ..).mpr (fun x hx ⟨ty,hx'⟩ => dis x (List.mem_append_left _ hx) ⟨ty,.inl hx'⟩),
      he,fun x ty ty' hx => hv x ty ty' ⟨.inl hx.1,hx.2⟩,ha⟩
    have h2 := ik e ⟨(Aux.ALL_DISTINCT_iff _).mpr
        (hn.sublist ((List.sublist_append_right (bv_names a) (bv_names b)).append_right _)),
      (Aux.PartA.disjointForall ..).mpr (fun x hx ⟨ty,hx'⟩ => dis x (List.mem_append_right _ hx) ⟨ty,.inr hx'⟩),
      he,fun x ty ty' hx => hv x ty ty' ⟨.inr hx.1,hx.2⟩,hb⟩
    rw [INST_CORE]; simp [h1,h2,IS_CLASH,RESULT,simple_inst]
  | Abs v t _ ih =>
    rintro ⟨hd,hf,he,hv,hw⟩
    obtain ⟨x,ty,rfl,ht⟩ := (WELLTYPED_CLAUSES.2.2.2 ..).mp hw
    let v := Var x ty
    let e' := (v,Var x (TYPE_SUBST i ty))::e
    have hn := (Aux.ALL_DISTINCT_iff _).mp hd
    have dis := (Aux.PartA.disjointForall ..).mp hf
    have h1 : INST_CORE e' i t = Result (simple_inst i t) := by
      apply ih
      refine ⟨(Aux.ALL_DISTINCT_iff _).mpr (List.perm_middle.nodup_iff.mpr hn),?_,
        Aux.PartA.envInstCons _ _ _ _ he,?_,ht⟩
      · apply (Aux.PartA.disjointForall ..).mpr
        rintro y hy ⟨yt,hy'⟩
        have hneq : x ≠ y := by
          rintro rfl
          exact hd.1 (List.mem_append_left _ hy)
        exact dis y (List.mem_cons_of_mem _ hy) ⟨yt,fun eq => hneq (term.Var.inj eq).1,hy'⟩
      · rintro y yt yt' ⟨hy,hm⟩
        rcases List.mem_cons.mp hm with hy'|hm
        · change Var y yt' = Var x ty at hy'
          cases hy'
          apply Classical.byContradiction
          intro hne
          exact dis x (List.mem_cons_self ..) ⟨yt,fun eq => hne (term.Var.inj eq).2,hy⟩
        · by_cases hne : v = Var y yt
          · change Var x ty = Var y yt at hne
            cases hne
            obtain ⟨p,hp,hp'⟩ := List.mem_map.mp hm
            obtain ⟨z,zt,hz,hz'⟩ := he p.1 p.2 hp
            rw [hp'] at hz
            have hname := (term.Var.inj hz).1
            exact False.elim (hd.1 (List.mem_append_right _ (List.mem_map.mpr ⟨p,hp,by simp [hz',dest_var,hname]⟩)))
          · exact hv y yt yt' ⟨⟨hne,hy⟩,hm⟩
    rw [INST_CORE]
    change (if IS_RESULT (INST_CORE e' i t) then _ else _) = _
    dsimp only [e',v] at h1
    simp [e',v,h1,IS_RESULT,RESULT,simple_inst,dest_var]

/- HOL4: Theorem INST_simple_inst:
   ∀tyin tm.
      ALL_DISTINCT (bv_names tm) ∧
      DISJOINT (set (bv_names tm)) {x | ∃ty. VFREE_IN (Var x ty) tm} ∧
      welltyped tm
      ⇒
      INST tyin tm = simple_inst tyin tm -/
theorem INST_simple_inst :
    ∀ (tyin : List (type × type)) (tm : term),
      ALL_DISTINCT (bv_names tm) ∧
      DISJOINT (LIST_TO_SET (bv_names tm)) (fun x => ∃ ty, VFREE_IN (Var x ty) tm) ∧ welltyped tm →
      INST tyin tm = simple_inst tyin tm := by
  rintro i t ⟨hb,hd,ht⟩
  have hc := INST_CORE_simple_inst [] i t ⟨by simpa [MAP] using hb,hd,by simp [MEM],by simp [MEM,MAP],ht⟩
  simp [INST, hc, RESULT]

/- HOL4: Theorem simple_subst_has_type:
   ∀tm ty.
      tm has_type ty ⇒
      ∀subst.
        EVERY (λ(s',s). s' has_type typeof s) subst ⇒
        simple_subst subst tm has_type ty -/
theorem simple_subst_has_type :
    ∀ (tm : term) (ty : type), has_type tm ty →
      ∀ (subst : List (term × term)),
        EVERY (fun p : term × term => has_type p.1 (typeof p.2)) subst →
        has_type (simple_subst subst tm) ty := by
  intro t ty h
  induction h with
  | @var n ty =>
    intro l hl
    rcases REV_ASSOCD_MEM l (Var n ty) (Var n ty) with hm|he
    · exact Aux.PartA.everyMem.mp hl _ hm
    · change has_type (REV_ASSOCD _ _ _) _; rw [he]; exact .var
  | const => exact fun _ _ => .const
  | comb _ _ ih ik => exact fun l h => .comb (ih l h) (ik l h)
  | abs _ ih =>
    intro l hl
    apply has_type.abs
    apply ih
    exact Aux.PartA.everyMem.mpr fun p hp => Aux.PartA.everyMem.mp hl p ((Aux.PartA.filterMem ..).mp hp).1

/- HOL4: Theorem simple_inst_has_type:
   ∀tm tyin. welltyped tm ⇒ simple_inst tyin tm has_type (TYPE_SUBST tyin (typeof tm)) -/
theorem simple_inst_has_type :
    ∀ (tm : term) (tyin : List (type × type)), welltyped tm →
      has_type (simple_inst tyin tm) (TYPE_SUBST tyin (typeof tm)) := by
  rintro tm i ⟨ty,h⟩
  rw [WELLTYPED_LEMMA _ _ h]
  induction h with
  | var => exact .var
  | const => exact .const
  | comb _ _ ih ik => apply has_type.comb _ ik; simpa [Fun,TYPE_SUBST,MAP] using ih
  | abs _ ih => simpa [simple_inst,Fun,TYPE_SUBST,MAP] using (has_type.abs (n := _) ih : has_type (Abs (Var _ _) _) _)

/- HOL4: Theorem FST_rename_bvars:
   ∀names env tm. LENGTH (bv_names tm) ≤ LENGTH names ⇒ (FST (rename_bvars names env tm) = DROP (LENGTH (bv_names tm)) names) -/
theorem FST_rename_bvars :
    ∀ (names : List mlstring) (env : List (mlstring × (mlstring × type))) (tm : term),
      LENGTH (bv_names tm) ≤ LENGTH names →
      (rename_bvars names env tm).1 = DROP (LENGTH (bv_names tm)) names := by
  intro names e t
  induction t generalizing names e with
  | Var => intros; rfl
  | Const => intros; rfl
  | Comb s t ih ik =>
    intro h
    simp only [bv_names,LENGTH,List.length_append] at h
    have hs := ih names e (by simp only [LENGTH]; omega)
    have ht := ik (rename_bvars names e s).1 e (by rw [hs]; simp [LENGTH,DROP]; omega)
    simpa [rename_bvars,bv_names,LENGTH,DROP,hs,List.drop_drop] using ht
  | Abs v t _ ih =>
    intro h
    cases names with
    | nil => simp [bv_names,LENGTH] at h
    | cons n ns => exact ih ns _ (Nat.le_of_succ_le_succ h)

/- HOL4: Theorem rename_bvars_RACONV:
   ∀names env tm.
    LENGTH (bv_names tm) ≤ LENGTH names ∧
    DISJOINT (set (MAP FST env ++ names)) (set (MAP (FST o SND) env ++ bv_names tm)) ∧
    DISJOINT (set (MAP FST env ++ names)) {x | ∃ty. VFREE_IN (Var x ty) tm} ∧
    ALL_DISTINCT (MAP FST env ++ names) ∧
    welltyped tm
    ⇒ RACONV (MAP (λ(s',(s,ty)). (Var s ty, Var s' ty)) env) (tm, SND (rename_bvars names env tm)) -/
theorem rename_bvars_RACONV :
    ∀ (names : List mlstring) (env : List (mlstring × (mlstring × type))) (tm : term),
      LENGTH (bv_names tm) ≤ LENGTH names ∧
      DISJOINT (LIST_TO_SET (MAP Prod.fst env ++ names))
        (LIST_TO_SET (MAP (Prod.fst ∘ Prod.snd) env ++ bv_names tm)) ∧
      DISJOINT (LIST_TO_SET (MAP Prod.fst env ++ names)) (fun x => ∃ ty, VFREE_IN (Var x ty) tm) ∧
      ALL_DISTINCT (MAP Prod.fst env ++ names) ∧ welltyped tm →
      holSyntax.RACONV
        (MAP (fun p : mlstring × (mlstring × type) => (Var p.2.1 p.2.2, Var p.1 p.2.2)) env)
        (tm, (rename_bvars names env tm).2) := by
  intro ns e t
  induction t generalizing ns e with
  | Var x ty =>
    rintro ⟨_,_,hd,hn,_⟩
    apply holSyntax.RACONV.var
    apply Aux.PartA.renameVarAlpha
    · exact (List.nodup_append.mp ((Aux.ALL_DISTINCT_iff _).mp hn)).1
    · intro hx
      exact (Aux.PartA.disjointForall ..).mp hd x (List.mem_append_left _ hx) ⟨ty,rfl⟩
  | Const => intros; exact .const
  | Comb s t ih ik =>
    rintro ⟨hl,hd,hf,hn,hw⟩
    obtain ⟨hs,ht,_⟩ := (WELLTYPED_CLAUSES.2.2.1 ..).mp hw
    have d := (Aux.PartA.disjointForall ..).mp hd
    have f := (Aux.PartA.disjointForall ..).mp hf
    simp only [LENGTH,bv_names,List.length_append] at hl
    have hlen : LENGTH (bv_names s) ≤ LENGTH ns := by simp only [LENGTH]; omega
    have hdrop := FST_rename_bvars ns e s hlen
    have hdsub : (MAP Prod.fst e ++ (rename_bvars ns e s).1).Sublist (MAP Prod.fst e ++ ns) := by
      rw [hdrop]; exact (List.drop_sublist ..).append_left _
    apply holSyntax.RACONV.comb
    · apply ih
      refine ⟨hlen,(Aux.PartA.disjointForall ..).mpr ?_,(Aux.PartA.disjointForall ..).mpr ?_,hn,hs⟩
      · intro x hx hy
        apply d x hx
        exact (List.mem_append.mp hy).elim (List.mem_append_left _) (fun h => List.mem_append_right _ (List.mem_append_left _ h))
      · rintro x hx ⟨ty,h⟩; exact f _ hx ⟨ty,.inl h⟩
    · apply ik
      refine ⟨by rw [hdrop]; simp [LENGTH,DROP]; omega,(Aux.PartA.disjointForall ..).mpr ?_,
        (Aux.PartA.disjointForall ..).mpr ?_,(Aux.ALL_DISTINCT_iff _).mpr
          (((Aux.ALL_DISTINCT_iff _).mp hn).sublist hdsub),ht⟩
      · intro x hx hy
        apply d x (hdsub.subset hx)
        exact (List.mem_append.mp hy).elim (List.mem_append_left _) (fun h => List.mem_append_right _ (List.mem_append_right _ h))
      · rintro x hx ⟨ty,h⟩; exact f _ (hdsub.subset hx) ⟨ty,.inr h⟩
  | Abs v t _ ih =>
    rintro ⟨hl,hd,hf,hn,hw⟩
    obtain ⟨x,ty,rfl,ht⟩ := (WELLTYPED_CLAUSES.2.2.2 ..).mp hw
    cases ns with
    | nil => simp [bv_names,LENGTH] at hl
    | cons n ns =>
      have hperm : (n :: (MAP Prod.fst e ++ ns)).Perm (MAP Prod.fst e ++ n::ns) := List.perm_middle.symm
      have d := (Aux.PartA.disjointForall ..).mp hd
      have f := (Aux.PartA.disjointForall ..).mp hf
      apply holSyntax.RACONV.abs (v1 := Var x ty) (v2 := Var n ty) rfl
      apply ih ns ((n,(x,ty))::e)
      refine ⟨Nat.le_of_succ_le_succ hl,(Aux.PartA.disjointForall ..).mpr ?_,(Aux.PartA.disjointForall ..).mpr ?_,
        (Aux.ALL_DISTINCT_iff _).mpr (hperm.nodup_iff.mpr ((Aux.ALL_DISTINCT_iff _).mp hn)),ht⟩
      · intro a ha hb
        apply d a (hperm.mem_iff.mp ha)
        simp only [MAP,List.map_cons,Function.comp_apply,List.cons_append,LIST_TO_SET,List.mem_append,List.mem_cons,bv_names,dest_var] at hb ⊢
        grind
      · rintro a ha ⟨vt,hv⟩
        have ha := hperm.mem_iff.mp ha
        by_cases he : Var x ty = Var a vt
        · cases he; exact d _ ha (List.mem_append_right _ (List.mem_cons_self ..))
        · exact f _ ha ⟨vt,he,hv⟩

/- HOL4: Theorem rename_bvars_ACONV:
   ∀names tm.
    LENGTH (bv_names tm) ≤ LENGTH names ∧ ALL_DISTINCT names ∧
    DISJOINT (set names) {x | MEM x (bv_names tm) ∨ ∃ty. VFREE_IN (Var x ty) tm} ∧
    welltyped tm
    ⇒
    ACONV tm (SND (rename_bvars names [] tm)) -/
theorem rename_bvars_ACONV :
    ∀ (names : List mlstring) (tm : term),
      LENGTH (bv_names tm) ≤ LENGTH names ∧ ALL_DISTINCT names ∧
      DISJOINT (LIST_TO_SET names) (fun x => MEM x (bv_names tm) ∨ ∃ ty, VFREE_IN (Var x ty) tm) ∧
      welltyped tm →
      ACONV tm (rename_bvars names [] tm).2 := by
  rintro names t ⟨hl,hd,hn,ht⟩
  have hh := (Aux.PartA.disjointForall ..).mp hn
  apply rename_bvars_RACONV names [] t
  refine ⟨hl, ?_, ?_, hd, ht⟩ <;>
    apply (Aux.PartA.disjointForall ..).mpr <;> intro x hx hy
  · exact hh x hx (.inl hy)
  · exact hh x hx (.inr hy)

/- HOL4: Theorem rename_bvars_has_type:
   ∀names env tm ty. tm has_type ty ⇒ SND (rename_bvars names env tm) has_type ty -/
theorem rename_bvars_has_type :
    ∀ (names : List mlstring) (env : List (mlstring × (mlstring × type))) (tm : term) (ty : type),
      has_type tm ty → has_type (rename_bvars names env tm).2 ty := by
  intro names env t ty h
  induction h generalizing names env with
  | var => exact .var
  | const => exact .const
  | comb _ _ ih ik => exact .comb (ih _ _) (ik _ _)
  | abs h ih =>
    cases names <;> exact .abs (ih _ _)

/- HOL4: Theorem rename_bvars_welltyped:
   ∀names env tm. welltyped tm ⇒ welltyped (SND (rename_bvars names env tm)) -/
theorem rename_bvars_welltyped :
    ∀ (names : List mlstring) (env : List (mlstring × (mlstring × type))) (tm : term),
      welltyped tm → welltyped (rename_bvars names env tm).2 := by
  rintro ns e t ⟨ty,h⟩
  exact ⟨ty,rename_bvars_has_type ns e t ty h⟩

/- HOL4: Theorem fresh_union:
   FINITE s ∧ FINITE t ⇒ fresh (s ∪ t) ∉ s ∧ fresh (s ∪ t) ∉ t -/
theorem fresh_union (s t : set string) :
    FINITE s ∧ FINITE t → fresh (UNION s t) ∉ s ∧ fresh (UNION s t) ∉ t := by
  rintro ⟨hs,ht⟩
  obtain ⟨ls,hl⟩ := (Aux.FINITE_iff _).mp hs
  obtain ⟨lt,hm⟩ := (Aux.FINITE_iff _).mp ht
  have hf := Aux.FINITE_of_list (ls++lt) (UNION s t) (fun x => by simp [UNION,hl,hm])
  have hh := Aux.PartA.freshOut hf
  exact ⟨fun h => hh (Or.inl h),fun h => hh (Or.inr h)⟩

/- HOL4: Theorem fresh_names_exist:
   ∀s n. FINITE (s:string set) ⇒ ∃names. LENGTH names = n ∧ ALL_DISTINCT names ∧ DISJOINT (set names) s -/
theorem fresh_names_exist :
    ∀ (s : set string) (n : Nat), FINITE s →
      ∃ (names : List string), LENGTH names = n ∧ ALL_DISTINCT names ∧ DISJOINT (LIST_TO_SET names) s := by
  intro s n hs
  induction n generalizing s with
  | zero => exact ⟨[],rfl,trivial,(Aux.PartA.disjointForall ..).mpr (by simp [LIST_TO_SET])⟩
  | succ n ih =>
    let x := fresh s
    have hx : x ∉ s := Aux.PartA.freshOut hs
    obtain ⟨ns,hl,ha,hd⟩ := ih (INSERT x s) (.insert _ _ hs)
    have hn := (Aux.PartA.disjointForall ..).mp hd
    exact ⟨x :: ns,congrArg Nat.succ hl,⟨fun h => hn _ h (.inl rfl),ha⟩,
      (Aux.PartA.disjointForall ..).mpr fun y hy => (List.mem_cons.mp hy).elim
        (fun he => he ▸ hx) (fun h hs => hn y h (.inr hs))⟩

/- HOL4: Theorem bv_names_rename_bvars:
   ∀names env tm.
    LENGTH (bv_names tm) ≤ LENGTH names ⇒
    bv_names (SND (rename_bvars names env tm)) = TAKE (LENGTH (bv_names tm)) names -/
theorem bv_names_rename_bvars :
    ∀ (names : List mlstring) (env : List (mlstring × (mlstring × type))) (tm : term),
      LENGTH (bv_names tm) ≤ LENGTH names →
      bv_names (rename_bvars names env tm).2 = TAKE (LENGTH (bv_names tm)) names := by
  intro ns e t
  induction t generalizing ns e with
  | Var => intros; rfl
  | Const => intros; rfl
  | Comb s t ih ik =>
    intro h
    simp only [bv_names,LENGTH,List.length_append] at h
    have hs := FST_rename_bvars ns e s (by simp only [LENGTH]; omega)
    have ht := ik (rename_bvars ns e s).1 e (by rw [hs]; simp [LENGTH,DROP]; omega)
    rw [hs] at ht
    simp [rename_bvars,bv_names,ih ns e (by simp only [LENGTH]; omega),ht,hs,TAKE,LENGTH,DROP,List.take_add]
  | Abs v t _ ih =>
    intro h
    cases ns with
    | nil => simp [bv_names,LENGTH] at h
    | cons n ns =>
      simp [rename_bvars,bv_names,typeof,dest_var,TAKE,LENGTH,ih ns _ (Nat.le_of_succ_le_succ h)]

/- HOL4: Theorem FINITE_VFREE_IN[simp]:
   ∀tm. FINITE {x | ∃ty. VFREE_IN (Var x ty) tm} -/
theorem FINITE_VFREE_IN : ∀ (tm : term), FINITE (fun x => ∃ ty, VFREE_IN (Var x ty) tm) := by
  intro t
  obtain ⟨l,hl⟩ := (Aux.FINITE_iff _).mp (VFREE_IN_FINITE t)
  apply Aux.PartA.finiteWithin _ (l.map (fun v => (dest_var v).1))
  rintro x ⟨ty,h⟩
  exact List.mem_map.mpr ⟨Var x ty,(hl _).mp h,rfl⟩

/- HOL4: Theorem FINITE_VFREE_IN_2[simp]:
   ∀tm. FINITE {(x,ty) | VFREE_IN (Var x ty) tm} -/
theorem FINITE_VFREE_IN_2 :
    ∀ (tm : term), FINITE (fun p : mlstring × type => ∃ x ty, (x, ty) = p ∧ VFREE_IN (Var x ty) tm) := by
  intro t
  obtain ⟨l,hl⟩ := (Aux.FINITE_iff _).mp (VFREE_IN_FINITE t)
  apply Aux.PartA.finiteWithin _ (l.map dest_var)
  rintro _ ⟨x,ty,rfl,h⟩
  exact List.mem_map.mpr ⟨Var x ty,(hl _).mp h,rfl⟩

/- HOL4: Theorem FINITE_VFREE_IN_list[simp]:
   ∀ls. FINITE {x | ∃ty u. VFREE_IN (Var x ty) u ∧ MEM u ls} -/
theorem FINITE_VFREE_IN_list :
    ∀ (ls : List term), FINITE (fun x => ∃ ty u, VFREE_IN (Var x ty) u ∧ MEM u ls) := by
  intro l
  induction l with
  | nil => apply Aux.FINITE_of_list []; simp [MEM]
  | cons a l ih =>
    obtain ⟨as,ha⟩ := (Aux.FINITE_iff _).mp (FINITE_VFREE_IN a)
    obtain ⟨ls,hl⟩ := (Aux.FINITE_iff _).mp ih
    apply Aux.PartA.finiteWithin _ (as++ls)
    rintro x ⟨ty,u,hf,hm⟩
    rcases List.mem_cons.mp hm with rfl|hm
    · exact List.mem_append_left _ ((ha _).mp ⟨_,hf⟩)
    · exact List.mem_append_right _ ((hl _).mp ⟨_,_,hf,hm⟩)

/- HOL4: Theorem FINITE_MEM_Var[simp]:
   ∀ls. FINITE {(x,ty) | MEM (Var x ty) ls} -/
theorem FINITE_MEM_Var :
    ∀ (ls : List term), FINITE (fun p : mlstring × type => ∃ x ty, (x, ty) = p ∧ MEM (Var x ty) ls) := by
  exact Aux.PartA.pairVars

/- HOL4: Theorem vfree_in_thm:
   !name ty y. (VFREE_IN (Var name ty) y = vfree_in (Var name ty) y) -/
theorem vfree_in_thm :
    ∀ (name : mlstring) (ty : type) (y : term), VFREE_IN (Var name ty) y ↔ vfree_in (Var name ty) y := by
  intro n ty y
  induction y <;> simp_all [VFREE_IN, vfree_in, ne_comm]

/- HOL4: Theorem variant_vsubst_thm (statement as stored):
   ⊢ variant [x] (Var name ty) = Var (VARIANT x (explode name) ty) ty -/
theorem variant_vsubst_thm (x : term) (name : mlstring) (ty : type) :
    variant [x] (Var name ty) = Var (VARIANT x (explode name) ty) ty := by
  apply Aux.PartA.primeVariant
  intro n
  simp [EXISTS, vfree_in_thm]

/- HOL4: Theorem VSUBST_thm (statement as stored):
   ⊢ (∀ilist x ty. VSUBST ilist (Var x ty) = REV_ASSOCD (Var x ty) ilist (Var x ty)) ∧
     (∀ilist x ty. VSUBST ilist (Const x ty) = Const x ty) ∧
     (∀ilist s t. VSUBST ilist (Comb s t) = Comb (VSUBST ilist s) (VSUBST ilist t)) ∧
     ∀ilist v t.
       VSUBST ilist (Abs v t) =
       (let
          ilist' = FILTER (λ(s',s). s ≠ v) ilist;
          t' = VSUBST ilist' t
        in
          if EXISTS (λ(s',s). VFREE_IN v s' ∧ VFREE_IN s t) ilist' then
            (let (x,ty) = dest_var v; z = variant [t'] (Var x ty); ilist'' = (z,v)::ilist' in Abs z (VSUBST ilist'' t))
          else Abs v t') -/
theorem VSUBST_thm :
    (∀ (ilist : List (term × term)) (x : mlstring) (ty : type),
      VSUBST ilist (Var x ty) = REV_ASSOCD (Var x ty) ilist (Var x ty)) ∧
    (∀ (ilist : List (term × term)) (x : mlstring) (ty : type), VSUBST ilist (Const x ty) = Const x ty) ∧
    (∀ (ilist : List (term × term)) (s t : term),
      VSUBST ilist (Comb s t) = Comb (VSUBST ilist s) (VSUBST ilist t)) ∧
    (∀ (ilist : List (term × term)) (v t : term),
      VSUBST ilist (Abs v t) =
        (let ilist' := FILTER (fun p : term × term => p.2 ≠ v) ilist
         let t' := VSUBST ilist' t
         if EXISTS (fun p : term × term => VFREE_IN v p.1 ∧ VFREE_IN p.2 t) ilist' then
           (let x := (dest_var v).1
            let ty := (dest_var v).2
            let z := variant [t'] (Var x ty)
            let ilist'' := (z, v) :: ilist'
            Abs z (VSUBST ilist'' t))
         else Abs v t')) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intros <;> simp only [VSUBST, variant_vsubst_thm]

/- HOL4: Theorem MEM_union:
   !xs ys x. MEM x (union xs ys) <=> MEM x xs \/ MEM x ys -/
theorem MEM_union {α : Type} :
    ∀ (xs ys : List α) (x : α), MEM x (holSyntaxExtra.union xs ys) ↔ MEM x xs ∨ MEM x ys := by
  intro xs ys x
  induction xs with
  | nil => simp [holSyntaxExtra.union, itlist, MEM]
  | cons a xs ih =>
    change MEM x (holSyntaxExtra.insert a (holSyntaxExtra.union xs ys)) ↔ _
    rw [holSyntaxExtra.insert]
    split <;> simp_all [MEM] <;> grind

/- HOL4: Theorem EXISTS_union:
   !xs ys. EXISTS P (union xs ys) <=> EXISTS P xs \/ EXISTS P ys -/
theorem EXISTS_union {α : Type} (P : α → Prop) :
    ∀ (xs ys : List α), EXISTS P (holSyntaxExtra.union xs ys) ↔ EXISTS P xs ∨ EXISTS P ys := by
  intro xs ys
  simp only [Aux.PartA.existsMem]
  constructor
  · rintro ⟨x,hx,hp⟩
    rcases (MEM_union ..).mp hx with h|h
    · exact Or.inl ⟨x,h,hp⟩
    · exact Or.inr ⟨x,h,hp⟩
  · rintro (⟨x,h,hp⟩|⟨x,h,hp⟩)
    · exact ⟨x,(MEM_union ..).mpr (.inl h),hp⟩
    · exact ⟨x,(MEM_union ..).mpr (.inr h),hp⟩

/- HOL4: Theorem MEM_frees_EQ:
   !a x. MEM x (frees a) = ?n ty. (x = Var n ty) /\ MEM (Var n ty) (frees a) -/
theorem MEM_frees_EQ :
    ∀ (a x : term), MEM x (frees a) ↔ ∃ n ty, x = Var n ty ∧ MEM (Var n ty) (frees a) := by
  intro a x
  constructor
  · induction a with
    | Var => simp [frees, MEM]
    | Const => simp [frees,MEM]
    | Comb s t ih ik =>
      intro hx
      rcases (MEM_union ..).mp hx with hs | ht
      · obtain ⟨n,ty,rfl,_⟩ := ih hs; exact ⟨n,ty,rfl,hx⟩
      · obtain ⟨n,ty,rfl,_⟩ := ik ht; exact ⟨n,ty,rfl,hx⟩
    | Abs v t _ ih =>
      intro hx
      obtain ⟨n,ty,rfl,_⟩ := ih ((Aux.PartA.filterMem ..).mp hx).1
      exact ⟨n,ty,rfl,hx⟩
  · rintro ⟨n,ty,rfl,h⟩; exact h

/- HOL4: Theorem variant_inst_thm (statement as stored):
   ⊢ welltyped a ⇒ variant (frees a) (Var name ty1) = Var (VARIANT a (explode name) ty1) ty1 -/
theorem variant_inst_thm (a : term) (name : mlstring) (ty1 : type) :
    welltyped a → variant (frees a) (Var name ty1) = Var (VARIANT a (explode name) ty1) ty1 := by
  intro hw
  apply Aux.PartA.primeVariant
  intro n
  have memVar (a : term) : MEM (Var n ty1) (frees a) ↔ VFREE_IN (Var n ty1) a := by
    induction a with
    | Var => simp [frees,MEM,VFREE_IN,eq_comm]
    | Const => simp [frees,MEM,VFREE_IN]
    | Comb s t ih ik => simp only [frees,MEM_union,VFREE_IN,ih,ik]
    | Abs v t _ ih => simp only [frees,subtract,Aux.PartA.filterMem,MEM,List.mem_singleton,VFREE_IN,← ih]; grind
  rw [Aux.PartA.existsMem,← memVar]
  constructor
  · rintro ⟨u,hu,h⟩
    obtain ⟨s,vt,rfl,_⟩ := (MEM_frees_EQ ..).mp hu
    change Var s vt = Var n ty1 at h
    exact h ▸ hu
  · exact fun h => ⟨_,h,rfl⟩

/- HOL4: Theorem INST_CORE_Abs_thm:
   ∀v t env tyin. welltyped (Abs v t) ⇒
   INST_CORE env tyin (Abs v t) =
   (let (x,ty) = dest_var v in
    let ty' = TYPE_SUBST tyin ty in
    let v' = Var x ty' in
    let env' = (v,v')::env in
    let tres = INST_CORE env' tyin t
    in
      if IS_RESULT tres then Result (Abs v' (RESULT tres))
      else
        (let w = CLASH tres
         in
           if w ≠ v' then tres
           else
             (let (x',_) =
               dest_var (variant (frees (RESULT (INST_CORE [] tyin t))) (Var x ty'))
              in
              let t' = VSUBST [(Var x' ty,Var x ty)] t in
              let env'' = (Var x' ty,Var x' ty')::env in
              let tres' = INST_CORE env'' tyin t'
              in
                if IS_RESULT tres' then
                  Result (Abs (Var x' ty') (RESULT tres'))
                else tres'))) -/
theorem INST_CORE_Abs_thm :
    ∀ (v t : term) (env : List (term × term)) (tyin : List (type × type)), welltyped (Abs v t) →
      INST_CORE env tyin (Abs v t) =
        (let x := (dest_var v).1
         let ty := (dest_var v).2
         let ty' := TYPE_SUBST tyin ty
         let v' := Var x ty'
         let env' := (v, v') :: env
         let tres := INST_CORE env' tyin t
         if IS_RESULT tres then Result (Abs v' (RESULT tres))
         else
           (let w := CLASH tres
            if w ≠ v' then tres
            else
              (let x' := (dest_var (variant (frees (RESULT (INST_CORE [] tyin t))) (Var x ty'))).1
               let t' := VSUBST [(Var x' ty, Var x ty)] t
               let env'' := (Var x' ty, Var x' ty') :: env
               let tres' := INST_CORE env'' tyin t'
               if IS_RESULT tres' then Result (Abs (Var x' ty') (RESULT tres')) else tres'))) := by
  intro v t e i hw
  have ht := (WELLTYPED_CLAUSES.2.2.2 v t).mp hw
  obtain ⟨n,ty,rfl,ht⟩ := ht
  have hi := INST_WELLTYPED t i ht
  rw [INST_CORE]
  have he := variant_inst_thm (INST i t) n (TYPE_SUBST i ty) hi
  unfold INST at he
  simp only [dest_var, he]

/- HOL4: Theorem proves_theory_ok:
   ∀thyh c. thyh |- c ⇒ theory_ok (FST thyh) -/
theorem proves_theory_ok :
    ∀ (thyh : holSyntax.thy × List term) (c : term), proves thyh c → theory_ok thyh.1 := by
  intro th c h
  induction h <;> assumption

/- HOL4: Theorem theory_ok_sig:
   ∀thy. theory_ok thy ⇒ is_std_sig (sigof thy) -/
theorem theory_ok_sig : ∀ (thy : holSyntax.thy), theory_ok thy → is_std_sig (sigof thy) := by
  exact fun _ h => h.2.2

/- HOL4: Theorem proves_term_ok:
   ∀thyh c. thyh |- c ⇒
      hypset_ok (SND thyh) ∧
      EVERY (λp. term_ok (sigof (FST thyh)) p ∧ p has_type Bool) (c::(SND thyh)) -/
theorem proves_term_ok :
    ∀ (thyh : holSyntax.thy × List term) (c : term), proves thyh c →
      hypset_ok thyh.2 ∧
      EVERY (fun p => term_ok (sigof thyh.1) p ∧ has_type p holSyntax.Bool) (c :: thyh.2) := by
  let good (th : holSyntax.thy) (p : term) := term_ok (sigof th) p ∧ has_type p holSyntax.Bool
  have eqGood {th : holSyntax.thy} (hs : is_std_sig (sigof th)) {p q : term}
      (hp : term_ok (sigof th) p) (hq : term_ok (sigof th) q) (he : typeof p = typeof q) :
      good th (p === q) := ⟨(term_ok_equation _ _ _ hs).mpr ⟨hp,hq,he.symm⟩,
        (EQUATION_HAS_TYPE_BOOL ..).mpr ⟨term_ok_welltyped _ _ hp,term_ok_welltyped _ _ hq,he⟩⟩
  have im {p q : term → Prop} {l : List term} {f : term → term}
      (hl : EVERY p l) (h : ∀ t, p t → q (f t)) : EVERY q (term_image f l) := by
    apply Aux.PartA.everyMem.mpr
    intro t ht
    obtain ⟨u,hu,rfl⟩ := MEM_term_image_imp _ _ _ ht
    exact h _ (Aux.PartA.everyMem.mp hl _ hu)
  intro tc c h
  change hypset_ok tc.2 ∧ EVERY (good tc.1) (c::tc.2)
  induction h with
  | ASSUME ht hb hk => exact ⟨hypset_ok_sing _,⟨hk,hb⟩,⟨hk,hb⟩,trivial⟩
  | REFL ht hk => exact ⟨hypset_ok_nil,eqGood ht.2.2 hk hk rfl,trivial⟩
  | axioms ht hm => exact ⟨hypset_ok_nil,ht.2.1 _ hm,trivial⟩
  | ABS hf ht hp ih =>
    have hs := (proves_theory_ok _ _ hp).2.2
    obtain ⟨hl,hr,he⟩ := (term_ok_equation _ _ _ hs).mp ih.2.1.1
    exact ⟨ih.1,eqGood hs ⟨_,_,rfl,ht,hl⟩ ⟨_,_,rfl,ht,hr⟩ (by simp [typeof,he]),ih.2.2⟩
  | @BETA th ty t x hth ht hok =>
    have hty := (WELLTYPED _).mp (term_ok_welltyped _ _ hok)
    have hv : term_ok (sigof th) (Var x ty) := ht
    have hab : term_ok (sigof th) (Abs (Var x ty) t) := ⟨_,_,rfl,ht,hok⟩
    exact ⟨hypset_ok_nil,eqGood hth.2.2 ⟨hab,hv,_,.comb (.abs hty) .var⟩ hok rfl,trivial⟩
  | DEDUCT_ANTISYM hp hq ih ik =>
    have hs := (proves_theory_ok _ _ hp).2.2
    have hh := eqGood hs ih.2.1.1 ik.2.1.1 ((WELLTYPED_LEMMA _ _ ih.2.1.2).trans (WELLTYPED_LEMMA _ _ ik.2.1.2).symm)
    exact ⟨hypset_ok_term_union _ _ ⟨hypset_ok_term_remove _ ih.1 _,hypset_ok_term_remove _ ik.1 _⟩,hh,
      EVERY_term_union _ _ _ ⟨EVERY_term_remove _ _ _ ih.2.2,EVERY_term_remove _ _ _ ik.2.2⟩⟩
  | EQ_MP hp hq ha ih ik =>
    have hs := (proves_theory_ok _ _ hp).2.2
    obtain ⟨hok,hqok,he⟩ := (term_ok_equation _ _ _ hs).mp ih.2.1.1
    have ht := ACONV_TYPE _ _ ha ⟨term_ok_welltyped _ _ hok,term_ok_welltyped _ _ ik.2.1.1⟩
    have hbool := he.trans (ht.trans (WELLTYPED_LEMMA _ _ ik.2.1.2))
    exact ⟨hypset_ok_term_union _ _ ⟨ih.1,ik.1⟩,⟨hqok,hbool ▸ (WELLTYPED _).mp (term_ok_welltyped _ _ hqok)⟩,
      EVERY_term_union _ _ _ ⟨ih.2.2,ik.2.2⟩⟩
  | @INST l th hy c hh hp ih =>
    have ok (t : term) (h : good th t) : good th (VSUBST l t) :=
      ⟨term_ok_VSUBST _ _ _ ⟨h.1,hh⟩, VSUBST_HAS_TYPE _ _ _ ⟨h.2,Aux.PartA.congrVarSub hh⟩⟩
    exact ⟨hypset_ok_term_image _ _ ih.1,ok _ ih.2.1,im ih.2.2 ok⟩
  | @INST_TYPE i th hy c ht hp ih =>
    have ok (t : term) (h : good th t) : good th (INST i t) :=
      ⟨term_ok_INST _ _ _ ⟨h.1,ht⟩,INST_HAS_TYPE _ _ _ _ ⟨h.2,(TYPE_SUBST_Bool i).symm⟩⟩
    exact ⟨hypset_ok_term_image _ _ ih.1,ok _ ih.2.1,im ih.2.2 ok⟩
  | @MK_COMB th h1 h2 a b c d hp hq hw ih ik =>
    have hs := (proves_theory_ok _ _ hp).2.2
    obtain ⟨ha,hb,he⟩ := (term_ok_equation _ _ _ hs).mp ih.2.1.1
    obtain ⟨hc,hd,hf⟩ := (term_ok_equation _ _ _ hs).mp ik.2.1.1
    obtain ⟨_,_,r,ht⟩ := (WELLTYPED_CLAUSES.2.2.1 ..).mp hw
    have hw' := (WELLTYPED_CLAUSES.2.2.1 b d).mpr
      ⟨term_ok_welltyped _ _ hb,term_ok_welltyped _ _ hd,r,by rw [he,hf,ht]⟩
    exact ⟨hypset_ok_term_union _ _ ⟨ih.1,ik.1⟩,eqGood hs ⟨ha,hc,hw⟩ ⟨hb,hd,hw'⟩
      (congrArg codomain he.symm),EVERY_term_union _ _ _ ⟨ih.2.2,ik.2.2⟩⟩

/- HOL4: Theorem deductAntisym_equation (statement as stored):
   ⊢ ∀c1 c2 h1 h2 thy.
       (thy,h1) |- c1 ∧ (thy,h2) |- c2 ⇒ (thy,term_union (term_remove c2 h1) (term_remove c1 h2)) |- c1 === c2 -/
theorem deductAntisym_equation :
    ∀ (c1 c2 : term) (h1 h2 : List term) (thy : holSyntax.thy),
      proves (thy, h1) c1 ∧ proves (thy, h2) c2 →
      proves (thy, term_union (term_remove c2 h1) (term_remove c1 h2)) (c1 === c2) := by
  exact fun _ _ _ _ _ h => .DEDUCT_ANTISYM h.1 h.2

/- HOL4: Theorem eqMp_equation (statement as stored):
   ⊢ ∀h1 h2 p p' q thy. (thy,h1) |- p === q ⇒ (thy,h2) |- p' ⇒ ACONV p p' ⇒ (thy,term_union h1 h2) |- q -/
theorem eqMp_equation :
    ∀ (h1 h2 : List term) (p p' q : term) (thy : holSyntax.thy),
      proves (thy, h1) (p === q) → proves (thy, h2) p' → ACONV p p' → proves (thy, term_union h1 h2) q := by
  exact fun _ _ _ _ _ _ => proves.EQ_MP

/- HOL4: Theorem refl_equation (statement as stored):
   ⊢ ∀t thy. theory_ok thy ∧ term_ok (sigof thy) t ⇒ (thy,[]) |- t === t -/
theorem refl_equation :
    ∀ (t : term) (thy : holSyntax.thy), theory_ok thy ∧ term_ok (sigof thy) t → proves (thy, []) (t === t) := by
  exact fun _ _ h => .REFL h.1 h.2

/- HOL4: Theorem appThm_equation (statement as stored):
   ⊢ ∀h1 h2 l1 l2 r1 r2 thy.
       (thy,h1) |- l1 === r1 ⇒
       (thy,h2) |- l2 === r2 ⇒
       welltyped (Comb l1 l2) ⇒
       (thy,term_union h1 h2) |- Comb l1 l2 === Comb r1 r2 -/
theorem appThm_equation :
    ∀ (h1 h2 : List term) (l1 l2 r1 r2 : term) (thy : holSyntax.thy),
      proves (thy, h1) (l1 === r1) → proves (thy, h2) (l2 === r2) → welltyped (Comb l1 l2) →
      proves (thy, term_union h1 h2) (Comb l1 l2 === Comb r1 r2) := by
  exact fun _ _ _ _ _ _ _ => proves.MK_COMB

/- HOL4: Theorem addAssum:
   ∀thy h c a. (thy,h) |- c ∧ term_ok (sigof thy) a ∧ (a has_type Bool) ⇒
      (thy,term_union [a] h) |- c -/
theorem addAssum :
    ∀ (thy : holSyntax.thy) (h : List term) (c a : term),
      proves (thy, h) c ∧ term_ok (sigof thy) a ∧ has_type a holSyntax.Bool →
      proves (thy, term_union [a] h) c := by
  rintro thy h c a ⟨hp,ha,hat⟩
  have ht := proves_theory_ok _ _ hp
  have hc := (proves_term_ok _ _ hp).2.1.1
  have hr := proves.REFL ht hc
  have has := proves.ASSUME ht hat ha
  have hcmp := proves.DEDUCT_ANTISYM has hr
  have hh := proves.EQ_MP hcmp has (ACONV_REFL a)
  have hr' : proves (thy,[a]) (c === c) := by
    have he : term_union (term_remove (c === c) [a]) [a] = [a] := by
      rw [term_remove]
      cases orda [] (c === c) a <;> simp [term_remove_nil,term_union_thm.1,term_union_idem]
    simpa only [term_remove_nil,term_union_thm.2.1,he] using hh
  exact proves.EQ_MP hr' hp (ACONV_REFL c)

/- HOL4: Theorem proves_concl_ACONV[local]:
  ∀thyh c c'. thyh |- c ∧ ACONV c c' ∧ welltyped c' ⇒ thyh |- c' -/
theorem proves_concl_ACONV :
    ∀ (thyh : holSyntax.thy × List term) (c c' : term),
      proves thyh c ∧ ACONV c c' ∧ welltyped c' → proves thyh c' := by
  rintro ⟨thy,h⟩ c c' ⟨hp,ha,hw⟩
  have hok := (proves_term_ok _ _ hp).2.1.1
  have hok' := term_ok_aconv _ _ _ ⟨ha,hok,hw⟩
  have eqp := proves.REFL (proves_theory_ok _ _ hp) hok'
  simpa [term_union_thm.1] using proves.EQ_MP eqp hp (ACONV_SYM _ _ ha)

/- HOL4: Theorem proves_ACONV_lemma[local]:
  ∀thy c h' h1 h.
    (thy,h1++h) |- c ∧
    hypset_ok (h1++h') ∧
    EVERY (λx. EXISTS (ACONV x) h') h ∧
    EVERY (λx. term_ok (sigof thy) x ∧ x has_type Bool) h'
    ⇒ (thy,h1++h') |- c -/
theorem proves_ACONV_lemma :
    ∀ (thy : holSyntax.thy) (c : term) (h' h1 h : List term),
      proves (thy, h1 ++ h) c ∧ hypset_ok (h1 ++ h') ∧
      EVERY (fun x => EXISTS (ACONV x) h') h ∧
      EVERY (fun x => term_ok (sigof thy) x ∧ has_type x holSyntax.Bool) h' →
      proves (thy, h1 ++ h') c := by
  intro thy c h' h1 h
  rintro ⟨hp,hs,hm,ht⟩
  let good (x : term) := term_ok (sigof thy) x ∧ has_type x holSyntax.Bool
  have step (l : List term) (p : proves (thy,l) c) (a : term) (ha : good a) :
      ∃ m, proves (thy,m) c ∧ ∀ x, MEM x m ↔ x = a ∨ MEM x l ∧ ¬ ACONV a x := by
    have hok := (proves_term_ok _ _ p).1
    have pa := proves.ASSUME (proves_theory_ok _ _ p) ha.2 ha.1
    have eqp := proves.DEDUCT_ANTISYM pa p
    have out := proves.EQ_MP eqp pa (ACONV_REFL a)
    refine ⟨_,out,?_⟩
    let q := term_remove c [a]
    let r := term_remove a l
    have hq (x) (hx : MEM x q) : x = a := List.mem_singleton.mp (MEM_term_remove_imp [a] c x hx).1
    have hr (x) : MEM x r ↔ MEM x l ∧ ¬ ACONV a x :=
      ⟨fun h => ⟨(MEM_term_remove_imp l a x h).1,(MEM_term_remove_imp l a x h).2 hok⟩,
       fun h => MEM_term_remove l a x ⟨h.1,h.2,hok⟩⟩
    have k1 (x) := Aux.PartA.mergeMembers q r (fun u hu v hv he => by
      obtain rfl := hq _ hu
      exact False.elim (((hr _).mp hv).2 ((ACONV_eq_orda ..).mpr he))) x
    have k2 (x) := Aux.PartA.mergeMembers (term_union q r) [a] (fun u hu v hv he => by
      obtain rfl := List.mem_singleton.mp hv
      rcases (k1 _).mp hu with hq'|hr'
      · exact hq _ hq'
      · exact False.elim (((hr _).mp hr').2 (ACONV_SYM _ _ ((ACONV_eq_orda ..).mpr he)))) x
    intro x
    change MEM x (term_union (term_union q r) [a]) ↔ _
    rw [k2,k1,hr]
    simp only [MEM,List.mem_singleton] at *
    grind
  have pack (target : List term) (hsort : hypset_ok target) (hg : EVERY good target) :
      ∃ l, proves (thy,l) c ∧ ∀ x, MEM x l ↔ MEM x target ∨ MEM x (h1++h) ∧ ∀ y ∈ target, ¬ ACONV y x := by
    induction target with
    | nil => exact ⟨_,hp,by simp [MEM]⟩
    | cons a t ih =>
      obtain ⟨l,pl,hl⟩ := ih ((hypset_ok_cons ..).mp hsort).2 hg.2
      obtain ⟨m,pm,hk⟩ := step _ pl a hg.1
      refine ⟨m,pm,fun x => ?_⟩
      rw [hk,hl]
      simp only [MEM,List.mem_cons,List.forall_mem_cons]
      constructor
      · grind
      · rintro (hx|hx)
        · rcases hx with rfl|hx
          · exact Or.inl rfl
          · by_cases he : ACONV a x
            · have hlt := Aux.PartA.everyMem.mp ((hypset_ok_cons ..).mp hsort).1 x hx
              exact False.elim (alpha_lt_not_refl a ((alpha_lt_trans_ACONV ..).2 ⟨hlt,ACONV_SYM _ _ he⟩))
            · exact Or.inr ⟨Or.inl hx,he⟩
        · grind
  have hgood : EVERY good (h1++h') := Aux.PartA.everyMem.mpr (fun x hx => (List.mem_append.mp hx).elim
    (fun h => Aux.PartA.everyMem.mp (proves_term_ok _ _ hp).2.2 x (List.mem_append_left _ h))
    (Aux.PartA.everyMem.mp ht x))
  obtain ⟨l,pl,hl⟩ := pack (h1++h') hs hgood
  suffices l = h1++h' by rwa [← this]
  apply (hypset_ok_eq l _ ⟨(proves_term_ok _ _ pl).1,hs⟩).mpr
  funext x; apply propext
  change MEM x l ↔ MEM x (h1++h')
  rw [hl]
  constructor
  · rintro (hx|⟨hx,hn⟩)
    · exact hx
    · rcases List.mem_append.mp hx with hx|hx
      · exact List.mem_append_left _ hx
      · obtain ⟨y,hy,ha⟩ := Aux.PartA.existsMem.mp (Aux.PartA.everyMem.mp hm x hx)
        exact False.elim (hn y (List.mem_append_right _ hy) (ACONV_SYM _ _ ha))
  · exact Or.inl

/- HOL4: Theorem proves_ACONV:
   ∀thy h' c' h c.
      (thy,h) |- c ∧ welltyped c' ∧ ACONV c c' ∧
      hypset_ok h' ∧
      EVERY (λx. EXISTS (ACONV x) h') h ∧
      EVERY (λx. term_ok (sigof thy) x ∧ x has_type Bool) h'
      ⇒ (thy,h') |- c' -/
theorem proves_ACONV :
    ∀ (thy : holSyntax.thy) (h' : List term) (c' : term) (h : List term) (c : term),
      proves (thy, h) c ∧ welltyped c' ∧ ACONV c c' ∧ hypset_ok h' ∧
      EVERY (fun x => EXISTS (ACONV x) h') h ∧
      EVERY (fun x => term_ok (sigof thy) x ∧ has_type x holSyntax.Bool) h' →
      proves (thy, h') c' := by
  rintro thy h' c' h c ⟨hp, hw, ha, hh, he, ht⟩
  apply proves_concl_ACONV _ c _ ⟨?_, ha, hw⟩
  exact proves_ACONV_lemma thy c h' [] h ⟨hp, hh, he, ht⟩

/- HOL4: Theorem sym_equation:
   ∀thyh p q. thyh |- p === q ⇒ thyh |- q === p -/
theorem sym_equation :
    ∀ (thyh : holSyntax.thy × List term) (p q : term), proves thyh (p === q) → proves thyh (q === p) := by
  rintro ⟨thy,h⟩ p q hpq
  have hth := proves_theory_ok _ _ hpq
  have hok := (term_ok_equation _ _ _ hth.2.2).mp (proves_term_ok _ _ hpq).2.1.1
  let ty := typeof p
  have hEq : term_ok (sigof thy) (holSyntax.Equal ty) := (Aux.PartA.okEqual hth.2.2 _).mpr (term_ok_type_ok _ _ ⟨hth.2.2,hok.1⟩)
  have hEqTy : has_type (holSyntax.Equal ty) (Fun ty (Fun ty holSyntax.Bool)) := .const
  have hpt := (WELLTYPED p).mp (term_ok_welltyped _ _ hok.1)
  have hft : has_type (Comb (holSyntax.Equal ty) p) (Fun ty holSyntax.Bool) := .comb hEqTy hpt
  have h1 := proves.MK_COMB (proves.REFL hth hEq) hpq ⟨_,hft⟩
  have h2 := proves.MK_COMB h1 (proves.REFL hth hok.1) ⟨_,has_type.comb hft hpt⟩
  have h3 := proves.EQ_MP h2 (proves.REFL hth hok.1) (ACONV_REFL _)
  simpa only [term_union_thm.1,term_union_thm.2.1,equation,hok.2.2,ty] using h3

/- HOL4: Theorem sym:
   ∀thyh p q ty.
      thyh |- Comb (Comb (Equal ty) p) q ⇒
      thyh |- Comb (Comb (Equal ty) q) p -/
theorem sym :
    ∀ (thyh : holSyntax.thy × List term) (p q : term) (ty : type),
      proves thyh (Comb (Comb (holSyntax.Equal ty) p) q) →
      proves thyh (Comb (Comb (holSyntax.Equal ty) q) p) := by
  rintro th p q ty h
  have ht := (proves_term_ok _ _ h).2.1.2
  cases ht with | comb hf hq =>
    cases hf with | comb he hp =>
      cases he
      have heq := sym_equation th p q (by simpa [equation,WELLTYPED_LEMMA _ _ hp] using h)
      simpa [equation,WELLTYPED_LEMMA _ _ hq] using heq

/- HOL4: Theorem trans_equation:
   ∀thy h1 h2 t1 t2a t2b t3.
      (thy,h2) |- t2b === t3 ⇒
      (thy,h1) |- t1 === t2a ⇒
      ACONV t2a t2b ⇒
      (thy,term_union h1 h2) |- t1 === t3 -/
theorem trans_equation :
    ∀ (thy : holSyntax.thy) (h1 h2 : List term) (t1 t2a t2b t3 : term),
      proves (thy, h2) (t2b === t3) → proves (thy, h1) (t1 === t2a) → ACONV t2a t2b →
      proves (thy, term_union h1 h2) (t1 === t3) := by
  intro thy h1 h2 a b c d hcd hab hbc
  have hth := proves_theory_ok _ _ hab
  have hok := (term_ok_equation _ _ _ hth.2.2).mp (proves_term_ok _ _ hab).2.1.1
  have hoc := (term_ok_equation _ _ _ hth.2.2).mp (proves_term_ok _ _ hcd).2.1.1
  have hbcTy := ACONV_TYPE _ _ hbc ⟨term_ok_welltyped _ _ hok.2.1,term_ok_welltyped _ _ hoc.1⟩
  let f := Comb (holSyntax.Equal (typeof a)) a
  have hft : has_type f (Fun (typeof a) holSyntax.Bool) := .comb .const ((WELLTYPED a).mp (term_ok_welltyped _ _ hok.1))
  have hfok : term_ok (sigof thy) f :=
    ⟨(Aux.PartA.okEqual hth.2.2 _).mpr (term_ok_type_ok _ _ ⟨hth.2.2,hok.1⟩),hok.1,_,hft⟩
  have hct : has_type c (typeof a) := (hbcTy.symm.trans hok.2.2) ▸ (WELLTYPED c).mp (term_ok_welltyped _ _ hoc.1)
  have hp := proves.MK_COMB (proves.REFL hth hfok) hcd ⟨_,has_type.comb hft hct⟩
  have hconv : ACONV (Comb f c) (a === b) := .comb (ACONV_REFL _) (ACONV_SYM _ _ hbc)
  have hresult := proves.EQ_MP hp hab hconv
  apply proves_ACONV thy _ _ _ _ ⟨hresult,?_,ACONV_REFL _,?_,?_,?_⟩
  · exact ⟨_,(proves_term_ok _ _ hresult).2.1.2⟩
  · exact hypset_ok_term_union _ _ ⟨(proves_term_ok _ _ hab).1,(proves_term_ok _ _ hcd).1⟩
  · rw [term_union_thm.1]
    apply Aux.PartA.everyMem.mpr
    intro x hx
    rcases MEM_term_union_imp _ _ _ hx with hx|hx
    · exact Aux.PartA.existsMem.mpr (MEM_term_union _ _ _ ⟨(proves_term_ok _ _ hab).1,(proves_term_ok _ _ hcd).1,.inr hx⟩)
    · exact Aux.PartA.existsMem.mpr (MEM_term_union _ _ _ ⟨(proves_term_ok _ _ hab).1,(proves_term_ok _ _ hcd).1,.inl hx⟩)
  · exact EVERY_term_union _ _ _ ⟨(proves_term_ok _ _ hab).2.2,(proves_term_ok _ _ hcd).2.2⟩

/- HOL4: Theorem trans:
   ∀thy h1 h2 t1 t2a t2b t3 ty.
      (thy,h2) |- Comb (Comb (Equal ty) t2b) t3 ⇒
      (thy,h1) |- Comb (Comb (Equal ty) t1) t2a ⇒
      ACONV t2a t2b ⇒
      (thy,term_union h1 h2) |- Comb (Comb (Equal ty) t1) t3 -/
theorem trans :
    ∀ (thy : holSyntax.thy) (h1 h2 : List term) (t1 t2a t2b t3 : term) (ty : type),
      proves (thy, h2) (Comb (Comb (holSyntax.Equal ty) t2b) t3) →
      proves (thy, h1) (Comb (Comb (holSyntax.Equal ty) t1) t2a) →
      ACONV t2a t2b →
      proves (thy, term_union h1 h2) (Comb (Comb (holSyntax.Equal ty) t1) t3) := by
  rintro thy h1 h2 a b c d ty hcd hab hac
  have hab' := (proves_term_ok _ _ hab).2.1.2
  have hcd' := (proves_term_ok _ _ hcd).2.1.2
  cases hab' with | comb hf hb =>
    cases hf with | comb he ha =>
      cases he
      cases hcd' with | comb hf hd =>
        cases hf with | comb he hc =>
          cases he
          simpa [equation,WELLTYPED_LEMMA _ _ ha] using trans_equation thy h1 h2 a b c d
            (by simpa [equation,WELLTYPED_LEMMA _ _ hc] using hcd)
            (by simpa [equation,WELLTYPED_LEMMA _ _ ha] using hab) hac

/- HOL4: Theorem proveHyp:
   ∀thy h1 c1 h2 c2. (thy,h1) |- c1 ∧ (thy,h2) |- c2 ⇒
      (thy,term_union h2 (term_remove c2 h1)) |- c1 -/
theorem proveHyp :
    ∀ (thy : holSyntax.thy) (h1 : List term) (c1 : term) (h2 : List term) (c2 : term),
      proves (thy, h1) c1 ∧ proves (thy, h2) c2 → proves (thy, term_union h2 (term_remove c2 h1)) c1 := by
  rintro thy h1 c1 h2 c2 ⟨h1p,h2p⟩
  have he := sym_equation _ _ _ (proves.DEDUCT_ANTISYM h1p h2p)
  have hp := proves.EQ_MP he h2p (ACONV_REFL _)
  have ht := (proves_term_ok _ _ h2p).1
  apply proves_ACONV thy _ c1 _ c1
  refine ⟨hp,?_,ACONV_REFL _,?_,?_,?_⟩
  · exact ⟨_,(proves_term_ok _ _ h1p).2.1.2⟩
  · exact hypset_ok_term_union _ _ ⟨ht,hypset_ok_term_remove _ (proves_term_ok _ _ h1p).1 _⟩
  · apply Aux.PartA.everyMem.mpr
    intro x hx
    rcases MEM_term_union_imp _ _ _ hx with hx|hx
    · rcases MEM_term_union_imp _ _ _ hx with hx|hx
      · obtain ⟨y,hy,ha⟩ := MEM_term_union _ _ x ⟨ht,hypset_ok_term_remove _ (proves_term_ok _ _ h1p).1 _,.inr hx⟩
        exact Aux.PartA.existsMem.mpr ⟨y,hy,ha⟩
      · have hm := (MEM_term_remove_imp _ _ _ hx).1
        exact Aux.PartA.existsMem.mpr ⟨x,MEM_term_union_first _ _ _ ⟨ht,hypset_ok_term_remove _ (proves_term_ok _ _ h1p).1 _,hm⟩,ACONV_REFL _⟩
    · exact Aux.PartA.existsMem.mpr ⟨x,MEM_term_union_first _ _ _ ⟨ht,hypset_ok_term_remove _ (proves_term_ok _ _ h1p).1 _,hx⟩,ACONV_REFL _⟩
  · exact EVERY_term_union _ _ _ ⟨(proves_term_ok _ _ h2p).2.2,EVERY_term_remove _ _ _ (proves_term_ok _ _ h1p).2.2⟩

/- HOL4: Theorem extends_trans:
   ∀c1 c2 c3. c1 extends c2 ∧ c2 extends c3 ⇒ c1 extends c3 -/
theorem extends_trans :
    ∀ (c1 c2 c3 : List update),
      holSyntax.«extends» c1 c2 ∧ holSyntax.«extends» c2 c3 → holSyntax.«extends» c1 c3 := by
  exact fun _ _ _ h => Aux.PartA.rtcAppend h.1 h.2

/- HOL4: Theorem updates_ALL_DISTINCT:
   ∀upd ctxt. upd updates ctxt ⇒
      (ALL_DISTINCT (MAP FST (type_list ctxt)) ⇒
       ALL_DISTINCT (MAP FST (type_list (upd::ctxt)))) ∧
      (ALL_DISTINCT (MAP FST (const_list ctxt)) ⇒
       ALL_DISTINCT (MAP FST (const_list (upd::ctxt)))) -/
theorem updates_ALL_DISTINCT :
    ∀ (upd : update) (ctxt : List update), updates upd ctxt →
      (ALL_DISTINCT (MAP Prod.fst (type_list ctxt)) → ALL_DISTINCT (MAP Prod.fst (type_list (upd :: ctxt)))) ∧
      (ALL_DISTINCT (MAP Prod.fst (const_list ctxt)) → ALL_DISTINCT (MAP Prod.fst (const_list (upd :: ctxt)))) := by
  intro u c h
  have hd := Aux.PartA.disjointKeys _ _ h
  have ha := Aux.PartA.distinctUpdate _ _ h
  constructor <;> intro hh <;> simp only [type_list, const_list, MAP,List.map_cons,FLAT,List.map_append]
  · exact Aux.PartA.disjointAppendDistinct _ _ ha.2 hh hd.1
  · exact Aux.PartA.disjointAppendDistinct _ _ ha.1 hh hd.2

/- HOL4: Theorem extends_ALL_DISTINCT:
   ∀ctxt1 ctxt2. ctxt2 extends ctxt1 ⇒
      (ALL_DISTINCT (MAP FST (type_list ctxt1)) ⇒
       ALL_DISTINCT (MAP FST (type_list ctxt2))) ∧
      (ALL_DISTINCT (MAP FST (const_list ctxt1)) ⇒
       ALL_DISTINCT (MAP FST (const_list ctxt2))) -/
theorem extends_ALL_DISTINCT :
    ∀ (ctxt1 ctxt2 : List update), holSyntax.«extends» ctxt2 ctxt1 →
      (ALL_DISTINCT (MAP Prod.fst (type_list ctxt1)) → ALL_DISTINCT (MAP Prod.fst (type_list ctxt2))) ∧
      (ALL_DISTINCT (MAP Prod.fst (const_list ctxt1)) → ALL_DISTINCT (MAP Prod.fst (const_list ctxt2))) := by
  intro a b h
  constructor
  · exact extends_ind _ (fun u ctx hu => (updates_ALL_DISTINCT u ctx hu.1).1 hu.2) _ _ h
  · exact extends_ind _ (fun u ctx hu => (updates_ALL_DISTINCT u ctx hu.1).2 hu.2) _ _ h

/- HOL4: Theorem init_ALL_DISTINCT:
   ALL_DISTINCT (MAP FST (const_list init_ctxt)) ∧
    ALL_DISTINCT (MAP FST (type_list init_ctxt)) -/
theorem init_ALL_DISTINCT :
    ALL_DISTINCT (MAP Prod.fst (const_list init_ctxt)) ∧ ALL_DISTINCT (MAP Prod.fst (type_list init_ctxt)) := by
  simp [init_ctxt, const_list, type_list, types_of_upd, consts_of_upd, FLAT, MAP, ALL_DISTINCT, mlit, HOL.lit] <;> decide

/- HOL4: Theorem updates_DISJOINT:
   ∀upd ctxt.
    upd updates ctxt ⇒
    DISJOINT (FDOM (alist_to_fmap (consts_of_upd upd))) (FDOM (tmsof ctxt)) ∧
    DISJOINT (FDOM (alist_to_fmap (types_of_upd upd))) (FDOM (tysof ctxt)) -/
theorem updates_DISJOINT :
    ∀ (upd : update) (ctxt : List update), updates upd ctxt →
      DISJOINT (FDOM (alist_to_fmap (consts_of_upd upd))) (FDOM (ctxt_tmsof ctxt)) ∧
      DISJOINT (FDOM (alist_to_fmap (types_of_upd upd))) (FDOM (ctxt_tysof ctxt)) := by
  exact Aux.PartA.disjointUpdate

/- HOL4: Theorem updates_upd_ALL_DISTINCT:
   ∀upd ctxt. upd updates ctxt ⇒
      ALL_DISTINCT (MAP FST (consts_of_upd upd)) ∧
      ALL_DISTINCT (MAP FST (types_of_upd upd)) -/
theorem updates_upd_ALL_DISTINCT :
    ∀ (upd : update) (ctxt : List update), updates upd ctxt →
      ALL_DISTINCT (MAP Prod.fst (consts_of_upd upd)) ∧ ALL_DISTINCT (MAP Prod.fst (types_of_upd upd)) := by
  exact Aux.PartA.distinctUpdate

/- HOL4: Theorem updates_upd_DISJOINT:
   ∀upd ctxt. upd updates ctxt ⇒
      DISJOINT (set (MAP FST (types_of_upd upd))) (set (MAP FST (type_list ctxt))) ∧
      DISJOINT (set (MAP FST (consts_of_upd upd))) (set (MAP FST (const_list ctxt))) -/
theorem updates_upd_DISJOINT :
    ∀ (upd : update) (ctxt : List update), updates upd ctxt →
      DISJOINT (LIST_TO_SET (MAP Prod.fst (types_of_upd upd))) (LIST_TO_SET (MAP Prod.fst (type_list ctxt))) ∧
      DISJOINT (LIST_TO_SET (MAP Prod.fst (consts_of_upd upd))) (LIST_TO_SET (MAP Prod.fst (const_list ctxt))) := by
  exact Aux.PartA.disjointKeys

/- HOL4: Theorem type_ok_extend:
   ∀t tyenv tyenv'.
    tyenv ⊑ tyenv' ∧
    type_ok tyenv t ⇒
    type_ok tyenv' t -/
theorem type_ok_extend :
    ∀ (t : type) (tyenv tyenv' : tysig), SUBMAP tyenv tyenv' ∧ type_ok tyenv t → type_ok tyenv' t := by
  intro t
  induction t using TYPE_SUBST.induct with
  | case1 => intros; simp [type_ok]
  | case2 c args ih =>
    rintro a b ⟨hm,ht⟩
    rw [type_ok] at *
    exact ⟨Aux.PartA.submapLookup hm ht.1, Aux.PartA.everyMem.mpr fun x hx => ih x hx a b ⟨hm,Aux.PartA.everyMem.mp ht.2 _ hx⟩⟩

/- HOL4: Theorem term_ok_extend:
   ∀t tyenv tmenv tyenv' tmenv'.
    tyenv ⊑ tyenv' ∧ tmenv ⊑ tmenv' ∧
    term_ok (tyenv,tmenv) t ⇒
    term_ok (tyenv',tmenv') t -/
theorem term_ok_extend :
    ∀ (t : term) (tyenv : tysig) (tmenv : tmsig) (tyenv' : tysig) (tmenv' : tmsig),
      SUBMAP tyenv tyenv' ∧ SUBMAP tmenv tmenv' ∧ term_ok (tyenv, tmenv) t → term_ok (tyenv', tmenv') t := by
  intro t
  induction t with
  | Var => rintro _ _ _ _ ⟨h,_,k⟩; exact type_ok_extend _ _ _ ⟨h,k⟩
  | Const =>
    rintro _ _ _ _ ⟨ht,hc,ty,h,hok,hi⟩
    exact ⟨ty,Aux.PartA.submapLookup hc h,type_ok_extend _ _ _ ⟨ht,hok⟩,hi⟩
  | Comb _ _ ih ik =>
    rintro _ _ _ _ ⟨ht,hc,h1,h2,hw⟩
    exact ⟨ih _ _ _ _ ⟨ht,hc,h1⟩,ik _ _ _ _ ⟨ht,hc,h2⟩,hw⟩
  | Abs _ _ _ ih =>
    rintro _ _ _ _ ⟨ht,hc,x,ty,rfl,hok,hb⟩
    exact ⟨x,ty,rfl,type_ok_extend _ _ _ ⟨ht,hok⟩,ih _ _ _ _ ⟨ht,hc,hb⟩⟩

/- HOL4: Theorem term_ok_updates:
   ∀upd ctxt. upd updates ctxt ⇒
      term_ok (sigof (thyof ctxt)) tm ⇒
      term_ok (sigof (thyof (upd::ctxt))) tm -/
theorem term_ok_updates (tm : term) :
    ∀ (upd : update) (ctxt : List update), updates upd ctxt →
      term_ok (sigof (thyof ctxt)) tm → term_ok (sigof (thyof (upd :: ctxt))) tm := by
  intro u ctx hu ht
  have h := Aux.PartA.updateSubmaps (updates_DISJOINT u ctx hu)
  exact term_ok_extend _ _ _ _ _ ⟨h.2,h.1,ht⟩

/- HOL4: Theorem is_std_sig_extend:
   ∀tyenv tmenv tyenv' tmenv'.
    is_std_sig (tyenv,tmenv) ∧ tyenv ⊑ tyenv' ∧ tmenv ⊑ tmenv' ⇒
    is_std_sig (tyenv',tmenv') -/
theorem is_std_sig_extend :
    ∀ (tyenv : tysig) (tmenv : tmsig) (tyenv' : tysig) (tmenv' : tmsig),
      is_std_sig (tyenv, tmenv) ∧ SUBMAP tyenv tyenv' ∧ SUBMAP tmenv tmenv' → is_std_sig (tyenv', tmenv') := by
  rintro ts cs ts' cs' ⟨⟨hf,hb,he⟩,ht,hc⟩
  exact ⟨Aux.PartA.submapLookup ht hf,Aux.PartA.submapLookup ht hb,Aux.PartA.submapLookup hc he⟩

/- HOL4: Theorem updates_theory_ok:
   ∀upd ctxt. upd updates ctxt ⇒ theory_ok (thyof ctxt) ⇒ theory_ok (thyof (upd::ctxt)) -/
theorem updates_theory_ok :
    ∀ (upd : update) (ctxt : List update), updates upd ctxt →
      theory_ok (thyof ctxt) → theory_ok (thyof (upd :: ctxt)) := by
  intro u c hu hth
  let s := ctxt_sigof (u::c)
  have maps := Aux.PartA.updateSubmaps (updates_DISJOINT _ _ hu)
  have hs : is_std_sig s := is_std_sig_extend _ _ _ _ ⟨hth.2.2,maps.2,maps.1⟩
  have liftTy (t) (h : type_ok (ctxt_tysof c) t) : type_ok s.1 t := type_ok_extend _ _ _ ⟨maps.2,h⟩
  have liftTm (t) (h : term_ok (ctxt_sigof c) t) : term_ok s t := term_ok_updates t _ _ hu h
  have newConst (n t) (hm : (n,t) ∈ consts_of_upd u) (ht : type_ok s.1 t) : term_ok s (Const n t) :=
    ⟨t,Aux.PartA.headLookup _ (const_list c) (updates_upd_ALL_DISTINCT _ _ hu).1 hm,ht,[],(TYPE_SUBST_NIL t).symm⟩
  have facts : (∀ n t, (n,t) ∈ consts_of_upd u → type_ok s.1 t) ∧
      (∀ p, p ∈ axioms_of_upd u → term_ok s p ∧ has_type p holSyntax.Bool) := by
    cases hu with
    | new_axiom hb ho =>
      exact ⟨by simp [consts_of_upd],by simpa [axioms_of_upd,axexts_of_upd,conexts_of_upd] using And.intro (liftTm _ ho) hb⟩
    | new_constant hn ht =>
      exact ⟨by simpa [consts_of_upd] using liftTy _ ht,by simp [axioms_of_upd,axexts_of_upd,conexts_of_upd]⟩
    | new_type => simp [consts_of_upd,axioms_of_upd,axexts_of_upd,conexts_of_upd]
    | @new_specification c eqs prop hp _ _ _ _ =>
      have hpr := (proves_term_ok _ _ hp).2
      have typ (n t) (h : (n,t) ∈ eqs) : type_ok s.1 (typeof t) := by
        have hq := Aux.PartA.everyMem.mp hpr.2 (equation (Var n (typeof t)) t)
          (List.mem_map_of_mem (f := fun p => equation (Var p.1 (typeof p.2)) p.2) h)
        exact liftTy _ (term_ok_type_ok _ _ ⟨hth.2.2,((term_ok_equation _ _ _ hth.2.2).mp hq.1).2.1⟩)
      constructor
      · intro n ty hm
        obtain ⟨⟨a,t⟩,ht,he⟩ := List.mem_map.mp hm
        cases he; exact typ a t ht
      · let il := MAP (fun p : mlstring × term => (Const p.1 (typeof p.2),Var p.1 (typeof p.2))) eqs
        have sub (v w) (hm : MEM (w,v) il) : ∃ x ty, v = Var x ty ∧ has_type w ty ∧ term_ok s w := by
          obtain ⟨⟨a,t⟩,ht,he⟩ := List.mem_map.mp hm
          cases he
          exact ⟨a,typeof t,rfl,.const,newConst _ _ (List.mem_map_of_mem (f := fun p => (p.1,typeof p.2)) ht) (typ a t ht)⟩
        intro p hm
        have he : p = VSUBST il prop := List.mem_singleton.mp hm
        subst p
        exact ⟨term_ok_VSUBST _ _ _ ⟨liftTm _ hpr.1.1,sub⟩,VSUBST_HAS_TYPE _ _ _ ⟨hpr.1.2,Aux.PartA.congrVarSub sub⟩⟩
    | @new_type_definition c pred wit name ab re hp _ _ _ _ _ =>
      let d := domain (typeof pred)
      let args := MAP Tyvar (MAP implode (STRING_SORT (MAP explode (tvars pred))))
      let a := Tyapp name args
      have hh := (proves_term_ok _ _ hp).2.1
      have hok : term_ok s pred := liftTm _ hh.1.1
      obtain ⟨dt,hpt,hwt⟩ : ∃ dt, has_type pred (Fun dt holSyntax.Bool) ∧ has_type wit dt := by
        cases hh.2 with | comb hp hw => exact ⟨_,hp,hw⟩
      have he : d = dt := by simp [d,WELLTYPED_LEMMA _ _ hpt,domain,Fun]
      have hd : type_ok s.1 d := he ▸ ((Aux.PartA.okFun hs.1 ..).mp (WELLTYPED_LEMMA _ _ hpt ▸ term_ok_type_ok _ _ ⟨hs,hok⟩)).1
      have ha : type_ok s.1 a := by
        have hlen := LENGTH_STRING_SORT _ ((Aux.PD_ALL_DISTINCT_MAP_inj explode (fun x y => (explode_11 x y).mp) _).mpr (tvars_ALL_DISTINCT pred))
        have hn : FLOOKUP s.1 name = some (LENGTH (tvars pred)) :=
          Aux.PartA.headLookup (types_of_upd (TypeDefn name pred ab re)) (type_list c) (by simp [types_of_upd,ALL_DISTINCT,MAP]) (by simp [types_of_upd])
        rw [show a = Tyapp name args from rfl,type_ok]
        constructor
        · exact hn.trans (congrArg some (by simpa [args,MAP,LENGTH] using hlen.symm))
        · apply Aux.PartA.everyMem.mpr
          intro t ht; obtain ⟨x,_,rfl⟩ := List.mem_map.mp ht; simp [type_ok]
      have hab := (Aux.PartA.okFun hs.1 d a).mpr ⟨hd,ha⟩
      have hre := (Aux.PartA.okFun hs.1 a d).mpr ⟨ha,hd⟩
      have abOk := newConst ab (Fun d a) List.mem_cons_self hab
      have reOk := newConst re (Fun a d) (List.mem_cons_of_mem _ List.mem_cons_self) hre
      have comb {f x b r} (hf : term_ok s f ∧ has_type f (Fun b r)) (hx : term_ok s x ∧ has_type x b) :
          term_ok s (Comb f x) ∧ has_type (Comb f x) r := ⟨⟨hf.1,hx.1,_,.comb hf.2 hx.2⟩,.comb hf.2 hx.2⟩
      have eqn {x y b} (hx : term_ok s x ∧ has_type x b) (hy : term_ok s y ∧ has_type y b) :
          term_ok s (equation x y) ∧ has_type (equation x y) holSyntax.Bool := by
        have he := (WELLTYPED_LEMMA _ _ hx.2).trans (WELLTYPED_LEMMA _ _ hy.2).symm
        exact ⟨(term_ok_equation _ _ _ hs).mpr ⟨hx.1,hy.1,he.symm⟩,(EQUATION_HAS_TYPE_BOOL ..).mpr ⟨⟨_,hx.2⟩,⟨_,hy.2⟩,he⟩⟩
      have va : term_ok s (Var (mlit "a") a) ∧ has_type (Var (mlit "a") a) a := ⟨ha,.var⟩
      have vr : term_ok s (Var (mlit "r") d) ∧ has_type (Var (mlit "r") d) d := ⟨hd,.var⟩
      constructor
      · intro n t hm
        rcases List.mem_cons.mp hm with h|h
        · cases h; exact hab
        · cases List.mem_singleton.mp h; exact hre
      · intro p hm
        rcases List.mem_cons.mp hm with h|h
        · subst p; exact eqn (comb ⟨abOk,.const⟩ (comb ⟨reOk,.const⟩ va)) va
        · cases List.mem_singleton.mp h
          exact eqn (comb ⟨hok,he.symm ▸ hpt⟩ vr) (eqn (comb ⟨reOk,.const⟩ (comb ⟨abOk,.const⟩ vr)) vr)
  refine ⟨?_,?_,hs⟩
  · intro t ht
    rcases Aux.PartA.rangeHead (consts_of_upd u) (const_list c) t ht with ⟨n,hn⟩|h
    · exact facts.1 n t hn
    · exact liftTy _ (hth.1 _ h)
  · intro p hp
    rcases List.mem_append.mp (show p ∈ axioms_of_upd u ++ axiom_list c from hp) with h|h
    · exact facts.2 p h
    · obtain ⟨hok,hb⟩ := hth.2.1 p h
      exact ⟨liftTm _ hok,hb⟩

/- HOL4: Theorem extends_theory_ok:
   ∀ctxt1 ctxt2. ctxt2 extends ctxt1 ⇒ theory_ok (thyof ctxt1) ⇒ theory_ok (thyof ctxt2) -/
theorem extends_theory_ok :
    ∀ (ctxt1 ctxt2 : List update), holSyntax.«extends» ctxt2 ctxt1 →
      theory_ok (thyof ctxt1) → theory_ok (thyof ctxt2) := by
  apply extends_ind
  exact fun u ctx h => updates_theory_ok u ctx h.1 h.2

/- HOL4: Theorem init_theory_ok:
   theory_ok (thyof init_ctxt) -/
theorem init_theory_ok : theory_ok (thyof init_ctxt) := by
  have hfb : mlit "fun" ≠ mlit "bool" := by intro he; have h := congrArg strlen he; change 3 = 4 at h; contradiction
  have hs : is_std_sig (ctxt_sigof init_ctxt) := by
    simp [is_std_sig,init_ctxt,ctxt_sigof,ctxt_tysof,ctxt_tmsof,type_list,const_list,
      MAP,FLAT,types_of_upd,consts_of_upd,alist_to_fmap,FLOOKUP,FUPDATE,FEMPTY,hfb,Ne.symm hfb]
  refine ⟨?_,?_,hs⟩
  · rintro ty ⟨x,hx,he⟩
    let aty := Tyvar (mlit "A")
    let et := Fun aty (Fun aty holSyntax.Bool)
    change ((alist_to_fmap [(mlit "=", et)]).look x).isSome = true at hx
    change FAPPLY (alist_to_fmap [(mlit "=", et)]) x = ty at he
    by_cases hh : x = mlit "="
    · subst x
      have hty : et = ty := by simpa [FAPPLY,alist_to_fmap,FUPDATE,FEMPTY] using he
      rw [← hty]
      apply (Aux.PartA.okFun hs.1 ..).mpr
      refine ⟨by simp [aty,type_ok], (Aux.PartA.okFun hs.1 ..).mpr ⟨by simp [aty,type_ok],?_⟩⟩
      exact (term_ok_clauses _ default default default default default default default default hs).2.2.1.mpr trivial
    · simp [alist_to_fmap,FUPDATE,FEMPTY,hh] at hx
  · intro p hp
    change MEM p (axiom_list init_ctxt) at hp
    simp [axiom_list,init_ctxt,axioms_of_upd,axexts_of_upd,conexts_of_upd,MEM,FLAT,MAP] at hp

/- HOL4: Theorem is_std_sig_extends:
   ∀ctxt1 ctxt2. ctxt2 extends ctxt1 ⇒ is_std_sig (sigof ctxt1) ⇒ is_std_sig (sigof ctxt2) -/
theorem is_std_sig_extends :
    ∀ (ctxt1 ctxt2 : List update), holSyntax.«extends» ctxt2 ctxt1 →
      is_std_sig (ctxt_sigof ctxt1) → is_std_sig (ctxt_sigof ctxt2) := by
  apply extends_ind
  intro u ctx h
  have hm := Aux.PartA.updateSubmaps (updates_DISJOINT u ctx h.1)
  exact is_std_sig_extend _ _ _ _ ⟨h.2,hm.2,hm.1⟩

/- HOL4: Theorem ConstDef_updates:
   ∀name tm ctxt.
    theory_ok (thyof ctxt) ∧
    term_ok (sigof ctxt) tm ∧
    name ∉ FDOM (tmsof ctxt) ∧
    CLOSED tm ∧
    set (tvars tm) ⊆ set (tyvars (typeof tm))
    ⇒ ConstDef name tm updates ctxt -/
theorem ConstDef_updates :
    ∀ (name : mlstring) (tm : term) (ctxt : List update),
      theory_ok (thyof ctxt) ∧ term_ok (ctxt_sigof ctxt) tm ∧ name ∉ FDOM (ctxt_tmsof ctxt) ∧
      CLOSED tm ∧ SUBSET (LIST_TO_SET (tvars tm)) (LIST_TO_SET (tyvars (typeof tm))) →
      updates (ConstDef name tm) ctxt := by
  rintro n t ctx ⟨ht,hok,hn,hc,hv⟩
  let eqn := equation (Var n (typeof t)) t
  have heq : has_type eqn holSyntax.Bool := (EQUATION_HAS_TYPE_BOOL ..).mpr
    ⟨⟨_,.var⟩,term_ok_welltyped _ _ hok,rfl⟩
  have hvok : term_ok (ctxt_sigof ctx) (Var n (typeof t)) := term_ok_type_ok _ t ⟨ht.2.2,hok⟩
  apply updates.new_specification
  · exact .ASSUME ht heq ((term_ok_equation _ _ _ ht.2.2).mpr ⟨hvok,hok,rfl⟩)
  · exact ⟨⟨hc,hv⟩,trivial⟩
  · intro x ty h
    rcases (vfree_in_equation ..).mp h with h|h|h
    · cases h
    · exact List.mem_singleton.mpr (by cases h; rfl)
    · exact False.elim (hc _ _ h)
  · intro x h; exact (List.mem_singleton.mp h) ▸ hn
  · exact ⟨by simp,trivial⟩

/- HOL4: Theorem FLOOKUP_tmsof_updates:
   ∀upd ctxt. upd updates ctxt ⇒
    FLOOKUP (tmsof (thyof ctxt)) name = SOME ty ⇒
    FLOOKUP (tmsof (thyof (upd::ctxt))) name = SOME ty -/
theorem FLOOKUP_tmsof_updates (name : mlstring) (ty : type) :
    ∀ (upd : update) (ctxt : List update), updates upd ctxt →
      FLOOKUP (thy_tmsof (thyof ctxt)) name = some ty →
      FLOOKUP (thy_tmsof (thyof (upd :: ctxt))) name = some ty := by
  exact fun u c h => Aux.PartA.submapLookup (Aux.PartA.updateSubmaps (updates_DISJOINT u c h)).1

/- HOL4: Theorem FLOOKUP_tysof_updates:
   ∀upd ctxt. upd updates ctxt ⇒
    FLOOKUP (tysof (thyof ctxt)) name = SOME a ⇒
    FLOOKUP (tysof (thyof (upd::ctxt))) name = SOME a -/
theorem FLOOKUP_tysof_updates (name : mlstring) (a : Nat) :
    ∀ (upd : update) (ctxt : List update), updates upd ctxt →
      FLOOKUP (thy_tysof (thyof ctxt)) name = some a →
      FLOOKUP (thy_tysof (thyof (upd :: ctxt))) name = some a := by
  exact fun u c h => Aux.PartA.submapLookup (Aux.PartA.updateSubmaps (updates_DISJOINT u c h)).2

/- HOL4: Theorem FLOOKUP_tysof_extends:
   ∀ctxt2 ctxt1. ctxt1 extends ctxt2 ⇒
   (FLOOKUP (tysof (sigof ctxt2)) k = SOME v) ⇒
   (FLOOKUP (tysof (sigof ctxt1)) k = SOME v) -/
theorem FLOOKUP_tysof_extends (k : mlstring) (v : Nat) :
    ∀ (ctxt2 ctxt1 : List update), holSyntax.«extends» ctxt1 ctxt2 →
      FLOOKUP (tysof (ctxt_sigof ctxt2)) k = some v → FLOOKUP (tysof (ctxt_sigof ctxt1)) k = some v := by
  intro a b h
  exact extends_ind _ (fun u ctx hu => FLOOKUP_tysof_updates k v u ctx hu.1 hu.2) a b h

/- HOL4: Theorem FLOOKUP_tmsof_extends:
   ∀ctxt2 ctxt1. ctxt1 extends ctxt2 ⇒
   (FLOOKUP (tmsof (sigof ctxt2)) k = SOME v) ⇒
   (FLOOKUP (tmsof (sigof ctxt1)) k = SOME v) -/
theorem FLOOKUP_tmsof_extends (k : mlstring) (v : type) :
    ∀ (ctxt2 ctxt1 : List update), holSyntax.«extends» ctxt1 ctxt2 →
      FLOOKUP (tmsof (ctxt_sigof ctxt2)) k = some v → FLOOKUP (tmsof (ctxt_sigof ctxt1)) k = some v := by
  intro a b h
  exact extends_ind _ (fun u ctx hu => FLOOKUP_tmsof_updates k v u ctx hu.1 hu.2) a b h

/- HOL4: Theorem extends_sub:
   ∀ctxt2 ctxt1. ctxt2 extends ctxt1 ⇒
      tmsof ctxt1 ⊑ tmsof ctxt2 ∧
      tysof ctxt1 ⊑ tysof ctxt2 ∧
      axsof ctxt1 ⊆ axsof ctxt2 -/
theorem extends_sub :
    ∀ (ctxt2 ctxt1 : List update), holSyntax.«extends» ctxt2 ctxt1 →
      SUBMAP (ctxt_tmsof ctxt1) (ctxt_tmsof ctxt2) ∧ SUBMAP (ctxt_tysof ctxt1) (ctxt_tysof ctxt2) ∧
      SUBSET (ctxt_axsof ctxt1) (ctxt_axsof ctxt2) := by
  intro b a h
  induction h with
  | refl => exact ⟨fun _ h => ⟨h,rfl⟩,fun _ h => ⟨h,rfl⟩, fun _ h => h⟩
  | step _ _ _ hu _ ih =>
    obtain ⟨u,rfl,hu⟩ := hu
    have hm := Aux.PartA.updateSubmaps (updates_DISJOINT _ _ hu)
    exact ⟨Aux.PartA.submapTrans ih.1 hm.1, Aux.PartA.submapTrans ih.2.1 hm.2, fun x hx =>
      List.mem_append_right _ (ih.2.2 x hx)⟩

/- HOL4: Theorem update_extension[local]:
  !lhs tm.
      lhs |- tm
      ⇒
      !ctxt tms upd.
        lhs = (thyof ctxt,tms) ∧
        upd updates ctxt
        ⇒
        (thyof (upd::ctxt),tms) |- tm -/
theorem update_extension :
    ∀ (lhs : holSyntax.thy × List term) (tm : term), proves lhs tm →
      ∀ (ctxt : List update) (tms : List term) (upd : update),
        lhs = (thyof ctxt, tms) ∧ updates upd ctxt → proves (thyof (upd :: ctxt), tms) tm := by
  intro lhs tm hp
  induction hp with
  | ABS hf ht hp ih =>
    rintro ctx hs u ⟨he,hu⟩; cases he
    exact .ABS hf (type_ok_extend _ _ _ ⟨(Aux.PartA.updateSubmaps (updates_DISJOINT _ _ hu)).2,ht⟩) (ih _ _ _ ⟨rfl,hu⟩)
  | ASSUME hth ht hok =>
    rintro ctx hs u ⟨he,hu⟩; cases he
    exact .ASSUME (updates_theory_ok _ _ hu hth) ht (term_ok_updates _ _ _ hu hok)
  | BETA hth ht hok =>
    rintro ctx hs u ⟨he,hu⟩; cases he
    exact .BETA (updates_theory_ok _ _ hu hth) (type_ok_extend _ _ _ ⟨(Aux.PartA.updateSubmaps (updates_DISJOINT _ _ hu)).2,ht⟩) (term_ok_updates _ _ _ hu hok)
  | DEDUCT_ANTISYM _ _ ih ik =>
    rintro ctx hs u ⟨he,hu⟩; cases he
    exact .DEDUCT_ANTISYM (ih _ _ _ ⟨rfl,hu⟩) (ik _ _ _ ⟨rfl,hu⟩)
  | EQ_MP _ _ ha ih ik =>
    rintro ctx hs u ⟨he,hu⟩; cases he
    exact .EQ_MP (ih _ _ _ ⟨rfl,hu⟩) (ik _ _ _ ⟨rfl,hu⟩) ha
  | INST hh _ ih =>
    rintro ctx hs u ⟨he,hu⟩; cases he
    refine .INST (fun s v hm => ?_) (ih _ _ _ ⟨rfl,hu⟩)
    obtain ⟨x,ty,h,ht,hk⟩ := hh s v hm
    exact ⟨x,ty,h,ht,term_ok_updates _ _ _ hu hk⟩
  | INST_TYPE ht _ ih =>
    rintro ctx hs u ⟨he,hu⟩; cases he
    refine .INST_TYPE (Aux.PartA.everyMem.mpr fun t hm => ?_) (ih _ _ _ ⟨rfl,hu⟩)
    exact type_ok_extend _ _ _ ⟨(Aux.PartA.updateSubmaps (updates_DISJOINT _ _ hu)).2,Aux.PartA.everyMem.mp ht _ hm⟩
  | MK_COMB _ _ _ ih ik =>
    rintro ctx hs u ⟨he,hu⟩; cases he
    exact .MK_COMB (ih _ _ _ ⟨rfl,hu⟩) (ik _ _ _ ⟨rfl,hu⟩) (by assumption)
  | REFL hth hok =>
    rintro ctx hs u ⟨he,hu⟩; cases he
    exact .REFL (updates_theory_ok _ _ hu hth) (term_ok_updates _ _ _ hu hok)
  | axioms hth hm =>
    rintro ctx hs u ⟨he,hu⟩; cases he
    exact .axioms (updates_theory_ok _ _ hu hth) (List.mem_append_right _ hm)

/- HOL4: Theorem updates_proves:
   ∀upd ctxt.  upd updates ctxt ⇒
    ∀h c.
    (thyof ctxt,h) |- c ⇒
    (thyof (upd::ctxt),h) |- c -/
theorem updates_proves :
    ∀ (upd : update) (ctxt : List update), updates upd ctxt →
      ∀ (h : List term) (c : term), proves (thyof ctxt, h) c → proves (thyof (upd :: ctxt), h) c := by
  exact fun u ctx hu h c hp => update_extension _ _ hp ctx h u ⟨rfl,hu⟩

/- HOL4: Theorem extends_proves:
   !c2 c1.
     c2 extends c1
     ==>
     !h c.
       (thyof c1,h) |- c ==> (thyof c2,h) |- c -/
theorem extends_proves :
    ∀ (c2 c1 : List update), holSyntax.«extends» c2 c1 →
      ∀ (h : List term) (c : term), proves (thyof c1, h) c → proves (thyof c2, h) c := by
  intro b a hab h c
  exact extends_ind (fun ctx => proves (thyof ctx,h) c) (fun u ctx hu => updates_proves u ctx hu.1 h c hu.2) a b hab

/- HOL4: Theorem type_ok_types_in:
   ∀sig. is_std_sig sig ⇒ ∀tm ty. term_ok sig tm ∧ ty ∈ types_in tm ⇒ type_ok (tysof sig) ty -/
theorem type_ok_types_in :
    ∀ (sig : sig), is_std_sig sig →
      ∀ (tm : term) (ty : type), term_ok sig tm ∧ ty ∈ types_in tm → type_ok (tysof sig) ty := by
  intro sig hs tm
  induction tm with
  | Var => rintro ty ⟨h,(rfl|hf)⟩; exact h; contradiction
  | Const => rintro ty ⟨h,(rfl|hf)⟩; exact (Exists.choose_spec h).2.1; contradiction
  | Comb _ _ ih ik =>
    rintro ty ⟨h,hm|hm⟩
    · exact ih ty ⟨h.1,hm⟩
    · exact ik ty ⟨h.2.1,hm⟩
  | Abs v t ih ik =>
    rintro ty ⟨⟨x,vt,rfl,hv,ht⟩,hm|hm⟩
    · exact ih ty ⟨hv,hm⟩
    · exact ik ty ⟨ht,hm⟩

/- HOL4: Theorem VFREE_IN_types_in:
   ∀t2 t1. VFREE_IN t1 t2 ⇒ typeof t1 ∈ types_in t2 -/
theorem VFREE_IN_types_in : ∀ (t2 t1 : term), VFREE_IN t1 t2 → typeof t1 ∈ types_in t2 := by
  intro t a
  induction t with
  | Var => rintro h; cases h; exact Or.inl rfl
  | Const => rintro h; cases h; exact Or.inl rfl
  | Comb _ _ ih ik => rintro (h|h); exact Or.inl (ih h); exact Or.inr (ik h)
  | Abs _ _ _ ih => exact fun h => Or.inr (ih h.2)

/- HOL4: Theorem Var_subterm_types_in[local]:
  ∀t x ty. Var x ty subterm t ⇒ ty ∈ types_in t -/
theorem Var_subterm_types_in :
    ∀ (t : term) (x : mlstring) (ty : type), subterm (Var x ty) t → ty ∈ types_in t := by
  intro t x ty
  induction t with
  | Var => intro h; cases (subterm_Var ..).mp h; exact Or.inl rfl
  | Const => intro h; cases (subterm_Const ..).mp h
  | Comb _ _ ih ik =>
    intro h; rcases (subterm_Comb ..).mp h with h|h|h
    · cases h
    · exact Or.inl (ih h)
    · exact Or.inr (ik h)
  | Abs _ _ iv ib =>
    intro h; rcases (subterm_Abs ..).mp h with h|h|h
    · cases h
    · exact Or.inr (ib h)
    · exact Or.inl (iv h)

/- HOL4: Theorem Const_subterm_types_in[local]:
  ∀t x ty. Const x ty subterm t ⇒ ty ∈ types_in t -/
theorem Const_subterm_types_in :
    ∀ (t : term) (x : mlstring) (ty : type), subterm (Const x ty) t → ty ∈ types_in t := by
  intro t x ty
  induction t with
  | Var => intro h; cases (subterm_Var ..).mp h
  | Const => intro h; cases (subterm_Const ..).mp h; exact Or.inl rfl
  | Comb _ _ ih ik =>
    intro h; rcases (subterm_Comb ..).mp h with h|h|h
    · cases h
    · exact Or.inl (ih h)
    · exact Or.inr (ik h)
  | Abs _ _ iv ib =>
    intro h; rcases (subterm_Abs ..).mp h with h|h|h
    · cases h
    · exact Or.inr (ib h)
    · exact Or.inl (iv h)

/- HOL4: Theorem subterm_typeof_types_in:
   ∀t1 t2 name args. (Tyapp name args) subtype (typeof t1) ∧ t1 subterm t2 ∧ welltyped t2 ∧ name ≠ «fun» ⇒
      ∃ty2. Tyapp name args subtype ty2 ∧ ty2 ∈ types_in t2 -/
theorem subterm_typeof_types_in :
    ∀ (t1 t2 : term) (name : mlstring) (args : List type),
      subtype (Tyapp name args) (typeof t1) ∧ subterm t1 t2 ∧ welltyped t2 ∧ name ≠ mlit "fun" →
      ∃ ty2, subtype (Tyapp name args) ty2 ∧ ty2 ∈ types_in t2 := by
  rintro a b name args ⟨hsub,hab,hb,hn⟩
  have ha := subterm_welltyped _ _ ⟨hb,hab⟩
  suffices ∃ ty, subtype (Tyapp name args) ty ∧ ty ∈ types_in a by
    obtain ⟨ty,h,hm⟩ := this
    exact ⟨ty,h,Aux.PartA.originMono hab _ hm⟩
  clear hab hb
  induction a with
  | Var => exact ⟨_,hsub,Or.inl rfl⟩
  | Const => exact ⟨_,hsub,Or.inl rfl⟩
  | Comb s t ih ik =>
    obtain ⟨hs,ht,r,he⟩ := (WELLTYPED_CLAUSES.2.2.1 ..).mp ha
    have hh : subtype (typeof (Comb s t)) (typeof s) := by
      simp only [typeof,he,codomain]
      exact (subtype_Tyapp ..).mpr (.inr ⟨r,.refl _,by simp [MEM]⟩)
    obtain ⟨ty,h,hm⟩ := ih (Aux.PartA.rtcAppend hsub hh) hs
    exact ⟨ty,h,Or.inl hm⟩
  | Abs v t iv it =>
    obtain ⟨x,vt,rfl,ht⟩ := (WELLTYPED_CLAUSES.2.2.2 ..).mp ha
    rcases (subtype_Tyapp ..).mp hsub with he|⟨u,hu,hm⟩
    · exact False.elim (hn (type.Tyapp.inj he).1)
    · rcases List.mem_cons.mp hm with rfl|hm
      · exact ⟨_,hu,Or.inl (Or.inl rfl)⟩
      · obtain rfl := List.mem_singleton.mp hm
        obtain ⟨ty,h,hm⟩ := it hu ht
        exact ⟨ty,h,Or.inr hm⟩

/- HOL4: Theorem arities_match_length:
   ∀l1 l2. arities_match l1 l2 ⇒ (LENGTH l1 = LENGTH l2) -/
theorem arities_match_length :
    ∀ (l1 l2 : List type), arities_match l1 l2 → LENGTH l1 = LENGTH l2 := by
  intro l
  induction l with
  | nil => intro l h; cases l <;> simp_all [arities_match]
  | cons a l ih =>
    intro m h
    cases m with
    | nil => simp [arities_match] at h
    | cons b m =>
      cases a <;> cases b <;> simp only [arities_match] at h <;>
        simp only [LENGTH, List.length_cons, Nat.add_right_cancel_iff] <;>
        first | exact ih _ h | exact ih _ h.2

/- HOL4: Theorem arities_match_nil[simp]:
   (arities_match [] ls = (ls = [])) ∧
    (arities_match ls [] = (ls = [])) -/
theorem arities_match_nil (ls : List type) :
    (arities_match [] ls ↔ ls = []) ∧ (arities_match ls [] ↔ ls = []) := by
  cases ls <;> simp [arities_match]

/- HOL4: Theorem arities_match_Tyvar[simp]:
   arities_match (Tyvar v::ps) (ty::obs) = arities_match ps obs -/
theorem arities_match_Tyvar (v : mlstring) (ps : List type) (ty : type) (obs : List type) :
    arities_match (Tyvar v :: ps) (ty :: obs) ↔ arities_match ps obs := by
  cases ty <;> simp [arities_match]

/- HOL4: Theorem arities_match_append:
   ∀l1 l2 l3 l4.
    arities_match l1 l2 ∧ arities_match l3 l4 ⇒
    arities_match (l1++l3) (l2++l4) -/
theorem arities_match_append :
    ∀ (l1 l2 l3 l4 : List type),
      arities_match l1 l2 ∧ arities_match l3 l4 → arities_match (l1 ++ l3) (l2 ++ l4) := by
  intro l
  induction l with
  | nil => intro m l' m' h; cases m <;> simp_all [arities_match]
  | cons a l ih =>
    intro m l' m' h
    cases m with
    | nil => simp [arities_match] at h
    | cons b m =>
      cases a <;> cases b <;> simp only [List.cons_append, arities_match] at * <;> grind

/- HOL4: Theorem tymatch_SOME:
   ∀ps obs sids s' ids'.
     arities_match ps obs ∧
      DISJOINT (set (MAP SND (FST sids))) (set (MAP Tyvar (SND sids))) ∧
      (∀name. ¬MEM (Tyvar name,Tyvar name) (FST sids)) ∧
      ALL_DISTINCT (MAP SND (FST sids)) ∧
      (tymatch ps obs sids = SOME (s',ids')) ⇒
       ∃s1 ids1.
         (s' = s1++(FST sids)) ∧ (ids' = ids1++(SND sids)) ∧
         DISJOINT (set (MAP SND s')) (set (MAP Tyvar ids')) ∧
         (∀name. ¬MEM (Tyvar name,Tyvar name) s') ∧
         ALL_DISTINCT (MAP SND s') ∧
         (MAP (TYPE_SUBST s') ps = obs) -/
theorem tymatch_SOME :
    ∀ (ps obs : List type) (sids : List (type × type) × List mlstring)
      (s' : List (type × type)) (ids' : List mlstring),
      arities_match ps obs ∧
      DISJOINT (LIST_TO_SET (MAP Prod.snd sids.1)) (LIST_TO_SET (MAP Tyvar sids.2)) ∧
      (∀ name, ¬ MEM (Tyvar name, Tyvar name) sids.1) ∧
      ALL_DISTINCT (MAP Prod.snd sids.1) ∧
      tymatch ps obs sids = some (s', ids') →
      ∃ s1 ids1, s' = s1 ++ sids.1 ∧ ids' = ids1 ++ sids.2 ∧
        DISJOINT (LIST_TO_SET (MAP Prod.snd s')) (LIST_TO_SET (MAP Tyvar ids')) ∧
        (∀ name, ¬ MEM (Tyvar name, Tyvar name) s') ∧
        ALL_DISTINCT (MAP Prod.snd s') ∧
        MAP (TYPE_SUBST s') ps = obs := by
  intro ps obs sids
  induction ps,obs,sids using tymatch.induct with
  | case1 sids =>
    rintro s' ids' ⟨_,hd,hn,ha,he⟩
    rw [tymatch,Option.some.injEq] at he
    subst sids
    exact ⟨[],[],rfl,rfl,hd,hn,ha,rfl⟩
  | case2 l p hn => rintro _ _ ⟨h,_⟩; cases l <;> simp_all [arities_match]
  | case3 l p hn => rintro _ _ ⟨h,_⟩; cases l <;> simp_all [arities_match]
  | case4 name ps obs si s ids v hc ih =>
    rintro sf idf ⟨harm,hd,hn,ha,hres⟩
    have he : v = Tyvar name := by by_cases h : v = Tyvar name <;> simp_all
    have hni : name ∉ ids := by intro h; simp [he,h] at hc
    have hmiss : Tyvar name ∉ MAP Prod.snd s := by
      intro h
      have hh := Aux.PartA.lookupHere s (Tyvar name) (Tyvar name) h
      change (v,Tyvar name) ∈ s at hh
      exact hn name (he ▸ hh)
    have hrec : tymatch ps obs (s,name::ids) = some (sf,idf) := by
      rw [tymatch] at hres
      simpa only [show REV_ASSOCD (Tyvar name) si.1 (Tyvar name) = Tyvar name from he,if_pos rfl,
        show ¬MEM name si.2 from hni,if_false,he] using hres
    have hd' : DISJOINT (LIST_TO_SET (MAP Prod.snd s)) (LIST_TO_SET (MAP Tyvar (name::ids))) := by
      apply (Aux.PartA.disjointForall ..).mpr
      intro x hx hy
      rcases List.mem_cons.mp hy with rfl|hy
      · exact hmiss hx
      · exact (Aux.PartA.disjointForall ..).mp hd _ hx hy
    obtain ⟨sf1,ids1,hs,hi,hdf,hnf,haf,hmap⟩ := ih sf idf ⟨(arities_match_Tyvar ..).mp harm, hd',hn,ha,hrec⟩
    have hm : Tyvar name ∉ MAP Prod.snd sf := by
      intro h
      apply (Aux.PartA.disjointForall ..).mp hdf _ h
      exact List.mem_map_of_mem (hi ▸ List.mem_append_right _ (List.mem_cons_self ..))
    refine ⟨sf1,ids1++[name],hs,?_,hdf,hnf,haf,?_⟩
    · simpa [List.append_assoc] using hi
    · simp only [MAP,List.map_cons,TYPE_SUBST,Aux.PartA.lookupMissing _ _ _ hm,he,hmap]
  | case5 name ps ty obs si s ids v hc hne ih =>
    rintro sf idf ⟨harm,hd,hn,ha,hres⟩
    have he : v = Tyvar name := by by_cases h : v = Tyvar name <;> simp_all
    have hni : name ∉ ids := by intro h; simp [he,h] at hc
    have hmiss : v ∉ MAP Prod.snd s := by
      rw [he]; intro h
      have hh := Aux.PartA.lookupHere s (Tyvar name) (Tyvar name) h
      change (v,Tyvar name) ∈ s at hh
      exact hn name (he ▸ hh)
    have hrec : tymatch ps obs ((ty,v)::s,ids) = some (sf,idf) := by
      rw [tymatch] at hres
      change (match (if v = Tyvar name then (if MEM name ids then some v else none) else some v) with
        | none => if v = ty then _ else _
        | some ty1 => if ty1 = ty then _ else _) = _ at hres
      rw [if_pos he,if_neg hni] at hres
      simpa only [if_neg hne] using hres
    have hd' : DISJOINT (LIST_TO_SET (MAP Prod.snd ((ty,v)::s))) (LIST_TO_SET (MAP Tyvar ids)) := by
      apply (Aux.PartA.disjointForall ..).mpr
      rintro x hx hy
      rcases List.mem_cons.mp hx with rfl|hx
      · obtain ⟨y,hy,he'⟩ := List.mem_map.mp hy
        exact hni ((type.Tyvar.inj (he'.trans he)) ▸ hy)
      · exact (Aux.PartA.disjointForall ..).mp hd _ hx hy
    have hn' : ∀ a, ¬MEM (Tyvar a,Tyvar a) ((ty,v)::s) := by
      intro a hm
      rcases List.mem_cons.mp hm with hh|hm
      · exact hne ((Prod.mk.inj hh).2.symm.trans (Prod.mk.inj hh).1)
      · exact hn a hm
    obtain ⟨sf1,ids1,hs,hi,hdf,hnf,haf,hmap⟩ := ih sf idf ⟨(arities_match_Tyvar ..).mp harm,hd',hn',⟨hmiss,ha⟩,hrec⟩
    have hm : (ty,Tyvar name) ∈ sf := by rw [hs,← he]; exact List.mem_append_right _ (List.mem_cons_self ..)
    refine ⟨sf1++[(ty,v)],ids1,?_,hi,hdf,hnf,haf,?_⟩
    · simpa [List.append_assoc] using hs
    · simp only [MAP,List.map_cons,TYPE_SUBST,Aux.PartA.lookupUnique _ _ _ _ haf hm,hmap]
  | case6 name ps obs si s ids v u hc ih =>
    rintro sf idf ⟨harm,hd,hn,ha,hres⟩
    have hrec : tymatch ps obs si = some (sf,idf) := by
      rw [tymatch] at hres
      simp only [v,s,ids,dite_eq_ite] at hc
      rw [hc] at hres
      simpa using hres
    obtain ⟨sf1,ids1,hs,hi,hdf,hnf,haf,hmap⟩ := ih sf idf ⟨(arities_match_Tyvar ..).mp harm,hd,hn,ha,hrec⟩
    refine ⟨sf1,ids1,hs,hi,hdf,hnf,haf,?_⟩
    have he : v = u := by split at hc <;> (try split at hc) <;> simp_all
    simp only [MAP,List.map_cons,List.cons.injEq,TYPE_SUBST,hmap,and_true]
    by_cases hm : Tyvar name ∈ MAP Prod.snd s
    · apply Aux.PartA.lookupUnique _ _ _ _ haf
      rw [hs,← he]; exact List.mem_append_right _ (Aux.PartA.lookupHere _ _ _ hm)
    · have hv : v = Tyvar name := Aux.PartA.lookupMissing s _ _ hm
      have hid : name ∈ ids := by by_cases h : name ∈ ids <;> simp_all [MEM]
      have hf : Tyvar name ∉ MAP Prod.snd sf := by
        intro h; apply (Aux.PartA.disjointForall ..).mp hdf _ h
        apply List.mem_map_of_mem
        rw [hi]; exact List.mem_append_right _ hid
      rw [Aux.PartA.lookupMissing _ _ _ hf,← he,hv]
  | case7 name ps ty obs si s ids v u hc hn =>
    rintro _ _ ⟨_,_,_,_,h⟩
    rw [tymatch] at h
    simp only [v,s,ids,dite_eq_ite] at hc
    rw [hc] at h
    simp only [if_neg hn] at h
    contradiction
  | case8 a ps c b obs si ih =>
    rintro sf idf ⟨har,hd,hn,ha,hres⟩
    simp only [arities_match,forall_const] at har
    rw [tymatch,if_pos rfl] at hres
    obtain ⟨s1,i1,hs,hi,hdf,hnf,haf,hm⟩ := ih sf idf ⟨arities_match_append a b ps obs ⟨har.1,har.2⟩,hd,hn,ha,hres⟩
    have hlen := arities_match_length _ _ har.1
    rw [show MAP (TYPE_SUBST sf) (a++ps) = MAP (TYPE_SUBST sf) a ++ MAP (TYPE_SUBST sf) ps from List.map_append] at hm
    have h1 := congrArg (List.take a.length) hm
    have h2 := congrArg (List.drop a.length) hm
    have len : a.length = b.length := hlen
    simp [List.take_append, len] at h1
    simp [List.drop_append, len] at h2
    exact ⟨s1,i1,hs,hi,hdf,hnf,haf,by simp [MAP,TYPE_SUBST,h1,h2]⟩
  | case9 c a ps d b obs si hn =>
    rintro _ _ ⟨_,_,_,_,h⟩; rw [tymatch,if_neg hn] at h; contradiction
  | case10 xs ys si _ hx hy hv ha =>
    rintro _ _ ⟨_,_,_,_,h⟩
    cases xs with
    | nil => contradiction
    | cons a l =>
      cases ys with
      | nil => contradiction
      | cons b m =>
        cases a with
        | Tyvar => exact False.elim (hv _ _ _ _ rfl rfl)
        | Tyapp => cases b with
          | Tyvar => simp [tymatch] at h
          | Tyapp => exact False.elim (ha _ _ _ _ _ _ rfl rfl)

/- HOL4: Theorem type_ok_arities_match:
   ∀tys ty1 ty2.
    type_ok tys ty1 ∧ type_ok tys ty2 ⇒ arities_match [ty1] [ty2] -/
theorem type_ok_arities_match :
    ∀ (tys : tysig) (ty1 ty2 : type), type_ok tys ty1 ∧ type_ok tys ty2 → arities_match [ty1] [ty2] := by
  intro tys a
  suffices ∀ as bs : List type, EVERY (type_ok tys) as → EVERY (type_ok tys) bs →
      as.length = bs.length → arities_match as bs by
    intro b h
    exact this _ _ ⟨h.1,trivial⟩ ⟨h.2,trivial⟩ rfl
  intro as bs
  induction as,bs using arities_match.induct <;> intros <;> simp_all [arities_match,EVERY,LENGTH,type_ok] <;> grind

/- HOL4: Theorem match_type_SOME:
   ∀ty1 ty2 s. arities_match [ty1] [ty2] ⇒
    (match_type ty1 ty2 = SOME s) ⇒
    (TYPE_SUBST s ty1 = ty2) -/
theorem match_type_SOME :
    ∀ (ty1 ty2 : type) (s : List (type × type)), arities_match [ty1] [ty2] →
      match_type ty1 ty2 = some s → TYPE_SUBST s ty1 = ty2 := by
  intro a b s ha h
  unfold match_type at h
  cases he : tymatch [a] [b] ([],[]) with
  | none => simp [he,OPTION_MAP] at h
  | some p =>
    rcases p with ⟨s',ids⟩
    simp [he,OPTION_MAP] at h
    subst s'
    obtain ⟨_,_,_,_,_,_,_,hm⟩ := tymatch_SOME _ _ ([],[]) s ids ⟨ha,by apply (Aux.PartA.disjointForall ..).mpr; simp [LIST_TO_SET,MAP],by simp [MEM], trivial,he⟩
    simpa [MAP] using hm

end holSyntaxExtra

end
