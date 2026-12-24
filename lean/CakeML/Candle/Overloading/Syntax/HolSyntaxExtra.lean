import CakeML.Candle.Overloading.Syntax.HolSyntax
import Batteries.Data.List.Perm
import CakeML.Misc.Misc
import CakeML.Prelude.PredSetExtra
import CakeML.Prelude.CardinalSets
open Classical
set_option linter.unusedVariables false

noncomputable section

namespace overloading_holSyntaxExtra
open HOL mlstring holSyntaxLib overloading_holSyntax

/- HOL4: Definition type_size'_def:
  (type_size' (Tyvar a) = SUC 0)
  ∧ (type_size' (Tyapp a0 a1) = 1 + type1_size' a1)
  ∧ (type1_size' [] = 0)
  ∧ (type1_size' (a0::a1) = 1 + (type_size' a0 + type1_size' a1)) -/
mutual
def type_size' : type → Nat
  | Tyvar _ => 1
  | Tyapp _ ts => 1 + type1_size' ts
def type1_size' : List type → Nat
  | [] => 0
  | x :: xs => 1 + (type_size' x + type1_size' xs)
end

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

/- HOL4: (∀a0 a1. dbterm_size (dbVar a0 a1) = 1 + (mlstring_size a0 + type_size a1)) ∧
  (∀a0. dbterm_size (dbBound a0) = 1 + a0) ∧
  (∀a0 a1. dbterm_size (dbConst a0 a1) = 1 + (mlstring_size a0 + type_size a1)) ∧
  (∀a0 a1. dbterm_size (dbComb a0 a1) = 1 + (dbterm_size a0 + dbterm_size a1)) ∧
  ∀a0 a1. dbterm_size (dbAbs a0 a1) = 1 + (type_size a0 + dbterm_size a1) -/
def dbterm_size : dbterm_t → Nat
  | dbVar m t | dbConst m t => 1 + (mlstring_size m + type_size t)
  | dbBound n => 1 + n
  | dbComb l r => 1 + (dbterm_size l + dbterm_size r)
  | dbAbs t r => 1 + (type_size t + dbterm_size r)

/- HOL4: (∀a0 a1 f f0 f1 f2 f3. dbterm_CASE (dbVar a0 a1) f f0 f1 f2 f3 = f a0 a1) ∧
  (∀a0 f f0 f1 f2 f3. dbterm_CASE (dbBound a0) f f0 f1 f2 f3 = f0 a0) ∧
  (∀a0 a1 f f0 f1 f2 f3. dbterm_CASE (dbConst a0 a1) f f0 f1 f2 f3 = f1 a0 a1) ∧
  (∀a0 a1 f f0 f1 f2 f3. dbterm_CASE (dbComb a0 a1) f f0 f1 f2 f3 = f2 a0 a1) ∧
  ∀a0 a1 f f0 f1 f2 f3. dbterm_CASE (dbAbs a0 a1) f f0 f1 f2 f3 = f3 a0 a1 -/
def dbterm_CASE {α : Type} (x : dbterm_t) (v : mlstring → type → α) (b : Nat → α)
    (c : mlstring → type → α) (k : dbterm_t → dbterm_t → α) (a : type → dbterm_t → α) : α :=
  match x with
  | dbVar m t => v m t
  | dbBound n => b n
  | dbConst m t => c m t
  | dbComb l r => k l r
  | dbAbs t r => a t r

/- HOL4: overloading_holSyntaxExtra$dbterm_CONS -/
opaque dbterm_CONS : Sum (mlstring × type) (Sum Nat (Sum (mlstring × type)
    (Sum (dbterm_t × dbterm_t) (type × dbterm_t)))) → dbterm_t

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

/-! Measures for `variant`, `tymatch` and `arities_match`. -/
namespace Aux.Overloading
open HOL mlstring holSyntaxLib overloading_holSyntax overloading_holSyntaxExtra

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

end Aux.Overloading

/- HOL4: Definition variant_def:
  variant avoid v =
    if EXISTS (vfree_in v) avoid then
    case v of
       Var s ty => variant avoid (Var(s ^ «'») ty)
    | _ => v else v
   Lean termination measure: `Aux.Overloading.var_len_list avoid + 1 - Aux.Overloading.var_name_len v` (a variable that is
   free in some term of `avoid` has a name no longer than `Aux.Overloading.var_len_list avoid`). -/
def variant (avoid : List term) (v : term) : term :=
  if h : EXISTS (vfree_in v) avoid then
    match hv : v with
    | Var s ty => variant avoid (Var (strcat s (mlit "'")) ty)
    | Const _ _ => v
    | Comb _ _ => v
    | Abs _ _ => v
  else v
termination_by Aux.Overloading.var_len_list avoid + 1 - Aux.Overloading.var_name_len v
decreasing_by
  subst hv
  have h1 := Aux.Overloading.EXISTS_vfree_in_var_len avoid h
  simp only [Aux.Overloading.var_name_len, strlen_strcat, Aux.Overloading.strlen_mlit_prime]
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
def union {α : Type} (l1 l2 : List α) : List α := itlist overloading_holSyntaxExtra.insert l1 l2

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
  | Comb s t => overloading_holSyntaxExtra.union (frees s) (frees t)

/- HOL4: Overload ConstDef = ``λx t. ConstSpec F [(x,t)] (Var x (typeof t) === t)`` -/
abbrev ConstDef (x : mlstring) (t : term) : update := ConstSpec False [(x, t)] (equation (Var x (typeof t)) t)

abbrev Subst := List (type × type)
/- HOL4: Definition renaming_def:
  renaming = EVERY (λ(x,y). (?m n. (x = Tyvar m) /\ (y = Tyvar n))) -/
def «renaming» (s : Subst) := EVERY (fun p => ∃ m n, p.1 = Tyvar m ∧ p.2 = Tyvar n) s
/- HOL4: Definition non_triv_renaming_def:
  non_triv_renaming s = (renaming s /\ EVERY (λ(x,y). x <> y) s /\ ALL_DISTINCT (MAP SND s)) -/
def non_triv_renaming (s : Subst) :=
  «renaming» s ∧ EVERY (fun p => p.1 ≠ p.2) s ∧ ALL_DISTINCT (MAP Prod.snd s)
/- HOL4: Definition normalise_tyvars_subst_def:
  (normalise_tyvars_subst (Tyvar v) n n0 subst chr=
    let
      varname = λn. Tyvar (strlit(REPLICATE n chr))
    in if strlen v < n0 /\ ~MEM (Tyvar v) (MAP SND subst)
       then (SUC n, (varname n, Tyvar v)::subst)
       else (n, subst)
  )
  /\ (normalise_tyvars_subst (Tyapp v tys) n n0 subst chr =
    FOLDL (λ(n,subst) ty. normalise_tyvars_subst ty n n0 subst chr) (n, subst) tys) -/
def normalise_tyvars_subst : type → Nat → Nat → Subst → char → Nat × Subst
  | Tyvar v, n, k, s, c =>
    if strlen v < k ∧ Tyvar v ∉ MAP Prod.snd s then
      (n+1,(Tyvar (strlit (REPLICATE n c)), Tyvar v)::s)
    else (n,s)
  | Tyapp _ ts, n, k, s, c =>
    ts.attach.foldl (fun z t => normalise_tyvars_subst t.val z.1 k z.2 c) (n,s)
termination_by t _ _ _ _ => sizeOf t
decreasing_by
  have := List.sizeOf_lt_of_mem t.property
  simp only [type.Tyapp.sizeOf_spec]
  omega
/- HOL4: Definition normalise_tyvars_rec_def:
  normalise_tyvars_rec ty chr =
    (let n0 = SUC (MAX_LIST (MAP $strlen (tyvars ty))) in
    let subst = SND (normalise_tyvars_subst ty n0 n0 [] chr)
    in (TYPE_SUBST subst ty, subst)) -/
def normalise_tyvars_rec (t : type) (c : char) :=
  let k := MAX_LIST (MAP strlen (tyvars t)) + 1
  let s := (normalise_tyvars_subst t k k [] c).2
  (TYPE_SUBST s t,s)
/- HOL4: Definition tyvars_constr_def:
  tyvars_constr n0 (n,subst) = ( n >= n0
    /\ EVERY
    (λ(x,y). ?a b. Tyvar a = x /\ Tyvar b = y /\ strlen a <= n /\ strlen a >= n0 /\ strlen b < n0)
    subst) -/
def tyvars_constr (k : Nat) (z : Nat × Subst) :=
  k ≤ z.1 ∧ EVERY (fun p => ∃ a b, Tyvar a = p.1 ∧ Tyvar b = p.2 ∧ strlen a ≤ z.1 ∧
    k ≤ strlen a ∧ strlen b < k) z.2
/- HOL4: Definition clean_tysubst_def:
  (clean_tysubst [] = [])
  /\ (clean_tysubst ((_,Tyapp _ _)::l) = clean_tysubst l)
  /\ (clean_tysubst ((a:type,Tyvar b)::l) =
    if a = Tyvar b
    then FILTER (λ(y,x). x <> Tyvar b) (clean_tysubst l)
    else (a,Tyvar b)::FILTER (λ(y,x). x <> Tyvar b) (clean_tysubst l)) -/
def clean_tysubst : Subst → Subst
  | [] => []
  | (_,Tyapp ..)::l => clean_tysubst l
  | (a,Tyvar b)::l =>
    let r := FILTER (fun p => p.2 ≠ Tyvar b) (clean_tysubst l)
    if a = Tyvar b then r else (a,Tyvar b)::r
/- HOL4: Definition unifiable_def:
  unifiable ty1 ty2 = ?s. TYPE_SUBST s ty1 = TYPE_SUBST s ty2 -/
def unifiable (a b : type) := ∃ s, TYPE_SUBST s a = TYPE_SUBST s b
/- HOL4: Definition unify_types_measure:
  unify_types_measure = λ((tytups:(type,type)alist),(sigma:(type,type)alist)).
    let
      dist_tyvar = CARD (BIGUNION (set (MAP (UNCURRY $UNION) (MAP (W $## (set o $tyvars)) tytups))))
;
      acc_type_size = SUM (MAP ((UNCURRY $+) o (W $## $type_size')) tytups);
      num_shape = LENGTH (FILTER (λx. case x of (Tyapp _ _, Tyvar _) => T | _ => F) tytups)
    in (dist_tyvar, acc_type_size, num_shape) -/
def unify_types_measure (z : Subst × Subst) : Nat × Nat × Nat :=
  (CARD (BIGUNION (LIST_TO_SET (z.1.map fun (x,y) =>
    UNION (LIST_TO_SET (tyvars x)) (LIST_TO_SET (tyvars y))))),
   (z.1.map fun (x,y) => type_size' x + type_size' y).sum,
   (FILTER (fun | (Tyapp .., Tyvar _) => True | _ => False) z.1).length)

namespace Aux
/- For termination, count each pending variable once. Decomposition and
   orientation cannot add variables. Elimination removes the chosen name. -/
def pending (l : Subst) :=
  LIST_UNION (l.flatMap fun p => tyvars p.1 ++ tyvars p.2) []

theorem mem_union {a : mlstring} {xs ys : List mlstring} :
    a ∈ LIST_UNION xs ys ↔ a ∈ xs ∨ a ∈ ys :=
  Iff.of_eq (congrFun (MEM_LIST_UNION xs ys) a)

theorem pending_nodup (l : Subst) : (pending l).Nodup := by
  unfold pending LIST_UNION FOLDR
  generalize List.flatMap _ l = xs
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    simp only [List.foldr_cons, LIST_INSERT, MEM]
    split
    · exact ih
    · exact List.nodup_cons.mpr ⟨by assumption, ih⟩

theorem mem_pending {a : mlstring} {l : Subst} :
    a ∈ pending l ↔ ∃ p ∈ l, a ∈ tyvars p.1 ∨ a ∈ tyvars p.2 := by
  simp [pending, mem_union, List.mem_flatMap]

theorem pending_cons {a : mlstring} {x y : type} {l : Subst} :
    a ∈ pending ((x,y)::l) ↔ a ∈ tyvars x ∨ a ∈ tyvars y ∨ a ∈ pending l := by
  simp [mem_pending, or_assoc]

theorem mem_app {a n : mlstring} {ts : List type} :
    a ∈ tyvars (Tyapp n ts) ↔ ∃ t ∈ ts, a ∈ tyvars t := by
  rw [tyvars]
  induction ts with
  | nil => simp [FOLDR]
  | cons t ts ih => unfold FOLDR at *; simp [mem_union, ih]

theorem subst_vars {a b : mlstring} {t : type} (h : a ∉ tyvars t) (x : type)
    (hx : b ∈ tyvars (TYPE_SUBST [(t, Tyvar a)] x)) :
    b ≠ a ∧ (b ∈ tyvars t ∨ b ∈ tyvars x) := by
  cases x with
  | Tyvar v =>
    by_cases hv : a = v
    · subst v
      simp [TYPE_SUBST, REV_ASSOCD] at hx
      exact ⟨fun e => h (e ▸ hx), Or.inl hx⟩
    · simp [TYPE_SUBST, REV_ASSOCD, hv, tyvars] at hx
      subst b
      exact ⟨Ne.symm hv, Or.inr (by simp [tyvars])⟩
  | Tyapp n xs =>
    rw [TYPE_SUBST, mem_app] at hx
    obtain ⟨y,hy,hy'⟩ := hx
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
    obtain ⟨hne,ht⟩ := subst_vars h z hy'
    exact ⟨hne, ht.imp_right fun h' => mem_app.mpr ⟨z,hz,h'⟩⟩
termination_by sizeOf x
decreasing_by
  simp_wf
  have := List.sizeOf_lt_of_mem hz
  simp_all only [type.Tyapp.sizeOf_spec]
  omega

theorem eliminate_lt {a : mlstring} {t : type} (h : a ∉ tyvars t) (l : Subst) :
    let f := TYPE_SUBST [(t, Tyvar a)]
    (pending (l.map (Prod.map f f))).length < (pending ((Tyvar a,t)::l)).length := by
  intro f
  have sub : ∀ b ∈ pending (l.map (Prod.map f f)), b ≠ a ∧ b ∈ pending ((Tyvar a,t)::l) := by
    intro b hb
    obtain ⟨p,hp,hv⟩ := mem_pending.mp hb
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    rw [pending_cons]
    rcases hv with hv | hv
    · obtain ⟨hne,hv'⟩ := subst_vars h q.1 hv
      exact ⟨hne, Or.inr (hv'.imp_right fun he => mem_pending.mpr ⟨q,hq,Or.inl he⟩)⟩
    · obtain ⟨hne,hv'⟩ := subst_vars h q.2 hv
      exact ⟨hne, Or.inr (hv'.imp_right fun he => mem_pending.mpr ⟨q,hq,Or.inr he⟩)⟩
  have nd := List.nodup_cons.mpr ⟨fun ha => (sub a ha).1 rfl, pending_nodup _⟩
  apply List.Subperm.length_le (l₁ := a :: pending (l.map (Prod.map f f)))
  apply List.subperm_of_subset nd
  intro b hb
  rcases List.mem_cons.mp hb with rfl | hb
  · simp [pending_cons, tyvars]
  · exact (sub b hb).2

/- A left application costs one extra unit so swapping an application
   with a variable decreases weight even for nullary applications. -/
def bonus : type → Nat
  | Tyapp .. => 1
  | Tyvar _ => 0

def weight : Subst → Nat
  | [] => 0
  | (x,y)::l => type_size' x + type_size' y + bonus x + weight l

theorem zip_weight (xs ys : List type) (l : Subst) :
    weight (ZIP (xs,ys) ++ l) ≤ type1_size' xs + type1_size' ys + weight l := by
  induction xs generalizing ys with
  | nil => simp [ZIP, type1_size']
  | cons x xs ih =>
    cases ys with
    | nil => simp [ZIP, type1_size']
    | cons y ys =>
      have := ih ys
      have hb : bonus x ≤ 1 := by cases x <;> simp [bonus]
      simp only [ZIP, List.cons_append, weight, type1_size']
      omega

theorem zip_pending (xs ys : List type) (l : Subst) (n m : mlstring) :
    pending (ZIP (xs,ys) ++ l) ⊆ pending ((Tyapp n xs, Tyapp m ys)::l) := by
  intro a ha
  rw [pending_cons, mem_app, mem_app]
  obtain ⟨p,hall,hv⟩ := mem_pending.mp ha
  rcases List.mem_append.mp hall with hp | hp
  · have both : p.1 ∈ xs ∧ p.2 ∈ ys := by
      clear hv ha hall
      induction xs generalizing ys with
      | nil => simp [ZIP] at hp
      | cons x xs ih =>
        cases ys with
        | nil => simp [ZIP] at hp
        | cons y ys =>
          rw [ZIP] at hp
          rcases List.mem_cons.mp hp with rfl | hp
          · simp
          · exact ⟨List.mem_cons_of_mem _ (ih ys hp).1, List.mem_cons_of_mem _ (ih ys hp).2⟩
    rcases hv with hv | hv
    · exact Or.inl ⟨_,both.1,hv⟩
    · exact Or.inr (Or.inl ⟨_,both.2,hv⟩)
  · exact Or.inr (Or.inr (mem_pending.mpr ⟨_,hp,hv⟩))

theorem lighter {l r : Subst} (sub : pending l ⊆ pending r) (hw : weight l < weight r) :
    Prod.Lex (· < ·) (· < ·) ((pending l).length, weight l) ((pending r).length, weight r) := by
  have le := (List.subperm_of_subset (pending_nodup _) sub).length_le
  rcases Nat.eq_or_lt_of_le le with h | h
  · rw [h]
    exact Prod.Lex.right _ hw
  · exact Prod.Lex.left _ _ h
end Aux
/- HOL4: Definition unify_types_def:
  (unify_types [] sigma = SOME sigma)
  /\ (unify_types ((Tyapp a atys, Tyapp b btys)::l) sigma =
    if a = b /\ LENGTH atys = LENGTH btys
    then if atys = btys
      then unify_types l sigma (* trivial rule (for Tyapps) *)
      else unify_types ((ZIP (atys,btys))++l) sigma (* decomposition rule *)
    else NONE (* symbol clash *)
  )
  /\ (unify_types ((Tyapp a atys, Tyvar b)::l) sigma =
    unify_types ((Tyvar b, Tyapp a atys)::l) sigma (* orient rule *)
  )
  /\ (unify_types ((Tyvar a, ty)::l) sigma =
    if Tyvar a = ty
    then unify_types l sigma (* trivial rule (for Tyvars) *)
    else if MEM a (tyvars ty)
    then NONE (* occurs check *)
    else let
      subst_a = TYPE_SUBST [(ty,Tyvar a)];
      l' = MAP (subst_a ## subst_a) l;
      sigma' = MAP (subst_a ## I) sigma
    in unify_types l' ((ty, Tyvar a)::sigma') (* variable elimination *)
  ) -/
def unify_types : Subst → Subst → Option Subst
  | [], s => some s
  | (Tyapp a xs,Tyapp b ys)::l, s =>
    if a = b ∧ xs.length = ys.length then
      if xs = ys then unify_types l s else unify_types (ZIP (xs,ys) ++ l) s
    else none
  | (Tyapp a xs,Tyvar b)::l, s => unify_types ((Tyvar b,Tyapp a xs)::l) s
  | (Tyvar a,t)::l, s =>
    if Tyvar a = t then unify_types l s
    else if a ∈ tyvars t then none else
    let f := TYPE_SUBST [(t,Tyvar a)]
    unify_types (l.map (Prod.map f f)) ((t,Tyvar a)::s.map (Prod.map f id))
termination_by l _ => ((Aux.pending l).length, Aux.weight l)
decreasing_by
  all_goals simp_wf
  · apply Aux.lighter
    · exact fun _ h => Aux.pending_cons.mpr (Or.inr (Or.inr h))
    · simp only [Aux.weight, type_size']; omega
  · apply Aux.lighter (Aux.zip_pending _ _ _ _ _)
    have := Aux.zip_weight xs ys l
    simp only [Aux.weight, type_size']
    omega
  · apply Aux.lighter
    · intro x hx
      rw [Aux.pending_cons] at hx ⊢
      exact or_left_comm.mp hx
    · simp only [Aux.weight, Aux.bonus]; omega
  · apply Aux.lighter
    · exact fun _ h => Aux.pending_cons.mpr (Or.inr (Or.inr h))
    · simp only [Aux.weight, type_size']; omega
  · simp only [List.map_subtype, List.unattach_attach]
    exact Prod.Lex.left _ _ (Aux.eliminate_lt (by assumption) l)
/- HOL4: Definition unify_def:
  unify ty1 ty2 =
    let
      (t1,s1) = normalise_tyvars_rec ty1 #"a";
      (t2,s2) = normalise_tyvars_rec ty2 #"b";
    in case unify_types [(t1,t2)] [] of
      SOME sigma => SOME ((MAP (TYPE_SUBST sigma ## I) s1) ++ sigma,
        (MAP (TYPE_SUBST sigma ## I) s2) ++ sigma)
      | NONE => NONE -/
def unify (a b : type) : Option (Subst × Subst) :=
  let (x,l) := normalise_tyvars_rec a (chr 'a')
  let (y,r) := normalise_tyvars_rec b (chr 'b')
  (unify_types [(x,y)] []).map fun s =>
    (l.map (Prod.map (TYPE_SUBST s) id) ++ s,r.map (Prod.map (TYPE_SUBST s) id) ++ s)
/- HOL4: Inductive equal_upto:
  (!l a. equal_upto l a a) /\
  (!l a b. MEM (a,b) l ==> equal_upto l a b) /\
  (!l a b. MEM (a,b) l ==> equal_upto l b a) /\
  (!l n args1 args2.
    LENGTH args1 = LENGTH args2 /\
    LIST_REL (equal_upto l) args1 args2
    ==>
    equal_upto l (Tyapp n args1) (Tyapp n args2)) -/
mutual
inductive equal_upto (l : Subst) : type → type → Prop
  | refl : equal_upto l x x
  | lr : (x,y) ∈ l → equal_upto l x y
  | rl : (x,y) ∈ l → equal_upto l y x
  | app : equal_upto_list l xs ys → equal_upto l (Tyapp n xs) (Tyapp n ys)
inductive equal_upto_list (l : Subst) : List type → List type → Prop
  | nil : equal_upto_list l [] []
  | cons : equal_upto l x y → equal_upto_list l xs ys → equal_upto_list l (x::xs) (y::ys)
end
abbrev Path := List (mlstring × Nat)
/- HOL4: Definition subtype_at_def:
  (subtype_at a [] = SOME a) /\
  (subtype_at (Tyapp a aty) ((name,n)::p) =
    if (a = name) /\ ((n:num) < LENGTH aty)
    then subtype_at (EL n aty) p else NONE) /\
  (subtype_at _ _ = NONE) -/
def subtype_at : type → Path → Option type
  | a, [] => some a
  | Tyapp a xs, (n,i)::p => if a = n ∧ i < xs.length then subtype_at (EL i xs) p else none
  | _, _ => none
/- HOL4: Definition is_subtype_leaf_def:
  is_subtype_leaf ty p = (IS_SOME (subtype_at ty p)
    /\ !q. ~NULL q = IS_NONE (subtype_at ty (p++q))) -/
def is_subtype_leaf (t : type) (p : Path) :=
  IS_SOME (subtype_at t p) ∧ ∀ q, (q ≠ [] ↔ IS_NONE (subtype_at t (p ++ q)))
/- HOL4: Definition idempotent_def:
  idempotent s = (TYPE_SUBST s o TYPE_SUBST s = TYPE_SUBST s) -/
def idempotent (s : Subst) := TYPE_SUBST s ∘ TYPE_SUBST s = TYPE_SUBST s
/- HOL4: Definition unify_types_invariant_def:
  unify_types_invariant orig_l l sigma =
    (* The substitution's domain is not in the worklist *)
    ((!x. MEM x (MAP SND sigma) ==> (~MEM x (MAP FST l) /\ ~MEM x (MAP SND l))) /\
    (* The type variables of the worklist are not in the substitution's domain *)
    (!a. MEM a (FLAT(MAP (tyvars o SND) l)) ==> ~MEM (Tyvar a) (MAP SND sigma)) /\
    (!a. MEM a (FLAT(MAP (tyvars o FST) l)) ==> ~MEM (Tyvar a) (MAP SND sigma)) /\
    (* The substitution's domain consists of variables only *)
    (!x. MEM x (MAP SND sigma) ==> ?a. x = Tyvar a) /\
    (* The substitution has pairwise distinct domain elements *)
    (ALL_DISTINCT (MAP SND sigma)) /\
    (* The substitution's domain is in the support of original list *)
    (!a. MEM (Tyvar a) (MAP SND sigma) ==>
         MEM a (FLAT(MAP (tyvars o FST) orig_l)) \/ MEM a (FLAT(MAP (tyvars o SND) orig_l))) /\
    (* The type variables in the worklist occur in the original list *)
    (!a. MEM a (FLAT(MAP (tyvars o FST) l)) ==>
         MEM a (FLAT(MAP (tyvars o FST) orig_l)) \/ MEM a (FLAT(MAP (tyvars o SND) orig_l))) /\
    (!a. MEM a (FLAT(MAP (tyvars o SND) l)) ==>
         MEM a (FLAT(MAP (tyvars o FST) orig_l)) \/ MEM a (FLAT(MAP (tyvars o SND) orig_l))) /\
    (* All differences between elements in the original worklist that remain after applying
       the substitution are present in the worklist *)
    (LIST_REL (equal_upto l)
             (MAP (TYPE_SUBST sigma o FST) orig_l)
             (MAP (TYPE_SUBST sigma o SND) orig_l))
    (* each tuple in the worklist comes from a unification task at the same
       hierarchy in orig_l list *)
    /\ (!a b. MEM (a,b) l ==> ?x y p. MEM (x,y) orig_l /\ (
        (subtype_at (TYPE_SUBST sigma x) p = SOME a /\ subtype_at (TYPE_SUBST sigma y) p = SOME b)
        \/ (subtype_at (TYPE_SUBST sigma x) p = SOME b /\ subtype_at (TYPE_SUBST sigma y) p = SOME a)))
    (* If we have a certificate for two not unifiable types then the
       original list could not have been unifiable;
       most general unifier *)
    /\ (!s. EVERY (λ(x,y). TYPE_SUBST s x = TYPE_SUBST s y) orig_l
      ==> ?s'. EVERY (λ(x,y). (TYPE_SUBST s' o TYPE_SUBST sigma) x
        = (TYPE_SUBST s' o TYPE_SUBST sigma) y
        /\ (TYPE_SUBST s' o TYPE_SUBST sigma) x = TYPE_SUBST s x
        /\ (TYPE_SUBST s' o TYPE_SUBST sigma) y = TYPE_SUBST s y
        ) orig_l)
    /\ EVERY (UNCURRY $<>) sigma
    /\ idempotent sigma
(*    (* The substitution's domain is not work list *)
    /\ (!a. MEM (Tyvar a) (MAP SND sigma) ==>
         ~MEM a (FLAT(MAP (tyvars o FST) l)) /\ ~MEM a (FLAT(MAP (tyvars o SND) l)))
    (* sigma is most general *)
    /\ (!s.  LIST_REL (equal_upto l)
             (MAP (TYPE_SUBST s o FST) orig_l)
             (MAP (TYPE_SUBST s o SND) orig_l)
             ==> ?rho. !a. ~MEM a (FLAT(MAP (tyvars o FST) l)) /\ ~MEM a (FLAT(MAP (tyvars o SND) l))
             /\ (MEM a (FLAT(MAP (tyvars o FST) orig_l)) \/ MEM a (FLAT(MAP (tyvars o SND) orig_l)))
             ==> ((TYPE_SUBST rho) o (TYPE_SUBST sigma)) (Tyvar a) = TYPE_SUBST s (Tyvar a))
*)
) -/
def unify_types_invariant (orig l s : Subst) :=
  let dom := s.map Prod.snd
  let left := l.map Prod.fst
  let right := l.map Prod.snd
  let old := fun a => a ∈ orig.flatMap (tyvars ∘ Prod.fst) ∨ a ∈ orig.flatMap (tyvars ∘ Prod.snd)
  let f := TYPE_SUBST s
  (∀ x, x ∈ dom → x ∉ left ∧ x ∉ right) ∧
  (∀ a, a ∈ right.flatMap tyvars → Tyvar a ∉ dom) ∧
  (∀ a, a ∈ left.flatMap tyvars → Tyvar a ∉ dom) ∧
  (∀ x, x ∈ dom → ∃ a, x = Tyvar a) ∧ ALL_DISTINCT dom ∧
  (∀ a, Tyvar a ∈ dom → old a) ∧
  (∀ a, a ∈ left.flatMap tyvars → old a) ∧
  (∀ a, a ∈ right.flatMap tyvars → old a) ∧
  LIST_REL (equal_upto l) (orig.map (f ∘ Prod.fst)) (orig.map (f ∘ Prod.snd)) ∧
  (∀ a b, (a,b) ∈ l → ∃ x y p, (x,y) ∈ orig ∧
    ((subtype_at (f x) p = some a ∧ subtype_at (f y) p = some b) ∨
     (subtype_at (f x) p = some b ∧ subtype_at (f y) p = some a))) ∧
  (∀ u, EVERY (fun (x,y) => TYPE_SUBST u x = TYPE_SUBST u y) orig →
    ∃ v, EVERY (fun (x,y) => TYPE_SUBST v (f x) = TYPE_SUBST v (f y) ∧
      TYPE_SUBST v (f x) = TYPE_SUBST u x ∧ TYPE_SUBST v (f y) = TYPE_SUBST u y) orig) ∧
  EVERY (fun (x,y) => x ≠ y) s ∧ idempotent s
/- HOL4: Definition orth_ctxt_compute_def:
  orth_ctxt_compute ctxt =
    EVERY (λx1.
      EVERY (λx2.
        case x1 of
        | ConstSpec ov1 cl1 prop1 =>
          (case x2 of
          | ConstSpec ov2 cl2 prop2 =>
            EVERY (λ(name1,trm1).
              EVERY (λ(name2,trm2).
                if (name1,trm1) <> (name2,trm2) then
                  if name1 = name2 then
                    case unify (typeof trm1) (typeof trm2) of
                    | NONE => T
                    | _ => F
                  else T
                else T
              ) cl2
            ) cl1
          | _ => T)
        | TypeDefn name1 pred1 abs1 rep1 =>
          (case x2 of
          | TypeDefn name2 pred2 abs2 rep2 =>
            if (name1,pred1,abs1,rep1) <> (name2,pred2,abs2,rep2)
            then
              case unify (Tyapp name1 $ MAP Tyvar $ mlstring_sort $ tvars pred1)
                    (Tyapp name2 $ MAP Tyvar $ mlstring_sort $ tvars pred2) of
              | NONE => T
              | _ => F
            else T
          | _ => T)
        | _ => T
      ) ctxt
    ) ctxt -/
def orth_ctxt_compute (c : List update) :=
  EVERY (fun u => EVERY (fun v => match u,v with
    | ConstSpec _ l _, ConstSpec _ k _ =>
      EVERY (fun (n,t) => EVERY (fun (m,s) =>
        (n,t) ≠ (m,s) → n = m → unify (typeof t) (typeof s) = none) k) l
    | TypeDefn n p a r, TypeDefn m q b s =>
      (n,p,a,r) ≠ (m,q,b,s) → unify (Tyapp n (MAP Tyvar (mlstring_sort (tvars p))))
        (Tyapp m (MAP Tyvar (mlstring_sort (tvars q)))) = none
    | _,_ => True) c) c
/- HOL4: Definition instance_subst_def:
  (instance_subst [] s e = SOME (s,e))
  /\ (instance_subst ((Tyvar a,Tyvar b)::x) s e =
    if MEM (Tyvar a,Tyvar b) s
    then instance_subst x s e
    else if MEM (Tyvar b) (MAP SND s)
    then NONE
    else if a = b
    then instance_subst x s (a::e)
    else if ~MEM b e
    then instance_subst x ((Tyvar a,Tyvar b)::s) e
    else NONE)
  /\ (instance_subst ((Tyapp m l,Tyapp n l')::x) s e =
    if m = n /\ LENGTH l = LENGTH l'
    then instance_subst ((ZIP (l,l'))++x) s e
    else NONE)
  /\ (instance_subst ((Tyvar _,Tyapp _ _)::_) _ _ = NONE)
  /\ (instance_subst ((Tyapp m l,Tyvar a)::x) s e =
    if MEM (Tyapp m l,Tyvar a) s
    then instance_subst x s e
    else if ~MEM (Tyvar a) (MAP SND s) /\ ~MEM a e
    then instance_subst x ((Tyapp m l,Tyvar a)::s) e
    else NONE) -/
def instance_subst : Subst → Subst → List mlstring → Option (Subst × List mlstring)
  | [], s, e => some (s,e)
  | (Tyvar a,Tyvar b)::l, s, e =>
    if (Tyvar a,Tyvar b) ∈ s then instance_subst l s e
    else if Tyvar b ∈ s.map Prod.snd then none
    else if a = b then instance_subst l s (a::e)
    else if b ∉ e then instance_subst l ((Tyvar a,Tyvar b)::s) e else none
  | (Tyapp a xs,Tyapp b ys)::l, s, e =>
    if a = b ∧ xs.length = ys.length then instance_subst (ZIP (xs,ys) ++ l) s e else none
  | (Tyvar _,Tyapp ..)::_, _, _ => none
  | (Tyapp a xs,Tyvar b)::l, s, e =>
    if (Tyapp a xs,Tyvar b) ∈ s then instance_subst l s e
    else if Tyvar b ∉ s.map Prod.snd ∧ b ∉ e then instance_subst l ((Tyapp a xs,Tyvar b)::s) e
    else none
termination_by l _ _ => Aux.weight l
decreasing_by
  all_goals simp_wf
  all_goals simp only [Aux.weight, type_size']
  all_goals first | omega | (have := Aux.zip_weight xs ys l; omega)
/- HOL4: Definition instance_subst_inv_def:
    instance_subst_inv orig_l l sigma e = (
    (* each element from l comes from the list orig_l at the same height *)
    (!a b. MEM (a,b) l ==> ?x y p. MEM (x,y) orig_l /\ (
        (subtype_at x p = SOME a /\ subtype_at y p = SOME b)))
    (* orig_l are equal except for the elements in l, sigma *)
    /\ (
      !x y p. MEM (x,y) orig_l /\ IS_SOME (subtype_at x p) /\ IS_SOME (subtype_at y p) ==>
      (* parent or child of (x,y) in worklist *)
      (?q r. (p = q ++ r \/ q = p ++ r)
        /\ IS_SOME (subtype_at x q) /\ IS_SOME (subtype_at y q)
        /\ MEM (THE (subtype_at x q),THE (subtype_at y q)) l)
      (* parent or child of (x,y) in sigma *)
      \/ (?q r a. (p = q ++ r \/ q = p ++ r)
        /\ subtype_at y q = SOME (Tyvar a) /\ IS_SOME (subtype_at x q) /\ MEM (THE (subtype_at x q),Tyvar a) sigma)
      (* Same leaves *)
      \/ (?q r a. (p = q ++ r \/ q = p ++ r)
        /\ subtype_at x q = subtype_at y q
        /\ (subtype_at x q = SOME (Tyapp a []) \/ (subtype_at x q = SOME (Tyvar a) /\ MEM a e)))
    )
    (* If we have a certificate for two non equal types in the worklist then the
       original list could not have been equal *)
    /\ ((?s. EVERY (λ(x,y). x = TYPE_SUBST s y) orig_l)
      ==> ?s'. EVERY (λ(x,y). x = (TYPE_SUBST (sigma ++ s')) y) l)
    (* no duplicates in the type substitution *)
    /\ ALL_DISTINCT (MAP SND sigma)
    (* no identities in sigma *)
    /\ EVERY (UNCURRY $<>) sigma
    (* The substitution's domain consists of variables only *)
    /\ (!x. MEM x (MAP SND sigma) ==> ?a. x = Tyvar a)
    (* Same type variables must stay equal under sigma *)
    /\ (!a. MEM a e ==> ~MEM (Tyvar a) (MAP SND sigma))
    (* Non-equal type variables do not occur in e *)
    /\ (!a. MEM (Tyvar a) (MAP SND sigma) ==> ~MEM a e)
    (* Elements in e come from same elements in orig_l *)
    /\ (!a. MEM a e ==>
      ?x y p. MEM (x,y) orig_l /\ subtype_at x p = SOME (Tyvar a) /\ subtype_at y p = SOME (Tyvar a))
    (* Identified elements originate from two elements in orig_l *)
    /\ (!a b. MEM (a,b) sigma ==>
      ?x y p. MEM (x,y) orig_l /\ subtype_at x p = SOME a /\ subtype_at y p = SOME b)
    (* leaves of elements in right-hand side of orig_l *)
    /\ (
      !x y p a. MEM (x,y) orig_l /\ subtype_at y p = SOME (Tyvar a) ==>
      (?q r. p = q++r /\ IS_SOME (subtype_at x q) /\
        MEM (THE (subtype_at x q),THE (subtype_at y q)) l)
      \/ (IS_SOME (subtype_at x p) /\ MEM (THE (subtype_at x p),Tyvar a) sigma)
      \/ subtype_at x p = subtype_at y p
    )
    /\ (
      !x y p a. MEM (x,y) orig_l /\ subtype_at y p = SOME (Tyapp a []) ==>
      (?q r. p = q++r /\ IS_SOME (subtype_at x q) /\
        MEM (THE (subtype_at x q),THE (subtype_at y q)) l)
      \/ subtype_at x p = SOME (Tyapp a [])
    )
    /\ (
      !x y p a. MEM (x,y) orig_l /\ subtype_at x p = SOME (Tyvar a)
        /\ subtype_at y p = SOME (Tyvar a) ==>
        MEM a e
        \/ ?q r. (p = q++r \/ q = p++r) /\ IS_SOME (subtype_at x q)
          /\ IS_SOME (subtype_at y q) /\ MEM (THE (subtype_at x q),THE (subtype_at y q)) l
    )
    (* leaves of elements in left-hand side of orig_l *)
    /\ (
      !x y p. MEM (x,y) orig_l /\ subtype_at x p <> subtype_at (TYPE_SUBST sigma y) p
      /\ is_subtype_leaf x p
      ==> (
        ?q r. p = q ++ r /\ IS_SOME (subtype_at x q) /\ IS_SOME (subtype_at y q)
        /\ MEM (THE (subtype_at x q),THE (subtype_at y q)) l
      )
    )
    /\ (
      !x y p a b. MEM (x,y) orig_l /\ subtype_at x p = SOME a
        /\ subtype_at y p = SOME (Tyvar b)
        /\ a <> (Tyvar b) /\ ~MEM (Tyvar b) (MAP SND sigma)
      ==> (
        ?q r. p = q ++ r /\ IS_SOME (subtype_at x q) /\ IS_SOME (subtype_at y q)
        /\ MEM (THE (subtype_at x q),THE (subtype_at y q)) l
      )
    )
  ) -/
def instance_subst_inv (orig l s : Subst) (e : List mlstring) :=
  let dom := s.map Prod.snd
  let atP := subtype_at
  let work := fun x y q => IS_SOME (atP x q) ∧ IS_SOME (atP y q) ∧ (THE (atP x q), THE (atP y q)) ∈ l
  let related := fun (p q r : Path) => p = q ++ r ∨ q = p ++ r
  let above := fun x y p => ∃ q r, p = q ++ r ∧ work x y q
  let source := fun a b => ∃ x y p, (x,y) ∈ orig ∧ atP x p = some a ∧ atP y p = some b
  (∀ a b, (a,b) ∈ l → source a b) ∧
  (∀ x y p, (x,y) ∈ orig → IS_SOME (atP x p) → IS_SOME (atP y p) →
    (∃ q r, related p q r ∧ work x y q) ∨
    (∃ q r a, related p q r ∧ atP y q = some (Tyvar a) ∧ IS_SOME (atP x q) ∧
      (THE (atP x q),Tyvar a) ∈ s) ∨
    (∃ q r a, related p q r ∧ atP x q = atP y q ∧
      (atP x q = some (Tyapp a []) ∨ (atP x q = some (Tyvar a) ∧ a ∈ e)))) ∧
  ((∃ u, EVERY (fun (x,y) => x = TYPE_SUBST u y) orig) →
    ∃ v, EVERY (fun (x,y) => x = TYPE_SUBST (s ++ v) y) l) ∧
  ALL_DISTINCT dom ∧ EVERY (fun (x,y) => x ≠ y) s ∧
  (∀ x, x ∈ dom → ∃ a, x = Tyvar a) ∧
  (∀ a, a ∈ e → Tyvar a ∉ dom) ∧ (∀ a, Tyvar a ∈ dom → a ∉ e) ∧
  (∀ a, a ∈ e → source (Tyvar a) (Tyvar a)) ∧ (∀ a b, (a,b) ∈ s → source a b) ∧
  (∀ x y p a, (x,y) ∈ orig → atP y p = some (Tyvar a) →
    (∃ q r, p = q ++ r ∧ IS_SOME (atP x q) ∧ (THE (atP x q),THE (atP y q)) ∈ l) ∨
    (IS_SOME (atP x p) ∧ (THE (atP x p),Tyvar a) ∈ s) ∨ atP x p = atP y p) ∧
  (∀ x y p a, (x,y) ∈ orig → atP y p = some (Tyapp a []) →
    (∃ q r, p = q ++ r ∧ IS_SOME (atP x q) ∧ (THE (atP x q),THE (atP y q)) ∈ l) ∨
    atP x p = some (Tyapp a [])) ∧
  (∀ x y p a, (x,y) ∈ orig → atP x p = some (Tyvar a) → atP y p = some (Tyvar a) →
    a ∈ e ∨ above x y p) ∧
  (∀ x y p, (x,y) ∈ orig → atP x p ≠ atP (TYPE_SUBST s y) p → is_subtype_leaf x p → above x y p) ∧
  (∀ x y p a b, (x,y) ∈ orig → atP x p = some a → atP y p = some (Tyvar b) →
    a ≠ Tyvar b → Tyvar b ∉ dom → above x y p)
/- HOL4: Definition weak_terminating_def:
  weak_terminating R = ¬?x. !n. ?y. (NRC R (SUC n) x y) -/
def weak_terminating {α : Type} (R : α → α → Prop) := ¬ ∃ x, ∀ n, ∃ y, NRC R (n+1) x y
/- HOL4: Definition normalise_tyvars_def:
  normalise_tyvars ty =
  let tvs = tyvars ty;
      ntvs = GENLIST (λn. Tyvar(strlit(REPLICATE (SUC n) #"a"))) (LENGTH tvs);
  in
    TYPE_SUBST (ZIP(ntvs,MAP Tyvar tvs)) ty -/
def normalise_tyvars (t : type) :=
  let vs := tyvars t
  TYPE_SUBST (ZIP (MAP Tyvar (tyNames vs.length), MAP Tyvar vs)) t
/- HOL4: Definition normalise_tvars_def:
  normalise_tvars tm =
  let tvs = tvars tm;
      ntvs = GENLIST (λn. Tyvar(strlit(REPLICATE (SUC n) #"a"))) (LENGTH tvs);
  in
    INST (ZIP(ntvs,MAP Tyvar tvs)) tm -/
def normalise_tvars (t : term) :=
  let vs := tvars t
  INST (ZIP (MAP Tyvar (tyNames vs.length), MAP Tyvar vs)) t
/- HOL4: Definition normalise_rel_def:
  normalise_rel R = (λx y. ?x' y'. R x' y' /\
    x = (normalise_tyvars ## normalise_tvars) x' /\
    y = (normalise_tyvars ## normalise_tvars) y') -/
def normalise_rel (R : type × term → type × term → Prop) (x y : type × term) :=
  let f := Prod.map normalise_tyvars normalise_tvars
  ∃ a b, R a b ∧ x = f a ∧ y = f b
/- HOL4: Definition types_of_type_def:
  types_of_type (Tyvar t) = [Tyvar t]
  /\ types_of_type (Tyapp t tys) = Tyapp t tys::FLAT(MAP types_of_type tys) -/
def types_of_type : type → List type
  | Tyvar n => [Tyvar n]
  | Tyapp n ts => Tyapp n ts :: (ts.map types_of_type).flatten
/- HOL4: Definition types_of_rel:
  types_of_rel R =
    {t | (?t' e. (R e (INL t') \/ R (INL t') e) /\ MEM t (types_of_type t'))
          \/ (?c e. (R e (INR c) \/ R (INR c) e) /\ MEM t (types_of_type(typeof c)))} -/
def types_of_rel (R : Node → Node → Prop) : set type := fun t =>
  (∃ u e, (R e (.inl u) ∨ R (.inl u) e) ∧ t ∈ types_of_type u) ∨
  (∃ c e, (R e (.inr c) ∨ R (.inr c) e) ∧ t ∈ types_of_type (typeof c))
/- HOL4: Definition bounded_subst_def:
  bounded_subst tvs R sigma = (set(MAP FST sigma) ⊆ set(MAP Tyvar tvs) /\
                             ALL_DISTINCT(MAP FST sigma) /\
                             EVERY (λt. t IN (types_of_rel R)) (MAP SND sigma)) -/
def bounded_subst (vs : List mlstring) (R : Node → Node → Prop) (s : Subst) :=
  (∀ x, x ∈ s.map Prod.fst → x ∈ vs.map Tyvar) ∧
  ALL_DISTINCT (s.map Prod.fst) ∧ EVERY (types_of_rel R) (s.map Prod.snd)
/- HOL4: Definition bounded_subst_clos_def:
  (bounded_subst_clos R (INL t1) (INL t2) =
    (?t1' t2' sigma. t1 = TYPE_SUBST sigma t1' /\ t2 = TYPE_SUBST sigma t2' /\ R (INL t1') (INL t2') /\ bounded_subst (tyvars t1' ++ tyvars t2') R sigma)) /\
  (bounded_subst_clos R (INL t) (INR c) =
   (?t' c' sigma. t = TYPE_SUBST sigma t' /\ c = INST sigma c' /\ R (INL t') (INR c') /\ bounded_subst (tyvars t' ++ tyvars(typeof c')) R sigma))
 /\
  (bounded_subst_clos R (INR c) (INL t) =
   (?t' c' sigma. t = TYPE_SUBST sigma t' /\ c = INST sigma c' /\ R (INR c') (INL t') /\ bounded_subst (tyvars t' ++ tyvars(typeof c')) R sigma))
 /\
  (bounded_subst_clos R (INR c1) (INR c2) =
   (?c1' c2' sigma. c1 = INST sigma c1' /\ c2 = INST sigma c2' /\ R (INR c1') (INR c2') /\ bounded_subst (tyvars(typeof c1') ++ tyvars(typeof c2')) R sigma)) -/
def bounded_subst_clos (R : Node → Node → Prop) (x y : Node) :=
  let vars := Sum.elim tyvars (tyvars ∘ typeof)
  ∃ a b s, x = LR_TYPE_SUBST s a ∧ y = LR_TYPE_SUBST s b ∧ R a b ∧ bounded_subst (vars a ++ vars b) R s
/- HOL4: Definition tydepth_def:
  (tydepth n (Tyvar _) = 0) /\
  (tydepth n (Tyapp ty tys) =
  if MEM ty n then
    1 + MAX_LIST (MAP (tydepth n) tys)
  else MAX_LIST (MAP (tydepth n) tys)) -/
def tydepth (ns : List mlstring) : type → Nat
  | Tyvar _ => 0
  | Tyapp n ts =>
    let d := MAX_LIST (ts.map (tydepth ns))
    if n ∈ ns then 1+d else d
/- HOL4: Definition tydepth'_def:
  (tydepth' c l (Var n ty) = tydepth c ty) ∧
  (tydepth' c l (Const n ty) = tydepth c ty + if MEM n l then 1 else 0) ∧
  (tydepth' c l (Comb s t)   = MAX (tydepth' c l s) (tydepth' c l t)) ∧
  (tydepth' c l (Abs v t) = tydepth' c l v + tydepth' c l t) -/
def tydepth' (c l : List mlstring) : term → Nat
  | Var _ t => tydepth c t
  | Const n t => tydepth c t + if n ∈ l then 1 else 0
  | Comb a b => max (tydepth' c l a) (tydepth' c l b)
  | Abs a b => tydepth' c l a + tydepth' c l b
/- HOL4: Definition tytmdepth_def:
 tytmdepth c l x = sum_CASE x (tydepth c) (tydepth' c l) -/
def tytmdepth (c l : List mlstring) := Sum.elim (tydepth c) (tydepth' c l)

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
   Lean termination measure: `Aux.Overloading.types_sz` of the first argument. -/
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
termination_by l1 _ _ => Aux.Overloading.types_sz l1
decreasing_by
  all_goals simp_wf
  all_goals simp only [Aux.Overloading.types_sz, Aux.Overloading.type_sz, Aux.Overloading.types_sz_append]
  all_goals omega

/- HOL4: Definition arities_match_def:
  (arities_match [] [] ⇔ T) ∧
  (arities_match [] _ ⇔ F) ∧
  (arities_match _ [] ⇔ F) ∧
  (arities_match (Tyapp c1 a1::xs) (Tyapp c2 a2::ys) ⇔
   ((c1 = c2) ⇒ arities_match a1 a2) ∧ arities_match xs ys) ∧
  (arities_match (_::xs) (_::ys) ⇔ arities_match xs ys)
   Lean termination measure: `Aux.Overloading.types_sz` of the first argument. -/
def arities_match : List type → List type → Prop
  | [], [] => True
  | [], _ => False
  | _, [] => False
  | Tyapp c1 a1 :: xs, Tyapp c2 a2 :: ys => (c1 = c2 → arities_match a1 a2) ∧ arities_match xs ys
  | _ :: xs, _ :: ys => arities_match xs ys
termination_by l1 _ => Aux.Overloading.types_sz l1
decreasing_by
  all_goals simp_wf
  all_goals first
    | exact Aux.Overloading.types_sz_lt_cons _ _
    | (simp only [Aux.Overloading.types_sz, Aux.Overloading.type_sz]; omega)

/- HOL4: Definition match_type_def:
  match_type ty1 ty2 = OPTION_MAP FST (tymatch [ty1] [ty2] ([],[])) -/
def match_type (ty1 ty2 : type) : Option (List (type × type)) :=
  OPTION_MAP Prod.fst (tymatch [ty1] [ty2] ([], []))


/- HOL4: Definition extends_init_def:
  extends_init ctxt = (ctxt extends init_ctxt) -/
def extends_init (c : List update) := «extends» c init_ctxt
/- HOL4: Definition good_constspec_names_def:
  good_constspec_names ctxt ⇔
  ∀overload eqs prop.
     MEM (ConstSpec overload eqs prop) ctxt ⇒
     EVERY
     (λt. (∀v. MEM v (tvars t) ⇒ MEM v (tyvars (typeof t))))
     (MAP SND eqs) -/
def good_constspec_names (c : List update) :=
  ∀ o l p, ConstSpec o l p ∈ c → EVERY (fun t => ∀ v, v ∈ tvars t → v ∈ tyvars (typeof t)) (l.map Prod.snd)

/- HOL4: FST o SWAP = SND
  /\ SND o SWAP = FST -/
end overloading_holSyntaxExtra

namespace Aux.M14PartA
open HOL mlstring holSyntaxLib overloading_holSyntax overloading_holSyntaxExtra

theorem tyInd {P : type → Prop} (var : ∀ a, P (Tyvar a))
    (app : ∀ n ts, (∀ t ∈ ts, P t) → P (Tyapp n ts)) (t : type) : P t := by
  cases t with
  | Tyvar => apply var
  | Tyapp n ts => exact app n ts fun x hx => tyInd var app x
termination_by sizeOf t
decreasing_by
  have := List.sizeOf_lt_of_mem hx
  simp_wf
  omega

theorem child_lt {t : type} {ts : List type} (n : mlstring) (h : t ∈ ts) :
    type_size t < type_size (Tyapp n ts) := by
  rw [type_size]
  induction ts with
  | nil => cases h
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp h with rfl | hx
    · omega
    · have := ih hx; omega

theorem every_iff {α : Type} {p : α → Prop} {l : List α} :
    EVERY p l ↔ ∀ x ∈ l, p x := by
  induction l <;> simp_all [EVERY]

theorem proj_unique {α β : Type} (f : α → β) {l : List α} {x y : α}
    (h : ALL_DISTINCT (MAP f l)) (hx : x ∈ l) (hy : y ∈ l) (e : f x = f y) : x = y := by
  induction l with
  | nil => cases hx
  | cons a l ih =>
    rw [MAP, List.map_cons, ALL_DISTINCT] at h
    rcases List.mem_cons.mp hx with rfl | h1 <;> rcases List.mem_cons.mp hy with rfl | h2
    · rfl
    · exact False.elim (h.1 (List.mem_map.mpr ⟨_,h2,e.symm⟩))
    · exact False.elim (h.1 (List.mem_map.mpr ⟨_,h1,e⟩))
    · exact ih h.2 h1 h2

theorem lookup_of_mem {α β : Type} {l : List (α × β)} {a d : α} {b : β}
    (hd : ALL_DISTINCT (MAP Prod.snd l)) (hm : (a,b) ∈ l) : REV_ASSOCD b l d = a := by
  induction l with
  | nil => cases hm
  | cons p l ih =>
    rw [MAP,List.map_cons,ALL_DISTINCT] at hd
    rcases List.mem_cons.mp hm with rfl | h
    · simp [REV_ASSOCD]
    · have hn : p.2 ≠ b := fun e => hd.1 (List.mem_map.mpr ⟨_,h,e.symm⟩)
      simp [REV_ASSOCD, hn, ih hd.2 h]

theorem av_trans (e : List (term × term)) (vs : List term) {s t u : term}
    (l : LENGTH vs = LENGTH e) (a : ALPHAVARS e (s,t))
    (b : ALPHAVARS (ZIP (MAP Prod.snd e,vs)) (t,u)) :
    ALPHAVARS (ZIP (MAP Prod.fst e,vs)) (s,u) := by
  induction e generalizing vs with
  | nil => cases vs <;> simp_all [LENGTH, ALPHAVARS, MAP, ZIP]
  | cons p e ih =>
    cases p
    cases vs with
    | nil => simp [LENGTH] at l
    | cons v vs =>
      simp only [LENGTH,List.length_cons,Nat.succ.injEq,ALPHAVARS,MAP,List.map_cons,ZIP,Prod.mk.injEq] at *
      specialize ih vs l
      grind

theorem chain {α : Type} {R : α → α → Prop} {a b c : α}
    (h : RTC R a b) (g : RTC R b c) : RTC R a c := by
  induction h with
  | refl => exact g
  | step _ _ _ p _ ih => exact .step _ _ _ p (ih g)

theorem rtc_end {α : Type} {R : α → α → Prop} {a b : α} :
    RTC R a b ↔ a = b ∨ ∃ c, RTC R a c ∧ R c b := by
  constructor
  · intro h
    induction h with
    | refl => exact .inl rfl
    | step x y z p _ ih =>
      rcases ih with rfl | ⟨c,h,g⟩
      · exact .inr ⟨_,.refl _,p⟩
      · exact .inr ⟨_,.step _ _ _ p h,g⟩
  · rintro (rfl | ⟨c,h,g⟩)
    · exact .refl _
    · exact chain h (.step _ _ _ g (.refl _))

end Aux.M14PartA

namespace overloading_holSyntaxExtra
open HOL mlstring holSyntaxLib overloading_holSyntax _root_.Aux.M14PartA

theorem FST_SND_SWAP {α β γ δ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] [Nonempty δ] :
  Prod.fst ∘ (SWAP : α × β → β × α) = Prod.snd ∧ Prod.snd ∘ (SWAP : γ × δ → δ × γ) = Prod.fst := by
  exact ⟨rfl, rfl⟩

/- HOL4: !x v w s. ALL_DISTINCT (MAP FST s)
  /\ MEM (x,v) s /\ MEM (x,w) s
  ==> v = w -/
theorem ALL_DISTINCT_FST_MEMs {α β : Type} [Nonempty α] [Nonempty β] :
  ∀ (x : α) (v w : β) (s : List (α × β)), ALL_DISTINCT (MAP Prod.fst s) ∧ MEM (x, v) s ∧ MEM (x, w) s → v = w := by
  rintro x v w s ⟨h,hv,hw⟩
  exact congrArg Prod.snd (proj_unique Prod.fst h hv hw rfl)

/- HOL4: !x v w s. ALL_DISTINCT (MAP SND s)
  /\ MEM (v,x) s /\ MEM (w,x) s
  ==> v = w -/
theorem ALL_DISTINCT_SND_MEMs {α β : Type} [Nonempty α] [Nonempty β] :
  ∀ (x : β) (v w : α) (s : List (α × β)), ALL_DISTINCT (MAP Prod.snd s) ∧ MEM (v, x) s ∧ MEM (w, x) s → v = w := by
  rintro x v w s ⟨h,hv,hw⟩
  exact congrArg Prod.fst (proj_unique Prod.snd h hv hw rfl)

/- HOL4: !ty m. MEM m (tyvars ty) ==> type_size(Tyvar m) <= type_size ty -/
theorem MEM_tyvars_type_size :
  ∀ (ty : type) (m : mlstring), MEM m (tyvars ty) →
    overloading_holSyntax.type_size (Tyvar m) ≤ overloading_holSyntax.type_size ty := by
  intro t
  induction t using tyInd with
  | var a => simp [MEM, tyvars]
  | app n ts ih =>
    intro m h
    obtain ⟨x,hx,hm⟩ := Aux.mem_app.mp h
    exact Nat.le_trans (ih x hx m hm) (Nat.le_of_lt (child_lt n hx))

/- HOL4: !tyl ty m. MEM m (tyvars ty) /\ MEM ty tyl ==>
             type_size(Tyvar m) <= list_size type_size tyl -/
theorem MEM_tyvars_type1_size :
  ∀ (tyl : List type) (ty : type) (m : mlstring), MEM m (tyvars ty) ∧
    MEM ty tyl → overloading_holSyntax.type_size (Tyvar m) ≤ list_size overloading_holSyntax.type_size tyl := by
  rintro l t m ⟨h,g⟩
  apply Nat.le_trans (MEM_tyvars_type_size _ _ h)
  induction l with
  | nil => cases g
  | cons a l ih =>
    rw [list_size]
    rcases List.mem_cons.mp g with rfl | hl
    · omega
    · have := ih hl; omega

/- HOL4: ∀l1 l2. type1_size' (l1 ++ l2) = type1_size' l1 + type1_size' l2 -/
theorem type1_size'_append :
  ∀ (l1 l2 : List type), type1_size' (l1 ++ l2) = type1_size' l1 + type1_size' l2 := by
  intro l r
  induction l <;> simp_all [type1_size'] <;> omega

/- HOL4: ∀ty tys. MEM ty tys ==> type_size' ty < type1_size' tys + 1 -/
theorem type1_size'_mem :
  ∀ (ty : type) (tys : List type), MEM ty tys → type_size' ty < type1_size' tys + 1 := by
  intro t l h
  induction l with
  | nil => cases h
  | cons x l ih =>
    rw [type1_size']
    rcases List.mem_cons.mp h with rfl | hl
    · omega
    · have := ih hl; omega

/- HOL4: ∀l. type1_size' l = LENGTH l + SUM (MAP $type_size' l) -/
theorem type1_size'_SUM_MAP :
  ∀ (l : List type), type1_size' l = LENGTH l + SUM (MAP type_size' l) := by
  intro l
  induction l <;> simp_all [type1_size', LENGTH, SUM, MAP] <;> omega

/- HOL4: ∀P. (∀upd ctxt. upd updates ctxt ∧ P ctxt ⇒ P (upd::ctxt)) ⇒
    ∀ctxt1 ctxt2. ctxt2 extends ctxt1 ⇒ P ctxt1 ⇒ P ctxt2 -/
theorem extends_ind :
  ∀ (P : List update → Prop), (∀ (upd : update) (ctxt : List update), updates upd ctxt ∧
    P ctxt → P (upd :: ctxt)) → (∀ (ctxt1 ctxt2 : List update), «extends» ctxt2 ctxt1 → P ctxt1 → P ctxt2) := by
  intro P step a b h
  induction h with
  | refl => exact id
  | step x y z h _ ih =>
    obtain ⟨u,rfl,hu⟩ := h
    exact fun hz => step u y ⟨hu, ih hz⟩

/- HOL4: ∀ls f x ty.
      EVERY (λs. ∃x ty. s = Var x ty) (MAP FST ls) ⇒
      ALOOKUP (MAP (dest_var ## f) ls) (x,ty) =
      OPTION_MAP f (ALOOKUP ls (Var x ty)) -/
theorem ALOOKUP_MAP_dest_var {α β : Type} [Nonempty α] [Nonempty β] :
  ∀ (ls : List (term × α)) (f : α → β) (x : mlstring) (ty : type),
    EVERY (fun (s : term) => ∃ (x : mlstring) (ty : type), s = Var x ty) (MAP Prod.fst ls) →
    ALOOKUP (MAP (Prod.map dest_var f) ls) (x, ty) = OPTION_MAP f (ALOOKUP ls (Var x ty)) := by
  intro l f x t
  induction l with
  | nil => intro; rfl
  | cons p l ih =>
    rcases p with ⟨a,b⟩
    simp only [MAP, List.map_cons, EVERY]
    rintro ⟨⟨y,u,rfl⟩,h⟩
    simp [ALOOKUP, dest_var, Prod.map, ih h, OPTION_MAP]
    split <;> rfl

/- HOL4: !l1. x <> b ==> REV_ASSOCD x (l1 ++ (a,b)::l2) y = REV_ASSOCD x (l1 ++ l2) y -/
theorem REV_ASSOCD_drop {α β : Type} [Nonempty α] [Nonempty β] (x b : α) (a : β) (l2 : List (β × α)) (y : β) :
  ∀ (l1 : List (β × α)), x ≠ b → REV_ASSOCD x (l1 ++ ((a, b) :: l2)) y = REV_ASSOCD x (l1 ++ l2) y := by
  intro l h
  induction l <;> simp_all [REV_ASSOCD, Ne.symm h]

/- HOL4: !pfx x s d. ~MEM x (MAP SND pfx) ⇒ REV_ASSOCD x (pfx ++ s) d = REV_ASSOCD x s d -/
theorem REV_ASSOCD_drop_prefix {α β : Type} [Nonempty α] [Nonempty β] :
  ∀ (pfx : List (β × α)) (x : α) (s : List (β × α)) (d : β), ¬ MEM x (MAP Prod.snd pfx) →
    REV_ASSOCD x (pfx ++ s) d = REV_ASSOCD x s d := by
  intro l x s d h
  induction l with
  | nil => rfl
  | cons p l ih =>
    simp only [MEM, MAP, List.map_cons, List.mem_cons, not_or] at h
    simp [REV_ASSOCD, Ne.symm h.1, ih h.2]

/- HOL4: !s x. ~MEM x (MAP SND s) ==> REV_ASSOCD x s x = x -/
theorem REV_ASSOCD_NOT_MEM_drop {α : Type} [Nonempty α] :
  ∀ (s : List (α × α)) (x : α), ¬ MEM x (MAP Prod.snd s) → REV_ASSOCD x s x = x := by
  intro s x h
  simpa [REV_ASSOCD] using REV_ASSOCD_drop_prefix s x [] x h

/- HOL4: !l. REV_ASSOCD x (MAP (f ## I) l ++ l) y = REV_ASSOCD x (MAP (f ## I) l) y -/
theorem REV_ASSOCD_self_append {α β : Type} [Nonempty α] [Nonempty β] (x : α) (f : β → β) (y : β) :
  ∀ (l : List (β × α)), REV_ASSOCD x (MAP (Prod.map f id) l ++ l) y = REV_ASSOCD x (MAP (Prod.map f id) l) y := by
  intro l
  induction l with
  | nil => rfl
  | cons p l ih =>
    by_cases h : p.2 = x
    · simp [MAP, Prod.map, REV_ASSOCD, h]
    · rw [show MAP (Prod.map f id) (p :: l) = (f p.1,p.2) :: MAP (Prod.map f id) l from rfl]
      rw [List.cons_append, REV_ASSOCD, REV_ASSOCD, if_neg h, if_neg h]
      erw [REV_ASSOCD_drop x p.2 p.1 l y _ (Ne.symm h)]
      exact ih

/- HOL4: ∀ty. TYPE_SUBST [] ty = ty -/
theorem TYPE_SUBST_NIL :
  ∀ (ty : type), TYPE_SUBST [] ty = ty := by
  intro t
  induction t using tyInd with
  | var => simp [TYPE_SUBST, REV_ASSOCD]
  | app n ts ih =>
    rw [TYPE_SUBST]
    exact congrArg (Tyapp n) (List.map_congr_left ih |>.trans (List.map_id _))

/- HOL4: ∀tyin. TYPE_SUBST tyin Bool = Bool -/
theorem TYPE_SUBST_Bool :
  ∀ (tyin : Subst), TYPE_SUBST tyin overloading_holSyntax.Bool = overloading_holSyntax.Bool := by
  intro i
  simp [overloading_holSyntax.Bool, TYPE_SUBST, MAP]

/- HOL4: ∀ty. is_instance ty ty -/
theorem is_instance_refl :
  ∀ (ty : type), is_instance ty ty := by
  exact fun t => ⟨[], (TYPE_SUBST_NIL t).symm⟩

/- HOL4: (!t i. is_instance t (TYPE_SUBST i t))
  /\ (!t a. is_instance (Tyvar a) t) -/
theorem is_instance_simps :
  (∀ (t : type) (i : Subst), is_instance t (TYPE_SUBST i t)) ∧
    (∀ (t : type) (a : mlstring), is_instance (Tyvar a) t) := by
  exact ⟨fun t i => ⟨i,rfl⟩, fun t a => ⟨[(t, Tyvar a)], by simp [TYPE_SUBST, REV_ASSOCD]⟩⟩

/- HOL4: ∀f g. (λ(x,y). (y,x)) o (f ## g) = (g ## f) o (λ(x,y). (y,x)) -/
theorem swap_ff {α β γ δ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] [Nonempty δ] :
  ∀ (f : γ → α) (g : δ → β), ((fun (x, y) => (y, x)) : α × β →
    β × α) ∘ Prod.map f g = Prod.map g f ∘ ((fun (x, y) => (y, x)) : γ × δ → δ × γ) := by
  intros; rfl

/- HOL4: ∀f g. (f ## g) = λ(x,y). (f x, g y) -/
theorem ff_def {α β γ δ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] [Nonempty δ] :
  ∀ (f : α → γ) (g : β → δ), Prod.map f g = ((fun (x, y) => (f x, g y)) : α × β → γ × δ) := by
  intros; rfl

/- HOL4: ∀tyin1 ty tyin2.
    TYPE_SUBST tyin2 (TYPE_SUBST tyin1 ty) =
    TYPE_SUBST ((MAP (TYPE_SUBST tyin2 ## I) tyin1) ++ tyin2) ty -/
theorem TYPE_SUBST_compose :
  ∀ (tyin1 : Subst) (ty : type) (tyin2 : Subst), TYPE_SUBST tyin2 (TYPE_SUBST tyin1 ty) = TYPE_SUBST (MAP
    (Prod.map (TYPE_SUBST tyin2) id) tyin1 ++ tyin2) ty := by
  intro i t j
  induction t using tyInd with
  | var a =>
    simp only [TYPE_SUBST]
    induction i with
    | nil => simp [MAP, REV_ASSOCD, TYPE_SUBST]
    | cons p l ih =>
      by_cases h : p.2 = Tyvar a <;> simp_all [MAP, Prod.map, REV_ASSOCD]
  | app n ts ih =>
    simp only [TYPE_SUBST, MAP, List.map_map, type.Tyapp.injEq, true_and]
    exact List.map_congr_left ih

/- HOL4: ∀ty tyin tyin'.
    (TYPE_SUBST tyin ty = TYPE_SUBST tyin' ty) ⇔
    ∀x. MEM x (tyvars ty) ⇒
        REV_ASSOCD (Tyvar x) tyin' (Tyvar x) =
        REV_ASSOCD (Tyvar x) tyin  (Tyvar x) -/
theorem TYPE_SUBST_tyvars :
  ∀ (ty : type) (tyin tyin' : Subst), TYPE_SUBST tyin ty = TYPE_SUBST tyin' ty ↔
    (∀ (x : mlstring), MEM x (tyvars ty) → REV_ASSOCD (Tyvar x) tyin' (Tyvar x) = REV_ASSOCD (Tyvar x)
    tyin (Tyvar x)) := by
  intro t i j
  induction t using tyInd with
  | var a => simp [MEM, tyvars, TYPE_SUBST, eq_comm]
  | app n ts ih =>
    simp only [TYPE_SUBST, type.Tyapp.injEq, true_and, MAP, List.map_inj_left, MEM, Aux.mem_app]
    constructor
    · rintro h x ⟨t,ht,hx⟩
      exact (ih t ht).mp (h t ht) x hx
    · intro h t ht
      exact (ih t ht).mpr fun x hx => h x ⟨t,ht,hx⟩

/- HOL4: !tys s a. (TYPE_SUBST s (Tyapp a tys) = (Tyapp a tys))
  ==> !ty. MEM ty tys ==> TYPE_SUBST s ty = ty -/
theorem TYPE_SUBST_Tyapp_ident :
  ∀ (tys : List type) (s : Subst) (a : mlstring), TYPE_SUBST s (Tyapp a tys) = Tyapp a tys →
    (∀ (ty : type), MEM ty tys → TYPE_SUBST s ty = ty) := by
  intro ts s a h
  rw [TYPE_SUBST] at h
  have e := (type.Tyapp.inj h).2
  exact List.map_inj_left.mp (e.trans (List.map_id ts).symm)

/- HOL4: !ty s. TYPE_SUBST s ty = ty
  <=> !x. MEM x (tyvars ty) ==> TYPE_SUBST s (Tyvar x) = Tyvar x -/
theorem TYPE_SUBST_eq_id :
  ∀ (ty : type) (s : Subst), TYPE_SUBST s ty = ty ↔ (∀ (x : mlstring), MEM x (tyvars ty) →
    TYPE_SUBST s (Tyvar x) = Tyvar x) := by
  intro t s
  have h := TYPE_SUBST_tyvars t s []
  simpa only [TYPE_SUBST_NIL, REV_ASSOCD, TYPE_SUBST, eq_comm] using h

/- HOL4: !l1 l2 ty x ts. ~MEM x (tyvars ty)
  ==> TYPE_SUBST (l1 ++ (ts,Tyvar x)::l2) ty = TYPE_SUBST (l1 ++ l2) ty -/
theorem TYPE_SUBST_reduce :
  ∀ (l1 l2 : Subst) (ty : type) (x : mlstring) (ts : type), ¬ MEM x (tyvars ty) →
    TYPE_SUBST (l1 ++ ((ts, Tyvar x) :: l2)) ty = TYPE_SUBST (l1 ++ l2) ty := by
  intro l r t x u h
  apply (TYPE_SUBST_tyvars ..).mpr
  intro a ha
  exact (REV_ASSOCD_drop (Tyvar a) (Tyvar x) u r (Tyvar a) l (fun e => h ((type.Tyvar.inj e) ▸ ha))).symm

/- HOL4: !l2 ty x ts. ~MEM x (tyvars ty)
  ==> TYPE_SUBST ((ts,Tyvar x)::l2) ty = TYPE_SUBST (l2) ty -/
theorem TYPE_SUBST_reduce_CONS :
  ∀ (l2 : Subst) (ty : type) (x : mlstring) (ts : type), ¬ MEM x (tyvars ty) →
    TYPE_SUBST ((ts, Tyvar x) :: l2) ty = TYPE_SUBST l2 ty := by
  exact fun l t x u => TYPE_SUBST_reduce [] l t x u

/- HOL4: !l1 l2 ty . (!a. MEM a (tyvars ty) ==> !ty. ~MEM (ty,Tyvar a) l1)
  ==> TYPE_SUBST (l1 ++ l2) ty = TYPE_SUBST l2 ty -/
theorem TYPE_SUBST_reduce_list :
  ∀ (l1 l2 : Subst) (ty : type), (∀ (a : mlstring), MEM a (tyvars ty) →
    (∀ (ty : type), ¬ MEM (ty, Tyvar a) l1)) → TYPE_SUBST (l1 ++ l2) ty = TYPE_SUBST l2 ty := by
  intro l r t h
  apply (TYPE_SUBST_tyvars ..).mpr
  intro a ha
  symm
  apply REV_ASSOCD_drop_prefix
  rintro hm
  obtain ⟨⟨b,c⟩,hb,e⟩ := List.mem_map.mp hm
  exact h a ha b (e ▸ hb)

/- HOL4: !l1 l2 ty . EVERY (λa. ~MEM (Tyvar a) (MAP SND l1)) (tyvars ty)
  ==> TYPE_SUBST (l1 ++ l2) ty = TYPE_SUBST l2 ty -/
theorem TYPE_SUBST_reduce_list2 :
  ∀ (l1 l2 : Subst) (ty : type), EVERY (fun (a : mlstring) => ¬ MEM (Tyvar a) (MAP Prod.snd l1)) (tyvars ty) →
    TYPE_SUBST (l1 ++ l2) ty = TYPE_SUBST l2 ty := by
  intro l r t h
  apply TYPE_SUBST_reduce_list
  exact fun a ha u hu => every_iff.mp h a ha (List.mem_map.mpr ⟨_,hu,rfl⟩)

/- HOL4: !s ty a. TYPE_SUBST s ty = TYPE_SUBST s (Tyvar a)
  ==> TYPE_SUBST s o TYPE_SUBST [(ty,Tyvar a)] = TYPE_SUBST s -/
theorem TYPE_SUBST_eating :
  ∀ (s : Subst) (ty : type) (a : mlstring), TYPE_SUBST s ty = TYPE_SUBST s (Tyvar a) →
    TYPE_SUBST s ∘ TYPE_SUBST [(ty, Tyvar a)] = TYPE_SUBST s := by
  intro s t a h
  funext x
  rw [Function.comp_apply, TYPE_SUBST_compose]
  apply (TYPE_SUBST_tyvars ..).mpr
  intro b _
  by_cases e : a = b
  · subst b
    simpa [MAP, Prod.map, REV_ASSOCD, TYPE_SUBST] using h.symm
  · simp [MAP, Prod.map, REV_ASSOCD, e]

/- HOL4: !s a b. EVERY (λ(y,x). (?a. Tyvar a = x /\ x <> y)) s
  /\ ALL_DISTINCT (MAP SND s)
  /\ MEM (b,a) s ==> TYPE_SUBST s a = b -/
theorem TYPE_SUBST_MEM :
  ∀ (s : Subst) (a b : type), EVERY ((fun (y, x) => ∃ (a : mlstring), Tyvar a = x ∧
    x ≠ y) : type × type → Prop) s ∧ ALL_DISTINCT (MAP Prod.snd s) ∧ MEM (b, a) s → TYPE_SUBST s a = b := by
  rintro s a b ⟨h,d,m⟩
  obtain ⟨v,rfl,_⟩ := every_iff.mp h _ m
  rw [TYPE_SUBST]
  exact lookup_of_mem d m

/- HOL4: !s a. EVERY (λ(y,x). (?a. Tyvar a = x /\ x <> y)) s
  /\ ALL_DISTINCT (MAP SND s)
  /\ ~(?b. MEM (b,Tyvar a) s) ==> TYPE_SUBST s (Tyvar a) = (Tyvar a) -/
theorem TYPE_SUBST_NOT_MEM :
  ∀ (s : Subst) (a : mlstring), EVERY ((fun (y, x) => ∃ (a : mlstring), Tyvar a = x ∧
    x ≠ y) : type × type → Prop) s ∧ ALL_DISTINCT (MAP Prod.snd s) ∧
    ¬ (∃ (b : type), MEM (b, Tyvar a) s) → TYPE_SUBST s (Tyvar a) = Tyvar a := by
  rintro s a ⟨_,_,h⟩
  rw [TYPE_SUBST]
  apply REV_ASSOCD_NOT_MEM_drop
  simpa [MAP,MEM] using h

/- HOL4: !s a t t'. TYPE_SUBST ((t,Tyvar a)::(t',Tyvar a)::s) = TYPE_SUBST ((t,Tyvar a)::s) -/
theorem TYPE_SUBST_duplicates :
  ∀ (s : Subst) (a : mlstring) (t t' : type), TYPE_SUBST ((t, Tyvar a) :: (t',
    Tyvar a) :: s) = TYPE_SUBST ((t, Tyvar a) :: s) := by
  intro s a t u
  funext x
  apply (TYPE_SUBST_tyvars ..).mpr
  intro b _
  simp [REV_ASSOCD]
  split <;> simp_all

/- HOL4: !l pfx a. ~MEM (Tyvar a) (MAP SND pfx) ==> TYPE_SUBST (pfx++l) (Tyvar a) = TYPE_SUBST l (Tyvar a) -/
theorem TYPE_SUBST_drop_prefix :
  ∀ (l pfx : Subst) (a : mlstring), ¬ MEM (Tyvar a) (MAP Prod.snd pfx) →
    TYPE_SUBST (pfx ++ l) (Tyvar a) = TYPE_SUBST l (Tyvar a) := by
  intro l p a h
  rw [TYPE_SUBST, TYPE_SUBST]
  exact REV_ASSOCD_drop_prefix _ _ _ _ h

/- HOL4: !pfx a. ~MEM (Tyvar a) (MAP SND pfx) ==> TYPE_SUBST pfx (Tyvar a) = (Tyvar a) -/
theorem TYPE_SUBST_drop_all :
  ∀ (pfx : Subst) (a : mlstring), ¬ MEM (Tyvar a) (MAP Prod.snd pfx) → TYPE_SUBST pfx (Tyvar a) = Tyvar a := by
  intro p a h
  rw [TYPE_SUBST]
  exact REV_ASSOCD_NOT_MEM_drop _ _ h

/- HOL4: !l pfx a f. ~MEM (Tyvar a) (MAP SND pfx) ==> TYPE_SUBST (MAP (f ## I )pfx++l) (Tyvar a) = TYPE_SUBST l (Tyvar a) -/
theorem TYPE_SUBST_drop_prefix_MAP {α : Type} [Nonempty α] :
  ∀ (l : Subst) (pfx : List (α × type)) (a : mlstring) (f : α → type), ¬ MEM (Tyvar a) (MAP Prod.snd pfx) →
    TYPE_SUBST (MAP (Prod.map f id) pfx ++ l) (Tyvar a) = TYPE_SUBST l (Tyvar a) := by
  intro l p a f h
  apply TYPE_SUBST_drop_prefix
  simpa [MAP, Function.comp_def, Prod.map] using h

/- HOL4: !s a b. ALL_DISTINCT (MAP SND s) /\ MEM (b,Tyvar a) s ==> TYPE_SUBST s (Tyvar a) = b -/
theorem TYPE_SUBST_MEM' :
  ∀ (s : Subst) (a : mlstring) (b : type), ALL_DISTINCT (MAP Prod.snd s) ∧
    MEM (b, Tyvar a) s → TYPE_SUBST s (Tyvar a) = b := by
  rintro s a b ⟨d,m⟩
  rw [TYPE_SUBST]
  exact lookup_of_mem d m

/- HOL4: !a b c d. LENGTH a = LENGTH c /\ LENGTH b = LENGTH d /\
  LENGTH a = LENGTH b ==> ((ZIP (a,b) = ZIP (c,d)) <=> (a = c /\ b = d)) -/
theorem ZIP_ident {α β : Type} [Nonempty α] [Nonempty β] :
  ∀ (a : List α) (b : List β) (c : List α) (d : List β), LENGTH a = LENGTH c ∧ LENGTH b = LENGTH d ∧
    LENGTH a = LENGTH b → (ZIP (a, b) = ZIP (c, d) ↔ a = c ∧ b = d) := by
  intro a
  induction a with
  | nil => intro b c d h; cases b <;> cases c <;> cases d <;> simp_all [LENGTH,ZIP]
  | cons a as ih =>
    intro b c d h
    cases b <;> cases c <;> cases d <;> simp [LENGTH,ZIP] at *
    rw [ih _ _ _ h.1 h.2.1 h.2.2]
    grind

/- HOL4: !s x. MEM x (MAP SND s) ==> ?pfx sfx q. s = pfx ++ [(q,x)] ++ sfx /\ ~MEM x (MAP SND pfx) -/
theorem MEM_SPLIT_APPEND_SND_first {α β : Type} [Nonempty α] [Nonempty β] :
  ∀ (s : List (β × α)) (x : α), MEM x (MAP Prod.snd s) →
    (∃ (pfx sfx : List (β × α)) (q : β), s = pfx ++ ([(q, x)] ++ sfx) ∧ ¬ MEM x (MAP Prod.snd pfx)) := by
  intro s x h
  induction s with
  | nil => cases h
  | cons p s ih =>
    obtain ⟨q,y⟩ := p
    by_cases e : x = y
    · subst y; exact ⟨[],s,q,rfl,by simp [MAP,MEM]⟩
    · obtain ⟨l,r,b,hl,hn⟩ := ih ((List.mem_cons.mp h).resolve_left e)
      exact ⟨(q,y)::l,r,b,by simp [hl],by simp [MAP,MEM,e,hn]⟩

/- HOL4: !s a. MEM (Tyvar a) (MAP SND s)
  ==> ?b. TYPE_SUBST s (Tyvar a) = b /\ MEM (b,Tyvar a) s -/
theorem TYPE_SUBST_MEM_MAP_SND :
  ∀ (s : Subst) (a : mlstring), MEM (Tyvar a) (MAP Prod.snd s) → (∃ (b : type), TYPE_SUBST s (Tyvar a) = b ∧
    MEM (b, Tyvar a) s) := by
  intro s a h
  obtain ⟨l,r,b,rfl,hn⟩ := MEM_SPLIT_APPEND_SND_first s _ h
  refine ⟨b, ?_, by simp [MEM]⟩
  rw [TYPE_SUBST_drop_prefix _ _ _ hn]
  simp [TYPE_SUBST, REV_ASSOCD]

/- HOL4: !t s. type_size' t <= type_size' (TYPE_SUBST s t) -/
theorem type_size_TYPE_SUBST :
  ∀ (t : type) (s : Subst), type_size' t ≤ type_size' (TYPE_SUBST s t) := by
  intro t s
  induction t using tyInd with
  | var a =>
    rw [type_size']
    cases TYPE_SUBST s (Tyvar a) <;> simp [type_size']
  | app n ts ih =>
    rw [TYPE_SUBST, type_size', type_size']
    apply Nat.add_le_add_left
    induction ts with
    | nil => exact Nat.le_refl _
    | cons a ts ht =>
      have ha := ih a (by simp)
      have hb := ht (fun t h => ih t (by simp [h]))
      simp only [MAP,List.map_cons,type1_size'] at *
      omega

/- HOL4: !s l1. SUM (MAP type_size' l1) <= SUM (MAP type_size' (MAP (TYPE_SUBST s) l1)) -/
theorem type_size_TYPE_SUBST' :
  ∀ (s : Subst) (l1 : List type), SUM (MAP type_size' l1) ≤ SUM (MAP type_size' (MAP (TYPE_SUBST s) l1)) := by
  intro s l
  induction l with
  | nil => exact Nat.le_refl _
  | cons a l ih => exact Nat.add_le_add (type_size_TYPE_SUBST a s) ih

/- HOL4: !s a. MEM (Tyvar a) (MAP SND s)
  ==> !s'. TYPE_SUBST (s++s') (Tyvar a) = TYPE_SUBST s (Tyvar a) -/
theorem TYPE_SUBST_drop_suffix :
  ∀ (s : Subst) (a : mlstring), MEM (Tyvar a) (MAP Prod.snd s) →
    (∀ (s' : Subst), TYPE_SUBST (s ++ s') (Tyvar a) = TYPE_SUBST s (Tyvar a)) := by
  intro s a h r
  obtain ⟨l,t,b,rfl,hn⟩ := MEM_SPLIT_APPEND_SND_first s _ h
  rw [List.append_assoc, TYPE_SUBST_drop_prefix _ _ _ hn, TYPE_SUBST_drop_prefix _ _ _ hn]
  simp [TYPE_SUBST, REV_ASSOCD]

/- HOL4: !l i n. n < LENGTH l ==> TYPE_SUBST i (EL n l) = EL n (MAP (TYPE_SUBST i) l) -/
theorem TYPE_SUBST_EL :
  ∀ (l : List type) (i : Subst) (n : Nat), n < LENGTH l → TYPE_SUBST i (EL n l) = EL n (MAP (TYPE_SUBST i) l) := by
  intro l i n h
  induction n generalizing l with
  | zero => cases l <;> simp_all [EL, HD, LENGTH, MAP]
  | succ n ih =>
    cases l <;> simp_all [EL, TL, LENGTH, MAP]

/- HOL4: ∀tm ty. tm has_type ty ⇒ (typeof tm = ty) -/
theorem WELLTYPED_LEMMA :
  ∀ (tm : term) (ty : type), has_type tm ty → typeof tm = ty := by
  intro t u h
  induction h <;> simp_all [typeof, Fun, codomain]

/- HOL4: ∀tm. welltyped tm ⇔ tm has_type (typeof tm) -/
theorem WELLTYPED :
  ∀ (tm : term), welltyped tm ↔ has_type tm (typeof tm) := by
  intro t
  constructor
  · rintro ⟨u,h⟩; rw [WELLTYPED_LEMMA _ _ h]; exact h
  · exact fun h => ⟨_,h⟩

/- HOL4: (!n ty. welltyped(Var n ty)) /\
   (!n ty. welltyped(Const n ty)) /\
   (!s t. welltyped (Comb s t) <=>
            welltyped s /\ welltyped t /\
            ?rty. typeof s = Fun (typeof t) rty) /\
   (!v t. welltyped (Abs v t) = ∃n ty. v = Var n ty ∧ welltyped t) -/
theorem WELLTYPED_CLAUSES :
  (∀ (n : mlstring) (ty : type), welltyped (Var n ty)) ∧
    (∀ (n : mlstring) (ty : type), welltyped (Const n ty)) ∧
    (∀ (s t : term), welltyped (Comb s t) ↔ welltyped s ∧ welltyped t ∧
    (∃ (rty : type), typeof s = Fun (typeof t) rty)) ∧
    (∀ (v t : term), welltyped (Abs v t) ↔ (∃ (n : mlstring) (ty : type), v = Var n ty ∧ welltyped t)) := by
  refine ⟨fun _ _ => ⟨_,.var⟩,fun _ _ => ⟨_,.const⟩,?_,?_⟩
  · intro s t
    constructor
    · rintro ⟨u,h⟩
      cases h with
      | comb a b => exact ⟨⟨_,a⟩,⟨_,b⟩,u,by rw [WELLTYPED_LEMMA _ _ a,WELLTYPED_LEMMA _ _ b]⟩
    · rintro ⟨a,b,u,e⟩
      exact ⟨u,.comb (e ▸ (WELLTYPED _).mp a) ((WELLTYPED _).mp b)⟩
  · intro v t
    constructor
    · rintro ⟨_,h⟩
      cases h with
      | abs a => exact ⟨_,_,rfl,_,a⟩
    · rintro ⟨n,ty,rfl,u,h⟩; exact ⟨_,.abs h⟩

/- HOL4: !t. welltyped t = wellformed_compute t -/
theorem WELLFORMED_COMPUTE_EQUIV :
  ∀ (t : term), welltyped t ↔ wellformed_compute t := by
  intro t
  obtain ⟨v,c,f,a⟩ := WELLTYPED_CLAUSES
  induction t with
  | Var => simp [v,wellformed_compute]
  | Const => simp [c,wellformed_compute]
  | Abs s t _ ih => cases s <;> simp [a,wellformed_compute,ih]
  | Comb s t i j =>
    rw [f,i,j,wellformed_compute]
    cases typeof s with
    | Tyvar => simp [Fun]
    | Tyapp n l =>
      match l with
      | [] | [_] | [_,_] | _::_::_::_ => simp [Fun,HD]

/- HOL4: (RACONV env (Var x1 ty1,Var x2 ty2) <=>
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
          RACONV (CONS (v1,v2) env) (t1,t2)) -/
theorem RACONV (env : List (term × term)) (x1 : mlstring) (ty1 : type) (x2 : mlstring) (ty2 : type) (l2 r2
    v2 t2 l1 r1 v1 t1 : term) :
  (overloading_holSyntax.RACONV env (Var x1 ty1, Var x2 ty2) ↔ ALPHAVARS env (Var x1 ty1, Var x2 ty2)) ∧
    (overloading_holSyntax.RACONV env (Var x1 ty1, Const x2 ty2) ↔ False) ∧
    (overloading_holSyntax.RACONV env (Var x1 ty1, Comb l2 r2) ↔ False) ∧
    (overloading_holSyntax.RACONV env (Var x1 ty1, Abs v2 t2) ↔ False) ∧
    (overloading_holSyntax.RACONV env (Const x1 ty1, Var x2 ty2) ↔ False) ∧
    (overloading_holSyntax.RACONV env (Const x1 ty1, Const x2 ty2) ↔ x1 = x2 ∧ ty1 = ty2) ∧
    (overloading_holSyntax.RACONV env (Const x1 ty1, Comb l2 r2) ↔ False) ∧
    (overloading_holSyntax.RACONV env (Const x1 ty1, Abs v2 t2) ↔ False) ∧
    (overloading_holSyntax.RACONV env (Comb l1 r1, Var x2 ty2) ↔ False) ∧
    (overloading_holSyntax.RACONV env (Comb l1 r1, Const x2 ty2) ↔ False) ∧
    (overloading_holSyntax.RACONV env (Comb l1 r1, Comb l2 r2) ↔ overloading_holSyntax.RACONV env (l1, l2) ∧
    overloading_holSyntax.RACONV env (r1, r2)) ∧
    (overloading_holSyntax.RACONV env (Comb l1 r1, Abs v2 t2) ↔ False) ∧
    (overloading_holSyntax.RACONV env (Abs v1 t1, Var x2 ty2) ↔ False) ∧
    (overloading_holSyntax.RACONV env (Abs v1 t1, Const x2 ty2) ↔ False) ∧
    (overloading_holSyntax.RACONV env (Abs v1 t1, Comb l2 r2) ↔ False) ∧
    (overloading_holSyntax.RACONV env (Abs v1 t1, Abs v2 t2) ↔ typeof v1 = typeof v2 ∧
    overloading_holSyntax.RACONV ((v1, v2) :: env) (t1, t2)) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals constructor <;> intro h
  all_goals first | cases h <;> trivial | exact .var h | exact .comb h.1 h.2 | exact .abs h.1 h.2 | obtain ⟨rfl,rfl⟩ := h; exact .const

/- HOL4: ∀t env. EVERY (UNCURRY $=) env ⇒ RACONV env (t,t) -/
theorem RACONV_REFL :
  ∀ (t : term) (env : List (term × term)), EVERY (UNCURRY Eq) env → overloading_holSyntax.RACONV env (t, t) := by
  intro t
  induction t with
  | Var => exact fun e h => .var (ALPHAVARS_REFL e _ h)
  | Const => exact fun _ _ => .const
  | Comb _ _ i j => exact fun e h => .comb (i e h) (j e h)
  | Abs _ _ _ i => exact fun e h => .abs rfl (i _ (by rw [EVERY]; exact ⟨rfl,h⟩))

/- HOL4: ∀t. ACONV t t -/
theorem ACONV_REFL :
  ∀ (t : term), ACONV t t := by
  exact fun t => RACONV_REFL t [] trivial

/- HOL4: ∀env tp. RACONV env tp ⇒ ∀vs t. LENGTH vs = LENGTH env ∧ RACONV (ZIP(MAP SND env,vs)) (SND tp,t) ⇒ RACONV (ZIP(MAP FST env,vs)) (FST tp, t) -/
theorem RACONV_TRANS :
  ∀ (env : List (term × term)) (tp : term × term), overloading_holSyntax.RACONV env tp →
    (∀ (vs : List term) (t : term), LENGTH vs = LENGTH env ∧
    overloading_holSyntax.RACONV (ZIP (MAP Prod.snd env, vs)) (Prod.snd tp, t) →
    overloading_holSyntax.RACONV (ZIP (MAP Prod.fst env, vs)) (Prod.fst tp, t)) := by
  intro e p h
  induction h with
  | var a =>
    rintro vs t ⟨l,h⟩
    cases h with
    | var b => exact .var (av_trans _ _ l a b)
  | const =>
    rintro vs t ⟨_,h⟩
    cases h; exact .const
  | comb _ _ i j =>
    rintro vs t ⟨l,h⟩
    cases h with
    | comb a b => exact .comb (i vs _ ⟨l,a⟩) (j vs _ ⟨l,b⟩)
  | abs e _ i =>
    rintro vs t ⟨l,h⟩
    cases h with
    | @abs _ _ v _ u f b =>
      exact .abs (e.trans f) (by simpa [ZIP, MAP] using i (v::vs) u ⟨congrArg Nat.succ l,by simpa [ZIP, MAP] using b⟩)

/- HOL4: ∀t1 t2 t3. ACONV t1 t2 ∧ ACONV t2 t3 ⇒ ACONV t1 t3 -/
theorem ACONV_TRANS :
  ∀ (t1 t2 t3 : term), ACONV t1 t2 ∧ ACONV t2 t3 → ACONV t1 t3 := by
  rintro x y z ⟨h,g⟩
  simpa [ACONV,ZIP,MAP] using RACONV_TRANS [] (x,y) h [] z ⟨rfl,by simpa [ACONV,ZIP,MAP] using g⟩

/- HOL4: ∀env tp. RACONV env tp ⇒ RACONV (MAP (λ(x,y). (y,x)) env) (SND tp,FST tp) -/
theorem RACONV_SYM :
  ∀ (env : List (term × term)) (tp : term × term), overloading_holSyntax.RACONV env tp →
    overloading_holSyntax.RACONV (MAP ((fun (x, y) => (y, x)) : term × term →
    term × term) env) (Prod.snd tp, Prod.fst tp) := by
  intro e p h
  induction h with
  | @var env a b u v h =>
    apply overloading_holSyntax.RACONV.var
    induction env with
    | nil => exact Eq.symm h
    | cons p l ih =>
      cases p
      simp only [ALPHAVARS, MAP, List.map_cons, Prod.mk.injEq] at *
      grind
  | const => exact .const
  | comb _ _ i j => exact .comb i j
  | abs e _ i => exact .abs e.symm i

/- HOL4: ∀t1 t2. ACONV t1 t2 ⇒ ACONV t2 t1 -/
theorem ACONV_SYM :
  ∀ (t1 t2 : term), ACONV t1 t2 → ACONV t2 t1 := by
  exact fun x y h => RACONV_SYM [] (x,y) h

/- HOL4: ∀env s t. ALPHAVARS env (s,t) ∧
              EVERY (λ(x,y). welltyped x ∧ welltyped y
                             ∧ (typeof x = typeof y)) env ∧
              welltyped s ∧ welltyped t
              ⇒ typeof s = typeof t -/
theorem ALPHAVARS_TYPE :
  ∀ (env : List (term × term)) (s t : term), ALPHAVARS env (s, t) ∧ EVERY ((fun (x, y) => welltyped x ∧
    welltyped y ∧ typeof x = typeof y) : term × term → Prop) env ∧ welltyped s ∧
    welltyped t → typeof s = typeof t := by
  intro e s t
  induction e with
  | nil => exact fun h => congrArg typeof h.1
  | cons p l ih =>
    cases p
    simp only [ALPHAVARS, EVERY, Prod.mk.injEq]
    grind

/- HOL4: ∀env p. RACONV env p
            ⇒ EVERY (λ(x,y). welltyped x ∧ welltyped y
                             ∧ (typeof x = typeof y)) env ∧
              welltyped (FST p) ∧ welltyped (SND p)
              ⇒ typeof (FST p) = typeof (SND p) -/
theorem RACONV_TYPE :
  ∀ (env : List (term × term)) (p : term × term), overloading_holSyntax.RACONV env p →
    EVERY ((fun (x, y) => welltyped x ∧ welltyped y ∧ typeof x = typeof y) : term × term → Prop) env ∧
    welltyped (Prod.fst p) ∧ welltyped (Prod.snd p) → typeof (Prod.fst p) = typeof (Prod.snd p) := by
  intro e p h
  obtain ⟨v,c,f,a⟩ := WELLTYPED_CLAUSES
  induction h with
  | var h => exact fun g => ALPHAVARS_TYPE _ _ _ ⟨h,g⟩
  | const => exact fun _ => rfl
  | comb _ _ i _ =>
    rintro ⟨he,h1,h2⟩
    exact congrArg codomain (i ⟨he,((f ..).mp h1).1,((f ..).mp h2).1⟩)
  | abs eq _ i =>
    rintro ⟨he,h1,h2⟩
    obtain ⟨_,_,rfl,g1⟩ := (a ..).mp h1
    obtain ⟨_,_,rfl,g2⟩ := (a ..).mp h2
    simp only [typeof]
    exact congr (congrArg Fun eq) (i ⟨by rw [EVERY]; exact ⟨⟨v ..,v ..,eq⟩,he⟩,g1,g2⟩)

/- HOL4: ∀s t. ACONV s t ⇒ welltyped s ∧ welltyped t ⇒ (typeof s = typeof t) -/
theorem ACONV_TYPE :
  ∀ (s t : term), ACONV s t → welltyped s ∧ welltyped t → typeof s = typeof t := by
  exact fun s t h g => RACONV_TYPE [] (s,t) h ⟨trivial,g⟩

/- HOL4: ty subtype Tyvar x ⇔ ty = Tyvar x -/
theorem subtype_Tyvar (ty : type) (x : mlstring) :
  subtype ty (Tyvar x) ↔ ty = Tyvar x := by
  rw [subtype,rtc_end]
  exact or_iff_left (by rintro ⟨_,_,h⟩; cases h)

/- HOL4: ty subtype Tyapp name args ⇔ ty = Tyapp name args ∨ ∃u. ty subtype u ∧ MEM u args -/
theorem subtype_Tyapp (ty : type) (name : mlstring) (args : List type) :
  subtype ty (Tyapp name args) ↔ ty = Tyapp name args ∨ (∃ (u : type), subtype ty u ∧ MEM u args) := by
  rw [subtype,rtc_end]
  apply or_congr_right
  constructor
  · rintro ⟨c,h,g⟩; cases g with | rule h' => exact ⟨_,h,h'⟩
  · rintro ⟨c,h,g⟩; exact ⟨_,h,.rule g⟩

/- HOL4: !x y z. x subtype y /\ y subtype z ==> x subtype z -/
theorem subtype_trans :
  ∀ (x y z : type), subtype x y ∧ subtype y z → subtype x z := by
  exact fun _ _ _ h => chain h.1 h.2

/- HOL4: !a b s. (a subtype b) ==> ((TYPE_SUBST s a) subtype (TYPE_SUBST s b)) -/
theorem subtype_TYPE_SUBST :
  ∀ (a b : type) (s : Subst), subtype a b → subtype (TYPE_SUBST s a) (TYPE_SUBST s b) := by
  intro a b s h
  induction h with
  | refl => exact .refl _
  | step _ _ _ p _ ih =>
    cases p with
    | rule h =>
      refine .step _ _ _ ?_ ih
      rw [TYPE_SUBST]
      exact .rule (List.mem_map_of_mem h)

/- HOL4: !a ty. MEM a (tyvars ty) = ((Tyvar a) subtype ty) -/
theorem subtype_tyvars :
  ∀ (a : mlstring) (ty : type), MEM a (tyvars ty) ↔ subtype (Tyvar a) ty := by
  intro a t
  induction t using tyInd with
  | var b => simp [subtype_Tyvar,MEM,tyvars]
  | app n ts ih =>
    rw [MEM,Aux.mem_app,subtype_Tyapp]
    simp only [MEM,reduceCtorEq,false_or]
    exact exists_congr fun x => ⟨fun h => ⟨(ih x h.1).mp h.2,h.1⟩,fun h => ⟨h.2,(ih x h.2).mpr h.1⟩⟩

/- HOL4: ∀tysig ty1 ty2. type_ok tysig ty2 ∧ ty1 subtype ty2 ⇒ type_ok tysig ty1 -/
theorem subtype_type_ok :
  ∀ (tysig : tysig) (ty1 ty2 : type), type_ok tysig ty2 ∧ subtype ty1 ty2 → type_ok tysig ty1 := by
  rintro s a b ⟨h,g⟩
  induction g with
  | refl => exact h
  | step _ _ _ p _ ih =>
    cases p with
    | rule m =>
      specialize ih h
      rw [type_ok] at ih
      exact every_iff.mp ih.2 _ m

/- HOL4: ∀subtype1'.
    (∀a args name. MEM a args ⇒ subtype1' a (Tyapp name args)) ⇒
    ∀a a0. subtype1 a a0 ⇒ subtype1' a a0 -/
theorem subtype1_strong_ind :
  ∀ (subtype1' : type → type → Prop), (∀ (a : type) (args : List type) (name : mlstring), MEM a args →
    subtype1' a (Tyapp name args)) → (∀ (a a0 : type), subtype1 a a0 → subtype1' a a0) := by
  intro P f x y h
  cases h with | rule m => exact f _ _ _ m

/- HOL4: subtype1 x y ==> type_size x < type_size y -/
theorem subtype1_type_size (x y : type) :
  subtype1 x y → overloading_holSyntax.type_size x < overloading_holSyntax.type_size y := by
  intro h
  cases h with | rule m => exact child_lt _ m

/- HOL4: subtype1 x y ==> type_size' x < type_size' y -/
theorem subtype1_type_size' (x y : type) :
  subtype1 x y → type_size' x < type_size' y := by
  intro h
  cases h with
  | rule m =>
    rw [type_size', Nat.add_comm]
    exact type1_size'_mem _ _ m

/- HOL4: !x y. TC subtype1 x y ==> type_size x < type_size y -/
theorem TC_subtype1_type_size :
  ∀ (x y : type), TC subtype1 x y → overloading_holSyntax.type_size x < overloading_holSyntax.type_size y := by
  intro x y h
  induction h with
  | base _ _ p => exact subtype1_type_size _ _ p
  | step _ _ _ _ _ i j => exact Nat.lt_trans i j

/- HOL4: !x y. TC subtype1 x y ==> type_size' x < type_size' y -/
theorem TC_subtype1_type_size' :
  ∀ (x y : type), TC subtype1 x y → type_size' x < type_size' y := by
  intro x y h
  induction h with
  | base _ _ p => exact subtype1_type_size' _ _ p
  | step _ _ _ _ _ i j => exact Nat.lt_trans i j

/- HOL4: !x y. ~TC subtype1 x (Tyvar y) -/
theorem TC_subtype1_Tyvar :
  ∀ (x : type) (y : mlstring), ¬ TC subtype1 x (Tyvar y) := by
  intro x y h
  have e := TC_subtype1_type_size' _ _ h
  cases x <;> simp [type_size'] at e

/- HOL4: !x y. x subtype y ==> type_size x <= type_size y -/
theorem subtype_type_size :
  ∀ (x y : type), subtype x y → overloading_holSyntax.type_size x ≤ overloading_holSyntax.type_size y := by
  intro x y h
  induction h with
  | refl => exact Nat.le_refl _
  | step _ _ _ p _ ih => exact Nat.le_trans (Nat.le_of_lt (subtype1_type_size _ _ p)) ih

/- HOL4: !x y. x subtype y /\ y subtype x ==> x = y -/
theorem subtype_antisymmetric :
  ∀ (x y : type), subtype x y ∧ subtype y x → x = y := by
  rintro x y ⟨h,g⟩
  cases h with
  | refl => rfl
  | step _ _ _ p h =>
    exact False.elim (Nat.not_lt_of_ge (subtype_type_size _ _ (chain h g)) (subtype1_type_size _ _ p))

/- HOL4: !x t. MEM x (allTypes' t) ==> x subtype t -/
theorem allTypes_subtype :
  ∀ (x t : type), MEM x (allTypes' t) → subtype x t := by
  intro x t
  induction t using tyInd with
  | var => simp [MEM,allTypes',subtype_Tyvar]
  | app n ts ih =>
    rw [allTypes',subtype_Tyapp]
    split
    · simp only [MEM,List.mem_flatten,List.mem_map]
      rintro ⟨_,⟨y,hy,rfl⟩,hx⟩
      exact .inr ⟨_,ih y hy hx,hy⟩
    · split <;> simp [MEM] <;> grind

/- HOL4: tm subterm Var x ty ⇔ tm = Var x ty -/
theorem subterm_Var (tm : term) (x : mlstring) (ty : type) :
  subterm tm (Var x ty) ↔ tm = Var x ty := by
  rw [subterm,rtc_end]
  exact or_iff_left (by rintro ⟨_,_,h⟩; cases h)

/- HOL4: tm subterm Const x ty ⇔ tm = Const x ty -/
theorem subterm_Const (tm : term) (x : mlstring) (ty : type) :
  subterm tm (Const x ty) ↔ tm = Const x ty := by
  rw [subterm,rtc_end]
  exact or_iff_left (by rintro ⟨_,_,h⟩; cases h)

/- HOL4: tm subterm Comb t1 t2 ⇔ tm = Comb t1 t2 ∨ tm subterm t1 ∨ tm subterm t2 -/
theorem subterm_Comb (tm t1 t2 : term) :
  subterm tm (Comb t1 t2) ↔ tm = Comb t1 t2 ∨ subterm tm t1 ∨ subterm tm t2 := by
  rw [subterm,rtc_end]
  apply or_congr_right
  constructor
  · rintro ⟨c,h,g⟩; cases g
    · exact .inl h
    · exact .inr h
  · rintro (h|h)
    · exact ⟨_,h,.comb1⟩
    · exact ⟨_,h,.comb2⟩

/- HOL4: tm subterm Abs v t ⇔ tm = Abs v t ∨ tm subterm t ∨ tm subterm v -/
theorem subterm_Abs (tm v t : term) :
  subterm tm (Abs v t) ↔ tm = Abs v t ∨ subterm tm t ∨ subterm tm v := by
  rw [subterm,rtc_end]
  apply or_congr_right
  constructor
  · rintro ⟨c,h,g⟩; cases g
    · exact .inl h
    · exact .inr h
  · rintro (h|h)
    · exact ⟨_,h,.abs_body⟩
    · exact ⟨_,h,.abs_var⟩

/- HOL4: ∀tm ty. tm has_type ty ⇒ ∀t. t subterm tm ⇒ welltyped t -/
theorem subterm_welltyped_helper :
  ∀ (tm : term) (ty : type), has_type tm ty → (∀ (t : term), subterm t tm → welltyped t) := by
  intro t u h
  induction h with
  | var => intro t h; rw [subterm_Var] at h; subst t; exact ⟨_,.var⟩
  | const => intro t h; rw [subterm_Const] at h; subst t; exact ⟨_,.const⟩
  | comb a b i j =>
    intro t h
    rcases (subterm_Comb ..).mp h with rfl|h|h
    · exact ⟨_,.comb a b⟩
    · exact i _ h
    · exact j _ h
  | abs a i =>
    intro t h
    rcases (subterm_Abs ..).mp h with rfl|h|h
    · exact ⟨_,.abs a⟩
    · exact i _ h
    · rw [subterm_Var] at h; subst t; exact ⟨_,.var⟩

/- HOL4: ∀t tm. welltyped tm ∧ t subterm tm ⇒ welltyped t -/
theorem subterm_welltyped :
  ∀ (t tm : term), welltyped tm ∧ subterm t tm → welltyped t := by
  rintro t u ⟨⟨_,h⟩,g⟩
  exact subterm_welltyped_helper _ _ h _ g

/- HOL4: (∀x2 x1. type_lt (Tyvar x1) (Tyvar x2) ⇔ x1 < x2) ∧ (∀_2 _1 _0. type_lt (Tyvar _0) (Tyapp _1 _2) ⇔ T) ∧
  (∀_5 _4 _3. type_lt (Tyapp _3 _4) (Tyvar _5) ⇔ F) ∧
  ∀x2 x1 args2 args1. type_lt (Tyapp x1 args1) (Tyapp x2 args2) ⇔ (mlstring_lt LEX LLEX type_lt) (x1,args1) (x2,args2) -/
end overloading_holSyntaxExtra

namespace Aux.M14PartA
open HOL mlstring holSyntaxLib overloading_holSyntax overloading_holSyntaxExtra

theorem null_nil {α : Type} {xs : List α} : NULL xs ↔ xs = [] := by
  cases xs <;> simp [NULL]

theorem null_inter_iff {α : Type} {xs ys : List α} :
    NULL (misc.list_inter xs ys) ↔ ∀ x ∈ xs, x ∉ ys := by
  rw [null_nil]
  have h (x : α) : x ∈ misc.list_inter xs ys ↔ x ∈ xs ∧ x ∈ ys :=
    Iff.of_eq (congrFun (misc.list_inter_set xs ys) x)
  constructor
  · intro e x hx hy
    have := (h x).mpr ⟨hx,hy⟩
    simp [e] at this
  · intro g
    cases e : misc.list_inter xs ys with
    | nil => rfl
    | cons a l =>
      obtain ⟨p,q⟩ := (h a).mp (by simp [e])
      exact False.elim (g a p q)

theorem exists_mem_iff {α : Type} {P : α → Prop} {l : List α} :
    EXISTS P l ↔ ∃ x, MEM x l ∧ P x := by
  induction l <;> simp_all [MEM,EXISTS]

theorem filter_mem_aux {α : Type} {P : α → Prop} {x : α} {l : List α} :
    x ∈ FILTER P l ↔ x ∈ l ∧ P x := by
  induction l with
  | nil => simp [FILTER]
  | cons a l ih => rw [FILTER]; split <;> simp_all <;> grind

theorem ll_aux {l r : List type} : type_lt_LLEX l r ↔ LLEX type_lt l r := by
  induction l generalizing r with
  | nil =>
    cases r <;> simp only [LLEX]
    · constructor <;> intro h <;> simp_all <;> cases h
    · exact ⟨fun _ => by simp, fun _ => .nil⟩
  | cons a l ih =>
    cases r with
    | nil => rw [LLEX]; exact iff_false_intro (by intro h; cases h)
    | cons b r =>
      rw [LLEX, ← ih]
      constructor
      · intro h; cases h <;> grind
      · split
        · exact fun _ => .head (by assumption)
        · split
          · next e => subst b; exact fun h => .tail h
          · exact False.elim

theorem ll_trans_aux (l : List type)
    (ih : ∀ x ∈ l, ∀ y, type_lt x y → ∀ z, type_lt y z → type_lt x z)
    (r : List type) (h : LLEX type_lt l r) (s : List type) (k : LLEX type_lt r s) :
    LLEX type_lt l s := by
  induction l generalizing r s with
  | nil => cases r <;> cases s <;> simp_all [LLEX]
  | cons x l i =>
    cases r with
    | nil => simp [LLEX] at h
    | cons y r =>
      cases s with
      | nil => simp [LLEX] at k
      | cons z s =>
        have f := ih x (.head _) y
        have g := i (fun a ha => ih a (.tail _ ha)) r
        simp only [LLEX] at h k ⊢
        grind

theorem to_total_aux {α : Type} (R : α → α → Prop) (h : StrongLinearOrder R) :
    TotOrd (TO_of_LinearOrder R) := by
  obtain ⟨⟨hi,ht⟩,hc⟩ := h
  unfold irreflexive at hi
  unfold transitive at ht
  unfold trichotomous at hc
  refine ⟨?_,?_,?_⟩ <;> intros <;> unfold TO_of_LinearOrder at * <;> grind

end Aux.M14PartA

namespace overloading_holSyntaxExtra
open HOL mlstring holSyntaxLib overloading_holSyntax _root_.Aux.M14PartA

theorem type_lt_thm :
  (∀ (x2 x1 : mlstring), type_lt (Tyvar x1) (Tyvar x2) ↔ mlstring_lt x1 x2) ∧
    (∀ (_2 : List type) (_1 _0 : mlstring), type_lt (Tyvar _0) (Tyapp _1 _2) ↔ True) ∧
    (∀ (_5 : mlstring) (_4 : List type) (_3 : mlstring), type_lt (Tyapp _3 _4) (Tyvar _5) ↔ False) ∧
    (∀ (x2 x1 : mlstring) (args2 args1 : List type), type_lt (Tyapp x1 args1) (Tyapp x2 args2) ↔
    LEX mlstring_lt (LLEX type_lt) (x1, args1) (x2, args2)) := by
  refine ⟨?_,?_,?_,?_⟩
  · intros; constructor
    · intro h; cases h; assumption
    · exact type_lt.tyvar
  · intros; exact iff_true_intro .tyvar_tyapp
  · intros; exact iff_false_intro (by intro h; cases h)
  · intros; constructor
    · intro h
      cases h with
      | tyapp_name h => exact Or.inl h
      | tyapp_args h => exact Or.inr ⟨rfl,ll_aux.mp h⟩
    · rintro (h|⟨e,h⟩)
      · exact .tyapp_name h
      · simp only at e; cases e; exact .tyapp_args (ll_aux.mpr h)

/- HOL4: (∀x2 x1 ty2 ty1. term_lt (Var x1 ty1) (Var x2 ty2) ⇔ (mlstring_lt LEX type_lt) (x1,ty1) (x2,ty2)) ∧
  (∀_3 _2 _1 _0. term_lt (Var _0 _1) (Const _2 _3) ⇔ T) ∧ (∀_7 _6 _5 _4. term_lt (Var _4 _5) (Comb _6 _7) ⇔ T) ∧
  (∀_9 _8 _11 _10. term_lt (Var _8 _9) (Abs _10 _11) ⇔ T) ∧
  (∀_15 _14 _13 _12. term_lt (Const _12 _13) (Var _14 _15) ⇔ F) ∧
  (∀x2 x1 ty2 ty1. term_lt (Const x1 ty1) (Const x2 ty2) ⇔ (mlstring_lt LEX type_lt) (x1,ty1) (x2,ty2)) ∧
  (∀_19 _18 _17 _16. term_lt (Const _16 _17) (Comb _18 _19) ⇔ T) ∧
  (∀_23 _22 _21 _20. term_lt (Const _20 _21) (Abs _22 _23) ⇔ T) ∧
  (∀_27 _26 _25 _24. term_lt (Comb _24 _25) (Var _26 _27) ⇔ F) ∧
  (∀_31 _30 _29 _28. term_lt (Comb _28 _29) (Const _30 _31) ⇔ F) ∧
  (∀t2 t1 s2 s1. term_lt (Comb s1 s2) (Comb t1 t2) ⇔ (term_lt LEX term_lt) (s1,s2) (t1,t2)) ∧
  (∀_35 _34 _33 _32. term_lt (Comb _32 _33) (Abs _34 _35) ⇔ T) ∧
  (∀_39 _38 _37 _36. term_lt (Abs _36 _37) (Var _38 _39) ⇔ F) ∧
  (∀_43 _42 _41 _40. term_lt (Abs _40 _41) (Const _42 _43) ⇔ F) ∧
  (∀_47 _46 _45 _44. term_lt (Abs _44 _45) (Comb _46 _47) ⇔ F) ∧
  ∀t2 t1 s2 s1. term_lt (Abs s1 s2) (Abs t1 t2) ⇔ (term_lt LEX term_lt) (s1,s2) (t1,t2) -/
theorem term_lt_thm :
  (∀ (x2 x1 : mlstring) (ty2 ty1 : type), term_lt (Var x1 ty1) (Var x2 ty2) ↔
    LEX mlstring_lt type_lt (x1, ty1) (x2, ty2)) ∧
    (∀ (_3 : type) (_2 : mlstring) (_1 : type) (_0 : mlstring), term_lt (Var _0 _1) (Const _2 _3) ↔ True) ∧
    (∀ (_7 _6 : term) (_5 : type) (_4 : mlstring), term_lt (Var _4 _5) (Comb _6 _7) ↔ True) ∧
    (∀ (_9 : type) (_8 : mlstring) (_11 _10 : term), term_lt (Var _8 _9) (Abs _10 _11) ↔ True) ∧
    (∀ (_15 : type) (_14 : mlstring) (_13 : type) (_12 : mlstring), term_lt (Const _12 _13) (Var _14 _15) ↔
    False) ∧ (∀ (x2 x1 : mlstring) (ty2 ty1 : type), term_lt (Const x1 ty1) (Const x2 ty2) ↔
    LEX mlstring_lt type_lt (x1, ty1) (x2, ty2)) ∧
    (∀ (_19 _18 : term) (_17 : type) (_16 : mlstring), term_lt (Const _16 _17) (Comb _18 _19) ↔ True) ∧
    (∀ (_23 _22 : term) (_21 : type) (_20 : mlstring), term_lt (Const _20 _21) (Abs _22 _23) ↔ True) ∧
    (∀ (_27 : type) (_26 : mlstring) (_25 _24 : term), term_lt (Comb _24 _25) (Var _26 _27) ↔ False) ∧
    (∀ (_31 : type) (_30 : mlstring) (_29 _28 : term), term_lt (Comb _28 _29) (Const _30 _31) ↔ False) ∧
    (∀ (t2 t1 s2 s1 : term), term_lt (Comb s1 s2) (Comb t1 t2) ↔ LEX term_lt term_lt (s1, s2) (t1, t2)) ∧
    (∀ (_35 _34 _33 _32 : term), term_lt (Comb _32 _33) (Abs _34 _35) ↔ True) ∧
    (∀ (_39 : type) (_38 : mlstring) (_37 _36 : term), term_lt (Abs _36 _37) (Var _38 _39) ↔ False) ∧
    (∀ (_43 : type) (_42 : mlstring) (_41 _40 : term), term_lt (Abs _40 _41) (Const _42 _43) ↔ False) ∧
    (∀ (_47 _46 _45 _44 : term), term_lt (Abs _44 _45) (Comb _46 _47) ↔ False) ∧
    (∀ (t2 t1 s2 s1 : term), term_lt (Abs s1 s2) (Abs t1 t2) ↔ LEX term_lt term_lt (s1, s2) (t1, t2)) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> intros
  all_goals first
    | exact iff_false_intro (by intro h; cases h)
    | exact iff_true_intro (by constructor)
    | exact ⟨by intro h; cases h; assumption, by intro h; constructor; exact h⟩
    | (simp only [LEX]; constructor
       · intro h; cases h <;> simp_all
       · rintro (h|⟨rfl,h⟩)
         · constructor; exact h
         · first | exact .comb_snd h | exact .abs_snd h)

/- HOL4: type_cmp t t = EQUAL -/
theorem type_cmp_refl (t : type) :
  type_cmp t t = EQUAL := by
  simp [type_cmp,TO_of_LinearOrder]

/- HOL4: term_cmp t t = EQUAL -/
theorem term_cmp_refl (t : term) :
  term_cmp t t = EQUAL := by
  simp [term_cmp,TO_of_LinearOrder]

/- HOL4: irreflexive type_lt -/
theorem irreflexive_type_lt :
  irreflexive type_lt := by
  intro t
  induction t using tyInd with
  | var => simp [type_lt_thm,mlstring_lt_nonrefl]
  | app n ts ih =>
    simp [type_lt_thm,LEX,mlstring_lt_nonrefl]
    induction ts with
    | nil => simp [LLEX]
    | cons t ts i =>
      have := ih t (.head _)
      simp [LLEX,this,i (fun a h => ih a (.tail _ h))]

/- HOL4: trichotomous type_lt -/
theorem trichotomous_type_lt :
  trichotomous type_lt := by
  intro x
  induction x using tyInd with
  | var a => intro y; cases y <;> simp [type_lt_thm]; grind [mlstring_lt_cases]
  | app a l ih =>
    intro y; cases y with
    | Tyvar => simp [type_lt_thm]
    | Tyapp b r =>
      rcases mlstring_lt_cases a b with rfl|h|h
      · simp [type_lt_thm,LEX,mlstring_lt_nonrefl]
        induction l generalizing r with
        | nil => cases r <;> simp [LLEX]
        | cons x l i =>
          cases r with
          | nil => simp [LLEX]
          | cons y r =>
            have h := ih x (.head _) y
            have g := i (fun a ha => ih a (.tail _ ha)) r
            simp [LLEX]; grind
      · exact .inl (.tyapp_name h)
      · exact .inr (.inl (.tyapp_name h))

/- HOL4: ∀x y. type_lt x y ⇒ ∀z. type_lt y z ⇒ type_lt x z -/
theorem transitive_type_lt :
  ∀ (x y : type), type_lt x y → (∀ (z : type), type_lt y z → type_lt x z) := by
  intro x
  induction x using tyInd with
  | var a =>
    intro y h z k
    cases y <;> cases z <;> simp_all [type_lt_thm] <;> grind [transitive_mlstring_lt,transitive]
  | app a l ih =>
    intro y h z k
    cases y <;> cases z <;> simp only [type_lt_thm,LEX] at h k ⊢ <;> try contradiction
    rcases h with h|⟨rfl,h⟩ <;> rcases k with k|⟨rfl,k⟩
    · exact Or.inl (transitive_mlstring_lt _ _ _ h k)
    · exact Or.inl h
    · exact Or.inl k
    · exact Or.inr ⟨rfl,ll_trans_aux l ih _ h _ k⟩

/- HOL4: StrongLinearOrder type_lt -/
theorem StrongLinearOrder_type_lt :
  StrongLinearOrder type_lt := by
  exact ⟨⟨irreflexive_type_lt,fun x y z h => transitive_type_lt x y h z⟩,trichotomous_type_lt⟩

/- HOL4: TotOrd type_cmp -/
theorem TotOrd_type_cmp :
  TotOrd type_cmp := by
  exact to_total_aux _ StrongLinearOrder_type_lt

/- HOL4: irreflexive term_lt -/
theorem irreflexive_term_lt :
  irreflexive term_lt := by
  intro x
  induction x <;> simp_all [term_lt_thm,LEX,mlstring_lt_nonrefl,irreflexive_type_lt _]

/- HOL4: trichotomous term_lt -/
theorem trichotomous_term_lt :
  trichotomous term_lt := by
  intro x
  have ht := trichotomous_type_lt
  unfold trichotomous at ht
  induction x <;> intro y <;> cases y <;> simp [term_lt_thm,LEX] <;> grind [mlstring_lt_cases]

/- HOL4: ∀x y. term_lt x y ⇒ ∀z. term_lt y z ⇒ term_lt x z -/
theorem transitive_term_lt :
  ∀ (x y : term), term_lt x y → (∀ (z : term), term_lt y z → term_lt x z) := by
  intro x
  have ht := transitive_mlstring_lt
  unfold transitive at ht
  induction x <;> intro y h z k <;> cases y <;> cases z <;> simp only [term_lt_thm,LEX] at h k ⊢ <;> first | contradiction | trivial | grind [transitive_type_lt]

/- HOL4: StrongLinearOrder term_lt -/
theorem StrongLinearOrder_term_lt :
  StrongLinearOrder term_lt := by
  exact ⟨⟨irreflexive_term_lt,fun x y z h => transitive_term_lt x y h z⟩,trichotomous_term_lt⟩

/- HOL4: TotOrd term_cmp -/
theorem TotOrd_term_cmp :
  TotOrd term_cmp := by
  exact to_total_aux _ StrongLinearOrder_term_lt

/- HOL4: StrongLinearOrder R ⇒ irreflexive R -/
theorem StrongLinearOrder_irreflexive {α : Type} [Nonempty α] (R : α → α → Prop) :
  StrongLinearOrder R → irreflexive R := by
  exact fun h => h.1.1

/- HOL4: ∀R. irreflexive R ⇒ irreflexive (LLEX R) -/
theorem LLEX_irreflexive {α : Type} [Nonempty α] :
  ∀ (R : α → α → Prop), irreflexive R → irreflexive (LLEX R) := by
  intro R h l
  induction l <;> simp_all [LLEX,irreflexive]

/- HOL4: ∀t1 t2.  type_cmp t1 t2 =
    case (t1,t2) of
    | (Tyvar x1, Tyvar x2) => mlstring$compare x1 x2
    | (Tyvar _, _) => LESS
    | (_, Tyvar _) => GREATER
    | (Tyapp x1 a1, Tyapp x2 a2) => pair_cmp mlstring$compare (list_cmp type_cmp) (x1,a1) (x2,a2) -/
end overloading_holSyntaxExtra

namespace Aux.M14PartA
open HOL mlstring holSyntaxLib overloading_holSyntax overloading_holSyntaxExtra

theorem mlTO : mlstring.compare = TO_of_LinearOrder mlstring_lt := by
  funext x y
  have h := TotOrd_compare.1 x y
  unfold TO_of_LinearOrder mlstring_lt
  cases e : mlstring.compare x y <;> simp_all

theorem listTO (l r : List type) :
    TO_of_LinearOrder (LLEX type_lt) l r = list_cmp type_cmp l r := by
  induction l generalizing r with
  | nil => cases r <;> simp [TO_of_LinearOrder,LLEX,list_cmp,list_compare]
  | cons a l ih =>
    cases r with
    | nil => simp [TO_of_LinearOrder,LLEX,list_cmp,list_compare]
    | cons b r =>
      simp only [list_cmp,list_compare,← ih]
      simp [type_cmp,TO_of_LinearOrder,LLEX]
      grind [irreflexive_type_lt,irreflexive]

theorem flipTO {α : Type} {c : α → α → ordering} (h : TotOrd c) (x y : α) :
    flip_ord (c x y) = c y x := by
  have a := h.2.1 x y
  have b := h.2.1 y x
  cases e : c x y <;> cases f : c y x <;> simp_all [flip_ord,invert_comparison]

theorem cmpTrans {α : Type} {c : α → α → ordering} (h : TotOrd c) (x y z : α)
    (p : c x y ≠ GREATER ∧ c y z ≠ GREATER) :
    c x z ≠ GREATER ∧ (c x y = LESS ∨ c y z = LESS → c x z = LESS) := by
  have a := h.1 x y
  have b := h.1 y z
  have d := h.2.2 x y z
  cases e : c x y <;> cases f : c y z <;> grind

theorem flipLex {a b c d : ordering} (h : flip_ord a = c) (k : flip_ord b = d) :
    flip_ord (if a ≠ EQUAL then a else b) = if c ≠ EQUAL then c else d := by
  subst c d
  cases a <;> rfl

theorem distinct_filter {α β : Type} (f : α → β) (p : α → Prop) {l : List α}
    (h : ALL_DISTINCT (MAP f l)) : ALL_DISTINCT (MAP f (FILTER p l)) := by
  induction l with
  | nil => trivial
  | cons a l ih =>
    simp only [MAP,List.map_cons,ALL_DISTINCT] at h
    rw [FILTER]
    split
    · rw [MAP,List.map_cons,ALL_DISTINCT]
      exact ⟨fun m => h.1 (List.mem_map.mpr (by
        obtain ⟨b,hb,e⟩ := List.mem_map.mp m
        exact ⟨b,(filter_mem_aux.mp hb).1,e⟩)),ih h.2⟩
    · exact ih h.2

theorem filter_self_aux {α : Type} {l : List α} {p : α → Prop}
    (h : ∀ a ∈ l, p a) : FILTER p l = l := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [FILTER, if_pos (h a (.head _)),ih (fun b m => h b (.tail _ m))]

end Aux.M14PartA

namespace overloading_holSyntaxExtra
open HOL mlstring holSyntaxLib overloading_holSyntax _root_.Aux.M14PartA

theorem type_cmp_thm :
  ∀ (t1 t2 : type), type_cmp t1 t2 = (match (t1, t2) with
      | (Tyvar x1, Tyvar x2) => mlstring.compare x1 x2
      | (Tyvar x1, Tyapp v12 v13) => LESS
      | (Tyapp x1' a1, Tyvar v14) => GREATER
      | (Tyapp x1' a1, Tyapp x2' a2) => pair_cmp mlstring.compare (list_cmp type_cmp) (x1', a1) (x2', a2)) := by
  intro a b
  cases a <;> cases b <;>
    simp [type_cmp,TO_of_LinearOrder,type_lt_thm,mlTO,pair_cmp,pair_compare,LEX]
  rename_i x l y r
  have t := listTO l r
  simp [type_cmp, TO_of_LinearOrder,list_cmp] at t
  grind [mlstring_lt_nonrefl]

/- HOL4: ∀P.
      (∀t1 t2.
        (∀x1 a1 x2 a2 x y.
          t1 = Tyapp x1 a1 ∧
          t2 = Tyapp x2 a2 ∧
          MEM x a1 ∧ MEM y a2 ⇒
          P x y)
        ⇒ P t1 t2)
      ⇒ ∀t1 t2. P t1 t2 -/
theorem type_cmp_ind :
  ∀ (P : type → type → Prop), (∀ (t1 t2 : type), (∀ (x1 : mlstring) (a1 : List type) (x2 : mlstring) (a2 :
    List type) (x y : type), t1 = Tyapp x1 a1 ∧ t2 = Tyapp x2 a2 ∧ MEM x a1 ∧
    MEM y a2 → P x y) → P t1 t2) → (∀ (t1 t2 : type), P t1 t2) := by
  intro P f x
  induction x using tyInd with
  | var => intro y; apply f; simp
  | app n ts ih =>
    intro y; apply f
    rintro _ _ _ _ a b ⟨e,_,h,_⟩
    cases e
    exact ih _ h b

/- HOL4: ∀t1 t2. term_cmp t1 t2 =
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
    | (_, Abs _ _) => GREATER -/
theorem term_cmp_thm :
  ∀ (t1 t2 : term), term_cmp t1 t2 = (match (t1, t2) with
      | (Var x1 ty1, Var x2 ty2) => pair_cmp mlstring.compare type_cmp (x1, ty1) (x2, ty2)
      | (Var x1 ty1, Const v52 v53) => LESS
      | (Var x1 ty1, Comb v54 v55) => LESS
      | (Var x1 ty1, Abs v56 v57) => LESS
      | (Const x1' ty1', Var v66 v67) => GREATER
      | (Const x1' ty1', Const x2' ty2') => pair_cmp mlstring.compare type_cmp (x1', ty1') (x2', ty2')
      | (Const x1' ty1', Comb v70 v71) => LESS
      | (Const x1' ty1', Abs v72 v73) => LESS
      | (Comb s1 t1, Var v82 v83) => GREATER
      | (Comb s1 t1, Const v84 v85) => GREATER
      | (Comb s1 t1, Comb s2 t2) => pair_cmp term_cmp term_cmp (s1, t1) (s2, t2)
      | (Comb s1 t1, Abs v88 v89) => LESS
      | (Abs s1' t1', Var v98 v99) => GREATER
      | (Abs s1' t1', Const v100 v101) => GREATER
      | (Abs s1' t1', Comb v102 v103) => GREATER
      | (Abs s1' t1', Abs s2' t2') => pair_cmp term_cmp term_cmp (s1', t1') (s2', t2')) := by
  intro a b
  cases a <;> cases b <;>
    simp [term_cmp,type_cmp,TO_of_LinearOrder,term_lt_thm,mlTO,pair_cmp,pair_compare,LEX] <;>
    (rename_i x a y b; by_cases h : x = y
     · subst y; simp [mlstring_lt_nonrefl,irreflexive_term_lt _]
     · simp [h]; split <;> rfl)

/- HOL4: ∀P.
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
  ∀ (P : term → term → Prop), (∀ (t1 t2 : term), (∀ (x1 y1 x2 y2 : term), t1 = Comb x1 y1 ∧
    t2 = Comb x2 y2 → P x1 x2) ∧ (∀ (x1 y1 x2 y2 : term), t1 = Comb x1 y1 ∧ t2 = Comb x2 y2 → P y1 y2) ∧
    (∀ (x1 y1 x2 y2 : term), t1 = Abs x1 y1 ∧ t2 = Abs x2 y2 → P x1 x2) ∧
    (∀ (x1 y1 x2 y2 : term), t1 = Abs x1 y1 ∧ t2 = Abs x2 y2 → P y1 y2) → P t1 t2) → (∀ (t1 t2 : term), P t1 t2) := by
  intro P f t
  induction t <;> intro u <;> apply f <;> simp <;> grind

/- HOL4: ∀env tp. ALPHAVARS env tp ⇒ ordav env (FST tp) (SND tp) = EQUAL -/
theorem ALPHAVARS_ordav :
  ∀ (env : List (term × term)) (tp : term × term), ALPHAVARS env tp →
    ordav env (Prod.fst tp) (Prod.snd tp) = EQUAL := by
  intro e p
  rcases p with ⟨x,y⟩
  induction e with
  | nil => simp [ALPHAVARS,ordav]; rintro rfl; exact term_cmp_refl _
  | cons p e ih =>
    cases p
    simp only [ALPHAVARS,Prod.mk.injEq,ordav] at *
    grind

/- HOL4: ∀env t1 t2. ordav env t1 t2 = EQUAL ⇒ ALPHAVARS env (t1,t2) -/
theorem ordav_ALPHAVARS :
  ∀ (env : List (term × term)) (t1 t2 : term), ordav env t1 t2 = EQUAL → ALPHAVARS env (t1, t2) := by
  intro e x y
  induction e with
  | nil => simp [ALPHAVARS,ordav,term_cmp,TO_of_LinearOrder]; split <;> simp_all
  | cons p e ih =>
    cases p
    simp only [ALPHAVARS,Prod.mk.injEq,ordav]
    grind

/- HOL4: ∀env t1 t2. ALPHAVARS env (t1,t2) ⇔ ordav env t1 t2 = EQUAL -/
theorem ALPHAVARS_eq_ordav :
  ∀ (env : List (term × term)) (t1 t2 : term), ALPHAVARS env (t1, t2) ↔ ordav env t1 t2 = EQUAL := by
  exact fun e x y => ⟨ALPHAVARS_ordav e (x,y), ordav_ALPHAVARS e x y⟩

/- HOL4: ∀env tp. RACONV env tp ⇒ orda env (FST tp) (SND tp) = EQUAL -/
theorem RACONV_orda :
  ∀ (env : List (term × term)) (tp : term × term), overloading_holSyntax.RACONV env tp →
    orda env (Prod.fst tp) (Prod.snd tp) = EQUAL := by
  intro e p h
  induction h with
  | var a => rw [orda]; split; · rfl
             exact ALPHAVARS_ordav _ _ a
  | const => rw [orda]; simp [term_cmp_refl]
  | comb _ _ i j => simp only at i j; rw [orda]; simp [i,j]
  | abs e _ i => simp only at i; rw [orda]; simp [e,type_cmp_refl,i]

/- HOL4: ∀env t1 t2. orda env t1 t2 = EQUAL ⇒ RACONV env (t1,t2) -/
theorem orda_RACONV :
  ∀ (env : List (term × term)) (t1 t2 : term), orda env t1 t2 = EQUAL → overloading_holSyntax.RACONV env (t1, t2) := by
  intro e x
  induction x generalizing e <;> intro y h <;> rw [orda.eq_def] at h <;> split at h
  all_goals try (obtain ⟨rfl,rfl⟩ := ‹_ ∧ _›; exact ACONV_REFL _)
  all_goals cases y <;> simp only [ne_eq] at h
  all_goals try contradiction
  · exact .var (ordav_ALPHAVARS _ _ _ h)
  · simp [term_cmp,TO_of_LinearOrder] at h
    split at h <;> simp_all
    all_goals subst_vars; exact .const
  · split at h
    · contradiction
    · apply overloading_holSyntax.RACONV.comb <;> grind
  · split at h
    · contradiction
    · apply overloading_holSyntax.RACONV.abs
      · simp [type_cmp,TO_of_LinearOrder] at *; grind
      · grind

/- HOL4: ∀env t1 t2. RACONV env (t1,t2) ⇔ orda env t1 t2 = EQUAL -/
theorem RACONV_eq_orda :
  ∀ (env : List (term × term)) (t1 t2 : term), overloading_holSyntax.RACONV env (t1, t2) ↔ orda env t1 t2 = EQUAL := by
  exact fun e x y => ⟨RACONV_orda e (x,y),orda_RACONV e x y⟩

/- HOL4: ∀t1 t2. ACONV t1 t2 = (orda [] t1 t2 = EQUAL) -/
theorem ACONV_eq_orda :
  ∀ (t1 t2 : term), ACONV t1 t2 ↔ orda [] t1 t2 = EQUAL := by
  exact RACONV_eq_orda []

/- HOL4: ∀env x y. ordav env x y =
      case FILTER (λ(x',y'). x' = x ∨ y' = y) env of
      | [] => term_cmp x y
      | ((x',y')::_) => if x' = x then if y' = y then EQUAL else LESS else GREATER -/
theorem ordav_FILTER :
  ∀ (env : List (term × term)) (x y : term), ordav env x y = (match FILTER ((fun (x', y') => x' = x ∨
    y' = y) : term × term → Prop) env with
      | [] => term_cmp x y
      | (x', y') :: v1 => if x' = x then if y' = y then EQUAL else LESS else GREATER) := by
  intro e x y
  induction e with
  | nil => simp [FILTER, ordav]
  | cons p e ih =>
    cases p
    rw [FILTER,ordav]
    split <;> simp_all <;> grind

/- HOL4: ∀env v1 v2. flip_ord (ordav env v1 v2) = ordav (MAP (λ(x,y). (y,x)) env) v2 v1 -/
theorem ordav_sym :
  ∀ (env : List (term × term)) (v1 v2 : term), flip_ord (ordav env v1 v2) = ordav (MAP ((fun (x, y) => (y,
    x)) : term × term → term × term) env) v2 v1 := by
  intro e x y
  induction e with
  | nil => exact flipTO TotOrd_term_cmp x y
  | cons p e ih =>
    cases p
    simp only [MAP,List.map_cons,ordav] at *
    grind [invert_comparison]

/- HOL4: ∀env t1 t2. flip_ord (orda env t1 t2) = orda (MAP (λ(x,y). (y,x)) env) t2 t1 -/
theorem orda_sym :
  ∀ (env : List (term × term)) (t1 t2 : term), flip_ord (orda env t1 t2) = orda (MAP ((fun (x, y) => (y,
    x)) : term × term → term × term) env) t2 t1 := by
  intro e x
  induction x generalizing e <;> intro y <;> rw [orda.eq_def,orda.eq_def]
  all_goals
    split
    · obtain ⟨rfl,rfl⟩ := ‹_ ∧ _›; simp [flip_ord,invert_comparison,MAP]
    · rw [if_neg (by simp [MAP] at *; grind)]
      cases y <;> simp only <;> first | rfl | apply ordav_sym | apply flipTO TotOrd_term_cmp | skip
      all_goals
        simp only [MAP,List.map_cons] at *
        apply flipLex
        · first | apply flipTO TotOrd_type_cmp | solve_by_elim
        · solve_by_elim

/- HOL4: antisymmetric alpha_lt -/
theorem antisymmetric_alpha_lt :
  antisymmetric alpha_lt := by
  intro x y h k
  have f := orda_sym [] x y
  unfold alpha_lt at *
  rw [h] at f
  change GREATER = orda [] y x at f
  simp [k] at f

/- HOL4: ∀env t1 t2. orda env t1 t2 =
      case (t1,t2) of
      | (Var _ _, Var _ _) => ordav env t1 t2
      | (Const _ _, Const _ _) => term_cmp t1 t2
      | (Comb s1 t1, Comb s2 t2) =>
        (let c = orda env s1 s2 in
           if c ≠ EQUAL then c else orda env t1 t2)
      | (Abs s1 t1, Abs s2 t2) =>
        (let c = type_cmp (typeof s1) (typeof s2) in
           if c ≠ EQUAL then c else orda ((s1,s2)::env) t1 t2)
      | (Var _ _, _) => LESS
      | (_, Var _ _) => GREATER
      | (Const _ _, _) => LESS
      | (_, Const _ _) => GREATER
      | (Comb _ _, _) => LESS
      | (_, Comb _ _) => GREATER -/
theorem orda_thm :
  ∀ (env : List (term × term)) (t1 t2 : term), orda env t1 t2 = (match t1, t2 with
      | Var _ _, Var _ _ => ordav env t1 t2
      | Const _ _, Const _ _ => term_cmp t1 t2
      | Comb s1 u1, Comb s2 u2 =>
        let c := orda env s1 s2
        if c ≠ EQUAL then c else orda env u1 u2
      | Abs s1 u1, Abs s2 u2 =>
        let c := type_cmp (typeof s1) (typeof s2)
        if c ≠ EQUAL then c else orda ((s1, s2) :: env) u1 u2
      | Var _ _, _ => LESS
      | _, Var _ _ => GREATER
      | Const _ _, _ => LESS
      | _, Const _ _ => GREATER
      | Comb _ _, _ => LESS
      | _, Comb _ _ => GREATER) := by
  intro e x y
  rw [orda.eq_def]
  split
  · next h =>
      obtain ⟨rfl,rfl⟩ := h
      cases x with
      | Var | Const => simp [ordav,term_cmp_refl]
      | Comb a b => simp [(ACONV_eq_orda _ _).mp (ACONV_REFL a),(ACONV_eq_orda _ _).mp (ACONV_REFL b)]
      | Abs a b =>
        simp [type_cmp_refl]
        exact (RACONV_orda _ (b,b) (RACONV_REFL b [(a,a)] (by simp [EVERY,UNCURRY]))).symm
  · rfl

/- HOL4: ∀t1 t2 t3 env1 env2.
    ordav env1 t1 t2 ≠ GREATER ∧
    ordav env2 t2 t3 ≠ GREATER ∧
    MAP SND env1 = MAP FST env2
    ⇒ ordav (ZIP (MAP FST env1, MAP SND env2)) t1 t3 ≠ GREATER ∧
      (ordav env1 t1 t2 = LESS ∨ ordav env2 t2 t3 = LESS ⇒
       ordav (ZIP (MAP FST env1, MAP SND env2)) t1 t3 = LESS) -/
theorem ordav_lx_trans :
  ∀ (t1 t2 t3 : term) (env1 env2 : List (term × term)), ordav env1 t1 t2 ≠ GREATER ∧
    ordav env2 t2 t3 ≠ GREATER ∧ MAP Prod.snd env1 = MAP Prod.fst env2 →
    ordav (ZIP (MAP Prod.fst env1, MAP Prod.snd env2)) t1 t3 ≠ GREATER ∧
    (ordav env1 t1 t2 = LESS ∨ ordav env2 t2 t3 = LESS →
    ordav (ZIP (MAP Prod.fst env1, MAP Prod.snd env2)) t1 t3 = LESS) := by
  intro x y z e
  induction e with
  | nil =>
    intro d; cases d
    · simpa [ordav,ZIP,MAP] using (cmpTrans TotOrd_term_cmp x y z)
    · simp [MAP]
  | cons p e ih =>
    intro l; cases l with
    | nil => simp [MAP]
    | cons q d =>
      rcases q with ⟨b,c⟩
      rcases p with ⟨a,v⟩
      simp only [MAP,List.map_cons,List.cons.injEq,ZIP,ordav] at *
      grind

/- HOL4: p::ZIP(MAP FST l1,MAP SND l2) =
    ZIP (MAP FST ((FST p,v2)::l1), MAP SND ((v2,SND p)::l2)) -/
theorem undo_zip_map_fst {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (p : β × γ) (l1 : List (β ×
    α)) (l2 : List (α × γ)) (v2 : α) :
  p :: ZIP (MAP Prod.fst l1, MAP Prod.snd l2) = ZIP (MAP Prod.fst ((Prod.fst p, v2) :: l1),
    MAP Prod.snd ((v2, Prod.snd p) :: l2)) := by
  simp [MAP,ZIP]

/- HOL4: ∀env1 t1 t2 env2 t3.
    orda env1 t1 t2 ≠ GREATER ∧
    orda env2 t2 t3 ≠ GREATER ∧
    MAP SND env1 = MAP FST env2
    ⇒ orda (ZIP (MAP FST env1, MAP SND env2)) t1 t3 ≠ GREATER ∧
      (orda env1 t1 t2 = LESS ∨ orda env2 t2 t3 = LESS ⇒
       orda (ZIP (MAP FST env1, MAP SND env2)) t1 t3 = LESS) -/
end overloading_holSyntaxExtra

namespace Aux.M14PartA
open HOL mlstring holSyntaxLib overloading_holSyntax overloading_holSyntaxExtra

def ordered3 (a b c : ordering) := a ≠ GREATER ∧ b ≠ GREATER →
    c ≠ GREATER ∧ (a = LESS ∨ b = LESS → c = LESS)

theorem lexTrans {a b c d e f : ordering} (p : ordered3 a b c) (q : ordered3 d e f) :
    ordered3 (if a ≠ EQUAL then a else d) (if b ≠ EQUAL then b else e)
      (if c ≠ EQUAL then c else f) := by
  cases a <;> cases b <;> cases c <;> simp_all [ordered3] <;> grind

end Aux.M14PartA

namespace overloading_holSyntaxExtra
open HOL mlstring holSyntaxLib overloading_holSyntax _root_.Aux.M14PartA

theorem orda_lx_trans :
  ∀ (env1 : List (term × term)) (t1 t2 : term) (env2 : List (term × term)) (t3 : term),
    orda env1 t1 t2 ≠ GREATER ∧ orda env2 t2 t3 ≠ GREATER ∧
    MAP Prod.snd env1 = MAP Prod.fst env2 → orda (ZIP (MAP Prod.fst env1,
    MAP Prod.snd env2)) t1 t3 ≠ GREATER ∧ (orda env1 t1 t2 = LESS ∨ orda env2 t2 t3 = LESS →
    orda (ZIP (MAP Prod.fst env1, MAP Prod.snd env2)) t1 t3 = LESS) := by
  have aux : ∀ (e : List (term × term)) (x y : term) (d : List (term × term)) (z : term),
      MAP Prod.snd e = MAP Prod.fst d →
      ordered3 (orda e x y) (orda d y z) (orda (ZIP (MAP Prod.fst e, MAP Prod.snd d)) x z) := by
    intro e x
    induction x generalizing e <;> intro y d z k <;> cases y <;> cases z <;>
      rw [orda_thm e,orda_thm d,orda_thm (ZIP _)] <;> dsimp only
    all_goals try solve | simp [ordered3]
    · exact fun h => ordav_lx_trans _ _ _ _ _ ⟨h.1,h.2,k⟩
    · exact cmpTrans TotOrd_term_cmp _ _ _
    · rename_i a b ia ib l r m n
      exact lexTrans (ia e l d m k) (ib e r d n k)
    · rename_i a b ia ib l r m n
      apply lexTrans (cmpTrans TotOrd_type_cmp _ _ _)
      simpa only [MAP,List.map_cons,ZIP] using ib ((a,l)::e) r ((l,m)::d) n (by simp [MAP] at *; exact k)
  exact fun e x y d z h => aux e x y d z h.2.2 ⟨h.1,h.2.1⟩

/- HOL4: transitive alpha_lt -/
theorem transitive_alpha_lt :
  transitive alpha_lt := by
  intro x y z h k
  unfold alpha_lt at *
  simpa [ZIP,MAP] using (orda_lx_trans [] x y [] z ⟨by simp [h],by simp [k],rfl⟩).2 (.inl h)

/- HOL4: ∀x y z.
    (ACONV x y ∧ alpha_lt y z ⇒ alpha_lt x z) ∧
    (alpha_lt x y ∧ ACONV y z ⇒ alpha_lt x z) -/
theorem alpha_lt_trans_ACONV :
  ∀ (x y z : term), (ACONV x y ∧ alpha_lt y z → alpha_lt x z) ∧ (alpha_lt x y ∧ ACONV y z → alpha_lt x z) := by
  intro x y z
  simp only [ACONV_eq_orda,alpha_lt]
  constructor <;> rintro ⟨h,k⟩ <;>
    simpa [ZIP,MAP] using (orda_lx_trans [] x y [] z ⟨by simp [h],by simp [k],rfl⟩).2 (by simp [h,k])

/- HOL4: ∀x. ¬alpha_lt x x -/
theorem alpha_lt_not_refl :
  ∀ (x : term), ¬ alpha_lt x x := by
  intro x; unfold alpha_lt; rw [(ACONV_eq_orda _ _).mp (ACONV_REFL x)]; simp

/- HOL4: ∀env p. RACONV env p
            ⇒ ∀x ty. VFREE_IN (Var x ty) (FST p) ∧
                     ¬(∃y. MEM (Var x ty,y) env) ⇔
                     VFREE_IN (Var x ty) (SND p) ∧
                     ¬(∃y. MEM (y,Var x ty) env) -/
theorem VFREE_IN_RACONV :
  ∀ (env : List (term × term)) (p : term × term), overloading_holSyntax.RACONV env p →
    (∀ (x : mlstring) (ty : type), VFREE_IN (Var x ty) (Prod.fst p) ∧
    ¬ (∃ (y : term), MEM (Var x ty, y) env) ↔ VFREE_IN (Var x ty) (Prod.snd p) ∧
    ¬ (∃ (y : term), MEM (y, Var x ty) env)) := by
  intro e p h
  induction h with
  | @var e a b c d h =>
    intro x t
    simp only [VFREE_IN,MEM]
    induction e with
    | nil => simp [ALPHAVARS] at h; simp [h]
    | cons p e ih =>
      cases p
      simp only [ALPHAVARS, List.mem_cons,Prod.mk.injEq] at *
      grind
  | const => simp [VFREE_IN]
  | comb _ _ i j => intro x t; specialize i x t; specialize j x t; simp only [VFREE_IN] at *; grind
  | abs _ _ i =>
    intro x t; specialize i x t
    simp only [MEM,List.mem_cons,Prod.mk.injEq,VFREE_IN] at *
    grind

/- HOL4: ∀s t x ty. ACONV s t ⇒ (VFREE_IN (Var x ty) s ⇔ VFREE_IN (Var x ty) t) -/
theorem VFREE_IN_ACONV :
  ∀ (s t : term) (x : mlstring) (ty : type), ACONV s t → (VFREE_IN (Var x ty) s ↔ VFREE_IN (Var x ty) t) := by
  intro s t x u h
  simpa [MEM] using VFREE_IN_RACONV [] (s,t) h x u

/- HOL4: ∀t1 t2. VFREE_IN t1 t2 ⇒ t1 subterm t2 -/
theorem VFREE_IN_subterm :
  ∀ (t1 t2 : term), VFREE_IN t1 t2 → subterm t1 t2 := by
  intro x t
  induction t with
  | Var | Const => intro h; simp only [VFREE_IN] at h; subst x; exact .refl _
  | Comb => rw [VFREE_IN,subterm_Comb]; grind
  | Abs => rw [VFREE_IN,subterm_Abs]; grind

/- HOL4: hypset_ok [] -/
theorem hypset_ok_nil :
  hypset_ok [] := by
  trivial

/- HOL4: ∀p. hypset_ok [p] -/
theorem hypset_ok_sing :
  ∀ (p : term), hypset_ok [p] := by
  intro p; simp [hypset_ok,SORTED]

/- HOL4: hypset_ok (h::hs) ⇔
    EVERY (alpha_lt h) hs ∧ hypset_ok hs -/
end overloading_holSyntaxExtra

namespace Aux.M14PartA
open HOL mlstring holSyntaxLib overloading_holSyntax overloading_holSyntaxExtra

theorem elIn {a : Type} [Nonempty a] {l : List a} {n : Nat} (h : n < l.length) : EL n l ∈ l := by
  induction l generalizing n with
  | nil => simp at h
  | cons x l ih => cases n <;> simp [EL,HD,TL] at *; exact Or.inr (ih h)

theorem gtAlpha {x y : term} (h : alpha_lt x y) : orda [] y x = GREATER := by
  have k := orda_sym [] x y
  unfold alpha_lt at h
  rw [h] at k
  exact k.symm

end Aux.M14PartA

namespace overloading_holSyntaxExtra
open HOL mlstring holSyntaxLib overloading_holSyntax _root_.Aux.M14PartA

theorem hypset_ok_cons (h : term) (hs : List term) :
  hypset_ok (h :: hs) ↔ EVERY (alpha_lt h) hs ∧ hypset_ok hs := by
  induction hs generalizing h with
  | nil => simp [hypset_ok,EVERY,SORTED]
  | cons a l ih =>
    change alpha_lt h a ∧ hypset_ok (a::l) ↔ (alpha_lt h a ∧ EVERY (alpha_lt h) l) ∧ hypset_ok (a::l)
    rw [ih a]
    simp only [every_iff]
    grind [transitive_alpha_lt,transitive]

/- HOL4: ∀h. hypset_ok h ⇒ ALL_DISTINCT h -/
theorem hypset_ok_ALL_DISTINCT :
  ∀ (h : List term), hypset_ok h → ALL_DISTINCT h := by
  intro l
  induction l <;> simp_all [ALL_DISTINCT,hypset_ok_cons,every_iff] <;> grind [alpha_lt_not_refl]

/- HOL4: ∀h1 h2.  hypset_ok h1 ∧ hypset_ok h2 ⇒
            ((h1 = h2) ⇔ (set h1 = set h2)) -/
theorem hypset_ok_eq :
  ∀ (h1 h2 : List term), hypset_ok h1 ∧ hypset_ok h2 → (h1 = h2 ↔ LIST_TO_SET h1 = LIST_TO_SET h2) := by
  intro l
  have sets (l r : List term) : LIST_TO_SET l = LIST_TO_SET r ↔ ∀ x, x ∈ l ↔ x ∈ r := by
    exact ⟨fun h x => Iff.of_eq (congrFun h x),fun h => funext fun x => propext (h x)⟩
  induction l with
  | nil => intro r; cases r <;> simp [sets]; rename_i a l; intros _ _; exact ⟨a,by simp⟩
  | cons x l ih =>
    intro r; cases r with
    | nil => simp [sets]; intros _ _; exact ⟨x,by simp⟩
    | cons y r =>
      simp only [hypset_ok_cons,every_iff,sets,List.mem_cons,List.cons.injEq] at *
      rintro ⟨⟨a,b⟩,c,d⟩
      constructor
      · grind
      · intro h
        have g := h x
        have f := h y
        have e : x = y := by grind [antisymmetric_alpha_lt,antisymmetric]
        subst y
        refine ⟨rfl,(ih r ⟨b,d⟩).mpr ?_⟩
        grind [alpha_lt_not_refl]

/- HOL4: ∀L1 L2. hypset_ok (L1 ++ L2) ⇔ hypset_ok L1 ∧ hypset_ok L2 ∧ (L1 = [] ∨ L2 = [] ∨ alpha_lt (LAST L1) (HD L2)) -/
theorem hypset_ok_append :
  ∀ (L1 L2 : List term), hypset_ok (L1 ++ L2) ↔ hypset_ok L1 ∧ hypset_ok L2 ∧
    (L1 = [] ∨ L2 = [] ∨ alpha_lt (LAST L1) (HD L2)) := by
  intro l r
  induction l with
  | nil => simp [hypset_ok_nil]
  | cons x l ih =>
    unfold hypset_ok at *
    cases l with
    | nil => cases r <;> simp [SORTED,LAST,HD,and_comm]
    | cons a l =>
      simp only [List.cons_append,SORTED,LAST] at *
      grind

/- HOL4: ∀ls. hypset_ok ls ⇔ ∀m n. m < n ∧ n < LENGTH ls ⇒ alpha_lt ls❲m❳ ls❲n❳ -/
theorem hypset_ok_el_less :
  ∀ (ls : List term), hypset_ok ls ↔ (∀ (m n : Nat), m < n ∧ n < LENGTH ls → alpha_lt (EL m ls) (EL n ls)) := by
  intro l
  unfold hypset_ok
  induction l with
  | nil => simp [LENGTH,SORTED]
  | cons x l ih =>
    constructor
    · intro h m n p
      have a := (hypset_ok_cons x l).mp h
      cases n with
      | zero => omega
      | succ n =>
        simp [LENGTH] at p
        cases m with
        | zero =>
          simp [EL,HD,TL]
          exact every_iff.mp a.1 _ (elIn p.2)
        | succ m =>
          simp [EL,TL]
          exact ih.mp a.2 m n ⟨by omega,p.2⟩
    · intro h
      have t := ih.mpr fun m n p => by
        simpa [EL,TL] using h (m+1) (n+1) (by simp [LENGTH] at *; omega)
      cases l with
      | nil => trivial
      | cons y l => exact ⟨by simpa [EL,HD,TL] using h 0 1 (by simp [LENGTH]),t⟩

/- HOL4: ∀ls. term_union ls ls = ls -/
theorem term_union_idem :
  ∀ (ls : List term), term_union ls ls = ls := by
  intro l
  induction l with
  | nil => simp [term_union]
  | cons a l ih => rw [term_union,if_pos ((ACONV_eq_orda _ _).mp (ACONV_REFL a)),ih]

/- HOL4: (∀l2. term_union [] l2 = l2) ∧
    (∀l1. term_union l1 [] = l1) ∧
    (∀h1 t1 h2 t2.
          term_union (h1::t1) (h2::t2) =
          case orda [] h1 h2 of
          | EQUAL =>   h1::term_union t1 t2
          | LESS =>    h1::term_union t1 (h2::t2)
          | GREATER => h2::term_union (h1::t1) t2) -/
theorem term_union_thm :
  (∀ (l2 : List term), term_union [] l2 = l2) ∧ (∀ (l1 : List term), term_union l1 [] = l1) ∧
    (∀ (h1 : term) (t1 : List term) (h2 : term) (t2 : List term),
    term_union (h1 :: t1) (h2 :: t2) = (match orda [] h1 h2 with
      | LESS => h1 :: term_union t1 (h2 :: t2)
      | EQUAL => h1 :: term_union t1 t2
      | GREATER => h2 :: term_union (h1 :: t1) t2)) := by
  refine ⟨fun l => by rw [term_union],fun l => by cases l <;> simp [term_union],?_⟩
  intro a l b r
  rw [term_union]
  cases orda [] a b <;> simp

/- HOL4: ∀l1 l2 x. MEM x (term_union l1 l2) ⇒ MEM x l1 ∨ MEM x l2 -/
end overloading_holSyntaxExtra

namespace Aux.M14PartA
open HOL mlstring holSyntaxLib overloading_holSyntax overloading_holSyntaxExtra

theorem unionMem (l r : List term) (x : term) :
    (MEM x (term_union l r) → MEM x l ∨ MEM x r) ∧
    (MEM x l → MEM x (term_union l r)) ∧
    (MEM x l ∨ MEM x r → ∃ y, MEM y (term_union l r) ∧ ACONV x y) := by
  induction l,r using term_union.induct with
  | case1 | case2 =>
    simp [term_union_thm,MEM]
    exact fun h => ⟨_,h,ACONV_REFL x⟩
  | case3 a l b r c h ih =>
    rw [term_union_thm.2.2,show orda [] a b = EQUAL from h]
    have k := ACONV_SYM _ _ ((ACONV_eq_orda a b).mpr h)
    simp only [MEM,List.mem_cons] at *
    grind [ACONV_REFL]
  | case4 a l b r c g h ih =>
    rw [term_union_thm.2.2,show orda [] a b = LESS from h]
    simp only [MEM,List.mem_cons] at *
    grind [ACONV_REFL]
  | case5 a l b r c g h ih =>
    have k : c = GREATER := by cases e : c <;> grind
    rw [term_union_thm.2.2,show orda [] a b = GREATER from k]
    simp only [MEM,List.mem_cons] at *
    grind [ACONV_REFL]

end Aux.M14PartA

namespace overloading_holSyntaxExtra
open HOL mlstring holSyntaxLib overloading_holSyntax _root_.Aux.M14PartA

theorem MEM_term_union_imp :
  ∀ (l1 l2 : List term) (x : term), MEM x (term_union l1 l2) → MEM x l1 ∨ MEM x l2 := by
  exact fun l r x => (unionMem l r x).1

/- HOL4: ∀l1 l2. hypset_ok l1 ∧ hypset_ok l2 ⇒
            hypset_ok (term_union l1 l2) -/
theorem hypset_ok_term_union :
  ∀ (l1 l2 : List term), hypset_ok l1 ∧ hypset_ok l2 → hypset_ok (term_union l1 l2) := by
  have aux (x : term) (a b : List term) (p : EVERY (alpha_lt x) a) (q : EVERY (alpha_lt x) b) :
      EVERY (alpha_lt x) (term_union a b) := by
    rw [every_iff] at *
    intro t m
    exact (MEM_term_union_imp a b t m).elim (p t) (q t)
  intro l r
  induction l,r using term_union.induct with
  | case1 => simp [term_union_thm]
  | case2 => simp [term_union_thm,hypset_ok_nil]
  | case3 a l b r c h ih =>
    rintro ⟨p,q⟩
    obtain ⟨i,j⟩ := (hypset_ok_cons _ _).mp p
    obtain ⟨u,v⟩ := (hypset_ok_cons _ _).mp q
    rw [term_union_thm.2.2,show orda [] a b = EQUAL from h]
    apply (hypset_ok_cons _ _).mpr
    exact ⟨aux _ _ _ i (every_iff.mpr fun t m => (alpha_lt_trans_ACONV _ _ _).1
      ⟨(ACONV_eq_orda _ _).mpr h,every_iff.mp u t m⟩),ih ⟨j,v⟩⟩
  | case4 a l b r c _ h ih =>
    rintro ⟨p,q⟩
    obtain ⟨i,j⟩ := (hypset_ok_cons _ _).mp p
    obtain ⟨u,v⟩ := (hypset_ok_cons _ _).mp q
    rw [term_union_thm.2.2,show orda [] a b = LESS from h]
    apply (hypset_ok_cons _ _).mpr
    exact ⟨aux _ _ _ i ⟨h,every_iff.mpr fun t m => transitive_alpha_lt a b t h (every_iff.mp u t m)⟩,ih ⟨j,q⟩⟩
  | case5 a l b r c g h ih =>
    rintro ⟨p,q⟩
    obtain ⟨i,j⟩ := (hypset_ok_cons _ _).mp p
    obtain ⟨u,v⟩ := (hypset_ok_cons _ _).mp q
    have k : orda [] a b = GREATER := by change c = GREATER; cases e : c <;> grind
    have w : alpha_lt b a := by
      have f := orda_sym [] a b
      rw [k] at f
      exact f.symm
    rw [term_union_thm.2.2,k]
    apply (hypset_ok_cons _ _).mpr
    exact ⟨aux _ _ _ ⟨w,every_iff.mpr fun t m => transitive_alpha_lt b a t w (every_iff.mp i t m)⟩ u,ih ⟨p,v⟩⟩

/- HOL4: EVERY P l1 ∧ EVERY P l2 ⇒ EVERY P (term_union l1 l2) -/
theorem EVERY_term_union (P : term → Prop) (l1 l2 : List term) :
  EVERY P l1 ∧ EVERY P l2 → EVERY P (term_union l1 l2) := by
  simp only [every_iff]
  rintro ⟨h,k⟩ t ht
  exact (MEM_term_union_imp l1 l2 t ht).elim (h t) (k t)

/- HOL4: ∀h1 h2 t. hypset_ok h1 ∧ hypset_ok h2 ∧ (MEM t h1 ∨ MEM t h2) ⇒
      ∃y. MEM y (term_union h1 h2) ∧ ACONV t y -/
theorem MEM_term_union :
  ∀ (h1 h2 : List term) (t : term), hypset_ok h1 ∧ hypset_ok h2 ∧
    (MEM t h1 ∨ MEM t h2) → (∃ (y : term), MEM y (term_union h1 h2) ∧ ACONV t y) := by
  exact fun l r x h => (unionMem l r x).2.2 h.2.2

/- HOL4: ∀ys x. EVERY (λy. alpha_lt x y) ys ⇒ (term_union [x] ys = x::ys) -/
theorem term_union_sing_lt :
  ∀ (ys : List term) (x : term), EVERY (fun (y : term) => alpha_lt x y) ys → term_union [x] ys = x :: ys := by
  intro l x
  cases l with
  | nil => simp [term_union]
  | cons b l => intro h; rw [term_union_thm.2.2,show orda [] x b = LESS from h.1]; simp [term_union]

/- HOL4: ∀ys x zs.
    EVERY (λy. alpha_lt y x) ys ∧
    EVERY (λz. alpha_lt x z) zs
    ⇒ (term_union [x] (ys ++ zs) = ys ++ x::zs) -/
theorem term_union_insert :
  ∀ (ys : List term) (x : term) (zs : List term), EVERY (fun (y : term) => alpha_lt y x) ys ∧
    EVERY (fun (z : term) => alpha_lt x z) zs → term_union [x] (ys ++ zs) = ys ++ (x :: zs) := by
  intro l x r
  induction l with
  | nil => exact fun h => term_union_sing_lt r x h.2
  | cons a l ih =>
    rintro ⟨⟨h,k⟩,g⟩
    rw [List.cons_append,term_union_thm.2.2,gtAlpha h]
    simp [ih ⟨k,g⟩]

/- HOL4: ∀ys x x' zs.
    EVERY (λy. alpha_lt y x) ys ∧ ACONV x x' ∧
    EVERY (λz. alpha_lt x z) zs
    ⇒
    term_union [x] (ys ++ x'::zs) = ys ++ x::zs -/
theorem term_union_replace :
  ∀ (ys : List term) (x x' : term) (zs : List term), EVERY (fun (y : term) => alpha_lt y x) ys ∧ ACONV x x' ∧
    EVERY (fun (z : term) => alpha_lt x z) zs → term_union [x] (ys ++ (x' :: zs)) = ys ++ (x :: zs) := by
  intro l x y r
  induction l with
  | nil =>
    rintro ⟨_,h,_⟩
    simp [term_union_thm.2.2,(ACONV_eq_orda _ _).mp h,term_union_thm.1]
  | cons a l ih =>
    rintro ⟨⟨h,k⟩,g⟩
    rw [List.cons_append,term_union_thm.2.2,gtAlpha h]
    simp [ih ⟨k,g⟩]

/- HOL4: ∀h1 h2 t. hypset_ok h1 ∧ hypset_ok h2 ∧ MEM t h1 ⇒ MEM t (term_union h1 h2) -/
theorem MEM_term_union_first :
  ∀ (h1 h2 : List term) (t : term), hypset_ok h1 ∧ hypset_ok h2 ∧ MEM t h1 → MEM t (term_union h1 h2) := by
  exact fun l r x h => (unionMem l r x).2.1 h.2.2

/- HOL4: ∀c h. hypset_ok h ∧ MEM c h ⇒ (term_union [c] h = h) -/
theorem term_union_insert_mem :
  ∀ (c : term) (h : List term), hypset_ok h ∧ MEM c h → term_union [c] h = h := by
  intro c l
  induction l with
  | nil => simp [MEM]
  | cons a l ih =>
    rw [hypset_ok_cons,MEM,List.mem_cons]
    rintro ⟨⟨h,k⟩,rfl|m⟩
    · simp [term_union_thm.2.2,term_union_thm.1,(ACONV_eq_orda _ _).mp (ACONV_REFL c)]
    · rw [term_union_thm.2.2,gtAlpha (every_iff.mp h c m)]
      simp [ih ⟨k,m⟩]

/- HOL4: ∀c h. hypset_ok h ∧ MEM c h ∧ ACONV c' c ⇒ (term_union [c] (term_remove c' h) = h) -/
theorem term_union_insert_remove (c' : term) :
  ∀ (c : term) (h : List term), hypset_ok h ∧ MEM c h ∧ ACONV c' c → term_union [c] (term_remove c' h) = h := by
  intro c l
  induction l with
  | nil => simp [MEM]
  | cons a l ih =>
    rw [hypset_ok_cons,MEM,List.mem_cons]
    rintro ⟨⟨h,k⟩,(rfl|m),e⟩
    · simpa [term_remove,(ACONV_eq_orda _ _).mp e] using term_union_sing_lt l c h
    · have p := every_iff.mp h c m
      have q := (alpha_lt_trans_ACONV a c c').2 ⟨p,ACONV_SYM _ _ e⟩
      rw [term_remove,if_pos (gtAlpha q)]
      have g := ih ⟨k,m,e⟩
      dsimp only
      split <;> rw [term_union_thm.2.2,gtAlpha p] <;> simp_all

/- HOL4: ∀a. term_remove a [] = [] -/
theorem term_remove_nil :
  ∀ (a : term), term_remove a [] = [] := by
  intro; simp [term_remove]

/- HOL4: ∀ls x t. MEM t (term_remove x ls) ⇒
      MEM t ls ∧ (hypset_ok ls ⇒ ¬ACONV x t) -/
end overloading_holSyntaxExtra

namespace Aux.M14PartA
open HOL mlstring holSyntaxLib overloading_holSyntax overloading_holSyntaxExtra

theorem removeCons (x a : term) (l : List term) :
    term_remove x (a::l) = match orda [] x a with
    | LESS => a::l
    | EQUAL => l
    | GREATER => a :: term_remove x l := by
  rw [term_remove]
  cases orda [] x a <;> simp <;> grind

end Aux.M14PartA

namespace overloading_holSyntaxExtra
open HOL mlstring holSyntaxLib overloading_holSyntax _root_.Aux.M14PartA

theorem MEM_term_remove_imp :
  ∀ (ls : List term) (x t : term), MEM t (term_remove x ls) → MEM t ls ∧ (hypset_ok ls → ¬ ACONV x t) := by
  intro l x t
  induction l with
  | nil => simp [term_remove,MEM]
  | cons a l ih =>
    rw [removeCons,hypset_ok_cons]
    cases e : orda [] x a with
    | LESS =>
      intro m
      refine ⟨m,fun h g => ?_⟩
      rcases List.mem_cons.mp m with rfl|m
      · rw [(ACONV_eq_orda _ _).mp g] at e; contradiction
      · have u := transitive_alpha_lt x a t e (every_iff.mp h.1 t m)
        exact alpha_lt_not_refl _ ((alpha_lt_trans_ACONV x t x).2 ⟨u,ACONV_SYM _ _ g⟩)
    | EQUAL =>
      intro m
      refine ⟨.tail _ m,fun h g => ?_⟩
      have u := (alpha_lt_trans_ACONV x a t).1 ⟨(ACONV_eq_orda _ _).mpr e,every_iff.mp h.1 t m⟩
      exact alpha_lt_not_refl _ ((alpha_lt_trans_ACONV x t x).2 ⟨u,ACONV_SYM _ _ g⟩)
    | GREATER =>
      simp only [MEM,List.mem_cons,ACONV_eq_orda] at *
      grind

/- HOL4: ∀ls. hypset_ok ls ⇒ ∀t. hypset_ok (term_remove t ls) -/
theorem hypset_ok_term_remove :
  ∀ (ls : List term), hypset_ok ls → (∀ (t : term), hypset_ok (term_remove t ls)) := by
  intro l
  induction l with
  | nil => simp [term_remove,hypset_ok_nil]
  | cons a l ih =>
    rw [hypset_ok_cons]
    rintro ⟨p,q⟩ x
    rw [removeCons]
    cases orda [] x a
    · exact (hypset_ok_cons _ _).mpr ⟨p,q⟩
    · exact q
    · exact (hypset_ok_cons _ _).mpr ⟨every_iff.mpr fun t m =>
        every_iff.mp p t (MEM_term_remove_imp l x t m).1,ih q x⟩

/- HOL4: EVERY P ls ⇒ EVERY P (term_remove t ls) -/
theorem EVERY_term_remove (P : term → Prop) (ls : List term) (t : term) :
  EVERY P ls → EVERY P (term_remove t ls) := by
  exact fun h => every_iff.mpr fun x m => every_iff.mp h x (MEM_term_remove_imp ls t x m).1

/- HOL4: ∀h x t. MEM t h ∧ ¬ACONV x t ∧ hypset_ok h
    ⇒ MEM t (term_remove x h) -/
theorem MEM_term_remove :
  ∀ (h : List term) (x t : term), MEM t h ∧ ¬ ACONV x t ∧ hypset_ok h → MEM t (term_remove x h) := by
  intro l x t
  induction l with
  | nil => simp [MEM]
  | cons a l ih =>
    rw [removeCons]
    cases e : orda [] x a <;> simp_all [MEM,hypset_ok_cons,ACONV_eq_orda] <;> grind

/- HOL4: ∀c h. term_remove c h ≠ h ⇒ ∃c'. MEM c' h ∧ ACONV c c' -/
theorem term_remove_exists :
  ∀ (c : term) (h : List term), term_remove c h ≠ h → (∃ (c' : term), MEM c' h ∧ ACONV c c') := by
  intro x l
  induction l with
  | nil => simp [term_remove]
  | cons a l ih =>
    rw [removeCons]
    cases h : orda [] x a <;> simp_all [MEM,ACONV_eq_orda] <;> grind

/- HOL4: term_image f [] = [] -/
theorem term_image_nil (f : term → term) :
  term_image f [] = [] := by
  simp [term_image]

/- HOL4: ∀ls f t. MEM t (term_image f ls) ⇒ ∃x. MEM x ls ∧ t = f x -/
theorem MEM_term_image_imp :
  ∀ (ls : List term) (f : term → term) (t : term), MEM t (term_image f ls) → (∃ (x : term), MEM x ls ∧ t = f x) := by
  intro l f t
  induction l with
  | nil => simp [term_image,MEM]
  | cons a l ih =>
    rw [term_image]
    split
    · simp only [MEM,List.mem_cons] at *; grind
    · intro h
      have g := MEM_term_union_imp _ _ _ h
      simp [MEM] at *
      grind

/- HOL4: ∀ls f. hypset_ok ls ⇒ hypset_ok (term_image f ls) -/
theorem hypset_ok_term_image :
  ∀ (ls : List term) (f : term → term), hypset_ok ls → hypset_ok (term_image f ls) := by
  intro l f
  induction l with
  | nil => simp [term_image,hypset_ok_nil]
  | cons a l ih =>
    intro h
    rw [term_image]
    split
    · exact h
    · exact hypset_ok_term_union _ _ ⟨hypset_ok_sing _,ih ((hypset_ok_cons _ _).mp h).2⟩

/- HOL4: ∀ls f t. MEM t ls ∧ hypset_ok ls ⇒ ∃y. MEM y (term_image f ls) ∧ ACONV (f t) y -/
theorem MEM_term_image :
  ∀ (ls : List term) (f : term → term) (t : term), MEM t ls ∧
    hypset_ok ls → (∃ (y : term), MEM y (term_image f ls) ∧ ACONV (f t) y) := by
  intro l f t
  induction l with
  | nil => simp [MEM]
  | cons a l ih =>
    rintro ⟨m,h⟩
    have q := ((hypset_ok_cons _ _).mp h).2
    have k : ∃ y, (MEM y [f a] ∨ MEM y (term_image f l)) ∧ ACONV (f t) y := by
      rcases List.mem_cons.mp m with rfl|m
      · exact ⟨_,Or.inl (.head _),ACONV_REFL _⟩
      obtain ⟨y,n,e⟩ := ih ⟨m,q⟩
      exact ⟨y,Or.inr n,e⟩
    obtain ⟨y,n,e⟩ := k
    rw [term_image]
    split
    · exact ⟨y,by simp [MEM] at *; grind,e⟩
    · obtain ⟨z,g,u⟩ := (unionMem _ _ y).2.2 n
      exact ⟨z,g,ACONV_TRANS _ _ _ ⟨e,u⟩⟩

/- HOL4: ∀tm ty ilist.
      tm has_type ty ∧
      (∀s s'. MEM (s',s) ilist ⇒ ∃x ty. (s = Var x ty) ∧ s' has_type ty)
      ⇒ (VSUBST ilist tm) has_type ty -/
theorem VSUBST_HAS_TYPE :
  ∀ (tm : term) (ty : type) (ilist : List (term × term)), has_type tm ty ∧
    (∀ (s s' : term), MEM (s', s) ilist → (∃ (x : mlstring) (ty : type), s = Var x ty ∧
    has_type s' ty)) → has_type (VSUBST ilist tm) ty := by
  rintro t u l ⟨h,p⟩
  induction h generalizing l with
  | @var x u =>
    rw [VSUBST]
    rcases REV_ASSOCD_MEM l (Var x u) (Var x u) with m|e
    · obtain ⟨_,_,e,k⟩ := p _ _ m; cases e; exact k
    · rw [e]; exact .var
  | const => rw [VSUBST]; exact .const
  | comb _ _ i j => rw [VSUBST]; exact .comb (i _ p) (j _ p)
  | @abs t x u v _ ih =>
    rw [VSUBST]
    simp only [dest_var]
    split
    · apply has_type.abs
      apply ih
      intro s r m
      rcases List.mem_cons.mp m with e|m
      · cases e; exact ⟨_,_,rfl,.var⟩
      · exact p _ _ (filter_mem_aux.mp m).1
    · exact .abs (ih _ fun _ _ m => p _ _ (filter_mem_aux.mp m).1)

/- HOL4: ∀tm ty ilist.
      welltyped tm ∧
      (∀s s'. MEM (s',s) ilist ⇒ ∃x ty. (s = Var x ty) ∧ s' has_type ty)
      ⇒ welltyped (VSUBST ilist tm) -/
theorem VSUBST_WELLTYPED {α : Type} [Nonempty α] :
  ∀ (tm : term) (ty : α) (ilist : List (term × term)), welltyped tm ∧
    (∀ (s s' : term), MEM (s', s) ilist → (∃ (x : mlstring) (ty : type), s = Var x ty ∧
    has_type s' ty)) → welltyped (VSUBST ilist tm) := by
  rintro t _ l ⟨⟨u,h⟩,p⟩
  exact ⟨_,VSUBST_HAS_TYPE t u l ⟨h,p⟩⟩

/- HOL4: ∀tm u uty ilist.
      welltyped tm ⇒
      (VFREE_IN (Var u uty) (VSUBST ilist tm) ⇔
       ∃y ty. VFREE_IN (Var y ty) tm ∧
              VFREE_IN (Var u uty) (REV_ASSOCD (Var y ty) ilist (Var y ty))) -/
end overloading_holSyntaxExtra

namespace Aux.M14PartA
open HOL mlstring holSyntaxLib overloading_holSyntax overloading_holSyntaxExtra

theorem filteredLookup (l : List (term × term)) {v y : term} (ne : v ≠ y) :
    REV_ASSOCD y (FILTER (fun z => z.2 ≠ v) l) y = REV_ASSOCD y l y := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    by_cases e : p.2 = v
    · simp [FILTER,e,REV_ASSOCD,ne,ih]
    · simp [FILTER,e,REV_ASSOCD,ih]

def primed (s : string) (n : Nat) := implode (s ++ GENLIST (K (chr '\'')) n)

theorem primedSpec (t : term) (s : string) (u : type) :
    ¬ VFREE_IN (Var (VARIANT t s u) u) t ∧
    ∀ m, m < VARIANT_PRIMES t s u → VFREE_IN (Var (primed s m) u) t := by
  let P := fun n => ¬ VFREE_IN (Var (primed s n) u) t
  have ex : ∃ n, P n := by
    refine ⟨Aux.Overloading.var_len t + 1,fun h => ?_⟩
    have vf (a : mlstring) (b : term) : VFREE_IN (Var a u) b → vfree_in (Var a u) b := by
      induction b <;> simp_all only [VFREE_IN,vfree_in] <;> grind
    have l := Aux.Overloading.vfree_in_var_len _ (vf _ _ h)
    have len (n : Nat) : (GENLIST (K (chr '\'')) n).length = n := by
      have sn (a : char) (l : List char) : (SNOC a l).length = l.length + 1 := by
        induction l <;> simp_all [SNOC]
      induction n <;> simp_all [GENLIST]
    simp [primed,strlen_implode,LENGTH,len] at l; omega
  have least : ∃ n, P n ∧ ∀ m, m < n → ¬ P m := by
    obtain ⟨n,h⟩ := ex
    induction n using Nat.strongRecOn with
    | ind n ih =>
      by_cases k : ∃ m, m < n ∧ P m
      · obtain ⟨m,l,q⟩ := k; exact ih m l q
      · exact ⟨n,h,fun m l p => k ⟨m,l,p⟩⟩
  have g : P (LEAST P) ∧ ∀ m, m < LEAST P → ¬ P m := by
    rw [LEAST,if_pos ex]
    exact Classical.epsilon_spec least
  exact ⟨g.1,fun m l => not_not.mp (g.2 m l)⟩

end Aux.M14PartA

namespace overloading_holSyntaxExtra
open HOL mlstring holSyntaxLib overloading_holSyntax _root_.Aux.M14PartA

theorem VFREE_IN_VSUBST :
  ∀ (tm : term) (u : mlstring) (uty : type) (ilist : List (term × term)), welltyped tm →
    (VFREE_IN (Var u uty) (VSUBST ilist tm) ↔ (∃ (y : mlstring) (ty : type), VFREE_IN (Var y ty) tm ∧
    VFREE_IN (Var u uty) (REV_ASSOCD (Var y ty) ilist (Var y ty)))) := by
  rintro t x a l ⟨u,w⟩
  induction w generalizing l x a with
  | var | const => simp [VSUBST,VFREE_IN] <;> grind
  | comb _ _ i j => simp only [VSUBST,VFREE_IN,i,j]; grind
  | @abs t n b c _ ih =>
    let v := Var n b
    let f := FILTER (fun z : term × term => z.2 ≠ v) l
    have look (y d) (ne : v ≠ Var y d) := filteredLookup l ne
    rw [VSUBST]
    simp only [dest_var]
    split
    · let z := VARIANT (VSUBST f t) (explode n) b
      have fresh := (not_congr (ih z b f)).mp (primedSpec _ _ _).1
      change VFREE_IN _ (Abs (Var z b) (VSUBST ((Var z b,v)::f) t)) ↔ _
      rw [VFREE_IN,ih]
      constructor
      · rintro ⟨nz,y,d,p,q⟩
        rw [REV_ASSOCD] at q
        split at q
        · exact False.elim (nz q)
        · rename_i ne
          exact ⟨y,d,⟨ne,p⟩,by rwa [← look y d ne]⟩
      · rintro ⟨y,d,⟨ne,p⟩,q⟩
        rw [← look y d ne] at q
        refine ⟨fun e => fresh ⟨y,d,p,by rw [e]; exact q⟩,y,d,p,?_⟩
        rw [REV_ASSOCD,if_neg ne]; exact q
    · rename_i safe
      rw [exists_mem_iff] at safe
      change VFREE_IN _ (Abs v (VSUBST f t)) ↔ _
      rw [VFREE_IN,ih]
      constructor
      · rintro ⟨nv,y,d,p,q⟩
        have ne : v ≠ Var y d := by
          intro e
          rcases REV_ASSOCD_MEM f (Var y d) (Var y d) with m|k
          · exact (filter_mem_aux.mp m).2 e.symm
          · rw [k,VFREE_IN] at q; exact nv (e.trans q)
        exact ⟨y,d,⟨ne,p⟩,by rwa [← look y d ne]⟩
      · rintro ⟨y,d,⟨ne,p⟩,q⟩
        rw [← look y d ne] at q
        refine ⟨?_,y,d,p,q⟩
        intro e
        rcases REV_ASSOCD_MEM f (Var y d) (Var y d) with m|k
        · exact safe ⟨_,m,by change VFREE_IN v _; rw [e]; exact q,p⟩
        · rw [k,VFREE_IN] at q; exact ne (e.trans q.symm)

/- HOL4: ∀tm. VSUBST [] tm = tm -/
theorem VSUBST_NIL :
  ∀ (tm : term), VSUBST [] tm = tm := by
  intro t
  induction t <;> simp_all [VSUBST,FILTER,EXISTS,REV_ASSOCD]

/- HOL4: ∀n tm env tyin.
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
end overloading_holSyntaxExtra

namespace Aux.M14PartA
open HOL mlstring holSyntaxLib overloading_holSyntax overloading_holSyntaxExtra

def instSpec (s : Subst) (e : List (term × term)) (t : term) (v : type) (r : result term) :=
  (∃ x u, r = Clash (Var x (TYPE_SUBST s u)) ∧ VFREE_IN (Var x u) t ∧
    REV_ASSOCD (Var x (TYPE_SUBST s u)) e (Var x u) ≠ Var x u) ∨
  (∀ x u, VFREE_IN (Var x u) t → REV_ASSOCD (Var x (TYPE_SUBST s u)) e (Var x u) = Var x u) ∧
    ∃ b, r = Result b ∧ has_type b (TYPE_SUBST s v) ∧
      ∀ x u, VFREE_IN (Var x u) b ↔ ∃ a, VFREE_IN (Var x a) t ∧ u = TYPE_SUBST s a

theorem instAbs {s : Subst} {e : List (term × term)} {b : term} {x : mlstring}
    {u v : type} {r : result term}
    (h : instSpec s ((Var x u,Var x (TYPE_SUBST s u))::e) b v r)
    (ne : r ≠ Clash (Var x (TYPE_SUBST s u))) :
    instSpec s e (Abs (Var x u) b) (Fun u v)
      (if IS_RESULT r then Result (Abs (Var x (TYPE_SUBST s u)) (RESULT r)) else r) := by
  rcases h with ⟨y,a,rfl,f,k⟩|⟨g,c,rfl,w,p⟩
  · have d : Var x (TYPE_SUBST s u) ≠ Var y (TYPE_SUBST s a) :=
      fun h => ne (congrArg Clash h.symm)
    rw [REV_ASSOCD,if_neg d] at k
    exact .inl ⟨y,a,by simp [IS_RESULT],⟨fun h => by cases h; exact d rfl,f⟩,k⟩
  · have ok (y a) (f : VFREE_IN (Var y a) b) (n : Var x u ≠ Var y a) :
        Var x (TYPE_SUBST s u) ≠ Var y (TYPE_SUBST s a) ∧
        REV_ASSOCD (Var y (TYPE_SUBST s a)) e (Var y a) = Var y a := by
      have z := g _ _ f
      rw [REV_ASSOCD] at z
      split at z
      · contradiction
      · exact ⟨by assumption,z⟩
    refine .inr ⟨fun y a h => (ok y a h.2 h.1).2,Abs (Var x (TYPE_SUBST s u)) c,by simp [IS_RESULT,RESULT],?_,?_⟩
    · simp only [Fun,TYPE_SUBST,MAP,List.map_cons,List.map_nil]
      exact .abs w
    · intro y a
      rw [VFREE_IN,p]
      constructor
      · rintro ⟨d,b,f,rfl⟩
        exact ⟨b,⟨fun h => by cases h; exact d rfl,f⟩,rfl⟩
      · rintro ⟨b,⟨d,f⟩,rfl⟩
        exact ⟨(ok _ _ f d).1,_,f,rfl⟩

theorem renFree {b : term} (w : welltyped b) (x z : mlstring) (u : type) (y : mlstring) (a : type) :
    VFREE_IN (Var y a) (VSUBST [(Var z u,Var x u)] b) ↔
      (VFREE_IN (Var x u) b ∧ Var z u = Var y a) ∨
      (Var x u ≠ Var y a ∧ VFREE_IN (Var y a) b) := by
  rw [VFREE_IN_VSUBST _ _ _ _ w]
  constructor
  · rintro ⟨n,d,f,h⟩
    rw [REV_ASSOCD] at h
    split at h
    · rename_i e; cases e; exact .inl ⟨f,h⟩
    · change Var n d = Var y a at h; cases h; exact .inr ⟨by assumption,f⟩
  · rintro (⟨f,h⟩|⟨d,f⟩)
    · exact ⟨_,_,f,by rw [REV_ASSOCD,if_pos rfl]; exact h⟩
    · exact ⟨_,_,f,by rw [REV_ASSOCD,if_neg d]; rfl⟩

end Aux.M14PartA

namespace overloading_holSyntaxExtra
open HOL mlstring holSyntaxLib overloading_holSyntax _root_.Aux.M14PartA

theorem INST_CORE_HAS_TYPE :
  ∀ (n : Nat) (tm : term) (env : List (term × term)) (tyin : Subst), welltyped tm ∧
    overloading_holSyntax.sizeof tm = n ∧ (∀ (s s' : term), MEM (s, s') env →
    (∃ (x : mlstring) (ty : type), s = Var x ty ∧
    s' = Var x (TYPE_SUBST tyin ty))) → (∃ (x : mlstring) (ty : type),
    INST_CORE env tyin tm = Clash (Var x (TYPE_SUBST tyin ty)) ∧ VFREE_IN (Var x ty) tm ∧
    REV_ASSOCD (Var x (TYPE_SUBST tyin ty)) env (Var x ty) ≠ Var x ty) ∨
    (∀ (x : mlstring) (ty : type), VFREE_IN (Var x ty) tm →
    REV_ASSOCD (Var x (TYPE_SUBST tyin ty)) env (Var x ty) = Var x ty) ∧
    (∃ (tm' : term), INST_CORE env tyin tm = Result tm' ∧ has_type tm' (TYPE_SUBST tyin (typeof tm)) ∧
    (∀ (u : mlstring) (uty : type), VFREE_IN (Var u uty) tm' ↔ (∃ (oty : type), VFREE_IN (Var u oty) tm ∧
    uty = TYPE_SUBST tyin oty))) := by
  rintro _ t e s ⟨⟨v,w⟩,rfl,-⟩
  rw [WELLTYPED_LEMMA _ _ w]
  change instSpec s e t v (INST_CORE e s t)
  induction t using (_root_.measure overloading_holSyntax.sizeof).wf.induction generalizing v e with
  | h t ih =>
    cases w with
    | @var x u =>
      rw [INST_CORE]; split
      · rename_i h
        refine .inr ⟨?_,_,rfl,.var,?_⟩
        · intro y a f; rw [VFREE_IN] at f; cases f; exact h
        · simp [VFREE_IN]; grind
      · exact .inl ⟨_,_,rfl,rfl,by assumption⟩
    | const =>
      rw [INST_CORE]
      exact .inr ⟨by simp [VFREE_IN],_,rfl,.const,by simp [VFREE_IN]⟩
    | @comb a b u v wa wb =>
      rw [INST_CORE]
      rcases ih a (by simp_wf; simp [overloading_holSyntax.sizeof]; omega) e _ wa with
        ⟨y,d,h,f,k⟩|⟨g,c,h,wc,p⟩
      · exact .inl ⟨y,d,by simp [h,IS_CLASH],.inl f,k⟩
      rcases ih b (by simp_wf; simp [overloading_holSyntax.sizeof]; omega) e _ wb with
        ⟨y,d,hb,f,k⟩|⟨j,d,hb,wd,q⟩
      · exact .inl ⟨y,d,by simp [h,hb,IS_CLASH],.inr f,k⟩
      simp only [Fun,TYPE_SUBST,MAP,List.map_cons,List.map_nil] at wc
      refine .inr ⟨fun x u f => Or.elim f (g _ _) (j _ _),Comb c d,by simp [h,hb,IS_CLASH,RESULT],
        .comb wc wd,?_⟩
      simp only [VFREE_IN,p,q]; grind
    | @abs b x u v wb =>
      have lt : overloading_holSyntax.sizeof b < overloading_holSyntax.sizeof (Abs (Var x u) b) := by
        rw [overloading_holSyntax.sizeof]; omega
      let E := fun y => (Var y u,Var y (TYPE_SUBST s u))::e
      have main := ih b lt (E x) v wb
      rw [INST_CORE]
      simp only [dest_var]
      by_cases h : INST_CORE (E x) s b = Clash (Var x (TYPE_SUBST s u))
      · rw [h]
        simp only [IS_RESULT,CLASH,if_false,ne_eq,not_true_eq_false]
        rcases ih b lt [] v wb with ⟨_,_,_,_,bad⟩|⟨_,c,hc,_,p⟩
        · simp [REV_ASSOCD] at bad
        rw [hc,RESULT]
        let z := VARIANT c (explode x) (TYPE_SUBST s u)
        let r := VSUBST [(Var z u,Var x u)] b
        have wr : has_type r v := VSUBST_HAS_TYPE _ _ _ ⟨wb,by
          intro q y m; cases List.mem_singleton.mp m; exact ⟨_,_,rfl,.var⟩⟩
        have lr : overloading_holSyntax.sizeof r = overloading_holSyntax.sizeof b :=
          overloading_holSyntax.Aux.sizeof_VSUBST _ _ (by simp)
        have sub := ih r (lt_of_eq_of_lt lr lt) (E z) v wr
        have fresh (a) (f : VFREE_IN (Var z a) b) (eq : TYPE_SUBST s u = TYPE_SUBST s a) : False :=
          (primedSpec c (explode x) (TYPE_SUBST s u)).1 ((p z _).mpr ⟨a,f,eq⟩)
        have ne : INST_CORE (E z) s r ≠ Clash (Var z (TYPE_SUBST s u)) := by
          intro he
          rcases sub with ⟨y,a,hy,f,k⟩|⟨_,_,hy,_⟩
          · rw [he] at hy
            obtain ⟨e1,e2⟩ := term.Var.inj (result.Clash.inj hy)
            subst y
            rcases (renFree ⟨v,wb⟩ x z u z a).mp f with ⟨_,j⟩|⟨_,j⟩
            · cases j; simp [E,REV_ASSOCD] at k
            · exact fresh _ j e2
          · rw [he] at hy; contradiction
        have ab := instAbs sub ne
        have eq (y a) : VFREE_IN (Var y a) (Abs (Var z u) r) ↔ VFREE_IN (Var y a) (Abs (Var x u) b) := by
          rw [VFREE_IN,VFREE_IN,renFree ⟨_,wb⟩]
          constructor
          · rintro ⟨n,h⟩; exact h.resolve_left (fun k => n k.2)
          · rintro ⟨n,f⟩
            exact ⟨fun e => by cases e; exact fresh _ f rfl,.inr ⟨n,f⟩⟩
        simp only [instSpec,eq] at ab
        exact ab
      · have ab := instAbs main h
        cases j : INST_CORE (E x) s b with
        | Result c => simpa only [j,IS_RESULT,if_true] using ab
        | Clash c =>
          have nc : c ≠ Var x (TYPE_SUBST s u) := fun k => h (j.trans (congrArg Clash k))
          simpa only [j,IS_RESULT,if_false,CLASH,if_pos nc] using ab

/- HOL4: ∀tyin tm. welltyped tm ⇒ IS_RESULT (INST_CORE [] tyin tm) -/
theorem INST_CORE_NIL_IS_RESULT :
  ∀ (tyin : Subst) (tm : term), welltyped tm → IS_RESULT (INST_CORE [] tyin tm) := by
  intro i t h
  have a := INST_CORE_HAS_TYPE _ t [] i ⟨h,rfl,by simp [MEM]⟩
  rcases a with ⟨x,u,_,_,f⟩|⟨_,s,e,_⟩
  · simp [REV_ASSOCD] at f
  · rw [e]; trivial

/- HOL4: ∀tm ty tyin ty'. tm has_type ty ∧ ty' = TYPE_SUBST tyin ty ⇒ INST tyin tm has_type ty' -/
theorem INST_HAS_TYPE :
  ∀ (tm : term) (ty : type) (tyin : Subst) (ty' : type), has_type tm ty ∧
    ty' = TYPE_SUBST tyin ty → has_type (INST tyin tm) ty' := by
  rintro t u i _ ⟨h,rfl⟩
  have a := INST_CORE_HAS_TYPE _ t [] i ⟨⟨_,h⟩,rfl,by simp [MEM]⟩
  rcases a with ⟨x,v,_,_,f⟩|⟨_,s,e,k,_⟩
  · simp [REV_ASSOCD] at f
  · rw [INST,e,RESULT,← WELLTYPED_LEMMA _ _ h]; exact k

/- HOL4: ∀tm tyin.  welltyped tm ⇒ welltyped (INST tyin tm) -/
theorem INST_WELLTYPED :
  ∀ (tm : term) (tyin : Subst), welltyped tm → welltyped (INST tyin tm) := by
  rintro t i ⟨u,h⟩
  exact ⟨_,INST_HAS_TYPE t u i _ ⟨h,rfl⟩⟩

/- HOL4: ∀env tyin tm. welltyped tm ∧ tyin = [] ∧
      (∀x ty. VFREE_IN (Var x ty) tm ⇒ REV_ASSOCD (Var x (TYPE_SUBST tyin ty)) env (Var x ty) = Var x ty) ⇒
      INST_CORE env tyin tm = Result tm -/
theorem INST_CORE_NIL :
  ∀ (env : List (term × term)) (tyin : Subst) (tm : term), welltyped tm ∧ tyin = [] ∧
    (∀ (x : mlstring) (ty : type), VFREE_IN (Var x ty) tm →
    REV_ASSOCD (Var x (TYPE_SUBST tyin ty)) env (Var x ty) = Var x ty) → INST_CORE env tyin tm = Result tm := by
  rintro e _ t ⟨⟨u,h⟩,rfl,p⟩
  simp only [TYPE_SUBST_NIL] at p
  induction h generalizing e with
  | var => simp [INST_CORE,TYPE_SUBST_NIL,p _ _ (by rw [VFREE_IN])]
  | const => simp [INST_CORE,TYPE_SUBST_NIL]
  | comb _ _ i j =>
    simp [INST_CORE,i e (fun x u m => p x u (by rw [VFREE_IN]; exact .inl m)),
      j e (fun x u m => p x u (by rw [VFREE_IN]; exact .inr m)),IS_CLASH,RESULT]
  | @abs t a u v _ ih =>
    have q := ih ((Var a u,Var a u)::e) (by
      intro x w m
      rw [REV_ASSOCD]; split
      · assumption
      · exact p x w (by rw [VFREE_IN]; exact ⟨by assumption,m⟩))
    simp [INST_CORE,dest_var,TYPE_SUBST_NIL,q,IS_RESULT,RESULT]

/- HOL4: welltyped tm ⇒ (INST [] tm = tm) -/
theorem INST_nil (tm : term) :
  welltyped tm → INST [] tm = tm := by
  intro h
  rw [INST,INST_CORE_NIL _ _ _ ⟨h,rfl,by simp [REV_ASSOCD]⟩,RESULT]

/- HOL4: ∀ty. ALL_DISTINCT (tyvars ty) -/
theorem tyvars_ALL_DISTINCT :
  ∀ (ty : type), ALL_DISTINCT (tyvars ty) := by
  intro t
  induction t using tyInd with
  | var => simp [tyvars,ALL_DISTINCT]
  | app n l =>
    rw [tyvars,FOLDR]
    induction l with
    | nil => trivial
    | cons a l ih => exact ALL_DISTINCT_LIST_UNION _ _ (ih (by grind))

/- HOL4: ∀tm. ALL_DISTINCT (tvars tm) -/
theorem tvars_ALL_DISTINCT :
  ∀ (tm : term), ALL_DISTINCT (tvars tm) := by
  intro t
  induction t <;> rw [tvars]
  all_goals first | apply tyvars_ALL_DISTINCT | apply ALL_DISTINCT_LIST_UNION; assumption

/- HOL4: ∀ty tyin. set (tyvars (TYPE_SUBST tyin ty)) =
      { v | ∃x. MEM x (tyvars ty) ∧ MEM v (tyvars (REV_ASSOCD (Tyvar x) tyin (Tyvar x))) } -/
theorem tyvars_TYPE_SUBST :
  ∀ (ty : type) (tyin : Subst), LIST_TO_SET (tyvars (TYPE_SUBST tyin ty)) = (fun (v : mlstring) => ∃ (x :
    mlstring), MEM x (tyvars ty) ∧ MEM v (tyvars (REV_ASSOCD (Tyvar x) tyin (Tyvar x)))) := by
  intro t s
  induction t using tyInd with
  | var => funext v; simp [TYPE_SUBST,tyvars,MEM,LIST_TO_SET]
  | app n ts ih =>
    funext v
    apply propext
    simp only [LIST_TO_SET,TYPE_SUBST,Aux.mem_app,MAP,List.mem_map,MEM]
    have hv (t) (ht : t ∈ ts) : v ∈ tyvars (TYPE_SUBST s t) ↔ ∃ x ∈ tyvars t, v ∈ tyvars (REV_ASSOCD (Tyvar x) s (Tyvar x)) := Iff.of_eq (congrFun (ih t ht) v)
    constructor
    · rintro ⟨_,⟨t,ht,rfl⟩,h⟩
      rw [hv t ht] at h
      obtain ⟨a,ha,g⟩ := h
      exact ⟨a,⟨_,ht,ha⟩,g⟩
    · rintro ⟨a,⟨t,ht,ha⟩,g⟩
      exact ⟨_,⟨_,ht,rfl⟩,by rw [hv t ht]; exact ⟨a,ha,g⟩⟩

/- HOL4: ∀ty tyin. set (tyvars (TYPE_SUBST tyin ty)) =
             BIGUNION (IMAGE (set o tyvars o TYPE_SUBST tyin o Tyvar) (set(tyvars ty))) -/
theorem tyvars_TYPE_SUBST_alt :
  ∀ (ty : type) (tyin : Subst), LIST_TO_SET (tyvars (TYPE_SUBST tyin ty)) = BIGUNION (IMAGE (LIST_TO_SET ∘
    tyvars ∘ TYPE_SUBST tyin ∘ Tyvar) (LIST_TO_SET (tyvars ty))) := by
  intro t s
  rw [tyvars_TYPE_SUBST]
  funext v
  apply propext
  constructor
  · rintro ⟨x,h,g⟩
    exact ⟨_,⟨x,rfl,h⟩,by simpa [LIST_TO_SET,TYPE_SUBST] using g⟩
  · rintro ⟨_,⟨x,rfl,h⟩,g⟩
    exact ⟨x,h,by simpa [LIST_TO_SET,TYPE_SUBST] using g⟩

/- HOL4: !x y s. set (tyvars x) ⊆ set (tyvars y)
  ==> set (tyvars (TYPE_SUBST s x)) ⊆ set (tyvars (TYPE_SUBST s y)) -/
theorem tyvars_TYPE_SUBST_mono :
  ∀ (x y : type) (s : Subst), SUBSET (LIST_TO_SET (tyvars x)) (LIST_TO_SET (tyvars y)) →
    SUBSET (LIST_TO_SET (tyvars (TYPE_SUBST s x))) (LIST_TO_SET (tyvars (TYPE_SUBST s y))) := by
  intro x y s h
  rw [tyvars_TYPE_SUBST,tyvars_TYPE_SUBST]
  rintro v ⟨a,ha,g⟩; exact ⟨a,h _ ha,g⟩

/- HOL4: ∀tm ty. tm has_type ty ⇒ set (tyvars ty) ⊆ set (tvars tm) -/
theorem tyvars_typeof_subset_tvars :
  ∀ (tm : term) (ty : type), has_type tm ty → SUBSET (LIST_TO_SET (tyvars ty)) (LIST_TO_SET (tvars tm)) := by
  intro t u h
  induction h <;> simp_all [SUBSET,LIST_TO_SET,tvars,Fun,Aux.mem_app,Aux.mem_union] <;> grind

/- HOL4: ∀x ls. ALL_DISTINCT ls ⇒ (tyvars (Tyapp x (MAP Tyvar ls)) = LIST_UNION [] ls) -/
theorem tyvars_Tyapp_MAP_Tyvar :
  ∀ (x : mlstring) (ls : List mlstring), ALL_DISTINCT ls → tyvars (Tyapp x (MAP Tyvar ls)) = LIST_UNION [] ls := by
  intro x l
  induction l with
  | nil => simp [tyvars,MAP,FOLDR,LIST_UNION]
  | cons a l ih =>
    simp only [MAP,ALL_DISTINCT,tyvars,FOLDR,List.map_cons,List.foldr_cons,LIST_UNION,List.foldr_nil] at *
    rintro ⟨h,k⟩
    rw [ih k]
    simp [LIST_INSERT,MEM,h]

/- HOL4: ∀tm. STRING_SORT (MAP explode (SET_TO_LIST (set (tvars tm)))) =
         STRING_SORT (MAP explode (tvars tm)) -/
end overloading_holSyntaxExtra

namespace Aux.M14PartA
open HOL mlstring holSyntaxLib overloading_holSyntax overloading_holSyntaxExtra

theorem adNodup {α : Type} {l : List α} : ALL_DISTINCT l ↔ l.Nodup := by
  induction l <;> simp_all [ALL_DISTINCT]

theorem setListPerm {α : Type} [Nonempty α] (l : List α) (h : ALL_DISTINCT l) :
    (SET_TO_LIST (LIST_TO_SET l)).Perm l := by
  have ft : FINITE (LIST_TO_SET l) := by
    clear h
    induction l with
    | nil => rw [show LIST_TO_SET ([] : List α) = EMPTY by funext x; simp [LIST_TO_SET,EMPTY]]; exact .empty
    | cons a l ih =>
      rw [show LIST_TO_SET (a::l) = INSERT a (LIST_TO_SET l) by funext x; simp [INSERT,LIST_TO_SET]]
      exact .insert _ _ ih
  have spec : ∃ r : List α, ALL_DISTINCT r ∧ (∀ x, LIST_TO_SET l x ↔ x ∈ r) ∧ r.length = CARD (LIST_TO_SET l) := by
    rw [CARD,if_pos ft]
    apply Classical.epsilon_spec (p := fun n => ∃ r : List α, ALL_DISTINCT r ∧ (∀ x, LIST_TO_SET l x ↔ x ∈ r) ∧ r.length = n)
    exact ⟨_,l,h,fun _ => Iff.rfl,rfl⟩
  obtain ⟨r,d,m,e⟩ := spec
  rw [SET_TO_LIST,if_pos ft,← e]
  have p : r.Perm l := List.perm_ext_iff_of_nodup (adNodup.mp d) (adNodup.mp h) |>.mpr (fun x => (m x).symm)
  apply List.Perm.trans _ p
  clear h p ft e
  generalize LIST_TO_SET l = s at *
  generalize len : r.length = n
  induction n generalizing r s with
  | zero =>
    simp at len
    simp [len,_root_.Aux.SET_TO_LIST_fuel]
  | succ n ih =>
    have ne : s ≠ EMPTY := by
      intro eq
      cases r with
      | nil => simp at len
      | cons a l => exact Eq.mp (congrFun eq a) ((m a).mpr (.head _))
    have c := (m (CHOICE s)).mp ((CHOICE_pick s).property ne)
    rw [_root_.Aux.SET_TO_LIST_fuel,if_neg ne]
    have z := List.perm_cons_erase c
    apply List.Perm.trans _ z.symm
    apply List.Perm.cons
    have g := z.nodup (adNodup.mp d)
    rw [List.nodup_cons] at g
    refine ih _ (adNodup.mpr g.2) _ ?_ ?_
    · intro x
      rw [REST,DELETE,m,z.mem_iff,List.mem_cons]
      grind
    · have := z.length_eq; simp at this; omega

end Aux.M14PartA

namespace overloading_holSyntaxExtra
open HOL mlstring holSyntaxLib overloading_holSyntax _root_.Aux.M14PartA

theorem STRING_SORT_SET_TO_LIST_set_tvars :
  ∀ (tm : term), STRING_SORT (MAP explode (SET_TO_LIST (LIST_TO_SET (tvars tm)))) = STRING_SORT (MAP explode
    (tvars tm)) := by
  intro t
  have p := setListPerm _ (tvars_ALL_DISTINCT t)
  have d := (ALL_DISTINCT_MAP_explode _).mpr (tvars_ALL_DISTINCT t)
  have g := p.map explode
  exact (STRING_SORT_EQ _ _ ⟨adNodup.mpr (g.symm.nodup (adNodup.mp d)),d⟩).mpr
    ((_root_.Aux.PERM_iff ..).mpr g)

/- HOL4: mlstring_sort (SET_TO_LIST (set (tvars tm))) = mlstring_sort (tvars tm) -/
theorem mlstring_sort_SET_TO_LIST_set_tvars (tm : term) :
  mlstring_sort (SET_TO_LIST (LIST_TO_SET (tvars tm))) = mlstring_sort (tvars tm) := by
  unfold mlstring_sort; rw [STRING_SORT_SET_TO_LIST_set_tvars]

/- HOL4: ∀s t. (s === t) has_type Bool
          ⇔ welltyped s ∧ welltyped t ∧ (typeof s = typeof t) -/
theorem EQUATION_HAS_TYPE_BOOL :
  ∀ (s t : term), has_type (equation s t) overloading_holSyntax.Bool ↔ welltyped s ∧ welltyped t ∧
    typeof s = typeof t := by
  intro s t
  constructor
  · intro h
    cases h with
    | comb a b =>
      cases a with
      | comb c d =>
        cases c
        exact ⟨⟨_,d⟩,⟨_,b⟩,(WELLTYPED_LEMMA _ _ b).symm⟩
  · rintro ⟨p,q,e⟩
    exact .comb (.comb .const ((WELLTYPED _).mp p)) (e.symm ▸ (WELLTYPED _).mp q)

/- HOL4: ∀s t. welltyped (s === t) ⇔ s === t has_type Bool -/
theorem welltyped_equation :
  ∀ (s t : term), welltyped (equation s t) ↔ has_type (equation s t) overloading_holSyntax.Bool := by
  intro s t
  rw [WELLTYPED]
  simp [equation,typeof,overloading_holSyntax.Equal,codomain,Fun]

/- HOL4: welltyped (l === r) ⇒ (typeof (l === r)) = Bool -/
theorem typeof_equation (l r : term) :
  welltyped (equation l r) → typeof (equation l r) = overloading_holSyntax.Bool := by
  intro; simp [equation,typeof,overloading_holSyntax.Equal,codomain,Fun]

/- HOL4: VFREE_IN v (s === t) ⇔ (v = Equal (typeof s)) ∨ VFREE_IN v s ∨ VFREE_IN v t -/
theorem vfree_in_equation (v s t : term) :
  VFREE_IN v (equation s t) ↔ v = overloading_holSyntax.Equal (typeof s) ∨ VFREE_IN v s ∨ VFREE_IN v t := by
  simp [VFREE_IN,equation,overloading_holSyntax.Equal,or_assoc,eq_comm]

/- HOL4: (ty = typeof p) ⇒ (Comb (Comb (Equal ty) p) q = p === q) -/
theorem equation_intro (ty : type) (p q : term) :
  ty = typeof p → Comb (Comb (overloading_holSyntax.Equal ty) p) q = equation p q := by
  intro h; rw [h]; rfl

/- HOL4: ∀s tyin ty.
      type_ok s ty ∧
      EVERY (type_ok s) (MAP FST tyin)
    ⇒ type_ok s (TYPE_SUBST tyin ty) -/
theorem type_ok_TYPE_SUBST :
  ∀ (s : tysig) (tyin : Subst) (ty : type), type_ok s ty ∧
    EVERY (type_ok s) (MAP Prod.fst tyin) → type_ok s (TYPE_SUBST tyin ty) := by
  intro s i t
  induction t using tyInd with
  | var a =>
    rintro ⟨_,h⟩
    rw [TYPE_SUBST]
    rcases REV_ASSOCD_MEM i (Tyvar a) (Tyvar a) with m|e
    · exact every_iff.mp h _ (List.mem_map.mpr ⟨_,m,rfl⟩)
    · rw [e,type_ok]; trivial
  | app n l ih =>
    simp only [TYPE_SUBST,type_ok,every_iff,LENGTH,MAP,List.length_map,List.forall_mem_map]
    exact fun h => ⟨h.1.1,fun a m => ih a m ⟨h.1.2 a m,by simpa only [every_iff,MAP,List.forall_mem_map] using h.2⟩⟩

/- HOL4: ∀s tyin ty. type_ok s (TYPE_SUBST tyin ty) ⇒
                ∀x. MEM x (tyvars ty) ⇒ type_ok s (TYPE_SUBST tyin (Tyvar x)) -/
theorem type_ok_TYPE_SUBST_imp :
  ∀ (s : tysig) (tyin : Subst) (ty : type), type_ok s (TYPE_SUBST tyin ty) →
    (∀ (x : mlstring), MEM x (tyvars ty) → type_ok s (TYPE_SUBST tyin (Tyvar x))) := by
  exact fun s i t h a ha => subtype_type_ok _ _ _ ⟨h,subtype_TYPE_SUBST _ _ i ((subtype_tyvars ..).mp ha)⟩

/- HOL4: !name n x. type_ok (tysof ctxt |+ (name,n)) x
  ==> type_ok (tysof ctxt) x \/ ?l. (Tyapp name l) subtype x ∧ LENGTH l = n -/
theorem type_ok_type_ext (ctxt : List update) :
  ∀ (name : mlstring) (n : Nat) (x : type), type_ok (FUPDATE (ctxt_tysof ctxt) (name, n)) x →
    type_ok (ctxt_tysof ctxt) x ∨ (∃ (l : List type), subtype (Tyapp name l) x ∧ LENGTH l = n) := by
  intro n m t
  induction t using tyInd with
  | var => simp [type_ok]
  | app a l ih =>
    rw [type_ok,type_ok,every_iff,every_iff]
    rintro ⟨h,p⟩
    by_cases e : a = n
    · subst a
      simp [FLOOKUP,FUPDATE] at h
      exact .inr ⟨l,.refl _,h.symm⟩
    · apply Classical.or_iff_not_imp_right.mpr
      intro f
      refine ⟨by simpa [FLOOKUP,FUPDATE,e] using h,?_⟩
      intro x hx
      rcases ih x hx (p x hx) with g|⟨r,u,k⟩
      · exact g
      · exact False.elim (f ⟨r,(subtype_Tyapp ..).mpr (.inr ⟨x,u,hx⟩),k⟩)

/- HOL4: ∀sig t. term_ok sig t ⇒ welltyped t -/
theorem term_ok_welltyped :
  ∀ (sig : overloading_holSyntax.sig) (t : term), term_ok sig t → welltyped t := by
  intro s t
  induction t with
  | Var => exact fun _ => ⟨_,.var⟩
  | Const => exact fun _ => ⟨_,.const⟩
  | Comb => exact fun h => h.2.2
  | Abs v t _ i =>
    rw [term_ok]
    rintro ⟨x,u,rfl,_,p⟩
    exact (WELLTYPED_CLAUSES.2.2.2 ..).mpr ⟨x,u,rfl,i p⟩

/- HOL4: ∀sig t. is_std_sig sig ∧ term_ok sig t
          ⇒ type_ok (FST sig) (typeof t) -/
theorem term_ok_type_ok :
  ∀ (sig : overloading_holSyntax.sig) (t : term), is_std_sig sig ∧ term_ok sig t → type_ok (tysof sig) (typeof t) := by
  rintro s t ⟨g,p⟩
  induction t with
  | Var => exact p
  | Const => rw [term_ok] at p; obtain ⟨_,_,k,_⟩ := p; exact k
  | Comb a b i j =>
    rw [term_ok] at p
    obtain ⟨_,_,u,h⟩ := (WELLTYPED_CLAUSES.2.2.1 ..).mp p.2.2
    have k := i p.1
    rw [h,Fun,type_ok,EVERY,EVERY] at k
    simpa [typeof,h,Fun,codomain] using k.2.2.1
  | Abs a b i j =>
    rw [term_ok] at p
    obtain ⟨x,u,rfl,h,k⟩ := p
    simp [typeof,Fun,type_ok,EVERY,LENGTH,g.1,h,j k]

/- HOL4: is_std_sig sig ⇒
      (term_ok sig (s === t) ⇔
        term_ok sig s ∧ term_ok sig t ∧
        typeof t = typeof s) -/
theorem term_ok_equation (sig : overloading_holSyntax.sig) (s t : term) :
  is_std_sig sig → (term_ok sig (equation s t) ↔ term_ok sig s ∧ term_ok sig t ∧ typeof t = typeof s) := by
  intro g
  have eqok (ty : type) (p : type_ok (tysof sig) ty) : term_ok sig (overloading_holSyntax.Equal ty) := by
    rw [overloading_holSyntax.Equal,term_ok]
    refine ⟨_,g.2.2,?_,[(ty,Tyvar (mlit "A"))],?_⟩
    · simp [Fun,overloading_holSyntax.Bool,type_ok,EVERY,LENGTH,g.1,g.2.1,p]
    · simp [TYPE_SUBST,Fun,overloading_holSyntax.Bool,MAP,REV_ASSOCD]
  rw [equation,term_ok,term_ok]
  constructor
  · rintro ⟨⟨_,p,_⟩,q,w⟩
    exact ⟨p,q,((EQUATION_HAS_TYPE_BOOL s t).mp ((welltyped_equation s t).mp w)).2.2.symm⟩
  · rintro ⟨p,q,e⟩
    have w := (welltyped_equation s t).mpr ((EQUATION_HAS_TYPE_BOOL s t).mpr
      ⟨term_ok_welltyped _ _ p,term_ok_welltyped _ _ q,e.symm⟩)
    exact ⟨⟨eqok _ (term_ok_type_ok _ _ ⟨g,p⟩),p,((WELLTYPED_CLAUSES.2.2.1 ..).mp w).1⟩,q,w⟩

/- HOL4: is_std_sig sig ⇒
    (term_ok sig (Var s ty) ⇔ type_ok (tysof sig) ty) ∧
    (type_ok (tysof sig) (Tyvar a) ⇔ T) ∧
    (type_ok (tysof sig) Bool ⇔ T) ∧
    (type_ok (tysof sig) (Fun ty1 ty2) ⇔ type_ok (tysof sig) ty1 ∧ type_ok (tysof sig) ty2) ∧
    (term_ok sig (Comb t1 t2) ⇔ term_ok sig t1 ∧ term_ok sig t2 ∧ welltyped (Comb t1 t2)) ∧
    (term_ok sig (Equal ty) ⇔ type_ok (tysof sig) ty) ∧
    (term_ok sig (t1 === t2) ⇔ term_ok sig t1 ∧ term_ok sig t2 ∧ typeof t1 = typeof t2) ∧
    (term_ok sig (Abs (Var s ty) t) ⇔ type_ok (tysof sig) ty ∧ term_ok sig t) -/
theorem term_ok_clauses (sig : overloading_holSyntax.sig) (s : mlstring) (ty : type) (a : mlstring) (ty1
    ty2 : type) (t1 t2 t : term) :
  is_std_sig sig → (term_ok sig (Var s ty) ↔ type_ok (tysof sig) ty) ∧
    (type_ok (tysof sig) (Tyvar a) ↔ True) ∧ (type_ok (tysof sig) overloading_holSyntax.Bool ↔ True) ∧
    (type_ok (tysof sig) (Fun ty1 ty2) ↔ type_ok (tysof sig) ty1 ∧ type_ok (tysof sig) ty2) ∧
    (term_ok sig (Comb t1 t2) ↔ term_ok sig t1 ∧ term_ok sig t2 ∧ welltyped (Comb t1 t2)) ∧
    (term_ok sig (overloading_holSyntax.Equal ty) ↔ type_ok (tysof sig) ty) ∧
    (term_ok sig (equation t1 t2) ↔ term_ok sig t1 ∧ term_ok sig t2 ∧ typeof t1 = typeof t2) ∧
    (term_ok sig (Abs (Var s ty) t) ↔ type_ok (tysof sig) ty ∧ term_ok sig t) := by
  intro g
  refine ⟨by rw [term_ok],by rw [type_ok],?_,?_,by rw [term_ok],?_,?_,?_⟩
  · simp [overloading_holSyntax.Bool,type_ok,LENGTH,g.2.1,EVERY]
  · simp [Fun,type_ok,LENGTH,g.1,EVERY]
  · rw [overloading_holSyntax.Equal,term_ok]
    constructor
    · rintro ⟨_,_,k,_⟩; rw [Fun,type_ok,EVERY] at k; exact k.2.1
    · intro p
      refine ⟨_,g.2.2,?_,[(ty,Tyvar (mlit "A"))],?_⟩
      · simp [Fun,overloading_holSyntax.Bool,type_ok,EVERY,LENGTH,g.1,g.2.1,p]
      · simp [TYPE_SUBST,Fun,overloading_holSyntax.Bool,MAP,REV_ASSOCD]
  · rw [term_ok_equation _ _ _ g]; grind
  · simp [term_ok]; grind

/- HOL4: ∀sig tm ilist.
    term_ok sig tm ∧
    (∀s s'. MEM (s',s) ilist ⇒ ∃x ty. s = Var x ty ∧ s' has_type ty ∧ term_ok sig s')
    ⇒
    term_ok sig (VSUBST ilist tm) -/
theorem term_ok_VSUBST :
  ∀ (sig : overloading_holSyntax.sig) (tm : term) (ilist : List (term × term)), term_ok sig tm ∧
    (∀ (s s' : term), MEM (s', s) ilist → (∃ (x : mlstring) (ty : type), s = Var x ty ∧ has_type s' ty ∧
    term_ok sig s')) → term_ok sig (VSUBST ilist tm) := by
  intro s t l
  induction t generalizing l with
  | Var x u =>
    rintro ⟨h,p⟩
    rw [VSUBST]
    rcases REV_ASSOCD_MEM l (Var x u) (Var x u) with m|e
    · obtain ⟨_,_,_,_,k⟩ := p _ _ m; exact k
    · rwa [e]
  | Const => intro h; rw [VSUBST]; exact h.1
  | Comb a b i j =>
    rintro ⟨h,p⟩
    have w := VSUBST_WELLTYPED _ () l ⟨term_ok_welltyped _ _ h,fun x y m => by
      obtain ⟨z,u,e,k,_⟩ := p x y m; exact ⟨z,u,e,k⟩⟩
    rw [term_ok] at h
    rw [VSUBST,term_ok]
    rw [VSUBST] at w
    exact ⟨i _ ⟨h.1,p⟩,j _ ⟨h.2.1,p⟩,w⟩
  | Abs a b i j =>
    rw [term_ok]
    rintro ⟨⟨x,u,rfl,h,k⟩,p⟩
    rw [VSUBST]
    simp only [dest_var]
    split
    · rw [term_ok]
      refine ⟨_,_,rfl,h,j _ ⟨k,?_⟩⟩
      intro a b m
      rcases List.mem_cons.mp m with e|m
      · cases e; exact ⟨_,_,rfl,.var,h⟩
      · exact p _ _ (filter_mem_aux.mp m).1
    · rw [term_ok]
      exact ⟨_,_,rfl,h,j _ ⟨k,fun _ _ m => p _ _ (filter_mem_aux.mp m).1⟩⟩

/- HOL4: ∀sig env tyin tm.
      term_ok sig tm ∧
      EVERY (type_ok (FST sig)) (MAP FST tyin) ∧
      (∀s s'. MEM (s,s') env ⇒ ∃x ty. s = Var x ty ∧ s' = Var x (TYPE_SUBST tyin ty)) ∧
      IS_RESULT (INST_CORE env tyin tm)
      ⇒
      term_ok sig (RESULT (INST_CORE env tyin tm)) -/
section
-- Keep the induction hypotheses in their conjunction form.
attribute [-simp] and_imp

theorem term_ok_INST_CORE :
  ∀ (sig : overloading_holSyntax.sig) (env : List (term × term)) (tyin : Subst) (tm : term), term_ok sig tm ∧
    EVERY (type_ok (tysof sig)) (MAP Prod.fst tyin) ∧
    (∀ (s s' : term), MEM (s, s') env → (∃ (x : mlstring) (ty : type), s = Var x ty ∧
    s' = Var x (TYPE_SUBST tyin ty))) ∧ IS_RESULT (INST_CORE env tyin tm) →
    term_ok sig (RESULT (INST_CORE env tyin tm)) := by
  intro sg env s t
  induction t using (_root_.measure overloading_holSyntax.sizeof).wf.induction generalizing env with
  | h t ih =>
    rintro ⟨p,g,k,m⟩
    have w : welltyped (RESULT (INST_CORE env s t)) := by
      rcases INST_CORE_HAS_TYPE _ t env s ⟨term_ok_welltyped _ _ p,rfl,k⟩ with ⟨_,_,e,_⟩|⟨_,u,e,h,_⟩
      · simp [e,IS_RESULT] at m
      · rw [e,RESULT]; exact ⟨_,h⟩
    cases t with
    | Var =>
      rw [INST_CORE] at m ⊢
      split at m <;> simp_all only [IS_RESULT,if_true,if_false,RESULT,term_ok]
      exact type_ok_TYPE_SUBST _ _ _ ⟨p,g⟩
    | Const =>
      rw [term_ok] at p
      obtain ⟨u,b,c,i,rfl⟩ := p
      rw [INST_CORE,RESULT,term_ok]
      exact ⟨u,b,type_ok_TYPE_SUBST _ _ _ ⟨c,g⟩,_,TYPE_SUBST_compose _ _ _⟩
    | Comb a b =>
      rw [term_ok] at p
      have f := ih a (by change overloading_holSyntax.sizeof a < overloading_holSyntax.sizeof (Comb a b); simp [overloading_holSyntax.sizeof]; omega) env
      have z := ih b (by change overloading_holSyntax.sizeof b < overloading_holSyntax.sizeof (Comb a b); simp [overloading_holSyntax.sizeof]; omega) env
      rw [INST_CORE] at w m ⊢
      cases ea : INST_CORE env s a <;> cases eb : INST_CORE env s b <;>
        simp [ea,eb,IS_RESULT,IS_CLASH,RESULT] at f z w m ⊢
      rw [term_ok]
      exact ⟨f ⟨p.1,g,k⟩,z ⟨p.2.1,g,k⟩,w⟩
    | Abs v b =>
      rw [term_ok] at p
      obtain ⟨x,u,rfl,a,p⟩ := p
      have sub (n : mlstring) (c : term) (r : term_ok sg c) (z : overloading_holSyntax.sizeof c = overloading_holSyntax.sizeof b)
          (h : IS_RESULT (INST_CORE ((Var n u,Var n (TYPE_SUBST s u))::env) s c)) :
          term_ok sg (Abs (Var n (TYPE_SUBST s u)) (RESULT (INST_CORE ((Var n u,Var n (TYPE_SUBST s u))::env) s c))) := by
        rw [term_ok]
        refine ⟨_,_,rfl,type_ok_TYPE_SUBST _ _ _ ⟨a,g⟩,ih c ?_ _ ⟨r,g,?_,h⟩⟩
        · change overloading_holSyntax.sizeof c < overloading_holSyntax.sizeof (Abs (Var x u) b)
          rw [z,overloading_holSyntax.sizeof]; omega
        · intro y v e
          rcases List.mem_cons.mp e with e|e
          · cases e; exact ⟨_,_,rfl,rfl⟩
          · exact k _ _ e
      have ren (n : mlstring) : term_ok sg (VSUBST [(Var n u,Var x u)] b) := by
        apply term_ok_VSUBST _ _ _ ⟨p,?_⟩
        intro q y m
        cases List.mem_singleton.mp m
        exact ⟨_,_,rfl,.var,a⟩
      rw [INST_CORE] at m ⊢
      simp only [dest_var] at m ⊢
      split at m
      · rename_i h; rw [if_pos h,RESULT]; exact sub _ _ p rfl h
      · rename_i h; rw [if_neg h]
        split at m
        · contradiction
        · rename_i e; rw [if_neg e]
          split at m
          · rename_i q
            rw [if_pos q,RESULT]
            exact sub _ _ (ren _) (overloading_holSyntax.Aux.sizeof_VSUBST _ _ (by simp)) q
          · contradiction

/- HOL4: ∀sig tyin tm.
    term_ok sig tm ∧
    EVERY (type_ok (FST sig)) (MAP FST tyin) ⇒
    term_ok sig (INST tyin tm) -/
end

theorem term_ok_INST :
  ∀ (sig : overloading_holSyntax.sig) (tyin : Subst) (tm : term), term_ok sig tm ∧
    EVERY (type_ok (tysof sig)) (MAP Prod.fst tyin) → term_ok sig (INST tyin tm) := by
  rintro s i t ⟨p,q⟩
  exact term_ok_INST_CORE s [] i t ⟨p,q,by simp [MEM],INST_CORE_NIL_IS_RESULT i t (term_ok_welltyped _ _ p)⟩

/- HOL4: ∀env tp. RACONV env tp ⇒
      ∀sig.
      EVERY (λ(s,s'). welltyped s ∧ welltyped s' ∧ typeof s = typeof s' ∧ type_ok (FST sig) (typeof s)) env ⇒
      term_ok sig (FST tp) ∧ welltyped (SND tp) ⇒ term_ok sig (SND tp) -/
theorem term_ok_raconv :
  ∀ (env : List (term × term)) (tp : term × term), overloading_holSyntax.RACONV env tp →
    (∀ (sig : overloading_holSyntax.sig), EVERY ((fun (s, s') => welltyped s ∧ welltyped s' ∧
    typeof s = typeof s' ∧ type_ok (tysof sig) (typeof s)) : term × term → Prop) env →
    term_ok sig (Prod.fst tp) ∧ welltyped (Prod.snd tp) → term_ok sig (Prod.snd tp)) := by
  intro e p h
  induction h with
  | @var e a b c d h =>
    intro s g
    simp only [term_ok]
    induction e with
    | nil => simp [ALPHAVARS] at h; grind
    | cons p e ih =>
      rcases p with ⟨x,y⟩
      rw [ALPHAVARS] at h
      rw [EVERY] at g
      rcases h with h|⟨_,_,q⟩
      · cases h; simp [typeof] at g; grind
      · exact ih q g.2
  | const => exact fun _ _ h => h.1
  | comb _ _ i j =>
    intro s g h
    simp only [term_ok] at h ⊢
    have w := (WELLTYPED_CLAUSES.2.2.1 ..).mp h.2
    exact ⟨i s g ⟨h.1.1,w.1⟩,j s g ⟨h.1.2.1,w.2.1⟩,h.2⟩
  | abs eq _ i =>
    intro s g h
    simp only [term_ok] at h ⊢
    obtain ⟨x,u,rfl,k,p⟩ := h.1
    obtain ⟨y,v,rfl,q⟩ := (WELLTYPED_CLAUSES.2.2.2 ..).mp h.2
    simp [typeof] at eq
    subst v
    refine ⟨_,_,rfl,k,i s ?_ ⟨p,q⟩⟩
    rw [EVERY]
    exact ⟨⟨⟨_,.var⟩,⟨_,.var⟩,rfl,k⟩,g⟩

/- HOL4: ∀sig t1 t2. ACONV t1 t2 ∧ term_ok sig t1 ∧ welltyped t2 ⇒ term_ok sig t2 -/
theorem term_ok_aconv :
  ∀ (sig : overloading_holSyntax.sig) (t1 t2 : term), ACONV t1 t2 ∧ term_ok sig t1 ∧ welltyped t2 → term_ok sig t2 := by
  rintro s a b ⟨p,q,r⟩
  exact term_ok_raconv [] (a,b) p s trivial ⟨q,r⟩

/- HOL4: ∀sig t x. VFREE_IN x t ∧ term_ok sig t ⇒ term_ok sig x -/
theorem term_ok_VFREE_IN :
  ∀ (sig : overloading_holSyntax.sig) (t x : term), VFREE_IN x t ∧ term_ok sig t → term_ok sig x := by
  intro s t x
  induction t <;> simp_all [term_ok,VFREE_IN] <;> grind [term_ok]

/- HOL4: ∀t n v. ¬dbVFREE_IN (UNCURRY dbVar v) t ⇒ bind v n t = t -/
theorem bind_not_free :
  ∀ (t : dbterm_t) (n : Nat) (v : mlstring × type), ¬ dbVFREE_IN (UNCURRY dbVar v) t →
    overloading_holSyntaxExtra.bind v n t = t := by
  intro t n v
  rcases v with ⟨x,u⟩
  induction t generalizing n <;> simp_all [dbVFREE_IN,UNCURRY,overloading_holSyntaxExtra.bind] <;> grind

/- HOL4: ∀tm v n ls.
    (UNCURRY dbVar v) ∉ set (MAP SND ls) ∧
    (∀k. dbVFREE_IN k tm ∧ MEM k (MAP SND ls) ⇒
        ¬dbVFREE_IN (UNCURRY dbVar v) (REV_ASSOCD k ls k))
    ⇒
    bind v n (dbVSUBST ls tm) = dbVSUBST ls (bind v n tm) -/
theorem bind_dbVSUBST :
  ∀ (tm : dbterm_t) (v : mlstring × type) (n : Nat) (ls : List (dbterm_t × dbterm_t)),
    ¬ MEM (UNCURRY dbVar v) (MAP Prod.snd ls) ∧ (∀ (k : dbterm_t), dbVFREE_IN k tm ∧
    MEM k (MAP Prod.snd ls) → ¬ dbVFREE_IN (UNCURRY dbVar v) (REV_ASSOCD k ls k)) →
    overloading_holSyntaxExtra.bind v n (dbVSUBST ls tm) = dbVSUBST ls (overloading_holSyntaxExtra.bind v n tm) := by
  intro t v n l
  rcases v with ⟨x,u⟩
  induction t generalizing n with
  | dbVar a b =>
    rintro ⟨h,g⟩
    rw [overloading_holSyntaxExtra.bind.eq_1]
    by_cases m : MEM (dbVar a b) (MAP Prod.snd l)
    · have f : (x,u) ≠ (a,b) := by intro e; cases e; exact h m
      rw [if_neg f,dbVSUBST]
      exact bind_not_free _ _ _ (g _ ⟨by simp [dbVFREE_IN],m⟩)
    · have e : REV_ASSOCD (dbVar a b) l (dbVar a b) = dbVar a b :=
        (REV_ASSOCD_MEM ..).resolve_left fun k => m (List.mem_map.mpr ⟨_,k,rfl⟩)
      simp only [dbVSUBST,e,overloading_holSyntaxExtra.bind]
      split <;> simp [dbVSUBST,e]
  | dbBound | dbConst => intro; rfl
  | dbComb a b i j =>
    rintro ⟨h,g⟩
    simp only [dbVSUBST,overloading_holSyntaxExtra.bind]
    exact congr (congrArg dbComb (i n ⟨h,fun k p => g _ ⟨.inl p.1,p.2⟩⟩))
      (j n ⟨h,fun k p => g _ ⟨.inr p.1,p.2⟩⟩)
  | dbAbs a b i => intro h; simp only [dbVSUBST,overloading_holSyntaxExtra.bind]; exact congrArg _ (i _ h)

/- HOL4: ∀tm z x n ls.
    ¬dbVFREE_IN (UNCURRY dbVar z) (dbVSUBST ls (bind x n tm))
    ⇒
    bind z n (dbVSUBST ((UNCURRY dbVar z,UNCURRY dbVar x)::ls) tm) = dbVSUBST ls (bind x n tm) -/
theorem bind_dbVSUBST_cons :
  ∀ (tm : dbterm_t) (z x : mlstring × type) (n : Nat) (ls : List (dbterm_t × dbterm_t)),
    ¬ dbVFREE_IN (UNCURRY dbVar z) (dbVSUBST ls (overloading_holSyntaxExtra.bind x n tm)) →
    overloading_holSyntaxExtra.bind z n (dbVSUBST ((UNCURRY dbVar z,
    UNCURRY dbVar x) :: ls) tm) = dbVSUBST ls (overloading_holSyntaxExtra.bind x n tm) := by
  intro t z x n l
  rcases z with ⟨a,b⟩
  rcases x with ⟨c,d⟩
  induction t generalizing n with
  | dbVar e f =>
    by_cases h : (c,d) = (e,f)
    · cases h; simp [dbVSUBST,UNCURRY,REV_ASSOCD,overloading_holSyntaxExtra.bind]
    · simp only [overloading_holSyntaxExtra.bind,if_neg h,dbVSUBST,REV_ASSOCD,UNCURRY]
      have g : dbVar c d ≠ dbVar e f := by simp at *; exact h
      rw [if_neg g]
      exact fun q => bind_not_free _ n (a,b) q
  | dbBound | dbConst => intro; rfl
  | dbComb | dbAbs => simp_all [dbVSUBST,dbVFREE_IN,overloading_holSyntaxExtra.bind] <;> grind

/- HOL4: ∀tm ls ls'.
    (∀k. dbVFREE_IN k tm ⇒ REV_ASSOCD k ls k = REV_ASSOCD k ls' k)
     ⇒
      dbVSUBST ls tm = dbVSUBST ls' tm -/
theorem dbVSUBST_frees :
  ∀ (tm : dbterm_t) (ls ls' : List (dbterm_t × dbterm_t)), (∀ (k : dbterm_t), dbVFREE_IN k tm →
    REV_ASSOCD k ls k = REV_ASSOCD k ls' k) → dbVSUBST ls tm = dbVSUBST ls' tm := by
  intro t l r
  induction t <;> simp_all [dbVSUBST,dbVFREE_IN] <;> grind

/- HOL4: ∀tm x v n b. dbVFREE_IN x (bind v n tm) ⇔ (x ≠ UNCURRY dbVar v) ∧ dbVFREE_IN x tm -/
theorem dbVFREE_IN_bind {α : Type} [Nonempty α] :
  ∀ (tm x : dbterm_t) (v : mlstring × type) (n : Nat) (b : α),
    dbVFREE_IN x (overloading_holSyntaxExtra.bind v n tm) ↔ x ≠ UNCURRY dbVar v ∧ dbVFREE_IN x tm := by
  intro t y v n _
  rcases v with ⟨x,u⟩
  induction t generalizing n <;> simp_all [dbVFREE_IN,UNCURRY,overloading_holSyntaxExtra.bind] <;> grind [dbVFREE_IN]

/- HOL4: ∀tm x. welltyped tm ⇒ (dbVFREE_IN (db x) (db tm) ⇔ VFREE_IN x tm) -/
theorem dbVFREE_IN_VFREE_IN :
  ∀ (tm x : term), welltyped tm → (dbVFREE_IN (db x) (db tm) ↔ VFREE_IN x tm) := by
  intro t x w
  obtain ⟨u,h⟩ := w
  induction h with
  | var | const => cases x <;> simp [db,VFREE_IN,dbVFREE_IN]
  | comb _ _ i j => simp [db,VFREE_IN,dbVFREE_IN,i,j]
  | abs _ i =>
    simp only [db,dbVFREE_IN,VFREE_IN,dbVFREE_IN_bind (α := Unit) _ _ _ _ (),i,dest_var,UNCURRY]
    cases x <;> simp [db] <;> grind

/- HOL4: ∀ls z ty. MAP (λ(x,y). (db x, db y)) (FILTER (λ(x,y). y ≠ Var z ty) ls) = FILTER (λ(x,y). y ≠ dbVar z ty) (MAP (λ(x,y). (db x, db y)) ls) -/
theorem MAP_db_FILTER_neq :
  ∀ (ls : List (term × term)) (z : mlstring) (ty : type), MAP ((fun (x, y) => (db x, db y)) : term × term →
    dbterm_t × dbterm_t) (FILTER ((fun (x, y) => y ≠ Var z ty) : term × term →
    Prop) ls) = FILTER ((fun (x, y) => y ≠ dbVar z ty) : dbterm_t × dbterm_t →
    Prop) (MAP ((fun (x, y) => (db x, db y)) : term × term → dbterm_t × dbterm_t) ls) := by
  intro l x u
  induction l with
  | nil => rfl
  | cons p l i =>
    rcases p with ⟨a,b⟩
    cases b <;> simp [FILTER,MAP,db] at * <;> first | split <;> simp_all [db] | simp_all [db]

/- HOL4: ∀ls k ky.
    (∀k v. MEM (v,k) ls ⇒ ∃x ty. k = Var x ty)
    ⇒
    REV_ASSOCD (dbVar k ky) (MAP (λ(x,y). (db x, db y)) ls) (dbVar k ky) = db (REV_ASSOCD (Var k ky) ls (Var k ky)) -/
theorem REV_ASSOCD_MAP_db :
  ∀ (ls : List (term × term)) (k : mlstring) (ky : type), (∀ (k v : term), MEM (v, k) ls →
    (∃ (x : mlstring) (ty : type), k = Var x ty)) →
    REV_ASSOCD (dbVar k ky) (MAP ((fun (x, y) => (db x, db y)) : term × term →
    dbterm_t × dbterm_t) ls) (dbVar k ky) = db (REV_ASSOCD (Var k ky) ls (Var k ky)) := by
  intro l x u
  induction l with
  | nil => intro; rfl
  | cons p l i =>
    rcases p with ⟨a,b⟩
    intro h
    obtain ⟨y,v,rfl⟩ := h b a (.head _)
    specialize i (fun k w m => h k w (.tail _ m))
    simp [MAP,REV_ASSOCD,db] at *
    split <;> simp_all

/- HOL4: ∀tm u uty ilist.
      dbVFREE_IN (dbVar u uty) (dbVSUBST ilist tm) ⇔
      ∃y ty. dbVFREE_IN (dbVar y ty) tm ∧
             dbVFREE_IN (dbVar u uty)
               (REV_ASSOCD (dbVar y ty) ilist (dbVar y ty)) -/
theorem dbVFREE_IN_dbVSUBST :
  ∀ (tm : dbterm_t) (u : mlstring) (uty : type) (ilist : List (dbterm_t × dbterm_t)),
    dbVFREE_IN (dbVar u uty) (dbVSUBST ilist tm) ↔
    (∃ (y : mlstring) (ty : type), dbVFREE_IN (dbVar y ty) tm ∧
    dbVFREE_IN (dbVar u uty) (REV_ASSOCD (dbVar y ty) ilist (dbVar y ty))) := by
  intro t x u l
  induction t <;> simp_all [dbVSUBST,dbVFREE_IN] <;> grind

/- HOL4: ∀tm ilist.
    welltyped tm ∧
    (∀k v. MEM (v,k) ilist ⇒ welltyped v ∧ ∃x ty. k = Var x ty)
    ⇒
    db (VSUBST ilist tm) = dbVSUBST (MAP (λ(x,y). (db x, db y)) ilist) (db tm) -/
theorem VSUBST_dbVSUBST :
  ∀ (tm : term) (ilist : List (term × term)), welltyped tm ∧ (∀ (k v : term), MEM (v, k) ilist → welltyped v ∧
    (∃ (x : mlstring) (ty : type), k = Var x ty)) →
    db (VSUBST ilist tm) = dbVSUBST (MAP ((fun (x, y) => (db x, db y)) : term × term →
    dbterm_t × dbterm_t) ilist) (db tm) := by
  rintro t l ⟨⟨u,w⟩,k⟩
  induction w generalizing l with
  | var =>
    rw [VSUBST,db,dbVSUBST,REV_ASSOCD_MAP_db _ _ _ (fun a b m => (k a b m).2)]
  | const => rfl
  | comb _ _ i j => rw [VSUBST,db,i _ k,j _ k,db,dbVSUBST]
  | @abs t x u v w ih =>
    let f := FILTER (fun z : term × term => z.2 ≠ Var x u) l
    let ds := fun r : List (term × term) => MAP (fun z => (db z.1,db z.2)) r
    have kf := fun a b (m : MEM (b,a) f) => k a b (filter_mem_aux.mp m).1
    have wt : welltyped t := ⟨_,w⟩
    have rev (r : List (term × term)) (kr : ∀ a b, MEM (b,a) r → welltyped b ∧ ∃ n d, a = Var n d)
        (y d) := REV_ASSOCD_MAP_db r y d (fun a b m => (kr a b m).2)
    have eq : dbVSUBST (ds l) (overloading_holSyntaxExtra.bind (x,u) 0 (db t)) =
        dbVSUBST (ds f) (overloading_holSyntaxExtra.bind (x,u) 0 (db t)) := by
      apply dbVSUBST_frees
      intro a m
      rw [dbVFREE_IN_bind _ _ _ _ ()] at m
      by_cases h : ∃ y d, a = dbVar y d
      · obtain ⟨y,d,rfl⟩ := h
        have n : Var x u ≠ Var y d := fun e => m.1 (congrArg db e.symm)
        exact (rev l k y d).trans ((congrArg db (filteredLookup l n).symm).trans (rev f kf y d).symm)
      have no (r : List (term × term)) (g : ∀ a b, MEM (b,a) r → welltyped b ∧ ∃ n d, a = Var n d) :
          REV_ASSOCD a (ds r) a = a := by
        refine (REV_ASSOCD_MEM ..).resolve_left ?_
        intro m
        obtain ⟨⟨b,c⟩,p,j⟩ := List.mem_map.mp m
        obtain ⟨n,d,rfl⟩ := (g _ _ p).2
        exact h ⟨_,_,(congrArg Prod.snd j).symm⟩
      rw [no l k,no f kf]
    rw [VSUBST,db,dbVSUBST]
    simp only [dest_var,typeof]
    rw [eq]
    split
    · let z := VARIANT (VSUBST f t) (explode x) u
      have kz : ∀ a b, MEM (b,a) ((Var z u,Var x u)::f) → welltyped b ∧ ∃ n d, a = Var n d := by
        intro a b m
        rcases List.mem_cons.mp m with m|m
        · cases m; exact ⟨⟨_,.var⟩,_,_,rfl⟩
        · exact kf a b m
      rw [db,ih _ kz]
      apply congrArg (dbAbs u)
      apply bind_dbVSUBST_cons (z := (z,u)) (x := (x,u))
      simp only [UNCURRY]
      rw [dbVFREE_IN_dbVSUBST]
      rintro ⟨y,d,m,h⟩
      rw [dbVFREE_IN_bind _ _ _ _ ()] at m
      rw [rev f kf] at h
      have g := (dbVFREE_IN_VFREE_IN t (Var y d) wt).mp m.2
      have r : welltyped (REV_ASSOCD (Var y d) f (Var y d)) := by
        rcases REV_ASSOCD_MEM f (Var y d) (Var y d) with a|a
        · exact (kf _ _ a).1
        · rw [a]; exact ⟨_,.var⟩
      exact (primedSpec _ _ _).1 ((VFREE_IN_VSUBST t z u f wt).mpr
        ⟨y,d,g,(dbVFREE_IN_VFREE_IN _ (Var z u) r).mp h⟩)
    · rename_i safe
      rw [db,ih _ kf]
      apply congrArg (dbAbs u)
      apply bind_dbVSUBST
      have no : dbVar x u ∉ (ds f).map Prod.snd := by
        intro m
        obtain ⟨_,mm,rfl'⟩ := List.mem_map.mp m
        obtain ⟨⟨b,c⟩,m,rfl⟩ := List.mem_map.mp mm
        obtain ⟨y,d,rfl⟩ := (kf _ _ m).2
        change dbVar y d = dbVar x u at rfl'
        cases rfl'
        exact (filter_mem_aux.mp m).2 rfl
      refine ⟨no,?_⟩
      rintro a ⟨g,m⟩ h
      rcases REV_ASSOCD_MEM (ds f) a a with p|p
      · obtain ⟨⟨b,c⟩,r,j⟩ := List.mem_map.mp p
        have e := congrArg Prod.snd j
        change db c = a at e
        rw [← e] at g
        change dbVFREE_IN (db (Var x u)) (REV_ASSOCD a (ds f) a) at h
        rw [← (Prod.mk.inj j).1] at h
        exact safe (exists_mem_iff.mpr ⟨_,r,(dbVFREE_IN_VFREE_IN _ _ (kf _ _ r).1).mp h,
          (dbVFREE_IN_VFREE_IN _ _ wt).mp g⟩)
      · rw [p] at h
        obtain ⟨_,rr,rfl⟩ := List.mem_map.mp m
        obtain ⟨⟨b,c⟩,r,rfl⟩ := List.mem_map.mp rr
        obtain ⟨y,d,rfl⟩ := (kf _ _ r).2
        change dbVar y d = dbVar x u at h
        cases h
        exact (filter_mem_aux.mp r).2 rfl

/- HOL4: ∀tm v n ls.
      (∀ty. dbVFREE_IN (dbVar (FST v) ty) tm ∧ (TYPE_SUBST ls ty = TYPE_SUBST ls (SND v)) ⇒ ty = SND v)
      ⇒ dbINST ls (bind v n tm) = bind (FST v,TYPE_SUBST ls (SND v)) n (dbINST ls tm) -/
theorem dbINST_bind :
  ∀ (tm : dbterm_t) (v : mlstring × type) (n : Nat) (ls : Subst), (∀ (ty : type),
    dbVFREE_IN (dbVar (Prod.fst v) ty) tm ∧ TYPE_SUBST ls ty = TYPE_SUBST ls (Prod.snd v) →
    ty = Prod.snd v) → dbINST ls (overloading_holSyntaxExtra.bind v n tm) =
    overloading_holSyntaxExtra.bind (Prod.fst v, TYPE_SUBST ls (Prod.snd v)) n (dbINST ls tm) := by
  intro t v n l
  rcases v with ⟨x,u⟩
  induction t generalizing n <;> simp_all [dbVFREE_IN,dbINST,overloading_holSyntaxExtra.bind] <;> grind [dbINST]

/- HOL4: ∀tm. dbVSUBST [] tm = tm -/
theorem dbVSUBST_nil :
  ∀ (tm : dbterm_t), dbVSUBST [] tm = tm := by
  intro t; induction t <;> simp_all [dbVSUBST,REV_ASSOCD]

/- HOL4: ∀tm tyin env tmi.
      welltyped tm ∧ (∀s s'. MEM (s,s') env ⇒ ∃x ty. s = Var x ty ∧ s' = Var x (TYPE_SUBST tyin ty)) ∧
      INST_CORE env tyin tm = Result tmi ⇒
        db tmi = dbINST tyin (db tm) -/
theorem INST_CORE_dbINST :
  ∀ (tm : term) (tyin : Subst) (env : List (term × term)) (tmi : term), welltyped tm ∧
    (∀ (s s' : term), MEM (s, s') env → (∃ (x : mlstring) (ty : type), s = Var x ty ∧
    s' = Var x (TYPE_SUBST tyin ty))) ∧ INST_CORE env tyin tm = Result tmi → db tmi = dbINST tyin (db tm) := by
  intro t s e c
  induction t using (_root_.measure overloading_holSyntax.sizeof).wf.induction generalizing e c with
  | h t ih =>
    rintro ⟨⟨_,w⟩,k,h⟩
    cases w with
    | var =>
      rw [INST_CORE] at h
      split at h <;> cases h
      rfl
    | const => rw [INST_CORE] at h; cases h; rfl
    | @comb a b u v wa wb =>
      rw [INST_CORE] at h
      cases ea : INST_CORE e s a <;> cases eb : INST_CORE e s b <;>
        simp [ea,eb,IS_CLASH,RESULT] at h
      subst c
      rw [db,db,dbINST,ih a (by simp_wf; simp [overloading_holSyntax.sizeof]; omega) e _ ⟨⟨_,wa⟩,k,ea⟩,
        ih b (by simp_wf; simp [overloading_holSyntax.sizeof]; omega) e _ ⟨⟨_,wb⟩,k,eb⟩]
    | @abs b x u v wb =>
      let E := fun y => (Var y u,Var y (TYPE_SUBST s u))::e
      have sub (z : mlstring) (r : term) (w : welltyped r)
          (l : overloading_holSyntax.sizeof r = overloading_holSyntax.sizeof b)
          (p : IS_RESULT (INST_CORE (E z) s r)) :
          db (Abs (Var z (TYPE_SUBST s u)) (RESULT (INST_CORE (E z) s r))) =
            dbINST s (db (Abs (Var z u) r)) := by
        have g : ∀ a b, MEM (a,b) (E z) → ∃ n d, a = Var n d ∧ b = Var n (TYPE_SUBST s d) := by
          intro a b m
          rcases List.mem_cons.mp m with m|m
          · cases m; exact ⟨_,_,rfl,rfl⟩
          · exact k _ _ m
        rcases INST_CORE_HAS_TYPE _ r (E z) s ⟨w,rfl,g⟩ with ⟨_,_,j,_⟩|⟨f,d,j,_⟩
        · simp [j,IS_RESULT] at p
        have q := ih r (by simp_wf; rw [l,overloading_holSyntax.sizeof]; omega) _ _ ⟨w,g,j⟩
        rw [j,RESULT,db,db,dbINST,q]
        simp only [dest_var,typeof]
        rw [dbINST_bind]
        rintro a ⟨m,h⟩
        have z1 := f z a ((dbVFREE_IN_VFREE_IN r (Var z a) w).mp m)
        change TYPE_SUBST s a = TYPE_SUBST s u at h
        simp [E,REV_ASSOCD,h] at z1
        exact z1.symm
      rw [INST_CORE] at h
      simp only [dest_var] at h
      split at h
      · rename_i p; cases h; exact sub _ _ ⟨_,wb⟩ rfl p
      · rename_i p
        split at h
        · simp [h,IS_RESULT] at p
        · split at h
          · rename_i q
            cases h
            let z := VARIANT (RESULT (INST_CORE [] s b)) (explode x) (TYPE_SUBST s u)
            let r := VSUBST [(Var z u,Var x u)] b
            have w : welltyped r := ⟨_,VSUBST_HAS_TYPE _ _ _ ⟨wb,by
              intro a b m; cases List.mem_singleton.mp m; exact ⟨_,_,rfl,.var⟩⟩⟩
            rw [sub z r w (overloading_holSyntax.Aux.sizeof_VSUBST _ _ (by simp)) q]
            apply congrArg (dbINST s)
            rw [db,db,VSUBST_dbVSUBST _ _ ⟨⟨_,wb⟩,by
              intro a b m; cases List.mem_singleton.mp m; exact ⟨⟨_,.var⟩,_,_,rfl⟩⟩]
            apply congrArg (dbAbs u)
            have fresh : ¬ dbVFREE_IN (dbVar z u) (db b) := by
              intro m
              rcases INST_CORE_HAS_TYPE _ b [] s ⟨⟨_,wb⟩,rfl,by simp [MEM]⟩ with
                ⟨_,_,_,_,bad⟩|⟨_,d,hc,_,f⟩
              · simp [REV_ASSOCD] at bad
              have g := (f z _).mpr ⟨u,(dbVFREE_IN_VFREE_IN _ (Var z u) ⟨_,wb⟩).mp m,rfl⟩
              unfold z at g; rw [hc,RESULT] at g
              exact (primedSpec _ _ _).1 g
            have eq := bind_dbVSUBST_cons (db b) (z,u) (x,u) 0 [] (by
              rw [dbVSUBST_nil,dbVFREE_IN_bind _ _ _ _ ()]
              exact fun h => fresh h.2)
            rw [dbVSUBST_nil] at eq
            exact eq
          · rename_i bad; simp [h,IS_RESULT] at bad

/- HOL4: ∀tm tyin.
      welltyped tm ⇒
      db (INST tyin tm) = dbINST tyin (db tm) -/
theorem INST_dbINST :
  ∀ (tm : term) (tyin : Subst), welltyped tm → db (INST tyin tm) = dbINST tyin (db tm) := by
  intro t i h
  have g := INST_CORE_NIL_IS_RESULT i t h
  unfold INST
  cases e : INST_CORE [] i t with
  | Clash => simp [e,IS_RESULT] at g
  | Result => exact INST_CORE_dbINST _ _ _ _ ⟨h,by simp [MEM],e⟩

/- HOL4: (∀env m. bind_list_aux m env (dbBound n) = dbBound n) ∧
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
  refine ⟨?_,?_,?_,?_⟩ <;> intro e <;> induction e <;> simp_all [bind_list_aux,overloading_holSyntaxExtra.bind]

/- HOL4: ∀tm env. dbterm env tm = bind_list_aux 0 env (db tm) -/
theorem dbterm_bind :
  ∀ (tm : term) (env : List (mlstring × type)), dbterm env tm = bind_list_aux 0 env (db tm) := by
  intro t
  obtain ⟨b,c,k,a⟩ := bind_list_aux_clauses 0 (mlit "") overloading_holSyntax.Bool
  induction t with
  | Var x u =>
    intro e
    rw [dbterm,db]
    generalize 0 = n
    induction e generalizing n with
    | nil => simp [misc.find_index,bind_list_aux]
    | cons p e ih =>
      rw [misc.find_index,bind_list_aux,overloading_holSyntaxExtra.bind]
      by_cases h : p = (x,u)
      · rw [if_pos h,if_pos h]; exact ((bind_list_aux_clauses n x u).1 _ _).symm
      · rw [if_neg h,if_neg h]; exact ih _
  | Const x u => intro e; exact ((bind_list_aux_clauses 0 x u).2.1 e _).symm
  | Comb l r i j => intro e; rw [dbterm,db,k,i,j]
  | Abs v t _ i => intro e; rw [dbterm,db,a,i,bind_list_aux]

/- HOL4: ∀tm. dbterm [] tm = db tm -/
theorem dbterm_db :
  ∀ (tm : term), dbterm [] tm = db tm := by
  intro t; rw [dbterm_bind,bind_list_aux]

/- HOL4: ∀t1 env1 t2 env2. welltyped t1 ∧ welltyped t2 ∧ dbterm env1 t1 = dbterm env2 t2 ∧ LENGTH env1 = LENGTH env2 ⇒
      RACONV (ZIP(MAP (UNCURRY Var) env1,MAP (UNCURRY Var) env2)) (t1,t2) -/
end overloading_holSyntaxExtra

namespace Aux.M14PartA
open HOL mlstring holSyntaxLib overloading_holSyntax overloading_holSyntaxExtra

def idx (e : List (mlstring × type)) (p : mlstring × type) (n : Nat) :=
  match misc.find_index p e n with
  | some k => dbBound k
  | none => dbVar p.1 p.2

theorem idxNe (e : List (mlstring × type)) (p : mlstring × type) (n : Nat) :
    idx e p (n+1) ≠ dbBound n := by
  unfold idx
  split
  · next k h =>
    have := (misc.find_index_LESS_LENGTH _ _ _ _ h).1
    simp; omega
  · simp

theorem idxEq (e d : List (mlstring × type)) (p q : mlstring × type) (n : Nat)
    (h : LENGTH e = LENGTH d) : idx e p n = idx d q n ↔
    ALPHAVARS (ZIP (MAP (UNCURRY Var) e, MAP (UNCURRY Var) d)) (UNCURRY Var p,UNCURRY Var q) := by
  induction e generalizing d n with
  | nil =>
    cases d <;> simp_all [idx,misc.find_index,LENGTH,ZIP,MAP,ALPHAVARS,UNCURRY]
  | cons a e ih =>
    cases d with
    | nil => simp [LENGTH] at h
    | cons b d =>
      simp [LENGTH] at h
      have step (a : mlstring × type) (e : List (mlstring × type)) (p : mlstring × type) :
          idx (a :: e) p n = if a = p then dbBound n else idx e p (n+1) := by
        unfold idx; rw [misc.find_index]; by_cases h : a = p <;> simp [h]
      simp only [step,MAP,List.map_cons,ZIP,ALPHAVARS]
      have k := ih d (n+1) h
      have u := idxNe e p n
      have v := idxNe d q n
      simp only [MAP,UNCURRY,Prod.mk.injEq,term.Var.injEq] at k ⊢
      grind

theorem envZip (e : List (term × term)) (k : ∀ p, MEM p e →
    (∃ x u, p.1 = Var x u) ∧ ∃ y v, p.2 = Var y v) :
    ZIP (MAP (UNCURRY Var) (MAP (dest_var ∘ Prod.fst) e),
      MAP (UNCURRY Var) (MAP (dest_var ∘ Prod.snd) e)) = e := by
  induction e with
  | nil => simp [ZIP,MAP]
  | cons p e i =>
    obtain ⟨⟨x,u,h⟩,y,v,g⟩ := k p (.head _)
    specialize i (fun a m => k a (.tail _ m))
    simp only [MAP,List.map_cons,ZIP,Function.comp_apply,h,g,dest_var,UNCURRY] at i ⊢
    rw [i]; congr 1; exact Prod.ext h.symm g.symm

end Aux.M14PartA

namespace overloading_holSyntaxExtra
open HOL mlstring holSyntaxLib overloading_holSyntax _root_.Aux.M14PartA

theorem dbterm_RACONV :
  ∀ (t1 : term) (env1 : List (mlstring × type)) (t2 : term) (env2 : List (mlstring × type)), welltyped t1 ∧
    welltyped t2 ∧ dbterm env1 t1 = dbterm env2 t2 ∧
    LENGTH env1 = LENGTH env2 → overloading_holSyntax.RACONV (ZIP (MAP (UNCURRY Var) env1,
    MAP (UNCURRY Var) env2)) (t1, t2) := by
  intro t
  induction t with
  | Var x u =>
    rintro e (⟨y,v⟩|⟨_,_⟩|⟨_,_⟩|⟨_,_⟩) d ⟨_,_,h,k⟩
    · exact .var ((idxEq e d (x,u) (y,v) 0 k).mp h)
    all_goals simp only [dbterm] at h; split at h <;> contradiction
  | Const x u =>
    rintro e (⟨_,_⟩|⟨_,_⟩|⟨_,_⟩|⟨_,_⟩) d ⟨_,_,h,k⟩ <;> simp only [dbterm] at h
    · split at h <;> contradiction
    · cases h; exact .const
    all_goals contradiction
  | Comb a b i j =>
    rintro e (⟨_,_⟩|⟨_,_⟩|⟨c,f⟩|⟨_,_⟩) d ⟨p,q,h,k⟩ <;> simp only [dbterm] at h
    · split at h <;> contradiction
    · contradiction
    · obtain ⟨pa,pb,_⟩ := (WELLTYPED_CLAUSES.2.2.1 ..).mp p
      obtain ⟨qa,qb,_⟩ := (WELLTYPED_CLAUSES.2.2.1 ..).mp q
      injection h with ha hb
      exact .comb (i e _ d ⟨pa,qa,ha,k⟩) (j e _ d ⟨pb,qb,hb,k⟩)
    · contradiction
  | Abs a b i j =>
    rintro e (⟨_,_⟩|⟨_,_⟩|⟨_,_⟩|⟨c,f⟩) d ⟨p,q,h,k⟩ <;> simp only [dbterm] at h
    · split at h <;> contradiction
    · contradiction
    · contradiction
    · obtain ⟨x,u,rfl,pb⟩ := (WELLTYPED_CLAUSES.2.2.2 ..).mp p
      obtain ⟨y,v,rfl,qb⟩ := (WELLTYPED_CLAUSES.2.2.2 ..).mp q
      injection h with hu hb
      apply overloading_holSyntax.RACONV.abs hu
      simpa [ZIP,MAP,UNCURRY] using (j ((x,u)::e) f ((y,v)::d) ⟨pb,qb,hb,by simpa [LENGTH] using k⟩)

/- HOL4: ∀env tp. RACONV env tp ⇒
    welltyped (FST tp) ∧ welltyped (SND tp) ∧
    (∀vp. MEM vp env ⇒ (∃x ty. (FST vp = Var x ty)) ∧ (∃x ty. (SND vp = Var x ty)))
     ⇒ dbterm (MAP (dest_var o FST) env) (FST tp) = dbterm (MAP (dest_var o SND) env) (SND tp) -/
theorem RACONV_dbterm :
  ∀ (env : List (term × term)) (tp : term × term), overloading_holSyntax.RACONV env tp →
    welltyped (Prod.fst tp) ∧ welltyped (Prod.snd tp) ∧
    (∀ (vp : term × term), MEM vp env → (∃ (x : mlstring) (ty : type), Prod.fst vp = Var x ty) ∧
    (∃ (x : mlstring) (ty : type), Prod.snd vp = Var x ty)) →
    dbterm (MAP (dest_var ∘ Prod.fst) env) (Prod.fst tp) = dbterm (MAP (dest_var ∘ Prod.snd) env) (Prod.snd tp) := by
  intro e p h
  induction h with
  | @var e x y u v h =>
    rintro ⟨_,_,k⟩
    apply (idxEq _ _ (x,u) (y,v) 0 (by simp [LENGTH,MAP])).mpr
    rw [envZip e k]; exact h
  | const => rintro _; rfl
  | comb _ _ i j =>
    rintro ⟨p,q,h⟩
    obtain ⟨pa,pb,_⟩ := (WELLTYPED_CLAUSES.2.2.1 ..).mp p
    obtain ⟨qa,qb,_⟩ := (WELLTYPED_CLAUSES.2.2.1 ..).mp q
    simp only [dbterm]
    exact congr (congrArg dbComb (i ⟨pa,qa,h⟩)) (j ⟨pb,qb,h⟩)
  | abs e _ i =>
    rintro ⟨p,q,h⟩
    obtain ⟨x,u,rfl,pb⟩ := (WELLTYPED_CLAUSES.2.2.2 ..).mp p
    obtain ⟨y,v,rfl,qb⟩ := (WELLTYPED_CLAUSES.2.2.2 ..).mp q
    simp only [dbterm,e]
    congr 1
    simpa [MAP,Function.comp_def] using i ⟨pb,qb,by simp [MEM] at *; grind⟩

/- HOL4: ∀t1 t2. welltyped t1 ∧ welltyped t2 ⇒ (ACONV t1 t2 ⇔ dbterm [] t1 = dbterm [] t2) -/
theorem dbterm_ACONV :
  ∀ (t1 t2 : term), welltyped t1 ∧ welltyped t2 → (ACONV t1 t2 ↔ dbterm [] t1 = dbterm [] t2) := by
  rintro a b ⟨p,q⟩
  constructor
  · exact fun h => RACONV_dbterm [] (a,b) h ⟨p,q,by simp [MEM]⟩
  · intro h
    simpa [ACONV,MAP,ZIP] using dbterm_RACONV a [] b [] ⟨p,q,h,rfl⟩

/- HOL4: ∀t1 t2. welltyped t1 ∧ welltyped t2 ⇒ (ACONV t1 t2 ⇔ db t1 = db t2) -/
theorem ACONV_db :
  ∀ (t1 t2 : term), welltyped t1 ∧ welltyped t2 → (ACONV t1 t2 ↔ db t1 = db t2) := by
  intro a b h; simpa [dbterm_db] using dbterm_ACONV a b h

/- HOL4: ∀t1 t2 ilist.
    welltyped t1 ∧ welltyped t2 ∧
    (∀k v. MEM (v,k) ilist ⇒ ∃x ty. k = Var x ty ∧ v has_type ty) ∧
    ACONV t1 t2 ⇒
    ACONV (VSUBST ilist t1) (VSUBST ilist t2) -/
theorem ACONV_VSUBST :
  ∀ (t1 t2 : term) (ilist : List (term × term)), welltyped t1 ∧ welltyped t2 ∧
    (∀ (k v : term), MEM (v, k) ilist → (∃ (x : mlstring) (ty : type), k = Var x ty ∧ has_type v ty)) ∧
    ACONV t1 t2 → ACONV (VSUBST ilist t1) (VSUBST ilist t2) := by
  rintro a b l ⟨p,q,f,h⟩
  have g : ∀ k v, MEM (v,k) l → welltyped v ∧ ∃ x u, k = Var x u := by
    intro k v m
    obtain ⟨x,u,e,w⟩ := f _ _ m
    exact ⟨⟨_,w⟩,_,_,e⟩
  rw [ACONV_db _ _ ⟨VSUBST_WELLTYPED _ () _ ⟨p,f⟩,VSUBST_WELLTYPED _ () _ ⟨q,f⟩⟩,
    VSUBST_dbVSUBST _ _ ⟨p,g⟩,VSUBST_dbVSUBST _ _ ⟨q,g⟩,(ACONV_db a b ⟨p,q⟩).mp h]

/- HOL4: ∀t1 t2 tyin. welltyped t1 ∧ welltyped t2 ∧ ACONV t1 t2 ⇒ ACONV (INST tyin t1) (INST tyin t2) -/
theorem ACONV_INST :
  ∀ (t1 t2 : term) (tyin : Subst), welltyped t1 ∧ welltyped t2 ∧ ACONV t1 t2 → ACONV (INST tyin t1) (INST tyin t2) := by
  rintro a b l ⟨p,q,h⟩
  rw [ACONV_db _ _ ⟨INST_WELLTYPED _ _ p,INST_WELLTYPED _ _ q⟩,
    INST_dbINST _ _ p,INST_dbINST _ _ q,(ACONV_db a b ⟨p,q⟩).mp h]

/- HOL4: ∀tm ilist. DISJOINT (set (bv_names tm)) {y | ∃ty u. VFREE_IN (Var y ty) u ∧ MEM u (MAP FST ilist)} ∧
               (∀s s'. MEM (s',s) ilist ⇒ ∃x ty. s = Var x ty) ∧
               welltyped tm
               ⇒ VSUBST ilist tm = simple_subst ilist tm -/
end overloading_holSyntaxExtra

namespace Aux.M14PartA
open HOL mlstring holSyntaxLib overloading_holSyntax overloading_holSyntaxExtra

theorem disjNames {α : Type} {l : List α} {s : set α} :
    DISJOINT (LIST_TO_SET l) s ↔ ∀ x ∈ l, ¬ s x := by
  constructor
  · intro h x m p
    exact Eq.mp (congrFun h x) ⟨m,p⟩
  · intro h
    exact funext fun x => propext ⟨fun p => h x p.1 p.2,False.elim⟩

end Aux.M14PartA

namespace overloading_holSyntaxExtra
open HOL mlstring holSyntaxLib overloading_holSyntax _root_.Aux.M14PartA

theorem VSUBST_simple_subst :
  ∀ (tm : term) (ilist : List (term × term)), DISJOINT (LIST_TO_SET (bv_names tm)) (fun (y : mlstring) => ∃
    (ty : type) (u : term), VFREE_IN (Var y ty) u ∧ MEM u (MAP Prod.fst ilist)) ∧
    (∀ (s s' : term), MEM (s', s) ilist → (∃ (x : mlstring) (ty : type), s = Var x ty)) ∧
    welltyped tm → VSUBST ilist tm = simple_subst ilist tm := by
  intro t l
  induction t generalizing l with
  | Var | Const => simp [VSUBST,simple_subst]
  | Comb a b i j =>
    rintro ⟨p,k,w⟩
    obtain ⟨s,t,_⟩ := (WELLTYPED_CLAUSES.2.2.1 ..).mp w
    rw [disjNames,bv_names] at p
    rw [VSUBST,simple_subst,i _ ⟨disjNames.mpr (fun x m => p x (List.mem_append.mpr (.inl m))),k,s⟩,
      j _ ⟨disjNames.mpr (fun x m => p x (List.mem_append.mpr (.inr m))),k,t⟩]
  | Abs v t _ i =>
    rintro ⟨p,k,w⟩
    obtain ⟨n,u,rfl,g⟩ := (WELLTYPED_CLAUSES.2.2.2 ..).mp w
    rw [disjNames,bv_names] at p
    let f := FILTER (fun z : term × term => z.2 ≠ Var n u) l
    have sub : ∀ z ∈ f, z ∈ l := fun _ m => (filter_mem_aux.mp m).1
    have h : ¬ EXISTS (fun z => VFREE_IN (Var n u) z.1 ∧ VFREE_IN z.2 t) f := by
      rw [exists_mem_iff]
      rintro ⟨z,m,a,_⟩
      exact p _ (.head _) ⟨u,_,a,List.mem_map_of_mem (sub _ m)⟩
    rw [VSUBST,simple_subst,if_neg h]
    refine congrArg (Abs _) (i f ⟨disjNames.mpr ?_,fun _ _ m => k _ _ (sub _ m),g⟩)
    rintro x m ⟨a,b,c,d⟩
    obtain ⟨z,r,rfl⟩ := List.mem_map.mp d
    exact p _ (.tail _ m) ⟨a,_,c,List.mem_map_of_mem (sub _ r)⟩

/- HOL4: ∀env tyin tm.
      ALL_DISTINCT (bv_names tm ++ (MAP (FST o dest_var o SND) env)) ∧
      DISJOINT (set(bv_names tm)) {x | ∃ty. VFREE_IN (Var x ty) tm} ∧
      (∀s s'. MEM (s,s') env ⇒ ∃x ty. s = Var x ty ∧ s' = Var x (TYPE_SUBST tyin ty)) ∧
      (∀x ty ty'. VFREE_IN (Var x ty) tm ∧ MEM (Var x ty') (MAP FST env) ⇒ ty' = ty) ∧
      welltyped tm
      ⇒ INST_CORE env tyin tm = Result (simple_inst tyin tm) -/
theorem INST_CORE_simple_inst :
  ∀ (env : List (term × term)) (tyin : Subst) (tm : term),
    ALL_DISTINCT (bv_names tm ++ MAP (Prod.fst ∘ dest_var ∘ Prod.snd) env) ∧
    DISJOINT (LIST_TO_SET (bv_names tm)) (fun (x : mlstring) => ∃ (ty : type), VFREE_IN (Var x ty) tm) ∧
    (∀ (s s' : term), MEM (s, s') env → (∃ (x : mlstring) (ty : type), s = Var x ty ∧
    s' = Var x (TYPE_SUBST tyin ty))) ∧ (∀ (x : mlstring) (ty ty' : type), VFREE_IN (Var x ty) tm ∧
    MEM (Var x ty') (MAP Prod.fst env) → ty' = ty) ∧
    welltyped tm → INST_CORE env tyin tm = Result (simple_inst tyin tm) := by
  rintro e s t ⟨d,p,k,g,_,w⟩
  rw [adNodup] at d
  rw [disjNames] at p
  induction w generalizing e with
  | @var x u =>
    rw [INST_CORE,simple_inst,if_pos]
    rcases REV_ASSOCD_MEM e (Var x (TYPE_SUBST s u)) (Var x u) with m|h
    · obtain ⟨y,v,h,j⟩ := k _ _ m
      have xy := (term.Var.inj j).1; subst y
      have eq := g x u v ⟨rfl,List.mem_map.mpr ⟨_,m,h⟩⟩
      rwa [eq] at h
    · exact h
  | const => rw [INST_CORE,simple_inst]
  | comb _ _ i j =>
    rw [bv_names] at d p
    have a := i e (d.sublist (List.Sublist.append_right (List.sublist_append_left _ _) _))
      (fun x m ⟨u,f⟩ => p _ (List.mem_append.mpr (.inl m)) ⟨u,.inl f⟩) k
      (fun x v y h => g _ _ _ ⟨.inl h.1,h.2⟩)
    have b := j e (d.sublist (List.Sublist.append_right (List.sublist_append_right _ _) _))
      (fun x m ⟨u,f⟩ => p _ (List.mem_append.mpr (.inr m)) ⟨u,.inr f⟩) k
      (fun x v y h => g _ _ _ ⟨.inr h.1,h.2⟩)
    simp [INST_CORE,simple_inst,a,b,IS_CLASH,RESULT]
  | @abs t x u v _ ih =>
    simp only [bv_names,dest_var,List.cons_append] at d p
    have a := ih ((Var x u,Var x (TYPE_SUBST s u))::e)
      (List.perm_middle.nodup_iff.mpr d) (by
        rintro y m ⟨b,f⟩
        exact p y (.tail _ m) ⟨b,by
          intro h; cases h; exact (List.nodup_cons.mp d).1 (List.mem_append.mpr (.inl m)),f⟩) (by
        intro a b m
        rcases List.mem_cons.mp m with h|h
        · cases h; exact ⟨_,_,rfl,rfl⟩
        · exact k _ _ h) (by
        rintro y b c ⟨f,m⟩
        by_cases h : x = y
        · subst y
          have r : u = b := by
            apply Classical.byContradiction; intro q
            exact p x (.head _) ⟨b,by simp [VFREE_IN,q,f]⟩
          rcases List.mem_cons.mp m with a|a
          · cases a; exact r
          · obtain ⟨⟨z,w⟩,m1,h1⟩ := List.mem_map.mp a
            obtain ⟨_,_,h2,h3⟩ := k _ _ m1
            change z = _ at h1
            cases h1; cases h2; subst w
            exact False.elim ((List.nodup_cons.mp d).1 (List.mem_append.mpr
              (.inr (List.mem_map.mpr ⟨_,m1,rfl⟩))))
        · exact g _ _ _ ⟨⟨by simp [h],f⟩,(List.mem_cons.mp m).resolve_left (by simp [Ne.symm h])⟩)
    simp [INST_CORE,dest_var,a,IS_RESULT,RESULT,simple_inst]

/- HOL4: ∀tyin tm.
      ALL_DISTINCT (bv_names tm) ∧
      DISJOINT (set (bv_names tm)) {x | ∃ty. VFREE_IN (Var x ty) tm} ∧
      welltyped tm
      ⇒
      INST tyin tm = simple_inst tyin tm -/
theorem INST_simple_inst :
  ∀ (tyin : Subst) (tm : term), ALL_DISTINCT (bv_names tm) ∧
    DISJOINT (LIST_TO_SET (bv_names tm)) (fun (x : mlstring) => ∃ (ty : type), VFREE_IN (Var x ty) tm) ∧
    welltyped tm → INST tyin tm = simple_inst tyin tm := by
  rintro i t ⟨p,q,h⟩
  rw [INST,INST_CORE_simple_inst _ _ _ ⟨by simpa [MAP] using p,q,by simp [MEM],by simp [MEM,MAP],h⟩,RESULT]

/- HOL4: ∀tm ty.
      tm has_type ty ⇒
      ∀subst.
        EVERY (λ(s',s). s' has_type typeof s) subst ⇒
        simple_subst subst tm has_type ty -/
theorem simple_subst_has_type :
  ∀ (tm : term) (ty : type), has_type tm ty → (∀ (subst : List (term × term)), EVERY ((fun (s',
    s) => has_type s' (typeof s)) : term × term → Prop) subst → has_type (simple_subst subst tm) ty) := by
  intro t u h
  induction h with
  | @var x u =>
    intro l p
    rw [simple_subst]
    rcases REV_ASSOCD_MEM l (Var x u) (Var x u) with m|e
    · exact every_iff.mp p _ m
    · rw [e]; exact .var
  | const => intros; exact .const
  | comb _ _ i j => intro l p; exact .comb (i l p) (j l p)
  | abs _ i =>
    intro l p
    exact .abs (i _ (every_iff.mpr fun _ m => every_iff.mp p _ (filter_mem_aux.mp m).1))

/- HOL4: ∀tm tyin. welltyped tm ⇒ simple_inst tyin tm has_type (TYPE_SUBST tyin (typeof tm)) -/
theorem simple_inst_has_type :
  ∀ (tm : term) (tyin : Subst), welltyped tm → has_type (simple_inst tyin tm) (TYPE_SUBST tyin (typeof tm)) := by
  rintro t i ⟨u,h⟩
  rw [WELLTYPED_LEMMA _ _ h]
  induction h with
  | var => exact .var
  | const => exact .const
  | comb _ _ a b =>
    simp only [Fun,TYPE_SUBST,MAP,List.map_cons,List.map_nil] at a
    exact .comb a b
  | abs _ a =>
    simp only [Fun,TYPE_SUBST,MAP,List.map_cons,List.map_nil]
    exact .abs a

/- HOL4: ∀names env tm. LENGTH (bv_names tm) ≤ LENGTH names ⇒ (FST (rename_bvars names env tm) = DROP (LENGTH (bv_names tm)) names) -/
theorem FST_rename_bvars :
  ∀ (names : List mlstring) (env : List (mlstring × mlstring × type)) (tm : term),
    LENGTH (bv_names tm) ≤ LENGTH names → Prod.fst (rename_bvars names env tm) = DROP (LENGTH (bv_names
    tm)) names := by
  intro n e t
  induction t generalizing n e with
  | Var | Const => simp [bv_names,rename_bvars,DROP,LENGTH]
  | Comb a b i j =>
    simp only [bv_names,LENGTH,List.length_append,rename_bvars,DROP] at *
    intro h
    rw [i n e (by omega),j _ e (by simp; omega),List.drop_drop]
  | Abs v t i j =>
    cases n <;> simp [bv_names,LENGTH,rename_bvars,DROP] at * <;> grind

/- HOL4: ∀names env tm.
    LENGTH (bv_names tm) ≤ LENGTH names ∧
    DISJOINT (set (MAP FST env ++ names)) (set (MAP (FST o SND) env ++ bv_names tm)) ∧
    DISJOINT (set (MAP FST env ++ names)) {x | ∃ty. VFREE_IN (Var x ty) tm} ∧
    ALL_DISTINCT (MAP FST env ++ names) ∧
    welltyped tm
    ⇒ RACONV (MAP (λ(s',(s,ty)). (Var s ty, Var s' ty)) env) (tm, SND (rename_bvars names env tm)) -/
theorem rename_bvars_RACONV :
  ∀ (names : List mlstring) (env : List (mlstring × mlstring × type)) (tm : term),
    LENGTH (bv_names tm) ≤ LENGTH names ∧ DISJOINT (LIST_TO_SET (MAP Prod.fst env ++ names)) (LIST_TO_SET
    (MAP (Prod.fst ∘ Prod.snd) env ++ bv_names tm)) ∧
    DISJOINT (LIST_TO_SET (MAP Prod.fst env ++ names)) (fun (x : mlstring) => ∃ (ty : type),
    VFREE_IN (Var x ty) tm) ∧ ALL_DISTINCT (MAP Prod.fst env ++ names) ∧
    welltyped tm → overloading_holSyntax.RACONV (MAP ((fun (s', s, ty) => (Var s ty,
    Var s' ty)) : mlstring × mlstring × type → term × term) env) (tm, Prod.snd (rename_bvars names env tm)) := by
  rintro n e t ⟨l,p,q,d,_,w⟩
  rw [disjNames] at p q
  rw [adNodup] at d
  induction w generalizing n e with
  | @var x u =>
    have h : x ∉ MAP Prod.fst e := fun m => q x (List.mem_append.mpr (.inl m)) ⟨u,rfl⟩
    have nd := (List.nodup_append.mp d).1
    clear l p q d
    rw [rename_bvars]
    apply overloading_holSyntax.RACONV.var
    induction e with
    | nil => rfl
    | cons z e i =>
      rcases z with ⟨y,b,v⟩
      simp only [MAP,List.map_cons,List.mem_cons,not_or,List.nodup_cons] at h nd
      simp only [MAP,List.map_cons,ALPHAVARS,REV_ASSOCD]
      split
      · rename_i a; cases a; exact .inl rfl
      · rename_i a
        refine .inr ⟨fun h => a (Prod.ext (term.Var.inj h).1 (term.Var.inj h).2),?_,i h.2 nd.2⟩
        rcases REV_ASSOCD_MEM e (x,u) x with m|k
        · intro eq
          exact nd.1 (List.mem_map.mpr ⟨_,m,(term.Var.inj eq).1.symm⟩)
        · rw [k]; simp [Ne.symm h.1]
  | const => rw [rename_bvars]; exact .const
  | @comb a b _ _ _ _ i j =>
    simp only [bv_names,LENGTH,List.length_append] at l
    rw [bv_names] at p
    rw [rename_bvars]
    apply overloading_holSyntax.RACONV.comb
    · exact i n e (by unfold LENGTH; omega) (by
        intro x m r; apply p x m; simp [LIST_TO_SET] at r ⊢; grind)
        (fun x m ⟨u,f⟩ => q x m ⟨u,.inl f⟩) d
    · rw [FST_rename_bvars n e a (by unfold LENGTH; omega)]
      have sub := (List.drop_sublist (bv_names a).length n).append_left (MAP Prod.fst e)
      exact j (DROP (LENGTH (bv_names a)) n) e (by simp [LENGTH,DROP]; omega) (by
        intro x m r; apply p x (sub.subset m); simp [LIST_TO_SET] at r ⊢; grind)
        (fun x m ⟨u,f⟩ => q x (sub.subset m) ⟨u,.inr f⟩) (d.sublist sub)
  | @abs t x u v _ i =>
    cases n with
    | nil => simp [bv_names,LENGTH] at l
    | cons y n =>
      simp only [bv_names,LENGTH,List.length_cons,Nat.succ_le_succ_iff] at l
      simp only [bv_names,dest_var] at p
      rw [rename_bvars]
      refine overloading_holSyntax.RACONV.abs (v2 := Var y u) rfl ?_
      apply i n ((y,x,u)::e) l
      · simp only [MAP,List.map_cons,Function.comp_apply,LIST_TO_SET,List.mem_append,List.mem_cons] at p ⊢
        grind
      · intro z m
        have mz : z ∈ MAP Prod.fst e ++ y::n := by
          simpa [MAP,or_left_comm] using m
        rintro ⟨b,f⟩
        exact q z mz ⟨b,fun h => by cases h; exact p x mz (List.mem_append.mpr (.inr (.head _))),f⟩
      · exact List.perm_middle.nodup_iff.mp d

/- HOL4: ∀names tm.
    LENGTH (bv_names tm) ≤ LENGTH names ∧ ALL_DISTINCT names ∧
    DISJOINT (set names) {x | MEM x (bv_names tm) ∨ ∃ty. VFREE_IN (Var x ty) tm} ∧
    welltyped tm
    ⇒
    ACONV tm (SND (rename_bvars names [] tm)) -/
end overloading_holSyntaxExtra

namespace Aux.M14PartA
open HOL mlstring holSyntaxLib overloading_holSyntax overloading_holSyntaxExtra

theorem disjList {α : Type} {l : List α} {s : set α} :
    DISJOINT (LIST_TO_SET l) s ↔ ∀ x ∈ l, ¬ s x := by
  constructor
  · intro h x m p
    exact Eq.mp (congrFun h x) ⟨m,p⟩
  · intro h
    exact funext fun x => propext ⟨fun p => h x p.1 p.2,False.elim⟩

theorem takeSplit {α : Type} (l : List α) (m n : Nat) :
    l.take m ++ (l.drop m).take n = l.take (m+n) := by
  induction m generalizing l with
  | zero => simp
  | succ m ih => cases l <;> simp [Nat.succ_add,ih]

theorem finUnion {α : Type} {s t : set α} (p : FINITE s) (q : FINITE t) : FINITE (UNION s t) := by
  induction p with
  | empty => rw [show UNION EMPTY t = t by funext x; simp [UNION,EMPTY]]; exact q
  | insert x s h ih =>
    have e : UNION (INSERT x s) t = INSERT x (UNION s t) := by
      funext a; simp [UNION,INSERT,or_assoc]
    rw [e]
    exact .insert _ _ ih

theorem finBound {α : Type} (l : List α) {s : set α} (h : ∀ x, s x → x ∈ l) : FINITE s := by
  induction l generalizing s with
  | nil =>
    have e : s = EMPTY := by funext x; apply propext; simp [EMPTY]; intro p; cases h x p
    rw [e]; exact .empty
  | cons a l ih =>
    by_cases k : s a
    · have e : s = INSERT a (fun x => x ≠ a ∧ s x) := by
        funext x; simp [INSERT]; grind
      rw [e]
      exact .insert _ _ (ih fun x p => (List.mem_cons.mp (h _ p.2)).resolve_left p.1)
    · exact ih fun x p => (List.mem_cons.mp (h _ p)).resolve_left (by grind)

theorem freshOutside (s : set HOL.string) (h : FINITE s) : ¬ s (fresh s) := by
  have b : ∃ n, ∀ x, s x → x.length < n := by
    induction h with
    | empty => exact ⟨0,fun x p => False.elim p⟩
    | insert x s _ ih =>
      obtain ⟨n,p⟩ := ih
      refine ⟨n+x.length+1,?_⟩
      intro y m
      rcases m with rfl|m
      · omega
      · have := p y m; omega
  obtain ⟨n,p⟩ := b
  apply (fresh_pick s).property _ h
  exact ⟨List.replicate n (HOL.chr 'a'),fun _ m => by simpa using p _ m⟩

def allVars : term → List (mlstring × type)
  | Var x u => [(x,u)]
  | Const _ _ => []
  | Comb a b => allVars a ++ allVars b
  | Abs _ b => allVars b

theorem varMem (t : term) (x : mlstring) (u : type) (h : VFREE_IN (Var x u) t) :
    (x,u) ∈ allVars t := by
  induction t <;> simp_all [VFREE_IN,allVars] <;> grind

end Aux.M14PartA

namespace overloading_holSyntaxExtra
open HOL mlstring holSyntaxLib overloading_holSyntax _root_.Aux.M14PartA

theorem rename_bvars_ACONV :
  ∀ (names : List mlstring) (tm : term), LENGTH (bv_names tm) ≤ LENGTH names ∧ ALL_DISTINCT names ∧
    DISJOINT (LIST_TO_SET names) (fun (x : mlstring) => MEM x (bv_names tm) ∨
    (∃ (ty : type), VFREE_IN (Var x ty) tm)) ∧ welltyped tm → ACONV tm (Prod.snd (rename_bvars names [] tm)) := by
  rintro n t ⟨h,p,q,w⟩
  rw [disjList] at q
  have f := rename_bvars_RACONV n [] t ⟨h,by
    rw [disjList]; simp [MAP,LIST_TO_SET] at *; grind,
    by rw [disjList]; simp [MAP] at *; grind,by simpa [MAP] using p,w⟩
  simpa [ACONV,MAP] using f

/- HOL4: ∀names env tm ty. tm has_type ty ⇒ SND (rename_bvars names env tm) has_type ty -/
theorem rename_bvars_has_type :
  ∀ (names : List mlstring) (env : List (mlstring × mlstring × type)) (tm : term) (ty : type),
    has_type tm ty → has_type (Prod.snd (rename_bvars names env tm)) ty := by
  intro n e t u h
  induction h generalizing n e with
  | var => exact .var
  | const => exact .const
  | comb _ _ i j => simp only [rename_bvars]; exact .comb (i ..) (j ..)
  | abs _ i =>
    cases n <;> simp only [rename_bvars,typeof] <;> exact .abs (i ..)

/- HOL4: ∀names env tm. welltyped tm ⇒ welltyped (SND (rename_bvars names env tm)) -/
theorem rename_bvars_welltyped :
  ∀ (names : List mlstring) (env : List (mlstring × mlstring × type)) (tm : term), welltyped tm →
    welltyped (Prod.snd (rename_bvars names env tm)) := by
  rintro n e t ⟨u,h⟩
  exact ⟨u,rename_bvars_has_type n e t _ h⟩

/- HOL4: FINITE s ∧ FINITE t ⇒ fresh (s ∪ t) ∉ s ∧ fresh (s ∪ t) ∉ t -/
theorem fresh_union (s t : HOL.string → Prop) :
  FINITE s ∧ FINITE t → ¬ IN (fresh (UNION s t)) s ∧ ¬ IN (fresh (UNION s t)) t := by
  rintro ⟨p,q⟩
  have h := freshOutside _ (finUnion p q)
  exact ⟨fun m => h (.inl m),fun m => h (.inr m)⟩

/- HOL4: ∀s n. FINITE (s:string set) ⇒ ∃names. LENGTH names = n ∧ ALL_DISTINCT names ∧ DISJOINT (set names) s -/
theorem fresh_names_exist :
  ∀ (s : HOL.string → Prop) (n : Nat), FINITE s → (∃ (names : List HOL.string), LENGTH names = n ∧
    ALL_DISTINCT names ∧ DISJOINT (LIST_TO_SET names) s) := by
  intro s n
  induction n generalizing s with
  | zero => exact fun _ => ⟨[],rfl,trivial,by simp [disjList]⟩
  | succ n ih =>
    intro h
    obtain ⟨l,p,q,k⟩ := ih (INSERT (fresh s) s) (.insert _ _ h)
    rw [disjList] at k
    refine ⟨fresh s::l,by simp [LENGTH] at *; exact p,⟨fun m => k _ m (.inl rfl),q⟩,?_⟩
    rw [disjList]
    intro x m
    rcases List.mem_cons.mp m with rfl|m
    · exact freshOutside _ h
    · exact fun g => k _ m (.inr g)

/- HOL4: ∀names env tm.
    LENGTH (bv_names tm) ≤ LENGTH names ⇒
    bv_names (SND (rename_bvars names env tm)) = TAKE (LENGTH (bv_names tm)) names -/
theorem bv_names_rename_bvars :
  ∀ (names : List mlstring) (env : List (mlstring × mlstring × type)) (tm : term),
    LENGTH (bv_names tm) ≤ LENGTH names → bv_names (Prod.snd (rename_bvars names env tm)) = TAKE (LENGTH
    (bv_names tm)) names := by
  intro n e t
  induction t generalizing n e with
  | Var | Const => simp [bv_names,rename_bvars,TAKE,LENGTH]
  | Comb a b i j =>
    simp only [bv_names,LENGTH,List.length_append,rename_bvars,TAKE] at *
    intro h
    rw [i n e (by omega),FST_rename_bvars n e a (by unfold LENGTH; omega),
      j _ e (by simp [DROP,LENGTH]; omega)]
    simp [DROP,LENGTH]
    exact takeSplit _ _ _
  | Abs v t i j =>
    cases n <;> simp [bv_names,LENGTH,rename_bvars,TAKE,dest_var] at * <;> grind

/- HOL4: ∀tm. FINITE {x | ∃ty. VFREE_IN (Var x ty) tm} -/
theorem FINITE_VFREE_IN :
  ∀ (tm : term), FINITE (fun (x : mlstring) => ∃ (ty : type), VFREE_IN (Var x ty) tm) := by
  intro t
  apply finBound ((allVars t).map Prod.fst)
  rintro x ⟨u,h⟩
  exact List.mem_map.mpr ⟨_,varMem t x u h,rfl⟩

/- HOL4: ∀tm. FINITE {(x,ty) | VFREE_IN (Var x ty) tm} -/
theorem FINITE_VFREE_IN_2 :
  ∀ (tm : term), FINITE ((fun (x, ty) => VFREE_IN (Var x ty) tm) : mlstring × type → Prop) := by
  intro t
  apply finBound (allVars t)
  rintro ⟨x,u⟩ h
  exact varMem t x u h

/- HOL4: ∀ls. FINITE {x | ∃ty u. VFREE_IN (Var x ty) u ∧ MEM u ls} -/
theorem FINITE_VFREE_IN_list :
  ∀ (ls : List term), FINITE (fun (x : mlstring) => ∃ (ty : type) (u : term), VFREE_IN (Var x ty) u ∧ MEM u ls) := by
  intro l
  apply finBound ((l.flatMap allVars).map Prod.fst)
  rintro x ⟨u,t,h,m⟩
  exact List.mem_map.mpr ⟨(x,u),List.mem_flatMap.mpr ⟨t,m,varMem t x u h⟩,rfl⟩

/- HOL4: ∀ls. FINITE {(x,ty) | MEM (Var x ty) ls} -/
theorem FINITE_MEM_Var :
  ∀ (ls : List term), FINITE ((fun (x, ty) => MEM (Var x ty) ls) : mlstring × type → Prop) := by
  intro l
  apply finBound (l.map dest_var)
  rintro ⟨x,u⟩ m
  exact List.mem_map.mpr ⟨Var x u,m,rfl⟩

/- HOL4: !name ty y. (VFREE_IN (Var name ty) y = vfree_in (Var name ty) y) -/
theorem vfree_in_thm :
  ∀ (name : mlstring) (ty : type) (y : term), VFREE_IN (Var name ty) y ↔ vfree_in (Var name ty) y := by
  intro n u t; induction t <;> simp_all [vfree_in,VFREE_IN,ne_comm]

/- HOL4: variant [x] (Var name ty) = Var (VARIANT x (explode name) ty) ty -/
theorem variant_vsubst_thm (x : term) (name : mlstring) (ty : type) :
  variant [x] (Var name ty) = Var (VARIANT x (explode name) ty) ty := by
  obtain ⟨p,q⟩ := primedSpec x (explode name) ty
  change _ = Var (primed (explode name) (VARIANT_PRIMES x (explode name) ty)) _
  change ¬ VFREE_IN (Var (primed (explode name) (VARIANT_PRIMES x (explode name) ty)) ty) x at p
  generalize VARIANT_PRIMES x (explode name) ty = n at *
  induction n generalizing name with
  | zero =>
    simp [primed,GENLIST,implode_explode] at p ⊢
    rw [variant,dif_neg]
    simpa [EXISTS,← vfree_in_thm] using p
  | succ n ih =>
    have eq (k : Nat) : primed (explode name) (k+1) =
        primed (explode (strcat name (mlit "'"))) k := by
      have gen (m : Nat) : GENLIST (K (chr '\'')) (m+1) = chr '\'' :: GENLIST (K (chr '\'')) m := by
        induction m with
        | zero => rfl
        | succ m i => rw [GENLIST, i, SNOC]; exact congrArg (List.cons _) i
      rw [primed,primed,gen,explode_strcat,show explode (mlit "'") = [chr '\''] from rfl,List.append_assoc]
      rfl
    have h := q 0 (by omega)
    simp [primed,GENLIST,implode_explode,vfree_in_thm] at h
    rw [variant,dif_pos (by simpa [EXISTS] using h),eq]
    exact ih _ (fun m l => by rw [← eq]; exact q _ (by omega)) (by rwa [← eq])

/- HOL4: (∀ilist x ty. VSUBST ilist (Var x ty) = REV_ASSOCD (Var x ty) ilist (Var x ty)) ∧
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
      (let ilist' := FILTER (fun (s', s) => s ≠ v) ilist
       let t' := VSUBST ilist' t
       if EXISTS (fun (s', s) => VFREE_IN v s' ∧ VFREE_IN s t) ilist' then
         let (x, ty) := dest_var v
         let z := variant [t'] (Var x ty)
         let ilist'' := (z, v) :: ilist'
         Abs z (VSUBST ilist'' t)
       else Abs v t')) := by
  refine ⟨by intros; rw [VSUBST],by intros; rw [VSUBST],by intros; rw [VSUBST],?_⟩
  intro l v t
  rw [VSUBST]
  simp only [variant_vsubst_thm]

/- HOL4: !xs ys x. MEM x (union xs ys) <=> MEM x xs \/ MEM x ys -/
theorem MEM_union {α : Type} [Nonempty α] :
  ∀ (xs ys : List α) (x : α), MEM x (overloading_holSyntaxExtra.union xs ys) ↔ MEM x xs ∨ MEM x ys := by
  intro xs ys x
  unfold overloading_holSyntaxExtra.union
  induction xs with
  | nil => simp [itlist,MEM]
  | cons a l ih =>
    rw [itlist, overloading_holSyntaxExtra.insert]
    split <;> simp_all [MEM] <;> grind

/- HOL4: !xs ys. EXISTS P (union xs ys) <=> EXISTS P xs \/ EXISTS P ys -/
theorem EXISTS_union {α : Type} [Nonempty α] (P : α → Prop) :
  ∀ (xs ys : List α), EXISTS P (overloading_holSyntaxExtra.union xs ys) ↔ EXISTS P xs ∨ EXISTS P ys := by
  simp only [exists_mem_iff, MEM_union]
  simp [MEM]; grind

/- HOL4: !a x. MEM x (frees a) = ?n ty. (x = Var n ty) /\ MEM (Var n ty) (frees a) -/
theorem MEM_frees_EQ :
  ∀ (a x : term), MEM x (frees a) ↔ (∃ (n : mlstring) (ty : type), x = Var n ty ∧ MEM (Var n ty) (frees a)) := by
  intro t x
  constructor
  · induction t with
    | Var => simp [frees,MEM]
    | Const => simp [frees,MEM]
    | Comb s t i j =>
      simp only [frees,MEM_union] at *
      grind
    | Abs v t _ ih =>
      simp only [frees,subtract,filter_mem_aux,MEM] at *
      grind
  · rintro ⟨_,_,rfl,h⟩; exact h

/- HOL4: welltyped a ⇒ variant (frees a) (Var name ty1) = Var (VARIANT a (explode name) ty1) ty1 -/
theorem variant_inst_thm (a : term) (name : mlstring) (ty1 : type) :
  welltyped a → variant (frees a) (Var name ty1) = Var (VARIANT a (explode name) ty1) ty1 := by
  intro w
  have eq (n : mlstring) : EXISTS (vfree_in (Var n ty1)) (frees a) ↔ VFREE_IN (Var n ty1) a := by
    rw [exists_mem_iff]
    induction a with
    | Var => simp [frees,MEM,vfree_in,VFREE_IN,eq_comm]
    | Const => simp [frees,MEM,VFREE_IN]
    | Comb s t i j =>
      obtain ⟨p,q,_⟩ := (WELLTYPED_CLAUSES.2.2.1 ..).mp w
      simp only [VFREE_IN,← i p,← j q,frees,MEM_union]
      grind
    | Abs v t _ i =>
      obtain ⟨x,u,rfl,p⟩ := (WELLTYPED_CLAUSES.2.2.2 ..).mp w
      rw [VFREE_IN,← i p]
      simp only [frees,subtract,MEM,filter_mem_aux,List.mem_singleton]
      have h (y : term) (m : MEM y (frees t)) (q : vfree_in (Var n ty1) y) : y = Var n ty1 := by
        obtain ⟨_,_,rfl,_⟩ := (MEM_frees_EQ ..).mp m
        simpa [vfree_in,eq_comm] using q
      grind [vfree_in]
  rw [← variant_vsubst_thm]
  induction name using (_root_.measure (fun x => Aux.Overloading.var_len_list (frees a) + 1 - strlen x)).wf.induction with
  | h n ih =>
    conv => lhs; rw [variant]
    conv => rhs; rw [variant]
    by_cases k : EXISTS (vfree_in (Var n ty1)) (frees a)
    · have b := Aux.Overloading.EXISTS_vfree_in_var_len _ k
      have p := (vfree_in_thm ..).mp ((eq n).mp k)
      rw [dif_pos k,dif_pos (show EXISTS _ [a] from Or.inl p)]
      apply ih
      change _ - strlen _ < _ - strlen _
      rw [strlen_strcat,Aux.Overloading.strlen_mlit_prime]
      simp only [Aux.Overloading.var_name_len] at b
      omega
    · have p := mt (eq n).mpr k
      simp [k,EXISTS,← vfree_in_thm,p]

/- HOL4: ∀v t env tyin. welltyped (Abs v t) ⇒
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
  ∀ (v t : term) (env : List (term × term)) (tyin : Subst), welltyped (Abs v t) →
    INST_CORE env tyin (Abs v t) =
      (let (x, ty) := dest_var v
       let ty' := TYPE_SUBST tyin ty
       let v' := Var x ty'
       let env' := (v, v') :: env
       let tres := INST_CORE env' tyin t
       if IS_RESULT tres then Result (Abs v' (RESULT tres))
       else
         let w := CLASH tres
         if w ≠ v' then tres
         else
           let (x', _0) := dest_var (variant (frees (RESULT (INST_CORE [] tyin t))) (Var x ty'))
           let t' := VSUBST [(Var x' ty, Var x ty)] t
           let env'' := (Var x' ty, Var x' ty') :: env
           let tres' := INST_CORE env'' tyin t'
           if IS_RESULT tres' then Result (Abs (Var x' ty') (RESULT tres')) else tres') := by
  intro v t e i w
  have p := ((WELLTYPED_CLAUSES.2.2.2 v t).mp w)
  obtain ⟨x,u,rfl,q⟩ := p
  have h := variant_inst_thm (INST i t) x (TYPE_SUBST i u) (INST_WELLTYPED _ _ q)
  unfold INST at h
  rw [INST_CORE]
  simp only [dest_var,h]

/- HOL4: ∀thyh c. thyh |- c ⇒ theory_ok (FST thyh) -/
theorem proves_theory_ok :
  ∀ (thyh : overloading_holSyntax.thy × List term) (c : term), proves thyh c → theory_ok (Prod.fst thyh) := by
  intro p t h
  induction h <;> assumption

/- HOL4: ∀thy. theory_ok thy ⇒ is_std_sig (sigof thy) -/
theorem theory_ok_sig :
  ∀ (thy : overloading_holSyntax.thy), theory_ok thy → is_std_sig (sigof thy) := by
  exact fun _ h => h.2.2

/- HOL4: ∀thyh c. thyh |- c ⇒
      hypset_ok (SND thyh) ∧
      EVERY (λp. term_ok (sigof (FST thyh)) p ∧ p has_type Bool) (c::(SND thyh)) -/
end overloading_holSyntaxExtra

namespace Aux.M14PartA
open HOL mlstring holSyntaxLib overloading_holSyntax overloading_holSyntaxExtra

theorem validEq {s : sig} {x y : term} (k : is_std_sig s)
    (p : term_ok s x) (q : term_ok s y) (h : typeof x = typeof y) :
    term_ok s (equation x y) ∧ has_type (equation x y) overloading_holSyntax.Bool :=
  ⟨(term_ok_equation _ _ _ k).mpr ⟨p,q,h.symm⟩,(EQUATION_HAS_TYPE_BOOL ..).mpr
    ⟨term_ok_welltyped _ _ p,term_ok_welltyped _ _ q,h⟩⟩

theorem validImage {P : term → Prop} {f : term → term} {l : List term} {x : term}
    (k : ∀ t, P t → P (f t)) (p : EVERY P (x::l)) : EVERY P (f x :: term_image f l) := by
  refine ⟨k _ p.1,every_iff.mpr ?_⟩
  intro t m
  obtain ⟨a,b,rfl⟩ := MEM_term_image_imp _ _ _ m
  exact k _ (every_iff.mp p.2 a b)

end Aux.M14PartA

namespace overloading_holSyntaxExtra
open HOL mlstring holSyntaxLib overloading_holSyntax _root_.Aux.M14PartA

theorem proves_term_ok :
  ∀ (thyh : overloading_holSyntax.thy × List term) (c : term), proves thyh c → hypset_ok (Prod.snd thyh) ∧
    EVERY (fun (p : term) => term_ok (sigof (Prod.fst thyh)) p ∧
    has_type p overloading_holSyntax.Bool) (c :: Prod.snd thyh) := by
  intro lhs c h
  have s := (proves_theory_ok _ _ h).2.2
  induction h with
  | REFL k a => exact ⟨hypset_ok_nil,validEq s a a rfl,trivial⟩
  | ASSUME k a b => exact ⟨hypset_ok_sing _,⟨b,a⟩,⟨b,a⟩,trivial⟩
  | axioms k a => exact ⟨hypset_ok_nil,k.2.1 _ a,trivial⟩
  | @BETA th ty t x k a b =>
    refine ⟨hypset_ok_nil,validEq s ?_ b ?_,trivial⟩
    · rw [term_ok,term_ok]
      exact ⟨⟨_,_,rfl,a,b⟩,a,⟨_,.comb (.abs ((WELLTYPED _).mp (term_ok_welltyped _ _ b))) .var⟩⟩
    · simp [typeof,codomain,Fun]
  | ABS _ a _ i =>
    obtain ⟨k,⟨p,_⟩,q⟩ := i s
    obtain ⟨u,v,e⟩ := (term_ok_equation _ _ _ s).mp p
    refine ⟨k,validEq s ?_ ?_ ?_,q⟩
    · rw [term_ok]; exact ⟨_,_,rfl,a,u⟩
    · rw [term_ok]; exact ⟨_,_,rfl,a,v⟩
    · simp [typeof,e]
  | DEDUCT_ANTISYM _ _ i j =>
    obtain ⟨k,⟨a,b⟩,p⟩ := i s
    obtain ⟨l,⟨c,d⟩,q⟩ := j s
    exact ⟨hypset_ok_term_union _ _ ⟨hypset_ok_term_remove _ k _,hypset_ok_term_remove _ l _⟩,
      validEq s a c ((WELLTYPED_LEMMA _ _ b).trans (WELLTYPED_LEMMA _ _ d).symm),
      EVERY_term_union _ _ _ ⟨EVERY_term_remove _ _ _ p,EVERY_term_remove _ _ _ q⟩⟩
  | EQ_MP _ _ e i j =>
    obtain ⟨k,⟨a,_⟩,p⟩ := i s
    obtain ⟨l,⟨_,b⟩,q⟩ := j s
    obtain ⟨u,v,f⟩ := (term_ok_equation _ _ _ s).mp a
    have g := f.trans ((ACONV_TYPE _ _ e ⟨term_ok_welltyped _ _ u,⟨_,b⟩⟩).trans (WELLTYPED_LEMMA _ _ b))
    exact ⟨hypset_ok_term_union _ _ ⟨k,l⟩,⟨v,g ▸ (WELLTYPED _).mp (term_ok_welltyped _ _ v)⟩,
      EVERY_term_union _ _ _ ⟨p,q⟩⟩
  | MK_COMB _ _ w i j =>
    obtain ⟨k,⟨a,_⟩,p⟩ := i s
    obtain ⟨l,⟨b,_⟩,q⟩ := j s
    obtain ⟨u,v,f⟩ := (term_ok_equation _ _ _ s).mp a
    obtain ⟨m,n,g⟩ := (term_ok_equation _ _ _ s).mp b
    refine ⟨hypset_ok_term_union _ _ ⟨k,l⟩,validEq s ?_ ?_ ?_,EVERY_term_union _ _ _ ⟨p,q⟩⟩
    · rw [term_ok]; exact ⟨u,m,w⟩
    · rw [term_ok]
      refine ⟨v,n,(WELLTYPED_CLAUSES.2.2.1 ..).mpr ⟨term_ok_welltyped _ _ v,term_ok_welltyped _ _ n,?_⟩⟩
      rw [f,g]; exact ((WELLTYPED_CLAUSES.2.2.1 ..).mp w).2.2
    · simp [typeof,f]
  | INST k _ i =>
    obtain ⟨h,p⟩ := i s
    refine ⟨hypset_ok_term_image _ _ h,validImage ?_ p⟩
    rintro t ⟨a,b⟩
    refine ⟨term_ok_VSUBST _ _ _ ⟨a,k⟩,VSUBST_HAS_TYPE _ _ _ ⟨b,?_⟩⟩
    intro x y e
    obtain ⟨n,u,f,g,_⟩ := k x y e
    exact ⟨n,u,f,g⟩
  | INST_TYPE k _ i =>
    obtain ⟨h,p⟩ := i s
    refine ⟨hypset_ok_term_image _ _ h,validImage ?_ p⟩
    rintro t ⟨a,b⟩
    exact ⟨term_ok_INST _ _ _ ⟨a,k⟩,INST_HAS_TYPE _ _ _ _ ⟨b,(TYPE_SUBST_Bool _).symm⟩⟩

/- HOL4: ∀c1 c2 h1 h2 thy.
    (thy,h1) |- c1 ∧ (thy,h2) |- c2 ⇒ (thy,term_union (term_remove c2 h1) (term_remove c1 h2)) |- c1 === c2 -/
theorem deductAntisym_equation :
  ∀ (c1 c2 : term) (h1 h2 : List term) (thy : overloading_holSyntax.thy), proves (thy, h1) c1 ∧
    proves (thy, h2) c2 → proves (thy, term_union (term_remove c2 h1) (term_remove c1 h2)) (equation c1 c2) := by
  exact fun _ _ _ _ _ h => .DEDUCT_ANTISYM h.1 h.2

/- HOL4: ∀h1 h2 p p' q thy. (thy,h1) |- p === q ⇒ (thy,h2) |- p' ⇒ ACONV p p' ⇒ (thy,term_union h1 h2) |- q -/
theorem eqMp_equation :
  ∀ (h1 h2 : List term) (p p' q : term) (thy : overloading_holSyntax.thy), proves (thy, h1) (equation p q) →
    proves (thy, h2) p' → ACONV p p' → proves (thy, term_union h1 h2) q := by
  exact fun _ _ _ _ _ _ h k e => .EQ_MP h k e

/- HOL4: ∀t thy. theory_ok thy ∧ term_ok (sigof thy) t ⇒ (thy,[]) |- t === t -/
theorem refl_equation :
  ∀ (t : term) (thy : overloading_holSyntax.thy), theory_ok thy ∧
    term_ok (sigof thy) t → proves (thy, []) (equation t t) := by
  exact fun _ _ h => .REFL h.1 h.2

/- HOL4: ∀h1 h2 l1 l2 r1 r2 thy.
    (thy,h1) |- l1 === r1 ⇒
    (thy,h2) |- l2 === r2 ⇒
    welltyped (Comb l1 l2) ⇒
    (thy,term_union h1 h2) |- Comb l1 l2 === Comb r1 r2 -/
theorem appThm_equation :
  ∀ (h1 h2 : List term) (l1 l2 r1 r2 : term) (thy : overloading_holSyntax.thy), proves (thy,
    h1) (equation l1 r1) → proves (thy, h2) (equation l2 r2) → welltyped (Comb l1 l2) →
    proves (thy, term_union h1 h2) (equation (Comb l1 l2) (Comb r1 r2)) := by
  exact fun _ _ _ _ _ _ _ h k e => .MK_COMB h k e

/- HOL4: ∀thy h c a. (thy,h) |- c ∧ term_ok (sigof thy) a ∧ (a has_type Bool) ⇒
      (thy,term_union [a] h) |- c -/
end overloading_holSyntaxExtra

namespace Aux.M14PartA
open HOL mlstring holSyntaxLib overloading_holSyntax overloading_holSyntaxExtra

theorem insertRemoved (a : term) (l : List term) :
    hypset_ok l → term_union (term_remove a l) [a] = term_union [a] l := by
  intro h
  induction l with
  | nil => simp [term_remove_nil,term_union_thm.1,term_union_thm.2.1]
  | cons b l ih =>
    obtain ⟨p,q⟩ := (hypset_ok_cons ..).mp h
    rw [removeCons,term_union_thm.2.2]
    have g := orda_sym [] a b
    cases k : orda [] a b <;> simp [k,flip_ord,invert_comparison,ZIP,MAP] at g
    · simp [term_union_thm.2.2,← g,term_union_thm.1,term_union_thm.2.1]
    · simp only [term_union_thm.1]
      have z := (ACONV_eq_orda ..).mpr k
      have u := (every_iff (l := l) (p := alpha_lt a)).mpr (fun t m => (alpha_lt_trans_ACONV ..).1 ⟨z,every_iff.mp p _ m⟩)
      cases l with
      | nil => simp [term_union_thm.1]
      | cons t l => simp [term_union_thm.2.2,show orda [] t a = GREATER from gtAlpha u.1,term_union_thm.1,term_union_thm.2.1]
    · simp [term_union_thm.2.2,← g,ih q]

theorem unionSelfLeft (a : term) (l : List term) (h : hypset_ok l) :
    term_union (term_union [a] l) [a] = term_union [a] l := by
  have m := hypset_ok_term_union _ _ ⟨hypset_ok_sing a,h⟩
  have b := MEM_term_union_first _ _ a ⟨hypset_ok_sing a,h,.head _⟩
  generalize term_union [a] l = r at *
  induction r with
  | nil => cases b
  | cons u r ih =>
    obtain ⟨p,q⟩ := (hypset_ok_cons ..).mp m
    rw [term_union_thm.2.2]
    rcases List.mem_cons.mp b with rfl|g
    · simp [(ACONV_eq_orda ..).mp (ACONV_REFL _),term_union_thm.2.1]
    · simp [show orda [] u a = LESS from every_iff.mp p _ g,ih q g]

end Aux.M14PartA

namespace overloading_holSyntaxExtra
open HOL mlstring holSyntaxLib overloading_holSyntax _root_.Aux.M14PartA

theorem addAssum :
  ∀ (thy : overloading_holSyntax.thy) (h : List term) (c a : term), proves (thy, h) c ∧
    term_ok (sigof thy) a ∧ has_type a overloading_holSyntax.Bool → proves (thy, term_union [a] h) c := by
  rintro s l c a ⟨p,q,r⟩
  have k := proves.ASSUME (proves_theory_ok _ _ p) r q
  have v := proves.EQ_MP (proves.DEDUCT_ANTISYM k p) k (ACONV_REFL _)
  have h := (proves_term_ok _ _ p).1
  have w : term_remove c [a] = [] ∨ term_remove c [a] = [a] := by
    rw [removeCons]; cases orda [] c a <;> simp [term_remove_nil]
  rcases w with w|w
  · rw [w,term_union_thm.1,insertRemoved _ _ h] at v; exact v
  · rw [w,unionSelfLeft _ _ (hypset_ok_term_remove _ h _)] at v
    have e : term_union [a] (term_remove a l) = term_union [a] l := by
      clear v k p
      induction l with
      | nil => simp [term_remove_nil]
      | cons b t ih =>
        obtain ⟨m,n⟩ := (hypset_ok_cons ..).mp h
        rw [removeCons,term_union_thm.2.2 a [] b t]
        cases g : orda [] a b
        · simp [term_union_thm.2.2,g]
        · simp only [term_union_thm.1]
          exact term_union_sing_lt _ _ (every_iff.mpr fun x p => (alpha_lt_trans_ACONV ..).1 ⟨(ACONV_eq_orda ..).mpr g,every_iff.mp m _ p⟩)
        · simp [term_union_thm.2.2,g,ih n]
    rwa [e] at v

/- HOL4: ∀thyh c c'. thyh |- c ∧ ACONV c c' ∧ welltyped c' ⇒ thyh |- c' -/
theorem proves_concl_ACONV :
  ∀ (thyh : overloading_holSyntax.thy × List term) (c c' : term), proves thyh c ∧ ACONV c c' ∧
    welltyped c' → proves thyh c' := by
  rintro ⟨s,l⟩ a b ⟨h,e,w⟩
  have p := ((proves_term_ok _ _ h).2).1.1
  have q := term_ok_aconv s.1 a b ⟨e,p,w⟩
  have k := proves.EQ_MP (proves.REFL (proves_theory_ok _ _ h) q) h (ACONV_SYM _ _ e)
  simpa [term_union_thm] using k

/- HOL4: ∀thy c h' h1 h.
    (thy,h1++h) |- c ∧
    hypset_ok (h1++h') ∧
    EVERY (λx. EXISTS (ACONV x) h') h ∧
    EVERY (λx. term_ok (sigof thy) x ∧ x has_type Bool) h'
    ⇒ (thy,h1++h') |- c -/
end overloading_holSyntaxExtra

namespace Aux.M14PartA
open HOL mlstring holSyntaxLib overloading_holSyntax overloading_holSyntaxExtra

theorem hypUnique (l : List term) (h : hypset_ok l) (x y : term)
    (a : x ∈ l) (b : y ∈ l) (e : ACONV x y) : x = y := by
  induction l with
  | nil => cases a
  | cons z l ih =>
    obtain ⟨p,q⟩ := (hypset_ok_cons ..).mp h
    rcases List.mem_cons.mp a with rfl|ma <;> rcases List.mem_cons.mp b with rfl|b
    · rfl
    · exact (alpha_lt_not_refl _ ((alpha_lt_trans_ACONV ..).2 ⟨every_iff.mp p _ b,ACONV_SYM _ _ e⟩)).elim
    · exact (alpha_lt_not_refl _ ((alpha_lt_trans_ACONV ..).2 ⟨every_iff.mp p _ ma,e⟩)).elim
    · exact ih q ma b

theorem insertOthers (l : List term) (x y : term) (m : y ∈ l) (e : ¬ACONV x y) :
    y ∈ term_union [x] l := by
  induction l with
  | nil => cases m
  | cons z l ih =>
    rw [term_union_thm.2.2]
    cases k : orda [] x z <;> simp_all [term_union_thm.1,ACONV_eq_orda] <;> grind

theorem addList (s : thy) (c : term) (l r : List term) (p : proves (s,l) c)
    (h : hypset_ok r) (k : EVERY (fun t => term_ok (sigof s) t ∧ has_type t overloading_holSyntax.Bool) r) :
    ∃ u, proves (s,u) c ∧ r ⊆ u ∧ ∀ x ∈ u, x ∈ r ∨ x ∈ l := by
  induction r with
  | nil => exact ⟨l,p,by simp,fun _ a => .inr a⟩
  | cons a r ih =>
    obtain ⟨q,b⟩ := (hypset_ok_cons ..).mp h
    obtain ⟨u,t,i,j⟩ := ih b k.2
    refine ⟨term_union [a] u,addAssum _ _ _ _ ⟨t,k.1⟩,?_,?_⟩
    · intro x m
      rcases List.mem_cons.mp m with rfl|m
      · exact (unionMem _ _ _).2.1 (.head _)
      · exact insertOthers _ _ _ (i m) (fun e => alpha_lt_not_refl _ ((alpha_lt_trans_ACONV ..).2
          ⟨every_iff.mp q _ m,ACONV_SYM _ _ e⟩))
    · intro x m
      rcases (unionMem _ _ _).1 m with w|w
      · exact .inl (List.mem_cons.mpr (.inl (List.mem_singleton.mp w)))
      · exact (j x w).imp_left (fun g => .tail _ g)

end Aux.M14PartA

namespace overloading_holSyntaxExtra
open HOL mlstring holSyntaxLib overloading_holSyntax _root_.Aux.M14PartA

theorem proves_ACONV_lemma :
  ∀ (thy : overloading_holSyntax.thy) (c : term) (h' h1 h : List term), proves (thy, h1 ++ h) c ∧
    hypset_ok (h1 ++ h') ∧ EVERY (fun (x : term) => EXISTS (ACONV x) h') h ∧
    EVERY (fun (x : term) => term_ok (sigof thy) x ∧
    has_type x overloading_holSyntax.Bool) h' → proves (thy, h1 ++ h') c := by
  rintro s c r z l ⟨p,h,g,k⟩
  have a := (proves_term_ok _ _ p).2.2
  have b : EVERY (fun t => term_ok (sigof s) t ∧ has_type t overloading_holSyntax.Bool) (z ++ r) := by
    apply every_iff.mpr
    intro x m
    rcases List.mem_append.mp m with m|m
    · exact every_iff.mp a x (List.mem_append.mpr (.inl m))
    · exact every_iff.mp k x m
  obtain ⟨u,t,i,j⟩ := addList s c _ _ p h b
  have w := (proves_term_ok _ _ t).1
  suffices u = z ++ r by rwa [← this]
  apply (hypset_ok_eq _ _ ⟨w,h⟩).mpr
  funext x
  apply propext
  refine ⟨fun m => ?_,fun m => i m⟩
  rcases j x m with q|q
  · exact q
  rcases List.mem_append.mp q with q|q
  · exact List.mem_append.mpr (.inl q)
  obtain ⟨y,f,e⟩ := exists_mem_iff.mp (every_iff.mp g x q)
  have v : y ∈ z ++ r := List.mem_append.mpr (.inr f)
  rw [hypUnique u w x y m (i v) e]
  exact v

/- HOL4: ∀thy h' c' h c.
      (thy,h) |- c ∧ welltyped c' ∧ ACONV c c' ∧
      hypset_ok h' ∧
      EVERY (λx. EXISTS (ACONV x) h') h ∧
      EVERY (λx. term_ok (sigof thy) x ∧ x has_type Bool) h'
      ⇒ (thy,h') |- c' -/
theorem proves_ACONV :
  ∀ (thy : overloading_holSyntax.thy) (h' : List term) (c' : term) (h : List term) (c : term), proves (thy,
    h) c ∧ welltyped c' ∧ ACONV c c' ∧ hypset_ok h' ∧ EVERY (fun (x : term) => EXISTS (ACONV x) h') h ∧
    EVERY (fun (x : term) => term_ok (sigof thy) x ∧
    has_type x overloading_holSyntax.Bool) h' → proves (thy, h') c' := by
  rintro s r b l a ⟨p,w,e,q,f,g⟩
  exact proves_concl_ACONV _ _ _ ⟨proves_ACONV_lemma s a r [] l ⟨p,q,f,g⟩,e,w⟩

/- HOL4: ∀thyh p q. thyh |- p === q ⇒ thyh |- q === p -/
theorem sym_equation :
  ∀ (thyh : overloading_holSyntax.thy × List term) (p q : term), proves thyh (equation p q) →
    proves thyh (equation q p) := by
  rintro ⟨s,l⟩ p q h
  have t := proves_theory_ok _ _ h
  have k := (proves_term_ok _ _ h).2.1.1
  obtain ⟨a,b,w⟩ := (show term_ok (sigof s) (overloading_holSyntax.Equal (typeof p)) ∧ term_ok (sigof s) p ∧ welltyped (Comb (overloading_holSyntax.Equal (typeof p)) p) from by
    rw [equation,term_ok,term_ok] at k; exact k.1)
  have u := proves.MK_COMB (proves.REFL t a) h w
  have v := proves.MK_COMB u (proves.REFL t b) (term_ok_welltyped _ _ ((term_ok_equation _ p p t.2.2).mpr ⟨b,b,rfl⟩))
  have f := proves.EQ_MP v (proves.REFL t b) (ACONV_REFL _)
  have e := ((EQUATION_HAS_TYPE_BOOL _ _).mp (proves_term_ok _ _ h).2.1.2).2.2
  rw [equation,← e]
  simpa only [term_union_thm.1,term_union_thm.2.1] using f

/- HOL4: ∀thyh p q ty.
      thyh |- Comb (Comb (Equal ty) p) q ⇒
      thyh |- Comb (Comb (Equal ty) q) p -/
theorem sym :
  ∀ (thyh : overloading_holSyntax.thy × List term) (p q : term) (ty : type),
    proves thyh (Comb (Comb (overloading_holSyntax.Equal ty) p) q) →
    proves thyh (Comb (Comb (overloading_holSyntax.Equal ty) q) p) := by
  intro s p q t h
  have g := (proves_term_ok _ _ h).2.1.2
  cases g with
  | comb a b =>
    cases a with
    | comb k d =>
      cases k
      rw [equation_intro _ _ _ (WELLTYPED_LEMMA _ _ d).symm] at h
      rw [equation_intro _ _ _ (WELLTYPED_LEMMA _ _ b).symm]
      exact sym_equation _ _ _ h

/- HOL4: ∀thy h1 h2 t1 t2a t2b t3.
      (thy,h2) |- t2b === t3 ⇒
      (thy,h1) |- t1 === t2a ⇒
      ACONV t2a t2b ⇒
      (thy,term_union h1 h2) |- t1 === t3 -/
theorem trans_equation :
  ∀ (thy : overloading_holSyntax.thy) (h1 h2 : List term) (t1 t2a t2b t3 : term), proves (thy,
    h2) (equation t2b t3) → proves (thy, h1) (equation t1 t2a) → ACONV t2a t2b →
    proves (thy, term_union h1 h2) (equation t1 t3) := by
  intro s l r a b c d h g e
  have k := proves_theory_ok _ _ g
  have p := (proves_term_ok _ _ g).2.1.1
  rw [equation,term_ok,term_ok] at p
  have w := (EQUATION_HAS_TYPE_BOOL _ _).mp (proves_term_ok _ _ g).2.1.2
  have z := (EQUATION_HAS_TYPE_BOOL _ _).mp (proves_term_ok _ _ h).2.1.2
  have u := ACONV_TYPE _ _ e ⟨w.2.1,z.1⟩
  have m := proves.MK_COMB (proves.REFL k p.1.1) (sym_equation _ _ _ g)
    (show welltyped (Comb (overloading_holSyntax.Equal (typeof a)) b) by
      rw [w.2.2]; exact ⟨_,.comb .const ((WELLTYPED _).mp w.2.1)⟩)
  have q := (proves_term_ok _ _ h).2.1.1
  rw [equation,term_ok] at q
  have v := proves.MK_COMB m (proves.REFL k q.2.1)
    (show welltyped (Comb (Comb (overloading_holSyntax.Equal (typeof a)) b) d) by
      rw [w.2.2]; exact (welltyped_equation _ _).mpr ((EQUATION_HAS_TYPE_BOOL _ _).mpr ⟨w.2.1,z.2.1,u.trans z.2.2⟩))
  have y := proves.EQ_MP v h (by
    rw [equation,← u,← w.2.2]
    simp only [ACONV,overloading_holSyntax.RACONV]
    exact .comb (.comb .const e) (ACONV_REFL _))
  simpa only [term_union_thm.1,term_union_thm.2.1] using y

/- HOL4: ∀thy h1 h2 t1 t2a t2b t3 ty.
      (thy,h2) |- Comb (Comb (Equal ty) t2b) t3 ⇒
      (thy,h1) |- Comb (Comb (Equal ty) t1) t2a ⇒
      ACONV t2a t2b ⇒
      (thy,term_union h1 h2) |- Comb (Comb (Equal ty) t1) t3 -/
theorem trans :
  ∀ (thy : overloading_holSyntax.thy) (h1 h2 : List term) (t1 t2a t2b t3 : term) (ty : type), proves (thy,
    h2) (Comb (Comb (overloading_holSyntax.Equal ty) t2b) t3) →
    proves (thy, h1) (Comb (Comb (overloading_holSyntax.Equal ty) t1) t2a) → ACONV t2a t2b →
    proves (thy, term_union h1 h2) (Comb (Comb (overloading_holSyntax.Equal ty) t1) t3) := by
  intro s l r a b c d t h g e
  have f : ∀ x y z, proves (s,z) (Comb (Comb (overloading_holSyntax.Equal t) x) y) → t = typeof x := by
    intro x y z p
    have k := (proves_term_ok _ _ p).2.1.2
    cases k with
    | comb a _ =>
      cases a with
      | comb b c => cases b; exact (WELLTYPED_LEMMA _ _ c).symm
  have i := f _ _ _ g
  rw [equation_intro _ _ _ (f _ _ _ h)] at h
  rw [equation_intro _ _ _ i] at g ⊢
  exact trans_equation _ _ _ _ _ _ _ h g e

/- HOL4: ∀thy h1 c1 h2 c2. (thy,h1) |- c1 ∧ (thy,h2) |- c2 ⇒
      (thy,term_union h2 (term_remove c2 h1)) |- c1 -/
theorem proveHyp :
  ∀ (thy : overloading_holSyntax.thy) (h1 : List term) (c1 : term) (h2 : List term) (c2 : term), proves (thy,
    h1) c1 ∧ proves (thy, h2) c2 → proves (thy, term_union h2 (term_remove c2 h1)) c1 := by
  rintro s l a r b ⟨p,q⟩
  have t := proves.EQ_MP (proves.DEDUCT_ANTISYM q p) q (ACONV_REFL _)
  obtain ⟨h,g⟩ := proves_term_ok _ _ p
  obtain ⟨k,f⟩ := proves_term_ok _ _ q
  refine proves_ACONV _ _ _ _ _ ⟨t,⟨_,g.1.2⟩,ACONV_REFL _,
    hypset_ok_term_union _ _ ⟨k,hypset_ok_term_remove _ h _⟩,every_iff.mpr ?_,
    EVERY_term_union _ _ _ ⟨f.2,EVERY_term_remove _ _ _ g.2⟩⟩
  intro x m
  rw [exists_mem_iff]
  apply (unionMem _ _ _).2.2
  rcases (unionMem _ _ _).1 m with m|m
  · rcases (unionMem _ _ _).1 m with u|u
    · exact .inl (MEM_term_remove_imp _ _ _ u).1
    · exact .inr u
  · exact .inl m

/- HOL4: !x y ctxt upd.
  (subst_clos(dependency ctxt)) x y ==>
  (subst_clos(dependency(upd::ctxt))) x y -/
end overloading_holSyntaxExtra

namespace Aux.M14PartA
open HOL mlstring holSyntaxLib overloading_holSyntax overloading_holSyntaxExtra

theorem depMono {c d : List update} {x y : Node} (p : ∀ a ∈ c, a ∈ d)
    (h : dependency c x y) : dependency d x y := by
  cases h with
  | cc a b c d => exact .cc (p _ a) b c d
  | ct a b c d => exact .ct (p _ a) b c d
  | tc a b => exact .tc (p _ a) b
  | tt a b => exact .tt (p _ a) b
  | nc a b => exact .nc a (p _ b)
  | nt a b => exact .nt (p _ a) b
  | ar a b c d e f => exact .ar (p _ a) b c d e f

theorem orthMono {c d : List update} (p : ∀ a ∈ c, a ∈ d) (h : orth_ctxt d) : orth_ctxt c := by
  exact ⟨fun _ _ _ _ _ _ _ _ _ _ a b => h.1 _ _ _ _ _ _ _ _ _ _ (p _ a) (p _ b),
    fun _ _ _ _ _ _ _ _ a b => h.2 _ _ _ _ _ _ _ _ (p _ a) (p _ b)⟩

end Aux.M14PartA

namespace overloading_holSyntaxExtra
open HOL mlstring holSyntaxLib overloading_holSyntax _root_.Aux.M14PartA

theorem subst_clos_dependency_mono :
  ∀ (x y : Node) (ctxt : List update) (upd : update), subst_clos (dependency ctxt) x y →
    subst_clos (dependency (upd :: ctxt)) x y := by
  rintro x y c u ⟨a,b,s,rfl,rfl,h⟩
  exact ⟨a,b,s,rfl,rfl,depMono (fun _ m => .tail _ m) h⟩

/- HOL4: !x y ctxt. dependency ctxt x y ==> MEM (x,y) (dependency_compute ctxt) -/
theorem DEPENDENCY_IMP1 :
  ∀ (x y : Node) (ctxt : List update), dependency ctxt x y → MEM (x, y) (dependency_compute ctxt) := by
  intro x y c h
  unfold dependency_compute MEM
  apply List.mem_flatMap.mpr
  cases h with
  | cc a b t m | ct a b t m =>
    refine ⟨_,a,List.mem_flatMap.mpr ⟨_,b,?_⟩⟩
    have w := (WELLFORMED_COMPUTE_EQUIV _).mp ⟨_,t⟩
    simp [w,WELLTYPED_LEMMA _ _ t,m]
  | tc a b => exact ⟨_,a,List.mem_append.mpr (.inl (List.mem_append.mpr (.inl (List.mem_map_of_mem b))))⟩
  | tt a b => exact ⟨_,a,List.mem_append.mpr (.inl (List.mem_append.mpr (.inr (List.mem_map_of_mem b))))⟩
  | nc a b => exact ⟨_,b,List.mem_map_of_mem a⟩
  | nt a b => exact ⟨_,a,List.mem_map_of_mem (List.mem_map_of_mem (f := Tyvar) b)⟩
  | @ar n p a r u v x z h g e f m k =>
    subst u v
    refine ⟨_,h,List.mem_append.mpr (.inr ?_)⟩
    cases t : typeof p with
    | Tyvar => simp [t,is_fun] at g
    | Tyapp l ts =>
      simp [t,is_fun] at g
      obtain ⟨rfl,b⟩ := g
      match ts with
      | [] | [_] | _::_::_::_ => simp at b
      | [i,j] =>
        simp [t,domain] at k m ⊢
        grind

/- HOL4: !x y ctxt. MEM (x,y) (dependency_compute ctxt) ==> dependency ctxt x y -/
theorem DEPENDENCY_IMP2 :
  ∀ (x y : Node) (ctxt : List update), MEM (x, y) (dependency_compute ctxt) → dependency ctxt x y := by
  intro x y c h
  obtain ⟨u,m,h⟩ := List.mem_flatMap.mp h
  cases u with
  | NewAxiom => cases h
  | NewConst => obtain ⟨_,p,e⟩ := List.mem_map.mp h; cases e; exact .nc p m
  | NewType =>
    obtain ⟨_,p,e⟩ := List.mem_map.mp h
    obtain ⟨_,q,rfl⟩ := List.mem_map.mp p
    cases e; exact .nt m q
  | ConstSpec =>
    obtain ⟨⟨n,t⟩,p,h⟩ := List.mem_flatMap.mp h
    by_cases w : wellformed_compute t
    · have g := (WELLTYPED _).mp ((WELLFORMED_COMPUTE_EQUIV _).mpr w)
      simp only [w,not_true_eq_false,if_false,List.mem_append,List.mem_map] at h
      rcases h with ⟨_,q,e⟩|⟨_,q,e⟩ <;> cases e
      · exact .ct m p g q
      · exact .cc m p g q
    · simp [w] at h
  | TypeDefn n p a r =>
    rcases List.mem_append.mp h with h|h
    · rcases List.mem_append.mp h with h|h <;> obtain ⟨_,q,e⟩ := List.mem_map.mp h <;> cases e
      · exact .tc m q
      · exact .tt m q
    · split at h
      · rename_i l i j e
        split at h
        · rename_i f
          subst l
          have g : is_fun (typeof p) := by simp [e,is_fun]
          rcases List.mem_append.mp h with h|h <;> obtain ⟨_,q,k⟩ := List.mem_map.mp h <;> cases k
          · exact .ar m g (by simp [e,domain]) rfl q (.inl rfl)
          · exact .ar m g (by simp [e,domain]) rfl q (.inr rfl)
        · cases h
      · cases h

/- HOL4: !ctxt. CURRY $ set (dependency_compute ctxt) = dependency ctxt -/
theorem DEPENDENCY_EQUIV :
  ∀ (ctxt : List update), CURRY (LIST_TO_SET (dependency_compute ctxt)) = dependency ctxt := by
  intro c
  funext x y
  exact propext ⟨DEPENDENCY_IMP2 x y c, DEPENDENCY_IMP1 x y c⟩

/- HOL4: ∀c1 c2 c3. c1 extends c2 ∧ c2 extends c3 ⇒ c1 extends c3 -/
theorem extends_trans :
  ∀ (c1 c2 c3 : List update), «extends» c1 c2 ∧ «extends» c2 c3 → «extends» c1 c3 := by
  exact fun _ _ _ h => chain h.1 h.2

/- HOL4: ∀upd ctxt. upd updates ctxt ⇒
      (ALL_DISTINCT (MAP FST (type_list ctxt)) ⇒
       ALL_DISTINCT (MAP FST (type_list (upd::ctxt)))) ∧
      (ALL_DISTINCT (MAP FST (const_list ctxt)) ⇒
       ALL_DISTINCT (MAP FST (const_list (upd::ctxt)))) -/
end overloading_holSyntaxExtra

namespace Aux.M14PartA
open HOL mlstring holSyntaxLib overloading_holSyntax overloading_holSyntaxExtra

theorem boolFun : mlit "bool" ≠ mlit "fun" := by
  intro e
  have h := congrArg strlen e
  change 4 = 3 at h
  contradiction

theorem keyDomain {α β : Type} (l : List (α × β)) :
    FDOM (alist_to_fmap l) = LIST_TO_SET (MAP Prod.fst l) := by
  funext x
  induction l with
  | nil => simp [FDOM,alist_to_fmap,FEMPTY,LIST_TO_SET,MAP]
  | cons a l ih =>
    simp [FDOM,alist_to_fmap,FUPDATE,LIST_TO_SET,MAP] at *
    split <;> simp_all

theorem updKeys {u : update} {c : List update} (h : updates u c) :
    (ALL_DISTINCT (MAP Prod.fst (consts_of_upd u)) ∧ ALL_DISTINCT (MAP Prod.fst (types_of_upd u))) ∧
    DISJOINT (LIST_TO_SET (MAP Prod.fst (types_of_upd u))) (LIST_TO_SET (MAP Prod.fst (type_list c))) ∧
    DISJOINT (LIST_TO_SET (MAP Prod.fst (consts_of_upd u))) (LIST_TO_SET (MAP Prod.fst (const_list c))) := by
  have memSet (x : mlstring) (s : set mlstring) : x ∈ s ↔ s x := Iff.rfl
  cases h with
  | new_specification proof cond free ok =>
    unfold constspec_ok at ok
    split at ok
    · rename_i h
      simp [types_of_upd,consts_of_upd,h,disjList,MAP,ALL_DISTINCT]
    · rename_i h
      rw [ctxt_tmsof,keyDomain] at ok
      simpa [types_of_upd,consts_of_upd,h,disjList,MAP,MEM,ALL_DISTINCT,memSet,LIST_TO_SET,Function.comp_def] using ok
  | _ =>
    simp_all [consts_of_upd,types_of_upd,disjList,MAP,ALL_DISTINCT,ctxt_tmsof,ctxt_tysof,keyDomain,memSet,LIST_TO_SET,IN]

theorem adJoin {α : Type} {l r : List α} (p : ALL_DISTINCT l)
    (q : DISJOINT (LIST_TO_SET l) (LIST_TO_SET r)) (k : ALL_DISTINCT r) :
    ALL_DISTINCT (l ++ r) := by
  rw [disjList] at q
  induction l <;> simp_all [ALL_DISTINCT,LIST_TO_SET]

theorem subLook {α β : Type} [Nonempty β] {f g : fmap α β} {x : α} {y : β}
    (h : SUBMAP f g) (e : FLOOKUP f x = some y) : FLOOKUP g x = some y := by
  unfold FLOOKUP at *
  have p := h x (by simp [FDOM,e])
  cases k : g.look x <;> simp_all [FDOM,FAPPLY]

theorem subJoin {α β : Type} [Nonempty β] {l r : List (α × β)}
    (h : DISJOINT (LIST_TO_SET (MAP Prod.fst l)) (LIST_TO_SET (MAP Prod.fst r))) :
    SUBMAP (alist_to_fmap r) (alist_to_fmap (l ++ r)) := by
  intro x m
  have k : x ∉ MAP Prod.fst l := fun e => disjList.mp h x e (by rwa [← keyDomain])
  have q : (alist_to_fmap (l ++ r)).look x = (alist_to_fmap r).look x := by
    clear h
    induction l with
    | nil => rfl
    | cons a l ih =>
      simp only [MAP,List.map_cons,List.mem_cons,not_or] at k
      change (if x = a.1 then some a.2 else (alist_to_fmap (l ++ r)).look x) = _
      rw [if_neg k.1,ih k.2]
  simp [FDOM,FAPPLY,q] at * <;> assumption

theorem updSub {u : update} {c : List update} (h : updates u c) :
    SUBMAP (ctxt_tmsof c) (ctxt_tmsof (u::c)) ∧ SUBMAP (ctxt_tysof c) (ctxt_tysof (u::c)) := by
  obtain ⟨_,a,b⟩ := updKeys h
  exact ⟨subJoin b,subJoin a⟩

end Aux.M14PartA

namespace overloading_holSyntaxExtra
open HOL mlstring holSyntaxLib overloading_holSyntax _root_.Aux.M14PartA

theorem updates_ALL_DISTINCT :
  ∀ (upd : update) (ctxt : List update), updates upd ctxt → (ALL_DISTINCT (MAP Prod.fst (type_list ctxt)) →
    ALL_DISTINCT (MAP Prod.fst (type_list (upd :: ctxt)))) ∧
    (ALL_DISTINCT (MAP Prod.fst (const_list ctxt)) → ALL_DISTINCT (MAP Prod.fst (const_list (upd :: ctxt)))) := by
  intro u c h
  obtain ⟨⟨i,j⟩,a,b⟩ := updKeys h
  constructor
  · intro k
    change ALL_DISTINCT (MAP Prod.fst (types_of_upd u ++ type_list c))
    rw [MAP,List.map_append]
    exact adJoin j a k
  · intro k
    change ALL_DISTINCT (MAP Prod.fst (consts_of_upd u ++ const_list c))
    rw [MAP,List.map_append]
    exact adJoin i b k

/- HOL4: ∀ctxt1 ctxt2. ctxt2 extends ctxt1 ⇒
      (ALL_DISTINCT (MAP FST (type_list ctxt1)) ⇒
       ALL_DISTINCT (MAP FST (type_list ctxt2))) ∧
      (ALL_DISTINCT (MAP FST (const_list ctxt1)) ⇒
       ALL_DISTINCT (MAP FST (const_list ctxt2))) -/
theorem extends_ALL_DISTINCT :
  ∀ (ctxt1 ctxt2 : List update), «extends» ctxt2 ctxt1 → (ALL_DISTINCT (MAP Prod.fst (type_list ctxt1)) →
    ALL_DISTINCT (MAP Prod.fst (type_list ctxt2))) ∧
    (ALL_DISTINCT (MAP Prod.fst (const_list ctxt1)) → ALL_DISTINCT (MAP Prod.fst (const_list ctxt2))) := by
  intro c d h
  exact ⟨extends_ind (fun l => ALL_DISTINCT (MAP Prod.fst (type_list l)))
    (fun u l k => (updates_ALL_DISTINCT u l k.1).1 k.2) c d h,
    extends_ind (fun l => ALL_DISTINCT (MAP Prod.fst (const_list l)))
    (fun u l k => (updates_ALL_DISTINCT u l k.1).2 k.2) c d h⟩

/- HOL4: ALL_DISTINCT (MAP FST (const_list init_ctxt)) ∧
    ALL_DISTINCT (MAP FST (type_list init_ctxt)) -/
theorem init_ALL_DISTINCT :
  ALL_DISTINCT (MAP Prod.fst (const_list init_ctxt)) ∧ ALL_DISTINCT (MAP Prod.fst (type_list init_ctxt)) := by
  simp [init_ctxt,const_list,type_list,FLAT,MAP,types_of_upd,consts_of_upd,ALL_DISTINCT,boolFun]

/- HOL4: ∀upd ctxt.
    upd updates ctxt ⇒
    DISJOINT (FDOM (alist_to_fmap (consts_of_upd upd))) (FDOM (tmsof ctxt)) ∧
    DISJOINT (FDOM (alist_to_fmap (types_of_upd upd))) (FDOM (tysof ctxt)) -/
theorem updates_DISJOINT :
  ∀ (upd : update) (ctxt : List update), updates upd ctxt →
    DISJOINT (FDOM (alist_to_fmap (consts_of_upd upd))) (FDOM (ctxt_tmsof ctxt)) ∧
    DISJOINT (FDOM (alist_to_fmap (types_of_upd upd))) (FDOM (ctxt_tysof ctxt)) := by
  intro u c h
  obtain ⟨_,a,b⟩ := updKeys h
  rw [ctxt_tmsof,ctxt_tysof,keyDomain,keyDomain,keyDomain,keyDomain]
  exact ⟨b,a⟩

/- HOL4: ∀upd ctxt. upd updates ctxt ⇒
      ALL_DISTINCT (MAP FST (consts_of_upd upd)) ∧
      ALL_DISTINCT (MAP FST (types_of_upd upd)) -/
theorem updates_upd_ALL_DISTINCT :
  ∀ (upd : update) (ctxt : List update), updates upd ctxt → ALL_DISTINCT (MAP Prod.fst (consts_of_upd upd)) ∧
    ALL_DISTINCT (MAP Prod.fst (types_of_upd upd)) := by
  exact fun _ _ h => (updKeys h).1

/- HOL4: ∀upd ctxt. upd updates ctxt ⇒
      DISJOINT (set (MAP FST (types_of_upd upd))) (set (MAP FST (type_list ctxt))) ∧
      DISJOINT (set (MAP FST (consts_of_upd upd))) (set (MAP FST (const_list ctxt))) -/
theorem updates_upd_DISJOINT :
  ∀ (upd : update) (ctxt : List update), updates upd ctxt →
    DISJOINT (LIST_TO_SET (MAP Prod.fst (types_of_upd upd))) (LIST_TO_SET (MAP Prod.fst (type_list ctxt))) ∧
    DISJOINT (LIST_TO_SET (MAP Prod.fst (consts_of_upd upd))) (LIST_TO_SET (MAP Prod.fst (const_list ctxt))) := by
  exact fun _ _ h => (updKeys h).2

/- HOL4: ∀t tyenv tyenv'.
    tyenv ⊑ tyenv' ∧
    type_ok tyenv t ⇒
    type_ok tyenv' t -/
theorem type_ok_extend :
  ∀ (t : type) (tyenv tyenv' : tysig), SUBMAP tyenv tyenv' ∧ type_ok tyenv t → type_ok tyenv' t := by
  intro t a b
  induction t using tyInd with
  | var => simp [type_ok]
  | app n l ih =>
    simp only [type_ok,every_iff]
    exact fun h => ⟨subLook h.1 h.2.1,fun x m => ih x m ⟨h.1,h.2.2 x m⟩⟩

/- HOL4: ∀t tyenv tmenv tyenv' tmenv'.
    tyenv ⊑ tyenv' ∧ tmenv ⊑ tmenv' ∧
    term_ok (tyenv,tmenv) t ⇒
    term_ok (tyenv',tmenv') t -/
theorem term_ok_extend :
  ∀ (t : term) (tyenv : tysig) (tmenv : tmsig) (tyenv' : tysig) (tmenv' : tmsig), SUBMAP tyenv tyenv' ∧
    SUBMAP tmenv tmenv' ∧ term_ok (tyenv, tmenv) t → term_ok (tyenv', tmenv') t := by
  rintro t a b c d ⟨p,q,h⟩
  induction t with
  | Var => exact type_ok_extend _ _ _ ⟨p,h⟩
  | Const =>
    rw [term_ok] at h ⊢
    obtain ⟨t,g,k,w⟩ := h
    exact ⟨t,subLook q g,type_ok_extend _ _ _ ⟨p,k⟩,w⟩
  | Comb a b i j =>
    rw [term_ok] at h ⊢
    exact ⟨i h.1,j h.2.1,h.2.2⟩
  | Abs a b i j =>
    rw [term_ok] at h ⊢
    obtain ⟨x,t,rfl,k,w⟩ := h
    exact ⟨x,t,rfl,type_ok_extend _ _ _ ⟨p,k⟩,j w⟩

/- HOL4: ∀upd ctxt. upd updates ctxt ⇒
      term_ok (sigof (thyof ctxt)) tm ⇒
      term_ok (sigof (thyof (upd::ctxt))) tm -/
theorem term_ok_updates (tm : term) :
  ∀ (upd : update) (ctxt : List update), updates upd ctxt → term_ok (sigof (thyof ctxt)) tm →
    term_ok (sigof (thyof (upd :: ctxt))) tm := by
  intro u c h p
  exact term_ok_extend _ _ _ _ _ ⟨(updSub h).2,(updSub h).1,p⟩

/- HOL4: ∀tyenv tmenv tyenv' tmenv'.
    is_std_sig (tyenv,tmenv) ∧ tyenv ⊑ tyenv' ∧ tmenv ⊑ tmenv' ⇒
    is_std_sig (tyenv',tmenv') -/
theorem is_std_sig_extend :
  ∀ (tyenv : tysig) (tmenv : tmsig) (tyenv' : tysig) (tmenv' : tmsig), is_std_sig (tyenv, tmenv) ∧
    SUBMAP tyenv tyenv' ∧ SUBMAP tmenv tmenv' → is_std_sig (tyenv', tmenv') := by
  rintro a b c d ⟨⟨i,j,k⟩,p,q⟩
  exact ⟨subLook p i,subLook p j,subLook q k⟩

/- HOL4: ∀upd ctxt. upd updates ctxt ⇒ theory_ok (thyof ctxt) ⇒ theory_ok (thyof (upd::ctxt)) -/
end overloading_holSyntaxExtra

namespace Aux.M14PartA
open HOL mlstring holSyntaxLib overloading_holSyntax overloading_holSyntaxExtra

theorem sortPerm (t : term) : (mlstring_sort (tvars t)).Perm (tvars t) := by
  have q := (_root_.Aux.PERM_iff _ _).mp (PERM_STRING_SORT _ ((ALL_DISTINCT_MAP_explode _).mpr (tvars_ALL_DISTINCT t)))
  simpa [mlstring_sort,MAP,Function.comp_def,implode_explode] using q.symm.map implode

theorem specBody {c : List update} {o : Prop} {l : List (mlstring × term)} {p : term}
    (h : updates (ConstSpec o l p) c) (g : is_std_sig (ctxt_sigof c))
    {x : mlstring} {t : term} (m : (x,t) ∈ l) :
    term_ok (ctxt_sigof c) t ∧ type_ok (ctxt_tysof c) (typeof t) := by
  cases h with
  | new_specification a _ _ _ =>
    have u := (proves_term_ok _ _ a).2
    have w : term_ok (ctxt_sigof c) (equation (Var x (typeof t)) t) :=
      (every_iff.mp u.2 _ (List.mem_map.mpr ⟨_,m,rfl⟩)).1
    have z := ((term_ok_equation _ _ _ g).mp w).2.1
    exact ⟨z,term_ok_type_ok _ _ ⟨g,z⟩⟩

theorem predBody {c : List update} {n a r : mlstring} {p : term}
    (h : updates (TypeDefn n p a r) c) (g : is_std_sig (ctxt_sigof c)) :
    term_ok (ctxt_sigof c) p ∧ type_ok (ctxt_tysof c) (domain (typeof p)) ∧
    has_type p (Fun (domain (typeof p)) overloading_holSyntax.Bool) := by
  cases h with
  | new_type_definition a _ _ _ _ _ =>
    obtain ⟨ok,wt⟩ := (proves_term_ok _ _ a).2.1
    rw [term_ok] at ok
    cases wt with
    | comb f w =>
      rw [WELLTYPED_LEMMA _ _ f]
      exact ⟨ok.1,by rw [← WELLTYPED_LEMMA _ _ w]; exact term_ok_type_ok _ _ ⟨g,ok.2.1⟩,f⟩

theorem rangeAppend {α β : Type} [Nonempty β] (l r : List (α × β)) {t : β}
    (h : t ∈ FRANGE (alist_to_fmap (l ++ r))) :
    (∃ x, (x,t) ∈ l) ∨ t ∈ FRANGE (alist_to_fmap r) := by
  induction l with
  | nil => exact .inr h
  | cons p l i =>
    obtain ⟨x,a,b⟩ := h
    by_cases e : x = p.1
    · simp [FAPPLY,alist_to_fmap,FUPDATE,e] at b
      subst t; exact .inl ⟨p.1,.head _⟩
    · have k : t ∈ FRANGE (alist_to_fmap (l ++ r)) := by
        exact ⟨x,by simpa [FDOM,alist_to_fmap,FUPDATE,e,Ne.symm e] using a,
          by simpa [FAPPLY,alist_to_fmap,FUPDATE,e,Ne.symm e] using b⟩
      exact (i k).imp_left (fun ⟨x,m⟩ => ⟨x,.tail _ m⟩)

theorem newEntry {α β : Type} (l r : List (α × β)) (h : ALL_DISTINCT (MAP Prod.fst l))
    {x : α} {y : β} (m : (x,y) ∈ l) : FLOOKUP (alist_to_fmap (l ++ r)) x = some y := by
  induction l with
  | nil => cases m
  | cons p l ih =>
    rcases List.mem_cons.mp m with m|m
    · cases m; simp [alist_to_fmap,FUPDATE,FLOOKUP]
    · have ne : p.1 ≠ x := fun e => h.1 (List.mem_map.mpr ⟨_,m,e.symm⟩)
      simpa [alist_to_fmap,FUPDATE,FLOOKUP,ne,Ne.symm ne] using ih h.2 m

theorem eqOK {sg : overloading_holSyntax.sig} (std : is_std_sig sg) {x y : term} {t : type}
    (a : term_ok sg x ∧ has_type x t) (b : term_ok sg y ∧ has_type y t) :
    term_ok sg (equation x y) ∧ has_type (equation x y) overloading_holSyntax.Bool := by
  have e := (WELLTYPED_LEMMA _ _ a.2).trans (WELLTYPED_LEMMA _ _ b.2).symm
  exact ⟨(term_ok_equation _ _ _ std).mpr ⟨a.1,b.1,e.symm⟩,
    (EQUATION_HAS_TYPE_BOOL ..).mpr ⟨⟨_,a.2⟩,⟨_,b.2⟩,e⟩⟩

theorem appOK {sg : overloading_holSyntax.sig} {x y : term} {t u : type}
    (a : term_ok sg x ∧ has_type x (Fun t u)) (b : term_ok sg y ∧ has_type y t) :
    term_ok sg (Comb x y) ∧ has_type (Comb x y) u := by
  have k := has_type.comb a.2 b.2
  rw [term_ok]
  exact ⟨⟨a.1,b.1,_,k⟩,k⟩

end Aux.M14PartA

namespace overloading_holSyntaxExtra
open HOL mlstring holSyntaxLib overloading_holSyntax _root_.Aux.M14PartA

theorem updates_theory_ok :
  ∀ (upd : update) (ctxt : List update), updates upd ctxt → theory_ok (thyof ctxt) →
    theory_ok (thyof (upd :: ctxt)) := by
  intro u c h ok
  have g : is_std_sig (ctxt_sigof c) := ok.2.2
  have std : is_std_sig (ctxt_sigof (u::c)) :=
    is_std_sig_extend _ _ _ _ ⟨g,(updSub h).2,(updSub h).1⟩
  have goal (types : ∀ x t, (x,t) ∈ consts_of_upd u → type_ok (ctxt_tysof (u::c)) t)
      (axs : ∀ p, p ∈ axioms_of_upd u → term_ok (ctxt_sigof (u::c)) p ∧ has_type p overloading_holSyntax.Bool) :
      theory_ok (thyof (u::c)) := by
    refine ⟨?_,?_,std⟩
    · intro t m
      rcases rangeAppend (consts_of_upd u) (const_list c) m with ⟨x,j⟩|j
      · exact types x t j
      · exact type_ok_extend _ _ _ ⟨(updSub h).2,ok.1 _ j⟩
    · intro t m
      rcases List.mem_append.mp (show t ∈ axioms_of_upd u ++ axiom_list c from m) with m|m
      · exact axs _ m
      · exact ⟨term_ok_updates _ _ _ h (ok.2.1 _ m).1,(ok.2.1 _ m).2⟩
  have ext := fun t (w : type_ok (ctxt_tysof c) t) => type_ok_extend _ _ _ ⟨(updSub h).2,w⟩
  have look := fun x t (m : (x,t) ∈ consts_of_upd u) =>
    newEntry _ (const_list c) (updKeys h).1.1 m
  cases u with
  | NewAxiom p =>
    apply goal
    · intro _ _ m; cases m
    · intro t m; cases List.mem_singleton.mp m
      have j := h
      cases j with
      | new_axiom b z => exact ⟨term_ok_updates _ _ _ h z,b⟩
  | NewType => apply goal <;> intros <;> contradiction
  | NewConst n t =>
    apply goal
    · intro x v m; cases List.mem_singleton.mp m
      cases h with
      | new_constant _ z => exact ext _ z
    · intro _ m; cases m
  | ConstSpec o l p =>
    have q := h
    cases q with
    | new_specification proof _ _ spec =>
      have info (x t) (m : (x,t) ∈ l) :
          term_ok (ctxt_sigof (ConstSpec o l p::c)) (Const x (typeof t)) := by
        rw [term_ok]
        have tk := ext _ (specBody h g m).2
        unfold constspec_ok at spec
        split at spec
        · obtain ⟨v,_,i,k,_⟩ := spec.2.2 _ _ m
          have a : FLOOKUP (ctxt_tmsof c) x = some v := by
            change FLOOKUP (alist_to_fmap (const_list c)) _ = _
            generalize const_list c = r at *
            clear spec look
            induction r with
            | nil => simp [ALOOKUP] at k
            | cons z r ih =>
              rw [ALOOKUP] at k
              split at k
              · rename_i e; simp [alist_to_fmap,FLOOKUP,FUPDATE,e,Option.some.inj k]
              · rename_i e; simpa [alist_to_fmap,FLOOKUP,FUPDATE,e,Ne.symm e] using ih k
          exact ⟨v,subLook (updSub h).1 a,tk,i⟩
        · rename_i no
          exact ⟨_,look x (typeof t) (by rw [consts_of_upd,if_neg no]; exact List.mem_map.mpr ⟨_,m,rfl⟩),
            tk,⟨[],(TYPE_SUBST_NIL _).symm⟩⟩
      apply goal
      · intro x t m
        rw [consts_of_upd] at m; split at m
        · cases m
        obtain ⟨⟨n,d⟩,b,j⟩ := List.mem_map.mp m
        cases j; exact ext _ (specBody h g b).2
      · intro t m
        cases List.mem_singleton.mp m
        obtain ⟨a,b⟩ := (proves_term_ok _ _ proof).2.1
        constructor
        · apply term_ok_VSUBST _ _ _ ⟨term_ok_updates _ _ _ h a,?_⟩
          intro z w j
          obtain ⟨⟨x,d⟩,m,k⟩ := List.mem_map.mp j
          cases k; exact ⟨_,_,rfl,.const,info _ _ m⟩
        · apply VSUBST_HAS_TYPE _ _ _ ⟨b,?_⟩
          intro z w j
          obtain ⟨⟨x,d⟩,m,k⟩ := List.mem_map.mp j
          cases k; exact ⟨_,_,rfl,.const⟩
  | TypeDefn n p a r =>
    let u := TypeDefn n p a r
    let sg := ctxt_sigof (u::c)
    let A := absType n p
    let R := domain (typeof p)
    obtain ⟨po,ro,pw⟩ := predBody h g
    have ra : type_ok (tysof sg) R := ext _ ro
    have aa : type_ok (tysof sg) A := by
      rw [type_ok]
      constructor
      · have z := newEntry (types_of_upd u) (type_list c) (updKeys h).1.2
          (show (n,LENGTH (tvars p)) ∈ types_of_upd u from .head _)
        have eq : LENGTH (MAP Tyvar (mlstring_sort (tvars p))) = LENGTH (tvars p) := by
          rw [LENGTH,MAP,List.length_map]; exact (sortPerm p).length_eq
        rw [← eq] at z; exact z
      · apply every_iff.mpr
        intro x m
        obtain ⟨b,_,rfl⟩ := List.mem_map.mp m
        rw [type_ok]; trivial
    have fn (x y) (j : type_ok (tysof sg) x) (k : type_ok (tysof sg) y) :
        type_ok (tysof sg) (Fun x y) :=
      ((term_ok_clauses sg n x n x y p p p std).2.2.2.1).mpr ⟨j,k⟩
    have ab : term_ok sg (Const a (Fun R A)) ∧ has_type (Const a (Fun R A)) (Fun R A) := by
      rw [term_ok]
      exact ⟨⟨_,look _ _ (.head _),fn _ _ ra aa,⟨[],(TYPE_SUBST_NIL _).symm⟩⟩,.const⟩
    have re : term_ok sg (Const r (Fun A R)) ∧ has_type (Const r (Fun A R)) (Fun A R) := by
      rw [term_ok]
      exact ⟨⟨_,look _ _ (.tail _ (.head _)),fn _ _ aa ra,⟨[],(TYPE_SUBST_NIL _).symm⟩⟩,.const⟩
    have av : term_ok sg (Var (mlit "a") A) ∧ has_type (Var (mlit "a") A) A := ⟨aa,.var⟩
    have rv : term_ok sg (Var (mlit "r") R) ∧ has_type (Var (mlit "r") R) R := ⟨ra,.var⟩
    apply goal
    · intro x y m
      rcases List.mem_cons.mp m with h|h
      · cases h; exact fn _ _ ra aa
      · cases List.mem_singleton.mp h; exact fn _ _ aa ra
    · intro t m
      rcases List.mem_cons.mp m with m|m
      · subst t; exact eqOK std (appOK ab (appOK re av)) av
      · cases List.mem_singleton.mp m
        exact eqOK std (appOK ⟨term_ok_updates _ _ _ h po,pw⟩ rv) (eqOK std (appOK re (appOK ab rv)) rv)

/- HOL4: ∀ctxt1 ctxt2. ctxt2 extends ctxt1 ⇒ theory_ok (thyof ctxt1) ⇒ theory_ok (thyof ctxt2) -/
theorem extends_theory_ok :
  ∀ (ctxt1 ctxt2 : List update), «extends» ctxt2 ctxt1 → theory_ok (thyof ctxt1) → theory_ok (thyof ctxt2) := by
  exact extends_ind (fun c => theory_ok (thyof c)) (fun _ _ p => updates_theory_ok _ _ p.1 p.2)

/- HOL4: theory_ok (thyof init_ctxt) -/
theorem init_theory_ok :
  theory_ok (thyof init_ctxt) := by
  have f : mlit "fun" ≠ mlit "bool" := Ne.symm boolFun
  simp [theory_ok,thyof,ctxt_sigof,thy_tmsof,thy_tysof,sigof,tysof,tmsof,axsof,ctxt_axsof,axiom_list,
    init_ctxt,axioms_of_upd,axexts_of_upd,conexts_of_upd,ctxt_tmsof,ctxt_tysof,const_list,type_list,
    types_of_upd,consts_of_upd,MAP,FLAT,FLOOKUP,alist_to_fmap,FUPDATE,FEMPTY,boolFun,f,is_std_sig,
    show ∀ (x : term) (s : set term), x ∈ s ↔ s x from fun _ _ => Iff.rfl,
    show ∀ (x : type) (s : set type), x ∈ s ↔ s x from fun _ _ => Iff.rfl,
    FRANGE,FAPPLY,FDOM,LIST_TO_SET]
  intros
  simp_all [type_ok,Fun,overloading_holSyntax.Bool,EVERY,LENGTH,FLOOKUP]

/- HOL4: ∀ctxt1 ctxt2. ctxt2 extends ctxt1 ⇒ is_std_sig (sigof ctxt1) ⇒ is_std_sig (sigof ctxt2) -/
theorem is_std_sig_extends :
  ∀ (ctxt1 ctxt2 : List update), «extends» ctxt2 ctxt1 → is_std_sig (ctxt_sigof ctxt1) →
    is_std_sig (ctxt_sigof ctxt2) := by
  exact extends_ind (fun c => is_std_sig (ctxt_sigof c))
    (fun _ _ p => is_std_sig_extend _ _ _ _ ⟨p.2,(updSub p.1).2,(updSub p.1).1⟩)

/- HOL4: dependency (init_ctxt) a b ==> sum_size type_size term_size b < sum_size type_size term_size a -/
theorem dependency_init_ctxt_size_directed (a b : Node) :
  dependency init_ctxt a b → sum_size overloading_holSyntax.type_size term_size b < sum_size
    overloading_holSyntax.type_size term_size a := by
  intro h
  cases h <;> simp [init_ctxt] at *
  · rename_i m n
    simp_all [allTypes',Fun,overloading_holSyntax.Bool,sum_size,term_size,overloading_holSyntax.type_size,list_size]; omega
  · rename_i m n
    have p := List.mem_map_of_mem (f := Tyvar) m
    exact child_lt _ p

/- HOL4: !a b.
  subst_clos(dependency (init_ctxt)) a b ==>
  sum_size type_size term_size b < sum_size type_size term_size a -/
theorem subst_clos_init_ctxt_size_directed :
  ∀ (a b : Node), subst_clos (dependency init_ctxt) a b →
    sum_size overloading_holSyntax.type_size term_size b < sum_size overloading_holSyntax.type_size term_size a := by
  rintro _ _ ⟨x,y,s,rfl,rfl,h⟩
  cases h <;> simp [init_ctxt] at *
  · simp_all [allTypes',Fun,overloading_holSyntax.Bool,sum_size,term_size,overloading_holSyntax.type_size,list_size,
      LR_TYPE_SUBST,SUM_MAP,INST,INST_CORE,RESULT,TYPE_SUBST,MAP] <;> omega
  · rename_i m n
    simp only [LR_TYPE_SUBST,SUM_MAP,sum_size,Sum.elim_inl]
    conv => rhs; arg 1; rw [TYPE_SUBST]
    exact child_lt _ (List.mem_map_of_mem (f := TYPE_SUBST s) (List.mem_map_of_mem (f := Tyvar) m))

/- HOL4: wf_ctxt init_ctxt -/
theorem init_ctxt_wf :
  wf_ctxt init_ctxt := by
  refine ⟨by simp [orth_ctxt,init_ctxt],?_⟩
  intro B h
  let f := sum_size overloading_holSyntax.type_size term_size
  obtain ⟨x,b⟩ := h
  suffices ∀ n, ∀ z, B z → f z = n → ∃ a, B a ∧ ∀ y, subst_clos (dependency init_ctxt) a y → ¬ B y from this _ x b rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rintro z p rfl
    by_cases k : ∃ y, subst_clos (dependency init_ctxt) z y ∧ B y
    · obtain ⟨y,m,q⟩ := k
      exact ih _ (subst_clos_init_ctxt_size_directed _ _ m) y q rfl
    · exact ⟨z,p,fun y m q => k ⟨y,m,q⟩⟩

/- HOL4: dependency (NewAxiom prop::ctxt) = dependency ctxt -/
theorem dependency_simps (prop : term) (ctxt : List update) :
  dependency (NewAxiom prop :: ctxt) = dependency ctxt := by
  rw [← DEPENDENCY_EQUIV,← DEPENDENCY_EQUIV]
  rfl

/- HOL4: orth_ctxt (NewAxiom prop::ctxt) = orth_ctxt ctxt
   /\ orth_ctxt (NewConst name ty::ctxt) = orth_ctxt ctxt
   /\ orth_ctxt (NewType name arity::ctxt) = orth_ctxt ctxt -/
theorem orth_ctxt_simps (prop : term) (ctxt : List update) (name : mlstring) (ty : type) (arity : Nat) :
  (orth_ctxt (NewAxiom prop :: ctxt) ↔ orth_ctxt ctxt) ∧
    (orth_ctxt (NewConst name ty :: ctxt) ↔ orth_ctxt ctxt) ∧
    (orth_ctxt (NewType name arity :: ctxt) ↔ orth_ctxt ctxt) := by
  simp [orth_ctxt]

/- HOL4: !xs x. orth_ctxt (x::xs) ==> orth_ctxt xs -/
theorem orth_ctxt_CONS :
  ∀ (xs : List update) (x : update), orth_ctxt (x :: xs) → orth_ctxt xs := by
  exact fun xs x h => orthMono (fun _ m => .tail _ m) h

/- HOL4: !l l'. orth_ctxt (l ++ l') ==> orth_ctxt l /\ orth_ctxt l' -/
theorem orth_ctxt_APPEND :
  ∀ (l l' : List update), orth_ctxt (l ++ l') → orth_ctxt l ∧ orth_ctxt l' := by
  intro l r h; exact ⟨orthMono (fun _ m => List.mem_append.mpr (.inl m)) h,orthMono (fun _ m => List.mem_append.mpr (.inr m)) h⟩

/- HOL4: !l. list_subset [] l -/
theorem list_subset_NIL {α : Type} [Nonempty α] :
  ∀ (l : List α), misc.list_subset [] l := by
  simp [misc.list_subset, every_iff, null_inter_iff, null_nil, MEM, MAP, SUBSET, LIST_TO_SET, Aux.mem_app] <;> grind

/- HOL4: !x y. list_subset [x] [y] = (x = y) -/
theorem list_subset_SING {α : Type} [Nonempty α] :
  ∀ (x y : α), misc.list_subset [x] [y] ↔ x = y := by
  simp [misc.list_subset, every_iff, null_inter_iff, null_nil, MEM, MAP, SUBSET, LIST_TO_SET, Aux.mem_app] <;> grind

/- HOL4: !l. list_subset l l -/
theorem list_subset_IDENT {α : Type} [Nonempty α] :
  ∀ (l : List α), misc.list_subset l l := by
  simp [misc.list_subset, every_iff, null_inter_iff, null_nil, MEM, MAP, SUBSET, LIST_TO_SET, Aux.mem_app] <;> grind

/- HOL4: !l2 l1 l3. list_subset l2 (l1++l2++l3) -/
theorem list_subset_SIMP {α : Type} [Nonempty α] :
  ∀ (l2 l1 l3 : List α), misc.list_subset l2 (l1 ++ (l2 ++ l3)) := by
  simp [misc.list_subset, every_iff, null_inter_iff, null_nil, MEM, MAP, SUBSET, LIST_TO_SET, Aux.mem_app] <;> grind

/- HOL4: !l x. list_subset [x] l ==> MEM x l -/
theorem list_subset_MEM {α : Type} [Nonempty α] :
  ∀ (l : List α) (x : α), misc.list_subset [x] l → MEM x l := by
  simp [misc.list_subset, every_iff, null_inter_iff, null_nil, MEM, MAP, SUBSET, LIST_TO_SET, Aux.mem_app] <;> grind

/- HOL4: !l. list_subset l [] = NULL l -/
theorem list_subset_NIL2 {α : Type} [Nonempty α] :
  ∀ (l : List α), misc.list_subset l [] ↔ NULL l := by
  intro l; cases l <;> simp [misc.list_subset,EVERY,MEM,NULL]

/- HOL4: !l1 l2. (list_subset l1 l2) /\ (NULL l2) ==> NULL l1 -/
theorem list_subset_NOT_NIL {α : Type} [Nonempty α] :
  ∀ (l1 l2 : List α), misc.list_subset l1 l2 ∧ NULL l2 → NULL l1 := by
  rintro x y ⟨h,g⟩; rw [null_nil] at g; subst y; exact (list_subset_NIL2 x).mp h

/- HOL4: !x y. list_subset x y = (set (x)  ⊆ set(y)) -/
theorem list_subset_set {α : Type} [Nonempty α] :
  ∀ (x y : List α), misc.list_subset x y ↔ SUBSET (LIST_TO_SET x) (LIST_TO_SET y) := by
  simp [misc.list_subset, every_iff, null_inter_iff, null_nil, MEM, MAP, SUBSET, LIST_TO_SET, Aux.mem_app] <;> grind

/- HOL4: !l r P Q.
    (!a. MEM a (P r) ==> MEM a (Q r))
    /\ (!a. MEM a (P l) ==> MEM a (Q l))
    /\ NULL (list_inter (Q l) (Q r)) ==> NULL (list_inter (P l) (P r)) -/
theorem list_inter_mono {α β : Type} [Nonempty α] [Nonempty β] :
  ∀ (l r : α) (P Q : α → List β), (∀ (a : β), MEM a (P r) → MEM a (Q r)) ∧
    (∀ (a : β), MEM a (P l) → MEM a (Q l)) ∧ NULL (misc.list_inter (Q l) (Q r)) →
    NULL (misc.list_inter (P l) (P r)) := by
  simp [misc.list_subset, every_iff, null_inter_iff, MEM, MAP, SUBSET, LIST_TO_SET, Aux.mem_app] <;> grind

/- HOL4: !l r f. NULL (list_inter (MAP f l) (MAP f r)) ==> NULL (list_inter l r) -/
theorem list_inter_map {α β : Type} [Nonempty α] [Nonempty β] :
  ∀ (l r : List α) (f : α → β), NULL (misc.list_inter (MAP f l) (MAP f r)) → NULL (misc.list_inter l r) := by
  simp [misc.list_subset, every_iff, null_inter_iff, MEM, MAP, SUBSET, LIST_TO_SET, Aux.mem_app] <;> grind

/- HOL4: !a ty l. NULL (list_inter (tyvars (Tyapp a ty)) l)
    ==> EVERY (λx. NULL (list_inter x l)) (MAP tyvars ty) -/
theorem NULL_list_inter_tyvars_Tyapp :
  ∀ (a : mlstring) (ty : List type) (l : List mlstring), NULL (misc.list_inter (tyvars (Tyapp a ty)) l) →
    EVERY (fun (x : List mlstring) => NULL (misc.list_inter x l)) (MAP tyvars ty) := by
  simp [misc.list_subset, every_iff, null_inter_iff, MEM, MAP, SUBSET, LIST_TO_SET, Aux.mem_app] <;> grind

/- HOL4: !l r f.  (!x y. (f x = f y) = (x = y)) /\ NULL (list_inter l r)
  ==> NULL (list_inter (MAP f l) (MAP f r)) -/
theorem list_inter_map_inj {α β : Type} [Nonempty α] [Nonempty β] :
  ∀ (l r : List β) (f : β → α), (∀ (x y : β), f x = f y ↔ x = y) ∧
    NULL (misc.list_inter l r) → NULL (misc.list_inter (MAP f l) (MAP f r)) := by
  simp [misc.list_subset, every_iff, null_inter_iff, MEM, MAP, SUBSET, LIST_TO_SET, Aux.mem_app] <;> grind

/- HOL4: !l r f. (!x. MEM x l ==> f x) /\ (!x. MEM x r ==> ~f x)
  ==> NULL (list_inter l r) -/
theorem list_inter_distinct_prop {α : Type} [Nonempty α] :
  ∀ (l r : List α) (f : α → Prop), (∀ (x : α), MEM x l → f x) ∧
    (∀ (x : α), MEM x r → ¬ f x) → NULL (misc.list_inter l r) := by
  simp [misc.list_subset, every_iff, null_inter_iff, MEM, MAP, SUBSET, LIST_TO_SET, Aux.mem_app] <;> grind

/- HOL4: !x y xs ys. NULL(list_inter (x::xs) (y::ys)) ==> x <> y -/
theorem list_inter_heads {α : Type} [Nonempty α] :
  ∀ (x y : α) (xs ys : List α), NULL (misc.list_inter (x :: xs) (y :: ys)) → x ≠ y := by
  simp [misc.list_subset, every_iff, null_inter_iff, MEM, MAP, SUBSET, LIST_TO_SET, Aux.mem_app] <;> grind

/- HOL4: !x y xs ys. NULL(list_inter (x::xs) (y::ys)) ==> NULL(list_inter xs ys) -/
theorem list_inter_tails {α : Type} [Nonempty α] :
  ∀ (x y : α) (xs ys : List α), NULL (misc.list_inter (x :: xs) (y :: ys)) → NULL (misc.list_inter xs ys) := by
  simp [misc.list_subset, every_iff, null_inter_iff, MEM, MAP, SUBSET, LIST_TO_SET, Aux.mem_app] <;> grind

/- HOL4: !xs1 x xs2 ys1 y ys2. NULL(list_inter (xs1++[x]++xs2) (ys1++[y]++ys2)) ==> x <> y -/
theorem list_inter_elem {α : Type} [Nonempty α] :
  ∀ (xs1 : List α) (x : α) (xs2 ys1 : List α) (y : α) (ys2 : List α),
    NULL (misc.list_inter (xs1 ++ ([x] ++ xs2)) (ys1 ++ ([y] ++ ys2))) → x ≠ y := by
  simp [misc.list_subset, every_iff, null_inter_iff, MEM, MAP, SUBSET, LIST_TO_SET, Aux.mem_app] <;> grind

/- HOL4: !ls xs ys. (!x. MEM x xs ==> MEM x ls)
  /\ NULL (list_inter ls ys) ==> NULL (list_inter xs ys) -/
theorem list_inter_subset {α : Type} [Nonempty α] :
  ∀ (ls xs ys : List α), (∀ (x : α), MEM x xs → MEM x ls) ∧
    NULL (misc.list_inter ls ys) → NULL (misc.list_inter xs ys) := by
  simp [misc.list_subset, every_iff, null_inter_iff, MEM, MAP, SUBSET, LIST_TO_SET, Aux.mem_app] <;> grind

/- HOL4: !xs ys. set (list_inter xs ys) = set (list_inter ys xs) -/
theorem list_inter_set_symm {α : Type} [Nonempty α] :
  ∀ (xs ys : List α), LIST_TO_SET (misc.list_inter xs ys) = LIST_TO_SET (misc.list_inter ys xs) := by
  intro x y
  rw [misc.list_inter_set,misc.list_inter_set]
  funext z; exact propext And.comm

/- HOL4: !xs ys. set(list_inter xs ys) = ((set xs) ∩ (set ys)) -/
theorem list_inter_set {α : Type} [Nonempty α] :
  ∀ (xs ys : List α), LIST_TO_SET (misc.list_inter xs ys) = INTER (LIST_TO_SET xs) (LIST_TO_SET ys) := by
  exact misc.list_inter_set

/- HOL4: !xs ys. NULL (list_inter xs ys) = NULL (list_inter ys xs) -/
theorem list_inter_NULL_symm {α : Type} [Nonempty α] :
  ∀ (xs ys : List α), NULL (misc.list_inter xs ys) ↔ NULL (misc.list_inter ys xs) := by
  simp [misc.list_subset, every_iff, null_inter_iff, MEM, MAP, SUBSET, LIST_TO_SET, Aux.mem_app] <;> grind

/- HOL4: !x1 x2 x3 y1 y2 y3. NULL (list_inter (x1 ++ x2 ++x3) (y1 ++ y2 ++ y3))
    ==> NULL (list_inter (x1 ++ x3) (y1 ++ y3)) -/
theorem list_inter_subset_outer {α : Type} [Nonempty α] :
  ∀ (x1 x2 x3 y1 y2 y3 : List α), NULL (misc.list_inter (x1 ++ (x2 ++ x3)) (y1 ++ (y2 ++ y3))) →
    NULL (misc.list_inter (x1 ++ x3) (y1 ++ y3)) := by
  simp [misc.list_subset, every_iff, null_inter_iff, MEM, MAP, SUBSET, LIST_TO_SET, Aux.mem_app] <;> grind

/- HOL4: !x1 x2 x3 y1 y2 y3. NULL (list_inter (x1 ++ x2 ++x3) (y1 ++ y2 ++ y3))
    ==> NULL (list_inter x2 y2) -/
theorem list_inter_subset_inner {α : Type} [Nonempty α] :
  ∀ (x1 x2 x3 y1 y2 y3 : List α), NULL (misc.list_inter (x1 ++ (x2 ++ x3)) (y1 ++ (y2 ++ y3))) →
    NULL (misc.list_inter x2 y2) := by
  simp [misc.list_subset, every_iff, null_inter_iff, MEM, MAP, SUBSET, LIST_TO_SET, Aux.mem_app] <;> grind

/- HOL4: !x1 y1 y2. NULL (list_inter x1 (y1++y2))
  = (NULL (list_inter x1 y1) /\ NULL (list_inter x1 y2)) -/
theorem NULL_list_inter_APPEND1 {α : Type} [Nonempty α] :
  ∀ (x1 y1 y2 : List α), NULL (misc.list_inter x1 (y1 ++ y2)) ↔ NULL (misc.list_inter x1 y1) ∧
    NULL (misc.list_inter x1 y2) := by
  simp [misc.list_subset, every_iff, null_inter_iff, MEM, MAP, SUBSET, LIST_TO_SET, Aux.mem_app] <;> grind

/- HOL4: !x1 x2 y1 y2. NULL (list_inter (x1++x2) (y1++y2)) = (NULL (list_inter x1 y1)
  /\ NULL (list_inter x1 y2) /\ NULL (list_inter x2 y1) /\ NULL (list_inter x2 y2)) -/
theorem NULL_list_inter_APPEND {α : Type} [Nonempty α] :
  ∀ (x1 x2 y1 y2 : List α), NULL (misc.list_inter (x1 ++ x2) (y1 ++ y2)) ↔ NULL (misc.list_inter x1 y1) ∧
    NULL (misc.list_inter x1 y2) ∧ NULL (misc.list_inter x2 y1) ∧ NULL (misc.list_inter x2 y2) := by
  simp [misc.list_subset, every_iff, null_inter_iff, MEM, MAP, SUBSET, LIST_TO_SET, Aux.mem_app] <;> grind

/- HOL4: !l x. NULL (list_inter [x] l) = ~MEM x l -/
theorem NULL_list_inter_SING {α : Type} [Nonempty α] :
  ∀ (l : List α) (x : α), NULL (misc.list_inter [x] l) ↔ ¬ MEM x l := by
  simp [misc.list_subset, every_iff, null_inter_iff, MEM, MAP, SUBSET, LIST_TO_SET, Aux.mem_app] <;> grind

/- HOL4: !l x. (MEM x l) ==> (x <= MAX_LIST l) -/
theorem MAX_LIST_MEM_local :
  ∀ (l : List Nat) (x : Nat), MEM x l → x ≤ MAX_LIST l := by
  intro l x h
  induction l with
  | nil => cases h
  | cons a l ih =>
    rw [MAX_LIST,MAX]
    rcases List.mem_cons.mp h with rfl | m
    · split <;> omega
    · have := ih m; split <;> omega

/- HOL4: !h l. renaming (h::l) = (renaming [h] /\ renaming l) -/
end overloading_holSyntaxExtra

namespace Aux.M14PartA
open HOL mlstring holSyntaxLib overloading_holSyntax overloading_holSyntaxExtra

theorem repLen (n : Nat) (c : HOL.char) : strlen (strlit (REPLICATE n c)) = n := by
  induction n <;> simp_all [strlit,strlen,LENGTH,REPLICATE]

theorem maxVar {v : mlstring} {l : List mlstring} (h : v ∈ l) :
    strlen v ≤ MAX_LIST (MAP strlen l) := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    simp only [MAP,List.map_cons,MAX_LIST,MAX]
    rcases List.mem_cons.mp h with rfl|h
    · split <;> omega
    · have := ih h; unfold MAP at this; split <;> omega

theorem normInv (t : type) (k : Nat) (c : HOL.char) (P : Nat × Subst → Prop)
    (step : ∀ n s a, strlen a < k → Tyvar a ∉ MAP Prod.snd s → P (n,s) →
      P (n+1,(Tyvar (strlit (REPLICATE n c)),Tyvar a)::s))
    (z : Nat × Subst) (h : P z) : P (normalise_tyvars_subst t z.1 k z.2 c) := by
  induction t using tyInd generalizing z with
  | var a =>
    rw [normalise_tyvars_subst]
    split
    · next p => exact step _ _ _ p.1 p.2 h
    · exact h
  | app m ts ih =>
    rw [normalise_tyvars_subst]
    generalize ts.attach = l
    induction l generalizing z with
    | nil => exact h
    | cons a l i => exact i _ (ih a.val a.property z h)

theorem flatMem {α β : Type} {x : α} {l : List β} {f : β → List α} :
    x ∈ FLAT (MAP f l) ↔ ∃ y ∈ l, x ∈ f y := by
  induction l <;> simp_all [FLAT, MAP]

theorem nd {α : Type} {l : List α} : ALL_DISTINCT l ↔ l.Nodup := by
  induction l <;> simp_all [ALL_DISTINCT,MEM]

end Aux.M14PartA

namespace overloading_holSyntaxExtra
open HOL mlstring holSyntaxLib overloading_holSyntax _root_.Aux.M14PartA

theorem renaming_simp :
  ∀ (h : type × type) (l : Subst), «renaming» (h :: l) ↔ «renaming» [h] ∧ «renaming» l := by
  simp [«renaming», EVERY]

/- HOL4: !sigma ty. renaming sigma
  ==> type_size' (TYPE_SUBST sigma ty) = type_size' ty -/
theorem type_size :
  ∀ (sigma : Subst) (ty : type), «renaming» sigma → type_size' (TYPE_SUBST sigma ty) = type_size' ty := by
  intro s t h
  induction t using tyInd with
  | var a =>
    rw [TYPE_SUBST]
    induction s with
    | nil => rfl
    | cons p s ih =>
      obtain ⟨⟨m,n,e,_⟩,g⟩ := (show (∃ m n, p.1 = Tyvar m ∧ p.2 = Tyvar n) ∧ «renaming» s from h)
      rw [REV_ASSOCD]
      split
      · rw [e]; rfl
      · exact ih g
  | app m l ih =>
    rw [TYPE_SUBST,type_size',type_size']
    congr 1
    induction l with
    | nil => rfl
    | cons a l i =>
      simp only [MAP,List.map_cons,type1_size',ih a (.head _),i (by grind)]

/- HOL4: FST (normalise_tyvars_rec ty chr) = TYPE_SUBST (SND (normalise_tyvars_rec ty chr)) ty -/
theorem normalise_tyvars_rec_FST_SND (ty : type) (chr : HOL.char) :
  Prod.fst (normalise_tyvars_rec ty chr) = TYPE_SUBST (Prod.snd (normalise_tyvars_rec ty chr)) ty := by
  rfl

/- HOL4: !ty chr n n0. n > n0 /\ n0 = MAX_LIST (MAP $strlen (tyvars ty))
  ==> ~MEM (strlit (REPLICATE n chr)) (tyvars ty) -/
theorem distinct_varnames :
  ∀ (ty : type) (chr : HOL.char) (n n0 : Nat), n > n0 ∧
    n0 = MAX_LIST (MAP strlen (tyvars ty)) → ¬ MEM (strlit (REPLICATE n chr)) (tyvars ty) := by
  rintro t c n _ ⟨h,rfl⟩ g
  have := maxVar g
  rw [repLen] at this
  omega

/- HOL4: !ty subst n n0 chr. renaming subst ==> renaming (SND (normalise_tyvars_subst ty n n0 subst chr)) -/
theorem normalise_tyvars_subst_renames :
  ∀ (ty : type) (subst : Subst) (n n0 : Nat) (chr : HOL.char), «renaming» subst →
    «renaming» (Prod.snd (normalise_tyvars_subst ty n n0 subst chr)) := by
  intro t s n k c h
  exact normInv t k c (fun z => «renaming» z.2)
    (by intros; simp [«renaming»,EVERY] at *; assumption) (n,s) h

/- HOL4: !ty chr. renaming (SND (normalise_tyvars_rec ty chr)) -/
theorem normalise_tyvars_rec_renames :
  ∀ (ty : type) (chr : HOL.char), «renaming» (Prod.snd (normalise_tyvars_rec ty chr)) := by
  intro t c; exact normalise_tyvars_subst_renames t [] _ _ c trivial

/- HOL4: !ty n_subst n0 chr. tyvars_constr n0 n_subst
    ==> tyvars_constr n0 (normalise_tyvars_subst ty (FST n_subst) n0 (SND n_subst) chr) -/
theorem normalise_tyvars_subst_ineq :
  ∀ (ty : type) (n_subst : Nat × Subst) (n0 : Nat) (chr : HOL.char), tyvars_constr n0 n_subst →
    tyvars_constr n0 (normalise_tyvars_subst ty (Prod.fst n_subst) n0 (Prod.snd n_subst) chr) := by
  intro t z k c
  apply normInv t k c (tyvars_constr k)
  rintro n s a ha _ ⟨hn,hs⟩
  simp only [tyvars_constr,EVERY,repLen,every_iff] at *
  refine ⟨by omega,⟨_,_,rfl,rfl,by rw [repLen]; omega,by rw [repLen]; omega,ha⟩,?_⟩
  intro p hp
  obtain ⟨x,y,hx,hy,h1,h2,h3⟩ := hs p hp
  exact ⟨x,y,hx,hy,by omega,h2,h3⟩

/- HOL4: !ty chr. EVERY (λ(x,y). x <> y) (SND (normalise_tyvars_rec ty chr)) -/
theorem normalise_tyvars_rec_ineq :
  ∀ (ty : type) (chr : HOL.char), EVERY ((fun (x, y) => x ≠ y) : type × type →
    Prop) (Prod.snd (normalise_tyvars_rec ty chr)) := by
  intro t c
  let k := MAX_LIST (MAP strlen (tyvars t)) + 1
  have h := (normalise_tyvars_subst_ineq t (k,[]) k c ⟨Nat.le_refl _,trivial⟩).2
  rw [every_iff] at h ⊢
  rintro ⟨x,y⟩ hp
  obtain ⟨a,b,hx,hy,_,ha,hb⟩ := h _ hp
  simp only at *
  grind

/- HOL4: !ty chr. EVERY (λ(x,_). ?a. Tyvar a = x /\ strlen a > MAX_LIST(MAP strlen (tyvars ty))) (SND (normalise_tyvars_rec ty chr)) -/
theorem normalise_tyvars_rec_ineq2 :
  ∀ (ty : type) (chr : HOL.char), EVERY ((fun (x, _) => ∃ (a : mlstring), Tyvar a = x ∧
    strlen a > MAX_LIST (MAP strlen (tyvars ty))) : type × type → Prop) (Prod.snd (normalise_tyvars_rec ty chr)) := by
  intro t c
  let k := MAX_LIST (MAP strlen (tyvars t)) + 1
  have h := (normalise_tyvars_subst_ineq t (k,[]) k c ⟨Nat.le_refl _,trivial⟩).2
  rw [every_iff] at h ⊢
  rintro ⟨x,y⟩ hp
  obtain ⟨a,b,hx,_,_,ha,_⟩ := h _ hp
  exact ⟨a,hx,ha⟩

/- HOL4: !ty n_subst n0 chr.
  let
    inv = λ(big_n,subst).
      EVERY (λ(x,_). ?n. x = Tyvar (strlit(REPLICATE n chr)) /\ n < big_n) subst;
    n_subst' = normalise_tyvars_subst ty (FST n_subst) n0 (SND n_subst) chr
  in inv n_subst ==> inv n_subst' -/
theorem normalise_tyvars_subst_chr :
  ∀ (ty : type) (n_subst : Nat × Subst) (n0 : Nat) (chr : HOL.char), let inv := ((fun (big_n,
    subst) => EVERY ((fun (x, _) => ∃ (n : Nat), x = Tyvar (strlit (REPLICATE n chr)) ∧
    n < big_n) : type × type → Prop) subst) : Nat × Subst →
    Prop); let n_subst' := normalise_tyvars_subst ty (Prod.fst n_subst) n0 (Prod.snd n_subst) chr; inv
    n_subst → inv n_subst' := by
  intro t z k c
  intro inv
  apply normInv t k c inv
  unfold inv
  intro n s a _ _ h
  simp only [EVERY,every_iff] at *
  refine ⟨⟨n,rfl,by omega⟩,?_⟩
  intro p hp
  obtain ⟨m,e,lt⟩ := h p hp
  exact ⟨m,e,by omega⟩

/- HOL4: !ty chr.  let
    inv = λ(big_n,subst).
      EVERY (λ(x,_). ?n. (x = Tyvar (strlit(REPLICATE n chr)) /\ n < big_n)) subst;
  in ?n. inv (n,SND (normalise_tyvars_rec ty chr)) -/
theorem normalise_tyvars_rec_chr :
  ∀ (ty : type) (chr : HOL.char), let inv := ((fun (big_n, subst) => EVERY ((fun (x, _0) => ∃ (n : Nat),
    x = Tyvar (implode (REPLICATE n chr)) ∧ n < big_n) : type × type → Prop) subst) : Nat × Subst →
    Prop); ∃ (n : Nat), inv (n, Prod.snd (normalise_tyvars_rec ty chr)) := by
  intro t c
  let k := MAX_LIST (MAP strlen (tyvars t)) + 1
  exact ⟨_,normalise_tyvars_subst_chr t (k,[]) k c trivial⟩

/- HOL4: !ty n_subst n0 chr.
  let
    inv = λ(big_n,subst). ALL_DISTINCT (MAP FST subst) /\ EVERY (λ(x,_). ?a n. x = Tyvar a /\ strlen a < big_n) subst;
    n_subst' = normalise_tyvars_subst ty (FST n_subst) n0 (SND n_subst) chr
  in inv n_subst ==> inv n_subst' -/
theorem normalise_tyvars_subst_distinct_fst {α : Type} [Nonempty α] :
  ∀ (ty : type) (n_subst : Nat × Subst) (n0 : Nat) (chr : HOL.char), let inv := ((fun (big_n,
    subst) => ALL_DISTINCT (MAP Prod.fst subst) ∧
    EVERY ((fun (x, _) => ∃ (a : mlstring) (n : α), x = Tyvar a ∧
    strlen a < big_n) : type × type → Prop) subst) : Nat × Subst →
    Prop); let n_subst' := normalise_tyvars_subst ty (Prod.fst n_subst) n0 (Prod.snd n_subst) chr; inv
    n_subst → inv n_subst' := by
  intro t z k c
  intro inv
  apply normInv t k c inv
  unfold inv
  rintro n s a _ _ ⟨d,h⟩
  simp only [MAP,List.map_cons,ALL_DISTINCT,every_iff,MEM] at *
  refine ⟨⟨?_,d⟩,?_⟩
  · intro hm
    obtain ⟨p,hp,e⟩ := List.mem_map.mp hm
    obtain ⟨x,_,hx,lt⟩ := h p hp
    rw [e] at hx
    cases hx
    rw [repLen] at lt
    omega
  · rintro p hp
    rcases List.mem_cons.mp hp with rfl|hp
    · exact ⟨_, Classical.ofNonempty,rfl,by rw [repLen]; omega⟩
    · obtain ⟨x,u,e,lt⟩ := h p hp
      exact ⟨x,u,e,by omega⟩

/- HOL4: !ty chr. ALL_DISTINCT (MAP FST (SND (normalise_tyvars_rec ty chr))) -/
theorem normalise_tyvars_rec_distinct_fst :
  ∀ (ty : type) (chr : HOL.char), ALL_DISTINCT (MAP Prod.fst (Prod.snd (normalise_tyvars_rec ty chr))) := by
  intro t c
  let k := MAX_LIST (MAP strlen (tyvars t)) + 1
  exact (normalise_tyvars_subst_distinct_fst (α := Nat) t (k,[]) k c ⟨trivial,trivial⟩).1

/- HOL4: (!r n0 n.
  (!x. MEM x r ==> ?a b. Tyvar a = FST x /\ Tyvar b = SND x /\ strlen a <= n /\ strlen a >= n0 /\ strlen b < n0)
  ==> (!x. MEM x (FLAT (MAP (tyvars o FST) r)) ==> strlen x >= n0))
  /\
  (!r n0 n.
  (!x. MEM x r ==> ?a b. Tyvar a = FST x /\ Tyvar b = SND x /\ strlen a <= n /\ strlen a >= n0 /\ strlen b < n0)
  ==> (!x. MEM x (FLAT (MAP (tyvars o SND) r)) ==> strlen x < n0)) -/
theorem normalise_tyvars_rec_differ_FST_SND :
  (∀ (r : Subst) (n0 n : Nat), (∀ (x : type × type), MEM x r → (∃ (a b : mlstring), Tyvar a = Prod.fst x ∧
    Tyvar b = Prod.snd x ∧ strlen a ≤ n ∧ strlen a ≥ n0 ∧
    strlen b < n0)) → (∀ (x : mlstring), MEM x (FLAT (MAP (tyvars ∘ Prod.fst) r)) → strlen x ≥ n0)) ∧
    (∀ (r : Subst) (n0 n : Nat), (∀ (x : type × type), MEM x r → (∃ (a b : mlstring), Tyvar a = Prod.fst x ∧
    Tyvar b = Prod.snd x ∧ strlen a ≤ n ∧ strlen a ≥ n0 ∧
    strlen b < n0)) → (∀ (x : mlstring), MEM x (FLAT (MAP (tyvars ∘ Prod.snd) r)) → strlen x < n0)) := by
  constructor <;> intro r k n h x hx <;>
    obtain ⟨p,hp,hx⟩ := flatMem.mp hx <;>
    obtain ⟨a,b,e,f,_,ha,hb⟩ := h p hp <;>
    simp [Function.comp,← e,← f,tyvars] at hx <;> subst x <;> assumption

/- HOL4: !ty chr. let subst = SND (normalise_tyvars_rec ty chr)
    in NULL (list_inter (FLAT (MAP (tyvars o FST) subst)) (FLAT (MAP (tyvars o SND) subst))) -/
theorem normalise_tyvars_rec_differ :
  ∀ (ty : type) (chr : HOL.char), let subst := Prod.snd (normalise_tyvars_rec ty chr); NULL (misc.list_inter
    (FLAT (MAP (tyvars ∘ Prod.fst) subst)) (FLAT (MAP (tyvars ∘ Prod.snd) subst))) := by
  intro t c
  let k := MAX_LIST (MAP strlen (tyvars t)) + 1
  have h := (normalise_tyvars_subst_ineq t (k,[]) k c ⟨Nat.le_refl _,trivial⟩).2
  rw [every_iff] at h
  apply null_inter_iff.mpr
  intro x hx hy
  exact Nat.not_lt_of_le (normalise_tyvars_rec_differ_FST_SND.1 _ _ _ h x hx)
    (normalise_tyvars_rec_differ_FST_SND.2 _ _ _ h x hy)

/- HOL4: !ty a. MEM a (tyvars ty) ==> list_subset (tyvars (Tyvar a)) (tyvars ty) -/
theorem list_subset_tyvar :
  ∀ (ty : type) (a : mlstring), MEM a (tyvars ty) → misc.list_subset (tyvars (Tyvar a)) (tyvars ty) := by
  simp [misc.list_subset,tyvars,EVERY]

/- HOL4: !ty n_subst n0 chr.
    let inv = λ(n,subst). (LENGTH subst) + n0 = n /\ ALL_DISTINCT (MAP SND subst)
    in inv n_subst
    ==>  inv (normalise_tyvars_subst ty (FST n_subst) n0 (SND n_subst) chr) -/
theorem normalise_tyvars_subst_len_inv :
  ∀ (ty : type) (n_subst : Nat × Subst) (n0 : Nat) (chr : HOL.char), let inv := ((fun (n,
    subst) => LENGTH subst + n0 = n ∧ ALL_DISTINCT (MAP Prod.snd subst)) : Nat × Subst →
    Prop); inv n_subst → inv (normalise_tyvars_subst ty (Prod.fst n_subst) n0 (Prod.snd n_subst) chr) := by
  intro t z k c
  intro inv
  apply normInv t k c inv
  unfold inv
  intro n s a _ hn h
  simp [MAP,ALL_DISTINCT,MEM,LENGTH] at *
  grind

/- HOL4: !ty chr subst. ALL_DISTINCT (MAP SND (SND (normalise_tyvars_rec ty chr))) -/
theorem normalise_tyvars_rec_subst_snd_distinct {α : Type} [Nonempty α] :
  ∀ (ty : type) (chr : HOL.char) (subst : α), ALL_DISTINCT (MAP Prod.snd (Prod.snd (normalise_tyvars_rec ty chr))) := by
  intro t c _
  let k := MAX_LIST (MAP strlen (tyvars t)) + 1
  exact (normalise_tyvars_subst_len_inv t (k,[]) k c ⟨by simp [LENGTH],trivial⟩).2

/- HOL4: !ty n_subst n0 a chr. MEM a (MAP SND (SND n_subst))
  ==> MEM a (MAP SND (SND (normalise_tyvars_subst ty (FST n_subst) n0 (SND n_subst) chr))) -/
theorem normalise_tyvars_subst_monotone :
  ∀ (ty : type) (n_subst : Nat × Subst) (n0 : Nat) (a : type) (chr : HOL.char),
    MEM a (MAP Prod.snd (Prod.snd n_subst)) → MEM a (MAP Prod.snd (Prod.snd (normalise_tyvars_subst ty
    (Prod.fst n_subst) n0 (Prod.snd n_subst) chr))) := by
  intro t z k a c
  apply normInv t k c (fun z => MEM a (MAP Prod.snd z.2))
  simp [MAP,MEM]; grind

/- HOL4: !l1 l2 P. EVERY P (LIST_UNION l1 l2) = (EVERY P l1 /\ EVERY P l2) -/
theorem EVERY_LIST_UNION {α : Type} [Nonempty α] :
  ∀ (l1 l2 : List α) (P : α → Prop), EVERY P (LIST_UNION l1 l2) ↔ EVERY P l1 ∧ EVERY P l2 := by
  intro l r P
  have m (x : α) : x ∈ LIST_UNION l r ↔ x ∈ l ∨ x ∈ r :=
    Iff.of_eq (congrFun (MEM_LIST_UNION l r) x)
  simp only [every_iff,m]
  grind

/- HOL4: !ty n n0 chr subst.
  EVERY (λx. strlen x < n0) (tyvars ty)
  ==> set (MAP SND (SND (normalise_tyvars_subst ty n n0 subst chr)))
  = set(MAP SND subst ++ MAP Tyvar (tyvars ty)) -/
theorem normalise_tyvars_subst_domain :
  ∀ (ty : type) (n n0 : Nat) (chr : HOL.char) (subst : Subst),
    EVERY (fun (x : mlstring) => strlen x < n0) (tyvars ty) →
    LIST_TO_SET (MAP Prod.snd (Prod.snd (normalise_tyvars_subst ty n n0 subst chr))) = LIST_TO_SET (MAP
    Prod.snd subst ++ MAP Tyvar (tyvars ty)) := by
  intro t n k c s h
  funext x
  apply propext
  simp only [LIST_TO_SET,MEM,List.mem_append,MAP,List.mem_map]
  rw [every_iff] at h
  induction t using tyInd generalizing n s with
  | var a =>
    simp [tyvars] at h
    rw [normalise_tyvars_subst]
    simp [h,tyvars,MAP]
    split <;> grind
  | app m ts ih =>
    rw [normalise_tyvars_subst]
    simp only [Aux.mem_app] at h ⊢
    generalize he : ts.attach = l
    have eq (a : type) : a ∈ ts ↔ ∃ b ∈ l, Subtype.val b = a := by
      rw [← he]; simp
    simp only [eq]
    clear he eq
    induction l generalizing n s with
    | nil => simp
    | cons a l i =>
      simp only [List.foldl_cons]
      have g := ih a.val a.property n s (fun y hy => h y ⟨_,a.property,hy⟩)
      simp only [List.mem_cons,exists_eq_or_imp]
      specialize i (normalise_tyvars_subst a.val n k s c).1 (normalise_tyvars_subst a.val n k s c).2
      simp only [i,g]
      grind

/- HOL4: !ty chr. set (MAP SND (SND (normalise_tyvars_rec ty chr))) = set(MAP Tyvar (tyvars ty)) -/
theorem normalise_tyvars_rec_domain :
  ∀ (ty : type) (chr : HOL.char), LIST_TO_SET (MAP Prod.snd (Prod.snd (normalise_tyvars_rec ty chr))) =
    LIST_TO_SET (MAP Tyvar (tyvars ty)) := by
  intro t c
  let k := MAX_LIST (MAP strlen (tyvars t)) + 1
  exact normalise_tyvars_subst_domain t k k c [] (every_iff.mpr fun _ h => Nat.lt_succ_of_le (maxVar h))

/- HOL4: !A B. set A = set B ==> !a. MEM a A ==> MEM a B -/
theorem set_MEM {α : Type} [Nonempty α] :
  ∀ (A B : List α), LIST_TO_SET A = LIST_TO_SET B → (∀ (a : α), MEM a A → MEM a B) := by
  intro A B h a
  exact Eq.mp (congrFun h a)

/- HOL4: (!ty chr x. MEM x (MAP SND (SND (normalise_tyvars_rec ty chr))) ==> MEM x (MAP Tyvar (tyvars ty)))
  /\ (!ty chr x. MEM x (MAP Tyvar (tyvars ty)) ==> MEM x (MAP SND (SND (normalise_tyvars_rec ty chr)))) -/
theorem normalise_tyvars_rec_domain_imp :
  (∀ (ty : type) (chr : HOL.char) (x : type), MEM x (MAP Prod.snd (Prod.snd (normalise_tyvars_rec ty chr))) →
    MEM x (MAP Tyvar (tyvars ty))) ∧ (∀ (ty : type) (chr : HOL.char) (x : type),
    MEM x (MAP Tyvar (tyvars ty)) → MEM x (MAP Prod.snd (Prod.snd (normalise_tyvars_rec ty chr)))) := by
  constructor <;> intro t c x <;>
    have h := congrFun (normalise_tyvars_rec_domain t c) x <;>
    simp only [LIST_TO_SET] at h <;> exact (by unfold MEM; rw [h]; exact id)

/- HOL4: !ty s.
  EVERY (λx. MEM (Tyvar x) (MAP SND s)) (tyvars ty)
  /\ ALL_DISTINCT (MAP SND s)
  /\ EVERY (λ(x,y). x <> y) s
  ==> EVERY (λx. MEM x (FLAT (MAP (tyvars o FST) s))) (tyvars (TYPE_SUBST s ty)) -/
theorem TYPE_SUBST_replacing_all :
  ∀ (ty : type) (s : Subst), EVERY (fun (x : mlstring) => MEM (Tyvar x) (MAP Prod.snd s)) (tyvars ty) ∧
    ALL_DISTINCT (MAP Prod.snd s) ∧ EVERY ((fun (x, y) => x ≠ y) : type × type → Prop) s →
    EVERY (fun (x : mlstring) => MEM x (FLAT (MAP (tyvars ∘ Prod.fst) s))) (tyvars (TYPE_SUBST s ty)) := by
  rintro t s ⟨h,d,_⟩
  rw [every_iff] at h ⊢
  intro x hx
  obtain ⟨y,hy,g⟩ := (show ∃ y ∈ tyvars t, x ∈ tyvars (REV_ASSOCD (Tyvar y) s (Tyvar y)) from
    Eq.mp (congrFun (tyvars_TYPE_SUBST t s) x) hx)
  obtain ⟨⟨a,b⟩,hp,rfl⟩ := List.mem_map.mp (h y hy)
  rw [lookup_of_mem d hp] at g
  exact flatMem.mpr ⟨_,hp,g⟩

/- HOL4: !l f. (!x y. f x = f y <=> x = y) ==> ALL_DISTINCT l = ALL_DISTINCT (MAP f l) -/
theorem ALL_DISTINCT_MAP_inj {α β : Type} [Nonempty α] [Nonempty β] :
  ∀ (l : List β) (f : β → α), (∀ (x y : β), f x = f y ↔ x = y) → (ALL_DISTINCT l ↔ ALL_DISTINCT (MAP f l)) := by
  intro l f h
  induction l <;> simp_all [MAP,ALL_DISTINCT,h]

/- HOL4: !l f. (!x y. MEM x l /\ MEM y l ==> (f x = f y <=> x = y))
  ==> ALL_DISTINCT l = ALL_DISTINCT (MAP f l) -/
theorem ALL_DISTINCT_MAP_inj' {α β : Type} [Nonempty α] [Nonempty β] :
  ∀ (l : List α) (f : α → β), (∀ (x y : α), MEM x l ∧
    MEM y l → (f x = f y ↔ x = y)) → (ALL_DISTINCT l ↔ ALL_DISTINCT (MAP f l)) := by
  intro l f h
  induction l with
  | nil => rfl
  | cons a l ih =>
    have e := ih (by intros; apply h; simp_all [MEM])
    simp only [MAP,List.map_cons,ALL_DISTINCT,MEM,List.mem_map] at *
    grind

/- HOL4: !ty chr. LENGTH (SND (normalise_tyvars_rec ty chr)) = LENGTH (tyvars ty) -/
theorem normalise_tyvars_rec_len :
  ∀ (ty : type) (chr : HOL.char), LENGTH (Prod.snd (normalise_tyvars_rec ty chr)) = LENGTH (tyvars ty) := by
  intro t c
  let s := (normalise_tyvars_rec t c).2
  have d : (MAP Prod.snd s).Nodup := nd.mp (normalise_tyvars_rec_subst_snd_distinct t c ())
  have e := nd.mp ((ALL_DISTINCT_MAP_inj' (tyvars t) Tyvar (by simp)).mp (tyvars_ALL_DISTINCT t))
  have h (x) : x ∈ MAP Prod.snd s ↔ x ∈ MAP Tyvar (tyvars t) := Iff.of_eq (congrFun (normalise_tyvars_rec_domain t c) x)
  have p := (List.subperm_of_subset d (fun {x} => (h x).mp)).length_le
  have q := (List.subperm_of_subset e (fun {x} => (h x).mpr)).length_le
  simpa [s,LENGTH,MAP] using Nat.le_antisymm p q

/- HOL4: !ty1 ty2. (?a. MEM a (tyvars ty1) /\ ~MEM a (tyvars ty2)) ==> ty1 <> ty2 -/
end overloading_holSyntaxExtra

namespace Aux.M14PartA
open HOL mlstring holSyntaxLib overloading_holSyntax overloading_holSyntaxExtra

theorem lookupHits {α β : Type} (s : List (β × α)) (a : α) (d : β)
    (h : a ∈ MAP Prod.snd s) : (REV_ASSOCD a s d,a) ∈ s := by
  induction s with
  | nil => contradiction
  | cons p s ih =>
    simp only [MAP,List.map_cons,List.mem_cons,REV_ASSOCD] at *
    split <;> grind

theorem renameAvoid (s : Subst) (t : type) (a : mlstring) (r : «renaming» s)
    (d : NULL (misc.list_inter (MAP Prod.fst s) (MAP Prod.snd s)))
    (m : Tyvar a ∈ MAP Prod.snd s) : a ∉ tyvars (TYPE_SUBST s t) := by
  intro h
  obtain ⟨b,hb,g⟩ := Eq.mp (congrFun (tyvars_TYPE_SUBST t s) a) h
  by_cases p : Tyvar b ∈ MAP Prod.snd s
  · have hp := lookupHits s _ (Tyvar b) p
    obtain ⟨x,y,e,_⟩ := every_iff.mp r _ hp
    simp only at e
    simp [e,MEM,tyvars] at g
    subst x
    exact null_inter_iff.mp d _ (List.mem_map.mpr ⟨_,hp,e⟩) m
  · rw [REV_ASSOCD_NOT_MEM_drop s _ p] at g
    simp [tyvars,MEM] at g
    exact p (g ▸ m)

theorem subSkip {α : Type} (a : α) {l r : List α} (h : misc.is_subseq l r) :
    misc.is_subseq (a::l) r := by
  cases r <;> simp_all [misc.is_subseq]

theorem filtComm {α : Type} (p q : α → Prop) (l : List α) :
    FILTER p (FILTER q l) = FILTER (fun x => p x ∧ q x) l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases h : q a <;> by_cases k : p a <;> simp [FILTER,h,k,ih]

theorem filtApp {α : Type} (p : α → Prop) (l r : List α) :
    FILTER p (l ++ r) = FILTER p l ++ FILTER p r := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases h : p a <;> simp [FILTER,h,ih]

end Aux.M14PartA

namespace overloading_holSyntaxExtra
open HOL mlstring holSyntaxLib overloading_holSyntax _root_.Aux.M14PartA

theorem tyvars_diff_types :
  ∀ (ty1 ty2 : type), (∃ (a : mlstring), MEM a (tyvars ty1) ∧ ¬ MEM a (tyvars ty2)) → ty1 ≠ ty2 := by
  rintro t _ ⟨x,h,g⟩ rfl; exact g h

/- HOL4: !subst ty m n. renaming subst
  /\ NULL (list_inter (MAP FST ((Tyvar m,Tyvar n)::subst)) (MAP SND ((Tyvar m,Tyvar n)::subst)))
  ==> ~MEM n (tyvars (TYPE_SUBST ((Tyvar m,Tyvar n)::subst) ty)) -/
theorem MEM_tyvars_TYPE_SUBST :
  ∀ (subst : Subst) (ty : type) (m n : mlstring), «renaming» subst ∧
    NULL (misc.list_inter (MAP Prod.fst ((Tyvar m, Tyvar n) :: subst)) (MAP Prod.snd ((Tyvar m,
    Tyvar n) :: subst))) → ¬ MEM n (tyvars (TYPE_SUBST ((Tyvar m, Tyvar n) :: subst) ty)) := by
  rintro s t m n ⟨h,d⟩
  exact renameAvoid _ t n (by rw [renaming_simp]; exact ⟨by simp [«renaming»,EVERY],h⟩) d (by simp [MAP])

/- HOL4: !subst ty m n a. renaming subst
  /\ NULL (list_inter (MAP FST ((Tyvar m,Tyvar n)::subst)) (MAP SND ((Tyvar m,Tyvar n)::subst)))
  /\ MEM a (tyvars (TYPE_SUBST ((Tyvar m,Tyvar n)::subst) ty))
  /\ a <> m
  ==> MEM a (tyvars (TYPE_SUBST subst ty)) -/
theorem MEM_tyvars_TYPE_SUBST_simp :
  ∀ (subst : Subst) (ty : type) (m n a : mlstring), «renaming» subst ∧
    NULL (misc.list_inter (MAP Prod.fst ((Tyvar m, Tyvar n) :: subst)) (MAP Prod.snd ((Tyvar m,
    Tyvar n) :: subst))) ∧ MEM a (tyvars (TYPE_SUBST ((Tyvar m, Tyvar n) :: subst) ty)) ∧
    a ≠ m → MEM a (tyvars (TYPE_SUBST subst ty)) := by
  rintro s t m n a ⟨_,_,ha,ne⟩
  unfold MEM at *
  change LIST_TO_SET _ a at ha ⊢
  rw [tyvars_TYPE_SUBST] at ha ⊢
  obtain ⟨x,hx,h⟩ := ha
  exact ⟨x,hx,by rw [REV_ASSOCD] at h; split at h <;> simp_all [tyvars,MEM]⟩

/- HOL4: !subst. renaming subst
  /\ NULL (list_inter (MAP FST subst) (MAP SND subst))
  ==> !ty m n a. MEM (Tyvar a) (MAP SND subst) ==> ~MEM a (tyvars (TYPE_SUBST subst ty)) -/
theorem renaming_dom_img_disjoint {α β : Type} [Nonempty α] [Nonempty β] :
  ∀ (subst : Subst), «renaming» subst ∧ NULL (misc.list_inter (MAP Prod.fst subst) (MAP Prod.snd subst)) →
    (∀ (ty : type) (m : α) (n : β) (a : mlstring), MEM (Tyvar a) (MAP Prod.snd subst) →
    ¬ MEM a (tyvars (TYPE_SUBST subst ty))) := by
  rintro s ⟨h,d⟩ t _ _ a ha
  exact renameAvoid s t a h d ha

/- HOL4: !subst ty.
  renaming subst
  /\ EVERY (λx. MEM (Tyvar x) (MAP SND subst)) (tyvars ty)
  /\ NULL (list_inter (MAP FST subst) (MAP SND subst))
  ==> NULL (list_inter (tyvars ty) (tyvars (TYPE_SUBST subst ty))) -/
theorem TYPE_SUBST_replacing :
  ∀ (subst : Subst) (ty : type), «renaming» subst ∧
    EVERY (fun (x : mlstring) => MEM (Tyvar x) (MAP Prod.snd subst)) (tyvars ty) ∧
    NULL (misc.list_inter (MAP Prod.fst subst) (MAP Prod.snd subst)) →
    NULL (misc.list_inter (tyvars ty) (tyvars (TYPE_SUBST subst ty))) := by
  rintro s t ⟨r,h,d⟩
  exact null_inter_iff.mpr fun x hx => renameAvoid s t x r d (every_iff.mp h x hx)

/- HOL4: !l. EVERY (λx. ?a. x = Tyvar a) l
  ==> !a. MEM a ((MAP Tyvar o FLAT o MAP tyvars) l) = MEM a l -/
theorem tyvars_identity :
  ∀ (l : List type), EVERY (fun (x : type) => ∃ (a : mlstring), x = Tyvar a) l →
    (∀ (a : type), MEM a ((MAP Tyvar ∘ FLAT ∘ MAP tyvars) l) ↔ MEM a l) := by
  intro l h a
  induction l with
  | nil => simp [FLAT,MEM,MAP]
  | cons b l i =>
    obtain ⟨⟨x,rfl⟩,g⟩ := (show (∃ x, b = Tyvar x) ∧ _ from h)
    specialize i g
    simp [Function.comp,MAP,FLAT,tyvars,MEM] at *
    grind

/- HOL4: !ty chr. (renaming o SND) (normalise_tyvars_rec ty chr) -/
theorem renaming_normalise_tyvars_rec :
  ∀ (ty : type) (chr : HOL.char), («renaming» ∘ Prod.snd) (normalise_tyvars_rec ty chr) := by
  exact normalise_tyvars_rec_renames

/- HOL4: !ty1 ty2 chr1 chr2. chr1 <> chr2 ==>
    NULL (list_inter (MAP FST (SND (normalise_tyvars_rec ty1 chr1))) (MAP FST (SND (normalise_tyvars_rec ty2 chr2)))) -/
theorem normalise_tyvars_rec_chr_diff :
  ∀ (ty1 ty2 : type) (chr1 chr2 : HOL.char), chr1 ≠ chr2 →
    NULL (misc.list_inter (MAP Prod.fst (Prod.snd (normalise_tyvars_rec ty1 chr1))) (MAP Prod.fst
    (Prod.snd (normalise_tyvars_rec ty2 chr2)))) := by
  intro t u c d ne
  have aux (t : type) (c : HOL.char) (x : type) (h : x ∈ MAP Prod.fst (normalise_tyvars_rec t c).2) :
      ∃ n, x = Tyvar (strlit (REPLICATE (n+1) c)) := by
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
    obtain ⟨k,hk⟩ := normalise_tyvars_rec_chr t c
    obtain ⟨n,e,_⟩ := every_iff.mp hk p hp
    cases n with
    | succ n => exact ⟨n,e⟩
    | zero =>
      obtain ⟨a,f,g⟩ := every_iff.mp (normalise_tyvars_rec_ineq2 t c) p hp
      rw [e] at f
      cases f
      simp [REPLICATE,strlen,LENGTH] at g
  apply null_inter_iff.mpr
  intro x hx hy
  obtain ⟨n,rfl⟩ := aux t c x hx
  obtain ⟨m,e⟩ := aux u d _ hy
  simp [REPLICATE,strlit] at e
  exact ne e.1

/- HOL4: !ty1 ty2 chr1 chr2. chr1 <> chr2 ==>
    NULL (list_inter (tyvars (FST (normalise_tyvars_rec ty1 chr1)))
    (tyvars (FST (normalise_tyvars_rec ty2 chr2)))) -/
theorem normalise_tyvars_rec_chr_diff2 :
  ∀ (ty1 ty2 : type) (chr1 chr2 : HOL.char), chr1 ≠ chr2 →
    NULL (misc.list_inter (tyvars (Prod.fst (normalise_tyvars_rec ty1 chr1))) (tyvars (Prod.fst
    (normalise_tyvars_rec ty2 chr2)))) := by
  intro t u c d ne
  have aux (t : type) (c : HOL.char) (x : mlstring) (h : x ∈ tyvars (normalise_tyvars_rec t c).1) :
      Tyvar x ∈ MAP Prod.fst (normalise_tyvars_rec t c).2 := by
    rw [normalise_tyvars_rec_FST_SND] at h
    have cov := (every_iff (p := fun y => MEM (Tyvar y) (MAP Prod.snd (normalise_tyvars_rec t c).2))
      (l := tyvars t)).mpr fun y hy => normalise_tyvars_rec_domain_imp.2 t c _ (List.mem_map.mpr ⟨_,hy,rfl⟩)
    have q := TYPE_SUBST_replacing_all t _ ⟨cov,normalise_tyvars_rec_subst_snd_distinct t c (),normalise_tyvars_rec_ineq t c⟩
    obtain ⟨p,hp,g⟩ := flatMem.mp (every_iff.mp q x h)
    obtain ⟨a,b,e,_⟩ := every_iff.mp (normalise_tyvars_rec_renames t c) p hp
    simp [Function.comp,e,tyvars] at g
    exact List.mem_map.mpr ⟨p,hp,by rw [e,g]⟩
  exact null_inter_iff.mpr fun x hx hy =>
    null_inter_iff.mp (normalise_tyvars_rec_chr_diff t u c d ne) _ (aux t c x hx) (aux u d x hy)

/- HOL4: (!s. ALL_DISTINCT (MAP SND (clean_tysubst s)))
  /\ (!s. EVERY (λx. ?a. SND x = Tyvar a) (clean_tysubst s))
  /\ (!s. EVERY (UNCURRY $<>) (clean_tysubst s)) -/
theorem clean_tysubst_prop :
  (∀ (s : Subst), ALL_DISTINCT (MAP Prod.snd (clean_tysubst s))) ∧
    (∀ (s : Subst), EVERY (fun (x : type × type) => ∃ (a : mlstring),
    Prod.snd x = Tyvar a) (clean_tysubst s)) ∧ (∀ (s : Subst), EVERY ((fun (x, y) => x ≠ y) : type × type →
    Prop) (clean_tysubst s)) := by
  suffices h : ∀ s, ALL_DISTINCT (MAP Prod.snd (clean_tysubst s)) ∧
      EVERY (fun p => ∃ a, p.2 = Tyvar a) (clean_tysubst s) ∧ EVERY (fun p => p.1 ≠ p.2) (clean_tysubst s) by
    exact ⟨fun s => (h s).1,fun s => (h s).2.1,fun s => (h s).2.2⟩
  intro s
  induction s with
  | nil => exact ⟨trivial,trivial,trivial⟩
  | cons p s ih =>
    rcases p with ⟨x,y⟩
    cases y with
    | Tyapp => rw [clean_tysubst]; exact ih
    | Tyvar a =>
      have d := distinct_filter Prod.snd (fun p => p.2 ≠ Tyvar a) ih.1
      rw [clean_tysubst]
      split <;> simp only [MAP,List.map_cons,ALL_DISTINCT,every_iff,filter_mem_aux,List.mem_cons,MEM] at * <;>
        (try simp only [List.mem_map,filter_mem_aux]) <;> grind

/- HOL4: !a x s. MEM (a, Tyvar x) (clean_tysubst s)
  ==> TYPE_SUBST (clean_tysubst s) (Tyvar x) = a -/
theorem clean_tysubst_MEM :
  ∀ (a : type) (x : mlstring) (s : Subst), MEM (a, Tyvar x) (clean_tysubst s) →
    TYPE_SUBST (clean_tysubst s) (Tyvar x) = a := by
  exact fun a x s h => TYPE_SUBST_MEM' _ _ _ ⟨clean_tysubst_prop.1 s,h⟩

/- HOL4: (λx. ?a. SND x = Tyvar a) = (λ(x,y). ?a. y = Tyvar a) -/
theorem clean_tysubst_prop_deprecated {α : Type} [Nonempty α] :
  (fun (x : α × type) => ∃ (a : mlstring), Prod.snd x = Tyvar a) = ((fun (x, y) => ∃ (a : mlstring),
    y = Tyvar a) : α × type → Prop) := by
  rfl

/- HOL4: ∀s. ALL_DISTINCT (MAP SND (clean_tysubst s)) -/
theorem clean_tysubst_ALL_DISTINCT_MAP_SND :
  ∀ (s : Subst), ALL_DISTINCT (MAP Prod.snd (clean_tysubst s)) := by
  exact clean_tysubst_prop.1

/- HOL4: ∀s. EVERY (λx. ∃a. SND x = Tyvar a) (clean_tysubst s) -/
theorem clean_tysubst_SND_Tyvar :
  ∀ (s : Subst), EVERY (fun (x : type × type) => ∃ (a : mlstring), Prod.snd x = Tyvar a) (clean_tysubst s) := by
  exact clean_tysubst_prop.2.1

/- HOL4: ∀s. EVERY (λ(x,y). x ≠ y) (clean_tysubst s) -/
theorem clean_tysubst_ineq :
  ∀ (s : Subst), EVERY ((fun (x, y) => x ≠ y) : type × type → Prop) (clean_tysubst s) := by
  exact clean_tysubst_prop.2.2

/- HOL4: !s.  ALL_DISTINCT (MAP SND s)
  ∧ EVERY (λx. ∃a. SND x = Tyvar a) s
  ⇒ clean_tysubst s = FILTER (UNCURRY $<>) s -/
theorem clean_tysubst_FILTER_eq :
  ∀ (s : Subst), ALL_DISTINCT (MAP Prod.snd s) ∧ EVERY (fun (x : type × type) => ∃ (a : mlstring),
    Prod.snd x = Tyvar a) s → clean_tysubst s = FILTER ((fun (x, y) => x ≠ y) : type × type → Prop) s := by
  rintro s ⟨d,h⟩
  induction s with
  | nil => rfl
  | cons p l i =>
    rcases p with ⟨x,y⟩
    simp only [MAP,List.map_cons,ALL_DISTINCT,EVERY] at d h
    obtain ⟨⟨a,rfl⟩,h⟩ := h
    rw [clean_tysubst,i d.2 h,FILTER]
    have e : FILTER (fun p => p.2 ≠ Tyvar a) (FILTER (fun (x,y) => x ≠ y) l) = FILTER (fun (x,y) => x ≠ y) l :=
      filter_self_aux fun p hp he => d.1 (List.mem_map.mpr ⟨p,(filter_mem_aux.mp hp).1,he⟩)
    by_cases g : x = Tyvar a <;> simp [g,e]

/- HOL4: !s s'. clean_tysubst (s ++ s') = clean_tysubst s
    ++ FILTER (λx. ¬MEM (SND x) (MAP SND s)) (clean_tysubst s') -/
theorem clean_tysubst_APPEND :
  ∀ (s s' : Subst), clean_tysubst (s ++ s') = clean_tysubst s ++ FILTER (fun (x : type × type) => ¬ MEM
    (Prod.snd x) (MAP Prod.snd s)) (clean_tysubst s') := by
  intro l r
  induction l with
  | nil => simp [clean_tysubst,MAP,MEM]; exact (filter_self_aux (by simp)).symm
  | cons p l ih =>
    rcases p with ⟨x,y⟩
    cases y with
    | Tyapp n ts =>
      simp only [List.cons_append,clean_tysubst,ih,MAP,List.map_cons,List.mem_cons,MEM]
      congr 1
      have aux (s : Subst) (h : EVERY (fun p => ∃ a, p.2 = Tyvar a) s) :
          FILTER (fun p => p.2 ∉ List.map Prod.snd l) s =
          FILTER (fun p => ¬(p.2 = Tyapp n ts ∨ p.2 ∈ List.map Prod.snd l)) s := by
        induction s with
        | nil => rfl
        | cons p s i =>
          obtain ⟨⟨a,e⟩,g⟩ := (show (∃ a, p.2 = Tyvar a) ∧ _ from h)
          specialize i g
          simp [FILTER,e] at i ⊢
          rw [i]
      exact aux _ (clean_tysubst_prop.2.1 _)
    | Tyvar a =>
      simp only [List.cons_append,clean_tysubst,ih,MAP,List.map_cons,List.mem_cons,MEM,filtApp,filtComm,not_or]
      split <;> rfl

/- HOL4: !x s s'. IS_PREFIX s (s' ++ [x]) ∧ ¬MEM x (clean_tysubst s)
  ⇒ UNCURRY $= x ∨ (?m l. SND x = Tyapp m l) ∨  MEM (SND x) (MAP SND s') -/
theorem clean_tysubst_NOT_MEM :
  ∀ (x : type × type) (s s' : Subst), isPREFIX (s' ++ [x]) s ∧
    ¬ MEM x (clean_tysubst s) → UNCURRY Eq x ∨ (∃ (m : mlstring) (l : List type), Prod.snd x = Tyapp m l) ∨
    MEM (Prod.snd x) (MAP Prod.snd s') := by
  rintro ⟨x,y⟩ s l ⟨h,g⟩
  have aux (l s : Subst) (h : isPREFIX l s) : ∃ r, s = l ++ r := by
    induction l generalizing s with
    | nil => exact ⟨s,rfl⟩
    | cons a l i =>
      cases s with
      | nil => contradiction
      | cons b s =>
        obtain ⟨e,h⟩ := (show a = b ∧ isPREFIX l s from h)
        obtain ⟨r,rfl⟩ := i s h
        exact ⟨r,by simp [e]⟩
  obtain ⟨r,rfl⟩ := aux _ _ h
  cases y with
  | Tyapp => exact Or.inr (Or.inl ⟨_,_,rfl⟩)
  | Tyvar a =>
    rw [List.append_assoc,clean_tysubst_APPEND] at g
    simp [UNCURRY,MEM,filter_mem_aux,clean_tysubst] at *
    split at g <;> grind

/- HOL4: !s. ALL_DISTINCT (MAP SND s)
  ∧ EVERY (λx. ∃a. SND x = Tyvar a) s
  ∧ EVERY (UNCURRY $<>) s
  ⇒ clean_tysubst s = s -/
theorem clean_tysubst_id :
  ∀ (s : Subst), ALL_DISTINCT (MAP Prod.snd s) ∧ EVERY (fun (x : type × type) => ∃ (a : mlstring),
    Prod.snd x = Tyvar a) s ∧ EVERY ((fun (x, y) => x ≠ y) : type × type → Prop) s → clean_tysubst s = s := by
  intro s h
  induction s with
  | nil => rfl
  | cons p l ih =>
    rcases p with ⟨x,y⟩
    simp only [MAP,List.map_cons,ALL_DISTINCT,EVERY] at h
    obtain ⟨⟨hn,d⟩,⟨⟨a,rfl⟩,e⟩,g,f⟩ := h
    rw [clean_tysubst,ih ⟨d,e,f⟩]
    simp only [if_neg g,List.cons.injEq,true_and]
    exact filter_self_aux fun p hp he => hn (List.mem_map.mpr ⟨p,hp,he⟩)

/- HOL4: !s. set (clean_tysubst s) ⊆ set s -/
theorem clean_tysubst_SUBSET :
  ∀ (s : Subst), SUBSET (LIST_TO_SET (clean_tysubst s)) (LIST_TO_SET s) := by
  intro s x h
  change x ∈ clean_tysubst s at h
  change x ∈ s
  induction s with
  | nil => cases h
  | cons p s ih =>
    rcases p with ⟨u,v⟩
    cases v <;> simp only [clean_tysubst] at h
    · split at h <;> simp only [List.mem_cons,filter_mem_aux] at * <;> grind
    · exact .tail _ (ih h)

/- HOL4: (!s. set (MAP FST (clean_tysubst s)) ⊆ set (MAP FST s))
  ∧ !s. set (MAP SND (clean_tysubst s)) ⊆ set (MAP SND s) -/
theorem clean_tysubst_FST_SND_SUBSET :
  (∀ (s : Subst), SUBSET (LIST_TO_SET (MAP Prod.fst (clean_tysubst s))) (LIST_TO_SET (MAP Prod.fst s))) ∧
    (∀ (s : Subst), SUBSET (LIST_TO_SET (MAP Prod.snd (clean_tysubst s))) (LIST_TO_SET (MAP Prod.snd s))) := by
  constructor <;> intro s x h <;> obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h <;>
    exact List.mem_map_of_mem (show p ∈ s from clean_tysubst_SUBSET s p hp)

/- HOL4: ∀s x. ¬MEM x (MAP SND s) ⇒ ¬MEM x (MAP SND (clean_tysubst s)) -/
theorem clean_tysubst_NOT_MEM_MAP_SND :
  ∀ (s : Subst) (x : type), ¬ MEM x (MAP Prod.snd s) → ¬ MEM x (MAP Prod.snd (clean_tysubst s)) := by
  exact fun s x h m => h (clean_tysubst_FST_SND_SUBSET.2 _ _ m)

/- HOL4: !P s. clean_tysubst (FILTER (P o SND) s) = FILTER (P o SND) (clean_tysubst s) -/
theorem clean_tysubst_FILTER_SND :
  ∀ (P : type → Prop) (s : Subst), clean_tysubst (FILTER (P ∘ Prod.snd) s) = FILTER (P ∘ Prod.snd)
    (clean_tysubst s) := by
  intro P s
  induction s with
  | nil => rfl
  | cons p l i =>
    rcases p with ⟨x,y⟩
    cases y with
    | Tyapp n ts => by_cases h : P (Tyapp n ts) <;> simp [FILTER,Function.comp,clean_tysubst,h,i]
    | Tyvar a =>
      by_cases h : P (Tyvar a) <;> by_cases e : x = Tyvar a <;>
        simp [FILTER,clean_tysubst,h,e,Function.comp_def] at i ⊢ <;>
        rw [i] <;> simp only [filtComm] <;> congr 1 <;> funext p <;> apply propext <;> grind

/- HOL4: ∀m s. FILTER (λ(x,y). y ≠ Tyvar m) (clean_tysubst s) = clean_tysubst (FILTER (λ(x,y). y ≠ Tyvar m) s) -/
theorem clean_tysubst_FILTER :
  ∀ (m : mlstring) (s : Subst), FILTER ((fun (x, y) => y ≠ Tyvar m) : type × type →
    Prop) (clean_tysubst s) = clean_tysubst (FILTER ((fun (x, y) => y ≠ Tyvar m) : type × type → Prop) s) := by
  intro m s
  exact (clean_tysubst_FILTER_SND (fun y => y ≠ Tyvar m) s).symm

/- HOL4: ∀s s'. clean_tysubst (s ++ s') = clean_tysubst s ++ clean_tysubst (FILTER (λx. ¬MEM (SND x) (MAP SND s)) s') -/
theorem clean_tysubst_APPEND' :
  ∀ (s s' : Subst), clean_tysubst (s ++ s') = clean_tysubst s ++ clean_tysubst (FILTER (fun (x : type ×
    type) => ¬ MEM (Prod.snd x) (MAP Prod.snd s)) s') := by
  intro l r
  rw [clean_tysubst_APPEND]
  exact congrArg (clean_tysubst l ++ ·) (clean_tysubst_FILTER_SND (fun y => ¬ MEM y (MAP Prod.snd l)) r).symm

/- HOL4: !s s' P. is_subseq s s'⇒ is_subseq s (FILTER P s') -/
theorem is_subseq_FILTER_IMP {α : Type} [Nonempty α] :
  ∀ (s s' : List α) (P : α → Prop), misc.is_subseq s s' → misc.is_subseq s (FILTER P s') := by
  intro l r P h
  induction l generalizing r with
  | nil => cases r <;> simp_all [misc.is_subseq,FILTER]
  | cons a l i =>
    cases r with
    | nil => trivial
    | cons b r =>
      rw [misc.is_subseq] at h
      rcases h with ⟨rfl,h⟩|h
      · rw [FILTER]; split
        · rw [misc.is_subseq]; exact Or.inl ⟨rfl,i _ h⟩
        · exact subSkip _ (i _ h)
      · exact subSkip _ (i _ h)

/- HOL4: ∀s P. is_subseq s (FILTER P s) -/
theorem is_subseq_FILTER {α : Type} [Nonempty α] :
  ∀ (s : List α) (P : α → Prop), misc.is_subseq s (FILTER P s) := by
  intro l p; exact is_subseq_FILTER_IMP _ _ _ (misc.is_subseq_refl _)

/- HOL4: !s. is_subseq s (clean_tysubst s) -/
theorem clean_tysubst_is_subseq' :
  ∀ (s : Subst), misc.is_subseq s (clean_tysubst s) := by
  intro s
  induction s with
  | nil => trivial
  | cons p l i =>
    rcases p with ⟨x,y⟩
    cases y <;> rw [clean_tysubst]
    · split
      · exact subSkip _ (is_subseq_FILTER_IMP _ _ _ i)
      · rw [misc.is_subseq]; exact Or.inl ⟨rfl,is_subseq_FILTER_IMP _ _ _ i⟩
    · exact subSkip _ i

/- HOL4: !s1 s2. ?r1 r2. clean_tysubst (s1 ++ s2) = r1 ++ r2
    ∧ is_subseq s1 r1 ∧ is_subseq s2 r2 -/
theorem clean_tysubst_is_subseq :
  ∀ (s1 s2 : Subst), ∃ (r1 r2 : Subst), clean_tysubst (s1 ++ s2) = r1 ++ r2 ∧ misc.is_subseq s1 r1 ∧
    misc.is_subseq s2 r2 := by
  intro l r; exact ⟨_,_,clean_tysubst_APPEND l r,clean_tysubst_is_subseq' l,
    is_subseq_FILTER_IMP _ _ _ (clean_tysubst_is_subseq' r)⟩

/- HOL4: !s. clean_tysubst (clean_tysubst s) = clean_tysubst s -/
theorem clean_tysubst_idem :
  ∀ (s : Subst), clean_tysubst (clean_tysubst s) = clean_tysubst s := by
  exact fun s => clean_tysubst_id _ ⟨clean_tysubst_prop.1 s,clean_tysubst_prop.2.1 s,clean_tysubst_prop.2.2 s⟩

/- HOL4: !ty s. TYPE_SUBST s ty = TYPE_SUBST (clean_tysubst s) ty -/
theorem clean_tysubst_TYPE_SUBST_eq :
  ∀ (ty : type) (s : Subst), TYPE_SUBST s ty = TYPE_SUBST (clean_tysubst s) ty := by
  intro t s
  apply (TYPE_SUBST_tyvars ..).mpr
  intro x _
  induction s with
  | nil => rfl
  | cons p l ih =>
    rcases p with ⟨u,a⟩
    cases a with
    | Tyapp => simp [clean_tysubst,REV_ASSOCD,ih]
    | Tyvar b =>
      have hf := REV_ASSOCD_FILTER (fun y => y ≠ Tyvar b) (clean_tysubst l) (Tyvar x) (Tyvar x) ()
      by_cases h : u = Tyvar b <;> by_cases e : b = x <;>
        simp_all [clean_tysubst,REV_ASSOCD,ne_comm] <;> grind

/- HOL4: !s. ?s'. ALL_DISTINCT (MAP SND s')
  /\ EVERY (λx. ?a. SND x = Tyvar a) s'
  /\ EVERY (UNCURRY $<>) s'
  /\ !ty. TYPE_SUBST s ty = TYPE_SUBST s' ty -/
theorem clean_tysubst_wlog :
  ∀ (s : Subst), ∃ (s' : Subst), ALL_DISTINCT (MAP Prod.snd s') ∧
    EVERY (fun (x : type × type) => ∃ (a : mlstring), Prod.snd x = Tyvar a) s' ∧
    EVERY ((fun (x, y) => x ≠ y) : type × type → Prop) s' ∧ (∀ (ty : type), TYPE_SUBST s ty = TYPE_SUBST s' ty) := by
  exact fun s => ⟨_,clean_tysubst_prop.1 s,clean_tysubst_prop.2.1 s,clean_tysubst_prop.2.2 s,fun t => clean_tysubst_TYPE_SUBST_eq t s⟩

/- HOL4: !ty s. TYPE_SUBST s ty = TYPE_SUBST (FILTER (λ(x,y). ?a. Tyvar a = y /\ MEM a (tyvars ty)) s) ty -/
theorem TYPE_SUBST_FILTER_SND_tyvars :
  ∀ (ty : type) (s : Subst), TYPE_SUBST s ty = TYPE_SUBST (FILTER ((fun (x, y) => ∃ (a : mlstring),
    Tyvar a = y ∧ MEM a (tyvars ty)) : type × type → Prop) s) ty := by
  intro t s
  apply (TYPE_SUBST_tyvars ..).mpr
  intro a h
  induction s with
  | nil => rfl
  | cons p l ih =>
    rcases p with ⟨u,v⟩
    by_cases hv : v = Tyvar a
    · subst v; simp [FILTER,REV_ASSOCD,h]
    · rw [FILTER]; simp only [REV_ASSOCD,hv,if_false] at ih ⊢; split <;> simp [REV_ASSOCD,hv,ih]

/- HOL4: !ty s. TYPE_SUBST s ty
  = TYPE_SUBST (FILTER (λx. MEM (SND x) (MAP Tyvar (tyvars ty))) s) ty -/
theorem TYPE_SUBST_FILTER_SND_tyvars2 :
  ∀ (ty : type) (s : Subst), TYPE_SUBST s ty = TYPE_SUBST (FILTER (fun (x : type × type) => MEM (Prod.snd x)
    (MAP Tyvar (tyvars ty))) s) ty := by
  intro t s
  apply (TYPE_SUBST_tyvars ..).mpr
  intro a h
  simpa [MEM,MAP,h] using REV_ASSOCD_FILTER (fun y => MEM y (MAP Tyvar (tyvars t))) s (Tyvar a) (Tyvar a) ()

/- HOL4: !ty s. TYPE_SUBST s ty
  = TYPE_SUBST (FILTER ((λx. MEM x (MAP Tyvar (tyvars ty))) o SND) s) ty -/
theorem TYPE_SUBST_FILTER_SND_tyvars2' :
  ∀ (ty : type) (s : Subst), TYPE_SUBST s ty = TYPE_SUBST (FILTER ((fun (x : type) => MEM x (MAP Tyvar
    (tyvars ty))) ∘ Prod.snd) s) ty := by
  exact TYPE_SUBST_FILTER_SND_tyvars2

/- HOL4: ∀ty s x.
    MEM x (tyvars ty) ⇒
    TYPE_SUBST (FILTER (λx. MEM (SND x) (MAP Tyvar (tyvars ty))) s) (Tyvar x) = TYPE_SUBST s (Tyvar x) -/
theorem TYPE_SUBST_FILTER_SND_tyvars3 :
  ∀ (ty : type) (s : Subst) (x : mlstring), MEM x (tyvars ty) →
    TYPE_SUBST (FILTER (fun (x : type × type) => MEM (Prod.snd x) (MAP Tyvar (tyvars ty))) s) (Tyvar x) =
    TYPE_SUBST s (Tyvar x) := by
  intro t s x h
  simp only [TYPE_SUBST]
  exact ((TYPE_SUBST_tyvars ..).mp (TYPE_SUBST_FILTER_SND_tyvars2 t s) x h)

/- HOL4: !(ty1:type) ty2. ty1 # ty2 ==> !s s'. (TYPE_SUBST s ty1) # (TYPE_SUBST s' ty2) -/
theorem orth_ty_instances :
  ∀ (ty1 ty2 : type), orth_ty ty1 ty2 → (∀ (s s' : Subst), orth_ty (TYPE_SUBST s ty1) (TYPE_SUBST s' ty2)) := by
  rintro x y h i j ⟨z,⟨a,ha⟩,⟨b,hb⟩⟩
  rw [TYPE_SUBST_compose] at ha hb
  exact h ⟨z,⟨_,ha⟩,⟨_,hb⟩⟩

/- HOL4: !s (ty1:type) ty2. ty1 # ty2 ==> (TYPE_SUBST s ty1) # ty2 -/
theorem orth_ty_instance1 :
  ∀ (s : Subst) (ty1 ty2 : type), orth_ty ty1 ty2 → orth_ty (TYPE_SUBST s ty1) ty2 := by
  intro s x y h
  simpa [TYPE_SUBST_NIL] using orth_ty_instances _ _ h s []

/- HOL4: !(ty1:type) ty2. (ty1 # ty2) ==> (ty2 # ty1) -/
theorem orth_ty_symm_imp :
  ∀ (ty1 ty2 : type), orth_ty ty1 ty2 → orth_ty ty2 ty1 := by
  rintro x y h ⟨z,a,b⟩; exact h ⟨z,b,a⟩

/- HOL4: !(ty1:type) ty2. (ty1 # ty2) = (ty2 # ty1) -/
theorem orth_ty_symm :
  ∀ (ty1 ty2 : type), orth_ty ty1 ty2 ↔ orth_ty ty2 ty1 := by
  exact fun _ _ => ⟨orth_ty_symm_imp _ _,orth_ty_symm_imp _ _⟩

/- HOL4: !ty:type. ~(ty # ty) -/
theorem orth_ty_simp :
  ∀ (ty : type), ¬ orth_ty ty ty := by
  exact fun t h => h ⟨t,is_instance_refl t,is_instance_refl t⟩

/- HOL4: !ty:type s. ~(ty # TYPE_SUBST s ty) -/
theorem orth_ty_simp' :
  ∀ (ty : type) (s : Subst), ¬ orth_ty ty (TYPE_SUBST s ty) := by
  exact fun t s h => h ⟨_,⟨s,rfl⟩,is_instance_refl _⟩

/- HOL4: !ty:type s. ~(TYPE_SUBST s ty # ty) -/
theorem orth_ty_simp'' :
  ∀ (ty : type) (s : Subst), ¬ orth_ty (TYPE_SUBST s ty) ty := by
  exact fun t s h => orth_ty_simp' t s (orth_ty_symm_imp _ _ h)

/- HOL4: !ty1 ty2. NULL (list_inter (tyvars ty1) (tyvars ty2))
  ==> unifiable ty1 ty2 = ~(ty1 # ty2) -/
theorem unifiable_orth_ty_equiv :
  ∀ (ty1 ty2 : type), NULL (misc.list_inter (tyvars ty1) (tyvars ty2)) → (unifiable ty1 ty2 ↔ ¬ orth_ty ty1 ty2) := by
  intro t u h
  constructor
  · rintro ⟨s,e⟩ f
    exact f ⟨_,⟨s,rfl⟩,⟨s,e⟩⟩
  · intro f
    obtain ⟨v,⟨s,e⟩,⟨r,g⟩⟩ := Classical.byContradiction f
    let l := MAP (fun x => (TYPE_SUBST s (Tyvar x),Tyvar x)) (tyvars t)
    have d : ALL_DISTINCT (MAP Prod.snd l) := by
      simpa [l,MAP,Function.comp_def] using
        (ALL_DISTINCT_MAP_inj' (tyvars t) Tyvar (by simp)).mp (tyvars_ALL_DISTINCT t)
    refine ⟨l ++ r,?_⟩
    have p : TYPE_SUBST (l ++ r) t = TYPE_SUBST s t := by
      apply (TYPE_SUBST_tyvars ..).mpr
      intro x hx
      have m : (TYPE_SUBST s (Tyvar x),Tyvar x) ∈ l := List.mem_map.mpr ⟨_,hx,rfl⟩
      rw [← TYPE_SUBST,← TYPE_SUBST,TYPE_SUBST_drop_suffix l x (List.mem_map.mpr ⟨_,m,rfl⟩),TYPE_SUBST_MEM' _ _ _ ⟨d,m⟩]
    rw [p,← e,g,TYPE_SUBST_reduce_list2]
    apply every_iff.mpr
    intro x hx m
    simp [l,MEM,MAP] at m
    exact null_inter_iff.mp h x m hx

/- HOL4: !f f' g g'. (f ## f') o (g ## g') = (f o g) ## (f' o g') -/
theorem PAIR_MAP_o {α β γ δ ε ζ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] [Nonempty δ] [Nonempty ε]
    [Nonempty ζ] :
  ∀ (f : δ → α) (f' : ζ → β) (g : γ → δ) (g' : ε → ζ), Prod.map f f' ∘ Prod.map g g' = Prod.map (f ∘ g) (f' ∘ g') := by
  intros; rfl

/- HOL4: !f g. SND o (f ## g) = g o SND -/
theorem SND_PAIR_MAP_o {α β γ δ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] [Nonempty δ] :
  ∀ (f : γ → α) (g : δ → β), Prod.snd ∘ Prod.map f g = g ∘ Prod.snd := by
  intros; rfl

/- HOL4: !f g. FST o (f ## g) = f o FST -/
theorem FST_PAIR_MAP_o {α β γ δ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] [Nonempty δ] :
  ∀ (f : γ → α) (g : δ → β), Prod.fst ∘ Prod.map f g = f ∘ Prod.fst := by
  intros; rfl

/- HOL4: !ls f. (MAP SND (MAP (f ## I) ls)) = MAP SND ls -/
theorem MAP_SND_I {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] :
  ∀ (ls : List (α × γ)) (f : α → β), MAP Prod.snd (MAP (Prod.map f id) ls) = MAP Prod.snd ls := by
  simp [MAP,Function.comp_def,Prod.map]

/- HOL4: FST o SWAP = SND /\ SND o SWAP = FST -/
theorem FST_SWAP_SND {α β γ δ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] [Nonempty δ] :
  Prod.fst ∘ (SWAP : α × β → β × α) = Prod.snd ∧ Prod.snd ∘ (SWAP : γ × δ → δ × γ) = Prod.fst := by
  exact FST_SND_SWAP

/- HOL4: !s. renaming s ==> renaming (clean_tysubst s) -/
theorem renaming_clean_tysubst :
  ∀ (s : Subst), «renaming» s → «renaming» (clean_tysubst s) := by
  intro s h
  exact every_iff.mpr fun p hp => every_iff.mp h p (clean_tysubst_SUBSET s p hp)

/- HOL4: !s. renaming s ==> non_triv_renaming (clean_tysubst s) -/
theorem non_triv_renaming_clean_tysubst :
  ∀ (s : Subst), «renaming» s → non_triv_renaming (clean_tysubst s) := by
  exact fun s h => ⟨renaming_clean_tysubst s h,clean_tysubst_ineq s,clean_tysubst_ALL_DISTINCT_MAP_SND s⟩

/- HOL4: !s. non_triv_renaming s ⇒ clean_tysubst s = s -/
theorem non_triv_renaming_clean_tysubst_id :
  ∀ (s : Subst), non_triv_renaming s → clean_tysubst s = s := by
  rintro s ⟨h,g,d⟩
  apply clean_tysubst_id
  refine ⟨d,every_iff.mpr ?_,g⟩
  intro p hp
  obtain ⟨_,n,_,e⟩ := every_iff.mp h _ hp
  exact ⟨n,e⟩

/- HOL4: !s. renaming s ==> ?s'. non_triv_renaming s' /\ !ty. TYPE_SUBST s ty = TYPE_SUBST s' ty -/
theorem renaming_wlog_non_triv :
  ∀ (s : Subst), «renaming» s → (∃ (s' : Subst), non_triv_renaming s' ∧
    (∀ (ty : type), TYPE_SUBST s ty = TYPE_SUBST s' ty)) := by
  exact fun s h => ⟨_,non_triv_renaming_clean_tysubst s h,fun t => by rw [clean_tysubst_TYPE_SUBST_eq]⟩

/- HOL4: !l f. MAP SND (FILTER (λx. f (SND x)) l) = FILTER f (MAP SND l) -/
theorem MAP_SND_FILTER {α β : Type} [Nonempty α] [Nonempty β] :
  ∀ (l : List (α × β)) (f : β → Prop), MAP Prod.snd (FILTER (fun (x : α × β) => f (Prod.snd x)) l) = FILTER
    f (MAP Prod.snd l) := by
  intro l f
  induction l with
  | nil => rfl
  | cons p l ih => simp only [MAP,List.map_cons,FILTER] at *; split <;> simp_all

/- HOL4: !l s pfx sfx x m. ~MEM (Tyvar x) l /\ s = pfx ++ [(Tyvar m, Tyvar x)] ++ sfx
  /\ non_triv_renaming s
  /\ ALL_DISTINCT (MAP FST s)
  /\ NULL (list_inter (MAP FST s) (MAP SND s))
  ==> ~MEM (Tyvar m) (MAP (TYPE_SUBST s) (FILTER (λx. MEM x (MAP SND s)) l)) -/
theorem NOT_MEM_TYPE_SUBST_FILTER :
  ∀ (l : List type) (s pfx sfx : Subst) (x m : mlstring), ¬ MEM (Tyvar x) l ∧
    s = pfx ++ ([(Tyvar m, Tyvar x)] ++ sfx) ∧ non_triv_renaming s ∧ ALL_DISTINCT (MAP Prod.fst s) ∧
    NULL (misc.list_inter (MAP Prod.fst s) (MAP Prod.snd s)) →
    ¬ MEM (Tyvar m) (MAP (TYPE_SUBST s) (FILTER (fun (x : type) => MEM x (MAP Prod.snd s)) l)) := by
  rintro l s p q x m ⟨h,e,r,d,_⟩ g
  obtain ⟨t,ht,f⟩ := List.mem_map.mp g
  obtain ⟨ht,k⟩ := filter_mem_aux.mp ht
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp k
  obtain ⟨a,b,_,eb⟩ := every_iff.mp r.1 u hu
  rw [eb] at ht f
  have hm : (Tyvar m,Tyvar x) ∈ s := by simp [e]
  rw [TYPE_SUBST] at f
  have hb : Tyvar b ∈ MAP Prod.snd s := List.mem_map.mpr ⟨u,hu,eb⟩
  have hk := lookupHits s _ (Tyvar b) hb
  rw [f] at hk
  have eq := proj_unique _ d hk hm rfl
  cases eq
  exact h ht

/- HOL4: !s ty. non_triv_renaming s
  /\ NULL (list_inter (MAP FST s) (MAP SND s))
  /\ ALL_DISTINCT (MAP FST s)
  /\ EVERY (λx. ~MEM (Tyvar x) (MAP FST s)) (tyvars ty)
  ==> ?f. !ts. TYPE_SUBST (f ts) (TYPE_SUBST s ty) = TYPE_SUBST ts ty -/
theorem renaming_undo_eq :
  ∀ (s : Subst) (ty : type), non_triv_renaming s ∧ NULL (misc.list_inter (MAP Prod.fst s) (MAP Prod.snd s)) ∧
    ALL_DISTINCT (MAP Prod.fst s) ∧ EVERY (fun (x : mlstring) => ¬ MEM (Tyvar x) (MAP Prod.fst s)) (tyvars
    ty) → (∃ (f : Subst → Subst), ∀ (ts : Subst), TYPE_SUBST (f ts) (TYPE_SUBST s ty) = TYPE_SUBST ts ty) := by
  rintro s t ⟨r,_,d,h⟩
  let u := MAP Prod.swap s
  have inv : TYPE_SUBST u (TYPE_SUBST s t) = t := by
    rw [TYPE_SUBST_compose]
    have e := TYPE_SUBST_NIL t
    refine Eq.trans ?_ e
    apply (TYPE_SUBST_tyvars ..).mpr
    intro x hx
    rw [← TYPE_SUBST,← TYPE_SUBST]
    rw [← TYPE_SUBST_compose,TYPE_SUBST_NIL]
    have eu : MAP Prod.snd u = MAP Prod.fst s := by simp [u,MAP,Function.comp_def]
    by_cases k : Tyvar x ∈ MAP Prod.snd s
    · obtain ⟨b,eb,hb⟩ := TYPE_SUBST_MEM_MAP_SND s x k
      obtain ⟨a,_,ea,_⟩ := every_iff.mp r.1 _ hb
      simp only at ea
      rw [eb,ea]
      rw [ea] at hb
      rw [TYPE_SUBST_MEM' u a (Tyvar x) ⟨by rw [eu]; exact d,List.mem_map.mpr ⟨_,hb,rfl⟩⟩]
    · rw [TYPE_SUBST,REV_ASSOCD_NOT_MEM_drop _ _ k,TYPE_SUBST,REV_ASSOCD_NOT_MEM_drop]
      rw [eu]; exact every_iff.mp h x hx
  exact ⟨fun ts => MAP (Prod.map (TYPE_SUBST ts) id) u ++ ts,
    fun ts => by rw [← TYPE_SUBST_compose,inv]⟩

/- HOL4: !ty1 ty2 s. non_triv_renaming s
  /\ NULL (list_inter (MAP FST s) (MAP SND s))
  /\ ALL_DISTINCT (MAP FST s)
  /\ EVERY (λx. ~MEM (Tyvar x) (MAP FST s)) (tyvars ty1)
  /\ (TYPE_SUBST s ty1 # ty2) ==> (ty1 # ty2) -/
theorem orth_ty_renaming_instance2 :
  ∀ (ty1 ty2 : type) (s : Subst), non_triv_renaming s ∧
    NULL (misc.list_inter (MAP Prod.fst s) (MAP Prod.snd s)) ∧ ALL_DISTINCT (MAP Prod.fst s) ∧
    EVERY (fun (x : mlstring) => ¬ MEM (Tyvar x) (MAP Prod.fst s)) (tyvars ty1) ∧
    orth_ty (TYPE_SUBST s ty1) ty2 → orth_ty ty1 ty2 := by
  rintro t u s ⟨r,d,f,g,h⟩ ⟨v,⟨z,e⟩,k⟩
  obtain ⟨w,hw⟩ := renaming_undo_eq s t ⟨r,d,f,g⟩
  exact h ⟨v,⟨w z,e.trans (hw z).symm⟩,k⟩

/- HOL4: !ty chr. non_triv_renaming (SND (normalise_tyvars_rec ty chr)) -/
theorem non_triv_normalise_tyvars_rec :
  ∀ (ty : type) (chr : HOL.char), non_triv_renaming (Prod.snd (normalise_tyvars_rec ty chr)) := by
  intro t c; exact ⟨normalise_tyvars_rec_renames t c,normalise_tyvars_rec_ineq t c,
    normalise_tyvars_rec_subst_snd_distinct t c ()⟩

/- HOL4: !ty chr. let s = SND (normalise_tyvars_rec ty chr) in
  NULL (list_inter (MAP FST s) (MAP SND s)) -/
theorem normalise_tyvars_rec_disj_dom_img :
  ∀ (ty : type) (chr : HOL.char), let s := Prod.snd (normalise_tyvars_rec ty chr); NULL (misc.list_inter
    (MAP Prod.fst s) (MAP Prod.snd s)) := by
  intro t c
  apply null_inter_iff.mpr
  intro x hx hy
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
  obtain ⟨a,e,g⟩ := every_iff.mp (normalise_tyvars_rec_ineq2 t c) p hp
  obtain ⟨b,hb,f⟩ := List.mem_map.mp (normalise_tyvars_rec_domain_imp.1 t c _ hy)
  rw [← e] at f
  cases f
  exact Nat.not_lt_of_le (maxVar hb) g

/- HOL4: !ty chr. EVERY (λx. ¬MEM (Tyvar x) (MAP FST (SND (normalise_tyvars_rec ty chr)))) (tyvars ty) -/
theorem normalise_tyvars_rec_subst_dist_fst :
  ∀ (ty : type) (chr : HOL.char), EVERY (fun (x : mlstring) => ¬ MEM (Tyvar x) (MAP Prod.fst (Prod.snd
    (normalise_tyvars_rec ty chr)))) (tyvars ty) := by
  intro t c
  exact every_iff.mpr fun x hx h => null_inter_iff.mp (normalise_tyvars_rec_disj_dom_img t c) _ h
    (normalise_tyvars_rec_domain_imp.2 t c _ (List.mem_map.mpr ⟨_,hx,rfl⟩))

/- HOL4: !ty1 ty2 chr1 chr2. (ty1 # ty2)
  = ((FST (normalise_tyvars_rec ty1 chr1)) # (FST (normalise_tyvars_rec ty2 chr2))) -/
theorem orth_ty_normalise :
  ∀ (ty1 ty2 : type) (chr1 chr2 : HOL.char), orth_ty ty1 ty2 ↔
    orth_ty (Prod.fst (normalise_tyvars_rec ty1 chr1)) (Prod.fst (normalise_tyvars_rec ty2 chr2)) := by
  intro t u c d
  constructor
  · rintro h ⟨v,⟨s,e⟩,⟨r,f⟩⟩
    rw [normalise_tyvars_rec_FST_SND,TYPE_SUBST_compose] at e f
    exact h ⟨v,⟨_,e⟩,⟨_,f⟩⟩
  · intro h
    rw [normalise_tyvars_rec_FST_SND,normalise_tyvars_rec_FST_SND] at h
    have p := orth_ty_renaming_instance2 t _ _ ⟨non_triv_normalise_tyvars_rec t c,normalise_tyvars_rec_disj_dom_img t c,
      normalise_tyvars_rec_distinct_fst t c,normalise_tyvars_rec_subst_dist_fst t c,h⟩
    unfold orth_ty at *
    have q := orth_ty_renaming_instance2 u t _ ⟨non_triv_normalise_tyvars_rec u d,normalise_tyvars_rec_disj_dom_img u d,
      normalise_tyvars_rec_distinct_fst u d,normalise_tyvars_rec_subst_dist_fst u d,by unfold orth_ty; simpa [and_comm] using p⟩
    unfold orth_ty at q; simpa [and_comm] using q

/- HOL4: !l1 l2 f. LENGTH l1 = LENGTH l2
  /\ (!e1 e2. MEM (e1,e2) (ZIP (l1,l2)) ==> f e1 = f e2)
  ==> MAP f l1 = MAP f l2 -/
theorem MEM_ZIP_EQTUP_MAP {α β : Type} [Nonempty α] [Nonempty β] :
  ∀ (l1 l2 : List α) (f : α → β), LENGTH l1 = LENGTH l2 ∧
    (∀ (e1 e2 : α), MEM (e1, e2) (ZIP (l1, l2)) → f e1 = f e2) → MAP f l1 = MAP f l2 := by
  intro l
  induction l with
  | nil => intro r; cases r <;> simp [LENGTH,MAP]
  | cons a l ih =>
    intro r f
    cases r with
    | nil => simp [LENGTH]
    | cons b r =>
      simp only [LENGTH,List.length_cons,Nat.succ.injEq,ZIP,MAP,List.map_cons]
      rintro ⟨h,g⟩
      rw [g a b (.head _)]
      exact congrArg (List.cons _) (ih r f ⟨h,fun x y m => g _ _ (.tail _ m)⟩)

/- HOL4: !s. EVERY (λ(y,x). (?a. Tyvar a = x /\ x <> y)) s /\ ALL_DISTINCT (MAP SND s)
  ==> (TYPE_SUBST s = (TYPE_SUBST s o TYPE_SUBST s))
  = NULL (list_inter (MAP SND s) (FLAT (MAP ((MAP Tyvar) o tyvars o FST) s))) -/
theorem TYPE_SUBST_idempotent :
  ∀ (s : Subst), EVERY ((fun (y, x) => ∃ (a : mlstring), Tyvar a = x ∧ x ≠ y) : type × type → Prop) s ∧
    ALL_DISTINCT (MAP Prod.snd s) → (TYPE_SUBST s = TYPE_SUBST s ∘ TYPE_SUBST s ↔
    NULL (misc.list_inter (MAP Prod.snd s) (FLAT (MAP (MAP Tyvar ∘ tyvars ∘ Prod.fst) s)))) := by
  rintro s ⟨g,d⟩
  rw [null_inter_iff]
  have key (x : mlstring) : TYPE_SUBST s (Tyvar x) = Tyvar x ↔ Tyvar x ∉ MAP Prod.snd s := by
    constructor
    · intro e m
      obtain ⟨⟨b,a⟩,p,rfl'⟩ := List.mem_map.mp m
      change a = Tyvar x at rfl'
      subst a
      obtain ⟨_,_,ne⟩ := every_iff.mp g _ p
      exact ne (e.symm.trans (TYPE_SUBST_MEM _ _ _ ⟨g,d,p⟩))
    · exact fun m => TYPE_SUBST_NOT_MEM _ _ ⟨g,d,fun ⟨_,p⟩ => m (List.mem_map_of_mem p)⟩
  constructor
  · intro eq a h m
    obtain ⟨⟨b,u⟩,p,k⟩ := List.mem_map.mp h
    obtain ⟨x,rfl,_⟩ := every_iff.mp g _ p
    subst a
    obtain ⟨⟨v,w⟩,q,t⟩ := flatMem.mp m
    have z := congrFun eq w
    simp only [Function.comp_apply,TYPE_SUBST_MEM _ _ _ ⟨g,d,q⟩] at z
    apply (key x).mp ((TYPE_SUBST_eq_id _ _).mp z.symm x (by simpa [MAP,Function.comp_def] using t))
    exact List.mem_map_of_mem p
  · intro h
    funext t
    change TYPE_SUBST s t = TYPE_SUBST s (TYPE_SUBST s t)
    apply Eq.symm
    rw [TYPE_SUBST_eq_id]
    intro x m
    rw [key]
    intro p
    obtain ⟨y,q,k⟩ := (congrFun (tyvars_TYPE_SUBST t s) x).mp m
    rw [← TYPE_SUBST] at k
    by_cases b : Tyvar y ∈ MAP Prod.snd s
    · obtain ⟨⟨v,w⟩,r,j⟩ := List.mem_map.mp b
      change w = Tyvar y at j
      subst w
      rw [TYPE_SUBST_MEM _ _ _ ⟨g,d,r⟩] at k
      exact h _ p (flatMem.mpr ⟨_,r,List.mem_map_of_mem k⟩)
    · rw [(key y).mpr b] at k
      simp [tyvars,MEM] at k
      exact b (k ▸ p)

/- HOL4: !tys a b. ~NULL (MAP tyvars tys) ==>
  (?n. MEM a n /\ MEM n (MAP tyvars tys)) = MEM a (tyvars (Tyapp b tys)) -/
theorem MEM_tyvars_Tyapp :
  ∀ (tys : List type) (a b : mlstring), ¬ NULL (MAP tyvars tys) → ((∃ (n : List mlstring), MEM a n ∧
    MEM n (MAP tyvars tys)) ↔ MEM a (tyvars (Tyapp b tys))) := by
  simp [MAP,MEM,Aux.mem_app]; grind

/- HOL4: !ty1 ty2. equal_upto [] ty1 ty2 ==> ty1 = ty2 -/
end overloading_holSyntaxExtra

namespace Aux.M14PartA
open HOL mlstring holSyntaxLib overloading_holSyntax overloading_holSyntaxExtra

theorem upMap {l r : Subst} {f : type → type} (app : ∀ n xs, f (Tyapp n xs) = Tyapp n (xs.map f))
    (p : ∀ x y, (x,y) ∈ l → equal_upto r (f x) (f y))
    (q : ∀ x y, (x,y) ∈ l → equal_upto r (f y) (f x))
    {x y : type} (h : equal_upto l x y) : equal_upto r (f x) (f y) := by
  induction h using equal_upto.rec (motive_2 := fun xs ys _ => equal_upto_list r (xs.map f) (ys.map f)) with
  | refl => exact .refl
  | lr h => exact p _ _ h
  | rl h => exact q _ _ h
  | app _ i => rw [app,app]; exact .app i
  | nil => exact .nil
  | cons _ _ i j => exact .cons i j

theorem upZip (l : Subst) (xs ys : List type) (h : xs.length = ys.length)
    (p : ∀ a b, (a,b) ∈ ZIP (xs,ys) → equal_upto l a b) : equal_upto_list l xs ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all; exact .nil
  | cons x xs i =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      rw [ZIP] at p
      exact .cons (p x y (.head _)) (i ys (Nat.succ.inj h) fun a b g => p a b (.tail _ g))

theorem relPair {l : Subst} {p : type → type → Prop} {f : type → type} :
    LIST_REL p (l.map (f ∘ Prod.fst)) (l.map (f ∘ Prod.snd)) ↔
      ∀ a b, (a,b) ∈ l → p (f a) (f b) := by
  induction l with
  | nil => simp [LIST_REL]
  | cons x l i => rcases x with ⟨a,b⟩; simp only [List.map_cons,LIST_REL,i,Function.comp_apply,List.mem_cons,Prod.mk.injEq]; grind

end Aux.M14PartA

namespace overloading_holSyntaxExtra
open HOL mlstring holSyntaxLib overloading_holSyntax _root_.Aux.M14PartA

theorem equal_upto_nil :
  ∀ (ty1 ty2 : type), equal_upto [] ty1 ty2 → ty1 = ty2 := by
  intro x y h
  induction h using equal_upto.rec (motive_2 := fun xs ys _ => xs = ys) with
  | refl | nil => rfl
  | lr h | rl h => contradiction
  | app _ i => rw [i]
  | cons _ _ i j => rw [i,j]

/- HOL4: !a l. equal_upto ((a,a)::l) = equal_upto l -/
theorem equal_upto_eq :
  ∀ (a : type) (l : Subst), equal_upto ((a, a) :: l) = equal_upto l := by
  intro a l
  funext x y
  apply propext
  constructor <;> intro h <;> refine upMap (f := id) (by simp) ?_ ?_ h
  · intro x y p; rcases List.mem_cons.mp p with e|e
    · cases e; exact .refl
    · exact .lr e
  · intro x y p; rcases List.mem_cons.mp p with e|e
    · cases e; exact .refl
    · exact .rl e
  · exact fun _ _ p => .lr (.tail _ p)
  · exact fun _ _ p => .rl (.tail _ p)

/- HOL4: !a atys btys l ty1 ty2. equal_upto ((Tyapp a atys,Tyapp a btys)::l) ty1 ty2
     /\ LENGTH atys = LENGTH btys
     ==> equal_upto (ZIP (atys,btys) ⧺ l) ty1 ty2 -/
theorem equal_upto_zip :
  ∀ (a : mlstring) (atys btys : List type) (l : Subst) (ty1 ty2 : type), equal_upto ((Tyapp a atys,
    Tyapp a btys) :: l) ty1 ty2 ∧ LENGTH atys = LENGTH btys → equal_upto (ZIP (atys, btys) ++ l) ty1 ty2 := by
  rintro a xs ys l t u ⟨h,e⟩
  refine upMap (f := id) (by simp) ?_ ?_ h
  · intro x y p; rcases List.mem_cons.mp p with g|g
    · cases g; exact .app (upZip _ _ _ e fun _ _ k => .lr (List.mem_append_left _ k))
    · exact .lr (List.mem_append_right _ g)
  · intro x y p; rcases List.mem_cons.mp p with g|g
    · cases g
      have aux (xs ys : List type) (e : LENGTH xs = LENGTH ys) :
          ∀ x y, (x,y) ∈ ZIP (ys,xs) → (y,x) ∈ ZIP (xs,ys) := by
        clear e
        induction xs generalizing ys with
        | nil => cases ys <;> simp [LENGTH,ZIP]
        | cons a l i =>
          cases ys with
          | nil => simp [ZIP]
          | cons b r =>
            specialize i r
            simp only [ZIP,List.mem_cons,Prod.mk.injEq]
            grind
      exact .app (upZip _ _ _ e.symm fun _ _ k => .rl (List.mem_append_left _ (aux _ _ e _ _ k)))
    · exact .rl (List.mem_append_right _ g)

/- HOL4: !a b l ty1 ty2. equal_upto ((a,b)::l) ty1 ty2
     ==> equal_upto ((b,a)::l) ty1 ty2 -/
theorem equal_upto_swap :
  ∀ (a b : type) (l : Subst) (ty1 ty2 : type), equal_upto ((a, b) :: l) ty1 ty2 → equal_upto ((b, a) :: l) ty1 ty2 := by
  intro a b l x y h
  refine upMap (f := id) (by simp) ?_ ?_ h
  · intro x y p; rcases List.mem_cons.mp p with g|g
    · cases g; exact .rl (.head _)
    · exact .lr (.tail _ g)
  · intro x y p; rcases List.mem_cons.mp p with g|g
    · cases g; exact .lr (.head _)
    · exact .rl (.tail _ g)

/- HOL4: !x p s a. subtype_at x p = SOME a
  ==> subtype_at (TYPE_SUBST s x) p = SOME (TYPE_SUBST s a) -/
end overloading_holSyntaxExtra

namespace Aux.M14PartA
open HOL mlstring holSyntaxLib overloading_holSyntax overloading_holSyntaxExtra

theorem at_append (x : type) (p q : Path) :
    subtype_at x (p ++ q) = (subtype_at x p).bind (fun y => subtype_at y q) := by
  induction p generalizing x with
  | nil => simp [subtype_at]
  | cons i p ih =>
    cases i
    cases x <;> simp [subtype_at] <;> split <;> simp [ih]

theorem el_mem {α : Type} [Nonempty α] {l : List α} {n : Nat} (h : n < l.length) : EL n l ∈ l := by
  induction n generalizing l with
  | zero => cases l <;> simp_all [EL,HD]
  | succ n ih =>
    cases l with
    | nil => simp at h
    | cons a l => exact List.mem_cons_of_mem _ (ih (l := l) (by simpa using h))

theorem el_witness {α : Type} [Nonempty α] {l : List α} {x : α} (h : x ∈ l) :
    ∃ n, n < l.length ∧ x = EL n l := by
  induction h with
  | head => exact ⟨0,by simp, rfl⟩
  | tail a _ ih =>
    obtain ⟨n,hn,rfl⟩ := ih
    exact ⟨n+1,by simpa using hn,rfl⟩

theorem at_sub {x y : type} {p : Path} (h : subtype_at x p = some y) : subtype y x := by
  induction p generalizing x with
  | nil => simp [subtype_at] at h; cases h; exact .refl _
  | cons i p ih =>
    cases i
    cases x <;> simp only [subtype_at] at h
    · contradiction
    split at h
    · next g => exact (subtype_Tyapp ..).mpr (.inr ⟨_,ih h,el_mem g.2⟩)
    · contradiction

theorem sub_at {x y : type} (h : subtype x y) : ∃ p, subtype_at y p = some x := by
  induction h with
  | refl => exact ⟨[],by simp [subtype_at]⟩
  | step _ _ _ m _ ih =>
    obtain ⟨p,hp⟩ := ih
    cases m with
    | @rule _ name g =>
      obtain ⟨n,hn,rfl⟩ := el_witness g
      exact ⟨p ++ [(name,n)],by rw [at_append,hp]; simp [subtype_at,hn]⟩

end Aux.M14PartA

namespace overloading_holSyntaxExtra
open HOL mlstring holSyntaxLib overloading_holSyntax _root_.Aux.M14PartA

theorem subtype_at_TYPE_SUBST :
  ∀ (x : type) (p : Path) (s : Subst) (a : type), subtype_at x p = some a →
    subtype_at (TYPE_SUBST s x) p = some (TYPE_SUBST s a) := by
  intro x p s a h
  induction p generalizing x with
  | nil => simp [subtype_at] at *; subst_vars; rfl
  | cons i p ih =>
    cases i
    cases x <;> simp only [subtype_at] at h
    · contradiction
    split at h
    · next g =>
        rw [TYPE_SUBST,subtype_at,if_pos (by simpa [MAP] using g),← TYPE_SUBST_EL _ _ _ g.2]
        exact ih _ h
    · contradiction

/- HOL4: !x y. (x = y) = (!p. subtype_at x p = subtype_at y p) -/
theorem subtype_at_eq :
  ∀ (x y : type), x = y ↔ (∀ (p : Path), subtype_at x p = subtype_at y p) := by
  intro x y
  exact ⟨by rintro rfl p; rfl,fun h => Option.some.inj (by simpa [subtype_at] using h [])⟩

/- HOL4: !p a. IS_SOME (subtype_at (Tyvar a) p) = NULL p -/
theorem subtype_at_Tyvar :
  ∀ (p : Path) (a : mlstring), IS_SOME (subtype_at (Tyvar a) p) ↔ NULL p := by
  intro p a; cases p <;> simp [subtype_at, NULL, IS_SOME]

/- HOL4: !x p q. IS_SOME (subtype_at x (p ++ q)) ==> IS_SOME (subtype_at x p) -/
theorem subtype_at_IS_SOME_parent :
  ∀ (x : type) (p q : Path), IS_SOME (subtype_at x (p ++ q)) → IS_SOME (subtype_at x p) := by
  intro x p q
  rw [at_append]
  cases subtype_at x p <;> simp [IS_SOME]

/- HOL4: !x p q. IS_NONE (subtype_at x p) ==> IS_NONE (subtype_at x (p ++ q)) -/
theorem subtype_at_NONE_child :
  ∀ (x : type) (p q : Path), IS_NONE (subtype_at x p) → IS_NONE (subtype_at x (p ++ q)) := by
  intro x p q
  rw [at_append]
  cases subtype_at x p <;> simp [IS_NONE]

/- HOL4: !ty1 p q ty2. subtype_at ty1 p = SOME ty2 ==> subtype_at ty1 (p++q) = subtype_at ty2 q -/
theorem subtype_at_decomp_path :
  ∀ (ty1 : type) (p q : Path) (ty2 : type), subtype_at ty1 p = some ty2 →
    subtype_at ty1 (p ++ q) = subtype_at ty2 q := by
  intro x p q y h; rw [at_append,h]; rfl

/- HOL4: !x p q a. subtype_at x (p ++ q) = SOME (Tyvar a) /\ q <> []
  ==> ?m l. subtype_at x p = SOME (Tyapp m l) -/
theorem subtype_at_parent :
  ∀ (x : type) (p q : Path) (a : mlstring), subtype_at x (p ++ q) = some (Tyvar a) ∧
    q ≠ [] → (∃ (m : mlstring) (l : List type), subtype_at x p = some (Tyapp m l)) := by
  rintro x p q a ⟨h,g⟩
  rw [at_append] at h
  cases e : subtype_at x p with
  | none => simp [e] at h
  | some y => cases y <;> cases q <;> simp_all [subtype_at]

/- HOL4: !x y. (subtype_at x p = subtype_at y q) = (!r. subtype_at x (p++r) = subtype_at y (q++r)) -/
theorem subtype_at_eq'' (p q : Path) :
  ∀ (x y : type), subtype_at x p = subtype_at y q ↔ (∀ (r : Path), subtype_at x (p ++ r) = subtype_at y (q ++ r)) := by
  intro x y
  constructor
  · intro h r; rw [at_append,at_append,h]
  · intro h; simpa using h []

/- HOL4: !t t' p q r. subtype_at t p = subtype_at t' q
  ==> subtype_at t (p++r) = subtype_at t' (q++r) -/
theorem subtype_at_eqs_imp :
  ∀ (t t' : type) (p q r : Path), subtype_at t p = subtype_at t' q →
    subtype_at t (p ++ r) = subtype_at t' (q ++ r) := by
  exact fun x y p q r h => (subtype_at_eq'' p q x y).mp h r

/- HOL4: !x p y p' z. subtype_at x p = SOME y /\  subtype_at y p' = SOME z
  ==> subtype_at x (p++p') = SOME z -/
theorem subtype_at_trans :
  ∀ (x : type) (p : Path) (y : type) (p' : Path) (z : type), subtype_at x p = some y ∧
    subtype_at y p' = some z → subtype_at x (p ++ p') = some z := by
  rintro x p y q z ⟨h,g⟩; rw [subtype_at_decomp_path _ _ _ _ h,g]

/- HOL4: !x p a. subtype_at x p = SOME (Tyvar a) ==> MEM a (tyvars x) -/
theorem subtype_at_tyvars' :
  ∀ (x : type) (p : Path) (a : mlstring), subtype_at x p = some (Tyvar a) → MEM a (tyvars x) := by
  intro x p a h
  exact (subtype_tyvars ..).mpr (at_sub h)

/- HOL4: !x a. (?p. subtype_at x p = SOME (Tyvar a)) = MEM a (tyvars x) -/
theorem subtype_at_tyvars :
  ∀ (x : type) (a : mlstring), (∃ (p : Path), subtype_at x p = some (Tyvar a)) ↔ MEM a (tyvars x) := by
  intro x a
  constructor
  · rintro ⟨p,h⟩; exact subtype_at_tyvars' _ _ _ h
  · intro h; exact sub_at ((subtype_tyvars ..).mp h)

/- HOL4: !t s a m l. MEM a (tyvars t)
    /\ TYPE_SUBST s (Tyvar a) = Tyapp m l /\ 0 < LENGTH l
    ==> type_size' t < type_size' (TYPE_SUBST s t) -/
theorem type_size_TYPE_SUBST_LESS :
  ∀ (t : type) (s : Subst) (a m : mlstring) (l : List type), MEM a (tyvars t) ∧
    TYPE_SUBST s (Tyvar a) = Tyapp m l ∧ 0 < LENGTH l → type_size' t < type_size' (TYPE_SUBST s t) := by
  rintro t s a m l ⟨h,e,k⟩
  induction t using tyInd with
  | var b =>
    simp [tyvars,MEM] at h
    subst b
    cases l with
    | nil => simp [LENGTH] at k
    | cons => simp [e,type_size',type1_size']; omega
  | app n ts ih =>
    obtain ⟨v,p,q⟩ := Aux.mem_app.mp h
    have f := ih v p q
    obtain ⟨r,u,rfl⟩ := List.append_of_mem p
    have aux (ls : List type) : type1_size' ls ≤ type1_size' (ls.map (TYPE_SUBST s)) := by
      simpa only [MAP,TYPE_SUBST,type_size',Nat.add_le_add_iff_left] using type_size_TYPE_SUBST (Tyapp n ls) s
    have := aux r
    have := aux u
    simp only [TYPE_SUBST,MAP,List.map_append,List.map_cons,type_size',type1_size'_append,type1_size']
    omega

/- HOL4: !e l m. MEM e l ==> ?n. subtype_at (Tyapp m l) [n] = SOME e -/
theorem subtype_at_MEM :
  ∀ (e : type) (l : List type) (m : mlstring), MEM e l →
    (∃ (n : mlstring × Nat), subtype_at (Tyapp m l) [n] = some e) := by
  intro e l m h
  obtain ⟨n,hn,rfl⟩ := el_witness h
  exact ⟨(m,n),by simp [subtype_at,hn]⟩

/- HOL4: !p a. (subtype_at (Tyvar a) p = NONE) = ~NULL p -/
theorem subtype_at_Tyvar_neg :
  ∀ (p : Path) (a : mlstring), subtype_at (Tyvar a) p = none ↔ ¬ NULL p := by
  intro p a; cases p <;> simp [subtype_at,NULL]

/- HOL4: !p a. ~NULL p ==> (subtype_at (Tyapp a []) p = NONE) -/
theorem subtype_at_Tyapp :
  ∀ (p : Path) (a : mlstring), ¬ NULL p → subtype_at (Tyapp a []) p = none := by
  intro p a; cases p <;> simp [subtype_at,NULL]

/- HOL4: !x p q. IS_SOME (subtype_at x p) ==> subtype_at (THE (subtype_at x p)) q = subtype_at x (p++q) -/
theorem subtype_at_THE_subtype_at :
  ∀ (x : type) (p q : Path), IS_SOME (subtype_at x p) →
    subtype_at (THE (subtype_at x p)) q = subtype_at x (p ++ q) := by
  intro x p q h
  rw [at_append]
  cases e : subtype_at x p <;> simp_all [IS_SOME,THE]

/- HOL4: !ty1 p ty2. subtype_at ty1 p = SOME ty2 ==> type_size ty1 >= type_size ty2 -/
theorem subtype_at_type_size :
  ∀ (ty1 : type) (p : Path) (ty2 : type), subtype_at ty1 p = some ty2 →
    overloading_holSyntax.type_size ty1 ≥ overloading_holSyntax.type_size ty2 := by
  exact fun x p y h => subtype_type_size _ _ (at_sub h)

/- HOL4: !ty p. NULL p = (subtype_at ty p = SOME ty) -/
theorem subtype_at_cyclic :
  ∀ (ty : type) (p : Path), NULL p ↔ subtype_at ty p = some ty := by
  intro x p
  cases p with
  | nil => simp [NULL,subtype_at]
  | cons i p =>
    simp only [NULL,false_iff]
    intro h
    cases i
    cases x with
    | Tyvar => simp [subtype_at] at h
    | Tyapp n l =>
      rw [subtype_at] at h
      split at h
      · next g => exact Nat.not_lt_of_ge (subtype_at_type_size _ _ _ h) (child_lt n (el_mem g.2))
      · contradiction

/- HOL4: !x a. x subtype (Tyvar a) <=> subtype_at (Tyvar a) [] = SOME x -/
theorem subtype_subtype_at_Tyvar :
  ∀ (x : type) (a : mlstring), subtype x (Tyvar a) ↔ subtype_at (Tyvar a) [] = some x := by
  simp [subtype_Tyvar,subtype_at,eq_comm]

/- HOL4: !l x m. subtype1 x (Tyapp m l) <=> ?n. subtype_at (Tyapp m l) [(m,n)] = SOME x -/
theorem subtype1_subtype_at :
  ∀ (l : List type) (x : type) (m : mlstring), subtype1 x (Tyapp m l) ↔
    (∃ (n : Nat), subtype_at (Tyapp m l) [(m, n)] = some x) := by
  intro l x m
  constructor
  · intro h
    cases h with
    | rule g =>
      obtain ⟨n,hn,rfl⟩ := el_witness g
      exact ⟨n,by simp [subtype_at,hn]⟩
  · rintro ⟨n,h⟩
    rw [subtype_at] at h
    split at h
    · next g =>
      rw [subtype_at] at h
      cases h; exact .rule (el_mem g.2)
    · contradiction

/- HOL4: !x y. x subtype y <=> ?p. subtype_at y p = SOME x -/
theorem subtype_subtype_at :
  ∀ (x y : type), subtype x y ↔ (∃ (p : Path), subtype_at y p = some x) := by
  exact fun _ _ => ⟨sub_at,fun ⟨_,h⟩ => at_sub h⟩

/- HOL4: !aa p x. subtype_at (TYPE_SUBST ρ aa) p = SOME x
  /\ (∀q a. q ≼ p ⇒ subtype_at aa q ≠ SOME (Tyvar a))
  ==> IS_SOME (subtype_at aa p) -/
end overloading_holSyntaxExtra

namespace Aux.M14PartA
open HOL mlstring holSyntaxLib overloading_holSyntax overloading_holSyntaxExtra

theorem atSub {x y : type} {p : Path} (s : Subst) (h : subtype_at x p = some y) :
    subtype_at (TYPE_SUBST s x) p = some (TYPE_SUBST s y) := by
  induction p generalizing x with
  | nil => simpa [subtype_at] using congrArg (Option.map (TYPE_SUBST s)) h
  | cons a p i =>
    rcases a with ⟨n,k⟩
    cases x with
    | Tyvar => simp [subtype_at] at h
    | Tyapp m l =>
      rw [subtype_at] at h
      split at h
      · next e =>
        obtain ⟨rfl,hk⟩ := e
        rw [TYPE_SUBST,subtype_at,if_pos (by simp [MAP,hk]),← TYPE_SUBST_EL l s k hk]
        exact i h
      · contradiction

theorem zipAt {xs ys : List type} {x y : type} (h : (x,y) ∈ ZIP (xs,ys)) :
    ∃ k, k < xs.length ∧ k < ys.length ∧ EL k xs = x ∧ EL k ys = y := by
  induction xs generalizing ys with
  | nil => simp [ZIP] at h
  | cons a xs i =>
    cases ys with
    | nil => simp [ZIP] at h
    | cons b ys =>
      rw [ZIP] at h
      rcases List.mem_cons.mp h with e|e
      · cases e; exact ⟨0,by simp,by simp,rfl,rfl⟩
      · obtain ⟨k,hk,hg,h1,h2⟩ := i e
        exact ⟨k+1,Nat.succ_lt_succ hk,Nat.succ_lt_succ hg,h1,h2⟩

theorem pathAppend {t u : type} {p : Path} (q : Path) (h : subtype_at t p = some u) :
    subtype_at t (p ++ q) = subtype_at u q := by
  induction p generalizing t with
  | nil => simp [subtype_at] at h; subst u; rfl
  | cons a p i =>
    rcases a with ⟨n,k⟩
    cases t with
    | Tyvar => simp [subtype_at] at h
    | Tyapp m l =>
      rw [subtype_at] at h
      split at h
      · next e => rw [List.cons_append,subtype_at,if_pos e]; exact i h
      · contradiction

end Aux.M14PartA

namespace overloading_holSyntaxExtra
open HOL mlstring holSyntaxLib overloading_holSyntax _root_.Aux.M14PartA

theorem subtype_TYPE_SUBST_Tyvar (ρ : Subst) :
  ∀ (aa : type) (p : Path) (x : type), subtype_at (TYPE_SUBST ρ aa) p = some x ∧
    (∀ (q : Path) (a : mlstring), isPREFIX q p → subtype_at aa q ≠ some (Tyvar a)) → IS_SOME (subtype_at aa p) := by
  intro t p x
  induction p generalizing t with
  | nil => simp [subtype_at,IS_SOME]
  | cons a p i =>
    rcases a with ⟨n,k⟩
    rintro ⟨h,g⟩
    cases t with
    | Tyvar b => exact False.elim (g [] b trivial (by rw [subtype_at]))
    | Tyapp m l =>
      simp only [TYPE_SUBST,subtype_at,MAP,List.length_map] at h
      split at h
      · next e =>
        rw [subtype_at,if_pos e]
        rw [← MAP,← TYPE_SUBST_EL l ρ k e.2] at h
        refine i _ ⟨h,?_⟩
        intro q a hq
        have f := g ((n,k)::q) a (by simp [isPREFIX,hq])
        rwa [subtype_at,if_pos e] at f
      · contradiction

/- HOL4: (!x p q a y. subtype_at x p = SOME (Tyvar a)
  /\ subtype_at x (p++q) = SOME y ==> NULL q)
  /\ (!x p q a y. subtype_at x p = SOME (Tyapp a [])
  /\ subtype_at x (p++q) = SOME y ==> NULL q) -/
theorem subtype_at_leaf_imp :
  (∀ (x : type) (p q : Path) (a : mlstring) (y : type), subtype_at x p = some (Tyvar a) ∧
    subtype_at x (p ++ q) = some y → NULL q) ∧ (∀ (x : type) (p q : Path) (a : mlstring) (y : type),
    subtype_at x p = some (Tyapp a []) ∧ subtype_at x (p ++ q) = some y → NULL q) := by
  constructor <;> rintro x p q a y ⟨h,g⟩ <;> rw [subtype_at_decomp_path _ _ _ _ h] at g <;> cases q <;> simp_all [NULL,subtype_at]

/- HOL4: !x p. is_subtype_leaf x p = !q. IS_SOME (subtype_at x (p++q)) = NULL q -/
theorem is_subtype_leaf_def' :
  ∀ (x : type) (p : Path), is_subtype_leaf x p ↔ (∀ (q : Path), IS_SOME (subtype_at x (p ++ q)) ↔ NULL q) := by
  intro x p
  unfold is_subtype_leaf
  have h (o : Option type) : IS_NONE o ↔ ¬ IS_SOME o := by cases o <;> simp [IS_NONE,IS_SOME]
  simp only [h,null_nil]
  constructor
  · rintro ⟨a,b⟩ q; specialize b q; grind
  · intro g
    exact ⟨by simpa using (g []).mpr rfl, fun q => by rw [g]⟩

/- HOL4: !x p. is_subtype_leaf x p ==> IS_SOME (subtype_at x p) -/
theorem is_subtype_leaf_IS_SOME_subtype :
  ∀ (x : type) (p : Path), is_subtype_leaf x p → IS_SOME (subtype_at x p) := by
  exact fun _ _ h => h.1

/- HOL4: !p m l. is_subtype_leaf (Tyapp m l) p ==> (NULL l = NULL p) -/
theorem is_subtype_leaf_Tyapp :
  ∀ (p : Path) (m : mlstring) (l : List type), is_subtype_leaf (Tyapp m l) p → (NULL l ↔ NULL p) := by
  intro p m l h
  cases p with
  | nil =>
    cases l with
    | nil => simp [NULL]
    | cons a l =>
      have := (is_subtype_leaf_def' ..).mp h [(m,0)]
      simp [subtype_at,NULL,IS_SOME] at this
  | cons i p =>
    cases l
    · have := h.1; simp [subtype_at,IS_SOME] at this
    · simp [NULL]

/- HOL4: !p a. is_subtype_leaf (Tyvar a) p = NULL p -/
theorem is_subtype_leaf_Tyvar :
  ∀ (p : Path) (a : mlstring), is_subtype_leaf (Tyvar a) p ↔ NULL p := by
  intro p a
  rw [is_subtype_leaf_def']
  cases p <;> simp [subtype_at_Tyvar,NULL]
  exact ⟨[],trivial⟩

/- HOL4: !t p. is_subtype_leaf t p = (?a. subtype_at t p = SOME (Tyvar a) \/ subtype_at t p = SOME (Tyapp a [])) -/
theorem is_subtype_leaf_eq :
  ∀ (t : type) (p : Path), is_subtype_leaf t p ↔ (∃ (a : mlstring), subtype_at t p = some (Tyvar a) ∨
    subtype_at t p = some (Tyapp a [])) := by
  intro t p
  rw [is_subtype_leaf_def']
  simp only [at_append]
  cases subtype_at t p with
  | none => simp [IS_SOME]; exact ⟨[],by simp [NULL]⟩
  | some u =>
    cases u with
    | Tyvar a => simp [subtype_at_Tyvar]
    | Tyapp m l =>
      cases l with
      | nil => simp; intro q; cases q <;> simp [subtype_at,NULL,IS_SOME]
      | cons a l =>
        simp; exact ⟨[(m,0)],by simp [subtype_at,IS_SOME,NULL]⟩

/- HOL4: !t. ?p. is_subtype_leaf t p -/
theorem is_subtype_leaf_all_types :
  ∀ (t : type), ∃ (p : Path), is_subtype_leaf t p := by
  intro t
  induction t using tyInd with
  | var a => exact ⟨[],by simp [is_subtype_leaf_Tyvar,NULL]⟩
  | app m l ih =>
    cases l with
    | nil => exact ⟨[],(is_subtype_leaf_eq ..).mpr ⟨m,.inr (by simp [subtype_at])⟩⟩
    | cons a l =>
      obtain ⟨p,h⟩ := ih a (by simp)
      exact ⟨(m,0)::p,by simpa [is_subtype_leaf_eq,subtype_at,EL,HD] using h⟩

/- HOL4: !x p. ?q r. (p = q ++ r \/ q = p ++ r) ==> is_subtype_leaf x q -/
theorem subtype_leaf_above_or_below :
  ∀ (x : type) (p : Path), ∃ (q r : Path), p = q ++ r ∨ q = p ++ r → is_subtype_leaf x q := by
  intro t p
  obtain ⟨q,h⟩ := is_subtype_leaf_all_types t
  exact ⟨q,[],fun _ => h⟩

/- HOL4: !x y p q. (!p. is_subtype_leaf x p \/ is_subtype_leaf y p ==> subtype_at x p = subtype_at y p)
  /\ subtype_at x p = NONE /\ IS_SOME (subtype_at y (p ++ q)) ==> (NONE = subtype_at y p) -/
theorem subtype_has_leaf' :
  ∀ (x y : type) (p q : Path), (∀ (p : Path), is_subtype_leaf x p ∨ is_subtype_leaf y p →
    subtype_at x p = subtype_at y p) ∧ subtype_at x p = none ∧
    IS_SOME (subtype_at y (p ++ q)) → none = subtype_at y p := by
  rintro x y p q ⟨e,h,g⟩
  have k := subtype_at_IS_SOME_parent _ _ _ g
  cases f : subtype_at y p with
  | none => rfl
  | some z =>
    obtain ⟨r,hr⟩ := is_subtype_leaf_all_types z
    have he := e (p ++ r) (.inr (by simpa only [is_subtype_leaf_eq,at_append,f,Option.bind_some] using hr))
    rw [at_append,at_append,h,f] at he
    have := hr.1
    simp only [Option.bind_none,Option.bind_some] at he
    rw [← he] at this
    cases this

/- HOL4: !x y. (x = y) = (!p. (is_subtype_leaf x p \/ is_subtype_leaf y p)
  ==> subtype_at x p = subtype_at y p) -/
end overloading_holSyntaxExtra

namespace Aux.M14PartA
open HOL mlstring holSyntaxLib overloading_holSyntax overloading_holSyntaxExtra

theorem leafPath (x : type) : ∃ p, is_subtype_leaf x p := by
  induction x using tyInd with
  | var a =>
    exact ⟨[],by constructor; simp [IS_SOME,subtype_at]; intro q; cases q <;> simp [subtype_at,IS_NONE]⟩
  | app m l i =>
    cases l with
    | nil =>
      refine ⟨[],?_,?_⟩
      · simp [IS_SOME,subtype_at]
      · intro q; cases q <;> simp [subtype_at,IS_NONE]
    | cons a l =>
      obtain ⟨p,h⟩ := i a (.head _)
      exact ⟨(m,0)::p, by simpa [is_subtype_leaf,subtype_at,EL,HD] using h⟩

theorem leafCover {x y : type} (h : ∀ p, is_subtype_leaf x p ∨ is_subtype_leaf y p →
    subtype_at x p = subtype_at y p) (p : Path) (k : IS_SOME (subtype_at x p)) :
    IS_SOME (subtype_at y p) := by
  cases e : subtype_at x p with
  | none => simp [e,IS_SOME] at k
  | some z =>
    obtain ⟨q,g⟩ := leafPath z
    have a : is_subtype_leaf x (p ++ q) := by
      simp only [is_subtype_leaf,List.append_assoc,pathAppend _ e]; exact g
    have b := a.1
    rw [h _ (.inl a)] at b
    clear h a e k
    induction p generalizing y with
    | nil => simp [IS_SOME,subtype_at]
    | cons u p i =>
      cases u
      cases y with
      | Tyvar => simp [subtype_at,IS_SOME] at b
      | Tyapp =>
        rw [List.cons_append,subtype_at] at b
        rw [subtype_at]
        split at b
        · next e => rw [if_pos e]; exact i b
        · contradiction

end Aux.M14PartA

namespace overloading_holSyntaxExtra
open HOL mlstring holSyntaxLib overloading_holSyntax _root_.Aux.M14PartA

theorem is_subtype_leaf_eq' :
  ∀ (x y : type), x = y ↔ (∀ (p : Path), is_subtype_leaf x p ∨ is_subtype_leaf y p →
    subtype_at x p = subtype_at y p) := by
  intro x y
  constructor
  · rintro rfl _ _; rfl
  · induction x using tyInd generalizing y with
    | var a =>
      intro h
      have e := h [] (.inl (by constructor; simp [subtype_at,IS_SOME]; intro q; cases q <;> simp [subtype_at,IS_NONE]))
      simpa [subtype_at] using e
    | app m l i =>
      intro h
      have g (p) : IS_SOME (subtype_at (Tyapp m l) p) ↔ IS_SOME (subtype_at y p) :=
        ⟨leafCover h p,leafCover (fun q k => (h q k.symm).symm) p⟩
      cases y with
      | Tyvar a =>
        have e := h [] (.inr (by constructor; simp [subtype_at,IS_SOME]; intro q; cases q <;> simp [subtype_at,IS_NONE]))
        simpa [subtype_at] using e
      | Tyapp n r =>
        have f (a k) : m = a ∧ k < l.length ↔ n = a ∧ k < r.length := by
          specialize g [(a,k)]
          simp only [subtype_at] at g
          split at g <;> split at g <;> simp_all only [IS_SOME] <;> grind
        have len : l.length = r.length := by
          have := f m r.length
          have := f n l.length
          grind
        by_cases z : l = []
        · subst l
          have e := h [] (.inl (by constructor; simp [subtype_at,IS_SOME]; intro q; cases q <;> simp [subtype_at,IS_NONE]))
          simpa [subtype_at] using e
        have en := ((f m 0).mp ⟨rfl,List.length_pos_iff.mpr z⟩).1
        subst n
        congr 1
        apply List.ext_getElem len
        intro k hk kr
        have a (l : List type) (k) (h : k < l.length) : EL k l = l[k] := by
          induction k generalizing l with
          | zero => cases l with
            | nil => simp at h
            | cons => rfl
          | succ k j =>
            cases l with
            | nil => simp at h
            | cons a l => exact j l (Nat.lt_of_succ_lt_succ h)
        rw [← a l k hk,← a r k kr]
        apply i _ (elIn hk)
        intro p hp
        specialize h ((m,k)::p)
        simpa [is_subtype_leaf,subtype_at,hk,kr] using h (by simpa [is_subtype_leaf,subtype_at,hk,kr] using hp)

/- HOL4: !t ti. is_instance t ti ==> !p. is_subtype_leaf t p ==> IS_SOME (subtype_at ti p) -/
theorem is_instance_subtype_leaf_imp :
  ∀ (t ti : type), is_instance t ti → (∀ (p : Path), is_subtype_leaf t p → IS_SOME (subtype_at ti p)) := by
  rintro t _ ⟨s,rfl⟩ p h
  obtain ⟨a,h|h⟩ := (is_subtype_leaf_eq ..).mp h <;> rw [subtype_at_TYPE_SUBST _ _ _ _ h] <;> trivial

/- HOL4: idempotent [] -/
theorem idempotent_NIL :
  idempotent [] := by
  unfold idempotent; funext t; simp [TYPE_SUBST_NIL]

/- HOL4: !s. idempotent s =
    !ty. TYPE_SUBST (clean_tysubst s) (TYPE_SUBST (clean_tysubst s) ty)
      = TYPE_SUBST (clean_tysubst s) ty -/
theorem idempotent_clean_tysubst :
  ∀ (s : Subst), idempotent s ↔ (∀ (ty : type), TYPE_SUBST (clean_tysubst s) (TYPE_SUBST (clean_tysubst s)
    ty) = TYPE_SUBST (clean_tysubst s) ty) := by
  intro s
  have h : TYPE_SUBST s = TYPE_SUBST (clean_tysubst s) := funext fun t => clean_tysubst_TYPE_SUBST_eq t s
  rw [idempotent,h,funext_iff]; rfl

/- HOL4: !s. idempotent s <=>
    !x. MEM (Tyvar x) (MAP SND $ clean_tysubst s)
    ==> ~MEM x (FLAT $ MAP tyvars $ MAP FST $ clean_tysubst s) -/
theorem idempotent_thm :
  ∀ (s : Subst), idempotent s ↔ (∀ (x : mlstring), MEM (Tyvar x) (MAP Prod.snd (clean_tysubst s)) →
    ¬ MEM x (FLAT (MAP tyvars (MAP Prod.fst (clean_tysubst s))))) := by
  intro s
  have g : EVERY (fun (y,x) => ∃ a, Tyvar a = x ∧ x ≠ y) (clean_tysubst s) := by
    apply every_iff.mpr
    rintro ⟨y,x⟩ m
    obtain ⟨a,h⟩ := every_iff.mp (clean_tysubst_SND_Tyvar s) _ m
    exact ⟨a,h.symm,Ne.symm (every_iff.mp (clean_tysubst_ineq s) _ m)⟩
  have e : TYPE_SUBST s = TYPE_SUBST (clean_tysubst s) := funext fun t => clean_tysubst_TYPE_SUBST_eq t s
  rw [idempotent,e,eq_comm,TYPE_SUBST_idempotent _ ⟨g,clean_tysubst_ALL_DISTINCT_MAP_SND s⟩,null_inter_iff]
  constructor
  · intro h a p m
    obtain ⟨v,q,r⟩ := flatMem.mp m
    obtain ⟨u,b,rfl⟩ := List.mem_map.mp q
    exact h _ p (flatMem.mpr ⟨u,b,List.mem_map_of_mem r⟩)
  · intro h a p m
    obtain ⟨u,q,r⟩ := flatMem.mp m
    obtain ⟨v,k,rfl⟩ := List.mem_map.mp r
    exact h v p (flatMem.mpr ⟨_,List.mem_map_of_mem q,k⟩)

/- HOL4: !l.
  REV_ASSOCD x l x = REV_ASSOCD x (MAP (f ## I) l ++ l) x /\
  ALL_DISTINCT (MAP SND l) /\ MEM (y,x) l
  ==> f y = y -/
theorem REV_ASSOCD_MAP_FST {α : Type} [Nonempty α] (x : α) (f : α → α) (y : α) :
  ∀ (l : List (α × α)), REV_ASSOCD x l x = REV_ASSOCD x (MAP (Prod.map f id) l ++ l) x ∧
    ALL_DISTINCT (MAP Prod.snd l) ∧ MEM (y, x) l → f y = y := by
  rintro l ⟨h,d,m⟩
  rw [REV_ASSOCD_self_append,lookup_of_mem d m] at h
  have d' : ALL_DISTINCT (MAP Prod.snd (MAP (Prod.map f id) l)) := by simpa [MAP,Function.comp_def] using d
  exact (lookup_of_mem (d := x) d' (List.mem_map.mpr ⟨_,m,rfl⟩) : REV_ASSOCD x _ x = f y).symm.trans h.symm

/- HOL4: MEM (a,b) l ==> MEM a (MAP FST l) /\ MEM b (MAP SND l) -/
theorem MEM_PAIR_IMP {α β : Type} [Nonempty α] [Nonempty β] (a : α) (b : β) (l : List (α × β)) :
  MEM (a, b) l → MEM a (MAP Prod.fst l) ∧ MEM b (MAP Prod.snd l) := by
  exact fun h => ⟨List.mem_map_of_mem h,List.mem_map_of_mem h⟩

/- HOL4: unify_types_invariant orig_l ((Tyapp a atys, Tyapp b btys)::l) sigma
   /\ a = b /\ LENGTH atys = LENGTH btys /\ atys = btys ==>
   unify_types_invariant orig_l l sigma -/
end overloading_holSyntaxExtra

namespace Aux.M14PartA
open HOL mlstring holSyntaxLib overloading_holSyntax overloading_holSyntaxExtra

theorem unifDrop {o l s : Subst} {t : type} (h : unify_types_invariant o ((t,t)::l) s) :
    unify_types_invariant o l s := by
  obtain ⟨a,b,c,d,e,f,g,i,j,k,m,n⟩ := h
  rw [equal_upto_eq] at j
  refine ⟨fun x p => ⟨fun q => (a x p).1 (.tail _ q),fun q => (a x p).2 (.tail _ q)⟩,
    fun x p => b x (List.mem_append.mpr (.inr p)),fun x p => c x (List.mem_append.mpr (.inr p)),d,e,f,
    fun x p => g x (List.mem_append.mpr (.inr p)),fun x p => i x (List.mem_append.mpr (.inr p)),j,
    fun x y p => k x y (.tail _ p),m,n⟩

theorem relWeak {α : Type} {P Q : α → α → Prop} (k : ∀ x y, P x y → Q x y)
    {l r : List α} (h : LIST_REL P l r) : LIST_REL Q l r := by
  induction l generalizing r with
  | nil => cases r <;> exact h
  | cons a l ih =>
    cases r with
    | nil => cases h
    | cons => exact ⟨k _ _ h.1,ih h.2⟩

end Aux.M14PartA

namespace overloading_holSyntaxExtra
open HOL mlstring holSyntaxLib overloading_holSyntax _root_.Aux.M14PartA

theorem unify_types_invariant_pres1 (orig_l : Subst) (a : mlstring) (atys : List type) (b : mlstring)
    (btys : List type) (l sigma : Subst) :
  unify_types_invariant orig_l ((Tyapp a atys, Tyapp b btys) :: l) sigma ∧ a = b ∧ LENGTH atys = LENGTH btys ∧
    atys = btys → unify_types_invariant orig_l l sigma := by
  rintro ⟨h,rfl,_,rfl⟩; exact unifDrop h

/- HOL4: set(tyvars(Tyapp a tys)) = set(FLAT(MAP tyvars tys)) -/
end overloading_holSyntaxExtra

namespace Aux.M14PartA
open HOL mlstring holSyntaxLib overloading_holSyntax overloading_holSyntaxExtra

theorem flat_aux {α : Type} (l : List (List α)) : FLAT l = l.flatten := by
  induction l <;> simp_all [FLAT]

theorem union_mem_aux {α : Type} {x : α} {l r : List α} :
    x ∈ LIST_UNION l r ↔ x ∈ l ∨ x ∈ r := by
  exact Iff.of_eq (congrFun (holSyntaxLib.MEM_LIST_UNION l r) x)

end Aux.M14PartA

namespace overloading_holSyntaxExtra
open HOL mlstring holSyntaxLib overloading_holSyntax _root_.Aux.M14PartA

theorem tyvars_tyapp (a : mlstring) (tys : List type) :
  LIST_TO_SET (tyvars (Tyapp a tys)) = LIST_TO_SET (FLAT (MAP tyvars tys)) := by
  funext x; simp [LIST_TO_SET,Aux.mem_app,flat_aux,MAP]; grind

/- HOL4: unify_types_invariant orig_l ((Tyapp a atys, Tyapp b btys)::l) sigma
   /\ a = b /\ LENGTH atys = LENGTH btys /\ atys <> btys ==>
   unify_types_invariant orig_l ((ZIP (atys,btys))++l) sigma -/
theorem unify_types_invariant_pres2 (orig_l : Subst) (a : mlstring) (atys : List type) (b : mlstring)
    (btys : List type) (l sigma : Subst) :
  unify_types_invariant orig_l ((Tyapp a atys, Tyapp b btys) :: l) sigma ∧ a = b ∧ LENGTH atys = LENGTH btys ∧
    atys ≠ btys → unify_types_invariant orig_l (ZIP (atys, btys) ++ l) sigma := by
  rintro ⟨⟨h,i,j,k,d,e,f,g,r,q,t,u⟩,rfl,len,_⟩
  have views (x y : List type) (h : LENGTH x = LENGTH y) :
      (ZIP (x,y)).map Prod.fst = x ∧ (ZIP (x,y)).map Prod.snd = y := by
    induction x generalizing y with
    | nil => cases y <;> simp_all [ZIP,LENGTH]
    | cons x xs ih =>
      cases y with
      | nil => simp [LENGTH] at h
      | cons y ys =>
        obtain ⟨p,q⟩ := ih ys (Nat.succ.inj h)
        simp [ZIP,p,q]
  obtain ⟨vl,vr⟩ := views _ _ len
  have vars (z : mlstring) (xs : List type) : z ∈ tyvars (Tyapp a xs) ↔ z ∈ xs.flatMap tyvars := by
    simp [Aux.mem_app,List.mem_flatMap]
  simp only [List.map_cons,List.flatMap_cons,List.mem_append,vars] at i j f g
  refine ⟨?_,?_,?_,k,d,e,?_,?_,relWeak (fun x y p => equal_upto_zip _ _ _ _ _ _ ⟨p,len⟩) r,?_,t,u⟩
  · intro x m
    obtain ⟨v,rfl⟩ := k x m
    simp only [List.map_append,vl,vr,List.mem_append]
    have z (l : List type) (p : Tyvar v ∈ l) : v ∈ l.flatMap tyvars :=
      List.mem_flatMap.mpr ⟨_,p,by simp [tyvars]⟩
    exact ⟨fun p => j v (p.imp (z _) (z _)) m,fun p => i v (p.imp (z _) (z _)) m⟩
  · simpa only [List.map_append,vr,List.flatMap_append,List.mem_append] using i
  · simpa only [List.map_append,vl,List.flatMap_append,List.mem_append] using j
  · simpa only [List.map_append,vl,List.flatMap_append,List.mem_append] using f
  · simpa only [List.map_append,vr,List.flatMap_append,List.mem_append] using g
  · intro x y m
    rcases List.mem_append.mp m with m|m
    · obtain ⟨v,w,p,b,c⟩ := q _ _ (.head _)
      obtain ⟨n,j1,j2,rfl,rfl⟩ := zipAt m
      refine ⟨v,w,p ++ [(a,n)],b,?_⟩
      rcases c with ⟨c1,c2⟩|⟨c1,c2⟩ <;> rw [pathAppend _ c1,pathAppend _ c2] <;> simp [subtype_at,j1,j2]
    · exact q _ _ (.tail _ m)

/- HOL4: unify_types_invariant orig_l ((Tyapp a atys, Tyvar b)::l) sigma
   ==>
   unify_types_invariant orig_l ((Tyvar b, Tyapp a atys)::l) sigma -/
theorem unify_types_invariant_pres3 (orig_l : Subst) (a : mlstring) (atys : List type) (b : mlstring) (l
    sigma : Subst) :
  unify_types_invariant orig_l ((Tyapp a atys, Tyvar b) :: l) sigma →
    unify_types_invariant orig_l ((Tyvar b, Tyapp a atys) :: l) sigma := by
  rintro ⟨a1,b1,c,d,e,f,g,i,j,k,m,n⟩
  simp only [List.map_cons,List.flatMap_cons,List.mem_append,List.mem_cons] at a1 b1 c g i
  refine ⟨?_,?_,?_,d,e,f,?_,?_,relWeak (equal_upto_swap _ _ _) j,?_,m,n⟩
  · simp only [List.map_cons,List.mem_cons]; grind
  · simp only [List.map_cons,List.flatMap_cons,List.mem_append]; grind
  · simp only [List.map_cons,List.flatMap_cons,List.mem_append]; grind
  · simp only [List.map_cons,List.flatMap_cons,List.mem_append]; grind
  · simp only [List.map_cons,List.flatMap_cons,List.mem_append]; grind
  · intro x y p
    rcases List.mem_cons.mp p with h|h
    · cases h
      obtain ⟨x,y,p,q,w⟩ := k _ _ (.head _)
      exact ⟨x,y,p,q,w.symm⟩
    · exact k _ _ (.tail _ h)

/- HOL4: unify_types_invariant orig_l ((Tyvar a, ty)::l) sigma
   /\ Tyvar a = ty ==>
   unify_types_invariant orig_l l sigma -/
theorem unify_types_invariant_pres4 (orig_l : Subst) (a : mlstring) (ty : type) (l sigma : Subst) :
  unify_types_invariant orig_l ((Tyvar a, ty) :: l) sigma ∧ Tyvar a = ty → unify_types_invariant orig_l l sigma := by
  rintro ⟨h,rfl⟩; exact unifDrop h

/- HOL4: !xs ys. (LENGTH xs = LENGTH ys ==> !x y. MEM (x,y) (ZIP(xs,ys)) /\ P x y ==> Q x y) ==> LIST_REL P xs ys ==> LIST_REL Q xs ys -/
theorem LIST_REL_mono_strong {α β : Type} [Nonempty α] [Nonempty β] (P Q : α → β → Prop) :
  ∀ (xs : List α) (ys : List β), (LENGTH xs = LENGTH ys → (∀ (x : α) (y : β), MEM (x, y) (ZIP (xs, ys)) ∧
    P x y → Q x y)) → LIST_REL P xs ys → LIST_REL Q xs ys := by
  intro xs
  induction xs with
  | nil => intro ys; cases ys <;> simp [LIST_REL]
  | cons a xs ih =>
    intro ys f h
    cases ys with
    | nil => cases h
    | cons b ys =>
      rw [LIST_REL] at h ⊢
      have len : xs.length = ys.length := by
        have aux : ∀ (x : List α) (y : List β), LIST_REL P x y → x.length = y.length := by
          intro x; induction x <;> intro y <;> cases y <;> simp_all [LIST_REL] <;> grind
        exact aux _ _ h.2
      specialize f (congrArg Nat.succ len)
      rw [ZIP] at f
      exact ⟨f a b ⟨.head _,h.1⟩,ih ys (fun _ x y g => f x y ⟨.tail _ g.1,g.2⟩) h.2⟩

/- HOL4: !l1. r <> x ==> REV_ASSOCD x (l1 ++ [(q,r)] ++ l2) y = REV_ASSOCD x (l1 ++ l2) y -/
theorem REV_ASSOCD_drop_second {α β : Type} [Nonempty α] [Nonempty β] (r x : α) (q : β) (l2 : List (β ×
    α)) (y : β) :
  ∀ (l1 : List (β × α)), r ≠ x → REV_ASSOCD x (l1 ++ ([(q, r)] ++ l2)) y = REV_ASSOCD x (l1 ++ l2) y := by
  exact fun l h => REV_ASSOCD_drop x r q l2 y l (Ne.symm h)

/- HOL4: !l1 l2 x y. ALL_DISTINCT(MAP SND l1) /\ ALL_DISTINCT(MAP SND l2) /\ set l1 = set l2
   ==> REV_ASSOCD x l1 y = REV_ASSOCD x l2 y -/
theorem REV_ASSOCD_reorder {α β : Type} [Nonempty α] [Nonempty β] :
  ∀ (l1 l2 : List (β × α)) (x : α) (y : β), ALL_DISTINCT (MAP Prod.snd l1) ∧ ALL_DISTINCT (MAP Prod.snd l2) ∧
    LIST_TO_SET l1 = LIST_TO_SET l2 → REV_ASSOCD x l1 y = REV_ASSOCD x l2 y := by
  rintro l r x y ⟨d,e,h⟩
  have eq (p) : p ∈ l ↔ p ∈ r := Iff.of_eq (congrFun h p)
  by_cases k : x ∈ MAP Prod.snd l
  · exact (lookup_of_mem e ((eq _).mp (lookupHits l x y k))).symm
  · have g : x ∉ MAP Prod.snd r := fun t => k (List.mem_map.mpr ⟨_,(eq _).mpr (lookupHits r x y t),rfl⟩)
    simpa [REV_ASSOCD] using (REV_ASSOCD_drop_prefix l x [] y k).trans (REV_ASSOCD_drop_prefix r x [] y g).symm

/- HOL4: !a ty l ty1 ty2. equal_upto ((Tyvar a,ty)::l) ty1 ty2 /\ ~MEM a (tyvars ty)
   ==> equal_upto (MAP (TYPE_SUBST [(ty,Tyvar a)] ## TYPE_SUBST [(ty,Tyvar a)]) l)
                  (TYPE_SUBST [(ty,Tyvar a)] ty1) (TYPE_SUBST [(ty,Tyvar a)] ty2) -/
theorem equal_upto_subst :
  ∀ (a : mlstring) (ty : type) (l : Subst) (ty1 ty2 : type), equal_upto ((Tyvar a, ty) :: l) ty1 ty2 ∧
    ¬ MEM a (tyvars ty) → equal_upto (MAP (Prod.map (TYPE_SUBST [(ty, Tyvar a)]) (TYPE_SUBST [(ty,
    Tyvar a)])) l) (TYPE_SUBST [(ty, Tyvar a)] ty1) (TYPE_SUBST [(ty, Tyvar a)] ty2) := by
  rintro a t l x y ⟨h,g⟩
  let f := TYPE_SUBST [(t,Tyvar a)]
  have e : f (Tyvar a) = f t := by
    have k := TYPE_SUBST_reduce [] [] t a t g
    simpa [f,TYPE_SUBST,REV_ASSOCD,TYPE_SUBST_NIL] using k.symm
  refine upMap (f := f) (by intros; rw [show f = TYPE_SUBST _ from rfl, TYPE_SUBST]) ?_ ?_ h
  · intro x y p; rcases List.mem_cons.mp p with k|k
    · cases k; rw [e]; exact .refl
    · exact .lr (List.mem_map.mpr ⟨_,k,rfl⟩)
  · intro x y p; rcases List.mem_cons.mp p with k|k
    · cases k; rw [e]; exact .refl
    · exact .rl (List.mem_map.mpr ⟨_,k,rfl⟩)

/- HOL4: unify_types_invariant orig_l ((Tyvar a, ty)::l) sigma
   /\ Tyvar a <> ty /\ ~(MEM a (tyvars ty)) ==>
  let
      subst_a = TYPE_SUBST [(ty,Tyvar a)];
      l' = MAP (subst_a ## subst_a) l;
      sigma' = MAP (subst_a ## I) sigma
  in unify_types_invariant orig_l l' ((ty, Tyvar a)::sigma') -/
end overloading_holSyntaxExtra

namespace Aux.M14PartA
open HOL mlstring holSyntaxLib overloading_holSyntax overloading_holSyntaxExtra

theorem unifCompose {s : Subst} {a : mlstring} {t : type}
    (nd : ALL_DISTINCT (MAP Prod.snd s)) (n : Tyvar a ∉ s.map Prod.snd) (x : type) :
    TYPE_SUBST ((t,Tyvar a)::MAP (Prod.map (TYPE_SUBST [(t,Tyvar a)]) id) s) x =
    TYPE_SUBST [(t,Tyvar a)] (TYPE_SUBST s x) := by
  rw [TYPE_SUBST_compose,TYPE_SUBST_tyvars]
  intro y _
  apply REV_ASSOCD_reorder
  let r := MAP (Prod.map (TYPE_SUBST [(t,Tyvar a)]) id) s
  have d : (r.map Prod.snd) = s.map Prod.snd := by simp [r,MAP,Function.comp_def]
  have h : (Tyvar a :: r.map Prod.snd).Nodup := by rw [d]; exact List.nodup_cons.mpr ⟨n,adNodup.mp nd⟩
  refine ⟨adNodup.mpr ?_,adNodup.mpr h,?_⟩
  · rw [MAP,List.map_append]; exact List.perm_middle.nodup_iff.mpr (by simpa [r,MAP] using h)
  · funext z; apply propext; simp [LIST_TO_SET,or_comm]

theorem substHead {o l s : Subst} {x y : type}
    (inv : unify_types_invariant o ((x,y)::l) s) (v : Subst)
    (k : ∀ a b, (a,b) ∈ o → TYPE_SUBST v (TYPE_SUBST s a) = TYPE_SUBST v (TYPE_SUBST s b)) :
    TYPE_SUBST v x = TYPE_SUBST v y := by
  obtain ⟨_,_,_,_,_,_,_,_,_,h,_⟩ := inv
  obtain ⟨a,b,p,m,r⟩ := h _ _ (.head _)
  rcases r with ⟨r,t⟩|⟨r,t⟩ <;>
    have h1 := atSub v r <;> have h2 := atSub v t <;>
    rw [k _ _ m,h2] at h1 <;> first | exact Option.some.inj h1 | exact (Option.some.inj h1).symm

end Aux.M14PartA

namespace overloading_holSyntaxExtra
open HOL mlstring holSyntaxLib overloading_holSyntax _root_.Aux.M14PartA

theorem unify_types_invariant_pres5 (orig_l : Subst) (a : mlstring) (ty : type) (l sigma : Subst) :
  unify_types_invariant orig_l ((Tyvar a, ty) :: l) sigma ∧ Tyvar a ≠ ty ∧
    ¬ MEM a (tyvars ty) → (let subst_a := TYPE_SUBST [(ty,
    Tyvar a)]; let l' := MAP (Prod.map subst_a subst_a) l; let sigma' := MAP (Prod.map subst_a id) sigma;
    unify_types_invariant orig_l l' ((ty, Tyvar a) :: sigma')) := by
  rintro ⟨inv,ne,no⟩
  have whole := inv
  obtain ⟨_,rt,lt,dom,nd,old,ol,orr,rel,path,slv,ni,idm⟩ := inv
  let f := TYPE_SUBST [(ty,Tyvar a)]
  let s := (ty,Tyvar a)::MAP (Prod.map f id) sigma
  let L := MAP (Prod.map f f) l
  have sd : s.map Prod.snd = Tyvar a :: sigma.map Prod.snd := by simp [s,MAP,Function.comp_def]
  have fresh : Tyvar a ∉ sigma.map Prod.snd := lt a (by simp [tyvars])
  have comp (x) : TYPE_SUBST s x = f (TYPE_SUBST sigma x) := unifCompose nd fresh x
  have clean := clean_tysubst_id sigma ⟨nd,every_iff.mpr (fun p m =>
    dom _ (List.mem_map_of_mem m)),ni⟩
  have sep := (idempotent_thm _).mp idm
  rw [clean] at sep
  have rr (b) (h : b ∈ tyvars ty) : Tyvar b ∉ sigma.map Prod.snd :=
    rt b (List.mem_append.mpr (.inl h))
  have range (b) (m : Tyvar b ∈ s.map Prod.snd) (x y) (h : (x,y) ∈ s) : b ∉ tyvars x := by
    rw [sd,List.mem_cons] at m
    intro u
    rcases List.mem_cons.mp h with k|k
    · cases k; rcases m with m|m
      · cases m; exact no u
      · exact rr b u m
    obtain ⟨⟨v,w⟩,j,e⟩ := List.mem_map.mp k
    cases e
    obtain ⟨n,r⟩ := overloading_holSyntaxExtra.Aux.subst_vars no v u
    have mb := m.resolve_left (fun h => n (type.Tyvar.inj h))
    rcases r with r|r
    · exact rr b r mb
    · exact sep b mb (flatMem.mpr ⟨v,List.mem_map.mpr ⟨(v,w),j,rfl⟩,r⟩)
  have sn : ALL_DISTINCT (MAP Prod.snd s) := by rw [MAP,sd]; exact ⟨fresh,nd⟩
  have dv (x) (m : x ∈ s.map Prod.snd) : ∃ b, x = Tyvar b := by
    rw [sd,List.mem_cons] at m
    exact m.elim (fun h => ⟨_,h⟩) (dom x)
  have non : EVERY (fun (x,y) => x ≠ y) s := by
    apply every_iff.mpr
    rintro ⟨x,y⟩ m eq
    change x = y at eq; subst y
    obtain ⟨b,rfl⟩ := dv x (List.mem_map.mpr ⟨_,m,rfl⟩)
    exact range b (List.mem_map.mpr ⟨_,m,rfl⟩) _ _ m (by simp [tyvars])
  let oldv := fun b => b ∈ orig_l.flatMap (tyvars ∘ Prod.fst) ∨ b ∈ orig_l.flatMap (tyvars ∘ Prod.snd)
  have unit (b) (h : b ∈ tyvars ty) : oldv b := orr b (List.mem_append.mpr (.inl h))
  have safe (b) (h : b ∈ (L.map Prod.fst).flatMap tyvars ∨ b ∈ (L.map Prod.snd).flatMap tyvars) :
      Tyvar b ∉ s.map Prod.snd ∧ oldv b := by
    have aux (x) (h : b ∈ tyvars (f x)) (k : b ∈ tyvars x → Tyvar b ∉ sigma.map Prod.snd ∧ oldv b) :
        Tyvar b ∉ s.map Prod.snd ∧ oldv b := by
      obtain ⟨n,u⟩ := overloading_holSyntaxExtra.Aux.subst_vars no x h
      have g := u.elim (fun m => And.intro (rr b m) (unit b m)) k
      rw [sd,List.mem_cons]
      exact ⟨fun e => g.1 (e.resolve_left (fun eq => n (type.Tyvar.inj eq))),g.2⟩
    rcases h with h|h <;>
      obtain ⟨x,m,u⟩ := List.mem_flatMap.mp h <;>
      obtain ⟨y,j,rfl⟩ := List.mem_map.mp m <;>
      obtain ⟨⟨v,w⟩,p,rfl⟩ := List.mem_map.mp j
    · apply aux v u; intro z
      have q : b ∈ (List.map Prod.fst ((Tyvar a,ty)::l)).flatMap tyvars :=
        List.mem_flatMap.mpr ⟨_,List.mem_map.mpr ⟨_,.tail _ p,rfl⟩,z⟩
      exact ⟨lt b q,ol b q⟩
    · apply aux w u; intro z
      have q : b ∈ (List.map Prod.snd ((Tyvar a,ty)::l)).flatMap tyvars :=
        List.mem_flatMap.mpr ⟨_,List.mem_map.mpr ⟨_,.tail _ p,rfl⟩,z⟩
      exact ⟨rt b q,orr b q⟩
  refine ⟨?_,fun b m => (safe b (.inr m)).1,fun b m => (safe b (.inl m)).1,dv,sn,?_,
    fun b m => (safe b (.inl m)).2,fun b m => (safe b (.inr m)).2,?_,?_,?_,non,?_⟩
  · intro x m
    obtain ⟨b,rfl⟩ := dv x m
    constructor
    · exact fun j => (safe b (.inl (List.mem_flatMap.mpr ⟨_,j,by simp [tyvars]⟩))).1 m
    · exact fun j => (safe b (.inr (List.mem_flatMap.mpr ⟨_,j,by simp [tyvars]⟩))).1 m
  · intro b m
    rw [sd,List.mem_cons] at m
    rcases m with m|m
    · cases m; exact ol _ (by simp [tyvars])
    · exact old _ m
  · apply relPair.mpr
    intro x y m
    rw [comp,comp]
    exact equal_upto_subst _ _ _ _ _ ⟨relPair.mp rel _ _ m,no⟩
  · intro x y m
    obtain ⟨⟨v,w⟩,j,eq⟩ := List.mem_map.mp m
    cases eq
    obtain ⟨u,z,p,r,h⟩ := path _ _ (.tail _ j)
    refine ⟨u,z,p,r,?_⟩
    rw [comp,comp]
    exact h.imp (fun g => ⟨atSub _ g.1,atSub _ g.2⟩) (fun g => ⟨atSub _ g.1,atSub _ g.2⟩)
  · intro u m
    obtain ⟨v,k⟩ := slv _ m
    have eq := substHead whole v (fun x y h => (every_iff.mp k _ h).1)
    have eat (x) : TYPE_SUBST v (f x) = TYPE_SUBST v x :=
      congrFun (TYPE_SUBST_eating v ty a eq.symm) x
    refine ⟨v,every_iff.mpr ?_⟩
    rintro ⟨x,y⟩ h
    simp only
    rw [comp,comp,eat,eat]
    exact every_iff.mp k _ h
  · rw [idempotent_thm,clean_tysubst_id s ⟨sn,every_iff.mpr (fun p m => dv _ (List.mem_map_of_mem m)),non⟩]
    intro b m h
    obtain ⟨_,j,r⟩ := flatMem.mp h
    obtain ⟨_,j,rfl⟩ := List.mem_map.mp j
    obtain ⟨⟨x,y⟩,j,rfl⟩ := List.mem_map.mp j
    exact range _ m _ _ j r

/- HOL4: !l sigma sigma' orig_l. unify_types l sigma = SOME sigma' /\
     unify_types_invariant orig_l l sigma
     ==> unify_types_invariant orig_l [] sigma' -/
theorem unify_types_pres_invariant :
  ∀ (l sigma sigma' orig_l : Subst), unify_types l sigma = some sigma' ∧
    unify_types_invariant orig_l l sigma → unify_types_invariant orig_l [] sigma' := by
  intro l s r o
  induction l,s using unify_types.induct <;> rintro ⟨h,k⟩ <;> rw [unify_types] at h <;> (try simp only [List.map_subtype,List.unattach_attach] at *)
  all_goals try simp only [*,if_true,if_false,true_and] at h
  all_goals first
    | (cases h; assumption)
    | (apply_assumption; exact ⟨h,unify_types_invariant_pres1 _ _ _ _ _ _ _ ⟨k,by simp [LENGTH]; grind⟩⟩)
    | (apply_assumption; exact ⟨h,unify_types_invariant_pres2 _ _ _ _ _ _ _ ⟨k,by simp [LENGTH]; grind⟩⟩)
    | (apply_assumption; exact ⟨h,unify_types_invariant_pres3 _ _ _ _ _ _ k⟩)
    | (apply_assumption; exact ⟨h,unify_types_invariant_pres4 _ _ _ _ _ ⟨k,rfl⟩⟩)
    | (apply_assumption; exact ⟨h,unify_types_invariant_pres5 _ _ _ _ _ (by grind)⟩)
    | contradiction

/- HOL4: !orig_l. unify_types_invariant orig_l orig_l [] -/
theorem unify_types_invariant_init :
  ∀ (orig_l : Subst), unify_types_invariant orig_l orig_l [] := by
  intro l
  have e : TYPE_SUBST [] = id := funext TYPE_SUBST_NIL
  simp only [unify_types_invariant,e,List.map_nil,List.not_mem_nil,false_implies,forall_const,true_and,
    ALL_DISTINCT,EVERY,idempotent,Function.comp_id,id_eq,List.flatMap_map]
  refine ⟨fun _ _ h => h,fun _ _ h => h,fun a h => .inl h,fun a h => .inr h,?_,?_,?_,trivial⟩
  · exact relPair.mpr fun _ _ h => .lr h
  · exact fun x y h => ⟨x,y,[],h,.inl ⟨by rw [subtype_at],by rw [subtype_at]⟩⟩
  · intro s h; exact ⟨s,by simpa [every_iff] using h⟩

/- HOL4: !l sigma. unify_types l [] = SOME sigma
       ==> unify_types_invariant l [] sigma -/
theorem unify_types_IMP_invariant :
  ∀ (l sigma : Subst), unify_types l [] = some sigma → unify_types_invariant l [] sigma := by
  intro l s h; exact unify_types_pres_invariant _ _ _ _ ⟨h,unify_types_invariant_init _⟩

/- HOL4: !sigma ty1 ty2. unify_types [(ty1,ty2)] [] = SOME sigma
       ==> TYPE_SUBST sigma ty1 = TYPE_SUBST sigma ty2 -/
theorem unify_types_sound :
  ∀ (sigma : Subst) (ty1 ty2 : type), unify_types [(ty1, ty2)] [] = some sigma →
    TYPE_SUBST sigma ty1 = TYPE_SUBST sigma ty2 := by
  intro s x y h
  obtain ⟨_,_,_,_,_,_,_,_,p,_⟩ := unify_types_IMP_invariant _ _ h
  exact equal_upto_nil _ _ (relPair.mp p x y (.head _))

/- HOL4: !l sigma. unify_types l [] = SOME sigma
       ==> EVERY (λ(ty1,ty2). TYPE_SUBST sigma ty1 = TYPE_SUBST sigma ty2) l -/
theorem unify_types_sound_list :
  ∀ (l sigma : Subst), unify_types l [] = some sigma →
    EVERY ((fun (ty1, ty2) => TYPE_SUBST sigma ty1 = TYPE_SUBST sigma ty2) : type × type → Prop) l := by
  intro l s h
  obtain ⟨_,_,_,_,_,_,_,_,p,_⟩ := unify_types_IMP_invariant _ _ h
  exact every_iff.mpr fun ⟨x,y⟩ k => equal_upto_nil _ _ (relPair.mp p x y k)

/- HOL4: !ty a. Tyvar a <> ty /\ MEM a (tyvars ty)
  ==> !s. TYPE_SUBST s (Tyvar a) <> TYPE_SUBST s ty -/
theorem unify_types_complete_cyclic_non_unifiable :
  ∀ (ty : type) (a : mlstring), Tyvar a ≠ ty ∧ MEM a (tyvars ty) →
    (∀ (s : Subst), TYPE_SUBST s (Tyvar a) ≠ TYPE_SUBST s ty) := by
  rintro t a ⟨ne,h⟩ s e
  have p := (subtype_tyvars a t).mp h
  cases p with
  | refl => exact ne rfl
  | step x y z k g =>
    cases k with
    | rule m =>
      have r := subtype_TYPE_SUBST _ _ s g
      rw [← e] at r
      conv at r => lhs; rw [TYPE_SUBST]
      exact Nat.not_lt_of_ge (subtype_type_size _ _ r)
        (subtype1_type_size _ _ (.rule (List.mem_map_of_mem m)))

/- HOL4: !a atys b btys. LENGTH atys <> LENGTH btys \/ a <> b
  ==> !s. TYPE_SUBST s (Tyapp a atys) <> TYPE_SUBST s (Tyapp b btys) -/
theorem unify_types_complete_arity_non_unifiable :
  ∀ (a : mlstring) (atys : List type) (b : mlstring) (btys : List type), LENGTH atys ≠ LENGTH btys ∨ a ≠ b →
    (∀ (s : Subst), TYPE_SUBST s (Tyapp a atys) ≠ TYPE_SUBST s (Tyapp b btys)) := by
  intro a l b r h s e
  simp only [TYPE_SUBST,type.Tyapp.injEq] at e
  have g := congrArg List.length e.2
  simp [MAP,LENGTH] at *
  grind

/- HOL4: unify_types_invariant [(ty1,ty2)] ((Tyapp a atys,Tyapp b btys)::l) sigma
  /\ TYPE_SUBST θ (TYPE_SUBST sigma ty1) = TYPE_SUBST θ (TYPE_SUBST sigma ty2)
  ==> TYPE_SUBST θ (Tyapp a atys) = TYPE_SUBST θ (Tyapp b btys) -/
theorem unify_types_invariant_Tyapp (ty1 ty2 : type) (a : mlstring) (atys : List type) (b : mlstring)
    (btys : List type) (l sigma θ : Subst) :
  unify_types_invariant [(ty1, ty2)] ((Tyapp a atys, Tyapp b btys) :: l) sigma ∧
    TYPE_SUBST θ (TYPE_SUBST sigma ty1) = TYPE_SUBST θ (TYPE_SUBST sigma ty2) →
    TYPE_SUBST θ (Tyapp a atys) = TYPE_SUBST θ (Tyapp b btys) := by
  rintro ⟨inv,e⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,h,_⟩ := inv
  obtain ⟨x,y,p,m,r⟩ := h _ _ (.head _)
  simp [List.mem_singleton] at m
  obtain ⟨rfl,rfl⟩ := m
  rcases r with ⟨r,t⟩|⟨r,t⟩ <;>
    have h1 := atSub θ r <;> have h2 := atSub θ t <;>
    rw [e,h2] at h1 <;> exact (by first | exact Option.some.inj h1 | exact (Option.some.inj h1).symm)

/- HOL4: !l sigma ty1 ty2.
  unify_types_invariant [(ty1,ty2)] l sigma
  /\ unifiable (TYPE_SUBST sigma ty1) (TYPE_SUBST sigma ty2)
  ==> ?s. unify_types l sigma = SOME s /\ idempotent s
    /\ clean_tysubst s = s
    /\ !s'. TYPE_SUBST s' ty1 = TYPE_SUBST s' ty2
          ==> is_instance (TYPE_SUBST s ty2) (TYPE_SUBST s' ty2) -/
theorem unify_types_complete_step :
  ∀ (l sigma : Subst) (ty1 ty2 : type), unify_types_invariant [(ty1, ty2)] l sigma ∧
    unifiable (TYPE_SUBST sigma ty1) (TYPE_SUBST sigma ty2) → (∃ (s : Subst), unify_types l sigma = some s ∧
    idempotent s ∧ clean_tysubst s = s ∧ (∀ (s' : Subst), TYPE_SUBST s' ty1 = TYPE_SUBST s' ty2 →
    is_instance (TYPE_SUBST s ty2) (TYPE_SUBST s' ty2))) := by
  intro l s x y
  have head (a b : type) (l s v : Subst) (k : unify_types_invariant [(x,y)] ((a,b)::l) s)
      (e : TYPE_SUBST v (TYPE_SUBST s x) = TYPE_SUBST v (TYPE_SUBST s y)) :
      TYPE_SUBST v a = TYPE_SUBST v b := substHead k v (by
        intro u w m; cases List.mem_singleton.mp m; exact e)
  induction l,s using unify_types.induct <;> rintro ⟨k,v,e⟩ <;> rw [unify_types] <;>
    (try simp only [List.map_subtype,List.unattach_attach] at *)
  case case1 s =>
    obtain ⟨_,_,_,dom,d,_,_,_,_,_,slv,n,i⟩ := k
    refine ⟨s,rfl,i,clean_tysubst_id _ ⟨d,every_iff.mpr (fun p m => dom _ (List.mem_map_of_mem m)),n⟩,?_⟩
    intro r h
    obtain ⟨u,m⟩ := slv r (by simp [EVERY,h])
    exact ⟨u,(m.1.2.2).symm⟩
  case case2 a b l r s ih g =>
    rw [if_pos g,if_true]
    exact ih ⟨unify_types_invariant_pres1 _ _ _ _ _ _ _ ⟨k,g.1,rfl,rfl⟩,v,e⟩
  case case3 a l b r t s g n ih =>
    rw [if_pos g,if_neg n]
    exact ih ⟨unify_types_invariant_pres2 _ _ _ _ _ _ _ ⟨k,g.1,g.2,n⟩,v,e⟩
  case case4 a l b r t s n =>
    have m := head _ _ _ _ _ k e
    simp [TYPE_SUBST,MAP] at m
    exact False.elim (n ⟨m.1,by simpa using congrArg List.length m.2⟩)
  case case5 a l b t s ih =>
    exact ih ⟨unify_types_invariant_pres3 _ _ _ _ _ _ k,v,e⟩
  case case6 a l s ih =>
    rw [if_true]
    exact ih ⟨unify_types_invariant_pres4 _ _ _ _ _ ⟨k,rfl⟩,v,e⟩
  case case7 a t l s n m =>
    exact False.elim (unify_types_complete_cyclic_non_unifiable _ _ ⟨n,m⟩ v (head _ _ _ _ _ k e))
  case case8 a t l s n m fn ih =>
    rw [if_neg n,if_neg m]
    refine ih ⟨unify_types_invariant_pres5 _ _ _ _ _ ⟨k,n,m⟩,v,?_⟩
    have eq := head _ _ _ _ _ k e
    have d := k.2.2.2.2.1
    have f := k.2.2.1 a (by simp [tyvars])
    have eat (z) : TYPE_SUBST v (TYPE_SUBST [(t,Tyvar a)] z) = TYPE_SUBST v z :=
      congrFun (TYPE_SUBST_eating _ _ _ eq.symm) z
    rw [unifCompose d f,unifCompose d f,eat,eat,e]

/- HOL4: !ty1 ty2. unifiable ty1 ty2 <=> IS_SOME $ unify_types [(ty1,ty2)] [] -/
theorem unify_types_complete :
  ∀ (ty1 ty2 : type), unifiable ty1 ty2 ↔ IS_SOME (unify_types [(ty1, ty2)] []) := by
  intro t u
  constructor
  · intro h
    obtain ⟨s,e,_⟩ := unify_types_complete_step _ _ t u
      ⟨unify_types_invariant_init _,by simpa [TYPE_SUBST_NIL] using h⟩
    rw [e]; trivial
  · cases e : unify_types [(t,u)] [] with
    | none => simp [IS_SOME]
    | some s => exact fun _ => ⟨s,unify_types_sound _ _ _ e⟩

/- HOL4: !s ty1 ty2. unify_types [(ty1,ty2)] [] = SOME s
  ==> idempotent s /\ clean_tysubst s = s
    /\ !s'. TYPE_SUBST s' ty1 = TYPE_SUBST s' ty2
          ==> is_instance (TYPE_SUBST s ty2) (TYPE_SUBST s' ty2) -/
theorem unify_types_props :
  ∀ (s : Subst) (ty1 ty2 : type), unify_types [(ty1, ty2)] [] = some s → idempotent s ∧ clean_tysubst s = s ∧
    (∀ (s' : Subst), TYPE_SUBST s' ty1 = TYPE_SUBST s' ty2 → is_instance (TYPE_SUBST s ty2) (TYPE_SUBST s' ty2)) := by
  intro s t u h
  obtain ⟨_,_,_,d,k,_,_,_,_,_,p,g,i⟩ := unify_types_IMP_invariant _ _ h
  refine ⟨i,clean_tysubst_id _ ⟨k,every_iff.mpr fun x hx => d _ (List.mem_map.mpr ⟨_,hx,rfl⟩),g⟩,?_⟩
  intro r e
  obtain ⟨v,hv⟩ := p r (by simp [EVERY,e])
  exact ⟨v,(every_iff.mp hv _ (.head _)).2.2.symm⟩

/- HOL4: !ty1 ty2 s1 s2. unify ty1 ty2 = SOME (s1,s2)
       ==> TYPE_SUBST s1 ty1 = TYPE_SUBST s2 ty2 -/
theorem unify_sound :
  ∀ (ty1 ty2 : type) (s1 s2 : Subst), unify ty1 ty2 = some (s1, s2) → TYPE_SUBST s1 ty1 = TYPE_SUBST s2 ty2 := by
  intro t u l r h
  unfold unify at h
  simp only [Option.map_eq_some_iff,Prod.mk.injEq] at h
  obtain ⟨s,e,rfl,rfl⟩ := h
  have g := unify_types_sound _ _ _ e
  rw [normalise_tyvars_rec_FST_SND,normalise_tyvars_rec_FST_SND,TYPE_SUBST_compose,TYPE_SUBST_compose] at g
  exact g

/- HOL4: !ty1 ty2. ~(ty1 # ty2) = IS_SOME (unify ty1 ty2) -/
theorem unify_complete :
  ∀ (ty1 ty2 : type), ¬ orth_ty ty1 ty2 ↔ IS_SOME (unify ty1 ty2) := by
  intro t u
  have h := normalise_tyvars_rec_chr_diff2 t u (chr 'a') (chr 'b') (by decide)
  rw [orth_ty_normalise t u (chr 'a') (chr 'b'),← unifiable_orth_ty_equiv _ _ h,unify_types_complete]
  simp only [unify]
  generalize unify_types _ [] = o
  cases o <;> simp [IS_SOME]

/- HOL4: ∀ty1 ty2. unify ty1 ty2 = NONE ⇔ ty1 # ty2 -/
theorem unify_complete' :
  ∀ (ty1 ty2 : type), unify ty1 ty2 = none ↔ orth_ty ty1 ty2 := by
  intro t u
  have h := unify_complete t u
  cases e : unify t u <;> simp [e,IS_SOME] at h ⊢ <;> assumption

/- HOL4: !t s a ty. TYPE_SUBST s (Tyvar a) = TYPE_SUBST s ty
  ==> TYPE_SUBST ((TYPE_SUBST s ty, Tyvar a)::s) t = TYPE_SUBST s t -/
theorem TYPE_SUBST_Tyvar_eq :
  ∀ (t : type) (s : Subst) (a : mlstring) (ty : type), TYPE_SUBST s (Tyvar a) = TYPE_SUBST s ty →
    TYPE_SUBST ((TYPE_SUBST s ty, Tyvar a) :: s) t = TYPE_SUBST s t := by
  intro t s a u h
  apply (TYPE_SUBST_tyvars ..).mpr
  intro x _
  by_cases e : a = x
  · subst x; simpa [TYPE_SUBST,REV_ASSOCD] using h
  · simp [REV_ASSOCD,e]

/- HOL4: !t ty a. ~MEM a (tyvars ty) ==> ~MEM a (tyvars (TYPE_SUBST [(ty,Tyvar a)] t)) -/
theorem MEM_tyvars_MEM_tyvars_TYPE_SUBST :
  ∀ (t ty : type) (a : mlstring), ¬ MEM a (tyvars ty) → ¬ MEM a (tyvars (TYPE_SUBST [(ty, Tyvar a)] t)) := by
  exact fun t u a h g => (Aux.subst_vars h t g).1 rfl

/- HOL4: !l ls a ty. ~MEM a (tyvars ty) /\ ls = (MAP (TYPE_SUBST [(ty,Tyvar a)] ## TYPE_SUBST [(ty,Tyvar a)]) l)
  ==> EVERY (λx. ~MEM a (tyvars x)) (MAP FST ls) /\ EVERY (λx. ~MEM a (tyvars x)) (MAP SND ls) -/
theorem MEM_tyvars_MEM_tyvars_TYPE_SUBST_list :
  ∀ (l ls : Subst) (a : mlstring) (ty : type), ¬ MEM a (tyvars ty) ∧
    ls = MAP (Prod.map (TYPE_SUBST [(ty, Tyvar a)]) (TYPE_SUBST [(ty, Tyvar a)])) l →
    EVERY (fun (x : type) => ¬ MEM a (tyvars x)) (MAP Prod.fst ls) ∧
    EVERY (fun (x : type) => ¬ MEM a (tyvars x)) (MAP Prod.snd ls) := by
  rintro l _ a t ⟨h,rfl⟩
  constructor <;> rw [every_iff] <;> intro x hx <;> obtain ⟨_,g,rfl⟩ := List.mem_map.mp hx <;> obtain ⟨p,_,rfl⟩ := List.mem_map.mp g <;> apply MEM_tyvars_MEM_tyvars_TYPE_SUBST _ _ _ h

/- HOL4: !a ty. ~MEM a (tyvars ty) ==> !t s. ~MEM a (tyvars t)
  ==> TYPE_SUBST [(ty,Tyvar a)] (TYPE_SUBST s t) = TYPE_SUBST (MAP (TYPE_SUBST [(ty,Tyvar a)] ## I) s) t -/
theorem TYPE_SUBST_special_tup_simp :
  ∀ (a : mlstring) (ty : type), ¬ MEM a (tyvars ty) → (∀ (t : type) (s : Subst), ¬ MEM a (tyvars t) →
    TYPE_SUBST [(ty, Tyvar a)] (TYPE_SUBST s t) = TYPE_SUBST (MAP (Prod.map (TYPE_SUBST [(ty,
    Tyvar a)]) id) s) t) := by
  intro a u _ t s h
  rw [TYPE_SUBST_compose]
  simpa using TYPE_SUBST_reduce (MAP (Prod.map (TYPE_SUBST [(u,Tyvar a)]) id) s) [] t a u h

/- HOL4: !s a. TYPE_SUBST ((TYPE_SUBST s (Tyvar a),Tyvar a)::s) = TYPE_SUBST s -/
theorem TYPE_SUBST_triv_eq :
  ∀ (s : Subst) (a : mlstring), TYPE_SUBST ((TYPE_SUBST s (Tyvar a), Tyvar a) :: s) = TYPE_SUBST s := by
  exact fun s a => funext fun t => TYPE_SUBST_Tyvar_eq t s a _ rfl

/- HOL4: !s a ty t t'. ~MEM a (tyvars ty) /\ (TYPE_SUBST s (Tyvar a) = TYPE_SUBST s ty)
  /\ (TYPE_SUBST s t = TYPE_SUBST s t')
  ==> TYPE_SUBST s (TYPE_SUBST [(ty,Tyvar a)] t) = TYPE_SUBST s (TYPE_SUBST [(ty,Tyvar a)] t') -/
theorem TYPE_SUBST_eq_imp :
  ∀ (s : Subst) (a : mlstring) (ty t t' : type), ¬ MEM a (tyvars ty) ∧
    TYPE_SUBST s (Tyvar a) = TYPE_SUBST s ty ∧ TYPE_SUBST s t = TYPE_SUBST s t' →
    TYPE_SUBST s (TYPE_SUBST [(ty, Tyvar a)] t) = TYPE_SUBST s (TYPE_SUBST [(ty, Tyvar a)] t') := by
  rintro s a u t t' ⟨_,e,g⟩
  have h := TYPE_SUBST_eating s u a e.symm
  exact (congrFun h t).trans (g.trans (congrFun h t').symm)

/- HOL4: !ctxt. orth_ctxt ctxt = orth_ctxt_compute ctxt -/
theorem orth_ctxt_compute_eq :
  ∀ (ctxt : List update), orth_ctxt ctxt ↔ orth_ctxt_compute ctxt := by
  intro c
  rw [orth_ctxt_compute]
  simp only [every_iff]
  constructor
  · rintro ⟨a,b⟩ u p v q
    cases u <;> cases v <;> try trivial
    · rintro ⟨n,t⟩ m ⟨k,s⟩ h e rfl
      rw [unify_complete']
      exact (a _ _ _ _ _ _ _ _ _ _ p q m h e).resolve_left (fun f => f rfl)
    · intro h
      rw [unify_complete']
      exact b _ _ _ _ _ _ _ _ p q h
  · intro h
    constructor
    · intro o u l k p q n m t s a b f g e
      by_cases w : n = m
      · exact .inr ((unify_complete' ..).mp (h _ a _ b _ f _ g e w))
      · exact .inl w
    · intro n m p q a b r s f g e
      exact (unify_complete' ..).mp (h _ f _ g e)

/- HOL4: !orig_l. instance_subst_inv orig_l orig_l [] [] -/
theorem instance_subst_inv_init :
  ∀ (orig_l : Subst), instance_subst_inv orig_l orig_l [] [] := by
  intro l
  unfold instance_subst_inv
  dsimp only
  have src (a b : type) (h : (a,b) ∈ l) :
      ∃ x y p, (x,y) ∈ l ∧ subtype_at x p = some a ∧ subtype_at y p = some b :=
    ⟨a,b,[],h,by rw [subtype_at],by rw [subtype_at]⟩
  refine ⟨src,?_,?_,trivial,trivial,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro x y p h _ _
    exact .inl ⟨[],p,.inl rfl,by simp [subtype_at,IS_SOME,THE,h]⟩
  · rintro ⟨v,h⟩; exact ⟨v,h⟩
  · simp
  · simp
  · simp
  · simp
  · simp
  · intro x y p a h _; exact .inl ⟨[],p,rfl,by simp [subtype_at,IS_SOME,THE,h]⟩
  · intro x y p a h _; exact .inl ⟨[],p,rfl,by simp [subtype_at,IS_SOME,THE,h]⟩
  · intro x y p a h _ _; exact .inr ⟨[],p,rfl,by simp [subtype_at,IS_SOME,THE,h]⟩
  · intro x y p h _ _; exact ⟨[],p,rfl,by simp [subtype_at,IS_SOME,THE,h]⟩
  · intro x y p a b h _ _ _ _; exact ⟨[],p,rfl,by simp [subtype_at,IS_SOME,THE,h]⟩

/- HOL4: ∀l sigma sigma' e e'.
        instance_subst_inv l [] sigma e
        /\ instance_subst [] sigma e = SOME (sigma',e')
        ==> instance_subst_inv l [] sigma' e' -/
theorem instance_subst_inv_pres1 :
  ∀ (l sigma sigma' : Subst) (e e' : List mlstring), instance_subst_inv l [] sigma e ∧
    instance_subst [] sigma e = some (sigma', e') → instance_subst_inv l [] sigma' e' := by
  rintro l s r e f ⟨h,k⟩
  rw [instance_subst] at k
  cases k; exact h

/- HOL4: !y a b sigma x p. ~MEM (Tyvar b) (MAP SND sigma) /\
  subtype_at (TYPE_SUBST ((Tyvar a,Tyvar b)::sigma) y) p ≠ subtype_at (TYPE_SUBST sigma y) p
  ==> IS_SOME (subtype_at (TYPE_SUBST sigma y) p)
  /\ IS_SOME (subtype_at (TYPE_SUBST ((Tyvar a,Tyvar b)::sigma) y) p)
  /\ IS_SOME (subtype_at y p) -/
theorem subtype_at_TYPE_SUBST_ineq {α : Type} [Nonempty α] :
  ∀ (y : type) (a b : mlstring) (sigma : Subst) (x : α) (p : Path), ¬ MEM (Tyvar b) (MAP Prod.snd sigma) ∧
    subtype_at (TYPE_SUBST ((Tyvar a, Tyvar b) :: sigma) y) p ≠ subtype_at (TYPE_SUBST sigma y) p →
    IS_SOME (subtype_at (TYPE_SUBST sigma y) p) ∧
    IS_SOME (subtype_at (TYPE_SUBST ((Tyvar a, Tyvar b) :: sigma) y) p) ∧ IS_SOME (subtype_at y p) := by
  rintro y a b s x p ⟨h,k⟩
  induction p generalizing y with
  | nil => simp [subtype_at,IS_SOME]
  | cons u p ih =>
    obtain ⟨n,i⟩ := u
    cases y with
    | Tyvar v =>
      by_cases e : v = b
      · subst v
        have g := REV_ASSOCD_NOT_MEM_drop _ _ h
        simp [TYPE_SUBST,REV_ASSOCD,g,subtype_at] at k
      · simp [TYPE_SUBST,REV_ASSOCD,e,Ne.symm e] at k
    | Tyapp t l =>
      simp only [TYPE_SUBST,subtype_at,MAP,List.length_map] at k ⊢
      split at k
      · rename_i g
        simp only [if_pos g] at *
        rw [← TYPE_SUBST_EL l _ _ g.2,← TYPE_SUBST_EL l _ _ g.2] at k
        simpa only [TYPE_SUBST_EL l _ _ g.2,MAP] using ih _ k
      · contradiction

/- HOL4: !x p q. is_subtype_leaf x p /\ is_subtype_leaf x (p++q) ==> q = [] -/
theorem is_subtype_leafs_imp :
  ∀ (x : type) (p q : Path), is_subtype_leaf x p ∧ is_subtype_leaf x (p ++ q) → q = [] := by
  rintro x p q ⟨h,g⟩; exact null_nil.mp (((is_subtype_leaf_def' ..).mp h q).mp g.1)

/- HOL4: !x y. IS_SOME x /\ (THE x = y) ==> x = SOME y -/
theorem IS_SOME_THE {α : Type} [Nonempty α] :
  ∀ (x : Option α) (y : α), IS_SOME x ∧ THE x = y → x = some y := by
  intro x y; cases x <;> simp [THE,IS_SOME]

/- HOL4: ∀a b l sigma e.
      (¬MEM (Tyvar a,Tyvar b) sigma ∧ ¬MEM (Tyvar b) (MAP SND sigma) ∧
      a ≠ b ∧ ¬MEM b e ⇒
      ∀sigma' orig_l e'.
          instance_subst_inv orig_l l ((Tyvar a,Tyvar b)::sigma) e ∧
          instance_subst l ((Tyvar a,Tyvar b)::sigma) e = SOME (sigma',e') ⇒
          instance_subst_inv orig_l [] sigma' e') ∧
      (¬MEM (Tyvar a,Tyvar b) sigma ∧ ¬MEM (Tyvar b) (MAP SND sigma) ∧ a = b ⇒
      ∀sigma' orig_l e'.
          instance_subst_inv orig_l l sigma (a::e) ∧
          instance_subst l sigma (a::e) = SOME (sigma',e') ⇒
          instance_subst_inv orig_l [] sigma' e') ∧
      (MEM (Tyvar a,Tyvar b) sigma ⇒
      ∀sigma' orig_l e'.
          instance_subst_inv orig_l l sigma e ∧
          instance_subst l sigma e = SOME (sigma',e') ⇒
          instance_subst_inv orig_l [] sigma' e') ⇒
      ∀sigma' orig_l e'.
          instance_subst_inv orig_l ((Tyvar a,Tyvar b)::l) sigma e ∧
          instance_subst ((Tyvar a,Tyvar b)::l) sigma e = SOME (sigma',e') ⇒
          instance_subst_inv orig_l [] sigma' e' -/
end overloading_holSyntaxExtra

namespace Aux.M14PartA
open HOL mlstring holSyntaxLib overloading_holSyntax overloading_holSyntaxExtra

theorem varPath {y : type} {p q : Path} {a : mlstring}
    (u : subtype_at y p = some (Tyvar a)) (v : IS_SOME (subtype_at y (p ++ q))) : q = [] := by
  rw [at_append,u,Option.bind_some,subtype_at_Tyvar,null_nil] at v
  exact v

theorem changedLeaf {y : type} {p : Path} {s : Subst} {a : mlstring} {d : type}
    (f : is_subtype_leaf (TYPE_SUBST s y) p)
    (k : subtype_at (TYPE_SUBST ((d,Tyvar a)::s) y) p ≠ subtype_at (TYPE_SUBST s y) p) :
    ∃ q r, p = q ++ r ∧ subtype_at y q = some (Tyvar a) := by
  induction p generalizing y with
  | nil =>
    cases y with
    | Tyvar b =>
      by_cases e : a = b
      · subst b; exact ⟨[],[],rfl,rfl⟩
      · simp [TYPE_SUBST,REV_ASSOCD,e] at k
    | Tyapp b l =>
      cases l with
      | nil => simp [TYPE_SUBST,MAP] at k
      | cons x xs =>
        have z := (f.2 [(b,0)]).mp (by simp)
        simp [subtype_at,TYPE_SUBST,MAP,IS_NONE] at z
  | cons z p i =>
    obtain ⟨n,j⟩ := z
    cases y with
    | Tyvar b =>
      by_cases e : a = b
      · subst b; exact ⟨[],_,rfl,rfl⟩
      · simp [TYPE_SUBST,REV_ASSOCD,e] at k
    | Tyapp b l =>
      simp only [TYPE_SUBST,subtype_at,MAP,List.length_map] at k
      split at k
      · rename_i g
        rw [← TYPE_SUBST_EL l _ _ g.2,← TYPE_SUBST_EL l _ _ g.2] at k
        have h : is_subtype_leaf (TYPE_SUBST s (EL j l)) p := by
          rw [TYPE_SUBST_EL _ _ _ g.2]
          simpa only [is_subtype_leaf,List.cons_append,TYPE_SUBST,MAP,subtype_at,List.length_map,if_pos g] using f
        obtain ⟨q,r,e,w⟩ := i h k
        exact ⟨(n,j)::q,r,by simp [e],by simp [subtype_at,g,w]⟩
      · contradiction

theorem instVarStep {o l s : Subst} {e : List mlstring} {b : mlstring} {d : type}
    (inv : instance_subst_inv o ((d,Tyvar b)::l) s e)
    {s' : Subst} {e' : List mlstring}
    (step : (s' = s ∧ e' = e ∧ (d,Tyvar b) ∈ s) ∨
      (s' = s ∧ e' = b::e ∧ d = Tyvar b ∧ Tyvar b ∉ s.map Prod.snd) ∨
      (s' = (d,Tyvar b)::s ∧ e' = e ∧ d ≠ Tyvar b ∧ Tyvar b ∉ s.map Prod.snd ∧ b ∉ e)) :
    instance_subst_inv o l s' e' := by
  rcases inv with ⟨src,cov,slv,nd,ni,dom,de,ed,es,ss,v,t,i,f,g⟩
  have sm : s ⊆ s' := by rcases step with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;> simp
  have em : e ⊆ e' := by rcases step with ⟨_,rfl,_⟩|⟨_,rfl,_⟩|⟨_,rfl,_⟩ <;> simp
  have ds : (d,Tyvar b) ∈ s' ∨ (d = Tyvar b ∧ b ∈ e') := by
    rcases step with ⟨rfl,_,m⟩|⟨_,rfl,h,_⟩|⟨rfl,_⟩
    · exact .inl m
    · exact .inr ⟨h,.head _⟩
    · exact .inl (.head _)
  have head := src d (Tyvar b) (.head _)
  have dom' : ∀ a, a ∈ e' → Tyvar a ∉ s'.map Prod.snd := by
    rcases step with ⟨rfl,rfl,_⟩|⟨rfl,rfl,_,m⟩|⟨rfl,rfl,_,_,h⟩ <;>
      (try simp only [List.mem_cons,List.map_cons]) <;> grind
  have splitWork (x y : type) (p : Path)
      (m : ∃ q r, p = q ++ r ∧ IS_SOME (subtype_at x q) ∧ (THE (subtype_at x q),THE (subtype_at y q)) ∈ (d,Tyvar b)::l)
      (hy : IS_SOME (subtype_at y p)) :
      (∃ q r, p = q ++ r ∧ IS_SOME (subtype_at x q) ∧ (THE (subtype_at x q),THE (subtype_at y q)) ∈ l) ∨
      (subtype_at x p = some d ∧ subtype_at y p = some (Tyvar b)) := by
    obtain ⟨q,r,rfl,hx,u⟩ := m
    rcases List.mem_cons.mp u with u|u
    · obtain ⟨a,c⟩ := Prod.mk.inj u
      have yq := IS_SOME_THE _ _ ⟨subtype_at_IS_SOME_parent _ _ _ hy,c⟩
      have z := varPath yq hy
      subst r
      right; rw [List.append_nil]; exact ⟨IS_SOME_THE _ _ ⟨hx,a⟩,yq⟩
    · exact .inl ⟨q,r,rfl,hx,u⟩
  have splitBoth (x y : type) (p : Path)
      (m : ∃ q r, p = q ++ r ∧ IS_SOME (subtype_at x q) ∧ IS_SOME (subtype_at y q) ∧
        (THE (subtype_at x q),THE (subtype_at y q)) ∈ (d,Tyvar b)::l)
      (hy : IS_SOME (subtype_at y p)) :
      (∃ q r, p = q ++ r ∧ IS_SOME (subtype_at x q) ∧ IS_SOME (subtype_at y q) ∧
        (THE (subtype_at x q),THE (subtype_at y q)) ∈ l) ∨
      (subtype_at x p = some d ∧ subtype_at y p = some (Tyvar b)) := by
    obtain ⟨q,r,rfl,hx,_,u⟩ := m
    rcases splitWork x y _ ⟨q,r,rfl,hx,u⟩ hy with ⟨a,c,h,j,k⟩|w
    · rw [h] at hy
      exact .inl ⟨a,c,h,j,subtype_at_IS_SOME_parent _ _ _ hy,k⟩
    · exact .inr w
  refine ⟨fun a c m => src a c (.tail _ m),?_,?_,?_,?_,?_,dom',fun a m h => dom' a h m,?_,?_,?_,?_,?_,?_,?_⟩
  · intro x y p m hx hy
    rcases cov x y p m hx hy with ⟨q,r,h,k,j,u⟩|⟨q,r,a,h,k,j,u⟩|⟨q,r,a,h,k,u⟩
    · rcases List.mem_cons.mp u with u|u
      · obtain ⟨a,c⟩ := Prod.mk.inj u
        have yq := IS_SOME_THE _ _ ⟨j,c⟩
        rcases ds with ds|⟨rfl,w⟩
        · exact .inr (.inl ⟨q,r,b,h,yq,k,by rw [a]; exact ds⟩)
        · have xq := IS_SOME_THE _ _ ⟨k,a⟩
          exact .inr (.inr ⟨q,r,b,h,xq.trans yq.symm,.inr ⟨xq,w⟩⟩)
      · exact .inl ⟨q,r,h,k,j,u⟩
    · exact .inr (.inl ⟨q,r,a,h,k,j,sm u⟩)
    · exact .inr (.inr ⟨q,r,a,h,k,u.imp_right (fun z => ⟨z.1,em z.2⟩)⟩)
  · intro h
    obtain ⟨w,u⟩ := slv h
    rw [EVERY] at u
    refine ⟨w,?_⟩
    rcases step with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩
    · exact u.2
    · exact u.2
    · have a : d = TYPE_SUBST (s ++ w) (Tyvar b) := u.1
      change EVERY _ l
      simp only [List.cons_append]
      have eq : TYPE_SUBST ((d,Tyvar b)::(s ++ w)) = TYPE_SUBST (s ++ w) := by
        conv => lhs; rw [a]
        exact TYPE_SUBST_triv_eq _ _
      rw [eq]; exact u.2
  · rcases step with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_,_,m,_⟩
    · exact nd
    · exact nd
    · exact ⟨m,nd⟩
  · rcases step with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_,h,_⟩
    · exact ni
    · exact ni
    · exact ⟨h,ni⟩
  · intro x m
    rcases step with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩
    · exact dom _ m
    · exact dom _ m
    · rcases List.mem_cons.mp m with rfl|m
      · exact ⟨_,rfl⟩
      · exact dom _ m
  · intro a m
    rcases step with ⟨_,rfl,_⟩|⟨_,rfl,rfl,_⟩|⟨_,rfl,_⟩
    · exact es _ m
    · rcases List.mem_cons.mp m with rfl|m
      · exact head
      · exact es _ m
    · exact es _ m
  · intro a c m
    rcases step with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩
    · exact ss _ _ m
    · exact ss _ _ m
    · rcases List.mem_cons.mp m with m|m
      · cases m; exact head
      · exact ss _ _ m
  · intro x y p a m hy
    rcases v _ _ _ _ m hy with w|⟨h,u⟩|h
    · rcases splitWork x y p w (by simp [hy,IS_SOME]) with w|⟨hx,j⟩
      · exact .inl w
      · rw [hy] at j; cases j
        rcases ds with h|⟨h,_⟩
        · right; left; simpa [hx,IS_SOME,THE] using h
        · right; right; rw [hx,hy,h]
    · exact .inr (.inl ⟨h,sm u⟩)
    · exact .inr (.inr h)
  · intro x y p a m hy
    rcases t _ _ _ _ m hy with w|h
    · rcases splitWork x y p w (by simp [hy,IS_SOME]) with w|⟨_,j⟩
      · exact .inl w
      · rw [hy] at j; cases j
    · exact .inr h
  · intro x y p a m hx hy
    rcases i _ _ _ _ m hx hy with h|w
    · exact .inl (em h)
    rcases splitBoth x y p w (by simp [hy,IS_SOME]) with w|⟨h,j⟩
    · exact .inr w
    rw [hy] at j; cases j
    rw [hx] at h; cases h
    rcases step with ⟨_,_,u⟩|⟨_,rfl,_⟩|⟨_,_,ne,_⟩
    · exact False.elim ((every_iff.mp ni _ u) rfl)
    · exact .inl (.head _)
    · contradiction
  · intro x y p m ne leaf
    by_cases h : subtype_at x p = subtype_at (TYPE_SUBST s y) p
    · rcases step with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_,dn,bn,be⟩
      · contradiction
      · contradiction
      have ly : is_subtype_leaf (TYPE_SUBST s y) p := by
        refine ⟨h ▸ leaf.1,fun r => ?_⟩
        rw [← subtype_at_eqs_imp _ _ _ _ r h]; exact leaf.2 r
      obtain ⟨q,r,rfl,hy⟩ := changedLeaf (d := d) (a := b) ly (fun e => ne (h.trans e.symm))
      have old := subtype_at_TYPE_SUBST y q s _ hy
      rw [TYPE_SUBST,REV_ASSOCD_NOT_MEM_drop _ _ bn] at old
      have rr := varPath old ly.1
      subst r; rw [List.append_nil] at h ⊢
      have hx := h.trans old
      obtain w := (i _ _ _ _ m hx hy).resolve_left be
      rcases splitBoth x y q w (by simp [hy,IS_SOME]) with w|⟨j,_⟩
      · exact w
      · exact False.elim (dn (Option.some.inj (j.symm.trans hx)))
    · obtain ⟨q,r,rfl,hx,hy,w⟩ := f _ _ _ m h leaf
      rcases List.mem_cons.mp w with u|u
      · obtain ⟨a,j⟩ := Prod.mk.inj u
        have yy := IS_SOME_THE _ _ ⟨hy,j⟩
        have xx := IS_SOME_THE _ _ ⟨hx,a⟩
        have sy : TYPE_SUBST s' (Tyvar b) = d := by
          rcases step with ⟨rfl,_,u⟩|⟨rfl,_,rfl,n⟩|⟨rfl,_⟩
          · rw [TYPE_SUBST]; exact lookup_of_mem nd u
          · rw [TYPE_SUBST,REV_ASSOCD_NOT_MEM_drop _ _ n]
          · simp [TYPE_SUBST,REV_ASSOCD]
        exact False.elim (ne (subtype_at_eqs_imp _ _ _ _ _ (by rw [xx,subtype_at_TYPE_SUBST _ _ s' _ yy,sy])))
      · exact ⟨q,r,rfl,hx,hy,u⟩
  · intro x y p a c m hx hy n k
    have ns : Tyvar c ∉ s.map Prod.snd := fun h => k (List.map_subset _ sm h)
    rcases splitBoth x y p (g _ _ _ _ _ m hx hy n ns) (by simp [hy,IS_SOME]) with w|⟨j,r⟩
    · exact w
    rw [hy] at r; cases r
    rw [hx] at j; cases j
    rcases ds with u|u
    · exact False.elim (k (List.mem_map.mpr ⟨_,u,rfl⟩))
    · exact False.elim (n u.1)

end Aux.M14PartA

namespace overloading_holSyntaxExtra
open HOL mlstring holSyntaxLib overloading_holSyntax _root_.Aux.M14PartA

theorem instance_subst_inv_pres2 :
  ∀ (a b : mlstring) (l sigma : Subst) (e : List mlstring), (¬ MEM (Tyvar a, Tyvar b) sigma ∧
    ¬ MEM (Tyvar b) (MAP Prod.snd sigma) ∧ a ≠ b ∧
    ¬ MEM b e → (∀ (sigma' orig_l : Subst) (e' : List mlstring), instance_subst_inv orig_l l ((Tyvar a,
    Tyvar b) :: sigma) e ∧ instance_subst l ((Tyvar a, Tyvar b) :: sigma) e = some (sigma', e') →
    instance_subst_inv orig_l [] sigma' e')) ∧ (¬ MEM (Tyvar a, Tyvar b) sigma ∧
    ¬ MEM (Tyvar b) (MAP Prod.snd sigma) ∧ a = b →
    (∀ (sigma' orig_l : Subst) (e' : List mlstring), instance_subst_inv orig_l l sigma (a :: e) ∧
    instance_subst l sigma (a :: e) = some (sigma', e') → instance_subst_inv orig_l [] sigma' e')) ∧
    (MEM (Tyvar a, Tyvar b) sigma → (∀ (sigma' orig_l : Subst) (e' : List mlstring),
    instance_subst_inv orig_l l sigma e ∧ instance_subst l sigma e = some (sigma', e') →
    instance_subst_inv orig_l [] sigma' e')) → (∀ (sigma' orig_l : Subst) (e' : List mlstring),
    instance_subst_inv orig_l ((Tyvar a, Tyvar b) :: l) sigma e ∧
    instance_subst ((Tyvar a, Tyvar b) :: l) sigma e = some (sigma', e') →
    instance_subst_inv orig_l [] sigma' e') := by
  rintro a b l s e ⟨new,idn,old⟩ s' o e' ⟨h,r⟩
  rw [instance_subst] at r
  split at r
  · rename_i m
    exact old m _ _ _ ⟨instVarStep h (.inl ⟨rfl,rfl,m⟩),r⟩
  · rename_i m
    split at r
    · contradiction
    rename_i n
    split at r
    · subst a
      exact idn ⟨m,n,rfl⟩ _ _ _ ⟨instVarStep h (.inr (.inl ⟨rfl,rfl,rfl,n⟩)),r⟩
    · rename_i d
      split at r
      · rename_i k
        exact new ⟨m,n,d,k⟩ _ _ _ ⟨instVarStep h (.inr (.inr ⟨rfl,rfl,by simp [d],n,k⟩)),r⟩
      · contradiction

/- HOL4: ∀m l n l' ls sigma e.
       (m = n ∧ LENGTH l = LENGTH l' ⇒
        ∀sigma' orig_l e'.
            instance_subst_inv orig_l (ZIP (l,l') ⧺ ls) sigma e ∧
            instance_subst (ZIP (l,l') ⧺ ls) sigma e = SOME (sigma',e') ⇒
            instance_subst_inv orig_l [] sigma' e') ⇒
       ∀sigma' orig_l e'.
           instance_subst_inv orig_l ((Tyapp m l,Tyapp n l')::ls) sigma e ∧
           instance_subst ((Tyapp m l,Tyapp n l')::ls) sigma e =
           SOME (sigma',e') ⇒
           instance_subst_inv orig_l [] sigma' e' -/
end overloading_holSyntaxExtra

namespace Aux.M14PartA
open HOL mlstring holSyntaxLib overloading_holSyntax overloading_holSyntaxExtra

theorem zipChild {l r : List type} {i : Nat} (h : i < l.length) (k : i < r.length) :
    (EL i l, EL i r) ∈ ZIP (l,r) := by
  induction l generalizing r i with
  | nil => simp at h
  | cons a l ih =>
    cases r with
    | nil => simp at k
    | cons b r =>
      cases i with
      | zero => simp [ZIP,EL,HD]
      | succ i => simp [ZIP,EL,TL,ih (Nat.lt_of_succ_lt_succ h) (Nat.lt_of_succ_lt_succ k)]

theorem instAppStep {o s l : Subst} {e : List mlstring} {n : mlstring} {a b : List type}
    (len : a.length = b.length)
    (h : instance_subst_inv o ((Tyapp n a,Tyapp n b)::l) s e) :
    instance_subst_inv o (ZIP (a,b) ++ l) s e := by
  rcases h with ⟨src,cov,slv,nd,ni,d,g,k,es,ss,v,t,i,f,w⟩
  let L := ZIP (a,b) ++ l
  let W := fun (x y : type) (p : Path) => IS_SOME (subtype_at x p) ∧ IS_SOME (subtype_at y p) ∧
    (THE (subtype_at x p),THE (subtype_at y p)) ∈ L
  have child {x y : type} {q : Path} (u : subtype_at x q = some (Tyapp n a))
      (v : subtype_at y q = some (Tyapp n b)) (j : Nat) (m : j < a.length) :
      W x y (q ++ [(n,j)]) := by
    have r : j < b.length := by omega
    simp only [W,at_append,u,v,Option.bind_some,subtype_at,m,r,and_self,if_true,THE,IS_SOME]
    exact ⟨trivial,trivial,List.mem_append.mpr (.inl (zipChild m r))⟩
  have above (x y : type) (p : Path) (hx : IS_SOME (subtype_at x p))
      (j : ∃ q r, p = q ++ r ∧ IS_SOME (subtype_at x q) ∧ IS_SOME (subtype_at y q) ∧
        (THE (subtype_at x q),THE (subtype_at y q)) ∈ (Tyapp n a, Tyapp n b)::l) :
      (∃ q r, p = q ++ r ∧ W x y q) ∨
        (subtype_at x p = some (Tyapp n a) ∧ subtype_at y p = some (Tyapp n b)) := by
    obtain ⟨q,r,rfl,h1,h2,m⟩ := j
    rcases List.mem_cons.mp m with u|u
    · obtain ⟨j,k⟩ := Prod.mk.inj u
      have xq := IS_SOME_THE _ _ ⟨h1,j⟩
      have yq := IS_SOME_THE _ _ ⟨h2,k⟩
      cases r with
      | nil => right; simpa using And.intro xq yq
      | cons z r =>
        obtain ⟨c,i⟩ := z
        rw [at_append,xq,Option.bind_some,subtype_at] at hx
        split at hx
        · rename_i m; obtain ⟨rfl,lt⟩ := m
          exact .inl ⟨_,r,by simp,child xq yq i lt⟩
        · contradiction
    · exact .inl ⟨_,_,rfl,h1,h2,List.mem_append.mpr (.inr u)⟩
  have weak (x y : type) (p : Path) (hy : IS_SOME (subtype_at y p))
      (j : ∃ q r, p = q ++ r ∧ IS_SOME (subtype_at x q) ∧
        (THE (subtype_at x q),THE (subtype_at y q)) ∈ (Tyapp n a, Tyapp n b)::l) :
      (∃ q r, p = q ++ r ∧ IS_SOME (subtype_at x q) ∧
        (THE (subtype_at x q),THE (subtype_at y q)) ∈ L) ∨
        (subtype_at x p = some (Tyapp n a) ∧ subtype_at y p = some (Tyapp n b)) := by
    obtain ⟨q,r,rfl,h1,m⟩ := j
    rcases List.mem_cons.mp m with u|u
    · obtain ⟨j,k⟩ := Prod.mk.inj u
      have xq := IS_SOME_THE _ _ ⟨h1,j⟩
      have yq := IS_SOME_THE _ _ ⟨subtype_at_IS_SOME_parent _ _ _ hy,k⟩
      cases r with
      | nil => right; simpa using And.intro xq yq
      | cons z r =>
        obtain ⟨c,i⟩ := z
        rw [at_append,yq,Option.bind_some,subtype_at] at hy
        split at hy
        · rename_i m; obtain ⟨rfl,lt⟩ := m
          have j := child xq yq i (by omega)
          exact .inl ⟨_,r,by simp,j.1,j.2.2⟩
        · contradiction
    · exact .inl ⟨_,_,rfl,h1,List.mem_append.mpr (.inr u)⟩
  refine ⟨?_,?_,?_,nd,ni,d,g,k,es,ss,?_,?_,?_,?_,?_⟩
  · intro x y m
    rcases List.mem_append.mp m with m|m
    · obtain ⟨i,h1,h2,rfl,rfl⟩ := zipAt m
      obtain ⟨u,v,p,j,hx,hy⟩ := src _ _ (.head _)
      exact ⟨u,v,p ++ [(n,i)],j,by simp [at_append,hx,subtype_at,h1],by simp [at_append,hy,subtype_at,h2]⟩
    · exact src _ _ (.tail _ m)
  · intro x y p m hx hy
    rcases cov x y p m hx hy with ⟨q,r,h,h1,h2,u⟩|rest
    · rcases List.mem_cons.mp u with j|j
      · obtain ⟨z,c⟩ := Prod.mk.inj j
        have xq := IS_SOME_THE _ _ ⟨h1,z⟩
        have yq := IS_SOME_THE _ _ ⟨h2,c⟩
        have below (r) (eq : q = p ++ r) : ∃ q' r', q' = p ++ r' ∧ W x y q' ∨
            q' = p ++ r' ∧ subtype_at x q' = some (Tyapp n []) ∧ subtype_at y q' = some (Tyapp n []) := by
          by_cases k : 0 < a.length
          · exact ⟨_,r ++ [(n,0)],.inl ⟨by simp [eq],child xq yq 0 k⟩⟩
          · have aa : a = [] := List.eq_nil_of_length_eq_zero (by omega)
            have bb : b = [] := List.eq_nil_of_length_eq_zero (by omega)
            exact ⟨q,r,.inr ⟨eq,by rw [xq,aa],by rw [yq,bb]⟩⟩
        have rel : (∃ q r, p = q ++ r ∧ W x y q) ∨ (∃ r, q = p ++ r) := by
          rcases h with h|h
          · cases r with
              | nil => right; exact ⟨[],by simpa using h.symm⟩
              | cons pair r =>
                obtain ⟨cc,j⟩ := pair
                subst p
                rw [at_append,xq,Option.bind_some,subtype_at] at hx
                split at hx
                · rename_i m; obtain ⟨rfl,lt⟩ := m
                  exact .inl ⟨_,r,by simp,child xq yq j lt⟩
                · contradiction
          · exact .inr ⟨r,h⟩
        rcases rel with ⟨q,r,h,j⟩|⟨r,h⟩
        · exact .inl ⟨q,r,.inl h,j⟩
        rcases below r h with ⟨q,r,⟨h,j⟩|⟨h,u,v⟩⟩
        · exact .inl ⟨q,r,.inr h,j⟩
        · exact .inr (.inr ⟨q,r,n,.inr h,u.trans v.symm,.inl u⟩)
      · exact .inl ⟨q,r,h,h1,h2,List.mem_append.mpr (.inr j)⟩
    · exact .inr rest
  · intro h
    obtain ⟨u,j⟩ := slv h
    rw [EVERY] at j
    have eq : Tyapp n a = TYPE_SUBST (s ++ u) (Tyapp n b) := j.1
    rw [TYPE_SUBST] at eq
    refine ⟨u,every_iff.mpr ?_⟩
    rintro ⟨x,y⟩ m
    rcases List.mem_append.mp m with m|m
    · obtain ⟨i,hx,hy,rfl,rfl⟩ := zipAt m
      rw [(type.Tyapp.inj eq).2,← TYPE_SUBST_EL _ _ _ hy]
    · exact every_iff.mp j.2 _ m
  · intro x y p a m hy
    rcases v _ _ _ _ m hy with j|j
    · rcases weak x y p (by simp [hy,IS_SOME]) j with k|⟨_,k⟩
      · exact .inl k
      · rw [hy] at k; cases k
    · exact .inr j
  · intro x y p c m hy
    rcases t _ _ _ _ m hy with j|j
    · rcases weak x y p (by simp [hy,IS_SOME]) j with k|⟨u,k⟩
      · exact .inl k
      · rw [hy] at k; cases k
        have aa : a = [] := List.eq_nil_of_length_eq_zero len
        right; rwa [aa] at u
    · exact .inr j
  · intro x y p a m hx hy
    rcases i _ _ _ _ m hx hy with j|j
    · exact .inl j
    rcases above x y p (by simp [hx,IS_SOME]) j with u|⟨k,_⟩
    · exact .inr u
    · rw [hx] at k; cases k
  · intro x y p m ne leaf
    rcases above x y p leaf.1 (f _ _ _ m ne leaf) with u|⟨hx,hy⟩
    · exact u
    have aa : a = [] := by
      cases a with
      | nil => rfl
      | cons z zs =>
        have k := (leaf.2 [(n,0)]).mp (by simp)
        simp [at_append,hx,subtype_at,IS_NONE] at k
    have bb : b = [] := List.eq_nil_of_length_eq_zero (by simp [aa] at len; omega)
    exact False.elim (ne (by rw [hx,subtype_at_TYPE_SUBST _ _ s _ hy,aa,bb,TYPE_SUBST]; rfl))
  · intro x y p a c m hx hy n k
    rcases above x y p (by simp [hx,IS_SOME]) (w _ _ _ _ _ m hx hy n k) with u|⟨_,z⟩
    · exact u
    · rw [hy] at z; cases z

end Aux.M14PartA

namespace overloading_holSyntaxExtra
open HOL mlstring holSyntaxLib overloading_holSyntax _root_.Aux.M14PartA

theorem instance_subst_inv_pres3 :
  ∀ (m : mlstring) (l : List type) (n : mlstring) (l' : List type) (ls sigma : Subst) (e : List mlstring),
    (m = n ∧ LENGTH l = LENGTH l' → (∀ (sigma' orig_l : Subst) (e' : List mlstring),
    instance_subst_inv orig_l (ZIP (l, l') ++ ls) sigma e ∧
    instance_subst (ZIP (l, l') ++ ls) sigma e = some (sigma', e') →
    instance_subst_inv orig_l [] sigma' e')) → (∀ (sigma' orig_l : Subst) (e' : List mlstring),
    instance_subst_inv orig_l ((Tyapp m l, Tyapp n l') :: ls) sigma e ∧
    instance_subst ((Tyapp m l, Tyapp n l') :: ls) sigma e = some (sigma', e') →
    instance_subst_inv orig_l [] sigma' e') := by
  rintro m a n b l s e ih s' o e' ⟨v,h⟩
  rw [instance_subst] at h
  split at h
  · rename_i g; obtain ⟨rfl,len⟩ := g
    exact ih ⟨rfl,len⟩ _ _ _ ⟨instAppStep len v,h⟩
  · contradiction

/- HOL4: ∀v0 sigma e v3 sigma' e' sigma'' orig_l e''.
       instance_subst_inv orig_l ((Tyvar v0,Tyapp sigma e)::v3) sigma' e' ∧
       instance_subst ((Tyvar v0,Tyapp sigma e)::v3) sigma' e' =
       SOME (sigma'',e'') ⇒
       instance_subst_inv orig_l [] sigma'' e'' -/
theorem instance_subst_inv_pres4 :
  ∀ (v0 sigma : mlstring) (e : List type) (v3 sigma' : Subst) (e' : List mlstring) (sigma'' orig_l : Subst)
    (e'' : List mlstring), instance_subst_inv orig_l ((Tyvar v0, Tyapp sigma e) :: v3) sigma' e' ∧
    instance_subst ((Tyvar v0, Tyapp sigma e) :: v3) sigma' e' = some (sigma'', e'') →
    instance_subst_inv orig_l [] sigma'' e'' := by
  rintro a b c d s e r o f ⟨_,h⟩; rw [instance_subst] at h; contradiction

/- HOL4: !l f f'. (MAP f l <> MAP f' l) = ?x. MEM x l /\ (f x <> f' x) -/
theorem MAP_diff {α β : Type} [Nonempty α] [Nonempty β] :
  ∀ (l : List α) (f f' : α → β), MAP f l ≠ MAP f' l ↔ (∃ (x : α), MEM x l ∧ f x ≠ f' x) := by
  simp [MAP,List.map_inj_left,MEM]

/- HOL4: !x sigma a b.
  ~MEM (Tyvar a) (MAP SND sigma) /\
  TYPE_SUBST ((b,Tyvar a)::sigma) x <> TYPE_SUBST sigma x
  ==> ?q. subtype_at x q = SOME (Tyvar a) -/
theorem TYPE_SUBST_ineq_subtype_at :
  ∀ (x : type) (sigma : Subst) (a : mlstring) (b : type), ¬ MEM (Tyvar a) (MAP Prod.snd sigma) ∧
    TYPE_SUBST ((b, Tyvar a) :: sigma) x ≠ TYPE_SUBST sigma x → (∃ (q : Path), subtype_at x q = some (Tyvar a)) := by
  rintro x s a b ⟨_,h⟩
  rw [subtype_at_tyvars]
  exact Classical.byContradiction fun g => h (TYPE_SUBST_reduce_CONS _ _ _ _ g)

/- HOL4: !x p sigma a b.
  ~MEM (Tyvar a) (MAP SND sigma) /\
  subtype_at (TYPE_SUBST ((b,Tyvar a)::sigma) x) p <> subtype_at (TYPE_SUBST sigma x) p
  ==>
  IS_SOME (subtype_at (TYPE_SUBST ((b,Tyvar a)::sigma) x) p)
  /\ ?q r. (p = q++r \/ q=p++r) /\ subtype_at x q = SOME (Tyvar a) -/
theorem subtype_at_TYPE_SUBST_ineq_subtype_at :
  ∀ (x : type) (p : Path) (sigma : Subst) (a : mlstring) (b : type), ¬ MEM (Tyvar a) (MAP Prod.snd sigma) ∧
    subtype_at (TYPE_SUBST ((b, Tyvar a) :: sigma) x) p ≠ subtype_at (TYPE_SUBST sigma x) p →
    IS_SOME (subtype_at (TYPE_SUBST ((b, Tyvar a) :: sigma) x) p) ∧
    (∃ (q r : Path), (p = q ++ r ∨ q = p ++ r) ∧ subtype_at x q = some (Tyvar a)) := by
  rintro x p s a b ⟨h,k⟩
  induction p generalizing x with
  | nil =>
    simp [subtype_at] at k
    obtain ⟨q,r⟩ := TYPE_SUBST_ineq_subtype_at _ _ _ _ ⟨h,k⟩
    exact ⟨by simp [subtype_at,IS_SOME],q,q,.inr rfl,r⟩
  | cons u p ih =>
    obtain ⟨n,i⟩ := u
    cases x with
    | Tyvar v =>
      by_cases e : v = a
      · subst v
        have g := REV_ASSOCD_NOT_MEM_drop _ _ h
        simp [TYPE_SUBST,REV_ASSOCD,g,subtype_at] at k
        refine ⟨?_,[],_,.inl rfl,rfl⟩
        simp [TYPE_SUBST,REV_ASSOCD]; cases f : subtype_at b ((n,i)::p) <;> simp_all [IS_SOME]
      · simp [TYPE_SUBST,REV_ASSOCD,e,Ne.symm e] at k
    | Tyapp t l =>
      simp only [TYPE_SUBST,subtype_at,MAP,List.length_map] at k ⊢
      split at k
      · rename_i g
        simp only [if_pos g] at *
        rw [← TYPE_SUBST_EL l _ _ g.2,← TYPE_SUBST_EL l _ _ g.2] at k
        obtain ⟨w,q,r,v,f⟩ := ih _ k
        exact ⟨by simpa only [TYPE_SUBST_EL l _ _ g.2,MAP] using w,(n,i)::q,r,by simpa using v,by simp [subtype_at,g,f]⟩
      · contradiction

/- HOL4: !p q r s. p ++ q = r ++ s ==> p ≼ r \/ r ≼ p -/
theorem APPEND_EQ_APPEND_IS_PREFIX {α : Type} [Nonempty α] :
  ∀ (p q r s : List α), p ++ q = r ++ s → isPREFIX p r ∨ isPREFIX r p := by
  intro p
  induction p with
  | nil => simp [isPREFIX]
  | cons a p ih => intro q r s; cases r <;> simp [isPREFIX] <;> grind

/- HOL4: !x p q r s. is_subtype_leaf x p /\ IS_SOME (subtype_at x r)
  /\ p ++ q = r ++ s ==> r ≼ p -/
theorem is_subtype_leafs_init :
  ∀ (x : type) (p q r s : Path), is_subtype_leaf x p ∧ IS_SOME (subtype_at x r) ∧ p ++ q = r ++ s → isPREFIX r p := by
  rintro t p q r s ⟨h,g,e⟩
  have pref (l a : Path) : isPREFIX l (l ++ a) := by induction l <;> simp_all [isPREFIX]
  rcases List.append_eq_append_iff.mp e with ⟨a,ha,hb⟩|⟨a,ha,hb⟩
  · subst r
    have eq : a = [] := by
      apply Classical.byContradiction
      intro ne
      have k := (h.2 a).mp ne
      cases f : subtype_at t (p ++ a) <;> simp [f,IS_NONE,IS_SOME] at k g
    subst a; simpa using pref p []
  · subst p; exact pref _ _

/- HOL4: ∀m l a l' sigma e.
       (¬MEM (Tyapp m l,Tyvar a) sigma ∧ ¬MEM (Tyvar a) (MAP SND sigma) ∧
        ¬MEM a e ⇒
        ∀sigma' orig_l e'.
            instance_subst_inv orig_l l' ((Tyapp m l,Tyvar a)::sigma) e ∧
            instance_subst l' ((Tyapp m l,Tyvar a)::sigma) e =
            SOME (sigma',e') ⇒
            instance_subst_inv orig_l [] sigma' e') ∧
       (MEM (Tyapp m l,Tyvar a) sigma ⇒
        ∀sigma' orig_l e'.
            instance_subst_inv orig_l l' sigma e ∧
            instance_subst l' sigma e = SOME (sigma',e') ⇒
            instance_subst_inv orig_l [] sigma' e') ⇒
       ∀sigma' orig_l e'.
           instance_subst_inv orig_l ((Tyapp m l,Tyvar a)::l') sigma e ∧
           instance_subst ((Tyapp m l,Tyvar a)::l') sigma e =
           SOME (sigma',e') ⇒
           instance_subst_inv orig_l [] sigma' e' -/
theorem instance_subst_inv_pres5 :
  ∀ (m : mlstring) (l : List type) (a : mlstring) (l' sigma : Subst) (e : List mlstring), (¬ MEM (Tyapp m l,
    Tyvar a) sigma ∧ ¬ MEM (Tyvar a) (MAP Prod.snd sigma) ∧
    ¬ MEM a e → (∀ (sigma' orig_l : Subst) (e' : List mlstring), instance_subst_inv orig_l l' ((Tyapp m l,
    Tyvar a) :: sigma) e ∧ instance_subst l' ((Tyapp m l, Tyvar a) :: sigma) e = some (sigma', e') →
    instance_subst_inv orig_l [] sigma' e')) ∧ (MEM (Tyapp m l, Tyvar a) sigma →
    (∀ (sigma' orig_l : Subst) (e' : List mlstring), instance_subst_inv orig_l l' sigma e ∧
    instance_subst l' sigma e = some (sigma', e') → instance_subst_inv orig_l [] sigma' e')) →
    (∀ (sigma' orig_l : Subst) (e' : List mlstring), instance_subst_inv orig_l ((Tyapp m l,
    Tyvar a) :: l') sigma e ∧ instance_subst ((Tyapp m l, Tyvar a) :: l') sigma e = some (sigma', e') →
    instance_subst_inv orig_l [] sigma' e') := by
  rintro m l a r s e ⟨new,old⟩ s' o e' ⟨h,j⟩
  rw [instance_subst] at j
  split at j
  · rename_i k
    exact old k _ _ _ ⟨instVarStep h (.inl ⟨rfl,rfl,k⟩),j⟩
  · rename_i k
    split at j
    · rename_i n
      exact new ⟨k,n⟩ _ _ _ ⟨instVarStep h (.inr (.inr ⟨rfl,rfl,by simp,n⟩)),j⟩
    · contradiction

/- HOL4: !l sigma e sigma' orig_l e'.
  instance_subst_inv orig_l l sigma e
  /\ instance_subst l sigma e = SOME (sigma',e')
  ==> instance_subst_inv orig_l [] sigma' e' -/
theorem instance_subst_inv_pres :
  ∀ (l sigma : Subst) (e : List mlstring) (sigma' orig_l : Subst) (e' : List mlstring),
    instance_subst_inv orig_l l sigma e ∧ instance_subst l sigma e = some (sigma', e') →
    instance_subst_inv orig_l [] sigma' e' := by
  intro l s e
  induction l,s,e using instance_subst.induct
  all_goals first
    | exact fun _ _ _ => instance_subst_inv_pres1 _ _ _ _ _
    | exact fun _ _ _ => instance_subst_inv_pres4 _ _ _ _ _ _ _ _ _
    | (apply instance_subst_inv_pres2; simp only [MEM,MAP]; grind)
    | (apply instance_subst_inv_pres3; simp only [LENGTH]; grind)
    | (apply instance_subst_inv_pres5; simp only [MEM,MAP]; grind)

/- HOL4: !l sigma e. instance_subst l [] [] = SOME (sigma,e)
  ==> instance_subst_inv l [] sigma e -/
theorem instance_subst_inv_imp :
  ∀ (l sigma : Subst) (e : List mlstring), instance_subst l [] [] = some (sigma, e) →
    instance_subst_inv l [] sigma e := by
  intro l s e h; exact instance_subst_inv_pres _ _ _ _ _ _ ⟨instance_subst_inv_init _,h⟩

/- HOL4: !t s p. is_subtype_leaf (TYPE_SUBST s t) p ==> ?q r. p = q ++ r /\ is_subtype_leaf t q -/
theorem is_subtype_leaf_TYPE_SUBST_parent :
  ∀ (t : type) (s : Subst) (p : Path), is_subtype_leaf (TYPE_SUBST s t) p → (∃ (q r : Path), p = q ++ r ∧
    is_subtype_leaf t q) := by
  intro t s p
  induction p generalizing t with
  | nil =>
    cases t with
    | Tyvar a =>
      intro _
      exact ⟨[],[],rfl,by constructor; simp [subtype_at,IS_SOME]; intro q; cases q <;> simp [subtype_at,IS_NONE]⟩
    | Tyapp m l =>
      intro h
      refine ⟨[],[],rfl,?_⟩
      cases l with
      | nil => simpa [TYPE_SUBST,MAP] using h
      | cons a l =>
        have k := (h.2 [(m,0)]).mp (by simp)
        simp [TYPE_SUBST,MAP,subtype_at,IS_NONE] at k
  | cons a p i =>
    rcases a with ⟨n,k⟩
    intro h
    cases t with
    | Tyvar a =>
      refine ⟨[],_,rfl,?_⟩
      constructor
      · simp [subtype_at,IS_SOME]
      · intro q; cases q <;> simp [subtype_at,IS_NONE]
    | Tyapp m l =>
      rw [TYPE_SUBST] at h
      have g := h.1
      rw [subtype_at] at g
      split at g
      · next e =>
        obtain ⟨rfl,hk⟩ := e
        simp [MAP] at hk
        have aux (l : List type) (p : Path) (h : k < l.length) :
            is_subtype_leaf (Tyapp m l) ((m,k)::p) ↔ is_subtype_leaf (EL k l) p := by
          simp [is_subtype_leaf,subtype_at,h]
        rw [aux _ _ (by simp [MAP,hk]),← TYPE_SUBST_EL l s k hk] at h
        obtain ⟨q,r,rfl,hq⟩ := i _ h
        exact ⟨(m,k)::q,r,rfl,(aux l q hk).mpr hq⟩
      · contradiction

/- HOL4: !t t' s e. instance_subst [(t',t)] [] [] = SOME (s,e) ==> (t' = TYPE_SUBST s t) -/
theorem instance_subst_soundness :
  ∀ (t t' : type) (s : Subst) (e : List mlstring), instance_subst [(t', t)] [] [] = some (s, e) →
    t' = TYPE_SUBST s t := by
  intro t u s e h
  have g := instance_subst_inv_imp _ _ _ h
  obtain ⟨_,_,_,_,_,_,_,_,_,_,p,q,_,r,_⟩ := g
  apply (is_subtype_leaf_eq' ..).mpr
  intro path k
  apply Classical.byContradiction
  intro ne
  have no : ¬ is_subtype_leaf u path := by
    intro hu
    obtain ⟨_,_,_,_,_,m⟩ := r u t path (.head _) ne hu
    contradiction
  obtain ⟨l,d,rfl,hl⟩ := is_subtype_leaf_TYPE_SUBST_parent _ _ _ (k.resolve_left no)
  cases f : subtype_at t l with
  | none => have := hl.1; simp [f,IS_SOME] at this
  | some v =>
    have eq : subtype_at u l = some (TYPE_SUBST s v) := by
      cases v with
      | Tyvar a =>
        rcases p u t l a (.head _) f with ⟨_,_,_,_,m⟩|⟨hs,m⟩|m
        · contradiction
        · have ds := (instance_subst_inv_imp _ _ _ h).2.2.2.1
          rw [TYPE_SUBST_MEM' _ _ _ ⟨ds,m⟩]
          exact IS_SOME_THE _ _ ⟨hs,rfl⟩
        · have z := (instance_subst_inv_imp _ _ _ h).2.2.2.2.2.2.2.2.2.2.2.2.1
          rcases z u t l a (.head _) (m.trans f) f with ha|⟨_,_,_,_,_,hm⟩
          · have nd := (instance_subst_inv_imp _ _ _ h).2.2.2.2.2.2.1 _ ha
            rw [TYPE_SUBST,REV_ASSOCD_NOT_MEM_drop _ _ nd,m,f]
          · contradiction
      | Tyapp a xs =>
        cases xs with
        | nil =>
          rcases q u t l a (.head _) f with ⟨_,_,_,_,m⟩|m
          · contradiction
          · simpa [TYPE_SUBST,MAP] using m
        | cons b xs =>
          have bad := (hl.2 [(a,0)]).mp (by simp)
          rw [pathAppend _ f] at bad
          simp [subtype_at,IS_NONE] at bad
    exact ne (by rw [pathAppend _ eq,pathAppend _ (atSub s f)])

/- HOL4: !l s e. instance_subst l [] [] = SOME (s,e)
  ==> EVERY (λ(t,t'). t = TYPE_SUBST s t') l -/
theorem instance_subst_soundness_list :
  ∀ (l s : Subst) (e : List mlstring), instance_subst l [] [] = some (s, e) →
    EVERY ((fun (t, t') => t = TYPE_SUBST s t') : type × type → Prop) l := by
  intro l s e h
  apply every_iff.mpr
  rintro ⟨u,t⟩ hm
  have g := instance_subst_inv_imp _ _ _ h
  obtain ⟨_,_,_,_,_,_,_,_,_,_,p,q,_,r,_⟩ := g
  apply (is_subtype_leaf_eq' ..).mpr
  intro path k
  apply Classical.byContradiction
  intro ne
  have no : ¬ is_subtype_leaf u path := by
    intro hu
    obtain ⟨_,_,_,_,_,m⟩ := r u t path hm ne hu
    contradiction
  obtain ⟨l,d,rfl,hl⟩ := is_subtype_leaf_TYPE_SUBST_parent _ _ _ (k.resolve_left no)
  cases f : subtype_at t l with
  | none => have := hl.1; simp [f,IS_SOME] at this
  | some v =>
    have eq : subtype_at u l = some (TYPE_SUBST s v) := by
      cases v with
      | Tyvar a =>
        rcases p u t l a hm f with ⟨_,_,_,_,m⟩|⟨hs,m⟩|m
        · contradiction
        · have ds := (instance_subst_inv_imp _ _ _ h).2.2.2.1
          rw [TYPE_SUBST_MEM' _ _ _ ⟨ds,m⟩]
          exact IS_SOME_THE _ _ ⟨hs,rfl⟩
        · have z := (instance_subst_inv_imp _ _ _ h).2.2.2.2.2.2.2.2.2.2.2.2.1
          rcases z u t l a hm (m.trans f) f with ha|⟨_,_,_,_,_,hm⟩
          · have nd := (instance_subst_inv_imp _ _ _ h).2.2.2.2.2.2.1 _ ha
            rw [TYPE_SUBST,REV_ASSOCD_NOT_MEM_drop _ _ nd,m,f]
          · contradiction
      | Tyapp a xs =>
        cases xs with
        | nil =>
          rcases q u t l a hm f with ⟨_,_,_,_,m⟩|m
          · contradiction
          · simpa [TYPE_SUBST,MAP] using m
        | cons b xs =>
          have bad := (hl.2 [(a,0)]).mp (by simp)
          rw [pathAppend _ f] at bad
          simp [subtype_at,IS_NONE] at bad
    exact ne (by rw [pathAppend _ eq,pathAppend _ (atSub s f)])

/- HOL4: !ty1 ty2. (?p a atys b btys.
     subtype_at ty1 p = SOME (Tyapp a atys) /\ subtype_at ty2 p = SOME (Tyapp b btys)
     /\ (a <> b \/ LENGTH atys <> LENGTH btys)) ==> !s. (TYPE_SUBST s ty2) <> ty1 -/
theorem instance_subst_complete_Tyapp_no_instance :
  ∀ (ty1 ty2 : type), (∃ (p : Path) (a : mlstring) (atys : List type) (b : mlstring) (btys : List type),
    subtype_at ty1 p = some (Tyapp a atys) ∧ subtype_at ty2 p = some (Tyapp b btys) ∧
    (a ≠ b ∨ LENGTH atys ≠ LENGTH btys)) → (∀ (s : Subst), TYPE_SUBST s ty2 ≠ ty1) := by
  rintro x y ⟨p,a,l,b,r,h,g,d⟩ s rfl
  have e := (subtype_at_TYPE_SUBST _ _ s _ g).symm.trans h
  simp [TYPE_SUBST,MAP] at e
  obtain ⟨rfl,rfl⟩ := e
  simp [LENGTH] at d

/- HOL4: !ty1 ty2. (?p q a b c.
    subtype_at ty1 p = SOME b /\ subtype_at ty2 p = SOME (Tyvar a)
    /\ subtype_at ty1 q = SOME c /\ subtype_at ty2 q = SOME (Tyvar a)
      /\ b <> c
    ) ==> !s. (TYPE_SUBST s ty2) <> ty1 -/
theorem instance_subst_complete_Tyvar_no_instance :
  ∀ (ty1 ty2 : type), (∃ (p q : Path) (a : mlstring) (b c : type), subtype_at ty1 p = some b ∧
    subtype_at ty2 p = some (Tyvar a) ∧ subtype_at ty1 q = some c ∧ subtype_at ty2 q = some (Tyvar a) ∧
    b ≠ c) → (∀ (s : Subst), TYPE_SUBST s ty2 ≠ ty1) := by
  rintro x y ⟨p,q,a,b,c,h,g,k,l,d⟩ s rfl
  exact d (Option.some.inj (h.symm.trans ((subtype_at_TYPE_SUBST _ _ s _ g).trans ((subtype_at_TYPE_SUBST _ _ s _ l).symm.trans k))))

/- HOL4: !ty1 ty2. (
      ?p a b tys. subtype_at ty1 p = SOME (Tyvar a) /\ subtype_at ty2 p = SOME (Tyapp b tys)
    ) ==> !s. (TYPE_SUBST s ty2) <> ty1 -/
theorem instance_subst_complete_Tyvar_Tyapp_no_instance :
  ∀ (ty1 ty2 : type), (∃ (p : Path) (a b : mlstring) (tys : List type), subtype_at ty1 p = some (Tyvar a) ∧
    subtype_at ty2 p = some (Tyapp b tys)) → (∀ (s : Subst), TYPE_SUBST s ty2 ≠ ty1) := by
  rintro x y ⟨p,a,b,l,h,g⟩ s rfl
  rw [subtype_at_TYPE_SUBST _ _ _ _ g,TYPE_SUBST] at h
  simp at h

/- HOL4: !s m. TYPE_SUBST s (Tyvar m) <> (Tyvar m)
  ==> MEM (Tyvar m) (MAP SND s) -/
theorem TYPE_SUBST_Tyvar_no_fixpoint :
  ∀ (s : Subst) (m : mlstring), TYPE_SUBST s (Tyvar m) ≠ Tyvar m → MEM (Tyvar m) (MAP Prod.snd s) := by
  intro s a h; apply Classical.byContradiction; intro g; exact h (TYPE_SUBST_drop_all _ _ g)

/- HOL4: !m l t n. n < LENGTH l ==> is_subtype_leaf (Tyapp m l) ((m,n)::t)
  = is_subtype_leaf (EL n l) t -/
theorem is_subtype_leaf_EL :
  ∀ (m : mlstring) (l : List type) (t : Path) (n : Nat), n < LENGTH l →
    (is_subtype_leaf (Tyapp m l) ((m, n) :: t) ↔ is_subtype_leaf (EL n l) t) := by
  intros; simp_all [is_subtype_leaf,subtype_at,LENGTH]

/- HOL4: !l1 l2. (l1 = l2) = (LENGTH l1 = LENGTH l2 /\ !n. n < LENGTH l1 ==> EL n l1 = EL n l2) -/
theorem EQ_LIST_EL {α : Type} [Nonempty α] :
  ∀ (l1 l2 : List α), l1 = l2 ↔ LENGTH l1 = LENGTH l2 ∧ (∀ (n : Nat), n < LENGTH l1 → EL n l1 = EL n l2) := by
  intro l r
  constructor
  · rintro rfl; simp
  · induction l generalizing r with
    | nil => cases r <;> simp [LENGTH]
    | cons a l ih =>
      cases r with
      | nil => simp [LENGTH]
      | cons b r =>
        rintro ⟨h,g⟩
        exact congr (congrArg List.cons (show a = b from g 0 (by simp [LENGTH]))) (ih r ⟨Nat.succ.inj h,fun n hn => g (n+1) (Nat.succ_lt_succ hn)⟩)

/- HOL4: !t s p. is_subtype_leaf (TYPE_SUBST s t) p
  ==> ?q r. p = q ++ r /\ is_subtype_leaf t q -/
theorem is_subtype_leaf_TYPE_SUBST :
  ∀ (t : type) (s : Subst) (p : Path), is_subtype_leaf (TYPE_SUBST s t) p → (∃ (q r : Path), p = q ++ r ∧
    is_subtype_leaf t q) := by
  exact is_subtype_leaf_TYPE_SUBST_parent

/- HOL4: !t ti s. ALL_DISTINCT (MAP SND s) /\ EVERY (UNCURRY $<>) s
  ==> (ti = TYPE_SUBST s t) =
  ((!p. is_subtype_leaf t p
  ==> (
    (subtype_at t p <> subtype_at ti p)
    = (
      ?a. subtype_at t p = SOME (Tyvar a)
      /\ TYPE_SUBST s (Tyvar a) = THE (subtype_at ti p)
      /\ MEM (THE (subtype_at ti p),Tyvar a) s
    )
    /\ !a. subtype_at t p = SOME (Tyvar a) ==> (
      (subtype_at ti p = subtype_at t p) = ~MEM (Tyvar a) (MAP SND s)
    )
  ))
  /\ !p m l. subtype_at t p = SOME (Tyapp m l)
    ==> ?l'. subtype_at ti p = SOME (Tyapp m l') /\ LENGTH l' = LENGTH l
  ) -/
theorem is_instance_eq :
  ∀ (t ti : type) (s : Subst), ALL_DISTINCT (MAP Prod.snd s) ∧
    EVERY ((fun (x, y) => x ≠ y) : type × type → Prop) s →
    (ti = TYPE_SUBST s t ↔ (∀ (p : Path), is_subtype_leaf t p →
    (subtype_at t p ≠ subtype_at ti p ↔ (∃ (a : mlstring), subtype_at t p = some (Tyvar a) ∧
    TYPE_SUBST s (Tyvar a) = THE (subtype_at ti p) ∧ MEM (THE (subtype_at ti p), Tyvar a) s)) ∧
    (∀ (a : mlstring), subtype_at t p = some (Tyvar a) →
    (subtype_at ti p = subtype_at t p ↔ ¬ MEM (Tyvar a) (MAP Prod.snd s)))) ∧
    (∀ (p : Path) (m : mlstring) (l : List type), subtype_at t p = some (Tyapp m l) →
    (∃ (l' : List type), subtype_at ti p = some (Tyapp m l') ∧ LENGTH l' = LENGTH l))) := by
  rintro t ti s ⟨d,g⟩
  have key (a : mlstring) : TYPE_SUBST s (Tyvar a) = Tyvar a ↔ Tyvar a ∉ MAP Prod.snd s := by
    constructor
    · intro h m
      obtain ⟨⟨v,w⟩,p,e⟩ := List.mem_map.mp m
      change w = Tyvar a at e
      subst w
      rw [TYPE_SUBST,lookup_of_mem d p] at h
      exact every_iff.mp g _ p h
    · exact TYPE_SUBST_drop_all _ _
  constructor
  · rintro rfl
    constructor
    · intro p h
      obtain ⟨a,h|h⟩ := (is_subtype_leaf_eq ..).mp h
      · rw [atSub s h,h]
        simp only [Option.some.injEq,type.Tyvar.injEq,THE]
        constructor
        · constructor
          · intro ne
            have m := TYPE_SUBST_Tyvar_no_fixpoint _ _ (fun e => ne (congrArg some e.symm))
            obtain ⟨⟨u,v⟩,b,e⟩ := List.mem_map.mp m
            change v = Tyvar a at e
            subst v
            exact ⟨a,rfl,rfl,by rw [TYPE_SUBST,lookup_of_mem d b]; exact b⟩
          · rintro ⟨b,rfl,_,k⟩ e
            exact every_iff.mp g _ k (Option.some.inj e.symm)
        · rintro b rfl; exact key _
      · simp [atSub s h,h,TYPE_SUBST,MAP]
    · intro p m l h
      exact ⟨_,by rw [atSub s h,TYPE_SUBST],by simp [MAP,LENGTH]⟩
  · rintro ⟨f,k⟩
    suffices ∀ u p, subtype_at t p = some u → subtype_at ti p = some (TYPE_SUBST s u) by
      simpa [subtype_at] using this t [] (by simp [subtype_at])
    intro u
    induction u using tyInd with
    | var a =>
      intro p h
      obtain ⟨b,c⟩ := f p ((is_subtype_leaf_eq ..).mpr ⟨a,.inl h⟩)
      by_cases ne : subtype_at t p = subtype_at ti p
      · rw [(key a).mpr ((c a h).mp ne.symm),← ne,h]
      obtain ⟨x,z,q,m⟩ := b.mp ne
      rw [h] at z; cases z
      have reach : ∀ v r, subtype_at t r = some v → IS_SOME (subtype_at ti r) := by
        intro v r
        by_cases z : r = []
        · subst r; simp [subtype_at,IS_SOME]
        · have ex : ∃ l i, r = l ++ [i] := by
            induction r with
            | nil => contradiction
            | cons x l ih =>
              by_cases u : l = []
              · subst l; exact ⟨[],x,rfl⟩
              obtain ⟨j,i,rfl⟩ := ih u
              exact ⟨x::j,i,rfl⟩
          obtain ⟨r,i,rfl⟩ := ex
          obtain ⟨n,j⟩ := i
          rw [at_append,at_append]
          cases e : subtype_at t r with
          | none => simp
          | some u =>
            cases u with
            | Tyvar => simp [subtype_at]
            | Tyapp m l =>
              obtain ⟨w,g,z⟩ := k _ _ _ e
              have len : w.length = l.length := z
              simp [g,subtype_at,len]
              split <;> simp [IS_SOME] <;> grind
      have j := reach _ _ h
      rw [q]; cases z : subtype_at ti p <;> simp [z,IS_SOME,THE] at j ⊢
    | app n l ih =>
      intro p h
      obtain ⟨r,b,e⟩ := k _ _ _ h
      rw [b,TYPE_SUBST]
      congr 2
      apply (EQ_LIST_EL ..).mpr
      refine ⟨by simpa [LENGTH,MAP] using e,?_⟩
      intro i m
      have y : i < l.length := by rw [← show LENGTH l = l.length from rfl,← e]; exact m
      have a := ih _ (elIn y) (p ++ [(n,i)]) (by rw [pathAppend _ h]; simp [subtype_at,y])
      rw [pathAppend _ b] at a
      rw [← TYPE_SUBST_EL _ _ _ y]
      simpa [subtype_at,show i < r.length from m] using a

/- HOL4: !s y. ALL_DISTINCT (MAP SND s) ==> (!x. ~MEM (x,y) s) = ~MEM y (MAP SND s) -/
theorem NOT_MEM_MAP_SND {α β : Type} [Nonempty α] [Nonempty β] :
  ∀ (s : List (α × β)) (y : β), ALL_DISTINCT (MAP Prod.snd s) →
    ((∀ (x : α), ¬ MEM (x, y) s) ↔ ¬ MEM y (MAP Prod.snd s)) := by
  simp [MEM,MAP]

/- HOL4: !A x. ?a. A x = A a -/
theorem FUN_EXISTS_REFL {α β : Type} [Nonempty α] [Nonempty β] :
  ∀ (A : α → β) (x : α), ∃ (a : α), A x = A a := by
  exact fun _ x => ⟨x,rfl⟩

/- HOL4: ∀a b l sigma e.
       (¬MEM (Tyvar a,Tyvar b) sigma ∧ ¬MEM (Tyvar b) (MAP SND sigma) ∧
        a ≠ b ∧ ¬MEM b e ⇒
        ∀t ti.
            (∃s. ti = TYPE_SUBST ((Tyvar a,Tyvar b)::sigma ++ s) t) ∧
            instance_subst_inv [(ti,t)] l ((Tyvar a,Tyvar b)::sigma) e ⇒
            IS_SOME (instance_subst l ((Tyvar a,Tyvar b)::sigma) e)) ∧
       (¬MEM (Tyvar a,Tyvar b) sigma ∧ ¬MEM (Tyvar b) (MAP SND sigma) ∧ a = b ⇒
        ∀t ti.
            (∃s. ti = TYPE_SUBST (sigma ++ s) t) ∧
            instance_subst_inv [(ti,t)] l sigma (a::e) ⇒
            IS_SOME (instance_subst l sigma (a::e))) ∧
       (MEM (Tyvar a,Tyvar b) sigma ⇒
        ∀t ti.
            (∃s. ti = TYPE_SUBST (sigma ++ s) t) ∧
            instance_subst_inv [(ti,t)] l sigma e ⇒
            IS_SOME (instance_subst l sigma e)) ⇒
       ∀t ti.
           (∃s. ti = TYPE_SUBST (sigma ++ s) t) ∧
           instance_subst_inv [(ti,t)] ((Tyvar a,Tyvar b)::l) sigma e ⇒
           IS_SOME (instance_subst ((Tyvar a,Tyvar b)::l) sigma e) -/
end overloading_holSyntaxExtra

namespace Aux.M14PartA
open HOL mlstring holSyntaxLib overloading_holSyntax overloading_holSyntaxExtra

theorem srcEq {t ti x y : type} {s : Subst} (h : ti = TYPE_SUBST s t)
    (p : ∃ a b q, (a,b) ∈ [(ti,t)] ∧ subtype_at a q = some x ∧ subtype_at b q = some y) :
    x = TYPE_SUBST s y := by
  obtain ⟨a,b,q,m,u,v⟩ := p
  cases List.mem_singleton.mp m
  rw [h,subtype_at_TYPE_SUBST _ _ s _ v] at u
  exact (Option.some.inj u).symm

theorem srcVar {t ti d : type} {s l w : Subst} {b : mlstring} {e : List mlstring}
    (h : ti = TYPE_SUBST (s ++ w) t)
    (v : instance_subst_inv [(ti,t)] ((d,Tyvar b)::l) s e)
    (n : (d,Tyvar b) ∉ s) :
    Tyvar b ∉ s.map Prod.snd ∧ (d ≠ Tyvar b → b ∉ e) ∧
    ti = TYPE_SUBST (((d,Tyvar b)::s) ++ w) t := by
  rcases v with ⟨src,_,_,_,_,_,_,_,es,ss,_⟩
  have eq := srcEq h (src d (Tyvar b) (.head _))
  refine ⟨?_,?_,?_⟩
  · intro m
    obtain ⟨⟨a,c⟩,j,k⟩ := List.mem_map.mp m
    change c = Tyvar b at k; subst c
    have f := srcEq h (ss _ _ j)
    rw [← eq] at f
    exact n (f ▸ j)
  · intro ne m
    exact ne (eq.trans (srcEq h (es _ m)).symm)
  · rw [List.cons_append,eq,TYPE_SUBST_triv_eq]; exact h

end Aux.M14PartA

namespace overloading_holSyntaxExtra
open HOL mlstring holSyntaxLib overloading_holSyntax _root_.Aux.M14PartA

theorem instance_subst_complete_step1 :
  ∀ (a b : mlstring) (l sigma : Subst) (e : List mlstring), (¬ MEM (Tyvar a, Tyvar b) sigma ∧
    ¬ MEM (Tyvar b) (MAP Prod.snd sigma) ∧ a ≠ b ∧
    ¬ MEM b e → (∀ (t ti : type), (∃ (s : Subst), ti = TYPE_SUBST (((Tyvar a, Tyvar b) :: sigma) ++ s) t) ∧
    instance_subst_inv [(ti, t)] l ((Tyvar a, Tyvar b) :: sigma) e →
    IS_SOME (instance_subst l ((Tyvar a, Tyvar b) :: sigma) e))) ∧ (¬ MEM (Tyvar a, Tyvar b) sigma ∧
    ¬ MEM (Tyvar b) (MAP Prod.snd sigma) ∧ a = b →
    (∀ (t ti : type), (∃ (s : Subst), ti = TYPE_SUBST (sigma ++ s) t) ∧
    instance_subst_inv [(ti, t)] l sigma (a :: e) → IS_SOME (instance_subst l sigma (a :: e)))) ∧
    (MEM (Tyvar a, Tyvar b) sigma → (∀ (t ti : type), (∃ (s : Subst), ti = TYPE_SUBST (sigma ++ s) t) ∧
    instance_subst_inv [(ti, t)] l sigma e → IS_SOME (instance_subst l sigma e))) →
    (∀ (t ti : type), (∃ (s : Subst), ti = TYPE_SUBST (sigma ++ s) t) ∧
    instance_subst_inv [(ti, t)] ((Tyvar a, Tyvar b) :: l) sigma e →
    IS_SOME (instance_subst ((Tyvar a, Tyvar b) :: l) sigma e)) := by
  rintro a b l s e ⟨new,idn,old⟩ t ti ⟨⟨w,h⟩,v⟩
  rw [instance_subst]
  split
  · rename_i m
    exact old m _ _ ⟨⟨w,h⟩,instVarStep v (.inl ⟨rfl,rfl,m⟩)⟩
  · rename_i m
    obtain ⟨n,k,z⟩ := srcVar h v m
    rw [if_neg n]
    split
    · subst a
      exact idn ⟨m,n,rfl⟩ _ _ ⟨⟨w,h⟩,instVarStep v (.inr (.inl ⟨rfl,rfl,rfl,n⟩))⟩
    · rename_i d
      have ne : Tyvar a ≠ Tyvar b := by simp [d]
      rw [if_pos (k ne)]
      exact new ⟨m,n,d,k ne⟩ _ _ ⟨⟨w,z⟩,instVarStep v (.inr (.inr ⟨rfl,rfl,ne,n,k ne⟩))⟩

/- HOL4: ∀m l n l' x sigma e.
       (m = n ∧ LENGTH l = LENGTH l' ⇒
        ∀t ti.
            (∃s. ti = TYPE_SUBST (sigma ++ s) t) ∧
            instance_subst_inv [(ti,t)] (ZIP (l,l') ++ x) sigma e ⇒
            IS_SOME (instance_subst (ZIP (l,l') ++ x) sigma e)) ⇒
       ∀t ti.
           (∃s. ti = TYPE_SUBST (sigma ++ s) t) ∧
           instance_subst_inv [(ti,t)] ((Tyapp m l,Tyapp n l')::x) sigma e ⇒
           IS_SOME (instance_subst ((Tyapp m l,Tyapp n l')::x) sigma e) -/
theorem instance_subst_complete_step2 :
  ∀ (m : mlstring) (l : List type) (n : mlstring) (l' : List type) (x sigma : Subst) (e : List mlstring),
    (m = n ∧ LENGTH l = LENGTH l' → (∀ (t ti : type), (∃ (s : Subst), ti = TYPE_SUBST (sigma ++ s) t) ∧
    instance_subst_inv [(ti, t)] (ZIP (l, l') ++ x) sigma e →
    IS_SOME (instance_subst (ZIP (l, l') ++ x) sigma e))) →
    (∀ (t ti : type), (∃ (s : Subst), ti = TYPE_SUBST (sigma ++ s) t) ∧
    instance_subst_inv [(ti, t)] ((Tyapp m l, Tyapp n l') :: x) sigma e →
    IS_SOME (instance_subst ((Tyapp m l, Tyapp n l') :: x) sigma e)) := by
  rintro m a n b l s e ih t ti ⟨⟨w,h⟩,v⟩
  have f := srcEq h (v.1 _ _ (.head _))
  rw [TYPE_SUBST] at f
  obtain ⟨rfl,k⟩ := type.Tyapp.inj f
  have len : a.length = b.length := by simp [k,MAP]
  rw [instance_subst,if_pos ⟨rfl,len⟩]
  exact ih ⟨rfl,len⟩ _ _ ⟨⟨w,h⟩,instAppStep len v⟩

/- HOL4: ∀m l a l' sigma e.
       (¬MEM (Tyapp m l,Tyvar a) sigma ∧ ¬MEM (Tyvar a) (MAP SND sigma) ∧
        ¬MEM a e ⇒
        ∀t ti.
            (∃s. ti = TYPE_SUBST ((Tyapp m l,Tyvar a)::sigma ++ s) t) ∧
            instance_subst_inv [(ti,t)] l' ((Tyapp m l,Tyvar a)::sigma) e ⇒
            IS_SOME (instance_subst l' ((Tyapp m l,Tyvar a)::sigma) e)) ∧
       (MEM (Tyapp m l,Tyvar a) sigma ⇒
        ∀t ti.
            (∃s. ti = TYPE_SUBST (sigma ++ s) t) ∧
            instance_subst_inv [(ti,t)] l' sigma e ⇒
            IS_SOME (instance_subst l' sigma e)) ⇒
       ∀t ti.
           (∃s. ti = TYPE_SUBST (sigma ++ s) t) ∧
           instance_subst_inv [(ti,t)] ((Tyapp m l,Tyvar a)::l') sigma e ⇒
           IS_SOME (instance_subst ((Tyapp m l,Tyvar a)::l') sigma e) -/
theorem instance_subst_complete_step3 :
  ∀ (m : mlstring) (l : List type) (a : mlstring) (l' sigma : Subst) (e : List mlstring), (¬ MEM (Tyapp m l,
    Tyvar a) sigma ∧ ¬ MEM (Tyvar a) (MAP Prod.snd sigma) ∧
    ¬ MEM a e → (∀ (t ti : type), (∃ (s : Subst), ti = TYPE_SUBST (((Tyapp m l,
    Tyvar a) :: sigma) ++ s) t) ∧ instance_subst_inv [(ti, t)] l' ((Tyapp m l, Tyvar a) :: sigma) e →
    IS_SOME (instance_subst l' ((Tyapp m l, Tyvar a) :: sigma) e))) ∧
    (MEM (Tyapp m l, Tyvar a) sigma → (∀ (t ti : type), (∃ (s : Subst), ti = TYPE_SUBST (sigma ++ s) t) ∧
    instance_subst_inv [(ti, t)] l' sigma e → IS_SOME (instance_subst l' sigma e))) →
    (∀ (t ti : type), (∃ (s : Subst), ti = TYPE_SUBST (sigma ++ s) t) ∧
    instance_subst_inv [(ti, t)] ((Tyapp m l, Tyvar a) :: l') sigma e →
    IS_SOME (instance_subst ((Tyapp m l, Tyvar a) :: l') sigma e)) := by
  rintro m l a r s e ⟨new,old⟩ t ti ⟨⟨w,h⟩,v⟩
  rw [instance_subst]
  split
  · rename_i k
    exact old k _ _ ⟨⟨w,h⟩,instVarStep v (.inl ⟨rfl,rfl,k⟩)⟩
  · rename_i k
    obtain ⟨n,g,z⟩ := srcVar h v k
    have ne : Tyapp m l ≠ Tyvar a := by simp
    rw [if_pos ⟨n,g ne⟩]
    exact new ⟨k,n,g ne⟩ _ _ ⟨⟨w,z⟩,instVarStep v (.inr (.inr ⟨rfl,rfl,ne,n,g ne⟩))⟩

/- HOL4: !l sigma e t ti. (?s. ti = (TYPE_SUBST (sigma++s) t))
  /\ instance_subst_inv [(ti,t)] l sigma e
  ==> IS_SOME (instance_subst l sigma e) -/
theorem instance_subst_complete_step :
  ∀ (l sigma : Subst) (e : List mlstring) (t ti : type), (∃ (s : Subst), ti = TYPE_SUBST (sigma ++ s) t) ∧
    instance_subst_inv [(ti, t)] l sigma e → IS_SOME (instance_subst l sigma e) := by
  intro l s e
  induction l,s,e using instance_subst.induct
  all_goals first
    | (intro t ti h; rw [instance_subst]; trivial)
    | (apply instance_subst_complete_step1; simp only [MEM,MAP]; grind)
    | (apply instance_subst_complete_step2; simp only [LENGTH]; grind)
    | (apply instance_subst_complete_step3; simp only [MEM,MAP]; grind)
    | (rintro t ti ⟨⟨u,k⟩,h⟩
       obtain ⟨x,y,p,m,f,g⟩ := h.1 _ _ (.head _)
       cases List.mem_singleton.mp m
       exact (instance_subst_complete_Tyvar_Tyapp_no_instance _ _ ⟨_,_,_,_,f,g⟩ _ k.symm).elim)

/- HOL4: !t t'. (is_instance t t') = IS_SOME (instance_subst [(t',t)] [] []) -/
theorem instance_subst_completeness :
  ∀ (t t' : type), is_instance t t' ↔ IS_SOME (instance_subst [(t', t)] [] []) := by
  intro t u
  constructor
  · rintro ⟨s,e⟩; exact instance_subst_complete_step _ _ _ _ _ ⟨⟨s,e⟩,instance_subst_inv_init _⟩
  · cases e : instance_subst [(u,t)] [] [] with
    | none => simp [IS_SOME]
    | some z => exact fun _ => ⟨z.1,instance_subst_soundness _ _ _ _ e⟩

/- HOL4: !a b l. MEM (a,b) l ==> MEM a (MAP FST l) -/
theorem MEM_PAIR_FST {α β : Type} [Nonempty α] [Nonempty β] :
  ∀ (a : α) (b : β) (l : List (α × β)), MEM (a, b) l → MEM a (MAP Prod.fst l) := by
  exact fun a b l h => List.mem_map_of_mem h

/- HOL4: !cl prop name trm ctxt. MEM (ConstSpec F cl prop) ctxt /\ MEM(name,trm) cl ==>
   MEM name (MAP FST (const_list ctxt)) -/
theorem MEM_const_list :
  ∀ (cl : List (mlstring × term)) (prop : term) (name : mlstring) (trm : term) (ctxt : List update),
    MEM (ConstSpec False cl prop) ctxt ∧ MEM (name, trm) cl → MEM name (MAP Prod.fst (const_list ctxt)) := by
  rintro cl prop name trm ctxt ⟨h,g⟩
  apply MEM_PAIR_FST name (typeof trm)
  rw [const_list,flat_aux]
  apply List.mem_flatten.mpr
  refine ⟨_,List.mem_map.mpr ⟨_,h,rfl⟩,?_⟩
  simp only [consts_of_upd,if_neg (not_false)]
  exact List.mem_map.mpr ⟨_,g,rfl⟩

/- HOL4: !name pred abs rep ctxt. MEM (TypeDefn name pred abs rep) ctxt ==>
   MEM name (MAP FST (type_list ctxt)) -/
theorem MEM_type_list :
  ∀ (name : mlstring) (pred : term) (abs rep : mlstring) (ctxt : List update),
    MEM (TypeDefn name pred abs rep) ctxt → MEM name (MAP Prod.fst (type_list ctxt)) := by
  intro n p a b c h
  apply MEM_PAIR_FST n (LENGTH (tvars p))
  rw [type_list,flat_aux]
  exact List.mem_flatten.mpr ⟨_,List.mem_map.mpr ⟨_,h,rfl⟩,by simp [types_of_upd]⟩

/- HOL4: !R n x y. NRC (R⁺) n x y ==> ?n'. NRC R n' x y /\ n' >= n -/
end overloading_holSyntaxExtra

namespace Aux.M14PartA
open HOL mlstring holSyntaxLib overloading_holSyntax overloading_holSyntaxExtra

theorem nrcAdd {α : Type} {R : α → α → Prop} {x y z : α} {n m : Nat}
    (a : NRC R n x y) (b : NRC R m y z) : NRC R (n+m) x z := by
  induction n generalizing x with
  | zero => simp [NRC] at a; simpa [a] using b
  | succ n ih =>
    rw [NRC] at a
    obtain ⟨u,p,q⟩ := a
    rw [Nat.succ_add,NRC]
    exact ⟨u,p,ih q⟩

theorem tcCount {α : Type} {R : α → α → Prop} {x y : α} (a : TC R x y) :
    ∃ n, NRC R n x y ∧ n ≥ 1 := by
  induction a with
  | base x y p => exact ⟨1,by simp [NRC,p],by omega⟩
  | step _ _ _ _ _ i j =>
    obtain ⟨n,p,h⟩ := i
    obtain ⟨m,q,k⟩ := j
    exact ⟨_,nrcAdd p q,by omega⟩

end Aux.M14PartA

namespace overloading_holSyntaxExtra
open HOL mlstring holSyntaxLib overloading_holSyntax _root_.Aux.M14PartA

theorem NRC_TC_IMP_NRC {α : Type} [Nonempty α] :
  ∀ (R : α → α → Prop) (n : Nat) (x y : α), NRC (TC R) n x y → (∃ (n' : Nat), NRC R n' x y ∧ n' ≥ n) := by
  intro R n x y h
  induction n generalizing x with
  | zero => exact ⟨0,by simpa [NRC] using h,by omega⟩
  | succ n ih =>
    rw [NRC] at h
    obtain ⟨u,p,q⟩ := h
    obtain ⟨m,a,b⟩ := tcCount p
    obtain ⟨k,c,d⟩ := ih u q
    exact ⟨_,nrcAdd a c,by omega⟩

/- HOL4: !R n x y. NRC (R⁺) (SUC n) x y = ?n'. (NRC R (SUC n') x y /\ n <= n') -/
theorem NRC_TC_EQ_NRC {α : Type} [Nonempty α] :
  ∀ (R : α → α → Prop) (n : Nat) (x y : α), NRC (TC R) (Nat.succ n) x y ↔
    (∃ (n' : Nat), NRC R (Nat.succ n') x y ∧ n ≤ n') := by
  intro R n x y
  constructor
  · intro h
    obtain ⟨m,p,k⟩ := NRC_TC_IMP_NRC _ _ _ _ h
    cases m with
    | zero => omega
    | succ m => exact ⟨m,p,by omega⟩
  · rintro ⟨m,h,k⟩
    induction m generalizing n x with
    | zero =>
      have : n = 0 := by omega
      simp [NRC,this] at *
      exact .base _ _ h
    | succ m ih =>
      rw [NRC] at h
      obtain ⟨z,p,q⟩ := h
      rw [NRC]
      cases n with
      | zero =>
        have t := ih 0 z q (by omega)
        simp [NRC] at t ⊢
        exact .step _ _ _ (.base _ _ p) t
      | succ n => exact ⟨z,.base _ _ p,ih _ _ q (by omega)⟩

/- HOL4: !R. terminating R ==> terminating(TC R) -/
theorem terminating_TC {α : Type} [Nonempty α] :
  ∀ (R : α → α → Prop), terminating R → terminating (TC R) := by
  intro R t B m
  have f : ∀ x, B x → ∃ y, B y ∨ ∃ z, TC R y z ∧ B z := fun x p => ⟨x,.inl p⟩
  have down : ∀ x y, TC R x y → B y → ∃ z, R x z ∧ (B z ∨ ∃ w, TC R z w ∧ B w) := by
    intro x y h
    induction h with
    | base x y p => exact fun b => ⟨y,p,.inl b⟩
    | step x y z p q i _ =>
      intro b
      obtain ⟨n,e,hn⟩ := tcCount p
      cases n with
      | zero => omega
      | succ n =>
        obtain ⟨w,g,k⟩ := (show ∃ w, R x w ∧ NRC R n w y from e)
        refine ⟨w,g,.inr ⟨z,?_,b⟩⟩
        clear i p e hn g
        induction n generalizing w with
        | zero => simp [NRC] at k; rwa [k]
        | succ n ih =>
          rw [NRC] at k
          obtain ⟨u,a,d⟩ := k
          exact .step _ _ _ (.base _ _ a) (ih u d)
  obtain ⟨x,g,h⟩ := t (fun y => B y ∨ ∃ z, TC R y z ∧ B z) (m.elim f)
  have k : ∀ y, TC R x y → ¬ B y := by
    intro y a b
    obtain ⟨z,p,q⟩ := down _ _ a b
    exact h z p q
  rcases g with b|⟨y,a,b⟩
  · exact ⟨x,b,k⟩
  · exact (k y a b).elim

/- HOL4: !R. terminating(RTC R) ==> F -/
theorem terminating_RTC {α : Type} [Nonempty α] :
  ∀ (R : α → α → Prop), terminating (RTC R) → False := by
  intro R h
  obtain ⟨x,_,g⟩ := h (fun _ => True) ⟨Classical.ofNonempty,trivial⟩
  exact g x (.refl _) trivial

/- HOL4: LRC R l x y ==> NRC R (LENGTH l) x y -/
theorem LRC_IMP_NRC {α : Type} [Nonempty α] (R : α → α → Prop) (l : List α) (x y : α) :
  LRC R l x y → NRC R (LENGTH l) x y := by
  induction l generalizing x with
  | nil => simp [LRC,NRC,LENGTH]
  | cons a l ih =>
    rw [LRC,LENGTH,List.length_cons,NRC]
    rintro ⟨_,z,p,q⟩
    exact ⟨z,p,ih z q⟩

/- HOL4: ∀R x y z. R^* x y ∧ R y z ⇒ R⁺ x z -/
theorem EXTEND_RTC_TC' {α : Type} [Nonempty α] :
  ∀ (R : α → α → Prop) (x y z : α), RTC R x y ∧ R y z → TC R x z := by
  rintro R x y z ⟨h,g⟩
  induction h with
  | refl => exact .base _ _ g
  | step _ _ _ p _ ih => exact .step _ _ _ (.base _ _ p) (ih g)

/- HOL4: !x y. R⁺ x y ==> !R'. rel_to_reln R ⊆ rel_to_reln R' /\ transitive R' ==> R' x y -/
theorem transitive_superreln_incl_TC {α : Type} [Nonempty α] (R : α → α → Prop) :
  ∀ (x y : α), TC R x y → (∀ (R' : α → α → Prop), SUBSET (rel_to_reln R) (rel_to_reln R') ∧
    transitive R' → R' x y) := by
  intro x y h S g
  induction h with
  | base x y p => exact g.1 (x,y) p
  | step _ _ _ _ _ i j => exact g.2 _ _ _ i j

/- HOL4: !R l x y. LRC R l x y ==> EVERY (λe. ?e'. R e e' ) l -/
theorem LRC_rhs_rel {α : Type} [Nonempty α] :
  ∀ (R : α → α → Prop) (l : List α) (x y : α), LRC R l x y → EVERY (fun (e : α) => ∃ (e' : α), R e e') l := by
  intro R l x y
  induction l generalizing x with
  | nil => simp [EVERY]
  | cons a l ih =>
    rw [LRC,EVERY]
    rintro ⟨rfl,z,p,q⟩
    exact ⟨⟨z,p⟩,ih z q⟩

/- HOL4: !R R' l x y. rel_to_reln R ⊆ rel_to_reln R'
   /\ (!x y. R' x y ==> ¬R' y x)
   /\ transitive R'
   /\ LRC R l x y
   ==> ALL_DISTINCT(l ++ [y]) -/
theorem transitive_antisym_LRC_ALL_DISTINCT {α : Type} [Nonempty α] :
  ∀ (R R' : α → α → Prop) (l : List α) (x y : α), SUBSET (rel_to_reln R) (rel_to_reln R') ∧
    (∀ (x y : α), R' x y → ¬ R' y x) ∧ transitive R' ∧ LRC R l x y → ALL_DISTINCT (l ++ [y]) := by
  rintro R S l x y ⟨i,a,t,h⟩
  suffices ALL_DISTINCT (l ++ [y]) ∧ (∀ w, S w x → ∀ z ∈ l ++ [y], S w z) from this.1
  induction l generalizing x with
  | nil => simp [LRC] at h; subst x; simp [ALL_DISTINCT]
  | cons u l ih =>
    rw [LRC] at h
    obtain ⟨rfl,z,p,q⟩ := h
    obtain ⟨d,k⟩ := ih z q
    have e : S x z := i (x,z) p
    rw [List.cons_append,ALL_DISTINCT]
    refine ⟨⟨fun m => a _ _ (k _ e _ m) (k _ e _ m),d⟩,?_⟩
    intro w b v m
    rcases List.mem_cons.mp m with rfl|m
    · exact b
    · exact k w (t _ _ _ b e) v m

/- HOL4: weak_terminating R ==> terminating R -/
theorem weak_terminating_IMP_terminating {α : Type} [Nonempty α] (R : α → α → Prop) :
  weak_terminating R → terminating R := by
  intro h B m
  apply Classical.byContradiction
  intro neg
  have g : ∀ u, B u → ∃ v, R u v ∧ B v := by
    intro u b
    apply Classical.byContradiction
    exact fun f => neg ⟨u,b,fun v e a => f ⟨v,e,a⟩⟩
  obtain ⟨x,p⟩ := m
  refine h ⟨x,fun n => ?_⟩
  suffices ∀ k x, B x → ∃ y, NRC R k x y from this _ x p
  intro k u b
  induction k generalizing u with
  | zero => exact ⟨u,by rw [NRC]⟩
  | succ k ih =>
    obtain ⟨z,q,r⟩ := g u b
    obtain ⟨v,s⟩ := ih z r
    exact ⟨v,by rw [NRC]; exact ⟨z,q,s⟩⟩

/- HOL4: (!x y. R' x y ==> ¬R' y x)
   /\ transitive R' /\ rel_to_reln R ⊆ rel_to_reln R'
   /\ FINITE(rel_to_reln R)
   ==> terminating R -/
theorem finite_ordered_IMP_terminating {α : Type} [Nonempty α] (R' R : α → α → Prop) :
  (∀ (x y : α), R' x y → ¬ R' y x) ∧ transitive R' ∧ SUBSET (rel_to_reln R) (rel_to_reln R') ∧
    FINITE (rel_to_reln R) → terminating R := by
  rintro ⟨a,t,i,f⟩
  have cov : ∃ l : List (α × α), ∀ x, rel_to_reln R x → x ∈ l := by
    clear i
    generalize rel_to_reln R = S at *
    induction f with
    | empty => exact ⟨[],fun _ h => False.elim h⟩
    | insert x s _ ih =>
      obtain ⟨l,b⟩ := ih
      refine ⟨x::l,?_⟩
      rintro y (rfl|h)
      · exact .head _
      · exact .tail _ (b y h)
  obtain ⟨l,b⟩ := cov
  apply weak_terminating_IMP_terminating
  rintro ⟨x,k⟩
  obtain ⟨y,h⟩ := k l.length
  have path : ∀ n x, NRC R n x y → ∃ r, LRC R r x y ∧ r.length = n := by
    intro n z p
    induction n generalizing z with
    | zero => exact ⟨[],p,rfl⟩
    | succ n ih =>
      rw [NRC] at p
      obtain ⟨u,v,w⟩ := p
      obtain ⟨r,g,e⟩ := ih _ w
      exact ⟨z::r,⟨rfl,u,v,g⟩,by simp [e]⟩
  obtain ⟨r,g,e⟩ := path _ _ h
  have d := nd.mp (transitive_antisym_LRC_ALL_DISTINCT _ _ _ _ _ ⟨i,a,t,g⟩)
  have sub : r ⊆ l.map Prod.fst := by
    intro u m
    obtain ⟨v,p⟩ := every_iff.mp (LRC_rhs_rel _ _ _ _ g) _ m
    exact List.mem_map_of_mem (b (u,v) p)
  have z := (List.subperm_of_subset ((List.nodup_append.mp d).1) sub).length_le
  simp [e] at z; omega

/- HOL4: !a s. welltyped (OUTR a) /\ is_const_or_type (LR_TYPE_SUBST s a) ==> is_const_or_type a -/
theorem const_type_LR_TYPE_SUBST_lr :
  ∀ (a : Node) (s : Subst), welltyped (OUTR a) ∧ is_const_or_type (LR_TYPE_SUBST s a) → is_const_or_type a := by
  rintro (t|t) s ⟨w,h⟩
  · trivial
  have e := INST_dbINST t s w
  change is_const_or_type (.inr (INST s t)) at h
  cases k : INST s t <;> rw [k] at h e <;> try contradiction
  cases t <;> simp [db,dbINST] at e <;> trivial

/- HOL4: !s s' x. is_const_or_type x
  ==> LR_TYPE_SUBST s' (LR_TYPE_SUBST s x)
    = LR_TYPE_SUBST (MAP (TYPE_SUBST s' ## I) s ++ s') x -/
theorem LR_TYPE_SUBST_compose :
  ∀ (s s' : Subst) (x : Node), is_const_or_type x →
    LR_TYPE_SUBST s' (LR_TYPE_SUBST s x) = LR_TYPE_SUBST (MAP (Prod.map (TYPE_SUBST s') id) s ++ s') x := by
  intro s r x h
  cases x with
  | inl => simp [LR_TYPE_SUBST,SUM_MAP,TYPE_SUBST_compose]
  | inr t =>
    cases t <;> simp [is_const_or_type] at h
    simp [LR_TYPE_SUBST,SUM_MAP,INST,INST_CORE,RESULT,TYPE_SUBST_compose]

/- HOL4: !a s. ISL a \/ welltyped (OUTR a) ==> is_const_or_type (LR_TYPE_SUBST s a) = is_const_or_type a -/
theorem const_type_LR_TYPE_SUBST :
  ∀ (a : Node) (s : Subst), ISL a ∨ welltyped (OUTR a) →
    (is_const_or_type (LR_TYPE_SUBST s a) ↔ is_const_or_type a) := by
  intro a s w
  cases a with
  | inl => exact iff_of_true trivial trivial
  | inr t =>
    constructor
    · exact fun h => const_type_LR_TYPE_SUBST_lr _ _ ⟨w.resolve_left (by simp [ISL]),h⟩
    · cases t <;> simp [LR_TYPE_SUBST,SUM_MAP,INST,INST_CORE,is_const_or_type,RESULT]

/- HOL4: !a b R. subst_clos_rel R a b
  ==> !rho. subst_clos_rel R (LR_TYPE_SUBST rho a) (LR_TYPE_SUBST rho b) -/
theorem subst_clos_rel_LR_TYPE_SUBST_imp :
  ∀ (a b : Node) (R : Node → Node → Prop), subst_clos_rel R a b →
    (∀ (rho : Subst), subst_clos_rel R (LR_TYPE_SUBST rho a) (LR_TYPE_SUBST rho b)) := by
  intro a b R h r
  cases h with
  | intro p q k l g =>
    rw [LR_TYPE_SUBST_compose _ _ _ k,LR_TYPE_SUBST_compose _ _ _ l]
    exact .intro p q k l g

/- HOL4: !ctxt a b. (subst_clos_rel (dependency ctxt))⁺ a b
  ==>  !rho. (subst_clos_rel (dependency ctxt))⁺ (LR_TYPE_SUBST rho a) (LR_TYPE_SUBST rho b) -/
theorem trans_subst_clos_is_substitutive :
  ∀ (ctxt : List update) (a b : Node), TC (subst_clos_rel (dependency ctxt)) a b →
    (∀ (rho : Subst), TC (subst_clos_rel (dependency ctxt)) (LR_TYPE_SUBST rho a) (LR_TYPE_SUBST rho b)) := by
  intro c a b h r
  induction h with
  | base _ _ g => exact .base _ _ (subst_clos_rel_LR_TYPE_SUBST_imp _ _ _ g r)
  | step _ _ _ _ _ i j => exact .step _ _ _ i j

/- HOL4: terminating(normalise_rel R) ==> terminating R -/
theorem terminating_normalise_rel (R : type × term → type × term → Prop) :
  terminating (normalise_rel R) → terminating R := by
  rintro h B ⟨x,hx⟩
  let f := Prod.map normalise_tyvars normalise_tvars
  obtain ⟨_,⟨a,ha,rfl⟩,g⟩ := h (fun y => ∃ z, B z ∧ y = f z) ⟨_,x,hx,rfl⟩
  exact ⟨a,ha,fun b r hb => g (f b) ⟨a,b,r,rfl,rfl⟩ ⟨b,hb,rfl⟩⟩

/- HOL4: subst_clos(λx y. R1 x y \/ R2 x y) = (λx y. (subst_clos R1) x y \/ (subst_clos R2) x y) -/
theorem subst_clos_disj (R1 R2 : Node → Node → Prop) :
  subst_clos (fun (x y : Node) => R1 x y ∨ R2 x y) = (fun (x y : Node) => subst_clos R1 x y ∨ subst_clos R2 x y) := by
  funext x y; simp [subst_clos,or_and_right,and_or_left,exists_or]

/- HOL4: normalise_rel(λx y. R1 x y \/ R2 x y) = (λx y. (normalise_rel R1) x y \/ (normalise_rel R2) x y) -/
theorem normalise_rel_disj (R1 R2 : type × term → type × term → Prop) :
  normalise_rel (fun (x y : type × term) => R1 x y ∨
    R2 x y) = (fun (x y : type × term) => normalise_rel R1 x y ∨ normalise_rel R2 x y) := by
  funext x y; simp [normalise_rel,or_and_right,and_or_left,exists_or]

/- HOL4: subst_clos (λx y. F) = (λx y. F) -/
theorem subst_clos_empty :
  subst_clos (fun (x y : Node) => False) = (fun (x y : Node) => False) := by
  funext x y; simp [subst_clos]

/- HOL4: !R R'. {(x,y) | R x y ∨ R' x y} = {(x,y) | R x y} ∪ {(x,y) | R' x y} -/
theorem rel_set_union {α β : Type} [Nonempty α] [Nonempty β] :
  ∀ (R R' : α → β → Prop), ((fun (x, y) => R x y ∨ R' x y) : α × β →
    Prop) = UNION ((fun (x, y) => R x y) : α × β → Prop) ((fun (x, y) => R' x y) : α × β → Prop) := by
  intros; rfl

/- HOL4: bounded_subst_clos (λx y. F) = (λx y. F) -/
theorem bounded_subst_clos_empty :
  bounded_subst_clos (fun (x y : Node) => False) = (fun (x y : Node) => False) := by
  funext x y; simp [bounded_subst_clos]

/- HOL4: !R u v. bounded_subst_clos R u v ==> subst_clos R u v -/
theorem bounded_subst_clos_IMP_subst_clos :
  ∀ (R : Node → Node → Prop) (u v : Node), bounded_subst_clos R u v → subst_clos R u v := by
  rintro R u v ⟨a,b,s,h,g,r,_⟩; exact ⟨a,b,s,h,g,r⟩

/- HOL4: !a b. a ++ b extends [] ==>
     b extends [] -/
theorem extends_APPEND_NIL :
  ∀ (a b : List update), «extends» (a ++ b) [] → «extends» b [] := by
  intro a b h
  induction a with
  | nil => exact h
  | cons u l ih =>
    rw [List.cons_append] at h
    cases h with
    | step _ y _ g r =>
      obtain ⟨v,e,_⟩ := g
      cases e; exact ih r

/- HOL4: !a b. a::b extends [] ==> a updates b -/
theorem extends_NIL_CONS_updates :
  ∀ (a : update) (b : List update), «extends» (a :: b) [] → updates a b := by
  intro a b h
  cases h with
  | step _ y _ g r =>
    obtain ⟨v,e,m⟩ := g
    cases e; exact m

/- HOL4: ctxt extends [] /\ MEM (ConstSpec ov cl prop) ctxt /\
  MEM (name,trm) cl ==> MEM name (MAP FST (const_list ctxt)) -/
theorem MEM_ConstSpec_const_list (ctxt : List update) (ov : Prop) (cl : List (mlstring × term)) (prop :
    term) (name : mlstring) (trm : term) :
  «extends» ctxt [] ∧ MEM (ConstSpec ov cl prop) ctxt ∧
    MEM (name, trm) cl → MEM name (MAP Prod.fst (const_list ctxt)) := by
  rintro ⟨e,m,b⟩
  induction ctxt with
  | nil => cases m
  | cons u c ih =>
    have step := extends_NIL_CONS_updates _ _ e
    change name ∈ MAP Prod.fst (consts_of_upd u ++ const_list c)
    rw [MAP,List.map_append,List.mem_append]
    rcases List.mem_cons.mp m with rfl|m
    · cases step with
      | new_specification _ _ _ k =>
        unfold constspec_ok at k
        split at k
        · obtain ⟨v,_,_,a,_⟩ := k.2.2 _ _ b
          right
          generalize const_list c = l at *
          clear ih k
          induction l with
          | nil => simp [ALOOKUP] at a
          | cons p l i =>
            rw [ALOOKUP] at a
            split at a
            · simp_all
            · exact .tail _ (i a)
        · rename_i h
          left
          simp [consts_of_upd,h,MAP,Function.comp_def]
          exact ⟨trm,b⟩
    · exact .inr (ih (extends_APPEND_NIL [u] c e) m)

/- HOL4: !a b. a::b extends [] <=> (a updates b) /\ (b extends []) -/
theorem extends_NIL_CONS_extends :
  ∀ (a : update) (b : List update), «extends» (a :: b) [] ↔ updates a b ∧ «extends» b [] := by
  intro a b
  exact ⟨fun h => ⟨extends_NIL_CONS_updates _ _ h,extends_APPEND_NIL [a] b h⟩,fun h => .step _ _ _ ⟨a,rfl,h.1⟩ h.2⟩

/- HOL4: upd updates ctxt /\ orth_ctxt ctxt /\ ctxt extends []
  ==> orth_ctxt(upd::ctxt) -/
theorem update_ctxt_orth (upd : update) (ctxt : List update) :
  updates upd ctxt ∧ orth_ctxt ctxt ∧ «extends» ctxt [] → orth_ctxt (upd :: ctxt) := by
  rintro ⟨h,⟨c,t⟩,e⟩
  have fresh (n p a r) (u : TypeDefn n p a r = upd) :
      n ∉ MAP Prod.fst (type_list ctxt) := by
    subst upd
    exact (disjNames.mp (updKeys h).2.1 n (.head _))
  have spec (o l p) (u : ConstSpec o l p = upd) :
      orth_ctxt (upd::ctxt) ∨ ALL_DISTINCT (MAP Prod.fst l) ∧
        ∀ n d, (n,d) ∈ l → n ∉ MAP Prod.fst (const_list ctxt) := by
    subst upd
    cases h with
    | new_specification _ _ _ k =>
      unfold constspec_ok at k
      split at k
      · exact .inl k.2.1
      · rw [ctxt_tmsof,keyDomain] at k
        exact .inr ⟨k.1,fun n d m => k.2 _ (List.mem_map.mpr ⟨_,m,rfl⟩)⟩
  constructor
  · intro o u l k p q n m a b i j f g z
    by_cases nm : n = m
    · subst m
      rcases List.mem_cons.mp i with i|i
      · rcases spec _ _ _ i with ok|⟨d,r⟩
        · exact ok.1 _ _ _ _ _ _ _ _ _ _ (by rw [i]; exact .head _) j f g z
        rcases List.mem_cons.mp j with j|j
        · cases i.trans j.symm
          exact False.elim (z (proj_unique _ d f g rfl))
        · exact False.elim (r _ _ f (MEM_ConstSpec_const_list _ _ _ _ _ _ ⟨e,j,g⟩))
      rcases List.mem_cons.mp j with j|j
      · rcases spec _ _ _ j with ok|⟨_,r⟩
        · exact ok.1 _ _ _ _ _ _ _ _ _ _ (.tail _ i) (by rw [j]; exact .head _) f g z
        · exact False.elim (r _ _ g (MEM_ConstSpec_const_list _ _ _ _ _ _ ⟨e,i,f⟩))
      · exact c _ _ _ _ _ _ _ _ _ _ i j f g z
    · exact Or.inl nm
  · intro n m p q a b r s i j z
    rcases List.mem_cons.mp i with i|i <;> rcases List.mem_cons.mp j with j|j
    · cases i.trans j.symm; exact False.elim (z rfl)
    · rintro ⟨_,⟨u,rfl⟩,v,hv⟩
      simp only [absType,TYPE_SUBST] at hv
      cases type.Tyapp.inj hv |>.1
      exact fresh _ _ _ _ i (MEM_type_list _ _ _ _ _ j)
    · rintro ⟨_,⟨u,rfl⟩,v,hv⟩
      simp only [absType,TYPE_SUBST] at hv
      cases type.Tyapp.inj hv |>.1
      exact fresh _ _ _ _ j (MEM_type_list _ _ _ _ _ i)
    · exact t _ _ _ _ _ _ _ _ i j z

/- HOL4: ctxt extends [] ==> orth_ctxt ctxt -/
theorem extends_nil_orth (ctxt : List update) :
  «extends» ctxt [] → orth_ctxt ctxt := by
  intro e
  induction ctxt with
  | nil => simp [orth_ctxt]
  | cons u c ih =>
    obtain ⟨p,q⟩ := (extends_NIL_CONS_extends _ _).mp e
    exact update_ctxt_orth _ _ ⟨p,ih q,q⟩

/- HOL4: terminating R /\
  (!x y. R x y ==> R' x y) /\
  (!x y. R' x y ==> (R x y /\ m y <= (m x):num) \/ m y < (m x):num) ==>
  terminating R' -/
end overloading_holSyntaxExtra

namespace Aux.M14PartA
open HOL mlstring holSyntaxLib overloading_holSyntax overloading_holSyntaxExtra

theorem smallNat (P : Nat → Prop) (h : ∃ n, P n) : ∃ n, P n ∧ ∀ k, k < n → ¬ P k := by
  obtain ⟨n,p⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases q : ∃ k, k < n ∧ P k
    · obtain ⟨k,e,r⟩ := q
      exact ih k e r
    · exact ⟨n,p,fun k e r => q ⟨k,e,r⟩⟩

end Aux.M14PartA

namespace overloading_holSyntaxExtra
open HOL mlstring holSyntaxLib overloading_holSyntax _root_.Aux.M14PartA

theorem terminating_measure_ext {α : Type} [Nonempty α] (R R' : α → α → Prop) (m : α → Nat) :
  terminating R ∧ (∀ (x y : α), R x y → R' x y) ∧ (∀ (x y : α), R' x y → R x y ∧
    m y ≤ m x ∨ m y < m x) → terminating R' := by
  rintro ⟨h,_,k⟩ B ⟨w,p⟩
  have ex : ∃ n, ∃ x, B x ∧ m x = n := ⟨_,w,p,rfl⟩
  obtain ⟨n,⟨z,b,e⟩,minn⟩ := smallNat _ ex
  obtain ⟨x,⟨q,r⟩,s⟩ := h (fun x => B x ∧ m x = n) ⟨z,b,e⟩
  refine ⟨x,q,fun y edge by' => ?_⟩
  have l : n ≤ m y := Nat.le_of_not_gt fun f => minn _ f ⟨y,by',rfl⟩
  rcases k x y edge with ⟨a,c⟩|a
  · exact s y a ⟨by',by omega⟩
  · omega

/- HOL4: (dependency ctxt (h a2) (i b2))
  ==>
  (?a1 b1 c1.
   f c2 a2 = f c1 a1 /\
   g c2 b2 = g c1 b1 /\
   dependency ctxt (h a1) (i b1)) -/
theorem mk_witness1 {α β γ δ ε : Type} [Nonempty α] [Nonempty β] [Nonempty γ] [Nonempty δ] [Nonempty ε]
    (ctxt : List update) (h : α → Node) (a2 : α) (i : β → Node) (b2 : β) (f : γ → α → δ) (c2 : γ) (g : γ →
    β → ε) :
  dependency ctxt (h a2) (i b2) → (∃ (a1 : α) (b1 : β) (c1 : γ), f c2 a2 = f c1 a1 ∧ g c2 b2 = g c1 b1 ∧
    dependency ctxt (h a1) (i b1)) := by
  exact fun p => ⟨a2,b2,c2,rfl,rfl,p⟩

/- HOL4: (dependency ctxt (h b2) (i a2))
  ==>
  (?a1 b1 c1.
   f c2 a2 = f c1 a1 /\
   g c2 b2 = g c1 b1 /\
   dependency ctxt (h b1) (i a1)) -/
theorem mk_witness2 {α β γ δ ε : Type} [Nonempty α] [Nonempty β] [Nonempty γ] [Nonempty δ] [Nonempty ε]
    (ctxt : List update) (h : β → Node) (b2 : β) (i : α → Node) (a2 : α) (f : γ → α → δ) (c2 : γ) (g : γ →
    β → ε) :
  dependency ctxt (h b2) (i a2) → (∃ (a1 : α) (b1 : β) (c1 : γ), f c2 a2 = f c1 a1 ∧ g c2 b2 = g c1 b1 ∧
    dependency ctxt (h b1) (i a1)) := by
  exact fun p => ⟨a2,b2,c2,rfl,rfl,p⟩

/- HOL4: MAX_LIST l = 0 <=> EVERY (combin$C $= 0) l -/
theorem MAX_LIST_eq_0 (l : List Nat) :
  MAX_LIST l = 0 ↔ EVERY (flip Eq 0) l := by
  induction l with
  | nil => simp [MAX_LIST,EVERY]
  | cons a l ih =>
    rw [MAX_LIST,MAX,EVERY,← ih]
    simp only [flip]; split <;> omega

/- HOL4: ~MEM c (MAP FST (type_list ctxt)) /\
  type_ok (tysof ctxt) ty ==>
  tydepth [c] ty = 0 -/
theorem type_ok_tydepth (c : mlstring) (ctxt : List update) (ty : type) :
  ¬ MEM c (MAP Prod.fst (type_list ctxt)) ∧ type_ok (ctxt_tysof ctxt) ty → tydepth [c] ty = 0 := by
  rintro ⟨h,k⟩
  induction ty using tyInd with
  | var => simp [tydepth]
  | app n l ih =>
    rw [type_ok] at k
    have ne : n ≠ c := by
      rintro rfl
      apply h
      change LIST_TO_SET (MAP Prod.fst (type_list ctxt)) n
      rw [← keyDomain]
      change ((ctxt_tysof ctxt).look n).isSome = true
      rw [show (ctxt_tysof ctxt).look n = _ from k.1]
      simp
    simp only [tydepth,List.mem_singleton,if_neg ne,MAX_LIST_eq_0,every_iff,flip]
    intro x m
    obtain ⟨t,p,rfl⟩ := List.mem_map.mp m
    exact ih t p (every_iff.mp k.2 t p)

/- HOL4: MAX_LIST l1 = MAX_SET(set l1) -/
theorem MAX_LIST_MAX_SET (l1 : List Nat) :
  MAX_LIST l1 = MAX_SET (LIST_TO_SET l1) := by
  have p := (maxSetPick (LIST_TO_SET l1)).property (finBound l1 (fun _ m => m))
  unfold MAX_SET
  by_cases k : LIST_TO_SET l1 = EMPTY
  · rw [p.2 k]
    cases l1 with
    | nil => rfl
    | cons x xs => exact False.elim (Eq.mp (congrFun k x) (List.mem_cons_self ..))
  obtain ⟨m,b⟩ := p.1 k
  apply Nat.le_antisymm _ (MAX_LIST_MEM_local _ _ m)
  generalize (maxSetPick (LIST_TO_SET l1)).val = n at *
  clear p m k
  induction l1 with
  | nil => simp [MAX_LIST]
  | cons x xs ih =>
    have a := b x (.head _)
    have c := ih (fun y e => b y (.tail _ e))
    rw [MAX_LIST,MAX]; split <;> omega

/- HOL4: set(FOLDR (λx y. LIST_UNION (f x) y) b ls) =
  set b ∪ set(FLAT(MAP f ls)) -/
theorem set_foldr_list_union {α β : Type} [Nonempty α] [Nonempty β] (f : α →
    List β) (b : List β) (ls : List α) :
  LIST_TO_SET (FOLDR (fun (x : α) (y : List β) => LIST_UNION (f x) y) b ls) = UNION (LIST_TO_SET b)
    (LIST_TO_SET (FLAT (MAP f ls))) := by
  funext x
  induction ls with
  | nil => simp [LIST_TO_SET,UNION,FOLDR,FLAT,MAP]
  | cons a l ih =>
    simp only [LIST_TO_SET,UNION,FOLDR,FLAT,MAP,List.foldr_cons,List.map_cons,List.flatten_cons,List.mem_append,holSyntaxLib.MEM_LIST_UNION,MEM] at *
    rw [union_mem_aux]
    grind

/- HOL4: !m l. set (tyvars (Tyapp m l)) = set (FLAT (MAP tyvars l)) -/
theorem tyvars_Tyapp :
  ∀ (m : mlstring) (l : List type), LIST_TO_SET (tyvars (Tyapp m l)) = LIST_TO_SET (FLAT (MAP tyvars l)) := by
  exact tyvars_tyapp

/- HOL4: !t t' s s'.  TYPE_SUBST s t = t'
  /\ (∀x. MEM x (tyvars t) ⇒ TYPE_SUBST s (Tyvar x) = TYPE_SUBST s' (Tyvar x))
  ⇒ TYPE_SUBST s' t = t' -/
theorem TYPE_SUBST_instance_tyvars :
  ∀ (t t' : type) (s s' : Subst), TYPE_SUBST s t = t' ∧
    (∀ (x : mlstring), MEM x (tyvars t) → TYPE_SUBST s (Tyvar x) = TYPE_SUBST s' (Tyvar x)) →
    TYPE_SUBST s' t = t' := by
  rintro t _ s r ⟨rfl,h⟩
  apply (TYPE_SUBST_tyvars ..).mpr
  simpa only [TYPE_SUBST] using h

/- HOL4: tydepth c ty = 0 ==>
  tydepth c (TYPE_SUBST sigma ty) =
  MAX_LIST (MAP (tydepth c)
                (MAP (TYPE_SUBST sigma)
                     (MAP Tyvar (tyvars ty)))) -/
theorem tydepth_TYPE_SUBST (c : List mlstring) (ty : type) (sigma : Subst) :
  tydepth c ty = 0 → tydepth c (TYPE_SUBST sigma ty) = MAX_LIST (MAP (tydepth c) (MAP (TYPE_SUBST sigma)
    (MAP Tyvar (tyvars ty)))) := by
  intro h
  have le (l : List Nat) (k : Nat) (p : ∀ i ∈ l, i ≤ k) : MAX_LIST l ≤ k := by
    induction l with
    | nil => simp [MAX_LIST]
    | cons a l ih =>
      have x := p a (.head _)
      have y := ih (fun i m => p i (.tail _ m))
      rw [MAX_LIST,MAX]; split <;> omega
  let f := fun a => tydepth c (TYPE_SUBST sigma (Tyvar a))
  change _ = MAX_LIST (List.map _ (List.map _ (List.map _ _)))
  simp only [List.map_map,Function.comp_def]
  induction ty using tyInd with
  | var a => simp [tyvars,MAX_LIST,MAX]
  | app n ts ih =>
    rw [tydepth] at h
    split at h
    · omega
    · rename_i k
      rw [TYPE_SUBST,tydepth]
      simp only [MAP,k,if_false,List.map_map,Function.comp_def]
      have g (t) (m : t ∈ ts) := ih t m (every_iff.mp ((MAX_LIST_eq_0 _).mp h) _ (List.mem_map_of_mem m))
      apply Nat.le_antisymm <;> apply le <;> intro x m
      · obtain ⟨t,p,rfl⟩ := List.mem_map.mp m
        rw [g t p]
        apply le
        intro y q
        obtain ⟨a,b,rfl⟩ := List.mem_map.mp q
        exact MAX_LIST_MEM_local _ _ (List.mem_map_of_mem (Aux.mem_app.mpr ⟨_,p,b⟩))
      · obtain ⟨a,p,rfl⟩ := List.mem_map.mp m
        obtain ⟨t,b,r⟩ := Aux.mem_app.mp p
        apply Nat.le_trans _ (MAX_LIST_MEM_local _ _ (List.mem_map_of_mem b))
        rw [g t b]
        exact MAX_LIST_MEM_local _ _ (List.mem_map_of_mem r)

/- HOL4: a ++ b extends [] ==> DISJOINT (FDOM(tmsof a)) (FDOM(tmsof b)) /\ DISJOINT (FDOM(tysof a)) (FDOM(tysof b)) -/
theorem extends_NIL_DISJOINT (a b : List update) :
  «extends» (a ++ b) [] → DISJOINT (FDOM (ctxt_tmsof a)) (FDOM (ctxt_tmsof b)) ∧
    DISJOINT (FDOM (ctxt_tysof a)) (FDOM (ctxt_tysof b)) := by
  intro e
  have sep {α : Type} (l r : List α) (h : ALL_DISTINCT (l ++ r)) :
      DISJOINT (LIST_TO_SET l) (LIST_TO_SET r) := by
    rw [disjList]
    induction l with
    | nil => simp
    | cons x xs ih =>
      rw [List.cons_append,ALL_DISTINCT] at h
      intro y m p
      rcases List.mem_cons.mp m with rfl|m
      · exact h.1 (List.mem_append.mpr (.inr p))
      · exact ih h.2 y m p
  obtain ⟨p,q⟩ := extends_ALL_DISTINCT _ _ e
  rw [ctxt_tmsof,ctxt_tmsof,ctxt_tysof,ctxt_tysof,keyDomain,keyDomain,keyDomain,keyDomain]
  constructor
  · apply sep
    simpa [const_list,MAP,flat_aux] using q (by simp [const_list,MAP,FLAT,ALL_DISTINCT])
  · apply sep
    simpa [type_list,MAP,flat_aux] using p (by simp [type_list,MAP,FLAT,ALL_DISTINCT])

/- HOL4: ctxt extends [] /\
  MEM (TypeDefn name pred abs rep) ctxt ==>
  term_ok (sigof ctxt) pred -/
theorem extends_update_ok_TypeDefn (ctxt : List update) (name : mlstring) (pred : term) (abs rep : mlstring) :
  «extends» ctxt [] ∧ MEM (TypeDefn name pred abs rep) ctxt → term_ok (ctxt_sigof ctxt) pred := by
  rintro ⟨e,m⟩
  induction ctxt with
  | nil => cases m
  | cons u c ih =>
    obtain ⟨p,q⟩ := (extends_NIL_CONS_extends ..).mp e
    apply term_ok_updates _ _ _ p
    rcases List.mem_cons.mp m with rfl|m
    · cases p with
      | new_type_definition a _ _ _ _ _ =>
        have k := (proves_term_ok _ _ a).2.1.1
        rw [term_ok] at k
        exact k.1
    · exact ih q m

/- HOL4: ctxt extends [] /\ is_std_sig (sigof ctxt) /\
  MEM (TypeDefn name pred abs rep) ctxt ==>
  type_ok (tysof ctxt) (domain(typeof pred)) -/
theorem extends_update_ok_TypeDefn' (ctxt : List update) (name : mlstring) (pred : term) (abs rep : mlstring) :
  «extends» ctxt [] ∧ is_std_sig (ctxt_sigof ctxt) ∧
    MEM (TypeDefn name pred abs rep) ctxt → type_ok (ctxt_tysof ctxt) (domain (typeof pred)) := by
  rintro ⟨e,s,m⟩
  have k := term_ok_type_ok _ _ ⟨s,extends_update_ok_TypeDefn _ _ _ _ _ ⟨e,m⟩⟩
  apply subtype_type_ok _ _ _ ⟨k,?_⟩
  cases typeof pred with
  | Tyvar => exact .refl _
  | Tyapp n l =>
    cases l with
    | nil => exact .refl _
    | cons a l => exact .step _ _ _ (.rule (.head _)) (.refl _)

/- HOL4: ctxt extends [] /\ is_std_sig (sigof ctxt) /\
  MEM (TypeDefn name pred abs rep) ctxt /\ MEM a (tyvars(domain(typeof pred))) ==>
  MEM a (tvars pred) -/
theorem extends_update_ok_TypeDefn'' (ctxt : List update) (name : mlstring) (pred : term) (abs rep a :
    mlstring) :
  «extends» ctxt [] ∧ is_std_sig (ctxt_sigof ctxt) ∧ MEM (TypeDefn name pred abs rep) ctxt ∧
    MEM a (tyvars (domain (typeof pred))) → MEM a (tvars pred) := by
  rintro ⟨e,s,m,k⟩
  have w := term_ok_welltyped _ _ (extends_update_ok_TypeDefn _ _ _ _ _ ⟨e,m⟩)
  apply tyvars_typeof_subset_tvars _ _ ((WELLTYPED _).mp w) a
  generalize typeof pred = t at *
  cases t with
  | Tyvar => exact k
  | Tyapp n l =>
    cases l with
    | nil => exact k
    | cons => exact Aux.mem_app.mpr ⟨_,.head _,k⟩

/- HOL4: ctxt extends [] /\
  MEM (ConstSpec ov cl prop) ctxt /\
  MEM (name,cdefn) cl
  ==>
  term_ok (sigof ctxt) cdefn /\ type_ok (tysof ctxt) (typeof cdefn) -/
theorem extends_update_ok_ConstSpec (ctxt : List update) (ov : Prop) (cl : List (mlstring × term)) (prop :
    term) (name : mlstring) (cdefn : term) :
  «extends» ctxt [] ∧ MEM (ConstSpec ov cl prop) ctxt ∧
    MEM (name, cdefn) cl → term_ok (ctxt_sigof ctxt) cdefn ∧ type_ok (ctxt_tysof ctxt) (typeof cdefn) := by
  rintro ⟨e,m,h⟩
  induction ctxt with
  | nil => cases m
  | cons u c ih =>
    obtain ⟨p,q⟩ := (extends_NIL_CONS_extends ..).mp e
    suffices term_ok (ctxt_sigof c) cdefn ∧ type_ok (ctxt_tysof c) (typeof cdefn) from
      ⟨term_ok_updates _ _ _ p this.1,type_ok_extend _ _ _ ⟨(updSub p).2,this.2⟩⟩
    rcases List.mem_cons.mp m with rfl|m
    · cases p with
      | new_specification a _ _ _ =>
        have s := (proves_theory_ok _ _ a).2.2
        have k := (every_iff.mp (proves_term_ok _ _ a).2.2 _ (List.mem_map_of_mem h)).1
        have b := ((term_ok_equation _ _ _ s).mp k).2.1
        exact ⟨b,term_ok_type_ok _ _ ⟨s,b⟩⟩
    · exact ih q m

/- HOL4: ctxt extends [] /\
  MEM (NewConst c ty) ctxt
  ==>
  term_ok (sigof ctxt) (Const c ty) /\ type_ok (tysof ctxt) ty -/
theorem extends_update_ok_NewConst (ctxt : List update) (c : mlstring) (ty : type) :
  «extends» ctxt [] ∧ MEM (NewConst c ty) ctxt → term_ok (ctxt_sigof ctxt) (Const c ty) ∧
    type_ok (ctxt_tysof ctxt) ty := by
  rintro ⟨e,m⟩
  induction ctxt with
  | nil => cases m
  | cons u l ih =>
    obtain ⟨p,q⟩ := (extends_NIL_CONS_extends ..).mp e
    rcases List.mem_cons.mp m with rfl|m
    · cases p with
      | new_constant a b =>
        have g := type_ok_extend _ _ _ ⟨(updSub (.new_constant (ty := ty) a b)).2,b⟩
        rw [term_ok]
        exact ⟨⟨ty,by simp [tmsof,ctxt_sigof,ctxt_tmsof,const_list,MAP,FLAT,consts_of_upd,FLOOKUP,alist_to_fmap,FUPDATE],g,is_instance_refl _⟩,g⟩
    · obtain ⟨a,b⟩ := ih q m
      exact ⟨term_ok_updates _ _ _ p a,type_ok_extend _ _ _ ⟨(updSub p).2,b⟩⟩

/- HOL4: ctxt extends [] /\
  MEM (ConstSpec ov cl prop) ctxt /\
  MEM (name,cdefn) cl
  ==>
  (!x. MEM x (tvars cdefn) ==> MEM x (tyvars (typeof cdefn))) -/
theorem extends_update_ok_ConstSpec' (ctxt : List update) (ov : Prop) (cl : List (mlstring × term)) (prop
    : term) (name : mlstring) (cdefn : term) :
  «extends» ctxt [] ∧ MEM (ConstSpec ov cl prop) ctxt ∧
    MEM (name, cdefn) cl → (∀ (x : mlstring), MEM x (tvars cdefn) → MEM x (tyvars (typeof cdefn))) := by
  rintro ⟨e,m,h⟩
  induction ctxt with
  | nil => cases m
  | cons u c ih =>
    obtain ⟨p,q⟩ := (extends_NIL_CONS_extends ..).mp e
    rcases List.mem_cons.mp m with rfl|m
    · cases p with
      | new_specification _ a _ _ => exact (every_iff.mp a _ (List.mem_map_of_mem h)).2
    · exact ih q m

/- HOL4: !t x sig. MEM x (allTypes' t) /\ type_ok sig t ==> type_ok sig x -/
theorem allTypes'_type_ok :
  ∀ (t x : type) (sig : tysig), MEM x (allTypes' t) ∧ type_ok sig t → type_ok sig x := by
  exact fun t x s h => subtype_type_ok _ _ _ ⟨h.2,allTypes_subtype _ _ h.1⟩

/- HOL4: ∀sig t. is_std_sig sig ∧ (!x. MEM x (allTypes' t) ⇒ type_ok (tysof sig) x) ⇒ type_ok (tysof sig) t -/
theorem allTypes'_type_ok2 :
  ∀ (sig : overloading_holSyntax.sig) (t : type), is_std_sig sig ∧
    (∀ (x : type), MEM x (allTypes' t) → type_ok (tysof sig) x) → type_ok (tysof sig) t := by
  rintro sg t ⟨s,h⟩
  induction t using tyInd with
  | var => simp [type_ok]
  | app n l ih =>
    rw [allTypes'] at h
    split at h
    · rename_i k
      rw [type_ok,every_iff]
      refine ⟨by rw [k.1]; simpa [LENGTH,k.2] using s.1,?_⟩
      exact fun x m => ih x m fun y p => h y (List.mem_flatten.mpr ⟨_,List.mem_map_of_mem m,p⟩)
    · split at h
      · rename_i k
        rw [k.1,k.2,type_ok]
        exact ⟨s.2.1,trivial⟩
      · exact h _ (.head _)

/- HOL4: !tm x sig. MEM x (allTypes tm) /\ term_ok sig tm
   ==> type_ok (tysof sig) x -/
theorem allTypes_type_ok :
  ∀ (tm : term) (x : type) (sig : overloading_holSyntax.sig), MEM x (allTypes tm) ∧
    term_ok sig tm → type_ok (tysof sig) x := by
  intro t x s
  induction t with
  | Var => exact fun h => allTypes'_type_ok _ _ _ ⟨h.1,(by simpa [term_ok] using h.2)⟩
  | Const =>
    simp only [term_ok,allTypes]
    rintro ⟨m,_,_,g,_⟩; exact allTypes'_type_ok _ _ _ ⟨m,g⟩
  | Comb => simp only [allTypes,term_ok,MEM,List.mem_append] at *; grind
  | Abs v t _ i =>
    simp only [term_ok]
    rintro ⟨h,n,u,rfl,g,f⟩
    rw [allTypes] at h
    rcases List.mem_append.mp h with h|h
    · exact allTypes'_type_ok u x _ ⟨h,g⟩
    · exact i ⟨h,f⟩

/- HOL4: !ty0 x ty.
    MEM x (tyvars ty) /\ MEM ty (allTypes' ty0) ==>
    MEM x (tyvars ty0) -/
theorem MEM_tyvars_allTypes' :
  ∀ (ty0 : type) (x : mlstring) (ty : type), MEM x (tyvars ty) ∧ MEM ty (allTypes' ty0) → MEM x (tyvars ty0) := by
  rintro t x u ⟨h,g⟩; exact (subtype_tyvars ..).mpr (chain ((subtype_tyvars ..).mp h) (allTypes_subtype _ _ g))

/- HOL4: !x ty trm.
    MEM x (tyvars ty) /\ MEM ty (allTypes trm) ==>
    MEM x (tvars trm) -/
theorem MEM_tyvars_allTypes :
  ∀ (x : mlstring) (ty : type) (trm : term), MEM x (tyvars ty) ∧ MEM ty (allTypes trm) → MEM x (tvars trm) := by
  intro x u t
  induction t <;> simp only [allTypes,tvars,MEM,List.mem_append,Aux.mem_union] at *
  all_goals first | exact fun h => MEM_tyvars_allTypes' _ _ _ h | grind

/- HOL4: MEM c (allCInsts trm) /\
  term_ok sig trm ==>
  term_ok sig c -/
theorem allCInsts_term_ok (c trm : term) (sig : overloading_holSyntax.sig) :
  MEM c (allCInsts trm) ∧ term_ok sig trm → term_ok sig c := by
  induction trm with
  | Var => simp [allCInsts,MEM]
  | Const a t =>
    cases t <;> rw [allCInsts]
    · simp [MEM,tvars]; grind
    · split <;> simp [MEM,tvars] <;> grind
  | Comb => simp only [allCInsts,MEM,List.mem_append,term_ok,tvars,Aux.mem_union] at *; grind
  | Abs => simp only [allCInsts,term_ok,tvars,Aux.mem_union] at *; grind

/- HOL4: MEM c (allCInsts trm) ==>
  ?name ty. c = Const name ty -/
theorem allCInsts_is_Const (c trm : term) :
  MEM c (allCInsts trm) → (∃ (name : mlstring) (ty : type), c = Const name ty) := by
  induction trm with
  | Var => simp [allCInsts,MEM]
  | Const a t =>
    cases t <;> rw [allCInsts]
    · simp [MEM,tvars]; grind
    · split <;> simp [MEM,tvars] <;> grind
  | Comb => simp only [allCInsts,MEM,List.mem_append,term_ok,tvars,Aux.mem_union] at *; grind
  | Abs => simp only [allCInsts,term_ok,tvars,Aux.mem_union] at *; grind

/- HOL4: MEM (Const c ty) (allCInsts trm) /\ MEM v (tyvars ty) ==>
  MEM v (tvars trm) -/
theorem allCInsts_tyvars (c : mlstring) (ty : type) (trm : term) (v : mlstring) :
  MEM (Const c ty) (allCInsts trm) ∧ MEM v (tyvars ty) → MEM v (tvars trm) := by
  induction trm with
  | Var => simp [allCInsts,MEM]
  | Const a t =>
    cases t <;> rw [allCInsts]
    · simp [MEM,tvars]; grind
    · split <;> simp [MEM,tvars] <;> grind
  | Comb => simp only [allCInsts,MEM,List.mem_append,term_ok,tvars,Aux.mem_union] at *; grind
  | Abs => simp only [allCInsts,term_ok,tvars,Aux.mem_union] at *; grind

/- HOL4: NewType c ty updates ctxt /\ ctxt extends [] /\ is_std_sig (sigof ctxt) /\
  subst_clos(dependency(NewType c ty::ctxt)) x y ==>
  (subst_clos(dependency ctxt) x y /\
    tytmdepth [c] [] y <= tytmdepth [c] [] x) \/
  tytmdepth [c] [] y < tytmdepth [c] [] x -/
end overloading_holSyntaxExtra

namespace Aux.M14PartA
open HOL mlstring holSyntaxLib overloading_holSyntax overloading_holSyntaxExtra

theorem maxMem {l : List Nat} {n : Nat} (h : n ∈ l) : n ≤ MAX_LIST l := by
  induction h with
  | head => rw [MAX_LIST,MAX]; split <;> omega
  | tail _ _ i => rw [MAX_LIST,MAX]; split <;> omega

theorem maxBound {l : List Nat} {n : Nat} (h : ∀ x ∈ l, x ≤ n) : MAX_LIST l ≤ n := by
  induction l with
  | nil => simp [MAX_LIST]
  | cons x l ih =>
    have a := h x (.head _)
    have b := ih (fun y m => h y (.tail _ m))
    rw [MAX_LIST,MAX]; split <;> omega

theorem subDepth (c : List mlstring) (s : Subst) {x : mlstring} {t : type} (m : x ∈ tyvars t) :
    tydepth c (TYPE_SUBST s (Tyvar x)) ≤ tydepth c (TYPE_SUBST s t) := by
  induction t using tyInd with
  | var a => simp [tyvars] at m; subst a; exact Nat.le_refl _
  | app n l ih =>
    have h : LIST_TO_SET (tyvars (Tyapp n l)) x := m
    rw [tyvars_Tyapp] at h
    obtain ⟨u,r,j⟩ := flatMem.mp h
    have k := ih u r j
    rw [TYPE_SUBST.eq_2,tydepth.eq_2]
    have z := maxMem (List.mem_map_of_mem (f := tydepth c)
      (List.mem_map_of_mem (f := TYPE_SUBST s) r))
    dsimp only [MAP]; split <;> omega

theorem depBound {c : List mlstring} (s : Subst) {t : type} {k : Nat} (z : tydepth c t = 0)
    (h : ∀ x ∈ tyvars t, tydepth c (TYPE_SUBST s (Tyvar x)) ≤ k) :
    tydepth c (TYPE_SUBST s t) ≤ k := by
  rw [tydepth_TYPE_SUBST _ _ _ z]
  apply maxBound
  intro y m
  obtain ⟨_,a,rfl⟩ := List.mem_map.mp m
  obtain ⟨_,b,rfl⟩ := List.mem_map.mp a
  obtain ⟨x,p,rfl⟩ := List.mem_map.mp b
  exact h _ p

theorem absDepth (c : List mlstring) (s : Subst) {x n : mlstring} {p : term} (h : x ∈ tvars p) :
    tydepth c (TYPE_SUBST s (Tyvar x)) + (if n ∈ c then 1 else 0) ≤
      tydepth c (TYPE_SUBST s (absType n p)) := by
  have m := (sortPerm p).mem_iff.mpr h
  have z := maxMem (List.mem_map_of_mem (f := tydepth c)
    (List.mem_map_of_mem (f := TYPE_SUBST s) (List.mem_map_of_mem (f := Tyvar) m)))
  rw [absType,TYPE_SUBST.eq_2,tydepth.eq_2]
  simp only [mlstring_sort,MAP] at z ⊢
  split <;> omega

theorem arDepth (c : List mlstring) (s : Subst) (u v x : type)
    (m : x ∈ v :: allTypes' u) :
    tydepth c (TYPE_SUBST s x) ≤ tydepth c (TYPE_SUBST s (Fun u v)) ∧
    tydepth c (TYPE_SUBST s x) ≤ tydepth c (TYPE_SUBST s (Fun v u)) := by
  have sub : subtype x v ∨ subtype x u := by
    rcases List.mem_cons.mp m with rfl|m
    · exact .inl (.refl _)
    · exact .inr (allTypes_subtype _ _ m)
  have aux {a b} (h : subtype a b) :
      tydepth c (TYPE_SUBST s a) ≤ tydepth c (TYPE_SUBST s b) := by
    induction h with
    | refl => exact Nat.le_refl _
    | step a b d h _ i =>
      cases h with
      | rule m =>
        apply Nat.le_trans _ i
        rw [TYPE_SUBST.eq_2,tydepth.eq_2]
        have z := maxMem (List.mem_map_of_mem (f := tydepth c)
          (List.mem_map_of_mem (f := TYPE_SUBST s) m))
        dsimp only [MAP]; split <;> omega
  have g := sub.imp aux aux
  simp only [Fun,TYPE_SUBST,MAP,List.map_cons,List.map_nil,tydepth,MAX_LIST,MAX]
  simp only [show ∀ x y, (if x < y then y else x : Nat) = max x y by intros; split <;> omega]; split <;> omega

theorem constDepth (c l : List mlstring) (s : Subst) (n : mlstring) (t : type) :
    tytmdepth c l (LR_TYPE_SUBST s (.inr (Const n t))) =
      tydepth c (TYPE_SUBST s t) + if n ∈ l then 1 else 0 := by
  simp [tytmdepth,LR_TYPE_SUBST,SUM_MAP,INST,INST_CORE,RESULT,tydepth']

theorem inlDepth (c l : List mlstring) (s : Subst) (t : type) :
    tytmdepth c l (LR_TYPE_SUBST s (.inl t)) = tydepth c (TYPE_SUBST s t) := rfl

theorem ntDepth (c : List mlstring) (n : mlstring) (k : Nat) {x : mlstring} (m : x ∈ tyNames k)
    (s : Subst) : tydepth c (TYPE_SUBST s (Tyvar x)) + (if n ∈ c then 1 else 0) ≤
      tydepth c (TYPE_SUBST s (Tyapp n (MAP Tyvar (tyNames k)))) := by
  have z := maxMem (List.mem_map_of_mem (f := tydepth c)
    (List.mem_map_of_mem (f := TYPE_SUBST s) (List.mem_map_of_mem (f := Tyvar) m)))
  rw [TYPE_SUBST.eq_2,tydepth.eq_2]
  dsimp only [MAP]; split <;> omega

theorem depSplit {u : update} {c : List update} {x y : Node} (h : dependency (u::c) x y) :
    dependency c x y ∨ dependency [u] x y := by
  cases h with
  | cc h m a b =>
    rcases List.mem_cons.mp h with rfl|h
    · exact .inr (.cc (.head _) m a b)
    · exact .inl (.cc h m a b)
  | ct h m a b =>
    rcases List.mem_cons.mp h with rfl|h
    · exact .inr (.ct (.head _) m a b)
    · exact .inl (.ct h m a b)
  | tt h b =>
    rcases List.mem_cons.mp h with rfl|h
    · exact .inr (.tt (.head _) b)
    · exact .inl (.tt h b)
  | tc h b =>
    rcases List.mem_cons.mp h with rfl|h
    · exact .inr (.tc (.head _) b)
    · exact .inl (.tc h b)
  | nc m h =>
    rcases List.mem_cons.mp h with rfl|h
    · exact .inr (.nc m (.head _))
    · exact .inl (.nc m h)
  | nt h m =>
    rcases List.mem_cons.mp h with rfl|h
    · exact .inr (.nt (.head _) m)
    · exact .inl (.nt h m)
  | ar h m a b j g =>
    rcases List.mem_cons.mp h with rfl|h
    · exact .inr (.ar (.head _) m a b j g)
    · exact .inl (.ar h m a b j g)

theorem depConst {ctx : List update} {l : List mlstring}
    (fresh : ∀ x ∈ l, x ∉ FDOM (ctxt_tmsof ctx))
    {d : term} (ok : term_ok (ctxt_sigof ctx) d)
    {x : mlstring} {t : type} (m : Const x t ∈ allCInsts d) :
    x ∉ l ∧ type_ok (ctxt_tysof ctx) t := by
  have k := allCInsts_term_ok _ _ _ ⟨m,ok⟩
  rw [term_ok] at k
  obtain ⟨v,h,a,_⟩ := k
  refine ⟨fun e => fresh x e ?_,a⟩
  change (FLOOKUP (tmsof (ctxt_sigof ctx)) x).isSome = true
  rw [h]; rfl

theorem oldDepth {ctx : List update} {c l : List mlstring}
    (e : «extends» ctx []) (fresh : ∀ x ∈ l, x ∉ FDOM (ctxt_tmsof ctx))
    (zero : ∀ t, type_ok (ctxt_tysof ctx) t → tydepth c t = 0)
    {x y : Node} (d : dependency ctx x y) (s : Subst) :
    tytmdepth c l (LR_TYPE_SUBST s y) ≤ tytmdepth c l (LR_TYPE_SUBST s x) := by
  cases d with
  | @cc o r p n b t a h m w j =>
    obtain ⟨z,v,rfl⟩ := allCInsts_is_Const _ _ j
    have ok := (extends_update_ok_ConstSpec _ _ _ _ _ _ ⟨e,h,m⟩).1
    obtain ⟨ne,k⟩ := depConst fresh ok j
    rw [constDepth,constDepth,if_neg ne,Nat.add_zero,← WELLTYPED_LEMMA _ _ w]
    apply Nat.le_trans _ (Nat.le_add_right _ _)
    apply depBound _ (zero _ k)
    intro y q
    exact subDepth _ _ (extends_update_ok_ConstSpec' _ _ _ _ _ _ ⟨e,h,m⟩ y
      (allCInsts_tyvars _ _ _ _ ⟨j,q⟩))
  | ct h m w j =>
    have ok := (extends_update_ok_ConstSpec _ _ _ _ _ _ ⟨e,h,m⟩).1
    rw [inlDepth,constDepth,← WELLTYPED_LEMMA _ _ w]
    apply Nat.le_trans _ (Nat.le_add_right _ _)
    apply depBound _ (zero _ (allTypes_type_ok _ _ _ ⟨j,ok⟩))
    intro y q
    exact subDepth _ _ (extends_update_ok_ConstSpec' _ _ _ _ _ _ ⟨e,h,m⟩ y
      (MEM_tyvars_allTypes _ _ _ ⟨q,j⟩))
  | @tt n p a r x h j =>
    have ok := extends_update_ok_TypeDefn _ _ _ _ _ ⟨e,h⟩
    rw [inlDepth,inlDepth]
    apply depBound _ (zero _ (allTypes_type_ok _ _ _ ⟨j,ok⟩))
    intro y q
    exact Nat.le_trans (Nat.le_add_right _ _) (absDepth _ _ (MEM_tyvars_allTypes _ _ _ ⟨q,j⟩))
  | tc h j =>
    obtain ⟨z,v,rfl⟩ := allCInsts_is_Const _ _ j
    have ok := extends_update_ok_TypeDefn _ _ _ _ _ ⟨e,h⟩
    obtain ⟨ne,k⟩ := depConst fresh ok j
    rw [constDepth,inlDepth,if_neg ne,Nat.add_zero]
    apply depBound _ (zero _ k)
    intro y q
    exact Nat.le_trans (Nat.le_add_right _ _) (absDepth _ _ (allCInsts_tyvars _ _ _ _ ⟨j,q⟩))
  | nc j h =>
    have k := (extends_update_ok_NewConst _ _ _ ⟨e,h⟩).2
    rw [inlDepth,constDepth]
    apply Nat.le_trans _ (Nat.le_add_right _ _)
    apply depBound _ (zero _ (allTypes'_type_ok _ _ _ ⟨j,k⟩))
    exact fun _ q => subDepth _ _ (MEM_tyvars_allTypes' _ _ _ ⟨q,j⟩)
  | nt h m => exact Nat.le_trans (Nat.le_add_right _ _) (ntDepth _ _ _ m _)
  | ar h _ _ _ m r =>
    have z := arDepth c s _ _ _ m
    rcases r with rfl|rfl <;> rw [inlDepth,constDepth] <;> omega

theorem depthStep {u : update} {ctx : List update} {c l : List mlstring} {x y : Node}
    (e : «extends» ctx []) (fresh : ∀ x ∈ l, x ∉ FDOM (ctxt_tmsof ctx))
    (zero : ∀ t, type_ok (ctxt_tysof ctx) t → tydepth c t = 0)
    (h : subst_clos (dependency (u::ctx)) x y)
    (new : ∀ x y, dependency [u] x y → ∀ s,
      tytmdepth c l (LR_TYPE_SUBST s y) < tytmdepth c l (LR_TYPE_SUBST s x)) :
    subst_clos (dependency ctx) x y ∧ tytmdepth c l y ≤ tytmdepth c l x ∨ tytmdepth c l y < tytmdepth c l x := by
  obtain ⟨a,b,s,rfl,rfl,d⟩ := h
  rcases depSplit d with k|k
  · exact .inl ⟨⟨_,_,_,rfl,rfl,k⟩,oldDepth e fresh zero k s⟩
  · exact .inr (new _ _ k s)

end Aux.M14PartA

namespace overloading_holSyntaxExtra
open HOL mlstring holSyntaxLib overloading_holSyntax _root_.Aux.M14PartA

theorem terminating_updates_NewType (c : mlstring) (ty : Nat) (ctxt : List update) (x y : Node) :
  updates (NewType c ty) ctxt ∧ «extends» ctxt [] ∧ is_std_sig (ctxt_sigof ctxt) ∧
    subst_clos (dependency (NewType c ty :: ctxt)) x y → subst_clos (dependency ctxt) x y ∧
    tytmdepth [c] [] y ≤ tytmdepth [c] [] x ∨ tytmdepth [c] [] y < tytmdepth [c] [] x := by
  rintro ⟨h,e,_,m⟩
  cases h with
  | new_type f =>
    rw [ctxt_tysof,keyDomain] at f
    apply depthStep e (by simp) (fun t k => type_ok_tydepth c ctxt t ⟨f,k⟩) m
    intro x y h s
    cases h <;> simp_all only [List.mem_singleton,reduceCtorEq]
    rename_i a b z j k
    cases j
    exact (by simpa [inlDepth] using ntDepth [c] c ty k s)

/- HOL4: !ty. tydepth [] ty = 0 -/
theorem tydepth_nil :
  ∀ (ty : type), tydepth [] ty = 0 := by
  intro t
  induction t using tyInd with
  | var => simp [tydepth]
  | app n l ih =>
    simp [tydepth,MAX_LIST_eq_0,every_iff,flip,ih]
    exact ih

/- HOL4: NewConst c ty updates ctxt /\ ctxt extends [] /\ is_std_sig (sigof ctxt) /\
  subst_clos(dependency(NewConst c ty::ctxt)) x y ==>
  (subst_clos(dependency ctxt) x y /\
    tytmdepth [] [c] y <= tytmdepth [] [c] x) \/
  tytmdepth [] [c] y < tytmdepth [] [c] x -/
theorem terminating_updates_NewConst (c : mlstring) (ty : type) (ctxt : List update) (x y : Node) :
  updates (NewConst c ty) ctxt ∧ «extends» ctxt [] ∧ is_std_sig (ctxt_sigof ctxt) ∧
    subst_clos (dependency (NewConst c ty :: ctxt)) x y → subst_clos (dependency ctxt) x y ∧
    tytmdepth [] [c] y ≤ tytmdepth [] [c] x ∨ tytmdepth [] [c] y < tytmdepth [] [c] x := by
  rintro ⟨h,e,_,m⟩
  cases h with
  | new_constant f k =>
    apply depthStep e (by simpa using f) (fun t _ => tydepth_nil t) m
    intro x y h s
    cases h <;> simp_all only [List.mem_singleton,reduceCtorEq]
    rename_i _ _ _ j eq
    cases eq
    simp [inlDepth,constDepth,tydepth_nil]

/- HOL4: ConstSpec F eqs prop updates ctxt /\ ctxt extends [] /\ is_std_sig (sigof ctxt) /\
  subst_clos(dependency(ConstSpec F eqs prop::ctxt)) x y ==>
  (subst_clos(dependency ctxt) x y /\
    tytmdepth [] (MAP FST eqs) y <= tytmdepth [] (MAP FST eqs) x) \/
  tytmdepth [] (MAP FST eqs) y < tytmdepth [] (MAP FST eqs) x -/
theorem terminating_updates_ConstSpec (eqs : List (mlstring × term)) (prop : term) (ctxt : List update) (x
    y : Node) :
  updates (ConstSpec False eqs prop) ctxt ∧ «extends» ctxt [] ∧ is_std_sig (ctxt_sigof ctxt) ∧
    subst_clos (dependency (ConstSpec False eqs prop :: ctxt)) x y → subst_clos (dependency ctxt) x y ∧
    tytmdepth [] (MAP Prod.fst eqs) y ≤ tytmdepth [] (MAP Prod.fst eqs) x ∨
    tytmdepth [] (MAP Prod.fst eqs) y < tytmdepth [] (MAP Prod.fst eqs) x := by
  rintro ⟨h,e,g,m⟩
  have fresh : ∀ n ∈ MAP Prod.fst eqs, n ∉ FDOM (ctxt_tmsof ctxt) := by
    cases h with
    | new_specification _ _ _ k =>
      rw [constspec_ok,if_neg (by simp)] at k; exact k.2
  apply depthStep e fresh (fun t _ => tydepth_nil t) m
  intro x y d s
  cases d <;> simp only [List.mem_singleton,reduceCtorEq] at * <;> try contradiction
  case cc o l p n b t a v w j u =>
    cases u
    obtain ⟨z,r,rfl⟩ := allCInsts_is_Const _ _ j
    have k := (depConst fresh (specBody h g v).1 j).1
    have r : n ∈ MAP Prod.fst eqs := List.mem_map.mpr ⟨_,v,rfl⟩
    rw [constDepth,constDepth,tydepth_nil,tydepth_nil,if_neg k,if_pos r]
    omega
  case ct o l p n b t a v w j u =>
    cases u
    have r : n ∈ MAP Prod.fst eqs := List.mem_map.mpr ⟨_,v,rfl⟩
    rw [inlDepth,constDepth,tydepth_nil,tydepth_nil,if_pos r]
    omega

/- HOL4: TypeDefn name pred abs rep updates ctxt /\ ctxt extends [] /\ is_std_sig (sigof ctxt) /\
  subst_clos(dependency(TypeDefn name pred abs rep::ctxt)) x y ==>
  (subst_clos(dependency ctxt) x y /\
    tytmdepth [name] [abs;rep] y <= tytmdepth [name] [abs;rep] x) \/
  tytmdepth [name] [abs;rep] y < tytmdepth [name] [abs;rep] x -/
theorem terminating_updates_TypeDefn (name : mlstring) (pred : term) (abs rep : mlstring) (ctxt : List
    update) (x y : Node) :
  updates (TypeDefn name pred abs rep) ctxt ∧ «extends» ctxt [] ∧ is_std_sig (ctxt_sigof ctxt) ∧
    subst_clos (dependency (TypeDefn name pred abs rep :: ctxt)) x y → subst_clos (dependency ctxt) x y ∧
    tytmdepth [name] [abs, rep] y ≤ tytmdepth [name] [abs, rep] x ∨
    tytmdepth [name] [abs, rep] y < tytmdepth [name] [abs, rep] x := by
  rintro ⟨h,e,g,m⟩
  have facts : (∀ n ∈ [abs,rep], n ∉ FDOM (ctxt_tmsof ctxt)) ∧
      ∀ t, type_ok (ctxt_tysof ctxt) t → tydepth [name] t = 0 := by
    cases h with
    | new_type_definition _ _ f a r _ =>
      rw [ctxt_tysof,keyDomain] at f
      exact ⟨by simp [a,r],fun t k => type_ok_tydepth _ _ _ ⟨f,k⟩⟩
  have ok := (predBody h g).1
  apply depthStep e facts.1 facts.2 m
  intro x y d s
  have strict (t : type) (k : type_ok (ctxt_tysof ctxt) t) (v : ∀ a ∈ tyvars t, a ∈ tvars pred) :
      tydepth [name] (TYPE_SUBST s t) < tydepth [name] (TYPE_SUBST s (absType name pred)) := by
    have pos : 0 < tydepth [name] (TYPE_SUBST s (absType name pred)) := by
      rw [absType,TYPE_SUBST,tydepth]; simp; omega
    have z : tydepth [name] (TYPE_SUBST s t) ≤ tydepth [name] (TYPE_SUBST s (absType name pred)) - 1 := by
      apply depBound _ (facts.2 _ k)
      intro a j
      have w := absDepth [name] s (n := name) (v _ j)
      simp only [List.mem_singleton,if_true] at w
      omega
    omega
  cases d <;> simp only [List.mem_singleton,reduceCtorEq] at * <;> try contradiction
  case tt n p a r t j u =>
    cases u
    rw [inlDepth,inlDepth]
    exact strict _ (allTypes_type_ok _ _ _ ⟨j,ok⟩) fun _ k => MEM_tyvars_allTypes _ _ _ ⟨k,j⟩
  case tc n p a r t j u =>
    cases u
    obtain ⟨z,w,rfl⟩ := allCInsts_is_Const _ _ j
    obtain ⟨ne,k⟩ := depConst facts.1 ok j
    rw [constDepth,if_neg ne,Nat.add_zero,inlDepth]
    exact strict _ k fun _ q => allCInsts_tyvars _ _ _ _ ⟨j,q⟩
  case ar n p a r u v t z _ _ _ j b h1 =>
    cases h1
    have k := arDepth [name] s u v t j
    rcases b with rfl|rfl <;> rw [inlDepth,constDepth,if_pos (by simp)] <;> omega

/- HOL4: upd updates ctxt /\ ctxt extends [] /\ is_std_sig (sigof ctxt) /\
  terminating(subst_clos(dependency ctxt)) ==>
  terminating(subst_clos(dependency(upd::ctxt))) -/
theorem updates_preserves_terminating (upd : update) (ctxt : List update) :
  updates upd ctxt ∧ «extends» ctxt [] ∧ is_std_sig (ctxt_sigof ctxt) ∧
    terminating (subst_clos (dependency ctxt)) → terminating (subst_clos (dependency (upd :: ctxt))) := by
  rintro ⟨p,e,s,t⟩
  have f := fun x y => subst_clos_dependency_mono x y ctxt upd
  cases upd with
  | NewType c k =>
    exact terminating_measure_ext _ _ (tytmdepth [c] []) ⟨t,f,fun x y h => terminating_updates_NewType _ _ _ _ _ ⟨p,e,s,h⟩⟩
  | NewConst c k =>
    exact terminating_measure_ext _ _ (tytmdepth [] [c]) ⟨t,f,fun x y h => terminating_updates_NewConst _ _ _ _ _ ⟨p,e,s,h⟩⟩
  | NewAxiom => rw [dependency_simps]; exact t
  | TypeDefn n v a r =>
    exact terminating_measure_ext _ _ (tytmdepth [n] [a,r]) ⟨t,f,fun x y h => terminating_updates_TypeDefn _ _ _ _ _ _ _ ⟨p,e,s,h⟩⟩
  | ConstSpec o l v =>
    by_cases b : o
    · cases p with
      | new_specification _ _ _ g =>
        rw [constspec_ok,if_pos b] at g
        exact g.1
    · rw [eq_false b] at p f ⊢
      exact terminating_measure_ext _ _ (tytmdepth [] (MAP Prod.fst l)) ⟨t,f,fun x y h => terminating_updates_ConstSpec _ _ _ _ _ ⟨p,e,s,h⟩⟩

/- HOL4: !a b. a extends b ==> ?c. a = c ++ b -/
theorem extends_appends :
  ∀ (a b : List update), «extends» a b → (∃ (c : List update), a = c ++ b) := by
  intro a b h
  induction h with
  | refl x => exact ⟨[],rfl⟩
  | step x y z h _ ih =>
    obtain ⟨u,rfl,_⟩ := h
    obtain ⟨l,rfl⟩ := ih
    exact ⟨u::l,rfl⟩

/- HOL4: init_ctxt extends [] -/
theorem init_ctxt_extends :
  «extends» init_ctxt [] := by
  unfold init_ctxt
  refine .step _ _ _ ⟨_,rfl,.new_constant ?_ ?_⟩ (.step _ _ _ ⟨_,rfl,.new_type ?_⟩
    (.step _ _ _ ⟨_,rfl,.new_type ?_⟩ (.refl _)))
  all_goals simp [ctxt_tmsof,ctxt_tysof,const_list,type_list,types_of_upd,consts_of_upd,MAP,FLAT,
    Fun,overloading_holSyntax.Bool,type_ok,EVERY,FLOOKUP,alist_to_fmap,FUPDATE,Membership.mem,FDOM,FEMPTY,boolFun,Ne.symm boolFun]

/- HOL4: is_std_sig(sigof init_ctxt) -/
theorem is_std_sig_init :
  is_std_sig (ctxt_sigof init_ctxt) := by
  simp [is_std_sig,ctxt_sigof,tysof,tmsof,init_ctxt,ctxt_tmsof,ctxt_tysof,const_list,type_list,
    types_of_upd,consts_of_upd,MAP,FLAT,FLOOKUP,alist_to_fmap,FUPDATE,FEMPTY,boolFun,Ne.symm boolFun]

/- HOL4: ctxt extends init_ctxt ==>
  terminating(subst_clos(dependency ctxt)) -/
theorem extends_init_ctxt_terminating (ctxt : List update) :
  «extends» ctxt init_ctxt → terminating (subst_clos (dependency ctxt)) := by
  intro h
  suffices «extends» ctxt [] ∧ is_std_sig (ctxt_sigof ctxt) ∧ terminating (subst_clos (dependency ctxt)) from this.2.2
  refine extends_ind (fun c => «extends» c [] ∧ is_std_sig (ctxt_sigof c) ∧ terminating (subst_clos (dependency c))) ?_ _ _ h
    ⟨init_ctxt_extends,is_std_sig_init,init_ctxt_wf.2⟩
  rintro u c ⟨k,b,s,t⟩
  exact ⟨.step _ _ _ ⟨_,rfl,k⟩ b,is_std_sig_extend _ _ _ _ ⟨s,(updSub k).2,(updSub k).1⟩,
    updates_preserves_terminating _ _ ⟨k,b,s,t⟩⟩

/- HOL4: ∀name tm ctxt.
    theory_ok (thyof ctxt) ∧
    term_ok (sigof ctxt) tm ∧
    name ∉ FDOM (tmsof ctxt) ∧
    CLOSED tm ∧
    set (tvars tm) ⊆ set (tyvars (typeof tm))
    ⇒ ConstDef name tm updates ctxt -/
theorem ConstDef_updates :
  ∀ (name : mlstring) (tm : term) (ctxt : List update), theory_ok (thyof ctxt) ∧
    term_ok (ctxt_sigof ctxt) tm ∧ ¬ IN name (FDOM (ctxt_tmsof ctxt)) ∧ CLOSED tm ∧
    SUBSET (LIST_TO_SET (tvars tm)) (LIST_TO_SET (tyvars (typeof tm))) → updates (ConstDef name tm) ctxt := by
  rintro n t c ⟨h,g,k,b,q⟩
  have s := h.2.2
  have v : term_ok (ctxt_sigof c) (Var n (typeof t)) := term_ok_type_ok _ _ ⟨s,g⟩
  have e := (term_ok_equation _ _ _ s).mpr ⟨v,g,rfl⟩
  refine .new_specification (.ASSUME h ((welltyped_equation ..).mp (term_ok_welltyped _ _ e)) e) ⟨⟨b,q⟩,trivial⟩ ?_ ?_
  · intro x ty m
    simp [vfree_in_equation,overloading_holSyntax.Equal,VFREE_IN,b x ty] at m
    simp [MEM,MAP,m]
  · simp [constspec_ok,ALL_DISTINCT,MAP,MEM]
    exact k

/- HOL4: ∀upd ctxt. upd updates ctxt ⇒
    FLOOKUP (tmsof (thyof ctxt)) name = SOME ty ⇒
    FLOOKUP (tmsof (thyof (upd::ctxt))) name = SOME ty -/
theorem FLOOKUP_tmsof_updates (name : mlstring) (ty : type) :
  ∀ (upd : update) (ctxt : List update), updates upd ctxt → FLOOKUP (thy_tmsof (thyof ctxt)) name = some ty →
    FLOOKUP (thy_tmsof (thyof (upd :: ctxt))) name = some ty := by
  exact fun _ _ h e => subLook (updSub h).1 e

/- HOL4: ∀upd ctxt. upd updates ctxt ⇒
    FLOOKUP (tysof (thyof ctxt)) name = SOME a ⇒
    FLOOKUP (tysof (thyof (upd::ctxt))) name = SOME a -/
theorem FLOOKUP_tysof_updates (name : mlstring) (a : Nat) :
  ∀ (upd : update) (ctxt : List update), updates upd ctxt → FLOOKUP (thy_tysof (thyof ctxt)) name = some a →
    FLOOKUP (thy_tysof (thyof (upd :: ctxt))) name = some a := by
  exact fun _ _ h e => subLook (updSub h).2 e

/- HOL4: ∀ctxt2 ctxt1. ctxt1 extends ctxt2 ⇒
   (FLOOKUP (tysof (sigof ctxt2)) k = SOME v) ⇒
   (FLOOKUP (tysof (sigof ctxt1)) k = SOME v) -/
theorem FLOOKUP_tysof_extends (k : mlstring) (v : Nat) :
  ∀ (ctxt2 ctxt1 : List update), «extends» ctxt1 ctxt2 → FLOOKUP (tysof (ctxt_sigof ctxt2)) k = some v →
    FLOOKUP (tysof (ctxt_sigof ctxt1)) k = some v := by
  exact extends_ind (fun l => FLOOKUP (tysof (ctxt_sigof l)) k = some v)
    (fun _ _ h => subLook (updSub h.1).2 h.2)

/- HOL4: ∀ctxt2 ctxt1. ctxt1 extends ctxt2 ⇒
   (FLOOKUP (tmsof (sigof ctxt2)) k = SOME v) ⇒
   (FLOOKUP (tmsof (sigof ctxt1)) k = SOME v) -/
theorem FLOOKUP_tmsof_extends (k : mlstring) (v : type) :
  ∀ (ctxt2 ctxt1 : List update), «extends» ctxt1 ctxt2 → FLOOKUP (tmsof (ctxt_sigof ctxt2)) k = some v →
    FLOOKUP (tmsof (ctxt_sigof ctxt1)) k = some v := by
  exact extends_ind (fun l => FLOOKUP (tmsof (ctxt_sigof l)) k = some v)
    (fun _ _ h => subLook (updSub h.1).1 h.2)

/- HOL4: ∀ctxt2 ctxt1. ctxt2 extends ctxt1 ⇒
      tmsof ctxt1 ⊑ tmsof ctxt2 ∧
      tysof ctxt1 ⊑ tysof ctxt2 ∧
      axsof ctxt1 ⊆ axsof ctxt2 -/
theorem extends_sub :
  ∀ (ctxt2 ctxt1 : List update), «extends» ctxt2 ctxt1 → SUBMAP (ctxt_tmsof ctxt1) (ctxt_tmsof ctxt2) ∧
    SUBMAP (ctxt_tysof ctxt1) (ctxt_tysof ctxt2) ∧ SUBSET (ctxt_axsof ctxt1) (ctxt_axsof ctxt2) := by
  intro d c h
  induction h with
  | refl => exact ⟨fun _ m => ⟨m,rfl⟩,fun _ m => ⟨m,rfl⟩,fun _ m => m⟩
  | step _ _ _ p _ ih =>
    obtain ⟨u,rfl,k⟩ := p
    obtain ⟨a,b⟩ := updSub k
    have tr {β : Type} [Nonempty β] {x y z : fmap mlstring β} (i : SUBMAP x y) (j : SUBMAP y z) :
        SUBMAP x z := fun w m => ⟨(j w (i w m).1).1,(i w m).2.trans (j w (i w m).1).2⟩
    exact ⟨tr ih.1 a,tr ih.2.1 b,fun x m => List.mem_append.mpr (.inr (ih.2.2 x m))⟩

/- HOL4: !lhs tm.
      lhs |- tm
      ⇒
      !ctxt tms upd.
        lhs = (thyof ctxt,tms) ∧
        upd updates ctxt
        ⇒
        (thyof (upd::ctxt),tms) |- tm -/
theorem update_extension :
  ∀ (lhs : overloading_holSyntax.thy × List term) (tm : term), proves lhs tm →
    (∀ (ctxt : List update) (tms : List term) (upd : update), lhs = (thyof ctxt, tms) ∧
    updates upd ctxt → proves (thyof (upd :: ctxt), tms) tm) := by
  intro lhs t h
  induction h with
  | @ASSUME th p k a b =>
    rintro c l u ⟨e,g⟩; cases e
    exact .ASSUME (updates_theory_ok _ _ g k) a (term_ok_updates _ _ _ g b)
  | BETA k a b =>
    rintro c l u ⟨e,g⟩; cases e
    exact .BETA (updates_theory_ok _ _ g k) (type_ok_extend _ _ _ ⟨(updSub g).2,a⟩) (term_ok_updates _ _ _ g b)
  | REFL k a =>
    rintro c l u ⟨e,g⟩; cases e
    exact .REFL (updates_theory_ok _ _ g k) (term_ok_updates _ _ _ g a)
  | axioms k a =>
    rintro c l u ⟨e,g⟩; cases e
    exact .axioms (updates_theory_ok _ _ g k) (List.mem_append.mpr (.inr a))
  | ABS a b _ i =>
    rintro c l u ⟨e,g⟩; cases e
    exact .ABS a (type_ok_extend _ _ _ ⟨(updSub g).2,b⟩) (i _ _ _ ⟨rfl,g⟩)
  | DEDUCT_ANTISYM _ _ i j =>
    rintro c l u ⟨e,g⟩; cases e
    exact .DEDUCT_ANTISYM (i _ _ _ ⟨rfl,g⟩) (j _ _ _ ⟨rfl,g⟩)
  | EQ_MP _ _ a i j =>
    rintro c l u ⟨e,g⟩; cases e
    exact .EQ_MP (i _ _ _ ⟨rfl,g⟩) (j _ _ _ ⟨rfl,g⟩) a
  | MK_COMB _ _ a i j =>
    rintro c l u ⟨e,g⟩; cases e
    exact .MK_COMB (i _ _ _ ⟨rfl,g⟩) (j _ _ _ ⟨rfl,g⟩) a
  | INST a _ i =>
    rintro c l u ⟨e,g⟩; cases e
    refine .INST ?_ (i _ _ _ ⟨rfl,g⟩)
    intro x y m
    obtain ⟨n,t,p,q,r⟩ := a _ _ m
    exact ⟨n,t,p,q,term_ok_updates _ _ _ g r⟩
  | INST_TYPE a _ i =>
    rintro c l u ⟨e,g⟩; cases e
    exact .INST_TYPE (every_iff.mpr fun x m => type_ok_extend _ _ _ ⟨(updSub g).2,every_iff.mp a x m⟩)
      (i _ _ _ ⟨rfl,g⟩)

/- HOL4: ∀upd ctxt.  upd updates ctxt ⇒
    ∀h c.
    (thyof ctxt,h) |- c ⇒
    (thyof (upd::ctxt),h) |- c -/
theorem updates_proves :
  ∀ (upd : update) (ctxt : List update), updates upd ctxt →
    (∀ (h : List term) (c : term), proves (thyof ctxt, h) c → proves (thyof (upd :: ctxt), h) c) := by
  exact fun u c p h t q => update_extension _ _ q c h u ⟨rfl,p⟩

/- HOL4: !c2 c1.
     c2 extends c1
     ==>
     !h c.
       (thyof c1,h) |- c ==> (thyof c2,h) |- c -/
theorem extends_proves :
  ∀ (c2 c1 : List update), «extends» c2 c1 → (∀ (h : List term) (c : term), proves (thyof c1, h) c →
    proves (thyof c2, h) c) := by
  intro d c e h t
  exact extends_ind (fun l => proves (thyof l,h) t) (fun _ _ p => updates_proves _ _ p.1 h t p.2) c d e

/- HOL4: ∀sig. is_std_sig sig ⇒ ∀tm ty. term_ok sig tm ∧ ty ∈ types_in tm ⇒ type_ok (tysof sig) ty -/
theorem type_ok_types_in :
  ∀ (sig : overloading_holSyntax.sig), is_std_sig sig → (∀ (tm : term) (ty : type), term_ok sig tm ∧
    IN ty (types_in tm) → type_ok (tysof sig) ty) := by
  intro s _ t u
  induction t <;> simp_all [types_in,IN,INSERT,UNION,EMPTY,term_ok] <;> grind [term_ok]

/- HOL4: ∀t2 t1. VFREE_IN t1 t2 ⇒ typeof t1 ∈ types_in t2 -/
theorem VFREE_IN_types_in :
  ∀ (t2 t1 : term), VFREE_IN t1 t2 → IN (typeof t1) (types_in t2) := by
  intro t x; induction t <;> simp_all [types_in,IN,INSERT,UNION,EMPTY,VFREE_IN,typeof] <;> grind [typeof]

/- HOL4: ∀t x ty. Var x ty subterm t ⇒ ty ∈ types_in t -/
theorem Var_subterm_types_in :
  ∀ (t : term) (x : mlstring) (ty : type), subterm (Var x ty) t → IN ty (types_in t) := by
  intro t x u; induction t <;> simp_all [subterm_Var,subterm_Const,subterm_Comb,subterm_Abs,types_in,IN,INSERT,UNION,EMPTY] <;> grind

/- HOL4: ∀t x ty. Const x ty subterm t ⇒ ty ∈ types_in t -/
theorem Const_subterm_types_in :
  ∀ (t : term) (x : mlstring) (ty : type), subterm (Const x ty) t → IN ty (types_in t) := by
  intro t x u; induction t <;> simp_all [subterm_Var,subterm_Const,subterm_Comb,subterm_Abs,types_in,IN,INSERT,UNION,EMPTY] <;> grind

/- HOL4: ∀t1 t2 name args. (Tyapp name args) subtype (typeof t1) ∧ t1 subterm t2 ∧ welltyped t2 ∧ name ≠ «fun» ⇒
      ∃ty2. Tyapp name args subtype ty2 ∧ ty2 ∈ types_in t2 -/
theorem subterm_typeof_types_in :
  ∀ (t1 t2 : term) (name : mlstring) (args : List type), subtype (Tyapp name args) (typeof t1) ∧
    subterm t1 t2 ∧ welltyped t2 ∧ name ≠ (mlit "fun") → (∃ (ty2 : type), subtype (Tyapp name args) ty2 ∧
    IN ty2 (types_in t2)) := by
  rintro a b n l ⟨h,g,w,k⟩
  have p := (WELLTYPED a).mp (subterm_welltyped _ _ ⟨w,g⟩)
  generalize typeof a = u at p h
  clear w
  induction p with
  | var => exact ⟨_,h,Var_subterm_types_in _ _ _ g⟩
  | const => exact ⟨_,h,Const_subterm_types_in _ _ _ g⟩
  | comb _ _ i _ =>
    exact i (chain (.step _ _ _ .comb1 (.refl _)) g) (chain h (.step _ _ _ (.rule (.tail _ (.head _))) (.refl _)))
  | abs _ i =>
    rw [Fun,subtype_Tyapp] at h
    simp [MEM,k] at h
    rcases h with ⟨v,t,rfl|rfl⟩
    · exact ⟨_,t,Var_subterm_types_in _ _ _ (chain (.step _ _ _ .abs_var (.refl _)) g)⟩
    · exact i (chain (.step _ _ _ .abs_body (.refl _)) g) t

/- HOL4: ∀l1 l2. arities_match l1 l2 ⇒ (LENGTH l1 = LENGTH l2) -/
theorem arities_match_length :
  ∀ (l1 l2 : List type), arities_match l1 l2 → LENGTH l1 = LENGTH l2 := by
  intro l
  induction l with
  | nil => intro r; cases r <;> simp [arities_match,LENGTH]
  | cons a l ih =>
    intro r; cases r with
    | nil => simp [arities_match,LENGTH]
    | cons b r => cases a <;> cases b <;> simp [arities_match,LENGTH] <;> grind

/- HOL4: (arities_match [] ls = (ls = [])) ∧
    (arities_match ls [] = (ls = [])) -/
theorem arities_match_nil (ls : List type) :
  (arities_match [] ls ↔ ls = []) ∧ (arities_match ls [] ↔ ls = []) := by
  cases ls <;> simp [arities_match]

/- HOL4: arities_match (Tyvar v::ps) (ty::obs) = arities_match ps obs -/
theorem arities_match_Tyvar (v : mlstring) (ps : List type) (ty : type) (obs : List type) :
  arities_match (Tyvar v :: ps) (ty :: obs) ↔ arities_match ps obs := by
  simp [arities_match]

/- HOL4: ∀l1 l2 l3 l4.
    arities_match l1 l2 ∧ arities_match l3 l4 ⇒
    arities_match (l1++l3) (l2++l4) -/
theorem arities_match_append :
  ∀ (l1 l2 l3 l4 : List type), arities_match l1 l2 ∧ arities_match l3 l4 → arities_match (l1 ++ l3) (l2 ++ l4) := by
  intro l
  induction l with
  | nil => intro r; cases r <;> simp [arities_match]
  | cons a l ih =>
    intro r; cases r with
    | nil => simp [arities_match]
    | cons b r => cases a <;> cases b <;> simp [arities_match] <;> grind

/- HOL4: ∀ps obs sids s' ids'.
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
  ∀ (ps obs : List type) (sids : Subst × List mlstring) (s' : Subst) (ids' : List mlstring),
    arities_match ps obs ∧ DISJOINT (LIST_TO_SET (MAP Prod.snd (Prod.fst sids))) (LIST_TO_SET (MAP Tyvar
    (Prod.snd sids))) ∧ (∀ (name : mlstring), ¬ MEM (Tyvar name, Tyvar name) (Prod.fst sids)) ∧
    ALL_DISTINCT (MAP Prod.snd (Prod.fst sids)) ∧
    tymatch ps obs sids = some (s', ids') → (∃ (s1 : Subst) (ids1 : List mlstring),
    s' = s1 ++ Prod.fst sids ∧ ids' = ids1 ++ Prod.snd sids ∧
    DISJOINT (LIST_TO_SET (MAP Prod.snd s')) (LIST_TO_SET (MAP Tyvar ids')) ∧
    (∀ (name : mlstring), ¬ MEM (Tyvar name, Tyvar name) s') ∧ ALL_DISTINCT (MAP Prod.snd s') ∧
    MAP (TYPE_SUBST s') ps = obs) := by
  intro ps obs z r j
  induction ps using (_root_.measure overloading_holSyntaxExtra.Aux.Overloading.types_sz).wf.induction generalizing obs z with
  | h ps ih =>
    obtain ⟨s,i⟩ := z
    rintro ⟨a,d,k,n,h⟩
    cases ps with
    | nil =>
      cases obs with
      | nil =>
        rw [tymatch] at h; cases h
        exact ⟨[],[],rfl,rfl,d,k,n,rfl⟩
      | cons => rw [tymatch] at h <;> grind
    | cons p ps =>
      cases obs with
      | nil => rw [tymatch] at h <;> grind
      | cons t ts =>
        cases p with
        | Tyapp c l =>
          cases t with
          | Tyvar => rw [tymatch] at h <;> grind
          | Tyapp b u =>
            rw [tymatch] at h
            split at h
            · subst b
              rw [arities_match] at a
              have m := a.1 rfl
              obtain ⟨x,y,e,f,g,q,v,w⟩ := ih (l ++ ps) (by
                simp_wf
                simp [overloading_holSyntaxExtra.Aux.Overloading.types_sz,
                  overloading_holSyntaxExtra.Aux.Overloading.type_sz,
                  overloading_holSyntaxExtra.Aux.Overloading.types_sz_append])
                (u ++ ts) (s,i) ⟨arities_match_append _ _ _ _ ⟨m,a.2⟩,d,k,n,h⟩
              rw [MAP,List.map_append] at w
              have z := List.append_inj w (by rw [List.length_map]; exact arities_match_length _ _ m)
              exact ⟨x,y,e,f,g,q,v,by simp [MAP,TYPE_SUBST,z.1,z.2]⟩
            · contradiction
        | Tyvar b =>
          rw [arities_match_Tyvar] at a
          have go := ih ps (overloading_holSyntaxExtra.Aux.Overloading.types_sz_lt_cons _ _) ts
          have finish (s₀ : Subst) (i₀ : List mlstring) (x y)
              (sx : s₀ = x ++ s) (iy : i₀ = y ++ i)
              (dis : DISJOINT (LIST_TO_SET (MAP Prod.snd s₀)) (LIST_TO_SET (MAP Tyvar i₀)))
              (idn : ∀ c, ¬ MEM (Tyvar c,Tyvar c) s₀)
              (nd : ALL_DISTINCT (MAP Prod.snd s₀))
              (ok : (t,Tyvar b) ∈ s₀ ∨ t = Tyvar b ∧ b ∈ i₀)
              (run : tymatch ps ts (s₀,i₀) = some (r,j)) :
              ∃ s1 ids1, r = s1 ++ s ∧ j = ids1 ++ i ∧
                DISJOINT (LIST_TO_SET (MAP Prod.snd r)) (LIST_TO_SET (MAP Tyvar j)) ∧
                (∀ c, ¬ MEM (Tyvar c,Tyvar c) r) ∧ ALL_DISTINCT (MAP Prod.snd r) ∧
                MAP (TYPE_SUBST r) (Tyvar b::ps) = t::ts := by
            obtain ⟨p,q,h1,h2,g,u,v,w⟩ := go (s₀,i₀) ⟨a,dis,idn,nd,run⟩
            change r = p ++ s₀ at h1
            change j = q ++ i₀ at h2
            refine ⟨p ++ x,q ++ y,by simp [h1,sx],by simp [h2,iy],g,u,v,?_⟩
            rw [MAP] at w
            rw [MAP,List.map_cons,TYPE_SUBST,w]
            congr 1
            rcases ok with m|⟨rfl,m⟩
            · exact lookup_of_mem v (by rw [h1]; exact List.mem_append.mpr (.inr m))
            · apply REV_ASSOCD_NOT_MEM_drop
              intro l
              exact disjNames.mp g _ l (List.mem_map.mpr ⟨b,by rw [h2]; exact List.mem_append.mpr (.inr m),rfl⟩)
          rw [tymatch] at h
          simp only at h
          by_cases eq : REV_ASSOCD (Tyvar b) s (Tyvar b) = Tyvar b
          · have fresh : Tyvar b ∉ MAP Prod.snd s := by
              intro m
              obtain ⟨⟨v,u⟩,l,r⟩ := List.mem_map.mp m
              change u = Tyvar b at r; subst u
              have e := lookup_of_mem (d := Tyvar b) n l
              rw [eq] at e; subst v; exact k b l
            by_cases mem : MEM b i
            · simp only [eq,if_true,if_pos mem] at h
              split at h
              · rename_i et
                exact finish s i [] [] rfl rfl d k n (.inr ⟨et.symm,mem⟩) h
              · contradiction
            · simp only [eq,if_true,if_neg mem] at h
              split at h
              · rename_i et
                exact finish s (b::i) [] [b] rfl rfl (disjNames.mpr (by
                  intro v mv z
                  rcases List.mem_cons.mp z with rfl|z
                  · exact fresh mv
                  · exact disjNames.mp d _ mv z)) k n (.inr ⟨et.symm,.head _⟩) h
              · rename_i et
                refine finish ((t,Tyvar b)::s) i [_] [] rfl rfl ?_ ?_ ⟨fresh,n⟩ (.inl (.head _)) h
                · apply disjNames.mpr
                  intro v mv
                  rcases List.mem_cons.mp mv with rfl|mv
                  · simpa [LIST_TO_SET,MAP,MEM] using mem
                  · exact disjNames.mp d _ mv
                · intro c m
                  rcases List.mem_cons.mp m with u|u
                  · cases u; exact et rfl
                  · exact k _ u
          · simp only [if_neg eq] at h
            split at h
            · rename_i et
              have m := (REV_ASSOCD_MEM s (Tyvar b) (Tyvar b)).resolve_right eq
              rw [et] at m
              exact finish s i [] [] rfl rfl d k n (.inl m) h
            · contradiction

/- HOL4: ∀tys ty1 ty2.
    type_ok tys ty1 ∧ type_ok tys ty2 ⇒ arities_match [ty1] [ty2] -/
theorem type_ok_arities_match :
  ∀ (tys : tysig) (ty1 ty2 : type), type_ok tys ty1 ∧ type_ok tys ty2 → arities_match [ty1] [ty2] := by
  intro s t u
  induction t using tyInd generalizing u with
  | var => simp [arities_match]
  | app n l ih =>
    cases u with
    | Tyvar => simp [arities_match]
    | Tyapp m r =>
      simp only [type_ok,every_iff,arities_match,and_true]
      rintro ⟨⟨a,b⟩,c,d⟩ rfl
      have g := Option.some.inj (a.symm.trans c)
      clear a c
      induction l generalizing r with
      | nil => simp [LENGTH] at g; cases r <;> simp_all [arities_match]
      | cons x l i =>
        cases r with
        | nil => simp [LENGTH] at g
        | cons y r =>
          have f := ih x (.head _) y ⟨b x (.head _),d y (.head _)⟩
          have k := i (fun z m => ih z (.tail _ m)) r (fun z m => b z (.tail _ m))
            (fun z m => d z (.tail _ m)) (Nat.succ.inj g)
          cases x <;> cases y <;> simp_all only [arities_match,and_true] <;> grind

/- HOL4: ∀ty1 ty2 s. arities_match [ty1] [ty2] ⇒
    (match_type ty1 ty2 = SOME s) ⇒
    (TYPE_SUBST s ty1 = ty2) -/
theorem match_type_SOME :
  ∀ (ty1 ty2 : type) (s : Subst), arities_match [ty1] [ty2] → match_type ty1 ty2 = some s → TYPE_SUBST s ty1 = ty2 := by
  intro a b s h e
  unfold match_type at e
  cases k : tymatch [a] [b] ([],[]) with
  | none => simp [k,OPTION_MAP] at e
  | some p =>
    obtain ⟨u,v⟩ := p
    simp [k,OPTION_MAP] at e
    subst s
    obtain ⟨_,_,_,_,_,_,_,q⟩ := tymatch_SOME _ _ _ _ _ ⟨h,by simp [disjList,MAP],by simp [MEM],by simp [MAP,ALL_DISTINCT],k⟩
    simpa [MAP] using q

/- HOL4: !tm tm'.
  ACONV tm tm' /\ welltyped tm /\ welltyped tm' ==>
  set(tvars tm) = set(tvars tm') -/
end overloading_holSyntaxExtra

namespace Aux.M14PartA
open HOL mlstring holSyntaxLib overloading_holSyntax overloading_holSyntaxExtra

theorem ravars {e : List (term × term)} {p : term × term} (h : overloading_holSyntax.RACONV e p)
    (k : EVERY (fun (x,y) => welltyped x ∧ welltyped y ∧ typeof x = typeof y) e)
    (a : welltyped p.1) (b : welltyped p.2) : tvars p.1 = tvars p.2 := by
  obtain ⟨v,c,f,g⟩ := WELLTYPED_CLAUSES
  induction h with
  | var h =>
    have t := ALPHAVARS_TYPE _ _ _ ⟨h,k,a,b⟩
    simp only [typeof] at t
    simp [tvars,t]
  | const => rfl
  | comb _ _ i j =>
    obtain ⟨u,w,_⟩ := (f ..).mp a
    obtain ⟨m,n,_⟩ := (f ..).mp b
    simp only [tvars]
    exact congr (congrArg LIST_UNION (i k u m)) (j k w n)
  | abs e _ i =>
    obtain ⟨_,_,rfl,u⟩ := (g ..).mp a
    obtain ⟨_,_,rfl,w⟩ := (g ..).mp b
    have ih := i ⟨⟨v ..,v ..,e⟩,k⟩ u w
    simp only [typeof] at e
    simp only at ih
    simp [tvars,e,ih]

end Aux.M14PartA

namespace overloading_holSyntaxExtra
open HOL mlstring holSyntaxLib overloading_holSyntax _root_.Aux.M14PartA

theorem ACONV_tvars :
  ∀ (tm tm' : term), ACONV tm tm' ∧ welltyped tm ∧
    welltyped tm' → LIST_TO_SET (tvars tm) = LIST_TO_SET (tvars tm') := by
  rintro t u ⟨h,a,b⟩
  exact congrArg LIST_TO_SET (ravars h trivial a b)

/- HOL4: !ty tyin s.
  type_ok s ty /\
  (∀x. MEM x (tyvars ty) ⇒ type_ok s (TYPE_SUBST tyin (Tyvar x)))
   ⇒
  type_ok s (TYPE_SUBST tyin ty) -/
theorem type_ok_TYPE_SUBST_alt :
  ∀ (ty : type) (tyin : Subst) (s : tysig), type_ok s ty ∧
    (∀ (x : mlstring), MEM x (tyvars ty) → type_ok s (TYPE_SUBST tyin (Tyvar x))) →
    type_ok s (TYPE_SUBST tyin ty) := by
  intro t i s
  induction t using tyInd with
  | var a => exact fun h => h.2 a (by simp [MEM,tyvars])
  | app n ts ih =>
    simp only [type_ok, TYPE_SUBST,every_iff,MEM,Aux.mem_app,MAP,LENGTH,List.length_map,List.forall_mem_map]
    rintro ⟨⟨h,g⟩,f⟩
    exact ⟨h,fun t ht => ih t ht ⟨g t ht,fun a ha => by rw [TYPE_SUBST]; exact f a ⟨_,ht,ha⟩⟩⟩

/- HOL4: !sig tm tyin.
   (term_ok sig tm /\
    (!x. MEM x (tvars tm) ==> type_ok (tysof sig) (TYPE_SUBST tyin (Tyvar x))))
   ==> term_ok sig (INST tyin tm) -/
end overloading_holSyntaxExtra

namespace Aux.M14PartA
open HOL mlstring holSyntaxLib overloading_holSyntax overloading_holSyntaxExtra

theorem instRestrict (s r : Subst) (t : term) (w : welltyped t)
    (h : ∀ a ∈ tvars t, TYPE_SUBST s (Tyvar a) = TYPE_SUBST r (Tyvar a)) :
    dbINST s (db t) = dbINST r (db t) := by
  have f (a : type) (g : ∀ x ∈ tyvars a, TYPE_SUBST s (Tyvar x) = TYPE_SUBST r (Tyvar x)) :
      TYPE_SUBST s a = TYPE_SUBST r a := by
    rw [TYPE_SUBST_tyvars]
    intro x m
    simpa only [TYPE_SUBST] using (g x m).symm
  have bindEq (p : mlstring × type) (u : dbterm_t) (k : Nat)
      (w : dbINST s u = dbINST r u) : dbINST s (bind p k u) = dbINST r (bind p k u) := by
    induction u generalizing k <;> simp [overloading_holSyntaxExtra.bind,dbINST] at *
    all_goals try split
    all_goals simp_all [dbINST]
  induction t with
  | Var | Const => simp only [db,dbINST]; congr 1; exact f _ h
  | Comb a b i j =>
    simp only [tvars,Aux.mem_union] at h
    obtain ⟨g,k,_⟩ := (WELLTYPED_CLAUSES.2.2.1 ..).mp w
    simp [db,dbINST,i g (fun x p => h x (.inl p)),j k (fun x p => h x (.inr p))]
  | Abs v b i j =>
    simp only [tvars,Aux.mem_union] at h
    obtain ⟨_,_,rfl,g⟩ := (WELLTYPED_CLAUSES.2.2.2 ..).mp w
    simp only [db,dbINST]
    congr 1
    · apply f
      exact fun x p => h x (.inl p)
    · exact bindEq _ _ _ (j g (fun x p => h x (.inr p)))

end Aux.M14PartA

namespace overloading_holSyntaxExtra
open HOL mlstring holSyntaxLib overloading_holSyntax _root_.Aux.M14PartA

theorem term_ok_INST_strong :
  ∀ (sig : overloading_holSyntax.sig) (tm : term) (tyin : Subst), term_ok sig tm ∧
    (∀ (x : mlstring), MEM x (tvars tm) → type_ok (tysof sig) (TYPE_SUBST tyin (Tyvar x))) →
    term_ok sig (INST tyin tm) := by
  rintro sg t s ⟨p,k⟩
  let r := (tvars t).map fun x => (TYPE_SUBST s (Tyvar x),Tyvar x)
  have a : EVERY (type_ok (tysof sg)) (MAP Prod.fst r) := by
    apply every_iff.mpr
    simp [r,MAP,Function.comp_def]; exact k
  have b : ∀ x ∈ tvars t, TYPE_SUBST r (Tyvar x) = TYPE_SUBST s (Tyvar x) := by
    intro x h
    rw [TYPE_SUBST]
    apply lookup_of_mem
    · simp [r,MAP,Function.comp_def,nd]
      exact (nd.mp (tvars_ALL_DISTINCT _)).map Tyvar (by intros; simp_all)
    · exact List.mem_map_of_mem h
  have w := term_ok_welltyped _ _ p
  have d : ACONV (INST r t) (INST s t) := (ACONV_db _ _ ⟨INST_WELLTYPED _ _ w,INST_WELLTYPED _ _ w⟩).mpr (by rw [INST_dbINST _ _ w,INST_dbINST _ _ w]; exact instRestrict r s t w b)
  exact term_ok_aconv _ _ _ ⟨d,term_ok_INST _ _ _ ⟨p,a⟩,INST_WELLTYPED _ _ w⟩

/- HOL4: !m.
  ALOOKUP
   (GENLIST
     (λx.
       (Tyvar (implode (STRING #"a" (REPLICATE x #"a"))),
               f x)) m)
   (Tyvar (implode (STRING #"a" (REPLICATE n #"a")))) =
  ALOOKUP
    (GENLIST
     (λx. (x,f x)) m) n -/
end overloading_holSyntaxExtra

namespace Aux.M14PartA
open HOL mlstring holSyntaxLib overloading_holSyntax overloading_holSyntaxExtra

theorem genLookup {α β : Type} [Nonempty β] (f : Nat → β) (g : Nat → α) (m n : Nat)
    (inj : ∀ i, i < m → (g i = g n ↔ i = n)) :
    ALOOKUP (GENLIST (fun i => (g i, f i)) m) (g n) = ALOOKUP (GENLIST (fun i => (i, f i)) m) n := by
  have ge {δ : Type} (u : Nat → δ) (k : Nat) : GENLIST u k = (List.range k).map u := by
    have aux (a : δ) (l : List δ) : SNOC a l = l ++ [a] := by induction l <;> simp_all [SNOC]
    induction k <;> simp_all [GENLIST,aux,List.range_succ]
  rw [ge,ge]
  have p : ∀ i ∈ List.range m, (g i = g n ↔ i = n) := fun i h => inj i (List.mem_range.mp h)
  clear inj
  generalize List.range m = l at *
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons,ALOOKUP]
    by_cases e : a = n
    · simp [e]
    · have h := mt (p a (.head _)).mp e
      simp [e,h,Ne.symm e,Ne.symm h,ih (fun i m => p i (.tail _ m))]

end Aux.M14PartA

namespace overloading_holSyntaxExtra
open HOL mlstring holSyntaxLib overloading_holSyntax _root_.Aux.M14PartA

theorem ALOOKUP_GENLIST_lemma {α : Type} [Nonempty α] (f : Nat → α) (n : Nat) :
  ∀ (m : Nat), ALOOKUP (GENLIST (fun (x : Nat) => (Tyvar (implode (STRING (HOL.chr 'a') (REPLICATE x
    (HOL.chr 'a')))), f x)) m) (Tyvar (implode (STRING (HOL.chr 'a') (REPLICATE n (HOL.chr 'a'))))) =
    ALOOKUP (GENLIST (fun (x : Nat) => (x, f x)) m) n := by
  intro m
  apply genLookup f (fun i => Tyvar (implode (STRING (HOL.chr 'a') (REPLICATE i (HOL.chr 'a')))))
  intro i _
  constructor
  · intro h
    have k := congrArg strlen (type.Tyvar.inj h)
    have t (m : Nat) : (REPLICATE m (HOL.chr 'a')).length = m := by induction m <;> simp_all [REPLICATE]
    simpa [strlen,implode,STRING,t] using k
  · exact fun e => by rw [e]

/- HOL4: !m.
  n < LENGTH (tvars pred) ==>
  ALOOKUP
   (GENLIST
     (λx.
       EL x (MAP Tyvar (MAP implode (STRING_SORT (MAP explode (tvars pred))))),
               f x) (LENGTH (tvars pred)))
   (Tyvar (implode (EL n (STRING_SORT (MAP explode (tvars pred)))))) =
  ALOOKUP
    (GENLIST
     (λx. (x,f x)) (LENGTH (tvars pred))) n -/
end overloading_holSyntaxExtra

namespace Aux.M14PartA
open HOL mlstring holSyntaxLib overloading_holSyntax overloading_holSyntaxExtra

theorem elAt {α : Type} [Nonempty α] (l : List α) (i : Nat) (h : i < l.length) :
    EL i l = l[i] := by
  induction i generalizing l with
  | zero => cases l with
    | nil => cases h
    | cons => rfl
  | succ i ih => cases l with
    | nil => cases h
    | cons a l => exact ih l (Nat.lt_of_succ_lt_succ h)

theorem uniqIndex {α : Type} (l : List α) (d : l.Nodup) (i j : Nat) (p : i < l.length) (q : j < l.length) (e : l[i] = l[j]) : i = j := by
  induction l generalizing i j with
  | nil => cases p
  | cons a l ih =>
    rw [List.nodup_cons] at d
    cases i <;> cases j
    · rfl
    · simp only [List.getElem_cons_zero,List.getElem_cons_succ] at e
      exact (d.1 (e.symm ▸ List.getElem_mem (l := l) (Nat.lt_of_succ_lt_succ q))).elim
    · simp only [List.getElem_cons_zero,List.getElem_cons_succ] at e
      exact (d.1 (e ▸ List.getElem_mem (l := l) (Nat.lt_of_succ_lt_succ p))).elim
    · exact congrArg Nat.succ (ih d.2 _ _ (Nat.lt_of_succ_lt_succ p) (Nat.lt_of_succ_lt_succ q) e)

theorem sortedVars (t : term) : (mlstring_sort (tvars t)).Perm (tvars t) := by
  have q := (_root_.Aux.PERM_iff _ _).mp (PERM_STRING_SORT _ ((ALL_DISTINCT_MAP_explode _).mpr (tvars_ALL_DISTINCT t)))
  simpa [mlstring_sort,MAP,Function.comp_def,implode_explode] using q.symm.map implode

end Aux.M14PartA

namespace overloading_holSyntaxExtra
open HOL mlstring holSyntaxLib overloading_holSyntax _root_.Aux.M14PartA

theorem ALOOKUP_GENLIST_lemma' {α β : Type} [Nonempty α] [Nonempty β] (n : Nat) (pred : term) (f : Nat → β) :
  ∀ (m : α), n < LENGTH (tvars pred) → ALOOKUP (GENLIST (fun (x : Nat) => (EL x (MAP Tyvar (MAP implode
    (STRING_SORT (MAP explode (tvars pred))))),
    f x)) (LENGTH (tvars pred))) (Tyvar (implode (EL n (STRING_SORT (MAP explode (tvars pred)))))) =
    ALOOKUP (GENLIST (fun (x : Nat) => (x, f x)) (LENGTH (tvars pred))) n := by
  intro m h
  let l := STRING_SORT (MAP explode (tvars pred))
  have d := (_root_.Aux.PERM_iff _ _).mp (PERM_STRING_SORT _ ((ALL_DISTINCT_MAP_explode _).mpr (tvars_ALL_DISTINCT pred)))
  have len : l.length = LENGTH (tvars pred) := by simpa [MAP,LENGTH] using d.length_eq.symm
  have ndl : l.Nodup := d.nodup (nd.mp ((ALL_DISTINCT_MAP_explode _).mpr (tvars_ALL_DISTINCT pred)))
  have p (i : Nat) (hi : i < LENGTH (tvars pred)) :
      EL i (MAP Tyvar (MAP implode l)) = Tyvar (implode (EL i l)) := by
    have g : i < l.length := len.symm ▸ hi
    rw [elAt _ _ (by simp [MAP,g]),elAt _ _ g]
    simp [MAP]
  rw [← p n h]
  apply genLookup f (fun i => EL i (MAP Tyvar (MAP implode l)))
  intro i k
  rw [p i k,p n h]
  constructor
  · intro e
    have a := congrArg explode (type.Tyvar.inj e)
    simp only [explode_implode,elAt l i (by omega),elAt l n (by omega)] at a
    exact uniqIndex l ndl i n (by omega) (by omega) a
  · exact fun e => by rw [e]

/- HOL4: !ctxt ty1 ty2.
  MEM ty2 (allTypes' ty1) /\
  type_ok (tysof ctxt) ty1 /\
  ctxt extends init_ctxt ==>
  RTC (subst_clos (dependency ctxt)) (INL ty1) (INL ty2) -/
end overloading_holSyntaxExtra

namespace Aux.M14PartA
open HOL mlstring holSyntaxLib overloading_holSyntax overloading_holSyntaxExtra

theorem nameKeys (k : Nat) : (tyNames k).Nodup ∧ (tyNames k).length = k := by
  have sn (a : mlstring) (l : List mlstring) : SNOC a l = l ++ [a] := by induction l <;> simp_all [SNOC]
  suffices (tyNames k).Nodup ∧ (tyNames k).length = k ∧ ∀ x ∈ tyNames k, strlen x ≤ k from ⟨this.1,this.2.1⟩
  induction k with
  | zero => simp [tyNames,GENLIST]
  | succ k ih =>
    let v := implode (REPLICATE (k+1) (HOL.chr 'a'))
    have e : strlen v = k+1 := repLen _ _
    rw [show tyNames (k+1) = tyNames k ++ [v] by rw [tyNames,GENLIST,sn]]
    refine ⟨?_,by simp [ih.2.1],?_⟩
    · rw [List.nodup_append]
      refine ⟨ih.1,by simp,?_⟩
      intro x m y p eq
      subst y
      have := ih.2.2 x m
      rw [List.mem_singleton.mp p] at this
      omega
    · intro x m
      rcases List.mem_append.mp m with h|h
      · exact Nat.le.step (ih.2.2 x h)
      · rw [List.mem_singleton.mp h,e]; exact Nat.le_refl _

theorem argsSub (names : List mlstring) (xs : List type) (d : names.Nodup) (e : names.length = xs.length) :
    ∃ s, MAP (TYPE_SUBST s) (MAP Tyvar names) = xs := by
  induction names generalizing xs with
  | nil => cases xs <;> simp_all [MAP]
  | cons n l ih =>
    cases xs with
    | nil => simp at e
    | cons x xs =>
      obtain ⟨p,q⟩ := List.nodup_cons.mp d
      obtain ⟨s,h⟩ := ih xs q (Nat.succ.inj e)
      refine ⟨(x,Tyvar n)::s,?_⟩
      simp only [MAP,List.map_cons] at h ⊢
      congr 1
      · simp [TYPE_SUBST,REV_ASSOCD]
      · refine Eq.trans ?_ h
        apply List.map_congr_left
        intro t m
        obtain ⟨a,k,rfl⟩ := List.mem_map.mp m
        have b : a ≠ n := fun f => p (f ▸ k)
        simp [TYPE_SUBST,REV_ASSOCD,b,Ne.symm b]

theorem argEdge {c : List update} {n : mlstring} {l : List type} {t : type} (m : t ∈ l)
    (names : List mlstring) (d : names.Nodup) (e : names.length = l.length)
    (g : ∀ a ∈ names, ∃ u, dependency c (.inl (Tyapp n (MAP Tyvar names))) (.inl u) ∧ a ∈ tyvars u ∧ u = Tyvar a) :
    subst_clos (fun x y => dependency c x y ∧ ISL x ∧ ISL y) (.inl (Tyapp n l)) (.inl t) := by
  obtain ⟨s,rfl⟩ := argsSub names l d e
  obtain ⟨v,k,rfl⟩ := List.mem_map.mp m
  obtain ⟨a,b,rfl⟩ := List.mem_map.mp k
  obtain ⟨_,f,_,rfl⟩ := g a b
  exact ⟨_,_,s,by simp [LR_TYPE_SUBST,SUM_MAP,TYPE_SUBST],rfl,f,trivial,trivial⟩

end Aux.M14PartA

namespace overloading_holSyntaxExtra
open HOL mlstring holSyntaxLib overloading_holSyntax _root_.Aux.M14PartA

theorem allTypes'_dependency :
  ∀ (ctxt : List update) (ty1 ty2 : type), MEM ty2 (allTypes' ty1) ∧ type_ok (ctxt_tysof ctxt) ty1 ∧
    «extends» ctxt init_ctxt → RTC (subst_clos (dependency ctxt)) (Sum.inl ty1) (Sum.inl ty2) := by
  rintro c t u ⟨m,h,e⟩
  have p : NewType (mlit "fun") 2 ∈ c := by
    obtain ⟨l,rfl⟩ := extends_appends _ _ e
    simp [init_ctxt]
  induction t using tyInd with
  | var => simp [MEM,allTypes'] at m; subst u; exact .refl _
  | app n l ih =>
    rw [allTypes'] at m
    split at m
    · rename_i k
      obtain ⟨rfl,len⟩ := k
      obtain ⟨xs,b,q⟩ := List.mem_flatten.mp m
      obtain ⟨v,g,rfl⟩ := List.mem_map.mp b
      have z := argEdge (n := mlit "fun") g (tyNames 2) (nameKeys 2).1 ((nameKeys 2).2.trans len.symm)
        (fun a f => ⟨_,.nt p f,by simp [tyvars],rfl⟩)
      obtain ⟨x,y,s,k1,k2,w,_⟩ := z
      rw [type_ok] at h
      exact .step _ (.inl v) _ ⟨x,y,s,k1,k2,w⟩ (ih v g q (every_iff.mp h.2 _ g))
    · split at m
      · cases m
      · cases List.mem_singleton.mp m; exact .refl _

/- HOL4: !x y.
  subst_clos (RTC (subst_clos R)) x y /\
  (!x y. R x y ==> ?xx yy. x = INL xx /\ y = INL yy)
  ==>
  RTC (subst_clos R) x y -/
theorem subst_clos_idem_INL (R : Node → Node → Prop) :
  ∀ (x y : Node), subst_clos (RTC (subst_clos R)) x y ∧
    (∀ (x y : Node), R x y → (∃ (xx yy : type), x = Sum.inl xx ∧ y = Sum.inl yy)) → RTC (subst_clos R) x y := by
  rintro x y ⟨⟨a,b,s,rfl,rfl,h⟩,k⟩
  induction h with
  | refl => exact .refl _
  | step a b c p _ ih =>
    obtain ⟨u,v,i,rfl,rfl,g⟩ := p
    obtain ⟨xx,yy,rfl,rfl⟩ := k _ _ g
    refine .step _ _ _ ?_ ih
    rw [LR_TYPE_SUBST_compose _ _ (.inl xx) trivial,LR_TYPE_SUBST_compose _ _ (.inl yy) trivial]
    exact ⟨_,_,_,rfl,rfl,g⟩

/- HOL4: !ty ty1.
  MEM ty (tyvars ty1) ==>
  ?ty'. MEM ty' (allTypes' ty1) /\
        MEM ty (tyvars ty') -/
theorem tyvars_in_allTypes'_lemma :
  ∀ (ty : mlstring) (ty1 : type), MEM ty (tyvars ty1) → (∃ (ty' : type), MEM ty' (allTypes' ty1) ∧
    MEM ty (tyvars ty')) := by
  intro x t
  induction t using tyInd with
  | var n => exact fun h => ⟨_,by simp [MEM,allTypes'],h⟩
  | app n l ih =>
    intro h
    rw [allTypes']
    split
    · obtain ⟨v,m,q⟩ := Aux.mem_app.mp h
      obtain ⟨u,p,b⟩ := ih v m q
      exact ⟨u,List.mem_flatten.mpr ⟨_,List.mem_map_of_mem m,p⟩,b⟩
    · split
      · rename_i k
        simp [MEM,tyvars,k.2] at h
      · exact ⟨_,.head _,h⟩

/- HOL4: !ty pred.
  MEM ty (tvars pred) ==>
  ?ty'. MEM ty' (allTypes pred) /\
        MEM ty (tyvars ty') -/
theorem tyvars_in_allTypes_lemma :
  ∀ (ty : mlstring) (pred : term), MEM ty (tvars pred) → (∃ (ty' : type), MEM ty' (allTypes pred) ∧
    MEM ty (tyvars ty')) := by
  intro x t
  induction t with
  | Var | Const => exact tyvars_in_allTypes'_lemma _ _
  | Comb _ _ i j | Abs _ _ i j =>
    intro h
    rw [tvars] at h
    rw [allTypes]
    rcases Aux.mem_union.mp h with h|h
    · obtain ⟨u,p,q⟩ := i h; exact ⟨u,List.mem_append.mpr (.inl p),q⟩
    · obtain ⟨u,p,q⟩ := j h; exact ⟨u,List.mem_append.mpr (.inr p),q⟩

/- HOL4: !a b. a extends b ==> ?c. a = c ++ b -/
theorem extends_appends_second :
  ∀ (a b : List update), «extends» a b → (∃ (c : List update), a = c ++ b) := by
  exact extends_appends

/- HOL4: init_ctxt extends [] -/
theorem init_ctxt_extends_second :
  «extends» init_ctxt [] := by
  exact init_ctxt_extends

/- HOL4: !a b n. a extends b /\ n <= LENGTH a - LENGTH b ==>
  (DROP n a) extends b -/
theorem extends_DROP :
  ∀ (a b : List update) (n : Nat), «extends» a b ∧ n ≤ LENGTH a - LENGTH b → «extends» (DROP n a) b := by
  rintro a b n ⟨h,k⟩
  induction h generalizing n with
  | refl => simp [LENGTH] at k; simp [k,DROP,«extends»,RTC.refl]
  | step a b d p q ih =>
    obtain ⟨u,rfl,h⟩ := p
    cases n with
    | zero => exact .step _ _ _ ⟨u,rfl,h⟩ q
    | succ n => exact ih n (by simp [LENGTH] at *; omega)

/- HOL4: a ++ [b] ++ c extends d /\ ~MEM b d ==> c extends d -/
theorem extends_append_MID (a : List update) (b : update) (c d : List update) :
  «extends» (a ++ ([b] ++ c)) d ∧ ¬ MEM b d → «extends» c d := by
  rintro ⟨h,k⟩
  induction a with
  | nil =>
    change «extends» (b::c) d at h
    cases h with
    | refl => simp at k
    | step _ _ _ p q => obtain ⟨_,e,_⟩ := p; cases e; exact q
  | cons u a ih =>
    rw [List.cons_append] at h
    cases h with
    | refl => simp at k
    | step _ _ _ p q => obtain ⟨_,e,_⟩ := p; cases e; exact ih q

/- HOL4: !a b. a++b extends [] ==> a++b extends b -/
theorem extends_NIL_APPEND_extends :
  ∀ (a b : List update), «extends» (a ++ b) [] → «extends» (a ++ b) b := by
  intro a b h
  induction a with
  | nil => exact .refl _
  | cons u a ih =>
    rw [List.cons_append] at h
    exact .step _ _ _ ⟨u,rfl,extends_NIL_CONS_updates _ _ h⟩ (ih (((extends_NIL_CONS_extends _ _).mp h).2))

/- HOL4: !l1 l2.
  LENGTH l1 = LENGTH l2 ==>
  MAP (λ(x,y). (y,x)) (ZIP (l1,l2)) = ZIP (l2,l1) -/
theorem MAP_ZIP_SWAP {α β : Type} [Nonempty α] [Nonempty β] :
  ∀ (l1 : List α) (l2 : List β), LENGTH l1 = LENGTH l2 → MAP ((fun (x, y) => (y, x)) : α × β →
    β × α) (ZIP (l1, l2)) = ZIP (l2, l1) := by
  intro l
  induction l with
  | nil => intro r; cases r <;> simp [ZIP,MAP]
  | cons a l ih => intro r; cases r <;> simp [ZIP,MAP] at * <;> grind

/- HOL4: !ctxt ty1 name args.
  ctxt extends init_ctxt /\
  MEM ty1 args /\
  type_ok (tysof ctxt) (Tyapp name args)
  ==>
  RTC (subst_clos (λx y. dependency ctxt x y /\ ISL x /\ ISL y)) (INL (Tyapp name args)) (INL ty1) -/
theorem tyarg_dependency :
  ∀ (ctxt : List update) (ty1 : type) (name : mlstring) (args : List type), «extends» ctxt init_ctxt ∧
    MEM ty1 args ∧ type_ok (ctxt_tysof ctxt) (Tyapp name args) →
    RTC (subst_clos (fun (x y : Node) => dependency ctxt x y ∧ ISL x ∧
    ISL y)) (Sum.inl (Tyapp name args)) (Sum.inl ty1) := by
  rintro c t n l ⟨e,m,h⟩
  have get (d : List update) (a : mlstring) (r : List type) (w : type_ok (ctxt_tysof d) (Tyapp a r)) :
      (a,r.length) ∈ type_list d := by
    rw [type_ok] at w
    have p := w.1
    change FLOOKUP (alist_to_fmap (type_list d)) a = some r.length at p
    generalize type_list d = z at *
    induction z with
    | nil => simp [FLOOKUP,alist_to_fmap,FEMPTY] at p
    | cons u z i =>
      change (if a = u.1 then some u.2 else (alist_to_fmap z).look a) = some r.length at p
      split at p
      · rename_i k
        exact List.mem_cons.mpr (.inl (Prod.ext k (Option.some.inj p).symm))
      · exact .tail _ (i p)
  let R := subst_clos (fun x y => dependency c x y ∧ ISL x ∧ ISL y)
  suffices ∀ d, «extends» d [] → d ⊆ c → ∀ a (r : List type), (a,r.length) ∈ type_list d →
      ∀ u ∈ r, RTC R (.inl (Tyapp a r)) (.inl u) from this c (chain e init_ctxt_extends) (fun _ p => p) n l (get c n l h) t m
  intro d hd sub a r hit u b
  induction d generalizing a r u with
  | nil => cases hit
  | cons v d ih =>
    obtain ⟨s,k⟩ := (extends_NIL_CONS_extends ..).mp hd
    specialize ih k (fun _ h => sub (.tail v h))
    change (a,r.length) ∈ types_of_upd v ++ type_list d at hit
    rcases List.mem_append.mp hit with hit|hit
    · have p := sub (List.Mem.head d)
      cases v <;> simp [types_of_upd] at hit
      · rename_i n' z ab rep oldHit
        obtain ⟨rfl,len⟩ := hit
        have f := sortedVars z
        obtain ⟨sigma,hg⟩ := argsSub _ _ (f.symm.nodup (nd.mp (tvars_ALL_DISTINCT z))) (f.length_eq.trans len.symm)
        rw [← hg] at b ⊢
        obtain ⟨v,k1,rfl⟩ := List.mem_map.mp b
        obtain ⟨x,k2,rfl⟩ := List.mem_map.mp k1
        obtain ⟨w,j,y⟩ := tyvars_in_allTypes_lemma _ _ (f.mem_iff.mp k2)
        have wt : term_ok (ctxt_sigof d) z := by
          cases s with
          | new_type_definition g _ _ _ _ _ =>
            have w := (proves_term_ok _ _ g).2.1.1
            rw [term_ok] at w; exact w.1
        have ok := allTypes_type_ok _ _ _ ⟨j,wt⟩
        refine RTC.step _ (.inl (TYPE_SUBST sigma w)) _ ⟨_,_,sigma,by simp [LR_TYPE_SUBST,SUM_MAP,TYPE_SUBST,absType,mlstring_sort],rfl,.tt p j,trivial,trivial⟩ ?_
        suffices ∀ q, type_ok (ctxt_tysof d) q → x ∈ tyvars q →
            RTC R (.inl (TYPE_SUBST sigma q)) (.inl (TYPE_SUBST sigma (Tyvar x))) from this w ok y
        intro q g o
        induction q using tyInd with
        | var => simp [tyvars] at o; subst x; exact .refl _
        | app name ts i =>
          obtain ⟨q,mq,wq⟩ := Aux.mem_app.mp o
          have lq := get _ _ _ g
          rw [type_ok] at g
          conv => lhs; arg 1; rw [TYPE_SUBST]
          exact chain (ih name (MAP (TYPE_SUBST sigma) ts) (by simpa [MAP] using lq) _ (List.mem_map_of_mem mq)) (i _ mq (every_iff.mp g.2 q mq) wq)
      · obtain ⟨rfl,rfl⟩ := hit
        exact .step _ _ _ (argEdge b _ (nameKeys _).1 (nameKeys _).2 (fun a b => ⟨_,.nt p b,by simp [tyvars],rfl⟩)) (.refl _)
    · exact ih a r hit u b

/- HOL4: !ctxt ty1 ty2 ty3.
  TC subtype1 ty1 ty2 /\
  MEM ty3 (allTypes' ty1) /\
  type_ok (tysof ctxt) ty2 /\
  ctxt extends init_ctxt ==>
  RTC (subst_clos (dependency ctxt)) (INL ty2) (INL ty3) -/
theorem subtype_dependency :
  ∀ (ctxt : List update) (ty1 ty2 ty3 : type), TC subtype1 ty1 ty2 ∧ MEM ty3 (allTypes' ty1) ∧
    type_ok (ctxt_tysof ctxt) ty2 ∧ «extends» ctxt init_ctxt →
    RTC (subst_clos (dependency ctxt)) (Sum.inl ty2) (Sum.inl ty3) := by
  rintro c a b d ⟨h,m,t,e⟩
  suffices ∀ u v, TC subtype1 u v → type_ok (ctxt_tysof c) v →
      RTC (subst_clos (dependency c)) (.inl v) (.inl u) ∧ type_ok (ctxt_tysof c) u by
    obtain ⟨p,q⟩ := this _ _ h t
    exact chain p (allTypes'_dependency _ _ _ ⟨m,q,e⟩)
  intro u v q k
  induction q with
  | base u v g =>
    refine ⟨?_,subtype_type_ok _ _ _ ⟨k,.step _ _ _ g (.refl _)⟩⟩
    cases g with
    | rule p =>
      have r := tyarg_dependency _ _ _ _ ⟨e,p,k⟩
      clear h m t
      revert r
      suffices ∀ x y, RTC (subst_clos (fun x y => dependency c x y ∧ ISL x ∧ ISL y)) x y → RTC (subst_clos (dependency c)) x y from this _ _
      intro x z r
      induction r with
      | refl => exact .refl _
      | step _ _ _ f _ i =>
        obtain ⟨_,_,_,rfl,rfl,g,_⟩ := f
        exact .step _ _ _ ⟨_,_,_,rfl,rfl,g⟩ i
  | step _ _ _ _ _ i j =>
    obtain ⟨p,g⟩ := j k
    obtain ⟨q,f⟩ := i g
    exact ⟨chain p q,f⟩

/- HOL4: !ctxt ty1 ty2.
  TC subtype1 ty1 ty2 /\
  ~is_builtin_type ty1 /\
  type_ok (tysof ctxt) ty2 /\
  ctxt extends init_ctxt ==>
  RTC (subst_clos (dependency ctxt)) (INL ty2) (INL ty1) -/
theorem subtype_dependency_nonbuiltin :
  ∀ (ctxt : List update) (ty1 ty2 : type), TC subtype1 ty1 ty2 ∧ ¬ is_builtin_type ty1 ∧
    type_ok (ctxt_tysof ctxt) ty2 ∧ «extends» ctxt init_ctxt →
    RTC (subst_clos (dependency ctxt)) (Sum.inl ty2) (Sum.inl ty1) := by
  rintro c a b ⟨q,n,h,k⟩
  apply subtype_dependency c _ _ _ ⟨q,_,h,k⟩
  cases a with
  | Tyvar => simp [MEM,allTypes']
  | Tyapp x l =>
    simp [is_builtin_type] at n
    simp [allTypes',MEM]; split <;> grind

/- HOL4: !ty1 ty2.
  TC subtype1 ty1 ty2 /\
  ~is_builtin_type ty1 ==>
  ?ty3. MEM ty3 (allTypes' ty2) /\
        RTC subtype1 ty1 ty3 -/
theorem subtype_nonbuiltin_through_allTypes :
  ∀ (ty1 ty2 : type), TC subtype1 ty1 ty2 ∧ ¬ is_builtin_type ty1 → (∃ (ty3 : type), MEM ty3 (allTypes' ty2) ∧
    subtype ty1 ty3) := by
  rintro a b ⟨h,n⟩
  have g : subtype a b := by
    clear n
    induction h with
    | base _ _ e => exact .step _ _ _ e (.refl _)
    | step _ _ _ _ _ i j => exact chain i j
  clear h
  induction b using tyInd with
  | var => exact ⟨_,by simp [MEM,allTypes'],g⟩
  | app x l ih =>
    rw [allTypes']
    split
    · rename_i k
      rcases (subtype_Tyapp ..).mp g with rfl|⟨u,t,m⟩
      · exact (n (.inl k)).elim
      obtain ⟨v,p,q⟩ := ih u m t
      exact ⟨v,List.mem_flatten.mpr ⟨_,List.mem_map_of_mem m,p⟩,q⟩
    · split
      · rename_i k
        rcases (subtype_Tyapp ..).mp g with rfl|⟨u,t,m⟩
        · exact (n (.inr ⟨k.1,by simp [k.2]⟩)).elim
        · simp [MEM,k.2] at m
      · exact ⟨_,.head _,g⟩

/- HOL4: ∀x y.
    dependency ctxt x y ∧ good_constspec_names ctxt
    ⇒ set (FV y) ⊆ set (FV x) -/
theorem dependency_FV_mono_lemma (ctxt : List update) :
  ∀ (x y : Node), dependency ctxt x y ∧ good_constspec_names ctxt →
    SUBSET (LIST_TO_SET (FV y)) (LIST_TO_SET (FV x)) := by
  rintro x y ⟨h,k⟩ v p
  have ab (n : mlstring) (t : term) (m : v ∈ tvars t) : v ∈ tyvars (absType n t) := by
    apply Aux.mem_app.mpr
    exact ⟨_,List.mem_map_of_mem ((sortedVars t).mem_iff.mpr m),by simp [tyvars]⟩
  have ci (t u : term) (m : u ∈ allCInsts t) (q : v ∈ tvars u) : v ∈ tvars t := by
    obtain ⟨_,_,rfl⟩ := allCInsts_is_Const _ _ m
    exact allCInsts_tyvars _ _ _ _ ⟨m,q⟩
  cases h with
  | cc a b c d =>
    rw [← WELLTYPED_LEMMA _ _ c]
    exact every_iff.mp (k _ _ _ a) _ (List.mem_map_of_mem b) v (ci _ _ d p)
  | ct a b c d =>
    rw [← WELLTYPED_LEMMA _ _ c]
    exact every_iff.mp (k _ _ _ a) _ (List.mem_map_of_mem b) v (MEM_tyvars_allTypes _ _ _ ⟨p,d⟩)
  | tc a b => exact ab _ _ (ci _ _ b p)
  | tt a b => exact ab _ _ (MEM_tyvars_allTypes _ _ _ ⟨p,b⟩)
  | nc a b => exact MEM_tyvars_allTypes' _ _ _ ⟨p,a⟩
  | nt a b => exact Aux.mem_app.mpr ⟨_,List.mem_map_of_mem b,p⟩
  | @ar n t a r u w z q _ _ _ _ m g =>
    have f : v ∈ tyvars w ∨ v ∈ tyvars u := by
      rcases List.mem_cons.mp m with rfl|m
      · exact .inl p
      · exact .inr (MEM_tyvars_allTypes' _ _ _ ⟨p,m⟩)
    rcases g with rfl|rfl <;> simp [LIST_TO_SET,FV,tvars,Fun,Aux.mem_app] <;> grind

/- HOL4: ∀x y. ctxt extends [] /\ dependency ctxt x y
  ⇒ set (FV y) ⊆ set (FV x) -/
theorem dependency_FV_mono (ctxt : List update) :
  ∀ (x y : Node), «extends» ctxt [] ∧ dependency ctxt x y → SUBSET (LIST_TO_SET (FV y)) (LIST_TO_SET (FV x)) := by
  rintro x y ⟨e,h⟩
  apply dependency_FV_mono_lemma ctxt x y ⟨h,?_⟩
  intro o l p m
  apply every_iff.mpr
  intro t k
  obtain ⟨⟨n,u⟩,r,rfl⟩ := List.mem_map.mp k
  exact extends_update_ok_ConstSpec' _ _ _ _ _ _ ⟨e,m,r⟩

end overloading_holSyntaxExtra
