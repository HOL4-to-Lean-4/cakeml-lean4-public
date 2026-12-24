import CakeML.Candle.SyntaxLib.HolSyntaxLib
import CakeML.Misc.Misc
import CakeML.Prelude.DatatypeSets
import CakeML.Prelude.InferenceSizes
import CakeML.Prelude.TypeDefinition
open Classical
set_option linter.unusedVariables false

noncomputable section

namespace overloading_holSyntax
open HOL mlstring holSyntaxLib

/- HOL4: Datatype:
  type
  = Tyvar mlstring
  | Tyapp mlstring (type list) -/
inductive type where
  | Tyvar : mlstring → type
  | Tyapp : mlstring → List type → type
  deriving Inhabited

export type (Tyvar Tyapp)

/- HOL4: (∀a0. type_size (Tyvar a0) = 1 + mlstring_size a0) ∧
  ∀a0 a1. type_size (Tyapp a0 a1) = 1 + (mlstring_size a0 + list_size type_size a1) -/
def type_size : type → Nat
  | Tyvar m => 1 + mlstring_size m
  | Tyapp m ts => 1 + (mlstring_size m + (ts.map fun t => 1 + type_size t).sum)

/- HOL4: (∀a0 f f0. type_CASE (Tyvar a0) f f0 = f a0) ∧ ∀a0 a1 f f0. type_CASE (Tyapp a0 a1) f f0 = f0 a0 a1 -/
def type_CASE {α : Type} (x : type) (v : mlstring → α) (a : mlstring → List type → α) : α :=
  match x with
  | Tyvar n => v n
  | Tyapp n l => a n l

/- HOL4: overloading_holSyntax$type_CONS -/
opaque type_CONS : Sum mlstring (mlstring × List type) → type

/- HOL4: Overload Fun = ``λs t. Tyapp «fun» [s;t]`` -/
abbrev Fun (s t : type) : type := Tyapp (mlit "fun") [s, t]

/- HOL4: Overload Bool = ``Tyapp «bool» []`` -/
abbrev Bool : type := Tyapp (mlit "bool") []

/- HOL4: Definition domain_raw:
  domain ty = case ty of Tyapp n (x::xs) => x | _ => ty -/
def domain (ty : type) : type :=
  match ty with
  | Tyapp _ (x :: _) => x
  | _ => ty

/- HOL4: Definition codomain_raw:
  codomain ty = case ty of Tyapp n (y::x::xs) => x | _ => ty -/
def codomain (ty : type) : type :=
  match ty with
  | Tyapp _ (_ :: x :: _) => x
  | _ => ty

/- HOL4: Datatype:
  term = Var mlstring type
       | Const mlstring type
       | Comb term term
       | Abs term term -/
inductive term where
  | Var : mlstring → type → term
  | Const : mlstring → type → term
  | Comb : term → term → term
  | Abs : term → term → term
  deriving Inhabited

export term (Var Const Comb Abs)

/- HOL4: (∀a0 a1. term_size (Var a0 a1) = 1 + (mlstring_size a0 + type_size a1)) ∧
  (∀a0 a1. term_size (Const a0 a1) = 1 + (mlstring_size a0 + type_size a1)) ∧
  (∀a0 a1. term_size (Comb a0 a1) = 1 + (term_size a0 + term_size a1)) ∧
  ∀a0 a1. term_size (Abs a0 a1) = 1 + (term_size a0 + term_size a1) -/
def term_size : term → Nat
  | Var m t | Const m t => 1 + (mlstring_size m + type_size t)
  | Comb l r | Abs l r => 1 + (term_size l + term_size r)

/- HOL4: (∀a0 a1 f f0 f1 f2. term_CASE (Var a0 a1) f f0 f1 f2 = f a0 a1) ∧
  (∀a0 a1 f f0 f1 f2. term_CASE (Const a0 a1) f f0 f1 f2 = f0 a0 a1) ∧
  (∀a0 a1 f f0 f1 f2. term_CASE (Comb a0 a1) f f0 f1 f2 = f1 a0 a1) ∧
  ∀a0 a1 f f0 f1 f2. term_CASE (Abs a0 a1) f f0 f1 f2 = f2 a0 a1 -/
def term_CASE {α : Type} (x : term) (v c : mlstring → type → α) (k a : term → term → α) : α :=
  match x with
  | Var m t => v m t
  | Const m t => c m t
  | Comb l r => k l r
  | Abs l r => a l r

/- HOL4: overloading_holSyntax$term_CONS -/
opaque term_CONS : Sum (mlstring × type) (Sum (mlstring × type)
    (Sum (term × term) (term × term))) → term

/- HOL4: Overload Equal = ``λty. Const «=» (Fun ty (Fun ty Bool))`` -/
abbrev Equal (ty : type) : term := Const (mlit "=") (Fun ty (Fun ty Bool))

/-- Unspecified value of `dest_var t` for a term `t` that is not a variable
    (HOL4 has no clause for it; one unknown value per term). -/
opaque dest_var_unspec : term → mlstring × type

/- HOL4: Definition dest_var_def[simp]:
  dest_var (Var x ty) = (x,ty) -/
def dest_var : term → mlstring × type
  | Var x ty => (x, ty)
  | Const x ty => dest_var_unspec (Const x ty)
  | Comb s t => dest_var_unspec (Comb s t)
  | Abs s t => dest_var_unspec (Abs s t)

/- HOL4: Inductive has_type:  (infix has_type)
  ((Var   n ty) has_type ty) ∧
  ((Const n ty) has_type ty) ∧
  (s has_type (Fun dty rty) ∧
   t has_type dty
   ⇒
   (Comb s t) has_type rty) ∧
  (t has_type rty ⇒
   (Abs (Var n dty) t) has_type (Fun dty rty)) -/
inductive has_type : term → type → Prop
  | var {n : mlstring} {ty : type} : has_type (Var n ty) ty
  | const {n : mlstring} {ty : type} : has_type (Const n ty) ty
  | comb {s t : term} {dty rty : type} :
      has_type s (Fun dty rty) → has_type t dty → has_type (Comb s t) rty
  | abs {t : term} {n : mlstring} {dty rty : type} :
      has_type t rty → has_type (Abs (Var n dty) t) (Fun dty rty)

/- HOL4: Definition welltyped_def:
  welltyped tm = ∃ty. tm has_type ty -/
def welltyped (tm : term) : Prop := ∃ ty, has_type tm ty

/- HOL4: Definition typeof_def[simp]:
  (typeof (Var n   ty) = ty) ∧
  (typeof (Const n ty) = ty) ∧
  (typeof (Comb s t)   = codomain (typeof s)) ∧
  (typeof (Abs v t) = Fun (typeof v) (typeof t)) -/
def typeof : term → type
  | Var _ ty => ty
  | Const _ ty => ty
  | Comb s _ => codomain (typeof s)
  | Abs v t => Fun (typeof v) (typeof t)

/- HOL4: Definition is_fun_def:
  (is_fun (Tyapp name tys) = ((name = «fun») /\ (LENGTH tys = 2)))
  /\ (is_fun _ = F) -/
def is_fun : type → Prop
  | Tyapp n ts => n = mlit "fun" ∧ ts.length = 2
  | _ => False

/- HOL4: Definition wellformed_compute_def:
  (wellformed_compute (Var n ty) = T)
  /\ (wellformed_compute (Const n ty) = T)
  /\ (wellformed_compute (Comb s t) =
    (wellformed_compute s
    /\ wellformed_compute t ∧
    (case typeof s of
       Tyapp n tys =>
         (n = «fun») ∧
         (LENGTH tys = 2) ∧
         (HD tys = typeof t)
     | Tyvar _ => F))
  )
  /\ (wellformed_compute (Abs (Var x ty) t) = wellformed_compute t)
  /\ (wellformed_compute (Abs _ _) = F) -/
def wellformed_compute : term → Prop
  | Var .. | Const .. => True
  | Comb s t => wellformed_compute s ∧ wellformed_compute t ∧
      match typeof s with
      | Tyapp n ts => n = mlit "fun" ∧ ts.length = 2 ∧ HD ts = typeof t
      | _ => False
  | Abs (Var ..) t => wellformed_compute t
  | Abs _ _ => False

/- HOL4: Inductive RACONV:
  (ALPHAVARS env (Var x1 ty1,Var x2 ty2)
    ⇒ RACONV env (Var x1 ty1,Var x2 ty2)) ∧
  (RACONV env (Const x ty,Const x ty)) ∧
  (RACONV env (s1,s2) ∧ RACONV env (t1,t2)
    ⇒ RACONV env (Comb s1 t1,Comb s2 t2)) ∧
  (typeof v1 = typeof v2 ∧ RACONV ((v1,v2)::env) (t1,t2)
    ⇒ RACONV env (Abs v1 t1,Abs v2 t2)) -/
inductive RACONV : List (term × term) → term × term → Prop
  | var {env : List (term × term)} {x1 x2 : mlstring} {ty1 ty2 : type} :
      ALPHAVARS env (Var x1 ty1, Var x2 ty2) → RACONV env (Var x1 ty1, Var x2 ty2)
  | const {env : List (term × term)} {x : mlstring} {ty : type} :
      RACONV env (Const x ty, Const x ty)
  | comb {env : List (term × term)} {s1 s2 t1 t2 : term} :
      RACONV env (s1, s2) → RACONV env (t1, t2) → RACONV env (Comb s1 t1, Comb s2 t2)
  | abs {env : List (term × term)} {v1 v2 t1 t2 : term} :
      typeof v1 = typeof v2 → RACONV ((v1, v2) :: env) (t1, t2) → RACONV env (Abs v1 t1, Abs v2 t2)

/- HOL4: Definition ACONV_def:
  ACONV t1 t2 ⇔ RACONV [] (t1,t2) -/
def ACONV (t1 t2 : term) : Prop := RACONV [] (t1, t2)

/- HOL4: Inductive type_lt:
  (mlstring_lt x1 x2 ⇒ type_lt (Tyvar x1) (Tyvar x2)) ∧
  (type_lt (Tyvar x1) (Tyapp x2 args2)) ∧
  ((mlstring_lt LEX LLEX type_lt) (x1,args1) (x2,args2) ⇒
     type_lt (Tyapp x1 args1) (Tyapp x2 args2))
   The third rule is `mlstring_lt x1 x2 ∨ (x1 = x2 ∧ LLEX type_lt args1 args2)`: constructors
   `tyapp_name` and `tyapp_args`. `type_lt_LLEX` (helper, not a HOL4 constant) is `LLEX type_lt` (list lexicographic
   extension: `LLEX R [] l2 ⇔ l2 ≠ []`, `LLEX R (h1::t1) [] ⇔ F`,
   `LLEX R (h1::t1) (h2::t2) ⇔ R h1 h2 ∨ (h1 = h2 ∧ LLEX R t1 t2)`), defined mutually with
   `type_lt` because Lean does not accept `type_lt` as an argument of `LLEX` in a constructor. -/
mutual
inductive type_lt : type → type → Prop
  | tyvar {x1 x2 : mlstring} : mlstring_lt x1 x2 → type_lt (Tyvar x1) (Tyvar x2)
  | tyvar_tyapp {x1 x2 : mlstring} {args2 : List type} : type_lt (Tyvar x1) (Tyapp x2 args2)
  | tyapp_name {x1 x2 : mlstring} {args1 args2 : List type} :
      mlstring_lt x1 x2 → type_lt (Tyapp x1 args1) (Tyapp x2 args2)
  | tyapp_args {x : mlstring} {args1 args2 : List type} :
      type_lt_LLEX args1 args2 → type_lt (Tyapp x args1) (Tyapp x args2)
/-- `LLEX type_lt` (helper of `type_lt`, not a HOL4 constant). -/
inductive type_lt_LLEX : List type → List type → Prop
  | nil {b : type} {r : List type} : type_lt_LLEX [] (b :: r)
  | head {a b : type} {r1 r2 : List type} : type_lt a b → type_lt_LLEX (a :: r1) (b :: r2)
  | tail {a : type} {r1 r2 : List type} :
      type_lt_LLEX r1 r2 → type_lt_LLEX (a :: r1) (a :: r2)
end

/- HOL4: Inductive term_lt:
  ((mlstring_lt LEX type_lt) (x1,ty1) (x2,ty2) ⇒
    term_lt (Var x1 ty1) (Var x2 ty2)) ∧
  (term_lt (Var x1 ty1) (Const x2 ty2)) ∧
  (term_lt (Var x1 ty1) (Comb t1 t2)) ∧
  (term_lt (Var x1 ty1) (Abs t1 t2)) ∧
  ((mlstring_lt LEX type_lt) (x1,ty1) (x2,ty2) ⇒
    term_lt (Const x1 ty1) (Const x2 ty2)) ∧
  (term_lt (Const x1 ty1) (Comb t1 t2)) ∧
  (term_lt (Const x1 ty1) (Abs t1 t2)) ∧
  ((term_lt LEX term_lt) (s1,s2) (t1,t2) ⇒
   term_lt (Comb s1 s2) (Comb t1 t2)) ∧
  (term_lt (Comb s1 s2) (Abs t1 t2)) ∧
  ((term_lt LEX term_lt) (s1,s2) (t1,t2) ⇒
   term_lt (Abs s1 s2) (Abs t1 t2))
   The rules with `term_lt LEX term_lt` (= `term_lt s1 t1 ∨ (s1 = t1 ∧ term_lt s2 t2)`) are split
   into the constructors `comb_fst`/`comb_snd` and `abs_fst`/`abs_snd`. -/
inductive term_lt : term → term → Prop
  | var_var {x1 x2 : mlstring} {ty1 ty2 : type} :
      LEX mlstring_lt type_lt (x1, ty1) (x2, ty2) → term_lt (Var x1 ty1) (Var x2 ty2)
  | var_const {x1 x2 : mlstring} {ty1 ty2 : type} : term_lt (Var x1 ty1) (Const x2 ty2)
  | var_comb {x1 : mlstring} {ty1 : type} {t1 t2 : term} : term_lt (Var x1 ty1) (Comb t1 t2)
  | var_abs {x1 : mlstring} {ty1 : type} {t1 t2 : term} : term_lt (Var x1 ty1) (Abs t1 t2)
  | const_const {x1 x2 : mlstring} {ty1 ty2 : type} :
      LEX mlstring_lt type_lt (x1, ty1) (x2, ty2) → term_lt (Const x1 ty1) (Const x2 ty2)
  | const_comb {x1 : mlstring} {ty1 : type} {t1 t2 : term} : term_lt (Const x1 ty1) (Comb t1 t2)
  | const_abs {x1 : mlstring} {ty1 : type} {t1 t2 : term} : term_lt (Const x1 ty1) (Abs t1 t2)
  | comb_fst {s1 s2 t1 t2 : term} : term_lt s1 t1 → term_lt (Comb s1 s2) (Comb t1 t2)
  | comb_snd {s1 s2 t2 : term} : term_lt s2 t2 → term_lt (Comb s1 s2) (Comb s1 t2)
  | comb_abs {s1 s2 t1 t2 : term} : term_lt (Comb s1 s2) (Abs t1 t2)
  | abs_fst {s1 s2 t1 t2 : term} : term_lt s1 t1 → term_lt (Abs s1 s2) (Abs t1 t2)
  | abs_snd {s1 s2 t2 : term} : term_lt s2 t2 → term_lt (Abs s1 s2) (Abs s1 t2)

/- HOL4: Definition term_cmp_def:
  term_cmp = TO_of_LinearOrder term_lt -/
def term_cmp : term → term → ordering := TO_of_LinearOrder term_lt

/- HOL4: Definition type_cmp_def:
  type_cmp = TO_of_LinearOrder type_lt -/
def type_cmp : type → type → ordering := TO_of_LinearOrder type_lt

/- HOL4: Definition ordav_def:
  (ordav [] x1 x2 ⇔ term_cmp x1 x2) ∧
  (ordav ((t1,t2)::env) x1 x2 ⇔
    if x1 = t1 then
      if x2 = t2 then EQUAL
      else LESS
    else if x2 = t2 then GREATER
    else ordav env x1 x2) -/
def ordav : List (term × term) → term → term → ordering
  | [], x1, x2 => term_cmp x1 x2
  | (t1, t2) :: env, x1, x2 =>
    if x1 = t1 then
      (if x2 = t2 then EQUAL else LESS)
    else if x2 = t2 then GREATER
    else ordav env x1 x2

/- HOL4: Definition orda_def:
  orda env t1 t2 =
    if t1 = t2 ∧ env = [] then EQUAL else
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
def orda (env : List (term × term)) (t1 t2 : term) : ordering :=
  if t1 = t2 ∧ env = [] then EQUAL else
    match t1, t2 with
    | Var _ _, Var _ _ => ordav env t1 t2
    | Const _ _, Const _ _ => term_cmp t1 t2
    | Comb s1 t1', Comb s2 t2' =>
      let c := orda env s1 s2
      if c ≠ EQUAL then c else orda env t1' t2'
    | Abs s1 t1', Abs s2 t2' =>
      let c := type_cmp (typeof s1) (typeof s2)
      if c ≠ EQUAL then c else orda ((s1, s2) :: env) t1' t2'
    | Var _ _, _ => LESS
    | _, Var _ _ => GREATER
    | Const _ _, _ => LESS
    | _, Const _ _ => GREATER
    | Comb _ _, _ => LESS
    | _, Comb _ _ => GREATER

/- HOL4: Definition term_union_def:
  term_union l1 l2 =
    case (l1,l2) of
    | ([],l2) => l2
    | (l1,[]) => l1
    | (h1::t1,h2::t2) =>
      let c = orda [] h1 h2 in
      if c = EQUAL then h1::(term_union t1 t2)
      else if c = LESS then h1::(term_union t1 l2)
      else h2::(term_union (h1::t1) t2) -/
def term_union : List term → List term → List term
  | [], l2 => l2
  | l1, [] => l1
  | h1 :: t1, h2 :: t2 =>
    let c := orda [] h1 h2
    if c = EQUAL then h1 :: term_union t1 t2
    else if c = LESS then h1 :: term_union t1 (h2 :: t2)
    else h2 :: term_union (h1 :: t1) t2
termination_by l1 l2 => l1.length + l2.length

/- HOL4: Definition term_remove_def:
  term_remove t l =
  case l of
  | [] => l
  | (s::ss) =>
    let c = orda [] t s in
    if c = GREATER then
      let ss' = term_remove t ss in
      if ss' = ss then l else s::ss'
    else if c = EQUAL then ss else l -/
def term_remove (t : term) : List term → List term
  | [] => []
  | s :: ss =>
    let c := orda [] t s
    if c = GREATER then
      let ss' := term_remove t ss
      if ss' = ss then s :: ss else s :: ss'
    else if c = EQUAL then ss else s :: ss

/- HOL4: Definition term_image_def:
  term_image f l =
  case l of
  | [] => l
  | (h::t) =>
    let h' = f h in
    let t' = term_image f t in
    if h' = h ∧ t' = t then l
    else term_union [h'] t' -/
def term_image (f : term → term) : List term → List term
  | [] => []
  | h :: t =>
    let h' := f h
    let t' := term_image f t
    if h' = h ∧ t' = t then h :: t
    else term_union [h'] t'

/- HOL4: Definition VFREE_IN_def[simp]:
  (VFREE_IN v (Var x ty) ⇔ (Var x ty = v)) ∧
  (VFREE_IN v (Const x ty) ⇔ (Const x ty = v)) ∧
  (VFREE_IN v (Comb s t) ⇔ VFREE_IN v s ∨ VFREE_IN v t) ∧
  (VFREE_IN v (Abs w t) ⇔ (w ≠ v) ∧ VFREE_IN v t) -/
def VFREE_IN (v : term) : term → Prop
  | Var x ty => Var x ty = v
  | Const x ty => Const x ty = v
  | Comb s t => VFREE_IN v s ∨ VFREE_IN v t
  | Abs w t => w ≠ v ∧ VFREE_IN v t

/- HOL4: Definition CLOSED_def:
  CLOSED tm = ∀x ty. ¬(VFREE_IN (Var x ty) tm) -/
def CLOSED (tm : term) : Prop := ∀ x ty, ¬ VFREE_IN (Var x ty) tm


/- HOL4: new_specification VARIANT_PRIMES_def:
  ⊢ ∀t x ty.
      ¬VFREE_IN (Var (implode (STRCAT x (GENLIST (K #"'") (VARIANT_PRIMES t x ty)))) ty) t ∧
      ∀n'. n' < VARIANT_PRIMES t x ty ⇒ VFREE_IN (Var (implode (STRCAT x (GENLIST (K #"'") n'))) ty) t
   The specification determines the value uniquely (the least number of primes that gives a name
   not free in `t`; one exists by PRIMED_NAME_EXISTS), so it is defined with `LEAST`. -/
def VARIANT_PRIMES (t : term) (x : string) (ty : type) : Nat :=
  LEAST (fun n => ¬ VFREE_IN (Var (implode (STRCAT x (GENLIST (K (chr '\'')) n))) ty) t)

/- HOL4: Definition VARIANT_def:
  VARIANT t x ty = implode (APPEND x (GENLIST (K #"'") (VARIANT_PRIMES t x ty))) -/
def VARIANT (t : term) (x : string) (ty : type) : mlstring :=
  implode (APPEND x (GENLIST (K (chr '\'')) (VARIANT_PRIMES t x ty)))

/- HOL4: Definition TYPE_SUBST_def[simp]:
  (TYPE_SUBST i (Tyvar v) = REV_ASSOCD (Tyvar v) i (Tyvar v)) ∧
  (TYPE_SUBST i (Tyapp v tys) = Tyapp v (MAP (TYPE_SUBST i) tys)) ∧
  (TYPE_SUBST i (Fun ty1 ty2) = Fun (TYPE_SUBST i ty1) (TYPE_SUBST i ty2))
   (the third clause is an instance of the second) -/
def TYPE_SUBST (i : List (type × type)) : type → type
  | Tyvar v => REV_ASSOCD (Tyvar v) i (Tyvar v)
  | Tyapp v tys => Tyapp v (MAP (TYPE_SUBST i) tys)
decreasing_by hol_decr

/- HOL4: Overload is_instance = ``λty0 ty. ∃i. ty = TYPE_SUBST i ty0`` -/
abbrev is_instance (ty0 ty : type) : Prop := ∃ i, ty = TYPE_SUBST i ty0

/- HOL4: Definition VSUBST_def:
  (VSUBST ilist (Var x ty) = REV_ASSOCD (Var x ty) ilist (Var x ty)) ∧
  (VSUBST ilist (Const x ty) = Const x ty) ∧
  (VSUBST ilist (Comb s t) = Comb (VSUBST ilist s) (VSUBST ilist t)) ∧
  (VSUBST ilist (Abs v t) =
    let ilist' = FILTER (λ(s',s). ¬(s = v)) ilist in
    let t' = VSUBST ilist' t in
    if EXISTS (λ(s',s). VFREE_IN v s' ∧ VFREE_IN s t) ilist'
    then let (x,ty) = dest_var v in
         let z = Var (VARIANT t' (explode x) ty) ty in
         let ilist'' = CONS (z,v) ilist' in
         Abs z (VSUBST ilist'' t)
    else Abs v t') -/
def VSUBST : List (term × term) → term → term
  | ilist, Var x ty => REV_ASSOCD (Var x ty) ilist (Var x ty)
  | _, Const x ty => Const x ty
  | ilist, Comb s t => Comb (VSUBST ilist s) (VSUBST ilist t)
  | ilist, Abs v t =>
    let ilist' := FILTER (fun p => ¬ (p.2 = v)) ilist
    let t' := VSUBST ilist' t
    if EXISTS (fun p => VFREE_IN v p.1 ∧ VFREE_IN p.2 t) ilist' then
      let x := (dest_var v).1
      let ty := (dest_var v).2
      let z := Var (VARIANT t' (explode x) ty) ty
      let ilist'' := (z, v) :: ilist'
      Abs z (VSUBST ilist'' t)
    else Abs v t'

/- HOL4: Definition sizeof_def[simp]:
  sizeof (Var x ty) = 1n ∧
  sizeof (Const x ty) = 1 ∧
  sizeof (Comb s t) = 1 + sizeof s + sizeof t ∧
  sizeof (Abs v t) = 2 + sizeof t -/
def sizeof : term → Nat
  | Var _ _ => 1
  | Const _ _ => 1
  | Comb s t => 1 + sizeof s + sizeof t
  | Abs _ t => 2 + sizeof t

namespace Aux
open holSyntaxLib
theorem REV_ASSOCD_cases {α β : Type} (a : β) :
    ∀ (l : List (α × β)) (d : α), (∃ p, p ∈ l ∧ REV_ASSOCD a l d = p.1) ∨ REV_ASSOCD a l d = d
  | [], d => Or.inr rfl
  | p :: t, d => by
    unfold REV_ASSOCD
    by_cases h : p.2 = a
    · exact Or.inl ⟨p, List.mem_cons_self .., by simp [h]⟩
    · rw [if_neg h]
      rcases REV_ASSOCD_cases a t d with ⟨q, hq, hq'⟩ | hq
      · exact Or.inl ⟨q, List.mem_cons_of_mem _ hq, hq'⟩
      · exact Or.inr hq

theorem mem_FILTER_of {α : Type} (P : α → Prop) {x : α} : ∀ {l : List α}, x ∈ FILTER P l → x ∈ l
  | [], h => by simp [FILTER] at h
  | y :: l, h => by
    unfold FILTER at h
    by_cases hy : P y
    · rw [if_pos hy] at h
      rcases List.mem_cons.1 h with h | h
      · exact h ▸ List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (mem_FILTER_of P h)
    · rw [if_neg hy] at h
      exact List.mem_cons_of_mem _ (mem_FILTER_of P h)

theorem sizeof_VSUBST : ∀ (t : term) (ilist : List (term × term)),
    (∀ p, p ∈ ilist → ∃ x ty, p.1 = Var x ty) → overloading_holSyntax.sizeof (VSUBST ilist t) = overloading_holSyntax.sizeof t
  | Var x ty, ilist, H => by
    simp only [VSUBST]
    rcases REV_ASSOCD_cases (Var x ty) ilist (Var x ty) with ⟨p, hp, he⟩ | he
    · rw [he]; obtain ⟨x', ty', h'⟩ := H p hp; rw [h']; rfl
    · rw [he]
  | Const x ty, ilist, H => rfl
  | Comb s t, ilist, H => by
    simp only [VSUBST, overloading_holSyntax.sizeof, sizeof_VSUBST s ilist H, sizeof_VSUBST t ilist H]
  | Abs v t, ilist, H => by
    have H' : ∀ p, p ∈ FILTER (fun p => ¬ (p.2 = v)) ilist → ∃ x ty, p.1 = Var x ty :=
      fun p hp => H p (mem_FILTER_of _ hp)
    simp only [VSUBST]
    split
    · simp only [overloading_holSyntax.sizeof]
      rw [sizeof_VSUBST t _ ?_]
      intro p hp
      rcases List.mem_cons.1 hp with hp | hp
      · exact ⟨_, _, by rw [hp]⟩
      · exact H' p hp
    · simp only [overloading_holSyntax.sizeof]
      rw [sizeof_VSUBST t _ H']

end Aux

/- HOL4: Definition INST_CORE_def:
  (INST_CORE env tyin (Var x ty) =
     let tm = Var x ty in
     let tm' = Var x (TYPE_SUBST tyin ty) in
     if REV_ASSOCD tm' env tm = tm then Result tm' else Clash tm') ∧
  (INST_CORE env tyin (Const x ty) =
    Result(Const x (TYPE_SUBST tyin ty))) ∧
  (INST_CORE env tyin (Comb s t) =
    let sres = INST_CORE env tyin s in
    if IS_CLASH sres then sres else
    let tres = INST_CORE env tyin t in
    if IS_CLASH tres then tres else
    let s' = RESULT sres and t' = RESULT tres in
    Result (Comb s' t')) ∧
  (INST_CORE env tyin (Abs v t) =
    let (x,ty) = dest_var v in
    let ty' = TYPE_SUBST tyin ty in
    let v' = Var x ty' in
    let env' = (v,v')::env in
    let tres = INST_CORE env' tyin t in
    if IS_RESULT tres then Result(Abs v' (RESULT tres)) else
    let w = CLASH tres in
    if (w ≠ v') then tres else
    let x' = VARIANT (RESULT(INST_CORE [] tyin t)) (explode x) ty' in
    let t' = VSUBST [Var x' ty,Var x ty] t in
    let ty' = TYPE_SUBST tyin ty in
    let env' = (Var x' ty,Var x' ty')::env in
    let tres = INST_CORE env' tyin t' in
    if IS_RESULT tres then Result(Abs (Var x' ty') (RESULT tres)) else tres)
   Lean termination measure: `sizeof tm` (`Aux.sizeof_VSUBST`: renaming a variable keeps `sizeof`). -/
def INST_CORE (env : List (term × term)) (tyin : List (type × type)) (tm : term) : result term :=
  match tm with
  | Var x ty =>
    let tm := Var x ty
    let tm' := Var x (TYPE_SUBST tyin ty)
    if REV_ASSOCD tm' env tm = tm then Result tm' else Clash tm'
  | Const x ty => Result (Const x (TYPE_SUBST tyin ty))
  | Comb s t =>
    let sres := INST_CORE env tyin s
    if IS_CLASH sres then sres else
    let tres := INST_CORE env tyin t
    if IS_CLASH tres then tres else
    let s' := RESULT sres
    let t' := RESULT tres
    Result (Comb s' t')
  | Abs v t =>
    let x := (dest_var v).1
    let ty := (dest_var v).2
    let ty' := TYPE_SUBST tyin ty
    let v' := Var x ty'
    let env' := (v, v') :: env
    let tres := INST_CORE env' tyin t
    if IS_RESULT tres then Result (Abs v' (RESULT tres)) else
    let w := CLASH tres
    if w ≠ v' then tres else
    let x' := VARIANT (RESULT (INST_CORE [] tyin t)) (explode x) ty'
    let t' := VSUBST [(Var x' ty, Var x ty)] t
    let ty' := TYPE_SUBST tyin ty
    let env' := (Var x' ty, Var x' ty') :: env
    let tres := INST_CORE env' tyin t'
    if IS_RESULT tres then Result (Abs (Var x' ty') (RESULT tres)) else tres
termination_by sizeof tm
decreasing_by
  all_goals simp_wf
  all_goals (try simp only [sizeof])
  all_goals (try omega)
  rw [Aux.sizeof_VSUBST]
  · omega
  · intro p hp
    simp only [List.mem_singleton] at hp
    exact ⟨_, _, by rw [hp]⟩

/- HOL4: Definition INST_def:
  INST tyin tm = RESULT(INST_CORE [] tyin tm) -/
def INST (tyin : List (type × type)) (tm : term) : term := RESULT (INST_CORE [] tyin tm)

/- HOL4: Definition tyvars_def:
  tyvars (Tyvar v) = [v] ∧
  tyvars (Tyapp v tys) = FOLDR (λx y. LIST_UNION (tyvars x) y) [] tys -/
def tyvars : type → List mlstring
  | Tyvar v => [v]
  | Tyapp _ tys => FOLDR (fun x y => LIST_UNION (tyvars x) y) [] tys

/- HOL4: Definition tvars_def:
  (tvars (Var n ty) = tyvars ty) ∧
  (tvars (Const n ty) = tyvars ty) ∧
  (tvars (Comb s t) = LIST_UNION (tvars s) (tvars t)) ∧
  (tvars (Abs v t) = LIST_UNION (tvars v) (tvars t)) -/
def tvars : term → List mlstring
  | Var _ ty => tyvars ty
  | Const _ ty => tyvars ty
  | Comb s t => LIST_UNION (tvars s) (tvars t)
  | Abs v t => LIST_UNION (tvars v) (tvars t)

/- HOL4: Definition equation_def:   (infix ===, right associative)
  (s === t) = Comb (Comb (Equal(typeof s)) s) t -/
def equation (s t : term) : term := Comb (Comb (Equal (typeof s)) s) t

/-- HOL4 infix `===` (right associative, binds tighter than `=`). -/
scoped infixr:55 " === " => equation

/- HOL4: Type tysig = ``:mlstring |-> num`` -/
abbrev tysig : Type := fmap mlstring Nat
/- HOL4: Type tmsig = ``:mlstring |-> type`` -/
abbrev tmsig : Type := fmap mlstring type
/- HOL4: Type sig = ``:tysig # tmsig`` -/
abbrev sig : Type := tysig × tmsig

/- HOL4: Overload tysof = ``FST:sig->tysig`` -/
abbrev tysof (s : sig) : tysig := s.1
/- HOL4: Overload tmsof = ``SND:sig->tmsig`` -/
abbrev tmsof (s : sig) : tmsig := s.2

/- HOL4: Definition type_ok_def:
   (type_ok tysig (Tyvar _) ⇔ T) ∧
   (type_ok tysig (Tyapp name args) ⇔
      FLOOKUP tysig name = SOME (LENGTH args) ∧
      EVERY (type_ok tysig) args) -/
def type_ok (tys : tysig) : type → Prop
  | Tyvar _ => True
  | Tyapp name args => FLOOKUP tys name = some (LENGTH args) ∧ EVERY (type_ok tys) args
decreasing_by hol_decr

/- HOL4: Definition term_ok_def:
  (term_ok sig (Var x ty) ⇔ type_ok (tysof sig) ty) ∧
  (term_ok sig (Const name ty) ⇔
     ∃ty0. FLOOKUP (tmsof sig) name = SOME ty0 ∧
           type_ok (tysof sig) ty ∧
           is_instance ty0 ty) ∧
  (term_ok sig (Comb tm1 tm2) ⇔
     term_ok sig tm1 ∧
     term_ok sig tm2 ∧
     welltyped (Comb tm1 tm2)) ∧
  (term_ok sig (Abs v tm) ⇔
     ∃x ty.
       v = Var x ty ∧
       type_ok (tysof sig) ty ∧
       term_ok sig tm) -/
def term_ok (sg : sig) : term → Prop
  | Var _ ty => type_ok (tysof sg) ty
  | Const name ty =>
    ∃ ty0, FLOOKUP (tmsof sg) name = some ty0 ∧ type_ok (tysof sg) ty ∧ is_instance ty0 ty
  | Comb tm1 tm2 => term_ok sg tm1 ∧ term_ok sg tm2 ∧ welltyped (Comb tm1 tm2)
  | Abs v tm => ∃ x ty, v = Var x ty ∧ type_ok (tysof sg) ty ∧ term_ok sg tm

/- HOL4: Definition alpha_lt_def:
  alpha_lt t1 t2 ⇔ orda [] t1 t2 = LESS -/
def alpha_lt (t1 t2 : term) : Prop := orda [] t1 t2 = LESS

/- HOL4: Definition hypset_ok_def:
  hypset_ok ls ⇔ SORTED alpha_lt ls -/
def hypset_ok (ls : List term) : Prop := SORTED alpha_lt ls

/- HOL4: Type thy = ``:sig # term set`` -/
abbrev thy : Type := sig × set term

/- HOL4: Overload sigof = ``FST:thy->sig`` -/
abbrev sigof (t : thy) : sig := t.1
/- HOL4: Overload axsof = ``SND:thy->term set`` -/
abbrev axsof (t : thy) : set term := t.2
/- HOL4: Overload tysof = ``tysof o sigof`` (on a theory) -/
abbrev thy_tysof (t : thy) : tysig := tysof (sigof t)
/- HOL4: Overload tmsof = ``tmsof o sigof`` (on a theory) -/
abbrev thy_tmsof (t : thy) : tmsig := tmsof (sigof t)

/- HOL4: Definition is_std_sig_def:
  is_std_sig (sig:sig) ⇔
    FLOOKUP (tysof sig) «fun» = SOME 2 ∧
    FLOOKUP (tysof sig) «bool» = SOME 0 ∧
    FLOOKUP (tmsof sig) «=» = SOME (Fun (Tyvar «A») (Fun (Tyvar «A») Bool)) -/
def is_std_sig (sg : sig) : Prop :=
  FLOOKUP (tysof sg) (mlit "fun") = some 2 ∧
  FLOOKUP (tysof sg) (mlit "bool") = some 0 ∧
  FLOOKUP (tmsof sg) (mlit "=") = some (Fun (Tyvar (mlit "A")) (Fun (Tyvar (mlit "A")) Bool))

/- HOL4: Definition theory_ok_def:
  theory_ok (thy:thy) ⇔
    (∀ty. ty ∈ FRANGE (tmsof thy) ⇒ type_ok (tysof thy) ty) ∧
    (∀p. p ∈ (axsof thy) ⇒ term_ok (sigof thy) p ∧ p has_type Bool) ∧
    is_std_sig (sigof thy) -/
def theory_ok (th : thy) : Prop :=
  (∀ ty, ty ∈ FRANGE (thy_tmsof th) → type_ok (thy_tysof th) ty) ∧
  (∀ p, p ∈ axsof th → term_ok (sigof th) p ∧ has_type p Bool) ∧
  is_std_sig (sigof th)

/- HOL4: Inductive proves:   (infix |-; `(thy, h) |- c` is `proves (thy, h) c`)
[~ABS:]
  (¬(EXISTS (VFREE_IN (Var x ty)) h) ∧ type_ok (tysof thy) ty ∧
   (thy, h) |- l === r
   ⇒ (thy, h) |- (Abs (Var x ty) l) === (Abs (Var x ty) r))
[~ASSUME:]
  (theory_ok thy ∧ p has_type Bool ∧ term_ok (sigof thy) p
   ⇒ (thy, [p]) |- p)
[~BETA:]
  (theory_ok thy ∧ type_ok (tysof thy) ty ∧ term_ok (sigof thy) t
   ⇒ (thy, []) |- Comb (Abs (Var x ty) t) (Var x ty) === t)
[~DEDUCT_ANTISYM:]
  ((thy, h1) |- c1 ∧
   (thy, h2) |- c2
   ⇒ (thy, term_union (term_remove c2 h1)
                      (term_remove c1 h2))
           |- c1 === c2)
[~EQ_MP:]
  ((thy, h1) |- p === q ∧
   (thy, h2) |- p' ∧ ACONV p p'
   ⇒ (thy, term_union h1 h2) |- q)
[~INST:]
  ((∀s s'. MEM (s',s) ilist ⇒
             ∃x ty. (s = Var x ty) ∧ s' has_type ty ∧ term_ok (sigof thy) s') ∧
   (thy, h) |- c
   ⇒ (thy, term_image (VSUBST ilist) h) |- VSUBST ilist c)
[~INST_TYPE:]
  ((EVERY (type_ok (tysof thy)) (MAP FST tyin)) ∧
   (thy, h) |- c
   ⇒ (thy, term_image (INST tyin) h) |- INST tyin c)
[~MK_COMB:]
  ((thy, h1) |- l1 === r1 ∧
   (thy, h2) |- l2 === r2 ∧
   welltyped(Comb l1 l2)
   ⇒ (thy, term_union h1 h2) |- Comb l1 l2 === Comb r1 r2)
[~REFL:]
  (theory_ok thy ∧ term_ok (sigof thy) t
   ⇒ (thy, []) |- t === t)
[~axioms:]
  (theory_ok thy ∧ c ∈ (axsof thy)
   ⇒ (thy, []) |- c) -/
inductive proves : thy × List term → term → Prop
  | ABS {x : mlstring} {ty : type} {h : List term} {th : thy} {l r : term} :
      ¬ EXISTS (VFREE_IN (Var x ty)) h → type_ok (thy_tysof th) ty →
      proves (th, h) (equation l r) →
      proves (th, h) (equation (Abs (Var x ty) l) (Abs (Var x ty) r))
  | ASSUME {th : thy} {p : term} :
      theory_ok th → has_type p Bool → term_ok (sigof th) p → proves (th, [p]) p
  | BETA {th : thy} {ty : type} {t : term} {x : mlstring} :
      theory_ok th → type_ok (thy_tysof th) ty → term_ok (sigof th) t →
      proves (th, []) (equation (Comb (Abs (Var x ty) t) (Var x ty)) t)
  | DEDUCT_ANTISYM {th : thy} {h1 h2 : List term} {c1 c2 : term} :
      proves (th, h1) c1 → proves (th, h2) c2 →
      proves (th, term_union (term_remove c2 h1) (term_remove c1 h2)) (equation c1 c2)
  | EQ_MP {th : thy} {h1 h2 : List term} {p q p' : term} :
      proves (th, h1) (equation p q) → proves (th, h2) p' → ACONV p p' →
      proves (th, term_union h1 h2) q
  | INST {ilist : List (term × term)} {th : thy} {h : List term} {c : term} :
      (∀ s s', MEM (s', s) ilist → ∃ x ty, s = Var x ty ∧ has_type s' ty ∧ term_ok (sigof th) s') →
      proves (th, h) c →
      proves (th, term_image (VSUBST ilist) h) (VSUBST ilist c)
  | INST_TYPE {tyin : List (type × type)} {th : thy} {h : List term} {c : term} :
      EVERY (type_ok (thy_tysof th)) (MAP Prod.fst tyin) →
      proves (th, h) c →
      proves (th, term_image (INST tyin) h) (INST tyin c)
  | MK_COMB {th : thy} {h1 h2 : List term} {l1 r1 l2 r2 : term} :
      proves (th, h1) (equation l1 r1) → proves (th, h2) (equation l2 r2) → welltyped (Comb l1 l2) →
      proves (th, term_union h1 h2) (equation (Comb l1 l2) (Comb r1 r2))
  | REFL {th : thy} {t : term} :
      theory_ok th → term_ok (sigof th) t → proves (th, []) (equation t t)
  | axioms {th : thy} {c : term} :
      theory_ok th → c ∈ axsof th → proves (th, []) c

/- HOL4: Datatype:
  update
  (* Definition of new constants by specification
     ConstSpec witnesses proposition.
     Boolean flag is set if we're specifying overloads
     of existing constants.
   *)
  = ConstSpec bool ((mlstring # term) list) term
  (* Definition of a new type operator
     TypeDefn name predicate abs_name rep_name *)
  | TypeDefn mlstring term mlstring mlstring
  (* NewType name arity *)
  | NewType mlstring num
  (* NewConst name type *)
  | NewConst mlstring type
  (* NewAxiom proposition *)
  | NewAxiom term -/
inductive update where
  | ConstSpec : Prop → List (mlstring × term) → term → update
  | TypeDefn : mlstring → term → mlstring → mlstring → update
  | NewType : mlstring → Nat → update
  | NewConst : mlstring → type → update
  | NewAxiom : term → update
  deriving Inhabited

export update (ConstSpec TypeDefn NewType NewConst NewAxiom)

/- HOL4: (∀a0 a1 a2.
     update_size (ConstSpec a0 a1 a2) =
     1 + (bool_size a0 + (list_size (pair_size mlstring_size term_size) a1 + term_size a2))) ∧
  (∀a0 a1 a2 a3.
     update_size (TypeDefn a0 a1 a2 a3) =
     1 + (mlstring_size a0 + (term_size a1 + (mlstring_size a2 + mlstring_size a3)))) ∧
  (∀a0 a1. update_size (NewType a0 a1) = 1 + (mlstring_size a0 + a1)) ∧
  (∀a0 a1. update_size (NewConst a0 a1) = 1 + (mlstring_size a0 + type_size a1)) ∧
  ∀a0. update_size (NewAxiom a0) = 1 + term_size a0 -/
def update_size : update → Nat
  | ConstSpec _ l t => 1 + (list_size (pair_size mlstring_size term_size) l + term_size t)
  | TypeDefn m t a b => 1 + (mlstring_size m + (term_size t + (mlstring_size a + mlstring_size b)))
  | NewType m n => 1 + (mlstring_size m + n)
  | NewConst m t => 1 + (mlstring_size m + type_size t)
  | NewAxiom t => 1 + term_size t

/- HOL4: (∀a0 a1 a2 f f0 f1 f2 f3. update_CASE (ConstSpec a0 a1 a2) f f0 f1 f2 f3 = f a0 a1 a2) ∧
  (∀a0 a1 a2 a3 f f0 f1 f2 f3. update_CASE (TypeDefn a0 a1 a2 a3) f f0 f1 f2 f3 = f0 a0 a1 a2 a3) ∧
  (∀a0 a1 f f0 f1 f2 f3. update_CASE (NewType a0 a1) f f0 f1 f2 f3 = f1 a0 a1) ∧
  (∀a0 a1 f f0 f1 f2 f3. update_CASE (NewConst a0 a1) f f0 f1 f2 f3 = f2 a0 a1) ∧
  ∀a0 f f0 f1 f2 f3. update_CASE (NewAxiom a0) f f0 f1 f2 f3 = f3 a0 -/
def update_CASE {α : Type} (u : update) (cs : Prop → List (mlstring × term) → term → α)
    (td : mlstring → term → mlstring → mlstring → α) (nt : mlstring → Nat → α)
    (nc : mlstring → type → α) (na : term → α) : α :=
  match u with
  | ConstSpec b l t => cs b l t
  | TypeDefn m t a b => td m t a b
  | NewType m n => nt m n
  | NewConst m t => nc m t
  | NewAxiom t => na t

/- HOL4: representation of update in update_ABSREP -/
abbrev update_repr := Sum (Prop × List (mlstring × term) × term)
  (Sum (mlstring × term × mlstring × mlstring) (Sum (mlstring × Nat) (Sum (mlstring × type) term)))

/- HOL4: (∀a. update_ABS (update_REP a) = a) ∧ ∀r. (λx. T) r ⇔ update_REP (update_ABS r) = r -/
opaque update_bij : HOL.Aux.DatatypeBijection update_repr update := {
  abs := fun
    | .inl (b,l,t) => ConstSpec b l t
    | .inr (.inl (m,t,a,b)) => TypeDefn m t a b
    | .inr (.inr (.inl (m,n))) => NewType m n
    | .inr (.inr (.inr (.inl (m,t)))) => NewConst m t
    | .inr (.inr (.inr (.inr t))) => NewAxiom t
  rep := fun
    | ConstSpec b l t => .inl (b,l,t)
    | TypeDefn m t a b => .inr (.inl (m,t,a,b))
    | NewType m n => .inr (.inr (.inl (m,n)))
    | NewConst m t => .inr (.inr (.inr (.inl (m,t))))
    | NewAxiom t => .inr (.inr (.inr (.inr t)))
  abs_rep := by intro x; cases x <;> rfl
  rep_abs := by intro x; rcases x with _ | _ | _ | _ | _ <;> rfl
}

/- HOL4: overloading_holSyntax$update_ABS (update_ABSREP) -/
def update_ABS := update_bij.abs
/- HOL4: overloading_holSyntax$update_REP (update_ABSREP) -/
def update_REP := update_bij.rep
/- HOL4: update_CONS = update_ABS -/
def update_CONS := update_ABS

/- HOL4: Definition types_of_upd_def[simp]:
  (types_of_upd (ConstSpec _ _ _) = []) ∧
  (types_of_upd (TypeDefn name pred _ _) = [(name,LENGTH (tvars pred))]) ∧
  (types_of_upd (NewType name arity) = [(name,arity)]) ∧
  (types_of_upd (NewConst _ _) = []) ∧
  (types_of_upd (NewAxiom _) = []) -/
def types_of_upd : update → List (mlstring × Nat)
  | ConstSpec _ _ _ => []
  | TypeDefn name pred _ _ => [(name, LENGTH (tvars pred))]
  | NewType name arity => [(name, arity)]
  | NewConst _ _ => []
  | NewAxiom _ => []

/- HOL4: Definition consts_of_upd_def[simp]:
  (consts_of_upd (ConstSpec overload eqs prop) = if overload then [] else MAP (λ(s,t). (s, typeof t)) eqs) ∧
  (consts_of_upd (TypeDefn name pred abs rep) =
     let rep_type = domain (typeof pred) in
     let abs_type = Tyapp name (MAP Tyvar (MAP implode (STRING_SORT (MAP explode (tvars pred))))) in
       [(abs, Fun rep_type abs_type);
        (rep, Fun abs_type rep_type)]) ∧
  (consts_of_upd (NewType _ _) = []) ∧
  (consts_of_upd (NewConst name type) = [(name,type)]) ∧
  (consts_of_upd (NewAxiom _) = []) -/
def consts_of_upd : update → List (mlstring × type)
  | ConstSpec ov eqs _ => if ov then [] else MAP (fun p => (p.1, typeof p.2)) eqs
  | TypeDefn name pred abs rep =>
    let rep_type := domain (typeof pred)
    let abs_type := Tyapp name (MAP Tyvar (MAP implode (STRING_SORT (MAP explode (tvars pred)))))
    [(abs, Fun rep_type abs_type), (rep, Fun abs_type rep_type)]
  | NewType _ _ => []
  | NewConst name ty => [(name, ty)]
  | NewAxiom _ => []

/- HOL4: Overload type_list = ``λctxt. FLAT (MAP types_of_upd ctxt)`` -/
abbrev type_list (ctxt : List update) : List (mlstring × Nat) := FLAT (MAP types_of_upd ctxt)
/- HOL4: Overload tysof = ``λctxt. alist_to_fmap (type_list ctxt)`` (on a context) -/
abbrev ctxt_tysof (ctxt : List update) : tysig := alist_to_fmap (type_list ctxt)
/- HOL4: Overload const_list = ``λctxt. FLAT (MAP consts_of_upd ctxt)`` -/
abbrev const_list (ctxt : List update) : List (mlstring × type) := FLAT (MAP consts_of_upd ctxt)
/- HOL4: Overload tmsof = ``λctxt. alist_to_fmap (const_list ctxt)`` (on a context) -/
abbrev ctxt_tmsof (ctxt : List update) : tmsig := alist_to_fmap (const_list ctxt)

/- HOL4: Definition is_builtin_name_def:
  is_builtin_name m = (m = «=») -/
def is_builtin_name (m : mlstring) := m = mlit "="
/- HOL4: Definition is_reserved_name_def:
  is_reserved_name m = (m = «=» \/ m = «@») -/
def is_reserved_name (m : mlstring) := m = mlit "=" ∨ m = mlit "@"
/- HOL4: Definition overloadable_in_def:
  overloadable_in name ctxt =
    (~is_builtin_name name /\ ?ty. MEM (NewConst name ty) ctxt) -/
def overloadable_in (n : mlstring) (c : List update) :=
  ¬ is_builtin_name n ∧ ∃ ty, NewConst n ty ∈ c

/- HOL4: Overload sigof = ``λctxt:update list. (tysof ctxt, tmsof ctxt)`` (on a context) -/
abbrev ctxt_sigof (ctxt : List update) : sig := (ctxt_tysof ctxt, ctxt_tmsof ctxt)

/- HOL4: Definition axexts_of_upd_def[simp]:
  axexts_of_upd (NewAxiom prop) = [prop] ∧
  axexts_of_upd _ = [] -/
def axexts_of_upd : update → List term
  | NewAxiom prop => [prop]
  | _ => []

/- HOL4: Definition conexts_of_upd_def:
  (conexts_of_upd (ConstSpec _ eqs prop) =
    let ilist = MAP (λ(s,t). let ty = typeof t in (Const s ty,Var s ty)) eqs in
      [VSUBST ilist prop]) ∧
  (conexts_of_upd (TypeDefn name pred abs_name rep_name) =
    let abs_type = Tyapp name (MAP Tyvar (MAP implode (STRING_SORT (MAP explode (tvars pred))))) in
    let rep_type = domain (typeof pred) in
    let abs = Const abs_name (Fun rep_type abs_type) in
    let rep = Const rep_name (Fun abs_type rep_type) in
    let a = Var «a» abs_type in
    let r = Var «r» rep_type in
      [Comb abs (Comb rep a) === a;
       Comb pred r === (Comb rep (Comb abs r) === r)]) ∧
  (conexts_of_upd _ = []) -/
def conexts_of_upd : update → List term
  | ConstSpec _ eqs prop =>
    let ilist := MAP (fun p => let ty := typeof p.2; (Const p.1 ty, Var p.1 ty)) eqs
    [VSUBST ilist prop]
  | TypeDefn name pred abs_name rep_name =>
    let abs_type := Tyapp name (MAP Tyvar (MAP implode (STRING_SORT (MAP explode (tvars pred)))))
    let rep_type := domain (typeof pred)
    let abs := Const abs_name (Fun rep_type abs_type)
    let rep := Const rep_name (Fun abs_type rep_type)
    let a := Var (mlit "a") abs_type
    let r := Var (mlit "r") rep_type
    [equation (Comb abs (Comb rep a)) a,
     equation (Comb pred r) (equation (Comb rep (Comb abs r)) r)]
  | _ => []

/- HOL4: Overload axexts = ``λctxt. FLAT (MAP axexts_of_upd ctxt)`` -/
abbrev axexts (ctxt : List update) : List term := FLAT (MAP axexts_of_upd ctxt)
/- HOL4: Overload conexts = ``λctxt. FLAT (MAP conexts_of_upd ctxt)`` -/
abbrev conexts (ctxt : List update) : List term := FLAT (MAP conexts_of_upd ctxt)
/- HOL4: Overload axioms_of_upd = ``λupd. axexts_of_upd upd ++ conexts_of_upd upd`` -/
abbrev axioms_of_upd (upd : update) : List term := axexts_of_upd upd ++ conexts_of_upd upd
/- HOL4: Overload axiom_list = ``λctxt. FLAT (MAP axioms_of_upd ctxt)`` -/
abbrev axiom_list (ctxt : List update) : List term := FLAT (MAP axioms_of_upd ctxt)
/- HOL4: Overload axsof = ``λctxt. set (axiom_list ctxt)`` (on a context) -/
abbrev ctxt_axsof (ctxt : List update) : set term := LIST_TO_SET (axiom_list ctxt)
/- HOL4: Overload thyof = ``λctxt:update list. (sigof ctxt, axsof ctxt)`` -/
abbrev thyof (ctxt : List update) : thy := (ctxt_sigof ctxt, ctxt_axsof ctxt)

/- HOL4: Definition orth_ty_def:
  orth_ty (ty1 :type) (ty2 :type) = ~(?ty. (is_instance ty1 ty) /\ (is_instance ty2 ty)) -/
def orth_ty (a b : type) := ¬ ∃ t, is_instance a t ∧ is_instance b t

/- HOL4: orth_ci has a clause only for two constants. -/
opaque orth_ci_unspec : term → term → Prop
/- HOL4: Definition orth_ci_def:
  orth_ci ((Const c ty1) : term) ((Const d ty2) :term) = ((~(c = d)) \/ (ty1 # ty2)) -/
def orth_ci (x y : term) : Prop :=
  match x,y with
  | Const c a, Const d b => c ≠ d ∨ orth_ty a b
  | _, _ => orth_ci_unspec x y

/- HOL4: Definition init_ctxt_def:
  init_ctxt = [NewConst «=» (Fun (Tyvar «A») (Fun (Tyvar «A») Bool))
              ;NewType «bool» 0
              ;NewType «fun» 2] -/
def init_ctxt : List update :=
  [NewConst (mlit "=") (Fun (Tyvar (mlit "A")) (Fun (Tyvar (mlit "A")) Bool)),
   NewType (mlit "bool") 0,
   NewType (mlit "fun") 2]


/- HOL4: Definition builtin_types_def:
  builtin_types =
    FLAT (MAP (\x. case x of NewType name ty => [(name,ty)] | _ => []) init_ctxt) -/
def builtin_types := init_ctxt.flatMap fun
  | NewType n k => [(n,k)]
  | _ => []
/- HOL4: Definition builtin_const_def:
  builtin_const =
    FILTER (\x. case x of NewConst _ _ => T | _ => F) init_ctxt -/
def builtin_const := FILTER (fun | NewConst .. => True | _ => False) init_ctxt
/- HOL4: Definition nonbuiltin_ctxt_def:
  nonbuiltin_ctxt = FILTER (\x. MEM x init_ctxt) -/
def nonbuiltin_ctxt := FILTER (fun x => x ∈ init_ctxt)
/- HOL4: Definition is_builtin_type_def:
  (is_builtin_type (Tyvar _) = F)
  /\ (is_builtin_type (Tyapp m ty) =
      ((m = «fun» /\ LENGTH ty = 2) \/
       (m = «bool» /\ LENGTH ty = 0))) -/
def is_builtin_type : type → Prop
  | Tyvar _ => False
  | Tyapp n ts => (n = mlit "fun" ∧ ts.length = 2) ∨ (n = mlit "bool" ∧ ts.length = 0)
/- HOL4: Definition allTypes'_defn:
  (allTypes' (Tyapp s tys) =
    if s = «fun» /\ LENGTH tys = 2 then FLAT (MAP allTypes' tys)
    else if s = «bool» /\ tys = [] then []
    else [(Tyapp s tys)]
  )
  /\ (allTypes' (Tyvar n) = [Tyvar n]) -/
def allTypes' : type → List type
  | Tyapp n ts =>
    if n = mlit "fun" ∧ ts.length = 2 then (ts.map allTypes').flatten
    else if n = mlit "bool" ∧ ts = [] then [] else [Tyapp n ts]
  | Tyvar n => [Tyvar n]
/- HOL4: Definition allTypes_def:
  (allTypes (Var _ ty) = allTypes' ty)
  /\ (allTypes (Const _ ty) = allTypes' ty)
  /\ (allTypes (Comb a b) = ((allTypes a) ++ (allTypes b)))
  /\ (allTypes (Abs a b) = ((allTypes a) ++ (allTypes b))) -/
def allTypes : term → List type
  | Var _ t | Const _ t => allTypes' t
  | Comb a b | Abs a b => allTypes a ++ allTypes b
/- HOL4: Definition allCInsts_def:
  (allCInsts (Var _ _) = [])
  (* no built-in constant is polymorphically defined *)
  /\ (allCInsts (Const c (Tyvar name)) = [(Const c (Tyvar name))])
  /\ (allCInsts (Const c (Tyapp name tys)) =
      (if ?tys'. MEM (NewConst c (Tyapp name tys')) builtin_const /\
          is_instance (Tyapp name tys') (Tyapp name tys) then
            []
       else [(Const c (Tyapp name tys))]))
  /\ (allCInsts (Comb a b) = allCInsts a ++ allCInsts b)
  /\ (allCInsts (Abs _ a) = allCInsts a) -/
def allCInsts : term → List term
  | Var .. => []
  | Const c (Tyvar n) => [Const c (Tyvar n)]
  | Const c (Tyapp n ts) =>
    if ∃ us, NewConst c (Tyapp n us) ∈ builtin_const ∧ is_instance (Tyapp n us) (Tyapp n ts)
    then [] else [Const c (Tyapp n ts)]
  | Comb a b => allCInsts a ++ allCInsts b
  | Abs _ b => allCInsts b

abbrev Node := Sum type term
open Sum
abbrev absType (n : mlstring) (p : term) :=
  Tyapp n (MAP Tyvar (MAP implode (STRING_SORT (MAP explode (tvars p)))))
abbrev tyNames (k : Nat) := GENLIST (fun x => implode (REPLICATE (x+1) (chr 'a'))) k
/- HOL4: Inductive dependency:
  (!ctxt c cl ov name ty cdefn prop.
       MEM (ConstSpec ov cl prop) ctxt /\
       MEM (name,cdefn) cl /\
       cdefn has_type ty /\
       MEM c (allCInsts cdefn)
       ==>
       dependency ctxt (INR (Const name ty)) (INR c)) /\
  (!ctxt t cl ov prop.
       MEM (ConstSpec ov cl prop) ctxt /\
       MEM (name,cdefn) cl /\
       cdefn has_type ty /\
       MEM t (allTypes cdefn)
       ==>
       dependency ctxt (INR (Const name ty)) (INL t)) /\
  (!ctxt t1 t2 name pred abs rep.
       MEM (TypeDefn name pred abs rep) ctxt
       /\ MEM t2 (allTypes pred)
       /\ t1 = Tyapp name (MAP Tyvar (MAP implode (STRING_SORT (MAP explode (tvars pred)))))
       ==>
       dependency ctxt (INL t1) (INL t2)) /\
  (!ctxt t c name pred abs rep.
       MEM (TypeDefn name pred abs rep) ctxt
       /\ MEM c (allCInsts pred)
       /\ t = Tyapp name (MAP Tyvar (MAP implode (STRING_SORT (MAP explode (tvars pred)))))
       ==>
       dependency ctxt (INL t) (INR c)) /\
  (!ctxt name t1 t2.
       MEM t1 (allTypes' t2)
       /\ MEM (NewConst name t2) ctxt
       ==>
       dependency ctxt (INR (Const name t2)) (INL t1)) /\
  (!ctxt name arity tynames tyname.
       MEM (NewType name arity) ctxt /\
       tynames = GENLIST (λx. implode (REPLICATE (SUC x) #"a")) arity /\
       MEM tyname tynames
       ==>
       dependency ctxt (INL (Tyapp name (MAP Tyvar tynames))) (INL(Tyvar tyname))) /\
  (!ctxt name pred abs rep rep_type abs_type ty0 const.
       MEM (TypeDefn name pred abs rep) ctxt /\
       is_fun(typeof pred) /\
       rep_type = domain(typeof pred) /\
       abs_type = Tyapp name (MAP Tyvar (MAP implode (STRING_SORT (MAP explode (tvars pred))))) /\
       MEM ty0 (abs_type::allTypes' rep_type) /\
       (const = Const abs (Fun rep_type abs_type) \/
        const = Const rep (Fun abs_type rep_type))
       ==>
       dependency ctxt (INR const) (INL(ty0))) -/
inductive dependency (c : List update) : Node → Node → Prop
  | cc : ConstSpec o l p ∈ c → (n,d) ∈ l → has_type d t → x ∈ allCInsts d →
      dependency c (inr (Const n t)) (inr x)
  | ct : ConstSpec o l p ∈ c → (n,d) ∈ l → has_type d t → x ∈ allTypes d →
      dependency c (inr (Const n t)) (inl x)
  | tt : TypeDefn n p a r ∈ c → x ∈ allTypes p →
      dependency c (inl (absType n p)) (inl x)
  | tc : TypeDefn n p a r ∈ c → x ∈ allCInsts p →
      dependency c (inl (absType n p)) (inr x)
  | nc : x ∈ allTypes' t → NewConst n t ∈ c → dependency c (inr (Const n t)) (inl x)
  | nt : NewType n k ∈ c → x ∈ tyNames k →
      dependency c (inl (Tyapp n (MAP Tyvar (tyNames k)))) (inl (Tyvar x))
  | ar : TypeDefn n p a r ∈ c → is_fun (typeof p) → u = domain (typeof p) → v = absType n p →
      x ∈ v :: allTypes' u → (z = Const a (Fun u v) ∨ z = Const r (Fun v u)) →
      dependency c (inr z) (inl x)

/- HOL4: Definition dependency_compute_def:
  dependency_compute = FLAT o MAP (λx.
    case x of
        (TypeDefn name t abs rep) =>
          let abs_type = Tyapp name (MAP Tyvar (MAP implode (STRING_SORT (MAP explode (tvars t)))));
               ty = INL abs_type
          in
           (MAP (λv. (ty, INR v)) (allCInsts t)
           ++ MAP (λv. (ty, INL v)) (allTypes t))
           ++
          (case typeof t of
             Tyapp name [rep_type; _] =>
               (if name = «fun» then
                  MAP (λv. (INR(Const abs (Fun rep_type abs_type)), INL v)) (abs_type::allTypes' rep_type)
                  ++ MAP (λv. (INR(Const rep (Fun abs_type rep_type)), INL v)) (abs_type::allTypes' rep_type)
                else [])
           | _ => [])
        | (ConstSpec ov cl _) =>
          FLAT (MAP (λ(cname,t).
            if ~ wellformed_compute t then [] else
            let constant = INR (Const cname (typeof t))
            in
              MAP (λsubtype. (constant,INL subtype)) (allTypes t)
              ++ MAP (λsubconstant. (constant,INR subconstant)) (allCInsts t)
            ) cl)
      | (NewConst name ty) =>
          MAP (λt1. (INR (Const name ty), INL t1)) (allTypes' ty)
      | (NewType name arity) =>
          let tynames = GENLIST (λx. implode (REPLICATE (SUC x) #"a")) arity in
            MAP (λt1. (INL (Tyapp name (MAP Tyvar tynames)), INL t1)) (MAP Tyvar tynames)
      | _ => []
  ) -/
def dependency_compute (c : List update) : List (Node × Node) :=
  c.flatMap fun
    | TypeDefn n t a r =>
      let v := absType n t
      ((allCInsts t).map (fun x => (inl v, inr x)) ++ (allTypes t).map (fun x => (inl v, inl x))) ++
      (match typeof t with
       | Tyapp m [u,_] =>
         if m = mlit "fun" then
           (v :: allTypes' u).map (fun x => (inr (Const a (Fun u v)), inl x)) ++
           (v :: allTypes' u).map (fun x => (inr (Const r (Fun v u)), inl x))
         else []
       | _ => [])
    | ConstSpec _ l _ => l.flatMap fun (n,t) =>
      if ¬ wellformed_compute t then [] else
      let z := Const n (typeof t)
      (allTypes t).map (fun x => (inr z, inl x)) ++ (allCInsts t).map (fun x => (inr z, inr x))
    | NewConst n t => (allTypes' t).map fun x => (inr (Const n t), inl x)
    | NewType n k =>
      let ts := MAP Tyvar (tyNames k)
      ts.map fun x => (inl (Tyapp n ts), inl x)
    | _ => []

/- HOL4: Inductive dependency1:
  !ctxt x y.
  ~(?name ty.
    ISL y /\ x = INR (Const name ty)
    /\ MEM (NewConst name ty) ctxt
  )
  /\ dependency ctxt x y
  ==> dependency1 ctxt x y -/
inductive dependency1 (c : List update) : Node → Node → Prop
  | intro : (¬ ∃ n t, ISL y ∧ x = inr (Const n t) ∧ NewConst n t ∈ c) →
      dependency c x y → dependency1 c x y

/- HOL4: Definition LR_TYPE_SUBST_def:
  LR_TYPE_SUBST s x = SUM_MAP (TYPE_SUBST s) (INST s) x -/
def LR_TYPE_SUBST (s : List (type × type)) := SUM_MAP (TYPE_SUBST s) (INST s)
/- HOL4: Definition subst_clos_def:
  (subst_clos R (INL t1) (INL t2) =
    (?t1' t2' sigma. t1 = TYPE_SUBST sigma t1' /\ t2 = TYPE_SUBST sigma t2' /\ R (INL t1') (INL t2'))) /\
  (subst_clos R (INL t) (INR c) =
   (?t' c' sigma. t = TYPE_SUBST sigma t' /\ c = INST sigma c' /\ R (INL t') (INR c')))
 /\
  (subst_clos R (INR c) (INL t) =
   (?t' c' sigma. t = TYPE_SUBST sigma t' /\ c = INST sigma c' /\ R (INR c') (INL t')))
 /\
  (subst_clos R (INR c1) (INR c2) =
   (?c1' c2' sigma. c1 = INST sigma c1' /\ c2 = INST sigma c2' /\ R (INR c1') (INR c2'))) -/
def subst_clos (R : Node → Node → Prop) (x y : Node) :=
  ∃ a b s, x = LR_TYPE_SUBST s a ∧ y = LR_TYPE_SUBST s b ∧ R a b
/- HOL4: Definition is_const_or_type_def:
  is_const_or_type (x:type+term) = case x of | INR (Const _ _) => T | INL _ => T | _ => F -/
def is_const_or_type : Node → Prop
  | inr (Const ..) | inl _ => True
  | _ => False
/- HOL4: Inductive subst_clos_rel:
  !R a b rho. (ISL a \/ welltyped (OUTR a)) /\ (ISL b \/ welltyped (OUTR b))
  /\ is_const_or_type a /\ is_const_or_type b
  /\ R a b ==> subst_clos_rel R (LR_TYPE_SUBST rho a) (LR_TYPE_SUBST rho b) -/
inductive subst_clos_rel (R : Node → Node → Prop) : Node → Node → Prop
  | intro : (ISL a ∨ welltyped (OUTR a)) → (ISL b ∨ welltyped (OUTR b)) →
      is_const_or_type a → is_const_or_type b → R a b →
      subst_clos_rel R (LR_TYPE_SUBST s a) (LR_TYPE_SUBST s b)
/- HOL4: Definition FV_def:
  FV p = sum_CASE p tyvars tvars -/
def FV (p : Node) := Sum.elim tyvars tvars p
/- HOL4: Definition monotone_def:
  monotone R =
    !x y. R x y ==> list_subset (FV y) (FV x) -/
def monotone (R : Node → Node → Prop) := ∀ x y, R x y → misc.list_subset (FV y) (FV x)
/- HOL4: Overload is_instance = ``λc0 c. ∃sigma. c = INST sigma c0`` -/
abbrev term_is_instance (a b : term) := ∃ s, b = INST s a
/- HOL4: Definition terminating_def:
 terminating R = WF(Rᵀ) -/
def terminating {α : Type} (R : α → α → Prop) := WF (fun x y => R y x)
/- HOL4: Definition orth_ctxt_def:
  orth_ctxt ctxt =
  ((!ov1 ov2 cl1 cl2 prop1 prop2 name1 name2 trm1 trm2.
    MEM (ConstSpec ov1 cl1 prop1) ctxt
    /\ MEM (ConstSpec ov2 cl2 prop2) ctxt
    /\ MEM (name1,trm1) cl1
    /\ MEM (name2,trm2) cl2
    /\ (name1,trm1) ≠ (name2,trm2) ==>
       (Const name1 (typeof trm1)) # (Const name2 (typeof trm2))) /\
   (!name1 name2 pred1 pred2 abs1 abs2 rep1 rep2.
    MEM (TypeDefn name1 pred1 abs1 rep1) ctxt
    /\ MEM (TypeDefn name2 pred2 abs2 rep2) ctxt
    /\ (name1,pred1,abs1,rep1) ≠ (name2,pred2,abs2,rep2) ==>
       Tyapp name1 (MAP Tyvar (MAP implode (STRING_SORT (MAP explode (tvars pred1)))))
       # Tyapp name2 (MAP Tyvar (MAP implode (STRING_SORT (MAP explode (tvars pred2)))))
   )) -/
def orth_ctxt (c : List update) :=
  (∀ o u l k p q n m t s, ConstSpec o l p ∈ c → ConstSpec u k q ∈ c →
    (n,t) ∈ l → (m,s) ∈ k → (n,t) ≠ (m,s) → orth_ci (Const n (typeof t)) (Const m (typeof s))) ∧
  (∀ n m p q a b r s, TypeDefn n p a r ∈ c → TypeDefn m q b s ∈ c →
    (n,p,a,r) ≠ (m,q,b,s) → orth_ty (absType n p) (absType m q))
/- HOL4: Definition wf_ctxt_def:
  wf_ctxt ctxt =
  (orth_ctxt ctxt /\ terminating(subst_clos(dependency ctxt))) -/
def wf_ctxt (c : List update) := orth_ctxt c ∧ terminating (subst_clos (dependency c))
/- HOL4: Definition constspec_ok_def:
  constspec_ok overload eqs prop ctxt =
  if overload then
    terminating(subst_clos(dependency (ConstSpec overload eqs prop::ctxt))) /\ orth_ctxt (ConstSpec overload eqs prop::ctxt) /\
    ∀name trm. MEM (name,trm) eqs ==> ?ty'. MEM (NewConst name ty') ctxt /\ is_instance ty' (typeof trm) /\ ALOOKUP (const_list ctxt) name = SOME ty' /\ ~is_reserved_name name
  else
    ALL_DISTINCT (MAP FST eqs) /\ ∀s. MEM s (MAP FST eqs) ⇒ s ∉ (FDOM (tmsof ctxt)) -/
def constspec_ok (ov : Prop) (l : List (mlstring × term)) (p : term) (c : List update) :=
  if ov then
    terminating (subst_clos (dependency (ConstSpec ov l p :: c))) ∧ orth_ctxt (ConstSpec ov l p :: c) ∧
    ∀ n t, (n,t) ∈ l → ∃ u, NewConst n u ∈ c ∧ is_instance u (typeof t) ∧
      ALOOKUP (const_list c) n = some u ∧ ¬ is_reserved_name n
  else ALL_DISTINCT (MAP Prod.fst l) ∧ ∀ s, MEM s (MAP Prod.fst l) → s ∉ FDOM (ctxt_tmsof c)
/- HOL4: Inductive updates:
  (* new_axiom *)
  (prop has_type Bool ∧
   term_ok (sigof ctxt) prop
   ⇒ (NewAxiom prop) updates ctxt) ∧

  (* new_constant *)
  (name ∉ (FDOM (tmsof ctxt)) ∧
   type_ok (tysof ctxt) ty
   ⇒ (NewConst name ty) updates ctxt) ∧

  (* new_specification *)
  ((thyof ctxt, MAP (λ(s,t). Var s (typeof t) === t) eqs) |- prop ∧
   EVERY
     (λt. CLOSED t ∧
          (∀v. MEM v (tvars t) ⇒ MEM v (tyvars (typeof t))))
     (MAP SND eqs) ∧
   (∀x ty. VFREE_IN (Var x ty) prop ⇒
             MEM (x,ty) (MAP (λ(s,t). (s,typeof t)) eqs)) ∧
   (* the resulting theory has to pass the cyclicity check *)
   constspec_ok overload eqs prop ctxt
   ⇒ (ConstSpec overload eqs prop) updates ctxt) ∧

  (* new_type *)
  (name ∉ (FDOM (tysof ctxt))
   ⇒ (NewType name arity) updates ctxt) ∧

  (* new_type_definition *)
  ((thyof ctxt, []) |- Comb pred witness ∧
   CLOSED pred ∧
   name ∉ (FDOM (tysof ctxt)) ∧
   abs ∉ (FDOM (tmsof ctxt)) ∧
   rep ∉ (FDOM (tmsof ctxt)) ∧
   abs ≠ rep
   ⇒ (TypeDefn name pred abs rep) updates ctxt) -/
inductive updates : update → List update → Prop
  | new_axiom {prop : term} {ctxt : List update} :
      has_type prop Bool → term_ok (ctxt_sigof ctxt) prop → updates (NewAxiom prop) ctxt
  | new_constant {name : mlstring} {ctxt : List update} {ty : type} :
      name ∉ FDOM (ctxt_tmsof ctxt) → type_ok (ctxt_tysof ctxt) ty → updates (NewConst name ty) ctxt
  | new_specification {ov : Prop} {ctxt : List update} {eqs : List (mlstring × term)} {prop : term} :
      proves (thyof ctxt, MAP (fun p => equation (Var p.1 (typeof p.2)) p.2) eqs) prop →
      EVERY (fun t => CLOSED t ∧ (∀ v, MEM v (tvars t) → MEM v (tyvars (typeof t)))) (MAP Prod.snd eqs) →
      (∀ x ty, VFREE_IN (Var x ty) prop → MEM (x, ty) (MAP (fun p => (p.1, typeof p.2)) eqs)) →
      constspec_ok ov eqs prop ctxt →
      updates (ConstSpec ov eqs prop) ctxt
  | new_type {name : mlstring} {ctxt : List update} {arity : Nat} :
      name ∉ FDOM (ctxt_tysof ctxt) → updates (NewType name arity) ctxt
  | new_type_definition {ctxt : List update} {pred witness : term} {name abs rep : mlstring} :
      proves (thyof ctxt, []) (Comb pred witness) →
      CLOSED pred →
      name ∉ FDOM (ctxt_tysof ctxt) →
      abs ∉ FDOM (ctxt_tmsof ctxt) →
      rep ∉ FDOM (ctxt_tmsof ctxt) →
      abs ≠ rep →
      updates (TypeDefn name pred abs rep) ctxt

/- HOL4: Definition extends_def:   (infix extends; `ctxt2 extends ctxt1` is `«extends» ctxt2 ctxt1`)
  extends ⇔ RTC (λctxt2 ctxt1. ∃upd. ctxt2 = upd::ctxt1 ∧ upd updates ctxt1) -/
def «extends» : List update → List update → Prop :=
  RTC (fun ctxt2 ctxt1 => ∃ upd, ctxt2 = upd :: ctxt1 ∧ updates upd ctxt1)


/- HOL4: Definition definitional_dec_def:
  definitional_dec ctxt = !l1 l2 x. ctxt = l1 ++ [x] ++ l2 ==> x updates l2 -/
def definitional_dec (c : List update) := ∀ l r x, c = l ++ [x] ++ r → updates x r
/- HOL4: Definition definitional_def:
  definitional ctxt = ?l. (set l = set ctxt) /\ definitional_dec l -/
def definitional (c : List update) := ∃ l, (∀ x, x ∈ l ↔ x ∈ c) ∧ definitional_dec l

/- HOL4: !t s. domain (Fun s t) = s -/
theorem domain_def : ∀ t s, domain (Fun s t) = s := by
  intros; rfl

/- HOL4: !t s. codomain (Fun s t) = t -/
theorem codomain_def : ∀ t s, codomain (Fun s t) = t := by
  intros; rfl

/- HOL4: domain ty = case ty of Tyapp n (x::xs) => x | _ => ty -/
theorem domain_raw : ∀ ty, domain ty = (match ty with
  | Tyapp _ (x :: _) => x
  | _ => ty) := by
  intro ty; rfl

/- HOL4: codomain ty = case ty of Tyapp n (y::x::xs) => x | _ => ty -/
theorem codomain_raw : ∀ ty, codomain ty = (match ty with
  | Tyapp _ (_ :: x :: _) => x
  | _ => ty) := by
  intro ty; rfl

/- HOL4: ∀t. FINITE {x | VFREE_IN x t} -/
theorem VFREE_IN_FINITE : ∀ t, FINITE (fun x => VFREE_IN x t) := by
  have fin : ∀ (l : List term) (p : term → Prop), (∀ a, p a → a ∈ l) → FINITE p := by
    intro l
    induction l with
    | nil =>
      intro p hp
      have e : p = EMPTY := funext fun a => propext ⟨fun h => by simpa using hp a h, False.elim⟩
      rw [e]; exact .empty
    | cons a l ih =>
      intro p hp
      by_cases ha : p a
      · have e : p = INSERT a (fun b => b ≠ a ∧ p b) := by
          funext b; apply propext; change p b ↔ b = a ∨ b ≠ a ∧ p b
          grind
        rw [e]
        exact .insert _ _ (ih _ fun b h => (List.mem_cons.mp (hp b h.2)).resolve_left h.1)
      · apply ih
        intro b h
        exact (List.mem_cons.mp (hp b h)).resolve_left fun e => ha (e ▸ h)
  intro t
  suffices ∃ l : List term, ∀ a, VFREE_IN a t → a ∈ l from
    this.elim fun l h => fin l _ h
  induction t with
  | Var x ty => exact ⟨[Var x ty], fun a h => by simp [VFREE_IN] at h; simp [h]⟩
  | Const x ty => exact ⟨[Const x ty], fun a h => by simp [VFREE_IN] at h; simp [h]⟩
  | Comb s t hs ht =>
    obtain ⟨l,h⟩ := hs
    obtain ⟨r,g⟩ := ht
    exact ⟨l ++ r, fun a ha => List.mem_append.mpr (Or.imp (h a) (g a) ha)⟩
  | Abs v t _ ht =>
    obtain ⟨l,h⟩ := ht
    exact ⟨l, fun a ha => h a (show _ ∧ _ from ha).2⟩

/- HOL4: ∀t ty. FINITE {x | VFREE_IN (Var (implode x) ty) t} -/
theorem VFREE_IN_FINITE_ALT : ∀ t ty, FINITE (fun x => VFREE_IN (Var (implode x) ty) t) := by
  intro t ty
  suffices ∀ s : set term, FINITE s → FINITE (fun x => s (Var (implode x) ty)) from
    this _ (VFREE_IN_FINITE t)
  intro s hs
  induction hs with
  | empty => exact .empty
  | insert e s _ ih =>
    by_cases h : ∃ x, Var (implode x) ty = e
    · obtain ⟨x,rfl⟩ := h
      simpa [INSERT] using FINITE.insert x _ ih
    · have h : ∀ x, Var (implode x) ty ≠ e := fun x he => h ⟨x,he⟩
      simpa [INSERT,h] using ih

/- HOL4: ∃n. ¬(VFREE_IN (Var (implode (APPEND x (GENLIST (K #"'") n))) ty) t) -/
theorem PRIMED_NAME_EXISTS (x : HOL.string) (ty : type) (t : term) :
    ∃ n, ¬ VFREE_IN (Var (implode (APPEND x (GENLIST (K (chr '\'')) n))) ty) t := by
  have bound : ∀ s : set HOL.string, FINITE s → ∃ n, ∀ a, s a → a.length < n := by
    intro s hs
    induction hs with
    | empty => exact ⟨0, fun _ h => False.elim h⟩
    | insert e s _ ih =>
      obtain ⟨n,h⟩ := ih
      refine ⟨n + e.length + 1, fun a ha => ?_⟩
      rcases ha with rfl | ha
      · omega
      · have := h a ha; omega
  obtain ⟨n,h⟩ := bound _ (VFREE_IN_FINITE_ALT t ty)
  have len : ∀ k, (GENLIST (K (chr '\'')) k).length = k := by
    have sn : ∀ c (l : HOL.string), (SNOC c l).length = l.length + 1 := by
      intro c l; induction l <;> simp_all [SNOC]
    intro k; induction k <;> simp_all only [GENLIST, sn, List.length_nil]
  refine ⟨n, fun hf => ?_⟩
  have := h _ hf
  simp [APPEND,len] at this; omega

/- HOL4: (∃n:num. P n) ⇒ ∃k. P k ∧ ∀m. m < k ⇒ ¬(P m) -/
theorem LEAST_EXISTS (P : Nat → Prop) :
    (∃ n, P n) → ∃ k, P k ∧ ∀ m, m < k → ¬ P m := by
  rintro ⟨n,hn⟩
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : ∃ m, m < n ∧ P m
    · obtain ⟨m,hm,hp⟩ := h
      exact ih m hm hp
    · exact ⟨n,hn,fun m hm hp => h ⟨m,hm,hp⟩⟩

/- HOL4: ∀t x ty. ¬VFREE_IN (Var (VARIANT t x ty) ty) t -/
theorem VARIANT_THM : ∀ t x ty, ¬ VFREE_IN (Var (VARIANT t x ty) ty) t := by
  intro t x ty
  have h := PRIMED_NAME_EXISTS x ty t
  unfold VARIANT VARIANT_PRIMES LEAST
  rw [if_pos h]
  exact (Classical.epsilon_spec (LEAST_EXISTS _ h)).1

/- HOL4: ∀t ilist. (∀s' s. MEM (s',s) ilist ⇒ ∃x ty. s' = Var x ty)
      ⇒ sizeof (VSUBST ilist t) = sizeof t -/
theorem SIZEOF_VSUBST : ∀ t (ilist : List (term × term)),
    (∀ s' s, (s', s) ∈ ilist → ∃ x ty, s' = Var x ty) →
    sizeof (VSUBST ilist t) = sizeof t := by
  exact fun t l h => Aux.sizeof_VSUBST t l (fun ⟨a,b⟩ => h a b)

/- HOL4: ∀t. 0 < sizeof t -/
theorem sizeof_positive : ∀ t, 0 < sizeof t := by
  intro t; cases t <;> simp [sizeof] <;> omega

/- HOL4: (!x s. ISR x ==> ISR (LR_TYPE_SUBST s x))
  /\ (!x s. ISL x ==> ISL (LR_TYPE_SUBST s x)) -/
theorem LR_TYPE_SUBST_sides :
    (∀ x s, ISR x → ISR (LR_TYPE_SUBST s x)) ∧
    (∀ x s, ISL x → ISL (LR_TYPE_SUBST s x)) := by
  constructor <;> intro a s <;> cases a <;> simp [ISR, ISL, LR_TYPE_SUBST, SUM_MAP]

/- HOL4: !x. (is_const_or_type x) = ((?m ty. x = INR (Const m ty)) \/ (?ty. x = INL ty)) -/
theorem is_const_or_type_eq :
    ∀ x, is_const_or_type x ↔ (∃ m ty, x = Sum.inr (Const m ty)) ∨ ∃ ty, x = Sum.inl ty := by
  rintro (a|t)
  · simp [is_const_or_type]
  · cases t <;> simp [is_const_or_type]

/- HOL4: (!x s. is_const_or_type x /\ ISR (LR_TYPE_SUBST s x) ==> ISR x)
  /\ (!x s. is_const_or_type x /\ ISL (LR_TYPE_SUBST s x) ==> ISL x) -/
theorem LR_TYPE_SUBST_sides2 :
    (∀ x s, is_const_or_type x ∧ ISR (LR_TYPE_SUBST s x) → ISR x) ∧
    (∀ x s, is_const_or_type x ∧ ISL (LR_TYPE_SUBST s x) → ISL x) := by
  constructor <;> intro a s <;> cases a <;> simp [ISR, ISL, LR_TYPE_SUBST, SUM_MAP]

/- HOL4: (!s ty m. LR_TYPE_SUBST s (INR (Const m ty)) = INR (Const m (TYPE_SUBST s ty)))
  /\ (!s ty. LR_TYPE_SUBST s (INL ty) = INL (TYPE_SUBST s ty)) -/
theorem LR_TYPE_SUBST_cases :
    (∀ s ty m, LR_TYPE_SUBST s (.inr (Const m ty)) = .inr (Const m (TYPE_SUBST s ty))) ∧
    (∀ s ty, LR_TYPE_SUBST s (.inl ty) = .inl (TYPE_SUBST s ty)) := by
  constructor
  · intros; simp [LR_TYPE_SUBST, SUM_MAP, INST, INST_CORE, RESULT]
  · intros; rfl

end overloading_holSyntax
