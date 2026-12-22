/-
  Translation of CakeML `candle/standard/syntax/holSyntaxScript.sml` (milestone 2).
  Everything of HOL4 theory `holSyntax` is in namespace `holSyntax`; the constructors of `type`,
  `term` and `update` are exported.
  Ancestors: holSyntaxLib mlstring toto.
  Notes (details in CONVENTIONS.md, milestone 2):
  * HOL4 overloads are `abbrev`s: `Fun`, `Bool`, `Equal`, `is_instance`, `tysof`/`tmsof` (on a
    signature), `sigof`/`axsof` (on a theory), and for theories/contexts the names
    `thy_tysof`, `thy_tmsof`, `ctxt_tysof`, `ctxt_tmsof`, `ctxt_sigof`, `ctxt_axsof`, `type_list`,
    `const_list`, `axexts`, `conexts`, `axioms_of_upd`, `axiom_list`, `thyof`.
  * The constant `===` is `equation` (scoped infix `===`), `|-` is `proves`, `extends` is `«extends»`.
  * `dest_var` on a non-variable has no HOL4 clause: `dest_var_unspec t` (opaque, one value per term).
  * `type_lt` and `term_lt` are Lean inductives. HOL4's rules use `LEX` and `LLEX` around the
    recursive occurrence, which Lean does not accept; `LEX` rules are split into one constructor per
    disjunct and `LLEX type_lt` is the mutually defined helper `type_lt_LLEX` (same relation).
-/
import CakeML.Candle.SyntaxLib.HolSyntaxLib
open Classical
set_option linter.unusedVariables false

noncomputable section

namespace holSyntax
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

/- HOL4: Theorem domain_def[compute,simp]:
   !t s. domain (Fun s t) = s -/
theorem domain_def : ∀ (t s : type), domain (Fun s t) = s := by
  exact fun _ _ => rfl

/- HOL4: Definition codomain_raw:
  codomain ty = case ty of Tyapp n (y::x::xs) => x | _ => ty -/
def codomain (ty : type) : type :=
  match ty with
  | Tyapp _ (_ :: x :: _) => x
  | _ => ty

/- HOL4: Theorem codomain_def[compute,simp]:
   !t s. codomain (Fun s t) = t -/
theorem codomain_def : ∀ (t s : type), codomain (Fun s t) = t := by
  exact fun _ _ => rfl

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

end holSyntax

namespace Aux.PartC
open HOL mlstring holSyntax

theorem finite_of_cover {α : Type} (l : List α) (P : α → Prop)
    (covered : ∀ x, P x → x ∈ l) : FINITE P := by
  induction l generalizing P with
  | nil =>
    have he : P = EMPTY := by
      funext x
      exact propext ⟨fun hx => List.not_mem_nil (covered x hx), False.elim⟩
    exact he ▸ FINITE.empty
  | cons a l ih =>
    let Q x := P x ∧ x ≠ a
    have hq : FINITE Q := ih Q (by
      intro x hx
      exact (List.mem_cons.mp (covered x hx.1)).resolve_left hx.2)
    by_cases ha : P a
    · have he : P = INSERT a Q := by
        funext x
        simp only [INSERT, Q]
        grind
      exact he ▸ FINITE.insert a Q hq
    · have he : P = Q := by
        funext x
        simp only [Q]
        grind
      exact he ▸ hq

def leaves : term → List term
  | Var x ty => [Var x ty]
  | Const x ty => [Const x ty]
  | Comb s t => leaves s ++ leaves t
  | Abs _ t => leaves t

theorem free_mem_leaves (v t : term) (h : VFREE_IN v t) : v ∈ leaves t := by
  induction t with
  | Var x ty => simpa [leaves, VFREE_IN, eq_comm] using h
  | Const x ty => simpa [leaves, VFREE_IN, eq_comm] using h
  | Comb s t hs ht => exact List.mem_append.mpr (h.elim (Or.inl ∘ hs) (Or.inr ∘ ht))
  | Abs w t _ ht => exact ht h.2

def varName : term → string
  | Var (implode x) _ => x
  | _ => []

theorem finite_string_bound {P : string → Prop} (hp : FINITE P) :
    ∃ k : Nat, ∀ s, P s → s.length < k := by
  induction hp with
  | empty => exact ⟨0, fun _ hs => False.elim hs⟩
  | insert e p _ ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨max k (e.length + 1), ?_⟩
    rintro s (rfl | hs)
    · omega
    · have := hk s hs
      omega

theorem genlist_length {α : Type} (f : Nat → α) (n : Nat) : (GENLIST f n).length = n := by
  have hs (a : α) (l : List α) : (SNOC a l).length = l.length + 1 := by
    induction l with
    | nil => rfl
    | cons b bs ih => simp [SNOC, ih]
  induction n with
  | zero => rfl
  | succ n ih => simp [GENLIST, hs, ih]

end Aux.PartC

namespace holSyntax
open HOL mlstring holSyntaxLib Aux.PartC

/- HOL4: Theorem VFREE_IN_FINITE:
   ∀t. FINITE {x | VFREE_IN x t} -/
theorem VFREE_IN_FINITE : ∀ (t : term), FINITE (fun x : term => VFREE_IN x t) := by
  intro t
  exact finite_of_cover (leaves t) _ (fun v => free_mem_leaves v t)

/- HOL4: Theorem VFREE_IN_FINITE_ALT:
   ∀t ty. FINITE {x | VFREE_IN (Var (implode x) ty) t}
   (`x : string`) -/
theorem VFREE_IN_FINITE_ALT :
    ∀ (t : term) (ty : type), FINITE (fun x : string => VFREE_IN (Var (implode x) ty) t) := by
  intro t ty
  apply finite_of_cover ((leaves t).map varName)
  intro s hs
  exact List.mem_map.mpr ⟨Var (implode s) ty, free_mem_leaves _ t hs, rfl⟩

/- HOL4: Theorem PRIMED_NAME_EXISTS:
   ∃n. ¬(VFREE_IN (Var (implode (APPEND x (GENLIST (K #"'") n))) ty) t)
   (`x : string`, `ty : type`, `t : term` are free) -/
theorem PRIMED_NAME_EXISTS (x : string) (ty : type) (t : term) :
    ∃ n : Nat, ¬ VFREE_IN (Var (implode (APPEND x (GENLIST (K (chr '\'')) n))) ty) t := by
  obtain ⟨k, hk⟩ := finite_string_bound (VFREE_IN_FINITE_ALT t ty)
  refine ⟨k, fun hv => ?_⟩
  have hlen := hk _ hv
  simp only [APPEND, List.length_append, genlist_length] at hlen
  omega

/- HOL4: Theorem LEAST_EXISTS[local]:
  (∃n:num. P n) ⇒ ∃k. P k ∧ ∀m. m < k ⇒ ¬(P m)
   (`P : num -> bool` is free) -/
theorem LEAST_EXISTS (P : Nat → Prop) :
    (∃ n : Nat, P n) → ∃ k, P k ∧ ∀ m, m < k → ¬ P m := by
  rintro ⟨n, hn⟩
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases he : ∃ m, m < n ∧ P m
    · obtain ⟨m, hm, hp⟩ := he
      exact ih m hm hp
    · exact ⟨n, hn, fun m hm hp => he ⟨m, hm, hp⟩⟩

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

/- HOL4: Theorem VARIANT_THM:
   ∀t x ty. ¬VFREE_IN (Var (VARIANT t x ty) ty) t -/
theorem VARIANT_THM : ∀ (t : term) (x : string) (ty : type), ¬ VFREE_IN (Var (VARIANT t x ty) ty) t := by
  intro t x ty
  let P (n : Nat) := ¬ VFREE_IN (Var (implode (APPEND x (GENLIST (K (chr '\'')) n))) ty) t
  have he : ∃ n, P n := PRIMED_NAME_EXISTS x ty t
  change P (LEAST P)
  rw [LEAST, if_pos he]
  exact (Classical.epsilon_spec (LEAST_EXISTS P he)).1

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

/- HOL4: Theorem SIZEOF_VSUBST:
   ∀t ilist. (∀s' s. MEM (s',s) ilist ⇒ ∃x ty. s' = Var x ty)
              ⇒ sizeof (VSUBST ilist t) = sizeof t -/
theorem SIZEOF_VSUBST :
    ∀ (t : term) (ilist : List (term × term)),
      (∀ s' s, MEM (s', s) ilist → ∃ x ty, s' = Var x ty) →
      sizeof (VSUBST ilist t) = sizeof t := by
  intro t
  induction t with
  | Var x ty =>
    intro ilist
    induction ilist with
    | nil => intro _; rfl
    | cons p ps ih =>
      obtain ⟨b, a⟩ := p
      intro hv
      simp only [VSUBST, REV_ASSOCD]
      split
      · obtain ⟨y, u, rfl⟩ := hv b a (List.mem_cons_self ..)
        rfl
      · exact ih (fun b' a' hp => hv b' a' (List.mem_cons_of_mem _ hp))
  | Const x ty => intro _ _; rfl
  | Comb s t hs ht =>
    intro ilist hv
    simp only [VSUBST, sizeof, hs ilist hv, ht ilist hv]
  | Abs v t _ ht =>
    intro ilist hv
    let filtered := FILTER (fun p : term × term => ¬ p.2 = v) ilist
    have subset (p : term × term) : p ∈ filtered → p ∈ ilist := by
      dsimp [filtered]
      clear hv
      induction ilist with
      | nil => exact id
      | cons q qs ih =>
        simp only [FILTER]
        split
        · simp only [List.mem_cons]
          exact Or.imp_right ih
        · exact fun hp => List.mem_cons_of_mem _ (ih hp)
    have hf (b a : term) (hp : (b, a) ∈ filtered) := hv b a (subset _ hp)
    simp only [VSUBST]
    split
    · simp only [sizeof]
      rw [ht]
      intro b a hp
      rcases List.mem_cons.mp hp with he | hm
      · cases he
        exact ⟨_, _, rfl⟩
      · exact hf b a hm
    · simp only [sizeof]
      rw [ht _ hf]

/- HOL4: Theorem sizeof_positive:
   ∀t. 0 < sizeof t -/
theorem sizeof_positive : ∀ (t : term), 0 < sizeof t := by
  intro t
  cases t <;> simp only [sizeof] <;> omega

end holSyntax

/-! Termination support for `INST_CORE` (not HOL4 constants): `VSUBST` with variables on the
    left of every pair keeps `sizeof` (the HOL4 theorem `SIZEOF_VSUBST`). -/
namespace Aux
open HOL holSyntaxLib holSyntax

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
    (∀ p, p ∈ ilist → ∃ x ty, p.1 = Var x ty) → holSyntax.sizeof (VSUBST ilist t) = holSyntax.sizeof t
  | Var x ty, ilist, H => by
    simp only [VSUBST]
    rcases REV_ASSOCD_cases (Var x ty) ilist (Var x ty) with ⟨p, hp, he⟩ | he
    · rw [he]; obtain ⟨x', ty', h'⟩ := H p hp; rw [h']; rfl
    · rw [he]
  | Const x ty, ilist, H => rfl
  | Comb s t, ilist, H => by
    simp only [VSUBST, holSyntax.sizeof, sizeof_VSUBST s ilist H, sizeof_VSUBST t ilist H]
  | Abs v t, ilist, H => by
    have H' : ∀ p, p ∈ FILTER (fun p => ¬ (p.2 = v)) ilist → ∃ x ty, p.1 = Var x ty :=
      fun p hp => H p (mem_FILTER_of _ hp)
    simp only [VSUBST]
    split
    · simp only [holSyntax.sizeof]
      rw [sizeof_VSUBST t _ ?_]
      intro p hp
      rcases List.mem_cons.1 hp with hp | hp
      · exact ⟨_, _, by rw [hp]⟩
      · exact H' p hp
    · simp only [holSyntax.sizeof]
      rw [sizeof_VSUBST t _ H']

end Aux

namespace holSyntax
open HOL mlstring holSyntaxLib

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
     ConstSpec witnesses proposition *)
  = ConstSpec ((mlstring # term) list) term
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
  | ConstSpec : List (mlstring × term) → term → update
  | TypeDefn : mlstring → term → mlstring → mlstring → update
  | NewType : mlstring → Nat → update
  | NewConst : mlstring → type → update
  | NewAxiom : term → update
  deriving Inhabited

export update (ConstSpec TypeDefn NewType NewConst NewAxiom)

/- HOL4: Definition types_of_upd_def[simp]:
  (types_of_upd (ConstSpec _ _) = []) ∧
  (types_of_upd (TypeDefn name pred _ _) = [(name,LENGTH (tvars pred))]) ∧
  (types_of_upd (NewType name arity) = [(name,arity)]) ∧
  (types_of_upd (NewConst _ _) = []) ∧
  (types_of_upd (NewAxiom _) = []) -/
def types_of_upd : update → List (mlstring × Nat)
  | ConstSpec _ _ => []
  | TypeDefn name pred _ _ => [(name, LENGTH (tvars pred))]
  | NewType name arity => [(name, arity)]
  | NewConst _ _ => []
  | NewAxiom _ => []

/- HOL4: Definition consts_of_upd_def[simp]:
  (consts_of_upd (ConstSpec eqs prop) = MAP (λ(s,t). (s, typeof t)) eqs) ∧
  (consts_of_upd (TypeDefn name pred abs rep) =
     let rep_type = domain (typeof pred) in
     let abs_type = Tyapp name (MAP Tyvar (MAP implode (STRING_SORT (MAP explode (tvars pred))))) in
       [(abs, Fun rep_type abs_type);
        (rep, Fun abs_type rep_type)]) ∧
  (consts_of_upd (NewType _ _) = []) ∧
  (consts_of_upd (NewConst name type) = [(name,type)]) ∧
  (consts_of_upd (NewAxiom _) = []) -/
def consts_of_upd : update → List (mlstring × type)
  | ConstSpec eqs _ => MAP (fun p => (p.1, typeof p.2)) eqs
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
/- HOL4: Overload sigof = ``λctxt:update list. (tysof ctxt, tmsof ctxt)`` (on a context) -/
abbrev ctxt_sigof (ctxt : List update) : sig := (ctxt_tysof ctxt, ctxt_tmsof ctxt)

/- HOL4: Definition axexts_of_upd_def[simp]:
  axexts_of_upd (NewAxiom prop) = [prop] ∧
  axexts_of_upd _ = [] -/
def axexts_of_upd : update → List term
  | NewAxiom prop => [prop]
  | _ => []

/- HOL4: Definition conexts_of_upd_def:
  (conexts_of_upd (ConstSpec eqs prop) =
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
  | ConstSpec eqs prop =>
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

/- HOL4: Inductive updates:   (infix updates; `upd updates ctxt` is `updates upd ctxt`)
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
   (∀s. MEM s (MAP FST eqs) ⇒ s ∉ (FDOM (tmsof ctxt))) ∧
   ALL_DISTINCT (MAP FST eqs)
   ⇒ (ConstSpec eqs prop) updates ctxt) ∧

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
  | new_specification {ctxt : List update} {eqs : List (mlstring × term)} {prop : term} :
      proves (thyof ctxt, MAP (fun p => equation (Var p.1 (typeof p.2)) p.2) eqs) prop →
      EVERY (fun t => CLOSED t ∧ (∀ v, MEM v (tvars t) → MEM v (tyvars (typeof t)))) (MAP Prod.snd eqs) →
      (∀ x ty, VFREE_IN (Var x ty) prop → MEM (x, ty) (MAP (fun p => (p.1, typeof p.2)) eqs)) →
      (∀ s, MEM s (MAP Prod.fst eqs) → s ∉ FDOM (ctxt_tmsof ctxt)) →
      ALL_DISTINCT (MAP Prod.fst eqs) →
      updates (ConstSpec eqs prop) ctxt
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

/- HOL4: Definition init_ctxt_def:
  init_ctxt = [NewConst «=» (Fun (Tyvar «A») (Fun (Tyvar «A») Bool))
              ;NewType «bool» 0
              ;NewType «fun» 2] -/
def init_ctxt : List update :=
  [NewConst (mlit "=") (Fun (Tyvar (mlit "A")) (Fun (Tyvar (mlit "A")) Bool)),
   NewType (mlit "bool") 0,
   NewType (mlit "fun") 2]

end holSyntax

end
