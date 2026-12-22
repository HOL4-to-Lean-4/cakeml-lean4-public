/-
  Translation of CakeML `semantics/typeSystemScript.sml` (milestone 1).
  Everything of HOL4 theory `typeSystem` is in namespace `typeSystem`; constructors exported.
  Ancestors: ast namespace semanticPrimitives.
  Notes:
  * The constructor `Empty` of `tenv_val_exp` clashes with Lean's type `Empty`; write `.Empty`
    or `tenv_val_exp.Empty`.
  * The HOL4 type `t` is `typeSystem.t`; term variables named `t` in HOL4 are renamed here.
  * HOL4 `Inductive` rules have no names; the Lean constructors get descriptive names
    (listed in CONVENTIONS.md), in HOL4 rule order.
  * Rules of the form `(∀((p,e) :: set pes). ∃bindings. A ∧ B ∧ type_e …)` cannot be written
    literally in a Lean inductive (a recursive occurrence under ∃/∧ that mentions a bound
    variable is not a valid nested occurrence). They are written with the choice of
    `bindings` as a function `bs` of the pair, and the conjuncts as separate `∀` hypotheses.
    This is logically equivalent (axiom of choice), so the relation is the same.
  * In all rules the HOL4 hypothesis `A ∧ B ∧ … ⇒ concl` is curried to `A → B → … → concl`
    (Lean does not accept a recursive occurrence inside `∧`), and `T ⇒ concl` is just `concl`.
-/
import CakeML.Semantics.Ast
import CakeML.Semantics.Namespace
import CakeML.Semantics.SemanticPrimitives
open Classical
set_option linter.unusedVariables false

noncomputable section

namespace typeSystem
open HOL ast «namespace» semanticPrimitives mlstring

/- HOL4: Type type_ident = “:num” -/
abbrev type_ident : Type := Nat

/- HOL4: Datatype:
 t =
    Tvar tvarN
  | Tvar_db num
  | Tapp (t list) type_ident -/
inductive t where
  | Tvar : tvarN → t
  | Tvar_db : Nat → t
  | Tapp : List t → type_ident → t

export t (Tvar Tvar_db Tapp)

instance : Inhabited t := ⟨Tvar_db 0⟩

/- HOL4: Definition Tarray_num_def: ((Tarray_num:num) : type_ident= (( 0 : num))) -/
def Tarray_num : type_ident := 0
/- HOL4: Definition Tbool_num_def: ((Tbool_num:num) : type_ident= (( 1 : num))) -/
def Tbool_num : type_ident := 1
/- HOL4: Definition Tchar_num_def: ((Tchar_num:num) : type_ident= (( 2 : num))) -/
def Tchar_num : type_ident := 2
/- HOL4: Definition Texn_num_def: ((Texn_num:num) : type_ident= (( 3 : num))) -/
def Texn_num : type_ident := 3
/- HOL4: Definition Tfn_num_def: ((Tfn_num:num) : type_ident= (( 4 : num))) -/
def Tfn_num : type_ident := 4
/- HOL4: Definition Tint_num_def: ((Tint_num:num) : type_ident= (( 5 : num))) -/
def Tint_num : type_ident := 5
/- HOL4: Definition Tlist_num_def: ((Tlist_num:num) : type_ident= (( 6 : num))) -/
def Tlist_num : type_ident := 6
/- HOL4: Definition Tref_num_def: ((Tref_num:num) : type_ident= (( 7 : num))) -/
def Tref_num : type_ident := 7
/- HOL4: Definition Tstring_num_def: ((Tstring_num:num) : type_ident= (( 8 : num))) -/
def Tstring_num : type_ident := 8
/- HOL4: Definition Ttup_num_def: ((Ttup_num:num) : type_ident= (( 9 : num))) -/
def Ttup_num : type_ident := 9
/- HOL4: Definition Tvector_num_def: ((Tvector_num:num) : type_ident= (( 10 : num))) -/
def Tvector_num : type_ident := 10
/- HOL4: Definition Tword64_num_def: ((Tword64_num:num) : type_ident= (( 11 : num))) -/
def Tword64_num : type_ident := 11
/- HOL4: Definition Tword8_num_def: ((Tword8_num:num) : type_ident= (( 12 : num))) -/
def Tword8_num : type_ident := 12
/- HOL4: Definition Tword8array_num_def: ((Tword8array_num:num) : type_ident= (( 13 : num))) -/
def Tword8array_num : type_ident := 13
/- HOL4: Definition Tdouble_num_def: ((Tdouble_num:num) : type_ident= (( 14 : num))) -/
def Tdouble_num : type_ident := 14

/- HOL4: Definition prim_type_nums_def:
 prim_type_nums: num list =
 [Tarray_num; Tchar_num; Texn_num; Tfn_num; Tint_num; Tref_num; Tstring_num;
  Ttup_num; Tvector_num; Tword64_num; Tword8_num; Tword8array_num; Tdouble_num;
 ] -/
def prim_type_nums : List Nat :=
  [Tarray_num, Tchar_num, Texn_num, Tfn_num, Tint_num, Tref_num, Tstring_num,
   Ttup_num, Tvector_num, Tword64_num, Tword8_num, Tword8array_num, Tdouble_num]

/- HOL4: Definition Tarray_def: ((Tarray:t -> t) t=  (Tapp [t] Tarray_num)) -/
def Tarray (x : t) : t := Tapp [x] Tarray_num
/- HOL4: Definition Tbool_def: ((Tbool:t)=  (Tapp [] Tbool_num)) -/
def Tbool : t := Tapp [] Tbool_num
/- HOL4: Definition Tchar_def: ((Tchar:t)=  (Tapp [] Tchar_num)) -/
def Tchar : t := Tapp [] Tchar_num
/- HOL4: Definition Texn_def: ((Texn:t)=  (Tapp [] Texn_num)) -/
def Texn : t := Tapp [] Texn_num
/- HOL4: Definition Tfn_def: ((Tfn:t -> t -> t) t1 t2=  (Tapp [t1;t2] Tfn_num)) -/
def Tfn (t1 t2 : t) : t := Tapp [t1, t2] Tfn_num
/- HOL4: Definition Tint_def: ((Tint:t)=  (Tapp [] Tint_num)) -/
def Tint : t := Tapp [] Tint_num
/- HOL4: Definition Tlist_def: ((Tlist:t -> t) t=  (Tapp [t] Tlist_num)) -/
def Tlist (x : t) : t := Tapp [x] Tlist_num
/- HOL4: Definition Tref_def: ((Tref:t -> t) t=  (Tapp [t] Tref_num)) -/
def Tref (x : t) : t := Tapp [x] Tref_num
/- HOL4: Definition Tstring_def: ((Tstring:t)=  (Tapp [] Tstring_num)) -/
def Tstring : t := Tapp [] Tstring_num
/- HOL4: Definition Ttup_def: ((Ttup:(t)list -> t) ts=  (Tapp ts Ttup_num)) -/
def Ttup (ts : List t) : t := Tapp ts Ttup_num
/- HOL4: Definition Tvector_def: ((Tvector:t -> t) t=  (Tapp [t] Tvector_num)) -/
def Tvector (x : t) : t := Tapp [x] Tvector_num
/- HOL4: Definition Tword64_def: ((Tword64:t)=  (Tapp [] Tword64_num)) -/
def Tword64 : t := Tapp [] Tword64_num
/- HOL4: Definition Tword8_def: ((Tword8:t)=  (Tapp [] Tword8_num)) -/
def Tword8 : t := Tapp [] Tword8_num
/- HOL4: Definition Tword8array_def: ((Tword8array:t)=  (Tapp [] Tword8array_num)) -/
def Tword8array : t := Tapp [] Tword8array_num
/- HOL4: Definition Tdouble_def: ((Tdouble:t)=  (Tapp [] Tdouble_num)) -/
def Tdouble : t := Tapp [] Tdouble_num

/- HOL4: Definition check_freevars_def:
((check_freevars:num ->(mlstring)list -> t -> bool) dbmax tvs (Tvar tv)=
   (MEM tv tvs))
/\
((check_freevars:num ->(mlstring)list -> t -> bool) dbmax tvs (Tapp ts tn)=
   (EVERY (check_freevars dbmax tvs) ts))
/\
((check_freevars:num ->(mlstring)list -> t -> bool) dbmax tvs (Tvar_db n)=  (n < dbmax)) -/
def check_freevars (dbmax : Nat) (tvs : List mlstring) : t → Prop
  | Tvar tv => MEM tv tvs
  | Tapp ts _ => EVERY (check_freevars dbmax tvs) ts
  | Tvar_db n => n < dbmax
decreasing_by hol_decr

/- HOL4: Definition check_freevars_ast_def:
((check_freevars_ast:(mlstring)list -> ast_t -> bool) tvs (Atvar tv)=
   (MEM tv tvs))
/\
((check_freevars_ast:(mlstring)list -> ast_t -> bool) tvs (Attup ts)=
   (EVERY (check_freevars_ast tvs) ts))
/\
((check_freevars_ast:(mlstring)list -> ast_t -> bool) tvs (Atfun t1 t2)=
   (check_freevars_ast tvs t1 /\ check_freevars_ast tvs t2))
/\
((check_freevars_ast:(mlstring)list -> ast_t -> bool) tvs (Atapp ts tn)=
   (EVERY (check_freevars_ast tvs) ts)) -/
def check_freevars_ast (tvs : List mlstring) : ast_t → Prop
  | Atvar tv => MEM tv tvs
  | Attup ts => EVERY (check_freevars_ast tvs) ts
  | Atfun t1 t2 => check_freevars_ast tvs t1 ∧ check_freevars_ast tvs t2
  | Atapp ts _ => EVERY (check_freevars_ast tvs) ts
decreasing_by all_goals hol_decr

/- HOL4: Definition type_subst_def:
((type_subst:((mlstring),(t))fmap -> t -> t) s (Tvar tv)=
   ((case FLOOKUP s tv of
      NONE => Tvar tv
    | SOME(t) => t
  )))
/\
((type_subst:((mlstring),(t))fmap -> t -> t) s (Tapp ts tn)=
   (Tapp (MAP (type_subst s) ts) tn))
/\
((type_subst:((mlstring),(t))fmap -> t -> t) s (Tvar_db n)=  (Tvar_db n)) -/
def type_subst (s : fmap mlstring t) : t → t
  | Tvar tv =>
    match FLOOKUP s tv with
    | none => Tvar tv
    | some x => x
  | Tapp ts tn => Tapp (MAP (type_subst s) ts) tn
  | Tvar_db n => Tvar_db n
decreasing_by hol_decr

/- HOL4: Definition deBruijn_inc_def:
((deBruijn_inc:num -> num -> t -> t) skip n (Tvar tv)=  (Tvar tv))
/\
((deBruijn_inc:num -> num -> t -> t) skip n (Tvar_db m)=
   (if m < skip then
    Tvar_db m
  else
    Tvar_db (m + n)))
/\
((deBruijn_inc:num -> num -> t -> t) skip n (Tapp ts tn)=  (Tapp (MAP (deBruijn_inc skip n) ts) tn)) -/
def deBruijn_inc (skip n : Nat) : t → t
  | Tvar tv => Tvar tv
  | Tvar_db m => if m < skip then Tvar_db m else Tvar_db (m + n)
  | Tapp ts tn => Tapp (MAP (deBruijn_inc skip n) ts) tn
decreasing_by hol_decr

/- HOL4: Definition deBruijn_subst_def:
((deBruijn_subst:num ->(t)list -> t -> t) skip ts (Tvar tv)=  (Tvar tv))
/\
((deBruijn_subst:num ->(t)list -> t -> t) skip ts (Tvar_db n)=
   (if ~ (n < skip) /\ (n < (LENGTH ts + skip)) then
    EL (n - skip) ts
  else if ~ (n < skip) then
    Tvar_db (n - LENGTH ts)
  else
    Tvar_db n))
/\
((deBruijn_subst:num ->(t)list -> t -> t) skip ts (Tapp ts' tn)=
   (Tapp (MAP (deBruijn_subst skip ts) ts') tn)) -/
def deBruijn_subst (skip : Nat) (ts : List t) : t → t
  | Tvar tv => Tvar tv
  | Tvar_db n =>
    if ¬ (n < skip) ∧ n < LENGTH ts + skip then EL (n - skip) ts
    else if ¬ (n < skip) then Tvar_db (n - LENGTH ts)
    else Tvar_db n
  | Tapp ts' tn => Tapp (MAP (deBruijn_subst skip ts) ts') tn
decreasing_by hol_decr

/- HOL4: Datatype:
 tenv_val_exp =
    Empty
  | Bind_tvar num tenv_val_exp
  | Bind_name varN num t tenv_val_exp -/
inductive tenv_val_exp where
  | Empty : tenv_val_exp
  | Bind_tvar : Nat → tenv_val_exp → tenv_val_exp
  | Bind_name : varN → Nat → t → tenv_val_exp → tenv_val_exp
  deriving Inhabited

export tenv_val_exp (Empty Bind_tvar Bind_name)

/- HOL4: Definition bind_tvar_def:
 ((bind_tvar:num -> tenv_val_exp -> tenv_val_exp) tvs tenvE=  (if tvs =( 0 : num) then tenvE else Bind_tvar tvs tenvE)) -/
def bind_tvar (tvs : Nat) (tenvE : tenv_val_exp) : tenv_val_exp :=
  if tvs = 0 then tenvE else Bind_tvar tvs tenvE

/- HOL4: Definition opt_bind_name_def:
 ((opt_bind_name:(mlstring)option -> num -> t -> tenv_val_exp -> tenv_val_exp) n tvs t tenvE=
   ((case n of
      NONE => tenvE
    | SOME n' => Bind_name n' tvs t tenvE
  ))) -/
def opt_bind_name (n : Option mlstring) (tvs : Nat) (ty : t) (tenvE : tenv_val_exp) : tenv_val_exp :=
  match n with
  | none => tenvE
  | some n' => Bind_name n' tvs ty tenvE

/- HOL4: Definition tveLookup_def:
((tveLookup:mlstring -> num -> tenv_val_exp ->(num#t)option) n inc Empty=  NONE)
/\
((tveLookup:mlstring -> num -> tenv_val_exp ->(num#t)option) n inc (Bind_tvar tvs tenvE)=  (tveLookup n (inc + tvs) tenvE))
/\
((tveLookup:mlstring -> num -> tenv_val_exp ->(num#t)option) n inc (Bind_name n' tvs t tenvE)=
   (if n' = n then
    SOME (tvs, deBruijn_inc tvs inc t)
  else
    tveLookup n inc tenvE)) -/
def tveLookup (n : mlstring) : Nat → tenv_val_exp → Option (Nat × t)
  | _, .Empty => none
  | inc, Bind_tvar tvs tenvE => tveLookup n (inc + tvs) tenvE
  | inc, Bind_name n' tvs ty tenvE =>
    if n' = n then some (tvs, deBruijn_inc tvs inc ty) else tveLookup n inc tenvE

/- HOL4: Type tenv_abbrev = ``: (modN, typeN, ( tvarN list # t)) namespace`` -/
abbrev tenv_abbrev : Type := «namespace» modN typeN (List tvarN × t)
/- HOL4: Type tenv_ctor = ``: (modN, conN, ( tvarN list # t list # type_ident)) namespace`` -/
abbrev tenv_ctor : Type := «namespace» modN conN (List tvarN × List t × type_ident)
/- HOL4: Type tenv_val = ``: (modN, varN, (num # t)) namespace`` -/
abbrev tenv_val : Type := «namespace» modN varN (Nat × t)

/- HOL4: Datatype:
 type_env =
  <| v : tenv_val
   ; c : tenv_ctor
   ; t : tenv_abbrev
   |> -/
structure type_env where
  v : tenv_val
  c : tenv_ctor
  t : tenv_abbrev

instance : Inhabited type_env := ⟨⟨nsEmpty, nsEmpty, nsEmpty⟩⟩

/- HOL4: Definition extend_dec_tenv_def:
 ((extend_dec_tenv:type_env -> type_env -> type_env) tenv' tenv=
   (<| v := (nsAppend tenv'.v tenv.v);
     c := (nsAppend tenv'.c tenv.c);
     t := (nsAppend tenv'.t tenv.t) |>)) -/
def extend_dec_tenv (tenv' tenv : type_env) : type_env :=
  { v := nsAppend tenv'.v tenv.v, c := nsAppend tenv'.c tenv.c, t := nsAppend tenv'.t tenv.t }

/- HOL4: Definition lookup_varE_def:
 ((lookup_varE:((mlstring),(mlstring))id -> tenv_val_exp ->(num#t)option) id tenvE=
   ((case id of
    Short x => tveLookup x(( 0 : num)) tenvE
  | _ => NONE
  ))) -/
def lookup_varE (i : id mlstring mlstring) (tenvE : tenv_val_exp) : Option (Nat × t) :=
  match i with
  | Short x => tveLookup x 0 tenvE
  | _ => none

/- HOL4: Definition lookup_var_def:
 ((lookup_var:((modN),(varN))id -> tenv_val_exp -> type_env ->(num#t)option) id tenvE tenv=
   ((case lookup_varE id tenvE of
    SOME x => SOME x
  | NONE => nsLookup tenv.v id
  ))) -/
def lookup_var (i : id modN varN) (tenvE : tenv_val_exp) (tenv : type_env) : Option (Nat × t) :=
  match lookup_varE i tenvE with
  | some x => some x
  | none => nsLookup tenv.v i

/- HOL4: Definition open_tenv_def:
  open_tenv path (tenv:type_env) =
    case nsOpen path tenv.v of
    | NONE => NONE
    | SOME env_v =>
      case nsOpen path tenv.c of
      | NONE => NONE
      | SOME env_c =>
        case nsOpen path tenv.t of
        | NONE => NONE
        | SOME env_t => SOME <|v := env_v; c := env_c; t := env_t|> -/
def open_tenv (path : List mlstring) (tenv : type_env) : Option type_env :=
  match nsOpen path tenv.v with
  | none => none
  | some env_v =>
    match nsOpen path tenv.c with
    | none => none
    | some env_c =>
      match nsOpen path tenv.t with
      | none => none
      | some env_t => some { v := env_v, c := env_c, t := env_t }

/- HOL4: Theorem open_tenv_success_components:
  open_tenv path tenv = SOME opened ⇒
  nsOpen path tenv.v = SOME opened.v ∧
  nsOpen path tenv.c = SOME opened.c ∧
  nsOpen path tenv.t = SOME opened.t -/
theorem open_tenv_success_components (path : List mlstring) (tenv opened : type_env) :
    open_tenv path tenv = some opened →
    nsOpen path tenv.v = some opened.v ∧
    nsOpen path tenv.c = some opened.c ∧
    nsOpen path tenv.t = some opened.t := by
  intro h
  unfold open_tenv at h
  cases h1 : nsOpen path tenv.v with
  | none => rw [h1] at h; cases h
  | some ev =>
    rw [h1] at h
    cases h2 : nsOpen path tenv.c with
    | none => rw [h2] at h; cases h
    | some ec =>
      rw [h2] at h
      cases h3 : nsOpen path tenv.t with
      | none => rw [h3] at h; cases h
      | some et =>
        rw [h3] at h
        simp only [Option.some.injEq] at h
        subst h
        exact ⟨rfl, rfl, rfl⟩

/- HOL4: Definition num_tvs_def:
((num_tvs:tenv_val_exp -> num) Empty= (( 0 : num)))
/\
((num_tvs:tenv_val_exp -> num) (Bind_tvar tvs tenvE)=  (tvs + num_tvs tenvE))
/\
((num_tvs:tenv_val_exp -> num) (Bind_name n tvs t tenvE)=  (num_tvs tenvE)) -/
def num_tvs : tenv_val_exp → Nat
  | .Empty => 0
  | Bind_tvar tvs tenvE => tvs + num_tvs tenvE
  | Bind_name _ _ _ tenvE => num_tvs tenvE

/- HOL4: Definition tveMask_def:
  tveMask hidden Empty = Empty ∧
  tveMask hidden (Bind_tvar tvs tenvE) =
    Bind_tvar tvs (tveMask hidden tenvE) ∧
  tveMask hidden (Bind_name n tvs t tenvE) =
    if hidden n then tveMask hidden tenvE
    else Bind_name n tvs t (tveMask hidden tenvE) -/
def tveMask (hidden : varN → Prop) : tenv_val_exp → tenv_val_exp
  | .Empty => .Empty
  | Bind_tvar tvs tenvE => Bind_tvar tvs (tveMask hidden tenvE)
  | Bind_name n tvs ty tenvE =>
    if hidden n then tveMask hidden tenvE else Bind_name n tvs ty (tveMask hidden tenvE)

/- HOL4: Theorem tveLookup_tveMask:
  ∀tenvE n inc.
    tveLookup n inc (tveMask hidden tenvE) =
      if hidden n then NONE else tveLookup n inc tenvE -/
theorem tveLookup_tveMask (hidden : varN → Prop) :
    ∀ (tenvE : tenv_val_exp) (n : mlstring) (inc : Nat),
      tveLookup n inc (tveMask hidden tenvE) =
        if hidden n then none else tveLookup n inc tenvE := by
  intro tenvE
  induction tenvE with
  | Empty => intro n inc; simp [tveMask, tveLookup]
  | Bind_tvar tvs e ih => intro n inc; simp only [tveMask, tveLookup]; exact ih n (inc + tvs)
  | Bind_name n' tvs ty e ih =>
    intro n inc
    by_cases hh : hidden n'
    · simp only [tveMask, hh, if_true, ih n inc, tveLookup]
      by_cases hn : n' = n
      · subst hn; simp [hh]
      · simp [hn]
    · simp only [tveMask, hh, if_false, tveLookup, ih n inc]
      by_cases hn : n' = n
      · subst hn; simp [hh]
      · simp [hn]

/- HOL4: Theorem num_tvs_tveMask:
  ∀tenvE. num_tvs (tveMask hidden tenvE) = num_tvs tenvE -/
theorem num_tvs_tveMask (hidden : varN → Prop) :
    ∀ (tenvE : tenv_val_exp), num_tvs (tveMask hidden tenvE) = num_tvs tenvE := by
  intro tenvE
  induction tenvE with
  | Empty => simp [tveMask, num_tvs]
  | Bind_tvar tvs e ih => simp [tveMask, num_tvs, ih]
  | Bind_name n' tvs ty e ih =>
    by_cases hh : hidden n' <;> simp [tveMask, num_tvs, hh, ih]

/- HOL4: Theorem tveMask_bind_tvar:
  tveMask hidden (bind_tvar tvs tenvE) =
    bind_tvar tvs (tveMask hidden tenvE) -/
theorem tveMask_bind_tvar (hidden : varN → Prop) (tvs : Nat) (tenvE : tenv_val_exp) :
    tveMask hidden (bind_tvar tvs tenvE) = bind_tvar tvs (tveMask hidden tenvE) := by
  by_cases h : tvs = 0 <;> simp [bind_tvar, h, tveMask]

/- HOL4: Definition bind_var_list_def:
((bind_var_list:num ->(mlstring#t)list -> tenv_val_exp -> tenv_val_exp) tvs [] tenvE=  tenvE)
/\
((bind_var_list:num ->(mlstring#t)list -> tenv_val_exp -> tenv_val_exp) tvs ((n,t)::binds) tenvE=
 (Bind_name n tvs t (bind_var_list tvs binds tenvE))) -/
def bind_var_list (tvs : Nat) : List (mlstring × t) → tenv_val_exp → tenv_val_exp
  | [], tenvE => tenvE
  | (n, ty) :: binds, tenvE => Bind_name n tvs ty (bind_var_list tvs binds tenvE)

/- HOL4: Definition t_of_def[simp]:
  t_of BoolT       = Tbool   ∧
  t_of IntT        = Tint    ∧
  t_of CharT       = Tchar   ∧
  t_of StrT        = Tstring ∧
  t_of (WordT W8)  = Tword8  ∧
  t_of (WordT W64) = Tword64 ∧
  t_of Float64T    = Tdouble -/
def t_of : prim_type → t
  | BoolT => Tbool
  | IntT => Tint
  | CharT => Tchar
  | StrT => Tstring
  | WordT W8 => Tword8
  | WordT W64 => Tword64
  | Float64T => Tdouble

/- HOL4: Definition supported_test_def[simp]:
  supported_test Equal       ty = T ∧
  supported_test (Compare _) ty = MEM ty [IntT; CharT; WordT W8; Float64T; StrT] ∧
  supported_test _           ty = (ty = StrT) -/
def supported_test : test → prim_type → Prop
  | .Equal, _ => True
  | Compare _, ty => MEM ty [IntT, CharT, WordT W8, Float64T, StrT]
  | _, ty => ty = StrT

/- HOL4: Definition supported_arith_def[simp]:
  (supported_arith a IntT =
     if MEM a [Add; Sub; Mul; Div TowardsZero; Div RoundDown;
               Mod TowardsZero; Mod RoundDown] then SOME (2:num) else NONE) ∧
  (supported_arith a Float64T =
     if MEM a [Absolute; Neg; Sqrt] then SOME 1 else
     if MEM a [Add; Sub; Mul; Div TowardsZero; Div RoundDown] then SOME 2 else
     if MEM a [FMA] then SOME 3 else NONE) ∧
  (supported_arith a (WordT _) =
     if MEM a [Add; Sub; And; Or; Xor;
               Shift Lsl; Shift Lsr; Shift Asr; Shift Ror]
     then SOME 2 else NONE) ∧
  (supported_arith a BoolT =
     if MEM a [Not] then SOME 1 else NONE) ∧
  (supported_arith a (ty:prim_type) = NONE) -/
def supported_arith : arith → prim_type → Option Nat
  | a, IntT =>
    if MEM a [arith.Add, arith.Sub, arith.Mul, arith.Div TowardsZero, arith.Div RoundDown,
              arith.Mod TowardsZero, arith.Mod RoundDown] then some 2 else none
  | a, Float64T =>
    if MEM a [arith.Absolute, arith.Neg, arith.Sqrt] then some 1
    else if MEM a [arith.Add, arith.Sub, arith.Mul, arith.Div TowardsZero, arith.Div RoundDown] then some 2
    else if MEM a [arith.FMA] then some 3 else none
  | a, WordT _ =>
    if MEM a [arith.Add, arith.Sub, arith.And, arith.Or, arith.Xor,
              arith.Shift Lsl, arith.Shift Lsr, arith.Shift Asr, arith.Shift Ror]
    then some 2 else none
  | a, BoolT => if MEM a [arith.Not] then some 1 else none
  | _, _ => none

/- HOL4: Definition supported_conversion_def[simp]:
  (supported_conversion (WordT W8) IntT = T) ∧
  (supported_conversion (WordT W64) IntT = T) ∧
  (supported_conversion IntT (WordT W8) = T) ∧
  (supported_conversion IntT (WordT W64) = T) ∧
  (supported_conversion CharT IntT = T) ∧
  (supported_conversion IntT CharT = T) ∧
  (supported_conversion CharT (WordT W8) = T) ∧
  (supported_conversion (WordT W8) CharT = T) ∧
  (supported_conversion Float64T (WordT W64) = T) ∧
  (supported_conversion (WordT W64) Float64T = T) ∧
  (supported_conversion (from_ty:prim_type) (to_ty:prim_type) = F)
  (comments of the HOL4 source omitted) -/
def supported_conversion : prim_type → prim_type → Prop
  | WordT W8, IntT => True
  | WordT W64, IntT => True
  | IntT, WordT W8 => True
  | IntT, WordT W64 => True
  | CharT, IntT => True
  | IntT, CharT => True
  | CharT, WordT W8 => True
  | WordT W8, CharT => True
  | Float64T, WordT W64 => True
  | WordT W64, Float64T => True
  | _, _ => False

/- HOL4: Definition type_op_def:
 (type_op:op -> t list -> t -> bool) op ts t=
   case (op,ts) of
      (Opapp, [t1; t2]) => t1 = Tfn t2 t
    | (Equality, [t1; t2]) => (t1 = t2) /\ (t = Tbool)
    | (PolyCompare, [t1; t2]) => (t1 = t2) /\ (t = Tint)
    | (PtrEq, [t1; t2]) => (t1 = t2) /\ (t = Tbool)
    | (Arith a ty, ts) => EVERY (λarg. arg = t_of ty) ts /\ (t = t_of ty) /\
                          supported_arith a ty = SOME (LENGTH ts)
    | (FromTo ty1 ty2, [t1]) => (t1 = t_of ty1) /\ (t = t_of ty2) /\
                                supported_conversion ty1 ty2
    | (Test test ty, [t1; t2]) => (t1 = t2) /\ (t = Tbool) /\ (t1 = t_of ty) /\
                                  supported_test test ty
    | (Opassign, [t1; t2]) => (t1 = Tref t2) /\ (t = Ttup [])
    | (Opref, [t1]) => t = Tref t1
    | (Opderef, [t1]) => t1 = Tref t
    | (Aw8alloc, [t1; t2]) => (t1 = Tint) /\ (t2 = Tword8) /\ (t = Tword8array)
    | (Aw8sub, [t1; t2]) => (t1 = Tword8array) /\ (t2 = Tint) /\ (t = Tword8)
    | (Aw8ScanEq, [t1; t2; t3; t4]) =>
        (t1 = Tint) /\ (t2 = Tint) /\ (t3 = Tword8) /\ (t4 = Tword8array) /\ (t = Tint)
    | (Aw8ScanNeq, [t1; t2; t3; t4]) =>
        (t1 = Tint) /\ (t2 = Tint) /\ (t3 = Tword8) /\ (t4 = Tword8array) /\ (t = Tint)
    | (Aw8length, [t1]) => (t1 = Tword8array) /\ (t = Tint)
    | (Aw8update, [t1; t2; t3]) => (t1 = Tword8array) /\ (t2 = Tint) /\ (t3 = Tword8) /\ (t = Ttup [])
    | (Aw8subBit, [t1; t2]) => (t1 = Tword8array) /\ (t2 = Tint) /\ (t = Tbool)
    | (Aw8updateBit, [t1; t2; t3]) => (t1 = Tword8array) /\ (t2 = Tint) /\ (t3 = Tbool) /\ (t = Ttup [])
    | (CopyStrStr, [t1; t2; t3]) => (t1 = Tstring) /\ (t2 = Tint) /\ (t3 = Tint) /\ (t = Tstring)
    | (CopyStrAw8, [t1; t2; t3; t4; t5]) =>
      (t1 = Tstring) /\ (t2 = Tint) /\ (t3 = Tint) /\ (t4 = Tword8array) /\ (t5 = Tint) /\ (t = Ttup [])
    | (CopyAw8Str, [t1; t2; t3]) => (t1 = Tword8array) /\ (t2 = Tint) /\ (t3 = Tint) /\ (t = Tstring)
    | (CopyAw8Aw8, [t1; t2; t3; t4; t5]) =>
      (t1 = Tword8array) /\ (t2 = Tint) /\ (t3 = Tint) /\ (t4 = Tword8array) /\ (t5 = Tint) /\ (t = Ttup [])
    | (CopyVecVec, [t1; t2; t3]) =>
      (∃a. t1 = Tvector a ∧ t = Tvector a) ∧ (t2 = Tint) ∧ (t3 = Tint)
    | (CopyVecArr, [t1; t2; t3; t4; t5]) =>
      (∃a. t1 = Tvector a ∧ t4 = Tarray a) ∧
      (t2 = Tint) ∧ (t3 = Tint) ∧ (t5 = Tint) ∧ (t = Ttup [])
    | (CopyArrVec, [t1; t2; t3]) =>
      (∃a. t1 = Tarray a ∧ t = Tvector a) ∧ (t2 = Tint) ∧ (t3 = Tint)
    | (CopyArrArr, [t1; t2; t3; t4; t5]) =>
      (∃a. t1 = Tarray a ∧ t4 = Tarray a) ∧
      (t2 = Tint) ∧ (t3 = Tint) ∧ (t5 = Tint) ∧ (t = Ttup [])
    | (Implode, [t1]) => (t1 = Tlist Tchar) /\ (t = Tstring)
    | (Explode, [t1]) => (t1 = Tstring) /\ (t = Tlist Tchar)
    | (Strsub, [t1; t2]) => (t1 = Tstring) /\ (t2 = Tint) /\ (t = Tchar)
    | (StrScanEq, [t1; t2; t3; t4]) =>
        (t1 = Tint) /\ (t2 = Tint) /\ (t3 = Tchar) /\ (t4 = Tstring) /\ (t = Tint)
    | (StrScanNeq, [t1; t2; t3; t4]) =>
        (t1 = Tint) /\ (t2 = Tint) /\ (t3 = Tchar) /\ (t4 = Tstring) /\ (t = Tint)
    | (Strlen, [t1]) => (t1 = Tstring) /\ (t = Tint)
    | (Strcat, [t1]) => (t1 = Tlist Tstring) /\ (t = Tstring)
    | (VfromList, [Tapp [t1] ctor]) => (ctor = Tlist_num) /\ (t = Tvector t1)
    | (Vsub, [t1; t2]) => (t2 = Tint) /\ (Tvector t = t1)
    | (Vlength, [Tapp [t1] ctor]) => (ctor = Tvector_num) /\ (t = Tint)
    | (Aalloc, [t1; t2]) => (t1 = Tint) /\ (t = Tarray t2)
    | (AallocEmpty, [t1]) => (t1 = Ttup []) /\ (? t2. t = Tarray t2)
    | (Asub, [t1; t2]) => (t2 = Tint) /\ (Tarray t = t1)
    | (Alength, [Tapp [t1] ctor]) => (ctor = Tarray_num) /\ (t = Tint)
    | (Aupdate, [t1; t2; t3]) => (t1 = Tarray t3) /\ (t2 = Tint) /\ (t = Ttup [])
    | (ConfigGC, [t1;t2]) => (t1 = Tint) /\ (t2 = Tint) /\ (t = Ttup [])
    | (FFI n, [t1;t2]) => (t1 = Tstring) /\ (t2 = Tword8array) /\ (t = Ttup [])
    | (ListAppend, [Tapp [t1] ctor; t2]) => (ctor = Tlist_num) /\ (t2 = Tapp [t1] ctor) /\ (t = t2)
    | _ => F -/
def type_op (o : op) (ts : List t) (ty : t) : Prop :=
  match o, ts with
  | Opapp, [t1, t2] => t1 = Tfn t2 ty
  | Equality, [t1, t2] => t1 = t2 ∧ ty = Tbool
  | PolyCompare, [t1, t2] => t1 = t2 ∧ ty = Tint
  | PtrEq, [t1, t2] => t1 = t2 ∧ ty = Tbool
  | Arith a pty, ts => EVERY (fun arg => arg = t_of pty) ts ∧ ty = t_of pty ∧
      supported_arith a pty = some (LENGTH ts)
  | FromTo ty1 ty2, [t1] => t1 = t_of ty1 ∧ ty = t_of ty2 ∧ supported_conversion ty1 ty2
  | Test tst pty, [t1, t2] => t1 = t2 ∧ ty = Tbool ∧ t1 = t_of pty ∧ supported_test tst pty
  | Opassign, [t1, t2] => t1 = Tref t2 ∧ ty = Ttup []
  | Opref, [t1] => ty = Tref t1
  | Opderef, [t1] => t1 = Tref ty
  | Aw8alloc, [t1, t2] => t1 = Tint ∧ t2 = Tword8 ∧ ty = Tword8array
  | Aw8sub, [t1, t2] => t1 = Tword8array ∧ t2 = Tint ∧ ty = Tword8
  | Aw8ScanEq, [t1, t2, t3, t4] =>
    t1 = Tint ∧ t2 = Tint ∧ t3 = Tword8 ∧ t4 = Tword8array ∧ ty = Tint
  | Aw8ScanNeq, [t1, t2, t3, t4] =>
    t1 = Tint ∧ t2 = Tint ∧ t3 = Tword8 ∧ t4 = Tword8array ∧ ty = Tint
  | Aw8length, [t1] => t1 = Tword8array ∧ ty = Tint
  | Aw8update, [t1, t2, t3] => t1 = Tword8array ∧ t2 = Tint ∧ t3 = Tword8 ∧ ty = Ttup []
  | Aw8subBit, [t1, t2] => t1 = Tword8array ∧ t2 = Tint ∧ ty = Tbool
  | Aw8updateBit, [t1, t2, t3] => t1 = Tword8array ∧ t2 = Tint ∧ t3 = Tbool ∧ ty = Ttup []
  | CopyStrStr, [t1, t2, t3] => t1 = Tstring ∧ t2 = Tint ∧ t3 = Tint ∧ ty = Tstring
  | CopyStrAw8, [t1, t2, t3, t4, t5] =>
    t1 = Tstring ∧ t2 = Tint ∧ t3 = Tint ∧ t4 = Tword8array ∧ t5 = Tint ∧ ty = Ttup []
  | CopyAw8Str, [t1, t2, t3] => t1 = Tword8array ∧ t2 = Tint ∧ t3 = Tint ∧ ty = Tstring
  | CopyAw8Aw8, [t1, t2, t3, t4, t5] =>
    t1 = Tword8array ∧ t2 = Tint ∧ t3 = Tint ∧ t4 = Tword8array ∧ t5 = Tint ∧ ty = Ttup []
  | CopyVecVec, [t1, t2, t3] => (∃ a, t1 = Tvector a ∧ ty = Tvector a) ∧ t2 = Tint ∧ t3 = Tint
  | CopyVecArr, [t1, t2, t3, t4, t5] =>
    (∃ a, t1 = Tvector a ∧ t4 = Tarray a) ∧ t2 = Tint ∧ t3 = Tint ∧ t5 = Tint ∧ ty = Ttup []
  | CopyArrVec, [t1, t2, t3] => (∃ a, t1 = Tarray a ∧ ty = Tvector a) ∧ t2 = Tint ∧ t3 = Tint
  | CopyArrArr, [t1, t2, t3, t4, t5] =>
    (∃ a, t1 = Tarray a ∧ t4 = Tarray a) ∧ t2 = Tint ∧ t3 = Tint ∧ t5 = Tint ∧ ty = Ttup []
  | Implode, [t1] => t1 = Tlist Tchar ∧ ty = Tstring
  | Explode, [t1] => t1 = Tstring ∧ ty = Tlist Tchar
  | Strsub, [t1, t2] => t1 = Tstring ∧ t2 = Tint ∧ ty = Tchar
  | StrScanEq, [t1, t2, t3, t4] =>
    t1 = Tint ∧ t2 = Tint ∧ t3 = Tchar ∧ t4 = Tstring ∧ ty = Tint
  | StrScanNeq, [t1, t2, t3, t4] =>
    t1 = Tint ∧ t2 = Tint ∧ t3 = Tchar ∧ t4 = Tstring ∧ ty = Tint
  | Strlen, [t1] => t1 = Tstring ∧ ty = Tint
  | Strcat, [t1] => t1 = Tlist Tstring ∧ ty = Tstring
  | VfromList, [Tapp [t1] ctor] => ctor = Tlist_num ∧ ty = Tvector t1
  | Vsub, [t1, t2] => t2 = Tint ∧ Tvector ty = t1
  | Vlength, [Tapp [_t1] ctor] => ctor = Tvector_num ∧ ty = Tint
  | Aalloc, [t1, t2] => t1 = Tint ∧ ty = Tarray t2
  | AallocEmpty, [t1] => t1 = Ttup [] ∧ ∃ t2, ty = Tarray t2
  | Asub, [t1, t2] => t2 = Tint ∧ Tarray ty = t1
  | Alength, [Tapp [_t1] ctor] => ctor = Tarray_num ∧ ty = Tint
  | Aupdate, [t1, t2, t3] => t1 = Tarray t3 ∧ t2 = Tint ∧ ty = Ttup []
  | ConfigGC, [t1, t2] => t1 = Tint ∧ t2 = Tint ∧ ty = Ttup []
  | FFI _, [t1, t2] => t1 = Tstring ∧ t2 = Tword8array ∧ ty = Ttup []
  | ListAppend, [Tapp [t1] ctor, t2] => ctor = Tlist_num ∧ t2 = Tapp [t1] ctor ∧ ty = t2
  | _, _ => False

/- HOL4: Definition check_type_names_def:
((check_type_names:((mlstring),(mlstring),((mlstring)list#t))namespace -> ast_t -> bool) tenvT (Atvar tv)=
   T)
/\
((check_type_names:((mlstring),(mlstring),((mlstring)list#t))namespace -> ast_t -> bool) tenvT (Attup ts)=
   (EVERY (check_type_names tenvT) ts))
/\
((check_type_names:((mlstring),(mlstring),((mlstring)list#t))namespace -> ast_t -> bool) tenvT (Atfun t1 t2)=
   (check_type_names tenvT t1 /\ check_type_names tenvT t2))
/\
((check_type_names:((mlstring),(mlstring),((mlstring)list#t))namespace -> ast_t -> bool) tenvT (Atapp ts tn)=
   ((case nsLookup tenvT tn of
    SOME (tvs, _) => LENGTH tvs = LENGTH ts
  | NONE => F
  ) /\
  EVERY (check_type_names tenvT) ts)) -/
def check_type_names (tenvT : «namespace» mlstring mlstring (List mlstring × t)) : ast_t → Prop
  | Atvar _ => True
  | Attup ts => EVERY (check_type_names tenvT) ts
  | Atfun t1 t2 => check_type_names tenvT t1 ∧ check_type_names tenvT t2
  | Atapp ts tn =>
    (match nsLookup tenvT tn with
     | some (tvs, _) => LENGTH tvs = LENGTH ts
     | none => False) ∧
    EVERY (check_type_names tenvT) ts
decreasing_by all_goals hol_decr

/- HOL4: Definition type_name_subst_def:
((type_name_subst:((mlstring),(mlstring),((mlstring)list#t))namespace -> ast_t -> t) tenvT (Atvar tv)=  (Tvar tv))
/\
((type_name_subst:((mlstring),(mlstring),((mlstring)list#t))namespace -> ast_t -> t) tenvT (Attup ts)=
   (Ttup (MAP (type_name_subst tenvT) ts)))
/\
((type_name_subst:((mlstring),(mlstring),((mlstring)list#t))namespace -> ast_t -> t) tenvT (Atfun t1 t2)=
   (Tfn (type_name_subst tenvT t1) (type_name_subst tenvT t2)))
/\
((type_name_subst:((mlstring),(mlstring),((mlstring)list#t))namespace -> ast_t -> t) tenvT (Atapp ts tc)=
   (let args = (MAP (type_name_subst tenvT) ts) in
  (case nsLookup tenvT tc of
    SOME (tvs, t) => type_subst (alist_to_fmap (ZIP (tvs, args))) t
  | NONE => Ttup args (* can't happen, for a type that passes the check *)
  ))) -/
def type_name_subst (tenvT : «namespace» mlstring mlstring (List mlstring × t)) : ast_t → t
  | Atvar tv => Tvar tv
  | Attup ts => Ttup (MAP (type_name_subst tenvT) ts)
  | Atfun t1 t2 => Tfn (type_name_subst tenvT t1) (type_name_subst tenvT t2)
  | Atapp ts tc =>
    let args := MAP (type_name_subst tenvT) ts
    match nsLookup tenvT tc with
    | some (tvs, ty) => type_subst (alist_to_fmap (ZIP (tvs, args))) ty
    | none => Ttup args
decreasing_by all_goals hol_decr

/- HOL4: Definition check_ctor_tenv_def:
 ((check_ctor_tenv:((modN),(typeN),((tvarN)list#t))namespace ->((tvarN)list#mlstring#(conN#(ast_t)list)list)list -> bool) tenvT []=  T)
/\ ((check_ctor_tenv:((modN),(typeN),((tvarN)list#t))namespace ->((tvarN)list#mlstring#(conN#(ast_t)list)list)list -> bool) tenvT ((tvs,tn,ctors)::tds)=
   (check_dup_ctors (tvs,tn,ctors) /\
  ALL_DISTINCT tvs /\
  EVERY
    (\ (cn,ts) .  EVERY (check_freevars_ast tvs) ts /\ EVERY (check_type_names tenvT) ts)
    ctors /\
  ~ (MEM tn (MAP (\p .
  (case (p ) of ( (_,tn,_) ) => tn )) tds)) /\
  check_ctor_tenv tenvT tds)) -/
def check_ctor_tenv (tenvT : «namespace» modN typeN (List tvarN × t)) :
    List (List tvarN × mlstring × List (conN × List ast_t)) → Prop
  | [] => True
  | (tvs, tn, ctors) :: tds =>
    check_dup_ctors (tvs, tn, ctors) ∧
    ALL_DISTINCT tvs ∧
    EVERY (fun (_cn, ts) => EVERY (check_freevars_ast tvs) ts ∧ EVERY (check_type_names tenvT) ts) ctors ∧
    ¬ MEM tn (MAP (fun p => match p with | (_, tn, _) => tn) tds) ∧
    check_ctor_tenv tenvT tds

/- HOL4: Definition build_ctor_tenv_def:
 (build_ctor_tenv tenvT [] []=  (alist_to_ns []))
/\ (build_ctor_tenv tenvT ((tvs,tn,ctors)::tds) (id::ids)=
   (nsAppend
    (build_ctor_tenv tenvT tds ids)
    (alist_to_ns
      (REVERSE
        (MAP
          (\ (cn,ts) .  (cn,(tvs,MAP (type_name_subst tenvT) ts, id)))
          ctors)))))
/\ (build_ctor_tenv tenvT _ _=  (alist_to_ns [])) -/
def build_ctor_tenv {α β γ δ μ : Type} (tenvT : «namespace» mlstring mlstring (List mlstring × t)) :
    List (β × α × List (γ × List ast_t)) → List δ →
    «namespace» μ γ (β × List t × δ)
  | [], [] => alist_to_ns []
  | (tvs, _tn, ctors) :: tds, i :: ids =>
    nsAppend (build_ctor_tenv tenvT tds ids)
      (alist_to_ns (REVERSE (MAP (fun (cn, ts) => (cn, (tvs, MAP (type_name_subst tenvT) ts, i))) ctors)))
  | _, _ => alist_to_ns []

/- HOL4: Definition is_value_def:
((is_value:exp -> bool) (Lit _)=  T)
/\
((is_value:exp -> bool) (Con _ es)=  (EVERY is_value es))
/\
((is_value:exp -> bool) (Var _)=  T)
/\
((is_value:exp -> bool) (Fun _ _)=  T)
/\
((is_value:exp -> bool) (Tannot e _)=  (is_value e))
/\
((is_value:exp -> bool) (Lannot e _)=  (is_value e))
/\
((is_value:exp -> bool) (Open _ e)=  (is_value e))
/\
((is_value:exp -> bool) _=  F) -/
def is_value : exp → Prop
  | Lit _ => True
  | Con _ es => EVERY is_value es
  | Ident _ => True
  | Fun _ _ => True
  | Tannot e _ => is_value e
  | Lannot e _ => is_value e
  | Open _ e => is_value e
  | _ => False
decreasing_by all_goals hol_decr

/- HOL4: Inductive type_p:
(! tvs tenv t.
(check_freevars tvs [] t)
==>
type_p tvs tenv Pany t [])

/\ (! tvs tenv n t.
(check_freevars tvs [] t)
==>
type_p tvs tenv (Pvar n) t [(n,t)])

/\ (! tvs tenv n.
T
==>
type_p tvs tenv (Plit (IntLit n)) Tint [])

/\ (! tvs tenv c.
T
==>
type_p tvs tenv (Plit (Char c)) Tchar [])

/\ (! tvs tenv s.
T
==>
type_p tvs tenv (Plit (StrLit s)) Tstring [])

/\ (! tvs tenv w.
T
==>
type_p tvs tenv (Plit (Word8 w)) Tword8 [])

/\ (! tvs tenv w.
T
==>
type_p tvs tenv (Plit (Word64 w)) Tword64 [])

/\ (! tvs tenv cn ps ts tvs' tn ts' bindings.
(EVERY (check_freevars tvs []) ts' /\
(LENGTH ts' = LENGTH tvs') /\
type_ps tvs tenv ps (MAP (type_subst (alist_to_fmap (ZIP (tvs', ts')))) ts) bindings /\
(nsLookup tenv.c cn = SOME (tvs', ts, tn)))
==>
type_p tvs tenv (Pcon (SOME cn) ps) (Tapp ts' tn) bindings)

/\ (! tvs tenv ps ts bindings.
(type_ps tvs tenv ps ts bindings)
==>
type_p tvs tenv (Pcon NONE ps) (Ttup ts) bindings)

/\ (! tvs tenv p t bindings.
(type_p tvs tenv p t bindings)
==>
type_p tvs tenv (Pref p) (Tref t) bindings)

/\ (!tvs tenv pat v t bindings.
(type_p tvs tenv pat t bindings)
==>
type_p tvs tenv (Pas pat v) t (bindings ++ [(v,t)]))

/\ (! tvs tenv p t bindings.
(check_freevars_ast [] t /\
check_type_names tenv.t t /\
type_p tvs tenv p (type_name_subst tenv.t t) bindings)
==>
type_p tvs tenv (Ptannot p t) (type_name_subst tenv.t t) bindings)

/\ (! tvs tenv.
T
==>
type_ps tvs tenv [] [] [])

/\ (! tvs tenv p ps t ts bindings bindings'.
(type_p tvs tenv p t bindings /\
type_ps tvs tenv ps ts bindings')
==>
type_ps tvs tenv (p::ps) (t::ts) (bindings'++bindings)) -/
mutual
inductive type_p : Nat → type_env → pat → t → List (varN × t) → Prop
  | pany {tvs tenv ty} : check_freevars tvs [] ty → type_p tvs tenv Pany ty []
  | pvar {tvs tenv n ty} : check_freevars tvs [] ty → type_p tvs tenv (Pvar n) ty [(n, ty)]
  | plit_int {tvs tenv n} : type_p tvs tenv (Plit (IntLit n)) Tint []
  | plit_char {tvs tenv c} : type_p tvs tenv (Plit (.Char c)) Tchar []
  | plit_str {tvs tenv s} : type_p tvs tenv (Plit (StrLit s)) Tstring []
  | plit_word8 {tvs tenv w} : type_p tvs tenv (Plit (Word8 w)) Tword8 []
  | plit_word64 {tvs tenv w} : type_p tvs tenv (Plit (Word64 w)) Tword64 []
  | pcon_some {tvs tenv cn ps ts tvs' tn ts' bindings} :
      EVERY (check_freevars tvs []) ts' →
      LENGTH ts' = LENGTH tvs' →
      type_ps tvs tenv ps (MAP (type_subst (alist_to_fmap (ZIP (tvs', ts')))) ts) bindings →
      nsLookup tenv.c cn = some (tvs', ts, tn) →
      type_p tvs tenv (Pcon (some cn) ps) (Tapp ts' tn) bindings
  | pcon_none {tvs tenv ps ts bindings} :
      type_ps tvs tenv ps ts bindings → type_p tvs tenv (Pcon none ps) (Ttup ts) bindings
  | pref {tvs tenv p ty bindings} :
      type_p tvs tenv p ty bindings → type_p tvs tenv (Pref p) (Tref ty) bindings
  | pas {tvs tenv pt x ty bindings} :
      type_p tvs tenv pt ty bindings → type_p tvs tenv (Pas pt x) ty (bindings ++ [(x, ty)])
  | ptannot {tvs tenv p ty bindings} :
      check_freevars_ast [] ty →
      check_type_names tenv.t ty →
      type_p tvs tenv p (type_name_subst tenv.t ty) bindings →
      type_p tvs tenv (Ptannot p ty) (type_name_subst tenv.t ty) bindings
inductive type_ps : Nat → type_env → List pat → List t → List (varN × t) → Prop
  | nil {tvs tenv} : type_ps tvs tenv [] [] []
  | cons {tvs tenv p ps ty ts bindings bindings'} :
      type_p tvs tenv p ty bindings → type_ps tvs tenv ps ts bindings' →
      type_ps tvs tenv (p :: ps) (ty :: ts) (bindings' ++ bindings)
end

/- HOL4: Definition type_shape_def:
  type_shape tvs tenv AnyA t = T ∧
  type_shape tvs tenv (PrimA ty) t = (t = t_of ty) ∧
  type_shape tvs tenv (ConsA cn) t =
    (∃n bindings.
       type_p tvs tenv (Pcon (SOME cn) (REPLICATE n Pany)) t bindings) ∧
  type_shape tvs tenv (TupleA sas) t =
    (∃ts. t = Ttup ts ∧ type_shapes tvs tenv sas ts) ∧
  type_shape tvs tenv (ListA sa) t =
    (∃t1. t = Tlist t1 ∧ type_shape tvs tenv sa t1) ∧
  type_shapes tvs tenv [] [] = T ∧
  type_shapes tvs tenv (sa::sas) (t::ts) =
    (type_shape tvs tenv sa t ∧ type_shapes tvs tenv sas ts) ∧
  type_shapes tvs tenv _ _ = F -/
mutual
def type_shape (tvs : Nat) (tenv : type_env) : shape_assert → t → Prop
  | AnyA, _ => True
  | PrimA pty, ty => ty = t_of pty
  | ConsA cn, ty => ∃ (n : Nat) (bindings : List (varN × t)), type_p tvs tenv (Pcon (some cn) (REPLICATE n Pany)) ty bindings
  | TupleA sas, ty => ∃ ts, ty = Ttup ts ∧ type_shapes tvs tenv sas ts
  | ListA sa, ty => ∃ t1, ty = Tlist t1 ∧ type_shape tvs tenv sa t1
def type_shapes (tvs : Nat) (tenv : type_env) : List shape_assert → List t → Prop
  | [], [] => True
  | sa :: sas, ty :: ts => type_shape tvs tenv sa ty ∧ type_shapes tvs tenv sas ts
  | _, _ => False
end

/- HOL4: Inductive type_e:
(! tenv tenvE n.
T
==>
type_e tenv tenvE (Lit (IntLit n)) Tint)

/\ (! tenv tenvE c.
T
==>
type_e tenv tenvE (Lit (Char c)) Tchar)

/\ (! tenv tenvE s.
T
==>
type_e tenv tenvE (Lit (StrLit s)) Tstring)

/\ (! tenv tenvE w.
T
==>
type_e tenv tenvE (Lit (Word8 w)) Tword8)

/\ (! tenv tenvE w.
T
==>
type_e tenv tenvE (Lit (Word64 w)) Tword64)

/\ (! tenv tenvE w.
T
==>
type_e tenv tenvE (Lit (Float64 w)) Tdouble)

/\ (! tenv tenvE e t.
(check_freevars (num_tvs tenvE) [] t /\
type_e tenv tenvE e Texn)
==>
type_e tenv tenvE (Raise e) t)


/\ (! tenv tenvE e pes t.
(type_e tenv tenvE e t /\ ~ (pes = []) /\
(! ((p,e) :: LIST_TO_SET pes). ? bindings.
   ALL_DISTINCT (pat_bindings p) /\
   type_p (num_tvs tenvE) tenv p Texn bindings /\
   type_e tenv (bind_var_list(( 0 : num)) bindings tenvE) e t))
==>
type_e tenv tenvE (Handle e pes) t)

/\ (! tenv tenvE cn es tvs tn ts' ts.
(EVERY (check_freevars (num_tvs tenvE) []) ts' /\
(LENGTH tvs = LENGTH ts') /\
type_es tenv tenvE es (MAP (type_subst (alist_to_fmap (ZIP (tvs, ts')))) ts) /\
(nsLookup tenv.c cn = SOME (tvs, ts, tn)))
==>
type_e tenv tenvE (Con (SOME cn) es) (Tapp ts' tn))

/\ (! tenv tenvE es ts.
(type_es tenv tenvE es ts)
==>
type_e tenv tenvE (Con NONE es) (Ttup ts))

/\ (! tenv tenvE n t targs tvs.
((tvs = LENGTH targs) /\
EVERY (check_freevars (num_tvs tenvE) []) targs /\
(lookup_var n tenvE tenv = SOME (tvs,t)))
==>
type_e tenv tenvE (Var n) (deBruijn_subst(( 0 : num)) targs t))

/\ (! tenv tenvE n e t1 t2.
(check_freevars (num_tvs tenvE) [] t1 /\
type_e tenv (Bind_name n(( 0 : num)) t1 tenvE) e t2)
==>
type_e tenv tenvE (Fun n e) (Tfn t1 t2))

/\ (! tenv tenvE op es ts t.
(type_es tenv tenvE es ts /\
type_op op ts t /\
check_freevars (num_tvs tenvE) [] t)
==>
type_e tenv tenvE (App op es) t)

/\ (! tenv tenvE l e1 e2.
(type_e tenv tenvE e1 Tbool /\
type_e tenv tenvE e2 Tbool)
==>
type_e tenv tenvE (Log l e1 e2) Tbool)

/\ (! tenv tenvE e1 e2 e3 t.
(type_e tenv tenvE e1 Tbool /\
type_e tenv tenvE e2 t /\
type_e tenv tenvE e3 t)
==>
type_e tenv tenvE (If e1 e2 e3) t)

/\ (! tenv tenvE e pes t1 t2.
(type_e tenv tenvE e t1 /\ ~ (pes = []) /\
(! ((p,e) :: LIST_TO_SET pes) . ? bindings.
   ALL_DISTINCT (pat_bindings p) /\
   type_p (num_tvs tenvE) tenv p t1 bindings /\
   type_e tenv (bind_var_list(( 0 : num)) bindings tenvE) e t2))
==>
type_e tenv tenvE (Mat e pes) t2)

/\ (! tenv tenvE n e1 e2 t1 t2.
(type_e tenv tenvE e1 t1 /\
type_e tenv (opt_bind_name n(( 0 : num)) t1 tenvE) e2 t2)
==>
type_e tenv tenvE (Let n e1 e2) t2)

/\ (! tenv tenvE funs e t bindings.
(type_funs tenv (bind_var_list(( 0 : num)) bindings tenvE) funs bindings /\
type_e tenv (bind_var_list(( 0 : num)) bindings tenvE) e t)
==>
type_e tenv tenvE (Letrec funs e) t)

/\ (! tenv tenvE e t.
(check_freevars_ast [] t /\
check_type_names tenv.t t /\
type_e tenv tenvE e (type_name_subst tenv.t t))
==>
type_e tenv tenvE (Tannot e t) (type_name_subst tenv.t t))

/\ (! tenv tenvE e l t.
(type_e tenv tenvE e t)
==>
type_e tenv tenvE (Lannot e l) t)

/\ (! tenv tenvE path opened e t.
(open_tenv path tenv = SOME opened /\
type_e (extend_dec_tenv opened tenv)
  (tveMask (\n. IS_SOME (nsLookup opened.v (Short n))) tenvE) e t)
==>
type_e tenv tenvE (Open path e) t)

/\ (! tenv tenvE e sa t.
(type_e tenv tenvE e t /\
type_shape (num_tvs tenvE) tenv sa t)
==>
type_e tenv tenvE (Assert e sa) t)

/\ (! tenv tenvE.
T
==>
type_es tenv tenvE [] [])

/\ (! tenv tenvE e es t ts.
(type_e tenv tenvE e t /\
type_es tenv tenvE es ts)
==>
type_es tenv tenvE (e::es) (t::ts))

/\ (! tenv tenvE.
T
==>
type_funs tenv tenvE [] [])

/\ (! tenv tenvE fn n e funs bindings t1 t2.
(check_freevars (num_tvs tenvE) [] (Tfn t1 t2) /\
type_e tenv (Bind_name n(( 0 : num)) t1 tenvE) e t2 /\
type_funs tenv tenvE funs bindings /\
(ALOOKUP bindings fn = NONE))
==>
type_funs tenv tenvE ((fn, n, e)::funs) ((fn, Tfn t1 t2)::bindings))
  (a commented-out letrec rule of the HOL4 source is omitted)
  Lean: in the rules `handle` and `mat` the hypothesis
  `∀((p,e) :: LIST_TO_SET pes). ∃bindings. A p ∧ B p bindings ∧ type_e … bindings e …`
  is written with a function `bs` choosing `bindings` for each pair and with the conjuncts
  as separate hypotheses (equivalent; see the module header). -/
mutual
inductive type_e : type_env → tenv_val_exp → exp → t → Prop
  | lit_int {tenv tenvE n} : type_e tenv tenvE (Lit (IntLit n)) Tint
  | lit_char {tenv tenvE c} : type_e tenv tenvE (Lit (.Char c)) Tchar
  | lit_str {tenv tenvE s} : type_e tenv tenvE (Lit (StrLit s)) Tstring
  | lit_word8 {tenv tenvE w} : type_e tenv tenvE (Lit (Word8 w)) Tword8
  | lit_word64 {tenv tenvE w} : type_e tenv tenvE (Lit (Word64 w)) Tword64
  | lit_float64 {tenv tenvE w} : type_e tenv tenvE (Lit (.Float64 w)) Tdouble
  | raise {tenv tenvE e ty} :
      check_freevars (num_tvs tenvE) [] ty → type_e tenv tenvE e Texn →
      type_e tenv tenvE (Raise e) ty
  | handle {tenv tenvE e pes ty} (bs : pat × exp → List (varN × t)) :
      type_e tenv tenvE e ty →
      ¬ (pes = []) →
      (∀ pe, IN pe (LIST_TO_SET pes) →
        ALL_DISTINCT (pat_bindings pe.1) ∧ type_p (num_tvs tenvE) tenv pe.1 Texn (bs pe)) →
      (∀ pe, IN pe (LIST_TO_SET pes) → type_e tenv (bind_var_list 0 (bs pe) tenvE) pe.2 ty) →
      type_e tenv tenvE (Handle e pes) ty
  | con_some {tenv tenvE cn es tvs tn ts' ts} :
      EVERY (check_freevars (num_tvs tenvE) []) ts' →
      LENGTH tvs = LENGTH ts' →
      type_es tenv tenvE es (MAP (type_subst (alist_to_fmap (ZIP (tvs, ts')))) ts) →
      nsLookup tenv.c cn = some (tvs, ts, tn) →
      type_e tenv tenvE (Con (some cn) es) (Tapp ts' tn)
  | con_none {tenv tenvE es ts} :
      type_es tenv tenvE es ts → type_e tenv tenvE (Con none es) (Ttup ts)
  | var {tenv tenvE n ty targs tvs} :
      tvs = LENGTH targs →
      EVERY (check_freevars (num_tvs tenvE) []) targs →
      lookup_var n tenvE tenv = some (tvs, ty) →
      type_e tenv tenvE (Ident n) (deBruijn_subst 0 targs ty)
  | fn {tenv tenvE n e t1 t2} :
      check_freevars (num_tvs tenvE) [] t1 → type_e tenv (Bind_name n 0 t1 tenvE) e t2 →
      type_e tenv tenvE (Fun n e) (Tfn t1 t2)
  | app {tenv tenvE o es ts ty} :
      type_es tenv tenvE es ts → type_op o ts ty → check_freevars (num_tvs tenvE) [] ty →
      type_e tenv tenvE (App o es) ty
  | log {tenv tenvE l e1 e2} :
      type_e tenv tenvE e1 Tbool → type_e tenv tenvE e2 Tbool →
      type_e tenv tenvE (Log l e1 e2) Tbool
  | «if» {tenv tenvE e1 e2 e3 ty} :
      type_e tenv tenvE e1 Tbool → type_e tenv tenvE e2 ty → type_e tenv tenvE e3 ty →
      type_e tenv tenvE (If e1 e2 e3) ty
  | mat {tenv tenvE e pes t1 t2} (bs : pat × exp → List (varN × t)) :
      type_e tenv tenvE e t1 →
      ¬ (pes = []) →
      (∀ pe, IN pe (LIST_TO_SET pes) →
        ALL_DISTINCT (pat_bindings pe.1) ∧ type_p (num_tvs tenvE) tenv pe.1 t1 (bs pe)) →
      (∀ pe, IN pe (LIST_TO_SET pes) → type_e tenv (bind_var_list 0 (bs pe) tenvE) pe.2 t2) →
      type_e tenv tenvE (Mat e pes) t2
  | «let» {tenv tenvE n e1 e2 t1 t2} :
      type_e tenv tenvE e1 t1 → type_e tenv (opt_bind_name n 0 t1 tenvE) e2 t2 →
      type_e tenv tenvE (Let n e1 e2) t2
  | letrec {tenv tenvE funs e ty bindings} :
      type_funs tenv (bind_var_list 0 bindings tenvE) funs bindings →
      type_e tenv (bind_var_list 0 bindings tenvE) e ty →
      type_e tenv tenvE (Letrec funs e) ty
  | tannot {tenv tenvE e ty} :
      check_freevars_ast [] ty → check_type_names tenv.t ty →
      type_e tenv tenvE e (type_name_subst tenv.t ty) →
      type_e tenv tenvE (Tannot e ty) (type_name_subst tenv.t ty)
  | lannot {tenv tenvE e l ty} :
      type_e tenv tenvE e ty → type_e tenv tenvE (Lannot e l) ty
  | «open» {tenv tenvE path opened e ty} :
      open_tenv path tenv = some opened →
      type_e (extend_dec_tenv opened tenv)
        (tveMask (fun n => IS_SOME (nsLookup opened.v (Short n))) tenvE) e ty →
      type_e tenv tenvE (Open path e) ty
  | assert {tenv tenvE e sa ty} :
      type_e tenv tenvE e ty → type_shape (num_tvs tenvE) tenv sa ty →
      type_e tenv tenvE (Assert e sa) ty
inductive type_es : type_env → tenv_val_exp → List exp → List t → Prop
  | nil {tenv tenvE} : type_es tenv tenvE [] []
  | cons {tenv tenvE e es ty ts} :
      type_e tenv tenvE e ty → type_es tenv tenvE es ts → type_es tenv tenvE (e :: es) (ty :: ts)
inductive type_funs : type_env → tenv_val_exp → List (varN × varN × exp) → List (varN × t) → Prop
  | nil {tenv tenvE} : type_funs tenv tenvE [] []
  | cons {tenv tenvE fn n e funs bindings t1 t2} :
      check_freevars (num_tvs tenvE) [] (Tfn t1 t2) →
      type_e tenv (Bind_name n 0 t1 tenvE) e t2 →
      type_funs tenv tenvE funs bindings →
      ALOOKUP bindings fn = none →
      type_funs tenv tenvE ((fn, n, e) :: funs) ((fn, Tfn t1 t2) :: bindings)
end

/- HOL4: Definition tenv_add_tvs_def:
 ((tenv_add_tvs:num ->(mlstring#t)list ->(mlstring#(num#t))list) tvs bindings=
   (MAP (\ (n,t) .  (n,(tvs,t))) bindings)) -/
def tenv_add_tvs (tvs : Nat) (bindings : List (mlstring × t)) : List (mlstring × Nat × t) :=
  MAP (fun (n, ty) => (n, (tvs, ty))) bindings

/- HOL4: Definition type_pe_determ_def:
 ((type_pe_determ:type_env -> tenv_val_exp -> pat -> exp -> bool) tenv tenvE p e=
   (! t1 tenv1 t2 tenv2.
    (type_p(( 0 : num)) tenv p t1 tenv1 /\ type_e tenv tenvE e t1 /\
    type_p(( 0 : num)) tenv p t2 tenv2 /\ type_e tenv tenvE e t2)
    ==>
    (tenv1 = tenv2))) -/
def type_pe_determ (tenv : type_env) (tenvE : tenv_val_exp) (p : pat) (e : exp) : Prop :=
  ∀ (t1 : t) (tenv1 : List (varN × t)) (t2 : t) (tenv2 : List (varN × t)),
    (type_p 0 tenv p t1 tenv1 ∧ type_e tenv tenvE e t1 ∧
     type_p 0 tenv p t2 tenv2 ∧ type_e tenv tenvE e t2) →
    tenv1 = tenv2

/- HOL4: Definition tscheme_inst_def:
 ((tscheme_inst:num#t -> num#t -> bool) (tvs_spec, t_spec) (tvs_impl, t_impl)=
   (? subst.
    (LENGTH subst = tvs_impl) /\
    check_freevars tvs_impl [] t_impl /\
    EVERY (check_freevars tvs_spec []) subst /\
    (deBruijn_subst(( 0 : num)) subst t_impl = t_spec))) -/
def tscheme_inst : Nat × t → Nat × t → Prop
  | (tvs_spec, t_spec), (tvs_impl, t_impl) =>
    ∃ subst, LENGTH subst = tvs_impl ∧ check_freevars tvs_impl [] t_impl ∧
      EVERY (check_freevars tvs_spec []) subst ∧ deBruijn_subst 0 subst t_impl = t_spec

/- HOL4: Definition tenvLift_def:
 ((tenvLift:mlstring -> type_env -> type_env) mn tenv=
   (<| v := (nsLift mn tenv.v); c := (nsLift mn tenv.c); t := (nsLift mn tenv.t)  |>)) -/
def tenvLift (mn : mlstring) (tenv : type_env) : type_env :=
  { v := nsLift mn tenv.v, c := nsLift mn tenv.c, t := nsLift mn tenv.t }

/- HOL4: Inductive type_d:
(! extra_checks tvs tenv p e t bindings locs.
(is_value e /\
ALL_DISTINCT (pat_bindings p) /\
type_p tvs tenv p t bindings /\
type_e tenv (bind_tvar tvs Empty) e t /\
(extra_checks ==>
  (! tvs' bindings' t'.
    (type_p tvs' tenv p t' bindings' /\
    type_e tenv (bind_tvar tvs' Empty) e t') ==>
      EVERY2 tscheme_inst (MAP SND (tenv_add_tvs tvs' bindings')) (MAP SND (tenv_add_tvs tvs bindings)))))
==>
type_d extra_checks tenv (Dlet locs p e)
  {}
  <| v := (alist_to_ns (tenv_add_tvs tvs bindings)); c := nsEmpty; t := nsEmpty |>)

/\ (! extra_checks tenv p e t bindings locs.
(
(extra_checks ==> (~ (is_value e) /\ type_pe_determ tenv Empty p e)) /\
ALL_DISTINCT (pat_bindings p) /\
type_p(( 0 : num)) tenv p t bindings /\
type_e tenv Empty e t)
==>
type_d extra_checks tenv (Dlet locs p e)
  {} <| v := (alist_to_ns (tenv_add_tvs(( 0 : num)) bindings)); c := nsEmpty; t := nsEmpty |>)

/\ (! extra_checks tenv funs bindings tvs locs.
(type_funs tenv (bind_var_list(( 0 : num)) bindings (bind_tvar tvs Empty)) funs bindings /\
(extra_checks ==>
  (! tvs' bindings'.
    type_funs tenv (bind_var_list(( 0 : num)) bindings' (bind_tvar tvs' Empty)) funs bindings' ==>
      EVERY2 tscheme_inst (MAP SND (tenv_add_tvs tvs' bindings')) (MAP SND (tenv_add_tvs tvs bindings)))))
==>
type_d extra_checks tenv (Dletrec locs funs)
  {} <| v := (alist_to_ns (tenv_add_tvs tvs bindings)); c := nsEmpty; t := nsEmpty |>)

/\ (! extra_checks tenv tdefs type_identities tenvT locs.
(ALL_DISTINCT type_identities /\
DISJOINT (LIST_TO_SET type_identities)
         (LIST_TO_SET (Tlist_num :: (Tbool_num :: prim_type_nums))) /\
check_ctor_tenv (nsAppend tenvT tenv.t) tdefs /\
(LENGTH type_identities = LENGTH tdefs) /\
(tenvT = alist_to_ns (MAP2
                      (\ (tvs,tn,ctors) i .
                        (tn, (tvs, Tapp (MAP Tvar tvs) i)))
                      tdefs type_identities)))
==>
type_d extra_checks tenv (Dtype locs tdefs)
  (LIST_TO_SET type_identities)
  <| v := nsEmpty; c := (build_ctor_tenv (nsAppend tenvT tenv.t) tdefs type_identities); t := tenvT |>)

/\ (! extra_checks tenv tvs tn t locs.
(check_freevars_ast tvs t /\
check_type_names tenv.t t /\
ALL_DISTINCT tvs)
==>
type_d extra_checks tenv (Dtabbrev locs tvs tn t)
  {}
  <| v := nsEmpty; c := nsEmpty; t := (nsSing tn (tvs,type_name_subst tenv.t t)) |>)

/\ (! extra_checks tenv cn ts locs.
(EVERY (check_freevars_ast []) ts /\
EVERY (check_type_names tenv.t) ts)
==>
type_d extra_checks tenv (Dexn locs cn ts)
  {}
  <| v := nsEmpty;
     c := (nsSing cn ([], MAP (type_name_subst tenv.t) ts, Texn_num));
     t := nsEmpty |>)

/\ (! extra_checks tenv locs path opened.
(open_tenv path tenv = SOME opened)
==>
type_d extra_checks tenv (Dopen locs path) {} opened)

/\ (! extra_checks tenv mn ds decls tenv'.
(type_ds extra_checks tenv ds decls tenv')
==>
type_d extra_checks tenv (Dmod mn ds) decls (tenvLift mn tenv'))

/\ (! extra_checks tenv lds ds tenv1 tenv2 decls1 decls2.
(type_ds extra_checks tenv lds decls1 tenv1 /\
type_ds extra_checks (extend_dec_tenv tenv1 tenv) ds decls2 tenv2 /\
DISJOINT decls1 decls2)
==>
type_d extra_checks tenv (Dlocal lds ds) (decls1 UNION decls2) tenv2)


/\ (! extra_checks tenv.
T
==>
type_ds extra_checks tenv []
  {}
  <| v := nsEmpty; c := nsEmpty; t := nsEmpty |>)

/\ (! extra_checks tenv d ds tenv1 tenv2 decls1 decls2.
(type_d extra_checks tenv d decls1 tenv1 /\
type_ds extra_checks (extend_dec_tenv tenv1 tenv) ds decls2 tenv2 /\
DISJOINT decls1 decls2)
==>
type_ds extra_checks tenv (d::ds)
  (decls1 UNION decls2) (extend_dec_tenv tenv2 tenv1))
  (a source comment inside the second rule is omitted) -/
mutual
inductive type_d : Prop → type_env → dec → set type_ident → type_env → Prop
  | dlet_poly {extra_checks tvs tenv p e ty bindings locs} :
      is_value e →
      ALL_DISTINCT (pat_bindings p) →
      type_p tvs tenv p ty bindings →
      type_e tenv (bind_tvar tvs .Empty) e ty →
      (extra_checks →
        ∀ tvs' bindings' t',
          (type_p tvs' tenv p t' bindings' ∧ type_e tenv (bind_tvar tvs' .Empty) e t') →
          EVERY2 tscheme_inst (MAP Prod.snd (tenv_add_tvs tvs' bindings'))
            (MAP Prod.snd (tenv_add_tvs tvs bindings))) →
      type_d extra_checks tenv (Dlet locs p e) EMPTY
        { v := alist_to_ns (tenv_add_tvs tvs bindings), c := nsEmpty, t := nsEmpty }
  | dlet_mono {extra_checks tenv p e ty bindings locs} :
      (extra_checks → (¬ is_value e ∧ type_pe_determ tenv .Empty p e)) →
      ALL_DISTINCT (pat_bindings p) →
      type_p 0 tenv p ty bindings →
      type_e tenv .Empty e ty →
      type_d extra_checks tenv (Dlet locs p e) EMPTY
        { v := alist_to_ns (tenv_add_tvs 0 bindings), c := nsEmpty, t := nsEmpty }
  | dletrec {extra_checks tenv funs bindings tvs locs} :
      type_funs tenv (bind_var_list 0 bindings (bind_tvar tvs .Empty)) funs bindings →
      (extra_checks →
        ∀ tvs' bindings',
          type_funs tenv (bind_var_list 0 bindings' (bind_tvar tvs' .Empty)) funs bindings' →
          EVERY2 tscheme_inst (MAP Prod.snd (tenv_add_tvs tvs' bindings'))
            (MAP Prod.snd (tenv_add_tvs tvs bindings))) →
      type_d extra_checks tenv (Dletrec locs funs) EMPTY
        { v := alist_to_ns (tenv_add_tvs tvs bindings), c := nsEmpty, t := nsEmpty }
  | dtype {extra_checks tenv tdefs type_identities tenvT locs} :
      ALL_DISTINCT type_identities →
      DISJOINT (LIST_TO_SET type_identities)
        (LIST_TO_SET (Tlist_num :: (Tbool_num :: prim_type_nums))) →
      check_ctor_tenv (nsAppend tenvT tenv.t) tdefs →
      LENGTH type_identities = LENGTH tdefs →
      tenvT = alist_to_ns (MAP2 (fun (tvs, tn, _ctors) i => (tn, (tvs, Tapp (MAP Tvar tvs) i)))
        tdefs type_identities) →
      type_d extra_checks tenv (Dtype locs tdefs) (LIST_TO_SET type_identities)
        { v := nsEmpty, c := build_ctor_tenv (nsAppend tenvT tenv.t) tdefs type_identities, t := tenvT }
  | dtabbrev {extra_checks tenv tvs tn ty locs} :
      check_freevars_ast tvs ty → check_type_names tenv.t ty → ALL_DISTINCT tvs →
      type_d extra_checks tenv (Dtabbrev locs tvs tn ty) EMPTY
        { v := nsEmpty, c := nsEmpty, t := nsSing tn (tvs, type_name_subst tenv.t ty) }
  | dexn {extra_checks tenv cn ts locs} :
      EVERY (check_freevars_ast []) ts → EVERY (check_type_names tenv.t) ts →
      type_d extra_checks tenv (Dexn locs cn ts) EMPTY
        { v := nsEmpty, c := nsSing cn ([], MAP (type_name_subst tenv.t) ts, Texn_num), t := nsEmpty }
  | dopen {extra_checks tenv locs path opened} :
      open_tenv path tenv = some opened → type_d extra_checks tenv (Dopen locs path) EMPTY opened
  | dmod {extra_checks tenv mn ds decls tenv'} :
      type_ds extra_checks tenv ds decls tenv' →
      type_d extra_checks tenv (Dmod mn ds) decls (tenvLift mn tenv')
  | dlocal {extra_checks tenv lds ds tenv1 tenv2 decls1 decls2} :
      type_ds extra_checks tenv lds decls1 tenv1 →
      type_ds extra_checks (extend_dec_tenv tenv1 tenv) ds decls2 tenv2 →
      DISJOINT decls1 decls2 →
      type_d extra_checks tenv (Dlocal lds ds) (UNION decls1 decls2) tenv2
inductive type_ds : Prop → type_env → List dec → set type_ident → type_env → Prop
  | nil {extra_checks tenv} :
      type_ds extra_checks tenv [] EMPTY { v := nsEmpty, c := nsEmpty, t := nsEmpty }
  | cons {extra_checks tenv d ds tenv1 tenv2 decls1 decls2} :
      type_d extra_checks tenv d decls1 tenv1 →
      type_ds extra_checks (extend_dec_tenv tenv1 tenv) ds decls2 tenv2 →
      DISJOINT decls1 decls2 →
      type_ds extra_checks tenv (d :: ds) (UNION decls1 decls2) (extend_dec_tenv tenv2 tenv1)
end

/- HOL4: Definition tscheme_inst2_def:
 ((tscheme_inst2:'a -> num#t -> num#t -> bool) _ ts1 ts2=  (tscheme_inst ts1 ts2)) -/
def tscheme_inst2 {α : Type} (_ : α) (ts1 ts2 : Nat × t) : Prop := tscheme_inst ts1 ts2

/- HOL4: Definition weak_tenv_def:
 ((weak_tenv:type_env -> type_env -> bool) tenv_impl tenv_spec=
   (nsSub tscheme_inst2 tenv_spec.v tenv_impl.v /\
  nsSub (\i x y .  (case (i ,x ,y ) of ( _ , x , y ) => x = y )) tenv_spec.c tenv_impl.c)) -/
def weak_tenv (tenv_impl tenv_spec : type_env) : Prop :=
  nsSub tscheme_inst2 tenv_spec.v tenv_impl.v ∧
  nsSub (fun i x y => match i, x, y with | _, x, y => x = y) tenv_spec.c tenv_impl.c

end typeSystem

end
