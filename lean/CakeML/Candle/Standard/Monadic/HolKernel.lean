import CakeML.Prelude.CandleSizes
import CakeML.Candle.Standard.Syntax.HolSyntaxExtra
import CakeML.Translator.Monadic.MonadBase.MlMonadBase
import CakeML.Basis.Pure.Mllist

noncomputable section
open Classical
namespace holKernel
open HOL mlstring holSyntax holSyntaxExtra ml_monadBase

/- HOL4: Datatype:
  thm = Sequent (term list) term -/
inductive thm where
  | Sequent : List term → term → thm
  deriving Inhabited
export thm (Sequent)

/- HOL4: ∀a0 a1 f. thm_CASE (Sequent a0 a1) f = f a0 a1 -/
def thm_CASE (x : thm) (f : List term → term → α) := match x with | Sequent h p => f h p
/- HOL4: (∀a. thm_ABS (thm_REP a) = a) ∧ ∀r. (λx. T) r ⇔ thm_REP (thm_ABS r) = r -/
opaque thm_bij : HOL.Aux.DatatypeBijection (List term × term) thm := {
  abs := fun (h,p) => Sequent h p
  rep := fun | Sequent h p => (h,p)
  abs_rep := by intro x; cases x <;> rfl
  rep_abs := by intro x; cases x <;> rfl
}

/- HOL4: (∀a. thm_ABS (thm_REP a) = a) ∧ ∀r. (λx. T) r ⇔ thm_REP (thm_ABS r) = r -/
def thm_ABS := thm_bij.abs

/- HOL4: (∀a. thm_ABS (thm_REP a) = a) ∧ ∀r. (λx. T) r ⇔ thm_REP (thm_ABS r) = r -/
def thm_REP := thm_bij.rep

/- HOL4: thm_CONS = thm_ABS -/
def thm_CONS := thm_bij.abs
/- HOL4: ∀a0 a1. thm_size (Sequent a0 a1) = 1 + (list_size term_size a0 + term_size a1) -/
def thm_size : thm → Nat | Sequent l t => 1 + (list_size term_size l + term_size t)



/- HOL4: Datatype:
  hol_refs = <| the_type_constants : (mlstring # num) list ;
                the_term_constants : (mlstring # type) list ;
                the_axioms : thm list ;
                the_context : update list ;
                oracle : num -> bool |> -/
structure hol_refs where
  the_type_constants : List (mlstring × Nat)
  the_term_constants : List (mlstring × type)
  the_axioms : List thm
  the_context : List update
  oracle : Nat → Prop
  deriving Inhabited

/- HOL4: ∀f0 l l0 l1 l2 f. hol_refs l l0 l1 l2 f with the_type_constants updated_by f0 = hol_refs (f0 l) l0 l1 l2 f -/
def hol_refs.the_type_constants_fupd (f : (List (mlstring × Nat)) → List (mlstring × Nat)) (s : hol_refs) := { s with the_type_constants := f s.the_type_constants }

/- HOL4: ∀f0 l l0 l1 l2 f. hol_refs l l0 l1 l2 f with the_term_constants updated_by f0 = hol_refs l (f0 l0) l1 l2 f -/
def hol_refs.the_term_constants_fupd (f : (List (mlstring × type)) → List (mlstring × type)) (s : hol_refs) := { s with the_term_constants := f s.the_term_constants }

/- HOL4: ∀f0 l l0 l1 l2 f. hol_refs l l0 l1 l2 f with the_axioms updated_by f0 = hol_refs l l0 (f0 l1) l2 f -/
def hol_refs.the_axioms_fupd (f : (List thm) → List thm) (s : hol_refs) := { s with the_axioms := f s.the_axioms }

/- HOL4: ∀f0 l l0 l1 l2 f. hol_refs l l0 l1 l2 f with the_context updated_by f0 = hol_refs l l0 l1 (f0 l2) f -/
def hol_refs.the_context_fupd (f : (List update) → List update) (s : hol_refs) := { s with the_context := f s.the_context }

/- HOL4: ∀f0 l l0 l1 l2 f. hol_refs l l0 l1 l2 f with oracle updated_by f0 = hol_refs l l0 l1 l2 (f0 f) -/
def hol_refs.oracle_fupd (f : (Nat → Prop) → Nat → Prop) (s : hol_refs) := { s with oracle := f s.oracle }

/- HOL4: ∀a0 a1 a2 a3 a4 f. hol_refs_CASE (hol_refs a0 a1 a2 a3 a4) f = f a0 a1 a2 a3 a4 -/
def hol_refs_CASE (s : hol_refs) (f : (List (mlstring × Nat)) → (List (mlstring × type)) → (List thm) → (List update) → (Nat → Prop) → α) :=
  f s.the_type_constants s.the_term_constants s.the_axioms s.the_context s.oracle

/- HOL4: (∀a. hol_refs_ABS (hol_refs_REP a) = a) ∧ ∀r. (λx. T) r ⇔ hol_refs_REP (hol_refs_ABS r) = r -/
opaque hol_refs_bij : HOL.Aux.DatatypeBijection ((List (mlstring × Nat)) × (List (mlstring × type)) × (List thm) × (List update) × (Nat → Prop)) hol_refs := {
  abs := fun (v0, v1, v2, v3, v4) => ⟨v0, v1, v2, v3, v4⟩
  rep := fun s => (s.the_type_constants, s.the_term_constants, s.the_axioms, s.the_context, s.oracle)
  abs_rep := by intro x; cases x <;> rfl
  rep_abs := by intro x; cases x <;> rfl
}

/- HOL4: (∀a. hol_refs_ABS (hol_refs_REP a) = a) ∧ ∀r. (λx. T) r ⇔ hol_refs_REP (hol_refs_ABS r) = r -/
def hol_refs_ABS := hol_refs_bij.abs

/- HOL4: (∀a. hol_refs_ABS (hol_refs_REP a) = a) ∧ ∀r. (λx. T) r ⇔ hol_refs_REP (hol_refs_ABS r) = r -/
def hol_refs_REP := hol_refs_bij.rep

/- HOL4: hol_refs_CONS = hol_refs_ABS -/
def hol_refs_CONS := hol_refs_bij.abs
/- HOL4: ∀a0 a1 a2 a3 a4.
    hol_refs_size (hol_refs a0 a1 a2 a3 a4) =
    1 +
    (list_size (pair_size mlstring_size (λx. x)) a0 +
     (list_size (pair_size mlstring_size type_size) a1 + (list_size thm_size a2 + list_size update_size a3))) -/
def hol_refs_size (s : hol_refs) :=
  1 + (list_size (pair_size mlstring_size id) s.the_type_constants +
    (list_size (pair_size mlstring_size type_size) s.the_term_constants +
    (list_size thm_size s.the_axioms + list_size update_size s.the_context)))



/- HOL4: Datatype:
  hol_exn = Failure mlstring | Clash term -/
inductive hol_exn where
  | Failure : mlstring → hol_exn
  | Clash : term → hol_exn
  deriving Inhabited
export hol_exn (Failure Clash)
/- HOL4: (∀a0 f f0. hol_exn_CASE (Failure a0) f f0 = f a0) ∧ ∀a0 f f0. hol_exn_CASE (Clash a0) f f0 = f0 a0 -/
def hol_exn_CASE (x : hol_exn) (f : mlstring → α) (g : term → α) :=
  match x with | Failure s => f s | Clash t => g t
/- HOL4: (∀a. hol_exn_ABS (hol_exn_REP a) = a) ∧ ∀r. (λx. T) r ⇔ hol_exn_REP (hol_exn_ABS r) = r -/
opaque hol_exn_bij : HOL.Aux.DatatypeBijection (Sum mlstring term) hol_exn := {
  abs := fun | .inl s => Failure s | .inr t => Clash t
  rep := fun | Failure s => .inl s | Clash t => .inr t
  abs_rep := by intro x; cases x <;> rfl
  rep_abs := by intro x; cases x <;> rfl
}

/- HOL4: (∀a. hol_exn_ABS (hol_exn_REP a) = a) ∧ ∀r. (λx. T) r ⇔ hol_exn_REP (hol_exn_ABS r) = r -/
def hol_exn_ABS := hol_exn_bij.abs

/- HOL4: (∀a. hol_exn_ABS (hol_exn_REP a) = a) ∧ ∀r. (λx. T) r ⇔ hol_exn_REP (hol_exn_ABS r) = r -/
def hol_exn_REP := hol_exn_bij.rep

/- HOL4: hol_exn_CONS = hol_exn_ABS -/
def hol_exn_CONS := hol_exn_bij.abs
/- HOL4: (∀a0. hol_exn_size (Failure a0) = 1 + mlstring_size a0) ∧ ∀a0. hol_exn_size (Clash a0) = 1 + term_size a0 -/
def hol_exn_size : hol_exn → Nat | Failure s => 1 + mlstring_size s | Clash t => 1 + term_size t

/- HOL4: Type M = (hol_refs, 'a, hol_exn) M -/
abbrev M (α : Type) := ml_monadBase.M hol_refs α hol_exn

/- HOL4: st_ex_return, st_ex_bind -/
local instance : Monad M where
  pure := st_ex_return
  bind := st_ex_bind

/- HOL4: Overload same_ptr =
  “Mptr_eq hol_refs_oracle (λoracle s. s with oracle := oracle)” -/
abbrev same_ptr (x y : α) : ml_monadBase.M hol_refs Prop ε :=
  Mptr_eq hol_refs.oracle (fun o' s => {s with oracle := o'}) x y
/- HOL4: get_the_type_constants = (λstate. (M_success state.the_type_constants,state)) -/
def get_the_type_constants : ml_monadBase.M hol_refs (List (mlstring × Nat)) ε := fun s => (M_success s.the_type_constants, s)
/- HOL4: ∀x. set_the_type_constants x = (λstate. (M_success (),state with the_type_constants := x)) -/
def set_the_type_constants (v : List (mlstring × Nat)) : ml_monadBase.M hol_refs Unit ε := fun s => (M_success (), {s with the_type_constants := v})

/- HOL4: get_the_term_constants = (λstate. (M_success state.the_term_constants,state)) -/
def get_the_term_constants : ml_monadBase.M hol_refs (List (mlstring × type)) ε := fun s => (M_success s.the_term_constants, s)
/- HOL4: ∀x. set_the_term_constants x = (λstate. (M_success (),state with the_term_constants := x)) -/
def set_the_term_constants (v : List (mlstring × type)) : ml_monadBase.M hol_refs Unit ε := fun s => (M_success (), {s with the_term_constants := v})

/- HOL4: get_the_axioms = (λstate. (M_success state.the_axioms,state)) -/
def get_the_axioms : ml_monadBase.M hol_refs (List thm) ε := fun s => (M_success s.the_axioms, s)
/- HOL4: ∀x. set_the_axioms x = (λstate. (M_success (),state with the_axioms := x)) -/
def set_the_axioms (v : List thm) : ml_monadBase.M hol_refs Unit ε := fun s => (M_success (), {s with the_axioms := v})

/- HOL4: get_the_context = (λstate. (M_success state.the_context,state)) -/
def get_the_context : ml_monadBase.M hol_refs (List update) ε := fun s => (M_success s.the_context, s)
/- HOL4: ∀x. set_the_context x = (λstate. (M_success (),state with the_context := x)) -/
def set_the_context (v : List update) : ml_monadBase.M hol_refs Unit ε := fun s => (M_success (), {s with the_context := v})

/- HOL4: get_oracle = (λstate. (M_success state.oracle,state)) -/
def get_oracle : ml_monadBase.M hol_refs (Nat → Prop) ε := fun s => (M_success s.oracle, s)
/- HOL4: ∀x. set_oracle x = (λstate. (M_success (),state with oracle := x)) -/
def set_oracle (v : Nat → Prop) : ml_monadBase.M hol_refs Unit ε := fun s => (M_success (), {s with oracle := v})
/- HOL4: ∀e1. raise_Failure e1 = (λstate. (M_failure (Failure e1),state)) -/
def raise_Failure (e : mlstring) : M α := fun s => (M_failure (Failure e), s)
/- HOL4: ∀x f.
    handle_Failure x f =
    (λstate.
       case x state of
         (M_success y,state) => (M_success y,state)
       | (M_failure (Failure e1),state) => f e1 state
       | (M_failure (Clash e1),state) => (M_failure (Clash e1),state)) -/
def handle_Failure (x : M α) (f : mlstring → M α) : M α := fun s =>
  match x s with
  | (M_failure (Failure e), s') => f e s'
  | r => r

/- HOL4: ∀e1. raise_Clash e1 = (λstate. (M_failure (Clash e1),state)) -/
def raise_Clash (e : term) : M α := fun s => (M_failure (Clash e), s)
/- HOL4: ∀x f.
    handle_Clash x f =
    (λstate.
       case x state of
         (M_success y,state) => (M_success y,state)
       | (M_failure (Failure e1),state) => (M_failure (Failure e1),state)
       | (M_failure (Clash e1),state) => f e1 state) -/
def handle_Clash (x : M α) (f : term → M α) : M α := fun s =>
  match x s with
  | (M_failure (Clash e), s') => f e s'
  | r => r



/- HOL4: Overload failwith[local] = ``raise_Failure`` -/
abbrev failwith (s : mlstring) : M α := raise_Failure s



/- HOL4: Overload raise_clash[local] = ``raise_Clash`` -/
abbrev raise_clash (t : term) : M α := raise_Clash t



/- HOL4: Overload handle_clash[local] = ``handle_Clash`` -/
abbrev handle_clash (x : M α) := handle_Clash x



/- HOL4: Definition try_def:
  try f x msg = (f x otherwise failwith msg) -/
def «try» (f : α → M β) (x : α) (msg : mlstring) : M β := otherwise (f x) (failwith msg)



/- HOL4: Definition assoc_def:
  assoc s l =
    case l of
      [] => failwith «not in list»
    | ((x:'a,y:'b)::xs) => if s = x then do return y od else assoc s xs -/
def assoc (s : α) : List (α × β) → M β
  | [] => failwith (mlit "not in list")
  | (x,y)::xs => if s = x then pure y else assoc s xs



/- HOL4: Definition map_def:
  map f l =
    case l of
      [] => return []
    | (h::t) => do h <- f h ;
                   t <- map f t ;
                   return (h::t) od -/
def map (f : α → ml_monadBase.M σ β ε) : List α → ml_monadBase.M σ (List β) ε
  | [] => st_ex_return []
  | h::t => st_ex_bind (f h) fun x => st_ex_bind (map f t) fun l => st_ex_return (x::l)



/- HOL4: Definition forall_def:
  forall p l =
    case l of
      [] => return T
    | (h::t) => do ok <- p h ;
                   if ok then forall p t else return F od -/
def «forall» (p : α → ml_monadBase.M σ Prop ε) : List α → ml_monadBase.M σ Prop ε
  | [] => st_ex_return True
  | h::t => st_ex_bind (p h) fun b => if b then «forall» p t else st_ex_return False



/- HOL4: Definition subset_def:
  subset l1 l2 = EVERY (\t. MEM t l2) l1 -/
def subset (xs ys : List α) := EVERY (fun t => MEM t ys) xs



/- HOL4: Definition types_def:
  types () = get_the_type_constants -/
def types (_ : Unit) : ml_monadBase.M hol_refs (List (mlstring × Nat)) ε := get_the_type_constants



/- HOL4: Definition get_type_arity_def:
  get_type_arity s =
    do l <- get_the_type_constants ; assoc s l od -/
def get_type_arity (s : mlstring) : M Nat := do assoc s (← get_the_type_constants)



/- HOL4: Definition add_def_def:
  add_def d = do defs <- get_the_context ;
                 set_the_context (d::defs) od -/
def add_def (d : update) : ml_monadBase.M hol_refs Unit ε :=
  st_ex_bind get_the_context fun ds => set_the_context (d::ds)



/- HOL4: Definition add_type_def:
  add_type (name,arity) =
    do ok <- can get_type_arity name ;
       if ok then failwith («new_type: » ^ name ^ « has already been declared»)
             else do ts <- get_the_type_constants ;
                     set_the_type_constants ((name,arity)::ts) od od -/
def add_type (p : mlstring × Nat) : M Unit := do
  if ← can get_type_arity p.1 then
    failwith (strcat (strcat (mlit "new_type: ") p.1) (mlit " has already been declared"))
  else set_the_type_constants (p :: (← get_the_type_constants))



/- HOL4: Definition new_type_def:
  new_type (name,arity) =
    do add_type (name,arity);
       add_def (NewType name arity) od -/
def new_type (p : mlstring × Nat) : M Unit := do
  add_type p
  add_def (NewType p.1 p.2)



/- HOL4: Definition mk_type_def:
  mk_type (tyop,args) =
    do arity <- try get_type_arity tyop
         («mk_type: type » ^ tyop ^ « has not been defined»);
       if arity = LENGTH args then
         return (Tyapp tyop args)
       else failwith («mk_type: wrong number of arguments to » ^ tyop)
    od -/
def mk_type (p : mlstring × List type) : M type := do
  let (n,args) := p
  let k ← «try» get_type_arity n (strcat (strcat (mlit "mk_type: type ") n) (mlit " has not been defined"))
  if k = args.length then return Tyapp n args
  else failwith (strcat (mlit "mk_type: wrong number of arguments to ") n)



/- HOL4: Definition mk_vartype_def:
  mk_vartype v = Tyvar v -/
def mk_vartype := Tyvar



/- HOL4: Definition dest_type_def:
  dest_type t =
    case t of
      Tyapp s ty => do return (s,ty) od
    | Tyvar _ => do failwith «dest_type: type variable not a constructor» od -/
def dest_type : type → M (mlstring × List type)
  | Tyapp n ts => pure (n,ts)
  | _ => failwith (mlit "dest_type: type variable not a constructor")



/- HOL4: Definition dest_vartype_def:
  dest_vartype t =
    case t of
      Tyapp _ _ => do failwith «dest_vartype: type constructor not a variable» od
    | Tyvar s => do return s od -/
def dest_vartype : type → M mlstring
  | Tyvar n => pure n
  | _ => failwith (mlit "dest_vartype: type constructor not a variable")



/- HOL4: Definition is_type_def:
  is_type t = case t of Tyapp s ty => T | _ => F -/
def is_type : type → Prop | Tyapp _ _ => True | _ => False



/- HOL4: Definition is_vartype_def:
  is_vartype t = case t of Tyvar _ => T | _ => F -/
def is_vartype : type → Prop | Tyvar _ => True | _ => False



/- HOL4: Definition tyvars_def:
  tyvars x =
    case x of (Tyapp _ args) => itlist union (MAP tyvars args) []
            | (Tyvar tv) => [tv] -/
def tyvars : type → List mlstring
  | Tyapp _ ts => itlist holSyntaxExtra.union (ts.map tyvars) []
  | Tyvar n => [n]



/- HOL4: Definition rev_assocd_def:
  rev_assocd a l d =
    case l of
      [] => d
    | ((x,y)::l) => if y = a then x else rev_assocd a l d -/
def rev_assocd (a : β) : List (α × β) → α → α
  | [], d => d
  | (x,y)::l, d => if y = a then x else rev_assocd a l d



/- HOL4: Definition type_subst_def:
  type_subst i ty =
    case ty of
      Tyapp tycon args =>
         let args' = MAP (type_subst i) args in
         if args' = args then ty else Tyapp tycon args'
    | _ => rev_assocd ty i ty -/
def type_subst (i : List (type × type)) : type → type
  | Tyapp n ts => Tyapp n (ts.map (type_subst i))
  | Tyvar n => rev_assocd (Tyvar n) i (Tyvar n)



/- HOL4: Definition bool_ty_def:
  bool_ty = Tyapp «bool» [] -/
def bool_ty := Tyapp (mlit "bool") []



/- HOL4: Definition mk_fun_ty_def:
  mk_fun_ty ty1 ty2 = Tyapp «fun» [ty1; ty2] -/
def mk_fun_ty (a b : type) := Tyapp (mlit "fun") [a,b]



/- HOL4: Definition aty_def:
  aty = Tyvar «A» -/
def aty := Tyvar (mlit "A")



/- HOL4: Definition bty_def:
  bty = Tyvar «B» -/
def bty := Tyvar (mlit "B")



/- HOL4: Definition constants_def:
  constants () = get_the_term_constants -/
def constants (_ : Unit) : ml_monadBase.M hol_refs (List (mlstring × type)) ε := get_the_term_constants



/- HOL4: Definition get_const_type_def:
  get_const_type s =
    do l <- get_the_term_constants ; assoc s l od -/
def get_const_type (s : mlstring) : M type := do assoc s (← get_the_term_constants)



/- HOL4: Definition type_of_def:
  type_of tm =
    case tm of
      Var _ ty => return ty
    | Const _ ty => return ty
    | Comb s _ => do ty <- type_of s ;
                     x <- dest_type ty ;
                     case x of (_,_::ty1::_) => return ty1
                             | _ => failwith «match»
                  od
    | Abs (Var _ ty) t => do x <- type_of t; return (mk_fun_ty ty x) od
    | _ => failwith «match» -/
def type_of : term → M type
  | Var _ t | Const _ t => pure t
  | Comb s _ => do
    match ← dest_type (← type_of s) with
    | (_, _::t::_) => return t
    | _ => failwith (mlit "match")
  | Abs (Var _ ty) t => do return mk_fun_ty ty (← type_of t)
  | _ => failwith (mlit "match")



/- HOL4: Definition alphavars_def:
  alphavars env tm1 tm2 =
    case env of
      [] => (tm1 = tm2)
    | (t1,t2)::oenv =>
      if t1 = tm1 then t2 = tm2
      else if t2 = tm2 then F
      else alphavars oenv tm1 tm2 -/
def alphavars : List (α × α) → α → α → Prop
  | [], x,y => x = y
  | (a,b)::l, x,y => if a = x then b = y else if b = y then False else alphavars l x y



/- HOL4: Definition raconv_def:
  raconv env tm1 tm2 =
    case (tm1,tm2) of
      (Var _ _, Var _ _) => alphavars env tm1 tm2
    | (Const _ _, Const _ _) => (tm1 = tm2)
    | (Comb s1 t1, Comb s2 t2) => raconv env s1 s2 /\ raconv env t1 t2
    | (Abs v1 t1, Abs v2 t2) =>
       (case (v1,v2) of
          (Var n1 ty1, Var n2 ty2) => (ty1 = ty2) /\
                                      raconv ((v1,v2)::env) t1 t2
        | _ => F)
    | _ => F -/
def raconv (env : List (term × term)) : term → term → Prop
  | x@(Var _ _), y@(Var _ _) => alphavars env x y
  | x@(Const _ _), y@(Const _ _) => x = y
  | Comb s t, Comb a b => raconv env s a ∧ raconv env t b
  | Abs (Var n ty) t, Abs (Var m u) b => ty = u ∧ raconv ((Var n ty,Var m u)::env) t b
  | _,_ => False



/- HOL4: Definition aconv_def:
  aconv tm1 tm2 = raconv [] tm1 tm2 -/
def aconv := raconv []



/- HOL4: Definition is_var_def:
  is_var x = case x of (Var _ _) => T | _ => F -/
def is_var : term → Prop | Var _ _ => True | _ => False



/- HOL4: Definition is_const_def:
  is_const x = case x of (Const _ _) => T | _ => F -/
def is_const : term → Prop | Const _ _ => True | _ => False



/- HOL4: Definition is_abs_def:
  is_abs x = case x of (Abs _ _) => T | _ => F -/
def is_abs : term → Prop | Abs _ _ => True | _ => False



/- HOL4: Definition is_comb_def:
  is_comb x = case x of (Comb _ _) => T | _ => F -/
def is_comb : term → Prop | Comb _ _ => True | _ => False



/- HOL4: Definition mk_var_def:
  mk_var(v,ty) = Var v ty -/
def mk_var (p : mlstring × type) := Var p.1 p.2



/- HOL4: Definition mk_const_def:
  mk_const(name,theta) =
    do uty <- try get_const_type name
         «mk_const: not a constant name» ;
       return (Const name (type_subst theta uty))
    od -/
def mk_const (p : mlstring × List (type × type)) : M term := do
  let t ← «try» get_const_type p.1 (mlit "mk_const: not a constant name")
  return Const p.1 (type_subst p.2 t)



/- HOL4: Definition mk_abs_def:
  mk_abs(bvar,bod) =
    case bvar of
      Var n ty => return (Abs bvar bod)
    | _ => failwith «mk_abs: not a variable» -/
def mk_abs (p : term × term) : M term :=
  if is_var p.1 then pure (Abs p.1 p.2) else failwith (mlit "mk_abs: not a variable")



/- HOL4: Definition mk_comb_def:
  mk_comb(f,a) =
    do tyf <- type_of f ;
       tya <- type_of a ;
       case tyf of
         Tyapp «fun» [ty;_] => if tya = ty then return (Comb f a) else
                                 failwith «mk_comb: types do not agree»
       | _ => failwith «mk_comb: types do not agree»
    od -/
def mk_comb (p : term × term) : M term := do
  let t ← type_of p.1
  let u ← type_of p.2
  match t with
  | Tyapp n [a,_] => if n = mlit "fun" ∧ u = a then return Comb p.1 p.2
                     else failwith (mlit "mk_comb: types do not agree")
  | _ => failwith (mlit "mk_comb: types do not agree")



/- HOL4: Definition dest_var_def:
  dest_var tm = case tm of Var s ty => return (s,ty)
                         | _ => failwith «dest_var: not a variable» -/
def dest_var : term → M (mlstring × type)
  | Var x y => pure (x,y)
  | _ => failwith (mlit "dest_var: not a variable")



/- HOL4: Definition dest_const_def:
  dest_const tm = case tm of Const s ty => return (s,ty)
                           | _ => failwith «dest_const: not a constant» -/
def dest_const : term → M (mlstring × type)
  | Const x y => pure (x,y)
  | _ => failwith (mlit "dest_const: not a constant")



/- HOL4: Definition dest_comb_def:
  dest_comb tm = case tm of Comb f x => return (f,x)
                          | _ => failwith «dest_comb: not a combination» -/
def dest_comb : term → M (term × term)
  | Comb x y => pure (x,y)
  | _ => failwith (mlit "dest_comb: not a combination")



/- HOL4: Definition dest_abs_def:
  dest_abs tm = case tm of Abs v b => return (v,b)
                         | _ => failwith «dest_abs: not an abstraction» -/
def dest_abs : term → M (term × term)
  | Abs x y => pure (x,y)
  | _ => failwith (mlit "dest_abs: not an abstraction")



/- HOL4: Definition freesl_def:
  freesl tml = itlist (union o frees) tml [] -/
def freesl (ts : List term) := itlist (holSyntaxExtra.union ∘ frees) ts []



/- HOL4: Definition freesin_def:
  freesin acc tm =
    case tm of
      Var _ _ => MEM tm acc
    | Const _ _ => T
    | Abs bv bod => freesin (bv::acc) bod
    | Comb s t => freesin acc s /\ freesin acc t -/
def freesin (acc : List term) : term → Prop
  | t@(Var _ _) => MEM t acc
  | Const _ _ => True
  | Abs v t => freesin (v::acc) t
  | Comb s t => freesin acc s ∧ freesin acc t



/- HOL4: Definition type_vars_in_term_def:
  type_vars_in_term tm =
    case tm of
      Var _ ty   => tyvars ty
    | Const _ ty => tyvars ty
    | Comb s t   => union (type_vars_in_term s) (type_vars_in_term t)
    | Abs v t    => union (type_vars_in_term v) (type_vars_in_term t) -/
def type_vars_in_term : term → List mlstring
  | Var _ t | Const _ t => tyvars t
  | Comb s t | Abs s t => holSyntaxExtra.union (type_vars_in_term s) (type_vars_in_term t)

/- HOL4: Definition vsubst_aux_def:
  vsubst_aux ilist tm =
    case tm of
      Var _ _ => rev_assocd tm ilist tm
    | Const _ _ => tm
    | Comb s t => let s' = vsubst_aux ilist s in
                  let t' = vsubst_aux ilist t in
                    Comb s' t'
    | Abs v s  => if ~is_var v then tm else
                  let ilist' = FILTER (\(t,x). x <> v) ilist in
                  if ilist' = [] then tm else
                  let s' = vsubst_aux ilist' s in
                  (* if s' = s then tm else --- commented out becuase it doesn't
                                             seem to fit Harrison's formalisation *)
                  if EXISTS (\(t,x). vfree_in v t /\ vfree_in x s) ilist'
                  then let v' = variant [s'] v in
                         Abs v' (vsubst_aux ((v',v)::ilist') s)
                  else Abs v s' -/
def vsubst_aux (i : List (term × term)) : term → term
  | x@(Var _ _) => rev_assocd x i x
  | Const n t => Const n t
  | Comb a b => Comb (vsubst_aux i a) (vsubst_aux i b)
  | Abs v s =>
    if ¬ is_var v then Abs v s else
    let j := FILTER (fun p => p.2 ≠ v) i
    if j = [] then Abs v s else
    let b := vsubst_aux j s
    if EXISTS (fun p => vfree_in v p.1 ∧ vfree_in p.2 s) j then
      let w := variant [b] v
      Abs w (vsubst_aux ((w,v)::j) s)
    else Abs v b



/- HOL4: Definition vsubst_def:
  vsubst theta tm =
    if theta = [] then return tm else
    do ok <- forall (\(t,x). do ty <- type_of t ;
                                vty <- dest_var x ;
                                return (ty = SND vty) od) theta ;
       if ok
       then return (vsubst_aux theta tm)
       else failwith «vsubst: Bad substitution list» od -/
def vsubst (i : List (term × term)) (t : term) : M term := do
  if i = [] then return t
  let ok ← «forall» (fun (a,x) => (do
    let u ← type_of a
    let v ← dest_var x
    return u = v.2 : M Prop)) i
  if ok then return vsubst_aux i t
  else failwith (mlit "vsubst: Bad substitution list")



/- HOL4: Definition my_term_size_def:
  (my_term_size (Var _ _) = 1:num) /\
  (my_term_size (Const _ _) = 1) /\
  (my_term_size (Comb s1 s2) = 1 + my_term_size s1 + my_term_size s2) /\
  (my_term_size (Abs s1 s2) = 1 + my_term_size s1 + my_term_size s2) -/
def my_term_size : term → Nat
  | Var _ _ | Const _ _ => 1
  | Comb s t | Abs s t => 1 + my_term_size s + my_term_size t

namespace Aux
theorem rev_size (x : term) (i : List (term × term))
    (h : ∀ p ∈ i, my_term_size p.1 = 1) :
    my_term_size (rev_assocd x i x) = 1 ∨ rev_assocd x i x = x := by
  induction i with
  | nil => exact Or.inr rfl
  | cons p l ih =>
    rcases p with ⟨a,b⟩
    rw [rev_assocd]
    split
    · exact Or.inl (h _ (List.mem_cons_self ..))
    · exact ih (fun p hp => h p (List.mem_cons_of_mem _ hp))

theorem filter_size (i : List (term × term)) (f : term × term → Prop)
    (h : ∀ p ∈ i, my_term_size p.1 = 1) :
    ∀ p ∈ FILTER f i, my_term_size p.1 = 1 := by
  induction i with
  | nil => simp [FILTER]
  | cons a l ih =>
    specialize ih (fun p hp => h p (List.mem_cons_of_mem _ hp))
    rw [FILTER]
    split
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact h _ (List.mem_cons_self ..)
      · exact ih p hp
    · exact ih

theorem subst_size (t : term) (i : List (term × term))
    (h : ∀ p ∈ i, my_term_size p.1 = 1) : my_term_size (vsubst_aux i t) = my_term_size t := by
  induction t generalizing i with
  | Var n u =>
    rw [vsubst_aux]
    rcases rev_size (Var n u) i h with a|a
    · exact a
    · rw [a]
  | Const => rfl
  | Comb a b ha hb => simp only [vsubst_aux, my_term_size, ha i h, hb i h]
  | Abs v t _ ih =>
    rw [vsubst_aux]
    split
    · rfl
    next hv =>
      have hw (b : term) : my_term_size (variant [b] v) = 1 ∧ my_term_size v = 1 := by
        cases v <;> simp [is_var, variant_vsubst_thm, my_term_size] at hv ⊢
      dsimp only
      split
      · rfl
      · skip
        have hj := filter_size i (fun p => p.2 ≠ v) h
        split
        · skip
          rw [my_term_size, my_term_size, ih _ (by
            intro p hp
            rcases List.mem_cons.mp hp with rfl | hp
            · exact (hw _).1
            · exact hj p hp), (hw _).1, (hw t).2]
        · rw [my_term_size, my_term_size, ih _ hj]
end Aux



/- HOL4: Definition inst_aux_def:
  (inst_aux (env:(term # term) list) tyin tm) =
    case tm of
      Var n ty   => let ty' = type_subst tyin ty in
                    let tm' = if ty' = ty then tm else Var n ty' in
                    if rev_assocd tm' env tm = tm then return tm'
                    else raise_clash tm'
    | Const c ty => let ty' = type_subst tyin ty in
                    if ty' = ty then return tm else return (Const c ty')
    | Comb f x   => do f' <- inst_aux env tyin f ;
                       x' <- inst_aux env tyin x ;
                       if (f = f') /\ (x = x') then return tm
                                               else return (Comb f' x') od
    | Abs y t    => do (y':term) <- inst_aux [] tyin y ;
                       env' <- return ((y,y')::env) ;
                       handle_clash
                        (do t' <- inst_aux env' tyin t ;
                            if (y = y') /\ (t = t')
                              then return tm
                              else return (Abs y' t') od)
                        (\w'.
                         if w' <> y' then raise_clash w' else
                         do temp <- inst_aux [] tyin t ;
                            y' <- return (variant (frees temp) y') ;
                            (v1,ty') <- dest_var y' ;
                            (v2,ty) <- dest_var y ;
                            t' <- inst_aux ((Var v1 ty,Var v1 ty')::env) tyin
                                    (vsubst_aux [(Var v1 ty,y)] t) ;
                            return (Abs y' t') od)
                    od -/
def inst_aux (env : List (term × term)) (i : List (type × type)) (tm : term) : M term :=
  match tm with
  | Var n ty =>
    let w := Var n (type_subst i ty)
    if rev_assocd w env (Var n ty) = Var n ty then pure w else raise_Clash w
  | Const n ty => pure (Const n (type_subst i ty))
  | Comb f x => do
    let a ← inst_aux env i f
    let b ← inst_aux env i x
    return Comb a b
  | Abs y t => do
    let z ← inst_aux [] i y
    handle_Clash (do return Abs z (← inst_aux ((y,z)::env) i t)) (fun w => do
      if w ≠ z then raise_Clash w else
      let temp ← inst_aux [] i t
      let v := variant (frees temp) z
      let (n,u) ← dest_var v
      let (_,ty) ← dest_var y
      let b ← inst_aux ((Var n ty,Var n u)::env) i (vsubst_aux [(Var n ty,y)] t)
      return Abs v b)
termination_by my_term_size tm
decreasing_by
  all_goals simp only [my_term_size]
  all_goals try omega
  rw [Aux.subst_size _ _ (by simp [my_term_size])]
  omega



/- HOL4: Definition inst_def:
  inst tyin tm = if tyin = [] then return tm else inst_aux [] tyin tm -/
def inst (i : List (type × type)) (t : term) : M term :=
  if i = [] then pure t else inst_aux [] i t

/- HOL4: Definition rator_def:
  rator tm =
    case tm of
      Comb l r => return l
    | _ => failwith «rator: Not a combination» -/
def rator : term → M term
  | Comb l _ => pure l
  | _ => failwith (mlit "rator: Not a combination")



/- HOL4: Definition rand_def:
  rand tm =
    case tm of
      Comb l r => return r
    | _ => failwith «rand: Not a combination» -/
def rand : term → M term
  | Comb _ r => pure r
  | _ => failwith (mlit "rand: Not a combination")



/- HOL4: Definition safe_mk_eq_def:
  safe_mk_eq l r =
  do
    ty <- type_of l;
    return (Comb (Comb (Const «=» (Tyapp «fun» [ty; Tyapp «fun» [ty;bool_ty]])) l) r)
  od -/
def safe_mk_eq (l r : term) : M term := do
  let t ← type_of l
  return Comb (Comb (holSyntax.Equal t) l) r



/- HOL4: Definition mk_eq_def:
  mk_eq (l,r) =
    try (\(l,r).
           do ty <- type_of l ;
              eq <- mk_const(«=»,[]) ;
              eq_tm <- inst [(ty,aty)] eq ;
              t <- mk_comb(eq_tm,l) ;
              t <- mk_comb(t,r) ;
              return t
           od) (l,r) «mk_eq» -/
def mk_eq (p : term × term) : M term :=
  «try» (fun (l,r) => do
    let ty ← type_of l
    let e ← mk_const (mlit "=",[])
    let e' ← inst [(ty,aty)] e
    let a ← mk_comb (e',l)
    mk_comb (a,r)) p (mlit "mk_eq")



/- HOL4: Definition dest_eq_def:
  dest_eq tm =
    case tm of
      Comb (Comb (Const «=» _) l) r => return (l,r)
    | _ => failwith «dest_eq» -/
def dest_eq : term → M (term × term)
  | Comb (Comb (Const n _) l) r =>
    if n = mlit "=" then pure (l,r) else failwith (mlit "dest_eq")
  | _ => failwith (mlit "dest_eq")



/- HOL4: Definition is_eq_def:
  is_eq tm =
    case tm of
      Comb (Comb (Const «=» _) l) r => T
    | _ => F -/
def is_eq : term → Prop
  | Comb (Comb (Const n _) _) _ => n = mlit "="
  | _ => False



/- HOL4: Definition dest_thm_def:
  dest_thm (Sequent asl c) = (asl,c) -/
def dest_thm : thm → List term × term | Sequent h c => (h,c)



/- HOL4: Definition hyp_def:
  hyp (Sequent asl c) = asl -/
def hyp : thm → List term | Sequent h _ => h



/- HOL4: Definition concl_def:
  concl (Sequent asl c) = c -/
def concl : thm → term | Sequent _ c => c



/- HOL4: Definition REFL_def:
  REFL tm = do eq <- safe_mk_eq tm tm; return (Sequent [] eq) od -/
def REFL (t : term) : M thm := do return Sequent [] (← safe_mk_eq t t)

/- HOL4: TRANS (Sequent asl1 c1) (Sequent asl2 c2) =
    case (c1,c2) of
      (Comb eql m1, Comb (Comb (Const «=» _) m2) r) =>
        (case eql of
           (Comb (Const «=» _) l) =>
            if aconv m1 m2 then return (Sequent (term_union asl1 asl2) (Comb eql r))
            else failwith «TRANS»
         | _ => failwith «TRANS»)
    | _ => failwith «TRANS» -/
def TRANS : thm → thm → M thm
  | Sequent h (Comb (Comb (Const n ty) l) m), Sequent k (Comb (Comb (Const a _) b) r) =>
    if n = mlit "=" ∧ a = mlit "=" ∧ aconv m b then
      pure (Sequent (term_union h k) (Comb (Comb (Const n ty) l) r))
    else failwith (mlit "TRANS")
  | _,_ => failwith (mlit "TRANS")



/- HOL4: Definition SYM_def:
  SYM (Sequent asl eq) =
    case eq of
      Comb (Comb (Const «=» t) l) r =>
        return (Sequent asl (Comb (Comb (Const «=» t) r) l))
    | _ => failwith «SYM» -/
def SYM : thm → M thm
  | Sequent h (Comb (Comb (Const n ty) l) r) =>
    if n = mlit "=" then pure (Sequent h (Comb (Comb (Const n ty) r) l))
    else failwith (mlit "SYM")
  | _ => failwith (mlit "SYM")



/- HOL4: Definition PROVE_HYP_def:
  PROVE_HYP (Sequent asl1 c1) (Sequent asl2 c2) =
    return (Sequent (term_union asl2 (term_remove c2 asl1)) c1) -/
def PROVE_HYP : thm → thm → ml_monadBase.M σ thm ε
  | Sequent h p, Sequent k q => st_ex_return (Sequent (term_union k (term_remove q h)) p)



/- HOL4: Definition list_to_hypset_def:
  (list_to_hypset [] a = a) ∧
  (list_to_hypset (h::hs) a =
   list_to_hypset hs (term_union [h] a)) -/
def list_to_hypset : List term → List term → List term
  | [],a => a
  | h::t,a => list_to_hypset t (term_union [h] a)



/- HOL4: Definition ALPHA_THM_def:
  ALPHA_THM (Sequent h c) (h',c') =
  if aconv c c' then
    let h' = list_to_hypset h' [] in
    if EVERY (λx. EXISTS (aconv x) h') h then
      do
        tys <- map type_of h';
        if EVERY (λty. ty = bool_ty) tys then
          return (Sequent h' c')
        else failwith «ALPHA_THM»
      od
    else failwith «ALPHA_THM»
  else failwith «ALPHA_THM» -/
def ALPHA_THM : thm → List term × term → M thm
  | Sequent h c, (xs,p) => do
    let k := list_to_hypset xs []
    if aconv c p ∧ EVERY (fun x => EXISTS (aconv x) k) h then
      let ts ← map type_of k
      if EVERY (fun t => t = bool_ty) ts then return Sequent k p
      else failwith (mlit "ALPHA_THM")
    else failwith (mlit "ALPHA_THM")

/- HOL4: MK_COMB (Sequent asl1 c1,Sequent asl2 c2) =
   case (c1,c2) of
     (Comb (Comb (Const «=» _) l1) r1, Comb (Comb (Const «=» _) l2) r2) =>
       do r1_ty <- type_of r1;
          (case r1_ty of
             Tyapp «fun» [ty;_] =>
               do
                 r2_ty <- type_of r2;
                 if r2_ty = ty then
                   do
                     eq <- safe_mk_eq (Comb l1 l2) (Comb r1 r2);
                     return (Sequent (term_union asl1 asl2) eq)
                   od
                 else failwith «MK_COMB: types do not agree»
               od
           | _ => failwith «MK_COMB: types do not agree»)
       od
   | _ => failwith «MK_COMB: not both equations» -/
def MK_COMB : thm × thm → M thm
  | (Sequent h (Comb (Comb (Const n _) l) r), Sequent k (Comb (Comb (Const m _) a) b)) => do
    if n ≠ mlit "=" ∨ m ≠ mlit "=" then failwith (mlit "MK_COMB: not both equations") else
    match ← type_of r with
    | Tyapp s [t,_] =>
      if s ≠ mlit "fun" then failwith (mlit "MK_COMB: types do not agree") else
      if (← type_of b) = t then
        return Sequent (term_union h k) (← safe_mk_eq (Comb l a) (Comb r b))
      else failwith (mlit "MK_COMB: types do not agree")
    | _ => failwith (mlit "MK_COMB: types do not agree")
  | _ => failwith (mlit "MK_COMB: not both equations")



/- HOL4: Definition ABS_def:
  ABS v (Sequent asl c) =
    case (v,c) of
      (Var _ _, Comb (Comb (Const «=» _) l) r) =>
        if EXISTS (vfree_in v) asl
        then failwith «ABS: variable is free in assumptions»
        else do eq <- safe_mk_eq (Abs v l) (Abs v r) ;
                return (Sequent asl eq) od
    | _ => failwith «ABS: not an equation» -/
def ABS : term → thm → M thm
  | v@(Var _ _), Sequent h (Comb (Comb (Const n _) l) r) => do
    if n ≠ mlit "=" then failwith (mlit "ABS: not an equation")
    else if EXISTS (vfree_in v) h then failwith (mlit "ABS: variable is free in assumptions")
    else return Sequent h (← safe_mk_eq (Abs v l) (Abs v r))
  | _,_ => failwith (mlit "ABS: not an equation")



/- HOL4: Definition BETA_def:
  BETA tm =
    case tm of
      Comb (Abs v bod) arg =>
        if arg = v then do eq <- safe_mk_eq tm bod ; return (Sequent [] eq) od
        else failwith «BETA: not a trivial beta-redex»
    | _ => failwith «BETA: not a trivial beta-redex» -/
def BETA : term → M thm
  | t@(Comb (Abs v b) x) => do
    if x = v then return Sequent [] (← safe_mk_eq t b)
    else failwith (mlit "BETA: not a trivial beta-redex")
  | _ => failwith (mlit "BETA: not a trivial beta-redex")



/- HOL4: Definition ASSUME_def:
  ASSUME tm =
    do ty <- type_of tm ;
       if ty = bool_ty then return (Sequent [tm] tm)
       else failwith «ASSUME: not a proposition» od -/
def ASSUME (t : term) : M thm := do
  if (← type_of t) = bool_ty then return Sequent [t] t
  else failwith (mlit "ASSUME: not a proposition")



/- HOL4: Definition EQ_MP_def:
  EQ_MP (Sequent asl1 eq) (Sequent asl2 c) =
    case eq of
      Comb (Comb (Const «=» _) l) r =>
        if aconv l c then return (Sequent (term_union asl1 asl2) r)
                     else failwith «EQ_MP»
    | _ => failwith «EQ_MP» -/
def EQ_MP : thm → thm → M thm
  | Sequent h (Comb (Comb (Const n _) l) r), Sequent k c =>
    if n = mlit "=" ∧ aconv l c then pure (Sequent (term_union h k) r)
    else failwith (mlit "EQ_MP")
  | _,_ => failwith (mlit "EQ_MP")



/- HOL4: Definition DEDUCT_ANTISYM_RULE_def:
  DEDUCT_ANTISYM_RULE (Sequent asl1 c1) (Sequent asl2 c2) =
    let asl1' = term_remove c2 asl1 in
    let asl2' = term_remove c1 asl2 in
      do eq <- safe_mk_eq c1 c2 ;
         return (Sequent (term_union asl1' asl2') eq) od -/
def DEDUCT_ANTISYM_RULE : thm → thm → M thm
  | Sequent h p, Sequent k q => do
    return Sequent (term_union (term_remove q h) (term_remove p k)) (← safe_mk_eq p q)



/- HOL4: Definition image_def:
  image f l =
  case l of
    [] => return l
  | (h::t) => do h' <- f h ;
                 t' <- image f t ;
                 return ( if (h' = h) ∧ (t' = t) then l
                          else term_union [h'] t' ) od -/
def image (f : term → ml_monadBase.M σ term ε) : List term → ml_monadBase.M σ (List term) ε
  | [] => st_ex_return []
  | h::t => st_ex_bind (f h) fun a => st_ex_bind (image f t) fun b =>
    st_ex_return (if a = h ∧ b = t then h::t else term_union [a] b)



/- HOL4: Definition INST_TYPE_def:
  INST_TYPE theta (Sequent asl c) =
    let inst_fun = inst theta in
      do l <- image inst_fun asl ;
         x <- inst_fun c ;
         return (Sequent l x) od -/
def INST_TYPE (i : List (type × type)) : thm → M thm
  | Sequent h p => do
    let k ← image (inst i) h
    return Sequent k (← inst i p)



/- HOL4: Definition INST_def:
  INST theta (Sequent asl c) =
    let inst_fun = vsubst theta in
      do l <- image inst_fun asl ;
         x <- inst_fun c ;
         return (Sequent l x) od -/
def INST (i : List (term × term)) : thm → M thm
  | Sequent h p => do
    let k ← image (vsubst i) h
    return Sequent k (← vsubst i p)



/- HOL4: Definition axioms_def:
  axioms () = get_the_axioms -/
def axioms (_ : Unit) : ml_monadBase.M hol_refs (List thm) ε := get_the_axioms



/- HOL4: Definition new_axiom_def:
  new_axiom tm =
    do ty <- type_of tm ;
       if ty = bool_ty then
         do th <- return (Sequent [] tm) ;
            ax <- get_the_axioms ;
            set_the_axioms (th :: ax) ;
            add_def (NewAxiom tm) ;
            return th od
       else
         failwith «new_axiom: Not a proposition»
    od -/
def new_axiom (t : term) : M thm := do
  if (← type_of t) = bool_ty then
    let th := Sequent [] t
    set_the_axioms (th :: (← get_the_axioms))
    add_def (NewAxiom t)
    return th
  else failwith (mlit "new_axiom: Not a proposition")



/- HOL4: Definition first_dup_def:
  first_dup ls acc =
  case ls of
  | [] => NONE
  | (h::t) =>
    if MEM h acc then SOME h else first_dup t (h::acc) -/
def first_dup : List α → List α → Option α
  | [],_ => none
  | h::t,a => if MEM h a then some h else first_dup t (h::a)



/- HOL4: Definition add_constants_def:
  add_constants ls =
    do cs <- get_the_term_constants ;
       case first_dup (MAP FST ls) (MAP FST cs) of
       | SOME name => failwith («add_constants: » ^ name ^ « appears twice or has already been declared»)
       | NONE => set_the_term_constants (ls++cs) od -/
def add_constants (ls : List (mlstring × type)) : M Unit := do
  let cs ← get_the_term_constants
  match first_dup (ls.map Prod.fst) (cs.map Prod.fst) with
  | some n => failwith (strcat (strcat (mlit "add_constants: ") n)
      (mlit " appears twice or has already been declared"))
  | none => set_the_term_constants (ls ++ cs)



/- HOL4: Definition new_specification_def:
  new_specification (Sequent eqs p) =
    do eqs <-
         map (\e. do (l,r) <- dest_eq e;
                     (s,ty) <- dest_var l;
                     if ~(freesin [] r) then
                       failwith («new_specification: witness for » ^ s ^ « not closed»)
                     else if ~(subset (type_vars_in_term r) (tyvars ty)) then
                       failwith («new_specification: type variables for » ^ s ^ « not contained in the type»)
                     else return ((s,ty),r) od) eqs ;
       let vars = MAP FST eqs in
       if ~(freesin (MAP (UNCURRY Var) vars) p) then
         failwith «new_specification: specification not closed by the definitions»
       else do
         add_constants vars ;
         add_def (ConstSpec (MAP (\((s,ty),r). (s,r)) eqs) p) ;
         let ilist = MAP (\(s,ty). (Const s ty, Var s ty)) vars in
         let p = vsubst_aux ilist p in
         return (Sequent [] p) od od -/
def new_specification : thm → M thm
  | Sequent eqs p => do
    let es ← map (fun e => (do
      let (l,r) ← dest_eq e
      let (s,t) ← dest_var l
      if ¬ freesin [] r then
        failwith (strcat (strcat (mlit "new_specification: witness for ") s) (mlit " not closed"))
      else if ¬ subset (type_vars_in_term r) (tyvars t) then
        failwith (strcat (strcat (mlit "new_specification: type variables for ") s)
          (mlit " not contained in the type"))
      else return ((s,t),r) : M ((mlstring × type) × term))) eqs
    let vs := es.map Prod.fst
    if ¬ freesin (vs.map mk_var) p then
      failwith (mlit "new_specification: specification not closed by the definitions")
    else
      add_constants vs
      add_def (ConstSpec (es.map fun ((s,_),r) => (s,r)) p)
      return Sequent [] (vsubst_aux (vs.map fun (s,t) => (Const s t,Var s t)) p)



/- HOL4: Definition new_constant_def:
  new_constant (name,ty) =
    do add_constants [(name,ty)] ;
       add_def (NewConst name ty) od -/
def new_constant (p : mlstring × type) : M Unit := do
  add_constants [p]
  add_def (NewConst p.1 p.2)



/- HOL4: Definition new_basic_definition_def:
  new_basic_definition tm = do th <- ASSUME tm ; new_specification th od -/
def new_basic_definition (t : term) : M thm := do new_specification (← ASSUME t)



/- HOL4: Definition new_basic_type_definition_def:
  new_basic_type_definition (tyname, absname, repname, thm) =
    case thm of (Sequent asl c) =>
    do ok0 <- can get_type_arity tyname ;
       ok1 <- can get_const_type absname ;
       ok2 <- can get_const_type repname ;
    if ok0 then failwith «new_basic_type_definition: Type already defined» else
    if ok1 \/ ok2 then failwith «new_basic_type_definition: Constant(s) already in use» else
    if absname = repname then failwith «new_basic_type_definition: Constants must be distinct» else
    if ~(asl = []) then
      failwith «new_basic_type_definition: Assumptions in theorem» else
    do (P,x) <- try dest_comb c «new_basic_type_definition: Not a combination» ;
    if ~(freesin [] P) then
      failwith «new_basic_type_definition: Predicate is not closed» else
    let tyvars = MAP Tyvar (MAP implode (sort string_le (MAP explode (type_vars_in_term P)))) in
    do rty <- type_of x ;
       add_type (tyname, LENGTH tyvars) ;
       aty <- mk_type(tyname,tyvars) ;
       add_constants[(absname,mk_fun_ty rty aty);(repname,mk_fun_ty aty rty)] ;
       add_def (TypeDefn tyname P absname repname) ;
       rep <- mk_const(repname,[]) ;
       abs <- mk_const(absname,[]) ;
       a <- return (mk_var(«a»,aty)) ;
       r <- return (mk_var(«r»,rty)) ;
       x1 <- mk_comb(rep,a) ;
       eq1 <- safe_mk_eq (Comb abs x1) a ;
       y1 <- mk_comb(abs,r) ;
       y2 <- mk_comb(rep,y1) ;
       eq2 <- safe_mk_eq y2 r ;
       eq3 <- safe_mk_eq (Comb P r) eq2 ;
       return (Sequent [] eq1, Sequent [] eq3) od od od -/
def new_basic_type_definition : mlstring × mlstring × mlstring × thm → M (thm × thm)
  | (n,u,v,Sequent h c) => do
    let b ← can get_type_arity n
    let d ← can get_const_type u
    let e ← can get_const_type v
    if b then failwith (mlit "new_basic_type_definition: Type already defined")
    else if d ∨ e then failwith (mlit "new_basic_type_definition: Constant(s) already in use")
    else if u = v then failwith (mlit "new_basic_type_definition: Constants must be distinct")
    else if h ≠ [] then failwith (mlit "new_basic_type_definition: Assumptions in theorem")
    else
      let (p,x) ← «try» dest_comb c (mlit "new_basic_type_definition: Not a combination")
      if ¬ freesin [] p then failwith (mlit "new_basic_type_definition: Predicate is not closed")
      else
        let vs := (mllist.sort string_le ((type_vars_in_term p).map explode)).map (Tyvar ∘ implode)
        let rt ← type_of x
        add_type (n,vs.length)
        let at' ← mk_type (n,vs)
        add_constants [(u,mk_fun_ty rt at'),(v,mk_fun_ty at' rt)]
        add_def (TypeDefn n p u v)
        let rep ← mk_const (v,[])
        let abs ← mk_const (u,[])
        let a := mk_var (mlit "a",at')
        let r := mk_var (mlit "r",rt)
        let x1 ← mk_comb (rep,a)
        let eq1 ← safe_mk_eq (Comb abs x1) a
        let y1 ← mk_comb (abs,r)
        let y2 ← mk_comb (rep,y1)
        let eq2 ← safe_mk_eq y2 r
        let eq3 ← safe_mk_eq (Comb p r) eq2
        return (Sequent [] eq1,Sequent [] eq3)



/- HOL4: Definition context_def:
  context () = get_the_context -/
def context (_ : Unit) : ml_monadBase.M hol_refs (List update) ε := get_the_context

/- HOL4: !xs p. EXISTS p xs ==> ?x. MEM x xs /\ p x -/
theorem EXISTS_IMP {α : Type} :
    ∀ (xs : List α) (p : α → Prop), EXISTS p xs → ∃ x, MEM x xs ∧ p x := by
  intro xs p
  exact (Aux.PartA.existsMem ..).mp

/- HOL4: !y z x. MEM x (subtract y z) = (MEM x y /\ ~MEM x z) -/
theorem MEM_subtract {α : Type} :
    ∀ (y z : List α) x, MEM x (subtract y z) ↔ MEM x y ∧ ¬ MEM x z := by
  intro y z x
  exact Aux.PartA.filterMem ..

/- HOL4: !(t:term) x v. vfree_in (Var v ty) x ==> MEM (Var v ty) (frees x) -/
theorem vfree_in_IMP (ty : holSyntax.type) :
    ∀ (_t : term) x v, vfree_in (Var v ty) x → MEM (Var v ty) (frees x) := by
  intro _ x v
  induction x with
  | Var => simp [vfree_in, frees, MEM, eq_comm]
  | Const => simp [vfree_in]
  | Comb s t ih ik =>
    rw [vfree_in, frees, MEM_union]
    exact Or.imp ih ik
  | Abs b t _ ih =>
    rw [vfree_in, frees, MEM_subtract]
    exact fun h => ⟨ih h.2, by simpa [MEM] using h.1⟩

/- HOL4: !avoid t. my_term_size (variant avoid t) = my_term_size t -/
theorem my_term_size_variant :
    ∀ avoid t, my_term_size (variant avoid t) = my_term_size t := by
  intro avoid t
  induction t using holSyntaxExtra.variant.induct avoid <;> rename_i h <;>
    rw [variant] <;> simp_all [my_term_size, is_var]

/- HOL4: !avoid t. is_var (variant avoid t) = is_var t -/
theorem is_var_variant :
    ∀ avoid t, is_var (variant avoid t) ↔ is_var t := by
  intro avoid t
  induction t using holSyntaxExtra.variant.induct avoid <;> rename_i h <;>
    rw [variant] <;> simp_all [my_term_size, is_var]

/- HOL4: !t. 0 < my_term_size t -/
theorem ZERO_LT_term_size : ∀ t, 0 < my_term_size t := by
  intro t
  cases t <;> simp only [my_term_size] <;> omega

end holKernel
