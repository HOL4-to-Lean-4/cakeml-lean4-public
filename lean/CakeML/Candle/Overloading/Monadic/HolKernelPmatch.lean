import CakeML.Candle.Overloading.Monadic.HolKernel
import CakeML.Prelude.PatternMatches
import CakeML.Aux.M15PartC.Patterns
import CakeML.Aux.M15PartC.KernelPatterns

noncomputable section
open Classical
namespace overloading_holKernelPmatch
open HOL mlstring overloading_holSyntax overloading_holKernel ml_monadBase

open overloading_holSyntaxExtra (vfree_in)

/- HOL4: (((FST x = (a:'a)) /\ (SND x = (b:'b))) = (x = (a, b))) -/
theorem PAIR_EQ_COLLAPSE {α β : Type} [Nonempty α] [Nonempty β]
    (x : α × β) (a : α) (b : β) :
    (x.1 = a ∧ x.2 = b) ↔ x = (a,b) := by
  constructor
  · rintro ⟨h1,h2⟩
    exact Prod.ext h1 h2
  · intro h
    exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩

/- HOL4: ^(rhs(concl(SPEC_ALL holSyntaxTheory.codomain_raw))) =
    pmatch ty of Tyapp n (y::x::xs) => x | _ => ty -/
theorem codomain_PMATCH (ty : type) :
    (match ty with
     | Tyapp _ (_::x::_) => x
     | _ => ty) =
      PMATCH ty
        [PMATCH_ROW (fun (n,y,x,xs) => Tyapp n (y::x::xs)) (fun _ => True) (fun (n,y,x,xs) => x),
         PMATCH_ROW id (fun _ => True) (fun _ => ty)] := by
  cases ty with
  | Tyvar n =>
    simp only [PMATCH, Aux.M15PartC.row_id]
    unfold PMATCH_ROW PMATCH_ROW_COND
    simp [Aux.M15PartC.option_some_false]
  | Tyapp n ts =>
    cases ts with
    | nil =>
      simp only [PMATCH, Aux.M15PartC.row_id]
      unfold PMATCH_ROW PMATCH_ROW_COND
      simp [Aux.M15PartC.option_some_false]
    | cons y ts =>
      cases ts with
      | nil =>
        simp only [PMATCH, Aux.M15PartC.row_id]
        unfold PMATCH_ROW PMATCH_ROW_COND
        simp [Aux.M15PartC.option_some_false]
      | cons x xs =>
        simp only [PMATCH, Aux.M15PartC.row_id]
        unfold PMATCH_ROW PMATCH_ROW_COND
        simp only [type.Tyapp.injEq, List.cons.injEq, and_true, and_assoc]
        simp only [← Prod.mk.injEq, Aux.M15PartC.option_some_singleton,
          Option.map_some, Option.getD_some]

/- HOL4: ^(rhs(concl(SPEC_ALL rev_assocd_def))) =
    pmatch l of
       (x,y)::l1 => if y = a then x else rev_assocd a l1 d
     | _ => d -/
theorem rev_assocd_PMATCH {α β : Type} [Nonempty α] [Nonempty β]
    (a : β) (l : List (α × β)) (d : α) :
    (match l with
     | [] => d
     | (x,y)::l' => if y = a then x else rev_assocd a l' d) =
      PMATCH l
        [PMATCH_ROW (fun (x,y,l1) => (x,y)::l1) (fun _ => True) (fun (x,y,l1) => if y = a then x else rev_assocd a l1 d),
         PMATCH_ROW id (fun _ => True) (fun _ => d)] := by
  cases l with
  | nil =>
    simp only [PMATCH, Aux.M15PartC.row_id]
    unfold PMATCH_ROW PMATCH_ROW_COND
    simp [Aux.M15PartC.option_some_false]
  | cons p ps =>
    rcases p with ⟨x,y⟩
    simp only [PMATCH, Aux.M15PartC.row_id]
    unfold PMATCH_ROW PMATCH_ROW_COND
    simp only [List.cons.injEq, Prod.mk.injEq, and_true, and_assoc]
    simp only [← Prod.mk.injEq, Aux.M15PartC.option_some_singleton,
      Option.map_some, Option.getD_some]

/- HOL4: ^(rhs(concl(SPEC_ALL type_of_def))) =
    pmatch tm of
    | Var _ ty => return ty
    | Const _ ty => return ty
    | Comb s _
        => do ty <- type_of s ;
              x <- dest_type ty ;
              pmatch x of | (_,_::ty1::_) => return ty1
                        | _ => failwith «match»
           od
    | Abs (Var _ ty) t
        => do x <- type_of t; mk_fun_ty ty x od
    | _ => failwith «match» -/
theorem type_of_PMATCH (tm : term) :
    (match tm with
     | Var _ ty | Const _ ty => st_ex_return ty
     | Comb s _ =>
       st_ex_bind (type_of s) (fun ty =>
         st_ex_bind (dest_type ty) (fun x =>
           match x with
           | (_, _::ty1::_) => st_ex_return ty1
           | _ => failwith (mlit "match")))
     | Abs (Var _ ty) t => st_ex_bind (type_of t) (fun x => mk_fun_ty ty x)
     | _ => failwith (mlit "match")) =
      PMATCH tm
        [PMATCH_ROW (fun (w0,ty) => Var w0 ty) (fun _ => True) (fun (w0,ty) => st_ex_return ty),
         PMATCH_ROW (fun (w0,ty) => Const w0 ty) (fun _ => True) (fun (w0,ty) => st_ex_return ty),
         PMATCH_ROW (fun (s,w0) => Comb s w0) (fun _ => True)
           (fun (s,w0) =>
              st_ex_bind (type_of s)
                (fun ty =>
                   st_ex_bind (dest_type ty)
                     (fun x =>
                        PMATCH x
                          [PMATCH_ROW (fun (w0,w1,ty1,w2) => (w0,w1::ty1::w2)) (fun _ => True)
                             (fun (w0,w1,ty1,w2) => st_ex_return ty1),
                           PMATCH_ROW id (fun _ => True) (fun _ => raise_Fail (mlit "match"))]))),
         PMATCH_ROW (fun (w0,ty,t) => Abs (Var w0 ty) t) (fun _ => True)
           (fun (w0,ty,t) => st_ex_bind (type_of t) (fun x => mk_fun_ty ty x)),
         PMATCH_ROW id (fun _ => True) (fun _ => raise_Fail (mlit "match"))] := by
  cases tm <;> try (rename_i v t; cases v using term.casesOn)
  all_goals simp only [PMATCH, Aux.M15PartC.row_id]
  all_goals unfold PMATCH_ROW PMATCH_ROW_COND
  all_goals simp only [term.Var.injEq, term.Const.injEq, term.Comb.injEq,
    term.Abs.injEq, reduceCtorEq, and_true, and_assoc, false_and, and_false]
  all_goals simp only [← Prod.mk.injEq, Aux.M15PartC.option_some_singleton,
    Aux.M15PartC.option_some_false, Option.map_some, Option.map_none,
    Option.getD_some, Option.getD_none]
  all_goals first | rfl | skip
  all_goals
    congr 1
    funext ty
    congr 1
    funext x
    rcases x with ⟨n,ts⟩
    cases ts with
    | nil => simp [Aux.M15PartC.option_some_false, failwith, raise_Fail]
    | cons a ts =>
      cases ts with
      | nil => simp [Aux.M15PartC.option_some_false, failwith, raise_Fail]
      | cons b ts =>
        simp only [Prod.mk.injEq, List.cons.injEq, and_true, and_assoc]
        simp only [← Prod.mk.injEq, Aux.M15PartC.option_some_singleton,
          Option.map_some, Option.getD_some]

/- HOL4: ^(rhs(concl(SPEC_ALL raconv_def))) =
    pmatch (tm1,tm2) of
    | (Var _ _, Var _ _) => alphavars env tm1 tm2
    | (Const _ _, Const _ _) => (tm1 = tm2)
    | (Comb s1 t1, Comb s2 t2)
        => raconv env s1 s2 ∧ raconv env t1 t2
    | (Abs v1 t1, Abs v2 t2)
        => (pmatch (v1,v2) of
            | (Var n1 ty1,Var n2 ty2)
                => (ty1 = ty2) ∧ raconv ((v1,v2)::env) t1 t2
            | _ => F)
    | _ => F -/
theorem raconv_PMATCH (env : List (term × term)) (tm1 tm2 : term) :
    (match tm1, tm2 with
     | Var _ _, Var _ _ => alphavars env tm1 tm2
     | Const _ _, Const _ _ => tm1 = tm2
     | Comb s1 t1, Comb s2 t2 => raconv env s1 s2 ∧ raconv env t1 t2
     | Abs v1 t1, Abs v2 t2 =>
       match v1, v2 with
       | Var _ ty1, Var _ ty2 => ty1 = ty2 ∧ raconv ((v1,v2)::env) t1 t2
       | _, _ => False
     | _, _ => False) ↔
      PMATCH (tm1,tm2)
        [PMATCH_ROW (fun (w0,w1,w2,w3) => (Var w0 w1,Var w2 w3)) (fun _ => True) (fun (w0,w1,w2,w3) => alphavars env tm1 tm2),
         PMATCH_ROW (fun (w0,w1,w2,w3) => (Const w0 w1,Const w2 w3)) (fun _ => True) (fun (w0,w1,w2,w3) => tm1 = tm2),
         PMATCH_ROW (fun (s1,t1,s2,t2) => (Comb s1 t1,Comb s2 t2)) (fun _ => True)
           (fun (s1,t1,s2,t2) => raconv env s1 s2 ∧ raconv env t1 t2),
         PMATCH_ROW (fun (v1,t1,v2,t2) => (Abs v1 t1,Abs v2 t2)) (fun _ => True)
           (fun (v1,t1,v2,t2) =>
              PMATCH (v1,v2)
                [PMATCH_ROW (fun (n1,ty1,n2,ty2) => (Var n1 ty1,Var n2 ty2)) (fun _ => True)
                   (fun (n1,ty1,n2,ty2) => ty1 = ty2 ∧ raconv ((v1,v2)::env) t1 t2),
                 PMATCH_ROW id (fun _ => True) (fun _ => False)]),
         PMATCH_ROW id (fun _ => True) (fun _ => False)] := by
  cases tm1 <;> cases tm2 <;>
    simp only [PMATCH, Aux.M15PartC.row_id]
  all_goals unfold PMATCH_ROW PMATCH_ROW_COND
  all_goals simp only [Prod.mk.injEq, term.Var.injEq, term.Const.injEq,
    term.Comb.injEq, term.Abs.injEq, reduceCtorEq, and_true, and_assoc, false_and, and_false]
  all_goals simp only [← Prod.mk.injEq, Aux.M15PartC.option_some_singleton,
    Aux.M15PartC.option_some_false, Option.map_some, Option.map_none,
    Option.getD_some, Option.getD_none]
  all_goals first | rfl | skip
  rename_i v1 t1 v2 t2
  cases v1 <;> cases v2 <;>
    simp only [Prod.mk.injEq, term.Var.injEq, reduceCtorEq, and_true, and_assoc, false_and, and_false]
  all_goals try simp only [← Prod.mk.injEq, Aux.M15PartC.option_some_singleton,
    Aux.M15PartC.option_some_false, Option.map_some, Option.map_none,
    Option.getD_some, Option.getD_none]
  all_goals rfl

/- HOL4: ^(rhs(concl(SPEC_ALL is_var_def))) =
    pmatch x of (Var _ _) => T | _ => F -/
theorem is_var_PMATCH (x : term) :
    (match x with | Var _ _ => True | _ => False) ↔
        PMATCH x [PMATCH_ROW (fun (w0,w1) => Var w0 w1) (fun _ => True) (fun _ => True),
         PMATCH_ROW id (fun _ => True) (fun _ => False)] := by
  cases x <;>
    simp only [PMATCH, Aux.M15PartC.row_id]
  all_goals unfold PMATCH_ROW PMATCH_ROW_COND
  all_goals simp only [term.Var.injEq, reduceCtorEq, and_true]
  all_goals simp only [← Prod.mk.injEq,
    Aux.M15PartC.option_some_singleton, Aux.M15PartC.option_some_false,
    Option.map_some, Option.map_none, Option.getD_some, Option.getD_none]

/- HOL4: ^(rhs(concl(SPEC_ALL is_const_def))) =
    pmatch x of (Const _ _) => T | _ => F -/
theorem is_const_PMATCH (x : term) :
    (match x with | Const _ _ => True | _ => False) ↔
        PMATCH x [PMATCH_ROW (fun (w0,w1) => Const w0 w1) (fun _ => True) (fun _ => True),
         PMATCH_ROW id (fun _ => True) (fun _ => False)] := by
  cases x <;> simp only [PMATCH, Aux.M15PartC.row_id]
  all_goals unfold PMATCH_ROW PMATCH_ROW_COND
  all_goals simp only [term.Const.injEq, reduceCtorEq, and_true]
  all_goals simp only [← Prod.mk.injEq, Aux.M15PartC.option_some_singleton,
    Aux.M15PartC.option_some_false, Option.map_some, Option.map_none,
    Option.getD_some, Option.getD_none]

/- HOL4: ^(rhs(concl(SPEC_ALL is_abs_def))) =
    pmatch x of (Abs _ _) => T | _ => F -/
theorem is_abs_PMATCH (x : term) :
    (match x with | Abs _ _ => True | _ => False) ↔
        PMATCH x [PMATCH_ROW (fun (w0,w1) => Abs w0 w1) (fun _ => True) (fun _ => True),
         PMATCH_ROW id (fun _ => True) (fun _ => False)] := by
  cases x <;> simp only [PMATCH, Aux.M15PartC.row_id]
  all_goals unfold PMATCH_ROW PMATCH_ROW_COND
  all_goals simp only [term.Abs.injEq, reduceCtorEq, and_true]
  all_goals simp only [← Prod.mk.injEq, Aux.M15PartC.option_some_singleton,
    Aux.M15PartC.option_some_false, Option.map_some, Option.map_none,
    Option.getD_some, Option.getD_none]

/- HOL4: ^(rhs(concl(SPEC_ALL is_comb_def))) =
    pmatch x of (Comb _ _) => T | _ => F -/
theorem is_comb_PMATCH (x : term) :
    (match x with | Comb _ _ => True | _ => False) ↔
        PMATCH x [PMATCH_ROW (fun (w0,w1) => Comb w0 w1) (fun _ => True) (fun _ => True),
         PMATCH_ROW id (fun _ => True) (fun _ => False)] := by
  cases x <;> simp only [PMATCH, Aux.M15PartC.row_id]
  all_goals unfold PMATCH_ROW PMATCH_ROW_COND
  all_goals simp only [term.Comb.injEq, reduceCtorEq, and_true]
  all_goals simp only [← Prod.mk.injEq, Aux.M15PartC.option_some_singleton,
    Aux.M15PartC.option_some_false, Option.map_some, Option.map_none,
    Option.getD_some, Option.getD_none]

/- HOL4: ^(rhs(concl(SPEC_ALL mk_abs_def))) =
    pmatch bvar of Var n ty => return (Abs bvar bod)
    | _ => failwith «mk_abs: not a variable» -/
theorem mk_abs_PMATCH (bvar bod : term) :
    (match bvar with
     | Var _ _ => st_ex_return (σ := hol_refs) (ε := hol_exn) (Abs bvar bod)
     | _ => failwith (mlit "mk_abs: not a variable")) =
      PMATCH bvar
        [PMATCH_ROW (fun (n,ty) => Var n ty) (fun _ => True) (fun (n,ty) => st_ex_return (Abs bvar bod)),
         PMATCH_ROW id (fun _ => True) (fun _ => raise_Fail (mlit "mk_abs: not a variable"))] := by
  cases bvar <;> simp only [PMATCH, Aux.M15PartC.row_id]
  all_goals unfold PMATCH_ROW PMATCH_ROW_COND
  all_goals simp only [term.Var.injEq, reduceCtorEq, and_true]
  all_goals simp only [← Prod.mk.injEq, Aux.M15PartC.option_some_singleton,
    Aux.M15PartC.option_some_false, Option.map_some, Option.map_none,
    Option.getD_some, Option.getD_none]

/- HOL4: ^(rhs(concl(SPEC_ALL mk_comb_def))) =
    do tyf <- type_of f ;
       tya <- type_of a ;
       pmatch tyf of
         Tyapp «fun» [ty;_] => if tya = ty then return (Comb f a) else
                                 failwith «mk_comb: types do not agree»
       | _ => failwith «mk_comb: types do not agree»
    od -/
theorem mk_comb_PMATCH (f a : term) :
    (st_ex_bind (type_of f) (fun tyf =>
      st_ex_bind (type_of a) (fun tya =>
        match tyf with
        | Tyapp n [ty,_] =>
          if n = mlit "fun" ∧ tya = ty then st_ex_return (Comb f a)
          else failwith (mlit "mk_comb: types do not agree")
        | _ => failwith (mlit "mk_comb: types do not agree")))) =
      st_ex_bind (type_of f)
        (fun tyf =>
           st_ex_bind (type_of a)
             (fun tya =>
                PMATCH tyf
                  [PMATCH_ROW (fun (ty,w0) => Fun ty w0) (fun _ => True)
                     (fun (ty,w0) => if tya = ty then st_ex_return (Comb f a) else raise_Fail (mlit "mk_comb: types do not agree")),
                   PMATCH_ROW id (fun _ => True) (fun _ => raise_Fail (mlit "mk_comb: types do not agree"))])) := by
  congr 1
  funext tyf
  congr 1
  funext tya
  simp only [PMATCH, Aux.M15PartC.row_fun, Aux.M15PartC.row_id]
  split <;> simp_all only [Option.getD_none]
  split <;> simp_all only [Option.getD_some, Option.getD_none]
  all_goals simp_all [failwith, raise_Fail]
  split <;> rfl

/- HOL4: ^(rhs(concl(SPEC_ALL dest_var_def))) =
    pmatch tm of Var s ty => return (s,ty)
            | _ => failwith «dest_var: not a variable» -/
theorem dest_var_PMATCH (tm : term) :
    (match tm with
     | Var x y => st_ex_return (σ := hol_refs) (ε := hol_exn) (x,y)
     | _ => failwith (mlit "dest_var: not a variable")) =
      PMATCH tm
        [PMATCH_ROW (fun (s,ty) => Var s ty) (fun _ => True) (fun (s,ty) => st_ex_return (s,ty)),
         PMATCH_ROW id (fun _ => True) (fun _ => raise_Fail (mlit "dest_var: not a variable"))] := by
  cases tm <;> simp only [PMATCH, Aux.M15PartC.row_id]
  all_goals unfold PMATCH_ROW PMATCH_ROW_COND
  all_goals simp only [term.Var.injEq, reduceCtorEq, and_true]
  all_goals simp only [← Prod.mk.injEq, Aux.M15PartC.option_some_singleton,
    Aux.M15PartC.option_some_false, Option.map_some, Option.map_none,
    Option.getD_some, Option.getD_none]

/- HOL4: ^(rhs(concl(SPEC_ALL dest_const_def))) =
    pmatch tm of Const s ty => return (s,ty)
            | _ => failwith «dest_const: not a constant» -/
theorem dest_const_PMATCH (tm : term) :
    (match tm with
     | Const x y => st_ex_return (σ := hol_refs) (ε := hol_exn) (x,y)
     | _ => failwith (mlit "dest_const: not a constant")) =
      PMATCH tm
        [PMATCH_ROW (fun (s,ty) => Const s ty) (fun _ => True) (fun (s,ty) => st_ex_return (s,ty)),
         PMATCH_ROW id (fun _ => True) (fun _ => raise_Fail (mlit "dest_const: not a constant"))] := by
  cases tm <;> simp only [PMATCH, Aux.M15PartC.row_id]
  all_goals unfold PMATCH_ROW PMATCH_ROW_COND
  all_goals simp only [term.Const.injEq, reduceCtorEq, and_true]
  all_goals simp only [← Prod.mk.injEq, Aux.M15PartC.option_some_singleton,
    Aux.M15PartC.option_some_false, Option.map_some, Option.map_none,
    Option.getD_some, Option.getD_none]

/- HOL4: ^(rhs(concl(SPEC_ALL dest_comb_def))) =
    pmatch tm of Comb f x => return (f,x)
            | _ => failwith «dest_comb: not a combination» -/
theorem dest_comb_PMATCH (tm : term) :
    (match tm with
     | Comb x y => st_ex_return (σ := hol_refs) (ε := hol_exn) (x,y)
     | _ => failwith (mlit "dest_comb: not a combination")) =
      PMATCH tm
        [PMATCH_ROW (fun (f,x) => Comb f x) (fun _ => True) (fun (f,x) => st_ex_return (f,x)),
         PMATCH_ROW id (fun _ => True) (fun _ => raise_Fail (mlit "dest_comb: not a combination"))] := by
  cases tm <;> simp only [PMATCH, Aux.M15PartC.row_id]
  all_goals unfold PMATCH_ROW PMATCH_ROW_COND
  all_goals simp only [term.Comb.injEq, reduceCtorEq, and_true]
  all_goals simp only [← Prod.mk.injEq, Aux.M15PartC.option_some_singleton,
    Aux.M15PartC.option_some_false, Option.map_some, Option.map_none,
    Option.getD_some, Option.getD_none]

/- HOL4: ^(rhs(concl(SPEC_ALL dest_abs_def))) =
    pmatch tm of Abs v b => return (v,b)
            | _ => failwith «dest_abs: not an abstraction» -/
theorem dest_abs_PMATCH (tm : term) :
    (match tm with
     | Abs x y => st_ex_return (σ := hol_refs) (ε := hol_exn) (x,y)
     | _ => failwith (mlit "dest_abs: not an abstraction")) =
      PMATCH tm
        [PMATCH_ROW (fun (v,b) => Abs v b) (fun _ => True) (fun (v,b) => st_ex_return (v,b)),
         PMATCH_ROW id (fun _ => True) (fun _ => raise_Fail (mlit "dest_abs: not an abstraction"))] := by
  cases tm <;> simp only [PMATCH, Aux.M15PartC.row_id]
  all_goals unfold PMATCH_ROW PMATCH_ROW_COND
  all_goals simp only [term.Abs.injEq, reduceCtorEq, and_true]
  all_goals simp only [← Prod.mk.injEq, Aux.M15PartC.option_some_singleton,
    Aux.M15PartC.option_some_false, Option.map_some, Option.map_none,
    Option.getD_some, Option.getD_none]

/- HOL4: ^(rhs(concl(SPEC_ALL holSyntaxExtraTheory.vfree_in_def))) =
    pmatch tm of
    | Abs bv bod => v <> bv ∧ vfree_in v bod
    | Comb s t => vfree_in v s ∨ vfree_in v t
    | _ => tm = v -/
theorem vfree_in_PMATCH (v tm : term) :
    (match tm with
     | Abs bv bod => v ≠ bv ∧ vfree_in v bod
     | Comb s t => vfree_in v s ∨ vfree_in v t
     | _ => tm = v) ↔
      PMATCH tm
        [PMATCH_ROW (fun (bv,bod) => Abs bv bod) (fun _ => True) (fun (bv,bod) => v ≠ bv ∧ vfree_in v bod),
         PMATCH_ROW (fun (s,t) => Comb s t) (fun _ => True) (fun (s,t) => vfree_in v s ∨ vfree_in v t),
         PMATCH_ROW id (fun _ => True) (fun _ => tm = v)] := by
  cases tm <;> simp only [PMATCH, Aux.M15PartC.row_id]
  all_goals unfold PMATCH_ROW PMATCH_ROW_COND
  all_goals simp only [term.Abs.injEq, term.Comb.injEq, reduceCtorEq, and_true]
  all_goals simp only [← Prod.mk.injEq, Aux.M15PartC.option_some_singleton,
    Aux.M15PartC.option_some_false, Option.map_some, Option.map_none,
    Option.getD_some, Option.getD_none]

/- HOL4: ^(rhs(concl(SPEC_ALL rator_def))) =
    pmatch tm of
      Comb l r => return l
    | _ => failwith «rator: Not a combination» -/
theorem rator_PMATCH (tm : term) :
    (match tm with
     | Comb l r => st_ex_return (σ := hol_refs) (ε := hol_exn) l
     | _ => failwith (mlit "rator: Not a combination")) =
      PMATCH tm
        [PMATCH_ROW (fun (l,r) => Comb l r) (fun _ => True) (fun (l,r) => st_ex_return l),
         PMATCH_ROW id (fun _ => True) (fun _ => raise_Fail (mlit "rator: Not a combination"))] := by
  cases tm <;> simp only [PMATCH, Aux.M15PartC.row_id]
  all_goals unfold PMATCH_ROW PMATCH_ROW_COND
  all_goals simp only [term.Comb.injEq, reduceCtorEq, and_true]
  all_goals simp only [← Prod.mk.injEq, Aux.M15PartC.option_some_singleton,
    Aux.M15PartC.option_some_false, Option.map_some, Option.map_none,
    Option.getD_some, Option.getD_none]

/- HOL4: ^(rhs(concl(SPEC_ALL rand_def))) =
    pmatch tm of
      Comb l r => return r
    | _ => failwith «rand: Not a combination» -/
theorem rand_PMATCH (tm : term) :
    (match tm with
     | Comb l r => st_ex_return (σ := hol_refs) (ε := hol_exn) r
     | _ => failwith (mlit "rand: Not a combination")) =
      PMATCH tm
        [PMATCH_ROW (fun (l,r) => Comb l r) (fun _ => True) (fun (l,r) => st_ex_return r),
         PMATCH_ROW id (fun _ => True) (fun _ => raise_Fail (mlit "rand: Not a combination"))] := by
  cases tm <;> simp only [PMATCH, Aux.M15PartC.row_id]
  all_goals unfold PMATCH_ROW PMATCH_ROW_COND
  all_goals simp only [term.Comb.injEq, reduceCtorEq, and_true]
  all_goals simp only [← Prod.mk.injEq, Aux.M15PartC.option_some_singleton,
    Aux.M15PartC.option_some_false, Option.map_some, Option.map_none,
    Option.getD_some, Option.getD_none]

/- HOL4: ^(rhs(concl(SPEC_ALL dest_eq_def))) =
    pmatch tm of
      Comb (Comb (Const «=» _) l) r => return (l,r)
    | _ => failwith «dest_eq» -/
theorem dest_eq_PMATCH (tm : term) :
    (match tm with
     | Comb (Comb (Const n _) l) r =>
       if n = mlit "=" then st_ex_return (σ := hol_refs) (ε := hol_exn) (l,r) else failwith (mlit "dest_eq")
     | _ => failwith (mlit "dest_eq")) =
      PMATCH tm
        [PMATCH_ROW (fun (w0,l,r) => Comb (Comb (Const (mlit "=") w0) l) r) (fun _ => True) (fun (w0,l,r) => st_ex_return (l,r)),
         PMATCH_ROW id (fun _ => True) (fun _ => raise_Fail (mlit "dest_eq"))] := by
  simp only [PMATCH, Aux.M15PartC.row_equation, Aux.M15PartC.row_id]
  split <;> simp_all only [Option.getD_some, Option.map_some, Option.getD_none]
  split <;> rfl

/- HOL4: ^(rhs(concl(SPEC_ALL is_eq_def))) =
    pmatch tm of
      Comb (Comb (Const «=» _) l) r => T
    | _ => F -/
theorem is_eq_PMATCH (tm : term) :
    (match tm with
     | Comb (Comb (Const n _) _) _ => n = mlit "="
     | _ => False) ↔
      PMATCH tm
        [PMATCH_ROW (fun (w0,l,r) => Comb (Comb (Const (mlit "=") w0) l) r) (fun _ => True) (fun _ => True),
         PMATCH_ROW id (fun _ => True) (fun _ => False)] := by
  simp only [PMATCH, Aux.M15PartC.row_equation, Aux.M15PartC.row_id]
  split <;> simp_all only [Option.getD_some, Option.getD_none]
  split <;> simp_all

/- HOL4: ^(rhs(concl(SPEC_ALL TRANS_def))) =
    pmatch (c1,c2) of
      (Comb (Comb (Const «=» _) l) m1, Comb (Comb (Const «=» _) m2) r) =>
        if aconv m1 m2 then do eq <- mk_eq(l,r);
                               return (Sequent (term_union asl1 asl2) eq) od
        else failwith «TRANS»
    | _ => failwith «TRANS» -/
theorem TRANS_PMATCH (asl1 asl2 : List term) (c1 c2 : term) :
    (match c1, c2 with
     | Comb (Comb (Const n1 _) l) m1, Comb (Comb (Const n2 _) m2) r =>
       if n1 = mlit "=" ∧ n2 = mlit "=" ∧ aconv m1 m2 then
         st_ex_bind (mk_eq (l,r)) (fun eq => st_ex_return (Sequent (term_union asl1 asl2) eq))
       else failwith (mlit "TRANS")
     | _, _ => failwith (mlit "TRANS")) =
    PMATCH (c1,c2)
      [PMATCH_ROW (fun (w0,l,m1,w1,m2,r) => (Comb (Comb (Const (mlit "=") w0) l) m1,Comb (Comb (Const (mlit "=") w1) m2) r))
         (fun _ => True)
         (fun (w0,l,m1,w1,m2,r) =>
            if aconv m1 m2 then st_ex_bind (mk_eq (l,r)) (fun eq => st_ex_return (Sequent (term_union asl1 asl2) eq))
            else raise_Fail (mlit "TRANS")),
         PMATCH_ROW id (fun _ => True) (fun _ => raise_Fail (mlit "TRANS"))] := by
  simp only [PMATCH, Aux.M15PartC.row_two_equations, Aux.M15PartC.row_id]
  split <;> simp_all only [Option.getD_none]
  split <;> simp_all only [Option.getD_some, Option.getD_none]
  all_goals simp_all [failwith, raise_Fail]
  split <;> rfl

/- HOL4: ^(rhs(concl(SPEC_ALL MK_COMB_def))) =
   pmatch (c1,c2) of
     (Comb (Comb (Const «=» _) l1) r1, Comb (Comb (Const «=» _) l2) r2) =>
       do x1 <- mk_comb(l1,l2) ;
          x2 <- mk_comb(r1,r2) ;
          eq <- mk_eq(x1,x2) ;
          return (Sequent(term_union asl1 asl2) eq) od
   | _ => failwith «MK_COMB» -/
theorem MK_COMB_PMATCH (asl1 asl2 : List term) (c1 c2 : term) :
    (match c1, c2 with
     | Comb (Comb (Const n1 _) l1) r1, Comb (Comb (Const n2 _) l2) r2 =>
       if n1 = mlit "=" ∧ n2 = mlit "=" then
         st_ex_bind (mk_comb (l1,l2)) (fun x1 =>
           st_ex_bind (mk_comb (r1,r2)) (fun x2 =>
             st_ex_bind (mk_eq (x1,x2)) (fun eq => st_ex_return (Sequent (term_union asl1 asl2) eq))))
       else failwith (mlit "MK_COMB")
     | _, _ => failwith (mlit "MK_COMB")) =
    PMATCH (c1,c2)
      [PMATCH_ROW (fun (w0,l1,r1,w1,l2,r2) => (Comb (Comb (Const (mlit "=") w0) l1) r1,Comb (Comb (Const (mlit "=") w1) l2) r2))
         (fun _ => True)
         (fun (w0,l1,r1,w1,l2,r2) =>
            st_ex_bind (mk_comb (l1,l2))
              (fun x1 =>
                 st_ex_bind (mk_comb (r1,r2))
                   (fun x2 => st_ex_bind (mk_eq (x1,x2)) (fun eq => st_ex_return (Sequent (term_union asl1 asl2) eq))))),
         PMATCH_ROW id (fun _ => True) (fun _ => raise_Fail (mlit "MK_COMB"))] := by
  simp only [PMATCH, Aux.M15PartC.row_two_equations, Aux.M15PartC.row_id]
  split <;> simp_all only [Option.getD_none]
  split <;> simp_all only [Option.getD_some, Option.getD_none]
  all_goals simp_all [failwith, raise_Fail]

/- HOL4: ^(rhs(concl(SPEC_ALL ABS_def))) =
    pmatch c of
      Comb (Comb (Const «=» _) l) r =>
        if EXISTS (vfree_in v) asl
        then failwith «ABS: variable is free in assumptions»
        else do a1 <- mk_abs(v,l) ;
                a2 <- mk_abs(v,r) ;
                eq <- mk_eq(a1,a2) ;
                return (Sequent asl eq) od
    | _ => failwith «ABS: not an equation» -/
theorem ABS_PMATCH (v : term) (asl : List term) (c : term) :
    (match c with
     | Comb (Comb (Const n _) l) r =>
       if n = mlit "=" then
         if EXISTS (vfree_in v) asl then failwith (mlit "ABS: variable is free in assumptions")
         else st_ex_bind (mk_abs (v,l)) (fun a1 =>
           st_ex_bind (mk_abs (v,r)) (fun a2 =>
             st_ex_bind (mk_eq (a1,a2)) (fun eq => st_ex_return (Sequent asl eq))))
       else failwith (mlit "ABS: not an equation")
     | _ => failwith (mlit "ABS: not an equation")) =
      PMATCH c
        [PMATCH_ROW (fun (w0,l,r) => Comb (Comb (Const (mlit "=") w0) l) r) (fun _ => True)
           (fun (w0,l,r) =>
              if EXISTS (vfree_in v) asl then raise_Fail (mlit "ABS: variable is free in assumptions")
              else
                st_ex_bind (mk_abs (v,l))
                  (fun a1 => st_ex_bind (mk_abs (v,r)) (fun a2 => st_ex_bind (mk_eq (a1,a2)) (fun eq => st_ex_return (Sequent asl eq))))),
         PMATCH_ROW id (fun _ => True) (fun _ => raise_Fail (mlit "ABS: not an equation"))] := by
  simp only [PMATCH, Aux.M15PartC.row_equation, Aux.M15PartC.row_id]
  split <;> simp_all only [Option.getD_some, Option.getD_none]
  split <;> rfl

/- HOL4: ^(rhs(concl(SPEC_ALL BETA_def))) =
    pmatch tm of
      Comb (Abs v bod) arg =>
        if arg = v then do eq <- mk_eq(tm,bod) ; return (Sequent [] eq) od
        else failwith «BETA: not a trivial beta-redex»
    | _ => failwith «BETA: not a trivial beta-redex» -/
theorem BETA_PMATCH (tm : term) :
    (match tm with
     | Comb (Abs v bod) arg =>
       if arg = v then st_ex_bind (mk_eq (tm,bod)) (fun eq => st_ex_return (Sequent [] eq))
       else failwith (mlit "BETA: not a trivial beta-redex")
     | _ => failwith (mlit "BETA: not a trivial beta-redex")) =
      PMATCH tm
        [PMATCH_ROW (fun (v,bod,arg) => Comb (Abs v bod) arg) (fun _ => True)
           (fun (v,bod,arg) =>
              if arg = v then st_ex_bind (mk_eq (tm,bod)) (fun eq => st_ex_return (Sequent [] eq))
              else raise_Fail (mlit "BETA: not a trivial beta-redex")),
         PMATCH_ROW id (fun _ => True) (fun _ => raise_Fail (mlit "BETA: not a trivial beta-redex"))] := by
  cases tm with
  | Comb f arg =>
    cases f <;> simp only [PMATCH, Aux.M15PartC.row_id]
    all_goals unfold PMATCH_ROW PMATCH_ROW_COND
    all_goals simp only [term.Comb.injEq, term.Abs.injEq, reduceCtorEq,
      false_and, and_false, and_true, and_assoc]
    all_goals simp only [← Prod.mk.injEq, Aux.M15PartC.option_some_singleton,
      Aux.M15PartC.option_some_false, Option.map_some, Option.map_none,
      Option.getD_some, Option.getD_none]
  | _ =>
    simp only [PMATCH, Aux.M15PartC.row_id]
    unfold PMATCH_ROW PMATCH_ROW_COND
    simp [Aux.M15PartC.option_some_false]

/- HOL4: ^(rhs(concl(SPEC_ALL EQ_MP_def))) =
    pmatch eq of
      Comb (Comb (Const «=» _) l) r =>
        if aconv l c then return (Sequent (term_union asl1 asl2) r)
                     else failwith «EQ_MP»
    | _ => failwith «EQ_MP» -/
theorem EQ_MP_PMATCH (asl1 asl2 : List term) (eq c : term) :
    (match eq with
     | Comb (Comb (Const n _) l) r =>
       if n = mlit "=" ∧ aconv l c then st_ex_return (Sequent (term_union asl1 asl2) r)
       else failwith (mlit "EQ_MP")
     | _ => failwith (mlit "EQ_MP")) =
    PMATCH eq
      [PMATCH_ROW (fun (w0,l,r) => Comb (Comb (Const (mlit "=") w0) l) r) (fun _ => True)
         (fun (w0,l,r) => if aconv l c then st_ex_return (Sequent (term_union asl1 asl2) r) else raise_Fail (mlit "EQ_MP")),
         PMATCH_ROW id (fun _ => True) (fun _ => raise_Fail (mlit "EQ_MP"))] := by
  simp only [PMATCH, Aux.M15PartC.row_equation, Aux.M15PartC.row_id]
  split <;> simp_all only [Option.getD_some, Option.getD_none]
  split <;> simp_all <;> split <;> rfl

/- HOL4: ^(rhs(concl(SPEC_ALL SYM_def))) =
    pmatch eq of
      Comb (Comb (Const «=» t) l) r =>
        return (Sequent asl (Comb (Comb (Const «=» t) r) l))
    | _ => failwith «SYM» -/
theorem SYM_PMATCH (asl : List term) (eq : term) :
    (match eq with
     | Comb (Comb (Const n t) l) r =>
       if n = mlit "=" then st_ex_return (σ := hol_refs) (ε := hol_exn) (Sequent asl (Comb (Comb (Const (mlit "=") t) r) l))
       else failwith (mlit "SYM")
     | _ => failwith (mlit "SYM")) =
      PMATCH eq
        [PMATCH_ROW (fun (t,l,r) => Comb (Comb (Const (mlit "=") t) l) r) (fun _ => True)
           (fun (t,l,r) => st_ex_return (Sequent asl (Comb (Comb (Const (mlit "=") t) r) l))),
         PMATCH_ROW id (fun _ => True) (fun _ => raise_Fail (mlit "SYM"))] := by
  simp only [PMATCH, Aux.M15PartC.row_equation, Aux.M15PartC.row_id]
  split <;> simp_all only [Option.getD_some, Option.getD_none]
  split <;> rfl

end overloading_holKernelPmatch
