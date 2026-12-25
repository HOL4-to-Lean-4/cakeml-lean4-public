import CakeML.Candle.Standard.Monadic.HolKernel
import CakeML.Prelude.PatternMatches

noncomputable section
open Classical
namespace Aux.M24PartD
open HOL

theorem hit {α β γ : Type} [Nonempty γ] {pat : α → β} {rhs : α → γ}
    {x : β} {z : γ} {rs : List (β → Option γ)}
    (ex : ∃ a, pat a = x) (eq : ∀ a, pat a = x → z = rhs a) :
    z = PMATCH x (PMATCH_ROW pat (fun _ => True) rhs :: rs) := by
  have h : ∃ a, PMATCH_ROW_COND pat (fun _ => True) x a := by
    simpa [PMATCH_ROW_COND] using ex
  rw [PMATCH, PMATCH_ROW, option_some, dif_pos h]
  exact eq _ (Classical.epsilon_spec h).1

theorem miss {α β γ : Type} [Nonempty γ] {pat : α → β} {rhs : α → γ}
    {x : β} {rs : List (β → Option γ)} (ne : ∀ a, pat a ≠ x) :
    PMATCH x (PMATCH_ROW pat (fun _ => True) rhs :: rs) = PMATCH x rs := by
  have h : ¬ ∃ a, pat a = x := fun ⟨a,ha⟩ => ne a ha
  simp [PMATCH, PMATCH_ROW, PMATCH_ROW_COND, option_some, h]

end Aux.M24PartD
open Aux.M24PartD
namespace holKernelPmatch
open HOL mlstring holSyntax holKernel ml_monadBase



/- HOL4: (((FST x = (a:'a)) /\ (SND x = (b:'b))) = (x = (a, b))) -/
theorem PAIR_EQ_COLLAPSE {α β : Type} (x : α × β) (a : α) (b : β) :
    (x.1 = a ∧ x.2 = b) ↔ x = (a,b) := by
  cases x; simp

/- HOL4: ^(rhs(concl(SPEC_ALL holSyntaxTheory.codomain_raw))) =
    pmatch ty of Tyapp n (y::x::xs) => x | _ => ty -/
theorem codomain_PMATCH (ty : type) :
    (match ty with
     | Tyapp n (y :: x :: xs) => x
     | _ => ty) =
    PMATCH ty
      [PMATCH_ROW (fun (n,y,x,xs) => Tyapp n (y :: x :: xs)) (fun _ => True)
         (fun (n,y,x,xs) => x),
       PMATCH_ROW (fun x => x) (fun _ => True) (fun _ => ty)] := by
  split
  · apply hit <;> simp <;> grind
  · rw [miss]
    · apply hit <;> simp
    · simp only [Prod.forall]; grind

/- HOL4: ^(rhs(concl(SPEC_ALL rev_assocd_def))) =
    pmatch l of
       (x,y)::l1 => if y = a then x else rev_assocd a l1 d
     | _ => d -/
theorem rev_assocd_PMATCH {α β : Type} [Nonempty α] (a : β) (l : List (α × β)) (d : α) :
    (match l with
     | (x,y) :: l1 => if y = a then x else rev_assocd a l1 d
     | _ => d) =
    PMATCH l
      [PMATCH_ROW (fun (x,y,l1) => (x,y) :: l1) (fun _ => True)
         (fun (x,y,l1) => if y = a then x else rev_assocd a l1 d),
       PMATCH_ROW (fun x => x) (fun _ => True) (fun _ => d)] := by
  split
  · apply hit <;> simp <;> grind
  · rw [miss]
    · apply hit <;> simp
    · simp only [Prod.forall]; grind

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
        => do x <- type_of t; return (mk_fun_ty ty x) od
    | _ => failwith «match» -/
theorem type_of_PMATCH (tm : term) :
    ((match tm with
     | Var _n ty => st_ex_return ty
     | Const _n ty => st_ex_return ty
     | Comb s _arg => st_ex_bind (type_of s) (fun ty => st_ex_bind (dest_type ty) (fun x =>
         (match x with
          | (_n,_hd :: ty1 :: _tl) => st_ex_return ty1
          | _ => failwith (mlit "match"))))
     | Abs (Var _n ty) t => st_ex_bind (type_of t) (fun x => st_ex_return (mk_fun_ty ty x))
     | _ => failwith (mlit "match")) : holKernel.M type) =
    PMATCH tm
      [PMATCH_ROW (fun (_n,ty) => Var _n ty) (fun _ => True)
         (fun (_n,ty) => st_ex_return ty),
       PMATCH_ROW (fun (_n,ty) => Const _n ty) (fun _ => True)
         (fun (_n,ty) => st_ex_return ty),
       PMATCH_ROW (fun (s,_arg) => Comb s _arg) (fun _ => True)
         (fun (s,_arg) => st_ex_bind (type_of s) (fun ty => st_ex_bind (dest_type ty) (fun x =>
             PMATCH x
               [PMATCH_ROW (fun (_n,_hd,ty1,_tl) => (_n,_hd :: ty1 :: _tl)) (fun _ => True)
                  (fun (_n,_hd,ty1,_tl) => st_ex_return ty1),
                PMATCH_ROW (fun x => x) (fun _ => True) (fun _ => failwith (mlit "match"))]))),
       PMATCH_ROW (fun (_n,ty,t) => Abs (Var _n ty) t) (fun _ => True)
         (fun (_n,ty,t) => st_ex_bind (type_of t) (fun x => st_ex_return (mk_fun_ty ty x))),
       PMATCH_ROW (fun x => x) (fun _ => True) (fun _ => failwith (mlit "match"))] := by
  split
  · apply hit <;> simp <;> grind
  · rw [miss (ne := by simp)]
    apply hit <;> simp <;> grind
  · rw [miss (ne := by simp), miss (ne := by simp)]
    apply hit
    · simp
    · simp only [Prod.forall, term.Comb.injEq, and_imp]
      intro a b ha hb
      subst_vars
      congr 1
      funext ty
      congr 1
      funext x
      split
      · apply hit <;> simp <;> grind
      · rw [miss]
        · apply hit <;> simp
        · rename_i hn
          rintro ⟨n,d,e,l⟩ h
          exact hn _ _ _ _ h.symm
  · rw [miss (ne := by simp), miss (ne := by simp), miss (ne := by simp)]
    apply hit <;> simp <;> grind
  · rw [miss (ne := by simp only [Prod.forall]; grind),
        miss (ne := by simp only [Prod.forall]; grind),
        miss (ne := by simp only [Prod.forall]; grind),
        miss (ne := by simp only [Prod.forall]; grind)]
    apply hit <;> simp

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
    (match (tm1,tm2) with
     | (Var _a _b,Var _c _d) => alphavars env tm1 tm2
     | (Const _a _b,Const _c _d) => tm1 = tm2
     | (Comb s1 t1,Comb s2 t2) => raconv env s1 s2 ∧ raconv env t1 t2
     | (Abs v1 t1,Abs v2 t2) => (match (v1,v2) with
        | (Var _n1 ty1,Var _n2 ty2) => ty1 = ty2 ∧ raconv ((v1,v2) :: env) t1 t2
        | _ => False)
     | _ => False) =
    PMATCH (tm1,tm2)
      [PMATCH_ROW (fun (_a,_b,_c,_d) => (Var _a _b,Var _c _d)) (fun _ => True)
         (fun (_a,_b,_c,_d) => alphavars env tm1 tm2),
       PMATCH_ROW (fun (_a,_b,_c,_d) => (Const _a _b,Const _c _d)) (fun _ => True)
         (fun (_a,_b,_c,_d) => tm1 = tm2),
       PMATCH_ROW (fun (s1,t1,s2,t2) => (Comb s1 t1,Comb s2 t2)) (fun _ => True)
         (fun (s1,t1,s2,t2) => raconv env s1 s2 ∧ raconv env t1 t2),
       PMATCH_ROW (fun (v1,t1,v2,t2) => (Abs v1 t1,Abs v2 t2)) (fun _ => True)
         (fun (v1,t1,v2,t2) => PMATCH (v1,v2)
             [PMATCH_ROW (fun (_n1,ty1,_n2,ty2) => (Var _n1 ty1,Var _n2 ty2)) (fun _ => True)
                (fun (_n1,ty1,_n2,ty2) => ty1 = ty2 ∧ raconv ((v1,v2) :: env) t1 t2),
              PMATCH_ROW (fun x => x) (fun _ => True) (fun _ => False)]),
       PMATCH_ROW (fun x => x) (fun _ => True) (fun _ => False)] := by
  split
  · rename_i he
    obtain ⟨ha,hb⟩ := Prod.mk.inj he
    subst tm1 tm2
    apply hit <;> simp <;> grind
  · rename_i he
    obtain ⟨ha,hb⟩ := Prod.mk.inj he
    subst tm1 tm2
    rw [miss (ne := by simp)]
    apply hit <;> simp <;> grind
  · rename_i he
    obtain ⟨ha,hb⟩ := Prod.mk.inj he
    subst tm1 tm2
    rw [miss (ne := by simp), miss (ne := by simp)]
    apply hit <;> simp <;> grind
  · rename_i he
    obtain ⟨ha,hb⟩ := Prod.mk.inj he
    subst tm1 tm2
    rw [miss (ne := by simp), miss (ne := by simp), miss (ne := by simp)]
    apply hit
    · simp
    · simp only [Prod.forall, Prod.mk.injEq, term.Abs.injEq, and_imp]
      intro v t w u hv ht hw hu
      subst_vars
      split
      · rename_i he
        rw [he]
        apply hit <;> simp <;> grind
      · rename_i hn
        rw [miss]
        · apply hit <;> simp
        · rintro ⟨a,b,c,d⟩ h
          exact hn _ _ _ _ h.symm
  · rename_i h₁ h₂ h₃ h₄
    rw [miss (ne := by rintro ⟨a,b,c,d⟩ h; exact h₁ _ _ _ _ h.symm),
        miss (ne := by rintro ⟨a,b,c,d⟩ h; exact h₂ _ _ _ _ h.symm),
        miss (ne := by rintro ⟨a,b,c,d⟩ h; exact h₃ _ _ _ _ h.symm),
        miss (ne := by rintro ⟨a,b,c,d⟩ h; exact h₄ _ _ _ _ h.symm)]
    apply hit <;> simp

/- HOL4: ^(rhs(concl(SPEC_ALL is_var_def))) =
    pmatch x of (Var _ _) => T | _ => F -/
theorem is_var_PMATCH (x : term) :
    (match x with
     | Var _a _b => True
     | _ => False) =
    PMATCH x
      [PMATCH_ROW (fun (_a,_b) => Var _a _b) (fun _ => True)
         (fun (_a,_b) => True),
       PMATCH_ROW (fun x => x) (fun _ => True) (fun _ => False)] := by
  split
  · apply hit <;> simp <;> grind
  · rw [miss]
    · apply hit <;> simp
    · simp only [Prod.forall]; grind

/- HOL4: ^(rhs(concl(SPEC_ALL is_const_def))) =
    pmatch x of (Const _ _) => T | _ => F -/
theorem is_const_PMATCH (x : term) :
    (match x with
     | Const _a _b => True
     | _ => False) =
    PMATCH x
      [PMATCH_ROW (fun (_a,_b) => Const _a _b) (fun _ => True)
         (fun (_a,_b) => True),
       PMATCH_ROW (fun x => x) (fun _ => True) (fun _ => False)] := by
  split
  · apply hit <;> simp <;> grind
  · rw [miss]
    · apply hit <;> simp
    · simp only [Prod.forall]; grind

/- HOL4: ^(rhs(concl(SPEC_ALL is_abs_def))) =
    pmatch x of (Abs _ _) => T | _ => F -/
theorem is_abs_PMATCH (x : term) :
    (match x with
     | Abs _a _b => True
     | _ => False) =
    PMATCH x
      [PMATCH_ROW (fun (_a,_b) => Abs _a _b) (fun _ => True)
         (fun (_a,_b) => True),
       PMATCH_ROW (fun x => x) (fun _ => True) (fun _ => False)] := by
  split
  · apply hit <;> simp <;> grind
  · rw [miss]
    · apply hit <;> simp
    · simp only [Prod.forall]; grind

/- HOL4: ^(rhs(concl(SPEC_ALL is_comb_def))) =
    pmatch x of (Comb _ _) => T | _ => F -/
theorem is_comb_PMATCH (x : term) :
    (match x with
     | Comb _a _b => True
     | _ => False) =
    PMATCH x
      [PMATCH_ROW (fun (_a,_b) => Comb _a _b) (fun _ => True)
         (fun (_a,_b) => True),
       PMATCH_ROW (fun x => x) (fun _ => True) (fun _ => False)] := by
  split
  · apply hit <;> simp <;> grind
  · rw [miss]
    · apply hit <;> simp
    · simp only [Prod.forall]; grind

/- HOL4: ^(rhs(concl(SPEC_ALL mk_abs_def))) =
    pmatch bvar of Var n ty => return (Abs bvar bod)
    | _ => failwith «mk_abs: not a variable» -/
theorem mk_abs_PMATCH (bvar bod : term) :
    ((match bvar with
     | Var _n _ty => st_ex_return (Abs bvar bod)
     | _ => failwith (mlit "mk_abs: not a variable")) : holKernel.M term) =
    PMATCH bvar
      [PMATCH_ROW (fun (_n,_ty) => Var _n _ty) (fun _ => True)
         (fun (_n,_ty) => st_ex_return (Abs bvar bod)),
       PMATCH_ROW (fun x => x) (fun _ => True) (fun _ => failwith (mlit "mk_abs: not a variable"))] := by
  split
  · apply hit <;> simp <;> grind
  · rw [miss]
    · apply hit <;> simp
    · simp only [Prod.forall]; grind

/- HOL4: ^(rhs(concl(SPEC_ALL mk_comb_def))) =
    do tyf <- type_of f ;
       tya <- type_of a ;
       pmatch tyf of
         Tyapp «fun» [ty;_] => if tya = ty then return (Comb f a) else
                                 failwith «mk_comb: types do not agree»
       | _ => failwith «mk_comb: types do not agree»
    od -/
theorem mk_comb_PMATCH (f a : term) :
    (st_ex_bind (type_of f) (fun tyf => st_ex_bind (type_of a) (fun tya =>
      (match tyf with
       | Tyapp funName [ty,_out] => if funName = mlit "fun" then
           if tya = ty then st_ex_return (Comb f a) else failwith (mlit "mk_comb: types do not agree")
         else failwith (mlit "mk_comb: types do not agree")
       | _ => failwith (mlit "mk_comb: types do not agree")))) : holKernel.M term) =
    st_ex_bind (type_of f) (fun tyf => st_ex_bind (type_of a) (fun tya =>
      PMATCH tyf
        [PMATCH_ROW (fun (ty,_out) => Tyapp (mlit "fun") [ty,_out]) (fun _ => True)
           (fun (ty,_out) => if tya = ty then st_ex_return (Comb f a) else failwith (mlit "mk_comb: types do not agree")),
         PMATCH_ROW (fun x => x) (fun _ => True) (fun _ => failwith (mlit "mk_comb: types do not agree"))])) := by
  congr 1
  funext tyf
  congr 1
  funext tya
  split
  · split
    · subst_vars
      apply hit <;> simp <;> grind
    · rw [miss]
      · apply hit <;> simp
      · simp; grind
  · rw [miss]
    · apply hit <;> simp
    · simp only [Prod.forall]; grind

/- HOL4: ^(rhs(concl(SPEC_ALL dest_var_def))) =
    pmatch tm of Var s ty => return (s,ty)
            | _ => failwith «dest_var: not a variable» -/
theorem dest_var_PMATCH (tm : term) :
    ((match tm with
     | Var a b => st_ex_return (a,b)
     | _ => failwith (mlit "dest_var: not a variable")) : holKernel.M (mlstring × type)) =
    PMATCH tm
      [PMATCH_ROW (fun (a,b) => Var a b) (fun _ => True)
         (fun (a,b) => st_ex_return (a,b)),
       PMATCH_ROW (fun x => x) (fun _ => True) (fun _ => failwith (mlit "dest_var: not a variable"))] := by
  split
  · apply hit <;> simp <;> grind
  · rw [miss]
    · apply hit <;> simp
    · simp only [Prod.forall]; grind

/- HOL4: ^(rhs(concl(SPEC_ALL dest_const_def))) =
    pmatch tm of Const s ty => return (s,ty)
            | _ => failwith «dest_const: not a constant» -/
theorem dest_const_PMATCH (tm : term) :
    ((match tm with
     | Const a b => st_ex_return (a,b)
     | _ => failwith (mlit "dest_const: not a constant")) : holKernel.M (mlstring × type)) =
    PMATCH tm
      [PMATCH_ROW (fun (a,b) => Const a b) (fun _ => True)
         (fun (a,b) => st_ex_return (a,b)),
       PMATCH_ROW (fun x => x) (fun _ => True) (fun _ => failwith (mlit "dest_const: not a constant"))] := by
  split
  · apply hit <;> simp <;> grind
  · rw [miss]
    · apply hit <;> simp
    · simp only [Prod.forall]; grind

/- HOL4: ^(rhs(concl(SPEC_ALL dest_comb_def))) =
    pmatch tm of Comb f x => return (f,x)
            | _ => failwith «dest_comb: not a combination» -/
theorem dest_comb_PMATCH (tm : term) :
    ((match tm with
     | Comb a b => st_ex_return (a,b)
     | _ => failwith (mlit "dest_comb: not a combination")) : holKernel.M (term × term)) =
    PMATCH tm
      [PMATCH_ROW (fun (a,b) => Comb a b) (fun _ => True)
         (fun (a,b) => st_ex_return (a,b)),
       PMATCH_ROW (fun x => x) (fun _ => True) (fun _ => failwith (mlit "dest_comb: not a combination"))] := by
  split
  · apply hit <;> simp <;> grind
  · rw [miss]
    · apply hit <;> simp
    · simp only [Prod.forall]; grind

/- HOL4: ^(rhs(concl(SPEC_ALL dest_abs_def))) =
    pmatch tm of Abs v b => return (v,b)
            | _ => failwith «dest_abs: not an abstraction» -/
theorem dest_abs_PMATCH (tm : term) :
    ((match tm with
     | Abs a b => st_ex_return (a,b)
     | _ => failwith (mlit "dest_abs: not an abstraction")) : holKernel.M (term × term)) =
    PMATCH tm
      [PMATCH_ROW (fun (a,b) => Abs a b) (fun _ => True)
         (fun (a,b) => st_ex_return (a,b)),
       PMATCH_ROW (fun x => x) (fun _ => True) (fun _ => failwith (mlit "dest_abs: not an abstraction"))] := by
  split
  · apply hit <;> simp <;> grind
  · rw [miss]
    · apply hit <;> simp
    · simp only [Prod.forall]; grind

/- HOL4: ^(rhs(concl(SPEC_ALL holSyntaxExtraTheory.vfree_in_def))) =
    pmatch tm of
    | Abs bv bod => v <> bv ∧ vfree_in v bod
    | Comb s t => vfree_in v s ∨ vfree_in v t
    | _ => tm = v -/
theorem vfree_in_PMATCH (v tm : term) :
    (match tm with
     | Abs bv bod => v ≠ bv ∧ holSyntaxExtra.vfree_in v bod
     | Comb s t => holSyntaxExtra.vfree_in v s ∨ holSyntaxExtra.vfree_in v t
     | _ => tm = v) =
    PMATCH tm
      [PMATCH_ROW (fun (bv,bod) => Abs bv bod) (fun _ => True)
         (fun (bv,bod) => v ≠ bv ∧ holSyntaxExtra.vfree_in v bod),
       PMATCH_ROW (fun (s,t) => Comb s t) (fun _ => True)
         (fun (s,t) => holSyntaxExtra.vfree_in v s ∨ holSyntaxExtra.vfree_in v t),
       PMATCH_ROW (fun x => x) (fun _ => True) (fun _ => tm = v)] := by
  split
  · apply hit <;> simp <;> grind
  · rw [miss (ne := by simp)]
    apply hit <;> simp <;> grind
  · rw [miss (ne := by simp only [Prod.forall]; grind), miss (ne := by simp only [Prod.forall]; grind)]
    apply hit <;> simp

/- HOL4: ^(rhs(concl(SPEC_ALL rator_def))) =
    pmatch tm of
      Comb l r => return l
    | _ => failwith «rator: Not a combination» -/
theorem rator_PMATCH (tm : term) :
    ((match tm with
     | Comb _l _r => st_ex_return _l
     | _ => failwith (mlit "rator: Not a combination")) : holKernel.M term) =
    PMATCH tm
      [PMATCH_ROW (fun (_l,_r) => Comb _l _r) (fun _ => True)
         (fun (_l,_r) => st_ex_return _l),
       PMATCH_ROW (fun x => x) (fun _ => True) (fun _ => failwith (mlit "rator: Not a combination"))] := by
  split
  · apply hit <;> simp <;> grind
  · rw [miss]
    · apply hit <;> simp
    · simp only [Prod.forall]; grind

/- HOL4: ^(rhs(concl(SPEC_ALL rand_def))) =
    pmatch tm of
      Comb l r => return r
    | _ => failwith «rand: Not a combination» -/
theorem rand_PMATCH (tm : term) :
    ((match tm with
     | Comb _l _r => st_ex_return _r
     | _ => failwith (mlit "rand: Not a combination")) : holKernel.M term) =
    PMATCH tm
      [PMATCH_ROW (fun (_l,_r) => Comb _l _r) (fun _ => True)
         (fun (_l,_r) => st_ex_return _r),
       PMATCH_ROW (fun x => x) (fun _ => True) (fun _ => failwith (mlit "rand: Not a combination"))] := by
  split
  · apply hit <;> simp <;> grind
  · rw [miss]
    · apply hit <;> simp
    · simp only [Prod.forall]; grind

/- HOL4: ^(rhs(concl(SPEC_ALL dest_eq_def))) =
    pmatch tm of
      Comb (Comb (Const «=» _) l) r => return (l,r)
    | _ => failwith «dest_eq» -/
theorem dest_eq_PMATCH (tm : term) :
    ((match tm with
     | Comb (Comb (Const eqName _ty) l) r => if eqName = mlit "=" then
         st_ex_return (l,r)
       else failwith (mlit "dest_eq")
     | _ => failwith (mlit "dest_eq")) : holKernel.M (term × term)) =
    PMATCH tm
      [PMATCH_ROW (fun (_ty,l,r) => Comb (Comb (Const (mlit "=") _ty) l) r) (fun _ => True)
         (fun (_ty,l,r) => st_ex_return (l,r)),
       PMATCH_ROW (fun x => x) (fun _ => True) (fun _ => failwith (mlit "dest_eq"))] := by
  split
  · split
    · subst_vars
      apply hit <;> simp <;> grind
    · rw [miss]
      · apply hit <;> simp
      · simp; grind
  · rw [miss]
    · apply hit <;> simp
    · simp only [Prod.forall]; grind

/- HOL4: ^(rhs(concl(SPEC_ALL is_eq_def))) =
    pmatch tm of
      Comb (Comb (Const «=» _) l) r => T
    | _ => F -/
theorem is_eq_PMATCH (tm : term) :
    (match tm with
     | Comb (Comb (Const eqName _ty) _l) _r => if eqName = mlit "=" then
         True
       else False
     | _ => False) =
    PMATCH tm
      [PMATCH_ROW (fun (_ty,_l,_r) => Comb (Comb (Const (mlit "=") _ty) _l) _r) (fun _ => True)
         (fun (_ty,_l,_r) => True),
       PMATCH_ROW (fun x => x) (fun _ => True) (fun _ => False)] := by
  split
  · split
    · subst_vars
      apply hit <;> simp <;> grind
    · rw [miss]
      · apply hit <;> simp
      · simp; grind
  · rw [miss]
    · apply hit <;> simp
    · simp only [Prod.forall]; grind

/- HOL4: ^(rhs(concl(SPEC_ALL TRANS_def))) =
    pmatch (c1,c2) of
      (Comb eql m1, Comb (Comb (Const «=» _) m2) r) =>
        (pmatch eql of
           (Comb (Const «=» _) l) =>
            if aconv m1 m2 then return (Sequent (term_union asl1 asl2) (Comb eql r))
            else failwith «TRANS»
         | _ => failwith «TRANS»)
    | _ => failwith «TRANS» -/
theorem TRANS_PMATCH (asl1 asl2 : List term) (c1 c2 : term) :
    ((match (c1,c2) with
     | (Comb eql m1,Comb (Comb (Const eqName _t) m2) r) => if eqName = mlit "=" then
         (match eql with
          | Comb (Const eqName _ty) _l => if eqName = mlit "=" then
              if aconv m1 m2 then st_ex_return (Sequent (term_union asl1 asl2) (Comb eql r))
              else failwith (mlit "TRANS")
            else failwith (mlit "TRANS")
          | _ => failwith (mlit "TRANS"))
       else failwith (mlit "TRANS")
     | _ => failwith (mlit "TRANS")) : holKernel.M thm) =
    PMATCH (c1,c2)
      [PMATCH_ROW (fun (eql,m1,_t,m2,r) => (Comb eql m1,Comb (Comb (Const (mlit "=") _t) m2) r)) (fun _ => True)
         (fun (eql,m1,_t,m2,r) => PMATCH eql
             [PMATCH_ROW (fun (_ty,_l) => Comb (Const (mlit "=") _ty) _l) (fun _ => True)
                (fun (_ty,_l) => if aconv m1 m2 then st_ex_return (Sequent (term_union asl1 asl2) (Comb eql r))
                  else failwith (mlit "TRANS")),
              PMATCH_ROW (fun x => x) (fun _ => True) (fun _ => failwith (mlit "TRANS"))]),
       PMATCH_ROW (fun x => x) (fun _ => True) (fun _ => failwith (mlit "TRANS"))] := by
  split
  · rename_i heq
    obtain ⟨ha,hb⟩ := Prod.mk.inj heq
    subst c1 c2
    split
    · rename_i h
      subst_vars
      apply hit
      · simp
      · simp only [Prod.forall, Prod.mk.injEq, term.Comb.injEq, term.Const.injEq, true_and, and_imp]
        intros
        subst_vars
        split
        · split
          · subst_vars
            apply hit <;> simp <;> grind
          · rw [miss]
            · apply hit <;> simp
            · simp; grind
        · rw [miss]
          · apply hit <;> simp
          · simp only [Prod.forall]; grind
    · rw [miss]
      · apply hit <;> simp
      · simp; grind
  · rename_i hn
    rw [miss]
    · apply hit <;> simp
    · simp only [Prod.forall]
      intro x m t l r he
      exact hn _ _ _ _ _ _ he.symm

/- HOL4: ^(rhs(concl(SPEC_ALL MK_COMB_def))) =
   pmatch (c1,c2) of
     (Comb (Comb (Const «=» _) l1) r1, Comb (Comb (Const «=» _) l2) r2) =>
       do r1_ty <- type_of r1;
          (pmatch r1_ty of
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
theorem MK_COMB_PMATCH (asl1 asl2 : List term) (c1 c2 : term) :
    ((match (c1,c2) with
     | (Comb (Comb (Const eqName _t1) l1) r1,Comb (Comb (Const otherEqName _t2) l2) r2) => if eqName = mlit "=" ∧ otherEqName = mlit "=" then
         st_ex_bind (type_of r1) (fun r1_ty =>
           (match r1_ty with
            | Tyapp funName [ty,_out] => if funName = mlit "fun" then
                st_ex_bind (type_of r2) (fun r2_ty =>
                  if r2_ty = ty then
                    st_ex_bind (safe_mk_eq (Comb l1 l2) (Comb r1 r2)) (fun eq =>
                      st_ex_return (Sequent (term_union asl1 asl2) eq))
                  else failwith (mlit "MK_COMB: types do not agree"))
              else failwith (mlit "MK_COMB: types do not agree")
            | _ => failwith (mlit "MK_COMB: types do not agree")))
       else failwith (mlit "MK_COMB: not both equations")
     | _ => failwith (mlit "MK_COMB: not both equations")) : holKernel.M thm) =
    PMATCH (c1,c2)
      [PMATCH_ROW (fun (_t1,l1,r1,_t2,l2,r2) => (Comb (Comb (Const (mlit "=") _t1) l1) r1,Comb (Comb (Const (mlit "=") _t2) l2) r2)) (fun _ => True)
         (fun (_t1,l1,r1,_t2,l2,r2) => st_ex_bind (type_of r1) (fun r1_ty =>
             PMATCH r1_ty
               [PMATCH_ROW (fun (ty,_out) => Tyapp (mlit "fun") [ty,_out]) (fun _ => True)
                  (fun (ty,_out) => st_ex_bind (type_of r2) (fun r2_ty =>
                      if r2_ty = ty then
                        st_ex_bind (safe_mk_eq (Comb l1 l2) (Comb r1 r2)) (fun eq =>
                          st_ex_return (Sequent (term_union asl1 asl2) eq))
                      else failwith (mlit "MK_COMB: types do not agree"))),
                PMATCH_ROW (fun x => x) (fun _ => True) (fun _ => failwith (mlit "MK_COMB: types do not agree"))])),
       PMATCH_ROW (fun x => x) (fun _ => True) (fun _ => failwith (mlit "MK_COMB: not both equations"))] := by
  split
  · rename_i heq
    obtain ⟨ha,hb⟩ := Prod.mk.inj heq
    subst c1 c2
    split
    · rename_i h
      obtain ⟨rfl,rfl⟩ := h
      apply hit
      · simp
      · simp only [Prod.forall, Prod.mk.injEq, term.Comb.injEq, term.Const.injEq, true_and, and_imp]
        intros
        subst_vars
        congr 1
        funext ty
        split
        · split
          · subst_vars
            apply hit <;> simp <;> grind
          · rw [miss]
            · apply hit <;> simp
            · simp; grind
        · rw [miss]
          · apply hit <;> simp
          · simp only [Prod.forall]; grind
    · rw [miss]
      · apply hit <;> simp
      · simp; grind
  · rename_i hn
    rw [miss]
    · apply hit <;> simp
    · simp only [Prod.forall]
      intro t l r u a b he
      exact hn _ _ _ _ _ _ _ _ he.symm

/- HOL4: ^(rhs(concl(SPEC_ALL ABS_def))) =
    pmatch (v,c) of
      (Var _ _, Comb (Comb (Const «=» _) l) r) =>
        if EXISTS (vfree_in v) asl
        then failwith «ABS: variable is free in assumptions»
        else do eq <- safe_mk_eq (Abs v l) (Abs v r) ;
                return (Sequent asl eq) od
    | (_, _) => failwith «ABS: not an equation» -/
theorem ABS_PMATCH (v : term) (asl : List term) (c : term) :
    ((match (v,c) with
     | (Var _n _vty,Comb (Comb (Const eqName _ty) l) r) => if eqName = mlit "=" then
         if EXISTS (holSyntaxExtra.vfree_in v) asl then
           failwith (mlit "ABS: variable is free in assumptions")
         else st_ex_bind (safe_mk_eq (Abs v l) (Abs v r)) (fun eq => st_ex_return (Sequent asl eq))
       else failwith (mlit "ABS: not an equation")
     | _ => failwith (mlit "ABS: not an equation")) : holKernel.M thm) =
    PMATCH (v,c)
      [PMATCH_ROW (fun (_n,_vty,_ty,l,r) => (Var _n _vty,Comb (Comb (Const (mlit "=") _ty) l) r)) (fun _ => True)
         (fun (_n,_vty,_ty,l,r) => if EXISTS (holSyntaxExtra.vfree_in v) asl then
             failwith (mlit "ABS: variable is free in assumptions")
           else st_ex_bind (safe_mk_eq (Abs v l) (Abs v r)) (fun eq => st_ex_return (Sequent asl eq))),
       PMATCH_ROW (fun (x,y) => (x,y)) (fun _ => True) (fun _ => failwith (mlit "ABS: not an equation"))] := by
  split
  · rename_i heq
    cases Prod.mk.inj heq with
    | intro hv hc =>
      subst v c
      split
      · subst_vars; apply hit <;> simp <;> grind
      · rw [miss]
        · apply hit <;> simp
        · simp; grind
  · rw [miss]
    · apply hit <;> simp
    · rename_i hn
      simp only [Prod.forall]
      intro a b t l r h
      exact hn _ _ _ _ _ _ h.symm

/- HOL4: ^(rhs(concl(SPEC_ALL BETA_def))) =
    pmatch tm of
      Comb (Abs v bod) arg =>
        if arg = v then do eq <- safe_mk_eq tm bod ; return (Sequent [] eq) od
        else failwith «BETA: not a trivial beta-redex»
    | _ => failwith «BETA: not a trivial beta-redex» -/
theorem BETA_PMATCH (tm : term) :
    ((match tm with
     | Comb (Abs v bod) arg => if arg = v then
         st_ex_bind (safe_mk_eq tm bod) (fun eq => st_ex_return (Sequent [] eq))
       else failwith (mlit "BETA: not a trivial beta-redex")
     | _ => failwith (mlit "BETA: not a trivial beta-redex")) : holKernel.M thm) =
    PMATCH tm
      [PMATCH_ROW (fun (v,bod,arg) => Comb (Abs v bod) arg) (fun _ => True)
         (fun (v,bod,arg) => if arg = v then
             st_ex_bind (safe_mk_eq tm bod) (fun eq => st_ex_return (Sequent [] eq))
           else failwith (mlit "BETA: not a trivial beta-redex")),
       PMATCH_ROW (fun x => x) (fun _ => True) (fun _ => failwith (mlit "BETA: not a trivial beta-redex"))] := by
  split
  · apply hit <;> simp <;> grind
  · rw [miss]
    · apply hit <;> simp
    · simp only [Prod.forall]; grind

/- HOL4: ^(rhs(concl(SPEC_ALL EQ_MP_def))) =
    pmatch eq of
      Comb (Comb (Const «=» _) l) r =>
        if aconv l c then return (Sequent (term_union asl1 asl2) r)
                     else failwith «EQ_MP»
    | _ => failwith «EQ_MP» -/
theorem EQ_MP_PMATCH (asl1 asl2 : List term) (eq c : term) :
    ((match eq with
     | Comb (Comb (Const eqName _ty) l) r => if eqName = mlit "=" then
         if aconv l c then st_ex_return (Sequent (term_union asl1 asl2) r)
         else failwith (mlit "EQ_MP")
       else failwith (mlit "EQ_MP")
     | _ => failwith (mlit "EQ_MP")) : holKernel.M thm) =
    PMATCH eq
      [PMATCH_ROW (fun (_ty,l,r) => Comb (Comb (Const (mlit "=") _ty) l) r) (fun _ => True)
         (fun (_ty,l,r) => if aconv l c then st_ex_return (Sequent (term_union asl1 asl2) r)
           else failwith (mlit "EQ_MP")),
       PMATCH_ROW (fun x => x) (fun _ => True) (fun _ => failwith (mlit "EQ_MP"))] := by
  split
  · split
    · subst_vars
      apply hit <;> simp <;> grind
    · rw [miss]
      · apply hit <;> simp
      · simp; grind
  · rw [miss]
    · apply hit <;> simp
    · simp only [Prod.forall]; grind

/- HOL4: ^(rhs(concl(SPEC_ALL SYM_def))) =
    pmatch eq of
      Comb (Comb (Const «=» t) l) r =>
        return (Sequent asl (Comb (Comb (Const «=» t) r) l))
    | _ => failwith «SYM» -/
theorem SYM_PMATCH (asl : List term) (eq : term) :
    ((match eq with
     | Comb (Comb (Const eqName t) l) r => if eqName = mlit "=" then
         st_ex_return (Sequent asl (Comb (Comb (Const (mlit "=") t) r) l))
       else failwith (mlit "SYM")
     | _ => failwith (mlit "SYM")) : holKernel.M thm) =
    PMATCH eq
      [PMATCH_ROW (fun (t,l,r) => Comb (Comb (Const (mlit "=") t) l) r) (fun _ => True)
         (fun (t,l,r) => st_ex_return (Sequent asl (Comb (Comb (Const (mlit "=") t) r) l))),
       PMATCH_ROW (fun x => x) (fun _ => True) (fun _ => failwith (mlit "SYM"))] := by
  split
  · split
    · subst_vars
      apply hit <;> simp <;> grind
    · rw [miss]
      · apply hit <;> simp
      · simp; grind
  · rw [miss]
    · apply hit <;> simp
    · simp only [Prod.forall]; grind

end holKernelPmatch
