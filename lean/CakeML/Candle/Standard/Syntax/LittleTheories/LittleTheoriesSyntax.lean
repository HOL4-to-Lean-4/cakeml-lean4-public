import CakeML.Candle.Standard.Syntax.HolSyntaxExtra
import CakeML.Prelude.ErrorMonad
import CakeML.Prelude.CandleSizes
import CakeML.Prelude.TypeDefinition

noncomputable section
open Classical
namespace littleTheoriesSyntax
open HOL mlstring holSyntaxLib holSyntax holSyntaxExtra

/- HOL4: Type SIG = “:((mlstring |-> num) # (mlstring |-> type))” -/
abbrev SIG := holSyntax.sig



/- HOL4: Datatype: ethy = <| tms: mlstring |-> type;
                    tys: mlstring |-> num;
                    axs: term set;
                    etms: mlstring |-> type;
                    etys: mlstring |-> num;
                    eaxs: term set |> -/
structure ethy where
  tms : tmsig
  tys : tysig
  axs : set term
  etms : tmsig
  etys : tysig
  eaxs : set term
instance : Inhabited ethy := ⟨⟨FEMPTY,FEMPTY,EMPTY,FEMPTY,FEMPTY,EMPTY⟩⟩

/- HOL4: ∀f5 f f0 f1 f2 f3 f4. ethy f f0 f1 f2 f3 f4 with tms updated_by f5 = ethy (f5 f) f0 f1 f2 f3 f4 -/
def ethy.tms_fupd (f : (tmsig) → tmsig) (s : ethy) := { s with tms := f s.tms }

/- HOL4: ∀f5 f f0 f1 f2 f3 f4. ethy f f0 f1 f2 f3 f4 with tys updated_by f5 = ethy f (f5 f0) f1 f2 f3 f4 -/
def ethy.tys_fupd (f : (tysig) → tysig) (s : ethy) := { s with tys := f s.tys }

/- HOL4: ∀f5 f f0 f1 f2 f3 f4. ethy f f0 f1 f2 f3 f4 with axs updated_by f5 = ethy f f0 (f5 f1) f2 f3 f4 -/
def ethy.axs_fupd (f : (set term) → set term) (s : ethy) := { s with axs := f s.axs }

/- HOL4: ∀f5 f f0 f1 f2 f3 f4. ethy f f0 f1 f2 f3 f4 with etms updated_by f5 = ethy f f0 f1 (f5 f2) f3 f4 -/
def ethy.etms_fupd (f : (tmsig) → tmsig) (s : ethy) := { s with etms := f s.etms }

/- HOL4: ∀f5 f f0 f1 f2 f3 f4. ethy f f0 f1 f2 f3 f4 with etys updated_by f5 = ethy f f0 f1 f2 (f5 f3) f4 -/
def ethy.etys_fupd (f : (tysig) → tysig) (s : ethy) := { s with etys := f s.etys }

/- HOL4: ∀f5 f f0 f1 f2 f3 f4. ethy f f0 f1 f2 f3 f4 with eaxs updated_by f5 = ethy f f0 f1 f2 f3 (f5 f4) -/
def ethy.eaxs_fupd (f : (set term) → set term) (s : ethy) := { s with eaxs := f s.eaxs }

/- HOL4: ∀a0 a1 a2 a3 a4 a5 f. ethy_CASE (ethy a0 a1 a2 a3 a4 a5) f = f a0 a1 a2 a3 a4 a5 -/
def ethy_CASE (s : ethy) (f : (tmsig) → (tysig) → (set term) → (tmsig) → (tysig) → (set term) → α) :=
  f s.tms s.tys s.axs s.etms s.etys s.eaxs

/- HOL4: (∀a. ethy_ABS (ethy_REP a) = a) ∧ ∀r. (λx. T) r ⇔ ethy_REP (ethy_ABS r) = r -/
opaque ethy_bij : HOL.Aux.DatatypeBijection ((tmsig) × (tysig) × (set term) × (tmsig) × (tysig) × (set term)) ethy := {
  abs := fun (v0, v1, v2, v3, v4, v5) => ⟨v0, v1, v2, v3, v4, v5⟩
  rep := fun s => (s.tms, s.tys, s.axs, s.etms, s.etys, s.eaxs)
  abs_rep := by intro x; cases x <;> rfl
  rep_abs := by intro x; cases x <;> rfl
}

/- HOL4: (∀a. ethy_ABS (ethy_REP a) = a) ∧ ∀r. (λx. T) r ⇔ ethy_REP (ethy_ABS r) = r -/
def ethy_ABS := ethy_bij.abs

/- HOL4: (∀a. ethy_ABS (ethy_REP a) = a) ∧ ∀r. (λx. T) r ⇔ ethy_REP (ethy_ABS r) = r -/
def ethy_REP := ethy_bij.rep

/- HOL4: ethy_CONS = ethy_ABS -/
def ethy_CONS := ethy_bij.abs
/- HOL4: ∀a0 a1 a2 a3 a4 a5.
    ethy_size (ethy a0 a1 a2 a3 a4 a5) =
    1 +
    (fmap_size (λk. 0) (λv. 1 + type_size v) a0 +
     (fmap_size (λk. 0) ($+ 1) a1 + (fmap_size (λk. 0) (λv. 1 + type_size v) a3 + fmap_size (λk. 0) ($+ 1) a4))) -/
def ethy_size (s : ethy) :=
  1 + (fmap_size (fun _ => 0) (fun v => 1 + type_size v) s.tms +
    (fmap_size (fun _ => 0) (1 + ·) s.tys +
    (fmap_size (fun _ => 0) (fun v => 1 + type_size v) s.etms +
    fmap_size (fun _ => 0) (1 + ·) s.etys)))



/- HOL4: Definition ctys_def:
  ctys thy = thy.tys ⊌ thy.etys -/
def ctys (s : ethy) := FUNION s.tys s.etys



/- HOL4: Definition ctms_def:
  ctms thy = thy.tms ⊌ thy.etms -/
def ctms (s : ethy) := FUNION s.tms s.etms



/- HOL4: Definition sigof'_def:
  sigof' thy = (thy.tys, thy.tms) -/
def sigof' (s : ethy) : SIG := (s.tys,s.tms)



/- HOL4: Definition term_ok'_def:
  (term_ok' thy' (Var x ty) ⇔ type_ok thy'.ctys ty) ∧
  (term_ok' thy' (Const name ty) ⇔
     ∃ty0. FLOOKUP thy'.ctms name = SOME ty0 ∧
           type_ok thy'.ctys ty ∧
           is_instance ty0 ty) ∧
  (term_ok' thy' (Comb tm1 tm2) ⇔
     term_ok' thy' tm1 ∧
     term_ok' thy' tm2 ∧
     welltyped (Comb tm1 tm2)) ∧
  (term_ok' thy' (Abs v tm) ⇔
     ∃x ty.
       v = Var x ty ∧
       type_ok thy'.ctys ty ∧
       term_ok' thy' tm) -/
def term_ok' (s : ethy) : term → Prop
  | Var _ t => type_ok (ctys s) t
  | Const n t => ∃ u, FLOOKUP (ctms s) n = some u ∧ type_ok (ctys s) t ∧ is_instance u t
  | Comb a b => term_ok' s a ∧ term_ok' s b ∧ welltyped (Comb a b)
  | Abs v b => ∃ n t, v = Var n t ∧ type_ok (ctys s) t ∧ term_ok' s b

/- HOL4: (mlstring |-> (mlstring list # type)) # (mlstring |-> (term # type)) -/
abbrev ESub := fmap mlstring (List mlstring × type) × fmap mlstring (term × type)



/- HOL4: Definition ty_esubst_def:
  (ty_esubst _ (Tyvar n) = Tyvar n) ∧
  (ty_esubst σ (Tyapp n ts) =
   case FLOOKUP (FST σ) n of
   | NONE => Tyapp n (MAP (ty_esubst σ) ts)
   | SOME (params, body) =>
       TYPE_SUBST (ZIP (MAP (ty_esubst σ) ts, MAP Tyvar params)) body) -/
def ty_esubst (σ : fmap mlstring (List mlstring × type) × α) : type → type
  | Tyvar n => Tyvar n
  | Tyapp n ts =>
    let us := ts.map (ty_esubst σ)
    match FLOOKUP σ.1 n with
    | none => Tyapp n us
    | some (ps,b) => TYPE_SUBST (ZIP (us, MAP Tyvar ps)) b



/- HOL4: Definition esubst_sig_def:
  esubst_sig σ (tys, tms) = (tys, ty_esubst σ o_f tms) -/
def esubst_sig (σ : fmap mlstring (List mlstring × type) × α) (s : β × fmap γ type) :=
  (s.1,o_f (ty_esubst σ) s.2)



/- HOL4: Definition try_def:
  try (return v) f = return v ∧
  try (error e) f = f e -/
def «try» : errorMonad.error α β → (β → errorMonad.error α γ) → errorMonad.error α γ
  | .return x,_ => .return x
  | .error e,f => f e



/- HOL4: Definition tm_names_def[simp]:
  tm_names (Var n _) = [n] ∧
  tm_names (Const _ _) = [] ∧
  tm_names (Comb t1 t2) = tm_names t1 ++ tm_names t2 ∧
  tm_names (Abs v body) = tm_names v ++ tm_names body -/
def tm_names : term → List mlstring
  | Var n _ => [n]
  | Const _ _ => []
  | Comb a b | Abs a b => tm_names a ++ tm_names b

namespace Aux
theorem strlen_bound {n : mlstring} {l : List mlstring} (h : MEM n l) :
    strlen n ≤ (l.map strlen).sum := by
  induction l with
  | nil => contradiction
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp h with rfl|h
    · omega
    · have := ih h
      omega
end Aux



/- HOL4: Definition nvar_aux:
  nvar_aux nms n = if MEM n nms
                   then nvar_aux nms (n ^ implode "'")
                   else n -/
def nvar_aux (ns : List mlstring) (n : mlstring) : mlstring :=
  if h : MEM n ns then nvar_aux ns (strcat n (mlit "'")) else n
termination_by (ns.map strlen).sum + 1 - strlen n
decreasing_by
  have := Aux.strlen_bound h
  rw [strlen_strcat, _root_.Aux.strlen_mlit_prime]
  omega



/- HOL4: Definition NVARIANT:
  NVARIANT n avds tm = nvar_aux (tm_names tm ++ avds) n -/
def NVARIANT (n : mlstring) (avds : List mlstring) (t : term) := nvar_aux (tm_names t ++ avds) n



/- HOL4: Definition esubst_ty0_def:
  (esubst_ty0 env (σ:(mlstring |-> (mlstring list # type)) # (mlstring |-> (term # type))) avds (Var n ty) =
   let
     tm = Var n ty;
     tm' = Var n (ty_esubst σ ty)
   in if REV_ASSOCD tm' env tm = tm then
        return tm'
      else error tm') ∧
  (esubst_ty0 env σ avds (Const n ty) =
   return $ Const n (ty_esubst σ ty)) ∧
  (esubst_ty0 env σ avds (Comb t1 t2) =
   do
     t1' <- esubst_ty0 env σ avds t1;
     t2' <- esubst_ty0 env σ avds t2;
     return $ Comb t1' t2'
   od) ∧
  (esubst_ty0 env σ avds (Abs v body) =
   let
     (n, ty) = dest_var v;
     ty' = ty_esubst σ ty;
     v' = Var n ty'
   in try
      do
        body' <- esubst_ty0 ((v, v')::env) σ avds body;
        return $ Abs v' body'
      od
      (λbad_v.
         if bad_v ≠ v' then
           error bad_v
         else
           do
             body1 <- esubst_ty0 [] σ avds body;
             n' <<- NVARIANT n avds body1;
             body' <<- VSUBST [(Var n' ty, Var n ty)] body;
             env'' <<- (Var n' ty, Var n' ty')::env;
             body'' <- esubst_ty0 env'' σ avds body';
             return $ Abs (Var n' ty') body''
           od)) -/
def esubst_ty0 (env : List (term × term)) (σ : ESub) (avds : List mlstring) (tm : term) :
    errorMonad.error term term :=
  match tm with
  | Var n t =>
    let w := Var n (ty_esubst σ t)
    if REV_ASSOCD w env (Var n t) = Var n t then .return w else .error w
  | Const n t => .return (Const n (ty_esubst σ t))
  | Comb a b =>
    errorMonad.bind (esubst_ty0 env σ avds a) fun x =>
    errorMonad.bind (esubst_ty0 env σ avds b) fun y => .return (Comb x y)
  | Abs v b =>
    let n := (dest_var v).1
    let t := (dest_var v).2
    let u := ty_esubst σ t
    let w := Var n u
    «try» (errorMonad.bind (esubst_ty0 ((v,w)::env) σ avds b) fun x => .return (Abs w x))
      fun bad =>
        if bad ≠ w then .error bad else
        errorMonad.bind (esubst_ty0 [] σ avds b) fun x =>
        let m := NVARIANT n avds x
        let b' := VSUBST [(Var m t,Var n t)] b
        errorMonad.bind (esubst_ty0 ((Var m t,Var m u)::env) σ avds b') fun y =>
          .return (Abs (Var m u) y)
termination_by holSyntax.sizeof tm
decreasing_by
  all_goals simp only [holSyntax.sizeof]
  all_goals try omega
  rw [_root_.Aux.sizeof_VSUBST _ _ (by simp)]
  omega



/- HOL4: Definition esubst_ty_def:
  esubst_ty σ avds tm =
  case esubst_ty0 [] σ avds tm of
  | return v => v
  | error e => ARB (* see esubst_ty0_always_returns *) -/
def esubst_ty (σ : ESub) (avds : List mlstring) (t : term) : term :=
  match esubst_ty0 [] σ avds t with
  | .return v => v
  | .error _ => ARB



/- HOL4: Definition esubst_tm_def:
  esubst_tm σ (Var n ty) = Var n ty ∧
  esubst_tm σ (Abs v t) = Abs v (esubst_tm σ t) ∧
  esubst_tm σ (Comb t1 t2) = Comb (esubst_tm σ t1) (esubst_tm σ t2) ∧
  esubst_tm σ (Const n ty) =
    case FLOOKUP (SND σ) n of
    | NONE => Const n ty
    | SOME (repl, decl_ty) =>
        case match_type (ty_esubst σ decl_ty) ty of
        | NONE => ARB (* unreachable with esubsts_ok *)
        | SOME tyin => INST tyin repl -/
def esubst_tm (σ : ESub) : term → term
  | Var n t => Var n t
  | Abs v t => Abs v (esubst_tm σ t)
  | Comb a b => Comb (esubst_tm σ a) (esubst_tm σ b)
  | Const n t =>
    match FLOOKUP σ.2 n with
    | none => Const n t
    | some (r,d) =>
      match match_type (ty_esubst σ d) t with
      | none => ARB
      | some i => INST i r



/- HOL4: Definition esubst_def:
  esubst σ avds tm = esubst_tm σ (esubst_ty σ avds tm) -/
def esubst (σ : ESub) (avds : List mlstring) (t : term) := esubst_tm σ (esubst_ty σ avds t)



/- HOL4: Definition esubst_thy_def:
  esubst_thy σ thy =
  thy with <| axs  := IMAGE (esubst σ []) thy.axs;
              etms := ty_esubst σ o_f thy.etms;
              eaxs := IMAGE (esubst σ []) thy.eaxs |> -/
def esubst_thy (σ : ESub) (s : ethy) :=
  {s with axs := IMAGE (esubst σ []) s.axs, etms := o_f (ty_esubst σ) s.etms,
          eaxs := IMAGE (esubst σ []) s.eaxs}



/- HOL4: Definition vsubst_tys_ok_def:
  vsubst_tys_ok ilist =
  (∀s s'. MEM (s',s) ilist ⇒
          ∃x ty. (s = Var x ty) ∧ s' has_type ty) -/
def vsubst_tys_ok (i : List (term × term)) :=
  ∀ s r, MEM (r,s) i → ∃ x t, s = Var x t ∧ has_type r t



/- HOL4: Definition env_ok_def:
  env_ok env =
  (∀v1 v2. MEM (v1, v2) env
            ⇒ ∃n t1 t2. v1 = Var n t1 ∧ v2 = Var n t2) -/
def env_ok (e : List (term × term)) :=
  ∀ v w, MEM (v,w) e → ∃ n t u, v = Var n t ∧ w = Var n u



/- HOL4: Definition FVs_def[simp]:
  FVs (Var n ty) = {(n, ty)} ∧
  FVs (Const _ _) = {} ∧
  FVs (Comb t1 t2) = FVs t1 ∪ FVs t2 ∧
  FVs (Abs v body) = FVs body DIFF FVs v -/
def FVs : term → set (mlstring × type)
  | Var n t => INSERT (n,t) EMPTY
  | Const _ _ => EMPTY
  | Comb a b => UNION (FVs a) (FVs b)
  | Abs v b => DIFF (FVs b) (FVs v)



/- HOL4: Definition free_names:
  free_names tm = { n | ∃ty. (n, ty) ∈ FVs tm } -/
def free_names (t : term) : set mlstring := fun n => ∃ u, (n,u) ∈ FVs t



/- HOL4: Definition alist_to_fm_def[simp]:
  alist_to_fm [] = FEMPTY ∧
  alist_to_fm ((v, k)::rest) = alist_to_fm rest |+ (k, v) -/
def alist_to_fm : List (α × β) → fmap β α
  | [] => FEMPTY
  | (v,k)::l => FUPDATE (alist_to_fm l) (k,v)



/- HOL4: Definition VSUBSTfm:
  (VSUBSTfm fm (Var x ty) = case FLOOKUP fm (Var x ty) of
                             NONE => Var x ty
                            | SOME t => t) ∧
  (VSUBSTfm fm (Const x ty) = Const x ty) ∧
  (VSUBSTfm fm (Comb t1 t2) = Comb (VSUBSTfm fm t1) (VSUBSTfm fm t2)) ∧
  (VSUBSTfm fm (Abs v t) = let
                             fm' = fm \\ v;
                             t' = VSUBSTfm fm' t
                           in if ∃k w. FLOOKUP fm' k = SOME w ∧ VFREE_IN v w ∧ VFREE_IN k t
                              then (let
                                      (x,ty) = dest_var v;
                                      z = Var (VARIANT t' (explode x) ty) ty;
                                      fm'' = fm' |+ (v, z)
                                    in
                                      Abs z (VSUBSTfm fm'' t))
                              else Abs v t') -/
def VSUBSTfm (f : fmap term term) : term → term
  | Var x t => (FLOOKUP f (Var x t)).getD (Var x t)
  | Const x t => Const x t
  | Comb a b => Comb (VSUBSTfm f a) (VSUBSTfm f b)
  | Abs v b =>
    let g := fdomsub f v
    let a := VSUBSTfm g b
    if ∃ k w, FLOOKUP g k = some w ∧ VFREE_IN v w ∧ VFREE_IN k b then
      let (x,t) := dest_var v
      let z := Var (VARIANT a (explode x) t) t
      Abs z (VSUBSTfm (FUPDATE g (v,z)) b)
    else Abs v a



/- HOL4: Overload is_monomorphic = “λty. tyvars ty = []” -/
abbrev is_monomorphic (ty : type) := tyvars ty = []



/- HOL4: Definition tycons_def:
  tycons (Tyvar _) = {} ∧
  tycons (Tyapp n ts) = {n} ∪ BIGUNION (IMAGE tycons (set ts)) -/
def tycons : type → set mlstring
  | Tyvar _ => EMPTY
  | Tyapp n ts => UNION (INSERT n EMPTY) (BIGUNION (LIST_TO_SET (ts.map tycons)))



/- HOL4: Definition esubsts_ok_def:
  esubsts_ok (sig:SIG) (σ:(mlstring |-> (mlstring list # type)),
                         θ:(mlstring |-> (term # type))) ⇔
    strlit "=" ∉ FDOM θ ∧
    strlit "bool" ∉ FDOM σ ∧
    strlit "fun" ∉ FDOM σ ∧
    (∀tynm. tynm ∈ FDOM σ ⇒
            ∃a params body. FLOOKUP (tysof sig) tynm = SOME a ∧
              σ ' tynm = (params, body) ∧
              LENGTH params = a ∧
              set (tyvars body) ⊆ set params ∧
              type_ok (tysof sig) body ∧
              DISJOINT (tycons body) (FDOM σ)) ∧
    (∀tmnm. tmnm ∈ FDOM θ ⇒
            ∃ty repl decl_ty. FLOOKUP (tmsof sig) tmnm = SOME ty ∧
              θ ' tmnm = (repl, decl_ty) ∧
              decl_ty = ty ∧
              CLOSED repl ∧
              set (tvars repl) ⊆ set (tyvars (typeof repl)) ∧
              term_ok (esubst_sig (σ,θ) sig) repl ∧
              typeof repl = ty_esubst (σ,θ) ty) -/
def esubsts_ok (s : SIG) (p : ESub) : Prop :=
  let (σ,θ) := p
  mlit "=" ∉ FDOM θ ∧ mlit "bool" ∉ FDOM σ ∧ mlit "fun" ∉ FDOM σ ∧
  (∀ n, n ∈ FDOM σ → ∃ a ps b, FLOOKUP s.1 n = some a ∧ FAPPLY σ n = (ps,b) ∧
    ps.length = a ∧ SUBSET (LIST_TO_SET (tyvars b)) (LIST_TO_SET ps) ∧
    type_ok s.1 b ∧ DISJOINT (tycons b) (FDOM σ)) ∧
  (∀ n, n ∈ FDOM θ → ∃ t r d, FLOOKUP s.2 n = some t ∧ FAPPLY θ n = (r,d) ∧ d = t ∧
    CLOSED r ∧ SUBSET (LIST_TO_SET (tvars r)) (LIST_TO_SET (tyvars (typeof r))) ∧
    term_ok (esubst_sig p s) r ∧ typeof r = ty_esubst p t)



/- HOL4: Definition esubsts_ok'_def:
  esubsts_ok' (thy:ethy) (σ:(mlstring |-> (mlstring list # type)),
                           θ:(mlstring |-> (term # type))) ⇔
    strlit "=" ∉ FDOM θ ∧
    strlit "bool" ∉ FDOM σ ∧
    strlit "fun" ∉ FDOM σ ∧
    (FDOM σ ⊆ FDOM thy.etys) ∧
    (∀tynm. tynm ∈ FDOM σ ⇒
            ∃params body. σ ' tynm = (params, body) ∧
              LENGTH params = thy.etys ' tynm ∧
              set (tyvars body) ⊆ set params ∧
              type_ok thy.ctys body ∧
              DISJOINT (tycons body) (FDOM σ)) ∧
    (FDOM θ ⊆ FDOM thy.etms) ∧
    (∀tmnm. tmnm ∈ FDOM θ ⇒
            ∃repl decl_ty. θ ' tmnm = (repl, decl_ty) ∧
              decl_ty = thy.etms ' tmnm ∧
              CLOSED repl ∧
              set (tvars repl) ⊆ set (tyvars (typeof repl)) ∧
              term_ok' (esubst_thy (σ,θ) thy) repl ∧
              typeof repl = ty_esubst (σ,θ) decl_ty) -/
def esubsts_ok' (s : ethy) (p : ESub) : Prop :=
  let (σ,θ) := p
  mlit "=" ∉ FDOM θ ∧ mlit "bool" ∉ FDOM σ ∧ mlit "fun" ∉ FDOM σ ∧
  SUBSET (FDOM σ) (FDOM s.etys) ∧
  (∀ n, n ∈ FDOM σ → ∃ ps b, FAPPLY σ n = (ps,b) ∧ ps.length = FAPPLY s.etys n ∧
    SUBSET (LIST_TO_SET (tyvars b)) (LIST_TO_SET ps) ∧
    type_ok (ctys s) b ∧ DISJOINT (tycons b) (FDOM σ)) ∧
  SUBSET (FDOM θ) (FDOM s.etms) ∧
  (∀ n, n ∈ FDOM θ → ∃ r d, FAPPLY θ n = (r,d) ∧ d = FAPPLY s.etms n ∧ CLOSED r ∧
    SUBSET (LIST_TO_SET (tvars r)) (LIST_TO_SET (tyvars (typeof r))) ∧
    term_ok' (esubst_thy p s) r ∧ typeof r = ty_esubst p d)



/- HOL4: Definition esubsts_total_def:
  esubsts_total (thy:ethy) (σ, θ) ⇔
    (∀tyn. tyn ∈ FDOM σ ⇔ tyn ∈ FDOM thy.etys) ∧
    (∀tmn. tmn ∈ FDOM θ ⇔ tmn ∈ FDOM thy.etms) -/
def esubsts_total (s : ethy) (p : fmap mlstring α × fmap mlstring β) :=
  (∀ n, n ∈ FDOM p.1 ↔ n ∈ FDOM s.etys) ∧ (∀ n, n ∈ FDOM p.2 ↔ n ∈ FDOM s.etms)



/- HOL4: Definition no_var_collapse:
  no_var_collapse (σ:(mlstring |-> (mlstring list # type)) # (mlstring |-> (term # type))) tm ⇔
    ∀x ty1 ty2.
      VFREE_IN (Var x ty1) tm ∧ VFREE_IN (Var x ty2) tm ∧ ty1 ≠ ty2 ⇒
      ty_esubst σ ty1 ≠ ty_esubst σ ty2 -/
def no_var_collapse (σ : ESub) (t : term) :=
  ∀ x a b, VFREE_IN (Var x a) t ∧ VFREE_IN (Var x b) t ∧ a ≠ b → ty_esubst σ a ≠ ty_esubst σ b



/- HOL4: Definition axioms_ok_def:
  axioms_ok (thy:ethy) axs ⇔
    ∀σ p. esubsts_ok' thy σ ∧ p ∈ axs ⇒ no_var_collapse σ p -/
def axioms_ok (s : ethy) (axs : set term) :=
  ∀ σ p, esubsts_ok' s σ ∧ p ∈ axs → no_var_collapse σ p



/- HOL4: Definition theory_ok'_def:
  theory_ok' (thy:ethy) ⇔
    (∀ty. ty ∈ FRANGE thy.tms ⇒ type_ok thy.tys ty) ∧
    (∀ty. ty ∈ FRANGE thy.etms ⇒ type_ok thy.ctys ty) ∧
    DISJOINT (FDOM thy.tys) (FDOM thy.etys) ∧
    DISJOINT (FDOM thy.tms) (FDOM thy.etms) ∧
    (∀p. p ∈ thy.axs ⇒ term_ok' thy p ∧ p has_type Bool) ∧
    (∀p. p ∈ thy.eaxs ⇒
         term_ok' thy p ∧ p has_type Bool) ∧
    is_std_sig thy.sig -/
def theory_ok' (s : ethy) :=
  (∀ t, t ∈ FRANGE s.tms → type_ok s.tys t) ∧
  (∀ t, t ∈ FRANGE s.etms → type_ok (ctys s) t) ∧
  DISJOINT (FDOM s.tys) (FDOM s.etys) ∧ DISJOINT (FDOM s.tms) (FDOM s.etms) ∧
  (∀ p, p ∈ s.axs → term_ok' s p ∧ has_type p holSyntax.Bool) ∧
  (∀ p, p ∈ s.eaxs → term_ok' s p ∧ has_type p holSyntax.Bool) ∧ is_std_sig (sigof' s)

/- HOL4: Inductive proves':
[~ABS:]
  (¬(EXISTS (VFREE_IN (Var x ty)) h) ∧ type_ok thy.ctys ty ∧
   (thy, es, h) |-' l === r
   ⇒ (thy, es, h) |-' (Abs (Var x ty) l) === (Abs (Var x ty) r))

[~ASSUME:]
  (theory_ok' thy ∧ p has_type Bool ∧ term_ok' thy p
   ⇒ (thy, {}, [p]) |-' p)

[~BETA:]
  (theory_ok' thy ∧ type_ok thy.ctys ty
   ∧ term_ok' thy t
   ⇒ (thy, {}, []) |-' Comb (Abs (Var x ty) t) (Var x ty) === t)

[~DEDUCT_ANTISYM:]
  ((thy, es1, h1) |-' c1 ∧
   (thy, es2, h2) |-' c2
   ⇒ (thy, es1 ∪ es2, term_union (term_remove c2 h1)
                                 (term_remove c1 h2))
     |-' c1 === c2)

[~EQ_MP:]
  ((thy, es1, h1) |-' p === q ∧
   (thy, es2, h2) |-' p' ∧ ACONV p p'
   ⇒ (thy, es1 ∪ es2, term_union h1 h2) |-' q)

[~INST:]
  ((∀s s'. MEM (s',s) ilist ⇒
           ∃x ty. (s = Var x ty) ∧ s' has_type ty
                  ∧ term_ok' thy s') ∧
   (thy, es, h) |-' c
   ⇒ (thy, es, term_image (VSUBST ilist) h) |-' VSUBST ilist c)

[~INST_TYPE:]
  ((EVERY (type_ok thy.ctys) (MAP FST tyin)) ∧
   (thy, es, h) |-' c
   ⇒ (thy, es, term_image (INST tyin) h) |-' INST tyin c)

[~MK_COMB:]
  ((thy, es1, h1) |-' l1 === r1 ∧
   (thy, es2, h2) |-' l2 === r2 ∧
   welltyped(Comb l1 l2)
   ⇒ (thy, es1 ∪ es2, term_union h1 h2) |-' Comb l1 l2 === Comb r1 r2)

[~REFL:]
  (theory_ok' thy ∧ term_ok' thy t
   ⇒ (thy, {}, []) |-' t === t)

[~axioms:]
  (theory_ok' thy ∧ c ∈ thy.axs
   ⇒ (thy, {}, []) |-' c)

[~elim_discharge:]
  ((thy, es1, []) |-' c1 ∧ (thy, es2, h2) |-' c2
   ⇒ (thy, (es2 DIFF {c1}) ∪ es1, h2) |-' c2)

[~elim_inst:]
  ((thy, es, h) |-' c ∧
   theory_ok' thy ∧
   esubsts_ok' thy σ ∧
   axioms_ok thy thy.axs ∧
   axioms_ok thy thy.eaxs ∧
   (∀ax. ax ∈ es ⇒ no_var_collapse σ ax)
   ⇒ (esubst_thy σ thy, IMAGE (esubst σ []) es, term_image (esubst σ []) h) |-'
     esubst σ (FLAT (MAP tm_names h)) c)

[~elim_axioms:]
  (theory_ok' thy ∧ c ∈ thy.eaxs
   ⇒ (thy, {c}, []) |-' c) -/
inductive proves' : ethy × set term × List term → term → Prop
  | ABS : ¬ EXISTS (VFREE_IN (Var x t)) h → type_ok (ctys s) t →
      proves' (s,es,h) (equation l r) →
      proves' (s,es,h) (equation (Abs (Var x t) l) (Abs (Var x t) r))
  | ASSUME : theory_ok' s → has_type q holSyntax.Bool → term_ok' s q → proves' (s,EMPTY,[q]) (q)
  | BETA : theory_ok' s → type_ok (ctys s) t → term_ok' s a →
      proves' (s,EMPTY,[]) (equation (Comb (Abs (Var x t) a) (Var x t)) a)
  | DEDUCT_ANTISYM : proves' (s,es1,h1) (c1) → proves' (s,es2,h2) (c2) →
      proves' (s,UNION es1 es2,term_union (term_remove c2 h1) (term_remove c1 h2)) (equation c1 c2)
  | EQ_MP : proves' (s,es1,h1) (equation p q) → proves' (s,es2,h2) (p') →
      ACONV p p' → proves' (s,UNION es1 es2,term_union h1 h2) (q)
  | INST : (∀ a r, MEM (r,a) i → ∃ x t, a = Var x t ∧ has_type r t ∧ term_ok' s r) →
      proves' (s,es,h) (c) → proves' (s,es,term_image (VSUBST i) h) (VSUBST i c)
  | INST_TYPE : EVERY (type_ok (ctys s)) (MAP Prod.fst i) →
      proves' (s,es,h) (c) → proves' (s,es,term_image (holSyntax.INST i) h) (holSyntax.INST i c)
  | MK_COMB : proves' (s,es1,h1) (equation l1 r1) → proves' (s,es2,h2) (equation l2 r2) →
      welltyped (Comb l1 l2) → proves' (s,UNION es1 es2,term_union h1 h2) (equation (Comb l1 l2) (Comb r1 r2))
  | REFL : theory_ok' s → term_ok' s t → proves' (s,EMPTY,[]) (equation t t)
  | axioms : theory_ok' s → c ∈ ethy.axs s → proves' (s,EMPTY,[]) (c)
  | elim_discharge : proves' (s,es1,[]) c1 → proves' (s,es2,h2) c2 →
      proves' (s,UNION (DIFF es2 (INSERT c1 EMPTY)) es1,h2) c2
  | elim_inst : proves' (s,es,h) c → theory_ok' s → esubsts_ok' s σ →
      axioms_ok s s.axs → axioms_ok s s.eaxs → (∀ a, a ∈ es → no_var_collapse σ a) →
      proves' (esubst_thy σ s, IMAGE (esubst σ []) es, term_image (esubst σ []) h)
        (esubst σ (FLAT (MAP tm_names h)) c)
  | elim_axioms : theory_ok' s → c ∈ ethy.eaxs s → proves' (s,INSERT c EMPTY,[]) c



/- HOL4: Definition lift_thy_def:
  lift_thy (thy:thy) = <| tms := tmsof thy;
                          tys := tysof thy;
                          etms := FEMPTY;
                          etys := FEMPTY;
                          axs := axsof thy;
                          eaxs := {} |> -/
def lift_thy (s : thy) : ethy := ⟨thy_tmsof s,thy_tysof s,axsof s,FEMPTY,FEMPTY,EMPTY⟩



/- HOL4: Definition drop_thy:
  (drop_thy used_eaxs thy'):thy = ((thy'.ctys, thy'.ctms), thy'.axs UNION used_eaxs) -/
def drop_thy (used : set term) (s : ethy) : thy := ((ctys s,ctms s),UNION s.axs used)



/- HOL4: Inductive nproves:
[~ABS:]
  (¬(EXISTS (VFREE_IN (Var x ty)) h) ∧ type_ok (tysof thy) ty ∧
   (thy, h, n) |n- l === r
   ⇒ (thy, h, n + 1) |n- (Abs (Var x ty) l) === (Abs (Var x ty) r))

[~ASSUME:]
  (theory_ok thy ∧ p has_type Bool ∧ term_ok (sigof thy) p
   ⇒ (thy, [p], 0) |n- p)

[~BETA:]
  (theory_ok thy ∧ type_ok (tysof thy) ty ∧ term_ok (sigof thy) t
   ⇒ (thy, [], 0) |n- Comb (Abs (Var x ty) t) (Var x ty) === t)

[~DEDUCT_ANTISYM:]
  ((thy, h1, n) |n- c1 ∧
   (thy, h2, m) |n- c2
   ⇒ (thy, term_union (term_remove c2 h1)
                      (term_remove c1 h2),
      n + m + 1)
   |n- c1 === c2)

[~EQ_MP:]
  ((thy, h1, n) |n- p === q ∧
   (thy, h2, m) |n- p' ∧ ACONV p p'
   ⇒ (thy, term_union h1 h2, n + m + 1) |n- q)

[~INST:]
  ((∀s s'. MEM (s',s) ilist ⇒
             ∃x ty. (s = Var x ty) ∧ s' has_type ty ∧ term_ok (sigof thy) s') ∧
   (thy, h, n) |n- c
   ⇒ (thy, term_image (VSUBST ilist) h, n + 1) |n- VSUBST ilist c)

[~INST_TYPE:]
  ((EVERY (type_ok (tysof thy)) (MAP FST tyin)) ∧
   (thy, h, n) |n- c
   ⇒ (thy, term_image (INST tyin) h, n + 1) |n- INST tyin c)

[~MK_COMB:]
  ((thy, h1, n) |n- l1 === r1 ∧
   (thy, h2, m) |n- l2 === r2 ∧
   welltyped(Comb l1 l2)
   ⇒ (thy, term_union h1 h2, n + m + 1) |n- Comb l1 l2 === Comb r1 r2)

[~REFL:]
  (theory_ok thy ∧ term_ok (sigof thy) t
   ⇒ (thy, [], 0) |n- t === t)

[~axioms:]
  (theory_ok thy ∧ c ∈ (axsof thy)
   ⇒ (thy, [], 0:num) |n- c) -/
inductive nproves : thy × List term × Nat → term → Prop
  | ABS : ¬ EXISTS (VFREE_IN (Var x t)) h → type_ok (thy_tysof s) t →
      nproves (s,h,n) (equation l r) →
      nproves (s,h,n+1) (equation (Abs (Var x t) l) (Abs (Var x t) r))
  | ASSUME : theory_ok s → has_type q holSyntax.Bool → term_ok (sigof s) q → nproves (s,[q],0) (q)
  | BETA : theory_ok s → type_ok (thy_tysof s) t → term_ok (sigof s) a →
      nproves (s,[],0) (equation (Comb (Abs (Var x t) a) (Var x t)) a)
  | DEDUCT_ANTISYM : nproves (s,h1,n) (c1) → nproves (s,h2,m) (c2) →
      nproves (s,term_union (term_remove c2 h1) (term_remove c1 h2),n+m+1) (equation c1 c2)
  | EQ_MP : nproves (s,h1,n) (equation p q) → nproves (s,h2,m) (p') →
      ACONV p p' → nproves (s,term_union h1 h2,n+m+1) (q)
  | INST : (∀ a r, MEM (r,a) i → ∃ x t, a = Var x t ∧ has_type r t ∧ term_ok (sigof s) r) →
      nproves (s,h,n) (c) → nproves (s,term_image (VSUBST i) h,n+1) (VSUBST i c)
  | INST_TYPE : EVERY (type_ok (thy_tysof s)) (MAP Prod.fst i) →
      nproves (s,h,n) (c) → nproves (s,term_image (holSyntax.INST i) h,n+1) (holSyntax.INST i c)
  | MK_COMB : nproves (s,h1,n) (equation l1 r1) → nproves (s,h2,m) (equation l2 r2) →
      welltyped (Comb l1 l2) → nproves (s,term_union h1 h2,n+m+1) (equation (Comb l1 l2) (Comb r1 r2))
  | REFL : theory_ok s → term_ok (sigof s) t → nproves (s,[],0) (equation t t)
  | axioms : theory_ok s → c ∈ axsof s → nproves (s,[],0) (c)



/- HOL4: Datatype:
  update'
  (* Definition of new constants by specification
     ConstSpec witnesses proposition *)
  = ConstSpec ((mlstring # term) list) term
  (* Definition of a new type operator
     TypeDefn name predicate abs_name rep_name *)
  | TypeDefn mlstring term mlstring mlstring
  (* NewType name arity *)
  | NewType mlstring num
  (* NewEliminableType name arity *)
  | NewEliminableType mlstring num
  (* NewConst name type *)
  | NewConst mlstring type
  (* NewEliminableConst name type *)
  | NewEliminableConst mlstring type
  (* NewAxiom proposition *)
  | NewAxiom term
  (* NewEliminableAxiom proposition *)
  | NewEliminableAxiom term -/
inductive update' where
  | ConstSpec : List (mlstring × term) → term → update'
  | TypeDefn : mlstring → term → mlstring → mlstring → update'
  | NewType : mlstring → Nat → update'
  | NewEliminableType : mlstring → Nat → update'
  | NewConst : mlstring → type → update'
  | NewEliminableConst : mlstring → type → update'
  | NewAxiom : term → update'
  | NewEliminableAxiom : term → update'
  deriving Inhabited
export update' (ConstSpec TypeDefn NewType NewEliminableType NewConst NewEliminableConst NewAxiom NewEliminableAxiom)

/- HOL4: (∀a0 a1 f f0 f1 f2 f3 f4 f5 f6. update'_CASE (ConstSpec a0 a1) f f0 f1 f2 f3 f4 f5 f6 = f a0 a1) ∧
  (∀a0 a1 a2 a3 f f0 f1 f2 f3 f4 f5 f6. update'_CASE (TypeDefn a0 a1 a2 a3) f f0 f1 f2 f3 f4 f5 f6 = f0 a0 a1 a2 a3) ∧
  (∀a0 a1 f f0 f1 f2 f3 f4 f5 f6. update'_CASE (NewType a0 a1) f f0 f1 f2 f3 f4 f5 f6 = f1 a0 a1) ∧
  (∀a0 a1 f f0 f1 f2 f3 f4 f5 f6. update'_CASE (NewEliminableType a0 a1) f f0 f1 f2 f3 f4 f5 f6 = f2 a0 a1) ∧
  (∀a0 a1 f f0 f1 f2 f3 f4 f5 f6. update'_CASE (NewConst a0 a1) f f0 f1 f2 f3 f4 f5 f6 = f3 a0 a1) ∧
  (∀a0 a1 f f0 f1 f2 f3 f4 f5 f6. update'_CASE (NewEliminableConst a0 a1) f f0 f1 f2 f3 f4 f5 f6 = f4 a0 a1) ∧
  (∀a0 f f0 f1 f2 f3 f4 f5 f6. update'_CASE (NewAxiom a0) f f0 f1 f2 f3 f4 f5 f6 = f5 a0) ∧
  ∀a0 f f0 f1 f2 f3 f4 f5 f6. update'_CASE (NewEliminableAxiom a0) f f0 f1 f2 f3 f4 f5 f6 = f6 a0 -/
def update'_CASE (x : update')
    (f0 : List (mlstring × term) → term → α)
    (f1 : mlstring → term → mlstring → mlstring → α)
    (f2 : mlstring → Nat → α)
    (f3 : mlstring → Nat → α)
    (f4 : mlstring → type → α)
    (f5 : mlstring → type → α)
    (f6 : term → α)
    (f7 : term → α) : α :=
  match x with
  | ConstSpec x0 x1 => f0 x0 x1
  | TypeDefn x0 x1 x2 x3 => f1 x0 x1 x2 x3
  | NewType x0 x1 => f2 x0 x1
  | NewEliminableType x0 x1 => f3 x0 x1
  | NewConst x0 x1 => f4 x0 x1
  | NewEliminableConst x0 x1 => f5 x0 x1
  | NewAxiom x0 => f6 x0
  | NewEliminableAxiom x0 => f7 x0

/- HOL4: (∀a. update'_ABS (update'_REP a) = a) ∧ ∀r. (λx. T) r ⇔ update'_REP (update'_ABS r) = r -/
opaque update'_bij : HOL.Aux.DatatypeBijection ((List (mlstring × term) × term) ⊕ (mlstring × term × mlstring × mlstring) ⊕ (mlstring × Nat) ⊕ (mlstring × Nat) ⊕ (mlstring × type) ⊕ (mlstring × type) ⊕ (term) ⊕ (term)) update' := {
  abs := fun
    | (Sum.inl (x0,x1)) => ConstSpec x0 x1
    | (Sum.inr (Sum.inl (x0,x1,x2,x3))) => TypeDefn x0 x1 x2 x3
    | (Sum.inr (Sum.inr (Sum.inl (x0,x1)))) => NewType x0 x1
    | (Sum.inr (Sum.inr (Sum.inr (Sum.inl (x0,x1))))) => NewEliminableType x0 x1
    | (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (x0,x1)))))) => NewConst x0 x1
    | (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (x0,x1))))))) => NewEliminableConst x0 x1
    | (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (x0)))))))) => NewAxiom x0
    | (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (x0)))))))) => NewEliminableAxiom x0
  rep := fun
    | ConstSpec x0 x1 => (Sum.inl (x0,x1))
    | TypeDefn x0 x1 x2 x3 => (Sum.inr (Sum.inl (x0,x1,x2,x3)))
    | NewType x0 x1 => (Sum.inr (Sum.inr (Sum.inl (x0,x1))))
    | NewEliminableType x0 x1 => (Sum.inr (Sum.inr (Sum.inr (Sum.inl (x0,x1)))))
    | NewConst x0 x1 => (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (x0,x1))))))
    | NewEliminableConst x0 x1 => (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (x0,x1)))))))
    | NewAxiom x0 => (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (x0))))))))
    | NewEliminableAxiom x0 => (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (x0))))))))
  abs_rep := by intro x; cases x <;> rfl
  rep_abs := by
    intro x
    rcases x with x|x
    · rfl
    rcases x with x|x
    · rfl
    rcases x with x|x
    · rfl
    rcases x with x|x
    · rfl
    rcases x with x|x
    · rfl
    rcases x with x|x
    · rfl
    rcases x with x|x
    · rfl
    rfl
}

/- HOL4: (∀a. update'_ABS (update'_REP a) = a) ∧ ∀r. (λx. T) r ⇔ update'_REP (update'_ABS r) = r -/
def update'_ABS := update'_bij.abs

/- HOL4: (∀a. update'_ABS (update'_REP a) = a) ∧ ∀r. (λx. T) r ⇔ update'_REP (update'_ABS r) = r -/
def update'_REP := update'_bij.rep

/- HOL4: update'_CONS = update'_ABS -/
def update'_CONS := update'_bij.abs
/- HOL4: (∀a0 a1. update'_size (ConstSpec a0 a1) = 1 + (list_size (pair_size mlstring_size term_size) a0 + term_size a1)) ∧
  (∀a0 a1 a2 a3.
     update'_size (TypeDefn a0 a1 a2 a3) =
     1 + (mlstring_size a0 + (term_size a1 + (mlstring_size a2 + mlstring_size a3)))) ∧
  (∀a0 a1. update'_size (NewType a0 a1) = 1 + (mlstring_size a0 + a1)) ∧
  (∀a0 a1. update'_size (NewEliminableType a0 a1) = 1 + (mlstring_size a0 + a1)) ∧
  (∀a0 a1. update'_size (NewConst a0 a1) = 1 + (mlstring_size a0 + type_size a1)) ∧
  (∀a0 a1. update'_size (NewEliminableConst a0 a1) = 1 + (mlstring_size a0 + type_size a1)) ∧
  (∀a0. update'_size (NewAxiom a0) = 1 + term_size a0) ∧ ∀a0. update'_size (NewEliminableAxiom a0) = 1 + term_size a0 -/
def update'_size : update' → Nat
  | .ConstSpec l p => 1 + (list_size (pair_size mlstring_size term_size) l + term_size p)
  | .TypeDefn n p a r => 1 + (mlstring_size n + (term_size p + (mlstring_size a + mlstring_size r)))
  | .NewType n k | .NewEliminableType n k => 1 + (mlstring_size n + k)
  | .NewConst n t | .NewEliminableConst n t => 1 + (mlstring_size n + type_size t)
  | .NewAxiom p | .NewEliminableAxiom p => 1 + term_size p



/- HOL4: Definition types_of_upd'_def:
  (types_of_upd' (ConstSpec _ _) = []) ∧
  (types_of_upd' (TypeDefn name pred _ _) = [(name,LENGTH (tvars pred))]) ∧
  (types_of_upd' (NewType name arity) = [(name,arity)]) ∧
  (types_of_upd' (NewEliminableType name arity) = []) (* not here *) ∧
  (types_of_upd' _ = []) -/
def types_of_upd' : update' → List (mlstring × Nat)
  | .TypeDefn n p _ _ => [(n,(tvars p).length)]
  | .NewType n k => [(n,k)]
  | _ => []



/- HOL4: Definition consts_of_upd'_def:
  (consts_of_upd' (ConstSpec eqs prop) = MAP (λ(s,t). (s, typeof t)) eqs) ∧
  (consts_of_upd' (TypeDefn name pred abs rep) =
     let rep_type = domain (typeof pred) in
     let abs_type = Tyapp name (MAP Tyvar (MAP implode (STRING_SORT (MAP explode (tvars pred))))) in
       [(abs, Fun rep_type abs_type);
        (rep, Fun abs_type rep_type)]) ∧
  (consts_of_upd' (NewConst name type) = [(name,type)]) ∧
  (consts_of_upd' (NewEliminableConst name type) = []) (* not here *) ∧
  (consts_of_upd' _ = []) -/
def consts_of_upd' : update' → List (mlstring × type)
  | .ConstSpec l p => consts_of_upd (.ConstSpec l p)
  | .TypeDefn n p a r => consts_of_upd (.TypeDefn n p a r)
  | .NewConst n t => [(n,t)]
  | _ => []



/- HOL4: Overload type_list' = “λ(ctxt:update' list). FLAT (MAP types_of_upd' ctxt)” -/
abbrev type_list' (ctxt : List update') := FLAT (MAP types_of_upd' ctxt)



/- HOL4: Overload tysof' = “λ(ctxt:update' list). alist_to_fmap (type_list' ctxt)” -/
abbrev tysof' (ctxt : List update') := alist_to_fmap (type_list' ctxt)



/- HOL4: Overload const_list' = “λctxt. FLAT (MAP consts_of_upd' ctxt)” -/
abbrev const_list' (ctxt : List update') := FLAT (MAP consts_of_upd' ctxt)



/- HOL4: Overload tmsof' = “λctxt. alist_to_fmap (const_list' ctxt)” -/
abbrev tmsof' (ctxt : List update') := alist_to_fmap (const_list' ctxt)



/- HOL4: Definition etypes_of_upd'_def:
  etypes_of_upd' (NewEliminableType name arity) = [(name, arity)] ∧
  etypes_of_upd' _ = [] -/
def etypes_of_upd' : update' → List (mlstring × Nat)
  | .NewEliminableType n k => [(n,k)]
  | _ => []



/- HOL4: Definition econsts_of_upd'_def:
  econsts_of_upd' (NewEliminableConst name type) = [(name,type)] ∧
  econsts_of_upd' _ = [] -/
def econsts_of_upd' : update' → List (mlstring × type)
  | .NewEliminableConst n t => [(n,t)]
  | _ => []



/- HOL4: Definition eaxexts_of_upd'_def:
  eaxexts_of_upd' (NewEliminableAxiom prop) = [prop] ∧
  eaxexts_of_upd' _ = [] -/
def eaxexts_of_upd' : update' → List term
  | .NewEliminableAxiom p => [p]
  | _ => []



/- HOL4: Overload etype_list = “λctxt. FLAT (MAP etypes_of_upd' ctxt)” -/
abbrev etype_list (ctxt : List update') := FLAT (MAP etypes_of_upd' ctxt)



/- HOL4: Overload etysof = “λctxt. alist_to_fmap (etype_list ctxt)” -/
abbrev etysof (ctxt : List update') := alist_to_fmap (etype_list ctxt)



/- HOL4: Overload econst_list = “λctxt. FLAT (MAP econsts_of_upd' ctxt)” -/
abbrev econst_list (ctxt : List update') := FLAT (MAP econsts_of_upd' ctxt)



/- HOL4: Overload etmsof = “λctxt. alist_to_fmap (econst_list ctxt)” -/
abbrev etmsof (ctxt : List update') := alist_to_fmap (econst_list ctxt)



/- HOL4: Overload eaxexts' = “λctxt. FLAT (MAP eaxexts_of_upd' ctxt)” -/
abbrev eaxexts' (ctxt : List update') := FLAT (MAP eaxexts_of_upd' ctxt)



/- HOL4: Overload eaxsof = “λctxt. set (eaxexts' ctxt)” -/
abbrev eaxsof (ctxt : List update') := LIST_TO_SET (eaxexts' ctxt)



/- HOL4: Definition axexts_of_upd'_def:
  axexts_of_upd' (NewAxiom prop) = [prop] ∧
  axexts_of_upd' _ = [] -/
def axexts_of_upd' : update' → List term
  | .NewAxiom p => [p]
  | _ => []



/- HOL4: Definition conexts_of_upd'_def:
  (conexts_of_upd' (ConstSpec eqs prop) =
    let ilist = MAP (λ(s,t). let ty = typeof t in (Const s ty,Var s ty)) eqs in
      [VSUBST ilist prop]) ∧
  (conexts_of_upd' (TypeDefn name pred abs_name rep_name) =
    let abs_type = Tyapp name (MAP Tyvar (MAP implode (STRING_SORT (MAP explode (tvars pred))))) in
    let rep_type = domain (typeof pred) in
    let abs = Const abs_name (Fun rep_type abs_type) in
    let rep = Const rep_name (Fun abs_type rep_type) in
    let a = Var (strlit "a") abs_type in
    let r = Var (strlit "r") rep_type in
      [Comb abs (Comb rep a) === a;
       Comb pred r === (Comb rep (Comb abs r) === r)]) ∧
  (conexts_of_upd' (NewEliminableAxiom prop) = []) ∧
  (conexts_of_upd' _ = []) -/
def conexts_of_upd' : update' → List term
  | .ConstSpec l p => conexts_of_upd (.ConstSpec l p)
  | .TypeDefn n p a r => conexts_of_upd (.TypeDefn n p a r)
  | _ => []



/- HOL4: Overload axexts' = “λctxt. FLAT (MAP axexts_of_upd' ctxt)” -/
abbrev axexts' (ctxt : List update') := FLAT (MAP axexts_of_upd' ctxt)



/- HOL4: Overload conexts' = “λctxt. FLAT (MAP conexts_of_upd' ctxt)” -/
abbrev conexts' (ctxt : List update') := FLAT (MAP conexts_of_upd' ctxt)



/- HOL4: Overload axioms_of_upd' = “λupd. axexts_of_upd' upd ++ conexts_of_upd' upd” -/
abbrev axioms_of_upd' (u : update') := axexts_of_upd' u ++ conexts_of_upd' u



/- HOL4: Overload axiom_list' = “λctxt. FLAT (MAP axioms_of_upd' ctxt)” -/
abbrev axiom_list' (ctxt : List update') := FLAT (MAP axioms_of_upd' ctxt)



/- HOL4: Overload axsof' = “λctxt. set (axiom_list' ctxt)” -/
abbrev axsof' (ctxt : List update') := LIST_TO_SET (axiom_list' ctxt)



/- HOL4: Overload ethyof = “(λ(ctxt:update' list). <| tms := tmsof' ctxt;
                              tys := tysof' ctxt;
                              etms := etmsof ctxt;
                              etys := etysof ctxt;
                              axs := axsof' ctxt;
                              eaxs := eaxsof ctxt |>):update' list -> ethy” -/
abbrev ethyof (l : List update') : ethy :=
  ⟨tmsof' l,tysof' l,axsof' l,etmsof l,etysof l,eaxsof l⟩



/- HOL4: Inductive updates':
  (* new_axiom *)
  (prop has_type Bool ∧
   term_ok (tysof' ctxt, tmsof' ctxt) prop
   ⇒ (NewAxiom prop) updates' ctxt) ∧

  (* new_constant *)
  (name ∉ (FDOM (tmsof' ctxt)) ∧
   name ∉ (FDOM (etmsof ctxt)) ∧
   type_ok (tysof' ctxt) ty
   ⇒ (NewConst name ty) updates' ctxt) ∧

  (* new_specification *)
  ((ethyof ctxt, {}, MAP (λ(s,t). Var s (typeof t) === t) eqs) |-' prop ∧
   EVERY
     (λt. CLOSED t ∧
          (∀v. MEM v (tvars t) ⇒ MEM v (tyvars (typeof t))))
     (MAP SND eqs) ∧
   (∀x ty. VFREE_IN (Var x ty) prop ⇒
             MEM (x,ty) (MAP (λ(s,t). (s,typeof t)) eqs)) ∧
   (∀s. MEM s (MAP FST eqs) ⇒ s ∉ (FDOM (tmsof' ctxt))) ∧
   (∀s. MEM s (MAP FST eqs) ⇒ s ∉ (FDOM (etmsof ctxt))) ∧
   ALL_DISTINCT (MAP FST eqs) ∧
   (∀s t. MEM (s,t) eqs ⇒ type_ok (tysof' ctxt) (typeof t))
   ⇒ (ConstSpec eqs prop) updates' ctxt) ∧

  (* new_type *)
  (name ∉ (FDOM (tysof' ctxt)) ∧
   name ∉ (FDOM (etysof ctxt))
   ⇒ (NewType name arity) updates' ctxt) ∧

  (* new_type_definition *)
  ((ethyof ctxt, {}, []) |-' Comb pred witness ∧
   CLOSED pred ∧
   name ∉ (FDOM (tysof' ctxt)) ∧
   name ∉ (FDOM (etysof ctxt)) ∧
   abs ∉ (FDOM (tmsof' ctxt)) ∧
   abs ∉ (FDOM (etmsof ctxt)) ∧
   rep ∉ (FDOM (tmsof' ctxt)) ∧
   rep ∉ (FDOM (etmsof ctxt)) ∧
   abs ≠ rep ∧
   type_ok (tysof' ctxt) (typeof witness)
   ⇒ (TypeDefn name pred abs rep) updates' ctxt) ∧

  (* new_eliminable_type *)
  (name ∉ FDOM (tysof' ctxt) ∧
   name ∉ FDOM (etysof ctxt)
   ⇒ (NewEliminableType name arity) updates' ctxt) ∧

  (* new_eliminable_constant *)
  (name ∉ FDOM (tmsof' ctxt) ∧
   name ∉ FDOM (etmsof ctxt) ∧
   type_ok ((tysof' ctxt) ⊌ (etysof ctxt)) ty
   ⇒ (NewEliminableConst name ty) updates' ctxt) ∧

  (* new_eliminable_axiom *)
  (prop has_type Bool ∧
   term_ok' (ethyof ctxt) prop ∧
   (∀x ty1 ty2.
     VFREE_IN (Var x ty1) prop ∧ VFREE_IN (Var x ty2) prop ⇒ ty1 = ty2)
   ⇒ (NewEliminableAxiom prop) updates' ctxt) -/
inductive updates' : update' → List update' → Prop
  | new_axiom : has_type p holSyntax.Bool → term_ok (tysof' l,tmsof' l) p → updates' (.NewAxiom p) l
  | new_constant : n ∉ FDOM (tmsof' l) → n ∉ FDOM (etmsof l) → type_ok (tysof' l) t →
      updates' (.NewConst n t) l
  | new_specification : proves' (ethyof l,EMPTY,MAP (fun (s,t) => equation (Var s (typeof t)) t) eqs) p →
      EVERY (fun t => CLOSED t ∧ ∀ v, MEM v (tvars t) → MEM v (tyvars (typeof t))) (MAP Prod.snd eqs) →
      (∀ x t, VFREE_IN (Var x t) p → MEM (x,t) (MAP (fun (s,b) => (s,typeof b)) eqs)) →
      (∀ s, MEM s (MAP Prod.fst eqs) → s ∉ FDOM (tmsof' l)) →
      (∀ s, MEM s (MAP Prod.fst eqs) → s ∉ FDOM (etmsof l)) →
      ALL_DISTINCT (MAP Prod.fst eqs) → (∀ s t, MEM (s,t) eqs → type_ok (tysof' l) (typeof t)) →
      updates' (.ConstSpec eqs p) l
  | new_type : n ∉ FDOM (tysof' l) → n ∉ FDOM (etysof l) → updates' (.NewType n k) l
  | new_type_definition : proves' (ethyof l,EMPTY,[]) (Comb p w) → CLOSED p →
      n ∉ FDOM (tysof' l) → n ∉ FDOM (etysof l) →
      a ∉ FDOM (tmsof' l) → a ∉ FDOM (etmsof l) →
      r ∉ FDOM (tmsof' l) → r ∉ FDOM (etmsof l) →
      a ≠ r → type_ok (tysof' l) (typeof w) → updates' (.TypeDefn n p a r) l
  | new_eliminable_type : n ∉ FDOM (tysof' l) → n ∉ FDOM (etysof l) → updates' (.NewEliminableType n k) l
  | new_eliminable_constant : n ∉ FDOM (tmsof' l) → n ∉ FDOM (etmsof l) →
      type_ok (FUNION (tysof' l) (etysof l)) t → updates' (.NewEliminableConst n t) l
  | new_eliminable_axiom : has_type p holSyntax.Bool → term_ok' (ethyof l) p →
      (∀ x t u, VFREE_IN (Var x t) p ∧ VFREE_IN (Var x u) p → t = u) →
      updates' (.NewEliminableAxiom p) l



/- HOL4: Definition extends'_def:
  extends' ⇔ RTC (λctxt2 ctxt1. ∃upd. ctxt2 = upd::ctxt1 ∧ upd updates' ctxt1) -/
def extends' : List update' → List update' → Prop :=
  RTC (fun l k => ∃ u, l = u::k ∧ updates' u k)



/- HOL4: Definition init_ectxt_def:
  init_ectxt = [NewConst (strlit "=") (Fun (Tyvar(strlit "A")) (Fun (Tyvar(strlit "A")) Bool))
              ;NewType (strlit "bool") 0
              ;NewType (strlit "fun") 2] -/
def init_ectxt : List update' :=
  [.NewConst (mlit "=") (Fun (Tyvar (mlit "A")) (Fun (Tyvar (mlit "A")) holSyntax.Bool)),
   .NewType (mlit "bool") 0, .NewType (mlit "fun") 2]

/- HOL4: ∀env x t1 t2.
    env_ok env
    ⇒ env_ok ((Var x t1, Var x t2)::env) -/
theorem env_ok_ext :
    ∀ env x t1 t2, env_ok env → env_ok ((Var x t1, Var x t2) :: env) := by
  intro env x t u h v w hw
  rcases List.mem_cons.mp hw with he | ht
  · cases he; exact ⟨x,t,u,rfl,rfl⟩
  · exact h _ _ ht

/- HOL4: env_ok [] -/
theorem env_ok_nil : env_ok [] := by
  simp [env_ok, MEM]

/- HOL4: free_names (Var n ty) = {n} -/
theorem free_names_var (n : mlstring) (ty : type) : free_names (Var n ty) = INSERT n EMPTY := by
  funext m
  change (∃ u, FVs (Var n ty) (m,u)) = _
  simp [FVs, INSERT, EMPTY]

/- HOL4: esubsts_ok sig σ ∧ is_std_sig sig ⇒ is_std_sig (esubst_sig σ sig) -/
theorem esubst_sig_is_std_sig (sig : SIG) (σ : ESub) :
    esubsts_ok sig σ ∧ is_std_sig sig → is_std_sig (esubst_sig σ sig) := by
  rcases σ with ⟨s,t⟩
  rintro ⟨⟨_,hb,hf,_⟩,hfun,hbool,heq⟩
  have h1 : s.look (mlit "bool") = none := by
    change ¬(s.look _).isSome = true at hb
    simpa using hb
  have h2 : s.look (mlit "fun") = none := by
    change ¬(s.look _).isSome = true at hf
    simpa using hf
  refine ⟨hfun,hbool,?_⟩
  change (sig.2.look (mlit "=")).map _ = _
  rw [show sig.2.look (mlit "=") = _ from heq]
  simp [Fun, holSyntax.Bool, ty_esubst, FLOOKUP, h1,h2]

/- HOL4: (lift_thy thy).tms = tmsof thy -/
theorem tmsof_lift_thy (thy : holSyntax.thy) : (lift_thy thy).tms = thy_tmsof thy := by
  rfl

/- HOL4: (lift_thy thy).tys = tysof thy -/
theorem tysof_lift_thy (thy : holSyntax.thy) : (lift_thy thy).tys = thy_tysof thy := by
  rfl

/- HOL4: (lift_thy thy).axs = axsof thy -/
theorem axsof_lift_thy (thy : holSyntax.thy) : (lift_thy thy).axs = axsof thy := by
  rfl

/- HOL4: (lift_thy thy).eaxs = {} -/
theorem eaxsof_lift_thy (thy : holSyntax.thy) : (lift_thy thy).eaxs = EMPTY := by
  rfl

/- HOL4: (lift_thy thy).etms = FEMPTY -/
theorem etmsof_lift_thy (thy : holSyntax.thy) : (lift_thy thy).etms = FEMPTY := by
  rfl

/- HOL4: (lift_thy thy).etys = FEMPTY -/
theorem etysof_lift_thy (thy : holSyntax.thy) : (lift_thy thy).etys = FEMPTY := by
  rfl

/- HOL4: (lift_thy thy).sig = sigof thy -/
theorem sigof_lift_thy (thy : holSyntax.thy) : sigof' (lift_thy thy) = sigof thy := by
  rfl

/- HOL4: (lift_thy thy).ctys = tysof thy -/
theorem ctys_lift_thy (thy : holSyntax.thy) : ctys (lift_thy thy) = thy_tysof thy := by
  unfold ctys lift_thy
  cases h1 : FUNION (thy_tysof thy) FEMPTY with
  | mk look1 finite1 =>
    cases h2 : thy_tysof thy with
    | mk look2 finite2 =>
      congr
      funext x
      have e1 := congrArg (fun q : fmap mlstring Nat => q.look x) h1
      have e2 := congrArg (fun q : fmap mlstring Nat => q.look x) h2
      calc
        look1 x = (FUNION (thy_tysof thy) FEMPTY).look x := e1.symm
        _ = (thy_tysof thy).look x := by
          cases hx : (thy_tysof thy).look x <;> simp [FUNION, FEMPTY, hx]
        _ = look2 x := e2

/- HOL4: (lift_thy thy).ctms = tmsof thy -/
theorem ctms_lift_thy (thy : holSyntax.thy) : ctms (lift_thy thy) = thy_tmsof thy := by
  unfold ctms lift_thy
  cases h1 : FUNION (thy_tmsof thy) FEMPTY with
  | mk look1 finite1 =>
    cases h2 : thy_tmsof thy with
    | mk look2 finite2 =>
      congr
      funext x
      have e1 := congrArg (fun q : fmap mlstring type => q.look x) h1
      have e2 := congrArg (fun q : fmap mlstring type => q.look x) h2
      calc
        look1 x = (FUNION (thy_tmsof thy) FEMPTY).look x := e1.symm
        _ = (thy_tmsof thy).look x := by
          cases hx : (thy_tmsof thy).look x <;> simp [FUNION, FEMPTY, hx]
        _ = look2 x := e2

/- HOL4: term_ok' (lift_thy thy) tm ⇔ term_ok (sigof thy) tm -/
theorem term_ok'_lift_thy (thy : holSyntax.thy) (tm : term) :
    term_ok' (lift_thy thy) tm ↔ term_ok (sigof thy) tm := by
  induction tm <;> simp_all [term_ok', term_ok, ctys_lift_thy, ctms_lift_thy, thy_tysof, thy_tmsof]

/- HOL4: sigof (drop_thy es thy) = (thy.ctys, thy.ctms) -/
theorem sigof_drop_thy (es : set term) (thy : ethy) :
    sigof (drop_thy es thy) = (ctys thy, ctms thy) := by
  rfl

/- HOL4: thy.axs ⊆ axsof (drop_thy es thy) -/
theorem axsof_drop_thy (es : set term) (thy : ethy) :
    SUBSET thy.axs (axsof (drop_thy es thy)) := by
  exact fun _ h => Or.inl h

end littleTheoriesSyntax
