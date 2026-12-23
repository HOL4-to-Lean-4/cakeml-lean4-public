import CakeML.Semantics.Namespace
import CakeML.Semantics.Ast
import CakeML.Semantics.Ffi.Ffi
import CakeML.Semantics.SemanticPrimitives
import CakeML.Semantics.Proofs.EvaluateProps
import CakeML.Semantics.AltSemantics.SmallStep
import CakeML.Semantics.AltSemantics.Proofs.SmallStepProps
import CakeML.Semantics.AltSemantics.ItreeSemantics

noncomputable section
open Classical
namespace Aux.M8PartD
open HOL
variable {α : Type}

theorem toList_some {l : llist α} {xs} (h : llist.toList l = some xs) : l = llist.fromList xs := by
  by_cases f : LFINITE l
  · obtain ⟨ys, rfl⟩ : ∃ ys, l = llist.fromList ys := by
      clear h
      induction f with
      | nil => exact ⟨[],rfl⟩
      | cons a t _ ih => obtain ⟨ys,rfl⟩ := ih; exact ⟨a::ys,rfl⟩
    rw [Aux.M3PartC.finite_list_roundtrip] at h
    cases h; rfl
  · simp [llist.toList,f] at h

theorem lazy_refl (l : llist α) : LPREFIX l l := by
  unfold LPREFIX
  cases llist.toList l with
  | none => rfl
  | some xs => induction xs <;> simp_all [isPREFIX]

theorem lazy_anti {l r : llist α} (a : LPREFIX l r) (b : LPREFIX r l) : l = r := by
  unfold LPREFIX at *
  cases h : llist.toList l with
  | none => rw [h] at a; exact a
  | some x =>
    cases k : llist.toList r with
    | none => rw [k] at b; exact Eq.symm b
    | some y =>
      simp only [h,k] at a b
      rw [toList_some h,toList_some k]
      apply congrArg
      clear h k
      induction x generalizing y with
      | nil => cases y <;> first | rfl | contradiction
      | cons u x ih =>
        cases y with
        | nil => contradiction
        | cons v y => rw [a.1, ih _ a.2 b.2]

theorem lazy_nil (l : llist α) : LPREFIX LNIL l := by
  have h := Aux.M3PartC.finite_list_roundtrip ([] : List α)
  change llist.toList LNIL = _ at h
  unfold LPREFIX; rw [h]; cases llist.toList l <;> first | rfl | trivial

theorem lazy_cons_obs (x : α) (t : llist α) :
    LHD (LCONS x t) = some x ∧ LTL (LCONS x t) = some t := by
  have hd : LHD (LCONS x t) = some x := by
    change (LCONS x t).rep 0 = _
    rw [Aux.M3PartC.lazy_cons_rep]; rfl
  refine ⟨hd,?_⟩
  unfold LTL
  rw [hd]
  have q : (fun n => llist_rep (LCONS x t) (n+1)) = t.rep := by
    funext n; simp [llist_rep,Aux.M3PartC.lazy_cons_rep]
  rw [q]; unfold llist_abs; rw [dif_pos t.ok]

theorem lazy_cases (l : llist α) : l = LNIL ∨ ∃ h t, l = LCONS h t := by
  have ext (a b : llist α) (f : ∀ n, a.rep n = b.rep n) : a = b := by
    cases a; cases b; congr; exact funext f
  cases he : l.rep 0 with
  | none =>
    left; apply ext
    have q : ∀ n, l.rep n = none := by
      intro n; induction n with
      | zero => exact he
      | succ n ih => exact l.ok n ih
    intro n; simp [q,LNIL,llist_abs]
  | some h =>
    refine .inr ⟨h,⟨fun n => l.rep (n+1),fun n => l.ok (n+1)⟩,?_⟩
    apply ext
    intro n; rw [Aux.M3PartC.lazy_cons_rep]; cases n <;> first | exact he | rfl

theorem lazy_cons_prefix (x y : α) (s t : llist α) :
    LPREFIX (LCONS x s) (LCONS y t) ↔ x = y ∧ LPREFIX s t := by
  have c (a : α) (l : llist α) : llist.toList (LCONS a l) = (llist.toList l).map (a :: ·) := by
    cases h : llist.toList l with
    | some xs =>
      rw [toList_some h]; exact Aux.M3PartC.finite_list_roundtrip (a::xs)
    | none =>
      cases g : llist.toList (LCONS a l) with
      | none => rfl
      | some xs =>
        have e := congrArg LTL (toList_some g)
        cases xs with
        | nil => rw [(lazy_cons_obs a l).2] at e; simp [llist.fromList,LTL,LHD,LNIL,llist_rep,llist_abs] at e
        | cons b bs =>
          rw [(lazy_cons_obs a l).2,llist.fromList,(lazy_cons_obs b _).2] at e
          rw [Option.some.inj e, Aux.M3PartC.finite_list_roundtrip] at h; contradiction
  unfold LPREFIX
  rw [c,c]
  cases llist.toList s with
  | none =>
    constructor
    · intro h
      change LCONS x s = LCONS y t at h
      have a := congrArg LHD h
      have b := congrArg LTL h
      simp only [(lazy_cons_obs _ _).1,(lazy_cons_obs _ _).2,Option.some.injEq] at a b
      exact ⟨a,b⟩
    · rintro ⟨rfl,h⟩; change s = t at h; rw [h]; rfl
  | some xs =>
    cases llist.toList t with
    | some ys => rfl
    | none =>
      simp [LTAKE,(lazy_cons_obs _ _).1,(lazy_cons_obs _ _).2,THE,eq_comm]
      split <;> simp_all [eq_comm]

open ast semanticPrimitives itree_semantics

set_option maxHeartbeats 2000000 in
theorem primitive_raised_store {s t : store v} {o : ast.op} {vs : List v} {x : v}
    (h : itree_semantics.do_app s o vs = some (t,.Rraise x)) : s = t := by
  delta itree_semantics.do_app itree_semantics.do_app.match_49 at h
  cases o <;> dsimp only [itree_semantics.do_app._sparseCasesOn_49] at h
  case ThunkOp =>
    unfold itree_semantics.thunk_op at h
    repeat' split at h
    all_goals simp [Option.map_eq_some_iff] at h
  all_goals
    try simp only [thunk_op._sparseCasesOn_4,itree_semantics.thunk_op._sparseCasesOn_5,
      thunk_op._sparseCasesOn_6,do_app._sparseCasesOn_39,do_app._sparseCasesOn_40,
      do_app._sparseCasesOn_50,do_app._sparseCasesOn_51,do_app._sparseCasesOn_52,
      do_app._sparseCasesOn_53,do_app._sparseCasesOn_54,do_app._sparseCasesOn_55,
      do_app._sparseCasesOn_56] at h
    repeat' first
      | exact (Prod.mk.inj (Option.some.inj h)).1
      | split at h
      | dsimp only at h
      | solve | cases h
      | run_tac
          Lean.Elab.Tactic.liftMetaTactic fun g => g.withContext do
            let some hd := (← Lean.getLCtx).findFromUserName? `h
              | throwError "Missing primitive result"
            let ty ← Lean.instantiateMVars hd.type
            let env ← Lean.getEnv
            let major? := fun (e : Lean.Expr) =>
              match e.getAppFn with
              | .const n _ =>
                match env.find? n with
                | some (.recInfo r) =>
                  (e.getAppArgs[r.getMajorIdx]?).filter Lean.Expr.isFVar
                | _ => none
              | _ => none
            let some e := ty.find? (fun e => (major? e).isSome)
              | throwError "No remaining recursor"
            let some m := major? e | throwError "No recursor argument"
            let gs ← g.cases m.fvarId!
            pure (gs.toList.map (·.mvarId))

end Aux.M8PartD

namespace itree_semanticsProps
open HOL ast ffi semanticPrimitives itree_semantics
variable {φ : Type}

/- HOL4: Definition step_n_cml_def:
  step_n_cml 0 e = e ∧
  step_n_cml (Nat.succ n) (Estep st) = step_n_cml n (e_step st) ∧
  step_n_cml _ e = e
End -/
def step_n_cml_exp : Nat → smallStep.e_step_result φ → smallStep.e_step_result φ
  | 0, e => e
  | n+1, .Estep st => step_n_cml_exp n (smallStep.e_step st)
  | _+1, e => e

/- HOL4: Definition is_halt_cml_def:
  is_halt_cml (Estep (env, st_ffi, Val v, [])) = T ∧
  is_halt_cml (Estep (env, st_ffi, Exn v, [])) = T ∧
  is_halt_cml (Eabort a) = T ∧
  is_halt_cml _ = F
End -/
def is_halt_cml_exp : smallStep.e_step_result φ → Prop
  | .Estep (_,_,.Val _,[]) | .Estep (_,_,.Exn _,[]) | .Eabort _ => True
  | _ => False

/- HOL4: Definition step_to_halt_cml_def:
  step_to_halt_cml e =
    match some n. is_halt_cml (step_n_cml n e) with
    | NONE => NONE
    | SOME n => SOME $ step_n_cml n e
End -/
opaque step_to_halt_cml (e : smallStep.e_step_result φ) :
  Option (smallStep.e_step_result φ)

/- HOL4: Definition step_n_cml_def[allow_rebind]:
  step_n_cml env 0 d = d ∧
  step_n_cml env (Nat.succ n) (Dstep st) = step_n_cml env n (decl_step env st) ∧
  step_n_cml env _ d = d
End -/
def step_n_cml (env : sem_env v) : Nat → smallStep.decl_step_result φ → smallStep.decl_step_result φ
  | 0, e => e
  | n+1, .Dstep st => step_n_cml env n (smallStep.decl_step env st)
  | _+1, e => e

/- HOL4: Definition is_halt_cml_def[allow_rebind]:
  is_halt_cml (Dstep step) = F ∧
  is_halt_cml (Dabort err) = T ∧
  is_halt_cml Ddone = T ∧
  is_halt_cml (Draise v) = T
End -/
def is_halt_cml : smallStep.decl_step_result φ → Prop
  | .Dstep _ => False
  | _ => True

/- HOL4: Definition dstep_to_halt_cml_def:
  dstep_to_halt_cml env e =
    match some n. is_halt_cml (step_n_cml env n e) with
    | NONE => NONE
    | SOME n => SOME $ step_n_cml env n e
End -/
def dstep_to_halt_cml (env : sem_env v) (e : smallStep.decl_step_result φ) :=
  (option_some (fun n => is_halt_cml (step_n_cml env n e))).map (fun n => step_n_cml env n e)

/- HOL4: Inductive result_rel:
  result_rel (Rval v) (Rval v) ∧
  result_rel (Rraise v) (Rerr $ Rraise v)
End -/
inductive result_rel : app_result → semanticPrimitives.result v v → Prop where
  | val : result_rel (.Rval x) (.Rval x)
  | raise : result_rel (.Rraise x) (.Rerr (.Rraise x))

/- HOL4: Inductive ctxt_frame_rel:
  ctxt_frame_rel Craise (Craise ()) ∧
  ctxt_frame_rel (Chandle pes) (Chandle () pes) ∧
  ctxt_frame_rel (Capp op vs es) (Capp op vs () es) ∧
  ctxt_frame_rel (Cforce n) (Cforce n) ∧
  ctxt_frame_rel (Clog lop e) (Clog lop () e) ∧
  ctxt_frame_rel (Cif e1 e2) (Cif () e1 e2) ∧
  ctxt_frame_rel (Cmat_check pes v) (Cmat_check () pes v) ∧
  ctxt_frame_rel (Cmat pes v) (Cmat () pes v) ∧
  ctxt_frame_rel (Clet vopt e) (Clet vopt () e) ∧
  ctxt_frame_rel (Ccon idopt vs es) (Ccon idopt vs () es) ∧
  ctxt_frame_rel (Ctannot ty) (Ctannot () ty) ∧
  ctxt_frame_rel (Clannot ls) (Clannot () ls) ∧
  ctxt_frame_rel (Cassert sa) (Cassert () sa)
End -/
inductive ctxt_frame_rel : ctxt_frame → smallStep.ctxt_frame → Prop where
  | r0 : ctxt_frame_rel .Craise (.Craise ())
  | r1 : ctxt_frame_rel (.Chandle pes) (.Chandle () pes)
  | r2 : ctxt_frame_rel (.Capp o vs es) (.Capp o vs () es)
  | r3 : ctxt_frame_rel (.Cforce n) (.Cforce n)
  | r4 : ctxt_frame_rel (.Clog l e) (.Clog l () e)
  | r5 : ctxt_frame_rel (.Cif e1 e2) (.Cif () e1 e2)
  | r6 : ctxt_frame_rel (.Cmat_check pes x) (.Cmat_check () pes x)
  | r7 : ctxt_frame_rel (.Cmat pes x) (.Cmat () pes x)
  | r8 : ctxt_frame_rel (.Clet vopt e) (.Clet vopt () e)
  | r9 : ctxt_frame_rel (.Ccon idopt vs es) (.Ccon idopt vs () es)
  | r10 : ctxt_frame_rel (.Ctannot ty) (.Ctannot () ty)
  | r11 : ctxt_frame_rel (.Clannot ls) (.Clannot () ls)
  | r12 : ctxt_frame_rel (.Cassert sa) (.Cassert () sa)

/- HOL4: Definition ctxt_rel_def:
  ctxt_rel cs1 cs2 =
    LIST_REL (λ(c1,env1) (c2,env2). ctxt_frame_rel c1 c2 ∧ env1 = env2) cs1 cs2
End -/
def ctxt_rel {α : Type} (a : List (ctxt_frame × α)) (b : List (smallStep.ctxt_frame × α)) :=
  LIST_REL (fun x y => ctxt_frame_rel x.1 y.1 ∧ x.2 = y.2) a b

/- HOL4: Inductive step_result_rel:
  (ctxt_rel cs1 cs2 ⇒
    step_result_rel (Estep (env, (st,po), ev, cs1))
      (Estep (env, (st,ffi,po), ev, cs2))) ∧
  step_result_rel Edone Estuck ∧
  step_result_rel Etype_error (Eabort Rtype_error)
End -/
inductive step_result_rel : estep_result → smallStep.e_step_result φ → Prop where
  | step : ctxt_rel cs ds → step_result_rel (.Estep (env,(st,po),ev,cs)) (.Estep (env,(st,ff,po),ev,ds))
  | done : step_result_rel .Edone .Estuck
  | err : step_result_rel .Etype_error (.Eabort .Rtype_error)

/- HOL4: Definition dstate_rel_def:
  dstate_rel (dst : dstate) (st : 'a state) ⇔
    dst.refs = st.refs ∧
    dst.next_type_stamp = st.next_type_stamp ∧
    dst.next_exn_stamp = st.next_exn_stamp ∧
    dst.eval_state = st.eval_state ∧
    dst.ptr_eq_oracle = st.ptr_eq_oracle
End -/
def dstate_rel (d : dstate) (s : state φ) :=
  d.refs = s.refs ∧ d.next_type_stamp = s.next_type_stamp ∧ d.next_exn_stamp = s.next_exn_stamp ∧
  d.eval_state = s.eval_state ∧ d.ptr_eq_oracle = s.ptr_eq_oracle

/- HOL4: Inductive deval_rel:
  deval_rel (itree_semantics$Decl d) (smallStep$Decl d) ∧
  deval_rel (Env e) (Env e) ∧
  (ctxt_rel cs scs ⇒
    deval_rel (ExpVal env ev cs l p) (ExpVal env ev scs l p))
End -/
inductive deval_rel : deval → smallStep.decl_eval → Prop where
  | decl : deval_rel (.Decl d) (.Decl d)
  | env : deval_rel (.Env e) (.Env e)
  | ev : ctxt_rel cs ds → deval_rel (.ExpVal e x cs l p) (.ExpVal e x ds l p)

/- HOL4: Inductive dstep_result_rel:
  (dstate_rel dst st ∧ deval_rel dev1 dev2 ⇒
    dstep_result_rel
      (itree_semantics$Dstep dst dev1 dcs) (smallStep$Dstep (st, dev2, dcs))) ∧
  dstep_result_rel Ddone Ddone ∧
  dstep_result_rel (Draise v) (Draise v) ∧
  dstep_result_rel Dtype_error (Dabort Rtype_error)
End -/
inductive dstep_result_rel : dstep_result → smallStep.decl_step_result φ → Prop where
  | step : dstate_rel dst st ∧ deval_rel x y → dstep_result_rel (.Dstep dst x cs) (.Dstep (st,y,cs))
  | done : dstep_result_rel .Ddone .Ddone
  | raise : dstep_result_rel (.Draise x) (.Draise x)
  | err : dstep_result_rel .Dtype_error (.Dabort .Rtype_error)

/- HOL4: Definition trace_prefix_def:
  trace_prefix 0 (oracle, ffi_st) itree = ([], NONE) ∧
  trace_prefix (Nat.succ n) (oracle, ffi_st) (Ret r) = ([], SOME r) ∧
  trace_prefix (Nat.succ n) (oracle, ffi_st)  Div    = ([], NONE) ∧
  trace_prefix (Nat.succ n) (oracle, ffi_st) (Vis (s, conf, ws) f) =
    match oracle s ffi_st conf ws with
    | Oracle_return ffi_st' ws' =>
        let (io, res) = trace_prefix n (oracle, ffi_st') (f $ INR ws') in
        if LENGTH ws ≠ LENGTH ws' then (io, res)
        else (IO_event s conf (ZIP (ws,ws'))::io, res)
    | Oracle_final outcome => trace_prefix n (oracle, ffi_st) (f $ INL outcome)
End -/
def trace_prefix {R : Type} [Nonempty R] : Nat → oracle φ × φ →
    itree.itree (Sum ffi_outcome (List word8)) event R → List io_event × Option R
  | 0, _, _ => ([], none)
  | n+1, (oc, st), t => itree.itree_CASE t (fun r => ([],some r)) ([],none) fun (s,conf,ws) f =>
    match oc s st conf ws with
    | .Oracle_return st' ws' =>
      let (io,r) := trace_prefix n (oc,st') (f (.inr ws'))
      if ws.length ≠ ws'.length then (io,r) else (.IO_event s conf (ZIP (ws,ws')) :: io,r)
    | .Oracle_final out => trace_prefix n (oc,st) (f (.inl out))

/- HOL4: Definition is_Effi_def:
  is_Effi (Effi (ExtCall _) _ _ _ _ _ _) = T ∧
  is_Effi _ = F
End -/
def is_Effi : estep_result → Prop
  | .Effi (.ExtCall _) .. => True
  | _ => False

/- HOL4: Definition is_Dffi_def:
  is_Dffi (Dffi _ (ExtCall _,_) _ _ _) = T ∧
  is_Dffi _ = F
End -/
def is_Dffi : dstep_result → Prop
  | .Dffi _ (.ExtCall _,_) _ _ _ => True
  | _ => False

/- HOL4: Definition get_ffi_def:
  get_ffi (Estep (env, (st, ffi, po), ev, cs)) = SOME ffi ∧
  get_ffi _ = NONE
End -/
def get_ffi : smallStep.e_step_result φ → Option (ffi_state φ)
  | .Estep (_,(_,ff,_),_,_) => some ff
  | _ => none

/- HOL4: Definition dget_ffi_def:
  dget_ffi (Dstep (st, dev, dcs)) = SOME st.ffi ∧
  dget_ffi _ = NONE
End -/
def dget_ffi : smallStep.decl_step_result φ → Option (ffi_state φ)
  | .Dstep (st,_,_) => some st.ffi
  | _ => none

/- HOL4: (∀env n. step_n env n Ddone = Ddone) ∧
  (∀env n. step_n env n Dtype_error = Dtype_error) ∧
  (∀env n st ev l p dcs.  step_n env n (Dffi st ev l p dcs) = Dffi st ev l p dcs) ∧
  (∀env n v. step_n env n (Draise v) = Draise v) ∧
  (∀env n. step_n_cml env n Ddone = Ddone) ∧
  (∀env n err. step_n_cml env n (Dabort err) = (Dabort err)) ∧
  (∀env n v. step_n_cml env n (Draise v) = Draise v) -/
theorem step_n_same {φ α β : Type} [Nonempty φ] [Nonempty α] [Nonempty β] :
    (∀ env n, step_n env n Ddone = Ddone) ∧
    (∀ env n, step_n env n Dtype_error = Dtype_error) ∧
    (∀ env n st ev l p dcs, step_n env n (Dffi st ev l p dcs) = Dffi st ev l p dcs) ∧
    (∀ env n x, step_n env n (Draise x) = Draise x) ∧
    (∀ env n, step_n_cml (φ := φ) env n .Ddone = .Ddone) ∧
    (∀ env n err, step_n_cml (φ := α) env n (.Dabort err) = .Dabort err) ∧
    ∀ env n x, step_n_cml (φ := β) env n (.Draise x) = .Draise x := by
  repeat' apply And.intro
  all_goals intro env n; cases n <;> intros <;> rfl

/- HOL4: is_Effi e ⇔ ∃ s ws1 ws2 n env st cs. e = Effi (ExtCall s) ws1 ws2 n env st cs -/
theorem is_Effi_def (e : estep_result) :
    is_Effi e ↔ ∃ s ws1 ws2 n env st cs, e = Effi (ExtCall s) ws1 ws2 n env st cs := by
  constructor
  · unfold is_Effi
    split <;> simp
  · rintro ⟨_,_,_,_,_,_,_,rfl⟩; trivial

/- HOL4: is_Dffi d ⇔ ∃st s ev0 l p dcs. d = Dffi st (ExtCall s, ev0) l p dcs -/
theorem is_Dffi_def (d : dstep_result) :
    is_Dffi d ↔ ∃ st s ev0 l p dcs, d = Dffi st (ExtCall s,ev0) l p dcs := by
  constructor
  · unfold is_Dffi
    split <;> simp
  · rintro ⟨_,_,_,_,_,_,rfl⟩; trivial

/- HOL4: ∀e1 e2. step_result_rel e1 e2 ⇒ ¬ is_Effi e1 -/
theorem step_result_rel_not_Effi {φ : Type} [Nonempty φ] :
    ∀ e1 (e2 : smallStep.e_step_result φ), step_result_rel e1 e2 → ¬is_Effi e1 := by
  intro x y h; cases h <;> simp [is_Effi]

/- HOL4: ∀a b. dstep_result_rel a b ⇒ ¬ is_Dffi a -/
theorem dstep_result_rel_not_Dffi {φ : Type} [Nonempty φ] :
    ∀ a (b : smallStep.decl_step_result φ), dstep_result_rel a b → ¬is_Dffi a := by
  intro x y h; cases h <;> simp [is_Dffi]

/- HOL4: ∀op env s vs c.
    application op env s vs c =
    if op = Opapp then case do_opapp vs of NONE => Eabort Rtype_error | SOME (env,e) => Estep (env,s,Exp e,c)
    else if op = ThunkOp ForceThunk then
      case vs of
        [] => Eabort Rtype_error
      | Litv v20::v5 => Eabort Rtype_error
      | Conv v21 v22::v5 => Eabort Rtype_error
      | Closure v23 v24 v25::v5 => Eabort Rtype_error
      | Recclosure v26 v27 v28::v5 => Eabort Rtype_error
      | [Loc b n] =>
        (case dest_thunk [Loc b n] (FST s) of
           BadRef => Eabort Rtype_error
         | NotThunk => Eabort Rtype_error
         | IsThunk Evaluated v => Estep (env,s,Val v,c)
         | IsThunk NotEvaluated v => Estep (env,s,Val v,(Capp Opapp [Conv NONE []] () [],env)::(Cforce n,env)::c))
      | Loc b n::v36::v37 => Eabort Rtype_error
      | Vectorv v31::v5 => Eabort Rtype_error
      | Env v32 v33::v5 => Eabort Rtype_error
    else if op = PtrEq then
      case vs of
        [] => Eabort Rtype_error
      | [v1] => Eabort Rtype_error
      | [v1; v2] =>
        (case do_eq v1 v2 of
           Eq_val b =>
             (let po = SND (SND s) in return env (FST s,FST (SND s),po⦇0 ↦ shift_seq 1 (po 0)⦈) (Boolv (b ∧ po 0 0)) c)
         | Eq_type_error => Eabort Rtype_error)
      | v1::v2::v12::v13 => Eabort Rtype_error
    else
      case do_app (FST s,FST (SND s)) op vs of
        NONE => Eabort Rtype_error
      | SOME ((refs',ffi'),r) =>
        (let
           s' = (refs',ffi',SND (SND s))
         in
           case r of
             Rval v' => return env s' v' c
           | Rerr (Rraise v) => Estep (env,s',Exn v,c)
           | Rerr (Rabort a) => Eabort a) -/
theorem cml_application_thm {φ : Type} [Nonempty φ] :
    ∀ op env (s : smallStep.small_store φ) vs c,
    smallStep.application op env s vs c =
      if op = Opapp then
        match do_opapp vs with
        | none => .Eabort Rtype_error
        | some (env',e) => .Estep (env',s,.Exp e,c)
      else if op = ThunkOp ForceThunk then
        match vs with
        | [Loc b n] =>
          match dest_thunk [Loc b n] s.1 with
          | IsThunk Evaluated x => .Estep (env,s,.Val x,c)
          | IsThunk NotEvaluated x =>
            .Estep (env,s,.Val x,(.Capp Opapp [Conv none []] () [],env)::(.Cforce n,env)::c)
          | _ => .Eabort Rtype_error
        | _ => .Eabort Rtype_error
      else if op = PtrEq then
        match vs with
        | [x,y] =>
          match do_eq x y with
          | Eq_val b =>
            let po := s.2.2
            smallStep.«return» env (s.1,s.2.1,UPDATE 0 (misc.shift_seq 1 (po 0)) po) (Boolv (b ∧ po 0 0)) c
          | Eq_type_error => .Eabort Rtype_error
        | _ => .Eabort Rtype_error
      else
        match semanticPrimitives.do_app (s.1,s.2.1) op vs with
        | none => .Eabort Rtype_error
        | some ((refs',ffi'),r) =>
          let s' := (refs',ffi',s.2.2)
          match r with
          | .Rval x => smallStep.«return» env s' x c
          | .Rerr (.Rraise x) => .Estep (env,s',.Exn x,c)
          | .Rerr (.Rabort a) => .Eabort a := by
  intro op env s vs c
  unfold smallStep.application
  split <;> simp_all <;> try rfl
  all_goals repeat' first | rfl | split | contradiction | solve | grind

/- HOL4: application op env st_ffi vs cs ≠ Estuck -/
theorem application_not_Estuck {φ : Type} [Nonempty φ] (op : ast.op) (env : sem_env v)
    (st_ffi : smallStep.small_store φ) (vs : List v) (cs : List smallStep.ctxt) :
    smallStep.application op env st_ffi vs cs ≠ .Estuck := by
  exact (Aux.M3PartC.application_progress op env st_ffi vs cs).1

/- HOL4: e_step (env, st_ffi, ev, cs) = Estuck ⇔
  (∃v. ev = Val v ∧ cs = []) ∨
  (∃v env'. ev = Exn v ∧ cs = []) -/
theorem e_step_to_Estuck {φ : Type} [Nonempty φ] {α : Type} [Nonempty α] (env : sem_env v)
    (st_ffi : smallStep.small_store φ) (ev : smallStep.exp_val_exn) (cs : List smallStep.ctxt) :
    smallStep.e_step (env,st_ffi,ev,cs) = .Estuck ↔
    (∃ x, ev = .Val x ∧ cs = []) ∨ ∃ x, ∃ _env' : α, ev = .Exn x ∧ cs = [] := by
  cases ev <;> cases cs <;> simp [smallStep.e_step, smallStep.«continue»]
  all_goals intro h; repeat' split at h
  all_goals simp [smallStep.push, smallStep.«return», application_not_Estuck] at h
  all_goals contradiction

/- HOL4: ∀env n e st.
    step_n_cml env n e = Dstep st
  ⇒ ∀m. m < n ⇒ ∃st'. step_n_cml env m e = Dstep st' -/
theorem step_n_cml_eq_Dstep {φ : Type} [Nonempty φ] :
    ∀ env n (e : smallStep.decl_step_result φ) st, step_n_cml env n e = .Dstep st →
      ∀ m, m < n → ∃ st', step_n_cml env m e = .Dstep st' := by
  intro env n
  induction n with
  | zero => intros; omega
  | succ n ih =>
    intro e st h m hm
    cases e <;> simp only [step_n_cml, reduceCtorEq] at h
    cases m with
    | zero => exact ⟨_,rfl⟩
    | succ m => exact ih _ st h m (by omega)

/- HOL4: step_n_cml env 0 e = e ∧
  step_n_cml env (SUC n) e = (
    case step_n_cml env n e of
    | Dstep st => decl_step env st
    | e => e) -/
theorem step_n_cml_alt_def {φ : Type} [Nonempty φ] (env : sem_env v) (e : smallStep.decl_step_result φ) (n : Nat) :
    step_n_cml env 0 e = e ∧
    step_n_cml env (n+1) e =
      match step_n_cml env n e with
      | .Dstep st => smallStep.decl_step env st
      | r => r := by
  refine ⟨rfl, ?_⟩
  induction n generalizing e with
  | zero => cases e <;> rfl
  | succ n ih => cases e <;> first | rfl | exact ih _

/- HOL4: ∀env a b e. step_n_cml env (a + b) e = step_n_cml env a (step_n_cml env b e) -/
theorem step_n_cml_add {φ : Type} [Nonempty φ] :
    ∀ env a b (e : smallStep.decl_step_result φ),
      step_n_cml env (a+b) e = step_n_cml env a (step_n_cml env b e) := by
  intro env a b e
  induction b generalizing e with
  | zero => rfl
  | succ b ih =>
    rw [Nat.add_succ]
    cases e <;> first | exact ih _ | cases a <;> rfl

/- HOL4: ∀n m e env.
    is_halt_cml (step_n_cml env n e) ∧
    is_halt_cml (step_n_cml env m e)
  ⇒ step_n_cml env n e = step_n_cml env m e -/
theorem is_halt_cml_step_n_cml_eq {φ : Type} [Nonempty φ] :
    ∀ n m (e : smallStep.decl_step_result φ) env,
      is_halt_cml (step_n_cml env n e) ∧ is_halt_cml (step_n_cml env m e) →
      step_n_cml env n e = step_n_cml env m e := by
  intro n m e env h
  have stable (k j : Nat) (hk : is_halt_cml (step_n_cml env k e)) :
      step_n_cml env (j+k) e = step_n_cml env k e := by
    rw [step_n_cml_add]
    generalize step_n_cml env k e = x at *
    cases x <;> cases j <;> first | rfl | contradiction
  exact (stable n m h.1).symm.trans ((congrArg (fun i => step_n_cml env i e) (Nat.add_comm m n)).trans (stable m n h.2))

/- HOL4: (decl_step_reln env)^* st1 st2 ⇔
  ∃n. step_n_cml env n (Dstep st1) = Dstep st2 -/
theorem decl_step_reln_eq_step_n_cml {φ : Type} [Nonempty φ] (env : sem_env v) (st1 st2 : smallStep.small_decl_state φ) :
    RTC (smallStep.decl_step_reln env) st1 st2 ↔ ∃ n, step_n_cml env n (.Dstep st1) = .Dstep st2 := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0,rfl⟩
    | step x y z h _ ih =>
      obtain ⟨n,hn⟩ := ih
      exact ⟨n+1, by rw [step_n_cml, show smallStep.decl_step env x = _ from h, hn]⟩
  · rintro ⟨n,h⟩
    induction n generalizing st1 with
    | zero => simp [step_n_cml] at h; subst st1; exact .refl _
    | succ n ih =>
      rw [step_n_cml] at h
      cases he : smallStep.decl_step env st1 <;> rw [he] at h
      all_goals first | exact .step _ _ _ he (ih _ h) | cases n <;> contradiction

/- HOL4: (small_eval_dec env dst (st, Rval e) ⇔
    ∃n. step_n_cml env n (Dstep dst) = Dstep (st, Env e, [])) ∧
  (small_eval_dec env dst (st, Rerr (Rraise v)) ⇔
    ∃n dev dcs.
      step_n_cml env n (Dstep dst) = Dstep (st, dev, dcs) ∧
      decl_step env (st, dev, dcs) = Draise v) ∧
  (small_eval_dec env dst (st, Rerr (Rabort err)) ⇔
    ∃n dev dcs.
      step_n_cml env n (Dstep dst) = Dstep (st, dev, dcs) ∧
      decl_step env (st, dev, dcs) = Dabort err) -/
theorem small_eval_dec_eq_step_n_cml {φ : Type} [Nonempty φ] (env : sem_env v) (dst : smallStep.small_decl_state φ)
    (st : state φ) (e : sem_env v) (x : v) (err : abort) :
    (smallStep.small_eval_dec env dst (st,.Rval e) ↔
      ∃ n, step_n_cml env n (.Dstep dst) = .Dstep (st,.Env e,[])) ∧
    (smallStep.small_eval_dec env dst (st,.Rerr (.Rraise x)) ↔
      ∃ n dev dcs, step_n_cml env n (.Dstep dst) = .Dstep (st,dev,dcs) ∧
        smallStep.decl_step env (st,dev,dcs) = .Draise x) ∧
    (smallStep.small_eval_dec env dst (st,.Rerr (.Rabort err)) ↔
      ∃ n dev dcs, step_n_cml env n (.Dstep dst) = .Dstep (st,dev,dcs) ∧
        smallStep.decl_step env (st,dev,dcs) = .Dabort err) := by
  simp only [smallStep.small_eval_dec, decl_step_reln_eq_step_n_cml]
  constructor
  · trivial
  constructor <;> constructor
  all_goals first
    | rintro ⟨a,b,⟨n,h⟩,g⟩; exact ⟨n,a,b,h,g⟩
    | rintro ⟨n,a,b,h,g⟩; exact ⟨a,b,⟨n,h⟩,g⟩

/- HOL4: small_decl_diverges env dst ⇔ dstep_to_halt_cml env (Dstep dst) = NONE -/
theorem dec_diverges_eq_step_to_halt_cml {φ : Type} [Nonempty φ] (env : sem_env v) (dst : smallStep.small_decl_state φ) :
    smallStep.small_decl_diverges env dst ↔ dstep_to_halt_cml env (.Dstep dst) = none := by
  unfold dstep_to_halt_cml option_some
  split
  · rename_i h
    simp only [Option.map_some, reduceCtorEq, iff_false]
    intro div
    obtain ⟨n,hn⟩ := h
    suffices ∃ st, step_n_cml env n (.Dstep dst) = .Dstep st by
      obtain ⟨_,eq⟩ := this; rw [eq] at hn; contradiction
    clear hn
    induction n with
    | zero => exact ⟨dst,rfl⟩
    | succ n ih =>
      obtain ⟨st,eq⟩ := ih
      rw [(step_n_cml_alt_def _ _ _).2, eq]
      exact div _ ((decl_step_reln_eq_step_n_cml _ _ _).mpr ⟨_,eq⟩)
  · rename_i h
    refine iff_of_true ?_ rfl
    intro st r
    obtain ⟨n,eq⟩ := (decl_step_reln_eq_step_n_cml _ _ _).mp r
    have g : ¬is_halt_cml (step_n_cml env (n+1) (.Dstep dst)) := fun h' => h ⟨_,h'⟩
    rw [(step_n_cml_alt_def _ _ _).2, eq] at g
    unfold smallStep.decl_step_reln
    simpa only [is_halt_cml] using (show ∃ c, smallStep.decl_step env st = .Dstep c from by
      change ¬is_halt_cml (smallStep.decl_step env st) at g
      cases hx : smallStep.decl_step env st <;> rw [hx] at g <;> first | exact ⟨_,rfl⟩ | exact False.elim (g trivial))

/- HOL4: ∀n m oracle ffi t io res io' res'. n ≤ m ∧
    trace_prefix n (oracle,ffi) t = (io,res) ∧
    trace_prefix m (oracle,ffi) t = (io',res')
  ⇒ io ≼ io' -/
theorem trace_prefix_prefix {φ : Type} [Nonempty φ] {R : Type} [Nonempty R] :
    ∀ n m oc (st : φ) t io res io' res',
      n ≤ m ∧ trace_prefix (R := R) n (oc,st) t = (io,res) ∧
      trace_prefix m (oc,st) t = (io',res') → isPREFIX io io' := by
  intro n
  induction n with
  | zero =>
    rintro m oc st t io res io' res' ⟨_,h,_⟩
    cases h; trivial
  | succ n ih =>
    rintro (_|m) oc st t io res io' res' ⟨le,h,g⟩
    · omega
    have H (s : φ) (u : itree.itree (Sum ffi_outcome (List word8)) event R) :
        isPREFIX (trace_prefix n (oc,s) u).1 (trace_prefix m (oc,s) u).1 :=
      ih m oc s u _ _ _ _ ⟨by omega,rfl,rfl⟩
    change isPREFIX (io,res).1 (io',res').1
    rw [← h, ← g]
    simp only [trace_prefix, itree.itree_CASE]
    split <;> try trivial
    split
    · split <;> first | exact H _ _ | exact And.intro rfl (H _ _)
    · exact H _ _

/- HOL4: lprefix_chain
    { fromList (a ++ io) | ∃n res. trace_prefix n (oracle,ffi) t = (io,res) } -/
theorem lprefix_chain_trace_prefix {φ : Type} [Nonempty φ] {R : Type} [Nonempty R] (a : List io_event) (oc : oracle φ) (st : φ)
    (t : itree.itree (Sum ffi_outcome (List word8)) event R) :
    lprefix_chain (fun l => ∃ io, l = llist.fromList (a ++ io) ∧
      ∃ n res, trace_prefix n (oc,st) t = (io,res)) := by
  rintro _ _ ⟨xs,rfl,n,u,h⟩ ⟨ys,rfl,m,w,g⟩
  have pre (x y : List io_event) (p : isPREFIX x y) : isPREFIX (a ++ x) (a ++ y) := by
    induction a with
    | nil => exact p
    | cons _ _ ih => exact ⟨rfl,ih⟩
  rcases Nat.le_total n m with le|le
  · exact .inl (Aux.M3PartC.list_prefix_lazy (pre xs ys (trace_prefix_prefix _ _ _ _ _ _ _ _ _ ⟨le,h,g⟩)))
  · exact .inr (Aux.M3PartC.list_prefix_lazy (pre ys xs (trace_prefix_prefix _ _ _ _ _ _ _ _ _ ⟨le,g,h⟩)))

/- HOL4: ∀n. trace_prefix n (oracle,ffi_st) Div = ([],NONE) -/
theorem trace_prefix_Div {φ : Type} [Nonempty φ] {R : Type} [Nonempty R] (oc : oracle φ) (st : φ) :
    ∀ n, trace_prefix (R := R) n (oc,st) itree.Div = ([],none) := by
  intro n; cases n <;> rfl

/- HOL4: ∀m n oracle ffi_st t io res.
    trace_prefix n (oracle,ffi_st) t = (io, SOME res) ∧ n ≤ m
  ⇒ trace_prefix m (oracle,ffi_st) t = (io, SOME res) -/
theorem trace_prefix_SOME_mono {φ : Type} [Nonempty φ] {R : Type} [Nonempty R] :
    ∀ m n oc (st : φ) t io (res : R),
      trace_prefix n (oc,st) t = (io,some res) ∧ n ≤ m →
      trace_prefix m (oc,st) t = (io,some res) := by
  intro m n
  induction n generalizing m with
  | zero => rintro _ _ _ _ _ ⟨h,_⟩; cases h
  | succ n ih =>
    rintro oc st t io res ⟨h,le⟩
    cases m with
    | zero => omega
    | succ m =>
      have H (s : φ) (u : itree.itree (Sum ffi_outcome (List word8)) event R)
          (h : (trace_prefix n (oc,s) u).2 = some res) :
          trace_prefix m (oc,s) u = ((trace_prefix n (oc,s) u).1,some res) :=
        ih m oc s u _ _ ⟨by rw [← h],by omega⟩
      simp only [trace_prefix, itree.itree_CASE] at h ⊢
      split <;> rename_i he <;> rw [he] at h
      · exact h
      · cases h
      · dsimp only at h
        split <;> rename_i ho <;> rw [ho] at h
        · dsimp only at h
          split <;> rename_i hw
          · rw [if_pos hw] at h
            exact ih m oc _ _ _ _ ⟨h,by omega⟩
          · rw [if_neg hw] at h
            simp only [Prod.mk.injEq] at h
            rw [H _ _ h.2, ← h.1]
        · exact ih m oc _ _ _ _ ⟨h,by omega⟩

/- HOL4: ∀m n oracle ffi_st t io res.
    trace_prefix m (oracle,ffi_st) t = (io, NONE) ∧ n ≤ m
  ⇒ ∃io'. isPREFIX io' io ∧ trace_prefix n (oracle,ffi_st) t = (io', NONE) -/
theorem trace_prefix_NONE_mono {φ : Type} [Nonempty φ] {R α : Type} [Nonempty R] [Nonempty α] :
    ∀ m n oc (st : φ) t io (_res : α),
      trace_prefix (R := R) m (oc,st) t = (io,none) ∧ n ≤ m →
      ∃ io', isPREFIX io' io ∧ trace_prefix n (oc,st) t = (io',none) := by
  rintro m n oc st t io _ ⟨h,le⟩
  generalize hr : trace_prefix (R := R) n (oc,st) t = pair
  rcases pair with ⟨xs,r⟩
  cases r with
  | none => exact ⟨xs,trace_prefix_prefix _ _ _ _ _ _ _ _ _ ⟨le,hr,h⟩,rfl⟩
  | some r =>
    have g := trace_prefix_SOME_mono m n oc st t xs r ⟨hr,le⟩
    rw [h] at g; cases g

/- HOL4: lprefix_lub { a } l ⇔ l = a -/
theorem lprefix_lub_SING {φ : Type} [Nonempty φ] (a l : llist φ) :
    lprefix_lub (INSERT a EMPTY) l ↔ l = a := by
  have u : ∀ x, INSERT a EMPTY x → x = a := by simp [INSERT,EMPTY]
  constructor
  · intro h
    exact Aux.M8PartD.lazy_anti (h.2 a fun x hx => u x hx ▸ Aux.M8PartD.lazy_refl _) (h.1 a (by simp [INSERT]))
  · rintro rfl
    exact ⟨fun x hx => u x hx ▸ Aux.M8PartD.lazy_refl _,fun _ h => h l (by simp [INSERT])⟩

/- HOL4: lprefix_lub {fromList io | io = [] : io_event list} l = (l = [| |]) ∧
  lprefix_lub ll [| |] = (∀l. l ∈ ll ⇒ l = [| |]) -/
theorem lprefix_lub_LNIL {φ : Type} [Nonempty φ] (l : llist io_event) (ll : set (llist φ)) :
    (lprefix_lub (fun t => ∃ io, t = llist.fromList io ∧ io = []) l ↔ l = LNIL) ∧
    (lprefix_lub ll LNIL ↔ ∀ x, ll x → x = LNIL) := by
  constructor
  · have eq : (fun t => ∃ io : List io_event, t = llist.fromList io ∧ io = []) = INSERT LNIL EMPTY := by
      funext t; simp [llist.fromList, INSERT, EMPTY]
    rw [eq,lprefix_lub_SING]
  · exact ⟨fun h x hx => Aux.M8PartD.lazy_anti (h.1 _ hx) (Aux.M8PartD.lazy_nil _),
      fun h => ⟨fun x hx => by rw [h x hx]; exact Aux.M8PartD.lazy_nil _, fun x _ => Aux.M8PartD.lazy_nil x⟩⟩

/- HOL4: lprefix_lub ls (h:::t) ⇒
  ∀l. l ∈ ls ⇒ LHD l = NONE ∨ LHD l = SOME h -/
theorem lprefix_lub_LCONS {φ : Type} [Nonempty φ] (ls : set (llist φ)) (h : φ) (t : llist φ) :
    lprefix_lub ls (LCONS h t) → ∀ l, ls l → LHD l = none ∨ LHD l = some h := by
  intro g l hl
  rcases Aux.M8PartD.lazy_cases l with rfl|⟨x,s,rfl⟩
  · left; simp [LHD,LNIL,llist_rep,llist_abs]
  · have eq := ((Aux.M8PartD.lazy_cons_prefix _ _ _ _).mp (g.1 _ hl)).1
    rw [eq]; exact .inr (Aux.M8PartD.lazy_cons_obs _ _).1

/- HOL4: lprefix_lub ls (h:::t) ∧
  ltls = { ltl | ∃l. l ∈ ls ∧ LTL l = SOME ltl }
  ⇒ lprefix_lub ltls t -/
theorem lprefix_lub_LTL {φ : Type} [Nonempty φ] (ls : set (llist φ)) (h : φ) (t : llist φ) (ltls : set (llist φ)) :
    lprefix_lub ls (LCONS h t) ∧ ltls = (fun u => ∃ l, ls l ∧ LTL l = some u) →
    lprefix_lub ltls t := by
  rintro ⟨g,rfl⟩
  constructor
  · rintro u ⟨l,hl,hu⟩
    rcases Aux.M8PartD.lazy_cases l with rfl|⟨x,s,rfl⟩
    · simp [LTL,LHD,LNIL,llist_rep,llist_abs] at hu
    · rw [(Aux.M8PartD.lazy_cons_obs _ _).2] at hu
      cases hu
      exact ((Aux.M8PartD.lazy_cons_prefix _ _ _ _).mp (g.1 _ hl)).2
  · intro u hu
    suffices LPREFIX (LCONS h t) (LCONS h u) from ((Aux.M8PartD.lazy_cons_prefix _ _ _ _).mp this).2
    apply g.2
    intro l hl
    rcases Aux.M8PartD.lazy_cases l with rfl|⟨x,s,rfl⟩
    · exact Aux.M8PartD.lazy_nil _
    · exact (Aux.M8PartD.lazy_cons_prefix _ _ _ _).mpr
        ⟨((Aux.M8PartD.lazy_cons_prefix _ _ _ _).mp (g.1 _ hl)).1,hu s ⟨_,hl,(Aux.M8PartD.lazy_cons_obs _ _).2⟩⟩

/- HOL4: ∀env n dst1 dst2.
    step_n_cml env n (Dstep dst1) = Dstep dst2
  ⇒ io_events_mono (FST dst1).ffi (FST dst2).ffi -/
theorem io_events_mono_step_n_cml {φ : Type} [Nonempty φ] :
    ∀ env n (dst1 dst2 : smallStep.small_decl_state φ),
      step_n_cml env n (.Dstep dst1) = .Dstep dst2 →
      evaluateProps.io_events_mono dst1.1.ffi dst2.1.ffi := by
  intro env n a b h
  exact smallStepProps.RTC_decl_step_reln_io_events_mono env a b
    ((decl_step_reln_eq_step_n_cml env a b).mpr ⟨n,h⟩)

/- HOL4: ∀n e e' env.
    step_n_cml env n e = Dstep e' ∧ dget_ffi (Dstep e') = dget_ffi e
  ⇒ ∀m. m < n ⇒ dget_ffi (step_n_cml env m e) = dget_ffi (Dstep e') -/
theorem step_n_cml_preserved_FFI {φ : Type} [Nonempty φ] :
    ∀ n (e : smallStep.decl_step_result φ) e' env,
      step_n_cml env n e = .Dstep e' ∧ dget_ffi (.Dstep e') = dget_ffi e →
      ∀ m, m < n → dget_ffi (step_n_cml env m e) = dget_ffi (.Dstep e') := by
  rintro n e y env ⟨h,he⟩ m lt
  obtain ⟨z,hz⟩ := step_n_cml_eq_Dstep env n e y h m lt
  obtain ⟨x,hx⟩ := step_n_cml_eq_Dstep env n e y h 0 (by omega)
  change e = _ at hx
  subst e
  rw [hz]
  change some y.1.ffi = some x.1.ffi at he
  have a := io_events_mono_step_n_cml env m x z hz
  have b : evaluateProps.io_events_mono z.1.ffi y.1.ffi := by
    apply io_events_mono_step_n_cml env (n-m)
    rw [← hz, ← step_n_cml_add, Nat.sub_add_cancel (Nat.le_of_lt lt), h]
  rw [Option.some.inj he] at b
  have anti (u v : List io_event) (p : isPREFIX u v) (q : isPREFIX v u) : u = v := by
    induction u generalizing v with
    | nil => cases v <;> first | rfl | contradiction
    | cons _ _ ih =>
      cases v with
      | nil => contradiction
      | cons _ _ => rw [p.1, ih _ p.2 q.2]
  change some z.1.ffi = some y.1.ffi
  rw [he, a.2 (anti _ _ b.1 a.1)]

/- HOL4: step_n env 0 e = e ∧
  step_n env (SUC n) e = (
    case step_n env n e of
    | Dstep dst dev dcs => dstep env dst dev dcs
    | e => e) -/
theorem step_n_alt_def (env : sem_env v) (e : dstep_result) (n : Nat) :
    step_n env 0 e = e ∧ step_n env (n+1) e =
      match step_n env n e with
      | Dstep dst dev dcs => dstep env dst dev dcs
      | r => r := by
  refine ⟨rfl, ?_⟩
  induction n generalizing e with
  | zero => cases e <;> rfl
  | succ n ih => cases e <;> first | rfl | exact ih _

/- HOL4: ∀a b. step_n env (a + b) e = step_n env a (step_n env b e) -/
theorem step_n_add (env : sem_env v) (e : dstep_result) :
    ∀ a b, step_n env (a+b) e = step_n env a (step_n env b e) := by
  intro a b
  induction a with
  | zero => simp [step_n]
  | succ a ih =>
    rw [Nat.succ_add, (step_n_alt_def _ _ _).2, ih, (step_n_alt_def env (step_n env b e) a).2]

/- HOL4: ∀n m env e.
    is_halt (step_n env n e) ∧
    is_halt (step_n env m e)
  ⇒ step_n env n e = step_n env m e -/
theorem is_halt_step_n_eq :
    ∀ n m env e, is_halt (step_n env n e) ∧ is_halt (step_n env m e) →
      step_n env n e = step_n env m e := by
  intro n m env e h
  have stable (k j : Nat) (hk : is_halt (step_n env k e)) :
      step_n env (j+k) e = step_n env k e := by
    rw [step_n_add]
    generalize step_n env k e = x at *
    cases x <;> cases j <;> first | rfl | contradiction
  exact (stable n m h.1).symm.trans ((congrArg (fun i => step_n env i e) (Nat.add_comm m n)).trans (stable m n h.2))

/- HOL4: ∀op env s vs c.
    application op env s vs c =
    if op = Opapp then
      case do_opapp vs of
      | NONE => Etype_error
      | SOME (env,e) => Estep (env,s,Exp e,c)
    else if ∃n. op = FFI n then (
      case op of FFI n => (
        case vs of
          [Litv (StrLit conf); Loc b lnum] => (
            case store_lookup lnum (FST s) of
              SOME (W8array ws) =>
                if n = «» then Estep (env, s, Val $ Conv NONE [], c)
                else Effi (ExtCall n)
                          (MAP (λc. n2w $ ORD c) (explode conf))
                          ws lnum env s c
            | _ => Etype_error)
        | _ => Etype_error)
      | _ => ARB)
    else if op = ThunkOp ForceThunk then
      (case vs of
         [Loc b n] => (
            case dest_thunk [Loc b n] (FST s) of
            | BadRef => Etype_error
            | NotThunk => Etype_error
            | IsThunk Evaluated v => return env s v c
            | IsThunk NotEvaluated f =>
                return env s f
                  ((Capp Opapp [Conv NONE []] [], env)::(Cforce n, env)::c))
        | _ => Etype_error)
    else if op = PtrEq then
      (case vs of
         [v1; v2] =>
           (case do_eq v1 v2 of
              Eq_type_error => Etype_error
            | Eq_val b =>
                let po = SND s in
                return env (FST s, (0 =+ shift_seq 1 (po 0)) po)
                  (Boolv (b ∧ po 0 0)) c)
       | _ => Etype_error)
    else
      (case do_app (FST s) op vs of
      | NONE => Etype_error
      | SOME (v1,Rval v') => return env (v1, SND s) v' c
      | SOME (v1,Rraise v) => Estep (env,(v1,SND s),Exn v,c)) -/
set_option maxHeartbeats 2000000 in
theorem application_thm :
    ∀ op env (s : expr_store) vs c,
    application op env s vs c =
      if op = Opapp then
        match do_opapp vs with
        | none => Etype_error
        | some (env',e) => Estep (env',s,.Exp e,c)
      else if ∃ n, op = FFI n then
        match op with
        | FFI n =>
          match vs with
          | [Litv (StrLit conf), Loc _ lnum] =>
            match store_lookup lnum s.1 with
            | some (W8array ws) =>
              if n = mlstring.mlit "" then Estep (env,s,.Val (Conv none []),c)
              else Effi (ExtCall n) (MAP (n2w ∘ ORD) (mlstring.explode conf)) ws lnum env s c
            | _ => Etype_error
          | _ => Etype_error
        | _ => ARB
      else if op = ThunkOp ForceThunk then
        match vs with
        | [Loc b n] =>
          match dest_thunk [Loc b n] s.1 with
          | IsThunk Evaluated x => «return» env s x c
          | IsThunk NotEvaluated f =>
            «return» env s f ((Capp Opapp [Conv none []] [],env)::(Cforce n,env)::c)
          | _ => Etype_error
        | _ => Etype_error
      else if op = PtrEq then
        match vs with
        | [x,y] =>
          match do_eq x y with
          | Eq_type_error => Etype_error
          | Eq_val b =>
            let po := s.2
            «return» env (s.1,UPDATE 0 (misc.shift_seq 1 (po 0)) po) (Boolv (b ∧ po 0 0)) c
        | _ => Etype_error
      else
        match itree_semantics.do_app s.1 op vs with
        | none => Etype_error
        | some (refs,.Rval x) => «return» env (refs,s.2) x c
        | some (refs,.Rraise x) => Estep (env,(refs,s.2),.Exn x,c) := by
  intro op env s vs c
  unfold application
  split
  · simp only [if_true]
    rcases do_opapp vs with _ | ⟨_,_⟩ <;> rfl
  · simp <;> rfl
  · simp <;> rfl
  · simp <;> rfl
  · have n₁ : op ≠ Opapp := by rintro rfl; grind
    have n₂ : ¬∃ n, op = FFI n := by rintro ⟨n,rfl⟩; grind
    have n₃ : op ≠ ThunkOp ForceThunk := by rintro rfl; grind
    have n₄ : op ≠ PtrEq := by rintro rfl; grind
    rw [if_neg n₁, if_neg n₂, if_neg n₃, if_neg n₄]
    cases h : itree_semantics.do_app s.1 op vs with
    | none => rfl
    | some p =>
      rcases p with ⟨refs, x | x⟩
      · rfl
      · rw [← Aux.M8PartD.primitive_raised_store h]

/- HOL4: (application (FFI s) env st vs cs = Etype_error) ∨
  (application (FFI s) env st vs cs = Estep (env, st, Val $ Conv NONE [], cs)) ∨
  ∃conf ws lnum.
    application (FFI s) env st vs cs =
    Effi (ExtCall s) conf ws lnum env st cs -/
theorem application_FFI_results (s : mlstring.mlstring) (env : sem_env v) (st : expr_store)
    (vs : List v) (cs : List ctxt) :
    application (FFI s) env st vs cs = Etype_error ∨
    application (FFI s) env st vs cs = Estep (env,st,.Val (Conv none []),cs) ∨
    ∃ conf ws lnum, application (FFI s) env st vs cs = Effi (ExtCall s) conf ws lnum env st cs := by
  simp only [application]
  repeat' first | split | simp

/- HOL4: application op env st vs cs = Effi (ExtCall s) conf ws lnum env' st' cs' ⇒
  op = FFI s ∧ env = env' ∧ st = st' ∧ cs' = cs ∧
  ∃conf' b.
    vs = [Litv $ StrLit conf'; Loc b lnum] ∧
    conf = MAP (λc. n2w $ ORD c) (explode conf') -/
theorem application_eq_Effi_fields (op : ast.op) (env : sem_env v) (st : expr_store)
    (vs : List v) (cs : List ctxt) (s : mlstring.mlstring) (conf ws : List word8)
    (lnum : Nat) (env' : sem_env v) (st' : expr_store) (cs' : List ctxt) :
    application op env st vs cs = Effi (ExtCall s) conf ws lnum env' st' cs' →
    op = FFI s ∧ env = env' ∧ st = st' ∧ cs' = cs ∧
    ∃ conf' b, vs = [Litv (StrLit conf'),Loc b lnum] ∧ conf = MAP (n2w ∘ ORD) (mlstring.explode conf') := by
  unfold application
  repeat' first | split | simp [«return»]
  intros; subst_vars; exact ⟨rfl,rfl,rfl,rfl,_,⟨rfl,⟨_,Iff.rfl⟩,rfl⟩,rfl⟩

/- HOL4: application op env st_ffi vs cs ≠ Edone -/
theorem application_not_Edone (op : ast.op) (env : sem_env v) (st_ffi : expr_store) (vs : List v) (cs : List ctxt) :
    application op env st_ffi vs cs ≠ Edone := by
  unfold application
  repeat' first | split | simp [«return»]

/- HOL4: estep (env, st, ev, cs) = Edone ⇔
  (∃v. ev = Val v ∧ cs = []) ∨
  (∃v env'. ev = Exn v ∧ cs = []) -/
theorem estep_to_Edone {φ : Type} [Nonempty φ] (env : sem_env v) (st : expr_store) (ev : smallStep.exp_val_exn) (cs : List ctxt) :
    estep (env,st,ev,cs) = Edone ↔
    (∃ x, ev = .Val x ∧ cs = []) ∨ ∃ x, ∃ _env' : φ, ev = .Exn x ∧ cs = [] := by
  cases ev <;> cases cs <;> simp [estep, «continue», exn_continue]
  all_goals intro h; repeat' split at h
  all_goals simp [push, «return», application_not_Edone] at h
  all_goals contradiction

/- HOL4: dstep env dst dev dcs = Ddone ⇔
    ∃e. dev = Env e ∧ dcs = [] -/
theorem dstep_to_Ddone (env : sem_env v) (dst : dstate) (dev : deval) (dcs : smallStep.decl_ctxt) :
    dstep env dst dev dcs = Ddone ↔ ∃ e, dev = .Env e ∧ dcs = [] := by
  cases dev with
  | Env e => cases dcs <;> simp [dstep,dcontinue]; repeat' split <;> simp [dreturn,dpush] <;> contradiction
  | Decl d => cases d <;> simp [dstep,dreturn,dpush] <;> repeat' split <;> simp [dreturn,dpush]
  | ExpVal e ev cs l p =>
    have h := (estep_to_Edone (φ := Unit) e (dst.refs,dst.ptr_eq_oracle) ev cs).mp
    simp only [dstep]
    repeat' split <;> simp [dreturn,dpush] at *
    all_goals grind

/- HOL4: ∀n env e. is_halt (step_n env n e) ⇒
    ∀m. n < m ⇒ step_n env n e = step_n env m e -/
theorem is_halt_step_n_const :
    ∀ n env e, is_halt (step_n env n e) → ∀ m, n < m → step_n env n e = step_n env m e := by
  intro n env e h m hm
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt hm)
  rw [Nat.add_comm, step_n_add]
  generalize step_n env n e = x at *
  cases x <;> cases k <;> first | rfl | contradiction

/- HOL4: ∀n env e. is_halt (step_n env n e) ⇒
  ∃m. m ≤ n ∧ step_n env m e = step_n env n e ∧
      ∀l. l < m ⇒ ¬is_halt (step_n env l e) -/
theorem is_halt_step_n_min :
    ∀ n env e, is_halt (step_n env n e) →
      ∃ m, m ≤ n ∧ step_n env m e = step_n env n e ∧ ∀ l, l < m → ¬is_halt (step_n env l e) := by
  intro n env e hn
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases ex : ∃ l, l < n ∧ is_halt (step_n env l e)
    · obtain ⟨l,lt,hl⟩ := ex
      obtain ⟨m,le,eq,h⟩ := ih l lt hl
      exact ⟨m,by omega,eq.trans (is_halt_step_n_const _ _ _ hl _ lt),h⟩
    · exact ⟨n,Nat.le_refl _,rfl,fun l lt h => ex ⟨l,lt,h⟩⟩

/- HOL4: ∀dst dev dcs env. ¬ is_halt (Dstep dst dev dcs)
  ⇒ step_until_halt env (Dstep dst dev dcs) =
    step_until_halt env (dstep env dst dev dcs) -/
theorem step_until_halt_take_step :
    ∀ dst dev dcs env, ¬is_halt (Dstep dst dev dcs) →
      step_until_halt env (Dstep dst dev dcs) = step_until_halt env (dstep env dst dev dcs) := by
  intro dst dev dcs env _
  let e := Dstep dst dev dcs
  let e' := dstep env dst dev dcs
  have eq : (∃ n, is_halt (step_n env n e)) ↔ ∃ n, is_halt (step_n env n e') := by
    constructor
    · rintro ⟨_|n,h⟩
      · contradiction
      · exact ⟨n,h⟩
    · rintro ⟨n,h⟩; exact ⟨n+1,h⟩
  change step_until_halt env e = step_until_halt env e'
  unfold step_until_halt option_some
  by_cases h : ∃ n, is_halt (step_n env n e)
  · rw [dif_pos h, dif_pos (eq.mp h)]
    have a := epsilon_spec h
    have b := epsilon_spec (eq.mp h)
    have g := is_halt_step_n_eq _ (epsilon (fun n => is_halt (step_n env n e')) + 1) env e ⟨a,b⟩
    simp only [g]
    rfl
  · rw [dif_neg h, dif_neg (mt eq.mpr h)]

/- HOL4: cml_itree_unfold_err f seed =
    case f seed of
    | Ret' r => Ret r
    | Div' => Div
    | Vis' (s, ws1, ws2) g =>
        Vis (s, ws1, ws2)
          (λa. case a of
                  INL x => Ret $ FinalFFI (s, ws1, ws2) x
                | INR y =>
                    if LENGTH ws2 = LENGTH y then cml_itree_unfold_err f (g y)
                    else Ret $ FinalFFI (s, ws1, ws2) FFI_failed) -/
theorem cml_itree_unfold_err {S α : Type} [Nonempty S] [Nonempty α]
    (f : S → itree.itree_next (List α) event itree_semantics.result S) (seed : S) :
    itree_semantics.cml_itree_unfold_err f seed =
      match f seed with
      | .Ret' r => itree.Ret r
      | .Div' => itree.Div
      | .Vis' (s,ws1,ws2) g =>
        itree.Vis (s,ws1,ws2) fun a =>
          match a with
          | .inl x => itree.Ret (FinalFFI (s,ws1,ws2) x)
          | .inr y =>
            if LENGTH ws2 = LENGTH y then itree_semantics.cml_itree_unfold_err f (g y)
            else itree.Ret (FinalFFI (s,ws1,ws2) FFI_failed) := by
  have ext (u v : itree.itree (Sum ffi_outcome (List α)) event itree_semantics.result)
      (h : ∀ p, u.obs p = v.obs p) : u = v := by
    cases u; cases v; simp only [itree.itree.mk.injEq]; exact funext h
  apply ext
  intro p
  cases p with
  | nil =>
    conv => lhs; whnf
    rcases f seed with _|_|⟨⟨_,_,_⟩,_⟩ <;> rfl
  | cons a p =>
    conv => lhs; whnf
    rcases f seed with _|_|⟨⟨s,u,w⟩,g⟩ <;> try rfl
    cases a with
    | inl x => cases p <;> simp [itree.Vis,itree.Ret]
    | inr y =>
      by_cases h : w.length = y.length
      · simp [itree.Vis,LENGTH,h]; rfl
      · cases p <;> simp [itree.Vis,itree.Ret,LENGTH,h]

/- HOL4: interp env e =
    case step_until_halt env e of
    | Ret => Ret Termination
    | Err => Ret Error
    | Div => Div
    | Act dst (s,ws1,ws2,n,env',cs) locs p dcs =>
        Vis (s, ws1, ws2)
          (λa. case a of
                | INL x => Ret $ FinalFFI (s, ws1, ws2) x
                | INR y =>
                    if LENGTH ws2 = LENGTH y then
                      interp env $
                        Dstep (dst with refs := LUPDATE (W8array y) n dst.refs)
                          (ExpVal env' (Val $ Conv NONE []) cs locs p) dcs
                    else Ret $ FinalFFI (s, ws1, ws2) FFI_failed) -/
theorem interp (env : sem_env v) (e : dstep_result) :
    itree_semantics.interp env e =
      match step_until_halt env e with
      | .Ret => itree.Ret Termination
      | .Div => itree.Div
      | .Err => itree.Ret Error
      | .Act dst (s,ws1,ws2,n,env',cs) locs p dcs =>
        itree.Vis (s,ws1,ws2) fun a =>
          match a with
          | .inl x => itree.Ret (FinalFFI (s,ws1,ws2) x)
          | .inr y =>
            if LENGTH ws2 = LENGTH y then
              itree_semantics.interp env (Dstep {dst with refs := LUPDATE (W8array y) n dst.refs}
                (ExpVal env' (.Val (Conv none [])) cs locs p) dcs)
            else itree.Ret (FinalFFI (s,ws1,ws2) FFI_failed) := by
  unfold itree_semantics.interp
  rw [cml_itree_unfold_err]
  rcases step_until_halt env e with _ | _ | _ | ⟨_,⟨_,_,_,_,_,_⟩,_,_,_⟩ <;> simp [dreturn, LENGTH]
  congr 1; funext a; cases a <;> simp

/- HOL4: trace_prefix 0 (oracle, ffi_st) (interp env e) = ([], NONE) ∧
  trace_prefix (SUC n) (oracle, ffi_st) (interp env e) =
    case step_until_halt env e of
    | Ret => ([], SOME Termination)
    | Err => ([], SOME Error)
    | Div => ([], NONE)
    | Act dst (s,conf,ws,lnum,env',cs) locs pat dcs =>
        case oracle s ffi_st conf ws of
        | Oracle_return ffi_st' ws' =>
            if LENGTH ws ≠ LENGTH ws' ∧ n = 0 then
              ([], NONE)
            else if LENGTH ws ≠ LENGTH ws' then
              ([], SOME $ FinalFFI (s, conf, ws) FFI_failed)
            else let (io, res) =
              trace_prefix n (oracle, ffi_st')
                (interp env $
                  Dstep (dst with refs := LUPDATE (W8array ws') lnum dst.refs)
                    (ExpVal env' (Val $ Conv NONE []) cs locs pat) dcs)
            in ((IO_event s conf (ZIP (ws,ws')))::io, res)
        | Oracle_final outcome =>
            if n = 0 then ([], NONE) else
            ([], SOME $ FinalFFI (s, conf, ws) outcome) -/
theorem trace_prefix_interp {φ : Type} [Nonempty φ] (oc : oracle φ) (st : φ) (env : sem_env v) (e : dstep_result) (n : Nat) :
    trace_prefix 0 (oc,st) (itree_semantics.interp env e) = ([],none) ∧
    trace_prefix (n+1) (oc,st) (itree_semantics.interp env e) =
      match step_until_halt env e with
      | .Ret => ([],some Termination)
      | .Div => ([],none)
      | .Err => ([],some Error)
      | .Act dst (s,conf,ws,lnum,env',cs) locs pat dcs =>
        match oc s st conf ws with
        | .Oracle_return st' ws' =>
          if LENGTH ws ≠ LENGTH ws' ∧ n = 0 then ([],none)
          else if LENGTH ws ≠ LENGTH ws' then ([],some (FinalFFI (s,conf,ws) FFI_failed))
          else
            let (io,res) := trace_prefix n (oc,st')
              (itree_semantics.interp env (Dstep {dst with refs := LUPDATE (W8array ws') lnum dst.refs}
                (ExpVal env' (.Val (Conv none [])) cs locs pat) dcs))
            (IO_event s conf (ZIP (ws,ws'))::io,res)
        | .Oracle_final outcome => if n = 0 then ([],none) else ([],some (FinalFFI (s,conf,ws) outcome)) := by
  refine ⟨rfl,?_⟩
  rw [interp]
  rcases step_until_halt env e with _|_|_|⟨d,⟨s,c,w,k,x,cs⟩,l,p,t⟩ <;> try rfl
  cases ho : oc s st c w with
  | Oracle_final out =>
    cases n <;> simp [trace_prefix, itree.itree_CASE, itree.Vis, itree.Ret, ho]
  | Oracle_return st' w' =>
    by_cases he : w.length = w'.length
    · simp [trace_prefix, itree.itree_CASE, itree.Vis, ho, LENGTH, he]
    · cases n <;> simp [trace_prefix, itree.itree_CASE, itree.Vis, itree.Ret, ho, LENGTH, he]

end itree_semanticsProps
