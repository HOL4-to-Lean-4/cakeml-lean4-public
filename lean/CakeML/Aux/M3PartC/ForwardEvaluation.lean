import CakeML.Aux.M3PartC.ExpressionPaths
import CakeML.Semantics.AltSemantics.Proofs.BigStepProps

namespace Aux.M3PartC
open HOL ast semanticPrimitives smallStep smallStepProps bigStep Classical

def simulation_store {φ : Type} (st : state φ) : small_store φ := (st.refs,st.ffi,st.ptr_eq_oracle)

def simulation_result {φ α : Type} (r : state φ × α) := (simulation_store r.1,r.2)

theorem value_step_finishes {φ : Type} {q : small_state φ} {en s x}
    (h : e_step_reln q (en,s,smallStep.Val x,[])) : finishes q (s,Rval x) :=
  ⟨en,.step _ _ _ h (.refl _)⟩

theorem exception_step_finishes {φ : Type} {q : small_state φ} {en s x}
    (h : e_step_reln q (en,s,Exn x,[])) : finishes q (s,Rerr (Rraise x)) :=
  ⟨en,.step _ _ _ h (.refl _)⟩

theorem frame_value {φ : Type} {q : small_state φ} {en s e f sm x r}
    (push : e_step_reln q (en,s,smallStep.Exp e,[f]))
    (h : finishes (en,s,smallStep.Exp e,[]) (sm,Rval x))
    (k : ∀ ef, finishes (ef,sm,smallStep.Val x,[f]) r) : finishes q r := by
  obtain ⟨ef,path⟩ := h
  exact finishes_step push (finishes_prefix (e_step_add_ctxt _ _ _ [] _ _ _ [] [f] path) (k ef))

theorem frame_error {φ : Type} {q : small_state φ} {en s e f sm err}
    (push : e_step_reln q (en,s,smallStep.Exp e,[f]))
    (h : finishes (en,s,smallStep.Exp e,[]) (sm,Rerr err))
    (hf : ∀ ps en', f ≠ (Chandle () ps,en')) : finishes q (sm,Rerr err) := by
  apply finishes_step push
  apply finishes_exp.2
  exact small_eval_err_add_ctxt_226 _ _ _ [] _ [f] _ (by simpa [EVERY] using hf) (finishes_exp.1 h)

theorem frame_abort {φ : Type} {q : small_state φ} {en s e f sm a}
    (push : e_step_reln q (en,s,smallStep.Exp e,[f]))
    (h : finishes (en,s,smallStep.Exp e,[]) (sm,Rerr (Rabort a))) : finishes q (sm,Rerr (Rabort a)) := by
  obtain ⟨ef,ev,cs,path,stop⟩ := h
  exact finishes_step push ⟨_,_,_,e_step_add_ctxt _ _ _ [] _ _ _ _ [f] path,
    e_single_error_add_ctxt_optimise _ _ _ _ _ [f] stop⟩

theorem thunk_location {xs : List v} {rs mode f} (ht : dest_thunk xs rs = IsThunk mode f) :
    ∃ n, xs = [Loc False n] := by
  cases xs with
  | nil => cases ht
  | cons x xs =>
    cases x <;> cases xs <;> try cases ht
    rename_i b n
    have hn : ¬ b := by
      intro hb
      simp only [dest_thunk] at ht
      split at ht <;> simp_all
    exact ⟨n,by rw [propext (iff_false_intro hn)]⟩

theorem bad_force_action {φ : Type} {xs en s c} (h : dest_thunk xs (s : small_store φ).1 = BadRef ∨
    dest_thunk xs s.1 = NotThunk) : application (ThunkOp ForceThunk) en s xs c = Eabort Rtype_error := by
  rcases h with h | h <;> cases xs with
  | nil => rfl
  | cons x xs => cases x <;> cases xs <;> simp [application,h]

theorem ptr_arity_action {φ : Type} {xs en s c} (h : (xs : List v).length ≠ 2) :
    application (φ := φ) PtrEq en s xs c = Eabort Rtype_error := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    cases xs with
    | nil => rfl
    | cons y ys => cases ys <;> first | rfl | exact (h rfl).elim

theorem bad_update_action {φ : Type} {n en ef} {s : small_store φ} {x} (h : update_thunk [Loc False n] s.1 [x] = none) :
    e_step (ef,s,smallStep.Val x,[(Cforce n,en)]) = Eabort Rtype_error := by
  simp only [update_thunk,if_false] at h
  cases hd : dest_thunk [x] s.1 <;> simp_all [e_step,smallStep.«continue»]

theorem good_update_action {φ : Type} {n en ef} {s : small_store φ} {x rs} (h : update_thunk [Loc False n] s.1 [x] = some rs) :
    e_step_reln (ef,s,smallStep.Val x,[(Cforce n,en)]) (en,(rs,s.2),smallStep.Val x,[]) := by
  simp only [update_thunk,if_false] at h
  cases hd : dest_thunk [x] s.1 <;> simp_all [e_step_reln,e_step,smallStep.«continue»,smallStep.«return»]

theorem checked_match_finishes {φ : Type} {en s x ps err r} (ef)
    (h : small_eval_match (φ := φ) en s x ps err r)
    (hc : can_pmatch_all en.c s.1 (ps.map Prod.fst) x) :
    finishes (ef,s,smallStep.Val x,[(Cmat_check () ps err,en)]) r := by
  apply finishes_step (q' := (en,s,smallStep.Val x,[(Cmat () ps err,en)]))
  · simp [e_step_reln,e_step,smallStep.«continue»,hc]
  exact small_eval_match_thm _ _ _ _ _ _ h en

theorem handle_exception {φ : Type} {en e ps s sm x r}
    (h : finishes (φ := φ) (en,s,smallStep.Exp e,[]) (sm,Rerr (Rraise x)))
    (k : ∀ ef, finishes (ef,sm,smallStep.Val x,[(Cmat_check () ps x,en)]) r) :
    finishes (en,s,smallStep.Exp (Handle e ps),[]) r := by
  obtain ⟨ef,path⟩ := h
  apply finishes_step (q' := (en,s,smallStep.Exp e,[(Chandle () ps,en)])) (by rfl)
  apply finishes_prefix (e_step_add_ctxt _ _ _ [] _ _ _ [] [(Chandle () ps,en)] path)
  exact finishes_step (by rfl) (k ef)

theorem finish_application {φ : Type} {en es s sm vs op r}
    (h : small_eval_list (φ := φ) en s es.reverse (sm,Rval vs))
    (k : ∀ ef ev cs, e_step (ef,sm,ev,cs) = application op en sm vs.reverse [] → finishes (ef,sm,ev,cs) r) :
    finishes (en,s,smallStep.Exp (App op es),[]) r := by
  obtain ⟨ef,ev,cs,p,act⟩ := app_ready op h
  exact finishes_prefix p (k _ _ _ act)

set_option maxHeartbeats 3000000 in
theorem expression_simulation {φ : Type} :
    (∀ en s e r, bigStep.evaluate (φ := φ) False en s e r → finishes (en,simulation_store s,smallStep.Exp e,[]) (simulation_result r)) ∧
    (∀ en s es r, bigStep.evaluate_list (φ := φ) False en s es r → small_eval_list en (simulation_store s) es (simulation_result r)) ∧
    (∀ en s v ps err r, bigStep.evaluate_match (φ := φ) False en s v ps err r → small_eval_match en (simulation_store s) v ps err (simulation_result r)) := by
  refine ⟨?_,?_,?_⟩
  all_goals first
    | apply bigStep.evaluate.rec
        (motive_1 := fun en s e r _ => finishes (en,simulation_store s,smallStep.Exp e,[]) (simulation_result r))
        (motive_2 := fun en s es r _ => small_eval_list en (simulation_store s) es (simulation_result r))
        (motive_3 := fun en s v ps err r _ => small_eval_match en (simulation_store s) v ps err (simulation_result r))
    | apply bigStep.evaluate_list.rec
        (motive_1 := fun en s e r _ => finishes (en,simulation_store s,smallStep.Exp e,[]) (simulation_result r))
        (motive_2 := fun en s es r _ => small_eval_list en (simulation_store s) es (simulation_result r))
        (motive_3 := fun en s v ps err r _ => small_eval_match en (simulation_store s) v ps err (simulation_result r))
    | apply bigStep.evaluate_match.rec
        (motive_1 := fun en s e r _ => finishes (en,simulation_store s,smallStep.Exp e,[]) (simulation_result r))
        (motive_2 := fun en s es r _ => small_eval_list en (simulation_store s) es (simulation_result r))
        (motive_3 := fun en s v ps err r _ => small_eval_match en (simulation_store s) v ps err (simulation_result r))
  all_goals intros
  all_goals try contradiction
  all_goals try exact small_eval_list.nil
  all_goals try exact small_eval_match.nil
  case refine_1.cons | refine_2.cons | refine_3.cons | refine_1.tailError | refine_2.tailError | refine_3.tailError =>
    rename_i ih it
    first | exact .cons (finishes_exp.1 ih) it | exact .tailError (finishes_exp.1 ih) it
  case refine_1.headError | refine_2.headError | refine_3.headError =>
    rename_i ih
    exact .headError (finishes_exp.1 ih)
  case refine_1.matched | refine_2.matched | refine_3.matched =>
    rename_i hd hp _ ih
    exact .matched hd hp (finishes_exp.1 ih)
  case refine_1.noMatch | refine_2.noMatch | refine_3.noMatch =>
    rename_i hd hp _ ih
    exact .noMatch hd hp ih
  case refine_1.duplicate | refine_2.duplicate | refine_3.duplicate | refine_1.matchError | refine_2.matchError | refine_3.matchError =>
    first | exact .duplicate ‹_› | exact .matchError ‹_›
  case refine_1.raiseErr | refine_2.raiseErr | refine_3.raiseErr | refine_1.logErr | refine_2.logErr | refine_3.logErr | refine_1.ifErr | refine_2.ifErr | refine_3.ifErr | refine_1.matErr | refine_2.matErr | refine_3.matErr | refine_1.letErr | refine_2.letErr | refine_3.letErr | refine_1.assertErr | refine_2.assertErr | refine_3.assertErr =>
    rename_i ih
    refine frame_error (by rfl) ih ?_
    intros; simp
  case refine_1.handleAbort | refine_2.handleAbort | refine_3.handleAbort =>
    rename_i ih
    exact frame_abort (by rfl) ih
  case refine_1.conVal | refine_2.conVal | refine_3.conVal =>
    rename_i hc build _ ih
    exact constructor_operands hc build ih
  case refine_1.conErr | refine_2.conErr | refine_3.conErr =>
    rename_i hc _ ih
    exact (completed_operands_error ih).2 _ hc
  case refine_1.appArgErr | refine_2.appArgErr | refine_3.appArgErr =>
    rename_i ih
    exact (completed_operands_error ih).1 _
  case refine_1.letrec | refine_2.letrec | refine_3.letrec | refine_1.opened | refine_2.opened | refine_3.opened =>
    rename_i h _ ih
    apply finishes_step _ ih
    simp_all only [e_step_reln,e_step,MAP,if_true]
  case refine_1.conBad | refine_2.conBad | refine_3.conBad | refine_1.varMissing | refine_2.varMissing | refine_3.varMissing | refine_1.letrecBad | refine_2.letrecBad | refine_3.letrecBad | refine_1.openBad | refine_2.openBad | refine_3.openBad =>
    rename_i h
    apply finishes_abort
    simp_all [e_step,MAP,LENGTH]
  case refine_1.lit | refine_2.lit | refine_3.lit | refine_1.fn | refine_2.fn | refine_3.fn =>
    exact value_step_finishes (by rfl)
  case refine_1.varFound | refine_2.varFound | refine_3.varFound =>
    rename_i en n x s h
    apply value_step_finishes (en := en)
    simpa [e_step_reln,e_step,h,smallStep.«return»]
  case refine_1.raiseVal | refine_2.raiseVal | refine_3.raiseVal | refine_1.handleVal | refine_2.handleVal | refine_3.handleVal | refine_1.logVal | refine_2.logVal | refine_3.logVal | refine_1.assertVal | refine_2.assertVal | refine_3.assertVal =>
    rename_i ih
    refine frame_value (by rfl) ih ?_
    · intro ef
      first | apply value_step_finishes | apply exception_step_finishes
      simp_all [e_step_reln,e_step,smallStep.«continue»,smallStep.«return»] <;> rfl
  case refine_1.logBad | refine_2.logBad | refine_3.logBad | refine_1.ifBad | refine_2.ifBad | refine_3.ifBad | refine_1.matBad | refine_2.matBad | refine_3.matBad | refine_1.assertBad | refine_2.assertBad | refine_3.assertBad =>
    rename_i ih
    refine frame_value (by rfl) ih ?_
    · intro ef
      apply finishes_abort
      simp_all [e_step,smallStep.«continue»,simulation_store,MAP]
  case refine_1.logExp | refine_2.logExp | refine_3.logExp | refine_1.ifVal | refine_2.ifVal | refine_3.ifVal | refine_1.letVal | refine_2.letVal | refine_3.letVal =>
    rename_i ih it
    refine frame_value (by rfl) ih ?_
    · intro ef
      apply finishes_step _ it
      simp_all [e_step_reln,e_step,smallStep.«continue»]
  case refine_1.matVal | refine_2.matVal | refine_3.matVal =>
    rename_i ih it
    refine frame_value (by rfl) ih ?_
    · intro ef
      exact checked_match_finishes ef it (by assumption)
  case refine_1.tannot | refine_2.tannot | refine_3.tannot | refine_1.lannot | refine_2.lannot | refine_3.lannot =>
    rename_i bv _ ih
    rcases bv with ⟨sm,x | err⟩
    · refine frame_value (by rfl) ih ?_
      · intro ef; exact value_step_finishes (by rfl)
    · refine frame_error (by rfl) ih ?_
      · intros; simp
  case refine_1.handleRaise | refine_2.handleRaise | refine_3.handleRaise | refine_1.handleBadMatch | refine_2.handleBadMatch | refine_3.handleBadMatch =>
    apply handle_exception (by assumption)
    intro ef
    first
    | exact checked_match_finishes _ (by assumption) (by assumption)
    | apply finishes_abort
      simp_all [e_step,smallStep.«continue»,simulation_store,MAP]
  all_goals
    refine finish_application (by assumption) ?_
    intro ef ev cs act
  case refine_1.appCall | refine_2.appCall | refine_3.appCall =>
    rename_i _ it
    apply finishes_step _ (by simpa only [if_false] using it)
    simp_all [e_step_reln,application,REVERSE]
  case refine_1.appBadCall | refine_2.appBadCall | refine_3.appBadCall | refine_1.appFailure | refine_2.appFailure | refine_3.appFailure | refine_1.ptrEqBad | refine_2.ptrEqBad | refine_3.ptrEqBad =>
    apply finishes_abort
    simp_all [application_thm,REVERSE,simulation_store]
  case refine_1.ptrEq | refine_2.ptrEq | refine_3.ptrEq =>
    rename_i en op es vs v1 v2 b s1 s2 hl hop hv hd ih
    apply value_step_finishes (en := en)
    rw [e_step_reln,act,hop]
    simp only [REVERSE] at hv
    rw [hv]
    simp [application,hd,smallStep.«return»,simulation_store,simulation_result]
  case refine_1.appPrimitive | refine_2.appPrimitive | refine_3.appPrimitive =>
    rename_i en op es vs res s1 s2 rs ff hl ha h1 h2 h3 h4 ih
    simp only [application_thm,h1,h2,h3,if_false,simulation_store,ha] at act
    rcases res with x | (x | a)
    · exact value_step_finishes (en := en) act
    · exact exception_step_finishes (en := en) act
    · have eq := semanticPrimitivesProps.do_app_type_error _ _ _ _ _ ha
      cases eq
      exact finishes_abort act
  case refine_1.ptrEqArity | refine_2.ptrEqArity | refine_3.ptrEqArity =>
    rename_i hl hop len ih
    rw [hop] at act
    exact finishes_abort (act.trans (ptr_arity_action (by simpa [LENGTH] using len)))
  case refine_1.forceBadRef | refine_2.forceBadRef | refine_3.forceBadRef | refine_1.forceNotThunk | refine_2.forceNotThunk | refine_3.forceNotThunk =>
    rename_i hl hop ht ih
    rw [hop] at act
    apply finishes_abort (act.trans (bad_force_action ?_))
    first | exact .inl ht | exact .inr ht
  case refine_1.forceEvaluated | refine_2.forceEvaluated | refine_3.forceEvaluated =>
    rename_i en op es vs x s1 s2 hl hop ht ih
    obtain ⟨n,hn⟩ := thunk_location ht
    simp only [REVERSE] at hn ht
    rw [hn] at ht
    rw [hop,hn] at act
    apply value_step_finishes (en := en)
    simpa only [e_step_reln,application,simulation_store,ht] using act
  case refine_1.forceBadFunction | refine_2.forceBadFunction | refine_3.forceBadFunction =>
    rename_i en op es vs s1 s2 f hl hop ht call ih
    obtain ⟨n,hn⟩ := thunk_location ht
    simp only [REVERSE] at hn ht
    rw [hn] at ht
    rw [hop,hn] at act
    simp only [application,simulation_store,ht] at act
    apply finishes_step act
    apply finishes_abort
    simp [e_step,smallStep.«continue»,application,call]
  case refine_1.forceErr | refine_2.forceErr | refine_3.forceErr | refine_1.forceBadUpdate | refine_2.forceBadUpdate | refine_3.forceBadUpdate | refine_1.forceValue | refine_2.forceValue | refine_3.forceValue =>
    first
    | (rename_i hl hop ht call clk hb upd ih it; have _ := thunk_location ht)
    | rename_i hl hop ht call clk hb ih it
    obtain ⟨n,hn⟩ := thunk_location ht
    simp only [REVERSE] at hn ht
    rw [hn] at ht
    rw [hop,hn] at act
    simp only [application,simulation_store,ht] at act
    apply finishes_step act
    simp only [if_false] at it
    first
    | refine frame_error (by simp only [e_step_reln,e_step,smallStep.«continue»,application,call]; rfl) it ?_; intros; simp
    | refine frame_value (by simp only [e_step_reln,e_step,smallStep.«continue»,application,call]; rfl) it ?_
      intro en'
      simp only [REVERSE] at upd
      rw [hn] at upd
      first | exact finishes_abort (bad_update_action upd) | exact value_step_finishes (good_update_action upd)

end Aux.M3PartC
