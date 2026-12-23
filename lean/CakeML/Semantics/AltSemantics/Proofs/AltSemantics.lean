import CakeML.Semantics.Semantics
import CakeML.Semantics.AltSemantics.BigStep
import CakeML.Semantics.AltSemantics.SmallStep
import CakeML.Semantics.Proofs.SemanticPrimitivesProps
import CakeML.Semantics.AltSemantics.Proofs.BigClock
import CakeML.Semantics.AltSemantics.Proofs.SmallStepProps
import CakeML.Semantics.AltSemantics.Proofs.ItreeSemanticsProps
import CakeML.Semantics.AltSemantics.Proofs.FunBigStepEquiv
import CakeML.Semantics.AltSemantics.Proofs.BigSmallEquiv
import CakeML.Semantics.AltSemantics.Proofs.ItreeSemanticsEquiv

noncomputable section
open Classical
namespace alt_semantics
open HOL 



open semanticPrimitives ast ffi smallStepProps smallStep bigStep itree_semanticsProps itree_semanticsEquiv
open semantics (semantics_determ)
open itree_semantics (Termination FinalFFI Error)

/- HOL4: st.eval_state = NONE ⇒ (
  (semantics_determ st env prog (Terminate outcome io_list) ⇔
    ∃st' res ex env'.
      evaluate_decs F env st prog (st', res) ∧
      st'.ffi.io_events = io_list ∧
      if outcome = Success then
        res = Rval env' ∨ res = Rerr (Rraise ex)
      else ∃f. outcome = FFI_outcome f ∧ res = Rerr (Rabort $ Rffi_error f)) ∧
   (semantics_determ st env prog (Diverge io_trace) ⇔
      (∀k. ∃st'.
        evaluate_decs T env (st with clock := k) prog
          (st',Rerr (Rabort Rtimeout_error))) ∧
      lprefix_lub
        { fromList s.ffi.io_events |
            ∃k r. evaluate_decs T env (st with clock := k) prog (s,r) }
        io_trace) ∧
  (semantics_determ st env prog Fail ⇔
    ∃st'.
      evaluate_decs F env st prog (st', Rerr (Rabort Rtype_error)))
  ) -/
theorem big_step_semantics {φ : Type} (st : state φ) (env : sem_env v) (prog : List dec)
    (outcome : outcome) (io_list : List io_event) (io_trace : llist io_event) :
    st.eval_state = none → (
      (semantics_determ st env prog (Terminate outcome io_list) ↔
        ∃ st' res ex env',
          bigStep.evaluate_decs False env st prog (st', res) ∧
          st'.ffi.io_events = io_list ∧
          if outcome = Success then
            res = Rval env' ∨ res = Rerr (Rraise ex)
          else ∃ f, outcome = FFI_outcome f ∧ res = Rerr (Rabort (Rffi_error f))) ∧
       (semantics_determ st env prog (Diverge io_trace) ↔
          (∀ k, ∃ st',
            bigStep.evaluate_decs True env { st with clock := k } prog
              (st',Rerr (Rabort Rtimeout_error))) ∧
          lprefix_lub
            (fun tr => ∃ s : state φ, HOL.llist.fromList s.ffi.io_events = tr ∧
              ∃ k r, bigStep.evaluate_decs True env { st with clock := k } prog (s,r))
            io_trace) ∧
      (semantics_determ st env prog Fail ↔
        ∃ st',
          bigStep.evaluate_decs False env st prog (st', Rerr (Rabort Rtype_error)))
      ) := by
  intro hs
  have run (k : Nat) (f : ffi_state φ) r :
      semantics.evaluate_prog_with_clock st env k prog = (f,r) ↔
      ∃ u, bigStep.evaluate_decs True env {st with clock := k} prog (u,r) ∧ u.ffi = f := by
    simp only [semantics.evaluate_prog_with_clock,
      ← funBigStepEquiv.functional_evaluate_decs {st with clock := k} env prog _ _ hs]
    cases evaluate.evaluate_decs {st with clock := k} env prog
    simp
    grind
  have doneRun (u : state φ) r (h : bigStep.evaluate_decs False env st prog (u,r)) :
      ∃ k, semantics.evaluate_prog_with_clock st env k prog = (u.ffi,r) := by
    obtain ⟨k,l,he⟩ := bigClock.evaluate_decs_unclocked_to_clocked.2 _ _ _ _ _ h
    exact ⟨k, (run _ _ _).mpr ⟨_, he, rfl⟩⟩
  simp only [semantics_determ]
  refine ⟨⟨?_,?_⟩, ⟨?_,?_⟩, ⟨?_,?_⟩⟩
  · rintro ⟨k,f,r,h,ho,hi,ht⟩
    obtain ⟨u,hu,rfl⟩ := (run _ _ _).mp h
    have he := fun hn => bigClock.evaluate_decs_clocked_to_unclocked.2 _ _ _ _ _ ⟨hu,hn⟩ st.clock
    rcases r with a | (x | (_ | _ | z))
    · exact ⟨_,_,bind_exn_v,a,he (by simp),hi.symm,by simp [ho.2]⟩
    · exact ⟨_,_,x,env,he (by simp),hi.symm,by simp [ho.2]⟩
    · exact (ht rfl).elim
    · exact (ho.1 rfl).elim
    · exact ⟨_,_,bind_exn_v,env,he (by simp),hi.symm,by simp [show outcome = FFI_outcome z from ho]⟩
  · rintro ⟨u,r,x,a,h,hi,ho⟩
    obtain ⟨k,hk⟩ := doneRun u r h
    refine ⟨k,_,_,hk,?_,hi.symm,?_⟩ <;>
      split at ho
    all_goals first | (rcases ho with rfl | rfl) | (obtain ⟨z,hz,rfl⟩ := ho)
    all_goals simp_all
  · rintro ⟨h,l⟩
    refine ⟨fun k => ?_, ?_⟩
    · obtain ⟨f,hf⟩ := h k
      obtain ⟨u,hu,_⟩ := (run _ _ _).mp hf
      exact ⟨_,hu⟩
    · refine Eq.mp (congrArg (fun P => lprefix_lub P io_trace) ?_) l
      symm
      funext tr
      apply propext
      constructor
      · rintro ⟨s,rfl,k,r,he⟩
        exact ⟨k, by simp only [(run k s.ffi r).mpr ⟨_,he,rfl⟩], trivial⟩
      · rintro ⟨k,rfl,_⟩
        obtain ⟨f,r,he⟩ : ∃ f r, semantics.evaluate_prog_with_clock st env k prog = (f,r) :=
          ⟨_,_,rfl⟩
        obtain ⟨u,hu,rfl⟩ := (run _ _ _).mp he
        exact ⟨u,by simp only [he],k,r,hu⟩
  · rintro ⟨h,l⟩
    refine ⟨fun k => ?_, ?_⟩
    · obtain ⟨u,hu⟩ := h k
      exact ⟨_, (run k u.ffi _).mpr ⟨_,hu,rfl⟩⟩
    · refine Eq.mp (congrArg (fun P => lprefix_lub P io_trace) ?_) l
      symm
      funext tr
      apply propext
      constructor
      · rintro ⟨k,rfl,_⟩
        obtain ⟨u,hu⟩ := h k
        exact ⟨u, by simp only [(run k u.ffi _).mpr ⟨_,hu,rfl⟩],k,_,hu⟩
      · rintro ⟨s,rfl,k,r,he⟩
        exact ⟨k, by simp only [(run k s.ffi r).mpr ⟨_,he,rfl⟩], trivial⟩
  · rintro ⟨k,hk⟩
    obtain ⟨u,hu,_⟩ := (run k (semantics.evaluate_prog_with_clock st env k prog).1 (Rerr (Rabort Rtype_error))).mp
      (Prod.ext rfl hk)
    exact ⟨_,bigClock.evaluate_decs_clocked_to_unclocked.2 _ _ _ _ _ ⟨hu,by simp⟩ st.clock⟩
  · rintro ⟨u,h⟩
    obtain ⟨k,hk⟩ := doneRun _ _ h
    exact ⟨k,by rw [hk]⟩

/- HOL4: st.eval_state = NONE ⇒ (
  (semantics_determ st env prog (Terminate outcome io_list) ⇔
    ∃st' res ex env'.
      small_eval_decs env st prog (st', res) ∧
      st'.ffi.io_events = io_list ∧
      if outcome = Success then
        res = Rval env' ∨ res = Rerr (Rraise ex)
      else ∃f. outcome = FFI_outcome f ∧ res = Rerr (Rabort $ Rffi_error f)) ∧
  (semantics_determ st env prog (Diverge io_trace) ⇔
    small_decl_diverges env (st, Decl (Dlocal [] prog), []) ∧
    lprefix_lub
      { fromList (FST s).ffi.io_events |
          (decl_step_reln env)꙳ (st, Decl (Dlocal [] prog), []) s }
      io_trace) ∧
  (semantics_determ st env prog Fail ⇔
    ∃st'.
      small_eval_decs env st prog (st', Rerr (Rabort Rtype_error)))
  ) -/
theorem small_step_semantics {φ : Type} (st : state φ) (env : sem_env v) (prog : List dec)
    (outcome : outcome) (io_list : List io_event) (io_trace : llist io_event) :
    st.eval_state = none → (
      (semantics_determ st env prog (Terminate outcome io_list) ↔
        ∃ st' res ex env',
          small_eval_decs env st prog (st', res) ∧
          st'.ffi.io_events = io_list ∧
          if outcome = Success then
            res = Rval env' ∨ res = Rerr (Rraise ex)
          else ∃ f, outcome = FFI_outcome f ∧ res = Rerr (Rabort (Rffi_error f))) ∧
      (semantics_determ st env prog (Diverge io_trace) ↔
        small_decl_diverges env (st, Decl (Dlocal [] prog), []) ∧
        lprefix_lub
          (fun tr => ∃ (s : small_decl_state φ), HOL.llist.fromList s.1.ffi.io_events = tr ∧
              RTC (decl_step_reln env) (st, Decl (Dlocal [] prog), []) s)
          io_trace) ∧
      (semantics_determ st env prog Fail ↔
        ∃ st',
          small_eval_decs env st prog (st', Rerr (Rabort Rtype_error)))
      ) := by
  intro hs
  obtain ⟨a,b,c⟩ := big_step_semantics st env prog outcome io_list io_trace hs
  simp only [bigSmallEquiv.small_big_decs_equiv prog env st (), ← bigSmallEquiv.decs_diverges_big_clocked] at a b c
  refine ⟨a, ?_, c⟩
  rw [b, ← bigSmallEquiv.small_big_decs_equiv_diverge]
  by_cases h : decs_diverges env st prog
  · have he := bigSmallEquiv.lprefix_lub_big_small st env prog ⟨hs,h⟩
    simp only [h, true_and]
    simpa only [eq_comm] using congrFun he io_trace |>.to_iff
  · simp [h]

/- HOL4: st.eval_state = NONE ⇒ (
  (semantics_determ st env prog (Terminate outcome io_list) ⇔
    ∃n io res.
      trace_prefix n (itree_ffi st) (itree_of st env prog) = (io, SOME res) ∧
      io_list = st.ffi.io_events ++ io ∧
      if outcome = Success then res = Termination
      else ∃s conf ws f.
              outcome = FFI_outcome (Final_event s conf ws f) ∧
              res = FinalFFI (s,conf,ws) f) ∧
  (semantics_determ st env prog (Diverge io_trace) ⇔
    (∀n. ∃io. trace_prefix n (itree_ffi st) (itree_of st env prog) = (io, NONE)) ∧
    lprefix_lub
      { fromList (st.ffi.io_events ++ io) | io |
        ∃n res. trace_prefix n (itree_ffi st) (itree_of st env prog) = (io,res) }
      io_trace) ∧
  (semantics_determ st env prog Fail ⇔
    ∃n io. trace_prefix n (itree_ffi st) (itree_of st env prog) = (io, SOME Error))
  ) -/
theorem itree_semantics {φ : Type} (st : state φ) (env : sem_env v) (prog : List dec)
    (outcome : outcome) (io_list : List io_event) (io_trace : llist io_event) :
    st.eval_state = none → (
      (semantics_determ st env prog (Terminate outcome io_list) ↔
        ∃ n io res,
          trace_prefix n (itree_ffi st) (itree_of st env prog) = (io, some res) ∧
          io_list = st.ffi.io_events ++ io ∧
          if outcome = Success then res = Termination
          else ∃ s conf ws f,
                  outcome = FFI_outcome (Final_event s conf ws f) ∧
                  res = FinalFFI (s,conf,ws) f) ∧
      (semantics_determ st env prog (Diverge io_trace) ↔
        (∀ n, ∃ io, trace_prefix n (itree_ffi st) (itree_of st env prog) = (io, none)) ∧
        lprefix_lub
          (fun tr => ∃ io, HOL.llist.fromList (st.ffi.io_events ++ io) = tr ∧
              ∃ n res, trace_prefix n (itree_ffi st) (itree_of st env prog) = (io,res))
          io_trace) ∧
      (semantics_determ st env prog Fail ↔
        ∃ n io, trace_prefix n (itree_ffi st) (itree_of st env prog) = (io, some Error))
      ) := by
  intro hs
  obtain ⟨ht,hd,hf⟩ := small_step_semantics st env prog outcome io_list io_trace hs
  rw [ht,hd,hf]
  refine ⟨?_,?_,?_⟩
  · constructor
    · rintro ⟨t,r,v,e,h,he,hres⟩
      split at hres
      · rename_i ho
        have h' : small_eval_decs env st prog (t,Rval e) ∨ small_eval_decs env st prog (t,Rerr (Rraise v)) := by
          rcases hres with rfl|rfl
          · exact .inl h
          · exact .inr h
        obtain ⟨n,io,hp,hi⟩ := small_eval_decs_trace_prefix_termination _ _ _ _ _ _ h'
        exact ⟨n,io,_,hp,he.symm.trans hi,by simp [ho]⟩
      · rename_i ho
        obtain ⟨⟨s,w,z,o⟩,ha,rfl⟩ := hres
        obtain ⟨n,io,hp,hi⟩ := small_eval_decs_trace_prefix_ffi_error _ _ _ _ _ _ _ _ h
        exact ⟨n,io,_,hp,he.symm.trans hi,by simp [ha]⟩
    · rintro ⟨n,io,r,h,hi,hr⟩
      split at hr
      · rename_i ho
        subst r
        obtain ⟨t,e,v,he,hf'⟩ := trace_prefix_small_eval_decs_termination _ _ _ _ _ h
        rcases he with he|he
        · exact ⟨t,_,v,e,he,hf'.trans hi.symm,by simp [ho]⟩
        · exact ⟨t,_,v,e,he,hf'.trans hi.symm,by simp [ho]⟩
      · obtain ⟨s,w,z,o,ha,rfl⟩ := hr
        obtain ⟨t,he,hf'⟩ := trace_prefix_small_eval_decs_ffi_error _ _ _ _ _ _ _ _ _ h
        exact ⟨t,_,bind_exn_v,empty_dec_env,he,hf'.trans hi.symm,by simp [ha]⟩
  · have init : dstate_rel (dstate_of st) st ∧
        deval_rel (itree_semantics.Decl (Dlocal [] prog)) (Decl (Dlocal [] prog)) :=
      ⟨(dstate_rel_dstate_of _ _).mpr rfl,.decl⟩
    have equiv : small_decl_diverges env (st,Decl (Dlocal [] prog),[]) ↔
        ∀ n, ∃ io, trace_prefix n (itree_ffi st) (itree_of st env prog) = (io,none) := by
      constructor
      · intro div n
        obtain ⟨b,hp,_,hr⟩ := Aux.M8PartB.obs_reach env _ _ [] st _ init n
        obtain ⟨c,hc⟩ := div b hp
        unfold decl_step_reln at hc
        rw [hc] at hr
        change ∃ io, Aux.M8PartB.obs env st.ffi
          (itree_semantics.Dstep (dstate_of st) (itree_semantics.Decl (Dlocal [] prog)) []) n = (io,none)
        generalize Aux.M8PartB.obs _ _ _ _ = a at hr ⊢
        obtain ⟨io,_|r⟩ := a
        · exact ⟨io,rfl⟩
        · cases r <;> simp [Aux.M8PartB.outcomeAt] at hr
      · intro all b hp
        have go (a b : small_decl_state φ) (p : RTC (decl_step_reln env) a b) :
            ∀ d x, dstate_rel d a.1 ∧ deval_rel x a.2.1 →
              (∃ c, decl_step_reln env b c) ∨
              ∃ r, Aux.M8PartB.outcomeAt (some r) (decl_step env b) := by
          induction p with
          | refl a =>
            intro d x h
            obtain ⟨s,v,c⟩ := a
            rcases Aux.M8PartB.trace_view env d x c s v h with
              ⟨_,_,_,_,_,_,he,_⟩ | ⟨_,_,_,_,_,_,he,_⟩ | ⟨r,_,_,hr,_⟩
            · exact .inl ⟨_,he⟩
            · exact .inl ⟨_,he⟩
            · exact .inr ⟨r,(hr r).mpr rfl⟩
          | step a b c he _ ih =>
            intro d x h
            obtain ⟨s,v,ds⟩ := a
            unfold decl_step_reln at he
            rcases Aux.M8PartB.trace_view env d x ds s v h with
              ⟨_,_,_,_,_,_,hb,_,hr,_⟩ | ⟨_,_,_,_,_,_,hb,_,hr,_⟩ | ⟨_,_,_,_,ne⟩
            · cases decl_step_result.Dstep.inj (he.symm.trans hb); exact ih _ _ hr
            · cases decl_step_result.Dstep.inj (he.symm.trans hb); exact ih _ _ hr
            · exact (ne _ he).elim
        rcases go _ _ hp _ _ init with he|⟨r,hr⟩
        · exact he
        obtain ⟨n,io,hn,_⟩ := Aux.M8PartB.reach_obs env _ _ hp _ hr _ _ init
        obtain ⟨io',hn'⟩ := all n
        cases hn.symm.trans hn'
    rw [equiv]
    apply and_congr_right
    intro all
    apply Iff.of_eq
    apply congrArg (fun S => lprefix_lub S io_trace)
    funext tr
    apply propext
    constructor
    · rintro ⟨⟨s,y,c⟩,rfl,hp⟩
      obtain ⟨n,io,h,he⟩ := decl_step_trace_prefix_io_events _ _ _ _ _ _ hp
      exact ⟨io,congrArg _ he.symm,n,_,h⟩
    · rintro ⟨io,rfl,n,r,h⟩
      obtain ⟨io',hn⟩ := all n
      cases h.symm.trans hn
      obtain ⟨t,y,c,hp,he⟩ := trace_prefix_decl_step_io_events _ _ _ _ _ hn
      exact ⟨_,congrArg _ he,hp⟩
  · constructor
    · rintro ⟨t,h⟩
      obtain ⟨n,io,hn,_⟩ := small_eval_decs_trace_prefix_type_error _ _ _ _ h
      exact ⟨n,io,hn⟩
    · rintro ⟨n,io,h⟩
      exact trace_prefix_small_eval_decs_type_error _ _ _ _ _ h

end alt_semantics
