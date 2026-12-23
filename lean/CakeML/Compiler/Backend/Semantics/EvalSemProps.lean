import CakeML.Semantics.Proofs.EvaluateProps
import CakeML.Semantics.SemanticPrimitives
import CakeML.Compiler.Backend.Semantics.EvalSem
import CakeML.Aux.M8PartC.Trace
import CakeML.Aux.M8PartC.Bounds
import CakeML.Aux.M8PartC.Clock
import CakeML.Aux.M8PartC.NoEval

noncomputable section
open Classical
namespace evalSemProps



open HOL ast «namespace» ffi evalSem
open semanticPrimitives hiding state do_eval_init do_eval declare_env reset_env_generation

/- HOL4: !xs. concrete_v_list xs = EVERY concrete_v xs -/
theorem concrete_v_list :
    ∀ xs, concrete_v_list xs = EVERY concrete_v xs := by
  intro xs
  induction xs <;> simp_all [evalSem.concrete_v_list, EVERY]

/- HOL4: (concrete_v (Litv l) = T) /\
  (concrete_v (Loc b n) = T) /\
  (concrete_v (Conv stmp xs) = EVERY concrete_v xs) /\
  (concrete_v (Vectorv xs) = EVERY concrete_v xs) /\
  (concrete_v (Env id e) = F) /\
  (concrete_v (Closure e2 nm x) = F) /\
  (concrete_v (Recclosure e3 funs nm2) = F) -/
theorem concrete_v_simps :
    ∀ l b n stmp xs id e e2 nm x e3 funs nm2,
    (concrete_v (Litv l) = True) ∧
      (concrete_v (Loc b n) = True) ∧
      (concrete_v (Conv stmp xs) = EVERY concrete_v xs) ∧
      (concrete_v (Vectorv xs) = EVERY concrete_v xs) ∧
      (concrete_v (Env id e) = False) ∧
      (concrete_v (Closure e2 nm x) = False) ∧
      (concrete_v (Recclosure e3 funs nm2) = False) := by
  intros
  simp [concrete_v, concrete_v_list]

/- HOL4: compiler_agrees compiler (id,previous,decs) (compiler_value,bytes,words) ⇒
  concrete_v previous ∧ concrete_v compiler_value -/
theorem compiler_agrees_concrete :
    ∀ compiler id previous decs compiler_value bytes words,
    compiler_agrees compiler (id,previous,decs) (compiler_value,bytes,words) →
      concrete_v previous ∧ concrete_v compiler_value := by
  intros
  unfold compiler_agrees at *
  grind

/- HOL4: (∀(s:'ffi state) env es s' r.
     evaluate s env es = (s',r) ∧ r ≠ Rerr (Rabort Rtimeout_error) ⇒
     evaluate (s with clock := s.clock + extra) env es =
       (s' with clock := s'.clock + extra,r)) ∧
  (∀(s:'ffi state) env v pes err_v s' r.
     evaluate_match s env v pes err_v = (s',r) ∧
     r ≠ Rerr (Rabort Rtimeout_error) ⇒
     evaluate_match (s with clock := s.clock + extra) env v pes err_v =
       (s' with clock := s'.clock + extra,r)) ∧
  (∀(s:'ffi state) env ds s' r.
     evaluate_decs s env ds = (s',r) ∧ r ≠ Rerr (Rabort Rtimeout_error) ⇒
     evaluate_decs (s with clock := s.clock + extra) env ds =
       (s' with clock := s'.clock + extra,r)) -/
theorem evaluate_add_to_clock_all {φ : Type} :
    ∀ extra,
    (∀ (s : evalSem.state φ) env es s' r,
         evaluate s env es = (s',r) ∧ r ≠ Rerr (Rabort Rtimeout_error) →
         evaluate ({ s with clock := s.clock + extra }) env es =
           ({ s' with clock := s'.clock + extra },r)) ∧
      (∀ (s : evalSem.state φ) env v pes err_v s' r,
         evaluate_match s env v pes err_v = (s',r) ∧
         r ≠ Rerr (Rabort Rtimeout_error) →
         evaluate_match ({ s with clock := s.clock + extra }) env v pes err_v =
           ({ s' with clock := s'.clock + extra },r)) ∧
      (∀ (s : evalSem.state φ) env ds s' r,
         evaluate_decs s env ds = (s',r) ∧ r ≠ Rerr (Rabort Rtimeout_error) →
         evaluate_decs ({ s with clock := s.clock + extra }) env ds =
           ({ s' with clock := s'.clock + extra },r)) := by
  intro n
  refine ⟨?_,?_,?_⟩
  · rintro s env es t r ⟨h,hr⟩
    have H := (Aux.M8PartC.moreClock n).1 s env es
    rw [h] at H; exact H.2 hr
  · rintro s env x pes err t r ⟨h,hr⟩
    have H := (Aux.M8PartC.moreClock n).2.1 s env x pes err
    rw [h] at H; exact H.2 hr
  · rintro s env ds t r ⟨h,hr⟩
    have H := (Aux.M8PartC.moreClock n).2.2 s env ds
    rw [h] at H; exact H.2 hr

/- HOL4: (∀(s:'ffi state) env es s' r.
     evaluate s env es = (s',r) ⇒ s.ffi.io_events ≼ s'.ffi.io_events) ∧
  (∀(s:'ffi state) env v pes err_v s' r.
     evaluate_match s env v pes err_v = (s',r) ⇒
     s.ffi.io_events ≼ s'.ffi.io_events) ∧
  (∀(s:'ffi state) env ds s' r.
     evaluate_decs s env ds = (s',r) ⇒ s.ffi.io_events ≼ s'.ffi.io_events) -/
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
theorem evaluate_io_events_prefix {φ : Type} :
    (∀ (s : evalSem.state φ) env es s' r,
         evaluate s env es = (s',r) → isPREFIX s.ffi.io_events s'.ffi.io_events) ∧
      (∀ (s : evalSem.state φ) env v pes err_v s' r,
         evaluate_match s env v pes err_v = (s',r) →
         isPREFIX s.ffi.io_events s'.ffi.io_events) ∧
      (∀ (s : evalSem.state φ) env ds s' r,
         evaluate_decs s env ds = (s',r) → isPREFIX s.ffi.io_events s'.ffi.io_events) := by
  let R := @evaluateProps.io_events_mono φ
  have refl : ∀ f, R f f := evaluateProps.io_events_mono_refl
  have tr {a b c : ffi_state φ} (h : R a b) (g : R b c) : R a c :=
    evaluateProps.io_events_mono_trans _ _ _ ⟨h,g⟩
  have clip {α : Type} {s t : state φ} {x : state φ × α} {r : α}
      (h : fix_clock s x = (t,r)) : x.1.ffi = t.ffi := by cases x; cases h; rfl
  have main (n : Nat × Nat) :
      (∀ (s : state φ) env es, (s.clock, sizeOf es) = n → R s.ffi (evaluate s env es).1.ffi) ∧
      (∀ (s : state φ) env x ps err, (s.clock, sizeOf ps) = n → R s.ffi (evaluate_match s env x ps err).1.ffi) ∧
      (∀ (s : state φ) env ds, (s.clock, sizeOf ds) = n → R s.ffi (evaluate_decs s env ds).1.ffi) := by
    induction n using WellFounded.induction (inferInstanceAs (WellFoundedRelation (Nat × Nat))).wf with
    | h n ih =>
      have eIH (s : state φ) env es (h : Prod.Lex (· < ·) (· < ·) (s.clock, sizeOf es) n) :=
        (ih _ h).1 s env es rfl
      have mIH (s : state φ) env x pes err (h : Prod.Lex (· < ·) (· < ·) (s.clock, sizeOf pes) n) :=
        (ih _ h).2.1 s env x pes err rfl
      have dIH (s : state φ) env ds (h : Prod.Lex (· < ·) (· < ·) (s.clock, sizeOf ds) n) :=
        (ih _ h).2.2 s env ds rfl
      clear ih
      refine ⟨?_,?_,?_⟩
      · rintro s env (_ | ⟨a, _ | ⟨b,bs⟩⟩) rfl
        · rw [evaluate]; exact refl _
        · cases a <;> rw [evaluate]
          case App o es =>
            have hb := eIH s env (REVERSE es) (Prod.Lex.right _ (by simp [REVERSE, _root_.Aux.sizeOf_reverse]; omega))
            split
            · rename_i t vs h
              have ht := evalSem.Aux.fix_clock_le h
              rw [clip h] at hb
              have call (env' : sem_env v) e (hn : t.clock ≠ 0) :=
                tr hb (eIH (dec_clock t) env' [e] (Prod.Lex.left _ _ (by rw [evalSem.Aux.dec_clock_clock]; omega)))
              have heval : (do_eval_res (REVERSE vs) t).1.ffi = t.ffi := by
                unfold do_eval_res
                repeat' first | rfl | split
              have run {st : state φ} {en ds} (he : fix_clock t (do_eval_res (REVERSE vs) t) = (st, Rval (en, ds)))
                  (hn : st.clock ≠ 0) {u r} (hu : fix_clock (dec_clock st) (evaluate_decs (dec_clock st) en ds) = (u,r)) :
                  R s.ffi u.ffi := by
                have hc := evalSem.Aux.fix_clock_le he
                rw [clip he] at heval
                rw [← heval] at hb
                have hd := dIH (dec_clock st) en ds (Prod.Lex.left _ _ (by rw [evalSem.Aux.dec_clock_clock]; omega))
                rw [clip hu] at hd
                exact tr hb hd
              repeat' first
                | exact hb
                | exact call _ _ (by assumption)
                | exact tr hb (evaluateProps.do_app_io_events_mono _ _ _ _ _ _ _ (by assumption))
                | split
              all_goals try
                (rename_i en e he hn z u r hu
                 have hh := call en e hn
                 rw [hu] at hh
                 exact hh)
              all_goals try
                (rename_i en e he hn z u r hu y hr
                 have hh := call en e hn
                 rw [hu] at hh
                 exact hh)
              all_goals try
                (rename_i en e he hn z u r hu y refs hr
                 have hh := call en e hn
                 rw [hu] at hh
                 exact hh)
              · rename_i he hn
                rw [clip he] at heval
                rw [← heval] at hb
                exact hb
              all_goals try
                (rename_i he
                 rw [clip he] at heval
                 rw [← heval] at hb
                 exact hb)
              · rename_i st en ds he hn z u r hu y x es' hr
                exact run (u := u) he hn hu
              · rename_i st en ds he hn z u r hu y hr
                exact run (u := u) he hn hu
              · rename_i st en ds he hn z u r hu
                exact run (u := u) he hn hu
              · rename_i st en ds he hn z u r ne hu
                exact run (u := u) he hn hu
            · rename_i he
              cases hx : fix_clock s (evaluate s env (REVERSE es)) with
              | mk t r =>
                cases r with
                | Rval xs => exact False.elim (he _ _ hx)
                | Rerr err => rw [clip hx] at hb; exact hb
          case Con cn es =>
            have hb := eIH s env (REVERSE es) (Prod.Lex.right _ (by simp [REVERSE, _root_.Aux.sizeOf_reverse]; omega))
            repeat' first | exact refl _ | split
            all_goals simp_all only
          case Raise e | Assert e _ =>
            have hb := eIH s env [e] (Prod.Lex.right _ (by simp <;> omega))
            repeat' split
            all_goals simp_all only
          all_goals try solve
            | repeat' first | exact refl _ | (apply eIH; apply Prod.Lex.right; simp; omega) | split
          all_goals
            split
            all_goals
              rename_i t r h
              have ht := evalSem.Aux.fix_clock_le h
              have hb : R s.ffi t.ffi := by rw [← clip h]; apply eIH; apply Prod.Lex.right; simp; omega
              repeat' first | exact hb | split
              all_goals apply tr hb
              all_goals first
                | (apply mIH; apply _root_.Aux.lex_le ht; simp; omega)
                | (apply eIH; apply _root_.Aux.lex_le ht; simp; omega)
                | (rename_i hl; have := _root_.Aux.do_log_exp hl; subst this; apply eIH; apply _root_.Aux.lex_le ht; simp; omega)
                | (rename_i hi; rcases _root_.Aux.do_if_exp hi with rfl | rfl <;> apply eIH <;>
                    apply _root_.Aux.lex_le ht <;> simp <;> omega)
        · rw [evaluate]
          have hb := eIH s env [a] (Prod.Lex.right _ (by have := _root_.Aux.list_sizeOf_pos bs; simp; omega))
          split <;> rename_i h <;> rw [clip h] at hb
          · rename_i t vs
            have ht := evalSem.Aux.fix_clock_le h
            have hh := tr hb (eIH t env (b :: bs) (_root_.Aux.lex_le ht (by simp <;> omega)))
            split <;> rename_i hu <;> rw [hu] at hh <;> exact hh
          · exact hb
      · rintro s env x (_ | ⟨⟨p,e⟩,pes⟩) err rfl <;> rw [evaluate_match]
        all_goals repeat' first
          | exact refl _
          | (apply mIH; apply Prod.Lex.right; simp; omega)
          | (apply eIH; apply Prod.Lex.right; have := _root_.Aux.list_sizeOf_pos pes; simp; omega)
          | split
      · rintro s env (_ | ⟨a, _ | ⟨b,bs⟩⟩) rfl
        · rw [evaluate_decs]; exact refl _
        · cases a <;> rw [evaluate_decs]
          case Dlet l p e =>
            split
            · have hb := eIH s env [e] (Prod.Lex.right _ (by simp <;> omega))
              split <;> rename_i hu <;> rw [hu] at hb <;> exact hb
            · exact refl _
          case Dmod mn ds =>
            have hb := dIH s env ds (Prod.Lex.right _ (by simp <;> omega))
            split; rename_i h; rw [h] at hb; exact hb
          case Dlocal xs ys =>
            have hb := dIH s env xs (Prod.Lex.right _ (by simp <;> omega))
            split <;> rename_i h <;> rw [clip h] at hb
            · apply tr hb; apply dIH; apply _root_.Aux.lex_le (evalSem.Aux.fix_clock_le h); simp; omega
            · exact hb
          all_goals repeat' first | exact refl _ | split
        · rw [evaluate_decs]
          have hb := dIH s env [a] (Prod.Lex.right _ (by have := _root_.Aux.list_sizeOf_pos bs; simp; omega))
          split <;> rename_i h <;> rw [clip h] at hb
          · rename_i t env'
            have ht := evalSem.Aux.fix_clock_le h
            have hh := tr hb (dIH t (extend_dec_env env' env) (b :: bs) (_root_.Aux.lex_le ht (by simp <;> omega)))
            split; rename_i hu; rw [hu] at hh; exact hh
          · exact hb
  refine ⟨?_,?_,?_⟩
  · intro s env es t r h
    have hh := (main _).1 s env es rfl
    rw [h] at hh
    exact hh.1
  · intro s env x ps err t r h
    have hh := (main _).2.1 s env x ps err rfl
    rw [h] at hh
    exact hh.1
  · intro s env ds t r h
    have hh := (main _).2.2 s env ds rfl
    rw [h] at hh
    exact hh.1

/- HOL4: do_eval_res vs (s with clock := c) =
    (FST (do_eval_res vs s) with clock := c, SND (do_eval_res vs s)) -/
theorem do_eval_res_with_clock {φ : Type} :
    ∀ vs (s : evalSem.state φ) c,
    do_eval_res vs ({ s with clock := c }) =
        ({ (Prod.fst (do_eval_res vs s)) with clock := c }, Prod.snd (do_eval_res vs s)) := by
  intro vs s c
  simp only [do_eval_res]
  split <;> try rfl
  all_goals split <;> try rfl
  all_goals split <;> rfl

/- HOL4: do_eval_res vs s = (s1,r) ⇒ s1.clock = s.clock ∧ s1.ffi = s.ffi -/
theorem do_eval_res_IMP {φ : Type} :
    ∀ vs (s s1 : evalSem.state φ) r,
    do_eval_res vs s = (s1,r) → s1.clock = s.clock ∧ s1.ffi = s.ffi := by
  intro vs s s1 r h
  unfold do_eval_res at h
  repeat' first | split at h | cases h; exact ⟨rfl,rfl⟩

/- HOL4: (∀r. s.eval_state ≠ SOME (EvalRun r)) ∧
  (∀r. s.eval_state ≠ SOME (EvalPending r)) ⇒
  do_eval_res vs s =
    case do_eval vs s.eval_state of
    | NONE => (s,Rerr (Rabort Rtype_error))
    | SOME (env1,decs,es1) =>
        (s with <| eval_state := es1
                 ; ptr_eq_oracle := shift_seq 1 s.ptr_eq_oracle |>,
         Rval (env1,decs)) -/
theorem do_eval_res_not_EvalRun {φ : Type} :
    ∀ (s : evalSem.state φ) vs,
    (∀ r, s.eval_state ≠ some (EvalRun r)) ∧
      (∀ r, s.eval_state ≠ some (EvalPending r)) →
      do_eval_res vs s =
        match do_eval vs s.eval_state with
        | none => (s,Rerr (Rabort Rtype_error))
        | some (env1,decs,es1) =>
            ({ s with  eval_state := es1
                     , ptr_eq_oracle := misc.shift_seq 1 s.ptr_eq_oracle },
             Rval (env1,decs)) := by
  intro s vs h
  simp only [do_eval_res]
  split <;> grind

/- HOL4: (∀(s:'ffi state) env es s1 r1 s2 r2.
     evaluate s env es = (s1,r1) ∧
     evaluate (s with clock := s.clock + extra) env es = (s2,r2) ⇒
     s1.ffi.io_events ≼ s2.ffi.io_events) ∧
  (∀(s:'ffi state) env v pes err_v s1 r1 s2 r2.
     evaluate_match s env v pes err_v = (s1,r1) ∧
     evaluate_match (s with clock := s.clock + extra) env v pes err_v = (s2,r2) ⇒
     s1.ffi.io_events ≼ s2.ffi.io_events) ∧
  (∀(s:'ffi state) env ds s1 r1 s2 r2.
     evaluate_decs s env ds = (s1,r1) ∧
     evaluate_decs (s with clock := s.clock + extra) env ds = (s2,r2) ⇒
     s1.ffi.io_events ≼ s2.ffi.io_events) -/
theorem evaluate_add_to_clock_io_events_prefix {φ : Type} :
    ∀ extra,
    (∀ (s : evalSem.state φ) env es s1 r1 s2 r2,
         evaluate s env es = (s1,r1) ∧
         evaluate ({ s with clock := s.clock + extra }) env es = (s2,r2) →
         isPREFIX s1.ffi.io_events s2.ffi.io_events) ∧
      (∀ (s : evalSem.state φ) env v pes err_v s1 r1 s2 r2,
         evaluate_match s env v pes err_v = (s1,r1) ∧
         evaluate_match ({ s with clock := s.clock + extra }) env v pes err_v = (s2,r2) →
         isPREFIX s1.ffi.io_events s2.ffi.io_events) ∧
      (∀ (s : evalSem.state φ) env ds s1 r1 s2 r2,
         evaluate_decs s env ds = (s1,r1) ∧
         evaluate_decs ({ s with clock := s.clock + extra }) env ds = (s2,r2) →
         isPREFIX s1.ffi.io_events s2.ffi.io_events) := by
  intro n
  refine ⟨?_,?_,?_⟩
  · rintro s env es t r u q ⟨h,g⟩
    have H := ((Aux.M8PartC.moreClock n).1 s env es).1
    rw [h, g] at H; exact H
  · rintro s env x pes err t r u q ⟨h,g⟩
    have H := ((Aux.M8PartC.moreClock n).2.1 s env x pes err).1
    rw [h, g] at H; exact H
  · rintro s env ds t r u q ⟨h,g⟩
    have H := ((Aux.M8PartC.moreClock n).2.2 s env ds).1
    rw [h, g] at H; exact H

/- HOL4: !(s:'ffi state) e p s' r extra.
   evaluate_decs s e p = (s',r) ∧
   r ≠ Rerr (Rabort Rtimeout_error) ⇒
   evaluate_decs (s with clock := s.clock + extra) e p =
   (s' with clock := s'.clock + extra,r) -/
theorem evaluate_decs_add_to_clock {φ : Type} :
    ∀ (s : evalSem.state φ) e p s' r extra,
       evaluate_decs s e p = (s',r) ∧
       r ≠ Rerr (Rabort Rtimeout_error) →
       evaluate_decs ({ s with clock := s.clock + extra }) e p =
       ({ s' with clock := s'.clock + extra },r) := by
  intro s e p t r n
  exact (evaluate_add_to_clock_all n).2.2 s e p t r

/- HOL4: (∀(s:'ffi state) e p s' r. evaluate s e p = (s',Rval r) ⇒ LENGTH r = LENGTH p) ∧
   (∀(s:'ffi state) e v p er s' r. evaluate_match s e v p er = (s',Rval r) ⇒ LENGTH r = 1) ∧
   (∀(s:'ffi state) e ds s' r. evaluate_decs s e ds = (s',Rval r) ⇒ T) -/
theorem evaluate_length {φ : Type} :
    (∀ (s : evalSem.state φ) e p s' r, evaluate s e p = (s',Rval r) → LENGTH r = LENGTH p) ∧
       (∀ (s : evalSem.state φ) e v p er s' r, evaluate_match s e v p er = (s',Rval r) → LENGTH r = 1) ∧
       (∀ (s : evalSem.state φ) e ds s' r, evaluate_decs s e ds = (s',Rval r) → True) := by
  refine ⟨?_,?_,by intros; trivial⟩
  · intro s env es t vs h
    exact ((Aux.M8PartC.bounds _).1 s env es rfl).2 vs (congrArg Prod.snd h)
  · intro s env x pes err t vs h
    exact ((Aux.M8PartC.bounds _).2.1 s env x pes err rfl).2 vs (congrArg Prod.snd h)

/- HOL4: ∀(s:'ffi state) env. evaluate s env [] = (s,Rval []) -/
theorem evaluate_nil {φ : Type} :
    ∀ (s : evalSem.state φ) env, evaluate s env [] = (s,Rval []) := by
  intros; rw [evaluate]

/- HOL4: ∀(s:'ffi state) env e s' vs. evaluate s env [e] = (s',Rval vs) ⇒ ∃v. vs = [v] -/
theorem evaluate_sing {φ : Type} :
    ∀ (s : evalSem.state φ) env e s' vs, evaluate s env [e] = (s',Rval vs) → ∃ v, vs = [v] := by
  intro s e x t vs h
  have H := evaluate_length.1 _ _ _ _ _ h
  cases vs with
  | nil => contradiction
  | cons v vs => exact ⟨v, by simp_all [LENGTH]⟩

/- HOL4: ∀(s:'ffi state) env e es.
   evaluate s env (e::es) =
     case evaluate s env [e] of
     | (s', Rval vs) =>
      (case evaluate s' env es of
       | (s'', Rval vs') => (s'', Rval (vs++vs'))
       | err => err)
     | err => err -/
theorem evaluate_cons {φ : Type} :
    ∀ (s : evalSem.state φ) env e es,
       evaluate s env (e::es) =
         match evaluate s env [e] with
         | (s', Rval vs) =>
          (match evaluate s' env es with
           | (s'', Rval vs') => (s'', Rval (vs++vs'))
           | err => err)
         | err => err := by
  intro s env e es
  cases es with
  | nil =>
    cases h : evaluate s env [e] with
    | mk t r => cases r <;> simp [evaluate_nil]
  | cons a xs =>
    rw [evaluate, Aux.M8PartC.unclipEval]
    cases h : evaluate s env [e] with
    | mk t r =>
      cases r with
      | Rerr => rfl
      | Rval vs =>
        obtain ⟨x,rfl⟩ := evaluate_sing _ _ _ _ _ h
        simp only
        cases evaluate t env (a :: xs) with
        | mk u r => cases r <;> rfl

/- HOL4: ∀(s:'ffi state) env.
    evaluate_decs s env [] = (s,Rval <| v := nsEmpty; c := nsEmpty |>) -/
theorem evaluate_decs_nil {φ : Type} :
    ∀ (s : evalSem.state φ) env,
        evaluate_decs s env [] = (s,Rval { v := nsEmpty, c := nsEmpty }) := by
  intros; rw [evaluate_decs]

/- HOL4: ∀(s:'ffi state) env d ds.
   evaluate_decs s env (d::ds) =
     case evaluate_decs s env [d] of
     | (s1, Rval env1) =>
      (case evaluate_decs s1 (extend_dec_env env1 env) ds of
       | (s2, r) => (s2, combine_dec_result env1 r)
       | err => err)
     | err => err -/
theorem evaluate_decs_cons {φ : Type} :
    ∀ (s : evalSem.state φ) env d ds,
       evaluate_decs s env (d::ds) =
         match evaluate_decs s env [d] with
         | (s1, Rval env1) =>
          (match evaluate_decs s1 (extend_dec_env env1 env) ds with
           | (s2, r) => (s2, combine_dec_result env1 r))
         | err => err := by
  intro s env d ds
  cases ds with
  | nil =>
    cases h : evaluate_decs s env [d] with
    | mk t r =>
      cases r with
      | Rerr => rfl
      | Rval env' =>
        rcases env' with ⟨⟨_,_⟩,⟨_,_⟩⟩
        simp [evaluate_decs_nil, combine_dec_result, extend_dec_env, nsEmpty, nsAppend]
  | cons a xs =>
    rw [evaluate_decs, Aux.M8PartC.unclipDecs]
    cases evaluate_decs s env [d] with
    | mk t r => cases r <;> rfl

/- HOL4: ∀ds1 (s:'ffi state) env ds2.
    evaluate_decs s env (ds1 ++ ds2) =
    case evaluate_decs s env ds1 of
      (s1,Rval env1) =>
        (case evaluate_decs s1 (extend_dec_env env1 env) ds2 of
           (s2,r) => (s2,combine_dec_result env1 r))
    | (s1,Rerr v7) => (s1,Rerr v7) -/
theorem evaluate_decs_append {φ : Type} :
    ∀ ds1 (s : evalSem.state φ) env ds2,
        evaluate_decs s env (ds1 ++ ds2) =
        match evaluate_decs s env ds1 with
        | (s1,Rval env1) =>
            (match evaluate_decs s1 (extend_dec_env env1 env) ds2 with
             | (s2,r) => (s2,combine_dec_result env1 r))
        | (s1,Rerr v7) => (s1,Rerr v7) := by
  have assoc (a b c : sem_env v) :
      extend_dec_env a (extend_dec_env b c) = extend_dec_env (extend_dec_env a b) c := by
    simp [extend_dec_env, namespaceProps.nsAppend_assoc]
  intro xs
  induction xs with
  | nil =>
    intro s env ys
    rw [List.nil_append,evaluate_decs_nil]
    simp only [extend_dec_env,(namespaceProps.nsAppend_nsEmpty _).2]
    cases evaluate_decs s env ys with
    | mk t r =>
      cases r <;> simp [combine_dec_result,(namespaceProps.nsAppend_nsEmpty _).1]
  | cons x xs ih =>
    intro s env ys
    rw [List.cons_append,evaluate_decs_cons,evaluate_decs_cons s env x xs]
    cases evaluate_decs s env [x] with
    | mk t r =>
      cases r with
      | Rerr => rfl
      | Rval a =>
        dsimp only
        rw [ih]
        cases evaluate_decs t (extend_dec_env a env) xs with
        | mk u q =>
          cases q with
          | Rerr => rfl
          | Rval b =>
            dsimp only
            rw [assoc]
            change _ = (match evaluate_decs u (extend_dec_env (extend_dec_env b a) env) ys with
              | (s2,r) => (s2,combine_dec_result (extend_dec_env b a) r))
            cases evaluate_decs u (extend_dec_env (extend_dec_env b a) env) ys with
            | mk w z => cases z <;> simp [combine_dec_result,extend_dec_env,namespaceProps.nsAppend_assoc]

/- HOL4: !(s:'ffi state) e p s1 r1 s2 r2 k1 k2.
  evaluate_decs (s with clock := k1) e p = (s1,r1) ∧
  evaluate_decs (s with clock := k2) e p = (s2,r2)
  ⇒
  case (r1,r2) of
  | (Rerr (Rabort Rtimeout_error), Rerr (Rabort Rtimeout_error)) =>
    T
  | (Rerr (Rabort Rtimeout_error), _) =>
    k1 < k2
  | (_, Rerr (Rabort Rtimeout_error)) =>
    k2 < k1
  | _ =>
    s1.ffi = s2.ffi ∧ r1 = r2 -/
theorem evaluate_decs_clock_determ {φ : Type} :
    ∀ (s : evalSem.state φ) e p s1 r1 s2 r2 k1 k2,
      evaluate_decs ({ s with clock := k1 }) e p = (s1,r1) ∧
      evaluate_decs ({ s with clock := k2 }) e p = (s2,r2)
      →
      match (r1,r2) with
      | (Rerr (Rabort Rtimeout_error), Rerr (Rabort Rtimeout_error)) =>
        True
      | (Rerr (Rabort Rtimeout_error), _) =>
        k1 < k2
      | (_, Rerr (Rabort Rtimeout_error)) =>
        k2 < k1
      | _ =>
        s1.ffi = s2.ffi ∧ r1 = r2 := by
  rintro s e p s1 r1 s2 r2 k1 k2 ⟨h1,h2⟩
  have A : k1 ≤ k2 → r1 ≠ Rerr (Rabort Rtimeout_error) → s1.ffi = s2.ffi ∧ r1 = r2 := by
    intro h hn
    have H := evaluate_decs_add_to_clock _ _ _ _ _ (k2-k1) ⟨h1,hn⟩
    simp [Nat.add_sub_of_le h,h2] at H
    rw [H.1,H.2]; exact ⟨rfl,rfl⟩
  have B : k2 ≤ k1 → r2 ≠ Rerr (Rabort Rtimeout_error) → s1.ffi = s2.ffi ∧ r1 = r2 := by
    intro h hn
    have H := evaluate_decs_add_to_clock _ _ _ _ _ (k1-k2) ⟨h2,hn⟩
    simp [Nat.add_sub_of_le h,h1] at H
    rw [H.1,H.2]; exact ⟨rfl,rfl⟩
  by_cases ha : r1 = Rerr (Rabort Rtimeout_error)
  · subst r1
    by_cases hb : r2 = Rerr (Rabort Rtimeout_error)
    · subst r2; exact True.intro
    · have lt : k1 < k2 := Nat.lt_of_not_ge fun h => hb (B h hb).2.symm
      split <;> simp_all
  · by_cases hb : r2 = Rerr (Rabort Rtimeout_error)
    · subst r2
      have lt : k2 < k1 := Nat.lt_of_not_ge fun h => ha (A h ha).2
      split <;> simp_all
    · have H := (Nat.le_total k1 k2).elim (fun h => A h ha) (fun h => B h hb)
      split <;> simp_all

/- HOL4: ∀k1 k2 (s:'ffi state) e p.
    k1 ≤ k2 ⇒
    (FST (evaluate_decs (s with clock := k1) e p)).ffi.io_events ≼
    (FST (evaluate_decs (s with clock := k2) e p)).ffi.io_events -/
theorem evaluate_decs_ffi_mono_clock {φ : Type} :
    ∀ k1 k2 (s : evalSem.state φ) e p,
        k1 ≤ k2 →
        isPREFIX (Prod.fst (evaluate_decs ({ s with clock := k1 }) e p)).ffi.io_events
        (Prod.fst (evaluate_decs ({ s with clock := k2 }) e p)).ffi.io_events := by
  intro a b s e p h
  have H := (evaluate_add_to_clock_io_events_prefix (φ := φ) (b-a)).2.2 {s with clock := a} e p _ _ _ _ ⟨rfl,rfl⟩
  simpa [Nat.add_sub_of_le h] using H

/- HOL4: do_eval_init vs NONE (:'a) = NONE -/
theorem do_eval_init_NONE {φ : Type} :
    ∀ vs,
    do_eval_init vs none (itself.the_value : itself φ) = none := by
  intros; rfl

/- HOL4: do_eval_fail vs NONE = NONE -/
theorem do_eval_fail_NONE :
    ∀ vs,
    do_eval_fail vs none = none := by
  intros; rfl

/- HOL4: (! (s:'ffi state) env exps s' res.
     evaluate s env exps = (s', res) /\
     s.eval_state = NONE /\
     res <> Rerr (Rabort Rtype_error) ==>
     s'.eval_state = NONE /\
     evaluate (s with eval_state := es) env exps =
     (s' with eval_state := es, res))
  /\
  (! (s:'ffi state) env x pes err_x s' res.
     evaluate_match s env x pes err_x = (s', res) /\
     s.eval_state = NONE /\
     res <> Rerr (Rabort Rtype_error) ==>
     s'.eval_state = NONE /\
     evaluate_match (s with eval_state := es) env x pes err_x =
     (s' with eval_state := es, res))
  /\
  (! (s:'ffi state) env decs s' res.
     evaluate_decs s env decs = (s', res) /\
     s.eval_state = NONE /\
     res <> Rerr (Rabort Rtype_error) ==>
     s'.eval_state = NONE /\
     evaluate_decs (s with eval_state := es) env decs =
     (s' with eval_state := es, res)) -/
theorem eval_no_eval_simulation {φ : Type} :
    ∀ es,
    (∀ (s : evalSem.state φ) env exps s' res,
         evaluate s env exps = (s', res) ∧
         s.eval_state = none ∧
         res ≠ Rerr (Rabort Rtype_error) →
         s'.eval_state = none ∧
         evaluate ({ s with eval_state := es }) env exps =
         ({ s' with eval_state := es }, res))
      ∧
      (∀ (s : evalSem.state φ) env x pes err_x s' res,
         evaluate_match s env x pes err_x = (s', res) ∧
         s.eval_state = none ∧
         res ≠ Rerr (Rabort Rtype_error) →
         s'.eval_state = none ∧
         evaluate_match ({ s with eval_state := es }) env x pes err_x =
         ({ s' with eval_state := es }, res))
      ∧
      (∀ (s : evalSem.state φ) env decs s' res,
         evaluate_decs s env decs = (s', res) ∧
         s.eval_state = none ∧
         res ≠ Rerr (Rabort Rtype_error) →
         s'.eval_state = none ∧
         evaluate_decs ({ s with eval_state := es }) env decs =
         ({ s' with eval_state := es }, res)) := by
  intro es
  refine ⟨?_,?_,?_⟩
  · rintro s env xs t r ⟨h,hn,hr⟩
    have H := (Aux.M8PartC.noEval es).1 s env xs hn
    rw [h] at H; exact H hr
  · rintro s env x pes err t r ⟨h,hn,hr⟩
    have H := (Aux.M8PartC.noEval es).2.1 s env x pes err hn
    rw [h] at H; exact H hr
  · rintro s env ds t r ⟨h,hn,hr⟩
    have H := (Aux.M8PartC.noEval es).2.2 s env ds hn
    rw [h] at H; exact H hr

/- HOL4: lprefix_chain (IMAGE (λk. fromList (FST (evaluate_prog_with_clock
                                       (st:'ffi state) env k prog)).io_events) UNIV) -/
theorem evaluate_prog_io_events_chain {φ : Type} :
    ∀ (st : evalSem.state φ) env prog,
    lprefix_chain (IMAGE (fun k => llist.fromList (Prod.fst (evaluate_prog_with_clock
                                           (st : evalSem.state φ) env k prog)).io_events) UNIV) := by
  rintro s e p _ _ ⟨i,rfl,_⟩ ⟨j,rfl,_⟩
  rcases Nat.le_total i j with h | h
  · left
    apply semanticsProps.isPREFIX_IMP_LPREFIX
    simpa [evaluate_prog_with_clock] using evaluate_decs_ffi_mono_clock i j s e p h
  · right
    apply semanticsProps.isPREFIX_IMP_LPREFIX
    simpa [evaluate_prog_with_clock] using evaluate_decs_ffi_mono_clock j i s e p h

/- HOL4: ∀(s:'ffi state) e p. ∃b. semantics_determ s e p b -/
theorem semantics_determ_total {φ : Type} :
    ∀ (s : evalSem.state φ) e p, ∃ b, semantics_determ s e p b := by
  intro s e p
  by_cases bad : semantics_determ s e p Fail
  · exact ⟨_,bad⟩
  by_cases timeout : ∀ k, ∃ f, evaluate_prog_with_clock s e k p = (f, Rerr (Rabort Rtimeout_error))
  · obtain ⟨l,h⟩ := Aux.M5PartC.lubExists _ (evaluate_prog_io_events_chain s e p)
    exact ⟨Diverge l,timeout,h⟩
  obtain ⟨k,h⟩ := Classical.not_forall.mp timeout
  obtain ⟨f,r,he⟩ : ∃ f r, evaluate_prog_with_clock s e k p = (f,r) := ⟨_,_,rfl⟩
  have hn : r ≠ Rerr (Rabort Rtimeout_error) := by rintro rfl; exact h ⟨_,he⟩
  have hb : r ≠ Rerr (Rabort Rtype_error) := by
    rintro rfl
    apply bad
    exact ⟨k, by rw [he]⟩
  by_cases hf : ∃ o, r = Rerr (Rabort (Rffi_error o))
  · obtain ⟨o,rfl⟩ := hf
    exact ⟨Terminate (FFI_outcome o) f.io_events,k,f,_,he,rfl,rfl,hb⟩
  refine ⟨Terminate Success f.io_events,k,f,r,he,?_,rfl,hb⟩
  split
  · exact (hf ⟨_,rfl⟩).elim
  · exact ⟨hn,rfl⟩

/- HOL4: evaluate_prog_with_clock (s:'ffi state) e k1 p = (ffi1,r1) ∧
  evaluate_prog_with_clock s e k2 p = (ffi2,r2) ∧
  r1 ≠ Rerr (Rabort Rtimeout_error) ∧ r2 ≠ Rerr (Rabort Rtimeout_error) ⇒
  ffi1 = ffi2 ∧ r1 = r2 -/
theorem evaluate_prog_with_clock_determ {φ : Type} :
    ∀ (s : evalSem.state φ) e k1 p ffi1 r1 k2 ffi2 r2,
    evaluate_prog_with_clock (s : evalSem.state φ) e k1 p = (ffi1,r1) ∧
      evaluate_prog_with_clock s e k2 p = (ffi2,r2) ∧
      r1 ≠ Rerr (Rabort Rtimeout_error) ∧ r2 ≠ Rerr (Rabort Rtimeout_error) →
      ffi1 = ffi2 ∧ r1 = r2 := by
  rintro s e k p f r j g q ⟨a,b,hr,hq⟩
  cases h1 : evaluate_decs {s with clock := k} e p with
  | mk u x =>
    cases h2 : evaluate_decs {s with clock := j} e p with
    | mk v y =>
      simp [evaluate_prog_with_clock,h1,h2] at a b
      obtain ⟨rfl,rfl⟩ := a
      obtain ⟨rfl,rfl⟩ := b
      have h := evaluate_decs_clock_determ s e p u x v y k j ⟨h1,h2⟩
      split at h <;> simp_all

/- HOL4: SND (evaluate_prog_with_clock (s:'ffi state) e k1 p) ≠ Rerr (Rabort Rtimeout_error) ∧
  SND (evaluate_prog_with_clock s e k2 p) ≠ Rerr (Rabort Rtimeout_error) ⇒
  evaluate_prog_with_clock s e k1 p = evaluate_prog_with_clock s e k2 p -/
theorem evaluate_prog_with_clock_determ_SND {φ : Type} :
    ∀ (s : evalSem.state φ) e k1 p k2,
    Prod.snd (evaluate_prog_with_clock (s : evalSem.state φ) e k1 p) ≠ Rerr (Rabort Rtimeout_error) ∧
      Prod.snd (evaluate_prog_with_clock s e k2 p) ≠ Rerr (Rabort Rtimeout_error) →
      evaluate_prog_with_clock s e k1 p = evaluate_prog_with_clock s e k2 p := by
  intro s e a p b h
  exact Prod.ext (evaluate_prog_with_clock_determ s e a p _ _ b _ _ ⟨rfl,rfl,h⟩).1
    (evaluate_prog_with_clock_determ s e a p _ _ b _ _ ⟨rfl,rfl,h⟩).2

/- HOL4: ∀(s:'ffi state) e p b b'.
    semantics_determ s e p b ∧
    semantics_determ s e p b' ⇒
    b = b' -/
theorem semantics_determ_deterministic {φ : Type} :
    ∀ (s : evalSem.state φ) e p b b',
        semantics_determ s e p b ∧
        semantics_determ s e p b' →
        b = b' := by
  rintro s env p b b' ⟨h,h'⟩
  by_cases allTime : ∀ k, (evaluate_prog_with_clock s env k p).2 = Rerr (Rabort Rtimeout_error)
  · have div : ∀ x, semantics_determ s env p x →
        ∃ l, x = Diverge l ∧ lprefix_lub
          (IMAGE (fun k => llist.fromList (evaluate_prog_with_clock s env k p).1.io_events) UNIV) l := by
      intro x hx
      cases x with
      | Diverge l => exact ⟨l,rfl,hx.2⟩
      | Fail => obtain ⟨k,hk⟩ := hx; rw [allTime] at hk; cases hk
      | Terminate o l =>
        obtain ⟨k,f,r,he,hr,_⟩ := hx
        have a := allTime k
        rw [he] at a
        change r = _ at a
        subst r
        simp at hr
    obtain ⟨l,rfl,hl⟩ := div _ h
    obtain ⟨m,rfl,hm⟩ := div _ h'
    rw [Aux.M8PartC.uniqueTrace hl hm]
  · obtain ⟨k,hk⟩ := Classical.not_forall.mp allTime
    let run := evaluate_prog_with_clock s env k p
    let out := match run.2 with
      | Rerr (Rabort Rtype_error) => Fail
      | Rerr (Rabort (Rffi_error o)) => Terminate (FFI_outcome o) run.1.io_events
      | _ => Terminate Success run.1.io_events
    have unique : ∀ x, semantics_determ s env p x → out = x := by
      intro x hx
      cases x with
      | Diverge l =>
        obtain ⟨f,hf⟩ := hx.1 k
        exact (hk (by rw [hf])).elim
      | Fail =>
        obtain ⟨j,hj⟩ := hx
        have eq := evaluate_prog_with_clock_determ_SND s env k p j ⟨hk,by rw [hj]; simp⟩
        unfold out run
        rw [eq,hj]
      | Terminate o l =>
        obtain ⟨j,f,r,he,hr,rfl,ht⟩ := hx
        have ne : r ≠ Rerr (Rabort Rtimeout_error) := by rintro rfl; simp at hr
        have eq := evaluate_prog_with_clock_determ_SND s env k p j ⟨hk,by rw [he]; exact ne⟩
        unfold out run
        rw [eq,he]
        dsimp only
        split <;> simp_all
    exact (unique _ h).symm.trans (unique _ h')

/- HOL4: ¬semantics_determ (s:'ffi state) env p Fail ∧
  (∀k. SND (evaluate_prog_with_clock s env k p) ≠ Rerr (Rabort Rtype_error) ⇒
       ∃ck. evaluate_prog_with_clock (s':'ffi state) env' (k + ck) p' =
            evaluate_prog_with_clock s env k p) ⇒
  semantics_determ s' env' p' = semantics_determ s env p -/
theorem semantics_determ_clock_extra {φ : Type} :
    ∀ (s s' : evalSem.state φ) env p env' p',
    ¬semantics_determ (s : evalSem.state φ) env p Fail ∧
      (∀ k, Prod.snd (evaluate_prog_with_clock s env k p) ≠ Rerr (Rabort Rtype_error) →
           ∃ ck, evaluate_prog_with_clock (s' : evalSem.state φ) env' (k + ck) p' =
                evaluate_prog_with_clock s env k p) →
      semantics_determ s' env' p' = semantics_determ s env p := by
  rintro s t e p u q ⟨safe,sim⟩
  have copy (k) := sim k (fun h => safe ⟨k,h⟩)
  obtain ⟨b,hb⟩ := semantics_determ_total s e p
  have ht : semantics_determ t u q b := by
    cases b with
    | Fail => contradiction
    | Terminate o l =>
      obtain ⟨k,f,r,he,hr⟩ := hb
      obtain ⟨n,hn⟩ := copy k
      exact ⟨_,_,_,hn.trans he,hr⟩
    | Diverge l =>
      obtain ⟨time,lub⟩ := hb
      constructor
      · intro k
        obtain ⟨n,hn⟩ := copy k
        obtain ⟨f,hf⟩ := time k
        have big := hn.trans hf
        refine ⟨(evaluate_prog_with_clock t u k q).1, ?_⟩
        cases h : evaluate_decs {t with clock := k} u q with
        | mk st r =>
          by_cases hTime : r = Rerr (Rabort Rtimeout_error)
          · simp [evaluate_prog_with_clock,h,hTime]
          have ext := evaluate_decs_add_to_clock _ _ _ _ _ n ⟨h,hTime⟩
          simp [evaluate_prog_with_clock,ext,hTime] at big
      · constructor
        · rintro _ ⟨k,rfl,_⟩
          obtain ⟨n,hn⟩ := copy k
          have mono := semanticsProps.isPREFIX_IMP_LPREFIX _ _
            (evaluate_decs_ffi_mono_clock k (k+n) t u q (Nat.le_add_right _ _))
          have top := lub.1 _ ⟨k,rfl,trivial⟩
          dsimp only at top
          rw [← hn] at top
          apply (Aux.M5PartC.belowIff _ _).mpr
          intro i a ha
          apply (Aux.M5PartC.belowIff _ _).mp top i a
          apply (Aux.M5PartC.belowIff _ _).mp mono i a
          exact ha
        · intro v hv
          apply lub.2
          rintro _ ⟨k,rfl,_⟩
          obtain ⟨n,hn⟩ := copy k
          dsimp only
          rw [← hn]
          exact hv _ ⟨_,rfl,trivial⟩
  funext x
  exact propext ⟨fun h => (semantics_determ_deterministic t u q b x ⟨ht,h⟩) ▸ hb,
    fun h => (semantics_determ_deterministic s e p b x ⟨hb,h⟩) ▸ ht⟩

/- HOL4: semantics_determ ((s:'ffi state) with ptr_eq_oracle := po) env prog ⊆
  semantics s env prog -/
theorem semantics_determ_SUBSET_semantics {φ : Type} :
    ∀ (s : evalSem.state φ) po env prog,
    SUBSET (semantics_determ { s with ptr_eq_oracle := po } env prog) (semantics s env prog) := by
  intro s po env prog b h
  exact ⟨po,h⟩

/- HOL4: ∀(s:'ffi state) env xs ys.
   evaluate s env (xs ++ ys) =
     case evaluate s env xs of
     | (s', Rval vs) =>
      (case evaluate s' env ys of
       | (s'', Rval vs') => (s'', Rval (vs++vs'))
       | err => err)
     | err => err -/
theorem evaluate_append {φ : Type} :
    ∀ (s : evalSem.state φ) env xs ys,
       evaluate s env (xs ++ ys) =
         match evaluate s env xs with
         | (s', Rval vs) =>
          (match evaluate s' env ys with
           | (s'', Rval vs') => (s'', Rval (vs++vs'))
           | err => err)
         | err => err := by
  intro s env xs ys
  induction xs generalizing s with
  | nil =>
    rw [List.nil_append, evaluate_nil]
    dsimp only
    cases evaluate s env ys with
    | mk t r => cases r <;> rfl
  | cons x xs ih =>
    rw [List.cons_append, evaluate_cons, evaluate_cons s env x xs]
    cases evaluate s env [x] with
    | mk t r =>
      cases r with
      | Rerr => rfl
      | Rval l =>
        dsimp only
        rw [ih]
        cases evaluate t env xs with
        | mk u q =>
          cases q with
          | Rerr => rfl
          | Rval vs =>
            dsimp only
            cases evaluate u env ys with
            | mk v z => cases z <;> simp

/- HOL4: (FST (do_eval_res vs s)).clock = s.clock -/
theorem do_eval_res_clock {φ : Type} :
    ∀ vs (s : evalSem.state φ),
    (Prod.fst (do_eval_res vs s)).clock = s.clock := by
  intro vs s
  exact (do_eval_res_IMP vs s _ _ rfl).1

/- HOL4: ∀es vs.
    LIST_REL (λe v. ∀s:'ffi state.
      evaluate s env [e] = (s,Rval [v])) es vs ⇒
    ∀s:'ffi state. evaluate s env es = (s,Rval vs) -/
theorem evaluate_known_value_list {φ : Type} :
    ∀ env,
    ∀ es vs,
        LIST_REL (fun e v => ∀ (s : evalSem.state φ),
          evaluate s env [e] = (s,Rval [v])) es vs →
        ∀ (s : evalSem.state φ), evaluate s env es = (s,Rval vs) := by
  intro env es vs h s
  induction es generalizing vs with
  | nil => cases vs <;> simp_all [LIST_REL, evaluate_nil]
  | cons e es ih =>
    cases vs with
    | nil => simp [LIST_REL] at h
    | cons v vs =>
      rw [evaluate_cons, h.1 s]
      simp [ih _ h.2]

/- HOL4: evaluate (s:'ffi state) env [rhs] = (s,Rval [value]) ⇒
  evaluate s env [Let (SOME name) rhs body] =
  evaluate s (env with v := nsBind name value env.v) [body] -/
theorem evaluate_let_known_value {φ : Type} :
    ∀ (s : evalSem.state φ) (env : sem_env v) rhs value name body,
    evaluate (s : evalSem.state φ) env [rhs] = (s,Rval [value]) →
      evaluate s env [Let (some name) rhs body] =
      evaluate s ({ env with v := nsBind name value env.v }) [body] := by
  intro s env rhs value name body h
  rw [evaluate]
  simp [h, fix_clock, nsOptBind]
  split <;> simp [fix_clock, h] at *
  rename_i he
  rw [← he.1, ← he.2]; rfl

/- HOL4: ALL_DISTINCT (MAP (λ(f,x,e). f) funs) ⇒
  evaluate (s:'ffi state) env [Letrec funs body] =
  evaluate s (env with v := build_rec_env funs env env.v) [body] -/
theorem evaluate_letrec_distinct {φ : Type} :
    ∀ (s : evalSem.state φ) (env : sem_env v) funs body,
    ALL_DISTINCT (MAP (fun (f,x,e) => f) funs) →
      evaluate (s : evalSem.state φ) env [Letrec funs body] =
      evaluate s ({ env with v := build_rec_env funs env env.v }) [body] := by
  intro s env funs body h
  rw [evaluate]
  simp_all [MAP]

/- HOL4: ¬ALL_DISTINCT (MAP FST funs) ⇒
  evaluate (s:'ffi state) env [Letrec funs body] =
    (s,Rerr (Rabort Rtype_error)) -/
theorem evaluate_letrec_duplicate {φ : Type} :
    ∀ (s : evalSem.state φ) env funs body,
    ¬ALL_DISTINCT (MAP Prod.fst funs) →
      evaluate (s : evalSem.state φ) env [Letrec funs body] =
        (s,Rerr (Rabort Rtype_error)) := by
  intro s env funs body h
  rw [evaluate]
  simp_all [MAP]

/- HOL4: skip_ptr_eq 0 po = po -/
theorem skip_ptr_eq_0 :
    ∀ po,
    evaluate.skip_ptr_eq 0 po = po := by
  intro po
  funext i j
  by_cases h : i = 0 <;> simp [evaluate.skip_ptr_eq, UPDATE, misc.shift_seq, h, eq_comm]

/- HOL4: skip_ptr_eq a (skip_ptr_eq b po) = skip_ptr_eq (a + b) po -/
theorem skip_ptr_eq_skip_ptr_eq :
    ∀ a b po,
    evaluate.skip_ptr_eq a (evaluate.skip_ptr_eq b po) = evaluate.skip_ptr_eq (a + b) po := by
  intro a b po
  funext i j
  by_cases h : i = 0 <;> simp [evaluate.skip_ptr_eq, UPDATE, misc.shift_seq, h, eq_comm, Nat.add_assoc]

/- HOL4: (0 =+ shift_seq 1 (po 0)) po = skip_ptr_eq 1 po -/
theorem ptr_eq_step_skip_ptr_eq :
    ∀ (po : Nat → Nat → Prop),
    UPDATE 0 (misc.shift_seq 1 (po 0)) po = evaluate.skip_ptr_eq 1 po := by
  intros; rfl

/- HOL4: shift_seq 1 (skip_ptr_eq k po) = shift_seq 1 po -/
theorem shift_seq_skip_ptr_eq :
    ∀ k po,
    misc.shift_seq 1 (evaluate.skip_ptr_eq k po) = misc.shift_seq 1 po := by
  intro k po
  funext i
  simp [evaluate.skip_ptr_eq, UPDATE, misc.shift_seq]

/- HOL4: (∀(s:'ffi semanticPrimitives$state) env es s' res.
     evaluate$evaluate s env es = (s',res) ∧ s.eval_state = NONE ⇒
     s'.eval_state = NONE ∧
     ∃k. s'.ptr_eq_oracle = skip_ptr_eq k s.ptr_eq_oracle) ∧
  (∀(s:'ffi semanticPrimitives$state) env v pes err_v s' res.
     evaluate$evaluate_match s env v pes err_v = (s',res) ∧
     s.eval_state = NONE ⇒
     s'.eval_state = NONE ∧
     ∃k. s'.ptr_eq_oracle = skip_ptr_eq k s.ptr_eq_oracle) ∧
  (∀(s:'ffi semanticPrimitives$state) env ds s' res.
     evaluate$evaluate_decs s env ds = (s',res) ∧ s.eval_state = NONE ⇒
     s'.eval_state = NONE ∧
     ∃k. s'.ptr_eq_oracle = skip_ptr_eq k s.ptr_eq_oracle) -/
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
theorem evaluate_eval_state_NONE_ptr_eq {φ : Type} :
    (∀ (s : semanticPrimitives.state φ) env es s' res,
         evaluate.evaluate s env es = (s',res) ∧ s.eval_state = none →
         s'.eval_state = none ∧
         ∃ k, s'.ptr_eq_oracle = evaluate.skip_ptr_eq k s.ptr_eq_oracle) ∧
      (∀ (s : semanticPrimitives.state φ) env v pes err_v s' res,
         evaluate.evaluate_match s env v pes err_v = (s',res) ∧
         s.eval_state = none →
         s'.eval_state = none ∧
         ∃ k, s'.ptr_eq_oracle = evaluate.skip_ptr_eq k s.ptr_eq_oracle) ∧
      (∀ (s : semanticPrimitives.state φ) env ds s' res,
         evaluate.evaluate_decs s env ds = (s',res) ∧ s.eval_state = none →
         s'.eval_state = none ∧
         ∃ k, s'.ptr_eq_oracle = evaluate.skip_ptr_eq k s.ptr_eq_oracle) := by
  let R (s t : semanticPrimitives.state φ) := s.eval_state = none →
    t.eval_state = none ∧ ∃ k, t.ptr_eq_oracle = evaluate.skip_ptr_eq k s.ptr_eq_oracle
  have refl (s : semanticPrimitives.state φ) : R s s := by
    intro h
    refine ⟨h,0,?_⟩
    funext n
    by_cases hn : 0 = n
    · subst n; simp [evaluate.skip_ptr_eq, UPDATE]; funext j; simp [misc.shift_seq]
    · simp [evaluate.skip_ptr_eq, UPDATE, hn]
  have trans {a b c : semanticPrimitives.state φ} (h : R a b) (g : R b c) : R a c := by
    intro ha
    obtain ⟨hb,i,hi⟩ := h ha
    obtain ⟨hc,j,hj⟩ := g hb
    refine ⟨hc,i+j,?_⟩
    rw [hj,hi]
    funext n
    by_cases hn : 0 = n
    · subst n; simp [evaluate.skip_ptr_eq, UPDATE]; funext k; simp [misc.shift_seq,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
    · simp [evaluate.skip_ptr_eq, UPDATE, hn]
  have splitR {a b c : semanticPrimitives.state φ} (h : R a b) (g : R (evaluate.dec_clock b) c) : R a c :=
    trans h g
  suffices H :
      (∀ s env es, R s (evaluate.evaluate s env es).1) ∧
      (∀ s env x ps err, R s (evaluate.evaluate_match s env x ps err).1) ∧
      (∀ s env ds, R s (evaluate.evaluate_decs s env ds).1) by
    refine ⟨?_,?_,?_⟩
    · rintro s env es t r ⟨h,hs⟩
      have u := H.1 s env es; rw [h] at u; exact u hs
    · rintro s env x ps err t r ⟨h,hs⟩
      have u := H.2.1 s env x ps err; rw [h] at u; exact u hs
    · rintro s env ds t r ⟨h,hs⟩
      have u := H.2.2 s env ds; rw [h] at u; exact u hs
  apply evaluate.full_evaluate_ind
  refine ⟨?_, ⟨?_, ⟨?_, ⟨?_, ⟨?_, ⟨?_, ⟨?_, ⟨?_, ⟨?_, ⟨?_, ⟨?_, ⟨?_, ⟨?_, ⟨?_, ⟨?_, ⟨?_, ⟨?_, ⟨?_, ⟨?_, ⟨?_, ⟨?_, ⟨?_, ⟨?_, ⟨?_, ⟨?_, ⟨?_, ⟨?_, ⟨?_, ⟨?_, ⟨?_, ?_⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals
    intros
    first | rw [evaluate.evaluate] | rw [evaluate.evaluate_match] | rw [evaluate.evaluate_decs]
    try first | rw [_root_.Aux.fix_clock_eval] | rw [_root_.Aux.fix_clock_eval_decs]
  rotate_left 8
  ·
    rename_i s env o es h
    obtain ⟨app,_,thunk,h⟩ := h
    cases ha : evaluate.evaluate s env (REVERSE es) with
    | mk t r =>
      rw [ha] at h
      change R s t at h
      cases r with
      | Rerr => exact h
      | Rval vs =>
        simp only
        split
        · rename_i op
          split
          · rename_i f e call
            split
            · exact h
            · rename_i nt
              exact splitR h (app _ _ _ _ _ _ ⟨ha,rfl,op,call,rfl,nt⟩)
          · exact h
        split
        · rename_i no op
          split <;> try exact h
          rename_i f dest
          split
          · rename_i en e call
            split
            · exact h
            · rename_i nt
              have hh := splitR h (thunk _ _ _ _ _ _ _ _ ⟨ha,rfl,no,op,dest,rfl,call,rfl,nt⟩)
              cases hx : evaluate.evaluate (evaluate.dec_clock t) en [e] with
              | mk u r =>
                rw [hx] at hh
                cases r <;> simp only <;> try exact hh
                split <;> exact hh
          · exact h
        split
        · intro hs
          have ht := (h hs).1
          have no : evaluate.do_eval_res (REVERSE vs) t = (t, Rerr (Rabort Rtype_error)) := by
            rw [evaluate.do_eval_res, ht]; rfl
          rw [ht,semanticPrimitives.do_eval_init.eq_def]
          dsimp only
          rw [evaluate.fix_clock_do_eval_res,no]
          exact ⟨ht,(h hs).2⟩
        split
        · split <;> try exact h
          split
          · exact h
          · apply trans h
            intro ht
            exact ⟨ht,1,rfl⟩
        · split <;> exact h
  rotate_left 17
  ·
    rename_i s env n
    intro hs
    simp only [hs,semanticPrimitives.declare_env]
    exact ⟨trivial,(refl s hs).2⟩
  all_goals try solve
    | repeat' first | exact refl _ | assumption | split
  all_goals
    rename_i ih
    try obtain ⟨ha,hb⟩ := ih
    repeat' split
    all_goals simp_all only [Prod.fst, and_self, true_and, forall_eq', forall_eq, implies_true, and_true, Prod.mk.injEq]
    all_goals first | exact refl _ | assumption | (apply trans <;> assumption) | skip
  all_goals
    apply trans hb
    first
    | (have tail := ha _ _ _ ⟨⟨rfl,rfl⟩,rfl⟩
       first | exact tail | (rename_i he; rw [he] at tail; exact tail))
    | exact ha _ _ _ _ ⟨⟨rfl,rfl⟩,rfl,rfl,by assumption⟩
    | exact ha _ _ _ _ _ ⟨⟨rfl,rfl⟩,rfl,by assumption,rfl⟩
    | exact ha _ _ _ _ ⟨⟨rfl,rfl⟩,rfl,by assumption⟩
    | exact ha _ _ _ ⟨⟨rfl,rfl⟩,rfl,by assumption⟩

/- HOL4: evaluate$evaluate (s with clock := ck1) env es = (s1,r1) ∧ s1.clock = 0 ∧
  r1 ≠ Rerr (Rabort Rtimeout_error) ∧
  evaluate$evaluate (s with clock := ck2) env es = (s2,r2) ∧ s2.clock = 0 ∧
  r2 ≠ Rerr (Rabort Rtimeout_error) ⇒
  s1 = s2 ∧ r1 = r2 -/
theorem evaluate_clock_0_unique {φ : Type} :
    ∀ (s s1 s2 : semanticPrimitives.state φ) ck1 env es r1 ck2 r2,
    evaluate.evaluate ({ s with clock := ck1 }) env es = (s1,r1) ∧ s1.clock = 0 ∧
      r1 ≠ Rerr (Rabort Rtimeout_error) ∧
      evaluate.evaluate ({ s with clock := ck2 }) env es = (s2,r2) ∧ s2.clock = 0 ∧
      r2 ≠ Rerr (Rabort Rtimeout_error) →
      s1 = s2 ∧ r1 = r2 := by
  rintro s s1 s2 k env es r j q ⟨a,b,c,d,e,f⟩
  rcases Nat.le_total k j with h | h
  · have u := evaluateProps.evaluate_add_to_clock _ _ _ _ _ (j-k) ⟨a,c⟩
    simp [Nat.add_sub_of_le h,d,b] at u
    have v := congrArg semanticPrimitives.state.clock u.1
    simp [e] at v
    rw [← v] at u
    exact ⟨by rw [u.1, ← b],u.2.symm⟩
  · have u := evaluateProps.evaluate_add_to_clock _ _ _ _ _ (k-j) ⟨d,f⟩
    simp [Nat.add_sub_of_le h,a,e] at u
    have v := congrArg semanticPrimitives.state.clock u.1
    simp [b] at v
    rw [← v] at u
    exact ⟨by rw [u.1, ← e],u.2⟩

/- HOL4: do_opapp [cl; arg] = SOME (env,exp) ∧ r ≠ Rerr (Rabort Rtimeout_error) ∧
  (∀(s:'ffi semanticPrimitives$state).
     s.eval_state = NONE ∧ s.refs = refs ∧ s.ptr_eq_oracle = po ⇒
     evaluate$evaluate (s with clock := ck) env [exp] =
       (s with <| clock := 0; refs := refs ++ refs';
                  ptr_eq_oracle := po' |>, r)) ⇒
  closure_ptr_eq cl arg refs po (:'ffi) = po' -/
theorem closure_ptr_eq_thm {φ : Type} [Nonempty φ] :
    ∀ cl arg env exp r refs po ck refs' po',
    do_opapp [cl, arg] = some (env,exp) ∧ r ≠ Rerr (Rabort Rtimeout_error) ∧
      (∀ (s : semanticPrimitives.state φ),
         s.eval_state = none ∧ s.refs = refs ∧ s.ptr_eq_oracle = po →
         evaluate.evaluate ({ s with clock := ck }) env [exp] =
           ({ s with  clock := 0, refs := refs ++ refs',
                      ptr_eq_oracle := po' }, r)) →
      closure_ptr_eq cl arg refs po (itself.the_value : itself φ) = po' := by
  rintro cl arg env e r refs po ck more po' ⟨app,nt,run⟩
  let s : semanticPrimitives.state φ :=
    ⟨0,refs,⟨fun _ x _ _ => .Oracle_return x [],Classical.choice inferInstance,[]⟩,
      0,0,none,po,fun _ => (False,fun _ _ _ => 0)⟩
  let P := fun q => ∃ env e ck more r, do_opapp [cl,arg] = some (env,e) ∧
    r ≠ Rerr (Rabort Rtimeout_error) ∧
    ∀ t : semanticPrimitives.state φ, t.eval_state = none ∧ t.refs = refs ∧ t.ptr_eq_oracle = po →
      evaluate.evaluate {t with clock := ck} env [e] =
        ({t with clock := 0,refs := refs ++ more,ptr_eq_oracle := q},r)
  change SELECT P = po'
  have prop : P (SELECT P) := Classical.epsilon_spec (p := P) ⟨po',env,e,ck,more,r,app,nt,run⟩
  obtain ⟨env',e',k,more',r',app',nt',run'⟩ := prop
  rw [app] at app'
  cases app'
  have u := evaluate_clock_0_unique s _ _ k env [e] r' ck r
    ⟨run' s ⟨rfl,rfl,rfl⟩,rfl,nt',run s ⟨rfl,rfl,rfl⟩,rfl,nt⟩
  exact congrArg semanticPrimitives.state.ptr_eq_oracle u.1

/- HOL4: ∀comp st1 st2. compiler_reach comp st1 st2 ⇒
                 ∀st0. compiler_reach comp st0 st1 ⇒ compiler_reach comp st0 st2 -/
theorem compiler_reach_trans :
    ∀ comp st1 st2, compiler_reach comp st1 st2 →
                     ∀ st0, compiler_reach comp st0 st1 → compiler_reach comp st0 st2 := by
  intro comp s t h u hu
  induction h with
  | refl => exact hu
  | step _ h ih => exact .step ih h

/- HOL4: compiler_closure comp dec st0 cl (:'ffi) ∧ compiler_reach comp st0 st1 ⇒
  compiler_closure comp dec st1 cl (:'ffi) -/
theorem compiler_closure_reach {φ : Type} :
    ∀ comp dec st0 cl st1,
    compiler_closure comp dec st0 cl (itself.the_value : itself φ) ∧ compiler_reach comp st0 st1 →
      compiler_closure comp dec st1 cl (itself.the_value : itself φ) := by
  rintro comp dec s cl t ⟨h,ht⟩ gen i v dv ds ⟨hr,hd⟩
  exact h _ _ _ _ _ ⟨compiler_reach_trans _ _ _ hr _ ht,hd⟩

/- HOL4: compiler_closure comp dec st0 cl (:'ffi) ∧ compiler_reach comp st0 st_v ∧
  data_v st_v ∧ data_v decs_v ∧ dec decs_v = SOME decs ⇒
  ∃k. closure_ptr_eq cl
        (Conv NONE [Conv NONE [nat_to_v gen; nat_to_v id]; st_v; decs_v])
        refs po (:'ffi) = skip_ptr_eq k po -/
theorem compiler_closure_ptr_eq {φ : Type} [Nonempty φ] :
    ∀ comp dec st0 cl st_v decs_v decs gen id refs po,
    compiler_closure comp dec st0 cl (itself.the_value : itself φ) ∧ compiler_reach comp st0 st_v ∧
      data_v st_v ∧ data_v decs_v ∧ dec decs_v = some decs →
      ∃ k, closure_ptr_eq cl
            (Conv none [Conv none [nat_to_v gen, nat_to_v id], st_v, decs_v])
            refs po (itself.the_value : itself φ) = evaluate.skip_ptr_eq k po := by
  rintro comp dec st0 cl st dv ds gen i refs po ⟨hc,hr,hs,hd,hdec⟩
  obtain ⟨env,e,happ,run⟩ := hc gen i st dv ds ⟨hr,hs,hd,hdec⟩
  obtain ⟨ck,more,q,r,eval,ok⟩ := run refs po
  have nt : r ≠ Rerr (Rabort Rtimeout_error) := by
    split at ok
    · rw [ok]; simp
    · obtain ⟨_,_,rfl,_⟩ := ok; simp
  let s : semanticPrimitives.state φ :=
    ⟨0,refs,⟨fun _ x _ _ => .Oracle_return x [],Classical.choice inferInstance,[]⟩,
      0,0,none,po,fun _ => (False,fun _ _ _ => 0)⟩
  rw [closure_ptr_eq_thm _ _ _ _ _ _ _ _ _ _ ⟨happ,nt,eval⟩]
  exact (evaluate_eval_state_NONE_ptr_eq.1 _ _ _ _ _ ⟨eval s ⟨rfl,rfl,rfl⟩,rfl⟩).2

end evalSemProps
