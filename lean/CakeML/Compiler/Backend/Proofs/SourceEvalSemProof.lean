import CakeML.Semantics.SemanticPrimitives
import CakeML.Semantics.Evaluate
import CakeML.Semantics.Semantics
import CakeML.Compiler.Backend.Semantics.EvalSem
import CakeML.Compiler.Backend.Semantics.EvalSemProps
import CakeML.Aux.M8PartC.Simulate

noncomputable section
open Classical
namespace source_eval_semProof
open HOL ast semanticPrimitives

open evalSem (eval_decs_state compiler_closure EvalPending EvalRun)
/- HOL4: Definition eval_state_ok_def:
  eval_state_ok (r:evalSem$eval_decs_state) (es:source_eval_state) (:'ffi) ⇔
    es.decode_decs = r.decode_decs ∧
    es.env_id_counter = r.env_id_counter ∧
    ¬es.initialised ∧ es.history = [] ∧
    es.init_ok = (λst cl. st = r.compiler_state ∧
                          evalSem$compiler_closure r.compiler r.decode_decs
                            r.compiler_state cl (:'ffi)) ∧
    data_v r.compiler_state ∧
    (∀id st_v decs st bs ws.
       r.compiler (id,st_v,decs) = SOME (st,bs,ws) ⇒ data_v st)
End -/
def eval_state_ok {φ : Type} (r : eval_decs_state) (es : source_eval_state) (t : itself φ) :=
  es.decode_decs = r.decode_decs ∧ es.env_id_counter = r.env_id_counter ∧
  ¬ es.initialised ∧ es.history = [] ∧
  es.init_ok = (fun st cl => st = r.compiler_state ∧ compiler_closure r.compiler r.decode_decs r.compiler_state cl t) ∧
  data_v r.compiler_state ∧
  ∀ i x ds st bs ws, r.compiler (i,x,ds) = some (st,bs,ws) → data_v st
/- HOL4: Definition to_evalSem_ok_def:
  to_evalSem_ok (r:evalSem$eval_decs_state option) (s:'ffi semanticPrimitives$state) ⇔
    case (r,s.eval_state) of
    | (NONE,NONE) => T
    | (SOME r,SOME es) => eval_state_ok r es (:'ffi)
    | _ => F
End -/
def to_evalSem_ok {φ : Type} (r : Option eval_decs_state) (s : state φ) :=
  OPTREL (fun x es => eval_state_ok x es (itself.the_value : itself φ)) r s.eval_state
/- HOL4: Definition to_evalSem_def:
  to_evalSem (r:evalSem$eval_decs_state option) (s:'ffi semanticPrimitives$state) =
    <| clock := s.clock
     ; refs := s.refs
     ; ffi := s.ffi
     ; next_type_stamp := s.next_type_stamp
     ; next_exn_stamp := s.next_exn_stamp
     ; eval_state := OPTION_MAP evalSem$EvalPending r
     ; ptr_eq_oracle := s.ptr_eq_oracle |> : 'ffi evalSem$state
End -/
def to_evalSem {φ : Type} (r : Option eval_decs_state) (s : state φ) : evalSem.state φ :=
  ⟨s.clock,s.refs,s.ffi,s.next_type_stamp,s.next_exn_stamp,r.map EvalPending,s.ptr_eq_oracle⟩
/- HOL4: Definition hist_state_def:
  hist_state (r:evalSem$eval_decs_state) st [] = SOME st ∧
  hist_state r st (((id,decs_v):(num # num) # v)::h) =
    case r.decode_decs decs_v of
    | NONE => NONE
    | SOME decs =>
      case r.compiler (id,st,decs) of
      | NONE => NONE
      | SOME (st1,_,_) => hist_state r st1 h
End -/
def hist_state (r : eval_decs_state) (st : v) : List ((Nat × Nat) × v) → Option v
  | [] => some st
  | (i,d)::h => (r.decode_decs d).bind fun ds =>
      (r.compiler (i,st,ds)).bind fun x => hist_state r x.1 h
/- HOL4: Definition compiler_oracle_def:
  compiler_oracle (r:evalSem$eval_decs_state) (:'ffi) (init,h,(id,decs_v)) =
    ((init ∧
      ∃st decs st1 bs ws.
        hist_state r r.compiler_state h = SOME st ∧
        r.decode_decs decs_v = SOME decs ∧
        r.compiler (id,st,decs) = SOME (st1,bs,ws)),
     λcl refs po.
       case (init,hist_state r r.compiler_state h) of
       | (T,SOME st) =>
           (@k. skip_ptr_eq k po =
                evalSem$closure_ptr_eq cl
                  (Conv NONE [Conv NONE [nat_to_v (FST id); nat_to_v (SND id)];
                              st; decs_v]) refs po (:'ffi))
       | _ => 0)
End -/
def compiler_oracle {φ : Type} (r : eval_decs_state) (t : itself φ)
    (a : Prop × List ((Nat × Nat) × v) × (Nat × Nat) × v) :
    Prop × (v → store v → (Nat → Nat → Prop) → Nat) :=
  let (init,h,i,d) := a
  ((init ∧ ∃ st ds st1 bs ws, hist_state r r.compiler_state h = some st ∧
    r.decode_decs d = some ds ∧ r.compiler (i,st,ds) = some (st1,bs,ws)),
   fun cl refs po =>
    if init then
      match hist_state r r.compiler_state h with
      | none => 0
      | some st => SELECT fun k => evaluate.skip_ptr_eq k po =
          evalSem.closure_ptr_eq cl (Conv none [Conv none [nat_to_v i.1,nat_to_v i.2],st,d]) refs po t
    else 0)
/- HOL4: Definition to_es_def:
  to_es (r:evalSem$eval_decs_state) (es:source_eval_state) =
    if es.initialised then
      evalSem$EvalRun
        (r with <| compiler_state :=
                     THE (hist_state r r.compiler_state es.history);
                   env_id_counter := es.env_id_counter;
                   closure := es.closure |>)
    else evalSem$EvalPending (r with env_id_counter := es.env_id_counter)
End -/
def to_es (r : eval_decs_state) (es : source_eval_state) :=
  if es.initialised then
    EvalRun {r with compiler_state := THE (hist_state r r.compiler_state es.history),
                    env_id_counter := es.env_id_counter, closure := es.closure}
  else EvalPending {r with env_id_counter := es.env_id_counter}
/- HOL4: Definition sim_es_def:
  sim_es (r:evalSem$eval_decs_state option) es =
    case r of NONE => NONE | SOME r => OPTION_MAP (to_es r) es
End -/
def sim_es (r : Option eval_decs_state) (es : Option source_eval_state) :=
  r.bind fun x => es.map (to_es x)
/- HOL4: Definition sim_state_def:
  sim_state (r:evalSem$eval_decs_state option) (s:'ffi semanticPrimitives$state) =
    <| clock := s.clock
     ; refs := s.refs
     ; ffi := s.ffi
     ; next_type_stamp := s.next_type_stamp
     ; next_exn_stamp := s.next_exn_stamp
     ; eval_state := sim_es r s.eval_state
     ; ptr_eq_oracle := s.ptr_eq_oracle |> : 'ffi evalSem$state
End -/
def sim_state {φ : Type} (r : Option eval_decs_state) (s : state φ) : evalSem.state φ :=
  {to_evalSem r s with eval_state := sim_es r s.eval_state}
/- HOL4: Definition sim_ok_def:
  sim_ok (r:evalSem$eval_decs_state option) (s:'ffi semanticPrimitives$state) ⇔
    case (r,s.eval_state) of
    | (NONE,NONE) => T
    | (SOME r,SOME es) =>
        es.decode_decs = r.decode_decs ∧
        es.init_ok = (λst cl. st = r.compiler_state ∧
                              evalSem$compiler_closure r.compiler r.decode_decs
                                r.compiler_state cl (:'ffi)) ∧
        data_v r.compiler_state ∧
        (∀id st_v decs st bs ws.
           r.compiler (id,st_v,decs) = SOME (st,bs,ws) ⇒ data_v st) ∧
        s.eval_oracle = compiler_oracle r (:'ffi) ∧
        (¬es.initialised ⇒ es.history = []) ∧
        (es.initialised ⇒
         evalSem$compiler_closure r.compiler r.decode_decs r.compiler_state
           es.closure (:'ffi)) ∧
        (∃st. hist_state r r.compiler_state es.history = SOME st)
    | _ => F
End -/
def sim_ok {φ : Type} (r : Option eval_decs_state) (s : state φ) : Prop :=
  let t : itself φ := .the_value
  match r,s.eval_state with
  | none,none => True
  | some x,some es =>
    es.decode_decs = x.decode_decs ∧
    es.init_ok = (fun st cl => st = x.compiler_state ∧ compiler_closure x.compiler x.decode_decs x.compiler_state cl t) ∧
    data_v x.compiler_state ∧
    (∀ i y ds st bs ws, x.compiler (i,y,ds) = some (st,bs,ws) → data_v st) ∧
    s.eval_oracle = compiler_oracle x t ∧ (¬ es.initialised → es.history = []) ∧
    (es.initialised → compiler_closure x.compiler x.decode_decs x.compiler_state es.closure t) ∧
    ∃ st, hist_state x x.compiler_state es.history = some st
  | _,_ => False
/- HOL4: Definition init_mono_def:
  init_mono (s:'ffi semanticPrimitives$state) (s':'ffi semanticPrimitives$state) ⇔
    ∀es. s.eval_state = SOME es ∧ es.initialised ⇒
         ∃es'. s'.eval_state = SOME es' ∧ es'.initialised
End -/
def init_mono {φ : Type} (s t : state φ) :=
  ∀ es, s.eval_state = some es ∧ es.initialised → ∃ et, t.eval_state = some et ∧ et.initialised

/- HOL4: (to_evalSem r s).clock = s.clock ∧
  (to_evalSem r s).refs = s.refs ∧
  (to_evalSem r s).ffi = s.ffi ∧
  (to_evalSem r s).next_type_stamp = s.next_type_stamp ∧
  (to_evalSem r s).next_exn_stamp = s.next_exn_stamp ∧
  (to_evalSem r s).eval_state = OPTION_MAP evalSem$EvalPending r ∧
  (to_evalSem r s).ptr_eq_oracle = s.ptr_eq_oracle -/
theorem to_evalSem_simps {φ : Type} :
    ∀ r (s : state φ),
    (to_evalSem r s).clock = s.clock ∧
      (to_evalSem r s).refs = s.refs ∧
      (to_evalSem r s).ffi = s.ffi ∧
      (to_evalSem r s).next_type_stamp = s.next_type_stamp ∧
      (to_evalSem r s).next_exn_stamp = s.next_exn_stamp ∧
      (to_evalSem r s).eval_state = OPTION_MAP evalSem.EvalPending r ∧
      (to_evalSem r s).ptr_eq_oracle = s.ptr_eq_oracle := by
  intros; repeat' first | rfl | constructor

/- HOL4: (to_evalSem r s with clock := k) = to_evalSem r (s with clock := k) ∧
  (to_evalSem r s with refs := rs) = to_evalSem r (s with refs := rs) ∧
  (to_evalSem r s with <| refs := rs; ffi := f |>) =
    to_evalSem r (s with <| refs := rs; ffi := f |>) ∧
  (to_evalSem r s with ptr_eq_oracle := po) =
    to_evalSem r (s with ptr_eq_oracle := po) ∧
  (to_evalSem r s with next_type_stamp := n) =
    to_evalSem r (s with next_type_stamp := n) ∧
  (to_evalSem r s with next_exn_stamp := n) =
    to_evalSem r (s with next_exn_stamp := n) ∧
  evalSem$dec_clock (to_evalSem r s) = to_evalSem r (evaluate$dec_clock s) -/
theorem to_evalSem_updates {φ ψ : Type} :
    ∀ r (s : state φ) k rs (f : ffi.ffi_state ψ) po n,
    ({ to_evalSem r s with clock := k }) = to_evalSem r ({ s with clock := k }) ∧
      ({ to_evalSem r s with refs := rs }) = to_evalSem r ({ s with refs := rs }) ∧
      ({ to_evalSem r s with refs := rs, ffi := f } : evalSem.state ψ) =
        to_evalSem r ({ s with refs := rs, ffi := f } : state ψ) ∧
      ({ to_evalSem r s with ptr_eq_oracle := po }) =
        to_evalSem r ({ s with ptr_eq_oracle := po }) ∧
      ({ to_evalSem r s with next_type_stamp := n }) =
        to_evalSem r ({ s with next_type_stamp := n }) ∧
      ({ to_evalSem r s with next_exn_stamp := n }) =
        to_evalSem r ({ s with next_exn_stamp := n }) ∧
      evalSem.dec_clock (to_evalSem r s) = to_evalSem r (evaluate.dec_clock s) := by
  intros; repeat' first | rfl | constructor

/- HOL4: to_evalSem_ok r (s with ptr_eq_oracle := po) = to_evalSem_ok r s ∧
  to_evalSem_ok r (s with eval_oracle := eo) = to_evalSem_ok r s -/
theorem to_evalSem_ok_ptr_eq_oracle {φ : Type} :
    ∀ r (s : state φ) po eo,
    to_evalSem_ok r ({ s with ptr_eq_oracle := po }) = to_evalSem_ok r s ∧
      to_evalSem_ok r ({ s with eval_oracle := eo }) = to_evalSem_ok r s := by
  intros; repeat' first | rfl | constructor

/- HOL4: semanticPrimitives$do_eval_init vs NONE = NONE ∧
  semanticPrimitives$do_eval vs NONE = NONE ∧
  evalSem$do_eval_init vs NONE (:'ffi) = NONE ∧
  evalSem$do_eval_fail vs NONE = NONE ∧
  evalSem$do_eval vs NONE = NONE -/
theorem do_eval_NONE {φ : Type} :
    ∀ vs,
    semanticPrimitives.do_eval_init vs none = none ∧
      semanticPrimitives.do_eval vs none = none ∧
      evalSem.do_eval_init vs none (itself.the_value : itself φ) = none ∧
      evalSem.do_eval_fail vs none = none ∧
      evalSem.do_eval vs none = none := by
  intro vs
  simp [do_eval_init, do_eval, evalSem.do_eval_init, evalSem.do_eval_fail, evalSem.do_eval]

/- HOL4: (∀(s:'ffi semanticPrimitives$state) env es s' r.
     evaluate$evaluate s env es = (s',r) ∧ s.eval_state = NONE ⇒
     s'.eval_state = NONE ∧
     evalSem$evaluate (to_evalSem NONE s) env es = (to_evalSem NONE s',r)) ∧
  (∀(s:'ffi semanticPrimitives$state) env v pes err_v s' r.
     evaluate$evaluate_match s env v pes err_v = (s',r) ∧ s.eval_state = NONE ⇒
     s'.eval_state = NONE ∧
     evalSem$evaluate_match (to_evalSem NONE s) env v pes err_v =
       (to_evalSem NONE s',r)) ∧
  (∀(s:'ffi semanticPrimitives$state) env ds s' r.
     evaluate$evaluate_decs s env ds = (s',r) ∧ s.eval_state = NONE ⇒
     s'.eval_state = NONE ∧
     evalSem$evaluate_decs (to_evalSem NONE s) env ds = (to_evalSem NONE s',r)) -/
theorem evaluate_to_evalSem_NONE {φ : Type} :
    (∀ (s : semanticPrimitives.state φ) env es s' r,
         evaluate.evaluate s env es = (s',r) ∧ s.eval_state = none →
         s'.eval_state = none ∧
         evalSem.evaluate (to_evalSem none s) env es = (to_evalSem none s',r)) ∧
      (∀ (s : semanticPrimitives.state φ) env v pes err_v s' r,
         evaluate.evaluate_match s env v pes err_v = (s',r) ∧ s.eval_state = none →
         s'.eval_state = none ∧
         evalSem.evaluate_match (to_evalSem none s) env v pes err_v =
           (to_evalSem none s',r)) ∧
      (∀ (s : semanticPrimitives.state φ) env ds s' r,
         evaluate.evaluate_decs s env ds = (s',r) ∧ s.eval_state = none →
         s'.eval_state = none ∧
         evalSem.evaluate_decs (to_evalSem none s) env ds = (to_evalSem none s',r)) := by
  have H := Aux.M8PartC.simulate (φ := φ) (E := fun _ => none) (J := fun es _ => es = none) (safe := True) ?_ ?_
  · refine ⟨?_,?_,?_⟩
    · rintro s env es t r ⟨h,hn⟩
      have u := H.1 s env es hn (.inl trivial)
      rw [h] at u; exact ⟨u.1,u.2.2⟩
    · rintro s env x pes err t r ⟨h,hn⟩
      have u := H.2.1 s env x pes err hn (.inl trivial)
      rw [h] at u; exact ⟨u.1,u.2.2⟩
    · rintro s env ds t r ⟨h,hn⟩
      have u := H.2.2 s env ds hn (.inl trivial)
      rw [h] at u; exact ⟨u.1,u.2.2⟩
  · intro vs t hn _
    have a : Aux.M8PartC.srcEval vs t = (t, Rerr (Rabort Rtype_error)) := by
      simp [Aux.M8PartC.srcEval, evaluate.do_eval_res, hn, do_eval_init, do_eval]
    have b (u : evalSem.state φ) (hu : u.eval_state = none) :
        Aux.M8PartC.applyOp Eval vs u = (u, Rerr (Rabort Rtype_error)) := by
      simp [Aux.M8PartC.applyOp, evalSem.do_eval_res, hu, evalSem.do_eval_init, evalSem.do_eval,
        evalSem.do_eval_fail]
    rw [a, b _ rfl]
    exact Aux.M8PartC.images_leaf _ _ hn
  · intro t env n hn
    rw [evaluate.evaluate_decs, evalSem.evaluate_decs, hn]
    exact Aux.M8PartC.images_leaf _ _ hn

/- HOL4: s.eval_state = NONE ⇒
  evalSem$semantics_determ (to_evalSem NONE s) env prog =
  semantics$semantics_determ s env prog -/
theorem semantics_determ_to_evalSem_NONE {φ : Type} :
    ∀ (s : state φ) env prog,
    s.eval_state = none →
      evalSem.semantics_determ (to_evalSem none s) env prog =
      semantics.semantics_determ s env prog := by
  intro s env p h
  have eq (k) : evalSem.evaluate_prog_with_clock (to_evalSem none s) env k p =
      semantics.evaluate_prog_with_clock s env k p := by
    obtain ⟨t,r,he⟩ : ∃ t r, evaluate.evaluate_decs {s with clock := k} env p = (t,r) := ⟨_,_,rfl⟩
    have ht := (evaluate_to_evalSem_NONE.2.2 _ _ _ _ _ ⟨he,h⟩).2
    unfold evalSem.evaluate_prog_with_clock semantics.evaluate_prog_with_clock
    rw [he]
    change (match evalSem.evaluate_decs (to_evalSem none {s with clock := k}) env p with
      | (u,r) => (u.ffi,r)) = _
    rw [ht]
    rfl
  funext b
  cases b <;> simp only [evalSem.semantics_determ, semantics.semantics_determ, eq] <;> rfl

/- HOL4: sim_es r NONE = NONE -/
theorem sim_es_NONE :
    ∀ r,
    sim_es r none = none := by
  intro r
  cases r <;> rfl

/- HOL4: (sim_state r s).clock = s.clock ∧
  (sim_state r s).refs = s.refs ∧
  (sim_state r s).ffi = s.ffi ∧
  (sim_state r s).next_type_stamp = s.next_type_stamp ∧
  (sim_state r s).next_exn_stamp = s.next_exn_stamp ∧
  (sim_state r s).eval_state = sim_es r s.eval_state ∧
  (sim_state r s).ptr_eq_oracle = s.ptr_eq_oracle -/
theorem sim_state_simps {φ : Type} :
    ∀ r (s : state φ),
    (sim_state r s).clock = s.clock ∧
      (sim_state r s).refs = s.refs ∧
      (sim_state r s).ffi = s.ffi ∧
      (sim_state r s).next_type_stamp = s.next_type_stamp ∧
      (sim_state r s).next_exn_stamp = s.next_exn_stamp ∧
      (sim_state r s).eval_state = sim_es r s.eval_state ∧
      (sim_state r s).ptr_eq_oracle = s.ptr_eq_oracle := by
  intros; repeat' first | rfl | constructor

/- HOL4: (sim_state r s with clock := k) = sim_state r (s with clock := k) ∧
  (sim_state r s with refs := rs) = sim_state r (s with refs := rs) ∧
  (sim_state r s with <| refs := rs; ffi := f |>) =
    sim_state r (s with <| refs := rs; ffi := f |>) ∧
  (sim_state r s with ptr_eq_oracle := po) =
    sim_state r (s with ptr_eq_oracle := po) ∧
  (sim_state r s with next_type_stamp := n) =
    sim_state r (s with next_type_stamp := n) ∧
  (sim_state r s with next_exn_stamp := n) =
    sim_state r (s with next_exn_stamp := n) ∧
  (sim_state r s with eval_state := sim_es r es) =
    sim_state r (s with eval_state := es) ∧
  evalSem$dec_clock (sim_state r s) = sim_state r (evaluate$dec_clock s) -/
theorem sim_state_updates {φ ψ : Type} :
    ∀ r (s : state φ) k rs (f : ffi.ffi_state ψ) po n es,
    ({ sim_state r s with clock := k }) = sim_state r ({ s with clock := k }) ∧
      ({ sim_state r s with refs := rs }) = sim_state r ({ s with refs := rs }) ∧
      ({ sim_state r s with refs := rs, ffi := f } : evalSem.state ψ) =
        sim_state r ({ s with refs := rs, ffi := f } : state ψ) ∧
      ({ sim_state r s with ptr_eq_oracle := po }) =
        sim_state r ({ s with ptr_eq_oracle := po }) ∧
      ({ sim_state r s with next_type_stamp := n }) =
        sim_state r ({ s with next_type_stamp := n }) ∧
      ({ sim_state r s with next_exn_stamp := n }) =
        sim_state r ({ s with next_exn_stamp := n }) ∧
      ({ sim_state r s with eval_state := sim_es r es }) =
        sim_state r ({ s with eval_state := es }) ∧
      evalSem.dec_clock (sim_state r s) = sim_state r (evaluate.dec_clock s) := by
  intros; repeat' first | rfl | constructor

/- HOL4: sim_ok r ((s:'ffi semanticPrimitives$state) with clock := k) = sim_ok r s ∧
  sim_ok r (s with refs := rs) = sim_ok r s ∧
  sim_ok r (s with ffi := (f:'ffi ffi_state)) = sim_ok r s ∧
  sim_ok r (s with <| refs := rs; ffi := (f:'ffi ffi_state) |>) = sim_ok r s ∧
  sim_ok r (s with ptr_eq_oracle := po) = sim_ok r s ∧
  sim_ok r (s with next_type_stamp := n) = sim_ok r s ∧
  sim_ok r (s with next_exn_stamp := n) = sim_ok r s ∧
  sim_ok r (evaluate$dec_clock s) = sim_ok r s -/
theorem sim_ok_updates {φ : Type} :
    ∀ r (s : state φ) k rs (f : ffi.ffi_state φ) po n,
    sim_ok r ({ s with clock := k }) = sim_ok r s ∧
      sim_ok r ({ s with refs := rs }) = sim_ok r s ∧
      sim_ok r ({ s with ffi := f }) = sim_ok r s ∧
      sim_ok r ({ s with refs := rs, ffi := f }) = sim_ok r s ∧
      sim_ok r ({ s with ptr_eq_oracle := po }) = sim_ok r s ∧
      sim_ok r ({ s with next_type_stamp := n }) = sim_ok r s ∧
      sim_ok r ({ s with next_exn_stamp := n }) = sim_ok r s ∧
      sim_ok r (evaluate.dec_clock s) = sim_ok r s := by
  intros; repeat' first | rfl | constructor

/- HOL4: ∀h st.
    hist_state r st (h ++ [(id,decs_v)]) =
    case hist_state r st h of
    | NONE => NONE
    | SOME st1 =>
      case r.decode_decs decs_v of
      | NONE => NONE
      | SOME decs =>
        case r.compiler (id,st1,decs) of
        | NONE => NONE
        | SOME (st2,_,_) => SOME st2 -/
theorem hist_state_snoc :
    ∀ (r : eval_decs_state) id decs_v,
    ∀ h st,
        hist_state r st (h ++ [(id,decs_v)]) =
        match hist_state r st h with
        | none => none
        | some st1 =>
          match r.decode_decs decs_v with
          | none => none
          | some decs =>
            match r.compiler (id,st1,decs) with
            | none => none
            | some (st2,_,_) => some st2 := by
  intro r i v h
  induction h with
  | nil =>
    intro st
    simp [hist_state]
    cases r.decode_decs v <;> simp
    split <;> simp_all
  | cons p h ih =>
    intro st
    rcases p with ⟨a,b⟩
    simp only [List.cons_append, hist_state]
    cases r.decode_decs b with
    | none => rfl
    | some ds => simp only [Option.bind_some]; cases r.compiler (a,st,ds) <;> simp [ih]

/- HOL4: ∀h st st1.
    (∀id st_v decs st bs ws.
       r.compiler (id,st_v,decs) = SOME (st,bs,ws) ⇒ data_v st) ∧
    data_v st ∧ hist_state r st h = SOME st1 ⇒ data_v st1 -/
theorem hist_state_data_v :
    ∀ (r : eval_decs_state),
    ∀ h st st1,
        (∀ id st_v decs st bs ws,
           r.compiler (id,st_v,decs) = some (st,bs,ws) → data_v st) ∧
        data_v st ∧ hist_state r st h = some st1 → data_v st1 := by
  intro r h
  induction h with
  | nil => simp [hist_state]
  | cons p h ih =>
    rintro s t ⟨H,hs,ht⟩
    rcases p with ⟨i,v⟩
    simp only [hist_state, Option.bind_eq_some_iff] at ht
    obtain ⟨ds,_,⟨u,b,w⟩,he,hu⟩ := ht
    exact ih u t ⟨H,H _ _ _ _ _ _ he,hu⟩

/- HOL4: ∀h st st1.
    hist_state r st h = SOME st1 ⇒ evalSem$compiler_reach r.compiler st st1 -/
theorem hist_state_reach :
    ∀ (r : eval_decs_state),
    ∀ h st st1,
        hist_state r st h = some st1 → evalSem.compiler_reach r.compiler st st1 := by
  intro r h
  induction h with
  | nil => intro s t h; cases h; exact .refl
  | cons p h ih =>
    intro s t ht
    rcases p with ⟨i,v⟩
    simp only [hist_state, Option.bind_eq_some_iff] at ht
    obtain ⟨ds,_,⟨u,b,w⟩,he,hu⟩ := ht
    exact evalSemProps.compiler_reach_trans _ _ _ (ih u t hu) _ (.step .refl he)

/- HOL4: sim_ok r (s:'ffi semanticPrimitives$state) ⇒
  evalSem$do_eval_init vs (sim_es r s.eval_state) (:'ffi) =
    sim_es r (do_eval_init vs s.eval_state) ∧
  ∀es. do_eval_init vs s.eval_state = SOME es ⇒
       sim_ok r (s with eval_state := SOME es) -/
theorem do_eval_init_sim {φ : Type} :
    ∀ r (s : state φ) vs,
    sim_ok r (s : semanticPrimitives.state φ) →
      evalSem.do_eval_init vs (sim_es r s.eval_state) (itself.the_value : itself φ) =
        sim_es r (do_eval_init vs s.eval_state) ∧
      ∀ es, do_eval_init vs s.eval_state = some es →
           sim_ok r ({ s with eval_state := some es }) := by
  intro r s vs h
  cases r with
  | none =>
    cases he : s.eval_state <;>
      simp [sim_ok, he, sim_es, evalSem.do_eval_init, do_eval_init] at h ⊢
  | some x =>
    cases he : s.eval_state with
    | none => simp [sim_ok,he] at h
    | some z =>
      simp only [sim_ok,he] at h
      obtain ⟨dec,ini,dat,step,oracle,hist,cl,st⟩ := h
      by_cases hi : z.initialised
      · simp only [sim_es,Option.bind_some, Option.map_some,to_es,if_pos hi]
        simp [evalSem.do_eval_init,do_eval_init]
        split <;> simp [hi]
      · have hz := hist hi
        simp only [sim_es,Option.bind_some,Option.map_some,to_es,if_neg hi]
        unfold do_eval_init
        split
        · rename_i v c
          simp [evalSem.do_eval_init,hi,ini]
          split <;> simp_all [to_es,sim_ok,hist_state,THE]
          exact step
        · rename_i hn
          unfold evalSem.do_eval_init
          split <;> simp_all

/- HOL4: sim_ok r (s:'ffi semanticPrimitives$state) ∧ do_eval_res vs s = (s1,res) ∧
  res ≠ Rerr (Rabort Rtype_error) ⇒
  (∀v. res = Rval (INL v) ⇒
       s1 = s with ptr_eq_oracle :=
              evalSem$eval_fail_ptr_eq vs (sim_es r s.eval_state) s.refs
                s.ptr_eq_oracle (:'ffi) ∧
       evalSem$do_eval_fail vs (sim_es r s.eval_state) = SOME v) ∧
  (∀env1 decs. res = Rval (INR (env1,decs)) ⇒
     evalSem$do_eval_fail vs (sim_es r s.eval_state) = NONE ∧
     evalSem$do_eval_res vs (sim_state r s) =
       (sim_state r s1,Rval (env1,decs)) ∧
     sim_ok r s1 ∧
     (∃es1. s1.eval_state = SOME es1 ∧ es1.initialised) ∧
     (∃pe. s.eval_state = SOME pe ∧ pe.initialised) ∧
     ∀x. evalSem$eval_result (sim_es r s.eval_state) x =
         Conv NONE [x; Litv (StrLit «»)]) ∧
  (∀e. res ≠ Rerr e) -/
set_option maxHeartbeats 2000000 in
theorem do_eval_res_sim {φ : Type} :
    ∀ r (s : state φ) vs s1 res,
    sim_ok r (s : semanticPrimitives.state φ) ∧ evaluate.do_eval_res vs s = (s1,res) ∧
      res ≠ Rerr (Rabort Rtype_error) →
      (∀ v, res = Rval (Sum.inl v) →
           s1 = { s with ptr_eq_oracle :=
                  (evalSem.eval_fail_ptr_eq vs (sim_es r s.eval_state) s.refs
                    s.ptr_eq_oracle (itself.the_value : itself φ)) } ∧
           evalSem.do_eval_fail vs (sim_es r s.eval_state) = some v) ∧
      (∀ env1 decs, res = Rval (Sum.inr (env1,decs)) →
         evalSem.do_eval_fail vs (sim_es r s.eval_state) = none ∧
         evalSem.do_eval_res vs (sim_state r s) =
           (sim_state r s1,Rval (env1,decs)) ∧
         sim_ok r s1 ∧
         (∃ es1, s1.eval_state = some es1 ∧ es1.initialised) ∧
         (∃ pe, s.eval_state = some pe ∧ pe.initialised) ∧
         ∀ x, evalSem.eval_result (sim_es r s.eval_state) x =
             Conv none [x, Litv (StrLit (mlstring.mlit ""))]) ∧
      (∀ e, res ≠ Rerr e) := by
  rintro r s vs t res ⟨hs,he,ne⟩
  haveI : Nonempty φ := ⟨s.ffi.ffi_state⟩
  cases hz : s.eval_state with
  | none => simp [evaluate.do_eval_res, do_eval, hz] at he; cases he.2; contradiction
  | some z =>
    cases r with
    | none => simp [sim_ok,hz] at hs
    | some r =>
      simp only [sim_ok,hz] at hs
      obtain ⟨hd,hi,dat,step,ho,hist,cl,st,hst⟩ := hs
      have ds := hist_state_data_v r _ _ _ ⟨step,dat,hst⟩
      rw [evaluate.do_eval_res, hz,do_eval.eq_def] at he
      dsimp only at he
      by_cases shape : ∃ env i dv, vs = [Env env i,dv]
      · obtain ⟨env,i,dv,rfl⟩ := shape
        dsimp only at he

        rw [hd] at he
        cases hdec : r.decode_decs dv with
        | none => simp [hdec] at he; exact absurd he.2.symm ne
        | some decs =>
          by_cases dvok : data_v dv
          · simp only [hdec, if_pos dvok, ho, compiler_oracle, hst] at he
            by_cases init : z.initialised
            · cases hc : r.compiler (i,st,decs) with
              | none =>
                simp [init,hdec,hc] at he
                obtain ⟨rfl,rfl⟩ := he
                simp [sim_es,to_es,init,hst,THE,evalSem.do_eval_fail,evalSem.do_eval_run,
                  hdec,hc,dvok,ds,evalSem.eval_fail_ptr_eq]
                refine ⟨?_,ho.symm⟩
                obtain ⟨k,hk⟩ := evalSemProps.compiler_closure_ptr_eq (φ := φ) _ _ _ _ _ _ _ i.1 i.2
                  s.refs s.ptr_eq_oracle ⟨cl init,hist_state_reach _ _ _ _ hst,ds,dvok,hdec⟩
                exact Classical.epsilon_spec (p := fun k => evaluate.skip_ptr_eq k s.ptr_eq_oracle =
                  evalSem.closure_ptr_eq z.closure (Conv none [Conv none [nat_to_v i.1,nat_to_v i.2],st,dv])
                    s.refs s.ptr_eq_oracle (itself.the_value : itself φ)) ⟨k,hk.symm⟩
              | some out =>
                rcases out with ⟨st',bs,ws⟩
                have data' := step _ _ _ _ _ _ hc
                have sn := hist_state_snoc r i dv z.history r.compiler_state
                simp [hst,hdec,hc] at sn
                simp [init,hdec,hc] at he
                obtain ⟨rfl,rfl⟩ := he
                simp [sim_es,to_es,init,hst,THE,evalSem.do_eval_fail,evalSem.do_eval_run,
                  hdec,hc,dvok,ds,data',evalSem.eval_result,sim_state,to_evalSem,hz,
                  evalSem.do_eval_res,evalSem.do_eval,evalSem.add_decs_generation,sn,
                  sim_ok,hd,hi,dat,ho,cl init]
                exact fun a b => step (a,b)
            · simp [init] at he
              obtain ⟨rfl,rfl⟩ := he
              simp [sim_es,to_es,init,evalSem.do_eval_fail,evalSem.eval_fail_ptr_eq,
                evaluate.skip_ptr_eq,hz]
              refine ⟨?_,ho.symm⟩
              funext n
              by_cases hn : 0 = n
              · subst n; simp [UPDATE]; funext j; simp [misc.shift_seq]
              · simp [UPDATE,hn]
          · simp [hdec,dvok] at he; exact absurd he.2.symm ne
      · have bad : do_eval vs (some z) = none := by
          rw [do_eval.eq_def]
          dsimp only
          split
          · exact False.elim (shape ⟨_,_,_,rfl⟩)
          · rfl
        rw [do_eval.eq_def] at bad
        dsimp only at bad
        rw [bad] at he
        cases he
        contradiction

/- HOL4: sim_ok r (s:'ffi semanticPrimitives$state) ⇒
  evalSem$declare_env (sim_es r s.eval_state) env =
    OPTION_MAP (λ(x,es). (x,sim_es r es)) (declare_env s.eval_state env) ∧
  ∀x es. declare_env s.eval_state env = SOME (x,es) ⇒
         sim_ok r (s with eval_state := es) ∧
         ∀es0. s.eval_state = SOME es0 ∧ es0.initialised ⇒
               ∃es1. es = SOME es1 ∧ es1.initialised -/
theorem declare_env_sim {φ : Type} :
    ∀ r (s : state φ) env,
    sim_ok r (s : semanticPrimitives.state φ) →
      evalSem.declare_env (sim_es r s.eval_state) env =
        OPTION_MAP (fun (x,es) => (x,sim_es r es)) (declare_env s.eval_state env) ∧
      ∀ x es, declare_env s.eval_state env = some (x,es) →
             sim_ok r ({ s with eval_state := es }) ∧
             ∀ es0, s.eval_state = some es0 ∧ es0.initialised →
                   ∃ es1, es = some es1 ∧ es1.initialised := by
  intro r s env h
  cases he : s.eval_state with
  | none =>
    cases r <;> simp [evalSem.declare_env, sim_es, declare_env, OPTION_MAP]
  | some es =>
    cases r with
    | none => simp [sim_ok,he] at h
    | some x =>
      by_cases init : es.initialised <;>
        simp [sim_ok,he,init,evalSem.declare_env, sim_es, to_es, declare_env, OPTION_MAP] at h ⊢ <;>
        exact h

/- HOL4: sim_ok r (s:'ffi semanticPrimitives$state) ∧ p = SOME pe ∧ pe.initialised ∧
  s.eval_state = SOME es ∧ es.initialised ⇒
  evalSem$reset_env_generation (sim_es r p) (sim_es r s.eval_state) =
    sim_es r (reset_env_generation p s.eval_state) ∧
  sim_ok r (s with eval_state := reset_env_generation p s.eval_state) ∧
  ∃es1. reset_env_generation p s.eval_state = SOME es1 ∧ es1.initialised -/
theorem reset_env_generation_sim {φ : Type} :
    ∀ r (s : state φ) p (pe es : source_eval_state),
    sim_ok r (s : semanticPrimitives.state φ) ∧ p = some pe ∧ pe.initialised ∧
      s.eval_state = some es ∧ es.initialised →
      evalSem.reset_env_generation (sim_es r p) (sim_es r s.eval_state) =
        sim_es r (reset_env_generation p s.eval_state) ∧
      sim_ok r ({ s with eval_state := reset_env_generation p s.eval_state }) ∧
      ∃ es1, reset_env_generation p s.eval_state = some es1 ∧ es1.initialised := by
  rintro r s _ pe es ⟨h,rfl,hp,he,hi⟩
  cases r <;> simp [sim_ok,he,hi,hp,evalSem.reset_env_generation,sim_es,to_es,
    reset_env_generation] at h ⊢
  exact h

/- HOL4: (∀(s:'ffi semanticPrimitives$state) env es s' res.
     evaluate$evaluate s env es = (s',res) ∧ res ≠ Rerr (Rabort Rtype_error) ∧
     sim_ok r s ⇒
     sim_ok r s' ∧ init_mono s s' ∧
     evalSem$evaluate (sim_state r s) env es = (sim_state r s',res)) ∧
  (∀(s:'ffi semanticPrimitives$state) env v pes err_v s' res.
     evaluate$evaluate_match s env v pes err_v = (s',res) ∧
     res ≠ Rerr (Rabort Rtype_error) ∧ sim_ok r s ⇒
     sim_ok r s' ∧ init_mono s s' ∧
     evalSem$evaluate_match (sim_state r s) env v pes err_v =
       (sim_state r s',res)) ∧
  (∀(s:'ffi semanticPrimitives$state) env ds s' res.
     evaluate$evaluate_decs s env ds = (s',res) ∧
     res ≠ Rerr (Rabort Rtype_error) ∧ sim_ok r s ⇒
     sim_ok r s' ∧ init_mono s s' ∧
     evalSem$evaluate_decs (sim_state r s) env ds = (sim_state r s',res)) -/
theorem evaluate_sim {φ : Type} :
    ∀ r,
    (∀ (s : semanticPrimitives.state φ) env es s' res,
         evaluate.evaluate s env es = (s',res) ∧ res ≠ Rerr (Rabort Rtype_error) ∧
         sim_ok r s →
         sim_ok r s' ∧ init_mono s s' ∧
         evalSem.evaluate (sim_state r s) env es = (sim_state r s',res)) ∧
      (∀ (s : semanticPrimitives.state φ) env v pes err_v s' res,
         evaluate.evaluate_match s env v pes err_v = (s',res) ∧
         res ≠ Rerr (Rabort Rtype_error) ∧ sim_ok r s →
         sim_ok r s' ∧ init_mono s s' ∧
         evalSem.evaluate_match (sim_state r s) env v pes err_v =
           (sim_state r s',res)) ∧
      (∀ (s : semanticPrimitives.state φ) env ds s' res,
         evaluate.evaluate_decs s env ds = (s',res) ∧
         res ≠ Rerr (Rabort Rtype_error) ∧ sim_ok r s →
         sim_ok r s' ∧ init_mono s s' ∧
         evalSem.evaluate_decs (sim_state r s) env ds = (sim_state r s',res)) := by
  intro r
  have toJ (t : semanticPrimitives.state φ) (h : sim_ok r t) :
      ∀ u : semanticPrimitives.state φ, u.eval_state = t.eval_state → u.eval_oracle = t.eval_oracle →
        sim_ok r u := by
    intro u h1 h2
    unfold sim_ok at h ⊢
    rw [h1, h2]; exact h
  have H := Aux.M8PartC.simulate (φ := φ) (E := sim_es r)
    (J := fun es eo => ∀ u : semanticPrimitives.state φ, u.eval_state = es → u.eval_oracle = eo → sim_ok r u)
    (safe := False) ?_ ?_
  · refine ⟨?_,?_,?_⟩
    · rintro s env es t q ⟨h,hq,hn⟩
      have u := H.1 s env es (toJ s hn)
      rw [h] at u
      obtain ⟨a,b,c⟩ := u (.inr hq)
      exact ⟨a t rfl rfl,b,c⟩
    · rintro s env x pes err t q ⟨h,hq,hn⟩
      have u := H.2.1 s env x pes err (toJ s hn)
      rw [h] at u
      obtain ⟨a,b,c⟩ := u (.inr hq)
      exact ⟨a t rfl rfl,b,c⟩
    · rintro s env ds t q ⟨h,hq,hn⟩
      have u := H.2.2 s env ds (toJ s hn)
      rw [h] at u
      obtain ⟨a,b,c⟩ := u (.inr hq)
      exact ⟨a t rfl rfl,b,c⟩
  · intro vs t hJ below
    have hs : sim_ok r t := hJ t rfl rfl
    have start := do_eval_init_sim r t vs hs
    have tgt (u : evalSem.state φ) : Aux.M8PartC.applyOp Eval vs u =
        match evalSem.do_eval_init vs u.eval_state (itself.the_value : itself φ) with
        | some es => ({ u with eval_state := some es }, Rval [Conv none []])
        | none =>
          match evalSem.do_eval_fail vs u.eval_state with
          | some x =>
            ({u with ptr_eq_oracle :=
                evalSem.eval_fail_ptr_eq vs u.eval_state u.refs u.ptr_eq_oracle (itself.the_value : itself φ)},
              Rval [x])
          | none =>
            match evalSem.do_eval_res vs u with
            | (u', Rval (en, ds)) =>
              if u'.clock = 0 then (u', Rerr (Rabort Rtimeout_error))
              else
                match evalSem.evaluate_decs (evalSem.dec_clock u') en ds with
                | (w, Rval en') =>
                  match evalSem.declare_env w.eval_state (extend_dec_env en' en) with
                  | some (x, es) =>
                    ({ w with eval_state := evalSem.reset_env_generation u.eval_state es },
                      Rval [evalSem.eval_result u.eval_state x])
                  | none => (w, Rerr (Rabort Rtype_error))
                | (w, Rerr (Rabort a)) => (w, Rerr (Rabort a))
                | (w, Rerr (Rraise x)) =>
                  ({ w with eval_state := evalSem.reset_env_generation u.eval_state w.eval_state },
                    Rerr (Rraise x))
            | (u', Rerr e) => (u', Rerr e) := by
      unfold Aux.M8PartC.applyOp
      rw [if_neg (by simp), if_neg (by simp), if_pos rfl]
      rfl
    rw [tgt]
    unfold Aux.M8PartC.srcEval
    dsimp only
    rw [start.1]
    cases hi : do_eval_init vs t.eval_state with
    | some es =>
      have he := start.2 es hi
      cases r with
      | none =>
        cases ht : t.eval_state with
        | none => rw [ht] at hi; simp [do_eval_init] at hi
        | some z => simp [sim_ok, ht] at hs
      | some x =>
        intro _
        refine ⟨toJ _ he, ?_, rfl⟩
        rintro z ⟨hz, init⟩
        rw [hz] at hi
        simp only [do_eval_init] at hi
        split at hi <;> simp_all
    | none =>
      rw [sim_es_NONE]
      dsimp only
      cases hd : evaluate.do_eval_res vs t with
      | mk s1 res =>
        by_cases bad : res = Rerr (Rabort Rtype_error)
        · subst bad
          intro h; simp at h
        have clk : s1.clock = t.clock := by
          have := evaluateProps.do_eval_res_clock vs t
          rw [hd] at this; exact this
        obtain ⟨left, right, noerr⟩ := do_eval_res_sim r t vs s1 res ⟨hs, hd, bad⟩
        rcases res with ⟨x | ⟨en, ds⟩⟩ | e
        · obtain ⟨rfl, hf⟩ := left x rfl
          rw [hf]
          exact fun _ => ⟨toJ t hs, Aux.M8PartC.keeps_refl t, rfl⟩
        · obtain ⟨hf, hr, ok1, ⟨es1, h1, i1⟩, ⟨pe, hp, ip⟩, result⟩ := right en ds rfl
          have hr : evalSem.do_eval_res vs (Aux.M8PartC.image (sim_es r) t) =
              (Aux.M8PartC.image (sim_es r) s1, Rval (en, ds)) := hr
          rw [hf]
          dsimp only
          rw [hr]
          dsimp only
          have k1 : Aux.M8PartC.keeps t s1 := fun _ _ => ⟨es1, h1, i1⟩
          split
          · exact fun _ => ⟨toJ _ ok1, k1, rfl⟩
          · rename_i hc
            have ih := below (evaluate.dec_clock s1) en ds
              (by show s1.clock - 1 < t.clock; omega) (toJ s1 ok1)
            have ih : Aux.M8PartC.images _ _ _ _ _
              (evalSem.evaluate_decs (evalSem.dec_clock (Aux.M8PartC.image (sim_es r) s1)) en ds) := ih
            generalize evaluate.evaluate_decs (evaluate.dec_clock s1) en ds = p at ih ⊢
            generalize evalSem.evaluate_decs (evalSem.dec_clock (Aux.M8PartC.image (sim_es r) s1)) en ds = q
              at ih ⊢
            rcases p with ⟨w, q'⟩
            by_cases bad : q' = Rerr (Rabort Rtype_error)
            · subst bad
              intro h; simp at h
            obtain ⟨J2, k2, e2⟩ := ih (.inr bad)
            subst e2
            have okw : sim_ok r w := J2 w rfl rfl
            obtain ⟨es2, h2, i2⟩ := k2 es1 ⟨h1, i1⟩
            rcases q' with env2 | x | a
            · dsimp only
              obtain ⟨d1, d2⟩ := declare_env_sim r w (extend_dec_env env2 en) okw
              rw [d1]
              cases hdecl : declare_env w.eval_state (extend_dec_env env2 en) with
              | none => intro h; simp at h
              | some xe =>
                rcases xe with ⟨x, es⟩
                obtain ⟨ok3, i3⟩ := d2 x es hdecl
                obtain ⟨es3, rfl, i4⟩ := i3 es2 ⟨h2, i2⟩
                obtain ⟨g1, g2, es4, g4, i4⟩ := reset_env_generation_sim r
                  { w with eval_state := some es3 } t.eval_state pe es3 ⟨ok3, hp, ip, rfl, i4⟩
                intro _
                refine ⟨toJ _ g2, fun _ _ => ⟨es4, g4, i4⟩, ?_⟩
                dsimp only [OPTION_MAP, Option.map]
                rw [result]
                exact congrArg (fun z => (({ Aux.M8PartC.image (sim_es r) w with eval_state := z } :
                  evalSem.state φ), (Rval [Conv none [x, Litv (StrLit (mlstring.mlit ""))]] :
                    semanticPrimitives.result (List v) v))) g1
            · dsimp only
              obtain ⟨g1, g2, es4, g4, i4⟩ := reset_env_generation_sim r w t.eval_state pe es2
                ⟨okw, hp, ip, h2, i2⟩
              intro _
              refine ⟨toJ _ g2, fun _ _ => ⟨es4, g4, i4⟩, ?_⟩
              exact congrArg (fun z => (({ Aux.M8PartC.image (sim_es r) w with eval_state := z } :
                evalSem.state φ), (Rerr (Rraise x) : semanticPrimitives.result (List v) v))) g1
            · exact fun _ => ⟨J2, fun _ _ => ⟨es2, h2, i2⟩, rfl⟩
        · exact absurd rfl (noerr e)
  · intro t env n hJ
    have hs : sim_ok r t := hJ t rfl rfl
    obtain ⟨d1, d2⟩ := declare_env_sim r t env hs
    rw [evaluate.evaluate_decs, evalSem.evaluate_decs]
    dsimp only
    rw [d1]
    cases hd : declare_env t.eval_state env with
    | none => intro h; simp at h
    | some p =>
      rcases p with ⟨x, es⟩
      obtain ⟨a, b⟩ := d2 x es hd
      exact fun _ => ⟨toJ _ a, b, rfl⟩

/- HOL4: to_evalSem_ok r (s:'ffi semanticPrimitives$state) ⇒
  to_evalSem r s = sim_state r s ∧
  sim_ok r (s with eval_oracle := case r of NONE => K (F,K (K (K 0)))
                                          | SOME r => compiler_oracle r (:'ffi)) -/
theorem to_evalSem_sim {φ : Type} :
    ∀ r (s : state φ),
    to_evalSem_ok r s →
      to_evalSem r s = sim_state r s ∧
      sim_ok r { s with eval_oracle := match r with
        | none => K (False, K (K (K 0)))
        | some x => compiler_oracle x (itself.the_value : itself φ) } := by
  intro r s h
  cases r <;> cases he : s.eval_state <;> simp [to_evalSem_ok,he,OPTREL,eval_state_ok] at h
  · simp [to_evalSem,sim_state,sim_es,sim_ok,he]
  · obtain ⟨dec,ct,hi,hist,ini,dat,step⟩ := h
    simp [to_evalSem,sim_state,sim_es,sim_ok,he,to_es,hi,ct,hist,ini,dec,dat,hist_state]
    exact step

/- HOL4: to_evalSem_ok r (s:'ffi semanticPrimitives$state) ∧ ¬semantics$semantics_prog s env prog Fail ⇒
  evalSem$semantics (to_evalSem r s) env prog ⊆
  semantics$semantics_prog s env prog -/
theorem to_evalSem_semantics {φ : Type} :
    ∀ r (s : state φ) env prog,
    to_evalSem_ok r s ∧ ¬semantics.semantics_prog s env prog ffi.Fail →
      SUBSET (evalSem.semantics (to_evalSem r s) env prog) (semantics.semantics_prog s env prog) := by
  rintro r s env p ⟨ho,safe⟩ b ⟨po,hb⟩
  let eo := match r with
    | none => K (False, K (K (K 0)))
    | some x => compiler_oracle x (itself.the_value : itself φ)
  let a := {s with ptr_eq_oracle := po, eval_oracle := eo}
  have ok : to_evalSem_ok r a := ho
  have sim : sim_ok r a := (to_evalSem_sim r a ok).2
  have start : evalSem.semantics_determ (sim_state r a) env p b := by
    rw [← (to_evalSem_sim r a ok).1]
    exact hb
  have eq (k) : evalSem.evaluate_prog_with_clock (sim_state r a) env k p =
      semantics.evaluate_prog_with_clock a env k p := by
    obtain ⟨t,q,he⟩ : ∃ t q, evaluate.evaluate_decs {a with clock := k} env p = (t,q) := ⟨_,_,rfl⟩
    have ne : q ≠ Rerr (Rabort Rtype_error) := by
      rintro rfl
      apply safe
      refine ⟨po,eo,k,?_⟩
      change (semantics.evaluate_prog_with_clock a env k p).2 = _
      simp [semantics.evaluate_prog_with_clock,he]
    have ht := ((evaluate_sim r).2.2 _ _ _ _ _ ⟨he,ne,sim⟩).2.2
    unfold evalSem.evaluate_prog_with_clock semantics.evaluate_prog_with_clock
    rw [he]
    change (match evalSem.evaluate_decs (sim_state r {a with clock := k}) env p with
      | (u,r) => (u.ffi,r)) = _
    rw [ht]
    rfl
  refine ⟨po,eo,?_⟩
  change semantics.semantics_determ a env p b
  cases b <;> simp only [evalSem.semantics_determ, semantics.semantics_determ, eq] at start ⊢ <;> exact start

end source_eval_semProof
