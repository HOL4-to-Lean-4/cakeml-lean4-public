/-
  Translation of CakeML `semantics/proofs/evaluatePropsScript.sml` (milestone 1).
  Everything of HOL4 theory `evaluateProps` is in namespace `evaluateProps`.
  Ancestors: ast evaluate namespace namespaceProps semanticPrimitives semanticPrimitivesProps.
-/
import CakeML.Semantics.Ast
import CakeML.Semantics.Evaluate
import CakeML.Semantics.Namespace
import CakeML.Semantics.Proofs.NamespaceProps
import CakeML.Semantics.SemanticPrimitives
import CakeML.Semantics.Proofs.SemanticPrimitivesProps
import CakeML.Aux.PartC.EvalMono
import CakeML.Aux.PartC.PrimFFI
import CakeML.Aux.PartC.Clock
open Classical
set_option linter.unusedVariables false

noncomputable section

namespace evaluateProps
open HOL mlstring ast «namespace» ffi semanticPrimitives evaluate semanticPrimitivesProps

/- HOL4: Definition no_ptr_eq_def[simp]:
  (no_ptr_eq (Raise e) = no_ptr_eq e) ∧
  (no_ptr_eq (Handle e pes) =
    (no_ptr_eq e ∧ EVERY (λ(p,e). no_ptr_eq e) pes)) ∧
  (no_ptr_eq (Lit l) = T) ∧
  (no_ptr_eq (Con cn es) = EVERY no_ptr_eq es) ∧
  (no_ptr_eq (Ident n) = T) ∧
  (no_ptr_eq (Fun n e) = T) ∧
  (no_ptr_eq (App op es) =
    (op ≠ Opapp ∧ op ≠ ThunkOp ForceThunk ∧ op ≠ Eval ∧ op ≠ PtrEq ∧
     EVERY no_ptr_eq es)) ∧
  (no_ptr_eq (Log op e1 e2) = (no_ptr_eq e1 ∧ no_ptr_eq e2)) ∧
  (no_ptr_eq (If e1 e2 e3) =
    (no_ptr_eq e1 ∧ no_ptr_eq e2 ∧ no_ptr_eq e3)) ∧
  (no_ptr_eq (Mat e pes) =
    (no_ptr_eq e ∧ EVERY (λ(p,e). no_ptr_eq e) pes)) ∧
  (no_ptr_eq (Let n e1 e2) = (no_ptr_eq e1 ∧ no_ptr_eq e2)) ∧
  (no_ptr_eq (Letrec funs e) = no_ptr_eq e) ∧
  (no_ptr_eq (Tannot e t) = no_ptr_eq e) ∧
  (no_ptr_eq (Lannot e l) = no_ptr_eq e) ∧
  (no_ptr_eq (Open path e) = no_ptr_eq e) ∧
  (no_ptr_eq (Assert e sa) = no_ptr_eq e)
  Lean: `λ(p,e). no_ptr_eq e` is written `fun pe => no_ptr_eq pe.2`. -/
def no_ptr_eq : exp → Prop
  | Raise e => no_ptr_eq e
  | Handle e pes => no_ptr_eq e ∧ EVERY (fun pe => no_ptr_eq pe.2) pes
  | Lit l => True
  | Con cn es => EVERY no_ptr_eq es
  | Ident n => True
  | Fun n e => True
  | App op es =>
    op ≠ Opapp ∧ op ≠ ThunkOp ForceThunk ∧ op ≠ Eval ∧ op ≠ PtrEq ∧ EVERY no_ptr_eq es
  | Log op e1 e2 => no_ptr_eq e1 ∧ no_ptr_eq e2
  | If e1 e2 e3 => no_ptr_eq e1 ∧ no_ptr_eq e2 ∧ no_ptr_eq e3
  | Mat e pes => no_ptr_eq e ∧ EVERY (fun pe => no_ptr_eq pe.2) pes
  | Let n e1 e2 => no_ptr_eq e1 ∧ no_ptr_eq e2
  | Letrec funs e => no_ptr_eq e
  | Tannot e t => no_ptr_eq e
  | Lannot e l => no_ptr_eq e
  | Open path e => no_ptr_eq e
  | Assert e sa => no_ptr_eq e
termination_by e => sizeOf e
decreasing_by all_goals hol_decr

theorem Aux.every_reverse {α : Type} (P : α → Prop) (xs : List α) :
    EVERY P (REVERSE xs) ↔ EVERY P xs := by
  have hm (l : List α) : EVERY P l ↔ ∀ x ∈ l, P x := by
    induction l <;> simp_all [EVERY]
  simp only [hm, REVERSE, List.mem_reverse]

set_option maxHeartbeats 1800000 in
theorem Aux.ptr_run {φ : Type} (o : Nat → Nat → Prop) (n : Nat) :
    (∀ (s : state φ) env es t r, sizeOf es = n → EVERY no_ptr_eq es →
      evaluate s env es = (t,r) →
      t.ptr_eq_oracle = s.ptr_eq_oracle ∧
      evaluate {s with ptr_eq_oracle := o} env es = ({t with ptr_eq_oracle := o},r)) ∧
    (∀ (s : state φ) env x ps err t r, sizeOf ps = n → EVERY (fun pe => no_ptr_eq pe.2) ps →
      evaluate_match s env x ps err = (t,r) →
      t.ptr_eq_oracle = s.ptr_eq_oracle ∧
      evaluate_match {s with ptr_eq_oracle := o} env x ps err = ({t with ptr_eq_oracle := o},r)) := by
  have ie {s : state φ} {env es t r} (h : evaluate s env es = (t,r)) (_ : sizeOf es < n)
      (hc : EVERY no_ptr_eq es) :=
    (Aux.ptr_run o (sizeOf es)).1 s env es t r rfl hc h
  have im {s : state φ} {env x ps err t r} (h : evaluate_match s env x ps err = (t,r))
      (_ : sizeOf ps < n) (hc : EVERY (fun pe => no_ptr_eq pe.2) ps) :=
    (Aux.ptr_run o (sizeOf ps)).2 s env x ps err t r rfl hc h
  constructor
  case' left =>
    intro s env es t r hn hc h
    subst n
    rcases es with _ | ⟨e, _ | ⟨e', es⟩⟩
    case' cons.nil => cases e
    case' cons.cons => have hpSize := _root_.Aux.list_sizeOf_pos es
    all_goals rw [evaluate] at h ⊢
    all_goals try rw [Aux.fix_eval] at h
    all_goals try rw [Aux.fix_eval]
  case' right =>
    intro s env x ps err t r hn hc h
    subst n
    rcases ps with _ | ⟨⟨p,e⟩, ps⟩
    case' cons => have hpSize := _root_.Aux.list_sizeOf_pos ps
    all_goals rw [evaluate_match] at h ⊢
  all_goals
    simp only [EVERY, and_true, no_ptr_eq] at hc
    repeat' obtain ⟨hc1, hc⟩ := hc
    try simp only [*] at h ⊢
    try contradiction
    repeat' (split at h <;> rename_i heq <;> first
      | contradiction
      | (guard_hyp heq : evaluate _ _ _ = (_, _)
         have hh := ie heq (by simp [REVERSE, _root_.Aux.sizeOf_reverse] <;> omega)
            (by first | assumption | (simp only [Aux.every_reverse, EVERY, and_true] <;> solve_by_elim [And.intro]))
         obtain ⟨hp, he⟩ := hh
         try rw [he]
         try dsimp only
         try simp only [*] at h)
      | (guard_hyp heq : do_log _ _ _ = some (Exp _); obtain rfl := _root_.Aux.do_log_exp heq)
      | (guard_hyp heq : do_if _ _ _ = some _; rcases _root_.Aux.do_if_exp heq with rfl | rfl)
      | skip)
  all_goals
    try (have hh := @ie
         specialize hh h
         specialize hh (by simp [REVERSE, _root_.Aux.sizeOf_reverse] <;> omega)
            (by first | assumption | (simp only [Aux.every_reverse, EVERY, and_true]; solve_by_elim [And.intro]))
         obtain ⟨hp, he⟩ := hh)
    try (have hh := @im
         specialize hh h
         specialize hh (by simp <;> omega) (by assumption)
         obtain ⟨hp, he⟩ := hh)
    clear ie im
    try (injection h with hs hr; subst t r)
    simp_all (config := { failIfUnchanged := false }) only [if_true, if_false, and_self, true_and]
    all_goals try exact ⟨by solve_by_elim [Eq.trans], rfl⟩
    all_goals rw [he]
    all_goals cases r <;> first | rfl | exact False.elim (heq _ _ rfl)
termination_by n
decreasing_by all_goals assumption

/- HOL4: Theorem evaluate_no_ptr_eq:
  (∀(st:'ffi state) env es st' res.
    EVERY no_ptr_eq es ∧ evaluate st env es = (st',res) ⇒
    st'.ptr_eq_oracle = st.ptr_eq_oracle ∧
    ∀oracle. evaluate (st with ptr_eq_oracle := oracle) env es =
      (st' with ptr_eq_oracle := oracle,res)) ∧
  (∀(st:'ffi state) env v pes err_v st' res.
    EVERY (λ(p,e). no_ptr_eq e) pes ∧
    evaluate_match st env v pes err_v = (st',res) ⇒
    st'.ptr_eq_oracle = st.ptr_eq_oracle ∧
    ∀oracle. evaluate_match (st with ptr_eq_oracle := oracle)
      env v pes err_v = (st' with ptr_eq_oracle := oracle,res)) -/
theorem evaluate_no_ptr_eq {φ : Type} :
    (∀ (st : state φ) (env : sem_env v) (es : List exp) (st' : state φ) (res : result (List v) v),
      EVERY no_ptr_eq es ∧ evaluate st env es = (st', res) →
        st'.ptr_eq_oracle = st.ptr_eq_oracle ∧
        ∀ (oracle : Nat → Nat → Prop),
          evaluate { st with ptr_eq_oracle := oracle } env es =
            ({ st' with ptr_eq_oracle := oracle }, res)) ∧
    (∀ (st : state φ) (env : sem_env v) (v : semanticPrimitives.v) (pes : List (pat × exp))
        (err_v : semanticPrimitives.v) (st' : state φ)
        (res : result (List semanticPrimitives.v) semanticPrimitives.v),
      EVERY (fun (p, e) => no_ptr_eq e) pes ∧ evaluate_match st env v pes err_v = (st', res) →
        st'.ptr_eq_oracle = st.ptr_eq_oracle ∧
        ∀ (oracle : Nat → Nat → Prop),
          evaluate_match { st with ptr_eq_oracle := oracle } env v pes err_v =
            ({ st' with ptr_eq_oracle := oracle }, res)) := by
  constructor
  · intro s env es t r ⟨hc, h⟩
    exact ⟨((Aux.ptr_run s.ptr_eq_oracle _).1 _ _ _ _ _ rfl hc h).1,
      fun o => ((Aux.ptr_run o _).1 _ _ _ _ _ rfl hc h).2⟩
  · intro s env x ps err t r ⟨hc, h⟩
    exact ⟨((Aux.ptr_run s.ptr_eq_oracle _).2 _ _ _ _ _ _ _ rfl hc h).1,
      fun o => ((Aux.ptr_run o _).2 _ _ _ _ _ _ _ rfl hc h).2⟩

/- HOL4: Theorem evaluate_no_ptr_eq_preserves_oracle:
  no_ptr_eq e ∧ evaluate st env [e] = (st',res) ⇒
  st'.ptr_eq_oracle = st.ptr_eq_oracle -/
theorem evaluate_no_ptr_eq_preserves_oracle {α : Type} (e : exp) (st : state α) (env : sem_env v)
    (st' : state α) (res : result (List v) v) :
    no_ptr_eq e ∧ evaluate st env [e] = (st', res) → st'.ptr_eq_oracle = st.ptr_eq_oracle := by
  rintro ⟨h, he⟩
  exact (evaluate_no_ptr_eq.1 st env [e] st' res ⟨by simpa [EVERY] using h, he⟩).1

/- HOL4: Theorem evaluate_no_ptr_eq_with_oracle:
  no_ptr_eq e ∧ evaluate st env [e] = (st',res) ⇒
  evaluate (st with ptr_eq_oracle := oracle) env [e] =
    (st' with ptr_eq_oracle := oracle,res) -/
theorem evaluate_no_ptr_eq_with_oracle {α : Type} (e : exp) (st : state α) (env : sem_env v)
    (st' : state α) (res : result (List v) v) (oracle : Nat → Nat → Prop) :
    no_ptr_eq e ∧ evaluate st env [e] = (st', res) →
      evaluate { st with ptr_eq_oracle := oracle } env [e] =
        ({ st' with ptr_eq_oracle := oracle }, res) := by
  rintro ⟨h, he⟩
  exact (evaluate_no_ptr_eq.1 st env [e] st' res ⟨by simpa [EVERY] using h, he⟩).2 oracle

/- HOL4: Theorem call_FFI_LENGTH:
   (call_FFI st index conf x = FFI_return new_st new_bytes) ==>
    (LENGTH x = LENGTH new_bytes) -/
theorem call_FFI_LENGTH {α : Type} (st : ffi_state α) (index : ffiname) (conf x : List word8)
    (new_st : ffi_state α) (new_bytes : List word8) :
    call_FFI st index conf x = FFI_return new_st new_bytes → LENGTH x = LENGTH new_bytes := by
  intro h
  unfold call_FFI at h
  by_cases hs : index ≠ ExtCall (implode [])
  · rw [if_pos hs] at h
    cases ho : st.oracle index st.ffi_state conf x with
    | Oracle_return ffi' bytes' =>
      rw [ho] at h
      simp only at h
      by_cases hl : LENGTH bytes' = LENGTH x
      · rw [if_pos hl] at h
        simp only [ffi_result.FFI_return.injEq] at h
        rw [← h.2]; exact hl.symm
      · rw [if_neg hl] at h; cases h
    | Oracle_final o => rw [ho] at h; cases h
  · rw [if_neg hs] at h
    simp only [ffi_result.FFI_return.injEq] at h
    rw [← h.2]

/- HOL4: Definition call_FFI_rel_def:
  call_FFI_rel s1 s2 <=> ?n conf bytes t. call_FFI s1 n conf bytes = FFI_return s2 t -/
def call_FFI_rel {α : Type} (s1 s2 : ffi_state α) : Prop :=
  ∃ n conf bytes t, call_FFI s1 n conf bytes = FFI_return s2 t

/- HOL4: Theorem call_FFI_rel_consts:
   call_FFI_rel s1 s2 ⇒ (s2.oracle = s1.oracle) -/
theorem call_FFI_rel_consts {α : Type} (s1 s2 : ffi_state α) :
    call_FFI_rel s1 s2 → s2.oracle = s1.oracle := by
  rintro ⟨n, conf, bytes, t, h⟩
  unfold call_FFI at h
  split at h
  · split at h
    · split at h
      · simp only [ffi_result.FFI_return.injEq] at h
        obtain ⟨rfl, _⟩ := h
        rfl
      · cases h
    · cases h
  · simp only [ffi_result.FFI_return.injEq] at h
    obtain ⟨rfl, _⟩ := h
    rfl

/- HOL4: Theorem RTC_call_FFI_rel_consts:
   ∀s1 s2. RTC call_FFI_rel s1 s2 ⇒ (s2.oracle = s1.oracle) -/
theorem RTC_call_FFI_rel_consts {α : Type} :
    ∀ (s1 s2 : ffi_state α), RTC call_FFI_rel s1 s2 → s2.oracle = s1.oracle := by
  intro s1 s2 h
  induction h with
  | refl x => rfl
  | step x y z hxy _ ih => rw [ih, call_FFI_rel_consts _ _ hxy]

theorem Aux.isPREFIX_iff {α : Type} : ∀ (a b : List α), isPREFIX a b ↔ ∃ c, b = a ++ c
  | [], b => by simp [isPREFIX]
  | x :: xs, [] => by simp [isPREFIX]
  | x :: xs, y :: ys => by
    simp only [isPREFIX, Aux.isPREFIX_iff xs ys, List.cons_append, List.cons.injEq]
    constructor
    · rintro ⟨rfl, c, rfl⟩; exact ⟨c, rfl, rfl⟩
    · rintro ⟨c, rfl, rfl⟩; exact ⟨rfl, c, rfl⟩

theorem Aux.isPREFIX_refl {α : Type} (a : List α) : isPREFIX a a :=
  (Aux.isPREFIX_iff a a).mpr ⟨[], by simp⟩

theorem Aux.isPREFIX_trans {α : Type} {a b c : List α} (h1 : isPREFIX a b) (h2 : isPREFIX b c) :
    isPREFIX a c := by
  rw [Aux.isPREFIX_iff] at *
  obtain ⟨d, rfl⟩ := h1
  obtain ⟨e, rfl⟩ := h2
  exact ⟨d ++ e, by simp⟩

theorem Aux.isPREFIX_antisym {α : Type} {a b : List α} (h1 : isPREFIX a b) (h2 : isPREFIX b a) :
    a = b := by
  rw [Aux.isPREFIX_iff] at *
  obtain ⟨d, rfl⟩ := h1
  obtain ⟨e, he⟩ := h2
  have := congrArg List.length he
  simp at this
  have hd : d = [] := by cases d <;> simp_all
  simp [hd]

/- HOL4: Definition dest_IO_event_def[simp]:
  dest_IO_event (IO_event s c b) = (s,c,b) -/
def dest_IO_event : io_event → ffiname × List word8 × List (word8 × word8)
  | IO_event s c b => (s, c, b)

/- HOL4: Definition io_events_mono_def:
  io_events_mono s1 s2 ⇔
    s1.io_events ≼ s2.io_events ∧
    (s2.io_events = s1.io_events ⇒ s2 = s1) -/
def io_events_mono {α : Type} (s1 s2 : ffi_state α) : Prop :=
  isPREFIX s1.io_events s2.io_events ∧ (s2.io_events = s1.io_events → s2 = s1)

/- HOL4: Theorem io_events_mono_refl[simp]:
   io_events_mono ffi ffi -/
theorem io_events_mono_refl {α : Type} (ffi : ffi_state α) : io_events_mono ffi ffi := by
  exact ⟨Aux.isPREFIX_refl _, fun _ => rfl⟩

/- HOL4: Theorem io_events_mono_trans:
   io_events_mono ffi1 ffi2 ∧ io_events_mono ffi2 ffi3 ⇒
   io_events_mono ffi1 ffi3 -/
theorem io_events_mono_trans {α : Type} (ffi1 ffi2 ffi3 : ffi_state α) :
    io_events_mono ffi1 ffi2 ∧ io_events_mono ffi2 ffi3 → io_events_mono ffi1 ffi3 := by
  rintro ⟨⟨p1, e1⟩, ⟨p2, e2⟩⟩
  refine ⟨Aux.isPREFIX_trans p1 p2, fun h => ?_⟩
  have h21 : ffi2.io_events = ffi1.io_events :=
    (Aux.isPREFIX_antisym p1 (by rw [h] at p2; exact p2)).symm
  have := e1 h21
  subst this
  exact e2 h

/- HOL4: Theorem io_events_mono_antisym:
   io_events_mono s1 s2 ∧ io_events_mono s2 s1 ⇒ s1 = s2 -/
theorem io_events_mono_antisym {α : Type} (s1 s2 : ffi_state α) :
    io_events_mono s1 s2 ∧ io_events_mono s2 s1 → s1 = s2 := by
  rintro ⟨⟨p1, e1⟩, ⟨p2, _⟩⟩
  exact (e1 (Aux.isPREFIX_antisym p1 p2).symm).symm

theorem Aux.call_FFI_mono {α : Type} (s1 s2 : ffi_state α) (h : call_FFI_rel s1 s2) :
    io_events_mono s1 s2 := by
  obtain ⟨n, conf, bytes, t, h⟩ := h
  unfold call_FFI at h
  split at h
  · split at h
    · split at h
      · simp only [ffi_result.FFI_return.injEq] at h
        obtain ⟨rfl, _⟩ := h
        refine ⟨(Aux.isPREFIX_iff _ _).mpr ⟨_, rfl⟩, fun h => ?_⟩
        have := congrArg List.length h
        simp at this
      · cases h
    · cases h
  · simp only [ffi_result.FFI_return.injEq] at h
    obtain ⟨rfl, _⟩ := h
    exact io_events_mono_refl _

/- HOL4: Theorem call_FFI_rel_io_events_mono:
   ∀s1 s2.
   RTC call_FFI_rel s1 s2 ⇒ io_events_mono s1 s2 -/
theorem call_FFI_rel_io_events_mono {α : Type} :
    ∀ (s1 s2 : ffi_state α), RTC call_FFI_rel s1 s2 → io_events_mono s1 s2 := by
  intro s1 s2 h
  induction h with
  | refl x => exact io_events_mono_refl _
  | step x y z hxy _ ih => exact io_events_mono_trans _ _ _ ⟨Aux.call_FFI_mono _ _ hxy, ih⟩

/- HOL4: Theorem do_app_call_FFI_rel:
   do_app (r,ffi) op vs = SOME ((r',ffi'),res) ⇒
   call_FFI_rel^* ffi ffi' -/
theorem do_app_call_FFI_rel {α : Type} (r : List (store_v v)) (ffi : ffi_state α) (op : ast.op)
    (vs : List v) (r' : List (store_v v)) (ffi' : ffi_state α) (res : result v v) :
    do_app (r, ffi) op vs = some ((r', ffi'), res) → RTC call_FFI_rel ffi ffi' := by
  intro h
  rcases (Aux.do_app_shape _ _ _ _ _ _ _ h).2 with h2 | ⟨n, conf, ws, ws', h2⟩
  · rw [h2]; exact RTC.refl _
  · exact RTC.step _ _ _ ⟨n, conf, ws, ws', h2⟩ (RTC.refl _)

/- HOL4: Theorem do_eval_res_ffi[local]:
  do_eval_res vs s = (s1,r) ⇒ s1.ffi = s.ffi -/
theorem do_eval_res_ffi {α : Type} (vs : List v) (s s1 : state α)
    (r : result (Sum v (sem_env v × List dec)) v) :
    do_eval_res vs s = (s1, r) → s1.ffi = s.ffi := by
  intro h
  unfold do_eval_res at h
  repeat' split at h
  all_goals (simp only [Prod.mk.injEq] at h; rw [← h.1])

/-- `do_eval_res` only reads `eval_state`, `eval_oracle`, `refs` and `ptr_eq_oracle`, and only
  writes `eval_state` and `ptr_eq_oracle`. -/
theorem Aux.do_eval_res_frame {α β : Type} (vs : List v) (s : state α) (t : state β)
    (he : t.eval_state = s.eval_state) (ho : t.eval_oracle = s.eval_oracle) (hr : t.refs = s.refs)
    (hp : t.ptr_eq_oracle = s.ptr_eq_oracle) :
    do_eval_res vs t =
      ({ t with eval_state := (do_eval_res vs s).1.eval_state,
                ptr_eq_oracle := (do_eval_res vs s).1.ptr_eq_oracle }, (do_eval_res vs s).2) := by
  obtain ⟨tc, tr, tf, tn, tx, te, tp, to⟩ := t
  obtain ⟨sc, sr, sf, sn, sx, se, sp, so⟩ := s
  simp only at he ho hr hp
  subst he ho hr hp
  unfold do_eval_res
  simp only
  split <;> (try split) <;> (try split) <;> rfl

/- HOL4: Theorem do_eval_res_with_ffi[local]:
  do_eval_res vs (s:'a state) = (s1,r) ⇒
  ∀f:'b ffi_state. do_eval_res vs (s with ffi := f) = (s1 with ffi := f,r)
  Lean: `s with ffi := f` changes the state type from `'a state` to `'b state`, as in HOL4. -/
theorem do_eval_res_with_ffi {α β : Type} (vs : List v) (s s1 : state α)
    (r : result (Sum v (sem_env v × List dec)) v) :
    do_eval_res vs s = (s1, r) →
      ∀ (f : ffi_state β),
        do_eval_res vs ({ s with ffi := f } : state β) = (({ s1 with ffi := f } : state β), r) := by
  intro h f
  have h1 := Aux.do_eval_res_frame vs s s rfl rfl rfl rfl
  rw [h] at h1
  simp only [Prod.mk.injEq] at h1
  obtain ⟨h1a, -⟩ := h1
  rw [Aux.do_eval_res_frame vs s ({ s with ffi := f } : state β) rfl rfl rfl rfl, h]
  conv => rhs; rw [h1a]

/- HOL4: Theorem evaluate_call_FFI_rel:
   (∀(s:'ffi state) e exp.
      RTC call_FFI_rel s.ffi (FST (evaluate s e exp)).ffi) ∧
   (∀(s:'ffi state) e v pes errv.
      RTC call_FFI_rel s.ffi (FST (evaluate_match s e v pes errv)).ffi) ∧
   (∀(s:'ffi state) e ds.
      RTC call_FFI_rel s.ffi (FST (evaluate_decs s e ds)).ffi) -/
theorem evaluate_call_FFI_rel {φ : Type} :
    (∀ (s : state φ) (e : sem_env v) (exp : List ast.exp),
      RTC call_FFI_rel s.ffi (evaluate s e exp).1.ffi) ∧
    (∀ (s : state φ) (e : sem_env v) (v : semanticPrimitives.v) (pes : List (pat × ast.exp))
        (errv : semanticPrimitives.v),
      RTC call_FFI_rel s.ffi (evaluate_match s e v pes errv).1.ffi) ∧
    (∀ (s : state φ) (e : sem_env v) (ds : List dec),
      RTC call_FFI_rel s.ffi (evaluate_decs s e ds).1.ffi) := by
  refine ⟨fun s e exp => ?_, fun s e x pes errv => ?_, fun s e ds => ?_⟩
  · exact (Aux.eval_mono (s := (evaluate s e exp).1) (r := (evaluate s e exp).2) rfl).1.2.2.2.2
  · exact (Aux.eval_match_mono (s := (evaluate_match s e x pes errv).1)
      (r := (evaluate_match s e x pes errv).2) rfl).1.2.2.2.2
  · exact (Aux.eval_decs_mono (s := (evaluate_decs s e ds).1) (r := (evaluate_decs s e ds).2) rfl).2.2.2.2

/- HOL4: Theorem evaluate_call_FFI_rel_imp:
   (∀s e p s' r.
      evaluate s e p = (s',r) ⇒
      RTC call_FFI_rel s.ffi s'.ffi) ∧
   (∀s e v pes errv s' r.
      evaluate_match s e v pes errv = (s',r) ⇒
      RTC call_FFI_rel s.ffi s'.ffi) ∧
   (∀s e p s' r.
      evaluate_decs s e p = (s',r) ⇒
      RTC call_FFI_rel s.ffi s'.ffi)
  Lean: the three conjuncts have their own state type variables, as in HOL4. -/
theorem evaluate_call_FFI_rel_imp {α β γ : Type} :
    (∀ (s : state α) (e : sem_env v) (p : List exp) (s' : state α) (r : result (List v) v),
      evaluate s e p = (s', r) → RTC call_FFI_rel s.ffi s'.ffi) ∧
    (∀ (s : state β) (e : sem_env v) (v : semanticPrimitives.v) (pes : List (pat × exp))
        (errv : semanticPrimitives.v) (s' : state β)
        (r : result (List semanticPrimitives.v) semanticPrimitives.v),
      evaluate_match s e v pes errv = (s', r) → RTC call_FFI_rel s.ffi s'.ffi) ∧
    (∀ (s : state γ) (e : sem_env v) (p : List dec) (s' : state γ) (r : result (sem_env v) v),
      evaluate_decs s e p = (s', r) → RTC call_FFI_rel s.ffi s'.ffi) :=
  ⟨fun _ _ _ _ _ h => (Aux.eval_mono h).1.2.2.2.2, fun _ _ _ _ _ _ _ h => (Aux.eval_match_mono h).1.2.2.2.2,
    fun _ _ _ _ _ h => (Aux.eval_decs_mono h).2.2.2.2⟩

/- HOL4: Theorem evaluate_decs_call_FFI_rel[local]:
  ∀s e d.
     RTC call_FFI_rel s.ffi (FST (evaluate_decs s e d)).ffi -/
theorem evaluate_decs_call_FFI_rel {α : Type} :
    ∀ (s : state α) (e : sem_env v) (d : List dec),
      RTC call_FFI_rel s.ffi (evaluate_decs s e d).1.ffi :=
  fun s e d => (Aux.eval_decs_mono (s := (evaluate_decs s e d).1) (r := (evaluate_decs s e d).2) rfl).2.2.2.2

/- HOL4: Theorem evaluate_decs_call_FFI_rel_imp:
   ∀s e p s' r.
     evaluate_decs s e p = (s',r) ⇒
     RTC call_FFI_rel s.ffi s'.ffi -/
theorem evaluate_decs_call_FFI_rel_imp {α : Type} :
    ∀ (s : state α) (e : sem_env v) (p : List dec) (s' : state α) (r : result (sem_env v) v),
      evaluate_decs s e p = (s', r) → RTC call_FFI_rel s.ffi s'.ffi :=
  fun _ _ _ _ _ h => (Aux.eval_decs_mono h).2.2.2.2

/- HOL4: Theorem do_app_io_events_mono:
   do_app (r,ffi) op vs = SOME ((r',ffi'),res) ⇒ io_events_mono ffi ffi' -/
theorem do_app_io_events_mono {α : Type} (r : List (store_v v)) (ffi : ffi_state α) (op : ast.op)
    (vs : List v) (r' : List (store_v v)) (ffi' : ffi_state α) (res : result v v) :
    do_app (r, ffi) op vs = some ((r', ffi'), res) → io_events_mono ffi ffi' := fun h =>
  call_FFI_rel_io_events_mono _ _ (do_app_call_FFI_rel r ffi op vs r' ffi' res h)

/- HOL4: Theorem evaluate_io_events_mono:
   (∀(s:'ffi state) e exp.
      io_events_mono s.ffi (FST (evaluate s e exp)).ffi) ∧
   (∀(s:'ffi state) e v pes errv.
      io_events_mono s.ffi (FST (evaluate_match s e v pes errv)).ffi) ∧
   (∀s e d.
      io_events_mono s.ffi (FST (evaluate_decs s e d)).ffi)
  Lean: the third conjunct has its own state type variable (`'a` in HOL4). -/
theorem evaluate_io_events_mono {α φ : Type} :
    (∀ (s : state φ) (e : sem_env v) (exp : List ast.exp),
      io_events_mono s.ffi (evaluate s e exp).1.ffi) ∧
    (∀ (s : state φ) (e : sem_env v) (v : semanticPrimitives.v) (pes : List (pat × ast.exp))
        (errv : semanticPrimitives.v),
      io_events_mono s.ffi (evaluate_match s e v pes errv).1.ffi) ∧
    (∀ (s : state α) (e : sem_env v) (d : List dec),
      io_events_mono s.ffi (evaluate_decs s e d).1.ffi) :=
  ⟨fun s e exp => call_FFI_rel_io_events_mono _ _ (evaluate_call_FFI_rel.1 s e exp),
    fun s e x pes errv => call_FFI_rel_io_events_mono _ _ (evaluate_call_FFI_rel.2.1 s e x pes errv),
    fun s e d => call_FFI_rel_io_events_mono _ _ (evaluate_decs_call_FFI_rel s e d)⟩

/- HOL4: Theorem evaluate_io_events_mono_imp:
   (∀s e p s' r.
      evaluate s e p = (s',r) ⇒
      io_events_mono s.ffi s'.ffi) ∧
   (∀s e v pes errv s' r.
      evaluate_match s e v pes errv = (s',r) ⇒
      io_events_mono s.ffi s'.ffi) ∧
   (∀s e p s' r.
     evaluate_decs s e p = (s',r) ⇒
     io_events_mono s.ffi s'.ffi)
  Lean: the three conjuncts have their own state type variables, as in HOL4. -/
theorem evaluate_io_events_mono_imp {α β γ : Type} :
    (∀ (s : state α) (e : sem_env v) (p : List exp) (s' : state α) (r : result (List v) v),
      evaluate s e p = (s', r) → io_events_mono s.ffi s'.ffi) ∧
    (∀ (s : state β) (e : sem_env v) (v : semanticPrimitives.v) (pes : List (pat × exp))
        (errv : semanticPrimitives.v) (s' : state β)
        (r : result (List semanticPrimitives.v) semanticPrimitives.v),
      evaluate_match s e v pes errv = (s', r) → io_events_mono s.ffi s'.ffi) ∧
    (∀ (s : state γ) (e : sem_env v) (p : List dec) (s' : state γ) (r : result (sem_env v) v),
      evaluate_decs s e p = (s', r) → io_events_mono s.ffi s'.ffi) :=
  ⟨fun _ _ _ _ _ h => call_FFI_rel_io_events_mono _ _
      ((evaluate_call_FFI_rel_imp (α := α) (β := α) (γ := α)).1 _ _ _ _ _ h),
    fun _ _ _ _ _ _ _ h => call_FFI_rel_io_events_mono _ _
      ((evaluate_call_FFI_rel_imp (α := β) (β := β) (γ := β)).2.1 _ _ _ _ _ _ _ h),
    fun _ _ _ _ _ h => call_FFI_rel_io_events_mono _ _ (evaluate_decs_call_FFI_rel_imp _ _ _ _ _ h)⟩

/- HOL4: Definition is_clock_io_mono_def:
  is_clock_io_mono f s = (case f s of (s', r) =>
        io_events_mono s.ffi s'.ffi
        /\ s'.clock <= s.clock
        /\ s.next_type_stamp <= s'.next_type_stamp
        /\ s.next_exn_stamp <= s'.next_exn_stamp
        /\ LENGTH s.refs <= LENGTH s'.refs
        /\ (!clk. case f (s with clock := clk) of (s'', r') =>
            (~ (r' = Rerr (Rabort Rtimeout_error))
                ==> ~ (r = Rerr (Rabort Rtimeout_error))
                ==> r' = r
                    /\ s'' = (s' with clock := clk - (s.clock - s'.clock)))
            /\ (~ (r = Rerr (Rabort Rtimeout_error))
                ==> (clk >= s.clock - s'.clock
                    <=> ~ (r' = Rerr (Rabort Rtimeout_error))))
            /\ (~ (r' = Rerr (Rabort Rtimeout_error))
                ==> clk <= s.clock
                ==> ~ (r = Rerr (Rabort Rtimeout_error)))
            /\ (clk <= s.clock ==> io_events_mono s''.ffi s'.ffi)
        )) -/
def is_clock_io_mono {α β γ : Type} (f : state α → state α × result β γ) (s : state α) : Prop :=
  match f s with
  | (s', r) =>
    io_events_mono s.ffi s'.ffi ∧
    s'.clock ≤ s.clock ∧
    s.next_type_stamp ≤ s'.next_type_stamp ∧
    s.next_exn_stamp ≤ s'.next_exn_stamp ∧
    LENGTH s.refs ≤ LENGTH s'.refs ∧
    (∀ clk, match f { s with clock := clk } with
      | (s'', r') =>
        (¬ (r' = Rerr (Rabort Rtimeout_error)) →
          ¬ (r = Rerr (Rabort Rtimeout_error)) →
          r' = r ∧ s'' = { s' with clock := clk - (s.clock - s'.clock) }) ∧
        (¬ (r = Rerr (Rabort Rtimeout_error)) →
          (clk ≥ s.clock - s'.clock ↔ ¬ (r' = Rerr (Rabort Rtimeout_error)))) ∧
        (¬ (r' = Rerr (Rabort Rtimeout_error)) →
          clk ≤ s.clock →
          ¬ (r = Rerr (Rabort Rtimeout_error))) ∧
        (clk ≤ s.clock → io_events_mono s''.ffi s'.ffi))

/- HOL4: Theorem is_clock_io_mono_cong:
  s = t ==>
  (!s. s.eval_state = t.eval_state /\ s.refs = t.refs /\ s.ffi = t.ffi ==>
    f s = g s) ==>
  (is_clock_io_mono f s <=> is_clock_io_mono g t) -/
theorem is_clock_io_mono_cong {α β γ : Type} (s t : state α) (f g : state α → state α × result β γ) :
    s = t →
      (∀ (s : state α), s.eval_state = t.eval_state ∧ s.refs = t.refs ∧ s.ffi = t.ffi → f s = g s) →
        (is_clock_io_mono f s ↔ is_clock_io_mono g t) := by
  intro hst H
  subst hst
  have h1 : f s = g s := H s ⟨rfl, rfl, rfl⟩
  have h2 : ∀ clk, f { s with clock := clk } = g { s with clock := clk } :=
    fun clk => H _ ⟨rfl, rfl, rfl⟩
  unfold is_clock_io_mono
  simp only [h1, h2]

/- HOL4: Theorem is_clock_io_mono_return:
   is_clock_io_mono (\s. (s,Rval r)) s -/
theorem is_clock_io_mono_return {α β γ : Type} (r : β) (s : state α) :
    is_clock_io_mono (fun (s : state α) => (s, (Rval r : result β γ))) s := by
  simp [is_clock_io_mono, io_events_mono_refl]

/- HOL4: Theorem is_clock_io_mono_err:
   is_clock_io_mono (\s. (s,Rerr r)) s -/
theorem is_clock_io_mono_err {α β γ : Type} (r : error_result γ) (s : state α) :
    is_clock_io_mono (fun (s : state α) => (s, (Rerr r : result β γ))) s := by
  simp [is_clock_io_mono, io_events_mono_refl]
  intro clk
  by_cases hr : r = Rabort Rtimeout_error <;> simp [hr]

/- HOL4: Theorem pair_CASE_eq_forall:
   (case x of (a, b) => P a b) = (!a b. x = (a, b) ==> P a b) -/
theorem pair_CASE_eq_forall {α β : Type} (x : α × β) (P : α → β → Prop) :
    (match x with | (a, b) => P a b) ↔ ∀ a b, x = (a, b) → P a b := by
  obtain ⟨a, b⟩ := x
  constructor
  · rintro h a' b' he
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact h
  · intro h; exact h a b rfl

/- HOL4: Theorem is_clock_io_mono_bind:
   is_clock_io_mono f s /\ (!s' r. f s = (s', r)
        ==> is_clock_io_mono (g r) s')
    /\ (!s'. g (Rerr (Rabort Rtimeout_error)) s'
        = (s', Rerr (Rabort Rtimeout_error)))
    ==> is_clock_io_mono (\s. case f s of (s', r) => g r s') s -/
theorem is_clock_io_mono_bind {α β γ δ ε : Type} (f : state α → state α × result β γ) (s : state α)
    (g : result β γ → state α → state α × result δ ε) :
    is_clock_io_mono f s ∧ (∀ (s' : state α) (r : result β γ), f s = (s', r) → is_clock_io_mono (g r) s') ∧
        (∀ (s' : state α), g (Rerr (Rabort Rtimeout_error)) s' = (s', Rerr (Rabort Rtimeout_error))) →
      is_clock_io_mono (fun (s : state α) => match f s with | (s', r) => g r s') s := by
  intro ⟨hf, hg, hto⟩
  simp only [is_clock_io_mono] at hf ⊢
  generalize hfs : f s = p at hf hg ⊢
  obtain ⟨s1, r1⟩ := p
  have hg1 := hg s1 r1 rfl
  simp only [is_clock_io_mono] at hg1
  dsimp only at hf hg1 ⊢
  generalize hgs : g r1 s1 = p2 at hg1 ⊢
  obtain ⟨s2, r2⟩ := p2
  dsimp only at hf hg1 ⊢
  obtain ⟨fm, fc, ft, fe, fl, fall⟩ := hf
  obtain ⟨gm, gc, gt, ge, gl, gall⟩ := hg1
  refine ⟨io_events_mono_trans _ _ _ ⟨fm, gm⟩, by omega, by omega, by omega, by omega, ?_⟩
  intro clk
  have F := fall clk
  generalize hfc : f { s with clock := clk } = p3 at F ⊢
  obtain ⟨t1, q1⟩ := p3
  dsimp only at F ⊢
  obtain ⟨f1, f2, f3, f4⟩ := F
  by_cases hr1 : r1 = Rerr (Rabort Rtimeout_error)
  · subst hr1
    rw [hto s1] at hgs
    simp only [Prod.mk.injEq] at hgs
    obtain ⟨rfl, rfl⟩ := hgs
    by_cases hq1 : q1 = Rerr (Rabort Rtimeout_error)
    · subst hq1
      rw [hto t1]
      exact ⟨fun h => absurd rfl h, fun h => absurd rfl h, fun h => absurd rfl h, fun h => f4 h⟩
    · generalize g q1 t1 = p4
      obtain ⟨t2, q2⟩ := p4
      exact ⟨fun _ h => absurd rfl h, fun h => absurd rfl h, fun _ h => absurd rfl (f3 hq1 h),
        fun h => absurd rfl (f3 hq1 h)⟩
  · by_cases hq1 : q1 = Rerr (Rabort Rtimeout_error)
    · subst hq1
      rw [hto t1]
      have hlt : ¬ clk ≥ s.clock - s1.clock := fun hh => (f2 hr1).1 hh rfl
      exact ⟨fun h => absurd rfl h, fun _ => ⟨fun hh => absurd (by omega) hlt, fun h => absurd rfl h⟩,
        fun h => absurd rfl h, fun h => io_events_mono_trans _ _ _ ⟨f4 h, gm⟩⟩
    · have hge : clk ≥ s.clock - s1.clock := (f2 hr1).2 hq1
      obtain ⟨hq, ht1⟩ := f1 hq1 hr1
      subst ht1
      rw [hq]
      have G := gall (clk - (s.clock - s1.clock))
      generalize g r1 { s1 with clock := clk - (s.clock - s1.clock) } = p4 at G ⊢
      obtain ⟨t2, q2⟩ := p4
      dsimp only at G ⊢
      obtain ⟨g1, g2, g3, g4⟩ := G
      refine ⟨fun h1 h2 => ?_, fun h => ?_, fun h1 h2 => g3 h1 (by omega), fun h => g4 (by omega)⟩
      · obtain ⟨e1, e2⟩ := g1 h1 h2
        refine ⟨e1, ?_⟩
        rw [e2]
        have e : clk - (s.clock - s1.clock) - (s1.clock - s2.clock) = clk - (s.clock - s2.clock) := by
          omega
        rw [e]
      · have := g2 h
        constructor
        · intro hh; exact this.1 (by omega)
        · intro hh; have := this.2 hh; omega

/- HOL4: Definition adj_clock_def:
  adj_clock inc dec s = (s with clock := ((s.clock + inc) - dec)) -/
def adj_clock {α : Type} (inc dec : Nat) (s : state α) : state α :=
  { s with clock := (s.clock + inc) - dec }

/- HOL4: Theorem is_clock_io_mono_check:
   (~ (s.clock = 0) ==>
        is_clock_io_mono (\s. f (adj_clock 1 0 s)) (dec_clock s))
    ==> is_clock_io_mono (\s. if s.clock = 0
        then (s,Rerr (Rabort Rtimeout_error)) else f s) s -/
theorem is_clock_io_mono_check {α β γ : Type} (s : state α) (f : state α → state α × result β γ) :
    (¬ (s.clock = 0) → is_clock_io_mono (fun (s : state α) => f (adj_clock 1 0 s)) (dec_clock s)) →
      is_clock_io_mono
        (fun (s : state α) => if s.clock = 0 then (s, Rerr (Rabort Rtimeout_error)) else f s) s := by
  intro H
  obtain ⟨c, rf, ff, nt, ne, es, po, eo⟩ := s
  cases c with
  | zero =>
    simp only [is_clock_io_mono]
    rw [if_pos trivial]
    refine ⟨io_events_mono_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, ?_⟩
    intro clk
    cases clk with
    | zero =>
      rw [if_pos rfl]
      exact ⟨fun h => absurd rfl h, fun h => absurd rfl h, fun h => absurd rfl h,
        fun _ => io_events_mono_refl _⟩
    | succ k =>
      rw [if_neg (by omega : k + 1 ≠ 0)]
      generalize f ⟨k + 1, rf, ff, nt, ne, es, po, eo⟩ = q
      obtain ⟨s'', r'⟩ := q
      exact ⟨fun _ h => absurd rfl h, fun h => absurd rfl h, fun _ hle => by simp at hle,
        fun hle => by simp at hle⟩
  | succ n =>
    have H' := H (Nat.succ_ne_zero n)
    simp only [is_clock_io_mono, dec_clock, adj_clock, Nat.add_sub_cancel, Nat.sub_zero] at H'
    simp only [is_clock_io_mono]
    rw [if_neg (by omega : n + 1 ≠ 0)]
    generalize f ⟨n + 1, rf, ff, nt, ne, es, po, eo⟩ = q at H' ⊢
    obtain ⟨s1, r⟩ := q
    dsimp only at H' ⊢
    obtain ⟨m1, c1, t1, e1, l1, hall⟩ := H'
    refine ⟨m1, by omega, t1, e1, l1, ?_⟩
    intro clk
    cases clk with
    | zero =>
      rw [if_pos rfl]
      exact ⟨fun h => absurd rfl h, fun _ => ⟨fun hh => by omega, fun hh => absurd rfl hh⟩,
        fun h => absurd rfl h, fun _ => m1⟩
    | succ k =>
      have A := hall k
      rw [if_neg (by omega : k + 1 ≠ 0)]
      generalize f ⟨k + 1, rf, ff, nt, ne, es, po, eo⟩ = q2 at A ⊢
      obtain ⟨s'', r'⟩ := q2
      obtain ⟨a1, a2, a3, a4⟩ := A
      refine ⟨fun h1 h2 => ?_, fun h => ⟨fun hh => (a2 h).1 (by omega), fun hh => ?_⟩,
        fun h1 h2 => a3 h1 (by omega), fun h => a4 (by omega)⟩
      · obtain ⟨rfl, hs⟩ := a1 h1 h2
        refine ⟨rfl, ?_⟩
        rw [hs]
        have e : k - (n - s1.clock) = k + 1 - (n + 1 - s1.clock) := by omega
        rw [e]
      · have := (a2 h).2 hh
        omega

/- HOL4: Theorem dec_inc_clock:
  dec_clock (adj_clock 1 0 s) = s -/
theorem dec_inc_clock {α : Type} (s : state α) : dec_clock (adj_clock 1 0 s) = s := by
  simp [dec_clock, adj_clock]

/- HOL4: Theorem do_app_refs_length:
   do_app refs_ffi op vs = SOME res ==>
   LENGTH (FST refs_ffi) <= LENGTH (FST (FST res)) -/
theorem do_app_refs_length {α : Type} (refs_ffi : List (store_v v) × ffi_state α) (op : ast.op)
    (vs : List v) (res : (List (store_v v) × ffi_state α) × result v v) :
    do_app refs_ffi op vs = some res → LENGTH refs_ffi.1 ≤ LENGTH res.1.1 := by
  intro h
  obtain ⟨s, t⟩ := refs_ffi
  obtain ⟨⟨s', t'⟩, r⟩ := res
  exact (Aux.do_app_shape _ _ _ _ _ _ _ h).1

/- HOL4: Theorem is_clock_io_mono_do_app_simple:
  ! xs (st:'ffi state).
   is_clock_io_mono (\st'.
    case do_app (st'.refs, st'.ffi) op xs of
      NONE => (st', Rerr (Rabort Rtype_error))
    | SOME ((refs,ffi),r) =>
      (st' with<| refs := refs; ffi := ffi |>, list_result r)) st -/
theorem is_clock_io_mono_do_app_simple {φ : Type} (op : ast.op) :
    ∀ (xs : List v) (st : state φ),
      is_clock_io_mono (fun (st' : state φ) =>
        match do_app (st'.refs, st'.ffi) op xs with
        | none => (st', Rerr (Rabort Rtype_error))
        | some ((refs, ffi), r) => ({ st' with refs := refs, ffi := ffi }, list_result r)) st := by
  intro xs st
  unfold is_clock_io_mono
  dsimp only
  cases hd : do_app (st.refs, st.ffi) op xs with
  | none =>
    dsimp only
    refine ⟨io_events_mono_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, ?_⟩
    intro clk
    exact ⟨fun _ _ => ⟨rfl, by simp⟩, fun _ => by simp, fun h _ => h, fun _ => io_events_mono_refl _⟩
  | some p =>
    obtain ⟨⟨refs, ffi⟩, r⟩ := p
    dsimp only
    have sh := Aux.do_app_shape _ _ _ _ _ _ _ hd
    refine ⟨do_app_io_events_mono _ _ _ _ _ _ _ hd, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, sh.1, ?_⟩
    intro clk
    refine ⟨fun _ _ => ⟨rfl, ?_⟩, fun _ => ?_, fun h _ => h, fun _ => io_events_mono_refl _⟩
    · simp
    · simp only [Nat.sub_self, ge_iff_le, Nat.zero_le, true_iff]
      intro h; exact ‹¬ _› h

/- HOL4: Theorem is_clock_io_mono_acc_safe:
  !v g. (!st clk. f (st with clock := clk) = f st) /\
  (f st = v \/ f st <> v) /\
  is_clock_io_mono (\st'. g (f st) st') st ==>
  is_clock_io_mono (\st'. g (f st') st') st -/
theorem is_clock_io_mono_acc_safe {α β γ δ : Type} (f : state α → δ) (st : state α) :
    ∀ (v : δ) (g : δ → state α → state α × result β γ),
      (∀ (st : state α) (clk : Nat), f { st with clock := clk } = f st) ∧ (f st = v ∨ f st ≠ v) ∧
          is_clock_io_mono (fun (st' : state α) => g (f st) st') st →
        is_clock_io_mono (fun (st' : state α) => g (f st') st') st := by
  intro v g ⟨hf, _, h⟩
  unfold is_clock_io_mono at h ⊢
  simpa only [hf] using h

/- HOL4: Theorem is_clock_io_mono_if_safe (derived in the source from is_clock_io_mono_acc_safe;
  the stored statement, from hol4/export):
  ⊢ (∀st clk. f (st with clock := clk) ⇔ f st) ∧ is_clock_io_mono (λst'. if f st then j st' else k st') st ⇒
    is_clock_io_mono (λst'. if f st' then j st' else k st') st -/
theorem is_clock_io_mono_if_safe {β γ δ : Type} (f : state δ → Prop)
    (j k : state δ → state δ × result β γ) (st : state δ) :
    (∀ (st : state δ) (clk : Nat), (f { st with clock := clk } ↔ f st)) ∧
        is_clock_io_mono (fun (st' : state δ) => if f st then j st' else k st') st →
      is_clock_io_mono (fun (st' : state δ) => if f st' then j st' else k st') st := by
  intro ⟨hf, h⟩
  unfold is_clock_io_mono at h ⊢
  simpa only [hf] using h

/- HOL4: Theorem is_clock_io_mono_option_case_safe (derived in the source from
  is_clock_io_mono_acc_safe; the stored statement, from hol4/export):
  ⊢ (∀st clk. f (st with clock := clk) = f st) ∧
    is_clock_io_mono (λst'. case f st of NONE => g st' | SOME x => h x st') st ⇒
    is_clock_io_mono (λst'. case f st' of NONE => g st' | SOME x => h x st') st -/
theorem is_clock_io_mono_option_case_safe {α β γ δ : Type} (f : state α → Option δ)
    (g : state α → state α × result β γ) (h : δ → state α → state α × result β γ) (st : state α) :
    (∀ (st : state α) (clk : Nat), f { st with clock := clk } = f st) ∧
        is_clock_io_mono (fun (st' : state α) =>
          match f st with
          | none => g st'
          | some x => h x st') st →
      is_clock_io_mono (fun (st' : state α) =>
        match f st' with
        | none => g st'
        | some x => h x st') st := by
  intro ⟨hf, h⟩
  unfold is_clock_io_mono at h ⊢
  simpa only [hf] using h

/- HOL4: Theorem is_clock_io_mono_match_case_safe (derived in the source from
  is_clock_io_mono_acc_safe; the stored statement, from hol4/export):
  ⊢ (∀st clk. f (st with clock := clk) = f st) ∧
    is_clock_io_mono (λst'. case f st of No_match => g st' | Match_type_error => h st' | Match env => j env st') st ⇒
    is_clock_io_mono (λst'. case f st' of No_match => g st' | Match_type_error => h st' | Match env => j env st') st -/
theorem is_clock_io_mono_match_case_safe {α β γ δ : Type} (f : state α → match_result δ)
    (g h : state α → state α × result β γ) (j : δ → state α → state α × result β γ)
    (st : state α) :
    (∀ (st : state α) (clk : Nat), f { st with clock := clk } = f st) ∧
        is_clock_io_mono (fun (st' : state α) =>
          match f st with
          | No_match => g st'
          | Match_type_error => h st'
          | Match env => j env st') st →
      is_clock_io_mono (fun (st' : state α) =>
        match f st' with
        | No_match => g st'
        | Match_type_error => h st'
        | Match env => j env st') st := by
  intro ⟨hf, h⟩
  unfold is_clock_io_mono at h ⊢
  simpa only [hf] using h

/- HOL4: Theorem is_clock_io_mono_match_case_pair_safe (derived in the source from
  is_clock_io_mono_acc_safe; the stored statement, from hol4/export):
  ⊢ (∀st clk. f (st with clock := clk) = f st) ∧
    is_clock_io_mono (λst'. (st',case f st of No_match => g st' | Match_type_error => h st' | Match env => j env st')) st ⇒
    is_clock_io_mono (λst'. (st',case f st' of No_match => g st' | Match_type_error => h st' | Match env => j env st')) st -/
theorem is_clock_io_mono_match_case_pair_safe {α β γ δ : Type} (f : state α → match_result δ)
    (g h : state α → result β γ) (j : δ → state α → result β γ) (st : state α) :
    (∀ (st : state α) (clk : Nat), f { st with clock := clk } = f st) ∧
        is_clock_io_mono (fun (st' : state α) =>
          (st',
           match f st with
           | No_match => g st'
           | Match_type_error => h st'
           | Match env => j env st')) st →
      is_clock_io_mono (fun (st' : state α) =>
        (st',
         match f st' with
         | No_match => g st'
         | Match_type_error => h st'
         | Match env => j env st')) st := by
  intro ⟨hf, h⟩
  unfold is_clock_io_mono at h ⊢
  simpa only [hf] using h

/- HOL4: Theorem is_clock_io_mono_do_eval_res[local]:
  is_clock_io_mono (λs. do_eval_res vs s) s -/
theorem is_clock_io_mono_do_eval_res {α : Type} (vs : List v) (s : state α) :
    is_clock_io_mono (fun (s : state α) => do_eval_res vs s) s := by
  have h1 := Aux.do_eval_res_frame vs s s rfl rfl rfl rfl
  have h2 := fun clk => Aux.do_eval_res_frame vs s ({ s with clock := clk } : state α) rfl rfl rfl rfl
  generalize hp : do_eval_res vs s = p at h1 h2
  unfold is_clock_io_mono
  simp only [hp, h2]
  obtain ⟨s1, r⟩ := p
  simp only [Prod.mk.injEq] at h1
  obtain ⟨h1a, -⟩ := h1
  obtain ⟨c, rf, ff, nt, ne, es, po, eo⟩ := s1
  cases h1a
  refine ⟨io_events_mono_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, ?_⟩
  intro clk
  refine ⟨fun _ _ => ?_, fun h => ⟨fun _ => h, fun _ => ?_⟩, fun h _ => h,
    fun _ => io_events_mono_refl _⟩
  all_goals simp

theorem Aux.clock_of_cut {α β : Type} (f : state α → state α × result β v) (s : state α)
    (mono : ∀ s t r, f s = (t,r) → Aux.Mono s t)
    (cut : ∀ d s t r, f s = (t,r) → d ≤ s.clock → Aux.clockResult d t r (f (Aux.trimClock d s))) :
    is_clock_io_mono f s := by
  unfold is_clock_io_mono
  generalize hs : f s = p
  obtain ⟨t,r⟩ := p
  obtain ⟨hc, ht, hx, hl, hf⟩ := mono s t r hs
  refine ⟨call_FFI_rel_io_events_mono _ _ hf, hc, ht, hx, hl, ?_⟩
  intro k
  generalize hq : f {s with clock := k} = q
  obtain ⟨u,r'⟩ := q
  by_cases hk : k ≤ s.clock
  · have hh := cut (s.clock - k) s t r hs (by omega)
    have hclock : Aux.trimClock (s.clock-k) s = {s with clock := k} := by
      unfold Aux.trimClock
      rw [show s.clock - (s.clock-k) = k by omega]
    rw [hclock, hq] at hh
    by_cases hd : s.clock - k ≤ t.clock
    · obtain ⟨hu, he⟩ := Prod.mk.inj (hh.1 hd)
      subst u r'
      refine ⟨fun _ _ => ⟨rfl, ?_⟩, fun hr => ⟨fun _ => hr, fun _ => by omega⟩,
        fun hr _ => hr, fun _ => io_events_mono_refl _⟩
      unfold Aux.trimClock
      rw [show t.clock - (s.clock-k) = k - (s.clock-t.clock) by omega]
    · obtain ⟨he, hf'⟩ := hh.2 (by omega)
      obtain ⟨_, hr'⟩ := Prod.mk.inj he
      subst r'
      exact ⟨fun h => absurd rfl h, fun _ => ⟨fun h => False.elim (by omega), fun h => absurd rfl h⟩,
        fun h => absurd rfl h, fun _ => call_FFI_rel_io_events_mono _ _ hf'⟩
  · have hh := cut (k-s.clock) _ u r' hq (by change k-s.clock ≤ k; omega)
    have hclock : Aux.trimClock (k-s.clock) ({s with clock := k} : state α) = s := by
      unfold Aux.trimClock
      dsimp only
      rw [show k - (k-s.clock) = s.clock by omega]
    rw [hclock, hs] at hh
    by_cases hd : k-s.clock ≤ u.clock
    · obtain ⟨ht, he⟩ := Prod.mk.inj (hh.1 hd)
      subst t r
      refine ⟨fun _ _ => ⟨rfl, ?_⟩, fun hr => ⟨fun _ => hr, fun _ => by omega⟩,
        fun hr _ => hr, fun h => False.elim (by omega)⟩
      have huc := (mono _ _ _ hq).1
      change u.clock ≤ k at huc
      have he : k - (s.clock - (u.clock - (k-s.clock))) = u.clock := by omega
      simp only [Aux.trimClock, he]
    · have he := (Prod.mk.inj (hh.2 (by omega)).1).2
      subst r
      exact ⟨fun _ h => absurd rfl h, fun h => absurd rfl h, fun _ h => False.elim (by omega),
        fun h => False.elim (by omega)⟩

/- HOL4: Theorem is_clock_io_mono_evaluate:
   (!(s : 'ffi state) env es. is_clock_io_mono (\s. evaluate s env es) s) /\
   (!(s : 'ffi state) env v pes err_v.
        is_clock_io_mono (\s. evaluate_match s env v pes err_v) s) /\
   (!(s : 'ffi state) env ds.
        is_clock_io_mono (\s. evaluate_decs s env ds) s) -/
theorem is_clock_io_mono_evaluate {φ : Type} :
    (∀ (s : state φ) (env : sem_env v) (es : List exp),
      is_clock_io_mono (fun (s : state φ) => evaluate s env es) s) ∧
    (∀ (s : state φ) (env : sem_env v) (v : semanticPrimitives.v) (pes : List (pat × exp))
        (err_v : semanticPrimitives.v),
      is_clock_io_mono (fun (s : state φ) => evaluate_match s env v pes err_v) s) ∧
    (∀ (s : state φ) (env : sem_env v) (ds : List dec),
      is_clock_io_mono (fun (s : state φ) => evaluate_decs s env ds) s) := by
  refine ⟨?_, ?_, ?_⟩
  · intro s env xs
    exact Aux.clock_of_cut (fun u => evaluate u env xs) s (fun _ _ _ h => (Aux.eval_mono h).1)
      (fun d u t r h => (Aux.clockRuns d _ _).1 u env xs t r rfl rfl h)
  · intro s env x ps err
    exact Aux.clock_of_cut (fun u => evaluate_match u env x ps err) s (fun _ _ _ h => (Aux.eval_match_mono h).1)
      (fun d u t r h => (Aux.clockRuns d _ _).2.1 u env x ps err t r rfl rfl h)
  · intro s env ds
    exact Aux.clock_of_cut (fun u => evaluate_decs u env ds) s (fun _ _ _ h => Aux.eval_decs_mono h)
      (fun d u t r h => (Aux.clockRuns d _ _).2.2 u env ds t r rfl rfl h)

/- HOL4: Theorem is_clock_io_mono_evaluate_decs:
  !s e p. is_clock_io_mono (\s. evaluate_decs s e p) s -/
theorem is_clock_io_mono_evaluate_decs {α : Type} :
    ∀ (s : state α) (e : sem_env v) (p : List dec),
      is_clock_io_mono (fun (s : state α) => evaluate_decs s e p) s := by
  exact is_clock_io_mono_evaluate.2.2

/- HOL4: Theorem is_clock_io_mono_extra:
   (!s. is_clock_io_mono f s)
    ==> f s = (s', r) /\ ~ (r = Rerr (Rabort Rtimeout_error))
    ==> f (s with clock := s.clock + extra)
        = (s' with clock := s'.clock + extra,r) -/
theorem is_clock_io_mono_extra {α β γ : Type} (f : state α → state α × result β γ) (s s' : state α)
    (r : result β γ) (extra : Nat) :
    (∀ (s : state α), is_clock_io_mono f s) →
      f s = (s', r) ∧ ¬ (r = Rerr (Rabort Rtimeout_error)) →
        f { s with clock := s.clock + extra } = ({ s' with clock := s'.clock + extra }, r) := by
  intro H ⟨hf, hr⟩
  have h := H s
  unfold is_clock_io_mono at h
  rw [hf] at h
  obtain ⟨_, hc, _, _, _, hall⟩ := h
  have h2 := hall (s.clock + extra)
  generalize hg : f { s with clock := s.clock + extra } = q at h2
  obtain ⟨s'', r'⟩ := q
  obtain ⟨h2a, h2b, _, _⟩ := h2
  have hr' : r' ≠ Rerr (Rabort Rtimeout_error) := (h2b hr).1 (by omega)
  obtain ⟨rfl, rfl⟩ := h2a hr' hr
  have e : s.clock + extra - (s.clock - s'.clock) = s'.clock + extra := by omega
  rw [e]

/- HOL4: Theorem is_clock_io_mono_extra_mono:
   (!s. is_clock_io_mono f s)
    ==> io_events_mono (FST(f s)).ffi
     (FST(f (s with clock := s.clock + extra))).ffi -/
theorem is_clock_io_mono_extra_mono {α β γ : Type} (f : state α → state α × result β γ) (s : state α)
    (extra : Nat) :
    (∀ (s : state α), is_clock_io_mono f s) →
      io_events_mono (f s).1.ffi (f { s with clock := s.clock + extra }).1.ffi := by
  intro H
  have h := H { s with clock := s.clock + extra }
  unfold is_clock_io_mono at h
  have e : ({ ({ s with clock := s.clock + extra } : state α) with clock := s.clock } : state α) = s := rfl
  generalize hg : f { s with clock := s.clock + extra } = q at h
  obtain ⟨s', r⟩ := q
  obtain ⟨_, _, _, _, _, hall⟩ := h
  have h2 := hall s.clock
  rw [e] at h2
  generalize hg2 : f s = q2 at h2
  obtain ⟨s'', r''⟩ := q2
  obtain ⟨_, _, _, h4⟩ := h2
  exact h4 (by simp)

/- HOL4: Theorem evaluate_add_to_clock:
   !(s:'ffi state) env es s' r extra.
    evaluate s env es = (s',r) ∧
    r ≠ Rerr (Rabort Rtimeout_error) ⇒
    evaluate (s with clock := s.clock + extra) env es =
    (s' with clock := s'.clock + extra,r) -/
theorem evaluate_add_to_clock {φ : Type} :
    ∀ (s : state φ) (env : sem_env v) (es : List exp) (s' : state φ) (r : result (List v) v)
      (extra : Nat),
      evaluate s env es = (s', r) ∧ r ≠ Rerr (Rabort Rtimeout_error) →
        evaluate { s with clock := s.clock + extra } env es = ({ s' with clock := s'.clock + extra }, r) := by
  intro s env es s' r extra
  exact is_clock_io_mono_extra (fun t => evaluate t env es) s s' r extra (fun t => is_clock_io_mono_evaluate.1 t env es)

/- HOL4: Theorem evaluate_match_add_to_clock:
   !(s:'ffi state) env v pes err_v s' r extra.
    evaluate_match s env v pes err_v = (s', r) ∧
    r ≠ Rerr (Rabort Rtimeout_error) ⇒
    evaluate_match (s with clock := s.clock + extra) env v pes err_v =
      (s' with clock := s'.clock + extra,r) -/
theorem evaluate_match_add_to_clock {φ : Type} :
    ∀ (s : state φ) (env : sem_env v) (v : semanticPrimitives.v) (pes : List (pat × exp))
      (err_v : semanticPrimitives.v) (s' : state φ)
      (r : result (List semanticPrimitives.v) semanticPrimitives.v) (extra : Nat),
      evaluate_match s env v pes err_v = (s', r) ∧ r ≠ Rerr (Rabort Rtimeout_error) →
        evaluate_match { s with clock := s.clock + extra } env v pes err_v =
          ({ s' with clock := s'.clock + extra }, r) := by
  intro s env v pes err_v s' r extra
  exact is_clock_io_mono_extra (fun t => evaluate_match t env v pes err_v) s s' r extra (fun t => is_clock_io_mono_evaluate.2.1 t env v pes err_v)

/- HOL4: Theorem list_result_eq_Rval[simp]:
  list_result r = Rval r' ⇔ ∃v. r' = [v] ∧ r = Rval v -/
theorem list_result_eq_Rval {α β : Type} (r : result α β) (r' : List α) :
    list_result r = Rval r' ↔ ∃ v, r' = [v] ∧ r = Rval v := by
  cases r <;> simp [list_result, eq_comm]

/- HOL4: Theorem list_result_eq_Rerr[simp]:
  list_result r = Rerr e ⇔ r = Rerr e -/
theorem list_result_eq_Rerr {α β : Type} (r : result α β) (e : error_result β) :
    list_result r = Rerr e ↔ r = Rerr e := by
  cases r <;> simp [list_result]

/- HOL4: Theorem result_rel_list_result[simp]:
  result_rel (LIST_REL R) Q (list_result r1) (list_result r2) ⇔
  result_rel R Q r1 r2 -/
theorem result_rel_list_result {α β γ δ : Type} (R : α → β → Prop) (Q : γ → δ → Prop)
    (r1 : result α γ) (r2 : result β δ) :
    result_rel (LIST_REL R) Q (list_result r1) (list_result r2) ↔ result_rel R Q r1 r2 := by
  cases r1 <;> cases r2 <;> simp [list_result, result_rel, LIST_REL]

/- HOL4: Theorem list_result_inj:
  list_result x = list_result y ⇒ x = y -/
theorem list_result_inj {α β : Type} (x y : result α β) : list_result x = list_result y → x = y := by
  cases x <;> cases y <;> simp [list_result]

/- HOL4: Theorem evaluate_length:
   (∀(s:'ffi state) e p s' r. evaluate s e p = (s',Rval r) ⇒ LENGTH r = LENGTH p) ∧
   (∀(s:'ffi state) e v p er s' r. evaluate_match s e v p er = (s',Rval r) ⇒ LENGTH r = 1) ∧
   (∀(s:'ffi state) e ds s' r. evaluate_decs s e ds = (s',Rval r) ⇒ T) -/
theorem evaluate_length {φ : Type} :
    (∀ (s : state φ) (e : sem_env v) (p : List exp) (s' : state φ) (r : List v),
      evaluate s e p = (s', Rval r) → LENGTH r = LENGTH p) ∧
    (∀ (s : state φ) (e : sem_env v) (v : semanticPrimitives.v) (p : List (pat × exp))
        (er : semanticPrimitives.v) (s' : state φ) (r : List semanticPrimitives.v),
      evaluate_match s e v p er = (s', Rval r) → LENGTH r = 1) ∧
    (∀ (s : state φ) (e : sem_env v) (ds : List dec) (s' : state φ) (r : sem_env v),
      evaluate_decs s e ds = (s', Rval r) → True) := by
  exact ⟨fun _ _ _ _ r h => (Aux.eval_mono h).2 r rfl,
    fun _ _ _ _ _ _ r h => (Aux.eval_match_mono h).2 r rfl, fun _ _ _ _ _ _ => trivial⟩

/- HOL4: Theorem evaluate_nil[simp]:
   ∀(s:'ffi state) env. evaluate s env [] = (s,Rval []) -/
theorem evaluate_nil {φ : Type} : ∀ (s : state φ) (env : sem_env v), evaluate s env [] = (s, Rval []) := by
  intro s env; rw [evaluate]

/- HOL4: Theorem evaluate_sing:
   ∀(s:'ffi state) env e s' vs. evaluate s env [e] = (s',Rval vs) ⇒ ∃v. vs = [v] -/
theorem evaluate_sing {φ : Type} :
    ∀ (s : state φ) (env : sem_env v) (e : exp) (s' : state φ) (vs : List v),
      evaluate s env [e] = (s', Rval vs) → ∃ v, vs = [v] := by
  intro s env e s' vs h
  have hl := (Aux.eval_mono h).2 vs rfl
  cases vs with
  | nil => simp at hl
  | cons x t =>
    cases t with
    | nil => exact ⟨x, rfl⟩
    | cons => simp at hl

/- HOL4: Theorem evaluate_cons:
  ∀(s:'ffi state) env e es.
   evaluate s env (e::es) =
     case evaluate s env [e] of
     | (s', Rval vs) =>
      (case evaluate s' env es of
       | (s'', Rval vs') => (s'', Rval (vs++vs'))
       | err => err)
     | err => err -/
theorem evaluate_cons {φ : Type} :
    ∀ (s : state φ) (env : sem_env v) (e : exp) (es : List exp),
      evaluate s env (e :: es) =
        (match evaluate s env [e] with
         | (s', Rval vs) =>
           (match evaluate s' env es with
            | (s'', Rval vs') => (s'', Rval (vs ++ vs'))
            | err => err)
         | err => err) := by
  intro s env e es
  cases es with
  | nil =>
    generalize evaluate s env [e] = p
    obtain ⟨s', r⟩ := p
    cases r with
    | Rval vs => simp only [evaluate_nil, List.append_nil]
    | Rerr err => rfl
  | cons e2 es =>
    rw [Aux.eval_cons_cons]
    have hl := Aux.eval_mono (st := s) (env := env) (es := [e]) rfl
    generalize evaluate s env [e] = p at hl ⊢
    obtain ⟨s', r⟩ := p
    cases r with
    | Rval vs =>
      have := hl.2 vs rfl
      obtain ⟨x, rfl⟩ : ∃ x, vs = [x] := by
        cases vs with
        | nil => simp at this
        | cons x t =>
          cases t with
          | nil => exact ⟨x, rfl⟩
          | cons => simp at this
      dsimp only
      generalize evaluate s' env (e2 :: es) = q
      obtain ⟨s'', r'⟩ := q
      cases r' <;> rfl
    | Rerr err => rfl

/- HOL4: Theorem evaluate_append:
  ∀(s:'ffi state) env xs ys.
   evaluate s env (xs ++ ys) =
     case evaluate s env xs of
     | (s', Rval vs) =>
      (case evaluate s' env ys of
       | (s'', Rval vs') => (s'', Rval (vs++vs'))
       | err => err)
     | err => err -/
theorem evaluate_append {φ : Type} :
    ∀ (s : state φ) (env : sem_env v) (xs ys : List exp),
      evaluate s env (xs ++ ys) =
        (match evaluate s env xs with
         | (s', Rval vs) =>
           (match evaluate s' env ys with
            | (s'', Rval vs') => (s'', Rval (vs ++ vs'))
            | err => err)
         | err => err) := by
  intro s env xs ys
  induction xs generalizing s with
  | nil =>
    rw [evaluate_nil, List.nil_append]
    dsimp only
    generalize evaluate s env ys = q
    obtain ⟨s'', r'⟩ := q
    cases r' <;> rfl
  | cons x xs ih =>
    rw [List.cons_append, evaluate_cons s env x (xs ++ ys), evaluate_cons s env x xs]
    generalize evaluate s env [x] = p
    obtain ⟨s', r⟩ := p
    cases r with
    | Rval vs =>
      dsimp only
      rw [ih s']
      generalize evaluate s' env xs = q
      obtain ⟨s'', r'⟩ := q
      cases r' with
      | Rval vs' =>
        dsimp only
        generalize evaluate s'' env ys = q2
        obtain ⟨s3, r3⟩ := q2
        cases r3 with
        | Rval vs3 => simp only [List.append_assoc]
        | Rerr e => rfl
      | Rerr e => rfl
    | Rerr err => rfl

/- HOL4: Theorem evaluate_decs_nil[simp]:
   ∀(s:'ffi state) env.
    evaluate_decs s env [] = (s,Rval <| v := nsEmpty; c := nsEmpty |>) -/
theorem evaluate_decs_nil {φ : Type} :
    ∀ (s : state φ) (env : sem_env v),
      evaluate_decs s env [] = (s, Rval { v := nsEmpty, c := nsEmpty }) := by
  intro s env; rw [evaluate_decs]

/- HOL4: Theorem evaluate_decs_cons:
  ∀(s:'ffi state) env d ds.
   evaluate_decs s env (d::ds) =
     case evaluate_decs s env [d] of
     | (s1, Rval env1) =>
      (case evaluate_decs s1 (extend_dec_env env1 env) ds of
       | (s2, r) => (s2, combine_dec_result env1 r)
       | err => err)
     | err => err
  Lean: the inner row `err => err` can never be reached (the row `(s2, r)` matches every pair;
  HOL4 drops it, see hol4/export); Lean rejects a redundant row, so it is left out. -/
theorem evaluate_decs_cons {φ : Type} :
    ∀ (s : state φ) (env : sem_env v) (d : dec) (ds : List dec),
      evaluate_decs s env (d :: ds) =
        (match evaluate_decs s env [d] with
         | (s1, Rval env1) =>
           (match evaluate_decs s1 (extend_dec_env env1 env) ds with
            | (s2, r) => (s2, combine_dec_result env1 r))
         | err => err) := by
  intro s env d ds
  cases ds with
  | nil =>
    generalize evaluate_decs s env [d] = p
    obtain ⟨s1, r⟩ := p
    cases r with
    | Rval env1 =>
      simp only [evaluate_decs_nil, combine_dec_result, (namespaceProps.nsAppend_nsEmpty _).2]
    | Rerr e => rfl
  | cons d2 ds =>
    rw [Aux.eval_decs_cons_cons]
    generalize evaluate_decs s env [d] = p
    obtain ⟨s1, r⟩ := p
    cases r <;> rfl

/- HOL4: Theorem evaluate_decs_append:
  ∀ds1 s env ds2.
    evaluate_decs s env (ds1 ++ ds2) =
    case evaluate_decs s env ds1 of
      (s1,Rval env1) =>
        (case evaluate_decs s1 (extend_dec_env env1 env) ds2 of
           (s2,r) => (s2,combine_dec_result env1 r))
    | (s1,Rerr v7) => (s1,Rerr v7) -/
theorem evaluate_decs_append {α : Type} :
    ∀ (ds1 : List dec) (s : state α) (env : sem_env v) (ds2 : List dec),
      evaluate_decs s env (ds1 ++ ds2) =
        (match evaluate_decs s env ds1 with
         | (s1, Rval env1) =>
           (match evaluate_decs s1 (extend_dec_env env1 env) ds2 with
            | (s2, r) => (s2, combine_dec_result env1 r))
         | (s1, Rerr v7) => (s1, Rerr v7)) := by
  intro ds1
  induction ds1 with
  | nil =>
    intro s env ds2
    rw [evaluate_decs_nil, List.nil_append]
    dsimp only
    have e1 : extend_dec_env { v := nsEmpty, c := nsEmpty } env = env := by
      simp only [extend_dec_env, (namespaceProps.nsAppend_nsEmpty _).2]
    rw [e1]
    generalize evaluate_decs s env ds2 = q
    obtain ⟨s2, r⟩ := q
    cases r with
    | Rval env2 => simp only [combine_dec_result, (namespaceProps.nsAppend_nsEmpty _).1]
    | Rerr e => rfl
  | cons d ds1 ih =>
    intro s env ds2
    rw [List.cons_append, evaluate_decs_cons s env d (ds1 ++ ds2), evaluate_decs_cons s env d ds1]
    generalize evaluate_decs s env [d] = p
    obtain ⟨s1, r⟩ := p
    cases r with
    | Rval env1 =>
      dsimp only
      rw [ih]
      generalize evaluate_decs s1 (extend_dec_env env1 env) ds1 = q
      obtain ⟨s2, r2⟩ := q
      cases r2 with
      | Rval env2 =>
        dsimp only [combine_dec_result]
        have e2 : extend_dec_env env2 (extend_dec_env env1 env) =
            extend_dec_env { v := nsAppend env2.v env1.v, c := nsAppend env2.c env1.c } env := by
          simp only [extend_dec_env, namespaceProps.nsAppend_assoc]
        rw [e2]
        generalize evaluate_decs s2 _ ds2 = q2
        obtain ⟨s3, r3⟩ := q2
        cases r3 with
        | Rval env3 =>
          simp only [namespaceProps.nsAppend_assoc]
        | Rerr e => rfl
      | Rerr e => rfl
    | Rerr e => rfl

/- HOL4: Theorem evaluate_match_list_result:
   evaluate_match s e v p er = (s',r) ⇒
   ∃r'. r = list_result r' -/
theorem evaluate_match_list_result {α : Type} (s : state α) (e : sem_env v) (v : semanticPrimitives.v)
    (p : List (pat × exp)) (er : semanticPrimitives.v) (s' : state α)
    (r : result (List semanticPrimitives.v) semanticPrimitives.v) :
    evaluate_match s e v p er = (s', r) → ∃ r', r = list_result r' := by
  intro h
  have hl := (Aux.eval_match_mono h).2
  cases r with
  | Rval vs =>
    have := hl vs rfl
    cases vs with
    | nil => simp at this
    | cons x t =>
      cases t with
      | nil => exact ⟨Rval x, rfl⟩
      | cons => simp at this
  | Rerr e => exact ⟨Rerr e, rfl⟩

/- HOL4: Theorem evaluate_decs_add_to_clock:
   !s e p s' r extra.
   evaluate_decs s e p = (s',r) ∧
   r ≠ Rerr (Rabort Rtimeout_error) ⇒
   evaluate_decs (s with clock := s.clock + extra) e p =
   (s' with clock := s'.clock + extra,r) -/
theorem evaluate_decs_add_to_clock {α : Type} :
    ∀ (s : state α) (e : sem_env v) (p : List dec) (s' : state α) (r : result (sem_env v) v)
      (extra : Nat),
      evaluate_decs s e p = (s', r) ∧ r ≠ Rerr (Rabort Rtimeout_error) →
        evaluate_decs { s with clock := s.clock + extra } e p =
          ({ s' with clock := s'.clock + extra }, r) := by
  intro s env p s' r extra
  exact is_clock_io_mono_extra (fun t => evaluate_decs t env p) s s' r extra (fun t => is_clock_io_mono_evaluate.2.2 t env p)

/- HOL4: Theorem add_lemma[local]:
  !(k:num) k'. ?extra. k = k' + extra ∨ k' = k + extra -/
theorem add_lemma : ∀ (k k' : Nat), ∃ extra, k = k' + extra ∨ k' = k + extra := by
  intro k k'
  by_cases h : k' ≤ k
  · exact ⟨k - k', Or.inl (by omega)⟩
  · exact ⟨k' - k, Or.inr (by omega)⟩

/- HOL4: Theorem with_clock_ffi[local]:
  (s with clock := k).ffi = s.ffi -/
theorem with_clock_ffi {α : Type} (s : state α) (k : Nat) : ({ s with clock := k } : state α).ffi = s.ffi := by
  rfl

/- HOL4: Theorem evaluate_decs_clock_determ:
 !s e p s1 r1 s2 r2 k1 k2.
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
    s1.ffi = s2.ffi ∧ r1 = r2
  Lean: the rows are tried in order, as in HOL4 (hol4/export shows the expanded case). -/
theorem evaluate_decs_clock_determ {α : Type} :
    ∀ (s : state α) (e : sem_env v) (p : List dec) (s1 : state α) (r1 : result (sem_env v) v)
      (s2 : state α) (r2 : result (sem_env v) v) (k1 k2 : Nat),
      evaluate_decs { s with clock := k1 } e p = (s1, r1) ∧
          evaluate_decs { s with clock := k2 } e p = (s2, r2) →
        (match (r1, r2) with
         | (Rerr (Rabort Rtimeout_error), Rerr (Rabort Rtimeout_error)) => True
         | (Rerr (Rabort Rtimeout_error), _) => k1 < k2
         | (_, Rerr (Rabort Rtimeout_error)) => k2 < k1
         | _ => s1.ffi = s2.ffi ∧ r1 = r2) := by
  intro s e p s1 r1 s2 r2 k1 k2 ⟨h1, h2⟩
  have h := is_clock_io_mono_evaluate_decs { s with clock := k1 } e p
  unfold is_clock_io_mono at h
  simp only [h1] at h
  have hh := h.2.2.2.2.2 k2
  simp only [h2] at hh
  split
  · trivial
  · have hn : r2 ≠ Rerr (Rabort Rtimeout_error) := by grind
    have := hh.2.2.1 hn
    grind
  · have hn : r1 ≠ Rerr (Rabort Rtimeout_error) := by grind
    have := (hh.2.1 hn).mp
    grind
  · rename_i _ _ hfirst hsecond
    have hn1 : r1 ≠ Rerr (Rabort Rtimeout_error) := fun he => hfirst r2 (by rw [he])
    have hn2 : r2 ≠ Rerr (Rabort Rtimeout_error) := fun he => hsecond r1 (by rw [he])
    obtain ⟨hr, hs⟩ := hh.1 hn2 hn1
    exact ⟨by rw [hs], hr.symm⟩

/- HOL4: Theorem evaluate_add_to_clock_io_events_mono:
   (∀(s:'ffi state) e d extra.
     io_events_mono (FST(evaluate s e d)).ffi
     (FST(evaluate (s with clock := s.clock + extra) e d)).ffi) ∧
   (∀(s:'ffi state) e v d er extra.
     io_events_mono (FST(evaluate_match s e v d er)).ffi
     (FST(evaluate_match (s with clock := s.clock + extra) e v d er)).ffi) -/
theorem evaluate_add_to_clock_io_events_mono {φ : Type} :
    (∀ (s : state φ) (e : sem_env v) (d : List exp) (extra : Nat),
      io_events_mono (evaluate s e d).1.ffi (evaluate { s with clock := s.clock + extra } e d).1.ffi) ∧
    (∀ (s : state φ) (e : sem_env v) (v : semanticPrimitives.v) (d : List (pat × exp))
        (er : semanticPrimitives.v) (extra : Nat),
      io_events_mono (evaluate_match s e v d er).1.ffi
        (evaluate_match { s with clock := s.clock + extra } e v d er).1.ffi) := by
  exact ⟨fun s e d k => is_clock_io_mono_extra_mono (fun t => evaluate t e d) s k
      (fun t => is_clock_io_mono_evaluate.1 t e d),
    fun s e v d er k => is_clock_io_mono_extra_mono (fun t => evaluate_match t e v d er) s k
      (fun t => is_clock_io_mono_evaluate.2.1 t e v d er)⟩

/- HOL4: Theorem evaluate_decs_add_to_clock_io_events_mono:
   ∀s e d.
    io_events_mono
    (FST(evaluate_decs s e d)).ffi
    (FST(evaluate_decs (s with clock := s.clock + extra) e d)).ffi -/
theorem evaluate_decs_add_to_clock_io_events_mono {α : Type} (extra : Nat) :
    ∀ (s : state α) (e : sem_env v) (d : List dec),
      io_events_mono (evaluate_decs s e d).1.ffi
        (evaluate_decs { s with clock := s.clock + extra } e d).1.ffi := by
  exact fun s e d => is_clock_io_mono_extra_mono (fun t => evaluate_decs t e d) s extra
    (fun t => is_clock_io_mono_evaluate_decs t e d)

/- HOL4: Theorem evaluate_decs_ffi_mono_clock:
   ∀k1 k2 s e p.
    k1 ≤ k2 ⇒
    io_events_mono
    (FST (evaluate_decs (s with clock := k1) e p)).ffi
    (FST (evaluate_decs (s with clock := k2) e p)).ffi -/
theorem evaluate_decs_ffi_mono_clock {α : Type} :
    ∀ (k1 k2 : Nat) (s : state α) (e : sem_env v) (p : List dec),
      k1 ≤ k2 →
        io_events_mono (evaluate_decs { s with clock := k1 } e p).1.ffi
          (evaluate_decs { s with clock := k2 } e p).1.ffi := by
  intro k1 k2 s e p hk
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  exact evaluate_decs_add_to_clock_io_events_mono d { s with clock := k1 } e p

/- HOL4: Theorem evaluate_next_type_stamp_mono:
   (evaluate (s:'ffi state) env es = (s',res1) ==>
    s.next_type_stamp ≤ s'.next_type_stamp) /\
   (evaluate_match (s:'ffi state) env v pes err_v = (s',res2) ==>
    s.next_type_stamp ≤ s'.next_type_stamp) /\
   (evaluate_decs (s:'ffi state) env ds = (s',res3) ==>
    s.next_type_stamp ≤ s'.next_type_stamp) -/
theorem evaluate_next_type_stamp_mono {φ : Type} (s : state φ) (env : sem_env v) (es : List exp)
    (s' : state φ) (res1 : result (List v) v) (pes : List (pat × exp)) (ds : List dec)
    (res3 : result (sem_env v) v) (res2 : result (List v) v) (err_v : v) (v : semanticPrimitives.v) :
    (evaluate s env es = (s', res1) → s.next_type_stamp ≤ s'.next_type_stamp) ∧
    (evaluate_match s env v pes err_v = (s', res2) → s.next_type_stamp ≤ s'.next_type_stamp) ∧
    (evaluate_decs s env ds = (s', res3) → s.next_type_stamp ≤ s'.next_type_stamp) := by
  exact ⟨fun h => (Aux.eval_mono h).1.2.1, fun h => (Aux.eval_match_mono h).1.2.1,
    fun h => (Aux.eval_decs_mono h).2.1⟩

/- HOL4: Theorem evaluate_next_exn_stamp_mono:
   (evaluate (s:'ffi state) env es = (s',res1) ==>
    s.next_exn_stamp ≤ s'.next_exn_stamp) /\
   (evaluate_match (s:'ffi state) env v pes err_v = (s',res2) ==>
    s.next_exn_stamp ≤ s'.next_exn_stamp) /\
   (evaluate_decs (s:'ffi state) env ds = (s',res3) ==>
    s.next_exn_stamp ≤ s'.next_exn_stamp) -/
theorem evaluate_next_exn_stamp_mono {φ : Type} (s : state φ) (env : sem_env v) (es : List exp)
    (s' : state φ) (res1 : result (List v) v) (pes : List (pat × exp)) (ds : List dec)
    (res3 : result (sem_env v) v) (res2 : result (List v) v) (err_v : v) (v : semanticPrimitives.v) :
    (evaluate s env es = (s', res1) → s.next_exn_stamp ≤ s'.next_exn_stamp) ∧
    (evaluate_match s env v pes err_v = (s', res2) → s.next_exn_stamp ≤ s'.next_exn_stamp) ∧
    (evaluate_decs s env ds = (s', res3) → s.next_exn_stamp ≤ s'.next_exn_stamp) := by
  exact ⟨fun h => (Aux.eval_mono h).1.2.2.1, fun h => (Aux.eval_match_mono h).1.2.2.1,
    fun h => (Aux.eval_decs_mono h).2.2.1⟩

/- HOL4: Theorem evaluate_case_eqs (derived in the source as the conjunction of pair_case_eq,
  result_case_eq, error_result_case_eq, bool_case_eq, option_case_eq, list_case_eq,
  exp_or_val_case_eq and match_result_case_eq; the stored statement, from hol4/export):
  ⊢ (pair_CASE p f = v ⇔ ∃x y. p = (x,y) ∧ f x y = v) ∧
    (result_CASE x f f0 = v ⇔ (∃a. x = Rval a ∧ f a = v) ∨ ∃e. x = Rerr e ∧ f0 e = v) ∧
    (error_result_CASE x f f0 = v ⇔ (∃a. x = Rraise a ∧ f a = v) ∨ ∃a. x = Rabort a ∧ f0 a = v) ∧
    ((if x then t1 else t2) = v ⇔ (x ⇔ T) ∧ t1 = v ∨ (x ⇔ F) ∧ t2 = v) ∧
    (option_CASE opt nc sc = v ⇔ opt = NONE ∧ nc = v ∨ ∃x. opt = SOME x ∧ sc x = v) ∧
    (list_CASE x v f = v' ⇔ x = [] ∧ v = v' ∨ ∃a l. x = a::l ∧ f a l = v') ∧
    (exp_or_val_CASE x f f0 = v ⇔ (∃e. x = Exp e ∧ f e = v) ∨ ∃v'. x = Val v' ∧ f0 v' = v) ∧
    (match_result_CASE x v v0 f = v' ⇔ x = No_match ∧ v = v' ∨ x = Match_type_error ∧ v0 = v' ∨ ∃a. x = Match a ∧ f a = v')
  Lean: the `_CASE` constants are `match`. Variables of the same name but different types (x, f,
  f0, v) are different variables in HOL4, so each conjunct quantifies its own. -/
theorem evaluate_case_eqs {α β γ : Type} :
    (∀ (p : α × β) (f : α → β → γ) (v : γ),
      (match p with | (x, y) => f x y) = v ↔ ∃ x y, p = (x, y) ∧ f x y = v) ∧
    (∀ (x : result α β) (f : α → γ) (f0 : error_result β → γ) (v : γ),
      (match x with | Rval a => f a | Rerr e => f0 e) = v ↔
        (∃ a, x = Rval a ∧ f a = v) ∨ ∃ e, x = Rerr e ∧ f0 e = v) ∧
    (∀ (x : error_result α) (f : α → γ) (f0 : abort → γ) (v : γ),
      (match x with | Rraise a => f a | Rabort a => f0 a) = v ↔
        (∃ a, x = Rraise a ∧ f a = v) ∨ ∃ a, x = Rabort a ∧ f0 a = v) ∧
    (∀ (x : Prop) (t1 t2 v : α),
      (if x then t1 else t2) = v ↔ ((x ↔ True) ∧ t1 = v) ∨ ((x ↔ False) ∧ t2 = v)) ∧
    (∀ (opt : Option α) (nc : β) (sc : α → β) (v : β),
      (match opt with | none => nc | some x => sc x) = v ↔
        (opt = none ∧ nc = v) ∨ ∃ x, opt = some x ∧ sc x = v) ∧
    (∀ (x : List α) (v : β) (f : α → List α → β) (v' : β),
      (match x with | [] => v | a :: l => f a l) = v' ↔
        (x = [] ∧ v = v') ∨ ∃ a l, x = a :: l ∧ f a l = v') ∧
    (∀ (x : exp_or_val) (f : exp → α) (f0 : semanticPrimitives.v → α) (v : α),
      (match x with | Exp e => f e | Val v' => f0 v') = v ↔
        (∃ e, x = Exp e ∧ f e = v) ∨ ∃ v', x = Val v' ∧ f0 v' = v) ∧
    (∀ (x : match_result α) (v v0 : β) (f : α → β) (v' : β),
      (match x with | No_match => v | Match_type_error => v0 | Match a => f a) = v' ↔
        (x = No_match ∧ v = v') ∨ (x = Match_type_error ∧ v0 = v') ∨ ∃ a, x = Match a ∧ f a = v') := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p f v; obtain ⟨a, b⟩ := p
    exact ⟨fun h => ⟨a, b, rfl, h⟩, fun ⟨x, y, he, h⟩ => by cases he; exact h⟩
  · intro x f f0 v; cases x <;> simp
  · intro x f f0 v; cases x <;> simp
  · intro x t1 t2 v; by_cases hx : x <;> simp [hx]
  · intro x f f0 v; cases x <;> simp
  · intro x f f0 v; cases x
    · simp
    · rename_i a l
      exact ⟨fun h => Or.inr ⟨a, l, rfl, h⟩, fun h => by
        rcases h with ⟨he, _⟩ | ⟨a', l', he, h⟩
        · cases he
        · cases he; exact h⟩
  · intro x f f0 v; cases x <;> simp
  · intro x f f0 v v'; cases x <;> simp

/- HOL4: Theorem evaluate_App_PtrEq:
  evaluate st env (REVERSE es) = (st', Rval vs) ⇒
  evaluate st env [App PtrEq es] =
  case REVERSE vs of
    [v1; v2] =>
      (case do_eq v1 v2 of
         Eq_type_error => (st', Rerr (Rabort Rtype_error))
       | Eq_val b =>
           (st' with ptr_eq_oracle :=
              (0 =+ shift_seq 1 (st'.ptr_eq_oracle 0)) st'.ptr_eq_oracle,
            Rval [Boolv (b ∧ st'.ptr_eq_oracle 0 0)]))
  | _ => (st', Rerr (Rabort Rtype_error)) -/
theorem evaluate_App_PtrEq {α : Type} (st : state α) (env : sem_env v) (es : List exp) (st' : state α)
    (vs : List v) :
    evaluate st env (REVERSE es) = (st', Rval vs) →
      evaluate st env [App PtrEq es] =
        (match REVERSE vs with
         | [v1, v2] =>
           (match do_eq v1 v2 with
            | Eq_type_error => (st', Rerr (Rabort Rtype_error))
            | Eq_val b =>
              ({ st' with ptr_eq_oracle := UPDATE 0 (misc.shift_seq 1 (st'.ptr_eq_oracle 0)) st'.ptr_eq_oracle },
               Rval [Boolv (b ∧ st'.ptr_eq_oracle 0 0)]))
         | _ => (st', Rerr (Rabort Rtype_error))) := by
  intro h
  rw [evaluate, Aux.fix_eval, h]
  dsimp only
  rw [if_neg (by simp), if_neg (by simp), if_neg (by simp), if_pos rfl]
  rfl

/- HOL4: Theorem ptr_eq_sound:
  evaluate st env [App PtrEq es] = (st', Rval [v]) ⇒
  ∃st1 v1 v2 b.
    evaluate st env (REVERSE es) = (st1, Rval [v2; v1]) ∧
    st' = st1 with ptr_eq_oracle :=
            (0 =+ shift_seq 1 (st1.ptr_eq_oracle 0)) st1.ptr_eq_oracle ∧
    v = Boolv b ∧
    (b ⇒ do_eq v1 v2 = Eq_val T) -/
theorem ptr_eq_sound {α : Type} (st : state α) (env : sem_env v) (es : List exp) (st' : state α)
    (v : semanticPrimitives.v) :
    evaluate st env [App PtrEq es] = (st', Rval [v]) →
      ∃ (st1 : state α) (v1 v2 : semanticPrimitives.v) (b : Prop),
        evaluate st env (REVERSE es) = (st1, Rval [v2, v1]) ∧
        st' = { st1 with ptr_eq_oracle := UPDATE 0 (misc.shift_seq 1 (st1.ptr_eq_oracle 0)) st1.ptr_eq_oracle } ∧
        v = Boolv b ∧
        (b → do_eq v1 v2 = Eq_val True) := by
  intro h
  cases hr : evaluate st env (REVERSE es) with
  | mk st1 r1 =>
  cases r1 with
  | Rerr e =>
    rw [evaluate, Aux.fix_eval, hr] at h
    cases h
  | Rval vs =>
    rw [evaluate_App_PtrEq st env es st1 vs hr] at h
    split at h
    next v1 v2 hv =>
      split at h
      · cases h
      next b hb =>
        simp only [Prod.mk.injEq, result.Rval.injEq, List.cons.injEq, and_true] at h
        obtain ⟨rfl, rfl⟩ := h
        have hvs : vs = [v2, v1] := by
          have := congrArg REVERSE hv
          simp only [REVERSE] at this
          simpa using this
        subst hvs
        refine ⟨st1, v1, v2, b ∧ st1.ptr_eq_oracle 0 0, rfl, rfl, rfl, fun hb' => ?_⟩
        rw [hb, eq_true hb'.1]
    · cases h

/- HOL4: Theorem do_eval_res_stamps[local]:
  do_eval_res vs s = (s1,r) ⇒
  s1.next_type_stamp = s.next_type_stamp ∧
  s1.next_exn_stamp = s.next_exn_stamp ∧
  do_eval_res vs (s with next_type_stamp := k) =
    (s1 with next_type_stamp := k,r) ∧
  do_eval_res vs (s with next_exn_stamp := k) =
    (s1 with next_exn_stamp := k,r) -/
theorem do_eval_res_stamps {α : Type} (vs : List v) (s s1 : state α)
    (r : result (Sum v (sem_env v × List dec)) v) (k : Nat) :
    do_eval_res vs s = (s1, r) →
      s1.next_type_stamp = s.next_type_stamp ∧
      s1.next_exn_stamp = s.next_exn_stamp ∧
      do_eval_res vs { s with next_type_stamp := k } = ({ s1 with next_type_stamp := k }, r) ∧
      do_eval_res vs { s with next_exn_stamp := k } = ({ s1 with next_exn_stamp := k }, r) := by
  intro h
  have h1 := Aux.do_eval_res_frame vs s s rfl rfl rfl rfl
  rw [h] at h1
  simp only [Prod.mk.injEq] at h1
  obtain ⟨h1a, -⟩ := h1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h1a]
  · rw [h1a]
  · rw [Aux.do_eval_res_frame vs s ({ s with next_type_stamp := k } : state α) rfl rfl rfl rfl, h]
    conv => rhs; rw [h1a]
  · rw [Aux.do_eval_res_frame vs s ({ s with next_exn_stamp := k } : state α) rfl rfl rfl rfl, h]
    conv => rhs; rw [h1a]

/- HOL4: Theorem evaluate_set_next_stamps:
  (∀(s0:'a state) env xs s1 res.
     evaluate s0 env xs = (s1,res) ==>
     (s1.next_type_stamp = s0.next_type_stamp ==>
        !k. evaluate (s0 with next_type_stamp := k) env xs =
            (s1 with next_type_stamp := k,res)) ∧
     (s1.next_exn_stamp = s0.next_exn_stamp ==>
        !k. evaluate (s0 with next_exn_stamp := k) env xs =
            (s1 with next_exn_stamp := k,res))) ∧
  (∀(s0:'a state) env v pes errv s1 res.
     evaluate_match s0 env v pes errv = (s1,res) ==>
     (s1.next_type_stamp = s0.next_type_stamp ==>
        !k. evaluate_match (s0 with next_type_stamp := k) env v pes errv =
            (s1 with next_type_stamp := k,res)) ∧
     (s1.next_exn_stamp = s0.next_exn_stamp ==>
        !k. evaluate_match (s0 with next_exn_stamp := k) env v pes errv =
            (s1 with next_exn_stamp := k,res))) ∧
  (∀(s0:'a state) env ds s1 res.
     evaluate_decs s0 env ds = (s1,res) ==>
     (s1.next_type_stamp = s0.next_type_stamp ==>
        !k. evaluate_decs (s0 with next_type_stamp := k) env ds =
            (s1 with next_type_stamp := k,res)) ∧
     (s1.next_exn_stamp = s0.next_exn_stamp ==>
        !k. evaluate_decs (s0 with next_exn_stamp := k) env ds =
            (s1 with next_exn_stamp := k,res))) -/
theorem evaluate_set_next_stamps {α : Type} :
    (∀ (s0 : state α) (env : sem_env v) (xs : List exp) (s1 : state α) (res : result (List v) v),
      evaluate s0 env xs = (s1, res) →
        (s1.next_type_stamp = s0.next_type_stamp →
          ∀ (k : Nat), evaluate { s0 with next_type_stamp := k } env xs =
            ({ s1 with next_type_stamp := k }, res)) ∧
        (s1.next_exn_stamp = s0.next_exn_stamp →
          ∀ (k : Nat), evaluate { s0 with next_exn_stamp := k } env xs =
            ({ s1 with next_exn_stamp := k }, res))) ∧
    (∀ (s0 : state α) (env : sem_env v) (v : semanticPrimitives.v) (pes : List (pat × exp))
        (errv : semanticPrimitives.v) (s1 : state α)
        (res : result (List semanticPrimitives.v) semanticPrimitives.v),
      evaluate_match s0 env v pes errv = (s1, res) →
        (s1.next_type_stamp = s0.next_type_stamp →
          ∀ (k : Nat), evaluate_match { s0 with next_type_stamp := k } env v pes errv =
            ({ s1 with next_type_stamp := k }, res)) ∧
        (s1.next_exn_stamp = s0.next_exn_stamp →
          ∀ (k : Nat), evaluate_match { s0 with next_exn_stamp := k } env v pes errv =
            ({ s1 with next_exn_stamp := k }, res))) ∧
    (∀ (s0 : state α) (env : sem_env v) (ds : List dec) (s1 : state α) (res : result (sem_env v) v),
      evaluate_decs s0 env ds = (s1, res) →
        (s1.next_type_stamp = s0.next_type_stamp →
          ∀ (k : Nat), evaluate_decs { s0 with next_type_stamp := k } env ds =
            ({ s1 with next_type_stamp := k }, res)) ∧
        (s1.next_exn_stamp = s0.next_exn_stamp →
          ∀ (k : Nat), evaluate_decs { s0 with next_exn_stamp := k } env ds =
            ({ s1 with next_exn_stamp := k }, res))) := by
  have hty (z k c n : Nat) := Aux.replay (α := α) id (fun _ => k) id
    (fun t _ _ => z ≤ t) (fun t _ _ => t ≤ z) (fun _ => True)
    (by intro s t hm; have hh := hm.2.1; exact ⟨fun _ => by omega, fun _ => by omega⟩)
    (fun _ _ _ h => h) (fun _ _ _ _ _ _ h _ _ _ => h)
    (by intro s tds hlo hhi
        cases tds with
        | nil => exact ⟨rfl,rfl⟩
        | cons d ds => simp [LENGTH] at hhi; omega)
    (fun _ _ _ => ⟨rfl, rfl⟩) c n
  have hex (z k c n : Nat) := Aux.replay (α := α) id id (fun _ => k)
    (fun _ t _ => z ≤ t) (fun _ t _ => t ≤ z) (fun _ => True)
    (by intro s t hm; have hh := hm.2.2.1; exact ⟨fun _ => by omega, fun _ => by omega⟩)
    (fun _ _ _ h => h) (fun _ _ _ _ _ _ h _ _ _ => h)
    (fun _ _ _ _ => ⟨rfl, rfl⟩)
    (by intro s hlo hhi; omega) c n
  refine ⟨?_, ?_, ?_⟩
  · intro s env xs t r he
    constructor
    · intro hz k
      exact (hty s.next_type_stamp k _ _).1 s env xs t r rfl rfl he (Nat.le_refl _) (Nat.le_of_eq hz)
        (by cases r with | Rval => trivial | Rerr e => cases e <;> trivial)
    · intro hz k
      exact (hex s.next_exn_stamp k _ _).1 s env xs t r rfl rfl he (Nat.le_refl _) (Nat.le_of_eq hz)
        (by cases r with | Rval => trivial | Rerr e => cases e <;> trivial)
  · intro s env x ps err t r he
    constructor
    · intro hz k
      exact (hty s.next_type_stamp k _ _).2.1 s env x ps err t r rfl rfl he (Nat.le_refl _) (Nat.le_of_eq hz)
        (by cases r with | Rval => trivial | Rerr e => cases e <;> trivial)
    · intro hz k
      exact (hex s.next_exn_stamp k _ _).2.1 s env x ps err t r rfl rfl he (Nat.le_refl _) (Nat.le_of_eq hz)
        (by cases r with | Rval => trivial | Rerr e => cases e <;> trivial)
  · intro s env ds t r he
    constructor
    · intro hz k
      exact (hty s.next_type_stamp k _ _).2.2 s env ds t r rfl rfl he (Nat.le_refl _) (Nat.le_of_eq hz)
        (by cases r with | Rval => trivial | Rerr e => cases e <;> trivial)
    · intro hz k
      exact (hex s.next_exn_stamp k _ _).2.2 s env ds t r rfl rfl he (Nat.le_refl _) (Nat.le_of_eq hz)
        (by cases r with | Rval => trivial | Rerr e => cases e <;> trivial)

/- HOL4: Theorem call_FFI_return_unchanged:
  call_FFI ffi s conf bytes = FFI_return ffi bytes' <=>
  (s = ExtCall «» /\ bytes' = bytes) -/
theorem call_FFI_return_unchanged {α : Type} (ffi : ffi_state α) (s : ffiname)
    (conf bytes bytes' : List word8) :
    call_FFI ffi s conf bytes = FFI_return ffi bytes' ↔ s = ExtCall (mlit "") ∧ bytes' = bytes := by
  have e0 : mlit "" = implode [] := rfl
  rw [e0]
  constructor
  · intro h
    unfold call_FFI at h
    by_cases hs : s ≠ ExtCall (implode [])
    · exfalso
      rw [if_pos hs] at h
      split at h
      · split at h
        · simp only [ffi_result.FFI_return.injEq] at h
          have := congrArg (fun x => LENGTH x.io_events) h.1
          simp at this
        · cases h
      · cases h
    · rw [if_neg hs] at h
      simp only [ffi_result.FFI_return.injEq] at h
      exact ⟨Classical.byContradiction hs, h.2.symm⟩
  · rintro ⟨rfl, rfl⟩
    unfold call_FFI
    rw [if_neg (fun h => h rfl)]

/- HOL4: Theorem do_app_ffi_unchanged:
  do_app (refs, ffi) op vs = SOME ((refs',ffi),r) ==>
  (∀outcome. r ≠ Rerr (Rabort (Rffi_error outcome))) ==>
  !ffi2. do_app (refs, ffi2) op vs = SOME ((refs',ffi2), r) -/
theorem do_app_ffi_unchanged {α β : Type} (refs : List (store_v v)) (ffi : ffi_state α) (op : ast.op)
    (vs : List v) (refs' : List (store_v v)) (r : result v v) :
    do_app (refs, ffi) op vs = some ((refs', ffi), r) →
      (∀ (outcome : final_event), r ≠ Rerr (Rabort (Rffi_error outcome))) →
        ∀ (ffi2 : ffi_state β), do_app (refs, ffi2) op vs = some ((refs', ffi2), r) := by
  intro h hr f
  by_cases hn : ∃ n, op = FFI n
  · obtain ⟨n, rfl⟩ := hn
    rw [do_app.eq_def] at h ⊢
    dsimp only at h ⊢
    delta do_app.match_37 at h ⊢
    dsimp only [do_app._sparseCasesOn_37] at h ⊢
    sc_elim
    all_goals cases h
    all_goals try exact False.elim (hr _ rfl)
    all_goals dsimp only [pmatch_list._sparseCasesOn_4, pmatch_list._sparseCasesOn_3,
      pmatch._sparseCasesOn_3, pmatch._sparseCasesOn_5, lit_same_type._sparseCasesOn_3]
    all_goals
      have hs := (call_FFI_return_unchanged _ _ _ _ _).mp ‹call_FFI _ _ _ _ = FFI_return _ _›
      have ht (conf : List word8) := (call_FFI_return_unchanged f _ conf _ _).mpr hs
      simp only [‹store_lookup _ _ = some (W8array _)›, ht, ‹store_assign _ _ _ = some _›]
  · exact (Aux.nonffi_copy h hn f).2

theorem Aux.permitFFI {α : Type} (r : result α v) :
    Aux.permits (fun a => ∀ oc, a ≠ Rffi_error oc) r ↔ ∀ oc, r ≠ Rerr (Rabort (Rffi_error oc)) := by
  cases r with
  | Rval => simp [Aux.permits]
  | Rerr e => cases e <;> simp [Aux.permits, Aux.permitsError]

/- HOL4: Theorem evaluate_ffi_intro:
  (∀(s:'a state) env e s' r.
     evaluate s env e = (s',r) ∧
     s'.ffi = s.ffi ∧
     (∀outcome. r ≠ Rerr(Rabort(Rffi_error outcome)))
     ⇒
     ∀nffi : 'b ffi_state.
     evaluate (s with ffi := nffi) env e = (s' with ffi := nffi, r)) ∧
  (∀(s:'a state) env v pes errv s' r.
     evaluate_match s env v pes errv = (s',r) ∧
     s'.ffi = s.ffi ∧
     (∀outcome. r ≠ Rerr(Rabort(Rffi_error outcome)))
     ⇒
     ∀nffi : 'b ffi_state.
     evaluate_match (s with ffi := nffi) env v pes errv =
        (s' with ffi := nffi, r)) ∧
  (∀(s:'a state) env ds s' r.
     evaluate_decs s env ds = (s',r) ∧
     s'.ffi = s.ffi ∧
     (∀outcome. r ≠ Rerr(Rabort(Rffi_error outcome)))
     ⇒
     ∀nffi : 'b ffi_state.
     evaluate_decs (s with ffi := nffi) env ds =
        (s' with ffi := nffi, r))
  Lean: `s with ffi := nffi` changes the state type from `'a state` to `'b state`, as in HOL4. -/
theorem evaluate_ffi_intro {α β : Type} :
    (∀ (s : state α) (env : sem_env v) (e : List exp) (s' : state α) (r : result (List v) v),
      evaluate s env e = (s', r) ∧ s'.ffi = s.ffi ∧
          (∀ (outcome : final_event), r ≠ Rerr (Rabort (Rffi_error outcome))) →
        ∀ (nffi : ffi_state β),
          evaluate ({ s with ffi := nffi } : state β) env e = (({ s' with ffi := nffi } : state β), r)) ∧
    (∀ (s : state α) (env : sem_env v) (v : semanticPrimitives.v) (pes : List (pat × exp))
        (errv : semanticPrimitives.v) (s' : state α)
        (r : result (List semanticPrimitives.v) semanticPrimitives.v),
      evaluate_match s env v pes errv = (s', r) ∧ s'.ffi = s.ffi ∧
          (∀ (outcome : final_event), r ≠ Rerr (Rabort (Rffi_error outcome))) →
        ∀ (nffi : ffi_state β),
          evaluate_match ({ s with ffi := nffi } : state β) env v pes errv =
            (({ s' with ffi := nffi } : state β), r)) ∧
    (∀ (s : state α) (env : sem_env v) (ds : List dec) (s' : state α) (r : result (sem_env v) v),
      evaluate_decs s env ds = (s', r) ∧ s'.ffi = s.ffi ∧
          (∀ (outcome : final_event), r ≠ Rerr (Rabort (Rffi_error outcome))) →
        ∀ (nffi : ffi_state β),
          evaluate_decs ({ s with ffi := nffi } : state β) env ds =
            (({ s' with ffi := nffi } : state β), r)) := by
  have replay (f : ffi_state α) (f' : ffi_state β) (c n : Nat) := Aux.replay (fun _ => f') id id
    (fun _ _ t => io_events_mono f t) (fun _ _ t => io_events_mono t f)
    (fun a => ∀ oc, a ≠ Rffi_error oc)
    (by
      intro s t hm
      have hh := call_FFI_rel_io_events_mono _ _ hm.2.2.2.2
      exact ⟨fun h => io_events_mono_trans _ _ _ ⟨h, hh⟩, fun h => io_events_mono_trans _ _ _ ⟨hh, h⟩⟩)
    (fun s op vs => Aux.app_none s.refs s.ffi f' op vs)
    (by
      intro s op vs refs t r he hl hh hr
      have hst := do_app_io_events_mono _ _ _ _ _ _ _ he
      have ht := io_events_mono_antisym _ _ ⟨hst, io_events_mono_trans _ _ _ ⟨hh, hl⟩⟩
      subst t
      exact do_app_ffi_unchanged _ _ _ _ _ _ he ((Aux.permitFFI r).mp hr) f')
    (fun _ _ _ _ => ⟨rfl, rfl⟩) (fun _ _ _ => ⟨rfl, rfl⟩) c n
  refine ⟨?_, ?_, ?_⟩
  · rintro s env xs t r ⟨he, hf, hr⟩ f'
    exact (replay s.ffi f' _ _).1 s env xs t r rfl rfl he (io_events_mono_refl _)
      (by rw [hf]; exact io_events_mono_refl _) ((Aux.permitFFI r).mpr hr)
  · rintro s env x ps err t r ⟨he, hf, hr⟩ f'
    exact (replay s.ffi f' _ _).2.1 s env x ps err t r rfl rfl he (io_events_mono_refl _)
      (by rw [hf]; exact io_events_mono_refl _) ((Aux.permitFFI r).mpr hr)
  · rintro s env ds t r ⟨he, hf, hr⟩ f'
    exact (replay s.ffi f' _ _).2.2 s env ds t r rfl rfl he (io_events_mono_refl _)
      (by rw [hf]; exact io_events_mono_refl _) ((Aux.permitFFI r).mpr hr)

/- HOL4: Theorem is_clock_io_mono_set_clock:
   is_clock_io_mono f s
    ==> f s = (s', r) /\ ~ (r = Rerr (Rabort Rtimeout_error))
    ==> ?ck0. f (s with clock := ck0) = (s' with clock := ck1, r) -/
theorem is_clock_io_mono_set_clock {α β γ : Type} (f : state α → state α × result β γ) (s s' : state α)
    (r : result β γ) (ck1 : Nat) :
    is_clock_io_mono f s →
      f s = (s', r) ∧ ¬ (r = Rerr (Rabort Rtimeout_error)) →
        ∃ (ck0 : Nat), f { s with clock := ck0 } = ({ s' with clock := ck1 }, r) := by
  intro h ⟨hf, hr⟩
  unfold is_clock_io_mono at h
  rw [hf] at h
  obtain ⟨_, hc, _, _, _, hall⟩ := h
  refine ⟨ck1 + (s.clock - s'.clock), ?_⟩
  have h2 := hall (ck1 + (s.clock - s'.clock))
  generalize hg : f { s with clock := ck1 + (s.clock - s'.clock) } = q at h2
  obtain ⟨s'', r'⟩ := q
  obtain ⟨h2a, h2b, _, _⟩ := h2
  have hr' : r' ≠ Rerr (Rabort Rtimeout_error) := (h2b hr).1 (by omega)
  obtain ⟨rfl, rfl⟩ := h2a hr' hr
  have e : ck1 + (s.clock - s'.clock) - (s.clock - s'.clock) = ck1 := by omega
  rw [e]

/- HOL4: Theorem evaluate_set_clock:
   !(s:'ffi state) env exps s1 res.
      evaluate s env exps = (s1,res) /\
      res <> Rerr (Rabort Rtimeout_error) ==>
      !ck. ?ck1. evaluate (s with clock := ck1) env exps =
                   (s1 with clock := ck,res) -/
theorem evaluate_set_clock {φ : Type} :
    ∀ (s : state φ) (env : sem_env v) (exps : List exp) (s1 : state φ) (res : result (List v) v),
      evaluate s env exps = (s1, res) ∧ res ≠ Rerr (Rabort Rtimeout_error) →
        ∀ (ck : Nat), ∃ (ck1 : Nat),
          evaluate { s with clock := ck1 } env exps = ({ s1 with clock := ck }, res) := by
  intro s env es s' r h ck
  exact is_clock_io_mono_set_clock (fun t => evaluate t env es) s s' r ck (is_clock_io_mono_evaluate.1 s env es) h

/- HOL4: Theorem evaluate_decs_set_clock:
   !s env decs s1 res.
      evaluate_decs s env decs = (s1,res) /\
      res <> Rerr (Rabort Rtimeout_error) ==>
      !ck. ?ck1. evaluate_decs (s with clock := ck1) env decs =
                   (s1 with clock := ck,res) -/
theorem evaluate_decs_set_clock {α : Type} :
    ∀ (s : state α) (env : sem_env v) (decs : List dec) (s1 : state α) (res : result (sem_env v) v),
      evaluate_decs s env decs = (s1, res) ∧ res ≠ Rerr (Rabort Rtimeout_error) →
        ∀ (ck : Nat), ∃ (ck1 : Nat),
          evaluate_decs { s with clock := ck1 } env decs = ({ s1 with clock := ck }, res) := by
  intro s env p s' r h ck
  exact is_clock_io_mono_set_clock (fun t => evaluate_decs t env p) s s' r ck (is_clock_io_mono_evaluate.2.2 s env p) h

/- HOL4: Theorem is_clock_io_mono_minimal:
   is_clock_io_mono f s
    ==> f s = (s', r) /\ s'.clock = 0 /\ r <> Rerr (Rabort Rtimeout_error)
        /\ s.clock > k
    ==> (?s''. f (s with clock := k) = (s'', Rerr (Rabort Rtimeout_error)) /\
               io_events_mono s''.ffi s'.ffi) -/
theorem is_clock_io_mono_minimal {α β γ : Type} (f : state α → state α × result β γ) (s s' : state α)
    (r : result β γ) (k : Nat) :
    is_clock_io_mono f s →
      f s = (s', r) ∧ s'.clock = 0 ∧ r ≠ Rerr (Rabort Rtimeout_error) ∧ s.clock > k →
        ∃ (s'' : state α), f { s with clock := k } = (s'', Rerr (Rabort Rtimeout_error)) ∧
          io_events_mono s''.ffi s'.ffi := by
  intro h ⟨hf, h0, hr, hk⟩
  unfold is_clock_io_mono at h
  rw [hf] at h
  obtain ⟨_, hc, _, _, _, hall⟩ := h
  have h2 := hall k
  generalize hg : f { s with clock := k } = q at h2
  obtain ⟨s'', r'⟩ := q
  obtain ⟨_, h2b, _, h2d⟩ := h2
  refine ⟨s'', ?_, h2d (by omega)⟩
  have : r' = Rerr (Rabort Rtimeout_error) :=
    Classical.byContradiction fun hne => by
      have := (h2b hr).2 hne
      omega
  rw [this]

/- HOL4: Theorem evaluate_minimal_clock:
   (!(s:'ffi state) env es s' r k.
    evaluate s env es = (s',r) ∧
    s'.clock = 0 ∧
    r ≠ Rerr (Rabort Rtimeout_error) ∧
    s.clock > k
    ==>
    ?s''.
      evaluate (s with clock := k) env es =
      (s'',Rerr (Rabort Rtimeout_error)) /\
      io_events_mono s''.ffi s'.ffi) -/
theorem evaluate_minimal_clock {φ : Type} :
    ∀ (s : state φ) (env : sem_env v) (es : List exp) (s' : state φ) (r : result (List v) v) (k : Nat),
      evaluate s env es = (s', r) ∧ s'.clock = 0 ∧ r ≠ Rerr (Rabort Rtimeout_error) ∧ s.clock > k →
        ∃ (s'' : state φ), evaluate { s with clock := k } env es = (s'', Rerr (Rabort Rtimeout_error)) ∧
          io_events_mono s''.ffi s'.ffi := by
  intro s env es s' r k
  exact is_clock_io_mono_minimal (fun t => evaluate t env es) s s' r k (is_clock_io_mono_evaluate.1 s env es)

/- HOL4: Theorem evaluate_match_minimal_clock:
   (!(s:'ffi state) env v pes err_v s' r k.
    evaluate_match s env v pes err_v = (s',r) ∧
    s'.clock = 0 ∧
    r ≠ Rerr (Rabort Rtimeout_error) ∧
    s.clock > k
    ==>
    ?s''.
      evaluate_match (s with clock := k) env v pes err_v =
      (s'',Rerr (Rabort Rtimeout_error)) /\
      io_events_mono s''.ffi s'.ffi) -/
theorem evaluate_match_minimal_clock {φ : Type} :
    ∀ (s : state φ) (env : sem_env v) (v : semanticPrimitives.v) (pes : List (pat × exp))
      (err_v : semanticPrimitives.v) (s' : state φ)
      (r : result (List semanticPrimitives.v) semanticPrimitives.v) (k : Nat),
      evaluate_match s env v pes err_v = (s', r) ∧ s'.clock = 0 ∧ r ≠ Rerr (Rabort Rtimeout_error) ∧
          s.clock > k →
        ∃ (s'' : state φ),
          evaluate_match { s with clock := k } env v pes err_v = (s'', Rerr (Rabort Rtimeout_error)) ∧
          io_events_mono s''.ffi s'.ffi := by
  intro s env v pes err_v s' r k
  exact is_clock_io_mono_minimal (fun t => evaluate_match t env v pes err_v) s s' r k (is_clock_io_mono_evaluate.2.1 s env v pes err_v)

/- HOL4: Theorem evaluate_set_init_clock:
   evaluate st env xs = (st', res) /\
   res <> Rerr (Rabort Rtimeout_error) ==>
   !k. ?ck res1 st1.
   evaluate (st with clock := k) env xs = (st1, res1) /\
   (res1 = res /\ st1 = (st' with clock := ck) \/
    res1 = Rerr (Rabort Rtimeout_error) /\
    io_events_mono st1.ffi st'.ffi) -/
theorem evaluate_set_init_clock {α : Type} (st : state α) (env : sem_env v) (xs : List exp)
    (st' : state α) (res : result (List v) v) :
    evaluate st env xs = (st', res) ∧ res ≠ Rerr (Rabort Rtimeout_error) →
      ∀ (k : Nat), ∃ (ck : Nat) (res1 : result (List v) v) (st1 : state α),
        evaluate { st with clock := k } env xs = (st1, res1) ∧
        ((res1 = res ∧ st1 = { st' with clock := ck }) ∨
          (res1 = Rerr (Rabort Rtimeout_error) ∧ io_events_mono st1.ffi st'.ffi)) := by
  rintro ⟨he, hr⟩ k
  have hm := is_clock_io_mono_evaluate.1 st env xs
  unfold is_clock_io_mono at hm
  simp only [he] at hm
  have h := hm.2.2.2.2.2 k
  generalize hq : evaluate { st with clock := k } env xs = q at h ⊢
  obtain ⟨s, r⟩ := q
  refine ⟨k - (st.clock - st'.clock), r, s, rfl, ?_⟩
  by_cases ht : r = Rerr (Rabort Rtimeout_error)
  · right
    exact ⟨ht, h.2.2.2 (by
      have hn := mt ((h.2.1 hr).mp) (fun hh => hh ht)
      omega)⟩
  · exact Or.inl (h.1 ht hr)

/- HOL4: Theorem can_pmatch_all_EVERY:
  can_pmatch_all envC refs ps v <=>
  EVERY (\p. pmatch envC refs p v [] <> Match_type_error) ps -/
theorem can_pmatch_all_EVERY (envC : «namespace» mlstring mlstring (Nat × stamp)) (refs : List (store_v v))
    (ps : List pat) (v : semanticPrimitives.v) :
    can_pmatch_all envC refs ps v ↔ EVERY (fun p => pmatch envC refs p v [] ≠ Match_type_error) ps := by
  induction ps with
  | nil => simp [can_pmatch_all, EVERY]
  | cons p ps ih =>
    simp only [can_pmatch_all, EVERY]
    by_cases h : pmatch envC refs p v [] = Match_type_error
    · rw [if_pos h]; simp [h]
    · rw [if_neg h, ih]; simp [h]

/- HOL4: Theorem same_type_trans:
   same_type t1 t2 /\ same_type t1 t3 ==> same_type t2 t3 -/
theorem same_type_trans (t1 t2 t3 : stamp) : same_type t1 t2 ∧ same_type t1 t3 → same_type t2 t3 := by
  cases t1 <;> cases t2 <;> cases t3 <;> simp [same_type] <;> omega

/- HOL4: Theorem evaluate_refs_length_mono:
  (∀(s:'ffi state) env es s' r.
     evaluate s env es = (s',r) ⇒ LENGTH s.refs ≤ LENGTH s'.refs) ∧
  (∀(s:'ffi state) env v pes err_v s' r.
     evaluate_match s env v pes err_v = (s',r) ⇒ LENGTH s.refs ≤ LENGTH s'.refs) -/
theorem evaluate_refs_length_mono {φ : Type} :
    (∀ (s : state φ) (env : sem_env v) (es : List exp) (s' : state φ) (r : result (List v) v),
      evaluate s env es = (s', r) → LENGTH s.refs ≤ LENGTH s'.refs) ∧
    (∀ (s : state φ) (env : sem_env v) (v : semanticPrimitives.v) (pes : List (pat × exp))
        (err_v : semanticPrimitives.v) (s' : state φ)
        (r : result (List semanticPrimitives.v) semanticPrimitives.v),
      evaluate_match s env v pes err_v = (s', r) → LENGTH s.refs ≤ LENGTH s'.refs) :=
  ⟨fun _ _ _ _ _ h => (Aux.eval_mono h).1.2.2.2.1, fun _ _ _ _ _ _ _ h => (Aux.eval_match_mono h).1.2.2.2.1⟩

/- HOL4: Theorem combine_dec_result_eq_Rerr:
  combine_dec_result env r = Rerr e <=> r = Rerr e -/
theorem combine_dec_result_eq_Rerr {α : Type} (env : sem_env v) (r : result (sem_env v) α)
    (e : error_result α) :
    combine_dec_result env r = Rerr e ↔ r = Rerr e := by
  cases r <;> simp [combine_dec_result]

/- HOL4: Theorem do_eval_NONE[simp]:
  do_eval_init vs NONE = NONE ∧ do_eval vs NONE = NONE -/
theorem do_eval_NONE (vs : List v) : do_eval_init vs none = none ∧ do_eval vs none = none := by
  exact ⟨rfl, rfl⟩

/- HOL4: Theorem eval_no_eval_simulation:
  (! (s:'ffi state) env exps s' res.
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
theorem eval_no_eval_simulation {φ : Type} (es : Option source_eval_state) :
    (∀ (s : state φ) (env : sem_env v) (exps : List exp) (s' : state φ) (res : result (List v) v),
      evaluate s env exps = (s', res) ∧ s.eval_state = none ∧ res ≠ Rerr (Rabort Rtype_error) →
        s'.eval_state = none ∧
        evaluate { s with eval_state := es } env exps = ({ s' with eval_state := es }, res)) ∧
    (∀ (s : state φ) (env : sem_env v) (x : v) (pes : List (pat × exp)) (err_x : v) (s' : state φ)
        (res : result (List v) v),
      evaluate_match s env x pes err_x = (s', res) ∧ s.eval_state = none ∧
          res ≠ Rerr (Rabort Rtype_error) →
        s'.eval_state = none ∧
        evaluate_match { s with eval_state := es } env x pes err_x = ({ s' with eval_state := es }, res)) ∧
    (∀ (s : state φ) (env : sem_env v) (decs : List dec) (s' : state φ) (res : result (sem_env v) v),
      evaluate_decs s env decs = (s', res) ∧ s.eval_state = none ∧ res ≠ Rerr (Rabort Rtype_error) →
        s'.eval_state = none ∧
        evaluate_decs { s with eval_state := es } env decs = ({ s' with eval_state := es }, res)) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro s env xs t r ⟨he, hs, hr⟩
    obtain ⟨ht, h⟩ := (Aux.noEvalRuns es id _ _).1 s env xs t r rfl rfl hs he
    exact ⟨ht, h (Or.inl hr)⟩
  · rintro s env x ps err t r ⟨he, hs, hr⟩
    obtain ⟨ht, h⟩ := (Aux.noEvalRuns es id _ _).2.1 s env x ps err t r rfl rfl hs he
    exact ⟨ht, h (Or.inl hr)⟩
  · rintro s env ds t r ⟨he, hs, hr⟩
    obtain ⟨ht, h⟩ := (Aux.noEvalRuns es id _ _).2.2 s env ds t r rfl rfl hs he
    exact ⟨ht, h (Or.inl hr)⟩

/- HOL4: Theorem eval_no_eval_oracle:
  (∀(s:'ffi state) env exps s' res.
     evaluate s env exps = (s',res) ∧ s.eval_state = NONE ⇒
     s'.eval_state = NONE ∧
     evaluate (s with eval_oracle := eo) env exps =
       (s' with eval_oracle := eo,res)) ∧
  (∀(s:'ffi state) env x pes err_x s' res.
     evaluate_match s env x pes err_x = (s',res) ∧ s.eval_state = NONE ⇒
     s'.eval_state = NONE ∧
     evaluate_match (s with eval_oracle := eo) env x pes err_x =
       (s' with eval_oracle := eo,res)) ∧
  (∀(s:'ffi state) env decs s' res.
     evaluate_decs s env decs = (s',res) ∧ s.eval_state = NONE ⇒
     s'.eval_state = NONE ∧
     evaluate_decs (s with eval_oracle := eo) env decs =
       (s' with eval_oracle := eo,res)) -/
theorem eval_no_eval_oracle {φ : Type}
    (eo : Prop × List ((Nat × Nat) × v) × ((Nat × Nat) × v) →
      Prop × (v → store v → (Nat → Nat → Prop) → Nat)) :
    (∀ (s : state φ) (env : sem_env v) (exps : List exp) (s' : state φ) (res : result (List v) v),
      evaluate s env exps = (s', res) ∧ s.eval_state = none →
        s'.eval_state = none ∧
        evaluate { s with eval_oracle := eo } env exps = ({ s' with eval_oracle := eo }, res)) ∧
    (∀ (s : state φ) (env : sem_env v) (x : v) (pes : List (pat × exp)) (err_x : v) (s' : state φ)
        (res : result (List v) v),
      evaluate_match s env x pes err_x = (s', res) ∧ s.eval_state = none →
        s'.eval_state = none ∧
        evaluate_match { s with eval_oracle := eo } env x pes err_x = ({ s' with eval_oracle := eo }, res)) ∧
    (∀ (s : state φ) (env : sem_env v) (decs : List dec) (s' : state φ) (res : result (sem_env v) v),
      evaluate_decs s env decs = (s', res) ∧ s.eval_state = none →
        s'.eval_state = none ∧
        evaluate_decs { s with eval_oracle := eo } env decs = ({ s' with eval_oracle := eo }, res)) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro s env xs t r ⟨he, hs⟩
    obtain ⟨ht, h⟩ := (Aux.noEvalRuns none (fun _ => eo) _ _).1 s env xs t r rfl rfl hs he
    exact ⟨ht, by simpa only [Aux.evalFields, hs, ht] using h (Or.inr rfl)⟩
  · rintro s env x ps err t r ⟨he, hs⟩
    obtain ⟨ht, h⟩ := (Aux.noEvalRuns none (fun _ => eo) _ _).2.1 s env x ps err t r rfl rfl hs he
    exact ⟨ht, by simpa only [Aux.evalFields, hs, ht] using h (Or.inr rfl)⟩
  · rintro s env ds t r ⟨he, hs⟩
    obtain ⟨ht, h⟩ := (Aux.noEvalRuns none (fun _ => eo) _ _).2.2 s env ds t r rfl rfl hs he
    exact ⟨ht, by simpa only [Aux.evalFields, hs, ht] using h (Or.inr rfl)⟩

/- HOL4: Theorem evaluate_ffi_etc_intro:
  evaluate s0 env xs = (s1, res) /\
  (!outcome. res <> Rerr (Rabort (Rffi_error outcome))) /\
  s1.ffi = s0.ffi /\
  s1.next_type_stamp = s0.next_type_stamp /\
  s1.next_exn_stamp = s0.next_exn_stamp /\
  s0.eval_state = NONE /\
  res <> Rerr (Rabort Rtype_error) /\
  s.refs = s0.refs
  ==>
  ?ck1 ck2.
    evaluate (s with <| clock := ck1; ptr_eq_oracle := s0.ptr_eq_oracle |>)
      env xs =
    (s with <| refs := s1.refs; clock := ck2;
               ptr_eq_oracle := s1.ptr_eq_oracle |>, res)
  Lean: `s0`, `s1` have state type `'a state` and `s` has `'b state`, as in hol4/export. -/
theorem evaluate_ffi_etc_intro {α β : Type} (s0 : state α) (env : sem_env v) (xs : List exp)
    (s1 : state α) (res : result (List v) v) (s : state β) :
    evaluate s0 env xs = (s1, res) ∧ (∀ (outcome : final_event), res ≠ Rerr (Rabort (Rffi_error outcome))) ∧
        s1.ffi = s0.ffi ∧ s1.next_type_stamp = s0.next_type_stamp ∧
        s1.next_exn_stamp = s0.next_exn_stamp ∧ s0.eval_state = none ∧
        res ≠ Rerr (Rabort Rtype_error) ∧ s.refs = s0.refs →
      ∃ (ck1 ck2 : Nat),
        evaluate { s with clock := ck1, ptr_eq_oracle := s0.ptr_eq_oracle } env xs =
          ({ s with refs := s1.refs, clock := ck2, ptr_eq_oracle := s1.ptr_eq_oracle }, res) := by
  rintro ⟨he, hf, hffi, ht, hx, hnone, hr, hrefs⟩
  have h₁ := evaluate_ffi_intro.1 _ _ _ _ _ ⟨he, hffi, hf⟩ s.ffi
  have h₂ := (evaluate_set_next_stamps.1 _ _ _ _ _ h₁).1 ht s.next_type_stamp
  have h₃ := (evaluate_set_next_stamps.1 _ _ _ _ _ h₂).2 hx s.next_exn_stamp
  obtain ⟨hn, h₄⟩ := (eval_no_eval_oracle s.eval_oracle).1 _ _ _ _ _ ⟨h₃, hnone⟩
  have h₅ := ((eval_no_eval_simulation s.eval_state).1 _ _ _ _ _ ⟨h₄, hnone, hr⟩).2
  exact ⟨s0.clock, s1.clock, by simpa only [hrefs] using h₅⟩

/- HOL4: Theorem same_type_sym:
  same_type t1 t2 ==> same_type t2 t1 -/
theorem same_type_sym (t1 t2 : stamp) : same_type t1 t2 → same_type t2 t1 := by
  cases t1 <;> cases t2 <;> simp [same_type] <;> omega

/- HOL4: Theorem pmatch_not_type_error_EQ:
  (pmatch envC refs Pany v acc <> Match_type_error <=> T) /\
  (pmatch envC refs (Pvar n) v acc <> Match_type_error <=> T) /\
  (pmatch envC refs (Pcon (SOME name) xs) v acc <> Match_type_error <=>
   ?ys t l stamp.
     v = Conv (SOME t) ys /\
     nsLookup envC name = SOME (l,stamp) /\ LENGTH xs = l /\
     same_type stamp t /\
     (t = stamp ==> l = LENGTH ys /\
                    pmatch_list envC refs xs ys acc <> Match_type_error)) /\
  (pmatch envC refs (Pcon NONE xs) v acc <> Match_type_error <=>
   ?ys. v = Conv NONE ys /\ LENGTH xs = LENGTH ys /\
        pmatch_list envC refs xs ys acc <> Match_type_error) /\
  (pmatch_list envC refs [] [] acc <> Match_type_error <=> T) /\
  (pmatch_list envC refs [] (v::vs) acc <> Match_type_error <=> F) /\
  (pmatch_list envC refs (p::ps) [] acc <> Match_type_error <=> F) /\
  (pmatch_list envC refs (p::ps) (v::vs) acc <> Match_type_error <=>
     pmatch envC refs p v acc <> Match_type_error /\
     (!a. pmatch envC refs p v acc = No_match ==>
          pmatch_list envC refs ps vs acc <> Match_type_error) /\
     (!a. pmatch envC refs p v acc = Match a ==>
          pmatch_list envC refs ps vs a <> Match_type_error))
  Lean: in the first `!a.` the variable `a` is not used, so its type is the type variable `'a`
  (hol4/export); the second `a` is a variable environment. HOL4 types are nonempty, so `α` carries
  `[Nonempty α]` (otherwise `∀ (a : α), ...` would be vacuous for an empty `α`). -/
theorem pmatch_not_type_error_EQ {α : Type} [Nonempty α] (envC : «namespace» mlstring mlstring (Nat × stamp))
    (refs : List (store_v v)) (acc : List (varN × v)) (n : varN) (name : «namespace».id modN conN)
    (xs : List pat) (vs : List v) (p : pat) (ps : List pat) (v : semanticPrimitives.v) :
    (pmatch envC refs Pany v acc ≠ Match_type_error ↔ True) ∧
    (pmatch envC refs (Pvar n) v acc ≠ Match_type_error ↔ True) ∧
    (pmatch envC refs (Pcon (some name) xs) v acc ≠ Match_type_error ↔
      ∃ (ys : List semanticPrimitives.v) (t : stamp) (l : Nat) (stamp : semanticPrimitives.stamp),
        v = Conv (some t) ys ∧ nsLookup envC name = some (l, stamp) ∧ LENGTH xs = l ∧
        same_type stamp t ∧
        (t = stamp → l = LENGTH ys ∧ pmatch_list envC refs xs ys acc ≠ Match_type_error)) ∧
    (pmatch envC refs (Pcon none xs) v acc ≠ Match_type_error ↔
      ∃ (ys : List semanticPrimitives.v), v = Conv none ys ∧ LENGTH xs = LENGTH ys ∧
        pmatch_list envC refs xs ys acc ≠ Match_type_error) ∧
    (pmatch_list envC refs [] [] acc ≠ Match_type_error ↔ True) ∧
    (pmatch_list envC refs [] (v :: vs) acc ≠ Match_type_error ↔ False) ∧
    (pmatch_list envC refs (p :: ps) [] acc ≠ Match_type_error ↔ False) ∧
    (pmatch_list envC refs (p :: ps) (v :: vs) acc ≠ Match_type_error ↔
      pmatch envC refs p v acc ≠ Match_type_error ∧
      (∀ (a : α), pmatch envC refs p v acc = No_match →
        pmatch_list envC refs ps vs acc ≠ Match_type_error) ∧
      ∀ (a : List (varN × semanticPrimitives.v)), pmatch envC refs p v acc = Match a →
        pmatch_list envC refs ps vs a ≠ Match_type_error) := by
  refine ⟨by simp [pmatch], by simp [pmatch], ?_, ?_, by simp [pmatch_list], by simp [pmatch_list],
    by simp [pmatch_list], ?_⟩
  · cases v
    case Conv o ys =>
      cases o with
      | none => simp [pmatch]
      | some t =>
        simp only [pmatch]
        cases hl : nsLookup envC name with
        | none => simp
        | some q =>
          obtain ⟨l, st⟩ := q
          simp only [same_ctor]
          by_cases h1 : same_type st t ∧ LENGTH xs = l
          · rw [if_pos h1]
            by_cases h2 : st = t
            · rw [if_pos h2]
              by_cases h3 : LENGTH ys = l
              · rw [if_pos h3]
                constructor
                · intro hne; exact ⟨ys, t, l, st, rfl, rfl, h1.2, h1.1, fun _ => ⟨h3.symm, hne⟩⟩
                · rintro ⟨ys', t', l', st', h4, h6, -, -, h9⟩
                  cases h4; cases h6
                  exact (h9 h2.symm).2
              · rw [if_neg h3]
                constructor
                · intro h; exact absurd rfl h
                · rintro ⟨ys', t', l', st', h4, h6, -, -, h9⟩
                  cases h4; cases h6
                  exact absurd (h9 h2.symm).1.symm h3
            · rw [if_neg h2]
              constructor
              · intro _; exact ⟨ys, t, l, st, rfl, rfl, h1.2, h1.1, fun h => absurd h.symm h2⟩
              · intro _; simp
          · rw [if_neg h1]
            constructor
            · intro h; exact absurd rfl h
            · rintro ⟨ys', t', l', st', h4, h6, h7, h8, -⟩
              cases h4; cases h6
              exact absurd ⟨h8, h7⟩ h1
    all_goals simp [pmatch]
  · cases v
    case Conv o ys =>
      cases o with
      | none =>
        simp only [pmatch]
        by_cases h : LENGTH xs = LENGTH ys
        · rw [if_pos h]
          constructor
          · intro hne; exact ⟨ys, rfl, h, hne⟩
          · rintro ⟨ys', h4, -, h5⟩; cases h4; exact h5
        · rw [if_neg h]
          constructor
          · intro h'; exact absurd rfl h'
          · rintro ⟨ys', h4, h5, -⟩; cases h4; exact absurd h5 h
      | some t => simp [pmatch]
    all_goals simp [pmatch]
  · simp only [pmatch_list]
    cases hp : pmatch envC refs p v acc with
    | No_match => cases pmatch_list envC refs ps vs acc <;> simp
    | Match_type_error => simp
    | Match env' => simp

/- HOL4: Theorem do_app_ffi_mono:
  do_app (refs,ffi:'ffi ffi_state) op args = SOME ((refs',ffi'),r)
   ⇒
   ?l. ffi'.io_events = ffi.io_events ++ l -/
theorem do_app_ffi_mono {φ : Type} (refs : List (store_v v)) (ffi : ffi_state φ) (op : ast.op)
    (args : List v) (refs' : List (store_v v)) (ffi' : ffi_state φ) (r : result v v) :
    do_app (refs, ffi) op args = some ((refs', ffi'), r) →
      ∃ (l : List io_event), ffi'.io_events = ffi.io_events ++ l := by
  intro h
  rcases (Aux.do_app_shape _ _ _ _ _ _ _ h).2 with rfl | ⟨_, _, _, _, h2⟩
  · exact ⟨[], by simp⟩
  · unfold call_FFI at h2
    split at h2
    · split at h2
      · split at h2
        · simp only [ffi_result.FFI_return.injEq] at h2
          obtain ⟨rfl, _⟩ := h2
          exact ⟨_, rfl⟩
        · cases h2
      · cases h2
    · simp only [ffi_result.FFI_return.injEq] at h2
      obtain ⟨rfl, _⟩ := h2
      exact ⟨[], by simp⟩


theorem Aux.call_history {φ : Type} (f : ffi_state φ) (n : ffiname) (c xs : List word8) (l : List io_event) :
    call_FFI {f with io_events := l} n c xs =
      match call_FFI f n c xs with
      | FFI_return f' ys =>
          FFI_return {f' with io_events := l ++ DROP (LENGTH f.io_events) f'.io_events} ys
      | FFI_final oc => FFI_final oc := by
  unfold call_FFI
  dsimp only
  split
  · split
    · split <;> simp
    · rfl
  · simp

/- HOL4: Theorem do_app_SOME_ffi_same_oracle_state:
   do_app (refs,ffi:'ffi ffi_state) op args = SOME ((refs',ffi'),r)
   ⇒
   do_app (refs,ffi with io_events := l) op args =
   SOME ((refs',ffi' with io_events := l ++ DROP (LENGTH ffi.io_events) ffi'.io_events),r) -/
theorem do_app_SOME_ffi_same_oracle_state {φ : Type} (refs : List (store_v v)) (ffi : ffi_state φ)
    (op : ast.op) (args : List v) (refs' : List (store_v v)) (ffi' : ffi_state φ) (r : result v v)
    (l : List io_event) :
    do_app (refs, ffi) op args = some ((refs', ffi'), r) →
      do_app (refs, { ffi with io_events := l }) op args =
        some ((refs', { ffi' with io_events := l ++ DROP (LENGTH ffi.io_events) ffi'.io_events }), r) := by
  intro h
  by_cases hn : ∃ n, op = FFI n
  · obtain ⟨n, rfl⟩ := hn
    rw [do_app.eq_def] at h ⊢
    dsimp only at h ⊢
    delta do_app.match_37 at h ⊢
    dsimp only [do_app._sparseCasesOn_37] at h ⊢
    sc_elim
    all_goals cases h
    all_goals dsimp only [pmatch_list._sparseCasesOn_4, pmatch_list._sparseCasesOn_3,
      pmatch._sparseCasesOn_3, pmatch._sparseCasesOn_5, lit_same_type._sparseCasesOn_3]
    all_goals simp [*, Aux.call_history]
  · obtain ⟨rfl, he⟩ := Aux.nonffi_copy h hn {ffi with io_events := l}
    simpa only [LENGTH, DROP, List.drop_length, List.append_nil] using he

/- HOL4: Theorem evaluate_history_irrelevance:
  (!(st:'ffi semanticPrimitives$state) env exp st' res.
    evaluate st env exp = (st',res) ==>
    ?new_io. st'.ffi.io_events = st.ffi.io_events ++ new_io /\
    (!l. evaluate (st with ffi := (st.ffi with io_events := l)) env exp =
    (st' with ffi := (st'.ffi with io_events := l ++ new_io), res))) /\
  (!(st:'ffi semanticPrimitives$state) env v pes err_v st' res.
    evaluate_match st env v pes err_v = (st',res) ==>
    ?new_io. st'.ffi.io_events = st.ffi.io_events ++ new_io /\
    (!l. evaluate_match (st with ffi := (st.ffi with io_events := l)) env
        v pes err_v =
    (st' with ffi := (st'.ffi with io_events := l ++ new_io), res))) /\
  (!(st:'ffi semanticPrimitives$state) env ds st' res.
    evaluate_decs st env ds = (st',res) ==>
    ?new_io. st'.ffi.io_events = st.ffi.io_events ++ new_io /\
    !l. evaluate_decs (st with ffi := (st.ffi with io_events := l)) env ds =
    (st' with ffi := (st'.ffi with io_events := l ++ new_io), res)) -/
theorem evaluate_history_irrelevance {φ : Type} :
    (∀ (st : state φ) (env : sem_env v) (exp : List ast.exp) (st' : state φ) (res : result (List v) v),
      evaluate st env exp = (st', res) →
        ∃ (new_io : List io_event), st'.ffi.io_events = st.ffi.io_events ++ new_io ∧
          ∀ (l : List io_event),
            evaluate { st with ffi := { st.ffi with io_events := l } } env exp =
              ({ st' with ffi := { st'.ffi with io_events := l ++ new_io } }, res)) ∧
    (∀ (st : state φ) (env : sem_env v) (v : semanticPrimitives.v) (pes : List (pat × ast.exp))
        (err_v : semanticPrimitives.v) (st' : state φ)
        (res : result (List semanticPrimitives.v) semanticPrimitives.v),
      evaluate_match st env v pes err_v = (st', res) →
        ∃ (new_io : List io_event), st'.ffi.io_events = st.ffi.io_events ++ new_io ∧
          ∀ (l : List io_event),
            evaluate_match { st with ffi := { st.ffi with io_events := l } } env v pes err_v =
              ({ st' with ffi := { st'.ffi with io_events := l ++ new_io } }, res)) ∧
    (∀ (st : state φ) (env : sem_env v) (ds : List dec) (st' : state φ) (res : result (sem_env v) v),
      evaluate_decs st env ds = (st', res) →
        ∃ (new_io : List io_event), st'.ffi.io_events = st.ffi.io_events ++ new_io ∧
          ∀ (l : List io_event),
            evaluate_decs { st with ffi := { st.ffi with io_events := l } } env ds =
              ({ st' with ffi := { st'.ffi with io_events := l ++ new_io } }, res)) := by
  have replay (z : Nat) (l : List io_event) (c n : Nat) := Aux.replay
    (fun f : ffi_state φ => {f with io_events := l ++ f.io_events.drop z}) id id
    (fun _ _ f => z ≤ f.io_events.length) (fun _ _ _ => True) (fun _ => True)
    (by
      intro s t hm
      have hi := (call_FFI_rel_io_events_mono _ _ hm.2.2.2.2).1
      obtain ⟨rs, hr⟩ := (Aux.isPREFIX_iff _ _).mp hi
      exact ⟨fun hh => by change z ≤ t.ffi.io_events.length; rw [hr, List.length_append]; exact Nat.le_add_right_of_le hh, fun _ => trivial⟩)
    (fun s op vs => Aux.app_none s.refs s.ffi _ op vs)
    (by
      intro s op vs refs t r he hl _ _
      obtain ⟨rs, hr⟩ := do_app_ffi_mono _ _ _ _ _ _ _ he
      have hh := do_app_SOME_ffi_same_oracle_state _ _ _ _ _ _ _ (l ++ s.ffi.io_events.drop z) he
      simpa [hr, List.drop_append_of_le_length hl, List.append_assoc] using hh)
    (fun _ _ _ _ => ⟨rfl,rfl⟩) (fun _ _ _ => ⟨rfl,rfl⟩) c n
  refine ⟨?_, ?_, ?_⟩
  · intro s env xs t r he
    have hi := (evaluate_io_events_mono_imp (α := φ) (β := φ) (γ := φ)).1 s env xs t r he
    obtain ⟨rs, hr⟩ := (Aux.isPREFIX_iff _ _).mp hi.1
    refine ⟨rs, hr, fun l => ?_⟩
    have hh := (replay s.ffi.io_events.length l _ _).1 s env xs t r rfl rfl he (Nat.le_refl _) trivial
      (by cases r with | Rval => trivial | Rerr e => cases e <;> trivial)
    simpa [Aux.fields, hr] using hh
  · intro s env x ps err t r he
    have hi := (evaluate_io_events_mono_imp (α := φ) (β := φ) (γ := φ)).2.1 s env x ps err t r he
    obtain ⟨rs, hr⟩ := (Aux.isPREFIX_iff _ _).mp hi.1
    refine ⟨rs, hr, fun l => ?_⟩
    have hh := (replay s.ffi.io_events.length l _ _).2.1 s env x ps err t r rfl rfl he (Nat.le_refl _) trivial
      (by cases r with | Rval => trivial | Rerr e => cases e <;> trivial)
    simpa [Aux.fields, hr] using hh
  · intro s env ds t r he
    have hi := (evaluate_io_events_mono_imp (α := φ) (β := φ) (γ := φ)).2.2 s env ds t r he
    obtain ⟨rs, hr⟩ := (Aux.isPREFIX_iff _ _).mp hi.1
    refine ⟨rs, hr, fun l => ?_⟩
    have hh := (replay s.ffi.io_events.length l _ _).2.2 s env ds t r rfl rfl he (Nat.le_refl _) trivial
      (by cases r with | Rval => trivial | Rerr e => cases e <;> trivial)
    simpa [Aux.fields, hr] using hh

/- HOL4: Theorem evaluate_add_history:
  (!(st:'ffi semanticPrimitives$state) env exp st' res.
     evaluate (st with ffi := st.ffi with io_events := []) env exp = (st',res)
     ==>
     evaluate st env exp =
     (st' with ffi:= st'.ffi with io_events := st.ffi.io_events ++ st'.ffi.io_events, res)) ∧
  (!(st:'ffi semanticPrimitives$state) env v pes err_v st' res.
     evaluate_match (st with ffi := st.ffi with io_events := []) env v pes err_v = (st',res)
     ==>
     evaluate_match st env v pes err_v =
     (st' with ffi:= st'.ffi with io_events := st.ffi.io_events ++ st'.ffi.io_events, res)) -/
theorem evaluate_add_history {φ : Type} :
    (∀ (st : state φ) (env : sem_env v) (exp : List ast.exp) (st' : state φ) (res : result (List v) v),
      evaluate { st with ffi := { st.ffi with io_events := [] } } env exp = (st', res) →
        evaluate st env exp =
          ({ st' with ffi := { st'.ffi with io_events := st.ffi.io_events ++ st'.ffi.io_events } }, res)) ∧
    (∀ (st : state φ) (env : sem_env v) (v : semanticPrimitives.v) (pes : List (pat × ast.exp))
        (err_v : semanticPrimitives.v) (st' : state φ)
        (res : result (List semanticPrimitives.v) semanticPrimitives.v),
      evaluate_match { st with ffi := { st.ffi with io_events := [] } } env v pes err_v = (st', res) →
        evaluate_match st env v pes err_v =
          ({ st' with ffi := { st'.ffi with io_events := st.ffi.io_events ++ st'.ffi.io_events } }, res)) := by
  constructor
  · intro st env es s' r he
    obtain ⟨l, hl, h⟩ := evaluate_history_irrelevance.1 _ _ _ _ _ he
    simpa only [hl, List.nil_append] using h st.ffi.io_events
  · intro st env v ps err s' r he
    obtain ⟨l, hl, h⟩ := evaluate_history_irrelevance.2.1 _ _ _ _ _ _ _ he
    simpa only [hl, List.nil_append] using h st.ffi.io_events

/- HOL4: Theorem Apps_append:
  ∀xs ys f. Apps f (xs ++ ys) = Apps (Apps f xs) ys -/
theorem Apps_append : ∀ (xs ys : List exp) (f : exp), Apps f (xs ++ ys) = Apps (Apps f xs) ys := by
  intro xs ys
  induction xs with
  | nil => intro f; rfl
  | cons x xs ih => intro f; simp only [List.cons_append, Apps]; exact ih _

theorem Aux.Apps_rev_cons (f x : exp) (xs : List exp) :
    Apps f (REVERSE (x :: xs)) = App Opapp [Apps f (REVERSE xs), x] := by
  simp only [REVERSE, List.reverse_cons, Apps_append, Apps]

theorem Aux.REVERSE_pair {α : Type} (a b : α) : REVERSE [a, b] = [b, a] := rfl

theorem Aux.eval_App_err {φ : Type} {st s' : state φ} {env : sem_env v} {o : op} {es : List exp}
    {e : error_result v} (h : evaluate st env (REVERSE es) = (s', Rerr e)) :
    evaluate st env [App o es] = (s', Rerr e) := by
  rw [evaluate, Aux.fix_eval, h]

/- HOL4: Theorem evaluate_Apps_Rerr:
  ∀xs f (st:'ffi state) env s1 e.
    evaluate st env xs = (s1,Rerr e) ⇒
    evaluate st env [Apps f (REVERSE xs)] = (s1,Rerr e) -/
theorem evaluate_Apps_Rerr {φ : Type} :
    ∀ (xs : List exp) (f : exp) (st : state φ) (env : sem_env v) (s1 : state φ) (e : error_result v),
      evaluate st env xs = (s1, Rerr e) → evaluate st env [Apps f (REVERSE xs)] = (s1, Rerr e) := by
  intro xs
  induction xs with
  | nil => intro f st env s1 e h; rw [evaluate_nil] at h; cases h
  | cons x xs ih =>
    intro f st env s1 e h
    rw [Aux.Apps_rev_cons]
    apply Aux.eval_App_err
    rw [Aux.REVERSE_pair, evaluate_cons]
    rw [evaluate_cons] at h
    generalize evaluate st env [x] = p at h ⊢
    obtain ⟨s', r⟩ := p
    cases r with
    | Rerr e' => exact h
    | Rval vs =>
      dsimp only at h ⊢
      generalize hxs : evaluate s' env xs = q at h
      obtain ⟨s'', r'⟩ := q
      cases r' with
      | Rval _ => simp at h
      | Rerr e' =>
        simp only [Prod.mk.injEq, result.Rerr.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [ih f s' env s'' e' hxs]

theorem Aux.snoc_cases {α : Type} (l : List α) : l = [] ∨ ∃ xs a, l = xs ++ [a] := by
  induction l with
  | nil => exact Or.inl rfl
  | cons x xs ih =>
    rcases ih with rfl | ⟨ys, a, rfl⟩
    · exact Or.inr ⟨[], x, rfl⟩
    · exact Or.inr ⟨x :: ys, a, rfl⟩

theorem Aux.eval_snoc {φ : Type} {s t : state φ} {env : sem_env v}
    {xs : List exp} {a : exp} {vs : List v} (h : evaluate s env (xs ++ [a]) = (t, Rval vs)) :
    ∃ u ws w, evaluate s env xs = (u, Rval ws) ∧ evaluate u env [a] = (t, Rval [w]) ∧
      vs = ws ++ [w] := by
  rw [evaluate_append] at h
  generalize hu : evaluate s env xs = z at h
  obtain ⟨u, r⟩ := z
  cases r with
  | Rerr => cases h
  | Rval ws =>
    dsimp only at h
    generalize hw : evaluate u env [a] = z at h
    obtain ⟨t', r⟩ := z
    cases r with
    | Rerr => cases h
    | Rval w =>
      obtain ⟨w, rfl⟩ := evaluate_sing _ _ _ _ _ hw
      cases h
      exact ⟨u, ws, w, rfl, hw, rfl⟩

theorem Aux.app_step {φ : Type} {u t s : state φ} {env env' : sem_env v}
    {a f e : exp} {w cl : v} (ha : evaluate u env [a] = (t, Rval [w]))
    (hf : evaluate t env [f] = (s, Rval [cl])) (hop : do_opapp [cl, w] = some (env', e)) :
    evaluate u env [App Opapp [f, a]] =
      if s.clock = 0 then (s, Rerr (Rabort Rtimeout_error))
      else evaluate (dec_clock s) env' [e] := by
  rw [evaluate, Aux.fix_eval, Aux.REVERSE_pair, evaluate_cons, ha]
  dsimp only
  rw [hf]
  simp [hop]

theorem Aux.zip_last_bind {α β γ : Type} (ns : List α) (ws : List β) (n : α) (w : β)
    (env : «namespace» γ α β) (h : ns.length = ws.length) :
    nsAppend (alist_to_ns (ZIP (ns ++ [n], ws ++ [w]))) env =
      nsAppend (alist_to_ns (ZIP (ns,ws))) (nsBind n w env) := by
  have hz : ZIP (ns ++ [n], ws ++ [w]) = ZIP (ns,ws) ++ [(n,w)] := by
    induction ns generalizing ws with
    | nil => cases ws <;> simp_all [ZIP]
    | cons a as ih =>
      cases ws with
      | nil => simp at h
      | cons b bs => simp_all [ZIP]
  cases env
  simp [hz, nsAppend, alist_to_ns, nsBind, List.append_assoc]

/- HOL4: Theorem evaluate_Apps_Funs:
  ∀l x ns vs (st: 'ffi state) s1 s2 env env1 e.
    evaluate st env l = (s1,Rval vs) ∧
    evaluate s1 env [x] = (s2,Rval [Closure env1 (HD ns) (Funs (TL ns) e)]) ∧
    LENGTH l = LENGTH ns ∧ ns ≠ [] ∧ LENGTH ns ≤ s2.clock ⇒
    evaluate st env [Apps x (REVERSE l)] =
    evaluate
      (s2 with clock := s2.clock - LENGTH ns)
      (env1 with v := nsAppend (alist_to_ns (ZIP (REVERSE ns,vs))) env1.v) [e] -/
theorem evaluate_Apps_Funs {φ : Type} :
    ∀ (l : List exp) (x : exp) (ns : List varN) (vs : List v) (st s1 s2 : state φ)
      (env env1 : sem_env v) (e : exp),
      evaluate st env l = (s1, Rval vs) ∧
          evaluate s1 env [x] = (s2, Rval [Closure env1 (HD ns) (Funs (TL ns) e)]) ∧
          LENGTH l = LENGTH ns ∧ ns ≠ [] ∧ LENGTH ns ≤ s2.clock →
        evaluate st env [Apps x (REVERSE l)] =
          evaluate { s2 with clock := s2.clock - LENGTH ns }
            { env1 with v := nsAppend (alist_to_ns (ZIP (REVERSE ns, vs))) env1.v } [e] := by
  intro l x ns
  induction ns generalizing l x with
  | nil => intro vs st s1 s2 env env1 e ⟨_, _, _, h, _⟩; exact False.elim (h rfl)
  | cons n ns ih =>
    intro vs st s1 s2 env env1 e ⟨he, hf, hl, _, hc⟩
    rcases Aux.snoc_cases l with rfl | ⟨ls, a, rfl⟩
    · simp at hl
    obtain ⟨u, ws, w, hu, hw, rfl⟩ := Aux.eval_snoc he
    have hlen : ls.length = ns.length := by simpa using hl
    have hs : s2.clock ≠ 0 := by simp [LENGTH] at hc; omega
    let env' := { env1 with v := nsBind n w env1.v }
    have ha := Aux.app_step (env' := env') (e := Funs ns e) hw hf (by rfl)
    rw [if_neg hs] at ha
    simp only [REVERSE, List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.singleton_append, Apps] at *
    have hwl : ns.reverse.length = ws.length := by
      have := evaluate_length.1 _ _ _ _ _ hu
      simp [LENGTH] at this
      simp [hlen, this]
    rw [Aux.zip_last_bind _ _ _ _ _ hwl]
    have hc' : (dec_clock s2).clock = s2.clock - 1 := rfl
    cases ns with
    | nil =>
      have hls : ls = [] := List.length_eq_zero_iff.mp hlen
      subst ls
      rw [evaluate_nil] at hu
      cases hu
      have hn := (namespaceProps.nsAppend_nsEmpty (nsBind n w env1.v)).2
      simpa [Apps, ZIP, Funs, env', dec_clock, show alist_to_ns ([] : List (varN × v)) = (nsEmpty : «namespace» modN varN v) from rfl, hn] using ha
    | cons n' ns' =>
      have hb : evaluate (dec_clock s2) env' [Funs (n' :: ns') e] =
          (dec_clock s2, Rval [Closure env' n' (Funs ns' e)]) := by
        simp only [Funs]; rw [evaluate]
      rw [hb] at ha
      have hh := ih ls (App Opapp [x,a]) ws st u (dec_clock s2) env env' e
        ⟨hu, ha, hlen, by simp, by simp [LENGTH] at hc ⊢; omega⟩
      simpa [dec_clock, env', Nat.sub_sub, Nat.add_comm, Nat.add_assoc, LENGTH] using hh

/- HOL4: Theorem evaluate_Apps_f_err:
  ∀xs vs (st:'ffi state) envs1 f s1 s2.
    evaluate st env xs = (s1,Rval vs) ∧
    evaluate s1 env [f] = (s2,Rerr r) ⇒
    evaluate st env [Apps f (REVERSE xs)] = (s2,Rerr r)
  Lean: `envs1` is not used, so its type is the type variable `'a` (hol4/export). -/
theorem evaluate_Apps_f_err {α φ : Type} (env : sem_env v) (r : error_result v) :
    ∀ (xs : List exp) (vs : List v) (st : state φ) (envs1 : α) (f : exp) (s1 s2 : state φ),
      evaluate st env xs = (s1, Rval vs) ∧ evaluate s1 env [f] = (s2, Rerr r) →
        evaluate st env [Apps f (REVERSE xs)] = (s2, Rerr r) := by
  intro xs
  induction xs with
  | nil =>
    intro vs st envs1 f s1 s2 ⟨h1, h2⟩
    rw [evaluate_nil] at h1
    simp only [Prod.mk.injEq] at h1
    obtain ⟨rfl, -⟩ := h1
    exact h2
  | cons x xs ih =>
    intro vs st envs1 f s1 s2 ⟨h1, h2⟩
    rw [Aux.Apps_rev_cons]
    apply Aux.eval_App_err
    rw [Aux.REVERSE_pair, evaluate_cons]
    rw [evaluate_cons] at h1
    generalize evaluate st env [x] = p at h1 ⊢
    obtain ⟨s', r1⟩ := p
    cases r1 with
    | Rerr e' => simp at h1
    | Rval vs1 =>
      dsimp only at h1 ⊢
      generalize hxs : evaluate s' env xs = q at h1
      obtain ⟨s'', r'⟩ := q
      cases r' with
      | Rerr _ => simp at h1
      | Rval vs2 =>
        simp only [Prod.mk.injEq] at h1
        obtain ⟨rfl, -⟩ := h1
        rw [ih vs2 s' envs1 f s'' s2 ⟨hxs, h2⟩]

/- HOL4: Theorem evaluate_Apps_Funs_timeout:
  ∀l x ns vs (st: 'ffi state) s1 s2 env env1 e.
    evaluate st env l = (s1,Rval vs) ∧
    evaluate s1 env [x] = (s2,Rval [Closure env1 (HD ns) (Funs (TL ns) e)]) ∧
    LENGTH l = LENGTH ns ∧ ns ≠ [] ∧ s2.clock < LENGTH ns ⇒
    evaluate st env [Apps x (REVERSE l)] =
      (s2 with clock := 0, Rerr (Rabort Rtimeout_error)) -/
theorem evaluate_Apps_Funs_timeout {φ : Type} :
    ∀ (l : List exp) (x : exp) (ns : List varN) (vs : List v) (st s1 s2 : state φ)
      (env env1 : sem_env v) (e : exp),
      evaluate st env l = (s1, Rval vs) ∧
          evaluate s1 env [x] = (s2, Rval [Closure env1 (HD ns) (Funs (TL ns) e)]) ∧
          LENGTH l = LENGTH ns ∧ ns ≠ [] ∧ s2.clock < LENGTH ns →
        evaluate st env [Apps x (REVERSE l)] = ({ s2 with clock := 0 }, Rerr (Rabort Rtimeout_error)) := by
  intro l x ns
  induction ns generalizing l x with
  | nil => intro vs st s1 s2 env env1 e ⟨_, _, _, h, _⟩; exact False.elim (h rfl)
  | cons n ns ih =>
    intro vs st s1 s2 env env1 e ⟨he, hf, hl, _, hc⟩
    rcases Aux.snoc_cases l with rfl | ⟨ls, a, rfl⟩
    · simp at hl
    obtain ⟨u, ws, w, hu, hw, rfl⟩ := Aux.eval_snoc he
    have hlen : ls.length = ns.length := by simpa using hl
    let env' := { env1 with v := nsBind n w env1.v }
    have ha := Aux.app_step (env' := env') (e := Funs ns e) hw hf (by rfl)
    simp only [REVERSE, List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.singleton_append, Apps]
    by_cases hz : s2.clock = 0
    · rw [if_pos hz] at ha
      have hh := evaluate_Apps_f_err env (Rabort Rtimeout_error) ls ws st () _ u s2 ⟨hu, ha⟩
      simpa only [← hz] using hh
    rw [if_neg hz] at ha
    cases ns with
    | nil => simp [LENGTH] at hc; omega
    | cons n' ns' =>
      have hb : evaluate (dec_clock s2) env' [Funs (n' :: ns') e] =
          (dec_clock s2, Rval [Closure env' n' (Funs ns' e)]) := by
        simp only [Funs]; rw [evaluate]
      rw [hb] at ha
      have hh := ih ls (App Opapp [x,a]) ws st u (dec_clock s2) env env' e
        ⟨hu, ha, hlen, by simp, by simp [dec_clock, LENGTH] at hc ⊢; omega⟩
      exact hh

theorem Aux.front_last {α : Type} [Nonempty α] (xs : List α) (x : α) :
    FRONT (xs ++ [x]) = xs ∧ LAST (xs ++ [x]) = x := by
  induction xs with
  | nil => exact ⟨rfl, rfl⟩
  | cons a as ih =>
    cases as with
    | nil => exact ⟨rfl, rfl⟩
    | cons b bs => exact ⟨congrArg (a :: ·) ih.1, ih.2⟩

/- HOL4: Theorem evaluate_Apps:
  ∀xs (st:'ffi state) env s1 s2 vs.
    evaluate st env xs = (s1,Rval vs) ∧
    LENGTH xs = SUC (LENGTH ns) ∧
    nsLookup env.v n = SOME clos_v ∧
    do_opapp [clos_v; LAST vs] = SOME (env1,Funs ns e) ⇒
    evaluate st env [Apps (Var n) (REVERSE xs)] =
    if s1.clock < LENGTH xs then
      (s1 with clock := 0,Rerr (Rabort Rtimeout_error))
    else
      evaluate
        (s1 with clock := s1.clock - LENGTH xs)
        (env1 with v := nsAppend (alist_to_ns (ZIP (REVERSE ns,BUTLAST vs))) env1.v) [e]
  Lean: `s2` is not used, so its type is the type variable `'a` (hol4/export); `BUTLAST` is
  `FRONT`; `SUC n` is `n + 1`. -/
theorem evaluate_Apps {α φ : Type} (ns : List varN) (n : «namespace».id modN varN) (clos_v : v)
    (env1 : sem_env v) (e : exp) :
    ∀ (xs : List exp) (st : state φ) (env : sem_env v) (s1 : state φ) (s2 : α) (vs : List v),
      evaluate st env xs = (s1, Rval vs) ∧ LENGTH xs = LENGTH ns + 1 ∧
          nsLookup env.v n = some clos_v ∧ do_opapp [clos_v, LAST vs] = some (env1, Funs ns e) →
        evaluate st env [Apps (Var n) (REVERSE xs)] =
          if s1.clock < LENGTH xs then ({ s1 with clock := 0 }, Rerr (Rabort Rtimeout_error))
          else
            evaluate { s1 with clock := s1.clock - LENGTH xs }
              { env1 with v := nsAppend (alist_to_ns (ZIP (REVERSE ns, FRONT vs))) env1.v } [e] := by
  intro xs st env s1 _ vs ⟨he, hl, hv, hop⟩
  rcases Aux.snoc_cases xs with rfl | ⟨ls, a, rfl⟩
  · simp at hl
  obtain ⟨u, ws, w, hu, hw, rfl⟩ := Aux.eval_snoc he
  rw [(Aux.front_last ws w).2] at hop
  rw [(Aux.front_last ws w).1]
  have hf : evaluate s1 env [Var n] = (s1, Rval [clos_v]) := by rw [evaluate, hv]
  have ha := Aux.app_step hw hf hop
  have hlen : ls.length = ns.length := by simpa using hl
  simp only [REVERSE, List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.singleton_append, Apps, LENGTH, List.length_append, List.length_cons, List.length_nil,
    Nat.zero_add]
  by_cases hz : s1.clock = 0
  · rw [if_pos hz] at ha
    rw [if_pos (by omega)]
    have hh := evaluate_Apps_f_err env (Rabort Rtimeout_error) ls ws st () _ u s1 ⟨hu, ha⟩
    simpa only [← hz] using hh
  rw [if_neg hz] at ha
  cases ns with
  | nil =>
    have hls : ls = [] := List.length_eq_zero_iff.mp hlen
    subst ls
    rw [evaluate_nil] at hu
    cases hu
    have hn := (namespaceProps.nsAppend_nsEmpty env1.v).2
    simpa [Apps, ZIP, Funs, dec_clock, show alist_to_ns ([] : List (varN × v)) = (nsEmpty : «namespace» modN varN v) from rfl,
      hn, show ¬s1.clock < 1 by omega] using ha
  | cons n' ns' =>
    have hb : evaluate (dec_clock s1) env1 [Funs (n' :: ns') e] =
        (dec_clock s1, Rval [Closure env1 n' (Funs ns' e)]) := by
      simp only [Funs]; rw [evaluate]
    rw [hb] at ha
    have hc : (dec_clock s1).clock = s1.clock - 1 := rfl
    split
    · exact evaluate_Apps_Funs_timeout ls _ (n' :: ns') ws st u (dec_clock s1) env env1 e
        ⟨hu, ha, hlen, by simp, by change s1.clock - 1 < (n' :: ns').length; omega⟩
    · have hh := evaluate_Apps_Funs ls _ (n' :: ns') ws st u (dec_clock s1) env env1 e
        ⟨hu, ha, hlen, by simp, by change (n' :: ns').length ≤ s1.clock - 1; omega⟩
      simpa only [dec_clock, LENGTH, Nat.sub_sub, Nat.add_comm 1, hlen] using hh

/- HOL4: Theorem evaluate_constant_list:
  ∀es.
    (∀e. MEM e es ⇒ ∃v. ∀s:'ffi semanticPrimitives$state.
       evaluate s env [e] = (s,Rval [v])) ⇒
    ∃vs. LENGTH vs = LENGTH es ∧
         ∀s:'ffi semanticPrimitives$state. evaluate s env es = (s,Rval vs) -/
theorem evaluate_constant_list {φ : Type} (env : sem_env v) :
    ∀ (es : List exp),
      (∀ (e : exp), MEM e es → ∃ (v : semanticPrimitives.v), ∀ (s : state φ),
        evaluate s env [e] = (s, Rval [v])) →
        ∃ (vs : List v), LENGTH vs = LENGTH es ∧ ∀ (s : state φ), evaluate s env es = (s, Rval vs) := by
  intro es
  induction es with
  | nil => exact fun _ => ⟨[], rfl, fun s => evaluate_nil s env⟩
  | cons e es ih =>
    intro h
    obtain ⟨x, hx⟩ := h e (List.mem_cons_self ..)
    obtain ⟨xs, hl, hxs⟩ := ih (fun e' he' => h e' (List.mem_cons_of_mem _ he'))
    refine ⟨x :: xs, by simp [LENGTH, hl], fun s => ?_⟩
    rw [evaluate_cons, hx s]
    dsimp only
    rw [hxs s]
    rfl

/- HOL4: Theorem evaluate_known_value_list:
  ∀es vs.
    LIST_REL (λe v. ∀s:'ffi semanticPrimitives$state.
      evaluate s env [e] = (s,Rval [v])) es vs ⇒
    ∀s:'ffi semanticPrimitives$state. evaluate s env es = (s,Rval vs) -/
theorem evaluate_known_value_list {φ : Type} (env : sem_env v) :
    ∀ (es : List exp) (vs : List v),
      LIST_REL (fun (e : exp) (v : semanticPrimitives.v) => ∀ (s : state φ),
        evaluate s env [e] = (s, Rval [v])) es vs →
        ∀ (s : state φ), evaluate s env es = (s, Rval vs) := by
  intro es
  induction es with
  | nil =>
    intro vs h s
    cases vs with
    | nil => exact evaluate_nil s env
    | cons => simp only [LIST_REL] at h
  | cons e es ih =>
    intro vs h s
    cases vs with
    | nil => simp only [LIST_REL] at h
    | cons x xs =>
      simp only [LIST_REL] at h
      obtain ⟨h1, h2⟩ := h
      rw [evaluate_cons, h1 s]
      dsimp only
      rw [ih xs h2 s]
      rfl

/- HOL4: Theorem evaluate_let_known_value:
  evaluate (s:'ffi semanticPrimitives$state) env [rhs] = (s,Rval [value]) ⇒
  evaluate s env [Let (SOME name) rhs body] =
  evaluate s (env with v := nsBind name value env.v) [body] -/
theorem evaluate_let_known_value {φ : Type} (s : state φ) (env : sem_env v) (rhs : exp) (value : v)
    (name : varN) (body : exp) :
    evaluate s env [rhs] = (s, Rval [value]) →
      evaluate s env [Let (some name) rhs body] = evaluate s { env with v := nsBind name value env.v } [body] := by
  intro h
  rw [evaluate, Aux.fix_eval, h]
  rfl

/- HOL4: Theorem evaluate_letrec_duplicate:
  ¬ALL_DISTINCT (MAP FST funs) ⇒
  evaluate (s:'ffi semanticPrimitives$state) env [Letrec funs body] =
    (s,Rerr (Rabort Rtype_error)) -/
theorem evaluate_letrec_duplicate {φ : Type} (funs : List (varN × varN × exp)) (s : state φ)
    (env : sem_env v) (body : exp) :
    ¬ ALL_DISTINCT (MAP Prod.fst funs) →
      evaluate s env [Letrec funs body] = (s, Rerr (Rabort Rtype_error)) := by
  intro h
  rw [evaluate]
  have : MAP (fun (x, _y, _z) => x) funs = MAP Prod.fst funs := by
    simp only [MAP]
  rw [if_neg (by rw [this]; exact h)]

/- HOL4: Theorem evaluate_letrec_distinct:
  ALL_DISTINCT (MAP (λ(f,x,e). f) funs) ⇒
  evaluate (s:'ffi semanticPrimitives$state) env [Letrec funs body] =
  evaluate s (env with v := build_rec_env funs env env.v) [body] -/
theorem evaluate_letrec_distinct {φ : Type} (funs : List (varN × varN × exp)) (s : state φ)
    (env : sem_env v) (body : exp) :
    ALL_DISTINCT (MAP (fun (f, x, e) => f) funs) →
      evaluate s env [Letrec funs body] = evaluate s { env with v := build_rec_env funs env env.v } [body] := by
  intro h
  rw [evaluate, if_pos h]

/- HOL4: Theorem do_eval_res_clock:
  (FST (do_eval_res vs s)).clock = s.clock -/
theorem do_eval_res_clock {α : Type} (vs : List v) (s : state α) : (do_eval_res vs s).1.clock = s.clock := by
  unfold do_eval_res
  repeat' split
  all_goals try rfl

end evaluateProps

end
