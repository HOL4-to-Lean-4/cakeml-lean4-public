/-
  Helper lemmas (part C) for `CakeML/Semantics/Proofs/EvaluateProps.lean`:
  one induction over `evaluate`/`evaluate_match`/`evaluate_decs` (on clock, then list size)
  showing that the clock never grows, the two stamps never shrink, and `evaluate` returns
  one value per expression. Only auxiliary `Aux.*` lemmas.
-/
import CakeML.Semantics.Evaluate
import CakeML.Aux.PartC.DoApp
open Classical

noncomputable section

namespace evaluateProps
open HOL mlstring ast «namespace» ffi semanticPrimitives evaluate

/-- Lexicographic decrease: clock not larger, list size smaller. -/
macro "lex_sz" : tactic => `(tactic| (apply _root_.Aux.lex_le <;>
  first | omega | (simp [REVERSE, _root_.Aux.sizeOf_reverse] <;> omega)))
/-- Lexicographic decrease: clock smaller. -/
macro "lex_ck" : tactic => `(tactic| (apply Prod.Lex.left; simp only [dec_clock]; omega))

/-- One FFI call step (the body of `evaluateProps.call_FFI_rel`). -/
def Aux.FR {α : Type} (a b : ffi_state α) : Prop :=
  ∃ n conf bytes t, call_FFI a n conf bytes = FFI_return b t

theorem Aux.RTC_trans {α : Type} {R : α → α → Prop} {a b c : α} (h1 : RTC R a b) (h2 : RTC R b c) :
    RTC R a c := by
  induction h1 with
  | refl x => exact h2
  | step x y z hxy _ ih => exact RTC.step _ _ _ hxy (ih h2)

def Aux.Mono {α : Type} (st s : state α) : Prop :=
  s.clock ≤ st.clock ∧ st.next_type_stamp ≤ s.next_type_stamp ∧ st.next_exn_stamp ≤ s.next_exn_stamp ∧
    st.refs.length ≤ s.refs.length ∧ RTC Aux.FR st.ffi s.ffi

theorem Aux.Mono_refl {α : Type} (st : state α) : Aux.Mono st st :=
  ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, RTC.refl _⟩

theorem Aux.Mono_trans {α : Type} {a b c : state α} (h1 : Aux.Mono a b) (h2 : Aux.Mono b c) :
    Aux.Mono a c :=
  ⟨Nat.le_trans h2.1 h1.1, Nat.le_trans h1.2.1 h2.2.1, Nat.le_trans h1.2.2.1 h2.2.2.1,
    Nat.le_trans h1.2.2.2.1 h2.2.2.2.1, Aux.RTC_trans h1.2.2.2.2 h2.2.2.2.2⟩

theorem Aux.Mono_upd {α : Type} {a b c : state α} (h : Aux.Mono a b) (h1 : c.clock = b.clock)
    (h2 : c.next_type_stamp = b.next_type_stamp) (h3 : c.next_exn_stamp = b.next_exn_stamp)
    (h4 : c.refs.length = b.refs.length) (h5 : c.ffi = b.ffi) :
    Aux.Mono a c :=
  ⟨by rw [h1]; exact h.1, by rw [h2]; exact h.2.1, by rw [h3]; exact h.2.2.1,
    by rw [h4]; exact h.2.2.2.1, by rw [h5]; exact h.2.2.2.2⟩

theorem Aux.Mono_dec {α : Type} (a : state α) : Aux.Mono a (dec_clock a) :=
  ⟨by simp [dec_clock], Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, RTC.refl _⟩

theorem Aux.update_thunk_length {a b : List v} {st st' : List (store_v v)}
    (h : update_thunk a st b = some st') : st'.length = st.length := by
  unfold update_thunk at h
  repeat' split at h
  all_goals first | cases h | exact Aux.store_assign_length h

theorem Aux.unfix {α β γ : Type} {st : state α} {p : state β × γ} {s' : state β} {r' : γ}
    (hc : p.1.clock ≤ st.clock) (h : fix_clock st p = (s', r')) : p = (s', r') := by
  obtain ⟨p1, p2⟩ := p
  simp only [fix_clock, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  rw [if_pos hc] at h1
  rw [← h2, ← h1]

theorem Aux.do_eval_res_mono {α : Type} (vs : List v) (s s1 : state α)
    (r : result (Sum v (sem_env v × List dec)) v) (h : do_eval_res vs s = (s1, r)) :
    s1.clock = s.clock ∧ s1.next_type_stamp = s.next_type_stamp ∧
      s1.next_exn_stamp = s.next_exn_stamp ∧ s1.refs.length = s.refs.length ∧ s1.ffi = s.ffi := by
  unfold do_eval_res at h
  repeat' split at h
  all_goals (simp only [Prod.mk.injEq] at h; rw [← h.1]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩)

def Aux.PE {φ : Type} (st : state φ) (es : List exp) (s : state φ) (r : result (List v) v) : Prop :=
  Aux.Mono st s ∧ ∀ vs, r = Rval vs → LENGTH vs = LENGTH es

def Aux.PM {φ : Type} (st : state φ) (s : state φ) (r : result (List v) v) : Prop :=
  Aux.Mono st s ∧ ∀ vs, r = Rval vs → LENGTH vs = 1

theorem Aux.eval_props {φ : Type} (c n : Nat) :
    (∀ (st : state φ) env es s r, st.clock = c → sizeOf es = n →
      evaluate st env es = (s, r) → Aux.PE st es s r) ∧
    (∀ (st : state φ) env x pes errv s r, st.clock = c → sizeOf pes = n →
      evaluate_match st env x pes errv = (s, r) → Aux.PM st s r) ∧
    (∀ (st : state φ) env ds s r, st.clock = c → sizeOf ds = n →
      evaluate_decs st env ds = (s, r) → Aux.Mono st s) := by
  have IHe : ∀ (st : state φ) env es s r, Prod.Lex (· < ·) (· < ·) (st.clock, sizeOf es) (c, n) →
      evaluate st env es = (s, r) → Aux.PE st es s r :=
    fun st env es s r hl h => (Aux.eval_props st.clock (sizeOf es)).1 st env es s r rfl rfl h
  have IHm : ∀ (st : state φ) env x pes errv s r,
      Prod.Lex (· < ·) (· < ·) (st.clock, sizeOf pes) (c, n) →
      evaluate_match st env x pes errv = (s, r) → Aux.PM st s r :=
    fun st env x pes errv s r hl h =>
      (Aux.eval_props st.clock (sizeOf pes)).2.1 st env x pes errv s r rfl rfl h
  have IHd : ∀ (st : state φ) env ds s r, Prod.Lex (· < ·) (· < ·) (st.clock, sizeOf ds) (c, n) →
      evaluate_decs st env ds = (s, r) → Aux.Mono st s :=
    fun st env ds s r hl h => (Aux.eval_props st.clock (sizeOf ds)).2.2 st env ds s r rfl rfl h
  refine ⟨?_, ?_, ?_⟩
  · intro st env es s r hc hn h
    subst hc hn
    rcases es with _ | ⟨e1, _ | ⟨e2, es⟩⟩
    · rw [evaluate] at h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨Aux.Mono_refl _, fun vs hv => by cases hv; rfl⟩
    · cases e1 with
      | Lit l =>
        rw [evaluate] at h
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨Aux.Mono_refl _, fun vs hv => by cases hv; rfl⟩
      | Raise e =>
        rw [evaluate] at h
        split at h
        all_goals
          rename_i st' x heq
          have p := IHe st env [e] _ _ (by lex_sz) heq
          simp only [Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨p.1, fun vs hv => by cases hv⟩
      | Handle e pes =>
        rw [evaluate] at h
        have l1 : Prod.Lex (· < ·) (· < ·) (st.clock, sizeOf [e]) (st.clock, sizeOf [Handle e pes]) := by
          lex_sz
        split at h
        next st' v7 heq =>
          have p := IHe st env [e] _ _ l1 (Aux.unfix (IHe st env [e] _ _ l1 rfl).1.1 heq)
          simp only [Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨p.1, fun vs hv => by cases hv; simpa using p.2 _ rfl⟩
        next st' x heq =>
          have p := IHe st env [e] _ _ l1 (Aux.unfix (IHe st env [e] _ _ l1 rfl).1.1 heq)
          have c1 := p.1.1
          split at h
          · have q := IHm st' env x pes x _ _ (by lex_sz) h
            exact ⟨Aux.Mono_trans p.1 q.1, fun vs hv => by simpa using q.2 vs hv⟩
          · simp only [Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            exact ⟨p.1, fun vs hv => by cases hv⟩
        next st' a heq =>
          have p := IHe st env [e] _ _ l1 (Aux.unfix (IHe st env [e] _ _ l1 rfl).1.1 heq)
          simp only [Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨p.1, fun vs hv => by cases hv⟩
      | Con cn es =>
        rw [evaluate] at h
        split at h
        · split at h
          next st' vs heq =>
            have p := IHe st env (REVERSE es) _ _ (by lex_sz) heq
            split at h
            all_goals
              simp only [Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              exact ⟨p.1, fun vs hv => by cases hv <;> rfl⟩
          next st' e heq =>
            have p := IHe st env (REVERSE es) _ _ (by lex_sz) heq
            simp only [Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            exact ⟨p.1, fun vs hv => by cases hv⟩
        · simp only [Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨Aux.Mono_refl _, fun vs hv => by cases hv⟩
      | Ident n =>
        rw [evaluate] at h
        split at h
        all_goals
          simp only [Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨Aux.Mono_refl _, fun vs hv => by cases hv <;> rfl⟩
      | Fun x e =>
        rw [evaluate] at h
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨Aux.Mono_refl _, fun vs hv => by cases hv; rfl⟩
      | App o es =>
        rw [evaluate] at h
        have l1 : Prod.Lex (· < ·) (· < ·) (st.clock, sizeOf (REVERSE es)) (st.clock, sizeOf [App o es]) := by
          lex_sz
        split at h
        next st' vs heq =>
          have p := IHe st env (REVERSE es) _ _ l1
            (Aux.unfix (IHe st env (REVERSE es) _ _ l1 rfl).1.1 heq)
          have c1 := p.1.1
          split at h
          · -- Opapp
            split at h
            · rename_i env' e _
              split at h
              · simp only [Prod.mk.injEq] at h
                obtain ⟨rfl, rfl⟩ := h
                exact ⟨p.1, fun vs hv => by cases hv⟩
              · rename_i hc0
                have q := IHe (dec_clock st') env' [e] _ _ (by lex_ck) h
                exact ⟨Aux.Mono_trans p.1 (Aux.Mono_trans (Aux.Mono_dec _) q.1),
                  fun vs hv => by simpa using q.2 vs hv⟩
            · simp only [Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              exact ⟨p.1, fun vs hv => by cases hv⟩
          · split at h
            · -- ForceThunk
              split at h
              · simp only [Prod.mk.injEq] at h
                obtain ⟨rfl, rfl⟩ := h
                exact ⟨p.1, fun vs hv => by cases hv⟩
              · simp only [Prod.mk.injEq] at h
                obtain ⟨rfl, rfl⟩ := h
                exact ⟨p.1, fun vs hv => by cases hv⟩
              · simp only [Prod.mk.injEq] at h
                obtain ⟨rfl, rfl⟩ := h
                exact ⟨p.1, fun vs hv => by cases hv; rfl⟩
              · split at h
                · rename_i env' e _
                  split at h
                  · simp only [Prod.mk.injEq] at h
                    obtain ⟨rfl, rfl⟩ := h
                    exact ⟨p.1, fun vs hv => by cases hv⟩
                  · rename_i hc0
                    split at h
                    next st2 vs2 heq2 =>
                      have q := IHe (dec_clock st') env' [e] _ _ (by lex_ck) heq2
                      have m2 := Aux.Mono_trans p.1 (Aux.Mono_trans (Aux.Mono_dec _) q.1)
                      split at h
                      all_goals
                        simp only [Prod.mk.injEq] at h
                        obtain ⟨rfl, rfl⟩ := h
                      · exact ⟨m2, fun vs hv => by cases hv⟩
                      · exact ⟨Aux.Mono_upd m2 rfl rfl rfl (Aux.update_thunk_length ‹_›) rfl,
                          fun vs hv => by cases hv; simpa using q.2 _ rfl⟩
                    next st2 err heq2 =>
                      have q := IHe (dec_clock st') env' [e] _ _ (by lex_ck) heq2
                      simp only [Prod.mk.injEq] at h
                      obtain ⟨rfl, rfl⟩ := h
                      exact ⟨Aux.Mono_trans p.1 (Aux.Mono_trans (Aux.Mono_dec _) q.1),
                        fun vs hv => by cases hv⟩
                · simp only [Prod.mk.injEq] at h
                  obtain ⟨rfl, rfl⟩ := h
                  exact ⟨p.1, fun vs hv => by cases hv⟩
            · split at h
              · -- Eval
                split at h
                · simp only [Prod.mk.injEq] at h
                  obtain ⟨rfl, rfl⟩ := h
                  exact ⟨Aux.Mono_upd p.1 rfl rfl rfl rfl rfl, fun vs hv => by cases hv; rfl⟩
                · split at h
                  next st1 x heq1 =>
                    have d := Aux.do_eval_res_mono _ _ _ _
                      (Aux.unfix (Nat.le_of_eq (Aux.do_eval_res_mono _ _ _ _ rfl).1) heq1)
                    simp only [Prod.mk.injEq] at h
                    obtain ⟨rfl, rfl⟩ := h
                    exact ⟨Aux.Mono_upd p.1 d.1 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2,
                      fun vs hv => by cases hv; rfl⟩
                  next st1 env1 decs heq1 =>
                    have d := Aux.do_eval_res_mono _ _ _ _
                      (Aux.unfix (Nat.le_of_eq (Aux.do_eval_res_mono _ _ _ _ rfl).1) heq1)
                    have m1 := Aux.Mono_upd p.1 d.1 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2
                    have c2 := m1.1
                    split at h
                    · simp only [Prod.mk.injEq] at h
                      obtain ⟨rfl, rfl⟩ := h
                      exact ⟨m1, fun vs hv => by cases hv⟩
                    · rename_i hc0
                      have l2 : Prod.Lex (· < ·) (· < ·) ((dec_clock st1).clock, sizeOf decs)
                          (st.clock, sizeOf [App o es]) := by lex_ck
                      split at h
                      all_goals
                        rename_i heq2
                        have q := IHd (dec_clock st1) env1 decs _ _ l2
                          (Aux.unfix (IHd (dec_clock st1) env1 decs _ _ l2 rfl).1 heq2)
                        have m2 := Aux.Mono_trans m1 (Aux.Mono_trans (Aux.Mono_dec _) q)
                      · split at h
                        all_goals
                          simp only [Prod.mk.injEq] at h
                          obtain ⟨rfl, rfl⟩ := h
                        · exact ⟨Aux.Mono_upd m2 rfl rfl rfl rfl rfl, fun vs hv => by cases hv; rfl⟩
                        · exact ⟨m2, fun vs hv => by cases hv⟩
                      · simp only [Prod.mk.injEq] at h
                        obtain ⟨rfl, rfl⟩ := h
                        exact ⟨m2, fun vs hv => by cases hv⟩
                      · simp only [Prod.mk.injEq] at h
                        obtain ⟨rfl, rfl⟩ := h
                        exact ⟨Aux.Mono_upd m2 rfl rfl rfl rfl rfl, fun vs hv => by cases hv⟩
                  next st1 err heq1 =>
                    have d := Aux.do_eval_res_mono _ _ _ _
                      (Aux.unfix (Nat.le_of_eq (Aux.do_eval_res_mono _ _ _ _ rfl).1) heq1)
                    simp only [Prod.mk.injEq] at h
                    obtain ⟨rfl, rfl⟩ := h
                    exact ⟨Aux.Mono_upd p.1 d.1 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2,
                      fun vs hv => by cases hv⟩
              · split at h
                · -- PtrEq
                  split at h
                  · split at h
                    all_goals
                      simp only [Prod.mk.injEq] at h
                      obtain ⟨rfl, rfl⟩ := h
                    · exact ⟨p.1, fun vs hv => by cases hv⟩
                    · exact ⟨Aux.Mono_upd p.1 rfl rfl rfl rfl rfl, fun vs hv => by cases hv; rfl⟩
                  · simp only [Prod.mk.injEq] at h
                    obtain ⟨rfl, rfl⟩ := h
                    exact ⟨p.1, fun vs hv => by cases hv⟩
                · -- do_app
                  split at h
                  · simp only [Prod.mk.injEq] at h
                    obtain ⟨rfl, rfl⟩ := h
                    exact ⟨p.1, fun vs hv => by cases hv⟩
                  · rename_i refs ffi' r' hda
                    simp only [Prod.mk.injEq] at h
                    obtain ⟨rfl, rfl⟩ := h
                    have sh := Aux.do_app_shape _ _ _ _ _ _ _ hda
                    refine ⟨Aux.Mono_trans p.1 ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, sh.1, ?_⟩,
                      fun vs hv => ?_⟩
                    · rcases sh.2 with h2 | ⟨n, conf, ws, ws', h2⟩
                      · show RTC Aux.FR st'.ffi ffi'
                        rw [h2]; exact RTC.refl _
                      · exact RTC.step _ _ _ ⟨n, conf, ws, ws', h2⟩ (RTC.refl _)
                    cases r' with
                    | Rval x => cases hv; rfl
                    | Rerr e => cases hv
        next hne =>
          have p := IHe st env (REVERSE es) _ _ l1
            (Aux.unfix (IHe st env (REVERSE es) _ _ l1 rfl).1.1 h)
          refine ⟨p.1, fun vs hv => ?_⟩
          subst hv
          exact (hne _ _ h).elim
      | Log lop e1 e2 =>
        rw [evaluate] at h
        have l1 : Prod.Lex (· < ·) (· < ·) (st.clock, sizeOf [e1]) (st.clock, sizeOf [Log lop e1 e2]) := by
          lex_sz
        split at h
        next st' v1 heq =>
          have p := IHe st env [e1] _ _ l1 (Aux.unfix (IHe st env [e1] _ _ l1 rfl).1.1 heq)
          have c1 := p.1.1
          split at h
          · simp only [Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            exact ⟨p.1, fun vs hv => by cases hv⟩
          · rename_i e hl
            have := _root_.Aux.do_log_exp hl
            subst this
            have q := IHe st' env [e] _ _ (by lex_sz) h
            exact ⟨Aux.Mono_trans p.1 q.1, fun vs hv => by simpa using q.2 vs hv⟩
          · simp only [Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            exact ⟨p.1, fun vs hv => by cases hv; rfl⟩
        next st' e heq =>
          have p := IHe st env [e1] _ _ l1 (Aux.unfix (IHe st env [e1] _ _ l1 rfl).1.1 heq)
          simp only [Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨p.1, fun vs hv => by cases hv⟩
      | If e1 e2 e3 =>
        rw [evaluate] at h
        have l1 : Prod.Lex (· < ·) (· < ·) (st.clock, sizeOf [e1]) (st.clock, sizeOf [If e1 e2 e3]) := by
          lex_sz
        split at h
        next st' v1 heq =>
          have p := IHe st env [e1] _ _ l1 (Aux.unfix (IHe st env [e1] _ _ l1 rfl).1.1 heq)
          have c1 := p.1.1
          split at h
          · simp only [Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            exact ⟨p.1, fun vs hv => by cases hv⟩
          · rename_i e hi
            have l2 : Prod.Lex (· < ·) (· < ·) (st'.clock, sizeOf [e]) (st.clock, sizeOf [If e1 e2 e3]) := by
              rcases _root_.Aux.do_if_exp hi with rfl | rfl <;> lex_sz
            have q := IHe st' env [e] _ _ l2 h
            exact ⟨Aux.Mono_trans p.1 q.1, fun vs hv => by simpa using q.2 vs hv⟩
        next st' e heq =>
          have p := IHe st env [e1] _ _ l1 (Aux.unfix (IHe st env [e1] _ _ l1 rfl).1.1 heq)
          simp only [Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨p.1, fun vs hv => by cases hv⟩
      | Mat e pes =>
        rw [evaluate] at h
        have l1 : Prod.Lex (· < ·) (· < ·) (st.clock, sizeOf [e]) (st.clock, sizeOf [Mat e pes]) := by
          lex_sz
        split at h
        next st' x heq =>
          have p := IHe st env [e] _ _ l1 (Aux.unfix (IHe st env [e] _ _ l1 rfl).1.1 heq)
          have c1 := p.1.1
          split at h
          · have q := IHm st' env _ pes _ _ _ (by lex_sz) h
            exact ⟨Aux.Mono_trans p.1 q.1, fun vs hv => by simpa using q.2 vs hv⟩
          · simp only [Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            exact ⟨p.1, fun vs hv => by cases hv⟩
        next st' err heq =>
          have p := IHe st env [e] _ _ l1 (Aux.unfix (IHe st env [e] _ _ l1 rfl).1.1 heq)
          simp only [Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨p.1, fun vs hv => by cases hv⟩
      | Let xo e1 e2 =>
        rw [evaluate] at h
        have l1 : Prod.Lex (· < ·) (· < ·) (st.clock, sizeOf [e1]) (st.clock, sizeOf [Let xo e1 e2]) := by
          lex_sz
        split at h
        next st' x heq =>
          have p := IHe st env [e1] _ _ l1 (Aux.unfix (IHe st env [e1] _ _ l1 rfl).1.1 heq)
          have c1 := p.1.1
          have q := IHe st' _ [e2] _ _ (by lex_sz) h
          exact ⟨Aux.Mono_trans p.1 q.1, fun vs hv => by simpa using q.2 vs hv⟩
        next st' e heq =>
          have p := IHe st env [e1] _ _ l1 (Aux.unfix (IHe st env [e1] _ _ l1 rfl).1.1 heq)
          simp only [Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨p.1, fun vs hv => by cases hv⟩
      | Letrec funs e =>
        rw [evaluate] at h
        split at h
        · have q := IHe st _ [e] _ _ (by lex_sz) h
          exact ⟨q.1, fun vs hv => by simpa using q.2 vs hv⟩
        · simp only [Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨Aux.Mono_refl _, fun vs hv => by cases hv⟩
      | Tannot e t =>
        rw [evaluate] at h
        have q := IHe st _ [e] _ _ (by lex_sz) h
        exact ⟨q.1, fun vs hv => by simpa using q.2 vs hv⟩
      | Lannot e l =>
        rw [evaluate] at h
        have q := IHe st _ [e] _ _ (by lex_sz) h
        exact ⟨q.1, fun vs hv => by simpa using q.2 vs hv⟩
      | Open path e =>
        rw [evaluate] at h
        split at h
        · simp only [Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨Aux.Mono_refl _, fun vs hv => by cases hv⟩
        · have q := IHe st _ [e] _ _ (by lex_sz) h
          exact ⟨q.1, fun vs hv => by simpa using q.2 vs hv⟩
      | Assert e sa =>
        rw [evaluate] at h
        split at h
        next st' x heq =>
          have p := IHe st env [e] _ _ (by lex_sz) heq
          split at h
          all_goals
            simp only [Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
          · exact ⟨p.1, fun vs hv => by cases hv; simpa using p.2 _ rfl⟩
          · exact ⟨p.1, fun vs hv => by cases hv⟩
        next st' err heq =>
          have p := IHe st env [e] _ _ (by lex_sz) heq
          simp only [Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨p.1, fun vs hv => by cases hv⟩
    · rw [evaluate] at h
      have l1 : Prod.Lex (· < ·) (· < ·) (st.clock, sizeOf [e1]) (st.clock, sizeOf (e1 :: e2 :: es)) :=
        Aux.lex_le (Nat.le_refl _) (by have := _root_.Aux.list_sizeOf_pos es; simp; omega)
      split at h
      next st' v1 heq =>
        have h1 := Aux.unfix (IHe st env [e1] _ _ l1 rfl).1.1 heq
        have p1 := IHe st env [e1] _ _ l1 h1
        split at h
        next st'' vs heq2 =>
          have p2 := IHe st' env (e2 :: es) _ _ (Aux.lex_le p1.1.1 (by simp; omega)) heq2
          simp only [Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          refine ⟨Aux.Mono_trans p1.1 p2.1, fun vs' hv => ?_⟩
          cases hv
          have := p2.2 vs rfl
          simp [this]
        next st'' e heq2 =>
          have p2 := IHe st' env (e2 :: es) _ _ (Aux.lex_le p1.1.1 (by simp; omega)) heq2
          simp only [Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨Aux.Mono_trans p1.1 p2.1, fun vs' hv => by cases hv⟩
      next st' e heq =>
        have h1 := Aux.unfix (IHe st env [e1] _ _ l1 rfl).1.1 heq
        have p1 := IHe st env [e1] _ _ l1 h1
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨p1.1, fun vs' hv => by cases hv⟩
  · intro st env x pes errv s r hc hn h
    subst hc hn
    rcases pes with _ | ⟨⟨p, e⟩, pes⟩
    · rw [evaluate_match] at h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨Aux.Mono_refl _, fun vs hv => by cases hv⟩
    · rw [evaluate_match] at h
      have hp := _root_.Aux.list_sizeOf_pos pes
      split at h
      · split at h
        · have q := IHm st env x pes errv _ _ (by lex_sz) h
          exact q
        · simp only [Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨Aux.Mono_refl _, fun vs hv => by cases hv⟩
        · have q := IHe st _ [e] _ _ (by lex_sz) h
          exact ⟨q.1, fun vs hv => by simpa using q.2 vs hv⟩
      · simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨Aux.Mono_refl _, fun vs hv => by cases hv⟩
  · intro st env ds s r hc hn h
    subst hc hn
    rcases ds with _ | ⟨d1, _ | ⟨d2, ds⟩⟩
    · rw [evaluate_decs] at h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact Aux.Mono_refl _
    · cases d1 with
      | Dlet l p e =>
        rw [evaluate_decs] at h
        split at h
        · split at h
          all_goals
            rename_i heq
            have q := IHe st env [e] _ _ (by lex_sz) heq
            simp only [Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            exact q.1
        · simp only [Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact Aux.Mono_refl _
      | Dletrec l funs =>
        rw [evaluate_decs] at h
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact Aux.Mono_refl _
      | Dtype l tds =>
        rw [evaluate_decs] at h
        split at h
        all_goals
          simp only [Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
        · exact ⟨Nat.le_refl _, Nat.le_add_right _ _, Nat.le_refl _, Nat.le_refl _, RTC.refl _⟩
        · exact Aux.Mono_refl _
      | Dtabbrev l tvs tn t =>
        rw [evaluate_decs] at h
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact Aux.Mono_refl _
      | Dexn l cn ts =>
        rw [evaluate_decs] at h
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_add_right _ _, Nat.le_refl _, RTC.refl _⟩
      | Dmod mn ds =>
        rw [evaluate_decs] at h
        split at h
        rename_i st' r' heq
        have q := IHd st env ds _ _ (by lex_sz) heq
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact q
      | Dlocal lds ds =>
        rw [evaluate_decs] at h
        have l1 : Prod.Lex (· < ·) (· < ·) (st.clock, sizeOf lds) (st.clock, sizeOf [Dlocal lds ds]) := by
          lex_sz
        split at h
        next st1 env1 heq =>
          have p := IHd st env lds _ _ l1 (Aux.unfix (IHd st env lds _ _ l1 rfl).1 heq)
          have c1 := p.1
          have q := IHd st1 _ ds _ _ (by lex_sz) h
          exact Aux.Mono_trans p q
        next st1 err heq =>
          have p := IHd st env lds _ _ l1 (Aux.unfix (IHd st env lds _ _ l1 rfl).1 heq)
          simp only [Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact p
      | Denv n =>
        rw [evaluate_decs] at h
        split at h
        all_goals
          simp only [Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
        · exact Aux.Mono_refl _
        · exact Aux.Mono_upd (Aux.Mono_refl _) rfl rfl rfl rfl rfl
      | Dopen l path =>
        rw [evaluate_decs] at h
        split at h
        all_goals
          simp only [Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact Aux.Mono_refl _
    · rw [evaluate_decs] at h
      have l1 : Prod.Lex (· < ·) (· < ·) (st.clock, sizeOf [d1]) (st.clock, sizeOf (d1 :: d2 :: ds)) :=
        Aux.lex_le (Nat.le_refl _) (by have := _root_.Aux.list_sizeOf_pos ds; simp; omega)
      split at h
      next st1 env1 heq =>
        have p := IHd st env [d1] _ _ l1 (Aux.unfix (IHd st env [d1] _ _ l1 rfl).1 heq)
        have c1 := p.1
        split at h
        rename_i st2 r2 heq2
        have q := IHd st1 _ (d2 :: ds) _ _ (by lex_sz) heq2
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact Aux.Mono_trans p q
      next st1 err heq =>
        have p := IHd st env [d1] _ _ l1 (Aux.unfix (IHd st env [d1] _ _ l1 rfl).1 heq)
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact p
termination_by (c, n)
decreasing_by all_goals (simp_wf; assumption)

theorem Aux.eval_mono {φ : Type} {st : state φ} {env : sem_env v} {es : List exp} {s : state φ}
    {r : result (List v) v} (h : evaluate st env es = (s, r)) : Aux.PE st es s r :=
  (Aux.eval_props st.clock (sizeOf es)).1 st env es s r rfl rfl h

theorem Aux.eval_match_mono {φ : Type} {st : state φ} {env : sem_env v} {x : v} {pes : List (pat × exp)}
    {errv : v} {s : state φ} {r : result (List v) v} (h : evaluate_match st env x pes errv = (s, r)) :
    Aux.PM st s r :=
  (Aux.eval_props st.clock (sizeOf pes)).2.1 st env x pes errv s r rfl rfl h

theorem Aux.eval_decs_mono {φ : Type} {st : state φ} {env : sem_env v} {ds : List dec} {s : state φ}
    {r : result (sem_env v) v} (h : evaluate_decs st env ds = (s, r)) : Aux.Mono st s :=
  (Aux.eval_props st.clock (sizeOf ds)).2.2 st env ds s r rfl rfl h

theorem Aux.fix_eval {φ : Type} (st : state φ) (env : sem_env v) (es : List exp) :
    fix_clock st (evaluate st env es) = evaluate st env es := by
  have hc := (Aux.eval_mono (st := st) (env := env) (es := es) rfl).1.1
  generalize evaluate st env es = p at hc ⊢
  obtain ⟨p1, p2⟩ := p
  simp only [fix_clock, Prod.mk.injEq, and_true]
  dsimp only at hc
  rw [if_pos hc]

theorem Aux.eval_cons_cons {φ : Type} (st : state φ) (env : sem_env v) (e1 e2 : exp) (es : List exp) :
    evaluate st env (e1 :: e2 :: es) =
      (match evaluate st env [e1] with
       | (st', Rval v1) =>
         (match evaluate st' env (e2 :: es) with
          | (st'', Rval vs) => (st'', Rval (HD v1 :: vs))
          | (st'', Rerr v8) => (st'', Rerr v8))
       | (st', Rerr v10) => (st', Rerr v10)) := by
  have hf := Aux.fix_eval st env [e1]
  rw [evaluate]
  split
  next st' v1 heq => rw [hf] at heq; rw [heq]; rfl
  next st' e heq => rw [hf] at heq; rw [heq]

theorem Aux.fix_eval_decs {φ : Type} (st : state φ) (env : sem_env v) (ds : List dec) :
    fix_clock st (evaluate_decs st env ds) = evaluate_decs st env ds := by
  have hc := (Aux.eval_decs_mono (st := st) (env := env) (ds := ds) rfl).1
  generalize evaluate_decs st env ds = p at hc ⊢
  obtain ⟨p1, p2⟩ := p
  simp only [fix_clock, Prod.mk.injEq, and_true]
  dsimp only at hc
  rw [if_pos hc]

theorem Aux.eval_decs_cons_cons {φ : Type} (st : state φ) (env : sem_env v) (d1 d2 : dec) (ds : List dec) :
    evaluate_decs st env (d1 :: d2 :: ds) =
      (match evaluate_decs st env [d1] with
       | (st1, Rval env1) =>
         (match evaluate_decs st1 (extend_dec_env env1 env) (d2 :: ds) with
          | (st2, r) => (st2, combine_dec_result env1 r))
       | (st1, Rerr v7) => (st1, Rerr v7)) := by
  have hf := Aux.fix_eval_decs st env [d1]
  rw [evaluate_decs]
  split
  next st1 env1 heq => rw [hf] at heq; rw [heq]
  next st1 e heq => rw [hf] at heq; rw [heq]

end evaluateProps

end
