import CakeML.Aux.M17PartR.Basic
noncomputable section
namespace Aux.M17PartR
open Classical HOL dataSem
open semanticPrimitives (Rval Rerr result Rabort Rraise)
open backendProps (option_le)
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {α β γ : Type}

theorem app_growth (op : closLang.op) (vs : List v) (s : state α β) :
    ∀ r, do_app op vs s = Rval r → Growth s r.2 ∧ r.2.stack = s.stack := by
  unfold do_app
  split
  · unfold do_install
    dsimp only
    (repeat' split) <;> intro r h <;> cases h
    exact ⟨⟨rfl, by cases s.stack_max <;> trivial, False.elim, False.elim⟩, rfl⟩
  split
  · intro r h; cases h
  split
  · intro r h; cases h
  next u hu =>
    intro r h
    obtain ⟨l, m, st, sf⟩ := aux_fields _ _ _ _ h
    have step : Growth s u ∧ u.stack = s.stack := by
      unfold do_space consume_space at hu
      (repeat' split at hu) <;> cases hu
      all_goals refine ⟨unchanged rfl rfl ?_, rfl⟩
      all_goals first | exact id | exact fun h => h.1 | split <;> first | exact id | exact fun h => h.1
    have stk : Growth u (do_stack op vs (do_lim_safe u op vs)) :=
      ⟨rfl, opt_max _ _, fun h => h.1.2, fun h k => opt_bound k (bound_of_test _ _ h.2)⟩
    exact ⟨step.1.trans (stk.trans (unchanged l m sf)), st.trans step.2⟩

theorem push_growth (e : spt v) (b : Prop) (s : state α β) :
    Growth s (push_env e b s) := by
  unfold push_env
  split <;> exact ⟨rfl, opt_max _ _, fun h => h.1, fun h _ => bound_of_test _ _ h.2⟩

theorem call_growth (args : List v) (sz : Option Nat) (s : state α β) :
    Growth s (call_env args sz s) :=
  ⟨rfl, opt_max _ _, fun h => h.1, fun h _ => bound_of_test _ _ h.2⟩

theorem pop_growth {s t : state α β} (h : pop_env s = some t) : Growth s t := by
  unfold pop_env at h
  (repeat' split at h) <;> cases h <;> exact unchanged rfl rfl id

theorem jump_growth {s t : state α β} (h : jump_exc s = some t) : Growth s t := by
  unfold jump_exc at h
  (repeat' split at h) <;> cases h <;> exact unchanged rfl rfl id

theorem cut_growth {s t : state α β} {names : Option (spt _root_.Unit)}
    (h : cut_state_opt names s = some t) : Growth s t := by
  unfold cut_state_opt cut_state at h
  (repeat' split at h) <;> cases h <;> exact unchanged rfl rfl id


theorem eval_ind (P : dataLang.prog → state α β → Prop)
    (step : ∀ p s, (∀ q t, (t.clock < s.clock ∨ t.clock ≤ s.clock ∧ sizeOf q < sizeOf p) →
        P q t) → P p s) (p : dataLang.prog) (s : state α β) : P p s := by
  apply step p s
  intro q t h
  exact eval_ind P step q t
termination_by (s.clock, sizeOf p)
decreasing_by
  rcases h with h | ⟨h, j⟩
  · exact Prod.Lex.left _ _ h
  rcases Nat.lt_or_eq_of_le h with h | h
  · exact Prod.Lex.left _ _ h
  rw [h]
  exact Prod.Lex.right _ j

theorem enter_growth (args : List v) (sz : Option Nat) (env : spt v) (b : Prop) (s : state α β) :
    Growth s (call_env args sz (push_env env b (dec_clock s))) :=
  (unchanged (s := s) (t := dec_clock s) rfl rfl id).trans ((push_growth _ _ _).trans (call_growth _ _ _))

theorem tail_growth (args : List v) (sz : Option Nat) (s : state α β) :
    Growth s (call_env args sz (dec_clock s)) :=
  (unchanged (s := s) (t := dec_clock s) rfl rfl id).trans (call_growth _ _ _)

theorem clear_growth {s t : state α β} (h : Growth s t) :
    Growth s { t with locals := LN, stack := [] } := h.trans (unchanged rfl rfl id)

theorem after_eval {p q : dataLang.prog} {s t u : state α β} {r}
    (ih : ∀ q (t : state α β), (t.clock < s.clock ∨ t.clock ≤ s.clock ∧ sizeOf q < sizeOf p) →
      Growth t (evaluate (q,t)).2)
    (h : evaluate (q,t) = (r,u)) (l : t.clock < s.clock) (g : Growth s t) :
    Growth s u ∧ u.clock < s.clock := by
  have a := ih q t (.inl l)
  have b := evaluateAux_clock q t
  rw [h] at a b
  exact ⟨g.trans a, Nat.lt_of_le_of_lt b l⟩

theorem eval_growth (p : dataLang.prog) (s : state α β) :
    Growth s (evaluate (p,s)).2 := by
  induction p, s using eval_ind with
  | step p s ih =>
    cases p <;> rw [evaluate] <;> (try simp only [evaluateAux_fix_clock]) <;> (repeat' split)
    all_goals try simp only [flush_state, if_true, if_false]
    all_goals try exact unchanged rfl rfl id
    all_goals try exact unchanged rfl rfl (fun h => h.1)
    all_goals try exact jump_growth (by assumption)
    all_goals try
      apply ih
      right
      simp [dataLang.prog.If.sizeOf_spec] <;> omega
    all_goals try
      have c := cut_growth (by assumption)
      first
      | exact c.trans ((app_growth _ _ _ _ (by assumption)).1.trans (unchanged rfl rfl (fun h => h.2)))
      | exact c.trans (unchanged rfl rfl (fun h => h.2))
    all_goals try
      refine Growth.trans ?_ (ih _ _ (.inr ⟨evaluateAux_clock _ _, by simp [dataLang.prog.Seq.sizeOf_spec]; omega⟩))
      exact ih _ _ (.inr ⟨Nat.le_refl _, by simp [dataLang.prog.Seq.sizeOf_spec]; omega⟩)
    all_goals try
      exact clear_growth (enter_growth _ _ _ _ _)

    all_goals try simp only [evaluateAux_fix_clock] at *
    all_goals
      obtain ⟨g, hlt⟩ := after_eval ih (by assumption) (by
        simp only [call_env, evaluateAux_push_env_clock, dec_clock]
        omega) (by first | apply enter_growth | apply tail_growth)
      first
      | exact g
      | have gp := pop_growth (by assumption)
        apply g.trans
        apply gp.trans
        exact unchanged rfl rfl id
      | apply g.trans
        refine Growth.trans ?_ (ih _ _ ?_)
        · exact unchanged rfl rfl id
        · exact .inl hlt

end Aux.M17PartR
