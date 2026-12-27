import CakeML.Aux.M17PartQ.Events
noncomputable section
namespace Aux.M17PartQ
open Classical HOL dataSem
open semanticPrimitives (Rval Rerr result Rabort Rraise Rtimeout_error)
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {α β : Type}

open Aux.M17PartR (eval_ind)

theorem pop_events {s t : state α β} (h : pop_env s = some t) : Events s t := by
  unfold pop_env at h
  (repeat' split at h) <;> cases h <;> exact same_ffi rfl

theorem jump_events {s t : state α β} (h : jump_exc s = some t) : Events s t := by
  unfold jump_exc at h
  (repeat' split at h) <;> cases h <;> exact same_ffi rfl

theorem cut_events {s t : state α β} {names : Option (spt _root_.Unit)}
    (h : cut_state_opt names s = some t) : Events s t := by
  unfold cut_state_opt cut_state at h
  (repeat' split at h) <;> cases h <;> exact same_ffi rfl

theorem enter_events (args : List v) (sz : Option Nat) (env : spt v) (b : Prop) (s : state α β) :
    Events s (call_env args sz (push_env env b (dec_clock s))) := by
  unfold push_env
  split <;> exact same_ffi rfl

theorem clear_events {s t : state α β} (h : Events s t) :
    Events s { t with locals := LN, stack := [] } := h

theorem after_events {p q : dataLang.prog} {s t u : state α β} {r}
    (ih : ∀ q (t : state α β), (t.clock < s.clock ∨ t.clock ≤ s.clock ∧ sizeOf q < sizeOf p) →
      Events t (evaluate (q,t)).2)
    (h : evaluate (q,t) = (r,u)) (l : t.clock < s.clock) (g : Events s t) :
    Events s u ∧ u.clock < s.clock := by
  have a := ih q t (.inl l)
  have b := evaluateAux_clock q t
  rw [h] at a b
  exact ⟨g.trans a, Nat.lt_of_le_of_lt b l⟩

theorem eval_events (p : dataLang.prog) (s : state α β) :
    Events s (evaluate (p,s)).2 := by
  induction p, s using eval_ind with
  | step p s ih =>
    cases p <;> rw [evaluate] <;> (try simp only [evaluateAux_fix_clock]) <;> (repeat' split)
    all_goals try simp only [flush_state, if_true, if_false]
    all_goals try exact same_ffi rfl
    all_goals try exact jump_events (by assumption)
    all_goals try
      apply ih
      right
      simp [dataLang.prog.If.sizeOf_spec] <;> omega
    all_goals try
      have c := cut_events (by assumption)
      first
      | exact c.trans ((app_events _ _ _ _ (by assumption)).trans (same_ffi rfl))
      | exact c.trans (same_ffi rfl)
    all_goals try
      refine Events.trans ?_ (ih _ _ (.inr ⟨evaluateAux_clock _ _, by simp [dataLang.prog.Seq.sizeOf_spec]; omega⟩))
      exact ih _ _ (.inr ⟨Nat.le_refl _, by simp [dataLang.prog.Seq.sizeOf_spec]; omega⟩)
    all_goals try exact clear_events (enter_events _ _ _ _ _)
    all_goals try simp only [evaluateAux_fix_clock] at *
    all_goals
      obtain ⟨g, hlt⟩ := after_events ih (by assumption) (by
        simp only [call_env, evaluateAux_push_env_clock, dec_clock]
        omega) (by first | apply enter_events | exact same_ffi rfl)
      first
      | exact g
      | have gp := pop_events (by assumption)
        apply g.trans
        apply gp.trans
        exact same_ffi rfl
      | apply g.trans
        refine Events.trans ?_ (ih _ _ ?_)
        · exact same_ffi rfl
        · exact .inl hlt

end Aux.M17PartQ
