import CakeML.Aux.M17PartQ.Simulation
noncomputable section
namespace Aux.M17PartQ
open Classical HOL dataSem
open semanticPrimitives (Rval Rerr result Rabort Rraise Rtimeout_error)
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {α β : Type}

theorem sim_call (ret : Option (List Nat × spt _root_.Unit)) (dest : Option Nat) (args : List Nat) (handler : Option (Nat × dataLang.prog))
    (s : state α β) (k : Nat) (ih : Smaller (.Call ret dest args handler) s k) :
    Sim k (evaluate (.Call ret dest args handler,s)) (evaluate (.Call ret dest args handler,more k s)) := by
  have g := eval_events (.Call ret dest args handler) (more k s)
  have hl : (more k s).locals = s.locals := rfl
  have hc : (more k s).code = s.code := rfl
  have hf : (more k s).stack_frame_sizes = s.stack_frame_sizes := rfl
  have pos (h : s.clock ≠ 0) : (more k s).clock ≠ 0 :=
    Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero h) (Nat.le_add_right _ _))
  rw [evaluate] at g
  rw [evaluate,evaluate]
  simp only [hl,hc,hf] at g ⊢
  split
  · exact Sim.same
  split
  · exact Sim.same
  next xs p sz _ =>
    split
    · split
      case isFalse => exact Sim.same
      split
      · simp only [flush_state, if_true]
        simp only [*, if_true, flush_state] at g
        apply Sim.limit
        exact g
      next h =>
        rw [if_neg (pos h), more_dec k h, more_call]
        have lt : (call_env xs sz (dec_clock s)).clock < s.clock := by
          simp only [call_env,dec_clock]
          omega
        rcases sim_cases (ih p _ (.inl lt)) with ⟨r,u,a,b⟩ | ⟨u,r,t,a,b,e⟩
        · rw [a,b]; cases r <;> exact Sim.same
        · rw [a,b]; cases r <;> exact Sim.limit e
    · split
      · exact Sim.same
      split
      · exact Sim.same
      next env _ =>
        split
        · simp only [*, if_false] at g
          have eq : (call_env xs sz (push_env env (IS_SOME handler) (dec_clock s))).ffi = s.ffi := by
            unfold push_env
            split <;> rfl
          apply Sim.limit
          apply Events.trans _ g
          exact same_ffi eq.symm
        next h =>
          rw [if_neg (pos h), evaluateAux_fix_clock, evaluateAux_fix_clock, more_dec k h, more_push, more_call]
          have lt : (call_env xs sz (push_env env (IS_SOME handler) (dec_clock s))).clock < s.clock := by
            simp only [call_env,evaluateAux_push_env_clock,dec_clock]
            omega
          rcases sim_cases (ih p _ (.inl lt)) with ⟨r,u,a,b⟩ | ⟨u,r,t,a,b,e⟩
          · rw [a,b]
            cases r with
            | none => exact Sim.same
            | some r =>
              cases r with
              | Rval vs =>
                dsimp only
                split
                · rw [more_pop]
                  cases pop_env u <;> exact Sim.same
                · exact Sim.same
              | Rerr err =>
                cases err with
                | Rabort => exact Sim.same
                | Rraise x =>
                  dsimp only
                  split
                  · exact Sim.same
                  next n q =>
                    have le := evaluateAux_clock p (call_env xs sz (push_env env (IS_SOME (some (n,q))) (dec_clock s)))
                    rw [a] at le
                    exact ih q (set_var n x u) (.inl (Nat.lt_of_le_of_lt le lt))
          · rw [a,b]
            rcases r with _ | (vs | (x | z)) <;> dsimp only [Timed] <;> (repeat' split)
            all_goals first
              | exact Sim.limit e
              | have ep := pop_events (by assumption)
                exact Sim.limit (e.trans ep)
              | apply Sim.limit
                rename_i n q
                exact e.trans (eval_events q (set_var n x t))

end Aux.M17PartQ
