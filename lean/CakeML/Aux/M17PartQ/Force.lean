import CakeML.Aux.M17PartQ.Simulation
noncomputable section
namespace Aux.M17PartQ
open Classical HOL dataSem
open semanticPrimitives (Rval Rerr result Rabort Rraise Rtimeout_error)
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {α β : Type}

theorem sim_force (ret : Option (Nat × spt _root_.Unit)) (loc src : Nat)
    (s : state α β) (k : Nat) (ih : Smaller (.Force ret loc src) s k) :
    Sim k (evaluate (.Force ret loc src,s)) (evaluate (.Force ret loc src,more k s)) := by
  have g := eval_events (.Force ret loc src) (more k s)
  have hl : (more k s).locals = s.locals := rfl
  have hc : (more k s).code = s.code := rfl
  have hf : (more k s).stack_frame_sizes = s.stack_frame_sizes := rfl
  have hr : (more k s).refs = s.refs := rfl
  have pos (h : s.clock ≠ 0) : (more k s).clock ≠ 0 :=
    Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero h) (Nat.le_add_right _ _))
  rw [evaluate] at g
  rw [evaluate,evaluate]
  simp only [hl,hc,hf,hr] at g ⊢
  split
  · exact Sim.same
  split
  · (repeat' split) <;> (try simp only [flush_state, if_false]) <;> exact Sim.same
  case h_3 => exact Sim.same
  split
  · exact Sim.same
  next xs p sz _ =>
    split
    · split
      · simp only [*] at g
        exact Sim.limit g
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
      next env _ =>
        split
        · simp only [*] at g
          have eq : (call_env xs sz (push_env env False (dec_clock s))).ffi = s.ffi := by
            unfold push_env
            split <;> rfl
          apply Sim.limit
          apply Events.trans _ g
          exact same_ffi eq.symm
        next h =>
          rw [if_neg (pos h), evaluateAux_fix_clock, evaluateAux_fix_clock, more_dec k h, more_push, more_call]
          have lt : (call_env xs sz (push_env env False (dec_clock s))).clock < s.clock := by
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
              | Rerr err => exact Sim.same
          · rw [a,b]
            rcases r with _ | (vs | (x | z)) <;> dsimp only [Timed] <;> (repeat' split)
            all_goals first
              | exact Sim.limit e
              | have ep := pop_events (by assumption)
                exact Sim.limit (e.trans ep)

end Aux.M17PartQ
