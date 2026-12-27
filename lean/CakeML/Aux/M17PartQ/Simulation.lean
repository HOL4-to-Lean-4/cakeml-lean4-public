import CakeML.Aux.M17PartQ.SimSteps
noncomputable section
namespace Aux.M17PartQ
open Classical HOL dataSem
open semanticPrimitives (Rval Rerr result Rabort Rraise Rtimeout_error)
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {α β : Type}

open Aux.M17PartR (eval_ind)

def Smaller (p : dataLang.prog) (s : state α β) (k : Nat) :=
  ∀ q (t : state α β), (t.clock < s.clock ∨ t.clock ≤ s.clock ∧ sizeOf q < sizeOf p) →
    Sim k (evaluate (q,t)) (evaluate (q,more k t))

theorem sim_seq (c d : dataLang.prog) (s : state α β) (k : Nat)
    (ih : Smaller (.Seq c d) s k) :
    Sim k (evaluate (.Seq c d,s)) (evaluate (.Seq c d,more k s)) := by
  rw [evaluate, evaluate]
  simp only [evaluateAux_fix_clock]
  rcases sim_cases (ih c s (.inr ⟨Nat.le_refl _,by simp [dataLang.prog.Seq.sizeOf_spec]; omega⟩))
    with ⟨r,u,a,b⟩ | ⟨u,r,t,a,b,g⟩
  · rw [a,b]
    split
    · have h := evaluateAux_clock c s
      rw [a] at h
      exact ih d u (.inr ⟨h,by simp [dataLang.prog.Seq.sizeOf_spec]; omega⟩)
    · exact Sim.same
  · rw [a,b]
    simp only [Timed, reduceCtorEq, if_false]
    split
    · exact Sim.limit (g.trans (eval_events _ _))
    · exact Sim.limit g

theorem sim_assign (dest : Nat) (op : closLang.op) (args : List Nat)
    (ns : Option (spt _root_.Unit)) (s : state α β) (k : Nat) :
    Sim k (evaluate (.Assign dest op args ns,s)) (evaluate (.Assign dest op args ns,more k s)) := by
  rw [evaluate, evaluate]
  have loc : (more k s).locals = s.locals := rfl
  rw [loc, more_cut]
  split
  · exact Sim.same
  split
  · exact Sim.same
  next vs _ =>
    cases cut_state_opt ns s with
    | none => exact Sim.same
    | some t =>
      dsimp only [Option.map]
      rw [more_app]
      cases do_app op vs t with
      | Rval r => exact Sim.same
      | Rerr e =>
        simp only [flush_state, if_true]
        exact Sim.same

theorem sim_tick (s : state α β) (k : Nat) :
    Sim k (evaluate (.Tick,s)) (evaluate (.Tick,more k s)) := by
  rw [evaluate]
  split
  · simp only [flush_state, if_true]
    exact Sim.limit (eval_events .Tick (more k s))
  next h =>
    rw [evaluate, if_neg (show (more k s).clock ≠ 0 from Nat.ne_of_gt
      (Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero h) (Nat.le_add_right _ _))), more_dec k h]
    exact Sim.same

theorem sim_raise (n : Nat) (s : state α β) (k : Nat) :
    Sim k (evaluate (.Raise n,s)) (evaluate (.Raise n,more k s)) := by
  rw [evaluate,evaluate,more_jump]
  have loc : (more k s).locals = s.locals := rfl
  rw [loc]
  split
  · exact Sim.same
  cases jump_exc s <;> exact Sim.same

end Aux.M17PartQ
