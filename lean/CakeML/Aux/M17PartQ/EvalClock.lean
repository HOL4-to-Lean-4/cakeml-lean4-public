import CakeML.Aux.M17PartQ.Calls
import CakeML.Aux.M17PartQ.Force
noncomputable section
namespace Aux.M17PartQ
open Classical HOL dataSem
open semanticPrimitives (Rval Rerr result Rabort Rraise Rtimeout_error)
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {α β : Type}

theorem eval_sim (p : dataLang.prog) (s : state α β) (k : Nat) :
    Sim k (evaluate (p,s)) (evaluate (p,more k s)) := by
  induction p, s using Aux.M17PartR.eval_ind with
  | step p s ih =>
    have hl : (more k s).locals = s.locals := rfl
    cases p with
    | Seq => exact sim_seq _ _ _ _ ih
    | Call => exact sim_call _ _ _ _ _ _ ih
    | Force => exact sim_force _ _ _ _ _ ih
    | Raise => exact sim_raise _ _ _
    | Tick => exact sim_tick _ _
    | Assign => exact sim_assign _ _ _ _ _ _
    | Skip => rw [evaluate,evaluate]; exact Sim.same
    | Move => rw [evaluate,evaluate,hl]; split <;> exact Sim.same
    | MakeSpace => rw [evaluate,evaluate,hl]; split <;> exact Sim.same
    | Return =>
      rw [evaluate,evaluate,hl]
      simp only [flush_state, if_false]
      split <;> exact Sim.same
    | If =>
      rw [evaluate,evaluate,hl]
      (repeat' split) <;> first | exact Sim.same |
        exact ih _ _ (.inr ⟨Nat.le_refl _,by simp [dataLang.prog.If.sizeOf_spec]; omega⟩)

end Aux.M17PartQ
