import CakeML.Aux.M17PartQ.Clock
import CakeML.Aux.M17PartQ.EvalEvents
noncomputable section
namespace Aux.M17PartQ
open Classical HOL dataSem
open semanticPrimitives (Rval Rerr result Rabort Rraise Rtimeout_error)
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {α β : Type}

abbrev Answer := Option (result (List v) v)
abbrev Timed : Answer := some (Rerr (Rabort Rtimeout_error))

def more (k : Nat) (s : state α β) := {s with clock := s.clock + k}

theorem more_dec {s : state α β} (k : Nat) (h : s.clock ≠ 0) :
    dec_clock (more k s) = more k (dec_clock s) := by
  simp only [more, dec_clock]
  congr 1
  omega

theorem more_push (env : spt v) (b : Prop) (k : Nat) (s : state α β) :
    push_env env b (more k s) = more k (push_env env b s) := by
  unfold push_env
  split <;> rfl

theorem more_call (vs : List v) (sz : Option Nat) (k : Nat) (s : state α β) :
    call_env vs sz (more k s) = more k (call_env vs sz s) := rfl

theorem more_pop (k : Nat) (s : state α β) :
    pop_env (more k s) = Option.map (more k) (pop_env s) := by
  unfold pop_env
  dsimp only [more]
  (repeat' split) <;> rfl

theorem more_jump (k : Nat) (s : state α β) :
    jump_exc (more k s) = Option.map (more k) (jump_exc s) := by
  unfold jump_exc
  dsimp only [more]
  (repeat' split) <;> rfl

theorem more_cut (ns : Option (spt _root_.Unit)) (k : Nat) (s : state α β) :
    cut_state_opt ns (more k s) = Option.map (more k) (cut_state_opt ns s) := by
  unfold cut_state_opt cut_state
  dsimp only [more]
  (repeat' split) <;> rfl

theorem more_app (op : closLang.op) (vs : List v) (k : Nat) (s : state α β) :
    do_app op vs (more k s) =
      match do_app op vs s with
      | Rval (x,u) => Rval (x,more k u)
      | Rerr e => Rerr e := by
  unfold more
  rw [app_clock]
  cases h : do_app op vs s with
  | Rerr e => rfl
  | Rval r =>
    have hc := evaluateAux_do_app_clock _ _ _ _ h
    rcases r with ⟨x,u⟩
    dsimp only at hc ⊢
    rw [hc]
    rfl

inductive Sim (k : Nat) : Answer × state α β → Answer × state α β → Prop
  | same {r s} : Sim k (r,s) (r,more k s)
  | limit {s t r} : Events s t → Sim k (Timed,s) (r,t)

theorem Sim.events {k} {a b : Answer × state α β} (h : Sim k a b) : Events a.2 b.2 := by
  cases h with
  | same => exact same_ffi rfl
  | limit h => exact h

theorem Sim.finish {k} {a b : Answer × state α β} (h : Sim k a b)
    (hn : a.1 ≠ Timed) : b = (a.1, more k a.2) := by
  cases h with
  | same => rfl
  | limit => exact False.elim (hn rfl)

theorem sim_cases {k} {a b : Answer × state α β} (h : Sim k a b) :
    (∃ r u, a = (r,u) ∧ b = (r,more k u)) ∨
    (∃ u r t, a = (Timed,u) ∧ b = (r,t) ∧ Events u t) := by
  cases h with
  | same => exact .inl ⟨_,_,rfl,rfl⟩
  | limit e => exact .inr ⟨_,_,_,rfl,rfl,e⟩

end Aux.M17PartQ
