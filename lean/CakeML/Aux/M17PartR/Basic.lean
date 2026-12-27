import CakeML.Compiler.Backend.Semantics.DataSem
namespace Aux.M17PartR
open HOL dataSem
open backendProps (option_le)
open semanticPrimitives (Rval Rerr)
theorem bound_of_test (n : Nat) (m : Option Nat) :
    misc.the False (OPTION_MAP (GT.gt n) m) → option_le m (some n) := by
  cases m with
  | none => exact False.elim
  | some x => exact Nat.le_of_lt

open Classical
set_option maxHeartbeats 4000000
set_option maxRecDepth 4000
variable {α β : Type}

theorem opt_refl (x : Option Nat) : option_le x x := by
  cases x <;> simp [option_le]

theorem opt_trans {x y z : Option Nat} (h : option_le x y) (k : option_le y z) :
    option_le x z := by
  cases x <;> cases y <;> cases z <;> simp [option_le] at * <;> omega

theorem opt_max (x y : Option Nat) : option_le x (OPTION_MAP2 MAX x y) := by
  cases x <;> cases y <;> simp [OPTION_MAP2, option_le, MAX] <;> split <;> omega

theorem opt_bound {x y : Option Nat} {n : Nat}
    (h : option_le x (some n)) (k : option_le y (some n)) :
    option_le (OPTION_MAP2 MAX x y) (some n) := by
  cases x <;> cases y <;> simp [OPTION_MAP2, option_le, MAX] at * <;> split <;> omega

def Bounded (s : state α β) := option_le s.stack_max (some s.limits.stack_limit)

structure Growth (s t : state α β) : Prop where
  lim : t.limits = s.limits
  mono : option_le s.stack_max t.stack_max
  safe : t.safe_for_space → s.safe_for_space
  bound : t.safe_for_space → Bounded s → Bounded t

theorem Growth.trans {s t u : state α β} (a : Growth s t) (b : Growth t u) : Growth s u :=
  ⟨b.lim.trans a.lim, opt_trans a.mono b.mono, fun h => a.safe (b.safe h),
    fun h k => b.bound h (a.bound (b.safe h) k)⟩

theorem unchanged {s t : state α β} (l : t.limits = s.limits)
    (m : t.stack_max = s.stack_max) (h : t.safe_for_space → s.safe_for_space) :
    Growth s t := by
  refine ⟨l, m.symm ▸ opt_refl _, h, fun _ => ?_⟩
  simp only [Bounded, m, l, imp_self]

theorem aux_fields (op : closLang.op) (vs : List v) (s : state α β) :
    ∀ r, do_app_aux op vs s = Rval r →
      r.2.limits = s.limits ∧ r.2.stack_max = s.stack_max ∧ r.2.stack = s.stack ∧
      (r.2.safe_for_space → s.safe_for_space) := by
  unfold do_app_aux with_fresh_ts
  repeat' split
  all_goals intro r h; cases h
  all_goals exact ⟨rfl, rfl, rfl, by first | exact id | exact fun h => h.2⟩

end Aux.M17PartR
