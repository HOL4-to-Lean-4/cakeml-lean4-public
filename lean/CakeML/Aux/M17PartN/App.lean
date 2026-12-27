import CakeML.Compiler.Backend.Semantics.DataSem

namespace Aux.M17PartN
open HOL dataSem
open semanticPrimitives (result error_result Rval Rerr Rabort Rtype_error Rffi_error)
open closLang (op FFI Install IntOp GreaterEq)
open semanticPrimitivesProps (map_result)
open dataLang (op_space_reset)
open data_space (op_space_req)
open misc (the)
open Classical

variable {α β : Type}

-- The fields that can be varied independently of the operation's value.
def patch (t : state α β) (f : Prop → Prop) (s : state α β) : state α β :=
  { s with
    locals := t.locals, locals_size := t.locals_size, stack := t.stack,
    stack_max := t.stack_max, space := t.space, peak_heap_length := t.peak_heap_length,
    safe_for_space := f s.safe_for_space }

def stable (s u : state α β) : Prop :=
  u.stack = s.stack ∧ u.handler = s.handler ∧ u.locals = s.locals ∧
  u.clock = s.clock ∧ u.compile = s.compile ∧ u.locals_size = s.locals_size ∧
  u.stack_max = s.stack_max ∧ u.space = s.space ∧ u.peak_heap_length = s.peak_heap_length

def appError (o : op) (e : error_result v) : Prop :=
  e = Rabort Rtype_error ∨ ∃ i x, o = FFI i ∧ e = Rabort (Rffi_error x)

def spec (o : op) (s t : state α β) (f : Prop → Prop)
    (r r' : result (v × state α β) v) : Prop :=
  match r with
  | Rerr e => appError o e ∧ r' = Rerr e
  | Rval (q,u) => stable s u ∧ r' = Rval (q, patch t f u)

theorem patch_check (s t : state α β) (f : Prop → Prop) (n : Nat)
    (h : f False = False ∨ n < 2 ^ s.limits.length_limit) :
    check_lim (patch t f s) n = patch t f (check_lim s n) := by
  by_cases hn : n < 2 ^ s.limits.length_limit
  · simp [check_lim, patch, hn]
  · simp [check_lim, patch, hn, h.resolve_right hn]

theorem specCheck {o : op} {s t u : state α β} {f : Prop → Prop} {n : Nat} {q : v}
    (hs : stable s u) (h : f False = False ∨ n < 2 ^ u.limits.length_limit) :
    spec o s t f (Rval (q, check_lim u n)) (Rval (q, check_lim (patch t f u) n)) := by
  rw [patch_check u t f n h]
  exact ⟨hs, rfl⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
theorem auxSpec (o : op) (vs : List v) (s t : state α β) (f : Prop → Prop)
    (hf : f False = False ∨ lim_safe s.limits o vs) :
    spec o s t f (do_app_aux o vs s) (do_app_aux o vs (patch t f s)) := by
  unfold do_app_aux with_fresh_ts
  dsimp only [patch]
  repeat' split
  all_goals first
    | exact ⟨Or.inl rfl, rfl⟩
    | exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
    | exact ⟨Or.inr ⟨_, _, rfl, rfl⟩, rfl⟩
    | skip
  all_goals
    refine specCheck ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ?_
    rcases hf with h | h
    · exact Or.inl h
    right
    try dsimp only
    rw [lim_safe] at h
    simp only [*, and_self, not_true_eq_false, false_and, if_false, if_true] at h
    first
    | exact h.1
    | exact h.2.1
    | exact Nat.lt_of_lt_of_le (show (2 : Nat) < 2 ^ 2 by decide)
        (Nat.pow_le_pow_right (by decide) h.1)
    | skip

end Aux.M17PartN
