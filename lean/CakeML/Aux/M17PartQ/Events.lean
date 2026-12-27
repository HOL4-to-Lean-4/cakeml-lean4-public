import CakeML.Aux.M17PartR.Growth
noncomputable section
namespace Aux.M17PartQ
open Classical HOL dataSem
open semanticPrimitives (Rval Rerr result Rabort Rraise Rtimeout_error)
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {α β : Type}

def Events (s t : state α β) := isPREFIX s.ffi.io_events t.ffi.io_events

theorem prefix_append (xs ys : List α) : isPREFIX xs (xs ++ ys) := by
  induction xs <;> simp_all [isPREFIX]

theorem prefix_self (xs : List α) : isPREFIX xs xs := by
  simpa using prefix_append xs []

theorem prefix_trans {xs ys zs : List α} (h : isPREFIX xs ys) (g : isPREFIX ys zs) :
    isPREFIX xs zs := by
  induction xs generalizing ys zs with
  | nil => trivial
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      cases zs with
      | nil => contradiction
      | cons z zs => exact ⟨h.1.trans g.1, ih h.2 g.2⟩

theorem Events.trans {s t u : state α β} (h : Events s t) (g : Events t u) :
    Events s u := prefix_trans h g

theorem same_ffi {s t : state α β} (h : t.ffi = s.ffi) : Events s t := by
  unfold Events
  rw [h]
  exact prefix_self _

theorem ffi_step {s t : ffi.ffi_state α} {n c b w}
    (h : ffi.call_FFI s n c b = ffi.ffi_result.FFI_return t w) :
    isPREFIX s.io_events t.io_events := by
  unfold ffi.call_FFI at h
  (repeat' split at h) <;> cases h
  · exact prefix_append _ _
  · exact prefix_self _

theorem aux_events (op : closLang.op) (vs : List v) (s : state α β) :
    ∀ r, do_app_aux op vs s = Rval r → Events s r.2 := by
  unfold do_app_aux with_fresh_ts
  repeat' split
  all_goals intro r h; cases h
  all_goals first | exact same_ffi rfl | exact ffi_step (by assumption)

theorem app_events (op : closLang.op) (vs : List v) (s : state α β) :
    ∀ r, do_app op vs s = Rval r → Events s r.2 := by
  unfold do_app
  split
  · unfold do_install
    dsimp only
    (repeat' split) <;> intro r h <;> cases h
    exact same_ffi rfl
  split
  · intro r h; cases h
  split
  · intro r h; cases h
  next u hu =>
    intro r h
    have step : Events s u := by
      unfold do_space consume_space at hu
      (repeat' split at hu) <;> cases hu <;> exact same_ffi rfl
    have stk : Events u (do_stack op vs (do_lim_safe u op vs)) := same_ffi rfl
    exact step.trans (stk.trans (aux_events _ _ _ _ h))

end Aux.M17PartQ
