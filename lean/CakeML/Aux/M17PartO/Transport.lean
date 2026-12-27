import CakeML.Compiler.Backend.Semantics.DataSem

noncomputable section
open Classical HOL dataSem
open semanticPrimitives (Rval Rerr)
namespace Aux.M17PartO

set_option maxHeartbeats 12000000
set_option maxRecDepth 10000

theorem aux_success {α β : Type} (op : closLang.op) (vs : List v)
    (s : state α β) (q : v) (s' : state α β)
    (lss smx : Option Nat) (stk : List stack) (stfrm : spt Nat)
    (lim : limits) (safe : Prop) (peak : Nat)
    (h : do_app_aux op vs s = Rval (q, s')) :
    ∃ safe', do_app_aux op vs
      {s with
        locals_size := lss, stack_max := smx, stack := stk,
        stack_frame_sizes := stfrm, limits := lim, safe_for_space := safe,
        peak_heap_length := peak} =
      Rval (q, {s' with
        locals_size := lss, stack_max := smx, stack := stk,
        stack_frame_sizes := stfrm, limits := lim, safe_for_space := safe',
        peak_heap_length := peak}) := by
  unfold do_app_aux with_fresh_ts check_lim at h ⊢
  dsimp only at h ⊢
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (cases h; exact ⟨_, rfl⟩)
    | (cases h; simp_all only [ite_true, ite_false]; exact ⟨_, rfl⟩)

theorem aux_frame {α β : Type} (op : closLang.op) (vs : List v)
    (s : state α β) (q : v) (s' : state α β)
    (h : do_app_aux op vs s = Rval (q, s')) :
    s'.locals_size = s.locals_size ∧ s'.stack_max = s.stack_max ∧
    s'.stack = s.stack ∧ s'.stack_frame_sizes = s.stack_frame_sizes ∧
    s'.limits = s.limits ∧ s'.peak_heap_length = s.peak_heap_length := by
  unfold do_app_aux with_fresh_ts check_lim at h
  dsimp only at h
  repeat' split at h
  all_goals cases h <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem aux_error {α β : Type} (op : closLang.op) (vs : List v)
    (s : state α β) (e : semanticPrimitives.error_result v)
    (lss smx : Option Nat) (stk : List stack) (stfrm : spt Nat)
    (lim : limits) (safe : Prop) (peak : Nat)
    (h : do_app_aux op vs s = Rerr e) :
    do_app_aux op vs
      {s with
        locals_size := lss, stack_max := smx, stack := stk,
        stack_frame_sizes := stfrm, limits := lim, safe_for_space := safe,
        peak_heap_length := peak} = Rerr e := by
  unfold do_app_aux with_fresh_ts check_lim at h ⊢
  dsimp only at h ⊢
  repeat' split at h
  all_goals first
    | (cases h <;> rfl)
    | (cases h <;> simp_all only [ite_true, ite_false])

def edit {α β : Type} (s : state α β) (lss smx : Option Nat)
    (stk : List stack) (stfrm : spt Nat) (lim : limits) (safe : Prop) (peak : Nat) :
    state α β :=
  {s with
    locals_size := lss, stack_max := smx, stack := stk,
    stack_frame_sizes := stfrm, limits := lim, safe_for_space := safe,
    peak_heap_length := peak}

end Aux.M17PartO
