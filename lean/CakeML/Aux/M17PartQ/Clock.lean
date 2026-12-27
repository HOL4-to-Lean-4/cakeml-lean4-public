import CakeML.Aux.M17PartR.Growth
noncomputable section
namespace Aux.M17PartQ
open Classical HOL dataSem
open semanticPrimitives (Rval Rerr result Rabort Rraise Rtimeout_error)
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {α β : Type}

def clockResult (k : Nat) : result (v × state α β) v → result (v × state α β) v
  | Rval (x,s) => Rval (x,{s with clock := k})
  | Rerr e => Rerr e

theorem aux_clock (op : closLang.op) (vs : List v) (s : state α β) (k : Nat) :
    do_app_aux op vs {s with clock := k} = clockResult k (do_app_aux op vs s) := by
  unfold do_app_aux with_fresh_ts
  dsimp only
  repeat' first | rfl | split

theorem install_clock (vs : List v) (s : state α β) (k : Nat) :
    do_install vs {s with clock := k} = clockResult k (do_install vs s) := by
  unfold do_install
  dsimp only
  repeat' first | rfl | split

theorem cost_clock (op : closLang.op) (vs : List v) (s : state α β) (k : Nat) :
    space_consumed {s with clock := k} op vs = space_consumed s op vs := by
  delta space_consumed dataSem.space_consumed.match_1
  rfl

theorem space_clock (op : closLang.op) (vs : List v) (s : state α β) (k : Nat) :
    do_space op vs {s with clock := k} =
      Option.map (fun x => {x with clock := k}) (do_space op vs s) := by
  unfold do_space consume_space
  rw [cost_clock]
  have hh : size_of_heap_args vs {s with clock := k} = size_of_heap_args vs s := rfl
  rw [hh]
  dsimp only
  (repeat' split) <;> rfl

theorem app_clock (op : closLang.op) (vs : List v) (s : state α β) (k : Nat) :
    do_app op vs {s with clock := k} = clockResult k (do_app op vs s) := by
  unfold do_app
  split
  · exact install_clock vs {s with stack_max := none, stack_frame_sizes := LN} k
  split
  · rfl
  rw [space_clock]
  cases do_space op vs s with
  | none => rfl
  | some u => exact aux_clock op vs (do_stack op vs (do_lim_safe u op vs)) k

end Aux.M17PartQ
