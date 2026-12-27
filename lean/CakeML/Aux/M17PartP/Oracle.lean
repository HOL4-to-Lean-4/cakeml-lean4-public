import CakeML.Aux.M17PartP.Space

namespace Aux.M17PartP
open HOL dataSem
open semanticPrimitives (Rerr Rval Rabort Rtype_error)
open semanticPrimitivesProps (map_result)
open closLang (BlockOp PtrEqual Install)
open Classical

variable {α β : Type}

set_option maxHeartbeats 8000000 in
theorem app_aux (op : closLang.op) (vs : List v) (z : Nat) (f : Nat → Nat → Prop) (s : state α β)
    (hp : op ≠ BlockOp PtrEqual) :
    do_app_aux op vs { s with clock := z, ptr_eq_oracle := f } =
      map_result (fun (x, y) => (x, { y with clock := z, ptr_eq_oracle := f })) I (do_app_aux op vs s) := by
  unfold do_app_aux with_fresh_ts
  dsimp only
  repeat' first | contradiction | split
  all_goals rfl

theorem space_update (op : closLang.op) (vs : List v) (z : Nat) (f : Nat → Nat → Prop) (s : state α β) :
    do_space op vs { s with clock := z, ptr_eq_oracle := f } =
      (do_space op vs s).map (fun t => { t with clock := z, ptr_eq_oracle := f }) := by
  unfold do_space consume_space
  rw [space]
  dsimp only
  split
  · rfl
  · split
    · rfl
    · split <;> rfl

theorem app (op : closLang.op) (vs : List v) (z : Nat) (f : Nat → Nat → Prop) (s : state α β)
    (hp : op ≠ BlockOp PtrEqual) (hi : op ≠ Install) :
    do_app op vs { s with clock := z, ptr_eq_oracle := f } =
      map_result (fun (x, y) => (x, { y with clock := z, ptr_eq_oracle := f })) I (do_app op vs s) := by
  unfold do_app
  rw [if_neg hi, if_neg hi, space_update]
  split
  · rfl
  · cases do_space op vs s with
    | none => rfl
    | some u => exact app_aux op vs z f (do_stack op vs (do_lim_safe u op vs)) hp

end Aux.M17PartP
