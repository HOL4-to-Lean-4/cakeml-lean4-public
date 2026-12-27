import CakeML.Aux.M17PartQ.Clock
noncomputable section
namespace Aux.M17PartQ
open Classical HOL dataSem
open semanticPrimitives (Rval Rerr result Rabort Rraise Rtimeout_error)
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {α β : Type}

theorem aux_oracle (op : closLang.op) (vs : List v) (s : state α β)
    (hne : op ≠ closLang.BlockOp closLang.PtrEqual) :
    ∀ r, do_app_aux op vs s = Rval r → r.2.ptr_eq_oracle = s.ptr_eq_oracle := by
  unfold do_app_aux with_fresh_ts
  repeat' split
  all_goals intro r h; cases h
  all_goals first | rfl | exfalso; apply hne; subst_vars; simp_all only [Prod.mk.injEq, ne_eq]

theorem app_oracle (op : closLang.op) (vs : List v) (s : state α β)
    (hp : op ≠ closLang.BlockOp closLang.PtrEqual) (hi : op ≠ closLang.Install) :
    ∀ r, do_app op vs s = Rval r → r.2.ptr_eq_oracle = s.ptr_eq_oracle := by
  unfold do_app
  rw [if_neg hi]
  split
  · intro r h; cases h
  split
  · intro r h; cases h
  next u hu =>
    intro r h
    have step : u.ptr_eq_oracle = s.ptr_eq_oracle := by
      unfold do_space consume_space at hu
      (repeat' split at hu) <;> cases hu <;> rfl
    exact (aux_oracle _ _ _ hp _ h).trans step

end Aux.M17PartQ
