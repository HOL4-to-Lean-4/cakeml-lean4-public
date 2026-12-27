import CakeML.Aux.M17PartR.Recode
noncomputable section
namespace Aux.M17PartR
open Classical HOL dataSem
open semanticPrimitives (Rval Rerr result Rabort Rraise)
open backendProps (option_le)
set_option maxHeartbeats 500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {α β γ : Type}
theorem space_recode (op : closLang.op) (vs : List v) (s : state α γ) (t : state β γ) :
    space_consumed (recode s t) op vs = space_consumed s op vs := by
  delta space_consumed dataSem.space_consumed.match_1
  rfl
theorem space_step (op : closLang.op) (vs : List v) (s : state α γ) (t : state β γ) :
    do_space op vs (recode s t) = Option.map (fun x => recode x t) (do_space op vs s) := by
  unfold do_space consume_space
  rw [space_recode]
  have hh : size_of_heap_args vs (recode s t) = size_of_heap_args vs s := rfl
  rw [hh]
  dsimp only [recode]
  (repeat' split) <;> rfl

theorem app_recode (op : closLang.op) (vs : List v) (s : state α γ) (t : state β γ)
    (h : op ≠ closLang.Install) :
    do_app op vs (recode s t) = recodeResult t (do_app op vs s) := by
  unfold do_app
  rw [if_neg h, if_neg h, space_step]
  split
  · rfl
  cases hs : do_space op vs s with
  | none => rfl
  | some u => exact aux_recode op vs (do_stack op vs (do_lim_safe u op vs)) t

theorem app_not_install {op : closLang.op} {vs : List v} {s u : state α γ} {x : v}
    (h : do_app op vs s = Rval (x,u)) (hs : u.safe_for_space) : op ≠ closLang.Install := by
  rintro rfl
  unfold do_app at h
  rw [if_pos rfl] at h
  unfold do_install at h
  dsimp only at h
  (repeat' split at h) <;> cases h <;> exact hs

end Aux.M17PartR
