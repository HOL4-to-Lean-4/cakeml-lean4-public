import CakeML.Aux.M17PartR.Relation
import CakeML.Aux.M17PartR.Cost
noncomputable section
namespace Aux.M17PartR
open Classical HOL dataSem
open semanticPrimitives (Rval Rerr result Rabort Rraise)
open backendProps (option_le)
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {α β γ : Type}

variable {m : Mode γ α β} {s u : state α γ} {t : state β γ}

inductive AppRel (m : Mode γ α β) :
    result (v × state α γ) v → result (v × state β γ) v → Prop
  | err (e) : AppRel m (Rerr e) (Rerr e)
  | ok (x : v) {s : state α γ} {t : state β γ} (h : Rel m s t) :
      AppRel m (Rval (x,s)) (Rval (x,t))

theorem AppRel.aux (op : closLang.op) (vs : List v) (h : Rel m s t) :
    AppRel m (do_app_aux op vs s) (do_app_aux op vs t) := by
  cases h with
  | compiler s t =>
    rw [aux_recode]
    cases do_app_aux op vs s with
    | Rerr => exact .err _
    | Rval p => cases p; exact .ok _ (.compiler _ _)
  | limit =>
    unfold do_app_aux with_fresh_ts
    dsimp only
    repeat' split
    all_goals first | exact .err _ | exact .ok _ (.limit _ _ _ _ _)
  | sizes _ _ _ _ _ _ _ hr =>
    unfold do_app_aux with_fresh_ts
    dsimp only
    repeat' split
    all_goals first | exact .err _ | exact .ok _ (.sizes _ _ _ _ _ _ _ hr)

theorem AppRel.install (h : Rel m s t) (vs : List v) (no : ¬ need m) :
    AppRel m (do_install vs { s with stack_max := none, stack_frame_sizes := LN })
      (do_install vs { t with stack_max := none, stack_frame_sizes := LN }) := by
  cases h with
  | compiler => exact False.elim (no trivial)
  | limit =>
    unfold do_install
    dsimp only
    repeat' split
    all_goals first | exact .err _ | exact .ok _ (.limit _ _ _ _ _)
  | sizes _ _ _ _ _ _ _ hr =>
    unfold do_install
    dsimp only
    repeat' split
    all_goals first | exact .err _ | exact .ok _ (.sizes _ _ _ _ _ _ _ hr)

theorem Rel.prep (op : closLang.op) (vs : List v) (h : Rel m s t) :
    Rel m (do_stack op vs (do_lim_safe s op vs)) (do_stack op vs (do_lim_safe t op vs)) := by
  cases h with
  | compiler => exact .compiler _ _
  | limit => exact .limit _ _ _ _ _
  | sizes _ _ _ _ _ _ _ hr => exact .sizes _ _ _ _ _ _ _ hr

theorem Rel.alloc (op : closLang.op) (vs : List v) (h : Rel m s t) :
    Linked (Rel m) (do_space op vs s) (do_space op vs t) := by
  cases h with
  | compiler =>
    rw [space_step]
    cases do_space _ _ _ <;> first | exact .nil | exact .pair (.compiler _ _)
  | limit | sizes =>
    unfold do_space consume_space
    dsimp only
    (repeat' split) <;> first | exact .nil | exact .pair (.limit _ _ _ _ _) |
      exact .pair (.sizes _ _ _ _ _ _ _ (by assumption))

theorem app_related (op : closLang.op) (vs : List v) (h : Rel m s t)
    (nok : need m → op ≠ closLang.Install) :
    AppRel m (do_app op vs s) (do_app op vs t) := by
  unfold do_app
  split
  · next e => exact .install h vs (fun a => nok a e)
  split
  · exact .err _
  generalize hs : do_space op vs s = x
  generalize ht : do_space op vs t = y
  have r := h.alloc op vs
  rw [hs,ht] at r
  cases r with
  | nil => exact .err _
  | pair r => exact .aux _ _ (r.prep op vs)

end Aux.M17PartR
