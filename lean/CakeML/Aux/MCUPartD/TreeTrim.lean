/-
  Auxiliary (part D): the certificates of the `trim` functions of `SetProg`.
-/
import CakeML.Aux.MCUPartD.TreeBase

noncomputable section
open Classical
namespace Aux.MCUPartD
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog std_prelude
open ml_translator hiding Eq And
open Aux.M7PartE
open balanced_map (balanced_map Tree)
open balanced_map.balanced_map (Bin Tip)
open MapProg (BALANCED_MAP_TYPE)
open SetProg
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {α β γ : Type} {A : α → v → Prop} {B : β → v → Prop} {C : γ → v → Prop}

theorem c_SetProg_trim_help_greater_v {f : α → γ → ordering} {lo : γ} {t : Tree α β} :
    Ap (Arrow A (Arrow C ORDERING_TYPE) f) (Ap (C lo) (Ap (BALANCED_MAP_TYPE A B t)
      (BALANCED_MAP_TYPE A B (balanced_map.trim_help_greater f lo t)))) trim_help_greater_v := by
  unfold trim_help_greater_v
  induction t with
  | Tip =>
    refine recE rfl rfl fun _ h1 => funE fun _ h2 => funE fun _ h3 => ?_
    mcx_tip h3
    mcf []
    all_goals rfl
  | Bin n x a l r _ ih =>
    refine recE rfl rfl fun _ h1 => funE fun _ h2 => funE fun _ h3 => ?_
    mcx_bin h3
    mcf [ih]
    all_goals cases hc : f x lo <;> simp_all [balanced_map.trim_help_greater, balanced_map.trim]

theorem c_SetProg_trim_help_lesser_v {f : α → γ → ordering} {hi : γ} {t : Tree α β} :
    Ap (Arrow A (Arrow C ORDERING_TYPE) f) (Ap (C hi) (Ap (BALANCED_MAP_TYPE A B t)
      (BALANCED_MAP_TYPE A B (balanced_map.trim_help_lesser f hi t)))) trim_help_lesser_v := by
  unfold trim_help_lesser_v
  induction t with
  | Tip =>
    refine recE rfl rfl fun _ h1 => funE fun _ h2 => funE fun _ h3 => ?_
    mcx_tip h3
    mcf []
    all_goals rfl
  | Bin n x a l r ih _ =>
    refine recE rfl rfl fun _ h1 => funE fun _ h2 => funE fun _ h3 => ?_
    mcx_bin h3
    mcf [ih]
    all_goals cases hc : f x hi <;> simp_all [balanced_map.trim_help_lesser, balanced_map.trim]

theorem c_SetProg_trim_help_middle_v {f : α → γ → ordering} {lo hi : γ} {t : Tree α β} :
    Ap (Arrow A (Arrow C ORDERING_TYPE) f) (Ap (C lo) (Ap (C hi) (Ap (BALANCED_MAP_TYPE A B t)
      (BALANCED_MAP_TYPE A B (balanced_map.trim_help_middle f lo hi t))))) trim_help_middle_v := by
  unfold trim_help_middle_v
  induction t with
  | Tip =>
    refine recE rfl rfl fun _ h1 => funE fun _ h2 => funE fun _ h3 => funE fun _ h4 => ?_
    mcx_tip h4
    mcf []
    all_goals rfl
  | Bin n x a l r ihl ihr =>
    refine recE rfl rfl fun _ h1 => funE fun _ h2 => funE fun _ h3 => funE fun _ h4 => ?_
    mcx_bin h4
    mcf [ihl, ihr]
    all_goals cases hc : f x lo <;> cases hd : f x hi <;>
      simp_all [balanced_map.trim_help_middle, balanced_map.trim]

theorem trim_none {f : α → γ → ordering} (t : Tree α β) : balanced_map.trim f none none t = t := by
  cases t <;> simp [balanced_map.trim]

theorem c_SetProg_trim_v :
    Arrow (Arrow A (Arrow C ORDERING_TYPE)) (Arrow (OPTION_TYPE C) (Arrow (OPTION_TYPE C)
      (Arrow (BALANCED_MAP_TYPE A B) (BALANCED_MAP_TYPE A B)))) balanced_map.trim trim_v := by
  refine clA fun _ _ h1 => funA fun _ _ h2 => funA fun _ _ h3 => funA fun _ _ h4 => ?_
  mcf []
  all_goals first | rfl | exact (trim_none _).symm

end Aux.MCUPartD
