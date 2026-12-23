/-
  Auxiliary (part D): certificates of the balanced trees of `SetProg`: deletion of the ends, glue, link.
-/
import CakeML.Aux.MCUPartD.TreeBalanceL
import CakeML.Aux.MCUPartD.TreeBalanceR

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
set_option maxHeartbeats 400000
set_option pp.deepTerms false
set_option pp.deepTerms.threshold 6
variable {α β : Type} {A : α → v → Prop} {B : β → v → Prop}

theorem c_SetProg_deletefindmax_v [Nonempty α] [Nonempty β] {t : Tree α β} (h : t ≠ Tip) :
    Ap (BALANCED_MAP_TYPE A B t) (PAIR_TYPE (PAIR_TYPE A B) (BALANCED_MAP_TYPE A B) (balanced_map.deleteFindMax t))
      deletefindmax_v := by
  unfold deletefindmax_v
  induction t with
  | Tip => exact absurd rfl h
  | Bin n x a l r _ ih =>
    refine recE rfl rfl fun _ h1 => ?_
    cases r with
    | Tip =>
      mcx_bin h1
      mcf []
      all_goals simp [balanced_map.deleteFindMax]
    | Bin m y b u w =>
      mcx_bin h1
      mcf [ih nofun]
      all_goals simp_all [balanced_map.deleteFindMax]

theorem c_SetProg_deletefindmin_v [Nonempty α] [Nonempty β] {t : Tree α β} (h : t ≠ Tip) :
    Ap (BALANCED_MAP_TYPE A B t) (PAIR_TYPE (PAIR_TYPE A B) (BALANCED_MAP_TYPE A B) (balanced_map.deleteFindMin t))
      deletefindmin_v := by
  unfold deletefindmin_v
  induction t with
  | Tip => exact absurd rfl h
  | Bin n x a l r ih _ =>
    refine recE rfl rfl fun _ h1 => ?_
    cases l with
    | Tip =>
      mcx_bin h1
      mcf []
      all_goals simp [balanced_map.deleteFindMin]
    | Bin m y b u w =>
      mcx_bin h1
      mcf [ih nofun]
      all_goals simp_all [balanced_map.deleteFindMin]

theorem c_SetProg_glue_v [Nonempty α] [Nonempty β] :
    Arrow (BALANCED_MAP_TYPE A B) (Arrow (BALANCED_MAP_TYPE A B) (BALANCED_MAP_TYPE A B)) balanced_map.glue glue_v := by
  refine clA fun l _ h1 => funA fun r _ h2 => ?_
  cases l with
  | Tip =>
    mcx_tip h1
    mcf []
    all_goals simp [balanced_map.glue]
  | Bin n x a s t =>
    mcx_bin h1
    cases r with
    | Tip =>
      mcx_tip h2
      mcf []
      all_goals simp [balanced_map.glue]
    | Bin m y b u w =>
      mcx_bin h2
      mcf [c_SetProg_deletefindmax_v (A := A) (B := B) (t := Bin n x a s t) nofun,
        c_SetProg_deletefindmin_v (A := A) (B := B) (t := Bin m y b u w) nofun]
      all_goals simp [balanced_map.glue, *]

end Aux.MCUPartD
