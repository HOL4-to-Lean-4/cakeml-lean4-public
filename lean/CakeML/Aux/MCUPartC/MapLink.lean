/-
  Auxiliary (part C of the saved certificates): certificates of `MapProg`, removal of the least and
  greatest element, `glue`, `insertMin`, `insertMax`, `link` and `link2`.
-/
import CakeML.Aux.MCUPartC.MapBase

noncomputable section
open Classical
namespace Aux.MCUPartC
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog
open ml_translator hiding Eq And
open std_prelude MapProg
open balanced_map (Tree Bin Tip)
open _root_.Aux.M7PartE (Ap)

variable {α β : Type}

theorem c_MapProg_deletefindmax_v [Nonempty α] [Nonempty β] (a : α → v → Prop) (b : β → v → Prop)
    (t : Tree α β) (h : deletefindmax_side t) :
    Ap (BALANCED_MAP_TYPE a b t) (PAIR_TYPE (PAIR_TYPE a b) (BALANCED_MAP_TYPE a b) (balanced_map.deleteFindMax t))
      deletefindmax_v := by
  revert h
  unfold deletefindmax_v
  refine rec1 (fun t : Tree α β => sizeOf t) (fun t => t ≠ Tip) rfl rfl ?_ t
  intro t ht ih
  cases t with
  | Tip => exact absurd rfl ht
  | Bin n x y l r =>
    intro u1 hu
    cases inv_BALANCED_MAP_TYPE hu
    mc_core [pairProj] <;> first
      | (simp; done)
      | (simp [balanced_map.deleteFindMax]; done)
      | (simp <;> omega)

theorem c_MapProg_deletefindmin_v [Nonempty α] [Nonempty β] (a : α → v → Prop) (b : β → v → Prop)
    (t : Tree α β) (h : deletefindmin_side t) :
    Ap (BALANCED_MAP_TYPE a b t) (PAIR_TYPE (PAIR_TYPE a b) (BALANCED_MAP_TYPE a b) (balanced_map.deleteFindMin t))
      deletefindmin_v := by
  revert h
  unfold deletefindmin_v
  refine rec1 (fun t : Tree α β => sizeOf t) (fun t => t ≠ Tip) rfl rfl ?_ t
  intro t ht ih
  cases t with
  | Tip => exact absurd rfl ht
  | Bin n x y l r =>
    intro u1 hu
    cases inv_BALANCED_MAP_TYPE hu
    mc_core [pairProj] <;> first
      | (simp; done)
      | (simp [balanced_map.deleteFindMin]; done)
      | (simp <;> omega)

theorem c_MapProg_glue_v [Nonempty α] [Nonempty β] (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (BALANCED_MAP_TYPE a b) (Arrow (BALANCED_MAP_TYPE a b) (BALANCED_MAP_TYPE a b))
      balanced_map.glue glue_v := by
  mc_core [pairProj]
  all_goals first
    | rfl
    | (unfold deletefindmax_side; simp; done)
    | (unfold deletefindmin_side; simp; done)
    | (simp_all [balanced_map.glue]; done)
    | (simp only [balanced_map.glue]; rw [if_neg (by simp), if_neg (by simp), if_neg ‹_›])

theorem c_MapProg_insertmin_v (a : α → v → Prop) (b : β → v → Prop) :
    Arrow a (Arrow b (Arrow (BALANCED_MAP_TYPE a b) (BALANCED_MAP_TYPE a b))) balanced_map.insertMin insertmin_v := by
  unfold insertmin_v
  refine recA3 (fun _ _ t => sizeOf t) rfl rfl ?_
  mc []

theorem c_MapProg_insertmax_v (a : α → v → Prop) (b : β → v → Prop) :
    Arrow a (Arrow b (Arrow (BALANCED_MAP_TYPE a b) (BALANCED_MAP_TYPE a b))) balanced_map.insertMax insertmax_v := by
  unfold insertmax_v
  refine recA3 (fun _ _ t => sizeOf t) rfl rfl ?_
  mc []

theorem c_MapProg_link_v (a : α → v → Prop) (b : β → v → Prop) :
    Arrow a (Arrow b (Arrow (BALANCED_MAP_TYPE a b) (Arrow (BALANCED_MAP_TYPE a b) (BALANCED_MAP_TYPE a b))))
      balanced_map.link link_v := by
  unfold link_v
  refine recA4 (fun _ _ l r => sizeOf l + sizeOf r) rfl rfl ?_
  mc_core []
  all_goals first
    | (simp <;> omega)
    | (rw [balanced_map.link]; done)
    | (rw [balanced_map.link]; simp only [*, if_true, if_false]; done)
    | (rw [balanced_map.link]; simp_all; done)
    | skip

theorem c_MapProg_link2_v [Nonempty α] [Nonempty β] (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (BALANCED_MAP_TYPE a b) (Arrow (BALANCED_MAP_TYPE a b) (BALANCED_MAP_TYPE a b))
      balanced_map.link2 link2_v := by
  unfold link2_v
  refine recA2 (fun l r => sizeOf l + sizeOf r) rfl rfl ?_
  mc_core []
  all_goals first
    | (simp <;> omega)
    | (rw [balanced_map.link2]; done)
    | (rw [balanced_map.link2]; simp only [*, if_true, if_false]; done)
    | (rw [balanced_map.link2]; simp_all; done)
    | (rename_i t; cases t <;> rw [balanced_map.link2]; done)
    | (rename_i t; cases t <;> simp [balanced_map.link2]; done)

end Aux.MCUPartC
