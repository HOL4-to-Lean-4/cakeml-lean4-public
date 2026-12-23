/-
  Auxiliary (part C of the saved certificates): certificates of `MapProg`, functions that need only
  the basic functions.
-/
import CakeML.Aux.MCUPartC.MapBase

noncomputable section
open Classical
namespace Aux.MCUPartC
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog
open ml_translator hiding Eq And
open std_prelude MapProg
open balanced_map (Tree Bin Tip)

variable {α β γ : Type}

theorem ordLE (o : ordering) : (o = .LESS ∨ o = .EQUAL) ↔ o ≠ .GREATER := by cases o <;> simp
theorem ordGE (o : ordering) : (o = .GREATER ∨ o = .EQUAL) ↔ o ≠ .LESS := by cases o <;> simp

theorem c_MapProg_trim_help_greater_v (a : α → v → Prop) (b : β → v → Prop) (c : γ → v → Prop) :
    Arrow (Arrow a (Arrow c ORDERING_TYPE)) (Arrow c (Arrow (BALANCED_MAP_TYPE a b) (BALANCED_MAP_TYPE a b)))
      balanced_map.trim_help_greater trim_help_greater_v := by
  unfold trim_help_greater_v
  refine recA3 (fun _ _ t => sizeOf t) rfl rfl ?_
  mc [] <;> simp_all [balanced_map.trim_help_greater, balanced_map.trim, ordLE, ordGE]

theorem c_MapProg_trim_help_lesser_v (a : α → v → Prop) (b : β → v → Prop) (c : γ → v → Prop) :
    Arrow (Arrow a (Arrow c ORDERING_TYPE)) (Arrow c (Arrow (BALANCED_MAP_TYPE a b) (BALANCED_MAP_TYPE a b)))
      balanced_map.trim_help_lesser trim_help_lesser_v := by
  unfold trim_help_lesser_v
  refine recA3 (fun _ _ t => sizeOf t) rfl rfl ?_
  mc [] <;> simp_all [balanced_map.trim_help_lesser, balanced_map.trim, ordLE, ordGE]

theorem c_MapProg_trim_help_middle_v (a : α → v → Prop) (b : β → v → Prop) (c : γ → v → Prop) :
    Arrow (Arrow a (Arrow c ORDERING_TYPE)) (Arrow c (Arrow c
      (Arrow (BALANCED_MAP_TYPE a b) (BALANCED_MAP_TYPE a b))))
      balanced_map.trim_help_middle trim_help_middle_v := by
  unfold trim_help_middle_v
  refine recA4 (fun _ _ _ t => sizeOf t) rfl rfl ?_
  mc [pairProj] <;> simp_all [balanced_map.trim_help_middle, balanced_map.trim, ordLE, ordGE]

theorem trim_none (c : α → γ → ordering) (t : Tree α β) : balanced_map.trim c none none t = t := by
  cases t <;> simp [balanced_map.trim]

theorem c_MapProg_trim_v (a : α → v → Prop) (b : β → v → Prop) (c : γ → v → Prop) :
    Arrow (Arrow a (Arrow c ORDERING_TYPE)) (Arrow (OPTION_TYPE c) (Arrow (OPTION_TYPE c)
      (Arrow (BALANCED_MAP_TYPE a b) (BALANCED_MAP_TYPE a b)))) balanced_map.trim trim_v := by
  mc [] <;> first | rfl | exact (trim_none _ _).symm

theorem c_MapProg_lookup_1_v (a : α → v → Prop) (b : β → v → Prop) (c : γ → v → Prop) :
    Arrow (Arrow c (Arrow a ORDERING_TYPE)) (Arrow c (Arrow (BALANCED_MAP_TYPE a b) (OPTION_TYPE b)))
      balanced_map.lookup lookup_1_v := by
  unfold lookup_1_v
  refine recA3 (fun _ _ t => sizeOf t) rfl rfl ?_
  mc [] <;> simp_all [balanced_map.lookup]

theorem c_MapProg_member_1_v (a : α → v → Prop) (b : β → v → Prop) (c : γ → v → Prop) :
    Arrow (Arrow c (Arrow a ORDERING_TYPE)) (Arrow c (Arrow (BALANCED_MAP_TYPE a b) BOOL))
      balanced_map.member member_1_v := by
  unfold member_1_v
  refine recA3 (fun _ _ t => sizeOf t) rfl rfl ?_
  mc [] <;> simp_all [balanced_map.member, balanced_map.lookup]

theorem c_MapProg_null_1_v (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (BALANCED_MAP_TYPE a b) BOOL balanced_map.null null_1_v := by
  mc [] <;> simp [balanced_map.null]

theorem c_MapProg_insertr_v (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (Arrow a (Arrow a ORDERING_TYPE)) (Arrow a (Arrow b
      (Arrow (BALANCED_MAP_TYPE a b) (BALANCED_MAP_TYPE a b)))) balanced_map.insertR insertr_v := by
  unfold insertr_v
  refine recA4 (fun _ _ _ t => sizeOf t) rfl rfl ?_
  mc [] <;> simp_all [balanced_map.insertR]

theorem c_MapProg_insert_v (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (Arrow a (Arrow a ORDERING_TYPE)) (Arrow a (Arrow b
      (Arrow (BALANCED_MAP_TYPE a b) (BALANCED_MAP_TYPE a b)))) balanced_map.insert insert_v := by
  unfold insert_v
  refine recA4 (fun _ _ _ t => sizeOf t) rfl rfl ?_
  mc [] <;> simp_all [balanced_map.insert]

theorem c_MapProg_foldrwithkey_v (a : α → v → Prop) (b : β → v → Prop) (c : γ → v → Prop) :
    Arrow (Arrow a (Arrow b (Arrow c c))) (Arrow c (Arrow (BALANCED_MAP_TYPE a b) c))
      balanced_map.foldrWithKey foldrwithkey_v := by
  unfold foldrwithkey_v
  refine recA3 (fun _ _ t => sizeOf t) rfl rfl ?_
  mc []

theorem c_MapProg_toasclist_v (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (BALANCED_MAP_TYPE a b) (LIST_TYPE (PAIR_TYPE a b)) balanced_map.toAscList toasclist_v := by
  mc [c_MapProg_foldrwithkey_v a b (LIST_TYPE (PAIR_TYPE a b))]

theorem c_MapProg_mapwithkey_v (a : α → v → Prop) (b : β → v → Prop) (c : γ → v → Prop) :
    Arrow (Arrow a (Arrow b c)) (Arrow (BALANCED_MAP_TYPE a b) (BALANCED_MAP_TYPE a c))
      balanced_map.mapWithKey mapwithkey_v := by
  unfold mapwithkey_v
  refine recA2 (fun _ t => sizeOf t) rfl rfl ?_
  mc []

theorem c_MapProg_map_1_v (a : α → v → Prop) (b : β → v → Prop) (c : γ → v → Prop) :
    Arrow (Arrow b c) (Arrow (BALANCED_MAP_TYPE a b) (BALANCED_MAP_TYPE a c)) balanced_map.map map_1_v := by
  mc [c_MapProg_mapwithkey_v a b c]

theorem c_MapProg_every_1_v (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (Arrow a (Arrow b BOOL)) (Arrow (BALANCED_MAP_TYPE a b) BOOL) balanced_map.every every_1_v := by
  unfold every_1_v
  refine recA2 (fun _ t => sizeOf t) rfl rfl ?_
  mc_core []
  all_goals first
    | (simp <;> omega)
    | (simp [balanced_map.every, balanced_map.toAscList, balanced_map.foldrWithKey]; done)
    | (simp only [balanced_map.every, _root_.Aux.M6PartD.ascBin, List.mem_append, List.mem_cons] at *
       apply propext; constructor <;> intro h <;> simp_all <;> grind)

theorem c_MapProg_exists_1_v (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (Arrow a (Arrow b BOOL)) (Arrow (BALANCED_MAP_TYPE a b) BOOL) balanced_map.exists exists_1_v := by
  unfold exists_1_v
  refine recA2 (fun _ t => sizeOf t) rfl rfl ?_
  mc_core []
  all_goals first
    | (simp <;> omega)
    | (simp [balanced_map.exists, balanced_map.toAscList, balanced_map.foldrWithKey]; done)
    | (simp only [balanced_map.exists, _root_.Aux.M6PartD.ascBin, List.mem_append, List.mem_cons] at *
       apply propext; constructor <;> intro h <;> simp_all <;> grind)

end Aux.MCUPartC
