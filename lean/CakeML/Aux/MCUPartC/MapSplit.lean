/-
  Auxiliary (part C of the saved certificates): certificates of `MapProg`, filters by a bound,
  `splitLookup`, submaps, `delete` and `filter`.
-/
import CakeML.Aux.MCUPartC.MapLink
import CakeML.Aux.MCUPartC.MapSimple

noncomputable section
open Classical
namespace Aux.MCUPartC
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog
open ml_translator hiding Eq And
open std_prelude MapProg
open balanced_map (Tree Bin Tip)

variable {α β γ δ : Type}

theorem filterLt_none (c : α → γ → ordering) (t : Tree α β) : balanced_map.filterLt c none t = t := by
  cases t <;> simp [balanced_map.filterLt]
theorem filterGt_none (c : γ → α → ordering) (t : Tree α β) : balanced_map.filterGt c none t = t := by
  cases t <;> simp [balanced_map.filterGt]

theorem c_MapProg_filterlt_help_v (a : α → v → Prop) (b : β → v → Prop) (c : γ → v → Prop) :
    Arrow (Arrow a (Arrow c ORDERING_TYPE)) (Arrow c (Arrow (BALANCED_MAP_TYPE a b) (BALANCED_MAP_TYPE a b)))
      balanced_map.filterLt_help filterlt_help_v := by
  unfold filterlt_help_v
  refine recA3 (fun _ _ t => sizeOf t) rfl rfl ?_
  mc [] <;> simp_all [balanced_map.filterLt_help, balanced_map.filterLt]

theorem c_MapProg_filtergt_help_v (a : α → v → Prop) (b : β → v → Prop) (c : γ → v → Prop) :
    Arrow (Arrow c (Arrow a ORDERING_TYPE)) (Arrow c (Arrow (BALANCED_MAP_TYPE a b) (BALANCED_MAP_TYPE a b)))
      balanced_map.filterGt_help filtergt_help_v := by
  unfold filtergt_help_v
  refine recA3 (fun _ _ t => sizeOf t) rfl rfl ?_
  mc [] <;> simp_all [balanced_map.filterGt_help, balanced_map.filterGt]

theorem c_MapProg_filterlt_v (a : α → v → Prop) (b : β → v → Prop) (c : γ → v → Prop) :
    Arrow (Arrow a (Arrow c ORDERING_TYPE)) (Arrow (OPTION_TYPE c)
      (Arrow (BALANCED_MAP_TYPE a b) (BALANCED_MAP_TYPE a b))) balanced_map.filterLt filterlt_v := by
  mc [] <;> first | rfl | exact (filterLt_none _ _).symm

theorem c_MapProg_filtergt_v (a : α → v → Prop) (b : β → v → Prop) (c : γ → v → Prop) :
    Arrow (Arrow c (Arrow a ORDERING_TYPE)) (Arrow (OPTION_TYPE c)
      (Arrow (BALANCED_MAP_TYPE a b) (BALANCED_MAP_TYPE a b))) balanced_map.filterGt filtergt_v := by
  mc [] <;> first | rfl | exact (filterGt_none _ _).symm

theorem c_MapProg_splitlookup_v (a : α → v → Prop) (b : β → v → Prop) (c : γ → v → Prop) :
    Arrow (Arrow c (Arrow a ORDERING_TYPE)) (Arrow c
      (Arrow (BALANCED_MAP_TYPE a b) (PAIR_TYPE (BALANCED_MAP_TYPE a b) (PAIR_TYPE (OPTION_TYPE b)
      (BALANCED_MAP_TYPE a b))))) balanced_map.splitLookup splitlookup_v := by
  unfold splitlookup_v
  refine recA3 (fun _ _ t => sizeOf t) rfl rfl ?_
  mc [pairProj] <;> simp_all [balanced_map.splitLookup]

theorem c_MapProg_submap'_v (a : α → v → Prop) (b : β → v → Prop) (c : γ → v → Prop) (d : δ → v → Prop) :
    Arrow (Arrow a (Arrow b ORDERING_TYPE)) (Arrow (Arrow c (Arrow d BOOL))
      (Arrow (BALANCED_MAP_TYPE a c) (Arrow (BALANCED_MAP_TYPE b d) BOOL))) balanced_map.submap' submap'_v := by
  unfold submap'_v
  refine recA4 (fun _ _ t _ => sizeOf t) rfl rfl ?_
  mc [pairProj] <;> simp_all [balanced_map.submap', balanced_map.splitLookup, and_assoc]

theorem c_MapProg_issubmapofby_v (a : α → v → Prop) (b : β → v → Prop) (c : γ → v → Prop) (d : δ → v → Prop) :
    Arrow (Arrow a (Arrow b ORDERING_TYPE)) (Arrow (Arrow c (Arrow d BOOL))
      (Arrow (BALANCED_MAP_TYPE a c) (Arrow (BALANCED_MAP_TYPE b d) BOOL)))
      balanced_map.isSubmapOfBy issubmapofby_v := by mc []

theorem c_MapProg_issubmapof_v (a : α → v → Prop) (b : β → v → Prop) (c : γ → v → Prop) (h : EqualityType c) :
    Arrow (Arrow a (Arrow b ORDERING_TYPE)) (Arrow (BALANCED_MAP_TYPE a c) (Arrow (BALANCED_MAP_TYPE b c) BOOL))
      balanced_map.isSubmapOf issubmapof_v := by mc [c_MapProg_issubmapofby_v a b c c]

theorem c_MapProg_delete_1_v [Nonempty α] [Nonempty β] (a : α → v → Prop) (b : β → v → Prop) (c : γ → v → Prop) :
    Arrow (Arrow c (Arrow a ORDERING_TYPE)) (Arrow c (Arrow (BALANCED_MAP_TYPE a b) (BALANCED_MAP_TYPE a b)))
      balanced_map.delete delete_1_v := by
  unfold delete_1_v
  refine recA3 (fun _ _ t => sizeOf t) rfl rfl ?_
  mc [] <;> simp_all [balanced_map.delete]

theorem c_MapProg_filterwithkey_v [Nonempty α] [Nonempty β] (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (Arrow a (Arrow b BOOL)) (Arrow (BALANCED_MAP_TYPE a b) (BALANCED_MAP_TYPE a b))
      balanced_map.filterWithKey filterwithkey_v := by
  unfold filterwithkey_v
  refine recA2 (fun _ t => sizeOf t) rfl rfl ?_
  mc [] <;> simp_all [balanced_map.filterWithKey]

theorem c_MapProg_filter_1_v [Nonempty α] [Nonempty β] (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (Arrow b BOOL) (Arrow (BALANCED_MAP_TYPE a b) (BALANCED_MAP_TYPE a b)) balanced_map.filter filter_1_v := by
  mc [c_MapProg_filterwithkey_v a b]

end Aux.MCUPartC
