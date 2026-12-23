/-
  Auxiliary (part C of the saved certificates): certificates of the functions of `MapProg` on `mlmap`.
-/
import CakeML.Aux.MCUPartC.MapUnion
import CakeML.Aux.MCUPartC.ListCerts

noncomputable section
open Classical
namespace Aux.MCUPartC
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog
open ml_translator hiding Eq And
open std_prelude MapProg
open balanced_map (Tree Bin Tip)

variable {α β γ δ : Type}

theorem c_mlbasicsProg_pair_compare_v (a : α → v → Prop) (b : β → v → Prop) (c : γ → v → Prop) (d : δ → v → Prop) :
    Arrow (Arrow a (Arrow b ORDERING_TYPE)) (Arrow (Arrow c (Arrow d ORDERING_TYPE))
      (Arrow (PAIR_TYPE a c) (Arrow (PAIR_TYPE b d) ORDERING_TYPE)))
      (fun f g p q => match f p.1 q.1 with | .EQUAL => g p.2 q.2 | r => r) mlbasicsProg.pair_compare_v := by
  mc_core [] <;> simp_all

theorem c_MapProg_compare_1_v (a : α → v → Prop) (b : β → v → Prop) (c : γ → v → Prop) (d : δ → v → Prop) :
    Arrow (Arrow a (Arrow b ORDERING_TYPE)) (Arrow (Arrow c (Arrow d ORDERING_TYPE))
      (Arrow (BALANCED_MAP_TYPE a c) (Arrow (BALANCED_MAP_TYPE b d) ORDERING_TYPE)))
      balanced_map.compare compare_1_v := by
  mc [c_ListProg_list_compare_v_0 (PAIR_TYPE a c) (PAIR_TYPE b d), c_mlbasicsProg_pair_compare_v a b c d]

theorem c_MapProg_fromlist_v (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (Arrow a (Arrow a ORDERING_TYPE)) (Arrow (LIST_TYPE (PAIR_TYPE a b)) (BALANCED_MAP_TYPE a b))
      balanced_map.fromList fromlist_v := by
  mc [pairProj, c_ListProg_foldr_v (PAIR_TYPE a b) (BALANCED_MAP_TYPE a b), c_MapProg_empty_v a b]

theorem c_MapProg_lookup_1_v_0 (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (MAP_TYPE b a) (Arrow b (OPTION_TYPE a)) mlmap.lookup lookup_1_v_0 := by mc []
theorem c_MapProg_member_1_v_0 (a : α → v → Prop) (b : β → v → Prop) :
    Arrow a (Arrow (MAP_TYPE a b) BOOL) mlmap.member member_1_v_0 := by mc []
theorem c_MapProg_insert_1_v (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (MAP_TYPE a b) (Arrow a (Arrow b (MAP_TYPE a b))) mlmap.insert insert_1_v := by mc []
theorem c_MapProg_delete_1_v_0 [Nonempty α] [Nonempty β] (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (MAP_TYPE a b) (Arrow a (MAP_TYPE a b)) mlmap.delete delete_1_v_0 := by mc []
theorem c_MapProg_null_1_v_0 (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (MAP_TYPE a b) BOOL mlmap.null null_1_v_0 := by mc []
theorem c_MapProg_size_1_v_0 (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (MAP_TYPE a b) NUM mlmap.size size_1_v_0 := by mc []
theorem c_MapProg_empty_1_v (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (Arrow a (Arrow a ORDERING_TYPE)) (MAP_TYPE a b) mlmap.empty empty_1_v := by mc []
theorem c_MapProg_singleton_1_v (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (Arrow a (Arrow a ORDERING_TYPE)) (Arrow a (Arrow b (MAP_TYPE a b))) mlmap.singleton singleton_1_v := by mc []
theorem c_MapProg_union_1_v (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (MAP_TYPE a b) (Arrow (MAP_TYPE a b) (MAP_TYPE a b)) mlmap.union union_1_v := by mc []
theorem c_MapProg_unionwith_v_0 (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (Arrow b (Arrow b b)) (Arrow (MAP_TYPE a b) (Arrow (MAP_TYPE a b) (MAP_TYPE a b)))
      mlmap.unionWith unionwith_v_0 := by mc []
theorem c_MapProg_unionwithkey_v_0 (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (Arrow a (Arrow b (Arrow b b))) (Arrow (MAP_TYPE a b) (Arrow (MAP_TYPE a b) (MAP_TYPE a b)))
      mlmap.unionWithKey unionwithkey_v_0 := by mc []
theorem c_MapProg_foldrwithkey_v_0 (a : α → v → Prop) (b : β → v → Prop) (c : γ → v → Prop) :
    Arrow (Arrow b (Arrow c (Arrow a a))) (Arrow a (Arrow (MAP_TYPE b c) a))
      mlmap.foldrWithKey foldrwithkey_v_0 := by mc []
theorem c_MapProg_map_1_v_0 (a : α → v → Prop) (b : β → v → Prop) (c : γ → v → Prop) :
    Arrow (Arrow c b) (Arrow (MAP_TYPE a c) (MAP_TYPE a b)) mlmap.mapValues map_1_v_0 := by mc []
theorem c_MapProg_mapwithkey_v_0 (a : α → v → Prop) (b : β → v → Prop) (c : γ → v → Prop) :
    Arrow (Arrow a (Arrow c b)) (Arrow (MAP_TYPE a c) (MAP_TYPE a b)) mlmap.mapWithKey mapwithkey_v_0 := by mc []
theorem c_MapProg_toasclist_v_0 (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (MAP_TYPE a b) (LIST_TYPE (PAIR_TYPE a b)) mlmap.toAscList toasclist_v_0 := by mc []
theorem c_MapProg_fromlist_v_0 (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (Arrow a (Arrow a ORDERING_TYPE)) (Arrow (LIST_TYPE (PAIR_TYPE a b)) (MAP_TYPE a b))
      mlmap.fromList fromlist_v_0 := by mc []
theorem c_MapProg_issubmapby_v (a : α → v → Prop) (b : β → v → Prop) (c : γ → v → Prop) :
    Arrow (Arrow a (Arrow b BOOL)) (Arrow (MAP_TYPE c a) (Arrow (MAP_TYPE c b) BOOL))
      mlmap.isSubmapBy issubmapby_v := by mc []
theorem c_MapProg_issubmap_v (a : α → v → Prop) (b : β → v → Prop) (h : EqualityType b) :
    Arrow (MAP_TYPE a b) (Arrow (MAP_TYPE a b) BOOL) mlmap.isSubmap issubmap_v := by
  mc [c_MapProg_issubmapby_v b b a]
theorem c_MapProg_all_1_v (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (Arrow a (Arrow b BOOL)) (Arrow (MAP_TYPE a b) BOOL) mlmap.all all_1_v := by mc []
theorem c_MapProg_exists_1_v_0 (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (Arrow a (Arrow b BOOL)) (Arrow (MAP_TYPE a b) BOOL) mlmap.exists exists_1_v_0 := by mc []
theorem c_MapProg_filterwithkey_v_0 [Nonempty α] [Nonempty β] (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (Arrow a (Arrow b BOOL)) (Arrow (MAP_TYPE a b) (MAP_TYPE a b)) mlmap.filterWithKey filterwithkey_v_0 := by
  mc []
theorem c_MapProg_filter_1_v_0 [Nonempty α] [Nonempty β] (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (Arrow b BOOL) (Arrow (MAP_TYPE a b) (MAP_TYPE a b)) mlmap.filter filter_1_v_0 := by mc []
theorem c_MapProg_compare_1_v_0 (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (Arrow b (Arrow b ORDERING_TYPE)) (Arrow (MAP_TYPE a b) (Arrow (MAP_TYPE a b) ORDERING_TYPE))
      mlmap.compare compare_1_v_0 := by mc []

theorem optNone {ρ : Type} (o : Option ρ) :
    (o.elim True fun _ => False) = (o = none) := by cases o <;> simp

theorem c_MapProg_diff_v [Nonempty α] [Nonempty β] (a : α → v → Prop) (b : β → v → Prop) (c : γ → v → Prop) :
    Arrow (MAP_TYPE a b) (Arrow (MAP_TYPE a c) (MAP_TYPE a b)) mlmap.diff diff_v := by
  mc [c_MapProg_filterwithkey_v a b, @matOpt γ Prop c BOOL]
  simp [mlmap.diff, mlmap.filterWithKey, optNone]

end Aux.MCUPartC
