import CakeML.Basis.MapProg
import CakeML.Aux.MCUPartC.Saved
import CakeML.Aux.MCUPartC.MapWrap

noncomputable section
open Classical

namespace MapProg
open HOL semanticPrimitives
open ml_translator hiding Eq And
open std_prelude

variable {α β γ δ : Type}

/- HOL4: ((a --> b --> b --> b) --> MAP_TYPE a b --> MAP_TYPE a b --> MAP_TYPE a b) unionWithKey unionwithkey_v_0 -/
theorem unionwithkey_v_thm (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (Arrow a (Arrow b (Arrow b b))) (Arrow (MAP_TYPE a b) (Arrow (MAP_TYPE a b) (MAP_TYPE a b)))
      mlmap.unionWithKey unionwithkey_v_0 := by mc_saved

/- HOL4: ((b --> b --> b) --> MAP_TYPE a b --> MAP_TYPE a b --> MAP_TYPE a b) unionWith unionwith_v_0 -/
theorem unionwith_v_thm (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (Arrow b (Arrow b b)) (Arrow (MAP_TYPE a b) (Arrow (MAP_TYPE a b) (MAP_TYPE a b)))
      mlmap.unionWith unionwith_v_0 := by mc_saved

/- HOL4: ((a --> a --> ORDERING_TYPE) --> BALANCED_MAP_TYPE a b --> BALANCED_MAP_TYPE a b --> BALANCED_MAP_TYPE a b) union
  union_v -/
theorem union_v_thm (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (Arrow a (Arrow a ORDERING_TYPE)) (Arrow (BALANCED_MAP_TYPE a b)
      (Arrow (BALANCED_MAP_TYPE a b) (BALANCED_MAP_TYPE a b)))
      balanced_map.union union_v := by mc_saved

/- HOL4: (MAP_TYPE a b --> MAP_TYPE a b --> MAP_TYPE a b) union union_1_v -/
theorem union_1_v_thm (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (MAP_TYPE a b) (Arrow (MAP_TYPE a b) (MAP_TYPE a b)) mlmap.union union_1_v := by mc_saved

/- HOL4: ((a --> c --> ORDERING_TYPE) --> OPTION_TYPE c --> OPTION_TYPE c --> BALANCED_MAP_TYPE a b --> BALANCED_MAP_TYPE a b)
  trim trim_v -/
theorem trim_v_thm (a : α → v → Prop) (b : β → v → Prop) (c : γ → v → Prop) :
    Arrow (Arrow a (Arrow c ORDERING_TYPE)) (Arrow (OPTION_TYPE c) (Arrow (OPTION_TYPE c)
      (Arrow (BALANCED_MAP_TYPE a b) (BALANCED_MAP_TYPE a b))))
      balanced_map.trim trim_v := by mc_saved

/- HOL4: ((a --> c --> ORDERING_TYPE) --> c --> c --> BALANCED_MAP_TYPE a b --> BALANCED_MAP_TYPE a b) trim_help_middle
  trim_help_middle_v -/
theorem trim_help_middle_v_thm (a : α → v → Prop) (b : β → v → Prop) (c : γ → v → Prop) :
    Arrow (Arrow a (Arrow c ORDERING_TYPE)) (Arrow c (Arrow c
      (Arrow (BALANCED_MAP_TYPE a b) (BALANCED_MAP_TYPE a b))))
      balanced_map.trim_help_middle trim_help_middle_v := by mc_saved

/- HOL4: ((a --> c --> ORDERING_TYPE) --> c --> BALANCED_MAP_TYPE a b --> BALANCED_MAP_TYPE a b) trim_help_lesser
  trim_help_lesser_v -/
theorem trim_help_lesser_v_thm (a : α → v → Prop) (b : β → v → Prop) (c : γ → v → Prop) :
    Arrow (Arrow a (Arrow c ORDERING_TYPE)) (Arrow c (Arrow (BALANCED_MAP_TYPE a b) (BALANCED_MAP_TYPE a b)))
      balanced_map.trim_help_lesser trim_help_lesser_v := by mc_saved

/- HOL4: ((a --> c --> ORDERING_TYPE) --> c --> BALANCED_MAP_TYPE a b --> BALANCED_MAP_TYPE a b) trim_help_greater
  trim_help_greater_v -/
theorem trim_help_greater_v_thm (a : α → v → Prop) (b : β → v → Prop) (c : γ → v → Prop) :
    Arrow (Arrow a (Arrow c ORDERING_TYPE)) (Arrow c (Arrow (BALANCED_MAP_TYPE a b) (BALANCED_MAP_TYPE a b)))
      balanced_map.trim_help_greater trim_help_greater_v := by mc_saved

/- HOL4: (MAP_TYPE a b --> LIST_TYPE (PAIR_TYPE a b)) toAscList toasclist_v_0 -/
theorem toasclist_v_thm (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (MAP_TYPE a b) (LIST_TYPE (PAIR_TYPE a b)) mlmap.toAscList toasclist_v_0 := by mc_saved

/- HOL4: ((a --> b --> ORDERING_TYPE) --> (c --> d --> BOOL) --> BALANCED_MAP_TYPE a c --> BALANCED_MAP_TYPE b d --> BOOL)
  submap' submap'_v -/
theorem submap'_v_thm (a : α → v → Prop) (b : β → v → Prop) (c : γ → v → Prop) (d : δ → v → Prop) :
    Arrow (Arrow a (Arrow b ORDERING_TYPE)) (Arrow (Arrow c (Arrow d BOOL))
      (Arrow (BALANCED_MAP_TYPE a c) (Arrow (BALANCED_MAP_TYPE b d) BOOL)))
      balanced_map.submap' submap'_v := by mc_saved

/- HOL4: ((c --> a --> ORDERING_TYPE) --> c --> BALANCED_MAP_TYPE a b -->
 PAIR_TYPE (BALANCED_MAP_TYPE a b) (PAIR_TYPE (OPTION_TYPE b) (BALANCED_MAP_TYPE a b))) splitLookup splitlookup_v -/
theorem splitlookup_v_thm (a : α → v → Prop) (b : β → v → Prop) (c : γ → v → Prop) :
    Arrow (Arrow c (Arrow a ORDERING_TYPE)) (Arrow c
      (Arrow (BALANCED_MAP_TYPE a b) (PAIR_TYPE (BALANCED_MAP_TYPE a b) (PAIR_TYPE (OPTION_TYPE b)
      (BALANCED_MAP_TYPE a b)))))
      balanced_map.splitLookup splitlookup_v := by mc_saved

/- HOL4: (MAP_TYPE a b --> NUM) size size_1_v_0 -/
theorem size_1_v_thm (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (MAP_TYPE a b) NUM mlmap.size size_1_v_0 := by mc_saved

/- HOL4: (a --> b --> BALANCED_MAP_TYPE a b) singleton singleton_v -/
theorem singleton_v_thm (a : α → v → Prop) (b : β → v → Prop) :
    Arrow a (Arrow b (BALANCED_MAP_TYPE a b)) balanced_map.singleton singleton_v := by mc_saved

/- HOL4: ((a --> a --> ORDERING_TYPE) --> a --> b --> MAP_TYPE a b) singleton singleton_1_v -/
theorem singleton_1_v_thm (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (Arrow a (Arrow a ORDERING_TYPE)) (Arrow a (Arrow b (MAP_TYPE a b)))
      mlmap.singleton singleton_1_v := by mc_saved

/- HOL4: NUM ratio ratio_v -/
theorem ratio_v_thm :
    NUM balanced_map.ratio ratio_v := by mc_saved

/- HOL4: (MAP_TYPE a b --> BOOL) null null_1_v_0 -/
theorem null_1_v_thm (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (MAP_TYPE a b) BOOL mlmap.null null_1_v_0 := by mc_saved

/- HOL4: (a --> MAP_TYPE a b --> BOOL) member member_1_v_0 -/
theorem member_1_v_thm (a : α → v → Prop) (b : β → v → Prop) :
    Arrow a (Arrow (MAP_TYPE a b) BOOL) mlmap.member member_1_v_0 := by mc_saved

/- HOL4: ((a --> c --> b) --> MAP_TYPE a c --> MAP_TYPE a b) mapWithKey mapwithkey_v_0 -/
theorem mapwithkey_v_thm (a : α → v → Prop) (b : β → v → Prop) (c : γ → v → Prop) :
    Arrow (Arrow a (Arrow c b)) (Arrow (MAP_TYPE a c) (MAP_TYPE a b)) mlmap.mapWithKey mapwithkey_v_0 := by mc_saved

/- HOL4: ((c --> b) --> MAP_TYPE a c --> MAP_TYPE a b) map map_1_v_0 -/
theorem map_1_v_thm (a : α → v → Prop) (b : β → v → Prop) (c : γ → v → Prop) :
    Arrow (Arrow c b) (Arrow (MAP_TYPE a c) (MAP_TYPE a b)) mlmap.mapValues map_1_v_0 := by mc_saved

/- HOL4: (MAP_TYPE b a --> b --> OPTION_TYPE a) lookup lookup_1_v_0 -/
theorem lookup_1_v_thm (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (MAP_TYPE b a) (Arrow b (OPTION_TYPE a)) mlmap.lookup lookup_1_v_0 := by mc_saved

/- HOL4: (a --> b --> BALANCED_MAP_TYPE a b --> BALANCED_MAP_TYPE a b --> BALANCED_MAP_TYPE a b) link link_v -/
theorem link_v_thm (a : α → v → Prop) (b : β → v → Prop) :
    Arrow a (Arrow b (Arrow (BALANCED_MAP_TYPE a b) (Arrow (BALANCED_MAP_TYPE a b) (BALANCED_MAP_TYPE a b))))
      balanced_map.link link_v := by mc_saved

/- HOL4: (BALANCED_MAP_TYPE a b --> BALANCED_MAP_TYPE a b --> BALANCED_MAP_TYPE a b) link2 link2_v -/
theorem link2_v_thm [Nonempty α] [Nonempty β] (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (BALANCED_MAP_TYPE a b) (Arrow (BALANCED_MAP_TYPE a b) (BALANCED_MAP_TYPE a b))
      balanced_map.link2 link2_v := by mc_saved

/- HOL4: ((a --> b --> ORDERING_TYPE) --> (c --> d --> BOOL) --> BALANCED_MAP_TYPE a c --> BALANCED_MAP_TYPE b d --> BOOL)
  isSubmapOfBy issubmapofby_v -/
theorem issubmapofby_v_thm (a : α → v → Prop) (b : β → v → Prop) (c : γ → v → Prop)
    (d : δ → v → Prop) :
    Arrow (Arrow a (Arrow b ORDERING_TYPE)) (Arrow (Arrow c (Arrow d BOOL))
      (Arrow (BALANCED_MAP_TYPE a c) (Arrow (BALANCED_MAP_TYPE b d) BOOL)))
      balanced_map.isSubmapOfBy issubmapofby_v := by mc_saved

/- HOL4: EqualityType c ⊢ ((a --> b --> ORDERING_TYPE) --> BALANCED_MAP_TYPE a c --> BALANCED_MAP_TYPE b c --> BOOL) isSubmapOf issubmapof_v -/
theorem issubmapof_v_thm (a : α → v → Prop) (b : β → v → Prop) (c : γ → v → Prop)
    (h : EqualityType c) :
    Arrow (Arrow a (Arrow b ORDERING_TYPE)) (Arrow (BALANCED_MAP_TYPE a c) (Arrow (BALANCED_MAP_TYPE b c) BOOL))
      balanced_map.isSubmapOf issubmapof_v := by mc_saved

/- HOL4: ((a --> b --> BOOL) --> MAP_TYPE c a --> MAP_TYPE c b --> BOOL) isSubmapBy issubmapby_v -/
theorem issubmapby_v_thm (a : α → v → Prop) (b : β → v → Prop) (c : γ → v → Prop) :
    Arrow (Arrow a (Arrow b BOOL)) (Arrow (MAP_TYPE c a) (Arrow (MAP_TYPE c b) BOOL))
      mlmap.isSubmapBy issubmapby_v := by mc_saved

/- HOL4: EqualityType b ⊢ (MAP_TYPE a b --> MAP_TYPE a b --> BOOL) isSubmap issubmap_v -/
theorem issubmap_v_thm (a : α → v → Prop) (b : β → v → Prop) (h : EqualityType b) :
    Arrow (MAP_TYPE a b) (Arrow (MAP_TYPE a b) BOOL) mlmap.isSubmap issubmap_v := by mc_saved

/- HOL4: ((a --> a --> ORDERING_TYPE) --> a --> b --> BALANCED_MAP_TYPE a b --> BALANCED_MAP_TYPE a b) insertR insertr_v -/
theorem insertr_v_thm (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (Arrow a (Arrow a ORDERING_TYPE)) (Arrow a (Arrow b
      (Arrow (BALANCED_MAP_TYPE a b) (BALANCED_MAP_TYPE a b))))
      balanced_map.insertR insertr_v := by mc_saved

/- HOL4: (a --> b --> BALANCED_MAP_TYPE a b --> BALANCED_MAP_TYPE a b) insertMin insertmin_v -/
theorem insertmin_v_thm (a : α → v → Prop) (b : β → v → Prop) :
    Arrow a (Arrow b (Arrow (BALANCED_MAP_TYPE a b) (BALANCED_MAP_TYPE a b)))
      balanced_map.insertMin insertmin_v := by mc_saved

/- HOL4: (a --> b --> BALANCED_MAP_TYPE a b --> BALANCED_MAP_TYPE a b) insertMax insertmax_v -/
theorem insertmax_v_thm (a : α → v → Prop) (b : β → v → Prop) :
    Arrow a (Arrow b (Arrow (BALANCED_MAP_TYPE a b) (BALANCED_MAP_TYPE a b)))
      balanced_map.insertMax insertmax_v := by mc_saved

/- HOL4: ((a --> a --> ORDERING_TYPE) --> a --> b --> BALANCED_MAP_TYPE a b --> BALANCED_MAP_TYPE a b) insert insert_v -/
theorem insert_v_thm (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (Arrow a (Arrow a ORDERING_TYPE)) (Arrow a (Arrow b
      (Arrow (BALANCED_MAP_TYPE a b) (BALANCED_MAP_TYPE a b))))
      balanced_map.insert insert_v := by mc_saved

/- HOL4: (MAP_TYPE a b --> a --> b --> MAP_TYPE a b) insert insert_1_v -/
theorem insert_1_v_thm (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (MAP_TYPE a b) (Arrow a (Arrow b (MAP_TYPE a b))) mlmap.insert insert_1_v := by mc_saved

/- HOL4: ((a --> a --> ORDERING_TYPE) --> (a --> b --> b --> b) --> OPTION_TYPE a --> OPTION_TYPE a --> BALANCED_MAP_TYPE a b -->
 BALANCED_MAP_TYPE a b --> BALANCED_MAP_TYPE a b) hedgeUnionWithKey hedgeunionwithkey_v -/
theorem hedgeunionwithkey_v_thm (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (Arrow a (Arrow a ORDERING_TYPE)) (Arrow (Arrow a (Arrow b (Arrow b b)))
      (Arrow (OPTION_TYPE a) (Arrow (OPTION_TYPE a) (Arrow (BALANCED_MAP_TYPE a b)
      (Arrow (BALANCED_MAP_TYPE a b) (BALANCED_MAP_TYPE a b))))))
      balanced_map.hedgeUnionWithKey hedgeunionwithkey_v := by mc_saved

/- HOL4: ((a --> a --> ORDERING_TYPE) --> OPTION_TYPE a --> OPTION_TYPE a --> BALANCED_MAP_TYPE a b --> BALANCED_MAP_TYPE a b -->
 BALANCED_MAP_TYPE a b) hedgeUnion hedgeunion_v -/
theorem hedgeunion_v_thm (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (Arrow a (Arrow a ORDERING_TYPE)) (Arrow (OPTION_TYPE a) (Arrow (OPTION_TYPE a)
      (Arrow (BALANCED_MAP_TYPE a b) (Arrow (BALANCED_MAP_TYPE a b) (BALANCED_MAP_TYPE a b)))))
      balanced_map.hedgeUnion hedgeunion_v := by mc_saved

/- HOL4: (BALANCED_MAP_TYPE a b --> BALANCED_MAP_TYPE a b --> BALANCED_MAP_TYPE a b) glue glue_v -/
theorem glue_v_thm [Nonempty α] [Nonempty β] (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (BALANCED_MAP_TYPE a b) (Arrow (BALANCED_MAP_TYPE a b) (BALANCED_MAP_TYPE a b))
      balanced_map.glue glue_v := by mc_saved

/- HOL4: ((a --> a --> ORDERING_TYPE) --> LIST_TYPE (PAIR_TYPE a b) --> MAP_TYPE a b) fromList fromlist_v_0 -/
theorem fromlist_v_thm (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (Arrow a (Arrow a ORDERING_TYPE)) (Arrow (LIST_TYPE (PAIR_TYPE a b)) (MAP_TYPE a b))
      mlmap.fromList fromlist_v_0 := by mc_saved

/- HOL4: ((b --> c --> a --> a) --> a --> MAP_TYPE b c --> a) foldrWithKey foldrwithkey_v_0 -/
theorem foldrwithkey_v_thm (a : α → v → Prop) (b : β → v → Prop) (c : γ → v → Prop) :
    Arrow (Arrow b (Arrow c (Arrow a a))) (Arrow a (Arrow (MAP_TYPE b c) a))
      mlmap.foldrWithKey foldrwithkey_v_0 := by mc_saved

/- HOL4: ((a --> b --> BOOL) --> MAP_TYPE a b --> MAP_TYPE a b) filterWithKey filterwithkey_v_0 -/
theorem filterwithkey_v_thm [Nonempty α] [Nonempty β] (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (Arrow a (Arrow b BOOL)) (Arrow (MAP_TYPE a b) (MAP_TYPE a b))
      mlmap.filterWithKey filterwithkey_v_0 := by mc_saved

/- HOL4: ((a --> c --> ORDERING_TYPE) --> OPTION_TYPE c --> BALANCED_MAP_TYPE a b --> BALANCED_MAP_TYPE a b) filterLt filterlt_v -/
theorem filterlt_v_thm (a : α → v → Prop) (b : β → v → Prop) (c : γ → v → Prop) :
    Arrow (Arrow a (Arrow c ORDERING_TYPE)) (Arrow (OPTION_TYPE c)
      (Arrow (BALANCED_MAP_TYPE a b) (BALANCED_MAP_TYPE a b)))
      balanced_map.filterLt filterlt_v := by mc_saved

/- HOL4: ((a --> c --> ORDERING_TYPE) --> c --> BALANCED_MAP_TYPE a b --> BALANCED_MAP_TYPE a b) filterLt_help filterlt_help_v -/
theorem filterlt_help_v_thm (a : α → v → Prop) (b : β → v → Prop) (c : γ → v → Prop) :
    Arrow (Arrow a (Arrow c ORDERING_TYPE)) (Arrow c (Arrow (BALANCED_MAP_TYPE a b) (BALANCED_MAP_TYPE a b)))
      balanced_map.filterLt_help filterlt_help_v := by mc_saved

/- HOL4: ((c --> a --> ORDERING_TYPE) --> OPTION_TYPE c --> BALANCED_MAP_TYPE a b --> BALANCED_MAP_TYPE a b) filterGt filtergt_v -/
theorem filtergt_v_thm (a : α → v → Prop) (b : β → v → Prop) (c : γ → v → Prop) :
    Arrow (Arrow c (Arrow a ORDERING_TYPE)) (Arrow (OPTION_TYPE c)
      (Arrow (BALANCED_MAP_TYPE a b) (BALANCED_MAP_TYPE a b)))
      balanced_map.filterGt filtergt_v := by mc_saved

/- HOL4: ((c --> a --> ORDERING_TYPE) --> c --> BALANCED_MAP_TYPE a b --> BALANCED_MAP_TYPE a b) filterGt_help filtergt_help_v -/
theorem filtergt_help_v_thm (a : α → v → Prop) (b : β → v → Prop) (c : γ → v → Prop) :
    Arrow (Arrow c (Arrow a ORDERING_TYPE)) (Arrow c (Arrow (BALANCED_MAP_TYPE a b) (BALANCED_MAP_TYPE a b)))
      balanced_map.filterGt_help filtergt_help_v := by mc_saved

/- HOL4: ((b --> BOOL) --> MAP_TYPE a b --> MAP_TYPE a b) filter filter_1_v_0 -/
theorem filter_1_v_thm [Nonempty α] [Nonempty β] (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (Arrow b BOOL) (Arrow (MAP_TYPE a b) (MAP_TYPE a b)) mlmap.filter filter_1_v_0 := by mc_saved

/- HOL4: ((a --> b --> BOOL) --> MAP_TYPE a b --> BOOL) exists exists_1_v_0 -/
theorem exists_1_v_thm (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (Arrow a (Arrow b BOOL)) (Arrow (MAP_TYPE a b) BOOL) mlmap.exists exists_1_v_0 := by mc_saved

/- HOL4: ((a --> b --> BOOL) --> BALANCED_MAP_TYPE a b --> BOOL) every every_1_v -/
theorem every_1_v_thm (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (Arrow a (Arrow b BOOL)) (Arrow (BALANCED_MAP_TYPE a b) BOOL) balanced_map.every every_1_v := by mc_saved

/- HOL4: BALANCED_MAP_TYPE a b empty empty_v -/
theorem empty_v_thm (a : α → v → Prop) (b : β → v → Prop) :
    BALANCED_MAP_TYPE a b balanced_map.empty empty_v := by mc_saved

/- HOL4: ((a --> a --> ORDERING_TYPE) --> MAP_TYPE a b) empty empty_1_v -/
theorem empty_1_v_thm (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (Arrow a (Arrow a ORDERING_TYPE)) (MAP_TYPE a b) mlmap.empty empty_1_v := by mc_saved

/- HOL4: (MAP_TYPE a b --> MAP_TYPE a c --> MAP_TYPE a b) diff diff_v -/
theorem diff_v_thm [Nonempty α] [Nonempty β] (a : α → v → Prop) (b : β → v → Prop) (c : γ → v → Prop) :
    Arrow (MAP_TYPE a b) (Arrow (MAP_TYPE a c) (MAP_TYPE a b)) mlmap.diff diff_v := by mc_saved

/- HOL4: NUM delta delta_v -/
theorem delta_v_thm :
    NUM balanced_map.delta delta_v := by mc_saved

/- HOL4: PRECONDITION (deletefindmin_side v14) ⊢ (Eq (BALANCED_MAP_TYPE a b) v14 --> PAIR_TYPE (PAIR_TYPE a b) (BALANCED_MAP_TYPE a b)) deleteFindMin deletefindmin_v -/
theorem deletefindmin_v_thm [Nonempty α] [Nonempty β] (a : α → v → Prop) (b : β → v → Prop)
    (v14 : balanced_map.Tree α β) (h : PRECONDITION (deletefindmin_side v14)) :
    Arrow (ml_translator.Eq (BALANCED_MAP_TYPE a b) v14) (PAIR_TYPE (PAIR_TYPE a b) (BALANCED_MAP_TYPE a b))
      balanced_map.deleteFindMin deletefindmin_v := by mc_saved

/- HOL4: PRECONDITION (deletefindmax_side v14) ⊢ (Eq (BALANCED_MAP_TYPE a b) v14 --> PAIR_TYPE (PAIR_TYPE a b) (BALANCED_MAP_TYPE a b)) deleteFindMax deletefindmax_v -/
theorem deletefindmax_v_thm [Nonempty α] [Nonempty β] (a : α → v → Prop) (b : β → v → Prop)
    (v14 : balanced_map.Tree α β) (h : PRECONDITION (deletefindmax_side v14)) :
    Arrow (ml_translator.Eq (BALANCED_MAP_TYPE a b) v14) (PAIR_TYPE (PAIR_TYPE a b) (BALANCED_MAP_TYPE a b))
      balanced_map.deleteFindMax deletefindmax_v := by mc_saved

/- HOL4: (MAP_TYPE a b --> a --> MAP_TYPE a b) delete delete_1_v_0 -/
theorem delete_1_v_thm [Nonempty α] [Nonempty β] (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (MAP_TYPE a b) (Arrow a (MAP_TYPE a b)) mlmap.delete delete_1_v_0 := by mc_saved

/- HOL4: ((b --> b --> ORDERING_TYPE) --> MAP_TYPE a b --> MAP_TYPE a b --> ORDERING_TYPE) compare compare_1_v_0 -/
theorem compare_1_v_thm (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (Arrow b (Arrow b ORDERING_TYPE)) (Arrow (MAP_TYPE a b) (Arrow (MAP_TYPE a b) ORDERING_TYPE))
      mlmap.compare compare_1_v_0 := by mc_saved

/- HOL4: (a --> b --> BALANCED_MAP_TYPE a b --> BALANCED_MAP_TYPE a b --> BALANCED_MAP_TYPE a b) bin bin_v -/
theorem bin_v_thm (a : α → v → Prop) (b : β → v → Prop) :
    Arrow a (Arrow b (Arrow (BALANCED_MAP_TYPE a b) (Arrow (BALANCED_MAP_TYPE a b) (BALANCED_MAP_TYPE a b))))
      balanced_map.bin bin_v := by mc_saved

/- HOL4: (a --> b --> BALANCED_MAP_TYPE a b --> BALANCED_MAP_TYPE a b --> BALANCED_MAP_TYPE a b) balanceR balancer_v -/
theorem balancer_v_thm (a : α → v → Prop) (b : β → v → Prop) :
    Arrow a (Arrow b (Arrow (BALANCED_MAP_TYPE a b) (Arrow (BALANCED_MAP_TYPE a b) (BALANCED_MAP_TYPE a b))))
      balanced_map.balanceR balancer_v := by mc_saved

/- HOL4: (a --> b --> BALANCED_MAP_TYPE a b --> BALANCED_MAP_TYPE a b --> BALANCED_MAP_TYPE a b) balanceL balancel_v -/
theorem balancel_v_thm (a : α → v → Prop) (b : β → v → Prop) :
    Arrow a (Arrow b (Arrow (BALANCED_MAP_TYPE a b) (Arrow (BALANCED_MAP_TYPE a b) (BALANCED_MAP_TYPE a b))))
      balanced_map.balanceL balancel_v := by mc_saved

/- HOL4: ((a --> b --> BOOL) --> MAP_TYPE a b --> BOOL) all all_1_v -/
theorem all_1_v_thm (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (Arrow a (Arrow b BOOL)) (Arrow (MAP_TYPE a b) BOOL) mlmap.all all_1_v := by mc_saved

end MapProg
