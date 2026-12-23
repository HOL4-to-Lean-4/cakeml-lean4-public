import CakeML.Basis.SetProg
import CakeML.Aux.MCUPartD.SetCerts

namespace SetProg
open HOL
open ml_translator hiding Eq And
open std_prelude
open MapProg (BALANCED_MAP_TYPE)

local infixr:55 " ⟶ " => ml_translator.Arrow

/- HOL4: (MLSET_TYPE a --> MLSET_TYPE a --> MLSET_TYPE a) mlset$union union_1_v_0 -/
theorem union_1_v_thm {α : Type} [Nonempty α]
    (a : α → semanticPrimitives.v → Prop) :
    (MLSET_TYPE a ⟶ MLSET_TYPE a ⟶ MLSET_TYPE a)
      mlset.union union_1_v_0 := by mcd_saved

/- HOL4: ((a --> c --> ORDERING_TYPE) --> OPTION_TYPE c --> OPTION_TYPE c --> BALANCED_MAP_TYPE a b --> BALANCED_MAP_TYPE a b)
  trim trim_v -/
theorem trim_v_thm {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ]
    (a : α → semanticPrimitives.v → Prop) (b : β → semanticPrimitives.v → Prop) (c : γ → semanticPrimitives.v → Prop) :
    ((a ⟶ c ⟶ ORDERING_TYPE) ⟶ OPTION_TYPE c ⟶ OPTION_TYPE c ⟶ BALANCED_MAP_TYPE a b ⟶ BALANCED_MAP_TYPE a b)
      balanced_map.trim trim_v := by mcd_saved

/- HOL4: ((a --> c --> ORDERING_TYPE) --> c --> c --> BALANCED_MAP_TYPE a b --> BALANCED_MAP_TYPE a b) trim_help_middle
  trim_help_middle_v -/
theorem trim_help_middle_v_thm {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ]
    (a : α → semanticPrimitives.v → Prop) (b : β → semanticPrimitives.v → Prop) (c : γ → semanticPrimitives.v → Prop) :
    ((a ⟶ c ⟶ ORDERING_TYPE) ⟶ c ⟶ c ⟶ BALANCED_MAP_TYPE a b ⟶ BALANCED_MAP_TYPE a b)
      balanced_map.trim_help_middle trim_help_middle_v := by mcd_saved

/- HOL4: ((a --> c --> ORDERING_TYPE) --> c --> BALANCED_MAP_TYPE a b --> BALANCED_MAP_TYPE a b) trim_help_lesser
  trim_help_lesser_v -/
theorem trim_help_lesser_v_thm {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ]
    (a : α → semanticPrimitives.v → Prop) (b : β → semanticPrimitives.v → Prop) (c : γ → semanticPrimitives.v → Prop) :
    ((a ⟶ c ⟶ ORDERING_TYPE) ⟶ c ⟶ BALANCED_MAP_TYPE a b ⟶ BALANCED_MAP_TYPE a b)
      balanced_map.trim_help_lesser trim_help_lesser_v := by mcd_saved

/- HOL4: ((a --> c --> ORDERING_TYPE) --> c --> BALANCED_MAP_TYPE a b --> BALANCED_MAP_TYPE a b) trim_help_greater
  trim_help_greater_v -/
theorem trim_help_greater_v_thm {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ]
    (a : α → semanticPrimitives.v → Prop) (b : β → semanticPrimitives.v → Prop) (c : γ → semanticPrimitives.v → Prop) :
    ((a ⟶ c ⟶ ORDERING_TYPE) ⟶ c ⟶ BALANCED_MAP_TYPE a b ⟶ BALANCED_MAP_TYPE a b)
      balanced_map.trim_help_greater trim_help_greater_v := by mcd_saved

/- HOL4: ((b --> a) --> (a --> a --> ORDERING_TYPE) --> MLSET_TYPE b --> MLSET_TYPE a) mlset$translate translate_1_v -/
theorem translate_1_v_thm {α β : Type} [Nonempty α] [Nonempty β]
    (a : α → semanticPrimitives.v → Prop) (b : β → semanticPrimitives.v → Prop) :
    ((b ⟶ a) ⟶ (a ⟶ a ⟶ ORDERING_TYPE) ⟶ MLSET_TYPE b ⟶ MLSET_TYPE a)
      mlset.translate translate_1_v := by mcd_saved

/- HOL4: (MLSET_TYPE a --> LIST_TYPE a) mlset$toList tolist_v -/
theorem tolist_v_thm {α : Type} [Nonempty α]
    (a : α → semanticPrimitives.v → Prop) :
    (MLSET_TYPE a ⟶ LIST_TYPE a)
      mlset.toList tolist_v := by mcd_saved

/- HOL4: (BALANCED_MAP_TYPE a b --> LIST_TYPE (PAIR_TYPE a b)) toAscList toasclist_v -/
theorem toasclist_v_thm {α β : Type} [Nonempty α] [Nonempty β]
    (a : α → semanticPrimitives.v → Prop) (b : β → semanticPrimitives.v → Prop) :
    (BALANCED_MAP_TYPE a b ⟶ LIST_TYPE (PAIR_TYPE a b))
      balanced_map.toAscList toasclist_v := by mcd_saved

/- HOL4: ((a --> b --> ORDERING_TYPE) --> (c --> d --> BOOL) --> BALANCED_MAP_TYPE a c --> BALANCED_MAP_TYPE b d --> BOOL)
  submap' submap'_v -/
theorem submap'_v_thm {α β γ δ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] [Nonempty δ]
    (a : α → semanticPrimitives.v → Prop) (b : β → semanticPrimitives.v → Prop) (c : γ → semanticPrimitives.v → Prop) (d : δ → semanticPrimitives.v → Prop) :
    ((a ⟶ b ⟶ ORDERING_TYPE) ⟶ (c ⟶ d ⟶ BOOL) ⟶ BALANCED_MAP_TYPE a c ⟶ BALANCED_MAP_TYPE b d ⟶ BOOL)
      balanced_map.submap' submap'_v := by mcd_saved

/- HOL4: ((c --> a --> ORDERING_TYPE) --> c --> BALANCED_MAP_TYPE a b -->
 PAIR_TYPE (BALANCED_MAP_TYPE a b) (PAIR_TYPE (OPTION_TYPE b) (BALANCED_MAP_TYPE a b))) splitLookup splitlookup_v -/
theorem splitlookup_v_thm {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ]
    (a : α → semanticPrimitives.v → Prop) (b : β → semanticPrimitives.v → Prop) (c : γ → semanticPrimitives.v → Prop) :
    ((c ⟶ a ⟶ ORDERING_TYPE) ⟶ c ⟶ BALANCED_MAP_TYPE a b ⟶ PAIR_TYPE (BALANCED_MAP_TYPE a b) (PAIR_TYPE (OPTION_TYPE b) (BALANCED_MAP_TYPE a b)))
      balanced_map.splitLookup splitlookup_v := by mcd_saved

/- HOL4: (MLSET_TYPE a --> NUM) mlset$size size_1_v_0 -/
theorem size_1_v_thm {α : Type} [Nonempty α]
    (a : α → semanticPrimitives.v → Prop) :
    (MLSET_TYPE a ⟶ NUM)
      mlset.size size_1_v_0 := by mcd_saved

/- HOL4: ((a --> a --> ORDERING_TYPE) --> a --> MLSET_TYPE a) mlset$singleton singleton_1_v_0 -/
theorem singleton_1_v_thm {α : Type} [Nonempty α]
    (a : α → semanticPrimitives.v → Prop) :
    ((a ⟶ a ⟶ ORDERING_TYPE) ⟶ a ⟶ MLSET_TYPE a)
      mlset.singleton singleton_1_v_0 := by mcd_saved

/- HOL4: NUM ratio ratio_v -/
theorem ratio_v_thm :
    NUM
      balanced_map.ratio ratio_v := by mcd_saved

/- HOL4: (MLSET_TYPE a --> BOOL) mlset$null null_1_v_0 -/
theorem null_1_v_thm {α : Type} [Nonempty α]
    (a : α → semanticPrimitives.v → Prop) :
    (MLSET_TYPE a ⟶ BOOL)
      mlset.null null_1_v_0 := by mcd_saved

/- HOL4: (a --> MLSET_TYPE a --> BOOL) mlset$member member_1_v_0 -/
theorem member_1_v_thm {α : Type} [Nonempty α]
    (a : α → semanticPrimitives.v → Prop) :
    (a ⟶ MLSET_TYPE a ⟶ BOOL)
      mlset.member member_1_v_0 := by mcd_saved

/- HOL4: ((a --> a) --> MLSET_TYPE a --> MLSET_TYPE a) mlset$map map_1_v -/
theorem map_1_v_thm {α : Type} [Nonempty α]
    (a : α → semanticPrimitives.v → Prop) :
    ((a ⟶ a) ⟶ MLSET_TYPE a ⟶ MLSET_TYPE a)
      mlset.map map_1_v := by mcd_saved

/- HOL4: ((b --> c --> ORDERING_TYPE) --> b --> BALANCED_MAP_TYPE c a --> OPTION_TYPE a) lookup lookup_1_v -/
theorem lookup_1_v_thm {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ]
    (a : α → semanticPrimitives.v → Prop) (b : β → semanticPrimitives.v → Prop) (c : γ → semanticPrimitives.v → Prop) :
    ((b ⟶ c ⟶ ORDERING_TYPE) ⟶ b ⟶ BALANCED_MAP_TYPE c a ⟶ OPTION_TYPE a)
      balanced_map.lookup lookup_1_v := by mcd_saved

/- HOL4: (a --> b --> BALANCED_MAP_TYPE a b --> BALANCED_MAP_TYPE a b --> BALANCED_MAP_TYPE a b) link link_v -/
theorem link_v_thm {α β : Type} [Nonempty α] [Nonempty β]
    (a : α → semanticPrimitives.v → Prop) (b : β → semanticPrimitives.v → Prop) :
    (a ⟶ b ⟶ BALANCED_MAP_TYPE a b ⟶ BALANCED_MAP_TYPE a b ⟶ BALANCED_MAP_TYPE a b)
      balanced_map.link link_v := by mcd_saved

/- HOL4: (BALANCED_MAP_TYPE a b --> BALANCED_MAP_TYPE a b --> BALANCED_MAP_TYPE a b) link2 link2_v -/
theorem link2_v_thm {α β : Type} [Nonempty α] [Nonempty β]
    (a : α → semanticPrimitives.v → Prop) (b : β → semanticPrimitives.v → Prop) :
    (BALANCED_MAP_TYPE a b ⟶ BALANCED_MAP_TYPE a b ⟶ BALANCED_MAP_TYPE a b)
      balanced_map.link2 link2_v := by mcd_saved

/- HOL4: (MLSET_TYPE a --> MLSET_TYPE a --> BOOL) mlset$isSubset issubset_v -/
theorem issubset_v_thm {α : Type} [Nonempty α]
    (a : α → semanticPrimitives.v → Prop) :
    (MLSET_TYPE a ⟶ MLSET_TYPE a ⟶ BOOL)
      mlset.isSubset issubset_v := by mcd_saved

/- HOL4: ((a --> b --> ORDERING_TYPE) --> (c --> d --> BOOL) --> BALANCED_MAP_TYPE a c --> BALANCED_MAP_TYPE b d --> BOOL)
  isSubmapOfBy issubmapofby_v -/
theorem issubmapofby_v_thm {α β γ δ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] [Nonempty δ]
    (a : α → semanticPrimitives.v → Prop) (b : β → semanticPrimitives.v → Prop) (c : γ → semanticPrimitives.v → Prop) (d : δ → semanticPrimitives.v → Prop) :
    ((a ⟶ b ⟶ ORDERING_TYPE) ⟶ (c ⟶ d ⟶ BOOL) ⟶ BALANCED_MAP_TYPE a c ⟶ BALANCED_MAP_TYPE b d ⟶ BOOL)
      balanced_map.isSubmapOfBy issubmapofby_v := by mcd_saved

/- HOL4: [EqualityType c] ⊢ ((a --> b --> ORDERING_TYPE) --> BALANCED_MAP_TYPE a c --> BALANCED_MAP_TYPE b c --> BOOL) isSubmapOf issubmapof_v -/
theorem issubmapof_v_thm {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ]
    (a : α → semanticPrimitives.v → Prop) (b : β → semanticPrimitives.v → Prop) (c : γ → semanticPrimitives.v → Prop) :
    EqualityType c →
    ((a ⟶ b ⟶ ORDERING_TYPE) ⟶ BALANCED_MAP_TYPE a c ⟶ BALANCED_MAP_TYPE b c ⟶ BOOL)
      balanced_map.isSubmapOf issubmapof_v := by mcd_saved

/- HOL4: ((a --> a --> ORDERING_TYPE) --> a --> b --> BALANCED_MAP_TYPE a b --> BALANCED_MAP_TYPE a b) insertR insertr_v -/
theorem insertr_v_thm {α β : Type} [Nonempty α] [Nonempty β]
    (a : α → semanticPrimitives.v → Prop) (b : β → semanticPrimitives.v → Prop) :
    ((a ⟶ a ⟶ ORDERING_TYPE) ⟶ a ⟶ b ⟶ BALANCED_MAP_TYPE a b ⟶ BALANCED_MAP_TYPE a b)
      balanced_map.insertR insertr_v := by mcd_saved

/- HOL4: (a --> b --> BALANCED_MAP_TYPE a b --> BALANCED_MAP_TYPE a b) insertMin insertmin_v -/
theorem insertmin_v_thm {α β : Type} [Nonempty α] [Nonempty β]
    (a : α → semanticPrimitives.v → Prop) (b : β → semanticPrimitives.v → Prop) :
    (a ⟶ b ⟶ BALANCED_MAP_TYPE a b ⟶ BALANCED_MAP_TYPE a b)
      balanced_map.insertMin insertmin_v := by mcd_saved

/- HOL4: (a --> b --> BALANCED_MAP_TYPE a b --> BALANCED_MAP_TYPE a b) insertMax insertmax_v -/
theorem insertmax_v_thm {α β : Type} [Nonempty α] [Nonempty β]
    (a : α → semanticPrimitives.v → Prop) (b : β → semanticPrimitives.v → Prop) :
    (a ⟶ b ⟶ BALANCED_MAP_TYPE a b ⟶ BALANCED_MAP_TYPE a b)
      balanced_map.insertMax insertmax_v := by mcd_saved

/- HOL4: (a --> MLSET_TYPE a --> MLSET_TYPE a) mlset$insert insert_1_v_0 -/
theorem insert_1_v_thm {α : Type} [Nonempty α]
    (a : α → semanticPrimitives.v → Prop) :
    (a ⟶ MLSET_TYPE a ⟶ MLSET_TYPE a)
      mlset.insert insert_1_v_0 := by mcd_saved

/- HOL4: ((a --> a --> ORDERING_TYPE) --> (a --> b --> b --> b) --> OPTION_TYPE a --> OPTION_TYPE a --> BALANCED_MAP_TYPE a b -->
 BALANCED_MAP_TYPE a b --> BALANCED_MAP_TYPE a b) hedgeUnionWithKey hedgeunionwithkey_v -/
theorem hedgeunionwithkey_v_thm {α β : Type} [Nonempty α] [Nonempty β]
    (a : α → semanticPrimitives.v → Prop) (b : β → semanticPrimitives.v → Prop) :
    ((a ⟶ a ⟶ ORDERING_TYPE) ⟶ (a ⟶ b ⟶ b ⟶ b) ⟶ OPTION_TYPE a ⟶ OPTION_TYPE a ⟶ BALANCED_MAP_TYPE a b ⟶ BALANCED_MAP_TYPE a b ⟶ BALANCED_MAP_TYPE a b)
      balanced_map.hedgeUnionWithKey hedgeunionwithkey_v := by mcd_saved

/- HOL4: ((a --> a --> ORDERING_TYPE) --> OPTION_TYPE a --> OPTION_TYPE a --> BALANCED_MAP_TYPE a b --> BALANCED_MAP_TYPE a b -->
 BALANCED_MAP_TYPE a b) hedgeUnion hedgeunion_v -/
theorem hedgeunion_v_thm {α β : Type} [Nonempty α] [Nonempty β]
    (a : α → semanticPrimitives.v → Prop) (b : β → semanticPrimitives.v → Prop) :
    ((a ⟶ a ⟶ ORDERING_TYPE) ⟶ OPTION_TYPE a ⟶ OPTION_TYPE a ⟶ BALANCED_MAP_TYPE a b ⟶ BALANCED_MAP_TYPE a b ⟶ BALANCED_MAP_TYPE a b)
      balanced_map.hedgeUnion hedgeunion_v := by mcd_saved

/- HOL4: (BALANCED_MAP_TYPE a b --> BALANCED_MAP_TYPE a b --> BALANCED_MAP_TYPE a b) glue glue_v -/
theorem glue_v_thm {α β : Type} [Nonempty α] [Nonempty β]
    (a : α → semanticPrimitives.v → Prop) (b : β → semanticPrimitives.v → Prop) :
    (BALANCED_MAP_TYPE a b ⟶ BALANCED_MAP_TYPE a b ⟶ BALANCED_MAP_TYPE a b)
      balanced_map.glue glue_v := by mcd_saved

/- HOL4: ((a --> a --> ORDERING_TYPE) --> LIST_TYPE a --> MLSET_TYPE a) mlset$fromList fromlist_v_0 -/
theorem fromlist_v_thm {α : Type} [Nonempty α]
    (a : α → semanticPrimitives.v → Prop) :
    ((a ⟶ a ⟶ ORDERING_TYPE) ⟶ LIST_TYPE a ⟶ MLSET_TYPE a)
      mlset.fromList fromlist_v_0 := by mcd_saved

/- HOL4: ((b --> c --> a --> a) --> a --> BALANCED_MAP_TYPE b c --> a) foldrWithKey foldrwithkey_v -/
theorem foldrwithkey_v_thm {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ]
    (a : α → semanticPrimitives.v → Prop) (b : β → semanticPrimitives.v → Prop) (c : γ → semanticPrimitives.v → Prop) :
    ((b ⟶ c ⟶ a ⟶ a) ⟶ a ⟶ BALANCED_MAP_TYPE b c ⟶ a)
      balanced_map.foldrWithKey foldrwithkey_v := by mcd_saved

/- HOL4: ((b --> a --> b) --> b --> LIST_TYPE a --> b) FOLDL foldl_1_v -/
theorem foldl_1_v_thm {α β : Type} [Nonempty α] [Nonempty β]
    (a : α → semanticPrimitives.v → Prop) (b : β → semanticPrimitives.v → Prop) :
    ((b ⟶ a ⟶ b) ⟶ b ⟶ LIST_TYPE a ⟶ b)
      HOL.FOLDL foldl_1_v := by mcd_saved

/- HOL4: ((b --> a --> a) --> a --> MLSET_TYPE b --> a) mlset$fold fold_v -/
theorem fold_v_thm {α β : Type} [Nonempty α] [Nonempty β]
    (a : α → semanticPrimitives.v → Prop) (b : β → semanticPrimitives.v → Prop) :
    ((b ⟶ a ⟶ a) ⟶ a ⟶ MLSET_TYPE b ⟶ a)
      mlset.fold fold_v := by mcd_saved

/- HOL4: ((a --> b --> BOOL) --> BALANCED_MAP_TYPE a b --> BALANCED_MAP_TYPE a b) filterWithKey filterwithkey_v -/
theorem filterwithkey_v_thm {α β : Type} [Nonempty α] [Nonempty β]
    (a : α → semanticPrimitives.v → Prop) (b : β → semanticPrimitives.v → Prop) :
    ((a ⟶ b ⟶ BOOL) ⟶ BALANCED_MAP_TYPE a b ⟶ BALANCED_MAP_TYPE a b)
      balanced_map.filterWithKey filterwithkey_v := by mcd_saved

/- HOL4: ((a --> c --> ORDERING_TYPE) --> OPTION_TYPE c --> BALANCED_MAP_TYPE a b --> BALANCED_MAP_TYPE a b) filterLt filterlt_v -/
theorem filterlt_v_thm {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ]
    (a : α → semanticPrimitives.v → Prop) (b : β → semanticPrimitives.v → Prop) (c : γ → semanticPrimitives.v → Prop) :
    ((a ⟶ c ⟶ ORDERING_TYPE) ⟶ OPTION_TYPE c ⟶ BALANCED_MAP_TYPE a b ⟶ BALANCED_MAP_TYPE a b)
      balanced_map.filterLt filterlt_v := by mcd_saved

/- HOL4: ((a --> c --> ORDERING_TYPE) --> c --> BALANCED_MAP_TYPE a b --> BALANCED_MAP_TYPE a b) filterLt_help filterlt_help_v -/
theorem filterlt_help_v_thm {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ]
    (a : α → semanticPrimitives.v → Prop) (b : β → semanticPrimitives.v → Prop) (c : γ → semanticPrimitives.v → Prop) :
    ((a ⟶ c ⟶ ORDERING_TYPE) ⟶ c ⟶ BALANCED_MAP_TYPE a b ⟶ BALANCED_MAP_TYPE a b)
      balanced_map.filterLt_help filterlt_help_v := by mcd_saved

/- HOL4: ((c --> a --> ORDERING_TYPE) --> OPTION_TYPE c --> BALANCED_MAP_TYPE a b --> BALANCED_MAP_TYPE a b) filterGt filtergt_v -/
theorem filtergt_v_thm {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ]
    (a : α → semanticPrimitives.v → Prop) (b : β → semanticPrimitives.v → Prop) (c : γ → semanticPrimitives.v → Prop) :
    ((c ⟶ a ⟶ ORDERING_TYPE) ⟶ OPTION_TYPE c ⟶ BALANCED_MAP_TYPE a b ⟶ BALANCED_MAP_TYPE a b)
      balanced_map.filterGt filtergt_v := by mcd_saved

/- HOL4: ((c --> a --> ORDERING_TYPE) --> c --> BALANCED_MAP_TYPE a b --> BALANCED_MAP_TYPE a b) filterGt_help filtergt_help_v -/
theorem filtergt_help_v_thm {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ]
    (a : α → semanticPrimitives.v → Prop) (b : β → semanticPrimitives.v → Prop) (c : γ → semanticPrimitives.v → Prop) :
    ((c ⟶ a ⟶ ORDERING_TYPE) ⟶ c ⟶ BALANCED_MAP_TYPE a b ⟶ BALANCED_MAP_TYPE a b)
      balanced_map.filterGt_help filtergt_help_v := by mcd_saved

/- HOL4: ((a --> BOOL) --> MLSET_TYPE a --> MLSET_TYPE a) mlset$filter filter_1_v -/
theorem filter_1_v_thm {α : Type} [Nonempty α]
    (a : α → semanticPrimitives.v → Prop) :
    ((a ⟶ BOOL) ⟶ MLSET_TYPE a ⟶ MLSET_TYPE a)
      mlset.filter filter_1_v := by mcd_saved

/- HOL4: ((a --> BOOL) --> MLSET_TYPE a --> BOOL) mlset$exists exists_1_v_0 -/
theorem exists_1_v_thm {α : Type} [Nonempty α]
    (a : α → semanticPrimitives.v → Prop) :
    ((a ⟶ BOOL) ⟶ MLSET_TYPE a ⟶ BOOL)
      mlset.exists exists_1_v_0 := by mcd_saved

/- HOL4: ((a --> b --> BOOL) --> BALANCED_MAP_TYPE a b --> BOOL) every every_1_v -/
theorem every_1_v_thm {α β : Type} [Nonempty α] [Nonempty β]
    (a : α → semanticPrimitives.v → Prop) (b : β → semanticPrimitives.v → Prop) :
    ((a ⟶ b ⟶ BOOL) ⟶ BALANCED_MAP_TYPE a b ⟶ BOOL)
      balanced_map.every every_1_v := by mcd_saved

/- HOL4: ((a --> a --> ORDERING_TYPE) --> MLSET_TYPE a) mlset$empty empty_1_v_0 -/
theorem empty_1_v_thm {α : Type} [Nonempty α]
    (a : α → semanticPrimitives.v → Prop) :
    ((a ⟶ a ⟶ ORDERING_TYPE) ⟶ MLSET_TYPE a)
      mlset.empty empty_1_v_0 := by mcd_saved

/- HOL4: NUM delta delta_v -/
theorem delta_v_thm :
    NUM
      balanced_map.delta delta_v := by mcd_saved

/- HOL4: [PRECONDITION (deletefindmin_side v14)] ⊢ (Eq (BALANCED_MAP_TYPE a b) v14 --> PAIR_TYPE (PAIR_TYPE a b) (BALANCED_MAP_TYPE a b)) deleteFindMin deletefindmin_v -/
theorem deletefindmin_v_thm {α β : Type} [Nonempty α] [Nonempty β]
    (a : α → semanticPrimitives.v → Prop) (b : β → semanticPrimitives.v → Prop)
    (v14 : balanced_map.Tree α β) :
    PRECONDITION (deletefindmin_side v14) →
    (ml_translator.Eq (BALANCED_MAP_TYPE a b) v14 ⟶ PAIR_TYPE (PAIR_TYPE a b) (BALANCED_MAP_TYPE a b))
      balanced_map.deleteFindMin deletefindmin_v := by mcd_saved

/- HOL4: [PRECONDITION (deletefindmax_side v14)] ⊢ (Eq (BALANCED_MAP_TYPE a b) v14 --> PAIR_TYPE (PAIR_TYPE a b) (BALANCED_MAP_TYPE a b)) deleteFindMax deletefindmax_v -/
theorem deletefindmax_v_thm {α β : Type} [Nonempty α] [Nonempty β]
    (a : α → semanticPrimitives.v → Prop) (b : β → semanticPrimitives.v → Prop)
    (v14 : balanced_map.Tree α β) :
    PRECONDITION (deletefindmax_side v14) →
    (ml_translator.Eq (BALANCED_MAP_TYPE a b) v14 ⟶ PAIR_TYPE (PAIR_TYPE a b) (BALANCED_MAP_TYPE a b))
      balanced_map.deleteFindMax deletefindmax_v := by mcd_saved

/- HOL4: (a --> MLSET_TYPE a --> MLSET_TYPE a) mlset$delete delete_1_v_0 -/
theorem delete_1_v_thm {α : Type} [Nonempty α]
    (a : α → semanticPrimitives.v → Prop) :
    (a ⟶ MLSET_TYPE a ⟶ MLSET_TYPE a)
      mlset.delete delete_1_v_0 := by mcd_saved

/- HOL4: (MLSET_TYPE a --> MLSET_TYPE a --> ORDERING_TYPE) mlset$compare compare_1_v_0 -/
theorem compare_1_v_thm {α : Type} [Nonempty α]
    (a : α → semanticPrimitives.v → Prop) :
    (MLSET_TYPE a ⟶ MLSET_TYPE a ⟶ ORDERING_TYPE)
      mlset.compare compare_1_v_0 := by mcd_saved

/- HOL4: (a --> b --> BALANCED_MAP_TYPE a b --> BALANCED_MAP_TYPE a b --> BALANCED_MAP_TYPE a b) bin bin_v -/
theorem bin_v_thm {α β : Type} [Nonempty α] [Nonempty β]
    (a : α → semanticPrimitives.v → Prop) (b : β → semanticPrimitives.v → Prop) :
    (a ⟶ b ⟶ BALANCED_MAP_TYPE a b ⟶ BALANCED_MAP_TYPE a b ⟶ BALANCED_MAP_TYPE a b)
      balanced_map.bin bin_v := by mcd_saved

/- HOL4: (a --> b --> BALANCED_MAP_TYPE a b --> BALANCED_MAP_TYPE a b --> BALANCED_MAP_TYPE a b) balanceR balancer_v -/
theorem balancer_v_thm {α β : Type} [Nonempty α] [Nonempty β]
    (a : α → semanticPrimitives.v → Prop) (b : β → semanticPrimitives.v → Prop) :
    (a ⟶ b ⟶ BALANCED_MAP_TYPE a b ⟶ BALANCED_MAP_TYPE a b ⟶ BALANCED_MAP_TYPE a b)
      balanced_map.balanceR balancer_v := by mcd_saved

/- HOL4: (a --> b --> BALANCED_MAP_TYPE a b --> BALANCED_MAP_TYPE a b --> BALANCED_MAP_TYPE a b) balanceL balancel_v -/
theorem balancel_v_thm {α β : Type} [Nonempty α] [Nonempty β]
    (a : α → semanticPrimitives.v → Prop) (b : β → semanticPrimitives.v → Prop) :
    (a ⟶ b ⟶ BALANCED_MAP_TYPE a b ⟶ BALANCED_MAP_TYPE a b ⟶ BALANCED_MAP_TYPE a b)
      balanced_map.balanceL balancel_v := by mcd_saved

/- HOL4: ((a --> BOOL) --> MLSET_TYPE a --> BOOL) mlset$all all_1_v -/
theorem all_1_v_thm {α : Type} [Nonempty α]
    (a : α → semanticPrimitives.v → Prop) :
    ((a ⟶ BOOL) ⟶ MLSET_TYPE a ⟶ BOOL)
      mlset.all all_1_v := by mcd_saved

end SetProg
