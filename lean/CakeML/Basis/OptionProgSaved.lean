import CakeML.Basis.OptionProg
import CakeML.Aux.MCUPartD.OptionCerts

namespace OptionProg
open HOL
open ml_translator hiding Eq And
open std_prelude

local infixr:55 " ⟶ " => ml_translator.Arrow

/- HOL4: PRECONDITION (IS_SOME v) ⇒ (Eq (OPTION_TYPE a) v --> a) THE the_v -/
theorem the_v_thm {α : Type} [Nonempty α]
    (a : α → semanticPrimitives.v → Prop)
    (v : Option α) :
    PRECONDITION (IS_SOME v) →
    (ml_translator.Eq (OPTION_TYPE a) v ⟶ a)
      HOL.THE the_v := by mcd_saved

/- HOL4: ((a --> b) --> OPTION_TYPE a --> OPTION_TYPE b) OPTION_MAP option_map_v -/
theorem option_map_v_thm {α β : Type} [Nonempty α] [Nonempty β]
    (a : α → semanticPrimitives.v → Prop) (b : β → semanticPrimitives.v → Prop) :
    ((a ⟶ b) ⟶ OPTION_TYPE a ⟶ OPTION_TYPE b)
      HOL.OPTION_MAP option_map_v := by mcd_saved

/- HOL4: ((b --> c --> a) --> OPTION_TYPE b --> OPTION_TYPE c --> OPTION_TYPE a) OPTION_MAP2 option_map2_v -/
theorem option_map2_v_thm {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ]
    (a : α → semanticPrimitives.v → Prop) (b : β → semanticPrimitives.v → Prop) (c : γ → semanticPrimitives.v → Prop) :
    ((b ⟶ c ⟶ a) ⟶ OPTION_TYPE b ⟶ OPTION_TYPE c ⟶ OPTION_TYPE a)
      HOL.OPTION_MAP2 option_map2_v := by mcd_saved

/- HOL4: (OPTION_TYPE (OPTION_TYPE a) --> OPTION_TYPE a) OPTION_JOIN option_join_v -/
theorem option_join_v_thm {α : Type} [Nonempty α]
    (a : α → semanticPrimitives.v → Prop) :
    (OPTION_TYPE (OPTION_TYPE a) ⟶ OPTION_TYPE a)
      HOL.OPTION_JOIN option_join_v := by mcd_saved

/- HOL4: ((b --> OPTION_TYPE a) --> OPTION_TYPE b --> OPTION_TYPE a) mapPartial mappartial_v -/
theorem mappartial_v_thm {α β : Type} [Nonempty α] [Nonempty β]
    (a : α → semanticPrimitives.v → Prop) (b : β → semanticPrimitives.v → Prop) :
    ((b ⟶ OPTION_TYPE a) ⟶ OPTION_TYPE b ⟶ OPTION_TYPE a)
      mloption.mapPartial mappartial_v := by mcd_saved

/- HOL4: (OPTION_TYPE a --> BOOL) IS_SOME is_some_v -/
theorem is_some_v_thm {α : Type} [Nonempty α]
    (a : α → semanticPrimitives.v → Prop) :
    (OPTION_TYPE a ⟶ BOOL)
      HOL.IS_SOME is_some_v := by mcd_saved

/- HOL4: (OPTION_TYPE a --> BOOL) IS_NONE is_none_v -/
theorem is_none_v_thm {α : Type} [Nonempty α]
    (a : α → semanticPrimitives.v → Prop) :
    (OPTION_TYPE a ⟶ BOOL)
      HOL.IS_NONE is_none_v := by mcd_saved

/- HOL4: (OPTION_TYPE a --> a --> a) getOpt getopt_v -/
theorem getopt_v_thm {α : Type} [Nonempty α]
    (a : α → semanticPrimitives.v → Prop) :
    (OPTION_TYPE a ⟶ a ⟶ a)
      mloption.getOpt getopt_v := by mcd_saved

/- HOL4: ((a --> BOOL) --> a --> OPTION_TYPE a) filter filter_v -/
theorem filter_v_thm {α : Type} [Nonempty α]
    (a : α → semanticPrimitives.v → Prop) :
    ((a ⟶ BOOL) ⟶ a ⟶ OPTION_TYPE a)
      mloption.filter filter_v := by mcd_saved

/- HOL4: ((b --> OPTION_TYPE a) --> (c --> OPTION_TYPE b) --> c --> OPTION_TYPE a) composePartial composepartial_v -/
theorem composepartial_v_thm {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ]
    (a : α → semanticPrimitives.v → Prop) (b : β → semanticPrimitives.v → Prop) (c : γ → semanticPrimitives.v → Prop) :
    ((b ⟶ OPTION_TYPE a) ⟶ (c ⟶ OPTION_TYPE b) ⟶ c ⟶ OPTION_TYPE a)
      mloption.composePartial composepartial_v := by mcd_saved

/- HOL4: ((b --> a) --> (c --> OPTION_TYPE b) --> c --> OPTION_TYPE a) compose compose_v -/
theorem compose_v_thm {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ]
    (a : α → semanticPrimitives.v → Prop) (b : β → semanticPrimitives.v → Prop) (c : γ → semanticPrimitives.v → Prop) :
    ((b ⟶ a) ⟶ (c ⟶ OPTION_TYPE b) ⟶ c ⟶ OPTION_TYPE a)
      mloption.compose compose_v := by mcd_saved

/- HOL4: ((a --> b --> ORDERING_TYPE) --> OPTION_TYPE a --> OPTION_TYPE b --> ORDERING_TYPE) compare compare_v -/
theorem compare_v_thm {α β : Type} [Nonempty α] [Nonempty β]
    (a : α → semanticPrimitives.v → Prop) (b : β → semanticPrimitives.v → Prop) :
    ((a ⟶ b ⟶ ORDERING_TYPE) ⟶ OPTION_TYPE a ⟶ OPTION_TYPE b ⟶ ORDERING_TYPE)
      mloption.compare compare_v := by mcd_saved

end OptionProg
