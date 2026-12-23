import CakeML.Translator.MlTranslatorDemo
import CakeML.Aux.MCUPartD.DemoCerts

namespace ml_translator_demo
open HOL
open ml_translator hiding Eq And

local infixr:55 " ⟶ " => ml_translator.Arrow

/- HOL4: ((a --> BOOL) --> LIST_TYPE a --> PAIR_TYPE (LIST_TYPE a) (LIST_TYPE a)) PARTITION partition_v -/
theorem partition_v_thm {α : Type} [Nonempty α]
    (a : α → semanticPrimitives.v → Prop) :
    ((a ⟶ BOOL) ⟶ LIST_TYPE a ⟶ PAIR_TYPE (LIST_TYPE a) (LIST_TYPE a))
      HOL.PARTITION partition_v := by mcd_saved

/- HOL4: ((a --> BOOL) --> LIST_TYPE a --> LIST_TYPE a --> LIST_TYPE a --> PAIR_TYPE (LIST_TYPE a) (LIST_TYPE a)) PART part_v -/
theorem part_v_thm {α : Type} [Nonempty α]
    (a : α → semanticPrimitives.v → Prop) :
    ((a ⟶ BOOL) ⟶ LIST_TYPE a ⟶ LIST_TYPE a ⟶ LIST_TYPE a ⟶ PAIR_TYPE (LIST_TYPE a) (LIST_TYPE a))
      HOL.PART part_v := by mcd_saved

end ml_translator_demo
