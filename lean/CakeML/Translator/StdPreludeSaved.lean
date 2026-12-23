import CakeML.Translator.StdPrelude
import CakeML.Aux.MCUPartD.PreludeCerts

namespace std_prelude
open HOL
open ml_translator hiding Eq And

local infixr:55 " ⟶ " => ml_translator.Arrow

/- HOL4: [IS_SOME (OWHILE p g x)] ⊢ (Eq (a --> BOOL) p --> Eq (a --> a) g --> Eq a x --> a) WHILE while_1_v -/
theorem while_1_v_thm {α : Type} [Nonempty α]
    (a : α → semanticPrimitives.v → Prop)
    (p : α → Prop) (g : α → α) (x : α) :
    IS_SOME (OWHILE p g x) →
    (ml_translator.Eq (a ⟶ BOOL) p ⟶ ml_translator.Eq (a ⟶ a) g ⟶ ml_translator.Eq a x ⟶ a)
      HOL.WHILE while_1_v := by mcd_saved

/- HOL4: [EqualityType a] ⊢ (a --> b --> (a --> b) --> a --> b) UPDATE update_v -/
theorem update_v_thm {α β : Type} [Nonempty α] [Nonempty β]
    (a : α → semanticPrimitives.v → Prop) (b : β → semanticPrimitives.v → Prop) :
    EqualityType a →
    (a ⟶ b ⟶ (a ⟶ b) ⟶ a ⟶ b)
      HOL.UPDATE update_v := by mcd_saved

/- HOL4: ((a --> b --> c) --> PAIR_TYPE a b --> c) UNCURRY uncurry_v -/
theorem uncurry_v_thm {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ]
    (a : α → semanticPrimitives.v → Prop) (b : β → semanticPrimitives.v → Prop) (c : γ → semanticPrimitives.v → Prop) :
    ((a ⟶ b ⟶ c) ⟶ PAIR_TYPE a b ⟶ c)
      HOL.UNCURRY uncurry_v := by mcd_saved

/- HOL4: (PAIR_TYPE a b --> b) SND snd_v -/
theorem snd_v_thm {α β : Type} [Nonempty α] [Nonempty β]
    (a : α → semanticPrimitives.v → Prop) (b : β → semanticPrimitives.v → Prop) :
    (PAIR_TYPE a b ⟶ b)
      Prod.snd snd_v := by mcd_saved

/- HOL4: (NUM --> NUM) PRE pre_v -/
theorem pre_v_thm :
    (NUM ⟶ NUM)
      HOL.PRE pre_v := by mcd_saved

/- HOL4: [IS_SOME (OWHILE p g x)] ⊢ (Eq (a --> BOOL) p --> Eq (a --> a) g --> Eq a x --> OPTION_TYPE a) OWHILE owhile_v -/
theorem owhile_v_thm {α : Type} [Nonempty α]
    (a : α → semanticPrimitives.v → Prop)
    (p : α → Prop) (g : α → α) (x : α) :
    IS_SOME (OWHILE p g x) →
    (ml_translator.Eq (a ⟶ BOOL) p ⟶ ml_translator.Eq (a ⟶ a) g ⟶ ml_translator.Eq a x ⟶ OPTION_TYPE a)
      HOL.OWHILE owhile_v := by mcd_saved

/- HOL4: (NUM --> BOOL) ODD odd_v -/
theorem odd_v_thm :
    (NUM ⟶ BOOL)
      HOL.ODD odd_v := by mcd_saved

/- HOL4: ((c --> b) --> (a --> c) --> a --> b) $o o_1_v -/
theorem o_1_v_thm {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ]
    (a : α → semanticPrimitives.v → Prop) (b : β → semanticPrimitives.v → Prop) (c : γ → semanticPrimitives.v → Prop) :
    ((c ⟶ b) ⟶ (a ⟶ c) ⟶ a ⟶ b)
      Function.comp o_1_v := by mcd_saved

/- HOL4: (NUM --> NUM --> NUM) MIN min_v -/
theorem min_v_thm :
    (NUM ⟶ NUM ⟶ NUM)
      HOL.MIN min_v := by mcd_saved

/- HOL4: (NUM --> NUM --> NUM) MAX max_v -/
theorem max_v_thm :
    (NUM ⟶ NUM ⟶ NUM)
      HOL.MAX max_v := by mcd_saved

/- HOL4: PRECONDITION (v3 ≠ ∅) ⇒ (Eq (NUM --> BOOL) v3 --> NUM) $LEAST least_v -/
theorem least_v_thm (v3 : Nat → Prop) :
    PRECONDITION (v3 ≠ HOL.EMPTY) →
    (ml_translator.Eq (NUM ⟶ BOOL) v3 ⟶ NUM)
      HOL.LEAST least_v := by mcd_saved

/- HOL4: (a --> b --> a) K k_v -/
theorem k_v_thm {α β : Type} [Nonempty α] [Nonempty β]
    (a : α → semanticPrimitives.v → Prop) (b : β → semanticPrimitives.v → Prop) :
    (a ⟶ b ⟶ a)
      HOL.K k_v := by mcd_saved

/- HOL4: (a --> a) I i_v -/
theorem i_v_thm {α : Type} [Nonempty α]
    (a : α → semanticPrimitives.v → Prop) :
    (a ⟶ a)
      HOL.I i_v := by mcd_saved

/- HOL4: ((a --> a) --> NUM --> a --> a) FUNPOW funpow_v -/
theorem funpow_v_thm {α : Type} [Nonempty α]
    (a : α → semanticPrimitives.v → Prop) :
    ((a ⟶ a) ⟶ NUM ⟶ a ⟶ a)
      HOL.FUNPOW funpow_v := by mcd_saved

/- HOL4: (PAIR_TYPE a b --> a) FST fst_v -/
theorem fst_v_thm {α β : Type} [Nonempty α] [Nonempty β]
    (a : α → semanticPrimitives.v → Prop) (b : β → semanticPrimitives.v → Prop) :
    (PAIR_TYPE a b ⟶ a)
      Prod.fst fst_v := by mcd_saved

/- HOL4: (NUM --> NUM --> NUM --> NUM) EXP_AUX exp_aux_v -/
theorem exp_aux_v_thm :
    (NUM ⟶ NUM ⟶ NUM ⟶ NUM)
      EXP_AUX exp_aux_v := by mcd_saved

/- HOL4: (NUM --> NUM --> NUM) $** exp_1_v -/
theorem exp_1_v_thm :
    (NUM ⟶ NUM ⟶ NUM)
      (fun m n : Nat => m ^ n) exp_1_v := by mcd_saved

/- HOL4: (NUM --> BOOL) EVEN even_v -/
theorem even_v_thm :
    (NUM ⟶ BOOL)
      HOL.EVEN even_v := by mcd_saved

/- HOL4: ((PAIR_TYPE a b --> c) --> a --> b --> c) CURRY curry_v -/
theorem curry_v_thm {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ]
    (a : α → semanticPrimitives.v → Prop) (b : β → semanticPrimitives.v → Prop) (c : γ → semanticPrimitives.v → Prop) :
    ((PAIR_TYPE a b ⟶ c) ⟶ a ⟶ b ⟶ c)
      HOL.CURRY curry_v := by mcd_saved

/- HOL4: ((a --> b --> c) --> b --> a --> c) flip c_v -/
theorem c_v_thm {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ]
    (a : α → semanticPrimitives.v → Prop) (b : β → semanticPrimitives.v → Prop) (c : γ → semanticPrimitives.v → Prop) :
    ((a ⟶ b ⟶ c) ⟶ b ⟶ a ⟶ c)
      HOL.C c_v := by mcd_saved

/- HOL4: (APP_LIST_TYPE a --> LIST_TYPE a) append append_v -/
theorem append_v_thm {α : Type} [Nonempty α]
    (a : α → semanticPrimitives.v → Prop) :
    (APP_LIST_TYPE a ⟶ LIST_TYPE a)
      misc.append append_v := by mcd_saved

/- HOL4: (APP_LIST_TYPE a --> LIST_TYPE a --> LIST_TYPE a) append_aux append_aux_v -/
theorem append_aux_v_thm {α : Type} [Nonempty α]
    (a : α → semanticPrimitives.v → Prop) :
    (APP_LIST_TYPE a ⟶ LIST_TYPE a ⟶ LIST_TYPE a)
      misc.append_aux append_aux_v := by mcd_saved

end std_prelude

/- HOL4: ABS_DIFF n m = if n < m then m - n else n - m -/
def HOL.ABS_DIFF (n m : Nat) : Nat := if n < m then m - n else n - m

namespace std_prelude
open HOL
open ml_translator hiding Eq And
local infixr:55 " ⟶ " => ml_translator.Arrow

/- HOL4: (NUM --> NUM --> NUM) ABS_DIFF abs_diff_v -/
theorem abs_diff_v_thm :
    (NUM ⟶ NUM ⟶ NUM)
      HOL.ABS_DIFF abs_diff_v := by mcd_saved

end std_prelude
