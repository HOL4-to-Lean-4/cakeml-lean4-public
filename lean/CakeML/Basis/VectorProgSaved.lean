import CakeML.Basis.VectorProg
import CakeML.Aux.MCUPartD.VectorCerts

namespace VectorProg
open HOL
open ml_translator hiding Eq And
open std_prelude

local infixr:55 " ⟶ " => ml_translator.Arrow

/- HOL4: [PRECONDITION (v2 + v3 ≤ length v1)] ⊢ (Eq (VECTOR_TYPE a) v1 --> Eq NUM v2 --> Eq NUM v3 --> VECTOR_TYPE a) subvector vector_subvector_v -/
theorem vector_subvector_v_thm {α : Type} [Nonempty α]
    (a : α → semanticPrimitives.v → Prop)
    (v1 : regexp_compiler.vector α) (v2 v3 : Nat) :
    PRECONDITION (v2 + v3 ≤ regexp_compiler.length v1) →
    (ml_translator.Eq (VECTOR_TYPE a) v1 ⟶ ml_translator.Eq NUM v2 ⟶ ml_translator.Eq NUM v3 ⟶ VECTOR_TYPE a)
      mlvector.subvector vector_subvector_v := by mcd_saved

/- HOL4: [PRECONDITION (v2 < length v1)] ⊢ (Eq (VECTOR_TYPE a) v1 --> Eq NUM v2 --> a) sub vector_sub_v -/
theorem vector_sub_v_thm {α : Type} [Nonempty α]
    (a : α → semanticPrimitives.v → Prop)
    (v1 : regexp_compiler.vector α) (v2 : Nat) :
    PRECONDITION (v2 < regexp_compiler.length v1) →
    (ml_translator.Eq (VECTOR_TYPE a) v1 ⟶ ml_translator.Eq NUM v2 ⟶ a)
      regexp_compiler.sub vector_sub_v := by mcd_saved

/- HOL4: (VECTOR_TYPE a --> NUM) length vector_length_v -/
theorem vector_length_v_thm {α : Type} [Nonempty α]
    (a : α → semanticPrimitives.v → Prop) :
    (VECTOR_TYPE a ⟶ NUM)
      regexp_compiler.length vector_length_v := by mcd_saved

/- HOL4: (LIST_TYPE a --> VECTOR_TYPE a) Vector vector_fromlist_v -/
theorem vector_fromlist_v_thm {α : Type} [Nonempty α]
    (a : α → semanticPrimitives.v → Prop) :
    (LIST_TYPE a ⟶ VECTOR_TYPE a)
      regexp_compiler.Vector vector_fromlist_v := by mcd_saved

/- HOL4: (VECTOR_TYPE a --> NUM --> a --> VECTOR_TYPE a) update update_1_v -/
theorem update_1_v_thm {α : Type} [Nonempty α]
    (a : α → semanticPrimitives.v → Prop) :
    (VECTOR_TYPE a ⟶ NUM ⟶ a ⟶ VECTOR_TYPE a)
      mlvector.update update_1_v := by mcd_saved

/- HOL4: (VECTOR_TYPE a --> LIST_TYPE a) toList tolist_v -/
theorem tolist_v_thm {α : Type} [Nonempty α]
    (a : α → semanticPrimitives.v → Prop) :
    (VECTOR_TYPE a ⟶ LIST_TYPE a)
      mlvector.toList tolist_v := by mcd_saved

/- HOL4: (VECTOR_TYPE a --> NUM --> LIST_TYPE a) toList_aux tolist_aux_v -/
theorem tolist_aux_v_thm {α : Type} [Nonempty α]
    (a : α → semanticPrimitives.v → Prop) :
    (VECTOR_TYPE a ⟶ NUM ⟶ LIST_TYPE a)
      mlvector.toList_aux tolist_aux_v := by mcd_saved

/- HOL4: (NUM --> (NUM --> a) --> VECTOR_TYPE a) tabulate tabulate_1_v -/
theorem tabulate_1_v_thm {α : Type} [Nonempty α]
    (a : α → semanticPrimitives.v → Prop) :
    (NUM ⟶ (NUM ⟶ a) ⟶ VECTOR_TYPE a)
      mlvector.tabulate tabulate_1_v := by mcd_saved

/- HOL4: (VECTOR_TYPE b --> (NUM --> b --> a) --> VECTOR_TYPE a) mapi mapi_1_v -/
theorem mapi_1_v_thm {α β : Type} [Nonempty α] [Nonempty β]
    (a : α → semanticPrimitives.v → Prop) (b : β → semanticPrimitives.v → Prop) :
    (VECTOR_TYPE b ⟶ (NUM ⟶ b ⟶ a) ⟶ VECTOR_TYPE a)
      mlvector.mapi mapi_1_v := by mcd_saved

/- HOL4: (VECTOR_TYPE b --> (b --> a) --> VECTOR_TYPE a) map map_1_v -/
theorem map_1_v_thm {α β : Type} [Nonempty α] [Nonempty β]
    (a : α → semanticPrimitives.v → Prop) (b : β → semanticPrimitives.v → Prop) :
    (VECTOR_TYPE b ⟶ (b ⟶ a) ⟶ VECTOR_TYPE a)
      mlvector.map map_1_v := by mcd_saved

/- HOL4: [PRECONDITION (foldri_aux_side v2 v1 v4 v3)] ⊢ (Eq (NUM --> b --> a --> a) v2 --> Eq a v1 --> Eq (VECTOR_TYPE b) v4 --> Eq NUM v3 --> a) foldri_aux foldri_aux_v -/
theorem foldri_aux_v_thm {α β : Type} [Nonempty α] [Nonempty β]
    (a : α → semanticPrimitives.v → Prop) (b : β → semanticPrimitives.v → Prop)
    (v1 : α) (v2 : Nat → β → α → α) (v3 : Nat) (v4 : regexp_compiler.vector β) :
    PRECONDITION (foldri_aux_side v2 v1 v4 v3) →
    (ml_translator.Eq (NUM ⟶ b ⟶ a ⟶ a) v2 ⟶ ml_translator.Eq a v1 ⟶ ml_translator.Eq (VECTOR_TYPE b) v4 ⟶ ml_translator.Eq NUM v3 ⟶ a)
      mlvector.foldri_aux foldri_aux_v := by mcd_saved

/- HOL4: ((NUM --> b --> a --> a) --> a --> VECTOR_TYPE b --> a) foldri foldri_1_v -/
theorem foldri_1_v_thm {α β : Type} [Nonempty α] [Nonempty β]
    (a : α → semanticPrimitives.v → Prop) (b : β → semanticPrimitives.v → Prop) :
    ((NUM ⟶ b ⟶ a ⟶ a) ⟶ a ⟶ VECTOR_TYPE b ⟶ a)
      mlvector.foldri foldri_1_v := by mcd_saved

/- HOL4: [PRECONDITION (foldr_aux_side v2 v1 v4 v3)] ⊢ (Eq (b --> a --> a) v2 --> Eq a v1 --> Eq (VECTOR_TYPE b) v4 --> Eq NUM v3 --> a) foldr_aux foldr_aux_v -/
theorem foldr_aux_v_thm {α β : Type} [Nonempty α] [Nonempty β]
    (a : α → semanticPrimitives.v → Prop) (b : β → semanticPrimitives.v → Prop)
    (v1 : α) (v2 : β → α → α) (v3 : Nat) (v4 : regexp_compiler.vector β) :
    PRECONDITION (foldr_aux_side v2 v1 v4 v3) →
    (ml_translator.Eq (b ⟶ a ⟶ a) v2 ⟶ ml_translator.Eq a v1 ⟶ ml_translator.Eq (VECTOR_TYPE b) v4 ⟶ ml_translator.Eq NUM v3 ⟶ a)
      mlvector.foldr_aux foldr_aux_v := by mcd_saved

/- HOL4: ((b --> a --> a) --> a --> VECTOR_TYPE b --> a) foldr foldr_1_v -/
theorem foldr_1_v_thm {α β : Type} [Nonempty α] [Nonempty β]
    (a : α → semanticPrimitives.v → Prop) (b : β → semanticPrimitives.v → Prop) :
    ((b ⟶ a ⟶ a) ⟶ a ⟶ VECTOR_TYPE b ⟶ a)
      mlvector.foldr foldr_1_v := by mcd_saved

/- HOL4: [PRECONDITION (foldli_aux_side v2 v1 v5 v3 v4)] ⊢ (Eq (NUM --> b --> a --> a) v2 --> Eq a v1 --> Eq (VECTOR_TYPE b) v5 --> Eq NUM v3 --> Eq NUM v4 --> a) foldli_aux
  foldli_aux_v -/
theorem foldli_aux_v_thm {α β : Type} [Nonempty α] [Nonempty β]
    (a : α → semanticPrimitives.v → Prop) (b : β → semanticPrimitives.v → Prop)
    (v1 : α) (v2 : Nat → β → α → α) (v3 v4 : Nat) (v5 : regexp_compiler.vector β) :
    PRECONDITION (foldli_aux_side v2 v1 v5 v3 v4) →
    (ml_translator.Eq (NUM ⟶ b ⟶ a ⟶ a) v2 ⟶ ml_translator.Eq a v1 ⟶ ml_translator.Eq (VECTOR_TYPE b) v5 ⟶ ml_translator.Eq NUM v3 ⟶ ml_translator.Eq NUM v4 ⟶ a)
      mlvector.foldli_aux foldli_aux_v := by mcd_saved

/- HOL4: ((NUM --> b --> a --> a) --> a --> VECTOR_TYPE b --> a) foldli foldli_1_v -/
theorem foldli_1_v_thm {α β : Type} [Nonempty α] [Nonempty β]
    (a : α → semanticPrimitives.v → Prop) (b : β → semanticPrimitives.v → Prop) :
    ((NUM ⟶ b ⟶ a ⟶ a) ⟶ a ⟶ VECTOR_TYPE b ⟶ a)
      mlvector.foldli foldli_1_v := by mcd_saved

/- HOL4: [PRECONDITION (foldl_aux_side v2 v1 v5 v3 v4)] ⊢ (Eq (a --> b --> a) v2 --> Eq a v1 --> Eq (VECTOR_TYPE b) v5 --> Eq NUM v3 --> Eq NUM v4 --> a) foldl_aux foldl_aux_v -/
theorem foldl_aux_v_thm {α β : Type} [Nonempty α] [Nonempty β]
    (a : α → semanticPrimitives.v → Prop) (b : β → semanticPrimitives.v → Prop)
    (v1 : α) (v2 : α → β → α) (v3 v4 : Nat) (v5 : regexp_compiler.vector β) :
    PRECONDITION (foldl_aux_side v2 v1 v5 v3 v4) →
    (ml_translator.Eq (a ⟶ b ⟶ a) v2 ⟶ ml_translator.Eq a v1 ⟶ ml_translator.Eq (VECTOR_TYPE b) v5 ⟶ ml_translator.Eq NUM v3 ⟶ ml_translator.Eq NUM v4 ⟶ a)
      mlvector.foldl_aux foldl_aux_v := by mcd_saved

/- HOL4: ((a --> b --> a) --> a --> VECTOR_TYPE b --> a) foldl foldl_1_v -/
theorem foldl_1_v_thm {α β : Type} [Nonempty α] [Nonempty β]
    (a : α → semanticPrimitives.v → Prop) (b : β → semanticPrimitives.v → Prop) :
    ((a ⟶ b ⟶ a) ⟶ a ⟶ VECTOR_TYPE b ⟶ a)
      mlvector.foldl foldl_1_v := by mcd_saved

/- HOL4: ((NUM --> a --> BOOL) --> VECTOR_TYPE a --> OPTION_TYPE (PAIR_TYPE NUM a)) findi findi_v -/
theorem findi_v_thm {α : Type} [Nonempty α]
    (a : α → semanticPrimitives.v → Prop) :
    ((NUM ⟶ a ⟶ BOOL) ⟶ VECTOR_TYPE a ⟶ OPTION_TYPE (PAIR_TYPE NUM a))
      mlvector.findi findi_v := by mcd_saved

/- HOL4: [PRECONDITION (findi_aux_side v1 v4 v2 v3)] ⊢ (Eq (NUM --> a --> BOOL) v1 --> Eq (VECTOR_TYPE a) v4 --> Eq NUM v2 --> Eq NUM v3 --> OPTION_TYPE (PAIR_TYPE NUM a))
  findi_aux findi_aux_v -/
theorem findi_aux_v_thm {α : Type} [Nonempty α]
    (a : α → semanticPrimitives.v → Prop)
    (v1 : Nat → α → Prop) (v2 v3 : Nat) (v4 : regexp_compiler.vector α) :
    PRECONDITION (findi_aux_side v1 v4 v2 v3) →
    (ml_translator.Eq (NUM ⟶ a ⟶ BOOL) v1 ⟶ ml_translator.Eq (VECTOR_TYPE a) v4 ⟶ ml_translator.Eq NUM v2 ⟶ ml_translator.Eq NUM v3 ⟶ OPTION_TYPE (PAIR_TYPE NUM a))
      mlvector.findi_aux findi_aux_v := by mcd_saved

/- HOL4: [PRECONDITION (find_aux_side v1 v4 v2 v3)] ⊢ (Eq (a --> BOOL) v1 --> Eq (VECTOR_TYPE a) v4 --> Eq NUM v2 --> Eq NUM v3 --> OPTION_TYPE a) find_aux find_aux_v -/
theorem find_aux_v_thm {α : Type} [Nonempty α]
    (a : α → semanticPrimitives.v → Prop)
    (v1 : α → Prop) (v2 v3 : Nat) (v4 : regexp_compiler.vector α) :
    PRECONDITION (find_aux_side v1 v4 v2 v3) →
    (ml_translator.Eq (a ⟶ BOOL) v1 ⟶ ml_translator.Eq (VECTOR_TYPE a) v4 ⟶ ml_translator.Eq NUM v2 ⟶ ml_translator.Eq NUM v3 ⟶ OPTION_TYPE a)
      mlvector.find_aux find_aux_v := by mcd_saved

/- HOL4: ((a --> BOOL) --> VECTOR_TYPE a --> OPTION_TYPE a) find find_1_v -/
theorem find_1_v_thm {α : Type} [Nonempty α]
    (a : α → semanticPrimitives.v → Prop) :
    ((a ⟶ BOOL) ⟶ VECTOR_TYPE a ⟶ OPTION_TYPE a)
      mlvector.find find_1_v := by mcd_saved

/- HOL4: [PRECONDITION (exists_aux_side v1 v4 v2 v3)] ⊢ (Eq (a --> BOOL) v1 --> Eq (VECTOR_TYPE a) v4 --> Eq NUM v2 --> Eq NUM v3 --> BOOL) exists_aux exists_aux_v -/
theorem exists_aux_v_thm {α : Type} [Nonempty α]
    (a : α → semanticPrimitives.v → Prop)
    (v1 : α → Prop) (v2 v3 : Nat) (v4 : regexp_compiler.vector α) :
    PRECONDITION (exists_aux_side v1 v4 v2 v3) →
    (ml_translator.Eq (a ⟶ BOOL) v1 ⟶ ml_translator.Eq (VECTOR_TYPE a) v4 ⟶ ml_translator.Eq NUM v2 ⟶ ml_translator.Eq NUM v3 ⟶ BOOL)
      mlvector.exists_aux exists_aux_v := by mcd_saved

/- HOL4: ((a --> BOOL) --> VECTOR_TYPE a --> BOOL) exists exists_1_v -/
theorem exists_1_v_thm {α : Type} [Nonempty α]
    (a : α → semanticPrimitives.v → Prop) :
    ((a ⟶ BOOL) ⟶ VECTOR_TYPE a ⟶ BOOL)
      mlvector.exists exists_1_v := by mcd_saved

/- HOL4: (LIST_TYPE (VECTOR_TYPE a) --> VECTOR_TYPE a) concat concat_1_v -/
theorem concat_1_v_thm {α : Type} [Nonempty α]
    (a : α → semanticPrimitives.v → Prop) :
    (LIST_TYPE (VECTOR_TYPE a) ⟶ VECTOR_TYPE a)
      mlvector.concat concat_1_v := by mcd_saved

/- HOL4: [PRECONDITION (collate_aux_side v1 v5 v6 v2 v3 v4)] ⊢ (Eq (a --> b --> ORDERING_TYPE) v1 --> Eq (VECTOR_TYPE a) v5 --> Eq (VECTOR_TYPE b) v6 --> Eq NUM v2 -->
 Eq ORDERING_TYPE v3 --> Eq NUM v4 --> ORDERING_TYPE) collate_aux collate_aux_v -/
theorem collate_aux_v_thm {α β : Type} [Nonempty α] [Nonempty β]
    (a : α → semanticPrimitives.v → Prop) (b : β → semanticPrimitives.v → Prop)
    (v1 : α → β → ordering) (v2 : Nat) (v3 : ordering) (v4 : Nat)
    (v5 : regexp_compiler.vector α) (v6 : regexp_compiler.vector β) :
    PRECONDITION (collate_aux_side v1 v5 v6 v2 v3 v4) →
    (ml_translator.Eq (a ⟶ b ⟶ ORDERING_TYPE) v1 ⟶ ml_translator.Eq (VECTOR_TYPE a) v5 ⟶ ml_translator.Eq (VECTOR_TYPE b) v6 ⟶ ml_translator.Eq NUM v2 ⟶ ml_translator.Eq ORDERING_TYPE v3 ⟶ ml_translator.Eq NUM v4 ⟶ ORDERING_TYPE)
      mlvector.collate_aux collate_aux_v := by mcd_saved

/- HOL4: ((a --> b --> ORDERING_TYPE) --> VECTOR_TYPE a --> VECTOR_TYPE b --> ORDERING_TYPE) collate collate_1_v -/
theorem collate_1_v_thm {α β : Type} [Nonempty α] [Nonempty β]
    (a : α → semanticPrimitives.v → Prop) (b : β → semanticPrimitives.v → Prop) :
    ((a ⟶ b ⟶ ORDERING_TYPE) ⟶ VECTOR_TYPE a ⟶ VECTOR_TYPE b ⟶ ORDERING_TYPE)
      mlvector.collate collate_1_v := by mcd_saved

/- HOL4: [PRECONDITION (all_aux_side v1 v4 v2 v3)] ⊢ (Eq (a --> BOOL) v1 --> Eq (VECTOR_TYPE a) v4 --> Eq NUM v2 --> Eq NUM v3 --> BOOL) all_aux all_aux_v -/
theorem all_aux_v_thm {α : Type} [Nonempty α]
    (a : α → semanticPrimitives.v → Prop)
    (v1 : α → Prop) (v2 v3 : Nat) (v4 : regexp_compiler.vector α) :
    PRECONDITION (all_aux_side v1 v4 v2 v3) →
    (ml_translator.Eq (a ⟶ BOOL) v1 ⟶ ml_translator.Eq (VECTOR_TYPE a) v4 ⟶ ml_translator.Eq NUM v2 ⟶ ml_translator.Eq NUM v3 ⟶ BOOL)
      mlvector.all_aux all_aux_v := by mcd_saved

/- HOL4: ((a --> BOOL) --> VECTOR_TYPE a --> BOOL) all all_1_v -/
theorem all_1_v_thm {α : Type} [Nonempty α]
    (a : α → semanticPrimitives.v → Prop) :
    ((a ⟶ BOOL) ⟶ VECTOR_TYPE a ⟶ BOOL)
      mlvector.all all_1_v := by mcd_saved

end VectorProg
