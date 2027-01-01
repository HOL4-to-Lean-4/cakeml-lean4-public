import CakeML.Prelude.M25Library
import CakeML.Translator.TypeRepPreludeCanonicalDefs
import CakeML.Translator.TypeRepCanonical
import CakeML.Translator.StdPrelude
import CakeML.Semantics.Proofs.TypeSoundInvariants
import CakeML.Semantics.TypeSystem
import CakeML.Semantics.SemanticPrimitives
import CakeML.Basis.Pure.Mlstring
import CakeML.Replay.ReplProofsAll
import CakeML.Replay.ReplayedByKernel

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace typeRepPreludeCanonical
set_option autoImplicit false
open HOL
open mlstring (implode mlstring)
open semanticPrimitives (TypeStamp stamp v)
open std_prelude (OPTION_TYPE SUM_TYPE)
open typeRepCanonical (instantiated_datatype_signature type_rep_complete type_rep_complete_below)
open typeSoundInvariants (ctMap_ok store_t)
open typeSystem (Tapp prim_type_nums t)

/- HOL4: ∀stamp field_types.
    (stamp,field_types) ∈ option_rep_signature element_ty ⇔
    stamp = TypeStamp «Some» 2 1 ∧ field_types = [element_ty] ∨ stamp = TypeStamp «None» 2 0 ∧ field_types = [] -/
theorem option_rep_signature_cases {α : Type} [Nonempty α] (element_ty : α) (stamp : semanticPrimitives.stamp) (field_types : List α) :
    IN (stamp, field_types) (option_rep_signature element_ty) =
      (stamp = TypeStamp (implode (lit "Some")) 2 1 ∧ field_types = [element_ty] ∨
        stamp = TypeStamp (implode (lit "None")) 2 0 ∧ field_types = []) := by
  replayed

/- HOL4: ∀stamp field_types.
    (stamp,field_types) ∈ sum_rep_signature left_ty right_ty ⇔
    stamp = TypeStamp «Inl» 4 0 ∧ field_types = [left_ty] ∨ stamp = TypeStamp «Inr» 4 1 ∧ field_types = [right_ty] -/
theorem sum_rep_signature_cases {α : Type} [Nonempty α] (left_ty : α) (right_ty : α) (stamp : semanticPrimitives.stamp) (field_types : List α) :
    IN (stamp, field_types) (sum_rep_signature left_ty right_ty) =
      (stamp = TypeStamp (implode (lit "Inl")) 4 0 ∧ field_types = [left_ty] ∨
        stamp = TypeStamp (implode (lit "Inr")) 4 1 ∧ field_types = [right_ty]) := by
  replayed

/- HOL4: ctMap_ok ctMap ∧ ¬MEM option_ti prim_type_nums ∧
  instantiated_datatype_signature [element_ty] ctMap option_ti = option_rep_signature element_ty ∧
  type_rep_complete_below bound tvs ctMap tenvS element_ty element_rep ⇒
  type_rep_complete_below bound tvs ctMap tenvS (Tapp [element_ty] option_ti) (OPTION_TYPE element_rep) -/
theorem type_rep_complete_below_option {α : Type} [Nonempty α] (ctMap : fmap stamp (List mlstring × List t × Nat)) (option_ti : Nat) (element_ty : t) (bound : Nat) (tvs : Nat) (tenvS : fmap Nat store_t) (element_rep : α → v → Prop) :
    ctMap_ok ctMap ∧
        ¬MEM option_ti prim_type_nums ∧
          instantiated_datatype_signature [element_ty] ctMap option_ti = option_rep_signature element_ty ∧
            type_rep_complete_below bound tvs ctMap tenvS element_ty element_rep →
      type_rep_complete_below bound tvs ctMap tenvS (Tapp [element_ty] option_ti) (OPTION_TYPE element_rep) := by
  replayed

/- HOL4: ctMap_ok ctMap ∧ ¬MEM sum_ti prim_type_nums ∧
  instantiated_datatype_signature [left_ty; right_ty] ctMap sum_ti = sum_rep_signature left_ty right_ty ∧
  type_rep_complete_below bound tvs ctMap tenvS left_ty left_rep ∧
  type_rep_complete_below bound tvs ctMap tenvS right_ty right_rep ⇒
  type_rep_complete_below bound tvs ctMap tenvS (Tapp [left_ty; right_ty] sum_ti) (SUM_TYPE left_rep right_rep) -/
theorem type_rep_complete_below_sum {α β : Type} [Nonempty α] [Nonempty β] (ctMap : fmap stamp (List mlstring × List t × Nat)) (sum_ti : Nat) (left_ty : t) (right_ty : t) (bound : Nat) (tvs : Nat) (tenvS : fmap Nat store_t) (left_rep : α → v → Prop) (right_rep : β → v → Prop) :
    ctMap_ok ctMap ∧
        ¬MEM sum_ti prim_type_nums ∧
          instantiated_datatype_signature [left_ty, right_ty] ctMap sum_ti = sum_rep_signature left_ty right_ty ∧
            type_rep_complete_below bound tvs ctMap tenvS left_ty left_rep ∧
              type_rep_complete_below bound tvs ctMap tenvS right_ty right_rep →
      type_rep_complete_below bound tvs ctMap tenvS (Tapp [left_ty, right_ty] sum_ti) (SUM_TYPE left_rep right_rep) := by
  replayed

/- HOL4: ctMap_ok ctMap ∧ ¬MEM sum_ti prim_type_nums ∧
  instantiated_datatype_signature [left_ty; right_ty] ctMap sum_ti = sum_rep_signature left_ty right_ty ∧
  type_rep_complete tvs ctMap tenvS left_ty left_rep ∧ type_rep_complete tvs ctMap tenvS right_ty right_rep ⇒
  type_rep_complete tvs ctMap tenvS (Tapp [left_ty; right_ty] sum_ti) (SUM_TYPE left_rep right_rep) -/
theorem type_rep_complete_sum {α β : Type} [Nonempty α] [Nonempty β] (ctMap : fmap stamp (List mlstring × List t × Nat)) (sum_ti : Nat) (left_ty : t) (right_ty : t) (tvs : Nat) (tenvS : fmap Nat store_t) (left_rep : α → v → Prop) (right_rep : β → v → Prop) :
    ctMap_ok ctMap ∧
        ¬MEM sum_ti prim_type_nums ∧
          instantiated_datatype_signature [left_ty, right_ty] ctMap sum_ti = sum_rep_signature left_ty right_ty ∧
            type_rep_complete tvs ctMap tenvS left_ty left_rep ∧ type_rep_complete tvs ctMap tenvS right_ty right_rep →
      type_rep_complete tvs ctMap tenvS (Tapp [left_ty, right_ty] sum_ti) (SUM_TYPE left_rep right_rep) := by
  replayed

end typeRepPreludeCanonical
