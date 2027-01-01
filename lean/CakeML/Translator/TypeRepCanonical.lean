import CakeML.Prelude.M25Library
import CakeML.Translator.TypeRepCanonicalDefs
import CakeML.Semantics.Proofs.TypeSound
import CakeML.Semantics.Proofs.TypeSysProps
import CakeML.Semantics.Proofs.TypeSoundInvariants
import CakeML.Semantics.TypeSystem
import CakeML.Semantics.SemanticPrimitives
import CakeML.Translator.MlTranslator
import CakeML.Basis.Pure.Mlstring
import CakeML.Replay.ReplProofsAll
import CakeML.Replay.ReplayedByKernel

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace typeRepCanonical
set_option autoImplicit false
open HOL
open ml_translator (CHAR INT LIST_TYPE PAIR_TYPE STRING_TYPE WORD)
open mlstring (mlstring)
open semanticPrimitives (Conv TypeStamp stamp v v_size v_to_list)
open typeSoundInvariants (ctMap_has_lists ctMap_ok datatype_signature store_t type_v)
open typeSystem (Tapp Tchar Tint Tlist Tstring Ttup Tword64 Tword8 check_freevars prim_type_nums t type_subst)

/- HOL4: type_rep_complete tvs ctMap tenvS ty rep ∧ type_v tvs ctMap tenvS value ty ⇒ ∃x. rep x value -/
theorem type_rep_complete_elim {α : Type} [Nonempty α] (tvs : Nat) (ctMap : fmap stamp (List mlstring × List t × Nat)) (tenvS : fmap Nat store_t) (ty : t) (rep : α → v → Prop) (value : v) :
    type_rep_complete tvs ctMap tenvS ty rep ∧ type_v tvs ctMap tenvS value ty → ∃ x, rep x value := by
  replayed

/- HOL4: type_rep_complete tvs ctMap tenvS ty rep ⇒ type_rep_complete_below bound tvs ctMap tenvS ty rep -/
theorem type_rep_complete_implies_below {α : Type} [Nonempty α] (tvs : Nat) (ctMap : fmap stamp (List mlstring × List t × Nat)) (tenvS : fmap Nat store_t) (ty : t) (rep : α → v → Prop) (bound : Nat) :
    type_rep_complete tvs ctMap tenvS ty rep → type_rep_complete_below bound tvs ctMap tenvS ty rep := by
  replayed

/- HOL4: ¬MEM ti prim_type_nums ∧ type_v tvs ctMap tenvS value (Tapp args ti) ⇒
  ∃stamp fields params field_types.
    value = Conv (SOME stamp) fields ∧ FLOOKUP ctMap stamp = SOME (params,field_types,ti) ∧
    EVERY (check_freevars tvs []) args ∧ LENGTH params = LENGTH args ∧
    LIST_REL (type_v tvs ctMap tenvS) fields (MAP (type_subst (FEMPTY |++ REVERSE (ZIP (params,args)))) field_types) -/
theorem type_v_datatype_shape (ti : Nat) (tvs : Nat) (ctMap : fmap stamp (List mlstring × List t × Nat)) (tenvS : fmap Nat store_t) (value : v) (args : List t) :
    ¬MEM ti prim_type_nums ∧ type_v tvs ctMap tenvS value (Tapp args ti) →
      ∃ stamp fields params field_types,
        value = Conv (some stamp) fields ∧
          FLOOKUP ctMap stamp = some (params, field_types, ti) ∧
            EVERY (check_freevars tvs []) args ∧
              LENGTH params = LENGTH args ∧
                LIST_REL (type_v tvs ctMap tenvS) fields
                  (MAP (type_subst (FUPDATE_LIST FEMPTY (REVERSE (ZIP (params, args))))) field_types) := by
  replayed

/- HOL4: ctMap_ok ctMap ∧ ¬MEM ti prim_type_nums ∧ type_v tvs ctMap tenvS value (Tapp args ti) ⇒
  ∃cn stamp pos fields params field_types.
    value = Conv (SOME (TypeStamp cn stamp pos)) fields ∧
    (cn,stamp,pos,params,field_types) ∈ datatype_signature ctMap ti ∧ EVERY (check_freevars tvs []) args ∧
    LENGTH params = LENGTH args ∧
    LIST_REL (type_v tvs ctMap tenvS) fields (MAP (type_subst (FEMPTY |++ REVERSE (ZIP (params,args)))) field_types) -/
theorem type_v_datatype_signature (ctMap : fmap stamp (List mlstring × List t × Nat)) (ti : Nat) (tvs : Nat) (tenvS : fmap Nat store_t) (value : v) (args : List t) :
    ctMap_ok ctMap ∧ ¬MEM ti prim_type_nums ∧ type_v tvs ctMap tenvS value (Tapp args ti) →
      ∃ cn stamp pos fields params field_types,
        value = Conv (some (TypeStamp cn stamp pos)) fields ∧
          IN (cn, stamp, pos, params, field_types) (datatype_signature ctMap ti) ∧
            EVERY (check_freevars tvs []) args ∧
              LENGTH params = LENGTH args ∧
                LIST_REL (type_v tvs ctMap tenvS) fields
                  (MAP (type_subst (FUPDATE_LIST FEMPTY (REVERSE (ZIP (params, args))))) field_types) := by
  replayed

/- HOL4: ctMap_ok ctMap ⇒
  type_rep_complete tvs ctMap tenvS Tint INT ∧ type_rep_complete tvs ctMap tenvS Tchar CHAR ∧
  type_rep_complete tvs ctMap tenvS Tstring STRING_TYPE ∧ type_rep_complete tvs ctMap tenvS Tword8 WORD8 ∧
  type_rep_complete tvs ctMap tenvS Tword64 WORD -/
theorem type_rep_complete_primitives (ctMap : fmap stamp (List mlstring × List t × Nat)) (tvs : Nat) (tenvS : fmap Nat store_t) :
    ctMap_ok ctMap →
      type_rep_complete tvs ctMap tenvS Tint INT ∧
        type_rep_complete tvs ctMap tenvS Tchar CHAR ∧
          type_rep_complete tvs ctMap tenvS Tstring STRING_TYPE ∧
            type_rep_complete tvs ctMap tenvS Tword8 (WORD : word (Fin 8) → v → Prop) ∧
              type_rep_complete tvs ctMap tenvS Tword64 (WORD : word (Fin 64) → v → Prop) := by
  replayed

/- HOL4: ctMap_ok ctMap ∧ type_v tvs ctMap tenvS value (Ttup field_types) ⇒
  ∃fields. value = Conv NONE fields ∧ LIST_REL (type_v tvs ctMap tenvS) fields field_types -/
theorem type_v_tuple_shape (ctMap : fmap stamp (List mlstring × List t × Nat)) (tvs : Nat) (tenvS : fmap Nat store_t) (value : v) (field_types : List t) :
    ctMap_ok ctMap ∧ type_v tvs ctMap tenvS value (Ttup field_types) →
      ∃ fields, value = Conv none fields ∧ LIST_REL (type_v tvs ctMap tenvS) fields field_types := by
  replayed

/- HOL4: ∀field fields stamp. MEM field fields ⇒ v_size field < v_size (Conv stamp fields) -/
theorem v_size_less_constructor (field : v) (fields : List v) (stamp : Option semanticPrimitives.stamp) :
    MEM field fields → v_size field < v_size (Conv stamp fields) := by
  replayed

/- HOL4: ctMap_ok ctMap ∧ type_rep_complete_below bound tvs ctMap tenvS left_ty left_rep ∧
  type_rep_complete_below bound tvs ctMap tenvS right_ty right_rep ⇒
  type_rep_complete_below bound tvs ctMap tenvS (Ttup [left_ty; right_ty]) (PAIR_TYPE left_rep right_rep) -/
theorem type_rep_complete_below_pair {α β : Type} [Nonempty α] [Nonempty β] (ctMap : fmap stamp (List mlstring × List t × Nat)) (bound : Nat) (tvs : Nat) (tenvS : fmap Nat store_t) (left_ty : t) (left_rep : α → v → Prop) (right_ty : t) (right_rep : β → v → Prop) :
    ctMap_ok ctMap ∧
        type_rep_complete_below bound tvs ctMap tenvS left_ty left_rep ∧
          type_rep_complete_below bound tvs ctMap tenvS right_ty right_rep →
      type_rep_complete_below bound tvs ctMap tenvS (Ttup [left_ty, right_ty]) (PAIR_TYPE left_rep right_rep) := by
  replayed

/- HOL4: ∀value fields. v_to_list value = SOME fields ⇒ EVERY (λfield. v_size field < v_size value) fields -/
theorem v_to_list_fields_smaller (value : v) (fields : List v) :
    v_to_list value = some fields → EVERY (fun field => v_size field < v_size value) fields := by
  replayed

/- HOL4: ∀value fields. v_to_list value = SOME fields ∧ EVERY (λfield. ∃x. rep x field) fields ⇒ ∃xs. LIST_TYPE rep xs value -/
theorem v_to_list_rep_complete {α : Type} [Nonempty α] (rep : α → v → Prop) (value : v) (fields : List v) :
    v_to_list value = some fields ∧ EVERY (fun field => ∃ x, rep x field) fields → ∃ xs, LIST_TYPE rep xs value := by
  replayed

/- HOL4: ctMap_ok ctMap ∧ ctMap_has_lists ctMap ∧ type_rep_complete_below bound tvs ctMap tenvS element_ty element_rep ⇒
  type_rep_complete_below bound tvs ctMap tenvS (Tlist element_ty) (LIST_TYPE element_rep) -/
theorem type_rep_complete_below_list {α : Type} [Nonempty α] (ctMap : fmap stamp (List mlstring × List t × Nat)) (bound : Nat) (tvs : Nat) (tenvS : fmap Nat store_t) (element_ty : t) (element_rep : α → v → Prop) :
    ctMap_ok ctMap ∧ ctMap_has_lists ctMap ∧ type_rep_complete_below bound tvs ctMap tenvS element_ty element_rep →
      type_rep_complete_below bound tvs ctMap tenvS (Tlist element_ty) (LIST_TYPE element_rep) := by
  replayed

/- HOL4: ∀stamp field_types.
    (stamp,field_types) ∈ instantiated_datatype_signature args ctMap ti ⇔
    ∃cn index pos params fields.
      stamp = TypeStamp cn index pos ∧ field_types = MAP (type_subst (FEMPTY |++ REVERSE (ZIP (params,args)))) fields ∧
      LENGTH params = LENGTH args ∧ (cn,index,pos,params,fields) ∈ datatype_signature ctMap ti -/
theorem instantiated_datatype_signature_member (args : List t) (ctMap : fmap stamp (List mlstring × List t × Nat)) (ti : Nat) (stamp : semanticPrimitives.stamp) (field_types : List t) :
    IN (stamp, field_types) (instantiated_datatype_signature args ctMap ti) =
      ∃ cn index pos params fields,
        stamp = TypeStamp cn index pos ∧
          field_types = MAP (type_subst (FUPDATE_LIST FEMPTY (REVERSE (ZIP (params, args))))) fields ∧
            LENGTH params = LENGTH args ∧ IN (cn, index, pos, params, fields) (datatype_signature ctMap ti) := by
  replayed

/- HOL4: ctMap_ok ctMap ∧ ¬MEM ti prim_type_nums ∧ type_v tvs ctMap tenvS value (Tapp args ti) ⇒
  ∃stamp fields field_types.
    value = Conv (SOME stamp) fields ∧ (stamp,field_types) ∈ instantiated_datatype_signature args ctMap ti ∧
    LIST_REL (type_v tvs ctMap tenvS) fields field_types -/
theorem type_v_instantiated_datatype_signature (ctMap : fmap stamp (List mlstring × List t × Nat)) (ti : Nat) (tvs : Nat) (tenvS : fmap Nat store_t) (value : v) (args : List t) :
    ctMap_ok ctMap ∧ ¬MEM ti prim_type_nums ∧ type_v tvs ctMap tenvS value (Tapp args ti) →
      ∃ stamp fields field_types,
        value = Conv (some stamp) fields ∧
          IN (stamp, field_types) (instantiated_datatype_signature args ctMap ti) ∧
            LIST_REL (type_v tvs ctMap tenvS) fields field_types := by
  replayed

/- HOL4: (∀bound. type_rep_complete_below bound tvs ctMap tenvS ty rep) ⇒ type_rep_complete tvs ctMap tenvS ty rep -/
theorem type_rep_complete_from_below {α : Type} [Nonempty α] (tvs : Nat) (ctMap : fmap stamp (List mlstring × List t × Nat)) (tenvS : fmap Nat store_t) (ty : t) (rep : α → v → Prop) :
    (∀ (bound : Nat), type_rep_complete_below bound tvs ctMap tenvS ty rep) → type_rep_complete tvs ctMap tenvS ty rep := by
  replayed

/- HOL4: ctMap_ok ctMap ∧ ctMap_has_lists ctMap ∧ type_rep_complete tvs ctMap tenvS element_ty element_rep ⇒
  type_rep_complete tvs ctMap tenvS (Tlist element_ty) (LIST_TYPE element_rep) -/
theorem type_rep_complete_list {α : Type} [Nonempty α] (ctMap : fmap stamp (List mlstring × List t × Nat)) (tvs : Nat) (tenvS : fmap Nat store_t) (element_ty : t) (element_rep : α → v → Prop) :
    ctMap_ok ctMap ∧ ctMap_has_lists ctMap ∧ type_rep_complete tvs ctMap tenvS element_ty element_rep →
      type_rep_complete tvs ctMap tenvS (Tlist element_ty) (LIST_TYPE element_rep) := by
  replayed

end typeRepCanonical
