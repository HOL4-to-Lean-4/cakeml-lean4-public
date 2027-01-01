import CakeML.Prelude.M25Library
import CakeML.Semantics.Proofs.TypeSound
import CakeML.Semantics.Proofs.TypeSysProps
import CakeML.Semantics.Proofs.TypeSoundInvariants
import CakeML.Semantics.TypeSystem
import CakeML.Semantics.SemanticPrimitives
import CakeML.Translator.MlTranslator
import CakeML.Basis.Pure.Mlstring

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace typeRepCanonical
open HOL
open mlstring (mlstring)
open semanticPrimitives (TypeStamp stamp v v_size)
open typeSoundInvariants (datatype_signature store_t type_v)
open typeSystem (t type_subst)

/- HOL4: ∀tvs ctMap tenvS ty rep.
    type_rep_complete tvs ctMap tenvS ty rep ⇔ ∀value. type_v tvs ctMap tenvS value ty ⇒ ∃x. rep x value -/
def type_rep_complete {α : Type} (tvs : Nat) (ctMap : fmap stamp (List mlstring × List t × Nat)) (tenvS : fmap Nat store_t) (ty : t) (rep : α → v → Prop) : Prop :=
  ∀ (value : v), type_v tvs ctMap tenvS value ty → ∃ x, rep x value

/- HOL4: ∀bound tvs ctMap tenvS ty rep.
    type_rep_complete_below bound tvs ctMap tenvS ty rep ⇔
    ∀value. v_size value < bound ∧ type_v tvs ctMap tenvS value ty ⇒ ∃x. rep x value -/
def type_rep_complete_below {α : Type} (bound : Nat) (tvs : Nat) (ctMap : fmap stamp (List mlstring × List t × Nat)) (tenvS : fmap Nat store_t) (ty : t) (rep : α → v → Prop) : Prop :=
  ∀ (value : v), v_size value < bound ∧ type_v tvs ctMap tenvS value ty → ∃ x, rep x value

/- HOL4: ∀args ctMap ti.
    instantiated_datatype_signature args ctMap ti =
    {entry |
     ∃cn index pos params fields.
       entry = (TypeStamp cn index pos,MAP (type_subst (FEMPTY |++ REVERSE (ZIP (params,args)))) fields) ∧
       LENGTH params = LENGTH args ∧ (cn,index,pos,params,fields) ∈ datatype_signature ctMap ti} -/
def instantiated_datatype_signature (args : List t) (ctMap : fmap stamp (List mlstring × List t × Nat)) (ti : Nat) : stamp × List t → Prop :=
  GSPEC fun entry =>
    (entry,
      ∃ cn index pos params fields,
        entry = (TypeStamp cn index pos, MAP (type_subst (FUPDATE_LIST FEMPTY (REVERSE (ZIP (params, args))))) fields) ∧
          LENGTH params = LENGTH args ∧ IN (cn, index, pos, params, fields) (datatype_signature ctMap ti))

end typeRepCanonical
