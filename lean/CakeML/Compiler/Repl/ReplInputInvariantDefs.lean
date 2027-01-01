import CakeML.Prelude.M25Library
import CakeML.Semantics.Proofs.TypeSound
import CakeML.Semantics.Proofs.TypeSoundInvariants
import CakeML.Semantics.PrimTypes
import CakeML.Semantics.TypeSystem
import CakeML.Semantics.SemanticPrimitives
import CakeML.Compiler.Repl.EvaluateSkipDefs
import CakeML.Basis.Pure.Mlstring

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace repl_inputInvariant
open HOL
open evaluate_skip (v_rel)
open mlstring (mlstring)
open primTypes (prim_type_ids)
open semanticPrimitives (TypeStamp sem_env stamp state store_v v)
open typeSoundInvariants (Ref_t datatype_signature good_ctMap store_t type_sound_invariant type_v)
open typeSystem (check_freevars t type_env)

/- HOL4: ∀catalogue ctMap.
    catalogue_matches catalogue ctMap ⇔
    ∀ti signature. FLOOKUP catalogue ti = SOME signature ⇒ datatype_signature ctMap ti = signature -/
def catalogue_matches (catalogue : fmap Nat (mlstring × Nat × Nat × List mlstring × List t → Prop)) (ctMap : fmap stamp (List mlstring × List t × Nat)) : Prop :=
  ∀ (ti : Nat) (signature : mlstring × Nat × Nat × List mlstring × List t → Prop),
    FLOOKUP catalogue ti = some signature → datatype_signature ctMap ti = signature

/- HOL4: ∀catalogue.
    catalogue_stamps catalogue =
    {TypeStamp cn n pos | ∃ti signature tvs ts. FLOOKUP catalogue ti = SOME signature ∧ (cn,n,pos,tvs,ts) ∈ signature} -/
def catalogue_stamps (catalogue : fmap Nat (mlstring × Nat × Nat × List mlstring × List t → Prop)) : stamp → Prop :=
  GSPEC fun (cn, (n, pos)) =>
    (TypeStamp cn n pos,
      ∃ ti signature tvs ts, FLOOKUP catalogue ti = some signature ∧ IN (cn, n, pos, tvs, ts) signature)

/- HOL4: ∀slots tenvS.
    input_slots_hold slots tenvS ⇔
    ∀loc ty. FLOOKUP slots loc = SOME ty ⇒ check_freevars 0 [] ty ∧ FLOOKUP tenvS loc = SOME (Ref_t ty) -/
def input_slots_hold (slots : fmap Nat t) (tenvS : fmap Nat store_t) : Prop :=
  ∀ (loc : Nat) (ty : t), FLOOKUP slots loc = some ty → check_freevars 0 [] ty ∧ FLOOKUP tenvS loc = some (Ref_t ty)

/- HOL4: ∀catalogue slots st.
    input_metadata_bounds catalogue slots st ⇔
    (∀cn n pos. TypeStamp cn n pos ∈ catalogue_stamps catalogue ⇒ n < st.next_type_stamp) ∧
    ∀loc. loc ∈ FDOM slots ⇒ loc < LENGTH st.refs -/
def input_metadata_bounds {α ffi : Type} (catalogue : fmap Nat (mlstring × Nat × Nat × List mlstring × List t → Prop)) (slots : fmap Nat α) (st : state ffi) : Prop :=
  (∀ (cn : mlstring) (n pos : Nat),
      IN (TypeStamp cn n pos) (catalogue_stamps catalogue) → n < state.next_type_stamp st) ∧
    ∀ (loc : Nat), IN loc (FDOM slots) → loc < LENGTH (state.refs st)

/- HOL4: ∀catalogue slots tids tenv st env ctMap tenvS.
    input_typing_witnesses catalogue slots tids tenv st env ctMap tenvS ⇔
    FDOM catalogue ⊆ tids ∪ prim_type_ids ∧ type_sound_invariant st env ctMap tenvS ∅ tenv ∧
    FRANGE ((SND ∘ SND) o_f ctMap) ⊆ tids ∪ prim_type_ids ∧ catalogue_matches catalogue ctMap ∧
    input_slots_hold slots tenvS -/
def input_typing_witnesses {ffi : Type} (catalogue : fmap Nat (mlstring × Nat × Nat × List mlstring × List t → Prop)) (slots : fmap Nat t) (tids : Nat → Prop) (tenv : type_env) (st : state ffi) (env : sem_env v) (ctMap : fmap stamp (List mlstring × List t × Nat)) (tenvS : fmap Nat store_t) : Prop :=
  SUBSET (FDOM catalogue) (UNION tids prim_type_ids) ∧
    type_sound_invariant st env ctMap tenvS EMPTY tenv ∧
      SUBSET (FRANGE (o_f (Prod.snd ∘ Prod.snd) ctMap)) (UNION tids prim_type_ids) ∧
        catalogue_matches catalogue ctMap ∧ input_slots_hold slots tenvS

/- HOL4: ∀catalogue slots tids tenv st env.
    initial_input_certificate catalogue slots tids tenv st env ⇔
    ∃ctMap tenvS. input_typing_witnesses catalogue slots tids tenv st env ctMap tenvS -/
def initial_input_certificate {ffi : Type} (catalogue : fmap Nat (mlstring × Nat × Nat × List mlstring × List t → Prop)) (slots : fmap Nat t) (tids : Nat → Prop) (tenv : type_env) (st : state ffi) (env : sem_env v) : Prop :=
  ∃ ctMap tenvS, input_typing_witnesses catalogue slots tids tenv st env ctMap tenvS

/- HOL4: ∀catalogue ft.
    input_stamp_fix catalogue ft ⇔ ∀cn n pos. TypeStamp cn n pos ∈ catalogue_stamps catalogue ⇒ FLOOKUP ft n = SOME n -/
def input_stamp_fix (catalogue : fmap Nat (mlstring × Nat × Nat × List mlstring × List t → Prop)) (ft : fmap Nat Nat) : Prop :=
  ∀ (cn : mlstring) (n pos : Nat), IN (TypeStamp cn n pos) (catalogue_stamps catalogue) → FLOOKUP ft n = some n

/- HOL4: ∀catalogue ty value.
    trusted_input_value catalogue ty value ⇔
    (∀ctMap tenvS. good_ctMap ctMap ∧ catalogue_matches catalogue ctMap ⇒ type_v 0 ctMap tenvS value ty) ∧
    ∀fr ft fe. input_stamp_fix catalogue ft ⇒ v_rel fr ft fe value value -/
def trusted_input_value (catalogue : fmap Nat (mlstring × Nat × Nat × List mlstring × List t → Prop)) (ty : t) (value : v) : Prop :=
  (∀ (ctMap : fmap stamp (List mlstring × List t × Nat)) (tenvS : fmap Nat store_t),
      good_ctMap ctMap ∧ catalogue_matches catalogue ctMap → type_v 0 ctMap tenvS value ty) ∧
    ∀ (fr ft fe : fmap Nat Nat), input_stamp_fix catalogue ft → v_rel fr ft fe value value

end repl_inputInvariant
