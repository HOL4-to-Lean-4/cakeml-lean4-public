import CakeML.Prelude.M25Library
import CakeML.Compiler.Repl.ReplInputInvariantDefs
import CakeML.Semantics.Proofs.TypeSound
import CakeML.Semantics.Proofs.TypeSoundInvariants
import CakeML.Semantics.PrimTypes
import CakeML.Semantics.TypeSystem
import CakeML.Semantics.SemanticPrimitives
import CakeML.Compiler.Repl.EvaluateSkip
import CakeML.Semantics.Ast
import CakeML.Semantics.Evaluate
import CakeML.Basis.Pure.Mlstring
import CakeML.Semantics.Proofs.Weakening
import CakeML.Replay.ReplProofsAll
import CakeML.Replay.ReplayedByKernel

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace repl_inputInvariant
set_option autoImplicit false
open HOL
open ast (dec)
open evaluate (evaluate_decs)
open mlstring (mlstring)
open primTypes (prim_type_ids)
open semanticPrimitives (Rabort Refv Rerr Rraise Rtype_error Rval TypeStamp abort error_result extend_dec_env result sem_env stamp state store_assign store_v v)
open typeSound (store_type_extension)
open typeSoundInvariants (Ref_t datatype_signature preserves_datatype_signatures store_t type_all_env type_sound_invariant type_v)
open typeSystem (Texn check_freevars extend_dec_tenv t type_ds type_env)
open weakening (weakCT)

/- HOL4: input_stamp_fix catalogue ft ∧ ft ⊑ next_ft ⇒ input_stamp_fix catalogue next_ft -/
theorem input_stamp_fix_extension (catalogue : fmap Nat (mlstring × Nat × Nat × List mlstring × List t → Prop)) (ft : fmap Nat Nat) (next_ft : fmap Nat Nat) :
    input_stamp_fix catalogue ft ∧ SUBMAP ft next_ft → input_stamp_fix catalogue next_ft := by
  replayed

/- HOL4: input_metadata_bounds catalogue slots st ⇒ input_stamp_fix catalogue (FUN_FMAP I (count st.next_type_stamp)) -/
theorem input_stamp_fix_identity {α ffi : Type} [Nonempty α] [Nonempty ffi] (catalogue : fmap Nat (mlstring × Nat × Nat × List mlstring × List t → Prop)) (slots : fmap Nat α) (st : state ffi) :
    input_metadata_bounds catalogue slots st → input_stamp_fix catalogue (FUN_FMAP I (count (state.next_type_stamp st))) := by
  replayed

/- HOL4: TypeStamp cn n pos ∈ catalogue_stamps catalogue ⇔
  ∃ti signature tvs ts. FLOOKUP catalogue ti = SOME signature ∧ (cn,n,pos,tvs,ts) ∈ signature -/
theorem catalogue_stamps_member (cn : mlstring) (n : Nat) (pos : Nat) (catalogue : fmap Nat (mlstring × Nat × Nat × List mlstring × List t → Prop)) :
    IN (TypeStamp cn n pos) (catalogue_stamps catalogue) =
      ∃ ti signature tvs ts, FLOOKUP catalogue ti = some signature ∧ IN (cn, n, pos, tvs, ts) signature := by
  replayed

/- HOL4: catalogue_matches catalogue ctMap ∧ FLOOKUP catalogue ti = SOME signature ⇒
  (FLOOKUP ctMap (TypeStamp cn n pos) = SOME (tvs,ts,ti) ⇔ (cn,n,pos,tvs,ts) ∈ signature) -/
theorem catalogue_matches_lookup (catalogue : fmap Nat (mlstring × Nat × Nat × List mlstring × List t → Prop)) (ctMap : fmap stamp (List mlstring × List t × Nat)) (ti : Nat) (signature : mlstring × Nat × Nat × List mlstring × List t → Prop) (cn : mlstring) (n : Nat) (pos : Nat) (tvs : List mlstring) (ts : List t) :
    catalogue_matches catalogue ctMap ∧ FLOOKUP catalogue ti = some signature →
      (FLOOKUP ctMap (TypeStamp cn n pos) = some (tvs, ts, ti)) = IN (cn, n, pos, tvs, ts) signature := by
  replayed

/- HOL4: catalogue_matches catalogue ctMap ∧ preserves_datatype_signatures tids ctMap ctMap' ∧ DISJOINT (FDOM catalogue) tids ⇒
  catalogue_matches catalogue ctMap' -/
theorem catalogue_matches_preserved (catalogue : fmap Nat (mlstring × Nat × Nat × List mlstring × List t → Prop)) (ctMap : fmap stamp (List mlstring × List t × Nat)) (tids : Nat → Prop) (ctMap' : fmap stamp (List mlstring × List t × Nat)) :
    catalogue_matches catalogue ctMap ∧ preserves_datatype_signatures tids ctMap ctMap' ∧ DISJOINT (FDOM catalogue) tids →
      catalogue_matches catalogue ctMap' := by
  replayed

/- HOL4: type_sound_invariant st env ctMap tenvS ∅ tenv ∧ catalogue_matches catalogue ctMap ∧ input_slots_hold slots tenvS ⇒
  input_metadata_bounds catalogue slots st -/
theorem input_metadata_bounds_from_typing {ffi : Type} [Nonempty ffi] (st : state ffi) (env : sem_env v) (ctMap : fmap stamp (List mlstring × List t × Nat)) (tenvS : fmap Nat store_t) (tenv : type_env) (catalogue : fmap Nat (mlstring × Nat × Nat × List mlstring × List t → Prop)) (slots : fmap Nat t) :
    type_sound_invariant st env ctMap tenvS EMPTY tenv ∧
        catalogue_matches catalogue ctMap ∧ input_slots_hold slots tenvS →
      input_metadata_bounds catalogue slots st := by
  replayed

/- HOL4: input_typing_witnesses catalogue slots tids tenv st env ctMap tenvS ⇒ input_metadata_bounds catalogue slots st -/
theorem input_typing_witnesses_bounds {ffi : Type} [Nonempty ffi] (catalogue : fmap Nat (mlstring × Nat × Nat × List mlstring × List t → Prop)) (slots : fmap Nat t) (tids : Nat → Prop) (tenv : type_env) (st : state ffi) (env : sem_env v) (ctMap : fmap stamp (List mlstring × List t × Nat)) (tenvS : fmap Nat store_t) :
    input_typing_witnesses catalogue slots tids tenv st env ctMap tenvS → input_metadata_bounds catalogue slots st := by
  replayed

/- HOL4: initial_input_certificate catalogue slots tids tenv st env ⇒ input_metadata_bounds catalogue slots st -/
theorem initial_input_certificate_bounds {ffi : Type} [Nonempty ffi] (catalogue : fmap Nat (mlstring × Nat × Nat × List mlstring × List t → Prop)) (slots : fmap Nat t) (tids : Nat → Prop) (tenv : type_env) (st : state ffi) (env : sem_env v) :
    initial_input_certificate catalogue slots tids tenv st env → input_metadata_bounds catalogue slots st := by
  replayed

/- HOL4: input_slots_hold slots tenvS ∧ store_type_extension tenvS tenvS' ⇒ input_slots_hold slots tenvS' -/
theorem input_slots_hold_extension (slots : fmap Nat t) (tenvS : fmap Nat store_t) (tenvS' : fmap Nat store_t) :
    input_slots_hold slots tenvS ∧ store_type_extension tenvS tenvS' → input_slots_hold slots tenvS' := by
  replayed

/- HOL4: input_typing_witnesses catalogue slots tids tenv st env ctMap tenvS ∧ DISJOINT new_ids tids ∧
  DISJOINT new_ids prim_type_ids ⇒
  type_sound_invariant st env ctMap tenvS new_ids tenv ∧ DISJOINT (FDOM catalogue) new_ids -/
theorem input_typing_witnesses_reserve {ffi : Type} [Nonempty ffi] (catalogue : fmap Nat (mlstring × Nat × Nat × List mlstring × List t → Prop)) (slots : fmap Nat t) (tids : Nat → Prop) (tenv : type_env) (st : state ffi) (env : sem_env v) (ctMap : fmap stamp (List mlstring × List t × Nat)) (tenvS : fmap Nat store_t) (new_ids : Nat → Prop) :
    input_typing_witnesses catalogue slots tids tenv st env ctMap tenvS ∧
        DISJOINT new_ids tids ∧ DISJOINT new_ids prim_type_ids →
      type_sound_invariant st env ctMap tenvS new_ids tenv ∧ DISJOINT (FDOM catalogue) new_ids := by
  replayed

/- HOL4: input_typing_witnesses catalogue slots tids tenv st env ctMap tenvS ∧ DISJOINT (FDOM catalogue) new_ids ∧
  preserves_datatype_signatures new_ids ctMap ctMap' ∧
  FRANGE ((SND ∘ SND) o_f ctMap') DIFF FRANGE ((SND ∘ SND) o_f ctMap) ⊆ new_ids ∧ store_type_extension tenvS tenvS' ∧
  type_sound_invariant new_st new_env ctMap' tenvS' ∅ new_tenv ⇒
  input_typing_witnesses catalogue slots (tids ∪ new_ids) new_tenv new_st new_env ctMap' tenvS' -/
theorem input_typing_witnesses_advance {α ffi : Type} [Nonempty α] [Nonempty ffi] (catalogue : fmap Nat (mlstring × Nat × Nat × List mlstring × List t → Prop)) (slots : fmap Nat t) (tids : Nat → Prop) (tenv : type_env) (st : state ffi) (env : sem_env v) (ctMap : fmap stamp (List mlstring × List t × Nat)) (tenvS : fmap Nat store_t) (new_ids : Nat → Prop) (ctMap' : fmap stamp (List mlstring × List t × Nat)) (tenvS' : fmap Nat store_t) (new_st : state α) (new_env : sem_env v) (new_tenv : type_env) :
    input_typing_witnesses catalogue slots tids tenv st env ctMap tenvS ∧
        DISJOINT (FDOM catalogue) new_ids ∧
          preserves_datatype_signatures new_ids ctMap ctMap' ∧
            SUBSET (DIFF (FRANGE (o_f (Prod.snd ∘ Prod.snd) ctMap')) (FRANGE (o_f (Prod.snd ∘ Prod.snd) ctMap))) new_ids ∧
              store_type_extension tenvS tenvS' ∧ type_sound_invariant new_st new_env ctMap' tenvS' EMPTY new_tenv →
      input_typing_witnesses catalogue slots (UNION tids new_ids) new_tenv new_st new_env ctMap' tenvS' := by
  replayed

/- HOL4: input_typing_witnesses catalogue slots tids tenv st env ctMap tenvS ∧ DISJOINT new_ids tids ∧
  DISJOINT new_ids prim_type_ids ∧ type_ds T tenv ds new_ids new_tenv ∧ evaluate_decs st env ds = (new_st,Rval new_env) ⇒
  ∃new_map new_store.
    weakCT new_map ctMap ∧ store_type_extension tenvS new_store ∧
    input_typing_witnesses catalogue slots (tids ∪ new_ids) (extend_dec_tenv new_tenv tenv) new_st (new_env +++ env)
      new_map new_store ∧ type_all_env new_map new_store new_env new_tenv -/
theorem input_typing_declarations_success {ffi : Type} [Nonempty ffi] (catalogue : fmap Nat (mlstring × Nat × Nat × List mlstring × List t → Prop)) (slots : fmap Nat t) (tids : Nat → Prop) (tenv : type_env) (st : state ffi) (env : sem_env v) (ctMap : fmap stamp (List mlstring × List t × Nat)) (tenvS : fmap Nat store_t) (new_ids : Nat → Prop) (ds : List dec) (new_tenv : type_env) (new_st : state ffi) (new_env : sem_env v) :
    input_typing_witnesses catalogue slots tids tenv st env ctMap tenvS ∧
        DISJOINT new_ids tids ∧
          DISJOINT new_ids prim_type_ids ∧
            type_ds True tenv ds new_ids new_tenv ∧ evaluate_decs st env ds = (new_st, Rval new_env) →
      ∃ new_map new_store,
        weakCT new_map ctMap ∧
          store_type_extension tenvS new_store ∧
            input_typing_witnesses catalogue slots (UNION tids new_ids) (extend_dec_tenv new_tenv tenv) new_st
                (extend_dec_env new_env env) new_map new_store ∧
              type_all_env new_map new_store new_env new_tenv := by
  replayed

/- HOL4: input_typing_witnesses catalogue slots tids tenv st env ctMap tenvS ∧ DISJOINT new_ids tids ∧
  DISJOINT new_ids prim_type_ids ∧ type_ds T tenv ds new_ids new_tenv ∧
  evaluate_decs st env ds = (new_st,Rerr (Rraise raised_value)) ⇒
  ∃new_map new_store.
    weakCT new_map ctMap ∧ store_type_extension tenvS new_store ∧
    input_typing_witnesses catalogue slots (tids ∪ new_ids) tenv new_st env new_map new_store ∧
    type_v 0 new_map new_store raised_value Texn -/
theorem input_typing_declarations_raise {ffi : Type} [Nonempty ffi] (catalogue : fmap Nat (mlstring × Nat × Nat × List mlstring × List t → Prop)) (slots : fmap Nat t) (tids : Nat → Prop) (tenv : type_env) (st : state ffi) (env : sem_env v) (ctMap : fmap stamp (List mlstring × List t × Nat)) (tenvS : fmap Nat store_t) (new_ids : Nat → Prop) (ds : List dec) (new_tenv : type_env) (new_st : state ffi) (raised_value : v) :
    input_typing_witnesses catalogue slots tids tenv st env ctMap tenvS ∧
        DISJOINT new_ids tids ∧
          DISJOINT new_ids prim_type_ids ∧
            type_ds True tenv ds new_ids new_tenv ∧ evaluate_decs st env ds = (new_st, Rerr (Rraise raised_value)) →
      ∃ new_map new_store,
        weakCT new_map ctMap ∧
          store_type_extension tenvS new_store ∧
            input_typing_witnesses catalogue slots (UNION tids new_ids) tenv new_st env new_map new_store ∧
              type_v 0 new_map new_store raised_value Texn := by
  replayed

/- HOL4: input_typing_witnesses catalogue slots tids tenv st env ctMap tenvS ∧ FLOOKUP tenvS loc = SOME (Ref_t ty) ∧
  type_v 0 ctMap tenvS value ty ∧ store_assign loc (Refv value) st.refs = SOME new_refs ⇒
  input_typing_witnesses catalogue slots tids tenv (st with refs := new_refs) env ctMap tenvS -/
theorem input_typing_reference_assign {ffi : Type} [Nonempty ffi] (catalogue : fmap Nat (mlstring × Nat × Nat × List mlstring × List t → Prop)) (slots : fmap Nat t) (tids : Nat → Prop) (tenv : type_env) (st : state ffi) (env : sem_env v) (ctMap : fmap stamp (List mlstring × List t × Nat)) (tenvS : fmap Nat store_t) (loc : Nat) (ty : t) (value : v) (new_refs : List (store_v v)) :
    input_typing_witnesses catalogue slots tids tenv st env ctMap tenvS ∧
        FLOOKUP tenvS loc = some (Ref_t ty) ∧
          type_v 0 ctMap tenvS value ty ∧ store_assign loc (Refv value) (state.refs st) = some new_refs →
      input_typing_witnesses catalogue slots tids tenv { st with refs := new_refs } env ctMap tenvS := by
  replayed

/- HOL4: input_typing_witnesses catalogue slots tids tenv st env ctMap tenvS ∧ FLOOKUP slots loc = SOME ty ∧
  type_v 0 ctMap tenvS value ty ∧ store_assign loc (Refv value) st.refs = SOME new_refs ⇒
  input_typing_witnesses catalogue slots tids tenv (st with refs := new_refs) env ctMap tenvS -/
theorem input_typing_slot_assign {ffi : Type} [Nonempty ffi] (catalogue : fmap Nat (mlstring × Nat × Nat × List mlstring × List t → Prop)) (slots : fmap Nat t) (tids : Nat → Prop) (tenv : type_env) (st : state ffi) (env : sem_env v) (ctMap : fmap stamp (List mlstring × List t × Nat)) (tenvS : fmap Nat store_t) (loc : Nat) (ty : t) (value : v) (new_refs : List (store_v v)) :
    input_typing_witnesses catalogue slots tids tenv st env ctMap tenvS ∧
        FLOOKUP slots loc = some ty ∧
          type_v 0 ctMap tenvS value ty ∧ store_assign loc (Refv value) (state.refs st) = some new_refs →
      input_typing_witnesses catalogue slots tids tenv { st with refs := new_refs } env ctMap tenvS := by
  replayed

/- HOL4: input_typing_witnesses catalogue slots tids tenv st env ctMap tenvS ∧ FLOOKUP slots loc = SOME ty ∧
  trusted_input_value catalogue ty value ∧ store_assign loc (Refv value) st.refs = SOME new_refs ⇒
  input_typing_witnesses catalogue slots tids tenv (st with refs := new_refs) env ctMap tenvS -/
theorem input_typing_trusted_assign {ffi : Type} [Nonempty ffi] (catalogue : fmap Nat (mlstring × Nat × Nat × List mlstring × List t → Prop)) (slots : fmap Nat t) (tids : Nat → Prop) (tenv : type_env) (st : state ffi) (env : sem_env v) (ctMap : fmap stamp (List mlstring × List t × Nat)) (tenvS : fmap Nat store_t) (loc : Nat) (ty : t) (value : v) (new_refs : List (store_v v)) :
    input_typing_witnesses catalogue slots tids tenv st env ctMap tenvS ∧
        FLOOKUP slots loc = some ty ∧
          trusted_input_value catalogue ty value ∧ store_assign loc (Refv value) (state.refs st) = some new_refs →
      input_typing_witnesses catalogue slots tids tenv { st with refs := new_refs } env ctMap tenvS := by
  replayed

/- HOL4: input_typing_witnesses catalogue slots tids tenv st env ctMap tenvS ∧ DISJOINT new_ids tids ∧
  DISJOINT new_ids prim_type_ids ∧ type_ds T tenv ds new_ids new_tenv ∧ evaluate_decs st env ds = (new_st,result) ⇒
  result ≠ Rerr (Rabort Rtype_error) -/
theorem input_typing_declarations_no_type_error {ffi : Type} [Nonempty ffi] (catalogue : fmap Nat (mlstring × Nat × Nat × List mlstring × List t → Prop)) (slots : fmap Nat t) (tids : Nat → Prop) (tenv : type_env) (st : state ffi) (env : sem_env v) (ctMap : fmap stamp (List mlstring × List t × Nat)) (tenvS : fmap Nat store_t) (new_ids : Nat → Prop) (ds : List dec) (new_tenv : type_env) (new_st : state ffi) (result : semanticPrimitives.result (sem_env v) v) :
    input_typing_witnesses catalogue slots tids tenv st env ctMap tenvS ∧
        DISJOINT new_ids tids ∧
          DISJOINT new_ids prim_type_ids ∧
            type_ds True tenv ds new_ids new_tenv ∧ evaluate_decs st env ds = (new_st, result) →
      ¬result = Rerr (Rabort Rtype_error) := by
  replayed

/- HOL4: EVERY (λ(loc,ty). check_freevars 0 [] ty ∧ FLOOKUP tenvS loc = SOME (Ref_t ty)) entries ⇒
  input_slots_hold (FEMPTY |++ entries) tenvS -/
theorem input_slots_hold_entries (tenvS : fmap Nat store_t) (entries : List (Nat × t)) :
    EVERY (fun (loc, ty) => check_freevars 0 [] ty ∧ FLOOKUP tenvS loc = some (Ref_t ty)) entries →
      input_slots_hold (FUPDATE_LIST FEMPTY entries) tenvS := by
  replayed_by_kernel

/- HOL4: EVERY (λ(ti,signature). datatype_signature ctMap ti = signature) entries ⇒
  catalogue_matches (FEMPTY |++ entries) ctMap -/
theorem input_catalogue_entries_match (ctMap : fmap stamp (List mlstring × List t × Nat)) (entries : List (Nat × (mlstring × Nat × Nat × List mlstring × List t → Prop))) :
    EVERY (fun (ti, signature) => datatype_signature ctMap ti = signature) entries →
      catalogue_matches (FUPDATE_LIST FEMPTY entries) ctMap := by
  replayed_by_kernel

/- HOL4: ∀entries initial.
    DRESTRICT (initial |++ entries) keys = DRESTRICT initial keys |++ FILTER (λ(key,value). key ∈ keys) entries -/
theorem input_catalogue_restrict_entries {α β : Type} [Nonempty α] [Nonempty β] (keys : α → Prop) (entries : List (α × β)) (initial : fmap α β) :
    DRESTRICT (FUPDATE_LIST initial entries) keys =
      FUPDATE_LIST (DRESTRICT initial keys) (FILTER (fun (key, _) => IN key keys) entries) := by
  replayed_by_kernel

/- HOL4: catalogue_matches catalogue allocated ∧ FDOM catalogue ⊆ set identities ∧
  (∀ti. MEM ti identities ⇒ datatype_signature result_map ti = datatype_signature allocated ti) ⇒
  catalogue_matches catalogue result_map -/
theorem input_catalogue_new_signatures (catalogue : fmap Nat (mlstring × Nat × Nat × List mlstring × List t → Prop)) (allocated : fmap stamp (List mlstring × List t × Nat)) (identities : List Nat) (result_map : fmap stamp (List mlstring × List t × Nat)) :
    (catalogue_matches catalogue allocated ∧
        SUBSET (FDOM catalogue) (LIST_TO_SET identities) ∧
          ∀ (ti : Nat),
            MEM ti identities → datatype_signature result_map ti = datatype_signature allocated ti) →
      catalogue_matches catalogue result_map := by
  replayed

/- HOL4: catalogue_matches first_catalogue ctMap ∧ catalogue_matches second_catalogue ctMap ⇒
  catalogue_matches (first_catalogue ⊌ second_catalogue) ctMap -/
theorem input_catalogues_union (first_catalogue : fmap Nat (mlstring × Nat × Nat × List mlstring × List t → Prop)) (ctMap : fmap stamp (List mlstring × List t × Nat)) (second_catalogue : fmap Nat (mlstring × Nat × Nat × List mlstring × List t → Prop)) :
    catalogue_matches first_catalogue ctMap ∧ catalogue_matches second_catalogue ctMap →
      catalogue_matches (FUNION first_catalogue second_catalogue) ctMap := by
  replayed

/- HOL4: input_typing_witnesses catalogue slots tids tenv (st with clock := ck) env ctMap tenvS ⇔
  input_typing_witnesses catalogue slots tids tenv st env ctMap tenvS -/
theorem input_typing_witnesses_clock {ffi : Type} [Nonempty ffi] (catalogue : fmap Nat (mlstring × Nat × Nat × List mlstring × List t → Prop)) (slots : fmap Nat t) (tids : Nat → Prop) (tenv : type_env) (ck : Nat) (st : state ffi) (env : sem_env v) (ctMap : fmap stamp (List mlstring × List t × Nat)) (tenvS : fmap Nat store_t) :
    input_typing_witnesses catalogue slots tids tenv { st with clock := ck } env ctMap tenvS =
      input_typing_witnesses catalogue slots tids tenv st env ctMap tenvS := by
  replayed

/- HOL4: initial_input_certificate catalogue slots tids tenv (st with clock := ck) env ⇔
  initial_input_certificate catalogue slots tids tenv st env -/
theorem initial_input_certificate_clock {ffi : Type} [Nonempty ffi] (catalogue : fmap Nat (mlstring × Nat × Nat × List mlstring × List t → Prop)) (slots : fmap Nat t) (tids : Nat → Prop) (tenv : type_env) (ck : Nat) (st : state ffi) (env : sem_env v) :
    initial_input_certificate catalogue slots tids tenv { st with clock := ck } env =
      initial_input_certificate catalogue slots tids tenv st env := by
  replayed

end repl_inputInvariant
