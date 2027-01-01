import CakeML.Prelude.M25Library
import CakeML.Compiler.Repl.ReplTypesDefs
import CakeML.Semantics.Proofs.SemanticsProps
import CakeML.Semantics.Evaluate
import CakeML.Semantics.SemanticPrimitives
import CakeML.Compiler.Inference.Infer
import CakeML.Compiler.Inference.Proofs.InferSound
import CakeML.Semantics.Proofs.TypeSound
import CakeML.Semantics.Semantics
import CakeML.Compiler.Inference.Proofs.EnvRel
import CakeML.Semantics.Proofs.PrimSemEnv
import CakeML.Semantics.Proofs.TypeSoundInvariants
import CakeML.Semantics.Proofs.NamespaceProps
import CakeML.Compiler.Inference.InferProps
import CakeML.Translator.MlProg
import CakeML.Compiler.Repl.EvaluateSkip
import CakeML.Compiler.Repl.EvaluateInit
import CakeML.Compiler.Repl.ReplInputInvariant
import CakeML.Semantics.PrimTypes
import CakeML.Semantics.TypeSystem
import CakeML.Semantics.Ast
import CakeML.Semantics.Ffi.Ffi
import CakeML.Compiler.Inference.InferT
import CakeML.Translator.Monadic.MonadBase.MlMonadBase
import CakeML.Basis.Pure.Mlstring
import CakeML.Replay.ReplProofsAll
import CakeML.Replay.ReplayedByKernel

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace repl_types
set_option autoImplicit false
open HOL
open ast (StrLit dec locs)
open envRel (convert_t ienv_to_tenv tenv_to_ienv)
open evaluate (evaluate_decs)
open evaluate_skip (state_rel)
open ffi (ffi_state)
open infer (inf_env infertype_prog_inc init_config start_type_id)
open inferProps (ienv_ok inf_set_tids_ienv)
open inferSound (set_ids)
open infer_t (infer_t)
open ml_monadBase (M_success exc)
open mlstring (mlstring)
open primTypes (prim_tenv)
open repl_inputInvariant (initial_input_certificate input_stamp_fix input_typing_witnesses)
open semanticPrimitives (Boolv Conv ExnStamp Litv Rabort Refv Rerr Rtype_error abort error_result result sem_env source_eval_state stamp state store_assign store_v v)
open typeSound (store_type_extension)
open typeSoundInvariants (good_ctMap store_t tenv_ok type_all_env type_s type_v)
open typeSystem (t type_ds type_env)

/- HOL4: FST (roll_back x y) = FST x -/
theorem FST_roll_back (x : inf_env × Nat) (y : inf_env × Nat) : Prod.fst (roll_back x y) = Prod.fst x := by
  replayed

/- HOL4: SND (roll_back x y) = SND y -/
theorem SND_roll_back (x : inf_env × Nat) (y : inf_env × Nat) : Prod.snd (roll_back x y) = Prod.snd y := by
  replayed

/- HOL4: ∀ffi rs types s env po b.
    repl_types catalogue slots b (ffi,rs) (types,s,env) ⇒
    repl_types catalogue slots b (ffi,rs) (types,s with ptr_eq_oracle := po,env) -/
theorem repl_types_oracle {ffiT : Type} [Nonempty ffiT] (catalogue : fmap Nat (mlstring × Nat × Nat × List mlstring × List t → Prop)) (slots : fmap Nat t) (ffi : ffi_state ffiT) (rs : List («namespace».id mlstring mlstring × simple_type × Nat)) (types : inf_env × Nat) (s : state ffiT) (env : sem_env v) (po : Nat → Nat → Prop) (b : Prop) :
    repl_types catalogue slots b (ffi, rs) (types, s, env) →
      repl_types catalogue slots b (ffi, rs) (types, { s with ptr_eq_oracle := po }, env) := by
  replayed

/- HOL4: init_config = tenv_to_ienv prim_tenv -/
theorem init_config_tenv_to_ienv : init_config = tenv_to_ienv prim_tenv := by
  replayed

/- HOL4: ienv_to_tenv init_config = prim_tenv -/
theorem ienv_to_tenv_init_config : ienv_to_tenv init_config = prim_tenv := by
  replayed

/- HOL4: tenv_ok prim_tenv -/
theorem tenv_ok_prim_tenv : tenv_ok prim_tenv := by
  replayed

/- HOL4: env_rel prim_tenv init_config -/
theorem env_rel_init_config : envRel.env_rel prim_tenv init_config := by
  replayed

/- HOL4: inf_set_tids_ienv (count start_type_id) init_config -/
theorem inf_set_tids_ienv_init_config : inf_set_tids_ienv (count start_type_id) init_config := by
  replayed

/- HOL4: ienv_ok ∅ init_config -/
theorem ienv_ok_init_config : ienv_ok EMPTY init_config := by
  replayed

/- HOL4: ∀catalogue slots b ffi rs types st env.
    repl_types catalogue slots b (ffi,rs) (types,st,env) ⇒ ienv_ok ∅ (FST types) ∧ start_type_id ≤ SND types -/
theorem repl_types_inference_invariants {ffiT : Type} [Nonempty ffiT] (catalogue : fmap Nat (mlstring × Nat × Nat × List mlstring × List t → Prop)) (slots : fmap Nat t) (b : Prop) (ffi : ffi_state ffiT) (rs : List («namespace».id mlstring mlstring × simple_type × Nat)) (types : inf_env × Nat) (st : state ffiT) (env : sem_env v) :
    repl_types catalogue slots b (ffi, rs) (types, st, env) →
      ienv_ok EMPTY (Prod.fst types) ∧ start_type_id ≤ Prod.snd types := by
  replayed

/- HOL4: convert_t (to_type t) = to_type_TS t -/
theorem convert_t_to_type (t : simple_type) : convert_t (to_type t) = to_type_TS t := by
  replayed

/- HOL4: check_ref_types ienv env x ⇒ check_ref_types_TS (ienv_to_tenv ienv) env x -/
theorem check_ref_types_check_ref_types_TS (ienv : inf_env) (env : sem_env v) (x : «namespace».id mlstring mlstring × simple_type × Nat) :
    check_ref_types ienv env x → check_ref_types_TS (ienv_to_tenv ienv) env x := by
  replayed

/- HOL4: type_all_env ctMap tenvS env tenv ∧ EVERY (check_ref_types_TS tenv env) rs ⇒ primitive_slots_hold rs tenvS -/
theorem primitive_slots_hold_initial (ctMap : fmap stamp (List mlstring × List t × Nat)) (tenvS : fmap Nat store_t) (env : sem_env v) (tenv : type_env) (rs : List («namespace».id mlstring mlstring × simple_type × Nat)) :
    type_all_env ctMap tenvS env tenv ∧ EVERY (check_ref_types_TS tenv env) rs → primitive_slots_hold rs tenvS := by
  replayed

/- HOL4: primitive_slots_hold rs tenvS ∧ store_type_extension tenvS new_store ⇒ primitive_slots_hold rs new_store -/
theorem primitive_slots_hold_extension {α β : Type} [Nonempty α] [Nonempty β] (rs : List (α × simple_type × β)) (tenvS : fmap β store_t) (new_store : fmap β store_t) :
    primitive_slots_hold rs tenvS ∧ store_type_extension tenvS new_store → primitive_slots_hold rs new_store := by
  replayed

/- HOL4: good_ctMap ctMap ∧ type_v 0 ctMap tenvS value (to_type_TS ty) ⇒
  (ty = Bool ⇒ value = Boolv T ∨ value = Boolv F) ∧ (ty = Str ⇒ ∃text. value = Litv (StrLit text)) ∧
  (ty = Exn ⇒ ∃stamp fields. value = Conv (SOME (ExnStamp stamp)) fields) -/
theorem primitive_slot_value_canonical (ctMap : fmap stamp (List mlstring × List t × Nat)) (tenvS : fmap Nat store_t) (value : v) (ty : simple_type) :
    good_ctMap ctMap ∧ type_v 0 ctMap tenvS value (to_type_TS ty) →
      (ty = simple_type.Bool → value = Boolv True ∨ value = Boolv False) ∧
        (ty = simple_type.Str → ∃ text, value = Litv (StrLit text)) ∧
          (ty = simple_type.Exn → ∃ stamp fields, value = Conv (some (ExnStamp stamp)) fields) := by
  replayed

/- HOL4: primitive_slots_hold rs tenvS ∧ good_ctMap ctMap ∧ type_s ctMap refs tenvS ⇒ EVERY (ref_lookup_ok refs) rs -/
theorem primitive_slots_ref_lookup (rs : List («namespace».id mlstring mlstring × simple_type × Nat)) (tenvS : fmap Nat store_t) (ctMap : fmap stamp (List mlstring × List t × Nat)) (refs : List (store_v v)) :
    primitive_slots_hold rs tenvS ∧ good_ctMap ctMap ∧ type_s ctMap refs tenvS → EVERY (ref_lookup_ok refs) rs := by
  replayed

/- HOL4: input_typing_witnesses catalogue slots tids tenv st env ctMap tenvS ∧ primitive_slots_hold rs tenvS ∧
  MEM (ref_name,ty,loc) rs ∧ type_v 0 ctMap tenvS value (to_type_TS ty) ∧
  store_assign loc (Refv value) st.refs = SOME new_refs ⇒
  input_typing_witnesses catalogue slots tids tenv (st with refs := new_refs) env ctMap tenvS -/
theorem input_typing_primitive_assign {α ffi : Type} [Nonempty α] [Nonempty ffi] (catalogue : fmap Nat (mlstring × Nat × Nat × List mlstring × List t → Prop)) (slots : fmap Nat t) (tids : Nat → Prop) (tenv : type_env) (st : state ffi) (env : sem_env v) (ctMap : fmap stamp (List mlstring × List t × Nat)) (tenvS : fmap Nat store_t) (rs : List (α × simple_type × Nat)) (ref_name : α) (ty : simple_type) (loc : Nat) (value : v) (new_refs : List (store_v v)) :
    input_typing_witnesses catalogue slots tids tenv st env ctMap tenvS ∧
        primitive_slots_hold rs tenvS ∧
          MEM (ref_name, ty, loc) rs ∧
            type_v 0 ctMap tenvS value (to_type_TS ty) ∧ store_assign loc (Refv value) (state.refs st) = some new_refs →
      input_typing_witnesses catalogue slots tids tenv { st with refs := new_refs } env ctMap tenvS := by
  replayed

/- HOL4: EVERY (check_ref_types_TS tenv env) rs ∧ initial_input_certificate catalogue slots tids tenv st env ⇒
  ∃ctMap tenvS. input_typing_witnesses catalogue slots tids tenv st env ctMap tenvS ∧ primitive_slots_hold rs tenvS -/
theorem input_typing_initial_primitive_slots {ffi : Type} [Nonempty ffi] (tenv : type_env) (env : sem_env v) (rs : List («namespace».id mlstring mlstring × simple_type × Nat)) (catalogue : fmap Nat (mlstring × Nat × Nat × List mlstring × List t → Prop)) (slots : fmap Nat t) (tids : Nat → Prop) (st : state ffi) :
    EVERY (check_ref_types_TS tenv env) rs ∧ initial_input_certificate catalogue slots tids tenv st env →
      ∃ ctMap tenvS, input_typing_witnesses catalogue slots tids tenv st env ctMap tenvS ∧ primitive_slots_hold rs tenvS := by
  replayed

/- HOL4: input_typing_witnesses catalogue slots tids tenv (st with <|ptr_eq_oracle := po; eval_oracle := eo|>) env ctMap tenvS ⇔
  input_typing_witnesses catalogue slots tids tenv st env ctMap tenvS -/
theorem input_typing_witnesses_oracle {ffi : Type} [Nonempty ffi] (catalogue : fmap Nat (mlstring × Nat × Nat × List mlstring × List t → Prop)) (slots : fmap Nat t) (tids : Nat → Prop) (tenv : type_env) (po : Nat → Nat → Prop) (eo : Prop × List ((Nat × Nat) × v) × (Nat × Nat) × v → Prop × (v → List (store_v v) → (Nat → Nat → Prop) → Nat)) (st : state ffi) (env : sem_env v) (ctMap : fmap stamp (List mlstring × List t × Nat)) (tenvS : fmap Nat store_t) :
    input_typing_witnesses catalogue slots tids tenv { st with ptr_eq_oracle := po, eval_oracle := eo } env ctMap tenvS =
      input_typing_witnesses catalogue slots tids tenv st env ctMap tenvS := by
  replayed

/- HOL4: ∀catalogue slots ffi rs tids tenv st env.
    repl_types_TS catalogue slots (ffi,rs) (tids,tenv,st,env) ⇒
    ∃ctMap tenvS. input_typing_witnesses catalogue slots tids tenv st env ctMap tenvS ∧ primitive_slots_hold rs tenvS -/
theorem repl_types_TS_witnesses {ffiT : Type} [Nonempty ffiT] (catalogue : fmap Nat (mlstring × Nat × Nat × List mlstring × List t → Prop)) (slots : fmap Nat t) (ffi : ffi_state ffiT) (rs : List («namespace».id mlstring mlstring × simple_type × Nat)) (tids : Nat → Prop) (tenv : type_env) (st : state ffiT) (env : sem_env v) :
    repl_types_TS catalogue slots (ffi, rs) (tids, tenv, st, env) →
      ∃ ctMap tenvS, input_typing_witnesses catalogue slots tids tenv st env ctMap tenvS ∧ primitive_slots_hold rs tenvS := by
  replayed

/- HOL4: repl_types_TS catalogue slots (ffi,rs) (tids,tenv,st,env) ⇒
  initial_input_certificate catalogue slots tids tenv st env ∧ EVERY (ref_lookup_ok st.refs) rs ∧
  ∀decs new_ids new_tenv new_st result.
    type_ds T tenv decs new_ids new_tenv ∧ DISJOINT tids new_ids ∧ evaluate_decs st env decs = (new_st,result) ⇒
    result ≠ Rerr (Rabort Rtype_error) -/
theorem repl_types_TS_thm {α : Type} [Nonempty α] (catalogue : fmap Nat (mlstring × Nat × Nat × List mlstring × List t → Prop)) (slots : fmap Nat t) (ffi : ffi_state α) (rs : List («namespace».id mlstring mlstring × simple_type × Nat)) (tids : Nat → Prop) (tenv : type_env) (st : state α) (env : sem_env v) :
    repl_types_TS catalogue slots (ffi, rs) (tids, tenv, st, env) →
      initial_input_certificate catalogue slots tids tenv st env ∧
        EVERY (ref_lookup_ok (state.refs st)) rs ∧
          ∀ (decs : List dec) (new_ids : Nat → Prop) (new_tenv : type_env) (new_st : state α)
            (result : result (sem_env v) v),
            type_ds True tenv decs new_ids new_tenv ∧
                DISJOINT tids new_ids ∧ evaluate_decs st env decs = (new_st, result) →
              ¬result = Rerr (Rabort Rtype_error) := by
  replayed

/- HOL4: tids ⊆ count id ⇒ DISJOINT tids (set_ids id id') -/
theorem DISJOINT_set_ids (tids : Nat → Prop) (id : Nat) (id' : Nat) :
    SUBSET tids (count id) → DISJOINT tids (set_ids id id') := by
  replayed

/- HOL4: set_ids id id' ⊆ count id' -/
theorem set_ids_SUBSET (id : Nat) (id' : Nat) : SUBSET (set_ids id id') (count id') := by
  replayed

/- HOL4: id ≤ id' ∧ sid ≤ id ⇒ set_ids sid id' = set_ids sid id ∪ set_ids id id' -/
theorem set_ids_UNION (id : Nat) (id' : Nat) (sid : Nat) :
    id ≤ id' ∧ sid ≤ id → set_ids sid id' = UNION (set_ids sid id) (set_ids id id') := by
  replayed

/- HOL4: ∀catalogue slots ffi rs types st env.
    repl_types catalogue slots F (ffi,rs) (types,st,env) ⇒
    repl_types_TS catalogue slots (ffi,rs) (set_ids start_type_id (SND types),ienv_to_tenv (FST types),st,env) -/
theorem repl_types_F_TS {ffiT : Type} [Nonempty ffiT] (catalogue : fmap Nat (mlstring × Nat × Nat × List mlstring × List t → Prop)) (slots : fmap Nat t) (ffi : ffi_state ffiT) (rs : List («namespace».id mlstring mlstring × simple_type × Nat)) (types : inf_env × Nat) (st : state ffiT) (env : sem_env v) :
    repl_types catalogue slots False (ffi, rs) (types, st, env) →
      repl_types_TS catalogue slots (ffi, rs)
        (set_ids start_type_id (Prod.snd types), ienv_to_tenv (Prod.fst types), st, env) := by
  replayed

/- HOL4: ∀catalogue slots ffi rs input_types st env.
    repl_types catalogue slots F (ffi,rs) (input_types,st,env) ⇒
    initial_input_certificate catalogue slots (set_ids start_type_id (SND input_types)) (ienv_to_tenv (FST input_types))
      st env ∧ EVERY (ref_lookup_ok st.refs) rs ∧
    ∀decs updated_types new_st result.
      infertype_prog_inc input_types decs = M_success updated_types ∧ evaluate_decs st env decs = (new_st,result) ⇒
      result ≠ Rerr (Rabort Rtype_error) -/
theorem repl_types_F_thm {ffiT : Type} [Nonempty ffiT] (catalogue : fmap Nat (mlstring × Nat × Nat × List mlstring × List t → Prop)) (slots : fmap Nat t) (ffi : ffi_state ffiT) (rs : List («namespace».id mlstring mlstring × simple_type × Nat)) (input_types : inf_env × Nat) (st : state ffiT) (env : sem_env v) :
    repl_types catalogue slots False (ffi, rs) (input_types, st, env) →
      initial_input_certificate catalogue slots (set_ids start_type_id (Prod.snd input_types))
          (ienv_to_tenv (Prod.fst input_types)) st env ∧
        EVERY (ref_lookup_ok (state.refs st)) rs ∧
          ∀ (decs : List dec) (updated_types : inf_env × Nat) (new_st : state ffiT) (result : result (sem_env v) v),
            infertype_prog_inc input_types decs = M_success updated_types ∧ evaluate_decs st env decs = (new_st, result) →
              ¬result = Rerr (Rabort Rtype_error) := by
  replayed

/- HOL4: repl_types catalogue slots T (ffi,rs) (input_types,st,env) ∧ st.ffi = next_st.ffi ∧ st.refs ≼ next_st.refs ∧
  next_st.clock ≤ st.clock ∧ st.eval_state = next_st.eval_state ∧ st.next_type_stamp ≤ next_st.next_type_stamp ∧
  st.next_exn_stamp ≤ next_st.next_exn_stamp ⇒
  repl_types catalogue slots T (ffi,rs) (input_types,next_st,env) -/
theorem repl_types_skip_alt {α : Type} [Nonempty α] (catalogue : fmap Nat (mlstring × Nat × Nat × List mlstring × List t → Prop)) (slots : fmap Nat t) (ffi : ffi_state α) (rs : List («namespace».id mlstring mlstring × simple_type × Nat)) (input_types : inf_env × Nat) (st : state α) (env : sem_env v) (next_st : state α) :
    repl_types catalogue slots True (ffi, rs) (input_types, st, env) ∧
        state.ffi st = state.ffi next_st ∧
          isPREFIX (state.refs st) (state.refs next_st) ∧
            state.clock next_st ≤ state.clock st ∧
              state.eval_state st = state.eval_state next_st ∧
                state.next_type_stamp st ≤ state.next_type_stamp next_st ∧
                  state.next_exn_stamp st ≤ state.next_exn_stamp next_st →
      repl_types catalogue slots True (ffi, rs) (input_types, next_st, env) := by
  replayed

/- HOL4: ∀catalogue slots b ffi rs input_types st env.
    repl_types catalogue slots b (ffi,rs) (input_types,st,env) ⇒
    ∀ck. repl_types catalogue slots b (ffi,rs) (input_types,st with clock := ck,env) -/
theorem repl_types_set_clock {ffiT : Type} [Nonempty ffiT] (catalogue : fmap Nat (mlstring × Nat × Nat × List mlstring × List t → Prop)) (slots : fmap Nat t) (b : Prop) (ffi : ffi_state ffiT) (rs : List («namespace».id mlstring mlstring × simple_type × Nat)) (input_types : inf_env × Nat) (st : state ffiT) (env : sem_env v) :
    repl_types catalogue slots b (ffi, rs) (input_types, st, env) →
      ∀ (ck : Nat), repl_types catalogue slots b (ffi, rs) (input_types, { st with clock := ck }, env) := by
  replayed

/- HOL4: INJ f a (count k) ⇒ INJ f a (count (t + k)) -/
theorem INJ_count_ADD {α : Type} [Nonempty α] (f : α → Nat) (a : α → Prop) (k : Nat) (t : Nat) :
    INJ f a (count k) → INJ f a (count (t + k)) := by
  replayed

/- HOL4: ∀catalogue slots ffi rs types physical physical_env.
    repl_types catalogue slots T (ffi,rs) (types,physical,physical_env) ⇒
    ∃clean clean_env fr ft fe l.
      repl_types catalogue slots F (ffi,rs) (types,clean,clean_env) ∧ state_rel l fr ft fe clean physical ∧
      env_rel fr ft fe clean_env physical_env ∧ input_stamp_fix catalogue ft ∧ FDOM slots ⊆ count l ∧
      EVERY (λ(name,ty,loc). loc < l) rs -/
theorem repl_types_T_F {ffiT : Type} [Nonempty ffiT] (catalogue : fmap Nat (mlstring × Nat × Nat × List mlstring × List t → Prop)) (slots : fmap Nat t) (ffi : ffi_state ffiT) (rs : List («namespace».id mlstring mlstring × simple_type × Nat)) (types : inf_env × Nat) (physical : state ffiT) (physical_env : sem_env v) :
    repl_types catalogue slots True (ffi, rs) (types, physical, physical_env) →
      ∃ clean clean_env fr ft fe l,
        repl_types catalogue slots False (ffi, rs) (types, clean, clean_env) ∧
          state_rel l fr ft fe clean physical ∧
            evaluate_skip.env_rel fr ft fe clean_env physical_env ∧
              input_stamp_fix catalogue ft ∧ SUBSET (FDOM slots) (count l) ∧ EVERY (fun (_, (_, loc)) => loc < l) rs := by
  replayed_by_kernel

/- HOL4: ∀catalogue slots ffi b rs input_types st env.
    repl_types catalogue slots b (ffi,rs) (input_types,st,env) ⇒
    EVERY (ref_lookup_ok st.refs) rs ∧
    ∀decs updated_types new_st result.
      infertype_prog_inc input_types decs = M_success updated_types ∧ evaluate_decs st env decs = (new_st,result) ⇒
      result ≠ Rerr (Rabort Rtype_error) -/
theorem repl_types_thm {ffiT : Type} [Nonempty ffiT] (catalogue : fmap Nat (mlstring × Nat × Nat × List mlstring × List t → Prop)) (slots : fmap Nat t) (ffi : ffi_state ffiT) (b : Prop) (rs : List («namespace».id mlstring mlstring × simple_type × Nat)) (input_types : inf_env × Nat) (st : state ffiT) (env : sem_env v) :
    repl_types catalogue slots b (ffi, rs) (input_types, st, env) →
      EVERY (ref_lookup_ok (state.refs st)) rs ∧
        ∀ (decs : List dec) (updated_types : inf_env × Nat) (new_st : state ffiT) (result : result (sem_env v) v),
          infertype_prog_inc input_types decs = M_success updated_types ∧ evaluate_decs st env decs = (new_st, result) →
            ¬result = Rerr (Rabort Rtype_error) := by
  replayed

end repl_types
