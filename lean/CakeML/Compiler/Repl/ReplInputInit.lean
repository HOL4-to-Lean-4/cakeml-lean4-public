import CakeML.Prelude.M25Library
import CakeML.Compiler.Repl.ReplInputInitDefs
import CakeML.Compiler.Repl.ReplInputInitBase
import CakeML.Compiler.Repl.ReplInputMetadata
import CakeML.Compiler.Repl.ReplInputInvariant
import CakeML.Compiler.Repl.ReplInitTypesDefs
import CakeML.Basis.AstProg
import CakeML.Semantics.Proofs.TypeSound
import CakeML.Compiler.Inference.Proofs.InferSound
import CakeML.Compiler.Inference.InferProps
import CakeML.Compiler.Inference.Proofs.EnvRel
import CakeML.Semantics.Proofs.PrimSemEnv
import CakeML.Translator.MlProg
import CakeML.Translator.MlProgProps
import CakeML.Semantics.Ast
import CakeML.Semantics.Evaluate
import CakeML.Semantics.Ffi.Ffi
import CakeML.Compiler.Inference.Infer
import CakeML.Basis.Pure.Mlstring
import CakeML.Semantics.PrimTypes
import CakeML.Compiler.Repl.ReplModuleProg
import CakeML.Semantics.SemanticPrimitives
import CakeML.Semantics.Proofs.TypeSoundInvariants
import CakeML.Semantics.TypeSystem
import CakeML.Semantics.Proofs.Weakening
import CakeML.Replay.ReplProofsAll
import CakeML.Replay.ReplayedByKernel

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace repl_inputInit
set_option autoImplicit false
open HOL
open AstProg (ast_pp_decs ast_prefix_prog ast_prog ast_type_decs)
open ast (Dtype NoLocs ast_t dec locs)
open envRel (ienv_to_tenv)
open evaluate (evaluate_decs)
open ffi (ffi_state)
open infer (inf_env init_config start_type_id)
open inferProps (ienv_ok)
open inferSound (set_ids)
open ml_prog (Prog empty_env init_env init_state prog_syntax_ok write_mod)
open mlstring (implode mlstring)
open primTypes (prim_tenv prim_type_ids)
open repl_init_types (repl_prog_env repl_prog_types)
open repl_inputInvariant (catalogue_matches initial_input_certificate input_slots_hold input_typing_witnesses)
open repl_inputMetadata (input_ast_pp_tenv repl_input_ast_module_types repl_input_ast_types repl_input_before_ast_types repl_input_catalogue repl_input_catalogue_entries repl_input_prelude_prog repl_input_prelude_types repl_input_slots)
open repl_moduleProg (repl_prog repl_suffix)
open semanticPrimitives (TypeStamp bool_type_num build_tdefs extend_dec_env list_type_num result sem_env stamp state v)
open typeSound (store_type_extension)
open typeSoundInvariants (datatype_signature good_ctMap preserves_datatype_signatures store_t tenv_ok type_all_env type_sound_invariant)
open typeSystem (Tbool_num Tlist Tlist_num Tvar build_ctor_tenv check_ctor_tenv extend_dec_tenv prim_type_nums t tenvLift type_ds type_env)
open weakening (weakCT)

/-! Five theorems that the script saves from an ML function (`input_infer_stage`), without a line `Theorem`. -/
section
open AstProg (ast_pp_decs ast_type_decs)
open ast (Dmod dec)
open envRel (ienv_to_tenv)
open infer (inf_env init_config start_type_id)
open inferProps (ienv_ok)
open inferSound (set_ids)
open mlstring (implode mlstring)
open repl_inputMetadata (repl_input_ast_module_types repl_input_ast_types repl_input_basis_candle_prog repl_input_before_ast_types repl_input_final_types repl_input_prelude_prog repl_input_prelude_types)
open repl_moduleProg (repl_suffix)
open typeSystem (extend_dec_tenv type_ds type_env)

/- HOL4: ienv_ok ∅ (FST repl_input_prelude_types) ∧ start_type_id ≤ SND repl_input_prelude_types ∧
  ∃out_tenv.
    type_ds T (ienv_to_tenv init_config) repl_input_prelude_prog (set_ids start_type_id (SND repl_input_prelude_types))
      out_tenv ∧ ienv_to_tenv (FST repl_input_prelude_types) = extend_dec_tenv out_tenv (ienv_to_tenv init_config) -/
theorem repl_input_prelude_types_sound :
    ienv_ok EMPTY (Prod.fst repl_input_prelude_types) ∧
      start_type_id ≤ Prod.snd repl_input_prelude_types ∧
        ∃ out_tenv,
          type_ds True (ienv_to_tenv init_config) repl_input_prelude_prog
              (set_ids start_type_id (Prod.snd repl_input_prelude_types)) out_tenv ∧
            ienv_to_tenv (Prod.fst repl_input_prelude_types) = extend_dec_tenv out_tenv (ienv_to_tenv init_config) := by
  replayed

/- HOL4: ienv_ok ∅ (FST repl_input_final_types) ∧ SND repl_input_ast_module_types ≤ SND repl_input_final_types ∧
  ∃out_tenv.
    type_ds T (ienv_to_tenv (FST repl_input_ast_module_types)) repl_suffix
      (set_ids (SND repl_input_ast_module_types) (SND repl_input_final_types)) out_tenv ∧
    ienv_to_tenv (FST repl_input_final_types) =
    extend_dec_tenv out_tenv (ienv_to_tenv (FST repl_input_ast_module_types)) -/
theorem repl_input_final_types_sound :
    ienv_ok EMPTY (Prod.fst repl_input_final_types) ∧
      Prod.snd repl_input_ast_module_types ≤ Prod.snd repl_input_final_types ∧
        ∃ out_tenv,
          type_ds True (ienv_to_tenv (Prod.fst repl_input_ast_module_types)) repl_suffix
              (set_ids (Prod.snd repl_input_ast_module_types) (Prod.snd repl_input_final_types)) out_tenv ∧
            ienv_to_tenv (Prod.fst repl_input_final_types) =
              extend_dec_tenv out_tenv (ienv_to_tenv (Prod.fst repl_input_ast_module_types)) := by
  replayed

/- HOL4: ienv_ok ∅ (FST repl_input_before_ast_types) ∧ SND repl_input_prelude_types ≤ SND repl_input_before_ast_types ∧
  ∃out_tenv.
    type_ds T (ienv_to_tenv (FST repl_input_prelude_types)) repl_input_basis_candle_prog
      (set_ids (SND repl_input_prelude_types) (SND repl_input_before_ast_types)) out_tenv ∧
    ienv_to_tenv (FST repl_input_before_ast_types) =
    extend_dec_tenv out_tenv (ienv_to_tenv (FST repl_input_prelude_types)) -/
theorem repl_input_before_ast_types_sound :
    ienv_ok EMPTY (Prod.fst repl_input_before_ast_types) ∧
      Prod.snd repl_input_prelude_types ≤ Prod.snd repl_input_before_ast_types ∧
        ∃ out_tenv,
          type_ds True (ienv_to_tenv (Prod.fst repl_input_prelude_types)) repl_input_basis_candle_prog
              (set_ids (Prod.snd repl_input_prelude_types) (Prod.snd repl_input_before_ast_types)) out_tenv ∧
            ienv_to_tenv (Prod.fst repl_input_before_ast_types) =
              extend_dec_tenv out_tenv (ienv_to_tenv (Prod.fst repl_input_prelude_types)) := by
  replayed

/- HOL4: ienv_ok ∅ (FST repl_input_ast_types) ∧ SND repl_input_before_ast_types ≤ SND repl_input_ast_types ∧
  ∃out_tenv.
    type_ds T (ienv_to_tenv (FST repl_input_before_ast_types)) ast_type_decs
      (set_ids (SND repl_input_before_ast_types) (SND repl_input_ast_types)) out_tenv ∧
    ienv_to_tenv (FST repl_input_ast_types) = extend_dec_tenv out_tenv (ienv_to_tenv (FST repl_input_before_ast_types)) -/
theorem repl_input_ast_types_sound :
    ienv_ok EMPTY (Prod.fst repl_input_ast_types) ∧
      Prod.snd repl_input_before_ast_types ≤ Prod.snd repl_input_ast_types ∧
        ∃ out_tenv,
          type_ds True (ienv_to_tenv (Prod.fst repl_input_before_ast_types)) ast_type_decs
              (set_ids (Prod.snd repl_input_before_ast_types) (Prod.snd repl_input_ast_types)) out_tenv ∧
            ienv_to_tenv (Prod.fst repl_input_ast_types) =
              extend_dec_tenv out_tenv (ienv_to_tenv (Prod.fst repl_input_before_ast_types)) := by
  replayed

/- HOL4: ienv_ok ∅ (FST repl_input_ast_module_types) ∧ SND repl_input_before_ast_types ≤ SND repl_input_ast_module_types ∧
  ∃out_tenv.
    type_ds T (ienv_to_tenv (FST repl_input_before_ast_types)) [Dmod «Ast» (ast_type_decs ++ ast_pp_decs)]
      (set_ids (SND repl_input_before_ast_types) (SND repl_input_ast_module_types)) out_tenv ∧
    ienv_to_tenv (FST repl_input_ast_module_types) =
    extend_dec_tenv out_tenv (ienv_to_tenv (FST repl_input_before_ast_types)) -/
theorem repl_input_ast_module_types_sound :
    ienv_ok EMPTY (Prod.fst repl_input_ast_module_types) ∧
      Prod.snd repl_input_before_ast_types ≤ Prod.snd repl_input_ast_module_types ∧
        ∃ out_tenv,
          type_ds True (ienv_to_tenv (Prod.fst repl_input_before_ast_types))
              [Dmod (implode (lit "Ast")) (APPEND ast_type_decs ast_pp_decs)]
              (set_ids (Prod.snd repl_input_before_ast_types) (Prod.snd repl_input_ast_module_types)) out_tenv ∧
            ienv_to_tenv (Prod.fst repl_input_ast_module_types) =
              extend_dec_tenv out_tenv (ienv_to_tenv (Prod.fst repl_input_before_ast_types)) := by
  replayed
end

/- HOL4: input_typing_witnesses catalogue slots tids tenv st env ctMap tenvS ∧ DISJOINT new_ids tids ∧
  DISJOINT new_ids prim_type_ids ∧ type_ds T tenv ds new_ids new_tenv ∧ Prog env st ds new_env new_st ⇒
  ∃new_map new_store.
    weakCT new_map ctMap ∧ store_type_extension tenvS new_store ∧
    input_typing_witnesses catalogue slots (tids ∪ new_ids) (extend_dec_tenv new_tenv tenv) new_st (new_env +++ env)
      new_map new_store ∧ type_all_env new_map new_store new_env new_tenv -/
theorem input_Prog_declarations_preserve {ffi : Type} [Nonempty ffi] (catalogue : fmap Nat (mlstring × Nat × Nat × List mlstring × List t → Prop)) (slots : fmap Nat t) (tids : Nat → Prop) (tenv : type_env) (st : state ffi) (env : sem_env v) (ctMap : fmap stamp (List mlstring × List t × Nat)) (tenvS : fmap Nat store_t) (new_ids : Nat → Prop) (ds : List dec) (new_tenv : type_env) (new_env : sem_env v) (new_st : state ffi) :
    input_typing_witnesses catalogue slots tids tenv st env ctMap tenvS ∧
        DISJOINT new_ids tids ∧
          DISJOINT new_ids prim_type_ids ∧ type_ds True tenv ds new_ids new_tenv ∧ Prog env st ds new_env new_st →
      ∃ new_map new_store,
        weakCT new_map ctMap ∧
          store_type_extension tenvS new_store ∧
            input_typing_witnesses catalogue slots (UNION tids new_ids) (extend_dec_tenv new_tenv tenv) new_st
                (extend_dec_env new_env env) new_map new_store ∧
              type_all_env new_map new_store new_env new_tenv := by
  replayed

/- HOL4: FLOOKUP ctMap (TypeStamp cn n pos) = NONE ⇒
  datatype_signature ctMap⟨TypeStamp cn n pos ↦ (ctor_params,ctor_fields,ti)⟩ other =
  datatype_signature ctMap other ∪ if ti = other then {(cn,n,pos,ctor_params,ctor_fields)} else ∅ -/
theorem input_signature_fresh_constructor (ctMap : fmap stamp (List mlstring × List t × Nat)) (cn : mlstring) (n : Nat) (pos : Nat) (ctor_params : List mlstring) (ctor_fields : List t) (ti : Nat) (other : Nat) :
    FLOOKUP ctMap (TypeStamp cn n pos) = none →
      datatype_signature (FUPDATE ctMap (TypeStamp cn n pos, ctor_params, ctor_fields, ti)) other =
        UNION (datatype_signature ctMap other)
          (if ti = other then INSERT (cn, n, pos, ctor_params, ctor_fields) EMPTY else EMPTY) := by
  replayed

/- HOL4: datatype_signature FEMPTY ti = ∅ -/
theorem input_signature_empty (ti : Nat) : datatype_signature FEMPTY ti = EMPTY := by
  replayed

/- HOL4: good_ctMap ctMap ⇒
  datatype_signature ctMap Tbool_num = {(«True»,bool_type_num,1,[],[]); («False»,bool_type_num,0,[],[])} ∧
  datatype_signature ctMap Tlist_num =
  {(«[]»,list_type_num,0,[«'a»],[]); («::»,list_type_num,1,[«'a»],[Tvar «'a»; Tlist (Tvar «'a»)])} -/
theorem input_primitive_signatures (ctMap : fmap stamp (List mlstring × List t × Nat)) :
    good_ctMap ctMap →
      datatype_signature ctMap Tbool_num =
          INSERT (implode (lit "True"), bool_type_num, 1, [], [])
            (INSERT (implode (lit "False"), bool_type_num, 0, [], []) EMPTY) ∧
        datatype_signature ctMap Tlist_num =
          INSERT (implode (lit "[]"), list_type_num, 0, [implode (lit "'a")], [])
            (INSERT
              (implode (lit "::"), list_type_num, 1, [implode (lit "'a")],
                [Tvar (implode (lit "'a")), Tlist (Tvar (implode (lit "'a")))])
              EMPTY) := by
  replayed

/- HOL4: good_ctMap ctMap ⇒ catalogue_matches input_primitive_catalogue ctMap -/
theorem input_primitive_catalogue_matches (ctMap : fmap stamp (List mlstring × List t × Nat)) :
    good_ctMap ctMap → catalogue_matches input_primitive_catalogue ctMap := by
  replayed

/- HOL4: FDOM input_primitive_catalogue = {Tbool_num; Tlist_num} -/
theorem input_primitive_catalogue_domain :
    FDOM input_primitive_catalogue = INSERT Tbool_num (INSERT Tlist_num EMPTY) := by
  replayed

/- HOL4: ∃ctMap. input_typing_witnesses input_primitive_catalogue FEMPTY ∅ prim_tenv (init_state ffi) init_env ctMap FEMPTY -/
theorem input_primitive_initialization {ffiT : Type} [Nonempty ffiT] (ffi : ffi_state ffiT) :
    ∃ ctMap,
      input_typing_witnesses input_primitive_catalogue FEMPTY EMPTY prim_tenv (init_state ffi) init_env ctMap FEMPTY := by
  replayed

/- HOL4: ienv_ok ∅ init_config ∧ ienv_to_tenv init_config = prim_tenv -/
theorem input_initial_type_environment : ienv_ok EMPTY init_config ∧ ienv_to_tenv init_config = prim_tenv := by
  replayed

/- HOL4: ienv_ok ∅ (FST repl_prog_types) ∧ SND repl_input_ast_module_types ≤ SND repl_prog_types ∧
  ∃out_tenv.
    type_ds T (ienv_to_tenv (FST repl_input_ast_module_types)) repl_suffix
      (set_ids (SND repl_input_ast_module_types) (SND repl_prog_types)) out_tenv ∧
    ienv_to_tenv (FST repl_prog_types) = extend_dec_tenv out_tenv (ienv_to_tenv (FST repl_input_ast_module_types)) -/
theorem repl_input_final_checkpoint_sound :
    ienv_ok EMPTY (Prod.fst repl_prog_types) ∧
      Prod.snd repl_input_ast_module_types ≤ Prod.snd repl_prog_types ∧
        ∃ out_tenv,
          type_ds True (ienv_to_tenv (Prod.fst repl_input_ast_module_types)) repl_suffix
              (set_ids (Prod.snd repl_input_ast_module_types) (Prod.snd repl_prog_types)) out_tenv ∧
            ienv_to_tenv (Prod.fst repl_prog_types) =
              extend_dec_tenv out_tenv (ienv_to_tenv (Prod.fst repl_input_ast_module_types)) := by
  replayed

/- HOL4: check_ctor_tenv (nsAppend input_prelude_allocation_tenvT prim_tenv.t) input_prelude_allocation_tds -/
theorem input_prelude_allocation_ctor_check :
    check_ctor_tenv («namespace».nsAppend input_prelude_allocation_tenvT (type_env.t prim_tenv))
      input_prelude_allocation_tds := by
  replayed

/- HOL4: input_prelude_allocation_ids = GENLIST (λoffset. start_type_id + offset) (LENGTH input_prelude_allocation_tds) -/
theorem input_prelude_allocation_ids_interval :
    input_prelude_allocation_ids = GENLIST (fun offset => start_type_id + offset) (LENGTH input_prelude_allocation_tds) := by
  replayed

/- HOL4: (ienv_to_tenv (FST repl_input_prelude_types)).v = prim_tenv.v -/
theorem input_prelude_allocation_value_namespace :
    type_env.v (ienv_to_tenv (Prod.fst repl_input_prelude_types)) = type_env.v prim_tenv := by
  replayed

/- HOL4: tenv_ok (ienv_to_tenv (FST repl_input_prelude_types)) -/
theorem input_prelude_allocation_environment_ok : tenv_ok (ienv_to_tenv (Prod.fst repl_input_prelude_types)) := by
  replayed

/- HOL4: (ienv_to_tenv (FST repl_input_prelude_types)).c =
  nsAppend
    (build_ctor_tenv (nsAppend input_prelude_allocation_tenvT prim_tenv.t) input_prelude_allocation_tds
       input_prelude_allocation_ids) prim_tenv.c -/
theorem input_prelude_allocation_constructor_namespace :
    type_env.c (ienv_to_tenv (Prod.fst repl_input_prelude_types)) =
      «namespace».nsAppend
        (build_ctor_tenv («namespace».nsAppend input_prelude_allocation_tenvT (type_env.t prim_tenv))
          input_prelude_allocation_tds input_prelude_allocation_ids)
        (type_env.c prim_tenv) := by
  replayed

/- HOL4: ALL_DISTINCT input_prelude_allocation_ids ∧
  DISJOINT (set input_prelude_allocation_ids) (set (Tlist_num::Tbool_num::prim_type_nums)) ∧
  LENGTH input_prelude_allocation_ids = LENGTH input_prelude_allocation_tds -/
theorem input_prelude_allocation_setup :
    ALL_DISTINCT input_prelude_allocation_ids ∧
      DISJOINT (LIST_TO_SET input_prelude_allocation_ids) (LIST_TO_SET (Tlist_num :: Tbool_num :: prim_type_nums)) ∧
        LENGTH input_prelude_allocation_ids = LENGTH input_prelude_allocation_tds := by
  replayed

/- HOL4: type_sound_invariant st env ctMap tenvS ∅ prim_tenv ∧
  DISJOINT (set input_prelude_allocation_ids) (FRANGE ((SND ∘ SND) o_f ctMap)) ⇒
  (let
     allocated = input_prelude_allocation_map st.next_type_stamp;
     result_map = allocated ⊌ ctMap;
     result_env = <|v := nsEmpty; c := build_tdefs st.next_type_stamp input_prelude_allocation_tds|> +++ env;
     result_st = st with next_type_stamp := st.next_type_stamp + LENGTH input_prelude_allocation_tds
   in
     type_sound_invariant result_st result_env result_map tenvS ∅ (ienv_to_tenv (FST repl_input_prelude_types)) ∧
     FRANGE ((SND ∘ SND) o_f result_map) DIFF FRANGE ((SND ∘ SND) o_f ctMap) ⊆ set input_prelude_allocation_ids ∧
     preserves_datatype_signatures (set input_prelude_allocation_ids) ctMap result_map ∧
     ∀ti. MEM ti input_prelude_allocation_ids ⇒ datatype_signature result_map ti = datatype_signature allocated ti) -/
theorem input_prelude_allocation_invariant {ffi : Type} [Nonempty ffi] (st : state ffi) (env : sem_env v) (ctMap : fmap stamp (List mlstring × List t × Nat)) (tenvS : fmap Nat store_t) :
    type_sound_invariant st env ctMap tenvS EMPTY prim_tenv ∧
        DISJOINT (LIST_TO_SET input_prelude_allocation_ids) (FRANGE (o_f (Prod.snd ∘ Prod.snd) ctMap)) →
      let allocated := input_prelude_allocation_map (state.next_type_stamp st);
      let result_map := FUNION allocated ctMap;
      let result_env :=
        extend_dec_env
          { v := «namespace».nsEmpty, c := build_tdefs (state.next_type_stamp st) input_prelude_allocation_tds :
            sem_env v }
          env;
      let result_st := { st with next_type_stamp := state.next_type_stamp st + LENGTH input_prelude_allocation_tds };
      type_sound_invariant result_st result_env result_map tenvS EMPTY
          (ienv_to_tenv (Prod.fst repl_input_prelude_types)) ∧
        SUBSET (DIFF (FRANGE (o_f (Prod.snd ∘ Prod.snd) result_map)) (FRANGE (o_f (Prod.snd ∘ Prod.snd) ctMap)))
            (LIST_TO_SET input_prelude_allocation_ids) ∧
          preserves_datatype_signatures (LIST_TO_SET input_prelude_allocation_ids) ctMap result_map ∧
            ∀ (ti : Nat),
              MEM ti input_prelude_allocation_ids →
                datatype_signature result_map ti = datatype_signature allocated ti := by
  replayed_by_kernel

/- HOL4: (init_state ffi).next_type_stamp = input_prelude_initial_stamp -/
theorem input_prelude_initial_stamp_from_state {ffiT : Type} [Nonempty ffiT] (ffi : ffi_state ffiT) :
    state.next_type_stamp (init_state ffi) = input_prelude_initial_stamp := by
  replayed

/- HOL4: EVERY (λ(ti,signature). datatype_signature (input_prelude_allocation_map input_prelude_initial_stamp) ti = signature)
    (FILTER (λ(ti,signature). MEM ti input_prelude_allocation_ids) repl_input_catalogue_entries) -/
theorem input_prelude_allocation_signatures :
    EVERY
      (fun (ti, signature) =>
        datatype_signature (input_prelude_allocation_map input_prelude_initial_stamp) ti = signature)
      (FILTER (fun (ti, _) => MEM ti input_prelude_allocation_ids) repl_input_catalogue_entries) := by
  replayed_by_kernel

/- HOL4: catalogue_matches input_prelude_catalogue (input_prelude_allocation_map input_prelude_initial_stamp) -/
theorem input_prelude_catalogue_matches :
    catalogue_matches input_prelude_catalogue (input_prelude_allocation_map input_prelude_initial_stamp) := by
  replayed

/- HOL4: input_prelude_catalogue = DRESTRICT repl_input_catalogue (set input_prelude_allocation_ids) -/
theorem input_prelude_catalogue_restriction :
    input_prelude_catalogue = DRESTRICT repl_input_catalogue (LIST_TO_SET input_prelude_allocation_ids) := by
  replayed

/- HOL4: FDOM input_prelude_catalogue = FDOM repl_input_catalogue ∩ set input_prelude_allocation_ids -/
theorem input_prelude_catalogue_domain_bound :
    FDOM input_prelude_catalogue = INTER (FDOM repl_input_catalogue) (LIST_TO_SET input_prelude_allocation_ids) := by
  replayed

/- HOL4: DISJOINT (set input_prelude_allocation_ids) (FRANGE ((SND ∘ SND) o_f ctMap)) ⇒
  catalogue_matches input_prelude_catalogue (input_prelude_allocation_map input_prelude_initial_stamp ⊌ ctMap) -/
theorem input_prelude_catalogue_extension (ctMap : fmap stamp (List mlstring × List t × Nat)) :
    DISJOINT (LIST_TO_SET input_prelude_allocation_ids) (FRANGE (o_f (Prod.snd ∘ Prod.snd) ctMap)) →
      catalogue_matches input_prelude_catalogue (FUNION (input_prelude_allocation_map input_prelude_initial_stamp) ctMap) := by
  replayed

/- HOL4: DISJOINT (set input_prelude_allocation_ids) prim_type_ids -/
theorem input_prelude_primitives_disjoint :
    DISJOINT (LIST_TO_SET input_prelude_allocation_ids) prim_type_ids := by
  replayed

/- HOL4: Prog init_env (init_state ffi) repl_input_prelude_prog input_prelude_decl_env (input_prelude_state ffi) -/
theorem input_prelude_Prog {ffiT : Type} [Nonempty ffiT] (ffi : ffi_state ffiT) :
    Prog init_env (init_state ffi) repl_input_prelude_prog input_prelude_decl_env (input_prelude_state ffi) := by
  replayed

/- HOL4: ∃ctMap.
    input_typing_witnesses input_seed_catalogue FEMPTY (set input_prelude_allocation_ids)
      (ienv_to_tenv (FST repl_input_prelude_types)) (input_prelude_state ffi) input_prelude_env ctMap FEMPTY -/
theorem input_prelude_initialization {ffiT : Type} [Nonempty ffiT] (ffi : ffi_state ffiT) :
    ∃ ctMap,
      input_typing_witnesses input_seed_catalogue FEMPTY (LIST_TO_SET input_prelude_allocation_ids)
        (ienv_to_tenv (Prod.fst repl_input_prelude_types)) (input_prelude_state ffi) input_prelude_env ctMap FEMPTY := by
  replayed

/- HOL4: Prog init_env (init_state ffi) ast_prefix_prog input_ast_prefix_decl_env (input_ast_prefix_state ffi) -/
theorem input_ast_prefix_Prog {α : Type} [Nonempty α] (ffi : ffi_state α) :
    Prog init_env (init_state ffi) ast_prefix_prog input_ast_prefix_decl_env (input_ast_prefix_state ffi) := by
  replayed

/- HOL4: DISJOINT (set_ids (SND repl_input_prelude_types) (SND repl_input_before_ast_types))
    (set input_prelude_allocation_ids ∪ prim_type_ids) ∧
  set input_prelude_allocation_ids ∪ set_ids (SND repl_input_prelude_types) (SND repl_input_before_ast_types) =
  set_ids start_type_id (SND repl_input_before_ast_types) -/
theorem input_basis_candle_allocation_setup :
    DISJOINT (set_ids (Prod.snd repl_input_prelude_types) (Prod.snd repl_input_before_ast_types))
        (UNION (LIST_TO_SET input_prelude_allocation_ids) prim_type_ids) ∧
      UNION (LIST_TO_SET input_prelude_allocation_ids)
          (set_ids (Prod.snd repl_input_prelude_types) (Prod.snd repl_input_before_ast_types)) =
        set_ids start_type_id (Prod.snd repl_input_before_ast_types) := by
  replayed

/- HOL4: input_ast_prefix_decl_env = basis_delta +++ input_prelude_decl_env ⇒
  input_ast_prefix_env = basis_delta +++ input_prelude_env -/
theorem input_ast_prefix_environment_append (basis_delta : sem_env v) :
    input_ast_prefix_decl_env = extend_dec_env basis_delta input_prelude_decl_env →
      input_ast_prefix_env = extend_dec_env basis_delta input_prelude_env := by
  replayed

/- HOL4: ∃ctMap tenvS.
    input_typing_witnesses input_seed_catalogue FEMPTY (set_ids start_type_id (SND repl_input_before_ast_types))
      (ienv_to_tenv (FST repl_input_before_ast_types)) (input_ast_prefix_state ffi) input_ast_prefix_env ctMap tenvS -/
theorem input_ast_prefix_initialization {ffiT : Type} [Nonempty ffiT] (ffi : ffi_state ffiT) :
    ∃ ctMap tenvS,
      input_typing_witnesses input_seed_catalogue FEMPTY (set_ids start_type_id (Prod.snd repl_input_before_ast_types))
        (ienv_to_tenv (Prod.fst repl_input_before_ast_types)) (input_ast_prefix_state ffi) input_ast_prefix_env ctMap
        tenvS := by
  replayed

/- HOL4: check_ctor_tenv (nsAppend input_ast_allocation_tenvT (ienv_to_tenv (FST repl_input_before_ast_types)).t)
    input_ast_allocation_tds -/
theorem input_ast_allocation_ctor_check :
    check_ctor_tenv
      («namespace».nsAppend input_ast_allocation_tenvT (type_env.t (ienv_to_tenv (Prod.fst repl_input_before_ast_types))))
      input_ast_allocation_tds := by
  replayed

/- HOL4: input_ast_allocation_ids =
  GENLIST (λoffset. SND repl_input_before_ast_types + offset) (LENGTH input_ast_allocation_tds) -/
theorem input_ast_allocation_ids_interval :
    input_ast_allocation_ids =
      GENLIST (fun offset => Prod.snd repl_input_before_ast_types + offset) (LENGTH input_ast_allocation_tds) := by
  replayed

/- HOL4: (ienv_to_tenv (FST repl_input_ast_types)).c =
  nsAppend
    (build_ctor_tenv (nsAppend input_ast_allocation_tenvT (ienv_to_tenv (FST repl_input_before_ast_types)).t)
       input_ast_allocation_tds input_ast_allocation_ids) (ienv_to_tenv (FST repl_input_before_ast_types)).c -/
theorem input_ast_allocation_constructor_namespace :
    type_env.c (ienv_to_tenv (Prod.fst repl_input_ast_types)) =
      «namespace».nsAppend
        (build_ctor_tenv
          («namespace».nsAppend input_ast_allocation_tenvT
            (type_env.t (ienv_to_tenv (Prod.fst repl_input_before_ast_types))))
          input_ast_allocation_tds input_ast_allocation_ids)
        (type_env.c (ienv_to_tenv (Prod.fst repl_input_before_ast_types))) := by
  replayed

/- HOL4: (ienv_to_tenv (FST repl_input_ast_types)).v = (ienv_to_tenv (FST repl_input_before_ast_types)).v -/
theorem input_ast_allocation_value_namespace :
    type_env.v (ienv_to_tenv (Prod.fst repl_input_ast_types)) =
      type_env.v (ienv_to_tenv (Prod.fst repl_input_before_ast_types)) := by
  replayed

/- HOL4: evaluate_decs st env ast_type_decs = evaluate_decs st env [Dtype NoLocs input_ast_allocation_tds] -/
theorem input_ast_allocation_evaluation {ffi : Type} [Nonempty ffi] (st : state ffi) (env : sem_env v) :
    evaluate_decs st env ast_type_decs = evaluate_decs st env [Dtype NoLocs input_ast_allocation_tds] := by
  replayed

/- HOL4: tenv_ok (ienv_to_tenv (FST repl_input_ast_types)) -/
theorem input_ast_allocation_environment_ok : tenv_ok (ienv_to_tenv (Prod.fst repl_input_ast_types)) := by
  replayed

/- HOL4: ALL_DISTINCT input_ast_allocation_ids ∧
  DISJOINT (set input_ast_allocation_ids) (set (Tlist_num::Tbool_num::prim_type_nums)) ∧
  LENGTH input_ast_allocation_ids = LENGTH input_ast_allocation_tds -/
theorem input_ast_allocation_setup :
    ALL_DISTINCT input_ast_allocation_ids ∧
      DISJOINT (LIST_TO_SET input_ast_allocation_ids) (LIST_TO_SET (Tlist_num :: Tbool_num :: prim_type_nums)) ∧
        LENGTH input_ast_allocation_ids = LENGTH input_ast_allocation_tds := by
  replayed

/- HOL4: type_sound_invariant st env ctMap tenvS ∅ (ienv_to_tenv (FST repl_input_before_ast_types)) ∧
  DISJOINT (set input_ast_allocation_ids) (FRANGE ((SND ∘ SND) o_f ctMap)) ⇒
  (let
     allocated = input_ast_allocation_map st.next_type_stamp;
     result_map = allocated ⊌ ctMap;
     result_env = <|v := nsEmpty; c := build_tdefs st.next_type_stamp input_ast_allocation_tds|> +++ env;
     result_st = st with next_type_stamp := st.next_type_stamp + LENGTH input_ast_allocation_tds
   in
     type_sound_invariant result_st result_env result_map tenvS ∅ (ienv_to_tenv (FST repl_input_ast_types)) ∧
     FRANGE ((SND ∘ SND) o_f result_map) DIFF FRANGE ((SND ∘ SND) o_f ctMap) ⊆ set input_ast_allocation_ids ∧
     preserves_datatype_signatures (set input_ast_allocation_ids) ctMap result_map ∧
     (∀ti. MEM ti input_ast_allocation_ids ⇒ datatype_signature result_map ti = datatype_signature allocated ti) ∧
     weakCT result_map ctMap ∧
     type_all_env result_map tenvS <|v := nsEmpty; c := build_tdefs st.next_type_stamp input_ast_allocation_tds|>
       <|v := nsEmpty;
         c :=
           build_ctor_tenv (nsAppend input_ast_allocation_tenvT (ienv_to_tenv (FST repl_input_before_ast_types)).t)
             input_ast_allocation_tds input_ast_allocation_ids; t := input_ast_allocation_tenvT|>) -/
theorem input_ast_allocation_invariant {ffi : Type} [Nonempty ffi] (st : state ffi) (env : sem_env v) (ctMap : fmap stamp (List mlstring × List t × Nat)) (tenvS : fmap Nat store_t) :
    type_sound_invariant st env ctMap tenvS EMPTY (ienv_to_tenv (Prod.fst repl_input_before_ast_types)) ∧
        DISJOINT (LIST_TO_SET input_ast_allocation_ids) (FRANGE (o_f (Prod.snd ∘ Prod.snd) ctMap)) →
      let allocated := input_ast_allocation_map (state.next_type_stamp st);
      let result_map := FUNION allocated ctMap;
      let result_env :=
        extend_dec_env
          { v := «namespace».nsEmpty, c := build_tdefs (state.next_type_stamp st) input_ast_allocation_tds : sem_env v }
          env;
      let result_st := { st with next_type_stamp := state.next_type_stamp st + LENGTH input_ast_allocation_tds };
      type_sound_invariant result_st result_env result_map tenvS EMPTY (ienv_to_tenv (Prod.fst repl_input_ast_types)) ∧
        SUBSET (DIFF (FRANGE (o_f (Prod.snd ∘ Prod.snd) result_map)) (FRANGE (o_f (Prod.snd ∘ Prod.snd) ctMap)))
            (LIST_TO_SET input_ast_allocation_ids) ∧
          preserves_datatype_signatures (LIST_TO_SET input_ast_allocation_ids) ctMap result_map ∧
            (∀ (ti : Nat),
                MEM ti input_ast_allocation_ids →
                  datatype_signature result_map ti = datatype_signature allocated ti) ∧
              weakCT result_map ctMap ∧
                type_all_env result_map tenvS
                  { v := «namespace».nsEmpty, c := build_tdefs (state.next_type_stamp st) input_ast_allocation_tds :
                    sem_env v }
                  {
                    v := «namespace».nsEmpty,
                    c :=
                      build_ctor_tenv
                        («namespace».nsAppend input_ast_allocation_tenvT
                          (type_env.t (ienv_to_tenv (Prod.fst repl_input_before_ast_types))))
                        input_ast_allocation_tds input_ast_allocation_ids,
                    t := input_ast_allocation_tenvT : type_env } := by
  replayed_by_kernel

/- HOL4: EVERY (λ(ti,signature). datatype_signature (input_ast_allocation_map input_ast_initial_stamp) ti = signature)
    (FILTER (λ(ti,signature). MEM ti input_ast_allocation_ids) repl_input_catalogue_entries) -/
theorem input_ast_allocation_signatures :
    EVERY (fun (ti, signature) => datatype_signature (input_ast_allocation_map input_ast_initial_stamp) ti = signature)
      (FILTER (fun (ti, _) => MEM ti input_ast_allocation_ids) repl_input_catalogue_entries) := by
  replayed_by_kernel

/- HOL4: catalogue_matches input_ast_catalogue (input_ast_allocation_map input_ast_initial_stamp) -/
theorem input_ast_catalogue_matches :
    catalogue_matches input_ast_catalogue (input_ast_allocation_map input_ast_initial_stamp) := by
  replayed

/- HOL4: input_ast_catalogue = DRESTRICT repl_input_catalogue (set input_ast_allocation_ids) -/
theorem input_ast_catalogue_restriction :
    input_ast_catalogue = DRESTRICT repl_input_catalogue (LIST_TO_SET input_ast_allocation_ids) := by
  replayed

/- HOL4: FDOM input_ast_catalogue = set input_ast_allocation_ids -/
theorem input_ast_catalogue_domain : FDOM input_ast_catalogue = LIST_TO_SET input_ast_allocation_ids := by
  replayed

/- HOL4: DISJOINT (set input_ast_allocation_ids) (FRANGE ((SND ∘ SND) o_f ctMap)) ⇒
  catalogue_matches input_ast_catalogue (input_ast_allocation_map input_ast_initial_stamp ⊌ ctMap) -/
theorem input_ast_catalogue_extension (ctMap : fmap stamp (List mlstring × List t × Nat)) :
    DISJOINT (LIST_TO_SET input_ast_allocation_ids) (FRANGE (o_f (Prod.snd ∘ Prod.snd) ctMap)) →
      catalogue_matches input_ast_catalogue (FUNION (input_ast_allocation_map input_ast_initial_stamp) ctMap) := by
  replayed

/- HOL4: prog_syntax_ok ast_prog -/
theorem input_ast_program_syntax : prog_syntax_ok ast_prog := by
  replayed

/- HOL4: Prog init_env (init_state ffi) ast_prog input_ast_decl_env (input_ast_state ffi) -/
theorem input_ast_Prog {α : Type} [Nonempty α] (ffi : ffi_state α) :
    Prog init_env (init_state ffi) ast_prog input_ast_decl_env (input_ast_state ffi) := by
  replayed

/- HOL4: ∃body_env.
    Prog input_ast_prefix_env (input_ast_prefix_state ffi) (ast_type_decs ++ ast_pp_decs) body_env (input_ast_state ffi) ∧
    input_ast_decl_env = write_mod «Ast» body_env empty_env +++ input_ast_prefix_decl_env -/
theorem input_ast_body_execution {ffiT : Type} [Nonempty ffiT] (ffi : ffi_state ffiT) :
    ∃ body_env,
      Prog input_ast_prefix_env (input_ast_prefix_state ffi) (APPEND ast_type_decs ast_pp_decs) body_env
          (input_ast_state ffi) ∧
        input_ast_decl_env = extend_dec_env (write_mod (implode (lit "Ast")) body_env empty_env) input_ast_prefix_decl_env := by
  replayed

/- HOL4: Prog env st ast_type_decs <|v := nsEmpty; c := build_tdefs st.next_type_stamp input_ast_allocation_tds|>
    (st with next_type_stamp := st.next_type_stamp + LENGTH input_ast_allocation_tds) -/
theorem input_ast_datatypes_Prog {ffi : Type} [Nonempty ffi] (env : sem_env v) (st : state ffi) :
    Prog env st ast_type_decs
      { v := «namespace».nsEmpty, c := build_tdefs (state.next_type_stamp st) input_ast_allocation_tds : sem_env v }
      { st with next_type_stamp := state.next_type_stamp st + LENGTH input_ast_allocation_tds } := by
  replayed

/- HOL4: (input_ast_prefix_state ffi).next_type_stamp = input_ast_initial_stamp -/
theorem input_ast_prefix_stamp {ffiT : Type} [Nonempty ffiT] (ffi : ffi_state ffiT) :
    state.next_type_stamp (input_ast_prefix_state ffi) = input_ast_initial_stamp := by
  replayed

/- HOL4: Prog input_ast_prefix_env (input_ast_prefix_state ffi) ast_type_decs input_ast_types_decl_env
    (input_ast_types_state ffi) -/
theorem input_ast_datatypes_actual_Prog {ffiT : Type} [Nonempty ffiT] (ffi : ffi_state ffiT) :
    Prog input_ast_prefix_env (input_ast_prefix_state ffi) ast_type_decs input_ast_types_decl_env
      (input_ast_types_state ffi) := by
  replayed

/- HOL4: ∃pp_env.
    Prog input_ast_types_env (input_ast_types_state ffi) ast_pp_decs pp_env (input_ast_state ffi) ∧
    input_ast_decl_env = write_mod «Ast» (pp_env +++ input_ast_types_decl_env) empty_env +++ input_ast_prefix_decl_env -/
theorem input_ast_pp_execution {ffiT : Type} [Nonempty ffiT] (ffi : ffi_state ffiT) :
    ∃ pp_env,
      Prog input_ast_types_env (input_ast_types_state ffi) ast_pp_decs pp_env (input_ast_state ffi) ∧
        input_ast_decl_env =
          extend_dec_env (write_mod (implode (lit "Ast")) (extend_dec_env pp_env input_ast_types_decl_env) empty_env)
            input_ast_prefix_decl_env := by
  replayed

/- HOL4: repl_input_catalogue = input_ast_catalogue ⊌ input_seed_catalogue -/
theorem input_joint_catalogue_partition :
    repl_input_catalogue = FUNION input_ast_catalogue input_seed_catalogue := by
  replayed

/- HOL4: ∃ctMap tenvS.
    input_typing_witnesses repl_input_catalogue FEMPTY (set_ids start_type_id (SND repl_input_ast_types))
      (ienv_to_tenv (FST repl_input_ast_types)) (input_ast_types_state ffi) input_ast_types_env ctMap tenvS ∧
    type_all_env ctMap tenvS input_ast_types_decl_env input_ast_types_tenv ∧
    type_all_env ctMap tenvS input_ast_prefix_env (ienv_to_tenv (FST repl_input_before_ast_types)) -/
theorem input_ast_datatypes_initialization {ffiT : Type} [Nonempty ffiT] (ffi : ffi_state ffiT) :
    ∃ ctMap tenvS,
      input_typing_witnesses repl_input_catalogue FEMPTY (set_ids start_type_id (Prod.snd repl_input_ast_types))
          (ienv_to_tenv (Prod.fst repl_input_ast_types)) (input_ast_types_state ffi) input_ast_types_env ctMap tenvS ∧
        type_all_env ctMap tenvS input_ast_types_decl_env input_ast_types_tenv ∧
          type_all_env ctMap tenvS input_ast_prefix_env (ienv_to_tenv (Prod.fst repl_input_before_ast_types)) := by
  replayed

/- HOL4: type_ds T (ienv_to_tenv (FST repl_input_ast_types)) ast_pp_decs ∅ input_ast_pp_tenv -/
theorem input_ast_pp_typing :
    type_ds True (ienv_to_tenv (Prod.fst repl_input_ast_types)) ast_pp_decs EMPTY input_ast_pp_tenv := by
  replayed

/- HOL4: (extend_dec_tenv (tenvLift «Ast» input_ast_exports_tenv) (ienv_to_tenv (FST repl_input_before_ast_types))).c =
  (ienv_to_tenv (FST repl_input_ast_module_types)).c ∧
  (extend_dec_tenv (tenvLift «Ast» input_ast_exports_tenv) (ienv_to_tenv (FST repl_input_before_ast_types))).v =
  (ienv_to_tenv (FST repl_input_ast_module_types)).v -/
theorem input_ast_module_static_components :
    type_env.c
          (extend_dec_tenv (tenvLift (implode (lit "Ast")) input_ast_exports_tenv)
            (ienv_to_tenv (Prod.fst repl_input_before_ast_types))) =
        type_env.c (ienv_to_tenv (Prod.fst repl_input_ast_module_types)) ∧
      type_env.v
          (extend_dec_tenv (tenvLift (implode (lit "Ast")) input_ast_exports_tenv)
            (ienv_to_tenv (Prod.fst repl_input_before_ast_types))) =
        type_env.v (ienv_to_tenv (Prod.fst repl_input_ast_module_types)) := by
  replayed

/- HOL4: ∃pp_env ctMap tenvS.
    input_ast_decl_env = write_mod «Ast» (pp_env +++ input_ast_types_decl_env) empty_env +++ input_ast_prefix_decl_env ∧
    input_typing_witnesses repl_input_catalogue FEMPTY (set_ids start_type_id (SND repl_input_ast_types))
      input_ast_body_tenv (input_ast_state ffi) (pp_env +++ input_ast_types_env) ctMap tenvS ∧
    type_all_env ctMap tenvS pp_env input_ast_pp_tenv ∧
    type_all_env ctMap tenvS input_ast_types_decl_env input_ast_types_tenv ∧
    type_all_env ctMap tenvS input_ast_prefix_env (ienv_to_tenv (FST repl_input_before_ast_types)) -/
theorem input_ast_pp_initialization {ffiT : Type} [Nonempty ffiT] (ffi : ffi_state ffiT) :
    ∃ pp_env ctMap tenvS,
      input_ast_decl_env =
          extend_dec_env (write_mod (implode (lit "Ast")) (extend_dec_env pp_env input_ast_types_decl_env) empty_env)
            input_ast_prefix_decl_env ∧
        input_typing_witnesses repl_input_catalogue FEMPTY (set_ids start_type_id (Prod.snd repl_input_ast_types))
            input_ast_body_tenv (input_ast_state ffi) (extend_dec_env pp_env input_ast_types_env) ctMap tenvS ∧
          type_all_env ctMap tenvS pp_env input_ast_pp_tenv ∧
            type_all_env ctMap tenvS input_ast_types_decl_env input_ast_types_tenv ∧
              type_all_env ctMap tenvS input_ast_prefix_env (ienv_to_tenv (Prod.fst repl_input_before_ast_types)) := by
  replayed

/- HOL4: input_ast_decl_env = module_delta +++ input_ast_prefix_decl_env ⇒
  input_ast_env = module_delta +++ input_ast_prefix_env -/
theorem input_ast_environment_append (module_delta : sem_env v) :
    input_ast_decl_env = extend_dec_env module_delta input_ast_prefix_decl_env →
      input_ast_env = extend_dec_env module_delta input_ast_prefix_env := by
  replayed

/- HOL4: tenv_ok (ienv_to_tenv (FST repl_input_ast_module_types)) -/
theorem input_ast_module_environment_ok : tenv_ok (ienv_to_tenv (Prod.fst repl_input_ast_module_types)) := by
  replayed

/- HOL4: SND repl_input_ast_types = SND repl_input_ast_module_types -/
theorem input_ast_module_counter : Prod.snd repl_input_ast_types = Prod.snd repl_input_ast_module_types := by
  replayed

/- HOL4: ∃ctMap tenvS.
    input_typing_witnesses repl_input_catalogue FEMPTY (set_ids start_type_id (SND repl_input_ast_module_types))
      (ienv_to_tenv (FST repl_input_ast_module_types)) (input_ast_state ffi) input_ast_env ctMap tenvS -/
theorem input_ast_module_initialization {ffiT : Type} [Nonempty ffiT] (ffi : ffi_state ffiT) :
    ∃ ctMap tenvS,
      input_typing_witnesses repl_input_catalogue FEMPTY (set_ids start_type_id (Prod.snd repl_input_ast_module_types))
        (ienv_to_tenv (Prod.fst repl_input_ast_module_types)) (input_ast_state ffi) input_ast_env ctMap tenvS := by
  replayed

/- HOL4: Prog init_env (init_state ffi) repl_prog input_repl_decl_env (input_repl_state ffi) -/
theorem input_repl_Prog {α : Type} [Nonempty α] (ffi : ffi_state α) :
    Prog init_env (init_state ffi) repl_prog input_repl_decl_env (input_repl_state ffi) := by
  replayed

/- HOL4: ∃suffix_env.
    Prog input_ast_env (input_ast_state ffi) repl_suffix suffix_env (input_repl_state ffi) ∧
    input_repl_decl_env = suffix_env +++ input_ast_decl_env -/
theorem input_repl_suffix_execution {ffiT : Type} [Nonempty ffiT] (ffi : ffi_state ffiT) :
    ∃ suffix_env,
      Prog input_ast_env (input_ast_state ffi) repl_suffix suffix_env (input_repl_state ffi) ∧
        input_repl_decl_env = extend_dec_env suffix_env input_ast_decl_env := by
  replayed

/- HOL4: input_repl_decl_env = suffix_env +++ input_ast_decl_env ⇒ repl_prog_env = suffix_env +++ input_ast_env -/
theorem input_repl_environment_append (suffix_env : sem_env v) :
    input_repl_decl_env = extend_dec_env suffix_env input_ast_decl_env →
      repl_prog_env = extend_dec_env suffix_env input_ast_env := by
  replayed

/- HOL4: DISJOINT (set_ids (SND repl_input_ast_module_types) (SND repl_prog_types))
    (set_ids start_type_id (SND repl_input_ast_module_types) ∪ prim_type_ids) ∧
  set_ids start_type_id (SND repl_input_ast_module_types) ∪
  set_ids (SND repl_input_ast_module_types) (SND repl_prog_types) = set_ids start_type_id (SND repl_prog_types) -/
theorem input_repl_suffix_allocation_setup :
    DISJOINT (set_ids (Prod.snd repl_input_ast_module_types) (Prod.snd repl_prog_types))
        (UNION (set_ids start_type_id (Prod.snd repl_input_ast_module_types)) prim_type_ids) ∧
      UNION (set_ids start_type_id (Prod.snd repl_input_ast_module_types))
          (set_ids (Prod.snd repl_input_ast_module_types) (Prod.snd repl_prog_types)) =
        set_ids start_type_id (Prod.snd repl_prog_types) := by
  replayed

/- HOL4: ∃ctMap tenvS.
    input_typing_witnesses repl_input_catalogue FEMPTY (set_ids start_type_id (SND repl_prog_types))
      (ienv_to_tenv (FST repl_prog_types)) (input_repl_state ffi) repl_prog_env ctMap tenvS -/
theorem input_repl_initialization {ffiT : Type} [Nonempty ffiT] (ffi : ffi_state ffiT) :
    ∃ ctMap tenvS,
      input_typing_witnesses repl_input_catalogue FEMPTY (set_ids start_type_id (Prod.snd repl_prog_types))
        (ienv_to_tenv (Prod.fst repl_prog_types)) (input_repl_state ffi) repl_prog_env ctMap tenvS := by
  replayed

/- HOL4: ∀tenvS ctMap.
    type_all_env ctMap tenvS repl_prog_env (ienv_to_tenv (FST repl_prog_types)) ⇒
    input_slots_hold repl_input_slots tenvS -/
theorem repl_input_slots_from_environment (tenvS : fmap Nat store_t) (ctMap : fmap stamp (List mlstring × List t × Nat)) :
    type_all_env ctMap tenvS repl_prog_env (ienv_to_tenv (Prod.fst repl_prog_types)) →
      input_slots_hold repl_input_slots tenvS := by
  replayed

/- HOL4: initial_input_certificate repl_input_catalogue repl_input_slots (set_ids start_type_id (SND repl_prog_types))
    (ienv_to_tenv (FST repl_prog_types)) (input_repl_state ffi) repl_prog_env -/
theorem repl_initial_input_certificate {ffiT : Type} [Nonempty ffiT] (ffi : ffi_state ffiT) :
    initial_input_certificate repl_input_catalogue repl_input_slots (set_ids start_type_id (Prod.snd repl_prog_types))
      (ienv_to_tenv (Prod.fst repl_prog_types)) (input_repl_state ffi) repl_prog_env := by
  replayed
end repl_inputInit
