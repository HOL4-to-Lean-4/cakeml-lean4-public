import CakeML.Prelude.M25Library
import CakeML.Compiler.Repl.ReplInputInitDefs
import CakeML.Compiler.Repl.ReplInitTypesDefs
import CakeML.Basis.AstProg
import CakeML.Semantics.Proofs.TypeSound
import CakeML.Compiler.Inference.Proofs.InferSound
import CakeML.Compiler.Inference.InferProps
import CakeML.Compiler.Inference.Proofs.EnvRel
import CakeML.Semantics.Proofs.PrimSemEnv
import CakeML.Translator.MlProg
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

section
set_option maxRecDepth 100000
open typeSystem primTypes
theorem AuxInit.next_before : Prod.snd repl_input_before_ast_types = 34 := by rfl
theorem AuxInit.next_ast : Prod.snd repl_input_ast_types = 53 := by rfl
theorem AuxInit.start_id : start_type_id = 15 := by rfl
theorem AuxInit.ast_ids : input_ast_allocation_ids = [34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52] := by rfl
theorem AuxInit.keys_update (l : List (Nat × (mlstring.mlstring × Nat × Nat × List mlstring.mlstring × List t → Prop))) : ∀ (f : fmap Nat (mlstring.mlstring × Nat × Nat × List mlstring.mlstring × List t → Prop)) n, (FUPDATE_LIST f l).look n ≠ none → f.look n ≠ none ∨ n ∈ l.map Prod.fst := by
  induction l with
  | nil => intro f n h; exact Or.inl h
  | cons a l ih =>
    intro f n h
    rcases ih _ n h with h | h
    · by_cases e : n = a.1
      · exact Or.inr (by simp [e])
      · refine Or.inl fun k => h ?_
        simp [FUPDATE, e, k]
    · exact Or.inr (by simp [h])
theorem AuxInit.prelude_ids : input_prelude_allocation_ids = [15,16,17] := by rfl
theorem AuxInit.mem_filter {α : Type} (Q : α → Prop) : ∀ (l : List α) (a : α), a ∈ FILTER Q l → Q a
  | [], _, h => nomatch h
  | b :: l, a, h => by
    simp only [FILTER] at h
    split at h
    · rcases List.mem_cons.1 h with rfl | h
      · assumption
      · exact AuxInit.mem_filter Q l a h
    · exact AuxInit.mem_filter Q l a h
theorem AuxInit.keys_filter (P : Nat → Prop) (l : List (Nat × (mlstring.mlstring × Nat × Nat × List mlstring.mlstring × List t → Prop))) (n : Nat) :
    (FUPDATE_LIST FEMPTY (FILTER (fun (x : Nat × _) => P x.1) l)).look n ≠ none → P n := by
  intro h
  rcases AuxInit.keys_update _ _ _ h with h | h
  · exact absurd rfl h
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 h
    exact AuxInit.mem_filter (fun (x : Nat × _) => P x.1) l a ha

/- HOL4: DISJOINT (set input_ast_allocation_ids) (set_ids start_type_id (SND repl_input_before_ast_types) ∪ prim_type_ids) ∧
  DISJOINT (FDOM input_seed_catalogue) (set input_ast_allocation_ids) ∧
  set_ids start_type_id (SND repl_input_before_ast_types) ∪ set input_ast_allocation_ids =
  set_ids start_type_id (SND repl_input_ast_types) -/
theorem input_ast_joint_allocation_setup :
    DISJOINT (LIST_TO_SET input_ast_allocation_ids)
        (UNION (set_ids start_type_id (Prod.snd repl_input_before_ast_types)) prim_type_ids) ∧
      DISJOINT (FDOM input_seed_catalogue) (LIST_TO_SET input_ast_allocation_ids) ∧
        UNION (set_ids start_type_id (Prod.snd repl_input_before_ast_types)) (LIST_TO_SET input_ast_allocation_ids) =
          set_ids start_type_id (Prod.snd repl_input_ast_types) := by
  rw [AuxInit.next_before, AuxInit.next_ast, AuxInit.start_id, AuxInit.ast_ids]
  have hm : ∀ x, LIST_TO_SET [34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52] x ↔ 34 ≤ x ∧ x < 53 := by
    intro x; simp only [LIST_TO_SET, List.mem_cons, List.not_mem_nil, or_false]; omega
  have hp : ∀ x, prim_type_ids x → x < 15 := by
    intro x h
    simp only [prim_type_ids, prim_type_nums, LIST_TO_SET, List.mem_cons, List.not_mem_nil, or_false, Tlist_num, Tbool_num, Tarray_num, Tchar_num, Texn_num, Tfn_num, Tint_num, Tref_num, Tstring_num, Ttup_num, Tvector_num, Tword64_num, Tword8_num, Tword8array_num, Tdouble_num] at h
    omega
  refine ⟨?_, ?_, ?_⟩
  · funext x; refine eq_false ?_
    rintro ⟨h1, h2⟩
    have h1 := (hm x).1 h1
    rcases h2 with h2 | h2
    · exact absurd h2.2 (by omega)
    · have := hp x h2; omega
  · funext x; refine eq_false ?_
    rintro ⟨h1, h2⟩
    have h2 := (hm x).1 h2
    have h1 : (input_seed_catalogue.look x).isSome := h1
    have : x ∈ [15,16,17] ∨ x ∈ [1,6] := by
      simp only [input_seed_catalogue, FUNION] at h1
      split at h1
      · rename_i y e
        refine Or.inl ?_
        have := AuxInit.keys_filter (fun n => MEM n input_prelude_allocation_ids) repl_input_catalogue_entries x (by
          intro k; have k : input_prelude_catalogue.look x = none := k; rw [e] at k; cases k)
        rw [AuxInit.prelude_ids] at this; exact this
      · refine Or.inr (AuxInit.keys_filter (fun n => IN n (LIST_TO_SET [Tbool_num, Tlist_num])) repl_input_catalogue_entries x (by
          intro k; have k : input_primitive_catalogue.look x = none := k; rw [k] at h1; cases h1))
    simp at this; omega
  · funext x; refine propext ⟨?_, ?_⟩
    · rintro (h | h)
      · exact ⟨h.1, by have := h.2; omega⟩
      · have := (hm x).1 h; exact ⟨by omega, this.2⟩
    · rintro ⟨a, b⟩
      by_cases h : x < 34
      · exact Or.inl ⟨a, h⟩
      · exact Or.inr ((hm x).2 ⟨by omega, b⟩)
end



end repl_inputInit
