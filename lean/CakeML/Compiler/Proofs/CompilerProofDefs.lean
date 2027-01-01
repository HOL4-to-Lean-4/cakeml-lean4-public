import CakeML.Prelude.M21Library
import CakeML.Compiler.Compiler
import CakeML.Semantics.Semantics
import CakeML.Compiler.Backend.Semantics.TargetSem
import CakeML.Semantics.Proofs.EvaluateProps
import CakeML.Semantics.Proofs.TypeSound
import CakeML.Semantics.Proofs.TypeSoundInvariants
import CakeML.Compiler.Parsing.Proofs.PegSound
import CakeML.Compiler.Parsing.Proofs.PegComplete
import CakeML.Compiler.Inference.Infer
import CakeML.Compiler.Inference.Proofs.InferSound
import CakeML.Compiler.Inference.Proofs.InferComplete
import CakeML.Compiler.Inference.InferProps
import CakeML.Compiler.Inference.Proofs.EnvRel
import CakeML.Compiler.Backend.Proofs.LabToTargetProof
import CakeML.Compiler.Backend.Proofs.BackendProofDefs
import CakeML.Compiler.Encoders.Asm.Asm
import CakeML.Semantics.Ast
import CakeML.Semantics.Ffi.Ffi
import CakeML.Basis.Pure.Mlstring
import CakeML.Semantics.PrimTypes
import CakeML.Semantics.SemanticPrimitives
import CakeML.Semantics.TypeSystem
import CakeML.Compiler.Inference.Proofs.TypeDCanon

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace compilerProof
open HOL
open asm (asm_config)
open ast (dec)
open backendProof (backend_config_ok mc_init_ok)
open envRel (env_rel)
open ffi (ffi_state)
open infer (inf_env start_type_id)
open inferProps (inf_set_tids_ienv)
open lab_to_targetProof (mc_conf_ok)
open mlstring (mlstring)
open primTypes (prim_sem_env prim_tenv prim_type_ids)
open semanticPrimitives (sem_env stamp v)
open targetSem (machine_config)
open typeSoundInvariants (store_t type_sound_invariant)
open typeSystem (t type_env)
open type_dCanon (set_tids_tenv)

/- HOL4: ∀cc mc.
    config_ok cc mc ⇔
    env_rel prim_tenv cc.inferencer_config ∧ inf_set_tids_ienv prim_type_ids cc.inferencer_config ∧ ¬cc.input_is_sexp ∧
    ¬cc.exclude_prelude ∧ ¬cc.skip_type_inference ∧ ¬cc.only_print_types ∧ ¬cc.only_print_sexp ∧
    backend_config_ok cc.asm_config cc.backend_config ∧ mc_conf_ok mc ∧ mc_init_ok cc.asm_config cc.backend_config mc -/
def config_ok {α β γ : Type} (cc : compiler.config) (mc : machine_config α β γ) : Prop :=
  env_rel prim_tenv (compiler.config.inferencer_config cc) ∧
    inf_set_tids_ienv prim_type_ids (compiler.config.inferencer_config cc) ∧
      ¬compiler.config.input_is_sexp cc ∧
        ¬compiler.config.exclude_prelude cc ∧
          ¬compiler.config.skip_type_inference cc ∧
            ¬compiler.config.only_print_types cc ∧
              ¬compiler.config.only_print_sexp cc ∧
                backend_config_ok (compiler.config.asm_config cc) (compiler.config.backend_config cc) ∧
                  mc_conf_ok mc ∧ mc_init_ok (compiler.config.asm_config cc) (compiler.config.backend_config cc) mc

/- HOL4: ∀st cc mc.
    initial_condition st cc mc ⇔
    (st.sem_st,st.sem_env) = THE (prim_sem_env st.sem_st.ffi) ∧
    (∃ctMap.
       type_sound_invariant st.sem_st st.sem_env ctMap FEMPTY ∅ st.tenv ∧ FRANGE ((SND ∘ SND) o_f ctMap) ⊆ st.type_ids) ∧
    env_rel st.tenv cc.inferencer_config ∧ st.type_ids = count start_type_id ∧
    set_tids_tenv (count start_type_id) st.tenv ∧ inf_set_tids_ienv (count start_type_id) cc.inferencer_config ∧
    ¬cc.input_is_sexp ∧ ¬cc.exclude_prelude ∧ ¬cc.skip_type_inference ∧ ¬cc.only_print_types ∧ ¬cc.only_print_sexp ∧
    backend_config_ok cc.asm_config cc.backend_config ∧ mc_conf_ok mc ∧ mc_init_ok cc.asm_config cc.backend_config mc -/
def initial_condition {α β γ ffi : Type} [Nonempty ffi] (st : semantics.state ffi) (cc : compiler.config) (mc : machine_config α β γ) : Prop :=
  (semantics.state.sem_st st, semantics.state.sem_env st) =
      THE (prim_sem_env (semanticPrimitives.state.ffi (semantics.state.sem_st st))) ∧
    (∃ ctMap,
        type_sound_invariant (semantics.state.sem_st st) (semantics.state.sem_env st) ctMap FEMPTY EMPTY
            (semantics.state.tenv st) ∧
          SUBSET (FRANGE (o_f (Prod.snd ∘ Prod.snd) ctMap)) (semantics.state.type_ids st)) ∧
      env_rel (semantics.state.tenv st) (compiler.config.inferencer_config cc) ∧
        semantics.state.type_ids st = count start_type_id ∧
          set_tids_tenv (count start_type_id) (semantics.state.tenv st) ∧
            inf_set_tids_ienv (count start_type_id) (compiler.config.inferencer_config cc) ∧
              ¬compiler.config.input_is_sexp cc ∧
                ¬compiler.config.exclude_prelude cc ∧
                  ¬compiler.config.skip_type_inference cc ∧
                    ¬compiler.config.only_print_types cc ∧
                      ¬compiler.config.only_print_sexp cc ∧
                        backend_config_ok (compiler.config.asm_config cc) (compiler.config.backend_config cc) ∧
                          mc_conf_ok mc ∧
                            mc_init_ok (compiler.config.asm_config cc) (compiler.config.backend_config cc) mc

/- HOL4: ∀cc mc ms. read_limits cc mc ms = read_limits cc.asm_config cc.backend_config mc ms -/
def read_limits {α β γ : Type} (cc : compiler.config) (mc : machine_config α β γ) (ms : β) : Nat × Nat :=
  backendProof.read_limits (compiler.config.asm_config cc) (compiler.config.backend_config cc) mc ms

/- HOL4: ∀ffi po cc. is_safe_for_space (:α) ffi po cc = is_safe_for_space (:α) ffi po cc.asm_config cc.backend_config -/
def is_safe_for_space {β : Type} [Nonempty β] (α : Type) (ffi : ffi_state β) (po : Nat → Nat → Prop) (cc : compiler.config) : List dec → Nat × Nat → Prop :=
  backendProof.is_safe_for_space α ffi po (compiler.config.asm_config cc) (compiler.config.backend_config cc)

end compilerProof
