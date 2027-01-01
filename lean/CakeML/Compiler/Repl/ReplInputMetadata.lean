import CakeML.Prelude.M25Library
import CakeML.Compiler.Repl.ReplInputMetadataDefs
import CakeML.Compiler.Repl.ReplInputMetadataBase
import CakeML.Basis.AstProg
import CakeML.Compiler.Repl.ReplInitTypesDefs
import CakeML.Compiler.Inference.Proofs.EnvRel
import CakeML.Translator.MlProg
import CakeML.Semantics.PrimTypes
import CakeML.Compiler.Inference.InferCv
import CakeML.Compiler.Inference.Proofs.InferSound
import CakeML.CvTranslator.BackendCv
import CakeML.Semantics.TypeSystem
import CakeML.Semantics.SemanticPrimitives
import CakeML.Semantics.Ast
import CakeML.Compiler.Inference.Infer
import CakeML.Compiler.Inference.InferT
import CakeML.Translator.Monadic.MonadBase.MlMonadBase
import CakeML.Basis.Pure.Mlstring
import CakeML.Compiler.Repl.ReplModuleProg
import CakeML.Replay.ReplProofsAll
import CakeML.Replay.ReplayedByKernel

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace repl_inputMetadata
set_option autoImplicit false
open HOL
open AstProg (ast_pp_decs ast_prefix_prog)
open ast (dec locs)
open envRel (ienv_to_tenv)
open infer (inf_env infer_ds infer_st)
open inferSound (set_ids)
open infer_t (infer_t)
open ml_monadBase (M_success exc)
open ml_prog (prog_syntax_ok)
open mlstring (implode mlstring)
open repl_init_types (repl_dec_type_id repl_input_type repl_prog_env repl_prog_types)
open repl_moduleProg (repl_prog)
open semanticPrimitives (Loc sem_env v)
open typeSystem (Tbool Texn Tref Tstring t type_env)

/- HOL4: ALL_DISTINCT (MAP SND repl_ast_type_ids) -/
theorem repl_ast_type_ids_distinct : ALL_DISTINCT (MAP Prod.snd repl_ast_type_ids) := by
  replayed

/- HOL4: ALOOKUP repl_ast_type_ids «dec» = SOME repl_dec_type_id -/
theorem repl_ast_root_type_ids : ALOOKUP repl_ast_type_ids (implode (lit "dec")) = some repl_dec_type_id := by
  replayed

/- HOL4: ALL_DISTINCT (MAP FST repl_input_catalogue_entries) -/
theorem repl_input_catalogue_keys_distinct : ALL_DISTINCT (MAP Prod.fst repl_input_catalogue_entries) := by
  replayed

/- HOL4: FDOM repl_input_catalogue = repl_input_datatype_ids -/
theorem repl_input_catalogue_domain : FDOM repl_input_catalogue = repl_input_datatype_ids := by
  replayed

/- HOL4: nsLookup (ienv_to_tenv (FST repl_prog_types)).v (Long «Repl» (Short «isEOF»)) = SOME (0,Tref Tbool) ∧
  nsLookup (ienv_to_tenv (FST repl_prog_types)).v (Long «Repl» (Short «nextInput»)) = SOME (0,Tref repl_input_type) ∧
  nsLookup (ienv_to_tenv (FST repl_prog_types)).v (Long «Repl» (Short «errorMessage»)) = SOME (0,Tref Tstring) ∧
  nsLookup (ienv_to_tenv (FST repl_prog_types)).v (Long «Repl» (Short «exn»)) = SOME (0,Tref Texn) -/
theorem repl_input_slot_types :
    «namespace».nsLookup (type_env.v (ienv_to_tenv (Prod.fst repl_prog_types)))
          («namespace».Long (implode (lit "Repl")) («namespace».Short (implode (lit "isEOF")))) =
        some (0, Tref Tbool) ∧
      «namespace».nsLookup (type_env.v (ienv_to_tenv (Prod.fst repl_prog_types)))
            («namespace».Long (implode (lit "Repl")) («namespace».Short (implode (lit "nextInput")))) =
          some (0, Tref repl_input_type) ∧
        «namespace».nsLookup (type_env.v (ienv_to_tenv (Prod.fst repl_prog_types)))
              («namespace».Long (implode (lit "Repl")) («namespace».Short (implode (lit "errorMessage")))) =
            some (0, Tref Tstring) ∧
          «namespace».nsLookup (type_env.v (ienv_to_tenv (Prod.fst repl_prog_types)))
              («namespace».Long (implode (lit "Repl")) («namespace».Short (implode (lit "exn")))) =
            some (0, Tref Texn) := by
  replayed

/- HOL4: nsLookup repl_prog_env.v (Long «Repl» (Short «isEOF»)) = SOME (Loc T 10) ∧
  nsLookup repl_prog_env.v (Long «Repl» (Short «nextInput»)) = SOME (Loc T 11) ∧
  nsLookup repl_prog_env.v (Long «Repl» (Short «errorMessage»)) = SOME (Loc T 12) ∧
  nsLookup repl_prog_env.v (Long «Repl» (Short «exn»)) = SOME (Loc T 9) -/
theorem repl_input_slot_values :
    «namespace».nsLookup (sem_env.v repl_prog_env)
          («namespace».Long (implode (lit "Repl")) («namespace».Short (implode (lit "isEOF")))) =
        some (Loc True 10) ∧
      «namespace».nsLookup (sem_env.v repl_prog_env)
            («namespace».Long (implode (lit "Repl")) («namespace».Short (implode (lit "nextInput")))) =
          some (Loc True 11) ∧
        «namespace».nsLookup (sem_env.v repl_prog_env)
              («namespace».Long (implode (lit "Repl")) («namespace».Short (implode (lit "errorMessage")))) =
            some (Loc True 12) ∧
          «namespace».nsLookup (sem_env.v repl_prog_env)
              («namespace».Long (implode (lit "Repl")) («namespace».Short (implode (lit "exn")))) =
            some (Loc True 9) := by
  replayed

/- HOL4: ALL_DISTINCT (MAP FST repl_input_slot_entries) -/
theorem repl_input_slot_locations_distinct : ALL_DISTINCT (MAP Prod.fst repl_input_slot_entries) := by
  replayed

/- HOL4: ast_prefix_prog = repl_input_prelude_prog ++ repl_input_basis_candle_prog -/
theorem repl_input_prefix_partition :
    ast_prefix_prog = APPEND repl_input_prelude_prog repl_input_basis_candle_prog := by
  replayed

/- HOL4: repl_input_final_types = repl_prog_types -/
theorem repl_input_stage_final_types : repl_input_final_types = repl_prog_types := by
  replayed

/- HOL4: set_ids <|next_uvar := 0; subst := FEMPTY; next_id := 53|>.next_id input_ast_pp_infer_state.next_id = ∅ -/
theorem input_ast_pp_allocation_interval :
    set_ids (infer_st.next_id { next_uvar := 0, subst := FEMPTY, next_id := 53 : infer_st })
        (infer_st.next_id input_ast_pp_infer_state) =
      EMPTY := by
  replayed

/- HOL4: prog_syntax_ok ast_prefix_prog -/
theorem repl_input_prefix_syntax_ok : prog_syntax_ok ast_prefix_prog := by
  replayed
end repl_inputMetadata
