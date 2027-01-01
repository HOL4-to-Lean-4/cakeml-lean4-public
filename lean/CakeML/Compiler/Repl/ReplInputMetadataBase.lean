import CakeML.Prelude.M25Library
import CakeML.Compiler.Repl.ReplInputMetadataDefs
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
import CakeML.Compiler.Repl.ReplInputSyntax
import CakeML.CvTranslator.Native.ReplInput.InferPrelude
import CakeML.CvTranslator.Native.ReplInput.InferAst
import CakeML.CvTranslator.Native.ReplInput.InferBig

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

/- HOL4: infer_ds (FST repl_input_ast_types) ast_pp_decs <|next_uvar := 0; subst := FEMPTY; next_id := 53|> =
  (M_success input_ast_pp_ienv,input_ast_pp_infer_state) -/
theorem input_ast_pp_inference_thm :
    infer_ds (Prod.fst repl_input_ast_types) ast_pp_decs { next_uvar := 0, subst := FEMPTY, next_id := 53 : infer_st } =
      (M_success input_ast_pp_ienv, input_ast_pp_infer_state) := by
  exact CvNative.ReplInput.pp_inference

/- HOL4: prog_syntax_ok repl_prog -/
theorem repl_input_syntax_ok : prog_syntax_ok repl_prog := by
  exact CvNative.ReplInput.syntax_ok

/- Local theorems of the script: each one runs the type inferencer on a part of the program. -/
theorem repl_input_prelude_types_thm :
    infer.infertype_prog_inc (infer.init_config, infer.start_type_id) repl_inputMetadata.repl_input_prelude_prog =
      ml_monadBase.M_success repl_inputMetadata.repl_input_prelude_types := by
  exact CvNative.ReplInput.prelude_types

theorem repl_input_before_ast_types_thm :
    infer.infertype_prog_inc repl_inputMetadata.repl_input_prelude_types repl_inputMetadata.repl_input_basis_candle_prog =
      ml_monadBase.M_success repl_inputMetadata.repl_input_before_ast_types := by
  exact CvNative.ReplInput.before_types

theorem repl_input_ast_types_thm :
    infer.infertype_prog_inc repl_inputMetadata.repl_input_before_ast_types AstProg.ast_type_decs =
      ml_monadBase.M_success repl_inputMetadata.repl_input_ast_types := by
  exact CvNative.ReplInput.ast_types

theorem repl_input_ast_module_types_thm :
    infer.infertype_prog_inc repl_inputMetadata.repl_input_before_ast_types
        [ast.Dmod
            (mlstring.implode (lit "Ast"))
            (APPEND AstProg.ast_type_decs AstProg.ast_pp_decs)] =
      ml_monadBase.M_success repl_inputMetadata.repl_input_ast_module_types := by
  exact CvNative.ReplInput.module_types

theorem repl_input_final_types_thm :
    infer.infertype_prog_inc repl_inputMetadata.repl_input_ast_module_types repl_moduleProg.repl_suffix =
      ml_monadBase.M_success repl_inputMetadata.repl_input_final_types := by
  exact CvNative.ReplInput.final_types


end repl_inputMetadata
