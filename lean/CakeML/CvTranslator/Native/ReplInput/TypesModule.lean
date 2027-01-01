import CakeML.CvTranslator.Native.Repl.Data
import CakeML.Compiler.Repl.ReplInputMetadataDefs
/-! Parts of `repl_inputMetadata` as values for the evaluator, each with a kernel proof that it is HOL4's term: the types after the part `ast_module`. -/
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace CvNative.ReplInput
open HOL basis_cv source_cv infer_cv infer repl_inputMetadata
cv_quote modT := from_pair from_infer_infer_inf_env cv.Num repl_input_ast_module_types
end CvNative.ReplInput
