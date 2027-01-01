import CakeML.CvTranslator.Native.ReplInput.Module
/-! Parts of `repl_inputMetadata` as values for the evaluator, each with a kernel proof that it is HOL4's term: the end of the REPL's program. -/
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace CvNative.ReplInput
open HOL basis_cv source_cv infer_cv infer repl_inputMetadata
cv_quote finP := from_list from_ast_ast_dec repl_moduleProg.repl_suffix
end CvNative.ReplInput
