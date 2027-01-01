import CakeML.CvTranslator.Native.ReplInput.Suffix
/-! Parts of `repl_inputMetadata` as values for the evaluator, each with a kernel proof that it is HOL4's term: the basis library with Candle's kernel. -/
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace CvNative.ReplInput
open HOL basis_cv source_cv infer_cv infer repl_inputMetadata
cv_quote befP := from_list from_ast_ast_dec repl_input_basis_candle_prog
end CvNative.ReplInput
