import CakeML.CvTranslator.Native.Repl.Data
import CakeML.Compiler.Repl.ReplInputMetadataDefs
/-! Parts of `repl_inputMetadata` as values for the evaluator, each with a kernel proof that it is HOL4's term: the small programs. -/
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace CvNative.ReplInput
open HOL basis_cv source_cv infer_cv infer repl_inputMetadata
cv_quote preP := from_list from_ast_ast_dec repl_input_prelude_prog
cv_quote preT := from_pair from_infer_infer_inf_env cv.Num repl_input_prelude_types
cv_quote astP := from_list from_ast_ast_dec AstProg.ast_type_decs
end CvNative.ReplInput
