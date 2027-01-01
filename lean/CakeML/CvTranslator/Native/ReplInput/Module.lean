import CakeML.CvTranslator.Native.ReplInput.Small
/-! Parts of `repl_inputMetadata` as values for the evaluator, each with a kernel proof that it is HOL4's term: the module `Ast`. -/
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace CvNative.ReplInput
open HOL basis_cv source_cv infer_cv infer repl_inputMetadata
cv_quote modP := from_list from_ast_ast_dec [ast.Dmod (mlstring.implode (lit "Ast")) (APPEND AstProg.ast_type_decs AstProg.ast_pp_decs)]
end CvNative.ReplInput
