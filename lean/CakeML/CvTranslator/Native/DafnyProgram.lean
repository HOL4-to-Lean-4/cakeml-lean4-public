import CakeML.CvTranslator.Native.Programs5
import CakeML.Compiler.Bootstrap.Translation.FrontEndPrograms
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-! The Dafny front end as a value for the evaluator. -/
namespace CvNative.Dafny
open HOL basis_cv source_cv
cv_quote progV := from_list from_ast_ast_dec dafny_compilerProg.dafny_compiler_prog
end CvNative.Dafny
