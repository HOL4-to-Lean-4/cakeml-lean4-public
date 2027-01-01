import CakeML.CvTranslator.Native.ReplInput.Run
import CakeML.CvTranslator.Native.ReplInput.Small
import CakeML.CvTranslator.Native.ReplInput.TypesBefore
import CakeML.CvTranslator.Native.ReplInput.TypesAst
/-! `repl_input_ast_types_thm`: type inference on this part, run by Lean's kernel in the verified evaluator. -/
set_option maxRecDepth 100000
namespace CvNative.ReplInput
open HOL infer repl_inputMetadata CvNative.ReplRun
theorem run_ast : run befT astP astT = true := by decide +kernel
theorem ast_types : infertype_prog_inc repl_input_before_ast_types AstProg.ast_type_decs = ml_monadBase.exc.M_success repl_input_ast_types :=
  of_run befT_ok astP_ok astT_ok run_ast
end CvNative.ReplInput
