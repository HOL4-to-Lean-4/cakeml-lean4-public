import CakeML.CvTranslator.Native.ReplInput.Run
import CakeML.CvTranslator.Native.ReplInput.Small
/-! `repl_input_prelude_types_thm`: type inference on this part, run by Lean's kernel in the verified evaluator. -/
set_option maxRecDepth 100000
namespace CvNative.ReplInput
open HOL infer repl_inputMetadata CvNative.ReplRun
theorem run_prelude : run cfgV preP preT = true := by decide +kernel
theorem prelude_types : infertype_prog_inc (init_config, start_type_id) repl_input_prelude_prog = ml_monadBase.exc.M_success repl_input_prelude_types :=
  of_run cfgV_ok preP_ok preT_ok run_prelude
end CvNative.ReplInput
