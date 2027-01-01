import CakeML.CvTranslator.Native.ReplInput.InferPP
/-!
The type inferencer on the three large parts of the REPL's program. The four runs `run_before`, `run_module`, `run_final` and `run_pp` (`InferPP.lean`) use Lean's
compiled evaluation (`native_decide`), so these four theorems also trust Lean's compiler. *Why:* Lean's kernel would need about two hours for each of the largest two.
-/
set_option maxRecDepth 100000
namespace CvNative.ReplInput
open HOL infer repl_inputMetadata CvNative.ReplRun
theorem run_before : run preT befP befT = true := by native_decide
theorem run_module : run befT modP modT = true := by native_decide
theorem run_final : run modT finP finT = true := by native_decide
theorem before_types : infertype_prog_inc repl_input_prelude_types repl_input_basis_candle_prog = ml_monadBase.exc.M_success repl_input_before_ast_types :=
  of_run preT_ok befP_ok befT_ok run_before
theorem module_types : infertype_prog_inc repl_input_before_ast_types [ast.Dmod (mlstring.implode (lit "Ast")) (APPEND AstProg.ast_type_decs AstProg.ast_pp_decs)] =
    ml_monadBase.exc.M_success repl_input_ast_module_types :=
  of_run befT_ok modP_ok modT_ok run_module
theorem final_types : infertype_prog_inc repl_input_ast_module_types repl_moduleProg.repl_suffix = ml_monadBase.exc.M_success repl_input_final_types :=
  of_run modT_ok finP_ok finT_ok run_final
end CvNative.ReplInput
