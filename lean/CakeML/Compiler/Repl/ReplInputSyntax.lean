import CakeML.Compiler.Repl.SyntaxOkLib
import CakeML.Compiler.Repl.ReplModuleProg
/-! The program of the REPL uses only known constructors, each with the right number of arguments (`repl_input_syntax_ok`). -/
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false
namespace CvNative.ReplInput
theorem syntax_ok : ml_prog.prog_syntax_ok repl_moduleProg.repl_prog := by syntax_ok
end CvNative.ReplInput
