import CakeML.CvTranslator.Native.Repl.CvEq
import CakeML.CvTranslator.Native.Repl.Code0

/-! All functions of type inference together, and the term that calls it. -/
set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace CvNative.ReplRun
open HOL

def code : Array (Array E) := #[code0]

theorem code_ok : ∀ c i a, F c i a = ((code.getD c #[]).getD i (.num 0)).den F a
  | 0, i, a => ok0 i a
  | _ + 1, _, _ => rfl

/-- `cv_infertype_prog_inc v0 v1` -/
def mainE : E := .app 0 0 (.cons (.var 0) (.cons (.var 1) .nil))
theorem mainE_den (a b : cv) : mainE.den F [a, b] = infer_cv.cv_infertype_prog_inc a b := rfl

end CvNative.ReplRun
