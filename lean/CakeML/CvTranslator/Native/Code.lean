import CakeML.CvTranslator.Native.CvEq
import CakeML.CvTranslator.Native.Code0
import CakeML.CvTranslator.Native.Code1
import CakeML.CvTranslator.Native.Code2
import CakeML.CvTranslator.Native.Code3
import CakeML.CvTranslator.Native.Code4
import CakeML.CvTranslator.Native.Code5
import CakeML.CvTranslator.Native.Code6
import CakeML.CvTranslator.Native.Code7
import CakeML.CvTranslator.Native.Code8
import CakeML.CvTranslator.Native.Code9
import CakeML.CvTranslator.Native.Code10
import CakeML.CvTranslator.Native.Code11
import CakeML.CvTranslator.Native.Code12
import CakeML.CvTranslator.Native.Code13
import CakeML.CvTranslator.Native.Code14
import CakeML.CvTranslator.Native.Code15
import CakeML.CvTranslator.Native.Code16
import CakeML.CvTranslator.Native.Code17
import CakeML.CvTranslator.Native.Code18
import CakeML.CvTranslator.Native.Code19
import CakeML.CvTranslator.Native.Code20
import CakeML.CvTranslator.Native.Code21
import CakeML.CvTranslator.Native.Code22
import CakeML.CvTranslator.Native.Code23
import CakeML.CvTranslator.Native.Code24
import CakeML.CvTranslator.Native.Code25
import CakeML.CvTranslator.Native.Code26
import CakeML.CvTranslator.Native.Code27
import CakeML.CvTranslator.Native.Code28

/-! All functions together, and the term that calls the compiler. -/
set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace CvNative
open HOL

def code : Array (Array E) := #[code0, code1, code2, code3, code4, code5, code6, code7, code8, code9, code10, code11, code12, code13, code14, code15, code16, code17, code18, code19, code20, code21, code22, code23, code24, code25, code26, code27, code28]

theorem code_ok : ∀ c i a, F c i a = ((code.getD c #[]).getD i (.num 0)).den F a
  | 0, i, a => ok0 i a
  | 1, i, a => ok1 i a
  | 2, i, a => ok2 i a
  | 3, i, a => ok3 i a
  | 4, i, a => ok4 i a
  | 5, i, a => ok5 i a
  | 6, i, a => ok6 i a
  | 7, i, a => ok7 i a
  | 8, i, a => ok8 i a
  | 9, i, a => ok9 i a
  | 10, i, a => ok10 i a
  | 11, i, a => ok11 i a
  | 12, i, a => ok12 i a
  | 13, i, a => ok13 i a
  | 14, i, a => ok14 i a
  | 15, i, a => ok15 i a
  | 16, i, a => ok16 i a
  | 17, i, a => ok17 i a
  | 18, i, a => ok18 i a
  | 19, i, a => ok19 i a
  | 20, i, a => ok20 i a
  | 21, i, a => ok21 i a
  | 22, i, a => ok22 i a
  | 23, i, a => ok23 i a
  | 24, i, a => ok24 i a
  | 25, i, a => ok25 i a
  | 26, i, a => ok26 i a
  | 27, i, a => ok27 i a
  | 28, i, a => ok28 i a
  | _ + 29, _, _ => rfl

/-- `cv_compile_cake_x64 (cv_backend_set_oracle v0 v1) v2` -/
def mainE : E := .app 28 44 (.cons (.app 28 46 (.cons (.var 0) (.cons (.var 1) .nil))) (.cons (.var 2) .nil))
theorem mainE_den (a b c : cv) : mainE.den F [a, b, c] = backend_x64_cv.cv_compile_cake_x64 (backend_cv.cv_backend_set_oracle a b) c := rfl

end CvNative
