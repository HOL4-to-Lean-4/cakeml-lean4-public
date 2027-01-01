import CakeML.Replay.CompileCakeProofs1
import CakeML.CvTranslator.Native.Run

/-! HOL4's theorem `compile_cake_x64_cv`, replayed: the evaluator's version of the compiler is the compiler. -/
namespace CvNative

theorem compile_cake : CompileCake := Replayed.compile_cake_cv.compile_cake_x64_cv

end CvNative
