import CakeML.CvTranslator.Native.DafnyData
import CakeML.CvTranslator.Native.X64Cfg
import CakeML.CvTranslator.Native.DafnyProgram
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-! CakeML's compiler, run on the Dafny front end. This file trusts Lean's compiler (`native_decide`), as HOL4 trusts its evaluator `cv_compute`. -/
namespace CvNative.Dafny

theorem oracle_ok : (toOracle oracleV).isSome = true := by native_decide

/-- the evaluator returns HOL4's machine code, data and configuration -/
theorem run : answer codeV 365692 dataV 4926 ffisV confV (eval CvNative.code (2 ^ 60) [cfgV, oracleV, progV] mainE) = true := by native_decide

end CvNative.Dafny
