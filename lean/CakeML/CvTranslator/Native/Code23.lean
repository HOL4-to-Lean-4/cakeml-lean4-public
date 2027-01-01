import CakeML.CvTranslator.Native.Table
import CakeML.CvTranslator.Native.CvEq
import CakeML.CvTranslator.Native.Hand

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace CvNative
open HOL

def code23 : Array E := #[
  (.app 22 27 (.cons (.app 22 63 (.cons (.var 0) .nil)) .nil)),
  (.cond (.un .ispair (.var 0)) (.bin .pair (.cond (.un .ispair (.un .fst (.var 0))) (.cond (.un .ispair (.un .snd (.un .fst (.var 0)))) (.cond (.un .ispair (.un .snd (.un .snd (.un .fst (.var 0))))) (.cond (.un .ispair (.un .snd (.un .snd (.un .snd (.un .fst (.var 0)))))) (.bin .pair (.un .fst (.un .fst (.var 0))) (.bin .pair (.un .fst (.un .snd (.un .fst (.var 0)))) (.un .snd (.un .snd (.un .snd (.un .snd (.un .fst (.var 0)))))))) (.num 0)) (.num 0)) (.num 0)) (.num 0)) (.app 23 1 (.cons (.un .snd (.var 0)) .nil))) (.num 0)),
  (.cond (.un .ispair (.var 0)) (.cond (.cond (.un .ispair (.un .fst (.var 0))) (.cond (.un .ispair (.un .snd (.un .fst (.var 0)))) (.cond (.un .ispair (.un .snd (.un .snd (.un .fst (.var 0))))) (.cond (.un .ispair (.un .snd (.un .snd (.un .snd (.un .fst (.var 0)))))) (.un .fst (.un .snd (.un .snd (.un .snd (.un .fst (.var 0)))))) (.num 0)) (.num 0)) (.num 0)) (.num 0)) (.num 1) (.app 23 2 (.cons (.un .snd (.var 0)) .nil))) (.num 0)),
  (.cond (.un .ispair (.var 0)) (.app 26 59 (.cons (.un .fst (.var 0)) (.cons (.app 23 3 (.cons (.un .snd (.var 0)) .nil)) .nil))) (.num 0)),
  (.cond (.un .ispair (.var 0)) (.bin .pair (.cond (.un .ispair (.un .fst (.var 0))) (.cond (.un .ispair (.un .snd (.un .fst (.var 0)))) (.cond (.un .ispair (.un .snd (.un .snd (.un .fst (.var 0))))) (.cond (.un .ispair (.un .snd (.un .snd (.un .snd (.un .fst (.var 0)))))) (.un .fst (.un .snd (.un .snd (.un .fst (.var 0))))) (.num 0)) (.num 0)) (.num 0)) (.num 0)) (.app 23 4 (.cons (.un .snd (.var 0)) .nil))) (.num 0)),
  (.cond (.un .ispair (.var 1)) (.cond (.un .ispair (.un .fst (.var 1))) (.cond (.un .ispair (.un .snd (.un .fst (.var 1)))) (.bin .pair (.bin .pair (.un .fst (.un .fst (.var 1))) (.bin .pair (.un .fst (.un .snd (.un .fst (.var 1)))) (.app 24 44 (.cons (.var 0) (.cons (.un .snd (.un .snd (.un .fst (.var 1)))) .nil))))) (.app 23 5 (.cons (.var 0) (.cons (.un .snd (.var 1)) .nil)))) (.num 0)) (.num 0)) (.num 0)),
  (.cond (.un .ispair (.var 0)) (.bin .pair (.num 1) (.un .fst (.un .snd (.var 0)))) (.num 0)),
  (.cond (.un .ispair (.var 0)) (.bin .pair (.bin .pair (.un .fst (.var 0)) (.bin .pair (.num 6) (.bin .pair (.var 2) (.bin .pair (.bin .pair (.num 6) (.var 3)) (.bin .pair (.var 1) (.num 0)))))) (.app 23 7 (.cons (.un .snd (.var 0)) (.cons (.var 1) (.cons (.var 2) (.cons (.bin .add (.var 3) (.num 1)) .nil)))))) (.num 0)),
  (.lets (.bin .pair (.var 0) (.var 2)) (.cond (.un .ispair (.var 0)) (.cond (.bin .lt (.num 0) (.un .fst (.var 0))) (.lets (.bin .sub (.un .fst (.var 0)) (.num 1)) (.cond (.un .ispair (.un .snd (.var 1))) (.cond (.un .ispair (.un .fst (.un .snd (.var 1)))) (.cond (.un .ispair (.un .fst (.un .fst (.un .snd (.var 1))))) (.cond (.bin .lt (.num 2) (.un .fst (.un .fst (.un .fst (.un .snd (.var 1)))))) (.cond (.bin .lt (.num 3) (.un .fst (.un .fst (.un .fst (.un .snd (.var 1)))))) (.cond (.bin .lt (.num 4) (.un .fst (.un .fst (.un .fst (.un .snd (.var 1)))))) (.app 23 8 (.cons (.var 0) (.cons (.var 3) (.cons (.bin .pair (.bin .pair (.un .snd (.un .fst (.un .fst (.un .snd (.var 1))))) (.bin .pair (.num 6) (.bin .pair (.var 3) (.bin .pair (.bin .pair (.num 6) (.num 0)) (.bin .pair (.un .snd (.un .fst (.un .snd (.var 1)))) (.num 0)))))) (.un .snd (.un .snd (.var 1)))) .nil)))) (.app 23 8 (.cons (.var 0) (.cons (.var 3) (.cons (.bin .pair (.bin .pair (.un .fst (.un .snd (.un .fst (.un .fst (.un .snd (.var 1)))))) (.un .snd (.un .fst (.un .snd (.var 1))))) (.un .snd (.un .snd (.var 1)))) .nil))))) (.cond (.un .ispair (.un .fst (.un .snd (.un .fst (.un .fst (.un .snd (.var 1))))))) (.app 24 41 (.cons (.var 3) (.cons (.bin .pair (.num 6) (.bin .pair (.var 3) (.bin .pair (.bin .pair (.num 4) (.bin .pair (.app 23 62 (.cons (.un .fst (.un .snd (.un .fst (.un .snd (.un .fst (.un .fst (.un .snd (.var 1)))))))) (.cons (.app 23 6 (.cons (.un .snd (.un .snd (.un .fst (.un .snd (.un .fst (.un .fst (.un .snd (.var 1)))))))) .nil)) .nil))) (.app 26 53 (.cons (.un .snd (.un .snd (.un .fst (.un .fst (.un .snd (.var 1)))))) .nil)))) (.bin .pair (.un .snd (.un .fst (.un .snd (.var 1)))) (.num 0))))) (.cons (.app 23 8 (.cons (.var 0) (.cons (.var 3) (.cons (.app 28 3 (.cons (.app 23 7 (.cons (.un .snd (.un .snd (.un .fst (.un .fst (.un .snd (.var 1)))))) (.cons (.un .snd (.un .fst (.un .snd (.var 1)))) (.cons (.var 3) (.cons (.num 0) .nil))))) (.cons (.un .snd (.un .snd (.var 1))) .nil))) .nil)))) (.cons (.app 25 48 (.cons (.var 3) (.cons (.num 0) .nil))) .nil))))) (.app 23 8 (.cons (.var 0) (.cons (.var 3) (.cons (.app 28 3 (.cons (.app 23 7 (.cons (.un .snd (.un .snd (.un .fst (.un .fst (.un .snd (.var 1)))))) (.cons (.un .snd (.un .fst (.un .snd (.var 1)))) (.cons (.var 3) (.cons (.num 0) .nil))))) (.cons (.un .snd (.un .snd (.var 1))) .nil))) .nil)))))) (.cond (.bin .lt (.num 1) (.un .fst (.un .fst (.un .fst (.un .snd (.var 1)))))) (.app 24 41 (.cons (.var 3) (.cons (.bin .pair (.num 6) (.bin .pair (.var 3) (.bin .pair (.bin .pair (.num 0) (.num 4)) (.bin .pair (.un .snd (.un .fst (.un .snd (.var 1)))) (.bin .pair (.bin .pair (.num 2) (.bin .pair (.var 3) (.un .snd (.un .fst (.un .fst (.un .snd (.var 1))))))) (.num 0)))))) (.cons (.app 23 8 (.cons (.var 0) (.cons (.var 3) (.cons (.un .snd (.un .snd (.var 1))) .nil)))) (.cons (.app 25 48 (.cons (.var 3) (.cons (.num 0) .nil))) .nil))))) (.app 23 8 (.cons (.var 0) (.cons (.var 3) (.cons (.un .snd (.un .snd (.var 1))) .nil)))))) (.app 23 8 (.cons (.var 0) (.cons (.var 3) (.cons (.un .snd (.un .snd (.var 1))) .nil))))) (.num 0)) (.app 25 48 (.cons (.var 3) (.cons (.num 1) .nil))))) (.app 25 48 (.cons (.var 2) (.cons (.num 1) .nil)))) (.num 0))),
  (.cond (.un .ispair (.var 0)) (.bin .pair (.app 24 24 (.cons (.un .fst (.un .fst (.var 0))) .nil)) (.app 23 9 (.cons (.un .snd (.var 0)) .nil))) (.num 0)),
  (.app 23 8 (.cons (.bin .add (.app 24 11 (.cons (.app 23 9 (.cons (.var 1) .nil)) .nil)) (.app 26 53 (.cons (.var 1) .nil))) (.cons (.var 0) (.cons (.var 1) .nil)))),
  (.cond (.un .ispair (.var 2)) (.cond (.un .ispair (.un .fst (.var 2))) (.app 24 41 (.cons (.var 0) (.cons (.app 23 10 (.cons (.var 0) (.cons (.bin .pair (.bin .pair (.un .fst (.un .fst (.var 2))) (.var 1)) (.num 0)) .nil))) (.cons (.un .snd (.un .fst (.var 2))) (.cons (.app 23 11 (.cons (.var 0) (.cons (.var 1) (.cons (.un .snd (.var 2)) (.cons (.var 3) .nil))))) .nil))))) (.num 0)) (.var 3)),
  (.cond (.bin .lt (.num 0) (.un .fst (.var 1))) (.bin .pair (.num 6) (.bin .pair (.var 0) (.bin .pair (.bin .pair (.num 0) (.num 4)) (.bin .pair (.var 2) (.bin .pair (.bin .pair (.num 2) (.bin .pair (.var 0) (.un .snd (.var 1)))) (.num 0)))))) (.cond (.un .ispair (.var 1)) (.bin .pair (.num 6) (.bin .pair (.var 0) (.bin .pair (.bin .pair (.num 4) (.bin .pair (.un .fst (.un .snd (.var 1))) (.un .snd (.un .snd (.var 1))))) (.bin .pair (.var 2) (.num 0))))) (.num 0))),
  (.cond (.un .ispair (.var 2)) (.app 23 13 (.cons (.var 0) (.cons (.bin .pair (.num 6) (.bin .pair (.var 0) (.bin .pair (.bin .pair (.num 6) (.un .fst (.var 2))) (.bin .pair (.var 1) (.num 0))))) (.cons (.un .snd (.var 2)) .nil)))) (.var 1)),
  (.cond (.un .ispair (.var 2)) (.cond (.bin .lt (.num 1) (.un .fst (.var 2))) (.cond (.bin .lt (.num 2) (.un .fst (.var 2))) (.app 24 41 (.cons (.var 0) (.cons (.app 23 14 (.cons (.var 0) (.cons (.var 1) (.cons (.un .fst (.un .snd (.var 2))) .nil)))) (.cons (.app 25 48 (.cons (.var 0) (.cons (.num 1) .nil))) (.cons (.app 23 14 (.cons (.var 0) (.cons (.var 1) (.cons (.un .snd (.un .snd (.var 2))) .nil)))) .nil))))) (.app 24 41 (.cons (.var 0) (.cons (.app 23 14 (.cons (.var 0) (.cons (.var 1) (.cons (.un .fst (.un .snd (.var 2))) .nil)))) (.cons (.app 23 14 (.cons (.var 0) (.cons (.var 1) (.cons (.un .snd (.un .snd (.var 2))) .nil)))) (.cons (.app 25 48 (.cons (.var 0) (.cons (.num 0) .nil))) .nil)))))) (.cond (.bin .lt (.num 0) (.un .fst (.var 2))) (.bin .pair (.num 6) (.bin .pair (.var 0) (.bin .pair (.bin .pair (.num 0) (.num 4)) (.bin .pair (.app 23 14 (.cons (.var 0) (.cons (.var 1) (.cons (.un .snd (.var 2)) .nil)))) (.bin .pair (.app 25 48 (.cons (.var 0) (.cons (.num 0) .nil))) (.num 0)))))) (.app 23 12 (.cons (.var 0) (.cons (.un .snd (.un .snd (.var 2))) (.cons (.app 23 13 (.cons (.var 0) (.cons (.var 1) (.cons (.un .fst (.un .snd (.var 2))) .nil)))) .nil)))))) (.app 25 48 (.cons (.var 0) (.cons (.num 1) .nil)))),
  (.cond (.un .ispair (.var 0)) (.cond (.bin .lt (.num 1) (.un .fst (.var 0))) (.cond (.bin .lt (.num 2) (.un .fst (.var 0))) (.lets (.app 23 15 (.cons (.un .fst (.un .snd (.var 0))) .nil)) (.lets (.app 23 15 (.cons (.un .snd (.un .snd (.var 1))) .nil)) (.cond (.cond (.bin .eq (.var 1) (.num 4)) (.num 1) (.bin .eq (.var 0) (.num 4))) (.num 4) (.cond (.bin .eq (.var 1) (.bin .pair (.num 1) (.num 4))) (.var 0) (.cond (.bin .eq (.var 0) (.bin .pair (.num 1) (.num 4))) (.var 1) (.bin .pair (.num 3) (.bin .pair (.var 1) (.var 0)))))))) (.lets (.app 23 15 (.cons (.un .fst (.un .snd (.var 0))) .nil)) (.lets (.app 23 15 (.cons (.un .snd (.un .snd (.var 1))) .nil)) (.cond (.cond (.bin .eq (.var 1) (.bin .pair (.num 1) (.num 4))) (.num 1) (.bin .eq (.var 0) (.bin .pair (.num 1) (.num 4)))) (.bin .pair (.num 1) (.num 4)) (.cond (.bin .eq (.var 1) (.num 4)) (.var 0) (.cond (.bin .eq (.var 0) (.num 4)) (.var 1) (.bin .pair (.num 2) (.bin .pair (.var 1) (.var 0))))))))) (.cond (.bin .lt (.num 0) (.un .fst (.var 0))) (.lets (.app 23 15 (.cons (.un .snd (.var 0)) .nil)) (.cond (.un .ispair (.var 0)) (.cond (.bin .lt (.num 1) (.un .fst (.var 0))) (.bin .pair (.num 1) (.var 0)) (.cond (.bin .lt (.num 0) (.un .fst (.var 0))) (.cond (.un .ispair (.un .snd (.var 0))) (.cond (.bin .lt (.num 1) (.un .fst (.un .snd (.var 0)))) (.cond (.bin .lt (.num 2) (.un .fst (.un .snd (.var 0)))) (.bin .pair (.num 3) (.bin .pair (.un .fst (.un .snd (.un .snd (.var 0)))) (.un .snd (.un .snd (.un .snd (.var 0)))))) (.bin .pair (.num 2) (.bin .pair (.un .fst (.un .snd (.un .snd (.var 0)))) (.un .snd (.un .snd (.un .snd (.var 0))))))) (.cond (.bin .lt (.num 0) (.un .fst (.un .snd (.var 0)))) (.bin .pair (.num 1) (.un .snd (.un .snd (.var 0)))) (.bin .pair (.num 0) (.bin .pair (.un .fst (.un .snd (.un .snd (.var 0)))) (.un .snd (.un .snd (.un .snd (.var 0)))))))) (.num 4)) (.bin .pair (.num 1) (.var 0)))) (.bin .pair (.num 1) (.var 0)))) (.bin .pair (.num 0) (.bin .pair (.un .fst (.un .snd (.var 0))) (.un .snd (.un .snd (.var 0))))))) (.num 4)),
  (.cond (.un .ispair (.var 4)) (.cond (.bin .lt (.num 0) (.un .fst (.var 4))) (.lets (.app 23 15 (.cons (.un .fst (.un .snd (.var 4))) .nil)) (.lets (.app 23 16 (.cons (.var 1) (.cons (.var 2) (.cons (.var 3) (.cons (.var 4) (.cons (.un .fst (.un .snd (.un .snd (.var 5)))) .nil)))))) (.lets (.app 23 16 (.cons (.var 2) (.cons (.var 3) (.cons (.var 4) (.cons (.var 5) (.cons (.un .snd (.un .snd (.un .snd (.var 6)))) .nil)))))) (.cond (.bin .eq (.var 2) (.num 4)) (.var 1) (.cond (.bin .eq (.var 2) (.bin .pair (.num 1) (.num 4))) (.var 0) (.app 24 41 (.cons (.var 3) (.cons (.app 23 14 (.cons (.var 3) (.cons (.var 5) (.cons (.var 2) .nil)))) (.cons (.var 1) (.cons (.var 0) .nil)))))))))) (.lets (.app 25 9 (.cons (.un .snd (.var 4)) (.cons (.var 1) .nil))) (.cond (.un .ispair (.var 0)) (.un .snd (.var 0)) (.var 4)))) (.cond (.bin .lt (.num 1) (.var 4)) (.bin .pair (.num 4) (.bin .pair (.var 0) (.bin .pair (.num 0) (.bin .pair (.num 105) (.bin .pair (.num 109) (.bin .pair (.num 112) (.bin .pair (.num 111) (.bin .pair (.num 115) (.bin .pair (.num 115) (.bin .pair (.num 105) (.bin .pair (.num 98) (.bin .pair (.num 108) (.bin .pair (.num 101) (.bin .pair (.num 45) (.bin .pair (.num 99) (.bin .pair (.num 97) (.bin .pair (.num 115) (.bin .pair (.num 101) (.num 0))))))))))))))))))) (.var 3))),
  (.cond (.un .ispair (.var 0)) (.app 23 17 (.cons (.un .snd (.var 0)) (.cons (.cond (.un .ispair (.var 1)) (.bin .pair (.bin .add (.un .fst (.var 1)) (.num 1)) (.app 25 8 (.cons (.un .fst (.var 1)) (.cons (.un .fst (.var 0)) (.cons (.un .snd (.var 1)) .nil))))) (.num 0)) .nil))) (.var 1)),
  (.un .snd (.app 23 17 (.cons (.var 0) (.cons (.bin .pair (.num 0) (.num 0)) .nil)))),
  (.cond (.app 23 22 (.cons (.var 0) .nil)) (.var 1) (.bin .pair (.num 3) (.bin .pair (.var 0) (.bin .pair (.var 1) (.var 2))))),
  (.cond (.un .ispair (.var 0)) (.bin .pair (.un .fst (.var 0)) (.app 23 20 (.cons (.un .snd (.var 0)) .nil))) (.num 0)),
  (.cond (.cond (.app 23 22 (.cons (.var 0) .nil)) (.num 1) (.app 23 22 (.cons (.var 1) .nil))) (.num 4) (.bin .pair (.num 3) (.bin .pair (.var 0) (.var 1)))),
  (.cond (.un .ispair (.var 0)) (.num 0) (.num 1)),
  (.cond (.app 23 22 (.cons (.var 0) .nil)) (.var 1) (.cond (.app 23 22 (.cons (.var 1) .nil)) (.var 0) (.bin .pair (.num 2) (.bin .pair (.var 0) (.var 1))))),
  (.cond (.un .ispair (.var 2)) (.cond (.un .ispair (.un .snd (.var 2))) (.app 23 23 (.cons (.app 23 25 (.cons (.bin .pair (.var 1) (.var 0)) (.cons (.un .fst (.var 2)) .nil))) (.cons (.app 23 24 (.cons (.var 0) (.cons (.bin .add (.var 1) (.num 1)) (.cons (.bin .pair (.un .fst (.un .snd (.var 2))) (.un .snd (.un .snd (.var 2)))) .nil)))) .nil))) (.app 23 25 (.cons (.bin .pair (.var 1) (.var 0)) (.cons (.un .fst (.var 2)) .nil)))) (.num 4)),
  (.cond (.un .ispair (.var 1)) (.cond (.bin .lt (.num 2) (.un .fst (.var 1))) (.cond (.bin .lt (.num 3) (.un .fst (.var 1))) (.app 23 25 (.cons (.bin .pair (.num 0) (.var 0)) (.cons (.un .snd (.var 1)) .nil))) (.bin .pair (.num 0) (.bin .pair (.app 23 20 (.cons (.app 27 4 (.cons (.var 0) .nil)) .nil)) (.bin .pair (.num 1) (.un .snd (.var 1)))))) (.cond (.bin .lt (.num 1) (.un .fst (.var 1))) (.app 23 21 (.cons (.app 23 25 (.cons (.var 0) (.cons (.un .fst (.un .snd (.var 1))) .nil))) (.cons (.app 23 25 (.cons (.var 0) (.cons (.un .snd (.un .snd (.var 1))) .nil))) .nil))) (.cond (.un .ispair (.un .fst (.un .snd (.var 1)))) (.cond (.un .ispair (.un .snd (.un .fst (.un .snd (.var 1))))) (.app 23 23 (.cons (.bin .pair (.num 0) (.bin .pair (.app 23 20 (.cons (.app 27 4 (.cons (.var 0) .nil)) .nil)) (.bin .pair (.num 0) (.bin .pair (.un .fst (.un .snd (.un .fst (.un .snd (.var 1))))) (.app 26 53 (.cons (.un .snd (.un .snd (.var 1))) .nil)))))) (.cons (.app 23 24 (.cons (.var 0) (.cons (.num 0) (.cons (.un .snd (.un .snd (.var 1))) .nil)))) .nil))) (.num 0)) (.app 23 24 (.cons (.var 0) (.cons (.num 0) (.cons (.un .snd (.un .snd (.var 1))) .nil))))))) (.num 4)),
  (.cond (.un .ispair (.var 0)) (.cond (.un .ispair (.un .fst (.var 0))) (.app 23 19 (.cons (.app 23 25 (.cons (.num 0) (.cons (.un .fst (.un .fst (.var 0))) .nil))) (.cons (.bin .pair (.num 0) (.un .snd (.un .fst (.var 0)))) (.cons (.app 23 26 (.cons (.un .snd (.var 0)) .nil)) .nil)))) (.num 0)) (.num 1)),
  (.cond (.bin .lt (.num 0) (.var 0)) (.lets (.bin .sub (.var 0) (.num 1)) (.bin .pair (.num 0) (.app 23 27 (.cons (.var 0) .nil)))) (.num 0)),
  (.cond (.un .ispair (.var 0)) (.cond (.bin .lt (.num 0) (.un .fst (.var 0))) (.un .snd (.var 0)) (.un .snd (.un .snd (.var 0)))) (.num 1)),
  (.cond (.un .ispair (.var 1)) (.cond (.un .ispair (.un .fst (.var 1))) (.cond (.bin .lt (.num 2) (.un .fst (.un .fst (.var 1)))) (.cond (.bin .lt (.num 3) (.un .fst (.un .fst (.var 1)))) (.cond (.bin .eq (.var 0) (.num 2)) (.bin .pair (.bin .pair (.un .snd (.un .fst (.var 1))) (.un .snd (.var 1))) (.num 0)) (.num 0)) (.num 0)) (.cond (.bin .lt (.num 1) (.un .fst (.un .fst (.var 1)))) (.num 0) (.cond (.un .ispair (.un .fst (.un .snd (.un .fst (.var 1))))) (.cond (.bin .eq (.var 0) (.bin .pair (.num 0) (.bin .pair (.un .fst (.un .snd (.un .fst (.un .snd (.un .fst (.var 1)))))) (.app 26 53 (.cons (.un .snd (.un .snd (.un .fst (.var 1)))) .nil))))) (.bin .pair (.app 28 3 (.cons (.un .snd (.un .snd (.un .fst (.var 1)))) (.cons (.un .snd (.var 1)) .nil))) (.num 0)) (.num 0)) (.cond (.bin .eq (.var 0) (.bin .pair (.num 1) (.app 26 53 (.cons (.un .snd (.un .snd (.un .fst (.var 1)))) .nil)))) (.bin .pair (.app 28 3 (.cons (.un .snd (.un .snd (.un .fst (.var 1)))) (.cons (.un .snd (.var 1)) .nil))) (.num 0)) (.num 0))))) (.bin .pair (.app 28 3 (.cons (.app 23 27 (.cons (.app 23 28 (.cons (.var 0) .nil)) .nil)) (.cons (.un .snd (.var 1)) .nil))) (.num 0))) (.num 0)),
  (.cond (.un .ispair (.var 1)) (.app 28 3 (.cons (.app 23 29 (.cons (.var 0) (.cons (.un .fst (.var 1)) .nil))) (.cons (.app 23 30 (.cons (.var 0) (.cons (.un .snd (.var 1)) .nil))) .nil))) (.num 0)),
  (.cond (.un .ispair (.var 0)) (.bin .pair (.app 23 30 (.cons (.un .fst (.var 0)) (.cons (.var 1) .nil))) (.app 23 31 (.cons (.un .snd (.var 0)) (.cons (.var 1) .nil)))) (.num 0)),
  (.cond (.un .ispair (.var 0)) (.cond (.un .ispair (.un .fst (.var 0))) (.num 0) (.bin .pair (.un .snd (.var 0)) (.num 0))) (.num 0)),
  (.cond (.un .ispair (.var 0)) (.app 28 3 (.cons (.app 23 32 (.cons (.un .fst (.var 0)) .nil)) (.cons (.app 23 33 (.cons (.un .snd (.var 0)) .nil)) .nil))) (.num 0)),
  (.cond (.un .ispair (.var 0)) (.cond (.app 27 51 (.cons (.un .fst (.var 0)) (.cons (.var 1) .nil))) (.bin .pair (.un .fst (.var 0)) (.app 23 34 (.cons (.un .snd (.var 0)) (.cons (.var 1) .nil)))) (.app 23 34 (.cons (.un .snd (.var 0)) (.cons (.var 1) .nil)))) (.num 0)),
  (.lets (.bin .pair (.var 0) (.var 1)) (.cond (.un .ispair (.var 0)) (.cond (.un .ispair (.un .fst (.var 0))) (.cond (.un .ispair (.un .snd (.var 0))) (.bin .pair (.num 1) (.app 23 34 (.cons (.un .snd (.un .fst (.var 0))) (.cons (.un .snd (.un .snd (.var 0))) .nil)))) (.bin .pair (.num 1) (.un .snd (.un .fst (.var 0))))) (.un .snd (.var 0))) (.num 0))),
  (.cond (.un .ispair (.var 0)) (.cond (.app 27 51 (.cons (.un .fst (.var 0)) (.cons (.un .snd (.var 0)) .nil))) (.app 23 36 (.cons (.un .snd (.var 0)) .nil)) (.bin .pair (.un .fst (.var 0)) (.app 23 36 (.cons (.un .snd (.var 0)) .nil)))) (.num 0)),
  (.cond (.un .ispair (.var 0)) (.cond (.un .ispair (.un .fst (.var 0))) (.bin .pair (.bin .pair (.num 0) (.bin .pair (.un .fst (.un .fst (.var 0))) (.un .snd (.un .fst (.var 0))))) (.app 23 37 (.cons (.un .snd (.var 0)) .nil))) (.num 0)) (.num 0)),
  (.cond (.un .ispair (.var 0)) (.cond (.bin .lt (.num 2) (.un .fst (.var 0))) (.cond (.bin .lt (.num 3) (.un .fst (.var 0))) (.bin .pair (.num 1) (.bin .pair (.num 2) (.num 0))) (.num 0)) (.cond (.bin .lt (.num 1) (.un .fst (.var 0))) (.num 0) (.cond (.un .ispair (.un .fst (.un .snd (.var 0)))) (.cond (.un .ispair (.un .snd (.un .fst (.un .snd (.var 0))))) (.cond (.un .ispair (.un .snd (.un .snd (.un .fst (.un .snd (.var 0)))))) (.bin .pair (.num 1) (.app 23 36 (.cons (.bin .pair (.bin .pair (.num 0) (.bin .pair (.un .fst (.un .snd (.un .fst (.un .snd (.var 0))))) (.app 26 53 (.cons (.un .snd (.un .snd (.var 0))) .nil)))) (.app 23 37 (.cons (.un .snd (.un .snd (.un .snd (.un .fst (.un .snd (.var 0)))))) .nil))) .nil))) (.num 0)) (.num 0)) (.bin .pair (.num 1) (.bin .pair (.bin .pair (.num 1) (.app 26 53 (.cons (.un .snd (.un .snd (.var 0))) .nil))) (.num 0)))))) (.num 0)),
  (.cond (.un .ispair (.var 0)) (.cond (.un .ispair (.un .fst (.var 0))) (.app 23 35 (.cons (.app 23 38 (.cons (.un .fst (.un .fst (.var 0))) .nil)) (.cons (.app 23 39 (.cons (.un .snd (.var 0)) .nil)) .nil))) (.app 23 39 (.cons (.un .snd (.var 0)) .nil))) (.num 0)),
  (.cond (.un .ispair (.var 0)) (.cond (.un .ispair (.un .fst (.var 0))) (.cond (.app 28 2 (.cons (.un .fst (.un .fst (.var 0))) .nil)) (.app 23 40 (.cons (.un .snd (.var 0)) .nil)) (.lets (.app 23 39 (.cons (.bin .pair (.un .fst (.un .fst (.var 0))) (.un .snd (.un .fst (.var 0)))) .nil)) (.cond (.un .ispair (.var 0)) (.app 23 40 (.cons (.app 28 3 (.cons (.app 23 31 (.cons (.un .snd (.var 0)) (.cons (.bin .pair (.un .fst (.un .fst (.var 1))) (.un .snd (.un .fst (.var 1)))) .nil))) (.cons (.un .snd (.var 1)) .nil))) .nil)) (.app 23 40 (.cons (.bin .pair (.app 23 33 (.cons (.bin .pair (.un .fst (.un .fst (.var 1))) (.un .snd (.un .fst (.var 1)))) .nil)) (.un .snd (.var 1))) .nil))))) (.num 0)) (.num 1)),
  (.cond (.un .ispair (.var 0)) (.bin .pair (.bin .pair (.un .fst (.var 0)) (.num 0)) (.app 23 41 (.cons (.un .snd (.var 0)) .nil))) (.num 0)),
  (.cond (.un .ispair (.var 0)) (.bin .pair (.bin .pair (.num 4) (.un .fst (.var 0))) (.app 23 42 (.cons (.un .snd (.var 0)) .nil))) (.num 0)),
  (.cond (.un .ispair (.var 1)) (.bin .pair (.bin .pair (.num 1) (.bin .pair (.var 0) (.un .fst (.var 1)))) (.app 23 43 (.cons (.var 0) (.cons (.un .snd (.var 1)) .nil)))) (.num 0)),
  (.cond (.un .ispair (.var 1)) (.bin .pair (.bin .pair (.var 0) (.un .fst (.var 1))) (.app 23 44 (.cons (.var 0) (.cons (.un .snd (.var 1)) .nil)))) (.num 0)),
  (.cond (.un .ispair (.var 0)) (.app 28 3 (.cons (.app 23 44 (.cons (.un .fst (.var 0)) (.cons (.var 1) .nil))) (.cons (.app 23 45 (.cons (.un .snd (.var 0)) (.cons (.var 1) .nil))) .nil))) (.num 0)),
  (.cond (.un .ispair (.var 0)) (.app 23 45 (.cons (.app 23 47 (.cons (.un .fst (.var 0)) .nil)) (.cons (.app 23 46 (.cons (.un .snd (.var 0)) .nil)) .nil))) (.bin .pair (.num 0) (.num 0))),
  (.cond (.un .ispair (.var 0)) (.cond (.bin .lt (.num 2) (.un .fst (.var 0))) (.cond (.bin .lt (.num 3) (.un .fst (.var 0))) (.app 23 42 (.cons (.app 23 47 (.cons (.un .snd (.var 0)) .nil)) .nil)) (.bin .pair (.bin .pair (.num 3) (.un .snd (.var 0))) (.num 0))) (.cond (.bin .lt (.num 1) (.un .fst (.var 0))) (.app 28 3 (.cons (.app 23 47 (.cons (.un .fst (.un .snd (.var 0))) .nil)) (.cons (.app 23 47 (.cons (.un .snd (.un .snd (.var 0))) .nil)) .nil))) (.app 23 43 (.cons (.un .fst (.un .snd (.var 0))) (.cons (.app 23 46 (.cons (.un .snd (.un .snd (.var 0))) .nil)) .nil))))) (.bin .pair (.num 0) (.num 0))),
  (.cond (.un .ispair (.var 0)) (.cond (.un .ispair (.un .fst (.var 0))) (.app 28 3 (.cons (.app 23 41 (.cons (.app 23 47 (.cons (.un .fst (.un .fst (.var 0))) .nil)) .nil)) (.cons (.app 23 48 (.cons (.un .snd (.var 0)) .nil)) .nil))) (.num 0)) (.num 0)),
  (.app 23 40 (.cons (.bin .pair (.app 23 48 (.cons (.var 0) .nil)) (.num 0)) .nil)),
  (.cond (.un .ispair (.var 0)) (.cond (.un .ispair (.un .fst (.var 0))) (.cond (.un .ispair (.un .snd (.var 0))) (.bin .pair (.bin .pair (.un .fst (.un .fst (.var 0))) (.un .snd (.un .fst (.var 0)))) (.app 23 50 (.cons (.bin .pair (.un .fst (.un .snd (.var 0))) (.un .snd (.un .snd (.var 0)))) .nil))) (.bin .pair (.bin .pair (.num 0) (.un .snd (.un .fst (.var 0)))) (.num 0))) (.num 0)) (.num 0)),
  (.cond (.un .ispair (.var 0)) (.cond (.un .ispair (.un .fst (.var 0))) (.cond (.bin .lt (.num 2) (.un .fst (.un .fst (.var 0)))) (.num 0) (.cond (.bin .lt (.num 1) (.un .fst (.un .fst (.var 0)))) (.num 1) (.num 0))) (.num 0)) (.num 0)),
  (.cond (.un .ispair (.var 0)) (.cond (.app 23 51 (.cons (.un .fst (.var 0)) .nil)) (.num 1) (.app 23 52 (.cons (.un .snd (.var 0)) .nil))) (.num 0)),
  (.cond (.un .ispair (.var 0)) (.cond (.app 23 54 (.cons (.un .fst (.var 0)) .nil)) (.bin .pair (.un .fst (.var 0)) (.app 23 53 (.cons (.un .snd (.var 0)) .nil))) (.app 23 53 (.cons (.un .snd (.var 0)) .nil))) (.num 0)),
  (.cond (.un .ispair (.var 0)) (.cond (.un .ispair (.un .fst (.var 0))) (.cond (.bin .lt (.num 2) (.un .fst (.un .fst (.var 0)))) (.num 0) (.cond (.bin .lt (.num 1) (.un .fst (.un .fst (.var 0)))) (.num 0) (.app 28 2 (.cons (.un .snd (.un .snd (.un .fst (.var 0)))) .nil)))) (.num 0)) (.num 0)),
  (.cond (.un .ispair (.var 0)) (.cond (.bin .sub (.num 1) (.app 23 54 (.cons (.un .fst (.var 0)) .nil))) (.bin .pair (.un .fst (.var 0)) (.app 23 55 (.cons (.un .snd (.var 0)) .nil))) (.app 23 55 (.cons (.un .snd (.var 0)) .nil))) (.num 0)),
  (.cond (.un .ispair (.var 0)) (.cond (.bin .lt (.num 2) (.un .fst (.var 0))) (.num 0) (.cond (.bin .lt (.num 1) (.un .fst (.var 0))) (.cond (.app 23 56 (.cons (.un .fst (.un .snd (.var 0))) .nil)) (.num 1) (.app 23 56 (.cons (.un .snd (.un .snd (.var 0))) .nil))) (.num 0))) (.num 1)),
  (.cond (.un .ispair (.var 0)) (.cond (.un .ispair (.un .fst (.var 0))) (.cond (.app 23 56 (.cons (.un .fst (.un .fst (.var 0))) .nil)) (.bin .pair (.bin .pair (.un .fst (.un .fst (.var 0))) (.un .snd (.un .fst (.var 0)))) (.num 0)) (.bin .pair (.bin .pair (.un .fst (.un .fst (.var 0))) (.un .snd (.un .fst (.var 0)))) (.app 23 57 (.cons (.un .snd (.var 0)) .nil)))) (.num 0)) (.num 0)),
  (.lets (.app 23 57 (.cons (.var 0) .nil)) (.cond (.cond (.bin .sub (.num 1) (.bin .lt (.app 26 53 (.cons (.var 0) .nil)) (.num 5))) (.num 1) (.app 23 52 (.cons (.var 0) .nil))) (.var 0) (.app 28 3 (.cons (.app 23 53 (.cons (.var 0) .nil)) (.cons (.app 23 55 (.cons (.var 0) .nil)) .nil))))),
  (.lets (.app 23 58 (.cons (.var 0) .nil)) (.lets (.cond (.app 23 49 (.cons (.var 0) .nil)) (.app 23 50 (.cons (.var 0) .nil)) (.var 0)) (.app 23 26 (.cons (.var 0) .nil)))),
  (.cond (.bin .lt (.var 0) (.num 10)) (.var 0) (.bin .add (.bin .mul (.num 2) (.bin .sub (.var 0) (.num 10))) (.num 11))),
  (.bin .add (.bin .mul (.num 2) (.var 0)) (.num 10)),
  (.cond (.un .ispair (.var 1)) (.app 23 60 (.cons (.var 0) .nil)) (.app 23 61 (.cons (.var 0) .nil))),
  (.cond (.un .ispair (.var 0)) (.bin .pair (.cond (.un .ispair (.un .fst (.var 0))) (.bin .pair (.app 23 62 (.cons (.un .fst (.un .fst (.var 0))) (.cons (.bin .pair (.num 1) (.var 1)) .nil))) (.un .snd (.un .fst (.var 0)))) (.num 0)) (.app 23 63 (.cons (.un .snd (.var 0)) (.cons (.var 1) .nil)))) (.num 0))]

/- to_data_cv$cv_flat_to_clos_compile_prog -/
theorem eq23_0 (v0 : cv) : to_data_cv.cv_flat_to_clos_compile_prog v0 = (to_data_cv.cv_clos_interp_attach_interpreter (to_data_cv.cv_flat_to_clos_compile_decs v0)) := by cv_eq

/- to_data_cv$cv_MAP_lam_pair_CASE_lam_lam_pair_1 -/
theorem eq23_1 (v0 : cv) : to_data_cv.cv_MAP_lam_pair_CASE_lam_lam_pair_1 v0 = (cv_if (cv_ispair v0) (cv.Pair (cv_if (cv_ispair (cv_fst v0)) (cv_if (cv_ispair (cv_snd (cv_fst v0))) (cv_if (cv_ispair (cv_snd (cv_snd (cv_fst v0)))) (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_fst v0))))) (cv.Pair (cv_fst (cv_fst v0)) (cv.Pair (cv_fst (cv_snd (cv_fst v0))) (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst v0))))))) (cv.Num 0)) (cv.Num 0)) (cv.Num 0)) (cv.Num 0)) (to_data_cv.cv_MAP_lam_pair_CASE_lam_lam_pair_1 (cv_snd v0))) (cv.Num 0)) := by cv_eq

/- to_data_cv$cv_EXISTS_lam_pair_CASE_lam_lam_p -/
theorem eq23_2 (v0 : cv) : to_data_cv.cv_EXISTS_lam_pair_CASE_lam_lam_p v0 = (cv_if (cv_ispair v0) (cv_if (cv_if (cv_ispair (cv_fst v0)) (cv_if (cv_ispair (cv_snd (cv_fst v0))) (cv_if (cv_ispair (cv_snd (cv_snd (cv_fst v0)))) (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_fst v0))))) (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst v0))))) (cv.Num 0)) (cv.Num 0)) (cv.Num 0)) (cv.Num 0)) (cv.Num 1) (to_data_cv.cv_EXISTS_lam_pair_CASE_lam_lam_p (cv_snd v0))) (cv.Num 0)) := by cv_eq

/- basis_cv$cv_rich_list_MAX_LIST -/
theorem eq23_3 (v0 : cv) : basis_cv.cv_rich_list_MAX_LIST v0 = (cv_if (cv_ispair v0) (HOL.cv_max (cv_fst v0) (basis_cv.cv_rich_list_MAX_LIST (cv_snd v0))) (cv.Num 0)) := by cv_eq

/- to_data_cv$cv_MAP_lam_pair_CASE_lam_lam_pair -/
theorem eq23_4 (v0 : cv) : to_data_cv.cv_MAP_lam_pair_CASE_lam_lam_pair v0 = (cv_if (cv_ispair v0) (cv.Pair (cv_if (cv_ispair (cv_fst v0)) (cv_if (cv_ispair (cv_snd (cv_fst v0))) (cv_if (cv_ispair (cv_snd (cv_snd (cv_fst v0)))) (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_fst v0))))) (cv_fst (cv_snd (cv_snd (cv_fst v0)))) (cv.Num 0)) (cv.Num 0)) (cv.Num 0)) (cv.Num 0)) (to_data_cv.cv_MAP_lam_pair_CASE_lam_lam_pair (cv_snd v0))) (cv.Num 0)) := by cv_eq

/- to_data_cv$cv_compile_letexps_alt -/
theorem eq23_5 (v0 v1 : cv) : to_data_cv.cv_compile_letexps_alt v0 v1 = (cv_if (cv_ispair v1) (cv_if (cv_ispair (cv_fst v1)) (cv_if (cv_ispair (cv_snd (cv_fst v1))) (cv.Pair (cv.Pair (cv_fst (cv_fst v1)) (cv.Pair (cv_fst (cv_snd (cv_fst v1))) (to_data_cv.cv_compile_exp_alt v0 (cv_snd (cv_snd (cv_fst v1)))))) (to_data_cv.cv_compile_letexps_alt v0 (cv_snd v1))) (cv.Num 0)) (cv.Num 0)) (cv.Num 0)) := by cv_eq

/- to_data_cv$cv_OPTION_MAP_FST_SND -/
theorem eq23_6 (v0 : cv) : to_data_cv.cv_OPTION_MAP_FST_SND v0 = (cv_if (cv_ispair v0) (cv.Pair (cv.Num 1) (cv_fst (cv_snd v0))) (cv.Num 0)) := by cv_eq

/- to_data_cv$cv_list_mapi_0_lam_lam___App_El_C -/
theorem eq23_7 (v0 v1 v2 v3 : cv) : to_data_cv.cv_list_mapi_0_lam_lam___App_El_C v0 v1 v2 v3 = (cv_if (cv_ispair v0) (cv.Pair (cv.Pair (cv_fst v0) (cv.Pair (cv.Num 6) (cv.Pair v2 (cv.Pair (cv.Pair (cv.Num 6) v3) (cv.Pair v1 (cv.Num 0)))))) (to_data_cv.cv_list_mapi_0_lam_lam___App_El_C (cv_snd v0) v1 v2 (cv_add v3 (cv.Num 1)))) (cv.Num 0)) := by cv_eq

/- to_data_cv$cv_naive_pattern_match_clocked -/
theorem eq23_8 (v0 v1 v2 : cv) : to_data_cv.cv_naive_pattern_match_clocked v0 v1 v2 = (let l3 := (cv.Pair v0 v2); (cv_if (cv_ispair l3) (cv_if (cv_lt (cv.Num 0) (cv_fst l3)) (let l4 := (cv_sub (cv_fst l3) (cv.Num 1)); (cv_if (cv_ispair (cv_snd l3)) (cv_if (cv_ispair (cv_fst (cv_snd l3))) (cv_if (cv_ispair (cv_fst (cv_fst (cv_snd l3)))) (cv_if (cv_lt (cv.Num 2) (cv_fst (cv_fst (cv_fst (cv_snd l3))))) (cv_if (cv_lt (cv.Num 3) (cv_fst (cv_fst (cv_fst (cv_snd l3))))) (cv_if (cv_lt (cv.Num 4) (cv_fst (cv_fst (cv_fst (cv_snd l3))))) (to_data_cv.cv_naive_pattern_match_clocked l4 v1 (cv.Pair (cv.Pair (cv_snd (cv_fst (cv_fst (cv_snd l3)))) (cv.Pair (cv.Num 6) (cv.Pair v1 (cv.Pair (cv.Pair (cv.Num 6) (cv.Num 0)) (cv.Pair (cv_snd (cv_fst (cv_snd l3))) (cv.Num 0)))))) (cv_snd (cv_snd l3)))) (to_data_cv.cv_naive_pattern_match_clocked l4 v1 (cv.Pair (cv.Pair (cv_fst (cv_snd (cv_fst (cv_fst (cv_snd l3))))) (cv_snd (cv_fst (cv_snd l3)))) (cv_snd (cv_snd l3))))) (cv_if (cv_ispair (cv_fst (cv_snd (cv_fst (cv_fst (cv_snd l3)))))) (to_data_cv.cv_flatLang_SmartIf v1 (cv.Pair (cv.Num 6) (cv.Pair v1 (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (to_data_cv.cv_flatLang_encode_ctor_tag (cv_fst (cv_snd (cv_fst (cv_snd (cv_fst (cv_fst (cv_snd l3))))))) (to_data_cv.cv_OPTION_MAP_FST_SND (cv_snd (cv_snd (cv_fst (cv_snd (cv_fst (cv_fst (cv_snd l3))))))))) (HOL.cv_LENGTH (cv_snd (cv_snd (cv_fst (cv_fst (cv_snd l3)))))))) (cv.Pair (cv_snd (cv_fst (cv_snd l3))) (cv.Num 0))))) (to_data_cv.cv_naive_pattern_match_clocked l4 v1 (HOL.cv_APPEND (to_data_cv.cv_list_mapi_0_lam_lam___App_El_C (cv_snd (cv_snd (cv_fst (cv_fst (cv_snd l3))))) (cv_snd (cv_fst (cv_snd l3))) v1 (cv.Num 0)) (cv_snd (cv_snd l3)))) (to_data_cv.cv_flatLang_Bool v1 (cv.Num 0))) (to_data_cv.cv_naive_pattern_match_clocked l4 v1 (HOL.cv_APPEND (to_data_cv.cv_list_mapi_0_lam_lam___App_El_C (cv_snd (cv_snd (cv_fst (cv_fst (cv_snd l3))))) (cv_snd (cv_fst (cv_snd l3))) v1 (cv.Num 0)) (cv_snd (cv_snd l3)))))) (cv_if (cv_lt (cv.Num 1) (cv_fst (cv_fst (cv_fst (cv_snd l3))))) (to_data_cv.cv_flatLang_SmartIf v1 (cv.Pair (cv.Num 6) (cv.Pair v1 (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 4)) (cv.Pair (cv_snd (cv_fst (cv_snd l3))) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair v1 (cv_snd (cv_fst (cv_fst (cv_snd l3)))))) (cv.Num 0)))))) (to_data_cv.cv_naive_pattern_match_clocked l4 v1 (cv_snd (cv_snd l3))) (to_data_cv.cv_flatLang_Bool v1 (cv.Num 0))) (to_data_cv.cv_naive_pattern_match_clocked l4 v1 (cv_snd (cv_snd l3))))) (to_data_cv.cv_naive_pattern_match_clocked l4 v1 (cv_snd (cv_snd l3)))) (cv.Num 0)) (to_data_cv.cv_flatLang_Bool v1 (cv.Num 1)))) (to_data_cv.cv_flatLang_Bool v1 (cv.Num 1))) (cv.Num 0))) := by cv_eq

/- to_data_cv$cv_MAP_o_pat_size_FST_1 -/
theorem eq23_9 (v0 : cv) : to_data_cv.cv_MAP_o_pat_size_FST_1 v0 = (cv_if (cv_ispair v0) (cv.Pair (to_data_cv.cv_flatLang_pat_size (cv_fst (cv_fst v0))) (to_data_cv.cv_MAP_o_pat_size_FST_1 (cv_snd v0))) (cv.Num 0)) := by cv_eq

/- to_data_cv$cv_flat_pattern_naive_pattern_match -/
theorem eq23_10 (v0 v1 : cv) : to_data_cv.cv_flat_pattern_naive_pattern_match v0 v1 = (to_data_cv.cv_naive_pattern_match_clocked (cv_add (cv_std.cv_SUM (to_data_cv.cv_MAP_o_pat_size_FST_1 v1)) (HOL.cv_LENGTH v1)) v0 v1) := by cv_eq

/- to_data_cv$cv_flat_pattern_naive_pattern_matches -/
theorem eq23_11 (v0 v1 v2 v3 : cv) : to_data_cv.cv_flat_pattern_naive_pattern_matches v0 v1 v2 v3 = (cv_if (cv_ispair v2) (cv_if (cv_ispair (cv_fst v2)) (to_data_cv.cv_flatLang_SmartIf v0 (to_data_cv.cv_flat_pattern_naive_pattern_match v0 (cv.Pair (cv.Pair (cv_fst (cv_fst v2)) v1) (cv.Num 0))) (cv_snd (cv_fst v2)) (to_data_cv.cv_flat_pattern_naive_pattern_matches v0 v1 (cv_snd v2) v3)) (cv.Num 0)) v3) := by cv_eq

/- to_data_cv$cv_flat_pattern_decode_test -/
theorem eq23_12 (v0 v1 v2 : cv) : to_data_cv.cv_flat_pattern_decode_test v0 v1 v2 = (cv_if (cv_lt (cv.Num 0) (cv_fst v1)) (cv.Pair (cv.Num 6) (cv.Pair v0 (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 4)) (cv.Pair v2 (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair v0 (cv_snd v1))) (cv.Num 0)))))) (cv_if (cv_ispair v1) (cv.Pair (cv.Num 6) (cv.Pair v0 (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv_fst (cv_snd v1)) (cv_snd (cv_snd v1)))) (cv.Pair v2 (cv.Num 0))))) (cv.Num 0))) := by cv_eq

/- to_data_cv$cv_flat_pattern_decode_pos -/
theorem eq23_13 (v0 v1 v2 : cv) : to_data_cv.cv_flat_pattern_decode_pos v0 v1 v2 = (cv_if (cv_ispair v2) (to_data_cv.cv_flat_pattern_decode_pos v0 (cv.Pair (cv.Num 6) (cv.Pair v0 (cv.Pair (cv.Pair (cv.Num 6) (cv_fst v2)) (cv.Pair v1 (cv.Num 0))))) (cv_snd v2)) v1) := by cv_eq

/- to_data_cv$cv_flat_pattern_decode_guard -/
theorem eq23_14 (v0 v1 v2 : cv) : to_data_cv.cv_flat_pattern_decode_guard v0 v1 v2 = (cv_if (cv_ispair v2) (cv_if (cv_lt (cv.Num 1) (cv_fst v2)) (cv_if (cv_lt (cv.Num 2) (cv_fst v2)) (to_data_cv.cv_flatLang_SmartIf v0 (to_data_cv.cv_flat_pattern_decode_guard v0 v1 (cv_fst (cv_snd v2))) (to_data_cv.cv_flatLang_Bool v0 (cv.Num 1)) (to_data_cv.cv_flat_pattern_decode_guard v0 v1 (cv_snd (cv_snd v2)))) (to_data_cv.cv_flatLang_SmartIf v0 (to_data_cv.cv_flat_pattern_decode_guard v0 v1 (cv_fst (cv_snd v2))) (to_data_cv.cv_flat_pattern_decode_guard v0 v1 (cv_snd (cv_snd v2))) (to_data_cv.cv_flatLang_Bool v0 (cv.Num 0)))) (cv_if (cv_lt (cv.Num 0) (cv_fst v2)) (cv.Pair (cv.Num 6) (cv.Pair v0 (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 4)) (cv.Pair (to_data_cv.cv_flat_pattern_decode_guard v0 v1 (cv_snd v2)) (cv.Pair (to_data_cv.cv_flatLang_Bool v0 (cv.Num 0)) (cv.Num 0)))))) (to_data_cv.cv_flat_pattern_decode_test v0 (cv_snd (cv_snd v2)) (to_data_cv.cv_flat_pattern_decode_pos v0 v1 (cv_fst (cv_snd v2)))))) (to_data_cv.cv_flatLang_Bool v0 (cv.Num 1))) := by cv_eq

/- to_data_cv$cv_flat_pattern_simp_guard -/
theorem eq23_15 (v0 : cv) : to_data_cv.cv_flat_pattern_simp_guard v0 = (cv_if (cv_ispair v0) (cv_if (cv_lt (cv.Num 1) (cv_fst v0)) (cv_if (cv_lt (cv.Num 2) (cv_fst v0)) (let l1 := (to_data_cv.cv_flat_pattern_simp_guard (cv_fst (cv_snd v0))); (let l2 := (to_data_cv.cv_flat_pattern_simp_guard (cv_snd (cv_snd v0))); (cv_if (cv_if (cv_eq l1 (cv.Num 4)) (cv.Num 1) (cv_eq l2 (cv.Num 4))) (cv.Num 4) (cv_if (cv_eq l1 (cv.Pair (cv.Num 1) (cv.Num 4))) l2 (cv_if (cv_eq l2 (cv.Pair (cv.Num 1) (cv.Num 4))) l1 (cv.Pair (cv.Num 3) (cv.Pair l1 l2))))))) (let l1 := (to_data_cv.cv_flat_pattern_simp_guard (cv_fst (cv_snd v0))); (let l2 := (to_data_cv.cv_flat_pattern_simp_guard (cv_snd (cv_snd v0))); (cv_if (cv_if (cv_eq l1 (cv.Pair (cv.Num 1) (cv.Num 4))) (cv.Num 1) (cv_eq l2 (cv.Pair (cv.Num 1) (cv.Num 4)))) (cv.Pair (cv.Num 1) (cv.Num 4)) (cv_if (cv_eq l1 (cv.Num 4)) l2 (cv_if (cv_eq l2 (cv.Num 4)) l1 (cv.Pair (cv.Num 2) (cv.Pair l1 l2)))))))) (cv_if (cv_lt (cv.Num 0) (cv_fst v0)) (let l1 := (to_data_cv.cv_flat_pattern_simp_guard (cv_snd v0)); (cv_if (cv_ispair l1) (cv_if (cv_lt (cv.Num 1) (cv_fst l1)) (cv.Pair (cv.Num 1) l1) (cv_if (cv_lt (cv.Num 0) (cv_fst l1)) (cv_if (cv_ispair (cv_snd l1)) (cv_if (cv_lt (cv.Num 1) (cv_fst (cv_snd l1))) (cv_if (cv_lt (cv.Num 2) (cv_fst (cv_snd l1))) (cv.Pair (cv.Num 3) (cv.Pair (cv_fst (cv_snd (cv_snd l1))) (cv_snd (cv_snd (cv_snd l1))))) (cv.Pair (cv.Num 2) (cv.Pair (cv_fst (cv_snd (cv_snd l1))) (cv_snd (cv_snd (cv_snd l1)))))) (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_snd l1))) (cv.Pair (cv.Num 1) (cv_snd (cv_snd l1))) (cv.Pair (cv.Num 0) (cv.Pair (cv_fst (cv_snd (cv_snd l1))) (cv_snd (cv_snd (cv_snd l1))))))) (cv.Num 4)) (cv.Pair (cv.Num 1) l1))) (cv.Pair (cv.Num 1) l1))) (cv.Pair (cv.Num 0) (cv.Pair (cv_fst (cv_snd v0)) (cv_snd (cv_snd v0)))))) (cv.Num 4)) := by cv_eq

/- to_data_cv$cv_flat_pattern_decode_dtree -/
theorem eq23_16 (v0 v1 v2 v3 v4 : cv) : to_data_cv.cv_flat_pattern_decode_dtree v0 v1 v2 v3 v4 = (cv_if (cv_ispair v4) (cv_if (cv_lt (cv.Num 0) (cv_fst v4)) (let l5 := (to_data_cv.cv_flat_pattern_simp_guard (cv_fst (cv_snd v4))); (let l6 := (to_data_cv.cv_flat_pattern_decode_dtree v0 v1 v2 v3 (cv_fst (cv_snd (cv_snd v4)))); (let l7 := (to_data_cv.cv_flat_pattern_decode_dtree v0 v1 v2 v3 (cv_snd (cv_snd (cv_snd v4)))); (cv_if (cv_eq l5 (cv.Num 4)) l6 (cv_if (cv_eq l5 (cv.Pair (cv.Num 1) (cv.Num 4))) l7 (to_data_cv.cv_flatLang_SmartIf v0 (to_data_cv.cv_flat_pattern_decode_guard v0 v2 l5) l6 l7)))))) (let l5 := (HOL.cv_lookup (cv_snd v4) v1); (cv_if (cv_ispair l5) (cv_snd l5) v3))) (cv_if (cv_lt (cv.Num 1) v4) (cv.Pair (cv.Num 4) (cv.Pair v0 (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 105) (cv.Pair (cv.Num 109) (cv.Pair (cv.Num 112) (cv.Pair (cv.Num 111) (cv.Pair (cv.Num 115) (cv.Pair (cv.Num 115) (cv.Pair (cv.Num 105) (cv.Pair (cv.Num 98) (cv.Pair (cv.Num 108) (cv.Pair (cv.Num 101) (cv.Pair (cv.Num 45) (cv.Pair (cv.Num 99) (cv.Pair (cv.Num 97) (cv.Pair (cv.Num 115) (cv.Pair (cv.Num 101) (cv.Num 0))))))))))))))))))) v3)) := by cv_eq

/- cv_std$cv_FOLDL_lam_lam_pair_CASE_lam_la -/
theorem eq23_17 (v0 v1 : cv) : cv_std.cv_FOLDL_lam_lam_pair_CASE_lam_la v0 v1 = (cv_if (cv_ispair v0) (cv_std.cv_FOLDL_lam_lam_pair_CASE_lam_la (cv_snd v0) (cv_if (cv_ispair v1) (cv.Pair (cv_add (cv_fst v1) (cv.Num 1)) (HOL.cv_insert (cv_fst v1) (cv_fst v0) (cv_snd v1))) (cv.Num 0))) v1) := by cv_eq

/- cv_std$cv_fromList -/
theorem eq23_18 (v0 : cv) : cv_std.cv_fromList v0 = (cv_snd (cv_std.cv_FOLDL_lam_lam_pair_CASE_lam_la v0 (cv.Pair (cv.Num 0) (cv.Num 0)))) := by cv_eq

/- to_data_cv$cv_pattern_comp_mk_If -/
theorem eq23_19 (v0 v1 v2 : cv) : to_data_cv.cv_pattern_comp_mk_If v0 v1 v2 = (cv_if (to_data_cv.cv_pattern_comp_is_True v0) v1 (cv.Pair (cv.Num 3) (cv.Pair v0 (cv.Pair v1 v2)))) := by cv_eq

/- to_data_cv$cv_pattern_comp_get_pos -/
theorem eq23_20 (v0 : cv) : to_data_cv.cv_pattern_comp_get_pos v0 = (cv_if (cv_ispair v0) (cv.Pair (cv_fst v0) (to_data_cv.cv_pattern_comp_get_pos (cv_snd v0))) (cv.Num 0)) := by cv_eq

/- to_data_cv$cv_pattern_comp_mk_Disj -/
theorem eq23_21 (v0 v1 : cv) : to_data_cv.cv_pattern_comp_mk_Disj v0 v1 = (cv_if (cv_if (to_data_cv.cv_pattern_comp_is_True v0) (cv.Num 1) (to_data_cv.cv_pattern_comp_is_True v1)) (cv.Num 4) (cv.Pair (cv.Num 3) (cv.Pair v0 v1))) := by cv_eq

/- to_data_cv$cv_pattern_comp_is_True -/
theorem eq23_22 (v0 : cv) : to_data_cv.cv_pattern_comp_is_True v0 = (cv_if (cv_ispair v0) (cv.Num 0) (cv.Num 1)) := by cv_eq

/- to_data_cv$cv_pattern_comp_mk_Conj -/
theorem eq23_23 (v0 v1 : cv) : to_data_cv.cv_pattern_comp_mk_Conj v0 v1 = (cv_if (to_data_cv.cv_pattern_comp_is_True v0) v1 (cv_if (to_data_cv.cv_pattern_comp_is_True v1) v0 (cv.Pair (cv.Num 2) (cv.Pair v0 v1)))) := by cv_eq

/- to_data_cv$cv_pattern_comp_pats_to_guard -/
theorem eq23_24 (v0 v1 v2 : cv) : to_data_cv.cv_pattern_comp_pats_to_guard v0 v1 v2 = (cv_if (cv_ispair v2) (cv_if (cv_ispair (cv_snd v2)) (to_data_cv.cv_pattern_comp_mk_Conj (to_data_cv.cv_pattern_comp_pat_to_guard (cv.Pair v1 v0) (cv_fst v2)) (to_data_cv.cv_pattern_comp_pats_to_guard v0 (cv_add v1 (cv.Num 1)) (cv.Pair (cv_fst (cv_snd v2)) (cv_snd (cv_snd v2))))) (to_data_cv.cv_pattern_comp_pat_to_guard (cv.Pair v1 v0) (cv_fst v2))) (cv.Num 4)) := by cv_eq

/- to_data_cv$cv_pattern_comp_pat_to_guard -/
theorem eq23_25 (v0 v1 : cv) : to_data_cv.cv_pattern_comp_pat_to_guard v0 v1 = (cv_if (cv_ispair v1) (cv_if (cv_lt (cv.Num 2) (cv_fst v1)) (cv_if (cv_lt (cv.Num 3) (cv_fst v1)) (to_data_cv.cv_pattern_comp_pat_to_guard (cv.Pair (cv.Num 0) v0) (cv_snd v1)) (cv.Pair (cv.Num 0) (cv.Pair (to_data_cv.cv_pattern_comp_get_pos (HOL.cv_REVERSE v0)) (cv.Pair (cv.Num 1) (cv_snd v1))))) (cv_if (cv_lt (cv.Num 1) (cv_fst v1)) (to_data_cv.cv_pattern_comp_mk_Disj (to_data_cv.cv_pattern_comp_pat_to_guard v0 (cv_fst (cv_snd v1))) (to_data_cv.cv_pattern_comp_pat_to_guard v0 (cv_snd (cv_snd v1)))) (cv_if (cv_ispair (cv_fst (cv_snd v1))) (cv_if (cv_ispair (cv_snd (cv_fst (cv_snd v1)))) (to_data_cv.cv_pattern_comp_mk_Conj (cv.Pair (cv.Num 0) (cv.Pair (to_data_cv.cv_pattern_comp_get_pos (HOL.cv_REVERSE v0)) (cv.Pair (cv.Num 0) (cv.Pair (cv_fst (cv_snd (cv_fst (cv_snd v1)))) (HOL.cv_LENGTH (cv_snd (cv_snd v1))))))) (to_data_cv.cv_pattern_comp_pats_to_guard v0 (cv.Num 0) (cv_snd (cv_snd v1)))) (cv.Num 0)) (to_data_cv.cv_pattern_comp_pats_to_guard v0 (cv.Num 0) (cv_snd (cv_snd v1)))))) (cv.Num 4)) := by cv_eq

/- to_data_cv$cv_pattern_comp_pats_to_code -/
theorem eq23_26 (v0 : cv) : to_data_cv.cv_pattern_comp_pats_to_code v0 = (cv_if (cv_ispair v0) (cv_if (cv_ispair (cv_fst v0)) (to_data_cv.cv_pattern_comp_mk_If (to_data_cv.cv_pattern_comp_pat_to_guard (cv.Num 0) (cv_fst (cv_fst v0))) (cv.Pair (cv.Num 0) (cv_snd (cv_fst v0))) (to_data_cv.cv_pattern_comp_pats_to_code (cv_snd v0))) (cv.Num 0)) (cv.Num 1)) := by cv_eq

/- to_data_cv$cv_pattern_exh_anys -/
theorem eq23_27 (v0 : cv) : to_data_cv.cv_pattern_exh_anys v0 = (cv_if (cv_lt (cv.Num 0) v0) (let l1 := (cv_sub v0 (cv.Num 1)); (cv.Pair (cv.Num 0) (to_data_cv.cv_pattern_exh_anys l1))) (cv.Num 0)) := by cv_eq

/- to_data_cv$cv_pattern_exh_ctor_arity -/
theorem eq23_28 (v0 : cv) : to_data_cv.cv_pattern_exh_ctor_arity v0 = (cv_if (cv_ispair v0) (cv_if (cv_lt (cv.Num 0) (cv_fst v0)) (cv_snd v0) (cv_snd (cv_snd v0))) (cv.Num 1)) := by cv_eq

/- to_data_cv$cv_pattern_exh_spec_row -/
theorem eq23_29 (v0 v1 : cv) : to_data_cv.cv_pattern_exh_spec_row v0 v1 = (cv_if (cv_ispair v1) (cv_if (cv_ispair (cv_fst v1)) (cv_if (cv_lt (cv.Num 2) (cv_fst (cv_fst v1))) (cv_if (cv_lt (cv.Num 3) (cv_fst (cv_fst v1))) (cv_if (cv_eq v0 (cv.Num 2)) (cv.Pair (cv.Pair (cv_snd (cv_fst v1)) (cv_snd v1)) (cv.Num 0)) (cv.Num 0)) (cv.Num 0)) (cv_if (cv_lt (cv.Num 1) (cv_fst (cv_fst v1))) (cv.Num 0) (cv_if (cv_ispair (cv_fst (cv_snd (cv_fst v1)))) (cv_if (cv_eq v0 (cv.Pair (cv.Num 0) (cv.Pair (cv_fst (cv_snd (cv_fst (cv_snd (cv_fst v1))))) (HOL.cv_LENGTH (cv_snd (cv_snd (cv_fst v1))))))) (cv.Pair (HOL.cv_APPEND (cv_snd (cv_snd (cv_fst v1))) (cv_snd v1)) (cv.Num 0)) (cv.Num 0)) (cv_if (cv_eq v0 (cv.Pair (cv.Num 1) (HOL.cv_LENGTH (cv_snd (cv_snd (cv_fst v1)))))) (cv.Pair (HOL.cv_APPEND (cv_snd (cv_snd (cv_fst v1))) (cv_snd v1)) (cv.Num 0)) (cv.Num 0))))) (cv.Pair (HOL.cv_APPEND (to_data_cv.cv_pattern_exh_anys (to_data_cv.cv_pattern_exh_ctor_arity v0)) (cv_snd v1)) (cv.Num 0))) (cv.Num 0)) := by cv_eq

/- to_data_cv$cv_pattern_exh_spec_mat -/
theorem eq23_30 (v0 v1 : cv) : to_data_cv.cv_pattern_exh_spec_mat v0 v1 = (cv_if (cv_ispair v1) (HOL.cv_APPEND (to_data_cv.cv_pattern_exh_spec_row v0 (cv_fst v1)) (to_data_cv.cv_pattern_exh_spec_mat v0 (cv_snd v1))) (cv.Num 0)) := by cv_eq

/- to_data_cv$cv_pattern_exh_spec_mats -/
theorem eq23_31 (v0 v1 : cv) : to_data_cv.cv_pattern_exh_spec_mats v0 v1 = (cv_if (cv_ispair v0) (cv.Pair (to_data_cv.cv_pattern_exh_spec_mat (cv_fst v0) v1) (to_data_cv.cv_pattern_exh_spec_mats (cv_snd v0) v1)) (cv.Num 0)) := by cv_eq

/- to_data_cv$cv_pattern_exh_default_row -/
theorem eq23_32 (v0 : cv) : to_data_cv.cv_pattern_exh_default_row v0 = (cv_if (cv_ispair v0) (cv_if (cv_ispair (cv_fst v0)) (cv.Num 0) (cv.Pair (cv_snd v0) (cv.Num 0))) (cv.Num 0)) := by cv_eq

/- to_data_cv$cv_pattern_exh_default_mat -/
theorem eq23_33 (v0 : cv) : to_data_cv.cv_pattern_exh_default_mat v0 = (cv_if (cv_ispair v0) (HOL.cv_APPEND (to_data_cv.cv_pattern_exh_default_row (cv_fst v0)) (to_data_cv.cv_pattern_exh_default_mat (cv_snd v0))) (cv.Num 0)) := by cv_eq

/- to_data_cv$cv_pattern_exh_ctor_keep -/
theorem eq23_34 (v0 v1 : cv) : to_data_cv.cv_pattern_exh_ctor_keep v0 v1 = (cv_if (cv_ispair v0) (cv_if (HOL.cv_list_mem (cv_fst v0) v1) (cv.Pair (cv_fst v0) (to_data_cv.cv_pattern_exh_ctor_keep (cv_snd v0) v1)) (to_data_cv.cv_pattern_exh_ctor_keep (cv_snd v0) v1)) (cv.Num 0)) := by cv_eq

/- to_data_cv$cv_pattern_exh_ctor_inter -/
theorem eq23_35 (v0 v1 : cv) : to_data_cv.cv_pattern_exh_ctor_inter v0 v1 = (let l2 := (cv.Pair v0 v1); (cv_if (cv_ispair l2) (cv_if (cv_ispair (cv_fst l2)) (cv_if (cv_ispair (cv_snd l2)) (cv.Pair (cv.Num 1) (to_data_cv.cv_pattern_exh_ctor_keep (cv_snd (cv_fst l2)) (cv_snd (cv_snd l2)))) (cv.Pair (cv.Num 1) (cv_snd (cv_fst l2)))) (cv_snd l2)) (cv.Num 0))) := by cv_eq

/- to_data_cv$cv_pattern_exh_ctor_nub -/
theorem eq23_36 (v0 : cv) : to_data_cv.cv_pattern_exh_ctor_nub v0 = (cv_if (cv_ispair v0) (cv_if (HOL.cv_list_mem (cv_fst v0) (cv_snd v0)) (to_data_cv.cv_pattern_exh_ctor_nub (cv_snd v0)) (cv.Pair (cv_fst v0) (to_data_cv.cv_pattern_exh_ctor_nub (cv_snd v0)))) (cv.Num 0)) := by cv_eq

/- to_data_cv$cv_pattern_exh_tag_ctors -/
theorem eq23_37 (v0 : cv) : to_data_cv.cv_pattern_exh_tag_ctors v0 = (cv_if (cv_ispair v0) (cv_if (cv_ispair (cv_fst v0)) (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv_fst (cv_fst v0)) (cv_snd (cv_fst v0)))) (to_data_cv.cv_pattern_exh_tag_ctors (cv_snd v0))) (cv.Num 0)) (cv.Num 0)) := by cv_eq

/- to_data_cv$cv_pattern_exh_ctors_of -/
theorem eq23_38 (v0 : cv) : to_data_cv.cv_pattern_exh_ctors_of v0 = (cv_if (cv_ispair v0) (cv_if (cv_lt (cv.Num 2) (cv_fst v0)) (cv_if (cv_lt (cv.Num 3) (cv_fst v0)) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 2) (cv.Num 0))) (cv.Num 0)) (cv_if (cv_lt (cv.Num 1) (cv_fst v0)) (cv.Num 0) (cv_if (cv_ispair (cv_fst (cv_snd v0))) (cv_if (cv_ispair (cv_snd (cv_fst (cv_snd v0)))) (cv_if (cv_ispair (cv_snd (cv_snd (cv_fst (cv_snd v0))))) (cv.Pair (cv.Num 1) (to_data_cv.cv_pattern_exh_ctor_nub (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv_fst (cv_snd (cv_fst (cv_snd v0)))) (HOL.cv_LENGTH (cv_snd (cv_snd v0))))) (to_data_cv.cv_pattern_exh_tag_ctors (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd v0))))))))) (cv.Num 0)) (cv.Num 0)) (cv.Pair (cv.Num 1) (cv.Pair (cv.Pair (cv.Num 1) (HOL.cv_LENGTH (cv_snd (cv_snd v0)))) (cv.Num 0)))))) (cv.Num 0)) := by cv_eq

/- to_data_cv$cv_pattern_exh_col_ctors -/
theorem eq23_39 (v0 : cv) : to_data_cv.cv_pattern_exh_col_ctors v0 = (cv_if (cv_ispair v0) (cv_if (cv_ispair (cv_fst v0)) (to_data_cv.cv_pattern_exh_ctor_inter (to_data_cv.cv_pattern_exh_ctors_of (cv_fst (cv_fst v0))) (to_data_cv.cv_pattern_exh_col_ctors (cv_snd v0))) (to_data_cv.cv_pattern_exh_col_ctors (cv_snd v0))) (cv.Num 0)) := by cv_eq

/- to_data_cv$cv_pattern_exh_exh_all -/
theorem eq23_40 (v0 : cv) : to_data_cv.cv_pattern_exh_exh_all v0 = (cv_if (cv_ispair v0) (cv_if (cv_ispair (cv_fst v0)) (cv_if (HOL.cv_NULL (cv_fst (cv_fst v0))) (to_data_cv.cv_pattern_exh_exh_all (cv_snd v0)) (let l1 := (to_data_cv.cv_pattern_exh_col_ctors (cv.Pair (cv_fst (cv_fst v0)) (cv_snd (cv_fst v0)))); (cv_if (cv_ispair l1) (to_data_cv.cv_pattern_exh_exh_all (HOL.cv_APPEND (to_data_cv.cv_pattern_exh_spec_mats (cv_snd l1) (cv.Pair (cv_fst (cv_fst v0)) (cv_snd (cv_fst v0)))) (cv_snd v0))) (to_data_cv.cv_pattern_exh_exh_all (cv.Pair (to_data_cv.cv_pattern_exh_default_mat (cv.Pair (cv_fst (cv_fst v0)) (cv_snd (cv_fst v0)))) (cv_snd v0)))))) (cv.Num 0)) (cv.Num 1)) := by cv_eq

/- to_data_cv$cv_pattern_exh_mk_rows -/
theorem eq23_41 (v0 : cv) : to_data_cv.cv_pattern_exh_mk_rows v0 = (cv_if (cv_ispair v0) (cv.Pair (cv.Pair (cv_fst v0) (cv.Num 0)) (to_data_cv.cv_pattern_exh_mk_rows (cv_snd v0))) (cv.Num 0)) := by cv_eq

/- to_data_cv$cv_pattern_exh_mk_refs -/
theorem eq23_42 (v0 : cv) : to_data_cv.cv_pattern_exh_mk_refs v0 = (cv_if (cv_ispair v0) (cv.Pair (cv.Pair (cv.Num 4) (cv_fst v0)) (to_data_cv.cv_pattern_exh_mk_refs (cv_snd v0))) (cv.Num 0)) := by cv_eq

/- to_data_cv$cv_pattern_exh_mk_conses -/
theorem eq23_43 (v0 v1 : cv) : to_data_cv.cv_pattern_exh_mk_conses v0 v1 = (cv_if (cv_ispair v1) (cv.Pair (cv.Pair (cv.Num 1) (cv.Pair v0 (cv_fst v1))) (to_data_cv.cv_pattern_exh_mk_conses v0 (cv_snd v1))) (cv.Num 0)) := by cv_eq

/- to_data_cv$cv_pattern_exh_add_head -/
theorem eq23_44 (v0 v1 : cv) : to_data_cv.cv_pattern_exh_add_head v0 v1 = (cv_if (cv_ispair v1) (cv.Pair (cv.Pair v0 (cv_fst v1)) (to_data_cv.cv_pattern_exh_add_head v0 (cv_snd v1))) (cv.Num 0)) := by cv_eq

/- to_data_cv$cv_pattern_exh_mk_prods -/
theorem eq23_45 (v0 v1 : cv) : to_data_cv.cv_pattern_exh_mk_prods v0 v1 = (cv_if (cv_ispair v0) (HOL.cv_APPEND (to_data_cv.cv_pattern_exh_add_head (cv_fst v0) v1) (to_data_cv.cv_pattern_exh_mk_prods (cv_snd v0) v1)) (cv.Num 0)) := by cv_eq

/- to_data_cv$cv_pattern_exh_expand_list -/
theorem eq23_46 (v0 : cv) : to_data_cv.cv_pattern_exh_expand_list v0 = (cv_if (cv_ispair v0) (to_data_cv.cv_pattern_exh_mk_prods (to_data_cv.cv_pattern_exh_expand (cv_fst v0)) (to_data_cv.cv_pattern_exh_expand_list (cv_snd v0))) (cv.Pair (cv.Num 0) (cv.Num 0))) := by cv_eq

/- to_data_cv$cv_pattern_exh_expand -/
theorem eq23_47 (v0 : cv) : to_data_cv.cv_pattern_exh_expand v0 = (cv_if (cv_ispair v0) (cv_if (cv_lt (cv.Num 2) (cv_fst v0)) (cv_if (cv_lt (cv.Num 3) (cv_fst v0)) (to_data_cv.cv_pattern_exh_mk_refs (to_data_cv.cv_pattern_exh_expand (cv_snd v0))) (cv.Pair (cv.Pair (cv.Num 3) (cv_snd v0)) (cv.Num 0))) (cv_if (cv_lt (cv.Num 1) (cv_fst v0)) (HOL.cv_APPEND (to_data_cv.cv_pattern_exh_expand (cv_fst (cv_snd v0))) (to_data_cv.cv_pattern_exh_expand (cv_snd (cv_snd v0)))) (to_data_cv.cv_pattern_exh_mk_conses (cv_fst (cv_snd v0)) (to_data_cv.cv_pattern_exh_expand_list (cv_snd (cv_snd v0)))))) (cv.Pair (cv.Num 0) (cv.Num 0))) := by cv_eq

/- to_data_cv$cv_pattern_exh_or_rows -/
theorem eq23_48 (v0 : cv) : to_data_cv.cv_pattern_exh_or_rows v0 = (cv_if (cv_ispair v0) (cv_if (cv_ispair (cv_fst v0)) (HOL.cv_APPEND (to_data_cv.cv_pattern_exh_mk_rows (to_data_cv.cv_pattern_exh_expand (cv_fst (cv_fst v0)))) (to_data_cv.cv_pattern_exh_or_rows (cv_snd v0))) (cv.Num 0)) (cv.Num 0)) := by cv_eq

/- to_data_cv$cv_pattern_exh_exh_rows -/
theorem eq23_49 (v0 : cv) : to_data_cv.cv_pattern_exh_exh_rows v0 = (to_data_cv.cv_pattern_exh_exh_all (cv.Pair (to_data_cv.cv_pattern_exh_or_rows v0) (cv.Num 0))) := by cv_eq

/- to_data_cv$cv_pattern_comp_insert_Any -/
theorem eq23_50 (v0 : cv) : to_data_cv.cv_pattern_comp_insert_Any v0 = (cv_if (cv_ispair v0) (cv_if (cv_ispair (cv_fst v0)) (cv_if (cv_ispair (cv_snd v0)) (cv.Pair (cv.Pair (cv_fst (cv_fst v0)) (cv_snd (cv_fst v0))) (to_data_cv.cv_pattern_comp_insert_Any (cv.Pair (cv_fst (cv_snd v0)) (cv_snd (cv_snd v0))))) (cv.Pair (cv.Pair (cv.Num 0) (cv_snd (cv_fst v0))) (cv.Num 0))) (cv.Num 0)) (cv.Num 0)) := by cv_eq

/- to_data_cv$cv_pattern_comp_is_Or_row -/
theorem eq23_51 (v0 : cv) : to_data_cv.cv_pattern_comp_is_Or_row v0 = (cv_if (cv_ispair v0) (cv_if (cv_ispair (cv_fst v0)) (cv_if (cv_lt (cv.Num 2) (cv_fst (cv_fst v0))) (cv.Num 0) (cv_if (cv_lt (cv.Num 1) (cv_fst (cv_fst v0))) (cv.Num 1) (cv.Num 0))) (cv.Num 0)) (cv.Num 0)) := by cv_eq

/- to_data_cv$cv_EXISTS_is_Or_row -/
theorem eq23_52 (v0 : cv) : to_data_cv.cv_EXISTS_is_Or_row v0 = (cv_if (cv_ispair v0) (cv_if (to_data_cv.cv_pattern_comp_is_Or_row (cv_fst v0)) (cv.Num 1) (to_data_cv.cv_EXISTS_is_Or_row (cv_snd v0))) (cv.Num 0)) := by cv_eq

/- to_data_cv$cv_FILTER_is_const_row -/
theorem eq23_53 (v0 : cv) : to_data_cv.cv_FILTER_is_const_row v0 = (cv_if (cv_ispair v0) (cv_if (to_data_cv.cv_pattern_comp_is_const_row (cv_fst v0)) (cv.Pair (cv_fst v0) (to_data_cv.cv_FILTER_is_const_row (cv_snd v0))) (to_data_cv.cv_FILTER_is_const_row (cv_snd v0))) (cv.Num 0)) := by cv_eq

/- to_data_cv$cv_pattern_comp_is_const_row -/
theorem eq23_54 (v0 : cv) : to_data_cv.cv_pattern_comp_is_const_row v0 = (cv_if (cv_ispair v0) (cv_if (cv_ispair (cv_fst v0)) (cv_if (cv_lt (cv.Num 2) (cv_fst (cv_fst v0))) (cv.Num 0) (cv_if (cv_lt (cv.Num 1) (cv_fst (cv_fst v0))) (cv.Num 0) (HOL.cv_NULL (cv_snd (cv_snd (cv_fst v0)))))) (cv.Num 0)) (cv.Num 0)) := by cv_eq

/- to_data_cv$cv_FILTER_lam___is_const_row -/
theorem eq23_55 (v0 : cv) : to_data_cv.cv_FILTER_lam___is_const_row v0 = (cv_if (cv_ispair v0) (cv_if (cv_sub (cv.Num 1) (to_data_cv.cv_pattern_comp_is_const_row (cv_fst v0))) (cv.Pair (cv_fst v0) (to_data_cv.cv_FILTER_lam___is_const_row (cv_snd v0))) (to_data_cv.cv_FILTER_lam___is_const_row (cv_snd v0))) (cv.Num 0)) := by cv_eq

/- to_data_cv$cv_pattern_comp_is_Any -/
theorem eq23_56 (v0 : cv) : to_data_cv.cv_pattern_comp_is_Any v0 = (cv_if (cv_ispair v0) (cv_if (cv_lt (cv.Num 2) (cv_fst v0)) (cv.Num 0) (cv_if (cv_lt (cv.Num 1) (cv_fst v0)) (cv_if (to_data_cv.cv_pattern_comp_is_Any (cv_fst (cv_snd v0))) (cv.Num 1) (to_data_cv.cv_pattern_comp_is_Any (cv_snd (cv_snd v0)))) (cv.Num 0))) (cv.Num 1)) := by cv_eq

/- to_data_cv$cv_pattern_comp_take_until_Any -/
theorem eq23_57 (v0 : cv) : to_data_cv.cv_pattern_comp_take_until_Any v0 = (cv_if (cv_ispair v0) (cv_if (cv_ispair (cv_fst v0)) (cv_if (to_data_cv.cv_pattern_comp_is_Any (cv_fst (cv_fst v0))) (cv.Pair (cv.Pair (cv_fst (cv_fst v0)) (cv_snd (cv_fst v0))) (cv.Num 0)) (cv.Pair (cv.Pair (cv_fst (cv_fst v0)) (cv_snd (cv_fst v0))) (to_data_cv.cv_pattern_comp_take_until_Any (cv_snd v0)))) (cv.Num 0)) (cv.Num 0)) := by cv_eq

/- to_data_cv$cv_pattern_comp_move_const_up -/
theorem eq23_58 (v0 : cv) : to_data_cv.cv_pattern_comp_move_const_up v0 = (let l1 := (to_data_cv.cv_pattern_comp_take_until_Any v0); (cv_if (cv_if (cv_sub (cv.Num 1) (cv_lt (HOL.cv_LENGTH l1) (cv.Num 5))) (cv.Num 1) (to_data_cv.cv_EXISTS_is_Or_row l1)) l1 (HOL.cv_APPEND (to_data_cv.cv_FILTER_is_const_row l1) (to_data_cv.cv_FILTER_lam___is_const_row l1)))) := by cv_eq

/- to_data_cv$cv_pattern_comp_comp -/
theorem eq23_59 (v0 : cv) : to_data_cv.cv_pattern_comp_comp v0 = (let l1 := (to_data_cv.cv_pattern_comp_move_const_up v0); (let l2 := (cv_if (to_data_cv.cv_pattern_exh_exh_rows l1) (to_data_cv.cv_pattern_comp_insert_Any l1) l1); (to_data_cv.cv_pattern_comp_pats_to_code l2))) := by cv_eq

/- to_data_cv$cv_backend_common_runtime_ctor_tag -/
theorem eq23_60 (v0 : cv) : to_data_cv.cv_backend_common_runtime_ctor_tag v0 = (cv_if (cv_lt v0 (cv.Num 10)) v0 (cv_add (cv_mul (cv.Num 2) (cv_sub v0 (cv.Num 10))) (cv.Num 11))) := by cv_eq

/- to_data_cv$cv_backend_common_runtime_exn_tag -/
theorem eq23_61 (v0 : cv) : to_data_cv.cv_backend_common_runtime_exn_tag v0 = (cv_add (cv_mul (cv.Num 2) v0) (cv.Num 10)) := by cv_eq

/- to_data_cv$cv_flatLang_encode_ctor_tag -/
theorem eq23_62 (v0 v1 : cv) : to_data_cv.cv_flatLang_encode_ctor_tag v0 v1 = (cv_if (cv_ispair v1) (to_data_cv.cv_backend_common_runtime_ctor_tag v0) (to_data_cv.cv_backend_common_runtime_exn_tag v0)) := by cv_eq

/- to_data_cv$cv_MAP_lam_pair_CASE_lam_lam___en -/
theorem eq23_63 (v0 v1 : cv) : to_data_cv.cv_MAP_lam_pair_CASE_lam_lam___en v0 v1 = (cv_if (cv_ispair v0) (cv.Pair (cv_if (cv_ispair (cv_fst v0)) (cv.Pair (to_data_cv.cv_flatLang_encode_ctor_tag (cv_fst (cv_fst v0)) (cv.Pair (cv.Num 1) v1)) (cv_snd (cv_fst v0))) (cv.Num 0)) (to_data_cv.cv_MAP_lam_pair_CASE_lam_lam___en (cv_snd v0) v1)) (cv.Num 0)) := by cv_eq

theorem ok23 : ∀ i a, F 23 i a = (code23.getD i (.num 0)).den F a
  | 0, a => eq23_0 (arg a 0)
  | 1, a => eq23_1 (arg a 0)
  | 2, a => eq23_2 (arg a 0)
  | 3, a => eq23_3 (arg a 0)
  | 4, a => eq23_4 (arg a 0)
  | 5, a => eq23_5 (arg a 0) (arg a 1)
  | 6, a => eq23_6 (arg a 0)
  | 7, a => eq23_7 (arg a 0) (arg a 1) (arg a 2) (arg a 3)
  | 8, a => eq23_8 (arg a 0) (arg a 1) (arg a 2)
  | 9, a => eq23_9 (arg a 0)
  | 10, a => eq23_10 (arg a 0) (arg a 1)
  | 11, a => eq23_11 (arg a 0) (arg a 1) (arg a 2) (arg a 3)
  | 12, a => eq23_12 (arg a 0) (arg a 1) (arg a 2)
  | 13, a => eq23_13 (arg a 0) (arg a 1) (arg a 2)
  | 14, a => eq23_14 (arg a 0) (arg a 1) (arg a 2)
  | 15, a => eq23_15 (arg a 0)
  | 16, a => eq23_16 (arg a 0) (arg a 1) (arg a 2) (arg a 3) (arg a 4)
  | 17, a => eq23_17 (arg a 0) (arg a 1)
  | 18, a => eq23_18 (arg a 0)
  | 19, a => eq23_19 (arg a 0) (arg a 1) (arg a 2)
  | 20, a => eq23_20 (arg a 0)
  | 21, a => eq23_21 (arg a 0) (arg a 1)
  | 22, a => eq23_22 (arg a 0)
  | 23, a => eq23_23 (arg a 0) (arg a 1)
  | 24, a => eq23_24 (arg a 0) (arg a 1) (arg a 2)
  | 25, a => eq23_25 (arg a 0) (arg a 1)
  | 26, a => eq23_26 (arg a 0)
  | 27, a => eq23_27 (arg a 0)
  | 28, a => eq23_28 (arg a 0)
  | 29, a => eq23_29 (arg a 0) (arg a 1)
  | 30, a => eq23_30 (arg a 0) (arg a 1)
  | 31, a => eq23_31 (arg a 0) (arg a 1)
  | 32, a => eq23_32 (arg a 0)
  | 33, a => eq23_33 (arg a 0)
  | 34, a => eq23_34 (arg a 0) (arg a 1)
  | 35, a => eq23_35 (arg a 0) (arg a 1)
  | 36, a => eq23_36 (arg a 0)
  | 37, a => eq23_37 (arg a 0)
  | 38, a => eq23_38 (arg a 0)
  | 39, a => eq23_39 (arg a 0)
  | 40, a => eq23_40 (arg a 0)
  | 41, a => eq23_41 (arg a 0)
  | 42, a => eq23_42 (arg a 0)
  | 43, a => eq23_43 (arg a 0) (arg a 1)
  | 44, a => eq23_44 (arg a 0) (arg a 1)
  | 45, a => eq23_45 (arg a 0) (arg a 1)
  | 46, a => eq23_46 (arg a 0)
  | 47, a => eq23_47 (arg a 0)
  | 48, a => eq23_48 (arg a 0)
  | 49, a => eq23_49 (arg a 0)
  | 50, a => eq23_50 (arg a 0)
  | 51, a => eq23_51 (arg a 0)
  | 52, a => eq23_52 (arg a 0)
  | 53, a => eq23_53 (arg a 0)
  | 54, a => eq23_54 (arg a 0)
  | 55, a => eq23_55 (arg a 0)
  | 56, a => eq23_56 (arg a 0)
  | 57, a => eq23_57 (arg a 0)
  | 58, a => eq23_58 (arg a 0)
  | 59, a => eq23_59 (arg a 0)
  | 60, a => eq23_60 (arg a 0)
  | 61, a => eq23_61 (arg a 0)
  | 62, a => eq23_62 (arg a 0) (arg a 1)
  | 63, a => eq23_63 (arg a 0) (arg a 1)
  | _ + 64, _ => rfl

end CvNative
