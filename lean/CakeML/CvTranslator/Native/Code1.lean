import CakeML.CvTranslator.Native.Table
import CakeML.CvTranslator.Native.CvEq
import CakeML.CvTranslator.Native.Hand

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace CvNative
open HOL

def code1 : Array E := #[
  (.cond (.un .ispair (.var 0)) (.cond (.bin .lt (.num 1) (.un .fst (.var 0))) (.cond (.bin .lt (.num 2) (.un .fst (.var 0))) (.bin .pair (.num 3) (.bin .pair (.app 2 9 (.cons (.un .snd (.var 0)) .nil)) (.num 0))) (.bin .pair (.num 2) (.bin .pair (.app 2 23 (.cons (.un .fst (.un .snd (.var 0))) .nil)) (.bin .pair (.bin .pair (.num 0) (.app 0 63 (.cons (.un .snd (.un .snd (.var 0))) .nil))) (.num 0))))) (.cond (.bin .lt (.num 0) (.un .fst (.var 0))) (.bin .pair (.num 1) (.bin .pair (.app 2 23 (.cons (.un .fst (.un .snd (.var 0))) .nil)) (.bin .pair (.app 2 23 (.cons (.un .fst (.un .snd (.un .snd (.var 0)))) .nil)) (.bin .pair (.app 1 22 (.cons (.un .fst (.un .snd (.un .snd (.un .snd (.var 0))))) .nil)) (.bin .pair (.app 2 23 (.cons (.un .snd (.un .snd (.un .snd (.un .snd (.var 0))))) .nil)) (.num 0)))))) (.bin .pair (.num 0) (.bin .pair (.app 2 23 (.cons (.un .fst (.un .snd (.var 0))) .nil)) (.bin .pair (.app 2 23 (.cons (.un .snd (.un .snd (.var 0))) .nil)) (.num 0)))))) (.cond (.bin .lt (.num 4) (.var 0)) (.bin .pair (.num 5) (.num 0)) (.bin .pair (.num 4) (.num 0)))),
  (.app 3 21 (.cons (.app 1 0 (.cons (.var 0) .nil)) .nil)),
  (.cond (.un .ispair (.var 0)) (.bin .pair (.num 1) (.bin .pair (.app 3 26 (.cons (.un .fst (.var 0)) .nil)) (.app 1 1 (.cons (.un .snd (.var 0)) .nil)))) (.num 0)),
  (.cond (.un .ispair (.var 0)) (.bin .pair (.num 1) (.bin .pair (.app 1 2 (.cons (.un .fst (.var 0)) .nil)) (.app 1 3 (.cons (.un .snd (.var 0)) (.cons (.var 1) .nil))))) (.var 1)),
  (.bin .pair (.num 1) (.bin .pair (.bin .pair (.num 0) (.bin .pair (.app 26 53 (.cons (.var 0) .nil)) (.num 0))) (.app 1 3 (.cons (.var 0) (.cons (.bin .pair (.num 0) (.num 0)) .nil))))),
  (.cond (.bin .lt (.num 0) (.un .fst (.var 0))) (.bin .pair (.num 1) (.bin .pair (.bin .pair (.num 0) (.bin .pair (.num 1) (.num 0))) (.app 0 62 (.cons (.un .snd (.var 0)) .nil)))) (.cond (.un .ispair (.var 0)) (.bin .pair (.num 1) (.bin .pair (.bin .pair (.num 0) (.bin .pair (.num 0) (.num 0))) (.app 1 4 (.cons (.un .snd (.var 0)) .nil)))) (.num 0))),
  (.cond (.un .ispair (.var 0)) (.un .snd (.un .snd (.un .snd (.var 0)))) (.num 0)),
  (.bin .pair (.num 1) (.bin .pair (.app 3 26 (.cons (.app 21 59 (.cons (.var 0) .nil)) .nil)) (.bin .pair (.num 1) (.bin .pair (.app 3 26 (.cons (.app 21 58 (.cons (.var 0) .nil)) .nil)) (.bin .pair (.num 1) (.bin .pair (.app 3 26 (.cons (.app 0 59 (.cons (.var 0) .nil)) .nil)) (.app 1 5 (.cons (.cond (.app 2 54 (.cons (.app 1 6 (.cons (.var 0) .nil)) .nil)) (.bin .pair (.num 0) (.app 21 40 (.cons (.app 1 6 (.cons (.var 0) .nil)) .nil))) (.bin .pair (.num 1) (.app 1 6 (.cons (.var 0) .nil)))) .nil)))))))),
  (.cond (.un .ispair (.var 0)) (.bin .pair (.num 1) (.bin .pair (.bin .pair (.num 0) (.bin .pair (.num 1) (.num 0))) (.app 1 7 (.cons (.un .snd (.var 0)) .nil)))) (.bin .pair (.num 0) (.bin .pair (.num 0) (.num 0)))),
  (.cond (.un .ispair (.var 0)) (.cond (.bin .lt (.num 1) (.un .fst (.var 0))) (.cond (.bin .lt (.num 2) (.un .fst (.var 0))) (.bin .pair (.num 1) (.bin .pair (.bin .pair (.num 0) (.bin .pair (.num 3) (.num 0))) (.bin .pair (.num 1) (.bin .pair (.app 1 9 (.cons (.un .fst (.un .snd (.var 0))) .nil)) (.bin .pair (.num 1) (.bin .pair (.app 1 12 (.cons (.un .fst (.un .snd (.un .snd (.var 0)))) .nil)) (.app 1 9 (.cons (.un .snd (.un .snd (.un .snd (.var 0)))) .nil)))))))) (.bin .pair (.num 1) (.bin .pair (.bin .pair (.num 0) (.bin .pair (.num 2) (.num 0))) (.bin .pair (.num 1) (.bin .pair (.app 1 9 (.cons (.un .fst (.un .snd (.var 0))) .nil)) (.app 1 9 (.cons (.un .snd (.un .snd (.var 0))) .nil))))))) (.bin .pair (.num 1) (.bin .pair (.bin .pair (.num 0) (.bin .pair (.num 1) (.num 0))) (.app 1 12 (.cons (.un .snd (.var 0)) .nil))))) (.bin .pair (.num 0) (.bin .pair (.num 0) (.num 0)))),
  (.cond (.un .ispair (.var 0)) (.bin .pair (.num 1) (.bin .pair (.app 3 26 (.cons (.un .fst (.var 0)) .nil)) (.app 1 9 (.cons (.un .snd (.var 0)) .nil)))) (.num 0)),
  (.app 1 10 (.cons (.bin .pair (.app 2 45 (.cons (.var 0) .nil)) (.var 0)) .nil)),
  (.bin .pair (.num 0) (.num 0)),
  (.cond (.un .ispair (.var 0)) (.bin .pair (.num 1) (.bin .pair (.app 3 26 (.cons (.un .fst (.var 0)) .nil)) (.app 1 12 (.cons (.un .snd (.var 0)) .nil)))) (.num 0)),
  (.cond (.un .ispair (.var 0)) (.bin .pair (.num 1) (.bin .pair (.app 1 13 (.cons (.un .fst (.var 0)) .nil)) (.app 1 14 (.cons (.un .snd (.var 0)) (.cons (.var 1) .nil))))) (.var 1)),
  (.bin .pair (.num 1) (.bin .pair (.bin .pair (.num 0) (.bin .pair (.app 26 53 (.cons (.var 0) .nil)) (.num 0))) (.app 1 14 (.cons (.var 0) (.cons (.bin .pair (.num 0) (.num 0)) .nil))))),
  (.cond (.bin .lt (.num 0) (.un .fst (.var 0))) (.bin .pair (.num 1) (.bin .pair (.bin .pair (.num 0) (.bin .pair (.num 1) (.num 0))) (.app 1 11 (.cons (.un .snd (.var 0)) .nil)))) (.cond (.un .ispair (.var 0)) (.bin .pair (.num 1) (.bin .pair (.bin .pair (.num 0) (.bin .pair (.num 0) (.num 0))) (.app 1 15 (.cons (.un .snd (.var 0)) .nil)))) (.num 0))),
  (.cond (.un .ispair (.var 0)) (.cond (.bin .lt (.num 0) (.un .fst (.var 0))) (.cond (.bin .lt (.num 1) (.un .fst (.var 0))) (.bin .pair (.num 2) (.bin .pair (.app 1 17 (.cons (.un .fst (.un .snd (.var 0))) .nil)) (.bin .pair (.app 1 17 (.cons (.un .snd (.un .snd (.var 0))) .nil)) (.num 0)))) (.bin .pair (.num 1) (.bin .pair (.app 1 17 (.cons (.un .fst (.un .snd (.var 0))) .nil)) (.bin .pair (.app 2 23 (.cons (.un .snd (.un .snd (.var 0))) .nil)) (.num 0))))) (.bin .pair (.num 0) (.bin .pair (.app 2 23 (.cons (.un .fst (.un .snd (.var 0))) .nil)) (.bin .pair (.app 2 23 (.cons (.un .fst (.un .snd (.un .snd (.var 0)))) .nil)) (.bin .pair (.app 2 23 (.cons (.un .fst (.un .snd (.un .snd (.un .snd (.var 0))))) .nil)) (.bin .pair (.app 2 23 (.cons (.un .snd (.un .snd (.un .snd (.un .snd (.var 0))))) .nil)) (.num 0))))))) (.bin .pair (.num 3) (.num 0))),
  (.cond (.un .ispair (.var 0)) (.bin .pair (.app 1 22 (.cons (.un .fst (.var 0)) .nil)) (.app 1 18 (.cons (.un .snd (.var 0)) .nil))) (.num 0)),
  (.cond (.un .ispair (.var 0)) (.bin .pair (.app 2 59 (.cons (.un .fst (.var 0)) .nil)) (.app 1 19 (.cons (.un .snd (.var 0)) .nil))) (.num 0)),
  (.cond (.un .ispair (.var 0)) (.bin .pair (.num 1) (.bin .pair (.app 2 25 (.cons (.un .snd (.var 0)) .nil)) (.num 0))) (.bin .pair (.num 0) (.num 0))),
  (.cond (.un .ispair (.var 0)) (.cond (.un .ispair (.un .fst (.var 0))) (.bin .pair (.bin .pair (.num 0) (.bin .pair (.app 2 23 (.cons (.un .fst (.un .fst (.var 0))) .nil)) (.bin .pair (.app 1 22 (.cons (.un .snd (.un .fst (.var 0))) .nil)) (.num 0)))) (.app 1 21 (.cons (.un .snd (.var 0)) .nil))) (.num 0)) (.num 0)),
  (.cond (.bin .lt (.num 4) (.un .fst (.var 0))) (.cond (.bin .lt (.num 7) (.un .fst (.var 0))) (.cond (.bin .lt (.num 8) (.un .fst (.var 0))) (.cond (.bin .lt (.num 9) (.un .fst (.var 0))) (.bin .pair (.num 10) (.bin .pair (.app 1 17 (.cons (.un .fst (.un .snd (.var 0))) .nil)) (.bin .pair (.app 2 11 (.cons (.un .fst (.un .snd (.un .snd (.var 0)))) .nil)) (.bin .pair (.bin .pair (.num 0) (.app 1 18 (.cons (.un .snd (.un .snd (.un .snd (.var 0)))) .nil))) (.num 0))))) (.bin .pair (.num 9) (.bin .pair (.bin .pair (.num 0) (.app 1 19 (.cons (.un .fst (.un .snd (.var 0))) .nil))) (.bin .pair (.app 1 38 (.cons (.un .fst (.un .snd (.un .snd (.var 0)))) .nil)) (.bin .pair (.app 1 20 (.cons (.un .fst (.un .snd (.un .snd (.un .snd (.var 0))))) .nil)) (.bin .pair (.bin .pair (.num 0) (.app 1 21 (.cons (.un .fst (.un .snd (.un .snd (.un .snd (.un .snd (.var 0)))))) .nil))) (.bin .pair (.app 1 22 (.cons (.un .snd (.un .snd (.un .snd (.un .snd (.un .snd (.var 0)))))) .nil)) (.num 0)))))))) (.bin .pair (.num 8) (.bin .pair (.app 2 59 (.cons (.un .fst (.un .snd (.var 0))) .nil)) (.bin .pair (.app 1 38 (.cons (.un .fst (.un .snd (.un .snd (.var 0)))) .nil)) (.bin .pair (.app 1 20 (.cons (.un .fst (.un .snd (.un .snd (.un .snd (.var 0))))) .nil)) (.bin .pair (.app 2 23 (.cons (.un .fst (.un .snd (.un .snd (.un .snd (.un .snd (.var 0)))))) .nil)) (.bin .pair (.app 1 22 (.cons (.un .snd (.un .snd (.un .snd (.un .snd (.un .snd (.var 0)))))) .nil)) (.num 0)))))))) (.cond (.bin .lt (.num 5) (.un .fst (.var 0))) (.cond (.bin .lt (.num 6) (.un .fst (.var 0))) (.bin .pair (.num 7) (.bin .pair (.app 1 17 (.cons (.un .fst (.un .snd (.var 0))) .nil)) (.bin .pair (.app 1 38 (.cons (.un .fst (.un .snd (.un .snd (.var 0)))) .nil)) (.bin .pair (.app 1 22 (.cons (.un .fst (.un .snd (.un .snd (.un .snd (.var 0))))) .nil)) (.bin .pair (.bin .pair (.num 0) (.app 1 18 (.cons (.un .snd (.un .snd (.un .snd (.un .snd (.var 0))))) .nil))) (.num 0)))))) (.bin .pair (.num 6) (.bin .pair (.app 1 17 (.cons (.un .fst (.un .snd (.var 0))) .nil)) (.bin .pair (.app 2 23 (.cons (.un .fst (.un .snd (.un .snd (.var 0)))) .nil)) (.bin .pair (.app 2 23 (.cons (.un .fst (.un .snd (.un .snd (.un .snd (.var 0))))) .nil)) (.bin .pair (.bin .pair (.num 0) (.app 1 18 (.cons (.un .snd (.un .snd (.un .snd (.un .snd (.var 0))))) .nil))) (.num 0))))))) (.bin .pair (.num 5) (.bin .pair (.app 1 17 (.cons (.un .fst (.un .snd (.var 0))) .nil)) (.bin .pair (.app 1 22 (.cons (.un .snd (.un .snd (.var 0))) .nil)) (.num 0)))))) (.cond (.bin .lt (.num 1) (.un .fst (.var 0))) (.cond (.bin .lt (.num 2) (.un .fst (.var 0))) (.cond (.bin .lt (.num 3) (.un .fst (.var 0))) (.bin .pair (.num 4) (.bin .pair (.app 1 17 (.cons (.un .fst (.un .snd (.var 0))) .nil)) (.bin .pair (.app 1 22 (.cons (.un .fst (.un .snd (.un .snd (.var 0)))) .nil)) (.bin .pair (.app 1 22 (.cons (.un .snd (.un .snd (.un .snd (.var 0)))) .nil)) (.num 0))))) (.bin .pair (.num 3) (.bin .pair (.app 1 17 (.cons (.un .fst (.un .snd (.var 0))) .nil)) (.bin .pair (.app 1 22 (.cons (.un .snd (.un .snd (.var 0))) .nil)) (.num 0))))) (.bin .pair (.num 2) (.bin .pair (.app 1 17 (.cons (.un .fst (.un .snd (.var 0))) .nil)) (.bin .pair (.bin .pair (.num 0) (.app 1 18 (.cons (.un .fst (.un .snd (.un .snd (.var 0)))) .nil))) (.bin .pair (.app 1 22 (.cons (.un .snd (.un .snd (.un .snd (.var 0)))) .nil)) (.num 0)))))) (.cond (.bin .lt (.num 0) (.un .fst (.var 0))) (.bin .pair (.num 1) (.bin .pair (.app 1 17 (.cons (.un .fst (.un .snd (.var 0))) .nil)) (.bin .pair (.app 1 22 (.cons (.un .fst (.un .snd (.un .snd (.var 0)))) .nil)) (.bin .pair (.app 1 22 (.cons (.un .fst (.un .snd (.un .snd (.un .snd (.var 0))))) .nil)) (.bin .pair (.app 1 22 (.cons (.un .snd (.un .snd (.un .snd (.un .snd (.var 0))))) .nil)) (.num 0)))))) (.cond (.un .ispair (.var 0)) (.bin .pair (.num 0) (.bin .pair (.app 1 17 (.cons (.un .fst (.un .snd (.var 0))) .nil)) (.bin .pair (.app 2 23 (.cons (.un .snd (.un .snd (.var 0))) .nil)) (.num 0)))) (.num 0))))),
  (.app 3 21 (.cons (.app 1 22 (.cons (.var 0) .nil)) .nil)),
  (.cond (.un .ispair (.var 0)) (.bin .pair (.num 1) (.bin .pair (.app 3 26 (.cons (.un .fst (.var 0)) .nil)) (.app 1 23 (.cons (.un .snd (.var 0)) .nil)))) (.num 0)),
  (.cond (.un .ispair (.var 0)) (.bin .pair (.num 1) (.bin .pair (.app 3 26 (.cons (.un .fst (.var 0)) .nil)) (.app 1 24 (.cons (.un .snd (.var 0)) .nil)))) (.num 0)),
  (.cond (.un .ispair (.var 0)) (.bin .pair (.num 1) (.bin .pair (.app 1 25 (.cons (.un .fst (.var 0)) .nil)) (.app 1 26 (.cons (.un .snd (.var 0)) (.cons (.var 1) .nil))))) (.var 1)),
  (.bin .pair (.num 1) (.bin .pair (.bin .pair (.num 0) (.bin .pair (.app 26 53 (.cons (.var 0) .nil)) (.num 0))) (.app 1 26 (.cons (.var 0) (.cons (.bin .pair (.num 0) (.num 0)) .nil))))),
  (.cond (.un .ispair (.var 0)) (.bin .pair (.num 1) (.bin .pair (.app 1 16 (.cons (.cond (.app 2 54 (.cons (.un .fst (.var 0)) .nil)) (.bin .pair (.num 0) (.app 21 40 (.cons (.un .fst (.var 0)) .nil))) (.bin .pair (.num 1) (.un .fst (.var 0)))) .nil)) (.app 1 27 (.cons (.un .snd (.var 0)) .nil)))) (.num 0)),
  (.cond (.un .ispair (.var 0)) (.un .fst (.un .snd (.un .snd (.un .snd (.un .snd (.un .snd (.var 0))))))) (.num 0)),
  (.bin .pair (.num 1) (.bin .pair (.app 3 26 (.cons (.app 19 61 (.cons (.var 0) .nil)) .nil)) (.bin .pair (.num 1) (.bin .pair (.app 3 26 (.cons (.app 19 36 (.cons (.var 0) .nil)) .nil)) (.bin .pair (.num 1) (.bin .pair (.app 2 38 (.cons (.app 22 15 (.cons (.var 0) .nil)) .nil)) (.bin .pair (.num 1) (.bin .pair (.app 1 8 (.cons (.app 22 3 (.cons (.var 0) .nil)) .nil)) (.bin .pair (.num 1) (.bin .pair (.app 2 38 (.cons (.app 20 31 (.cons (.var 0) .nil)) .nil)) (.bin .pair (.num 1) (.bin .pair (.app 1 28 (.cons (.app 1 29 (.cons (.var 0) .nil)) .nil)) (.app 3 26 (.cons (.app 22 16 (.cons (.var 0) .nil)) .nil)))))))))))))),
  (.cond (.un .ispair (.var 0)) (.un .fst (.un .snd (.un .snd (.un .snd (.var 0))))) (.num 0)),
  (.cond (.un .ispair (.var 0)) (.un .fst (.un .snd (.un .snd (.un .snd (.un .snd (.var 0)))))) (.num 0)),
  (.cond (.un .ispair (.var 0)) (.un .fst (.un .snd (.un .snd (.un .snd (.un .snd (.un .snd (.var 0))))))) (.num 0)),
  (.cond (.un .ispair (.var 0)) (.cond (.bin .lt (.num 1) (.un .fst (.var 0))) (.cond (.bin .lt (.num 2) (.un .fst (.var 0))) (.bin .pair (.num 1) (.bin .pair (.bin .pair (.num 0) (.bin .pair (.num 3) (.num 0))) (.bin .pair (.num 1) (.bin .pair (.app 1 34 (.cons (.un .fst (.un .snd (.var 0))) .nil)) (.bin .pair (.num 1) (.bin .pair (.app 1 41 (.cons (.un .fst (.un .snd (.un .snd (.var 0)))) .nil)) (.app 1 34 (.cons (.un .snd (.un .snd (.un .snd (.var 0)))) .nil)))))))) (.bin .pair (.num 1) (.bin .pair (.bin .pair (.num 0) (.bin .pair (.num 2) (.num 0))) (.bin .pair (.num 1) (.bin .pair (.app 1 34 (.cons (.un .fst (.un .snd (.var 0))) .nil)) (.app 1 34 (.cons (.un .snd (.un .snd (.var 0))) .nil))))))) (.bin .pair (.num 1) (.bin .pair (.bin .pair (.num 0) (.bin .pair (.num 1) (.num 0))) (.app 1 41 (.cons (.un .snd (.var 0)) .nil))))) (.bin .pair (.num 0) (.bin .pair (.num 0) (.num 0)))),
  (.cond (.un .ispair (.var 0)) (.bin .pair (.num 1) (.bin .pair (.app 3 26 (.cons (.un .fst (.var 0)) .nil)) (.app 1 34 (.cons (.un .snd (.var 0)) .nil)))) (.num 0)),
  (.app 1 35 (.cons (.bin .pair (.app 2 45 (.cons (.var 0) .nil)) (.var 0)) .nil)),
  (.cond (.un .ispair (.var 0)) (.bin .pair (.app 1 39 (.cons (.un .fst (.var 0)) .nil)) (.app 1 37 (.cons (.un .snd (.var 0)) .nil))) (.num 0)),
  (.cond (.un .ispair (.var 0)) (.bin .pair (.num 1) (.bin .pair (.app 2 23 (.cons (.un .snd (.var 0)) .nil)) (.num 0))) (.bin .pair (.num 0) (.num 0))),
  (.cond (.bin .lt (.num 3) (.un .fst (.var 0))) (.cond (.bin .lt (.num 5) (.un .fst (.var 0))) (.cond (.bin .lt (.num 6) (.un .fst (.var 0))) (.cond (.bin .lt (.num 7) (.un .fst (.var 0))) (.bin .pair (.num 8) (.bin .pair (.app 2 11 (.cons (.un .fst (.un .snd (.var 0))) .nil)) (.bin .pair (.bin .pair (.num 0) (.app 1 37 (.cons (.un .snd (.un .snd (.var 0))) .nil))) (.num 0)))) (.bin .pair (.num 7) (.bin .pair (.app 2 23 (.cons (.un .fst (.un .snd (.var 0))) .nil)) (.bin .pair (.app 2 23 (.cons (.un .snd (.un .snd (.var 0))) .nil)) (.num 0))))) (.bin .pair (.num 6) (.bin .pair (.app 2 23 (.cons (.un .fst (.un .snd (.var 0))) .nil)) (.bin .pair (.app 1 38 (.cons (.un .fst (.un .snd (.un .snd (.var 0)))) .nil)) (.bin .pair (.bin .pair (.num 0) (.app 1 37 (.cons (.un .snd (.un .snd (.un .snd (.var 0)))) .nil))) (.num 0)))))) (.cond (.bin .lt (.num 4) (.un .fst (.var 0))) (.bin .pair (.num 5) (.bin .pair (.app 1 39 (.cons (.un .snd (.var 0)) .nil)) (.num 0))) (.bin .pair (.num 4) (.bin .pair (.app 1 39 (.cons (.un .fst (.un .snd (.var 0))) .nil)) (.bin .pair (.app 1 39 (.cons (.un .snd (.un .snd (.var 0))) .nil)) (.num 0)))))) (.cond (.bin .lt (.num 1) (.un .fst (.var 0))) (.cond (.bin .lt (.num 2) (.un .fst (.var 0))) (.bin .pair (.num 3) (.bin .pair (.app 1 39 (.cons (.un .snd (.var 0)) .nil)) (.num 0))) (.bin .pair (.num 2) (.bin .pair (.bin .pair (.num 0) (.app 1 37 (.cons (.un .fst (.un .snd (.var 0))) .nil))) (.bin .pair (.app 1 39 (.cons (.un .snd (.un .snd (.var 0))) .nil)) (.num 0))))) (.cond (.bin .lt (.num 0) (.un .fst (.var 0))) (.bin .pair (.num 1) (.bin .pair (.app 1 39 (.cons (.un .fst (.un .snd (.var 0))) .nil)) (.bin .pair (.app 1 39 (.cons (.un .fst (.un .snd (.un .snd (.var 0)))) .nil)) (.bin .pair (.app 1 39 (.cons (.un .snd (.un .snd (.un .snd (.var 0)))) .nil)) (.num 0))))) (.cond (.un .ispair (.var 0)) (.bin .pair (.num 0) (.bin .pair (.app 2 23 (.cons (.un .snd (.var 0)) .nil)) (.num 0))) (.num 0))))),
  (.app 3 21 (.cons (.app 1 39 (.cons (.var 0) .nil)) .nil)),
  (.cond (.un .ispair (.var 0)) (.bin .pair (.num 1) (.bin .pair (.app 3 26 (.cons (.un .fst (.var 0)) .nil)) (.app 1 40 (.cons (.un .snd (.var 0)) .nil)))) (.num 0)),
  (.cond (.un .ispair (.var 0)) (.bin .pair (.num 1) (.bin .pair (.app 3 26 (.cons (.un .fst (.var 0)) .nil)) (.app 1 41 (.cons (.un .snd (.var 0)) .nil)))) (.num 0)),
  (.cond (.un .ispair (.var 0)) (.bin .pair (.num 1) (.bin .pair (.app 1 42 (.cons (.un .fst (.var 0)) .nil)) (.app 1 43 (.cons (.un .snd (.var 0)) (.cons (.var 1) .nil))))) (.var 1)),
  (.bin .pair (.num 1) (.bin .pair (.bin .pair (.num 0) (.bin .pair (.app 26 53 (.cons (.var 0) .nil)) (.num 0))) (.app 1 43 (.cons (.var 0) (.cons (.bin .pair (.num 0) (.num 0)) .nil))))),
  (.cond (.bin .lt (.num 0) (.un .fst (.var 0))) (.bin .pair (.num 1) (.bin .pair (.bin .pair (.num 0) (.bin .pair (.num 1) (.num 0))) (.app 1 36 (.cons (.un .snd (.var 0)) .nil)))) (.cond (.un .ispair (.var 0)) (.bin .pair (.num 1) (.bin .pair (.bin .pair (.num 0) (.bin .pair (.num 0) (.num 0))) (.app 1 44 (.cons (.un .snd (.var 0)) .nil)))) (.num 0))),
  (.cond (.un .ispair (.var 0)) (.un .fst (.un .snd (.un .snd (.un .snd (.un .snd (.un .snd (.un .snd (.un .snd (.un .snd (.var 0)))))))))) (.num 0)),
  (.cond (.un .ispair (.var 0)) (.cond (.bin .lt (.num 1) (.un .fst (.var 0))) (.cond (.bin .lt (.num 2) (.un .fst (.var 0))) (.bin .pair (.num 1) (.bin .pair (.bin .pair (.num 0) (.bin .pair (.num 3) (.num 0))) (.bin .pair (.num 1) (.bin .pair (.app 1 47 (.cons (.un .fst (.un .snd (.var 0))) .nil)) (.bin .pair (.num 1) (.bin .pair (.app 2 14 (.cons (.un .fst (.un .snd (.un .snd (.var 0)))) .nil)) (.app 1 47 (.cons (.un .snd (.un .snd (.un .snd (.var 0)))) .nil)))))))) (.bin .pair (.num 1) (.bin .pair (.bin .pair (.num 0) (.bin .pair (.num 2) (.num 0))) (.bin .pair (.num 1) (.bin .pair (.app 1 47 (.cons (.un .fst (.un .snd (.var 0))) .nil)) (.app 1 47 (.cons (.un .snd (.un .snd (.var 0))) .nil))))))) (.bin .pair (.num 1) (.bin .pair (.bin .pair (.num 0) (.bin .pair (.num 1) (.num 0))) (.app 2 14 (.cons (.un .snd (.var 0)) .nil))))) (.bin .pair (.num 0) (.bin .pair (.num 0) (.num 0)))),
  (.cond (.un .ispair (.var 0)) (.bin .pair (.num 1) (.bin .pair (.app 3 26 (.cons (.un .fst (.var 0)) .nil)) (.app 1 47 (.cons (.un .snd (.var 0)) .nil)))) (.num 0)),
  (.app 1 48 (.cons (.bin .pair (.app 2 45 (.cons (.var 0) .nil)) (.var 0)) .nil)),
  (.cond (.un .ispair (.var 0)) (.bin .pair (.app 2 12 (.cons (.un .fst (.var 0)) .nil)) (.app 1 50 (.cons (.un .snd (.var 0)) .nil))) (.num 0)),
  (.cond (.bin .lt (.num 0) (.var 0)) (.bin .pair (.num 1) (.num 0)) (.bin .pair (.num 0) (.num 0))),
  (.cond (.un .ispair (.var 0)) (.cond (.bin .lt (.num 0) (.un .fst (.var 0))) (.bin .pair (.num 1) (.bin .pair (.app 1 51 (.cons (.un .snd (.var 0)) .nil)) (.num 0))) (.bin .pair (.num 0) (.bin .pair (.app 1 51 (.cons (.un .snd (.var 0)) .nil)) (.num 0)))) (.bin .pair (.num 2) (.num 0))),
  (.cond (.un .ispair (.var 0)) (.cond (.bin .lt (.num 13) (.un .fst (.var 0))) (.cond (.bin .lt (.num 19) (.un .fst (.var 0))) (.cond (.bin .lt (.num 23) (.un .fst (.var 0))) (.bin .pair (.num 24) (.bin .pair (.app 2 23 (.cons (.un .fst (.un .snd (.var 0))) .nil)) (.bin .pair (.app 2 23 (.cons (.un .snd (.un .snd (.var 0))) .nil)) (.num 0)))) (.bin .pair (.num 23) (.bin .pair (.app 3 22 (.cons (.un .snd (.var 0)) .nil)) (.num 0)))) (.cond (.bin .lt (.num 14) (.un .fst (.var 0))) (.bin .pair (.num 19) (.bin .pair (.app 3 22 (.cons (.un .fst (.un .snd (.var 0))) .nil)) (.bin .pair (.app 2 3 (.cons (.un .snd (.un .snd (.var 0))) .nil)) (.num 0)))) (.bin .pair (.num 14) (.bin .pair (.app 3 22 (.cons (.un .snd (.var 0)) .nil)) (.num 0))))) (.cond (.bin .lt (.num 5) (.un .fst (.var 0))) (.cond (.bin .lt (.num 7) (.un .fst (.var 0))) (.bin .pair (.num 13) (.bin .pair (.app 3 22 (.cons (.un .snd (.var 0)) .nil)) (.num 0))) (.bin .pair (.num 7) (.bin .pair (.app 3 22 (.cons (.un .snd (.var 0)) .nil)) (.num 0)))) (.bin .pair (.num 5) (.bin .pair (.app 3 22 (.cons (.un .snd (.var 0)) .nil)) (.num 0))))) (.cond (.bin .lt (.num 11) (.var 0)) (.cond (.bin .lt (.num 18) (.var 0)) (.cond (.bin .lt (.num 22) (.var 0)) (.cond (.bin .lt (.num 25) (.var 0)) (.cond (.bin .lt (.num 26) (.var 0)) (.bin .pair (.num 27) (.num 0)) (.bin .pair (.num 26) (.num 0))) (.bin .pair (.num 25) (.num 0))) (.cond (.bin .lt (.num 20) (.var 0)) (.cond (.bin .lt (.num 21) (.var 0)) (.bin .pair (.num 22) (.num 0)) (.bin .pair (.num 21) (.num 0))) (.bin .pair (.num 20) (.num 0)))) (.cond (.bin .lt (.num 15) (.var 0)) (.cond (.bin .lt (.num 16) (.var 0)) (.cond (.bin .lt (.num 17) (.var 0)) (.bin .pair (.num 18) (.num 0)) (.bin .pair (.num 17) (.num 0))) (.bin .pair (.num 16) (.num 0))) (.cond (.bin .lt (.num 12) (.var 0)) (.bin .pair (.num 15) (.num 0)) (.bin .pair (.num 12) (.num 0))))) (.cond (.bin .lt (.num 4) (.var 0)) (.cond (.bin .lt (.num 8) (.var 0)) (.cond (.bin .lt (.num 9) (.var 0)) (.cond (.bin .lt (.num 10) (.var 0)) (.bin .pair (.num 11) (.num 0)) (.bin .pair (.num 10) (.num 0))) (.bin .pair (.num 9) (.num 0))) (.cond (.bin .lt (.num 6) (.var 0)) (.bin .pair (.num 8) (.num 0)) (.bin .pair (.num 6) (.num 0)))) (.cond (.bin .lt (.num 1) (.var 0)) (.cond (.bin .lt (.num 2) (.var 0)) (.cond (.bin .lt (.num 3) (.var 0)) (.bin .pair (.num 4) (.num 0)) (.bin .pair (.num 3) (.num 0))) (.bin .pair (.num 2) (.num 0))) (.cond (.bin .lt (.num 0) (.var 0)) (.bin .pair (.num 1) (.num 0)) (.bin .pair (.num 0) (.num 0))))))),
  (.cond (.un .ispair (.var 0)) (.cond (.bin .lt (.num 0) (.un .fst (.var 0))) (.bin .pair (.num 1) (.bin .pair (.app 2 23 (.cons (.un .snd (.var 0)) .nil)) (.num 0))) (.bin .pair (.num 0) (.bin .pair (.app 2 23 (.cons (.un .snd (.var 0)) .nil)) (.num 0)))) (.cond (.bin .lt (.num 2) (.var 0)) (.cond (.bin .lt (.num 3) (.var 0)) (.bin .pair (.num 4) (.num 0)) (.bin .pair (.num 3) (.num 0))) (.bin .pair (.num 2) (.num 0)))),
  (.cond (.un .ispair (.var 0)) (.bin .pair (.app 1 57 (.cons (.un .fst (.var 0)) .nil)) (.app 1 55 (.cons (.un .snd (.var 0)) .nil))) (.num 0)),
  (.bin .pair (.num 0) (.app 1 55 (.cons (.var 0) .nil))),
  (.cond (.bin .lt (.num 1) (.un .fst (.var 0))) (.cond (.bin .lt (.num 2) (.un .fst (.var 0))) (.bin .pair (.num 3) (.bin .pair (.app 1 58 (.cons (.un .snd (.var 0)) .nil)) (.num 0))) (.bin .pair (.num 2) (.bin .pair (.app 2 59 (.cons (.un .snd (.var 0)) .nil)) (.num 0)))) (.cond (.bin .lt (.num 0) (.un .fst (.var 0))) (.bin .pair (.num 1) (.bin .pair (.app 2 9 (.cons (.un .snd (.var 0)) .nil)) (.num 0))) (.cond (.un .ispair (.var 0)) (.bin .pair (.num 0) (.bin .pair (.app 2 23 (.cons (.un .fst (.un .snd (.var 0))) .nil)) (.bin .pair (.app 2 25 (.cons (.un .snd (.un .snd (.var 0))) .nil)) (.num 0)))) (.num 0)))),
  (.bin .pair (.var 0) (.num 0)),
  (.cond (.un .ispair (.var 0)) (.bin .pair (.app 1 60 (.cons (.un .fst (.var 0)) .nil)) (.app 1 59 (.cons (.un .snd (.var 0)) .nil))) (.num 0)),
  (.cond (.bin .lt (.num 1) (.un .fst (.var 0))) (.cond (.bin .lt (.num 2) (.un .fst (.var 0))) (.bin .pair (.num 3) (.bin .pair (.app 1 58 (.cons (.un .snd (.var 0)) .nil)) (.num 0))) (.bin .pair (.num 2) (.bin .pair (.app 2 59 (.cons (.un .snd (.var 0)) .nil)) (.num 0)))) (.cond (.bin .lt (.num 0) (.un .fst (.var 0))) (.bin .pair (.num 1) (.bin .pair (.app 2 9 (.cons (.un .snd (.var 0)) .nil)) (.num 0))) (.cond (.un .ispair (.var 0)) (.bin .pair (.num 0) (.bin .pair (.app 2 23 (.cons (.un .fst (.un .snd (.var 0))) .nil)) (.bin .pair (.bin .pair (.num 0) (.app 1 59 (.cons (.un .snd (.un .snd (.var 0))) .nil))) (.num 0)))) (.num 0)))),
  (.cond (.un .ispair (.var 0)) (.cond (.bin .lt (.num 4) (.un .fst (.var 0))) (.cond (.bin .lt (.num 10) (.un .fst (.var 0))) (.cond (.bin .lt (.num 12) (.un .fst (.var 0))) (.cond (.bin .lt (.num 16) (.un .fst (.var 0))) (.bin .pair (.num 17) (.bin .pair (.app 1 56 (.cons (.un .snd (.var 0)) .nil)) (.num 0))) (.bin .pair (.num 16) (.bin .pair (.app 1 57 (.cons (.un .snd (.var 0)) .nil)) (.num 0)))) (.bin .pair (.num 12) (.bin .pair (.app 1 60 (.cons (.un .snd (.var 0)) .nil)) (.num 0)))) (.cond (.bin .lt (.num 6) (.un .fst (.var 0))) (.cond (.bin .lt (.num 9) (.un .fst (.var 0))) (.bin .pair (.num 10) (.bin .pair (.app 2 23 (.cons (.un .snd (.var 0)) .nil)) (.num 0))) (.bin .pair (.num 9) (.bin .pair (.app 2 23 (.cons (.un .snd (.var 0)) .nil)) (.num 0)))) (.bin .pair (.num 6) (.bin .pair (.app 2 4 (.cons (.un .snd (.var 0)) .nil)) (.num 0))))) (.cond (.bin .lt (.num 1) (.un .fst (.var 0))) (.cond (.bin .lt (.num 2) (.un .fst (.var 0))) (.cond (.bin .lt (.num 3) (.un .fst (.var 0))) (.bin .pair (.num 4) (.bin .pair (.app 2 23 (.cons (.un .snd (.var 0)) .nil)) (.num 0))) (.bin .pair (.num 3) (.bin .pair (.app 2 23 (.cons (.un .snd (.var 0)) .nil)) (.num 0)))) (.bin .pair (.num 2) (.bin .pair (.app 2 23 (.cons (.un .fst (.un .snd (.var 0))) .nil)) (.bin .pair (.app 2 23 (.cons (.un .snd (.un .snd (.var 0))) .nil)) (.num 0))))) (.cond (.bin .lt (.num 0) (.un .fst (.var 0))) (.bin .pair (.num 1) (.bin .pair (.app 2 23 (.cons (.un .snd (.var 0)) .nil)) (.num 0))) (.bin .pair (.num 0) (.bin .pair (.app 2 23 (.cons (.un .snd (.var 0)) .nil)) (.num 0)))))) (.cond (.bin .lt (.num 8) (.var 0)) (.cond (.bin .lt (.num 13) (.var 0)) (.cond (.bin .lt (.num 14) (.var 0)) (.bin .pair (.num 15) (.num 0)) (.bin .pair (.num 14) (.num 0))) (.cond (.bin .lt (.num 11) (.var 0)) (.bin .pair (.num 13) (.num 0)) (.bin .pair (.num 11) (.num 0)))) (.cond (.bin .lt (.num 5) (.var 0)) (.cond (.bin .lt (.num 7) (.var 0)) (.bin .pair (.num 8) (.num 0)) (.bin .pair (.num 7) (.num 0))) (.bin .pair (.num 5) (.num 0))))),
  (.bin .pair (.num 0) (.num 0)),
  (.cond (.bin .lt (.num 1) (.var 0)) (.cond (.bin .lt (.num 2) (.var 0)) (.bin .pair (.num 3) (.num 0)) (.bin .pair (.num 2) (.num 0))) (.cond (.bin .lt (.num 0) (.var 0)) (.bin .pair (.num 1) (.num 0)) (.bin .pair (.num 0) (.num 0))))]

/- backend_cv$cv_val_approx_enc_aux -/
theorem eq1_0 (v0 : cv) : backend_cv.cv_val_approx_enc_aux v0 = (cv_if (cv_ispair v0) (cv_if (cv_lt (cv.Num 1) (cv_fst v0)) (cv_if (cv_lt (cv.Num 2) (cv_fst v0)) (cv.Pair (cv.Num 3) (cv.Pair (backend_cv.cv_num_tree_enc_dec_int_enc' (cv_snd v0)) (cv.Num 0))) (cv.Pair (cv.Num 2) (cv.Pair (backend_cv.cv_num_tree_enc_dec_num_enc' (cv_fst (cv_snd v0))) (cv.Pair (cv.Pair (cv.Num 0) (backend_cv.cv_val_approx_enc_aux_list (cv_snd (cv_snd v0)))) (cv.Num 0))))) (cv_if (cv_lt (cv.Num 0) (cv_fst v0)) (cv.Pair (cv.Num 1) (cv.Pair (backend_cv.cv_num_tree_enc_dec_num_enc' (cv_fst (cv_snd v0))) (cv.Pair (backend_cv.cv_num_tree_enc_dec_num_enc' (cv_fst (cv_snd (cv_snd v0)))) (cv.Pair (backend_cv.cv_closLang_exp_enc_aux (cv_fst (cv_snd (cv_snd (cv_snd v0))))) (cv.Pair (backend_cv.cv_num_tree_enc_dec_num_enc' (cv_snd (cv_snd (cv_snd (cv_snd v0))))) (cv.Num 0)))))) (cv.Pair (cv.Num 0) (cv.Pair (backend_cv.cv_num_tree_enc_dec_num_enc' (cv_fst (cv_snd v0))) (cv.Pair (backend_cv.cv_num_tree_enc_dec_num_enc' (cv_snd (cv_snd v0))) (cv.Num 0)))))) (cv_if (cv_lt (cv.Num 4) v0) (cv.Pair (cv.Num 5) (cv.Num 0)) (cv.Pair (cv.Num 4) (cv.Num 0)))) := by cv_eq

/- backend_cv$cv_backend_enc_dec_clos_known_val_approx_enc -/
theorem eq1_1 (v0 : cv) : backend_cv.cv_backend_enc_dec_clos_known_val_approx_enc v0 = (backend_cv.cv_num_tree_enc_dec_num_tree_enc (backend_cv.cv_val_approx_enc_aux v0)) := by cv_eq

/- backend_cv$cv_prod_enc_num_enc_clos_known_va -/
theorem eq1_2 (v0 : cv) : backend_cv.cv_prod_enc_num_enc_clos_known_va v0 = (cv_if (cv_ispair v0) (cv.Pair (cv.Num 1) (cv.Pair (backend_cv.cv_num_list_enc_dec_num_enc (cv_fst v0)) (backend_cv.cv_backend_enc_dec_clos_known_val_approx_enc (cv_snd v0)))) (cv.Num 0)) := by cv_eq

/- backend_cv$cv_FOLDR_lam_lam_Append_prod_enc__11 -/
theorem eq1_3 (v0 v1 : cv) : backend_cv.cv_FOLDR_lam_lam_Append_prod_enc__11 v0 v1 = (cv_if (cv_ispair v0) (cv.Pair (cv.Num 1) (cv.Pair (backend_cv.cv_prod_enc_num_enc_clos_known_va (cv_fst v0)) (backend_cv.cv_FOLDR_lam_lam_Append_prod_enc__11 (cv_snd v0) v1))) v1) := by cv_eq

/- backend_cv$cv_list_enc_prod_enc_num_enc_clos -/
theorem eq1_4 (v0 : cv) : backend_cv.cv_list_enc_prod_enc_num_enc_clos v0 = (cv.Pair (cv.Num 1) (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (HOL.cv_LENGTH v0) (cv.Num 0))) (backend_cv.cv_FOLDR_lam_lam_Append_prod_enc__11 v0 (cv.Pair (cv.Num 0) (cv.Num 0))))) := by cv_eq

/- backend_cv$cv_sum_enc_list_enc_prod_enc_num__8 -/
theorem eq1_5 (v0 : cv) : backend_cv.cv_sum_enc_list_enc_prod_enc_num__8 v0 = (cv_if (cv_lt (cv.Num 0) (cv_fst v0)) (cv.Pair (cv.Num 1) (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 1) (cv.Num 0))) (backend_cv.cv_spt_enc''_clos_known_val_appro (cv_snd v0)))) (cv_if (cv_ispair v0) (cv.Pair (cv.Num 1) (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv.Num 0))) (backend_cv.cv_list_enc_prod_enc_num_enc_clos (cv_snd v0)))) (cv.Num 0))) := by cv_eq

/- backend_cv$cv_clos_known_recordtype.config.seldef.val_approx_spt -/
theorem eq1_6 (v0 : cv) : backend_cv.cv_clos_known_recordtype.config.seldef.val_approx_spt v0 = (cv_if (cv_ispair v0) (cv_snd (cv_snd (cv_snd v0))) (cv.Num 0)) := by cv_eq

/- backend_cv$cv_backend_enc_dec_clos_known_config_enc -/
theorem eq1_7 (v0 : cv) : backend_cv.cv_backend_enc_dec_clos_known_config_enc v0 = (cv.Pair (cv.Num 1) (cv.Pair (backend_cv.cv_num_list_enc_dec_num_enc (to_data_cv.cv_clos_known_recordtype.config.seldef.inline_max_body_size v0)) (cv.Pair (cv.Num 1) (cv.Pair (backend_cv.cv_num_list_enc_dec_num_enc (to_data_cv.cv_clos_known_recordtype.config.seldef.inline_factor v0)) (cv.Pair (cv.Num 1) (cv.Pair (backend_cv.cv_num_list_enc_dec_num_enc (backend_cv.cv_clos_known_recordtype.config.seldef.initial_inline_factor v0)) (backend_cv.cv_sum_enc_list_enc_prod_enc_num__8 (cv_if (backend_cv.cv_sptree_wf (backend_cv.cv_clos_known_recordtype.config.seldef.val_approx_spt v0)) (cv.Pair (cv.Num 0) (cv_std.cv_toAList (backend_cv.cv_clos_known_recordtype.config.seldef.val_approx_spt v0))) (cv.Pair (cv.Num 1) (backend_cv.cv_clos_known_recordtype.config.seldef.val_approx_spt v0)))))))))) := by cv_eq

/- backend_cv$cv_option_enc_clos_known_config_e -/
theorem eq1_8 (v0 : cv) : backend_cv.cv_option_enc_clos_known_config_e v0 = (cv_if (cv_ispair v0) (cv.Pair (cv.Num 1) (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 1) (cv.Num 0))) (backend_cv.cv_backend_enc_dec_clos_known_config_enc (cv_snd v0)))) (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv.Num 0)))) := by cv_eq

/- backend_cv$cv_spt_enc'_unit_enc -/
theorem eq1_9 (v0 : cv) : backend_cv.cv_spt_enc'_unit_enc v0 = (cv_if (cv_ispair v0) (cv_if (cv_lt (cv.Num 1) (cv_fst v0)) (cv_if (cv_lt (cv.Num 2) (cv_fst v0)) (cv.Pair (cv.Num 1) (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 3) (cv.Num 0))) (cv.Pair (cv.Num 1) (cv.Pair (backend_cv.cv_spt_enc'_unit_enc (cv_fst (cv_snd v0))) (cv.Pair (cv.Num 1) (cv.Pair (backend_cv.cv_num_list_enc_dec_unit_enc (cv_fst (cv_snd (cv_snd v0)))) (backend_cv.cv_spt_enc'_unit_enc (cv_snd (cv_snd (cv_snd v0)))))))))) (cv.Pair (cv.Num 1) (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 2) (cv.Num 0))) (cv.Pair (cv.Num 1) (cv.Pair (backend_cv.cv_spt_enc'_unit_enc (cv_fst (cv_snd v0))) (backend_cv.cv_spt_enc'_unit_enc (cv_snd (cv_snd v0)))))))) (cv.Pair (cv.Num 1) (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 1) (cv.Num 0))) (backend_cv.cv_num_list_enc_dec_unit_enc (cv_snd v0))))) (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv.Num 0)))) := by cv_eq

/- backend_cv$cv_prod_enc_num_enc_spt_enc'_unit -/
theorem eq1_10 (v0 : cv) : backend_cv.cv_prod_enc_num_enc_spt_enc'_unit v0 = (cv_if (cv_ispair v0) (cv.Pair (cv.Num 1) (cv.Pair (backend_cv.cv_num_list_enc_dec_num_enc (cv_fst v0)) (backend_cv.cv_spt_enc'_unit_enc (cv_snd v0)))) (cv.Num 0)) := by cv_eq

/- backend_cv$cv_spt_enc''_unit_enc -/
theorem eq1_11 (v0 : cv) : backend_cv.cv_spt_enc''_unit_enc v0 = (backend_cv.cv_prod_enc_num_enc_spt_enc'_unit (cv.Pair (backend_cv.cv_num_list_enc_dec_spt_depth v0) v0)) := by cv_eq

/- backend_cv$cv_num_list_enc_dec_unit_enc -/
theorem eq1_12 (v0 : cv) : backend_cv.cv_num_list_enc_dec_unit_enc v0 = (cv.Pair (cv.Num 0) (cv.Num 0)) := by cv_eq

/- backend_cv$cv_prod_enc_num_enc_unit_enc -/
theorem eq1_13 (v0 : cv) : backend_cv.cv_prod_enc_num_enc_unit_enc v0 = (cv_if (cv_ispair v0) (cv.Pair (cv.Num 1) (cv.Pair (backend_cv.cv_num_list_enc_dec_num_enc (cv_fst v0)) (backend_cv.cv_num_list_enc_dec_unit_enc (cv_snd v0)))) (cv.Num 0)) := by cv_eq

/- backend_cv$cv_FOLDR_lam_lam_Append_prod_enc__10 -/
theorem eq1_14 (v0 v1 : cv) : backend_cv.cv_FOLDR_lam_lam_Append_prod_enc__10 v0 v1 = (cv_if (cv_ispair v0) (cv.Pair (cv.Num 1) (cv.Pair (backend_cv.cv_prod_enc_num_enc_unit_enc (cv_fst v0)) (backend_cv.cv_FOLDR_lam_lam_Append_prod_enc__10 (cv_snd v0) v1))) v1) := by cv_eq

/- backend_cv$cv_list_enc_prod_enc_num_enc_unit -/
theorem eq1_15 (v0 : cv) : backend_cv.cv_list_enc_prod_enc_num_enc_unit v0 = (cv.Pair (cv.Num 1) (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (HOL.cv_LENGTH v0) (cv.Num 0))) (backend_cv.cv_FOLDR_lam_lam_Append_prod_enc__10 v0 (cv.Pair (cv.Num 0) (cv.Num 0))))) := by cv_eq

/- backend_cv$cv_sum_enc_list_enc_prod_enc_num__7 -/
theorem eq1_16 (v0 : cv) : backend_cv.cv_sum_enc_list_enc_prod_enc_num__7 v0 = (cv_if (cv_lt (cv.Num 0) (cv_fst v0)) (cv.Pair (cv.Num 1) (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 1) (cv.Num 0))) (backend_cv.cv_spt_enc''_unit_enc (cv_snd v0)))) (cv_if (cv_ispair v0) (cv.Pair (cv.Num 1) (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv.Num 0))) (backend_cv.cv_list_enc_prod_enc_num_enc_unit (cv_snd v0)))) (cv.Num 0))) := by cv_eq

/- backend_cv$cv_backend_enc_dec_backend_common_tra_enc' -/
theorem eq1_17 (v0 : cv) : backend_cv.cv_backend_enc_dec_backend_common_tra_enc' v0 = (cv_if (cv_ispair v0) (cv_if (cv_lt (cv.Num 0) (cv_fst v0)) (cv_if (cv_lt (cv.Num 1) (cv_fst v0)) (cv.Pair (cv.Num 2) (cv.Pair (backend_cv.cv_backend_enc_dec_backend_common_tra_enc' (cv_fst (cv_snd v0))) (cv.Pair (backend_cv.cv_backend_enc_dec_backend_common_tra_enc' (cv_snd (cv_snd v0))) (cv.Num 0)))) (cv.Pair (cv.Num 1) (cv.Pair (backend_cv.cv_backend_enc_dec_backend_common_tra_enc' (cv_fst (cv_snd v0))) (cv.Pair (backend_cv.cv_num_tree_enc_dec_num_enc' (cv_snd (cv_snd v0))) (cv.Num 0))))) (cv.Pair (cv.Num 0) (cv.Pair (backend_cv.cv_num_tree_enc_dec_num_enc' (cv_fst (cv_snd v0))) (cv.Pair (backend_cv.cv_num_tree_enc_dec_num_enc' (cv_fst (cv_snd (cv_snd v0)))) (cv.Pair (backend_cv.cv_num_tree_enc_dec_num_enc' (cv_fst (cv_snd (cv_snd (cv_snd v0))))) (cv.Pair (backend_cv.cv_num_tree_enc_dec_num_enc' (cv_snd (cv_snd (cv_snd (cv_snd v0))))) (cv.Num 0))))))) (cv.Pair (cv.Num 3) (cv.Num 0))) := by cv_eq

/- backend_cv$cv_closLang_exp_enc_aux_list -/
theorem eq1_18 (v0 : cv) : backend_cv.cv_closLang_exp_enc_aux_list v0 = (cv_if (cv_ispair v0) (cv.Pair (backend_cv.cv_closLang_exp_enc_aux (cv_fst v0)) (backend_cv.cv_closLang_exp_enc_aux_list (cv_snd v0))) (cv.Num 0)) := by cv_eq

/- backend_cv$cv_MAP_mlstring_enc' -/
theorem eq1_19 (v0 : cv) : backend_cv.cv_MAP_mlstring_enc' v0 = (cv_if (cv_ispair v0) (cv.Pair (backend_cv.cv_backend_enc_dec_mlstring_enc' (cv_fst v0)) (backend_cv.cv_MAP_mlstring_enc' (cv_snd v0))) (cv.Num 0)) := by cv_eq

/- backend_cv$cv_option_enc'_list_enc'_num_enc' -/
theorem eq1_20 (v0 : cv) : backend_cv.cv_option_enc'_list_enc'_num_enc' v0 = (cv_if (cv_ispair v0) (cv.Pair (cv.Num 1) (cv.Pair (backend_cv.cv_list_enc'_num_enc' (cv_snd v0)) (cv.Num 0))) (cv.Pair (cv.Num 0) (cv.Num 0))) := by cv_eq

/- backend_cv$cv_closLang_exp_enc_aux_list1 -/
theorem eq1_21 (v0 : cv) : backend_cv.cv_closLang_exp_enc_aux_list1 v0 = (cv_if (cv_ispair v0) (cv_if (cv_ispair (cv_fst v0)) (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (backend_cv.cv_num_tree_enc_dec_num_enc' (cv_fst (cv_fst v0))) (cv.Pair (backend_cv.cv_closLang_exp_enc_aux (cv_snd (cv_fst v0))) (cv.Num 0)))) (backend_cv.cv_closLang_exp_enc_aux_list1 (cv_snd v0))) (cv.Num 0)) (cv.Num 0)) := by cv_eq

/- backend_cv$cv_closLang_exp_enc_aux -/
theorem eq1_22 (v0 : cv) : backend_cv.cv_closLang_exp_enc_aux v0 = (cv_if (cv_lt (cv.Num 4) (cv_fst v0)) (cv_if (cv_lt (cv.Num 7) (cv_fst v0)) (cv_if (cv_lt (cv.Num 8) (cv_fst v0)) (cv_if (cv_lt (cv.Num 9) (cv_fst v0)) (cv.Pair (cv.Num 10) (cv.Pair (backend_cv.cv_backend_enc_dec_backend_common_tra_enc' (cv_fst (cv_snd v0))) (cv.Pair (backend_cv.cv_backend_enc_dec_closLang_op_enc' (cv_fst (cv_snd (cv_snd v0)))) (cv.Pair (cv.Pair (cv.Num 0) (backend_cv.cv_closLang_exp_enc_aux_list (cv_snd (cv_snd (cv_snd v0))))) (cv.Num 0))))) (cv.Pair (cv.Num 9) (cv.Pair (cv.Pair (cv.Num 0) (backend_cv.cv_MAP_mlstring_enc' (cv_fst (cv_snd v0)))) (cv.Pair (backend_cv.cv_option_enc'_num_enc' (cv_fst (cv_snd (cv_snd v0)))) (cv.Pair (backend_cv.cv_option_enc'_list_enc'_num_enc' (cv_fst (cv_snd (cv_snd (cv_snd v0))))) (cv.Pair (cv.Pair (cv.Num 0) (backend_cv.cv_closLang_exp_enc_aux_list1 (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd v0))))))) (cv.Pair (backend_cv.cv_closLang_exp_enc_aux (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd v0)))))) (cv.Num 0)))))))) (cv.Pair (cv.Num 8) (cv.Pair (backend_cv.cv_backend_enc_dec_mlstring_enc' (cv_fst (cv_snd v0))) (cv.Pair (backend_cv.cv_option_enc'_num_enc' (cv_fst (cv_snd (cv_snd v0)))) (cv.Pair (backend_cv.cv_option_enc'_list_enc'_num_enc' (cv_fst (cv_snd (cv_snd (cv_snd v0))))) (cv.Pair (backend_cv.cv_num_tree_enc_dec_num_enc' (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd v0)))))) (cv.Pair (backend_cv.cv_closLang_exp_enc_aux (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd v0)))))) (cv.Num 0)))))))) (cv_if (cv_lt (cv.Num 5) (cv_fst v0)) (cv_if (cv_lt (cv.Num 6) (cv_fst v0)) (cv.Pair (cv.Num 7) (cv.Pair (backend_cv.cv_backend_enc_dec_backend_common_tra_enc' (cv_fst (cv_snd v0))) (cv.Pair (backend_cv.cv_option_enc'_num_enc' (cv_fst (cv_snd (cv_snd v0)))) (cv.Pair (backend_cv.cv_closLang_exp_enc_aux (cv_fst (cv_snd (cv_snd (cv_snd v0))))) (cv.Pair (cv.Pair (cv.Num 0) (backend_cv.cv_closLang_exp_enc_aux_list (cv_snd (cv_snd (cv_snd (cv_snd v0)))))) (cv.Num 0)))))) (cv.Pair (cv.Num 6) (cv.Pair (backend_cv.cv_backend_enc_dec_backend_common_tra_enc' (cv_fst (cv_snd v0))) (cv.Pair (backend_cv.cv_num_tree_enc_dec_num_enc' (cv_fst (cv_snd (cv_snd v0)))) (cv.Pair (backend_cv.cv_num_tree_enc_dec_num_enc' (cv_fst (cv_snd (cv_snd (cv_snd v0))))) (cv.Pair (cv.Pair (cv.Num 0) (backend_cv.cv_closLang_exp_enc_aux_list (cv_snd (cv_snd (cv_snd (cv_snd v0)))))) (cv.Num 0))))))) (cv.Pair (cv.Num 5) (cv.Pair (backend_cv.cv_backend_enc_dec_backend_common_tra_enc' (cv_fst (cv_snd v0))) (cv.Pair (backend_cv.cv_closLang_exp_enc_aux (cv_snd (cv_snd v0))) (cv.Num 0)))))) (cv_if (cv_lt (cv.Num 1) (cv_fst v0)) (cv_if (cv_lt (cv.Num 2) (cv_fst v0)) (cv_if (cv_lt (cv.Num 3) (cv_fst v0)) (cv.Pair (cv.Num 4) (cv.Pair (backend_cv.cv_backend_enc_dec_backend_common_tra_enc' (cv_fst (cv_snd v0))) (cv.Pair (backend_cv.cv_closLang_exp_enc_aux (cv_fst (cv_snd (cv_snd v0)))) (cv.Pair (backend_cv.cv_closLang_exp_enc_aux (cv_snd (cv_snd (cv_snd v0)))) (cv.Num 0))))) (cv.Pair (cv.Num 3) (cv.Pair (backend_cv.cv_backend_enc_dec_backend_common_tra_enc' (cv_fst (cv_snd v0))) (cv.Pair (backend_cv.cv_closLang_exp_enc_aux (cv_snd (cv_snd v0))) (cv.Num 0))))) (cv.Pair (cv.Num 2) (cv.Pair (backend_cv.cv_backend_enc_dec_backend_common_tra_enc' (cv_fst (cv_snd v0))) (cv.Pair (cv.Pair (cv.Num 0) (backend_cv.cv_closLang_exp_enc_aux_list (cv_fst (cv_snd (cv_snd v0))))) (cv.Pair (backend_cv.cv_closLang_exp_enc_aux (cv_snd (cv_snd (cv_snd v0)))) (cv.Num 0)))))) (cv_if (cv_lt (cv.Num 0) (cv_fst v0)) (cv.Pair (cv.Num 1) (cv.Pair (backend_cv.cv_backend_enc_dec_backend_common_tra_enc' (cv_fst (cv_snd v0))) (cv.Pair (backend_cv.cv_closLang_exp_enc_aux (cv_fst (cv_snd (cv_snd v0)))) (cv.Pair (backend_cv.cv_closLang_exp_enc_aux (cv_fst (cv_snd (cv_snd (cv_snd v0))))) (cv.Pair (backend_cv.cv_closLang_exp_enc_aux (cv_snd (cv_snd (cv_snd (cv_snd v0))))) (cv.Num 0)))))) (cv_if (cv_ispair v0) (cv.Pair (cv.Num 0) (cv.Pair (backend_cv.cv_backend_enc_dec_backend_common_tra_enc' (cv_fst (cv_snd v0))) (cv.Pair (backend_cv.cv_num_tree_enc_dec_num_enc' (cv_snd (cv_snd v0))) (cv.Num 0)))) (cv.Num 0))))) := by cv_eq

/- backend_cv$cv_backend_enc_dec_closLang_exp_enc -/
theorem eq1_23 (v0 : cv) : backend_cv.cv_backend_enc_dec_closLang_exp_enc v0 = (backend_cv.cv_num_tree_enc_dec_num_tree_enc (backend_cv.cv_closLang_exp_enc_aux v0)) := by cv_eq

/- backend_cv$cv_prod_enc_num_enc_closLang_exp_ -/
theorem eq1_24 (v0 : cv) : backend_cv.cv_prod_enc_num_enc_closLang_exp_ v0 = (cv_if (cv_ispair v0) (cv.Pair (cv.Num 1) (cv.Pair (backend_cv.cv_num_list_enc_dec_num_enc (cv_fst v0)) (backend_cv.cv_backend_enc_dec_closLang_exp_enc (cv_snd v0)))) (cv.Num 0)) := by cv_eq

/- backend_cv$cv_prod_enc_num_enc_prod_enc_num__3 -/
theorem eq1_25 (v0 : cv) : backend_cv.cv_prod_enc_num_enc_prod_enc_num__3 v0 = (cv_if (cv_ispair v0) (cv.Pair (cv.Num 1) (cv.Pair (backend_cv.cv_num_list_enc_dec_num_enc (cv_fst v0)) (backend_cv.cv_prod_enc_num_enc_closLang_exp_ (cv_snd v0)))) (cv.Num 0)) := by cv_eq

/- backend_cv$cv_FOLDR_lam_lam_Append_prod_enc__9 -/
theorem eq1_26 (v0 v1 : cv) : backend_cv.cv_FOLDR_lam_lam_Append_prod_enc__9 v0 v1 = (cv_if (cv_ispair v0) (cv.Pair (cv.Num 1) (cv.Pair (backend_cv.cv_prod_enc_num_enc_prod_enc_num__3 (cv_fst v0)) (backend_cv.cv_FOLDR_lam_lam_Append_prod_enc__9 (cv_snd v0) v1))) v1) := by cv_eq

/- backend_cv$cv_list_enc_prod_enc_num_enc_prod_3 -/
theorem eq1_27 (v0 : cv) : backend_cv.cv_list_enc_prod_enc_num_enc_prod_3 v0 = (cv.Pair (cv.Num 1) (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (HOL.cv_LENGTH v0) (cv.Num 0))) (backend_cv.cv_FOLDR_lam_lam_Append_prod_enc__9 v0 (cv.Pair (cv.Num 0) (cv.Num 0))))) := by cv_eq

/- backend_cv$cv_prod_enc_o_sum_enc_list_enc_pr -/
theorem eq1_28 (v0 : cv) : backend_cv.cv_prod_enc_o_sum_enc_list_enc_pr v0 = (cv_if (cv_ispair v0) (cv.Pair (cv.Num 1) (cv.Pair (backend_cv.cv_sum_enc_list_enc_prod_enc_num__7 (cv_if (backend_cv.cv_sptree_wf (cv_fst v0)) (cv.Pair (cv.Num 0) (cv_std.cv_toAList (cv_fst v0))) (cv.Pair (cv.Num 1) (cv_fst v0)))) (backend_cv.cv_list_enc_prod_enc_num_enc_prod_3 (cv_snd v0)))) (cv.Num 0)) := by cv_eq

/- backend_cv$cv_clos_to_bvl_recordtype.config.seldef.call_state -/
theorem eq1_29 (v0 : cv) : backend_cv.cv_clos_to_bvl_recordtype.config.seldef.call_state v0 = (cv_if (cv_ispair v0) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd v0)))))) (cv.Num 0)) := by cv_eq

/- backend_cv$cv_backend_enc_dec_clos_to_bvl_config_enc -/
theorem eq1_30 (v0 : cv) : backend_cv.cv_backend_enc_dec_clos_to_bvl_config_enc v0 = (cv.Pair (cv.Num 1) (cv.Pair (backend_cv.cv_num_list_enc_dec_num_enc (to_data_cv.cv_clos_to_bvl_recordtype.config.seldef.next_loc v0)) (cv.Pair (cv.Num 1) (cv.Pair (backend_cv.cv_num_list_enc_dec_num_enc (to_data_cv.cv_clos_to_bvl_recordtype.config.seldef.start v0)) (cv.Pair (cv.Num 1) (cv.Pair (backend_cv.cv_num_list_enc_dec_bool_enc (to_data_cv.cv_clos_to_bvl_recordtype.config.seldef.do_mti v0)) (cv.Pair (cv.Num 1) (cv.Pair (backend_cv.cv_option_enc_clos_known_config_e (to_data_cv.cv_clos_to_bvl_recordtype.config.seldef.known_conf v0)) (cv.Pair (cv.Num 1) (cv.Pair (backend_cv.cv_num_list_enc_dec_bool_enc (to_data_cv.cv_clos_to_bvl_recordtype.config.seldef.do_call v0)) (cv.Pair (cv.Num 1) (cv.Pair (backend_cv.cv_prod_enc_o_sum_enc_list_enc_pr (backend_cv.cv_clos_to_bvl_recordtype.config.seldef.call_state v0)) (backend_cv.cv_num_list_enc_dec_num_enc (to_data_cv.cv_clos_to_bvl_recordtype.config.seldef.max_app v0)))))))))))))) := by cv_eq

/- backend_cv$cv_bvl_to_bvi_recordtype.config.seldef.next_name1 -/
theorem eq1_31 (v0 : cv) : backend_cv.cv_bvl_to_bvi_recordtype.config.seldef.next_name1 v0 = (cv_if (cv_ispair v0) (cv_fst (cv_snd (cv_snd (cv_snd v0)))) (cv.Num 0)) := by cv_eq

/- backend_cv$cv_bvl_to_bvi_recordtype.config.seldef.next_name2 -/
theorem eq1_32 (v0 : cv) : backend_cv.cv_bvl_to_bvi_recordtype.config.seldef.next_name2 v0 = (cv_if (cv_ispair v0) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd v0))))) (cv.Num 0)) := by cv_eq

/- backend_cv$cv_bvl_to_bvi_recordtype.config.seldef.next_name3 -/
theorem eq1_33 (v0 : cv) : backend_cv.cv_bvl_to_bvi_recordtype.config.seldef.next_name3 v0 = (cv_if (cv_ispair v0) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd v0)))))) (cv.Num 0)) := by cv_eq

/- backend_cv$cv_spt_enc'_prod_enc_num_enc_bvl_ -/
theorem eq1_34 (v0 : cv) : backend_cv.cv_spt_enc'_prod_enc_num_enc_bvl_ v0 = (cv_if (cv_ispair v0) (cv_if (cv_lt (cv.Num 1) (cv_fst v0)) (cv_if (cv_lt (cv.Num 2) (cv_fst v0)) (cv.Pair (cv.Num 1) (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 3) (cv.Num 0))) (cv.Pair (cv.Num 1) (cv.Pair (backend_cv.cv_spt_enc'_prod_enc_num_enc_bvl_ (cv_fst (cv_snd v0))) (cv.Pair (cv.Num 1) (cv.Pair (backend_cv.cv_prod_enc_num_enc_bvl_exp_enc (cv_fst (cv_snd (cv_snd v0)))) (backend_cv.cv_spt_enc'_prod_enc_num_enc_bvl_ (cv_snd (cv_snd (cv_snd v0)))))))))) (cv.Pair (cv.Num 1) (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 2) (cv.Num 0))) (cv.Pair (cv.Num 1) (cv.Pair (backend_cv.cv_spt_enc'_prod_enc_num_enc_bvl_ (cv_fst (cv_snd v0))) (backend_cv.cv_spt_enc'_prod_enc_num_enc_bvl_ (cv_snd (cv_snd v0)))))))) (cv.Pair (cv.Num 1) (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 1) (cv.Num 0))) (backend_cv.cv_prod_enc_num_enc_bvl_exp_enc (cv_snd v0))))) (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv.Num 0)))) := by cv_eq

/- backend_cv$cv_prod_enc_num_enc_spt_enc'_prod_2 -/
theorem eq1_35 (v0 : cv) : backend_cv.cv_prod_enc_num_enc_spt_enc'_prod_2 v0 = (cv_if (cv_ispair v0) (cv.Pair (cv.Num 1) (cv.Pair (backend_cv.cv_num_list_enc_dec_num_enc (cv_fst v0)) (backend_cv.cv_spt_enc'_prod_enc_num_enc_bvl_ (cv_snd v0)))) (cv.Num 0)) := by cv_eq

/- backend_cv$cv_spt_enc''_prod_enc_num_enc_bvl -/
theorem eq1_36 (v0 : cv) : backend_cv.cv_spt_enc''_prod_enc_num_enc_bvl v0 = (backend_cv.cv_prod_enc_num_enc_spt_enc'_prod_2 (cv.Pair (backend_cv.cv_num_list_enc_dec_spt_depth v0) v0)) := by cv_eq

/- backend_cv$cv_bvl_exp_enc_aux_list -/
theorem eq1_37 (v0 : cv) : backend_cv.cv_bvl_exp_enc_aux_list v0 = (cv_if (cv_ispair v0) (cv.Pair (backend_cv.cv_bvl_exp_enc_aux (cv_fst v0)) (backend_cv.cv_bvl_exp_enc_aux_list (cv_snd v0))) (cv.Num 0)) := by cv_eq

/- backend_cv$cv_option_enc'_num_enc' -/
theorem eq1_38 (v0 : cv) : backend_cv.cv_option_enc'_num_enc' v0 = (cv_if (cv_ispair v0) (cv.Pair (cv.Num 1) (cv.Pair (backend_cv.cv_num_tree_enc_dec_num_enc' (cv_snd v0)) (cv.Num 0))) (cv.Pair (cv.Num 0) (cv.Num 0))) := by cv_eq

/- backend_cv$cv_bvl_exp_enc_aux -/
theorem eq1_39 (v0 : cv) : backend_cv.cv_bvl_exp_enc_aux v0 = (cv_if (cv_lt (cv.Num 3) (cv_fst v0)) (cv_if (cv_lt (cv.Num 5) (cv_fst v0)) (cv_if (cv_lt (cv.Num 6) (cv_fst v0)) (cv_if (cv_lt (cv.Num 7) (cv_fst v0)) (cv.Pair (cv.Num 8) (cv.Pair (backend_cv.cv_backend_enc_dec_closLang_op_enc' (cv_fst (cv_snd v0))) (cv.Pair (cv.Pair (cv.Num 0) (backend_cv.cv_bvl_exp_enc_aux_list (cv_snd (cv_snd v0)))) (cv.Num 0)))) (cv.Pair (cv.Num 7) (cv.Pair (backend_cv.cv_num_tree_enc_dec_num_enc' (cv_fst (cv_snd v0))) (cv.Pair (backend_cv.cv_num_tree_enc_dec_num_enc' (cv_snd (cv_snd v0))) (cv.Num 0))))) (cv.Pair (cv.Num 6) (cv.Pair (backend_cv.cv_num_tree_enc_dec_num_enc' (cv_fst (cv_snd v0))) (cv.Pair (backend_cv.cv_option_enc'_num_enc' (cv_fst (cv_snd (cv_snd v0)))) (cv.Pair (cv.Pair (cv.Num 0) (backend_cv.cv_bvl_exp_enc_aux_list (cv_snd (cv_snd (cv_snd v0))))) (cv.Num 0)))))) (cv_if (cv_lt (cv.Num 4) (cv_fst v0)) (cv.Pair (cv.Num 5) (cv.Pair (backend_cv.cv_bvl_exp_enc_aux (cv_snd v0)) (cv.Num 0))) (cv.Pair (cv.Num 4) (cv.Pair (backend_cv.cv_bvl_exp_enc_aux (cv_fst (cv_snd v0))) (cv.Pair (backend_cv.cv_bvl_exp_enc_aux (cv_snd (cv_snd v0))) (cv.Num 0)))))) (cv_if (cv_lt (cv.Num 1) (cv_fst v0)) (cv_if (cv_lt (cv.Num 2) (cv_fst v0)) (cv.Pair (cv.Num 3) (cv.Pair (backend_cv.cv_bvl_exp_enc_aux (cv_snd v0)) (cv.Num 0))) (cv.Pair (cv.Num 2) (cv.Pair (cv.Pair (cv.Num 0) (backend_cv.cv_bvl_exp_enc_aux_list (cv_fst (cv_snd v0)))) (cv.Pair (backend_cv.cv_bvl_exp_enc_aux (cv_snd (cv_snd v0))) (cv.Num 0))))) (cv_if (cv_lt (cv.Num 0) (cv_fst v0)) (cv.Pair (cv.Num 1) (cv.Pair (backend_cv.cv_bvl_exp_enc_aux (cv_fst (cv_snd v0))) (cv.Pair (backend_cv.cv_bvl_exp_enc_aux (cv_fst (cv_snd (cv_snd v0)))) (cv.Pair (backend_cv.cv_bvl_exp_enc_aux (cv_snd (cv_snd (cv_snd v0)))) (cv.Num 0))))) (cv_if (cv_ispair v0) (cv.Pair (cv.Num 0) (cv.Pair (backend_cv.cv_num_tree_enc_dec_num_enc' (cv_snd v0)) (cv.Num 0))) (cv.Num 0))))) := by cv_eq

/- backend_cv$cv_backend_enc_dec_bvl_exp_enc -/
theorem eq1_40 (v0 : cv) : backend_cv.cv_backend_enc_dec_bvl_exp_enc v0 = (backend_cv.cv_num_tree_enc_dec_num_tree_enc (backend_cv.cv_bvl_exp_enc_aux v0)) := by cv_eq

/- backend_cv$cv_prod_enc_num_enc_bvl_exp_enc -/
theorem eq1_41 (v0 : cv) : backend_cv.cv_prod_enc_num_enc_bvl_exp_enc v0 = (cv_if (cv_ispair v0) (cv.Pair (cv.Num 1) (cv.Pair (backend_cv.cv_num_list_enc_dec_num_enc (cv_fst v0)) (backend_cv.cv_backend_enc_dec_bvl_exp_enc (cv_snd v0)))) (cv.Num 0)) := by cv_eq

/- backend_cv$cv_prod_enc_num_enc_prod_enc_num__2 -/
theorem eq1_42 (v0 : cv) : backend_cv.cv_prod_enc_num_enc_prod_enc_num__2 v0 = (cv_if (cv_ispair v0) (cv.Pair (cv.Num 1) (cv.Pair (backend_cv.cv_num_list_enc_dec_num_enc (cv_fst v0)) (backend_cv.cv_prod_enc_num_enc_bvl_exp_enc (cv_snd v0)))) (cv.Num 0)) := by cv_eq

/- backend_cv$cv_FOLDR_lam_lam_Append_prod_enc__8 -/
theorem eq1_43 (v0 v1 : cv) : backend_cv.cv_FOLDR_lam_lam_Append_prod_enc__8 v0 v1 = (cv_if (cv_ispair v0) (cv.Pair (cv.Num 1) (cv.Pair (backend_cv.cv_prod_enc_num_enc_prod_enc_num__2 (cv_fst v0)) (backend_cv.cv_FOLDR_lam_lam_Append_prod_enc__8 (cv_snd v0) v1))) v1) := by cv_eq

/- backend_cv$cv_list_enc_prod_enc_num_enc_prod_2 -/
theorem eq1_44 (v0 : cv) : backend_cv.cv_list_enc_prod_enc_num_enc_prod_2 v0 = (cv.Pair (cv.Num 1) (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (HOL.cv_LENGTH v0) (cv.Num 0))) (backend_cv.cv_FOLDR_lam_lam_Append_prod_enc__8 v0 (cv.Pair (cv.Num 0) (cv.Num 0))))) := by cv_eq

/- backend_cv$cv_sum_enc_list_enc_prod_enc_num__6 -/
theorem eq1_45 (v0 : cv) : backend_cv.cv_sum_enc_list_enc_prod_enc_num__6 v0 = (cv_if (cv_lt (cv.Num 0) (cv_fst v0)) (cv.Pair (cv.Num 1) (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 1) (cv.Num 0))) (backend_cv.cv_spt_enc''_prod_enc_num_enc_bvl (cv_snd v0)))) (cv_if (cv_ispair v0) (cv.Pair (cv.Num 1) (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv.Num 0))) (backend_cv.cv_list_enc_prod_enc_num_enc_prod_2 (cv_snd v0)))) (cv.Num 0))) := by cv_eq

/- backend_cv$cv_bvl_to_bvi_recordtype.config.seldef.inlines -/
theorem eq1_46 (v0 : cv) : backend_cv.cv_bvl_to_bvi_recordtype.config.seldef.inlines v0 = (cv_if (cv_ispair v0) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd v0))))))))) (cv.Num 0)) := by cv_eq

/- backend_cv$cv_spt_enc'_prod_enc_num_enc_bvi_ -/
theorem eq1_47 (v0 : cv) : backend_cv.cv_spt_enc'_prod_enc_num_enc_bvi_ v0 = (cv_if (cv_ispair v0) (cv_if (cv_lt (cv.Num 1) (cv_fst v0)) (cv_if (cv_lt (cv.Num 2) (cv_fst v0)) (cv.Pair (cv.Num 1) (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 3) (cv.Num 0))) (cv.Pair (cv.Num 1) (cv.Pair (backend_cv.cv_spt_enc'_prod_enc_num_enc_bvi_ (cv_fst (cv_snd v0))) (cv.Pair (cv.Num 1) (cv.Pair (backend_cv.cv_prod_enc_num_enc_bvi_exp_enc (cv_fst (cv_snd (cv_snd v0)))) (backend_cv.cv_spt_enc'_prod_enc_num_enc_bvi_ (cv_snd (cv_snd (cv_snd v0)))))))))) (cv.Pair (cv.Num 1) (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 2) (cv.Num 0))) (cv.Pair (cv.Num 1) (cv.Pair (backend_cv.cv_spt_enc'_prod_enc_num_enc_bvi_ (cv_fst (cv_snd v0))) (backend_cv.cv_spt_enc'_prod_enc_num_enc_bvi_ (cv_snd (cv_snd v0)))))))) (cv.Pair (cv.Num 1) (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 1) (cv.Num 0))) (backend_cv.cv_prod_enc_num_enc_bvi_exp_enc (cv_snd v0))))) (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv.Num 0)))) := by cv_eq

/- backend_cv$cv_prod_enc_num_enc_spt_enc'_prod -/
theorem eq1_48 (v0 : cv) : backend_cv.cv_prod_enc_num_enc_spt_enc'_prod v0 = (cv_if (cv_ispair v0) (cv.Pair (cv.Num 1) (cv.Pair (backend_cv.cv_num_list_enc_dec_num_enc (cv_fst v0)) (backend_cv.cv_spt_enc'_prod_enc_num_enc_bvi_ (cv_snd v0)))) (cv.Num 0)) := by cv_eq

/- backend_cv$cv_spt_enc''_prod_enc_num_enc_bvi -/
theorem eq1_49 (v0 : cv) : backend_cv.cv_spt_enc''_prod_enc_num_enc_bvi v0 = (backend_cv.cv_prod_enc_num_enc_spt_enc'_prod (cv.Pair (backend_cv.cv_num_list_enc_dec_spt_depth v0) v0)) := by cv_eq

/- backend_cv$cv_bvi_exp_enc_aux_list -/
theorem eq1_50 (v0 : cv) : backend_cv.cv_bvi_exp_enc_aux_list v0 = (cv_if (cv_ispair v0) (cv.Pair (backend_cv.cv_bvi_exp_enc_aux (cv_fst v0)) (backend_cv.cv_bvi_exp_enc_aux_list (cv_snd v0))) (cv.Num 0)) := by cv_eq

/- backend_cv$cv_backend_enc_dec_ast_thunk_mode_enc' -/
theorem eq1_51 (v0 : cv) : backend_cv.cv_backend_enc_dec_ast_thunk_mode_enc' v0 = (cv_if (cv_lt (cv.Num 0) v0) (cv.Pair (cv.Num 1) (cv.Num 0)) (cv.Pair (cv.Num 0) (cv.Num 0))) := by cv_eq

/- backend_cv$cv_backend_enc_dec_ast_thunk_op_enc' -/
theorem eq1_52 (v0 : cv) : backend_cv.cv_backend_enc_dec_ast_thunk_op_enc' v0 = (cv_if (cv_ispair v0) (cv_if (cv_lt (cv.Num 0) (cv_fst v0)) (cv.Pair (cv.Num 1) (cv.Pair (backend_cv.cv_backend_enc_dec_ast_thunk_mode_enc' (cv_snd v0)) (cv.Num 0))) (cv.Pair (cv.Num 0) (cv.Pair (backend_cv.cv_backend_enc_dec_ast_thunk_mode_enc' (cv_snd v0)) (cv.Num 0)))) (cv.Pair (cv.Num 2) (cv.Num 0))) := by cv_eq

/- backend_cv$cv_backend_enc_dec_closLang_mem_op_enc' -/
theorem eq1_53 (v0 : cv) : backend_cv.cv_backend_enc_dec_closLang_mem_op_enc' v0 = (cv_if (cv_ispair v0) (cv_if (cv_lt (cv.Num 13) (cv_fst v0)) (cv_if (cv_lt (cv.Num 19) (cv_fst v0)) (cv_if (cv_lt (cv.Num 23) (cv_fst v0)) (cv.Pair (cv.Num 24) (cv.Pair (backend_cv.cv_num_tree_enc_dec_num_enc' (cv_fst (cv_snd v0))) (cv.Pair (backend_cv.cv_num_tree_enc_dec_num_enc' (cv_snd (cv_snd v0))) (cv.Num 0)))) (cv.Pair (cv.Num 23) (cv.Pair (backend_cv.cv_num_tree_enc_dec_bool_enc' (cv_snd v0)) (cv.Num 0)))) (cv_if (cv_lt (cv.Num 14) (cv_fst v0)) (cv.Pair (cv.Num 19) (cv.Pair (backend_cv.cv_num_tree_enc_dec_bool_enc' (cv_fst (cv_snd v0))) (cv.Pair (backend_cv.cv_backend_enc_dec_ast_opb_enc' (cv_snd (cv_snd v0))) (cv.Num 0)))) (cv.Pair (cv.Num 14) (cv.Pair (backend_cv.cv_num_tree_enc_dec_bool_enc' (cv_snd v0)) (cv.Num 0))))) (cv_if (cv_lt (cv.Num 5) (cv_fst v0)) (cv_if (cv_lt (cv.Num 7) (cv_fst v0)) (cv.Pair (cv.Num 13) (cv.Pair (backend_cv.cv_num_tree_enc_dec_bool_enc' (cv_snd v0)) (cv.Num 0))) (cv.Pair (cv.Num 7) (cv.Pair (backend_cv.cv_num_tree_enc_dec_bool_enc' (cv_snd v0)) (cv.Num 0)))) (cv.Pair (cv.Num 5) (cv.Pair (backend_cv.cv_num_tree_enc_dec_bool_enc' (cv_snd v0)) (cv.Num 0))))) (cv_if (cv_lt (cv.Num 11) v0) (cv_if (cv_lt (cv.Num 18) v0) (cv_if (cv_lt (cv.Num 22) v0) (cv_if (cv_lt (cv.Num 25) v0) (cv_if (cv_lt (cv.Num 26) v0) (cv.Pair (cv.Num 27) (cv.Num 0)) (cv.Pair (cv.Num 26) (cv.Num 0))) (cv.Pair (cv.Num 25) (cv.Num 0))) (cv_if (cv_lt (cv.Num 20) v0) (cv_if (cv_lt (cv.Num 21) v0) (cv.Pair (cv.Num 22) (cv.Num 0)) (cv.Pair (cv.Num 21) (cv.Num 0))) (cv.Pair (cv.Num 20) (cv.Num 0)))) (cv_if (cv_lt (cv.Num 15) v0) (cv_if (cv_lt (cv.Num 16) v0) (cv_if (cv_lt (cv.Num 17) v0) (cv.Pair (cv.Num 18) (cv.Num 0)) (cv.Pair (cv.Num 17) (cv.Num 0))) (cv.Pair (cv.Num 16) (cv.Num 0))) (cv_if (cv_lt (cv.Num 12) v0) (cv.Pair (cv.Num 15) (cv.Num 0)) (cv.Pair (cv.Num 12) (cv.Num 0))))) (cv_if (cv_lt (cv.Num 4) v0) (cv_if (cv_lt (cv.Num 8) v0) (cv_if (cv_lt (cv.Num 9) v0) (cv_if (cv_lt (cv.Num 10) v0) (cv.Pair (cv.Num 11) (cv.Num 0)) (cv.Pair (cv.Num 10) (cv.Num 0))) (cv.Pair (cv.Num 9) (cv.Num 0))) (cv_if (cv_lt (cv.Num 6) v0) (cv.Pair (cv.Num 8) (cv.Num 0)) (cv.Pair (cv.Num 6) (cv.Num 0)))) (cv_if (cv_lt (cv.Num 1) v0) (cv_if (cv_lt (cv.Num 2) v0) (cv_if (cv_lt (cv.Num 3) v0) (cv.Pair (cv.Num 4) (cv.Num 0)) (cv.Pair (cv.Num 3) (cv.Num 0))) (cv.Pair (cv.Num 2) (cv.Num 0))) (cv_if (cv_lt (cv.Num 0) v0) (cv.Pair (cv.Num 1) (cv.Num 0)) (cv.Pair (cv.Num 0) (cv.Num 0))))))) := by cv_eq

/- backend_cv$cv_backend_enc_dec_closLang_glob_op_enc' -/
theorem eq1_54 (v0 : cv) : backend_cv.cv_backend_enc_dec_closLang_glob_op_enc' v0 = (cv_if (cv_ispair v0) (cv_if (cv_lt (cv.Num 0) (cv_fst v0)) (cv.Pair (cv.Num 1) (cv.Pair (backend_cv.cv_num_tree_enc_dec_num_enc' (cv_snd v0)) (cv.Num 0))) (cv.Pair (cv.Num 0) (cv.Pair (backend_cv.cv_num_tree_enc_dec_num_enc' (cv_snd v0)) (cv.Num 0)))) (cv_if (cv_lt (cv.Num 2) v0) (cv_if (cv_lt (cv.Num 3) v0) (cv.Pair (cv.Num 4) (cv.Num 0)) (cv.Pair (cv.Num 3) (cv.Num 0))) (cv.Pair (cv.Num 2) (cv.Num 0)))) := by cv_eq

/- backend_cv$cv_MAP_closLang_const_part_enc' -/
theorem eq1_55 (v0 : cv) : backend_cv.cv_MAP_closLang_const_part_enc' v0 = (cv_if (cv_ispair v0) (cv.Pair (backend_cv.cv_backend_enc_dec_closLang_const_part_enc' (cv_fst v0)) (backend_cv.cv_MAP_closLang_const_part_enc' (cv_snd v0))) (cv.Num 0)) := by cv_eq

/- backend_cv$cv_list_enc'_closLang_const_part_ -/
theorem eq1_56 (v0 : cv) : backend_cv.cv_list_enc'_closLang_const_part_ v0 = (cv.Pair (cv.Num 0) (backend_cv.cv_MAP_closLang_const_part_enc' v0)) := by cv_eq

/- backend_cv$cv_backend_enc_dec_closLang_const_part_enc' -/
theorem eq1_57 (v0 : cv) : backend_cv.cv_backend_enc_dec_closLang_const_part_enc' v0 = (cv_if (cv_lt (cv.Num 1) (cv_fst v0)) (cv_if (cv_lt (cv.Num 2) (cv_fst v0)) (cv.Pair (cv.Num 3) (cv.Pair (backend_cv.cv_num_tree_enc_dec_word64_enc' (cv_snd v0)) (cv.Num 0))) (cv.Pair (cv.Num 2) (cv.Pair (backend_cv.cv_backend_enc_dec_mlstring_enc' (cv_snd v0)) (cv.Num 0)))) (cv_if (cv_lt (cv.Num 0) (cv_fst v0)) (cv.Pair (cv.Num 1) (cv.Pair (backend_cv.cv_num_tree_enc_dec_int_enc' (cv_snd v0)) (cv.Num 0))) (cv_if (cv_ispair v0) (cv.Pair (cv.Num 0) (cv.Pair (backend_cv.cv_num_tree_enc_dec_num_enc' (cv_fst (cv_snd v0))) (cv.Pair (backend_cv.cv_list_enc'_num_enc' (cv_snd (cv_snd v0))) (cv.Num 0)))) (cv.Num 0)))) := by cv_eq

/- backend_cv$cv_num_tree_enc_dec_word64_enc' -/
theorem eq1_58 (v0 : cv) : backend_cv.cv_num_tree_enc_dec_word64_enc' v0 = (cv.Pair v0 (cv.Num 0)) := by cv_eq

/- backend_cv$cv_const_enc_aux_list -/
theorem eq1_59 (v0 : cv) : backend_cv.cv_const_enc_aux_list v0 = (cv_if (cv_ispair v0) (cv.Pair (backend_cv.cv_const_enc_aux (cv_fst v0)) (backend_cv.cv_const_enc_aux_list (cv_snd v0))) (cv.Num 0)) := by cv_eq

/- backend_cv$cv_const_enc_aux -/
theorem eq1_60 (v0 : cv) : backend_cv.cv_const_enc_aux v0 = (cv_if (cv_lt (cv.Num 1) (cv_fst v0)) (cv_if (cv_lt (cv.Num 2) (cv_fst v0)) (cv.Pair (cv.Num 3) (cv.Pair (backend_cv.cv_num_tree_enc_dec_word64_enc' (cv_snd v0)) (cv.Num 0))) (cv.Pair (cv.Num 2) (cv.Pair (backend_cv.cv_backend_enc_dec_mlstring_enc' (cv_snd v0)) (cv.Num 0)))) (cv_if (cv_lt (cv.Num 0) (cv_fst v0)) (cv.Pair (cv.Num 1) (cv.Pair (backend_cv.cv_num_tree_enc_dec_int_enc' (cv_snd v0)) (cv.Num 0))) (cv_if (cv_ispair v0) (cv.Pair (cv.Num 0) (cv.Pair (backend_cv.cv_num_tree_enc_dec_num_enc' (cv_fst (cv_snd v0))) (cv.Pair (cv.Pair (cv.Num 0) (backend_cv.cv_const_enc_aux_list (cv_snd (cv_snd v0)))) (cv.Num 0)))) (cv.Num 0)))) := by cv_eq

/- backend_cv$cv_backend_enc_dec_closLang_block_op_enc' -/
theorem eq1_61 (v0 : cv) : backend_cv.cv_backend_enc_dec_closLang_block_op_enc' v0 = (cv_if (cv_ispair v0) (cv_if (cv_lt (cv.Num 4) (cv_fst v0)) (cv_if (cv_lt (cv.Num 10) (cv_fst v0)) (cv_if (cv_lt (cv.Num 12) (cv_fst v0)) (cv_if (cv_lt (cv.Num 16) (cv_fst v0)) (cv.Pair (cv.Num 17) (cv.Pair (backend_cv.cv_list_enc'_closLang_const_part_ (cv_snd v0)) (cv.Num 0))) (cv.Pair (cv.Num 16) (cv.Pair (backend_cv.cv_backend_enc_dec_closLang_const_part_enc' (cv_snd v0)) (cv.Num 0)))) (cv.Pair (cv.Num 12) (cv.Pair (backend_cv.cv_const_enc_aux (cv_snd v0)) (cv.Num 0)))) (cv_if (cv_lt (cv.Num 6) (cv_fst v0)) (cv_if (cv_lt (cv.Num 9) (cv_fst v0)) (cv.Pair (cv.Num 10) (cv.Pair (backend_cv.cv_num_tree_enc_dec_num_enc' (cv_snd v0)) (cv.Num 0))) (cv.Pair (cv.Num 9) (cv.Pair (backend_cv.cv_num_tree_enc_dec_num_enc' (cv_snd v0)) (cv.Num 0)))) (cv.Pair (cv.Num 6) (cv.Pair (backend_cv.cv_backend_enc_dec_ast_test_enc' (cv_snd v0)) (cv.Num 0))))) (cv_if (cv_lt (cv.Num 1) (cv_fst v0)) (cv_if (cv_lt (cv.Num 2) (cv_fst v0)) (cv_if (cv_lt (cv.Num 3) (cv_fst v0)) (cv.Pair (cv.Num 4) (cv.Pair (backend_cv.cv_num_tree_enc_dec_num_enc' (cv_snd v0)) (cv.Num 0))) (cv.Pair (cv.Num 3) (cv.Pair (backend_cv.cv_num_tree_enc_dec_num_enc' (cv_snd v0)) (cv.Num 0)))) (cv.Pair (cv.Num 2) (cv.Pair (backend_cv.cv_num_tree_enc_dec_num_enc' (cv_fst (cv_snd v0))) (cv.Pair (backend_cv.cv_num_tree_enc_dec_num_enc' (cv_snd (cv_snd v0))) (cv.Num 0))))) (cv_if (cv_lt (cv.Num 0) (cv_fst v0)) (cv.Pair (cv.Num 1) (cv.Pair (backend_cv.cv_num_tree_enc_dec_num_enc' (cv_snd v0)) (cv.Num 0))) (cv.Pair (cv.Num 0) (cv.Pair (backend_cv.cv_num_tree_enc_dec_num_enc' (cv_snd v0)) (cv.Num 0)))))) (cv_if (cv_lt (cv.Num 8) v0) (cv_if (cv_lt (cv.Num 13) v0) (cv_if (cv_lt (cv.Num 14) v0) (cv.Pair (cv.Num 15) (cv.Num 0)) (cv.Pair (cv.Num 14) (cv.Num 0))) (cv_if (cv_lt (cv.Num 11) v0) (cv.Pair (cv.Num 13) (cv.Num 0)) (cv.Pair (cv.Num 11) (cv.Num 0)))) (cv_if (cv_lt (cv.Num 5) v0) (cv_if (cv_lt (cv.Num 7) v0) (cv.Pair (cv.Num 8) (cv.Num 0)) (cv.Pair (cv.Num 7) (cv.Num 0))) (cv.Pair (cv.Num 5) (cv.Num 0))))) := by cv_eq

/- backend_cv$cv_backend_enc_dec_fpSem_fp_top_enc' -/
theorem eq1_62 (v0 : cv) : backend_cv.cv_backend_enc_dec_fpSem_fp_top_enc' v0 = (cv.Pair (cv.Num 0) (cv.Num 0)) := by cv_eq

/- backend_cv$cv_backend_enc_dec_fpSem_fp_bop_enc' -/
theorem eq1_63 (v0 : cv) : backend_cv.cv_backend_enc_dec_fpSem_fp_bop_enc' v0 = (cv_if (cv_lt (cv.Num 1) v0) (cv_if (cv_lt (cv.Num 2) v0) (cv.Pair (cv.Num 3) (cv.Num 0)) (cv.Pair (cv.Num 2) (cv.Num 0))) (cv_if (cv_lt (cv.Num 0) v0) (cv.Pair (cv.Num 1) (cv.Num 0)) (cv.Pair (cv.Num 0) (cv.Num 0)))) := by cv_eq

theorem ok1 : ∀ i a, F 1 i a = (code1.getD i (.num 0)).den F a
  | 0, a => eq1_0 (arg a 0)
  | 1, a => eq1_1 (arg a 0)
  | 2, a => eq1_2 (arg a 0)
  | 3, a => eq1_3 (arg a 0) (arg a 1)
  | 4, a => eq1_4 (arg a 0)
  | 5, a => eq1_5 (arg a 0)
  | 6, a => eq1_6 (arg a 0)
  | 7, a => eq1_7 (arg a 0)
  | 8, a => eq1_8 (arg a 0)
  | 9, a => eq1_9 (arg a 0)
  | 10, a => eq1_10 (arg a 0)
  | 11, a => eq1_11 (arg a 0)
  | 12, a => eq1_12 (arg a 0)
  | 13, a => eq1_13 (arg a 0)
  | 14, a => eq1_14 (arg a 0) (arg a 1)
  | 15, a => eq1_15 (arg a 0)
  | 16, a => eq1_16 (arg a 0)
  | 17, a => eq1_17 (arg a 0)
  | 18, a => eq1_18 (arg a 0)
  | 19, a => eq1_19 (arg a 0)
  | 20, a => eq1_20 (arg a 0)
  | 21, a => eq1_21 (arg a 0)
  | 22, a => eq1_22 (arg a 0)
  | 23, a => eq1_23 (arg a 0)
  | 24, a => eq1_24 (arg a 0)
  | 25, a => eq1_25 (arg a 0)
  | 26, a => eq1_26 (arg a 0) (arg a 1)
  | 27, a => eq1_27 (arg a 0)
  | 28, a => eq1_28 (arg a 0)
  | 29, a => eq1_29 (arg a 0)
  | 30, a => eq1_30 (arg a 0)
  | 31, a => eq1_31 (arg a 0)
  | 32, a => eq1_32 (arg a 0)
  | 33, a => eq1_33 (arg a 0)
  | 34, a => eq1_34 (arg a 0)
  | 35, a => eq1_35 (arg a 0)
  | 36, a => eq1_36 (arg a 0)
  | 37, a => eq1_37 (arg a 0)
  | 38, a => eq1_38 (arg a 0)
  | 39, a => eq1_39 (arg a 0)
  | 40, a => eq1_40 (arg a 0)
  | 41, a => eq1_41 (arg a 0)
  | 42, a => eq1_42 (arg a 0)
  | 43, a => eq1_43 (arg a 0) (arg a 1)
  | 44, a => eq1_44 (arg a 0)
  | 45, a => eq1_45 (arg a 0)
  | 46, a => eq1_46 (arg a 0)
  | 47, a => eq1_47 (arg a 0)
  | 48, a => eq1_48 (arg a 0)
  | 49, a => eq1_49 (arg a 0)
  | 50, a => eq1_50 (arg a 0)
  | 51, a => eq1_51 (arg a 0)
  | 52, a => eq1_52 (arg a 0)
  | 53, a => eq1_53 (arg a 0)
  | 54, a => eq1_54 (arg a 0)
  | 55, a => eq1_55 (arg a 0)
  | 56, a => eq1_56 (arg a 0)
  | 57, a => eq1_57 (arg a 0)
  | 58, a => eq1_58 (arg a 0)
  | 59, a => eq1_59 (arg a 0)
  | 60, a => eq1_60 (arg a 0)
  | 61, a => eq1_61 (arg a 0)
  | 62, a => eq1_62 (arg a 0)
  | 63, a => eq1_63 (arg a 0)
  | _ + 64, _ => rfl

end CvNative
