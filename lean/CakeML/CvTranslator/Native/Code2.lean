import CakeML.CvTranslator.Native.Table
import CakeML.CvTranslator.Native.CvEq
import CakeML.CvTranslator.Native.Hand

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace CvNative
open HOL

def code2 : Array E := #[
  (.cond (.bin .lt (.num 0) (.var 0)) (.cond (.bin .lt (.num 1) (.var 0)) (.bin .pair (.num 2) (.num 0)) (.bin .pair (.num 1) (.num 0))) (.bin .pair (.num 0) (.num 0))),
  (.cond (.bin .lt (.num 1) (.var 0)) (.cond (.bin .lt (.num 2) (.var 0)) (.cond (.bin .lt (.num 3) (.var 0)) (.bin .pair (.num 4) (.num 0)) (.bin .pair (.num 3) (.num 0))) (.bin .pair (.num 2) (.num 0))) (.cond (.bin .lt (.num 0) (.var 0)) (.bin .pair (.num 1) (.num 0)) (.bin .pair (.num 0) (.num 0)))),
  (.cond (.bin .lt (.num 0) (.var 0)) (.bin .pair (.num 1) (.num 0)) (.bin .pair (.num 0) (.num 0))),
  (.cond (.bin .lt (.num 1) (.var 0)) (.cond (.bin .lt (.num 2) (.var 0)) (.bin .pair (.num 3) (.num 0)) (.bin .pair (.num 2) (.num 0))) (.cond (.bin .lt (.num 0) (.var 0)) (.bin .pair (.num 1) (.num 0)) (.bin .pair (.num 0) (.num 0)))),
  (.cond (.un .ispair (.var 0)) (.cond (.bin .lt (.num 1) (.un .fst (.var 0))) (.bin .pair (.num 2) (.bin .pair (.app 2 3 (.cons (.un .snd (.var 0)) .nil)) (.num 0))) (.bin .pair (.num 1) (.bin .pair (.app 2 3 (.cons (.un .snd (.var 0)) .nil)) (.num 0)))) (.bin .pair (.num 0) (.num 0))),
  (.cond (.bin .lt (.num 1) (.var 0)) (.cond (.bin .lt (.num 2) (.var 0)) (.bin .pair (.num 3) (.num 0)) (.bin .pair (.num 2) (.num 0))) (.cond (.bin .lt (.num 0) (.var 0)) (.bin .pair (.num 1) (.num 0)) (.bin .pair (.num 0) (.num 0)))),
  (.cond (.bin .lt (.num 1) (.var 0)) (.cond (.bin .lt (.num 2) (.var 0)) (.cond (.bin .lt (.num 3) (.var 0)) (.bin .pair (.num 4) (.num 0)) (.bin .pair (.num 3) (.num 0))) (.bin .pair (.num 2) (.num 0))) (.cond (.bin .lt (.num 0) (.var 0)) (.bin .pair (.num 1) (.num 0)) (.bin .pair (.num 0) (.num 0)))),
  (.cond (.un .ispair (.var 0)) (.cond (.bin .lt (.num 3) (.un .fst (.var 0))) (.cond (.bin .lt (.num 7) (.un .fst (.var 0))) (.cond (.bin .lt (.num 8) (.un .fst (.var 0))) (.cond (.bin .lt (.num 9) (.un .fst (.var 0))) (.bin .pair (.num 10) (.bin .pair (.app 1 62 (.cons (.un .snd (.var 0)) .nil)) (.num 0))) (.bin .pair (.num 9) (.bin .pair (.app 1 63 (.cons (.un .snd (.var 0)) .nil)) (.num 0)))) (.bin .pair (.num 8) (.bin .pair (.app 2 0 (.cons (.un .snd (.var 0)) .nil)) (.num 0)))) (.cond (.bin .lt (.num 6) (.un .fst (.var 0))) (.bin .pair (.num 7) (.bin .pair (.app 2 1 (.cons (.un .snd (.var 0)) .nil)) (.num 0))) (.bin .pair (.num 6) (.bin .pair (.app 3 22 (.cons (.un .snd (.var 0)) .nil)) (.num 0))))) (.cond (.bin .lt (.num 1) (.un .fst (.var 0))) (.cond (.bin .lt (.num 2) (.un .fst (.var 0))) (.bin .pair (.num 3) (.bin .pair (.app 2 2 (.cons (.un .fst (.un .snd (.var 0))) .nil)) (.bin .pair (.app 2 4 (.cons (.un .snd (.un .snd (.var 0))) .nil)) (.num 0)))) (.bin .pair (.num 2) (.bin .pair (.app 2 2 (.cons (.un .fst (.un .snd (.var 0))) .nil)) (.bin .pair (.app 2 5 (.cons (.un .snd (.un .snd (.var 0))) .nil)) (.num 0))))) (.cond (.bin .lt (.num 0) (.un .fst (.var 0))) (.bin .pair (.num 1) (.bin .pair (.app 2 2 (.cons (.un .fst (.un .snd (.var 0))) .nil)) (.bin .pair (.app 2 5 (.cons (.un .fst (.un .snd (.un .snd (.var 0)))) .nil)) (.bin .pair (.app 2 23 (.cons (.un .snd (.un .snd (.un .snd (.var 0)))) .nil)) (.num 0))))) (.bin .pair (.num 0) (.bin .pair (.app 2 2 (.cons (.un .fst (.un .snd (.var 0))) .nil)) (.bin .pair (.app 2 6 (.cons (.un .snd (.un .snd (.var 0))) .nil)) (.num 0))))))) (.cond (.bin .lt (.num 4) (.var 0)) (.bin .pair (.num 5) (.num 0)) (.bin .pair (.num 4) (.num 0)))),
  (.cond (.bin .lt (.num 4) (.var 0)) (.cond (.bin .lt (.num 6) (.var 0)) (.cond (.bin .lt (.num 7) (.var 0)) (.cond (.bin .lt (.num 8) (.var 0)) (.bin .pair (.num 9) (.num 0)) (.bin .pair (.num 8) (.num 0))) (.bin .pair (.num 7) (.num 0))) (.cond (.bin .lt (.num 5) (.var 0)) (.bin .pair (.num 6) (.num 0)) (.bin .pair (.num 5) (.num 0)))) (.cond (.bin .lt (.num 1) (.var 0)) (.cond (.bin .lt (.num 2) (.var 0)) (.cond (.bin .lt (.num 3) (.var 0)) (.bin .pair (.num 4) (.num 0)) (.bin .pair (.num 3) (.num 0))) (.bin .pair (.num 2) (.num 0))) (.cond (.bin .lt (.num 0) (.var 0)) (.bin .pair (.num 1) (.num 0)) (.bin .pair (.num 0) (.num 0))))),
  (.cond (.app 27 25 (.cons (.var 0) (.cons (.num 0) .nil))) (.bin .pair (.app 27 24 (.cons (.app 20 45 (.cons (.num 0) (.cons (.app 26 37 (.cons (.var 0) .nil)) .nil))) .nil)) (.bin .pair (.bin .pair (.num 0) (.num 0)) (.num 0))) (.bin .pair (.app 27 24 (.cons (.var 0) .nil)) (.num 0))),
  (.cond (.un .ispair (.var 0)) (.cond (.bin .lt (.num 0) (.un .fst (.var 0))) (.cond (.bin .lt (.num 10) (.un .fst (.var 0))) (.bin .pair (.num 11) (.bin .pair (.app 2 8 (.cons (.un .snd (.var 0)) .nil)) (.num 0))) (.bin .pair (.num 10) (.bin .pair (.app 3 22 (.cons (.un .snd (.var 0)) .nil)) (.num 0)))) (.bin .pair (.num 0) (.bin .pair (.app 2 9 (.cons (.un .snd (.var 0)) .nil)) (.num 0)))) (.cond (.bin .lt (.num 4) (.var 0)) (.cond (.bin .lt (.num 6) (.var 0)) (.cond (.bin .lt (.num 7) (.var 0)) (.cond (.bin .lt (.num 8) (.var 0)) (.bin .pair (.num 9) (.num 0)) (.bin .pair (.num 8) (.num 0))) (.bin .pair (.num 7) (.num 0))) (.cond (.bin .lt (.num 5) (.var 0)) (.bin .pair (.num 6) (.num 0)) (.bin .pair (.num 5) (.num 0)))) (.cond (.bin .lt (.num 2) (.var 0)) (.cond (.bin .lt (.num 3) (.var 0)) (.bin .pair (.num 4) (.num 0)) (.bin .pair (.num 3) (.num 0))) (.cond (.bin .lt (.num 1) (.var 0)) (.bin .pair (.num 2) (.num 0)) (.bin .pair (.num 1) (.num 0)))))),
  (.cond (.un .ispair (.var 0)) (.cond (.bin .lt (.num 3) (.un .fst (.var 0))) (.cond (.bin .lt (.num 5) (.un .fst (.var 0))) (.cond (.bin .lt (.num 6) (.un .fst (.var 0))) (.bin .pair (.num 8) (.bin .pair (.app 1 52 (.cons (.un .snd (.var 0)) .nil)) (.num 0))) (.bin .pair (.num 6) (.bin .pair (.app 1 53 (.cons (.un .snd (.var 0)) .nil)) (.num 0)))) (.cond (.bin .lt (.num 4) (.un .fst (.var 0))) (.bin .pair (.num 5) (.bin .pair (.app 1 54 (.cons (.un .snd (.var 0)) .nil)) (.num 0))) (.bin .pair (.num 4) (.bin .pair (.app 1 61 (.cons (.un .snd (.var 0)) .nil)) (.num 0))))) (.cond (.bin .lt (.num 1) (.un .fst (.var 0))) (.cond (.bin .lt (.num 2) (.un .fst (.var 0))) (.bin .pair (.num 3) (.bin .pair (.app 2 7 (.cons (.un .snd (.var 0)) .nil)) (.num 0))) (.bin .pair (.num 2) (.bin .pair (.app 2 10 (.cons (.un .snd (.var 0)) .nil)) (.num 0)))) (.cond (.bin .lt (.num 0) (.un .fst (.var 0))) (.bin .pair (.num 1) (.bin .pair (.app 2 59 (.cons (.un .snd (.var 0)) .nil)) (.num 0))) (.bin .pair (.num 0) (.bin .pair (.app 2 23 (.cons (.un .snd (.var 0)) .nil)) (.num 0)))))) (.bin .pair (.num 7) (.num 0))),
  (.cond (.bin .lt (.num 4) (.un .fst (.var 0))) (.cond (.bin .lt (.num 6) (.un .fst (.var 0))) (.cond (.bin .lt (.num 7) (.un .fst (.var 0))) (.cond (.bin .lt (.num 8) (.un .fst (.var 0))) (.bin .pair (.num 9) (.bin .pair (.bin .pair (.num 0) (.app 1 50 (.cons (.un .snd (.var 0)) .nil))) (.num 0))) (.bin .pair (.num 8) (.bin .pair (.app 2 23 (.cons (.un .fst (.un .snd (.var 0))) .nil)) (.bin .pair (.app 2 23 (.cons (.un .fst (.un .snd (.un .snd (.var 0)))) .nil)) (.bin .pair (.app 2 23 (.cons (.un .fst (.un .snd (.un .snd (.un .snd (.var 0))))) .nil)) (.bin .pair (.bin .pair (.num 0) (.app 1 50 (.cons (.un .fst (.un .snd (.un .snd (.un .snd (.un .snd (.var 0)))))) .nil))) (.bin .pair (.app 2 12 (.cons (.un .snd (.un .snd (.un .snd (.un .snd (.un .snd (.var 0)))))) .nil)) (.num 0)))))))) (.bin .pair (.num 7) (.bin .pair (.app 2 11 (.cons (.un .fst (.un .snd (.var 0))) .nil)) (.bin .pair (.bin .pair (.num 0) (.app 1 50 (.cons (.un .snd (.un .snd (.var 0))) .nil))) (.num 0))))) (.cond (.bin .lt (.num 5) (.un .fst (.var 0))) (.bin .pair (.num 6) (.bin .pair (.app 2 23 (.cons (.un .fst (.un .snd (.var 0))) .nil)) (.bin .pair (.app 2 23 (.cons (.un .snd (.un .snd (.var 0))) .nil)) (.num 0)))) (.bin .pair (.num 5) (.bin .pair (.app 2 23 (.cons (.un .fst (.un .snd (.var 0))) .nil)) (.bin .pair (.cond (.un .ispair (.un .fst (.un .snd (.un .snd (.var 0))))) (.bin .pair (.num 1) (.bin .pair (.app 2 23 (.cons (.un .snd (.un .fst (.un .snd (.un .snd (.var 0))))) .nil)) (.num 0))) (.bin .pair (.num 0) (.num 0))) (.bin .pair (.bin .pair (.num 0) (.app 1 50 (.cons (.un .fst (.un .snd (.un .snd (.un .snd (.var 0))))) .nil))) (.bin .pair (.cond (.un .ispair (.un .snd (.un .snd (.un .snd (.un .snd (.var 0)))))) (.bin .pair (.num 1) (.bin .pair (.app 2 12 (.cons (.un .snd (.un .snd (.un .snd (.un .snd (.un .snd (.var 0)))))) .nil)) (.num 0))) (.bin .pair (.num 0) (.num 0))) (.num 0)))))))) (.cond (.bin .lt (.num 1) (.un .fst (.var 0))) (.cond (.bin .lt (.num 2) (.un .fst (.var 0))) (.cond (.bin .lt (.num 3) (.un .fst (.var 0))) (.bin .pair (.num 4) (.bin .pair (.app 2 12 (.cons (.un .snd (.var 0)) .nil)) (.num 0))) (.bin .pair (.num 3) (.bin .pair (.app 2 12 (.cons (.un .snd (.var 0)) .nil)) (.num 0)))) (.bin .pair (.num 2) (.bin .pair (.bin .pair (.num 0) (.app 1 50 (.cons (.un .fst (.un .snd (.var 0))) .nil))) (.bin .pair (.app 2 12 (.cons (.un .snd (.un .snd (.var 0))) .nil)) (.num 0))))) (.cond (.bin .lt (.num 0) (.un .fst (.var 0))) (.bin .pair (.num 1) (.bin .pair (.app 2 12 (.cons (.un .fst (.un .snd (.var 0))) .nil)) (.bin .pair (.app 2 12 (.cons (.un .fst (.un .snd (.un .snd (.var 0)))) .nil)) (.bin .pair (.app 2 12 (.cons (.un .snd (.un .snd (.un .snd (.var 0)))) .nil)) (.num 0))))) (.cond (.un .ispair (.var 0)) (.bin .pair (.num 0) (.bin .pair (.app 2 23 (.cons (.un .snd (.var 0)) .nil)) (.num 0))) (.num 0))))),
  (.app 3 21 (.cons (.app 2 12 (.cons (.var 0) .nil)) .nil)),
  (.cond (.un .ispair (.var 0)) (.bin .pair (.num 1) (.bin .pair (.app 3 26 (.cons (.un .fst (.var 0)) .nil)) (.app 2 13 (.cons (.un .snd (.var 0)) .nil)))) (.num 0)),
  (.cond (.un .ispair (.var 0)) (.bin .pair (.num 1) (.bin .pair (.app 3 26 (.cons (.un .fst (.var 0)) .nil)) (.app 2 14 (.cons (.un .snd (.var 0)) .nil)))) (.num 0)),
  (.cond (.un .ispair (.var 0)) (.bin .pair (.num 1) (.bin .pair (.app 2 15 (.cons (.un .fst (.var 0)) .nil)) (.app 2 16 (.cons (.un .snd (.var 0)) (.cons (.var 1) .nil))))) (.var 1)),
  (.bin .pair (.num 1) (.bin .pair (.bin .pair (.num 0) (.bin .pair (.app 26 53 (.cons (.var 0) .nil)) (.num 0))) (.app 2 16 (.cons (.var 0) (.cons (.bin .pair (.num 0) (.num 0)) .nil))))),
  (.cond (.bin .lt (.num 0) (.un .fst (.var 0))) (.bin .pair (.num 1) (.bin .pair (.bin .pair (.num 0) (.bin .pair (.num 1) (.num 0))) (.app 1 49 (.cons (.un .snd (.var 0)) .nil)))) (.cond (.un .ispair (.var 0)) (.bin .pair (.num 1) (.bin .pair (.bin .pair (.num 0) (.bin .pair (.num 0) (.num 0))) (.app 2 17 (.cons (.un .snd (.var 0)) .nil)))) (.num 0))),
  (.cond (.un .ispair (.var 0)) (.un .snd (.un .snd (.un .snd (.un .snd (.un .snd (.un .snd (.un .snd (.un .snd (.un .snd (.var 0)))))))))) (.num 0)),
  (.bin .pair (.num 1) (.bin .pair (.app 3 26 (.cons (.app 18 53 (.cons (.var 0) .nil)) .nil)) (.bin .pair (.num 1) (.bin .pair (.app 3 26 (.cons (.app 18 55 (.cons (.var 0) .nil)) .nil)) (.bin .pair (.num 1) (.bin .pair (.app 2 38 (.cons (.app 18 54 (.cons (.var 0) .nil)) .nil)) (.bin .pair (.num 1) (.bin .pair (.app 3 26 (.cons (.app 1 31 (.cons (.var 0) .nil)) .nil)) (.bin .pair (.num 1) (.bin .pair (.app 3 26 (.cons (.app 1 32 (.cons (.var 0) .nil)) .nil)) (.bin .pair (.num 1) (.bin .pair (.app 3 26 (.cons (.app 1 33 (.cons (.var 0) .nil)) .nil)) (.bin .pair (.num 1) (.bin .pair (.app 2 38 (.cons (.app 17 21 (.cons (.var 0) .nil)) .nil)) (.bin .pair (.num 1) (.bin .pair (.app 2 38 (.cons (.app 16 43 (.cons (.var 0) .nil)) .nil)) (.bin .pair (.num 1) (.bin .pair (.app 1 45 (.cons (.cond (.app 2 54 (.cons (.app 1 46 (.cons (.var 0) .nil)) .nil)) (.bin .pair (.num 0) (.app 21 40 (.cons (.app 1 46 (.cons (.var 0) .nil)) .nil))) (.bin .pair (.num 1) (.app 1 46 (.cons (.var 0) .nil)))) .nil)) (.app 2 18 (.cons (.cond (.app 2 54 (.cons (.app 2 19 (.cons (.var 0) .nil)) .nil)) (.bin .pair (.num 0) (.app 21 40 (.cons (.app 2 19 (.cons (.var 0) .nil)) .nil))) (.bin .pair (.num 1) (.app 2 19 (.cons (.var 0) .nil)))) .nil)))))))))))))))))))),
  (.cond (.bin .lt (.num 0) (.var 0)) (.bin .pair (.num 1) (.num 0)) (.bin .pair (.num 0) (.num 0))),
  (.app 3 21 (.cons (.app 2 21 (.cons (.var 0) .nil)) .nil)),
  (.bin .pair (.var 0) (.num 0)),
  (.cond (.un .ispair (.var 0)) (.bin .pair (.app 2 23 (.cons (.un .fst (.var 0)) .nil)) (.app 2 24 (.cons (.un .snd (.var 0)) .nil))) (.num 0)),
  (.bin .pair (.num 0) (.app 2 24 (.cons (.var 0) .nil))),
  (.cond (.un .ispair (.var 0)) (.bin .pair (.num 2) (.bin .pair (.app 2 25 (.cons (.un .snd (.var 0)) .nil)) (.num 0))) (.cond (.bin .lt (.num 0) (.var 0)) (.bin .pair (.num 1) (.num 0)) (.bin .pair (.num 0) (.num 0)))),
  (.app 3 21 (.cons (.app 2 26 (.cons (.var 0) .nil)) .nil)),
  (.bin .pair (.num 1) (.bin .pair (.app 3 26 (.cons (.app 15 6 (.cons (.var 0) .nil)) .nil)) (.bin .pair (.num 1) (.bin .pair (.app 3 26 (.cons (.app 15 5 (.cons (.var 0) .nil)) .nil)) (.bin .pair (.num 1) (.bin .pair (.app 3 26 (.cons (.app 15 4 (.cons (.var 0) .nil)) .nil)) (.bin .pair (.num 1) (.bin .pair (.app 3 26 (.cons (.app 15 11 (.cons (.var 0) .nil)) .nil)) (.bin .pair (.num 1) (.bin .pair (.app 2 22 (.cons (.app 15 9 (.cons (.var 0) .nil)) .nil)) (.bin .pair (.num 1) (.bin .pair (.app 2 38 (.cons (.app 14 52 (.cons (.var 0) .nil)) .nil)) (.bin .pair (.num 1) (.bin .pair (.app 2 38 (.cons (.app 14 53 (.cons (.var 0) .nil)) .nil)) (.bin .pair (.num 1) (.bin .pair (.app 2 38 (.cons (.app 14 58 (.cons (.var 0) .nil)) .nil)) (.bin .pair (.num 1) (.bin .pair (.app 2 38 (.cons (.app 14 51 (.cons (.var 0) .nil)) .nil)) (.bin .pair (.num 1) (.bin .pair (.app 2 38 (.cons (.app 14 16 (.cons (.var 0) .nil)) .nil)) (.bin .pair (.num 1) (.bin .pair (.app 2 38 (.cons (.app 14 9 (.cons (.var 0) .nil)) .nil)) (.bin .pair (.num 1) (.bin .pair (.app 2 38 (.cons (.app 13 14 (.cons (.var 0) .nil)) .nil)) (.bin .pair (.num 1) (.bin .pair (.app 2 38 (.cons (.app 14 62 (.cons (.var 0) .nil)) .nil)) (.app 2 27 (.cons (.app 12 35 (.cons (.var 0) .nil)) .nil)))))))))))))))))))))))))))),
  (.cond (.un .ispair (.var 0)) (.un .fst (.var 0)) (.num 0)),
  (.cond (.un .ispair (.var 0)) (.bin .pair (.num 1) (.bin .pair (.bin .pair (.num 0) (.bin .pair (.num 1) (.num 0))) (.app 2 49 (.cons (.cond (.app 2 54 (.cons (.un .snd (.var 0)) .nil)) (.bin .pair (.num 0) (.app 21 40 (.cons (.un .snd (.var 0)) .nil))) (.bin .pair (.num 1) (.un .snd (.var 0)))) .nil)))) (.bin .pair (.num 0) (.bin .pair (.num 0) (.num 0)))),
  (.cond (.un .ispair (.var 0)) (.bin .pair (.num 1) (.bin .pair (.app 2 30 (.cons (.un .fst (.var 0)) .nil)) (.app 2 31 (.cons (.un .snd (.var 0)) (.cons (.var 1) .nil))))) (.var 1)),
  (.bin .pair (.num 1) (.bin .pair (.bin .pair (.num 0) (.bin .pair (.app 26 53 (.cons (.var 0) .nil)) (.num 0))) (.app 2 31 (.cons (.var 0) (.cons (.bin .pair (.num 0) (.num 0)) .nil))))),
  (.bin .pair (.num 1) (.bin .pair (.app 3 26 (.cons (.app 2 29 (.cons (.var 0) .nil)) .nil)) (.app 2 32 (.cons (.app 11 35 (.cons (.var 0) .nil)) .nil)))),
  (.cond (.un .ispair (.var 0)) (.un .fst (.var 0)) (.num 0)),
  (.cond (.un .ispair (.var 0)) (.un .snd (.var 0)) (.num 0)),
  (.bin .pair (.num 1) (.bin .pair (.app 3 26 (.cons (.app 2 34 (.cons (.var 0) .nil)) .nil)) (.app 2 49 (.cons (.cond (.app 2 54 (.cons (.app 2 35 (.cons (.var 0) .nil)) .nil)) (.bin .pair (.num 0) (.app 21 40 (.cons (.app 2 35 (.cons (.var 0) .nil)) .nil))) (.bin .pair (.num 1) (.app 2 35 (.cons (.var 0) .nil)))) .nil)))),
  (.cond (.un .ispair (.var 0)) (.un .fst (.un .snd (.un .snd (.un .snd (.un .snd (.un .snd (.var 0))))))) (.num 0)),
  (.app 3 26 (.cons (.cond (.var 0) (.num 1) (.num 0)) .nil)),
  (.bin .pair (.num 1) (.bin .pair (.app 2 49 (.cons (.cond (.app 2 54 (.cons (.app 5 32 (.cons (.var 0) .nil)) .nil)) (.bin .pair (.num 0) (.app 21 40 (.cons (.app 5 32 (.cons (.var 0) .nil)) .nil))) (.bin .pair (.num 1) (.app 5 32 (.cons (.var 0) .nil)))) .nil)) (.bin .pair (.num 1) (.bin .pair (.app 2 38 (.cons (.app 5 57 (.cons (.var 0) .nil)) .nil)) (.app 2 38 (.cons (.app 6 38 (.cons (.var 0) .nil)) .nil)))))),
  (.cond (.un .ispair (.var 0)) (.cond (.bin .lt (.num 1) (.un .fst (.var 0))) (.cond (.bin .lt (.num 2) (.un .fst (.var 0))) (.bin .pair (.num 1) (.bin .pair (.bin .pair (.num 0) (.bin .pair (.num 3) (.num 0))) (.bin .pair (.num 1) (.bin .pair (.app 2 40 (.cons (.un .fst (.un .snd (.var 0))) .nil)) (.bin .pair (.num 1) (.bin .pair (.app 2 49 (.cons (.cond (.app 2 54 (.cons (.un .fst (.un .snd (.un .snd (.var 0)))) .nil)) (.bin .pair (.num 0) (.app 21 40 (.cons (.un .fst (.un .snd (.un .snd (.var 0)))) .nil))) (.bin .pair (.num 1) (.un .fst (.un .snd (.un .snd (.var 0)))))) .nil)) (.app 2 40 (.cons (.un .snd (.un .snd (.un .snd (.var 0)))) .nil)))))))) (.bin .pair (.num 1) (.bin .pair (.bin .pair (.num 0) (.bin .pair (.num 2) (.num 0))) (.bin .pair (.num 1) (.bin .pair (.app 2 40 (.cons (.un .fst (.un .snd (.var 0))) .nil)) (.app 2 40 (.cons (.un .snd (.un .snd (.var 0))) .nil))))))) (.bin .pair (.num 1) (.bin .pair (.bin .pair (.num 0) (.bin .pair (.num 1) (.num 0))) (.app 2 49 (.cons (.cond (.app 2 54 (.cons (.un .snd (.var 0)) .nil)) (.bin .pair (.num 0) (.app 21 40 (.cons (.un .snd (.var 0)) .nil))) (.bin .pair (.num 1) (.un .snd (.var 0)))) .nil))))) (.bin .pair (.num 0) (.bin .pair (.num 0) (.num 0)))),
  (.cond (.un .ispair (.var 0)) (.bin .pair (.num 1) (.bin .pair (.app 3 26 (.cons (.un .fst (.var 0)) .nil)) (.app 2 40 (.cons (.un .snd (.var 0)) .nil)))) (.num 0)),
  (.app 2 41 (.cons (.bin .pair (.app 2 45 (.cons (.var 0) .nil)) (.var 0)) .nil)),
  (.cond (.un .ispair (.var 0)) (.cond (.bin .lt (.num 1) (.un .fst (.var 0))) (.cond (.bin .lt (.num 2) (.un .fst (.var 0))) (.bin .pair (.num 1) (.bin .pair (.bin .pair (.num 0) (.bin .pair (.num 3) (.num 0))) (.bin .pair (.num 1) (.bin .pair (.app 2 43 (.cons (.un .fst (.un .snd (.var 0))) .nil)) (.bin .pair (.num 1) (.bin .pair (.app 3 26 (.cons (.un .fst (.un .snd (.un .snd (.var 0)))) .nil)) (.app 2 43 (.cons (.un .snd (.un .snd (.un .snd (.var 0)))) .nil)))))))) (.bin .pair (.num 1) (.bin .pair (.bin .pair (.num 0) (.bin .pair (.num 2) (.num 0))) (.bin .pair (.num 1) (.bin .pair (.app 2 43 (.cons (.un .fst (.un .snd (.var 0))) .nil)) (.app 2 43 (.cons (.un .snd (.un .snd (.var 0))) .nil))))))) (.bin .pair (.num 1) (.bin .pair (.bin .pair (.num 0) (.bin .pair (.num 1) (.num 0))) (.app 3 26 (.cons (.un .snd (.var 0)) .nil))))) (.bin .pair (.num 0) (.bin .pair (.num 0) (.num 0)))),
  (.cond (.un .ispair (.var 0)) (.bin .pair (.num 1) (.bin .pair (.app 3 26 (.cons (.un .fst (.var 0)) .nil)) (.app 2 43 (.cons (.un .snd (.var 0)) .nil)))) (.num 0)),
  (.cond (.un .ispair (.var 0)) (.cond (.bin .lt (.num 1) (.un .fst (.var 0))) (.cond (.bin .lt (.num 2) (.un .fst (.var 0))) (.bin .add (.app 26 59 (.cons (.app 2 45 (.cons (.un .fst (.un .snd (.var 0))) .nil)) (.cons (.app 2 45 (.cons (.un .snd (.un .snd (.un .snd (.var 0)))) .nil)) .nil))) (.num 1)) (.bin .add (.app 26 59 (.cons (.app 2 45 (.cons (.un .fst (.un .snd (.var 0))) .nil)) (.cons (.app 2 45 (.cons (.un .snd (.un .snd (.var 0))) .nil)) .nil))) (.num 1))) (.num 0)) (.num 0)),
  (.app 2 44 (.cons (.bin .pair (.app 2 45 (.cons (.var 0) .nil)) (.var 0)) .nil)),
  (.cond (.un .ispair (.var 0)) (.bin .pair (.num 1) (.bin .pair (.app 3 15 (.cons (.un .fst (.var 0)) .nil)) (.app 2 47 (.cons (.un .snd (.var 0)) (.cons (.var 1) .nil))))) (.var 1)),
  (.bin .pair (.num 1) (.bin .pair (.bin .pair (.num 0) (.bin .pair (.app 26 53 (.cons (.var 0) .nil)) (.num 0))) (.app 2 47 (.cons (.var 0) (.cons (.bin .pair (.num 0) (.num 0)) .nil))))),
  (.cond (.bin .lt (.num 0) (.un .fst (.var 0))) (.bin .pair (.num 1) (.bin .pair (.bin .pair (.num 0) (.bin .pair (.num 1) (.num 0))) (.app 2 46 (.cons (.un .snd (.var 0)) .nil)))) (.cond (.un .ispair (.var 0)) (.bin .pair (.num 1) (.bin .pair (.bin .pair (.num 0) (.bin .pair (.num 0) (.num 0))) (.app 2 48 (.cons (.un .snd (.var 0)) .nil)))) (.num 0))),
  (.cond (.un .ispair (.var 0)) (.bin .pair (.num 1) (.bin .pair (.app 3 26 (.cons (.un .fst (.var 0)) .nil)) (.app 2 49 (.cons (.cond (.app 2 54 (.cons (.un .snd (.var 0)) .nil)) (.bin .pair (.num 0) (.app 21 40 (.cons (.un .snd (.var 0)) .nil))) (.bin .pair (.num 1) (.un .snd (.var 0)))) .nil)))) (.num 0)),
  (.cond (.un .ispair (.var 0)) (.bin .pair (.num 1) (.bin .pair (.app 2 50 (.cons (.un .fst (.var 0)) .nil)) (.app 2 51 (.cons (.un .snd (.var 0)) (.cons (.var 1) .nil))))) (.var 1)),
  (.bin .pair (.num 1) (.bin .pair (.bin .pair (.num 0) (.bin .pair (.app 26 53 (.cons (.var 0) .nil)) (.num 0))) (.app 2 51 (.cons (.var 0) (.cons (.bin .pair (.num 0) (.num 0)) .nil))))),
  (.cond (.bin .lt (.num 0) (.un .fst (.var 0))) (.bin .pair (.num 1) (.bin .pair (.bin .pair (.num 0) (.bin .pair (.num 1) (.num 0))) (.app 2 42 (.cons (.un .snd (.var 0)) .nil)))) (.cond (.un .ispair (.var 0)) (.bin .pair (.num 1) (.bin .pair (.bin .pair (.num 0) (.bin .pair (.num 0) (.num 0))) (.app 2 52 (.cons (.un .snd (.var 0)) .nil)))) (.num 0))),
  (.cond (.un .ispair (.var 0)) (.cond (.bin .lt (.num 1) (.un .fst (.var 0))) (.cond (.bin .lt (.num 2) (.un .fst (.var 0))) (.cond (.app 2 54 (.cons (.un .fst (.un .snd (.var 0))) .nil)) (.cond (.app 2 54 (.cons (.un .snd (.un .snd (.un .snd (.var 0)))) .nil)) (.bin .sub (.num 1) (.cond (.bin .eq (.un .fst (.un .snd (.var 0))) (.num 0)) (.bin .eq (.un .snd (.un .snd (.un .snd (.var 0)))) (.num 0)) (.num 0))) (.num 0)) (.num 0)) (.cond (.app 2 54 (.cons (.un .fst (.un .snd (.var 0))) .nil)) (.cond (.app 2 54 (.cons (.un .snd (.un .snd (.var 0))) .nil)) (.bin .sub (.num 1) (.cond (.bin .eq (.un .fst (.un .snd (.var 0))) (.num 0)) (.bin .eq (.un .snd (.un .snd (.var 0))) (.num 0)) (.num 0))) (.num 0)) (.num 0))) (.num 1)) (.num 1)),
  (.cond (.bin .lt (.num 0) (.var 0)) (.bin .pair (.num 1) (.num 0)) (.bin .pair (.num 0) (.num 0))),
  (.bin .pair (.var 0) (.num 0)),
  (.cond (.un .ispair (.var 0)) (.bin .pair (.app 2 56 (.cons (.un .fst (.var 0)) .nil)) (.app 2 57 (.cons (.un .snd (.var 0)) .nil))) (.num 0)),
  (.bin .pair (.num 0) (.app 2 57 (.cons (.var 0) .nil))),
  (.cond (.un .ispair (.var 0)) (.bin .pair (.num 0) (.bin .pair (.app 2 58 (.cons (.un .snd (.var 0)) .nil)) (.num 0))) (.num 0)),
  (.cond (.bin .lt (.num 0) (.un .fst (.var 0))) (.bin .pair (.num 1) (.bin .pair (.app 2 55 (.cons (.un .snd (.var 0)) .nil)) (.num 0))) (.cond (.un .ispair (.var 0)) (.bin .pair (.num 0) (.bin .pair (.app 2 59 (.cons (.un .snd (.var 0)) .nil)) (.num 0))) (.num 0))),
  (.app 3 21 (.cons (.app 2 60 (.cons (.var 0) .nil)) .nil)),
  (.cond (.un .ispair (.var 0)) (.bin .pair (.num 1) (.bin .pair (.app 2 61 (.cons (.un .fst (.var 0)) .nil)) (.app 2 62 (.cons (.un .snd (.var 0)) (.cons (.var 1) .nil))))) (.var 1)),
  (.bin .pair (.num 1) (.bin .pair (.bin .pair (.num 0) (.bin .pair (.app 26 53 (.cons (.var 0) .nil)) (.num 0))) (.app 2 62 (.cons (.var 0) (.cons (.bin .pair (.num 0) (.num 0)) .nil)))))]

/- backend_cv$cv_backend_enc_dec_fpSem_fp_uop_enc' -/
theorem eq2_0 (v0 : cv) : backend_cv.cv_backend_enc_dec_fpSem_fp_uop_enc' v0 = (cv_if (cv_lt (cv.Num 0) v0) (cv_if (cv_lt (cv.Num 1) v0) (cv.Pair (cv.Num 2) (cv.Num 0)) (cv.Pair (cv.Num 1) (cv.Num 0))) (cv.Pair (cv.Num 0) (cv.Num 0))) := by cv_eq

/- backend_cv$cv_backend_enc_dec_fpSem_fp_cmp_enc' -/
theorem eq2_1 (v0 : cv) : backend_cv.cv_backend_enc_dec_fpSem_fp_cmp_enc' v0 = (cv_if (cv_lt (cv.Num 1) v0) (cv_if (cv_lt (cv.Num 2) v0) (cv_if (cv_lt (cv.Num 3) v0) (cv.Pair (cv.Num 4) (cv.Num 0)) (cv.Pair (cv.Num 3) (cv.Num 0))) (cv.Pair (cv.Num 2) (cv.Num 0))) (cv_if (cv_lt (cv.Num 0) v0) (cv.Pair (cv.Num 1) (cv.Num 0)) (cv.Pair (cv.Num 0) (cv.Num 0)))) := by cv_eq

/- backend_cv$cv_backend_enc_dec_ast_word_size_enc' -/
theorem eq2_2 (v0 : cv) : backend_cv.cv_backend_enc_dec_ast_word_size_enc' v0 = (cv_if (cv_lt (cv.Num 0) v0) (cv.Pair (cv.Num 1) (cv.Num 0)) (cv.Pair (cv.Num 0) (cv.Num 0))) := by cv_eq

/- backend_cv$cv_backend_enc_dec_ast_opb_enc' -/
theorem eq2_3 (v0 : cv) : backend_cv.cv_backend_enc_dec_ast_opb_enc' v0 = (cv_if (cv_lt (cv.Num 1) v0) (cv_if (cv_lt (cv.Num 2) v0) (cv.Pair (cv.Num 3) (cv.Num 0)) (cv.Pair (cv.Num 2) (cv.Num 0))) (cv_if (cv_lt (cv.Num 0) v0) (cv.Pair (cv.Num 1) (cv.Num 0)) (cv.Pair (cv.Num 0) (cv.Num 0)))) := by cv_eq

/- backend_cv$cv_backend_enc_dec_ast_test_enc' -/
theorem eq2_4 (v0 : cv) : backend_cv.cv_backend_enc_dec_ast_test_enc' v0 = (cv_if (cv_ispair v0) (cv_if (cv_lt (cv.Num 1) (cv_fst v0)) (cv.Pair (cv.Num 2) (cv.Pair (backend_cv.cv_backend_enc_dec_ast_opb_enc' (cv_snd v0)) (cv.Num 0))) (cv.Pair (cv.Num 1) (cv.Pair (backend_cv.cv_backend_enc_dec_ast_opb_enc' (cv_snd v0)) (cv.Num 0)))) (cv.Pair (cv.Num 0) (cv.Num 0))) := by cv_eq

/- backend_cv$cv_backend_enc_dec_ast_shift_enc' -/
theorem eq2_5 (v0 : cv) : backend_cv.cv_backend_enc_dec_ast_shift_enc' v0 = (cv_if (cv_lt (cv.Num 1) v0) (cv_if (cv_lt (cv.Num 2) v0) (cv.Pair (cv.Num 3) (cv.Num 0)) (cv.Pair (cv.Num 2) (cv.Num 0))) (cv_if (cv_lt (cv.Num 0) v0) (cv.Pair (cv.Num 1) (cv.Num 0)) (cv.Pair (cv.Num 0) (cv.Num 0)))) := by cv_eq

/- backend_cv$cv_backend_enc_dec_backend_common_opw_enc' -/
theorem eq2_6 (v0 : cv) : backend_cv.cv_backend_enc_dec_backend_common_opw_enc' v0 = (cv_if (cv_lt (cv.Num 1) v0) (cv_if (cv_lt (cv.Num 2) v0) (cv_if (cv_lt (cv.Num 3) v0) (cv.Pair (cv.Num 4) (cv.Num 0)) (cv.Pair (cv.Num 3) (cv.Num 0))) (cv.Pair (cv.Num 2) (cv.Num 0))) (cv_if (cv_lt (cv.Num 0) v0) (cv.Pair (cv.Num 1) (cv.Num 0)) (cv.Pair (cv.Num 0) (cv.Num 0)))) := by cv_eq

/- backend_cv$cv_backend_enc_dec_closLang_word_op_enc' -/
theorem eq2_7 (v0 : cv) : backend_cv.cv_backend_enc_dec_closLang_word_op_enc' v0 = (cv_if (cv_ispair v0) (cv_if (cv_lt (cv.Num 3) (cv_fst v0)) (cv_if (cv_lt (cv.Num 7) (cv_fst v0)) (cv_if (cv_lt (cv.Num 8) (cv_fst v0)) (cv_if (cv_lt (cv.Num 9) (cv_fst v0)) (cv.Pair (cv.Num 10) (cv.Pair (backend_cv.cv_backend_enc_dec_fpSem_fp_top_enc' (cv_snd v0)) (cv.Num 0))) (cv.Pair (cv.Num 9) (cv.Pair (backend_cv.cv_backend_enc_dec_fpSem_fp_bop_enc' (cv_snd v0)) (cv.Num 0)))) (cv.Pair (cv.Num 8) (cv.Pair (backend_cv.cv_backend_enc_dec_fpSem_fp_uop_enc' (cv_snd v0)) (cv.Num 0)))) (cv_if (cv_lt (cv.Num 6) (cv_fst v0)) (cv.Pair (cv.Num 7) (cv.Pair (backend_cv.cv_backend_enc_dec_fpSem_fp_cmp_enc' (cv_snd v0)) (cv.Num 0))) (cv.Pair (cv.Num 6) (cv.Pair (backend_cv.cv_num_tree_enc_dec_bool_enc' (cv_snd v0)) (cv.Num 0))))) (cv_if (cv_lt (cv.Num 1) (cv_fst v0)) (cv_if (cv_lt (cv.Num 2) (cv_fst v0)) (cv.Pair (cv.Num 3) (cv.Pair (backend_cv.cv_backend_enc_dec_ast_word_size_enc' (cv_fst (cv_snd v0))) (cv.Pair (backend_cv.cv_backend_enc_dec_ast_test_enc' (cv_snd (cv_snd v0))) (cv.Num 0)))) (cv.Pair (cv.Num 2) (cv.Pair (backend_cv.cv_backend_enc_dec_ast_word_size_enc' (cv_fst (cv_snd v0))) (cv.Pair (backend_cv.cv_backend_enc_dec_ast_shift_enc' (cv_snd (cv_snd v0))) (cv.Num 0))))) (cv_if (cv_lt (cv.Num 0) (cv_fst v0)) (cv.Pair (cv.Num 1) (cv.Pair (backend_cv.cv_backend_enc_dec_ast_word_size_enc' (cv_fst (cv_snd v0))) (cv.Pair (backend_cv.cv_backend_enc_dec_ast_shift_enc' (cv_fst (cv_snd (cv_snd v0)))) (cv.Pair (backend_cv.cv_num_tree_enc_dec_num_enc' (cv_snd (cv_snd (cv_snd v0)))) (cv.Num 0))))) (cv.Pair (cv.Num 0) (cv.Pair (backend_cv.cv_backend_enc_dec_ast_word_size_enc' (cv_fst (cv_snd v0))) (cv.Pair (backend_cv.cv_backend_enc_dec_backend_common_opw_enc' (cv_snd (cv_snd v0))) (cv.Num 0))))))) (cv_if (cv_lt (cv.Num 4) v0) (cv.Pair (cv.Num 5) (cv.Num 0)) (cv.Pair (cv.Num 4) (cv.Num 0)))) := by cv_eq

/- backend_cv$cv_backend_enc_dec_backend_common_smallnum_op_enc' -/
theorem eq2_8 (v0 : cv) : backend_cv.cv_backend_enc_dec_backend_common_smallnum_op_enc' v0 = (cv_if (cv_lt (cv.Num 4) v0) (cv_if (cv_lt (cv.Num 6) v0) (cv_if (cv_lt (cv.Num 7) v0) (cv_if (cv_lt (cv.Num 8) v0) (cv.Pair (cv.Num 9) (cv.Num 0)) (cv.Pair (cv.Num 8) (cv.Num 0))) (cv.Pair (cv.Num 7) (cv.Num 0))) (cv_if (cv_lt (cv.Num 5) v0) (cv.Pair (cv.Num 6) (cv.Num 0)) (cv.Pair (cv.Num 5) (cv.Num 0)))) (cv_if (cv_lt (cv.Num 1) v0) (cv_if (cv_lt (cv.Num 2) v0) (cv_if (cv_lt (cv.Num 3) v0) (cv.Pair (cv.Num 4) (cv.Num 0)) (cv.Pair (cv.Num 3) (cv.Num 0))) (cv.Pair (cv.Num 2) (cv.Num 0))) (cv_if (cv_lt (cv.Num 0) v0) (cv.Pair (cv.Num 1) (cv.Num 0)) (cv.Pair (cv.Num 0) (cv.Num 0))))) := by cv_eq

/- backend_cv$cv_num_tree_enc_dec_int_enc' -/
theorem eq2_9 (v0 : cv) : backend_cv.cv_num_tree_enc_dec_int_enc' v0 = (cv_if (HOL.cv_int_lt v0 (cv.Num 0)) (cv.Pair (HOL.cv_abs (HOL.cv_int_add (cv.Num 0) (HOL.cv_int_neg v0))) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0)) (cv.Num 0))) (cv.Pair (HOL.cv_abs v0) (cv.Num 0))) := by cv_eq

/- backend_cv$cv_backend_enc_dec_closLang_int_op_enc' -/
theorem eq2_10 (v0 : cv) : backend_cv.cv_backend_enc_dec_closLang_int_op_enc' v0 = (cv_if (cv_ispair v0) (cv_if (cv_lt (cv.Num 0) (cv_fst v0)) (cv_if (cv_lt (cv.Num 10) (cv_fst v0)) (cv.Pair (cv.Num 11) (cv.Pair (backend_cv.cv_backend_enc_dec_backend_common_smallnum_op_enc' (cv_snd v0)) (cv.Num 0))) (cv.Pair (cv.Num 10) (cv.Pair (backend_cv.cv_num_tree_enc_dec_bool_enc' (cv_snd v0)) (cv.Num 0)))) (cv.Pair (cv.Num 0) (cv.Pair (backend_cv.cv_num_tree_enc_dec_int_enc' (cv_snd v0)) (cv.Num 0)))) (cv_if (cv_lt (cv.Num 4) v0) (cv_if (cv_lt (cv.Num 6) v0) (cv_if (cv_lt (cv.Num 7) v0) (cv_if (cv_lt (cv.Num 8) v0) (cv.Pair (cv.Num 9) (cv.Num 0)) (cv.Pair (cv.Num 8) (cv.Num 0))) (cv.Pair (cv.Num 7) (cv.Num 0))) (cv_if (cv_lt (cv.Num 5) v0) (cv.Pair (cv.Num 6) (cv.Num 0)) (cv.Pair (cv.Num 5) (cv.Num 0)))) (cv_if (cv_lt (cv.Num 2) v0) (cv_if (cv_lt (cv.Num 3) v0) (cv.Pair (cv.Num 4) (cv.Num 0)) (cv.Pair (cv.Num 3) (cv.Num 0))) (cv_if (cv_lt (cv.Num 1) v0) (cv.Pair (cv.Num 2) (cv.Num 0)) (cv.Pair (cv.Num 1) (cv.Num 0)))))) := by cv_eq

/- backend_cv$cv_backend_enc_dec_closLang_op_enc' -/
theorem eq2_11 (v0 : cv) : backend_cv.cv_backend_enc_dec_closLang_op_enc' v0 = (cv_if (cv_ispair v0) (cv_if (cv_lt (cv.Num 3) (cv_fst v0)) (cv_if (cv_lt (cv.Num 5) (cv_fst v0)) (cv_if (cv_lt (cv.Num 6) (cv_fst v0)) (cv.Pair (cv.Num 8) (cv.Pair (backend_cv.cv_backend_enc_dec_ast_thunk_op_enc' (cv_snd v0)) (cv.Num 0))) (cv.Pair (cv.Num 6) (cv.Pair (backend_cv.cv_backend_enc_dec_closLang_mem_op_enc' (cv_snd v0)) (cv.Num 0)))) (cv_if (cv_lt (cv.Num 4) (cv_fst v0)) (cv.Pair (cv.Num 5) (cv.Pair (backend_cv.cv_backend_enc_dec_closLang_glob_op_enc' (cv_snd v0)) (cv.Num 0))) (cv.Pair (cv.Num 4) (cv.Pair (backend_cv.cv_backend_enc_dec_closLang_block_op_enc' (cv_snd v0)) (cv.Num 0))))) (cv_if (cv_lt (cv.Num 1) (cv_fst v0)) (cv_if (cv_lt (cv.Num 2) (cv_fst v0)) (cv.Pair (cv.Num 3) (cv.Pair (backend_cv.cv_backend_enc_dec_closLang_word_op_enc' (cv_snd v0)) (cv.Num 0))) (cv.Pair (cv.Num 2) (cv.Pair (backend_cv.cv_backend_enc_dec_closLang_int_op_enc' (cv_snd v0)) (cv.Num 0)))) (cv_if (cv_lt (cv.Num 0) (cv_fst v0)) (cv.Pair (cv.Num 1) (cv.Pair (backend_cv.cv_backend_enc_dec_mlstring_enc' (cv_snd v0)) (cv.Num 0))) (cv.Pair (cv.Num 0) (cv.Pair (backend_cv.cv_num_tree_enc_dec_num_enc' (cv_snd v0)) (cv.Num 0)))))) (cv.Pair (cv.Num 7) (cv.Num 0))) := by cv_eq

/- backend_cv$cv_bvi_exp_enc_aux -/
theorem eq2_12 (v0 : cv) : backend_cv.cv_bvi_exp_enc_aux v0 = (cv_if (cv_lt (cv.Num 4) (cv_fst v0)) (cv_if (cv_lt (cv.Num 6) (cv_fst v0)) (cv_if (cv_lt (cv.Num 7) (cv_fst v0)) (cv_if (cv_lt (cv.Num 8) (cv_fst v0)) (cv.Pair (cv.Num 9) (cv.Pair (cv.Pair (cv.Num 0) (backend_cv.cv_bvi_exp_enc_aux_list (cv_snd v0))) (cv.Num 0))) (cv.Pair (cv.Num 8) (cv.Pair (backend_cv.cv_num_tree_enc_dec_num_enc' (cv_fst (cv_snd v0))) (cv.Pair (backend_cv.cv_num_tree_enc_dec_num_enc' (cv_fst (cv_snd (cv_snd v0)))) (cv.Pair (backend_cv.cv_num_tree_enc_dec_num_enc' (cv_fst (cv_snd (cv_snd (cv_snd v0))))) (cv.Pair (cv.Pair (cv.Num 0) (backend_cv.cv_bvi_exp_enc_aux_list (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd v0))))))) (cv.Pair (backend_cv.cv_bvi_exp_enc_aux (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd v0)))))) (cv.Num 0)))))))) (cv.Pair (cv.Num 7) (cv.Pair (backend_cv.cv_backend_enc_dec_closLang_op_enc' (cv_fst (cv_snd v0))) (cv.Pair (cv.Pair (cv.Num 0) (backend_cv.cv_bvi_exp_enc_aux_list (cv_snd (cv_snd v0)))) (cv.Num 0))))) (cv_if (cv_lt (cv.Num 5) (cv_fst v0)) (cv.Pair (cv.Num 6) (cv.Pair (backend_cv.cv_num_tree_enc_dec_num_enc' (cv_fst (cv_snd v0))) (cv.Pair (backend_cv.cv_num_tree_enc_dec_num_enc' (cv_snd (cv_snd v0))) (cv.Num 0)))) (cv.Pair (cv.Num 5) (cv.Pair (backend_cv.cv_num_tree_enc_dec_num_enc' (cv_fst (cv_snd v0))) (cv.Pair (cv_if (cv_ispair (cv_fst (cv_snd (cv_snd v0)))) (cv.Pair (cv.Num 1) (cv.Pair (backend_cv.cv_num_tree_enc_dec_num_enc' (cv_snd (cv_fst (cv_snd (cv_snd v0))))) (cv.Num 0))) (cv.Pair (cv.Num 0) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 0) (backend_cv.cv_bvi_exp_enc_aux_list (cv_fst (cv_snd (cv_snd (cv_snd v0)))))) (cv.Pair (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd v0))))) (cv.Pair (cv.Num 1) (cv.Pair (backend_cv.cv_bvi_exp_enc_aux (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd v0)))))) (cv.Num 0))) (cv.Pair (cv.Num 0) (cv.Num 0))) (cv.Num 0)))))))) (cv_if (cv_lt (cv.Num 1) (cv_fst v0)) (cv_if (cv_lt (cv.Num 2) (cv_fst v0)) (cv_if (cv_lt (cv.Num 3) (cv_fst v0)) (cv.Pair (cv.Num 4) (cv.Pair (backend_cv.cv_bvi_exp_enc_aux (cv_snd v0)) (cv.Num 0))) (cv.Pair (cv.Num 3) (cv.Pair (backend_cv.cv_bvi_exp_enc_aux (cv_snd v0)) (cv.Num 0)))) (cv.Pair (cv.Num 2) (cv.Pair (cv.Pair (cv.Num 0) (backend_cv.cv_bvi_exp_enc_aux_list (cv_fst (cv_snd v0)))) (cv.Pair (backend_cv.cv_bvi_exp_enc_aux (cv_snd (cv_snd v0))) (cv.Num 0))))) (cv_if (cv_lt (cv.Num 0) (cv_fst v0)) (cv.Pair (cv.Num 1) (cv.Pair (backend_cv.cv_bvi_exp_enc_aux (cv_fst (cv_snd v0))) (cv.Pair (backend_cv.cv_bvi_exp_enc_aux (cv_fst (cv_snd (cv_snd v0)))) (cv.Pair (backend_cv.cv_bvi_exp_enc_aux (cv_snd (cv_snd (cv_snd v0)))) (cv.Num 0))))) (cv_if (cv_ispair v0) (cv.Pair (cv.Num 0) (cv.Pair (backend_cv.cv_num_tree_enc_dec_num_enc' (cv_snd v0)) (cv.Num 0))) (cv.Num 0))))) := by cv_eq

/- backend_cv$cv_backend_enc_dec_bvi_exp_enc -/
theorem eq2_13 (v0 : cv) : backend_cv.cv_backend_enc_dec_bvi_exp_enc v0 = (backend_cv.cv_num_tree_enc_dec_num_tree_enc (backend_cv.cv_bvi_exp_enc_aux v0)) := by cv_eq

/- backend_cv$cv_prod_enc_num_enc_bvi_exp_enc -/
theorem eq2_14 (v0 : cv) : backend_cv.cv_prod_enc_num_enc_bvi_exp_enc v0 = (cv_if (cv_ispair v0) (cv.Pair (cv.Num 1) (cv.Pair (backend_cv.cv_num_list_enc_dec_num_enc (cv_fst v0)) (backend_cv.cv_backend_enc_dec_bvi_exp_enc (cv_snd v0)))) (cv.Num 0)) := by cv_eq

/- backend_cv$cv_prod_enc_num_enc_prod_enc_num_ -/
theorem eq2_15 (v0 : cv) : backend_cv.cv_prod_enc_num_enc_prod_enc_num_ v0 = (cv_if (cv_ispair v0) (cv.Pair (cv.Num 1) (cv.Pair (backend_cv.cv_num_list_enc_dec_num_enc (cv_fst v0)) (backend_cv.cv_prod_enc_num_enc_bvi_exp_enc (cv_snd v0)))) (cv.Num 0)) := by cv_eq

/- backend_cv$cv_FOLDR_lam_lam_Append_prod_enc__7 -/
theorem eq2_16 (v0 v1 : cv) : backend_cv.cv_FOLDR_lam_lam_Append_prod_enc__7 v0 v1 = (cv_if (cv_ispair v0) (cv.Pair (cv.Num 1) (cv.Pair (backend_cv.cv_prod_enc_num_enc_prod_enc_num_ (cv_fst v0)) (backend_cv.cv_FOLDR_lam_lam_Append_prod_enc__7 (cv_snd v0) v1))) v1) := by cv_eq

/- backend_cv$cv_list_enc_prod_enc_num_enc_prod -/
theorem eq2_17 (v0 : cv) : backend_cv.cv_list_enc_prod_enc_num_enc_prod v0 = (cv.Pair (cv.Num 1) (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (HOL.cv_LENGTH v0) (cv.Num 0))) (backend_cv.cv_FOLDR_lam_lam_Append_prod_enc__7 v0 (cv.Pair (cv.Num 0) (cv.Num 0))))) := by cv_eq

/- backend_cv$cv_sum_enc_list_enc_prod_enc_num__5 -/
theorem eq2_18 (v0 : cv) : backend_cv.cv_sum_enc_list_enc_prod_enc_num__5 v0 = (cv_if (cv_lt (cv.Num 0) (cv_fst v0)) (cv.Pair (cv.Num 1) (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 1) (cv.Num 0))) (backend_cv.cv_spt_enc''_prod_enc_num_enc_bvi (cv_snd v0)))) (cv_if (cv_ispair v0) (cv.Pair (cv.Num 1) (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv.Num 0))) (backend_cv.cv_list_enc_prod_enc_num_enc_prod (cv_snd v0)))) (cv.Num 0))) := by cv_eq

/- backend_cv$cv_bvl_to_bvi_recordtype.config.seldef.bvi_inlines -/
theorem eq2_19 (v0 : cv) : backend_cv.cv_bvl_to_bvi_recordtype.config.seldef.bvi_inlines v0 = (cv_if (cv_ispair v0) (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd v0))))))))) (cv.Num 0)) := by cv_eq

/- backend_cv$cv_backend_enc_dec_bvl_to_bvi_config_enc -/
theorem eq2_20 (v0 : cv) : backend_cv.cv_backend_enc_dec_bvl_to_bvi_config_enc v0 = (cv.Pair (cv.Num 1) (cv.Pair (backend_cv.cv_num_list_enc_dec_num_enc (to_data_cv.cv_bvl_to_bvi_recordtype.config.seldef.inline_size_limit v0)) (cv.Pair (cv.Num 1) (cv.Pair (backend_cv.cv_num_list_enc_dec_num_enc (to_data_cv.cv_bvl_to_bvi_recordtype.config.seldef.exp_cut v0)) (cv.Pair (cv.Num 1) (cv.Pair (backend_cv.cv_num_list_enc_dec_bool_enc (to_data_cv.cv_bvl_to_bvi_recordtype.config.seldef.split_main_at_seq v0)) (cv.Pair (cv.Num 1) (cv.Pair (backend_cv.cv_num_list_enc_dec_num_enc (backend_cv.cv_bvl_to_bvi_recordtype.config.seldef.next_name1 v0)) (cv.Pair (cv.Num 1) (cv.Pair (backend_cv.cv_num_list_enc_dec_num_enc (backend_cv.cv_bvl_to_bvi_recordtype.config.seldef.next_name2 v0)) (cv.Pair (cv.Num 1) (cv.Pair (backend_cv.cv_num_list_enc_dec_num_enc (backend_cv.cv_bvl_to_bvi_recordtype.config.seldef.next_name3 v0)) (cv.Pair (cv.Num 1) (cv.Pair (backend_cv.cv_num_list_enc_dec_bool_enc (to_data_cv.cv_bvl_to_bvi_recordtype.config.seldef.do_tailrec v0)) (cv.Pair (cv.Num 1) (cv.Pair (backend_cv.cv_num_list_enc_dec_bool_enc (to_data_cv.cv_bvl_to_bvi_recordtype.config.seldef.do_tmc v0)) (cv.Pair (cv.Num 1) (cv.Pair (backend_cv.cv_sum_enc_list_enc_prod_enc_num__6 (cv_if (backend_cv.cv_sptree_wf (backend_cv.cv_bvl_to_bvi_recordtype.config.seldef.inlines v0)) (cv.Pair (cv.Num 0) (cv_std.cv_toAList (backend_cv.cv_bvl_to_bvi_recordtype.config.seldef.inlines v0))) (cv.Pair (cv.Num 1) (backend_cv.cv_bvl_to_bvi_recordtype.config.seldef.inlines v0)))) (backend_cv.cv_sum_enc_list_enc_prod_enc_num__5 (cv_if (backend_cv.cv_sptree_wf (backend_cv.cv_bvl_to_bvi_recordtype.config.seldef.bvi_inlines v0)) (cv.Pair (cv.Num 0) (cv_std.cv_toAList (backend_cv.cv_bvl_to_bvi_recordtype.config.seldef.bvi_inlines v0))) (cv.Pair (cv.Num 1) (backend_cv.cv_bvl_to_bvi_recordtype.config.seldef.bvi_inlines v0)))))))))))))))))))))) := by cv_eq

/- backend_cv$cv_backend_enc_dec_asm_arch_width_enc' -/
theorem eq2_21 (v0 : cv) : backend_cv.cv_backend_enc_dec_asm_arch_width_enc' v0 = (cv_if (cv_lt (cv.Num 0) v0) (cv.Pair (cv.Num 1) (cv.Num 0)) (cv.Pair (cv.Num 0) (cv.Num 0))) := by cv_eq

/- backend_cv$cv_backend_enc_dec_asm_arch_width_enc -/
theorem eq2_22 (v0 : cv) : backend_cv.cv_backend_enc_dec_asm_arch_width_enc v0 = (backend_cv.cv_num_tree_enc_dec_num_tree_enc (backend_cv.cv_backend_enc_dec_asm_arch_width_enc' v0)) := by cv_eq

/- backend_cv$cv_num_tree_enc_dec_num_enc' -/
theorem eq2_23 (v0 : cv) : backend_cv.cv_num_tree_enc_dec_num_enc' v0 = (cv.Pair v0 (cv.Num 0)) := by cv_eq

/- backend_cv$cv_MAP_num_enc' -/
theorem eq2_24 (v0 : cv) : backend_cv.cv_MAP_num_enc' v0 = (cv_if (cv_ispair v0) (cv.Pair (backend_cv.cv_num_tree_enc_dec_num_enc' (cv_fst v0)) (backend_cv.cv_MAP_num_enc' (cv_snd v0))) (cv.Num 0)) := by cv_eq

/- backend_cv$cv_list_enc'_num_enc' -/
theorem eq2_25 (v0 : cv) : backend_cv.cv_list_enc'_num_enc' v0 = (cv.Pair (cv.Num 0) (backend_cv.cv_MAP_num_enc' v0)) := by cv_eq

/- backend_cv$cv_backend_enc_dec_data_to_word_gc_kind_enc' -/
theorem eq2_26 (v0 : cv) : backend_cv.cv_backend_enc_dec_data_to_word_gc_kind_enc' v0 = (cv_if (cv_ispair v0) (cv.Pair (cv.Num 2) (cv.Pair (backend_cv.cv_list_enc'_num_enc' (cv_snd v0)) (cv.Num 0))) (cv_if (cv_lt (cv.Num 0) v0) (cv.Pair (cv.Num 1) (cv.Num 0)) (cv.Pair (cv.Num 0) (cv.Num 0)))) := by cv_eq

/- backend_cv$cv_backend_enc_dec_data_to_word_gc_kind_enc -/
theorem eq2_27 (v0 : cv) : backend_cv.cv_backend_enc_dec_data_to_word_gc_kind_enc v0 = (backend_cv.cv_num_tree_enc_dec_num_tree_enc (backend_cv.cv_backend_enc_dec_data_to_word_gc_kind_enc' v0)) := by cv_eq

/- backend_cv$cv_backend_enc_dec_data_to_word_config_enc -/
theorem eq2_28 (v0 : cv) : backend_cv.cv_backend_enc_dec_data_to_word_config_enc v0 = (cv.Pair (cv.Num 1) (cv.Pair (backend_cv.cv_num_list_enc_dec_num_enc (backend_cv.cv_data_to_word_recordtype.config.seldef.tag_bits v0)) (cv.Pair (cv.Num 1) (cv.Pair (backend_cv.cv_num_list_enc_dec_num_enc (backend_cv.cv_data_to_word_recordtype.config.seldef.len_bits v0)) (cv.Pair (cv.Num 1) (cv.Pair (backend_cv.cv_num_list_enc_dec_num_enc (backend_cv.cv_data_to_word_recordtype.config.seldef.pad_bits v0)) (cv.Pair (cv.Num 1) (cv.Pair (backend_cv.cv_num_list_enc_dec_num_enc (backend_cv.cv_data_to_word_recordtype.config.seldef.len_size v0)) (cv.Pair (cv.Num 1) (cv.Pair (backend_cv.cv_backend_enc_dec_asm_arch_width_enc (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width v0)) (cv.Pair (cv.Num 1) (cv.Pair (backend_cv.cv_num_list_enc_dec_bool_enc (backend_cv.cv_data_to_word_recordtype.config.seldef.has_div v0)) (cv.Pair (cv.Num 1) (cv.Pair (backend_cv.cv_num_list_enc_dec_bool_enc (backend_cv.cv_data_to_word_recordtype.config.seldef.has_longdiv v0)) (cv.Pair (cv.Num 1) (cv.Pair (backend_cv.cv_num_list_enc_dec_bool_enc (backend_cv.cv_data_to_word_recordtype.config.seldef.has_imul v0)) (cv.Pair (cv.Num 1) (cv.Pair (backend_cv.cv_num_list_enc_dec_bool_enc (backend_cv.cv_data_to_word_recordtype.config.seldef.has_idiv v0)) (cv.Pair (cv.Num 1) (cv.Pair (backend_cv.cv_num_list_enc_dec_bool_enc (backend_cv.cv_data_to_word_recordtype.config.seldef.has_fp_ops v0)) (cv.Pair (cv.Num 1) (cv.Pair (backend_cv.cv_num_list_enc_dec_bool_enc (backend_cv.cv_data_to_word_recordtype.config.seldef.has_fp_tern v0)) (cv.Pair (cv.Num 1) (cv.Pair (backend_cv.cv_num_list_enc_dec_bool_enc (backend_cv.cv_data_to_word_recordtype.config.seldef.be v0)) (cv.Pair (cv.Num 1) (cv.Pair (backend_cv.cv_num_list_enc_dec_bool_enc (backend_cv.cv_data_to_word_recordtype.config.seldef.call_empty_ffi v0)) (backend_cv.cv_backend_enc_dec_data_to_word_gc_kind_enc (backend_cv.cv_data_to_word_recordtype.config.seldef.gc_kind v0)))))))))))))))))))))))))))) := by cv_eq

/- backend_cv$cv_word_to_word_recordtype.config.seldef.reg_alg -/
theorem eq2_29 (v0 : cv) : backend_cv.cv_word_to_word_recordtype.config.seldef.reg_alg v0 = (cv_if (cv_ispair v0) (cv_fst v0) (cv.Num 0)) := by cv_eq

/- backend_cv$cv_option_enc_o_sum_enc_list_enc_ -/
theorem eq2_30 (v0 : cv) : backend_cv.cv_option_enc_o_sum_enc_list_enc_ v0 = (cv_if (cv_ispair v0) (cv.Pair (cv.Num 1) (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 1) (cv.Num 0))) (backend_cv.cv_sum_enc_list_enc_prod_enc_num_ (cv_if (backend_cv.cv_sptree_wf (cv_snd v0)) (cv.Pair (cv.Num 0) (cv_std.cv_toAList (cv_snd v0))) (cv.Pair (cv.Num 1) (cv_snd v0)))))) (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv.Num 0)))) := by cv_eq

/- backend_cv$cv_FOLDR_lam_lam_Append_option_en -/
theorem eq2_31 (v0 v1 : cv) : backend_cv.cv_FOLDR_lam_lam_Append_option_en v0 v1 = (cv_if (cv_ispair v0) (cv.Pair (cv.Num 1) (cv.Pair (backend_cv.cv_option_enc_o_sum_enc_list_enc_ (cv_fst v0)) (backend_cv.cv_FOLDR_lam_lam_Append_option_en (cv_snd v0) v1))) v1) := by cv_eq

/- backend_cv$cv_list_enc_option_enc_o_sum_enc_ -/
theorem eq2_32 (v0 : cv) : backend_cv.cv_list_enc_option_enc_o_sum_enc_ v0 = (cv.Pair (cv.Num 1) (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (HOL.cv_LENGTH v0) (cv.Num 0))) (backend_cv.cv_FOLDR_lam_lam_Append_option_en v0 (cv.Pair (cv.Num 0) (cv.Num 0))))) := by cv_eq

/- backend_cv$cv_backend_enc_dec_word_to_word_config_enc -/
theorem eq2_33 (v0 : cv) : backend_cv.cv_backend_enc_dec_word_to_word_config_enc v0 = (cv.Pair (cv.Num 1) (cv.Pair (backend_cv.cv_num_list_enc_dec_num_enc (backend_cv.cv_word_to_word_recordtype.config.seldef.reg_alg v0)) (backend_cv.cv_list_enc_option_enc_o_sum_enc_ (backend_cv.cv_word_to_word_recordtype.config.seldef.col_oracle v0)))) := by cv_eq

/- backend_cv$cv_word_to_stack_recordtype.config.seldef.bitmaps_length -/
theorem eq2_34 (v0 : cv) : backend_cv.cv_word_to_stack_recordtype.config.seldef.bitmaps_length v0 = (cv_if (cv_ispair v0) (cv_fst v0) (cv.Num 0)) := by cv_eq

/- backend_cv$cv_word_to_stack_recordtype.config.seldef.stack_frame_size -/
theorem eq2_35 (v0 : cv) : backend_cv.cv_word_to_stack_recordtype.config.seldef.stack_frame_size v0 = (cv_if (cv_ispair v0) (cv_snd v0) (cv.Num 0)) := by cv_eq

/- backend_cv$cv_backend_enc_dec_word_to_stack_config_enc -/
theorem eq2_36 (v0 : cv) : backend_cv.cv_backend_enc_dec_word_to_stack_config_enc v0 = (cv.Pair (cv.Num 1) (cv.Pair (backend_cv.cv_num_list_enc_dec_num_enc (backend_cv.cv_word_to_stack_recordtype.config.seldef.bitmaps_length v0)) (backend_cv.cv_sum_enc_list_enc_prod_enc_num_ (cv_if (backend_cv.cv_sptree_wf (backend_cv.cv_word_to_stack_recordtype.config.seldef.stack_frame_size v0)) (cv.Pair (cv.Num 0) (cv_std.cv_toAList (backend_cv.cv_word_to_stack_recordtype.config.seldef.stack_frame_size v0))) (cv.Pair (cv.Num 1) (backend_cv.cv_word_to_stack_recordtype.config.seldef.stack_frame_size v0)))))) := by cv_eq

/- backend_cv$cv_backend_recordtype.config.seldef.word_conf -/
theorem eq2_37 (v0 : cv) : backend_cv.cv_backend_recordtype.config.seldef.word_conf v0 = (cv_if (cv_ispair v0) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd v0)))))) (cv.Num 0)) := by cv_eq

/- backend_cv$cv_num_list_enc_dec_bool_enc -/
theorem eq2_38 (v0 : cv) : backend_cv.cv_num_list_enc_dec_bool_enc v0 = (backend_cv.cv_num_list_enc_dec_num_enc (cv_if v0 (cv.Num 1) (cv.Num 0))) := by cv_eq

/- backend_cv$cv_backend_enc_dec_stack_to_lab_config_enc -/
theorem eq2_39 (v0 : cv) : backend_cv.cv_backend_enc_dec_stack_to_lab_config_enc v0 = (cv.Pair (cv.Num 1) (cv.Pair (backend_cv.cv_sum_enc_list_enc_prod_enc_num_ (cv_if (backend_cv.cv_sptree_wf (backend_cv.cv_stack_to_lab_recordtype.config.seldef.reg_names v0)) (cv.Pair (cv.Num 0) (cv_std.cv_toAList (backend_cv.cv_stack_to_lab_recordtype.config.seldef.reg_names v0))) (cv.Pair (cv.Num 1) (backend_cv.cv_stack_to_lab_recordtype.config.seldef.reg_names v0)))) (cv.Pair (cv.Num 1) (cv.Pair (backend_cv.cv_num_list_enc_dec_bool_enc (backend_cv.cv_stack_to_lab_recordtype.config.seldef.jump v0)) (backend_cv.cv_num_list_enc_dec_bool_enc (backend_cv.cv_stack_to_lab_recordtype.config.seldef.perf_calls v0)))))) := by cv_eq

/- backend_cv$cv_spt_enc'_o_sum_enc_list_enc_pr -/
theorem eq2_40 (v0 : cv) : backend_cv.cv_spt_enc'_o_sum_enc_list_enc_pr v0 = (cv_if (cv_ispair v0) (cv_if (cv_lt (cv.Num 1) (cv_fst v0)) (cv_if (cv_lt (cv.Num 2) (cv_fst v0)) (cv.Pair (cv.Num 1) (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 3) (cv.Num 0))) (cv.Pair (cv.Num 1) (cv.Pair (backend_cv.cv_spt_enc'_o_sum_enc_list_enc_pr (cv_fst (cv_snd v0))) (cv.Pair (cv.Num 1) (cv.Pair (backend_cv.cv_sum_enc_list_enc_prod_enc_num_ (cv_if (backend_cv.cv_sptree_wf (cv_fst (cv_snd (cv_snd v0)))) (cv.Pair (cv.Num 0) (cv_std.cv_toAList (cv_fst (cv_snd (cv_snd v0))))) (cv.Pair (cv.Num 1) (cv_fst (cv_snd (cv_snd v0)))))) (backend_cv.cv_spt_enc'_o_sum_enc_list_enc_pr (cv_snd (cv_snd (cv_snd v0)))))))))) (cv.Pair (cv.Num 1) (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 2) (cv.Num 0))) (cv.Pair (cv.Num 1) (cv.Pair (backend_cv.cv_spt_enc'_o_sum_enc_list_enc_pr (cv_fst (cv_snd v0))) (backend_cv.cv_spt_enc'_o_sum_enc_list_enc_pr (cv_snd (cv_snd v0)))))))) (cv.Pair (cv.Num 1) (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 1) (cv.Num 0))) (backend_cv.cv_sum_enc_list_enc_prod_enc_num_ (cv_if (backend_cv.cv_sptree_wf (cv_snd v0)) (cv.Pair (cv.Num 0) (cv_std.cv_toAList (cv_snd v0))) (cv.Pair (cv.Num 1) (cv_snd v0))))))) (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv.Num 0)))) := by cv_eq

/- backend_cv$cv_prod_enc_num_enc_spt_enc'_o_su -/
theorem eq2_41 (v0 : cv) : backend_cv.cv_prod_enc_num_enc_spt_enc'_o_su v0 = (cv_if (cv_ispair v0) (cv.Pair (cv.Num 1) (cv.Pair (backend_cv.cv_num_list_enc_dec_num_enc (cv_fst v0)) (backend_cv.cv_spt_enc'_o_sum_enc_list_enc_pr (cv_snd v0)))) (cv.Num 0)) := by cv_eq

/- backend_cv$cv_spt_enc''_o_sum_enc_list_enc_p -/
theorem eq2_42 (v0 : cv) : backend_cv.cv_spt_enc''_o_sum_enc_list_enc_p v0 = (backend_cv.cv_prod_enc_num_enc_spt_enc'_o_su (cv.Pair (backend_cv.cv_num_list_enc_dec_spt_depth v0) v0)) := by cv_eq

/- backend_cv$cv_spt_enc'_num_enc -/
theorem eq2_43 (v0 : cv) : backend_cv.cv_spt_enc'_num_enc v0 = (cv_if (cv_ispair v0) (cv_if (cv_lt (cv.Num 1) (cv_fst v0)) (cv_if (cv_lt (cv.Num 2) (cv_fst v0)) (cv.Pair (cv.Num 1) (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 3) (cv.Num 0))) (cv.Pair (cv.Num 1) (cv.Pair (backend_cv.cv_spt_enc'_num_enc (cv_fst (cv_snd v0))) (cv.Pair (cv.Num 1) (cv.Pair (backend_cv.cv_num_list_enc_dec_num_enc (cv_fst (cv_snd (cv_snd v0)))) (backend_cv.cv_spt_enc'_num_enc (cv_snd (cv_snd (cv_snd v0)))))))))) (cv.Pair (cv.Num 1) (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 2) (cv.Num 0))) (cv.Pair (cv.Num 1) (cv.Pair (backend_cv.cv_spt_enc'_num_enc (cv_fst (cv_snd v0))) (backend_cv.cv_spt_enc'_num_enc (cv_snd (cv_snd v0)))))))) (cv.Pair (cv.Num 1) (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 1) (cv.Num 0))) (backend_cv.cv_num_list_enc_dec_num_enc (cv_snd v0))))) (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv.Num 0)))) := by cv_eq

/- backend_cv$cv_prod_enc_num_enc_spt_enc'_num_ -/
theorem eq2_44 (v0 : cv) : backend_cv.cv_prod_enc_num_enc_spt_enc'_num_ v0 = (cv_if (cv_ispair v0) (cv.Pair (cv.Num 1) (cv.Pair (backend_cv.cv_num_list_enc_dec_num_enc (cv_fst v0)) (backend_cv.cv_spt_enc'_num_enc (cv_snd v0)))) (cv.Num 0)) := by cv_eq

/- backend_cv$cv_num_list_enc_dec_spt_depth -/
theorem eq2_45 (v0 : cv) : backend_cv.cv_num_list_enc_dec_spt_depth v0 = (cv_if (cv_ispair v0) (cv_if (cv_lt (cv.Num 1) (cv_fst v0)) (cv_if (cv_lt (cv.Num 2) (cv_fst v0)) (cv_add (HOL.cv_max (backend_cv.cv_num_list_enc_dec_spt_depth (cv_fst (cv_snd v0))) (backend_cv.cv_num_list_enc_dec_spt_depth (cv_snd (cv_snd (cv_snd v0))))) (cv.Num 1)) (cv_add (HOL.cv_max (backend_cv.cv_num_list_enc_dec_spt_depth (cv_fst (cv_snd v0))) (backend_cv.cv_num_list_enc_dec_spt_depth (cv_snd (cv_snd v0)))) (cv.Num 1))) (cv.Num 0)) (cv.Num 0)) := by cv_eq

/- backend_cv$cv_spt_enc''_num_enc -/
theorem eq2_46 (v0 : cv) : backend_cv.cv_spt_enc''_num_enc v0 = (backend_cv.cv_prod_enc_num_enc_spt_enc'_num_ (cv.Pair (backend_cv.cv_num_list_enc_dec_spt_depth v0) v0)) := by cv_eq

/- backend_cv$cv_FOLDR_lam_lam_Append_prod_enc_ -/
theorem eq2_47 (v0 v1 : cv) : backend_cv.cv_FOLDR_lam_lam_Append_prod_enc_ v0 v1 = (cv_if (cv_ispair v0) (cv.Pair (cv.Num 1) (cv.Pair (backend_cv.cv_prod_enc_num_enc_num_enc (cv_fst v0)) (backend_cv.cv_FOLDR_lam_lam_Append_prod_enc_ (cv_snd v0) v1))) v1) := by cv_eq

/- backend_cv$cv_list_enc_prod_enc_num_enc_num_ -/
theorem eq2_48 (v0 : cv) : backend_cv.cv_list_enc_prod_enc_num_enc_num_ v0 = (cv.Pair (cv.Num 1) (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (HOL.cv_LENGTH v0) (cv.Num 0))) (backend_cv.cv_FOLDR_lam_lam_Append_prod_enc_ v0 (cv.Pair (cv.Num 0) (cv.Num 0))))) := by cv_eq

/- backend_cv$cv_sum_enc_list_enc_prod_enc_num_ -/
theorem eq2_49 (v0 : cv) : backend_cv.cv_sum_enc_list_enc_prod_enc_num_ v0 = (cv_if (cv_lt (cv.Num 0) (cv_fst v0)) (cv.Pair (cv.Num 1) (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 1) (cv.Num 0))) (backend_cv.cv_spt_enc''_num_enc (cv_snd v0)))) (cv_if (cv_ispair v0) (cv.Pair (cv.Num 1) (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv.Num 0))) (backend_cv.cv_list_enc_prod_enc_num_enc_num_ (cv_snd v0)))) (cv.Num 0))) := by cv_eq

/- backend_cv$cv_prod_enc_num_enc_o_sum_enc_lis -/
theorem eq2_50 (v0 : cv) : backend_cv.cv_prod_enc_num_enc_o_sum_enc_lis v0 = (cv_if (cv_ispair v0) (cv.Pair (cv.Num 1) (cv.Pair (backend_cv.cv_num_list_enc_dec_num_enc (cv_fst v0)) (backend_cv.cv_sum_enc_list_enc_prod_enc_num_ (cv_if (backend_cv.cv_sptree_wf (cv_snd v0)) (cv.Pair (cv.Num 0) (cv_std.cv_toAList (cv_snd v0))) (cv.Pair (cv.Num 1) (cv_snd v0)))))) (cv.Num 0)) := by cv_eq

/- backend_cv$cv_FOLDR_lam_lam_Append_prod_enc__2 -/
theorem eq2_51 (v0 v1 : cv) : backend_cv.cv_FOLDR_lam_lam_Append_prod_enc__2 v0 v1 = (cv_if (cv_ispair v0) (cv.Pair (cv.Num 1) (cv.Pair (backend_cv.cv_prod_enc_num_enc_o_sum_enc_lis (cv_fst v0)) (backend_cv.cv_FOLDR_lam_lam_Append_prod_enc__2 (cv_snd v0) v1))) v1) := by cv_eq

/- backend_cv$cv_list_enc_prod_enc_num_enc_o_su -/
theorem eq2_52 (v0 : cv) : backend_cv.cv_list_enc_prod_enc_num_enc_o_su v0 = (cv.Pair (cv.Num 1) (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (HOL.cv_LENGTH v0) (cv.Num 0))) (backend_cv.cv_FOLDR_lam_lam_Append_prod_enc__2 v0 (cv.Pair (cv.Num 0) (cv.Num 0))))) := by cv_eq

/- backend_cv$cv_sum_enc_list_enc_prod_enc_num__2 -/
theorem eq2_53 (v0 : cv) : backend_cv.cv_sum_enc_list_enc_prod_enc_num__2 v0 = (cv_if (cv_lt (cv.Num 0) (cv_fst v0)) (cv.Pair (cv.Num 1) (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 1) (cv.Num 0))) (backend_cv.cv_spt_enc''_o_sum_enc_list_enc_p (cv_snd v0)))) (cv_if (cv_ispair v0) (cv.Pair (cv.Num 1) (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv.Num 0))) (backend_cv.cv_list_enc_prod_enc_num_enc_o_su (cv_snd v0)))) (cv.Num 0))) := by cv_eq

/- backend_cv$cv_sptree_wf -/
theorem eq2_54 (v0 : cv) : backend_cv.cv_sptree_wf v0 = (cv_if (cv_ispair v0) (cv_if (cv_lt (cv.Num 1) (cv_fst v0)) (cv_if (cv_lt (cv.Num 2) (cv_fst v0)) (cv_if (backend_cv.cv_sptree_wf (cv_fst (cv_snd v0))) (cv_if (backend_cv.cv_sptree_wf (cv_snd (cv_snd (cv_snd v0)))) (cv_sub (cv.Num 1) (cv_if (cv_eq (cv_fst (cv_snd v0)) (cv.Num 0)) (cv_eq (cv_snd (cv_snd (cv_snd v0))) (cv.Num 0)) (cv.Num 0))) (cv.Num 0)) (cv.Num 0)) (cv_if (backend_cv.cv_sptree_wf (cv_fst (cv_snd v0))) (cv_if (backend_cv.cv_sptree_wf (cv_snd (cv_snd v0))) (cv_sub (cv.Num 1) (cv_if (cv_eq (cv_fst (cv_snd v0)) (cv.Num 0)) (cv_eq (cv_snd (cv_snd v0)) (cv.Num 0)) (cv.Num 0))) (cv.Num 0)) (cv.Num 0))) (cv.Num 1)) (cv.Num 1)) := by cv_eq

/- backend_cv$cv_backend_enc_dec_ffi_shmem_op_enc' -/
theorem eq2_55 (v0 : cv) : backend_cv.cv_backend_enc_dec_ffi_shmem_op_enc' v0 = (cv_if (cv_lt (cv.Num 0) v0) (cv.Pair (cv.Num 1) (cv.Num 0)) (cv.Pair (cv.Num 0) (cv.Num 0))) := by cv_eq

/- backend_cv$cv_num_tree_enc_dec_chr_enc' -/
theorem eq2_56 (v0 : cv) : backend_cv.cv_num_tree_enc_dec_chr_enc' v0 = (cv.Pair v0 (cv.Num 0)) := by cv_eq

/- backend_cv$cv_MAP_chr_enc' -/
theorem eq2_57 (v0 : cv) : backend_cv.cv_MAP_chr_enc' v0 = (cv_if (cv_ispair v0) (cv.Pair (backend_cv.cv_num_tree_enc_dec_chr_enc' (cv_fst v0)) (backend_cv.cv_MAP_chr_enc' (cv_snd v0))) (cv.Num 0)) := by cv_eq

/- backend_cv$cv_list_enc'_chr_enc' -/
theorem eq2_58 (v0 : cv) : backend_cv.cv_list_enc'_chr_enc' v0 = (cv.Pair (cv.Num 0) (backend_cv.cv_MAP_chr_enc' v0)) := by cv_eq

/- backend_cv$cv_backend_enc_dec_mlstring_enc' -/
theorem eq2_59 (v0 : cv) : backend_cv.cv_backend_enc_dec_mlstring_enc' v0 = (cv_if (cv_ispair v0) (cv.Pair (cv.Num 0) (cv.Pair (backend_cv.cv_list_enc'_chr_enc' (cv_snd v0)) (cv.Num 0))) (cv.Num 0)) := by cv_eq

/- backend_cv$cv_backend_enc_dec_ffi_ffiname_enc' -/
theorem eq2_60 (v0 : cv) : backend_cv.cv_backend_enc_dec_ffi_ffiname_enc' v0 = (cv_if (cv_lt (cv.Num 0) (cv_fst v0)) (cv.Pair (cv.Num 1) (cv.Pair (backend_cv.cv_backend_enc_dec_ffi_shmem_op_enc' (cv_snd v0)) (cv.Num 0))) (cv_if (cv_ispair v0) (cv.Pair (cv.Num 0) (cv.Pair (backend_cv.cv_backend_enc_dec_mlstring_enc' (cv_snd v0)) (cv.Num 0))) (cv.Num 0))) := by cv_eq

/- backend_cv$cv_backend_enc_dec_ffi_ffiname_enc -/
theorem eq2_61 (v0 : cv) : backend_cv.cv_backend_enc_dec_ffi_ffiname_enc v0 = (backend_cv.cv_num_tree_enc_dec_num_tree_enc (backend_cv.cv_backend_enc_dec_ffi_ffiname_enc' v0)) := by cv_eq

/- backend_cv$cv_FOLDR_lam_lam_Append_ffi_ffina -/
theorem eq2_62 (v0 v1 : cv) : backend_cv.cv_FOLDR_lam_lam_Append_ffi_ffina v0 v1 = (cv_if (cv_ispair v0) (cv.Pair (cv.Num 1) (cv.Pair (backend_cv.cv_backend_enc_dec_ffi_ffiname_enc (cv_fst v0)) (backend_cv.cv_FOLDR_lam_lam_Append_ffi_ffina (cv_snd v0) v1))) v1) := by cv_eq

/- backend_cv$cv_list_enc_ffi_ffiname_enc -/
theorem eq2_63 (v0 : cv) : backend_cv.cv_list_enc_ffi_ffiname_enc v0 = (cv.Pair (cv.Num 1) (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (HOL.cv_LENGTH v0) (cv.Num 0))) (backend_cv.cv_FOLDR_lam_lam_Append_ffi_ffina v0 (cv.Pair (cv.Num 0) (cv.Num 0))))) := by cv_eq

theorem ok2 : ∀ i a, F 2 i a = (code2.getD i (.num 0)).den F a
  | 0, a => eq2_0 (arg a 0)
  | 1, a => eq2_1 (arg a 0)
  | 2, a => eq2_2 (arg a 0)
  | 3, a => eq2_3 (arg a 0)
  | 4, a => eq2_4 (arg a 0)
  | 5, a => eq2_5 (arg a 0)
  | 6, a => eq2_6 (arg a 0)
  | 7, a => eq2_7 (arg a 0)
  | 8, a => eq2_8 (arg a 0)
  | 9, a => eq2_9 (arg a 0)
  | 10, a => eq2_10 (arg a 0)
  | 11, a => eq2_11 (arg a 0)
  | 12, a => eq2_12 (arg a 0)
  | 13, a => eq2_13 (arg a 0)
  | 14, a => eq2_14 (arg a 0)
  | 15, a => eq2_15 (arg a 0)
  | 16, a => eq2_16 (arg a 0) (arg a 1)
  | 17, a => eq2_17 (arg a 0)
  | 18, a => eq2_18 (arg a 0)
  | 19, a => eq2_19 (arg a 0)
  | 20, a => eq2_20 (arg a 0)
  | 21, a => eq2_21 (arg a 0)
  | 22, a => eq2_22 (arg a 0)
  | 23, a => eq2_23 (arg a 0)
  | 24, a => eq2_24 (arg a 0)
  | 25, a => eq2_25 (arg a 0)
  | 26, a => eq2_26 (arg a 0)
  | 27, a => eq2_27 (arg a 0)
  | 28, a => eq2_28 (arg a 0)
  | 29, a => eq2_29 (arg a 0)
  | 30, a => eq2_30 (arg a 0)
  | 31, a => eq2_31 (arg a 0) (arg a 1)
  | 32, a => eq2_32 (arg a 0)
  | 33, a => eq2_33 (arg a 0)
  | 34, a => eq2_34 (arg a 0)
  | 35, a => eq2_35 (arg a 0)
  | 36, a => eq2_36 (arg a 0)
  | 37, a => eq2_37 (arg a 0)
  | 38, a => eq2_38 (arg a 0)
  | 39, a => eq2_39 (arg a 0)
  | 40, a => eq2_40 (arg a 0)
  | 41, a => eq2_41 (arg a 0)
  | 42, a => eq2_42 (arg a 0)
  | 43, a => eq2_43 (arg a 0)
  | 44, a => eq2_44 (arg a 0)
  | 45, a => eq2_45 (arg a 0)
  | 46, a => eq2_46 (arg a 0)
  | 47, a => eq2_47 (arg a 0) (arg a 1)
  | 48, a => eq2_48 (arg a 0)
  | 49, a => eq2_49 (arg a 0)
  | 50, a => eq2_50 (arg a 0)
  | 51, a => eq2_51 (arg a 0) (arg a 1)
  | 52, a => eq2_52 (arg a 0)
  | 53, a => eq2_53 (arg a 0)
  | 54, a => eq2_54 (arg a 0)
  | 55, a => eq2_55 (arg a 0)
  | 56, a => eq2_56 (arg a 0)
  | 57, a => eq2_57 (arg a 0)
  | 58, a => eq2_58 (arg a 0)
  | 59, a => eq2_59 (arg a 0)
  | 60, a => eq2_60 (arg a 0)
  | 61, a => eq2_61 (arg a 0)
  | 62, a => eq2_62 (arg a 0) (arg a 1)
  | 63, a => eq2_63 (arg a 0)
  | _ + 64, _ => rfl

end CvNative
