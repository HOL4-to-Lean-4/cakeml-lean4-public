import CakeML.CvTranslator.Generated.CvStd
import CakeML.Basis.ListProgSaved
import CakeML.CvTranslator.FmapCv
noncomputable section
open Classical
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

namespace fmap_cv
open HOL


/- HOL4: ∀cv_m.
    cv_test cv_m =
    cv$Pair (cv_ALOOKUP cv_m (cv$Pair (cv$Num 104) (cv$Pair (cv$Num 105) (cv$Num 0))))
      (cv_str_insert cv_m (cv$Pair (cv$Num 104) (cv$Pair (cv$Num 111) (cv$Num 0))) (cv$Num 5)) -/
def cv_test (cv_m : cv) : cv :=
  cv.Pair (cv_ALOOKUP cv_m (cv.Pair (cv.Num 104) (cv.Pair (cv.Num 105) (cv.Num 0))))
    (cv_str_insert cv_m (cv.Pair (cv.Num 104) (cv.Pair (cv.Num 111) (cv.Num 0))) (cv.Num 5))

end fmap_cv
