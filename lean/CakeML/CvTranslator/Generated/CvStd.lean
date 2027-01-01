import CakeML.CvTranslator.Generated.CvPrim
import CakeML.Basis.ListProgSaved
import CakeML.CvTranslator.CvStd
noncomputable section
open Classical
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

namespace cv_std
open HOL


/- HOL4: ∀cv_n cv_v.
    cv_oEL cv_n cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_lt (cv$Num 0) cv_n) (cv_oEL (cv_sub cv_n (cv$Num 1)) (cv_snd cv_v)) (cv$Pair (cv$Num 1) (cv_fst cv_v)))
      (cv$Num 0) -/
def cv_oEL (cv_n : cv) (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_lt (cv.Num 0) cv_n) (cv_oEL (cv_sub cv_n (cv.Num 1)) (cv_snd cv_v)) (cv.Pair (cv.Num 1) (cv_fst cv_v)))
    (cv.Num 0)

/- HOL4: ∀cv_n.
    cv_lrnext cv_n =
    cv_if (cv_lt (cv$Num 0) cv_n) (cv_mul (cv$Num 2) (cv_lrnext (cv_div (cv_sub cv_n (cv$Num 1)) (cv$Num 2))))
      (cv$Num 1) -/
def cv_lrnext (cv_n : cv) : cv :=
  cv_if (cv_lt (cv.Num 0) cv_n) (cv_mul (cv.Num 2) (cv_lrnext (cv_div (cv_sub cv_n (cv.Num 1)) (cv.Num 2)))) (cv.Num 1)

/- HOL4: ∀cv_v cv_i cv_acc.
    cv_toAList_foldi cv_i cv_acc cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
         (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v))
            (let
               cv0 = cv_lrnext cv_i
             in
               cv_toAList_foldi (cv_add cv_i cv0)
                 (cv$Pair (cv$Pair cv_i (cv_fst (cv_snd (cv_snd cv_v))))
                    (cv_toAList_foldi (cv_add cv_i (cv_mul (cv$Num 2) cv0)) cv_acc (cv_fst (cv_snd cv_v))))
                 (cv_snd (cv_snd (cv_snd cv_v))))
            (let
               cv0 = cv_lrnext cv_i
             in
               cv_toAList_foldi (cv_add cv_i cv0)
                 (cv_toAList_foldi (cv_add cv_i (cv_mul (cv$Num 2) cv0)) cv_acc (cv_fst (cv_snd cv_v)))
                 (cv_snd (cv_snd cv_v)))) (cv$Pair (cv$Pair cv_i (cv_snd cv_v)) cv_acc)) cv_acc -/
def cv_toAList_foldi (cv_i : cv) (cv_acc : cv) (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_lt (cv.Num 1) (cv_fst cv_v))
      (cv_if (cv_lt (cv.Num 2) (cv_fst cv_v))
        (let cv0 := cv_lrnext cv_i;
        cv_toAList_foldi (cv_add cv_i cv0)
          (cv.Pair (cv.Pair cv_i (cv_fst (cv_snd (cv_snd cv_v))))
            (cv_toAList_foldi (cv_add cv_i (cv_mul (cv.Num 2) cv0)) cv_acc (cv_fst (cv_snd cv_v))))
          (cv_snd (cv_snd (cv_snd cv_v))))
        (let cv0 := cv_lrnext cv_i;
        cv_toAList_foldi (cv_add cv_i cv0)
          (cv_toAList_foldi (cv_add cv_i (cv_mul (cv.Num 2) cv0)) cv_acc (cv_fst (cv_snd cv_v)))
          (cv_snd (cv_snd cv_v))))
      (cv.Pair (cv.Pair cv_i (cv_snd cv_v)) cv_acc))
    cv_acc

/- HOL4: ∀cv_x. cv_toAList cv_x = cv_toAList_foldi (cv$Num 0) (cv$Num 0) cv_x -/
def cv_toAList (cv_x : cv) : cv := cv_toAList_foldi (cv.Num 0) (cv.Num 0) cv_x

/- HOL4: ∀cv_v0 cv_v.
    cv_mk_BN cv_v0 cv_v =
    (let
       cv0 = cv$Pair cv_v0 cv_v
     in
       cv_if (cv_ispair cv0)
         (cv_if (cv_ispair (cv_fst cv0))
            (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_fst cv0)))
               (cv_if (cv_lt (cv$Num 2) (cv_fst (cv_fst cv0)))
                  (cv$Pair (cv$Num 2)
                     (cv$Pair
                        (cv$Pair (cv$Num 3)
                           (cv$Pair (cv_fst (cv_snd (cv_fst cv0)))
                              (cv$Pair (cv_fst (cv_snd (cv_snd (cv_fst cv0)))) (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))))
                        (cv_snd cv0)))
                  (cv$Pair (cv$Num 2)
                     (cv$Pair
                        (cv$Pair (cv$Num 2) (cv$Pair (cv_fst (cv_snd (cv_fst cv0))) (cv_snd (cv_snd (cv_fst cv0)))))
                        (cv_snd cv0))))
               (cv$Pair (cv$Num 2) (cv$Pair (cv$Pair (cv$Num 1) (cv_snd (cv_fst cv0))) (cv_snd cv0))))
            (cv_if (cv_ispair (cv_snd cv0))
               (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_snd cv0)))
                  (cv_if (cv_lt (cv$Num 2) (cv_fst (cv_snd cv0)))
                     (cv$Pair (cv$Num 2)
                        (cv$Pair (cv$Num 0)
                           (cv$Pair (cv$Num 3)
                              (cv$Pair (cv_fst (cv_snd (cv_snd cv0)))
                                 (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv0))))
                                    (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))))))
                     (cv$Pair (cv$Num 2)
                        (cv$Pair (cv$Num 0)
                           (cv$Pair (cv$Num 2) (cv$Pair (cv_fst (cv_snd (cv_snd cv0))) (cv_snd (cv_snd (cv_snd cv0))))))))
                  (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 1) (cv_snd (cv_snd cv0)))))) (cv$Num 0)))
         (cv$Num 0)) -/
def cv_mk_BN (cv_v0 : cv) (cv_v : cv) : cv :=
  let cv0 := cv.Pair cv_v0 cv_v;
  cv_if (cv_ispair cv0)
    (cv_if (cv_ispair (cv_fst cv0))
      (cv_if (cv_lt (cv.Num 1) (cv_fst (cv_fst cv0)))
        (cv_if (cv_lt (cv.Num 2) (cv_fst (cv_fst cv0)))
          (cv.Pair (cv.Num 2)
            (cv.Pair
              (cv.Pair (cv.Num 3)
                (cv.Pair (cv_fst (cv_snd (cv_fst cv0)))
                  (cv.Pair (cv_fst (cv_snd (cv_snd (cv_fst cv0)))) (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))))
              (cv_snd cv0)))
          (cv.Pair (cv.Num 2)
            (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv_fst (cv_snd (cv_fst cv0))) (cv_snd (cv_snd (cv_fst cv0)))))
              (cv_snd cv0))))
        (cv.Pair (cv.Num 2) (cv.Pair (cv.Pair (cv.Num 1) (cv_snd (cv_fst cv0))) (cv_snd cv0))))
      (cv_if (cv_ispair (cv_snd cv0))
        (cv_if (cv_lt (cv.Num 1) (cv_fst (cv_snd cv0)))
          (cv_if (cv_lt (cv.Num 2) (cv_fst (cv_snd cv0)))
            (cv.Pair (cv.Num 2)
              (cv.Pair (cv.Num 0)
                (cv.Pair (cv.Num 3)
                  (cv.Pair (cv_fst (cv_snd (cv_snd cv0)))
                    (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv0)))) (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))))))
            (cv.Pair (cv.Num 2)
              (cv.Pair (cv.Num 0)
                (cv.Pair (cv.Num 2) (cv.Pair (cv_fst (cv_snd (cv_snd cv0))) (cv_snd (cv_snd (cv_snd cv0))))))))
          (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 1) (cv_snd (cv_snd cv0))))))
        (cv.Num 0)))
    (cv.Num 0)

/- HOL4: ∀cv_v0 cv_x cv_v.
    cv_mk_BS cv_v0 cv_x cv_v =
    (let
       cv0 = cv$Pair cv_v0 cv_v
     in
       cv_if (cv_ispair cv0)
         (cv_if (cv_ispair (cv_fst cv0))
            (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_fst cv0)))
               (cv_if (cv_lt (cv$Num 2) (cv_fst (cv_fst cv0)))
                  (cv_if (cv_ispair (cv_snd cv0))
                     (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_snd cv0)))
                        (cv_if (cv_lt (cv$Num 2) (cv_fst (cv_snd cv0)))
                           (cv$Pair (cv$Num 3)
                              (cv$Pair
                                 (cv$Pair (cv$Num 3)
                                    (cv$Pair (cv_fst (cv_snd (cv_fst cv0)))
                                       (cv$Pair (cv_fst (cv_snd (cv_snd (cv_fst cv0))))
                                          (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))))
                                 (cv$Pair cv_x
                                    (cv$Pair (cv$Num 3)
                                       (cv$Pair (cv_fst (cv_snd (cv_snd cv0)))
                                          (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv0))))
                                             (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))))))
                           (cv$Pair (cv$Num 3)
                              (cv$Pair
                                 (cv$Pair (cv$Num 3)
                                    (cv$Pair (cv_fst (cv_snd (cv_fst cv0)))
                                       (cv$Pair (cv_fst (cv_snd (cv_snd (cv_fst cv0))))
                                          (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))))
                                 (cv$Pair cv_x
                                    (cv$Pair (cv$Num 2)
                                       (cv$Pair (cv_fst (cv_snd (cv_snd cv0))) (cv_snd (cv_snd (cv_snd cv0)))))))))
                        (cv$Pair (cv$Num 3)
                           (cv$Pair
                              (cv$Pair (cv$Num 3)
                                 (cv$Pair (cv_fst (cv_snd (cv_fst cv0)))
                                    (cv$Pair (cv_fst (cv_snd (cv_snd (cv_fst cv0))))
                                       (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))))
                              (cv$Pair cv_x (cv$Pair (cv$Num 1) (cv_snd (cv_snd cv0)))))))
                     (cv$Pair (cv$Num 3)
                        (cv$Pair
                           (cv$Pair (cv$Num 3)
                              (cv$Pair (cv_fst (cv_snd (cv_fst cv0)))
                                 (cv$Pair (cv_fst (cv_snd (cv_snd (cv_fst cv0))))
                                    (cv_snd (cv_snd (cv_snd (cv_fst cv0))))))) (cv$Pair cv_x (cv$Num 0)))))
                  (cv_if (cv_ispair (cv_snd cv0))
                     (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_snd cv0)))
                        (cv_if (cv_lt (cv$Num 2) (cv_fst (cv_snd cv0)))
                           (cv$Pair (cv$Num 3)
                              (cv$Pair
                                 (cv$Pair (cv$Num 2)
                                    (cv$Pair (cv_fst (cv_snd (cv_fst cv0))) (cv_snd (cv_snd (cv_fst cv0)))))
                                 (cv$Pair cv_x
                                    (cv$Pair (cv$Num 3)
                                       (cv$Pair (cv_fst (cv_snd (cv_snd cv0)))
                                          (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv0))))
                                             (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))))))
                           (cv$Pair (cv$Num 3)
                              (cv$Pair
                                 (cv$Pair (cv$Num 2)
                                    (cv$Pair (cv_fst (cv_snd (cv_fst cv0))) (cv_snd (cv_snd (cv_fst cv0)))))
                                 (cv$Pair cv_x
                                    (cv$Pair (cv$Num 2)
                                       (cv$Pair (cv_fst (cv_snd (cv_snd cv0))) (cv_snd (cv_snd (cv_snd cv0)))))))))
                        (cv$Pair (cv$Num 3)
                           (cv$Pair
                              (cv$Pair (cv$Num 2)
                                 (cv$Pair (cv_fst (cv_snd (cv_fst cv0))) (cv_snd (cv_snd (cv_fst cv0)))))
                              (cv$Pair cv_x (cv$Pair (cv$Num 1) (cv_snd (cv_snd cv0)))))))
                     (cv$Pair (cv$Num 3)
                        (cv$Pair
                           (cv$Pair (cv$Num 2) (cv$Pair (cv_fst (cv_snd (cv_fst cv0))) (cv_snd (cv_snd (cv_fst cv0)))))
                           (cv$Pair cv_x (cv$Num 0))))))
               (cv_if (cv_ispair (cv_snd cv0))
                  (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_snd cv0)))
                     (cv_if (cv_lt (cv$Num 2) (cv_fst (cv_snd cv0)))
                        (cv$Pair (cv$Num 3)
                           (cv$Pair (cv$Pair (cv$Num 1) (cv_snd (cv_fst cv0)))
                              (cv$Pair cv_x
                                 (cv$Pair (cv$Num 3)
                                    (cv$Pair (cv_fst (cv_snd (cv_snd cv0)))
                                       (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv0))))
                                          (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))))))
                        (cv$Pair (cv$Num 3)
                           (cv$Pair (cv$Pair (cv$Num 1) (cv_snd (cv_fst cv0)))
                              (cv$Pair cv_x
                                 (cv$Pair (cv$Num 2)
                                    (cv$Pair (cv_fst (cv_snd (cv_snd cv0))) (cv_snd (cv_snd (cv_snd cv0)))))))))
                     (cv$Pair (cv$Num 3)
                        (cv$Pair (cv$Pair (cv$Num 1) (cv_snd (cv_fst cv0)))
                           (cv$Pair cv_x (cv$Pair (cv$Num 1) (cv_snd (cv_snd cv0)))))))
                  (cv$Pair (cv$Num 3) (cv$Pair (cv$Pair (cv$Num 1) (cv_snd (cv_fst cv0))) (cv$Pair cv_x (cv$Num 0))))))
            (cv_if (cv_ispair (cv_snd cv0))
               (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_snd cv0)))
                  (cv_if (cv_lt (cv$Num 2) (cv_fst (cv_snd cv0)))
                     (cv$Pair (cv$Num 3)
                        (cv$Pair (cv$Num 0)
                           (cv$Pair cv_x
                              (cv$Pair (cv$Num 3)
                                 (cv$Pair (cv_fst (cv_snd (cv_snd cv0)))
                                    (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv0))))
                                       (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))))))
                     (cv$Pair (cv$Num 3)
                        (cv$Pair (cv$Num 0)
                           (cv$Pair cv_x
                              (cv$Pair (cv$Num 2)
                                 (cv$Pair (cv_fst (cv_snd (cv_snd cv0))) (cv_snd (cv_snd (cv_snd cv0)))))))))
                  (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 0) (cv$Pair cv_x (cv$Pair (cv$Num 1) (cv_snd (cv_snd cv0)))))))
               (cv$Pair (cv$Num 1) cv_x))) (cv$Num 0)) -/
def cv_mk_BS (cv_v0 : cv) (cv_x : cv) (cv_v : cv) : cv :=
  let cv0 := cv.Pair cv_v0 cv_v;
  cv_if (cv_ispair cv0)
    (cv_if (cv_ispair (cv_fst cv0))
      (cv_if (cv_lt (cv.Num 1) (cv_fst (cv_fst cv0)))
        (cv_if (cv_lt (cv.Num 2) (cv_fst (cv_fst cv0)))
          (cv_if (cv_ispair (cv_snd cv0))
            (cv_if (cv_lt (cv.Num 1) (cv_fst (cv_snd cv0)))
              (cv_if (cv_lt (cv.Num 2) (cv_fst (cv_snd cv0)))
                (cv.Pair (cv.Num 3)
                  (cv.Pair
                    (cv.Pair (cv.Num 3)
                      (cv.Pair (cv_fst (cv_snd (cv_fst cv0)))
                        (cv.Pair (cv_fst (cv_snd (cv_snd (cv_fst cv0)))) (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))))
                    (cv.Pair cv_x
                      (cv.Pair (cv.Num 3)
                        (cv.Pair (cv_fst (cv_snd (cv_snd cv0)))
                          (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv0)))) (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))))))
                (cv.Pair (cv.Num 3)
                  (cv.Pair
                    (cv.Pair (cv.Num 3)
                      (cv.Pair (cv_fst (cv_snd (cv_fst cv0)))
                        (cv.Pair (cv_fst (cv_snd (cv_snd (cv_fst cv0)))) (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))))
                    (cv.Pair cv_x
                      (cv.Pair (cv.Num 2) (cv.Pair (cv_fst (cv_snd (cv_snd cv0))) (cv_snd (cv_snd (cv_snd cv0)))))))))
              (cv.Pair (cv.Num 3)
                (cv.Pair
                  (cv.Pair (cv.Num 3)
                    (cv.Pair (cv_fst (cv_snd (cv_fst cv0)))
                      (cv.Pair (cv_fst (cv_snd (cv_snd (cv_fst cv0)))) (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))))
                  (cv.Pair cv_x (cv.Pair (cv.Num 1) (cv_snd (cv_snd cv0)))))))
            (cv.Pair (cv.Num 3)
              (cv.Pair
                (cv.Pair (cv.Num 3)
                  (cv.Pair (cv_fst (cv_snd (cv_fst cv0)))
                    (cv.Pair (cv_fst (cv_snd (cv_snd (cv_fst cv0)))) (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))))
                (cv.Pair cv_x (cv.Num 0)))))
          (cv_if (cv_ispair (cv_snd cv0))
            (cv_if (cv_lt (cv.Num 1) (cv_fst (cv_snd cv0)))
              (cv_if (cv_lt (cv.Num 2) (cv_fst (cv_snd cv0)))
                (cv.Pair (cv.Num 3)
                  (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv_fst (cv_snd (cv_fst cv0))) (cv_snd (cv_snd (cv_fst cv0)))))
                    (cv.Pair cv_x
                      (cv.Pair (cv.Num 3)
                        (cv.Pair (cv_fst (cv_snd (cv_snd cv0)))
                          (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv0)))) (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))))))
                (cv.Pair (cv.Num 3)
                  (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv_fst (cv_snd (cv_fst cv0))) (cv_snd (cv_snd (cv_fst cv0)))))
                    (cv.Pair cv_x
                      (cv.Pair (cv.Num 2) (cv.Pair (cv_fst (cv_snd (cv_snd cv0))) (cv_snd (cv_snd (cv_snd cv0)))))))))
              (cv.Pair (cv.Num 3)
                (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv_fst (cv_snd (cv_fst cv0))) (cv_snd (cv_snd (cv_fst cv0)))))
                  (cv.Pair cv_x (cv.Pair (cv.Num 1) (cv_snd (cv_snd cv0)))))))
            (cv.Pair (cv.Num 3)
              (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv_fst (cv_snd (cv_fst cv0))) (cv_snd (cv_snd (cv_fst cv0)))))
                (cv.Pair cv_x (cv.Num 0))))))
        (cv_if (cv_ispair (cv_snd cv0))
          (cv_if (cv_lt (cv.Num 1) (cv_fst (cv_snd cv0)))
            (cv_if (cv_lt (cv.Num 2) (cv_fst (cv_snd cv0)))
              (cv.Pair (cv.Num 3)
                (cv.Pair (cv.Pair (cv.Num 1) (cv_snd (cv_fst cv0)))
                  (cv.Pair cv_x
                    (cv.Pair (cv.Num 3)
                      (cv.Pair (cv_fst (cv_snd (cv_snd cv0)))
                        (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv0)))) (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))))))
              (cv.Pair (cv.Num 3)
                (cv.Pair (cv.Pair (cv.Num 1) (cv_snd (cv_fst cv0)))
                  (cv.Pair cv_x
                    (cv.Pair (cv.Num 2) (cv.Pair (cv_fst (cv_snd (cv_snd cv0))) (cv_snd (cv_snd (cv_snd cv0)))))))))
            (cv.Pair (cv.Num 3)
              (cv.Pair (cv.Pair (cv.Num 1) (cv_snd (cv_fst cv0)))
                (cv.Pair cv_x (cv.Pair (cv.Num 1) (cv_snd (cv_snd cv0)))))))
          (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 1) (cv_snd (cv_fst cv0))) (cv.Pair cv_x (cv.Num 0))))))
      (cv_if (cv_ispair (cv_snd cv0))
        (cv_if (cv_lt (cv.Num 1) (cv_fst (cv_snd cv0)))
          (cv_if (cv_lt (cv.Num 2) (cv_fst (cv_snd cv0)))
            (cv.Pair (cv.Num 3)
              (cv.Pair (cv.Num 0)
                (cv.Pair cv_x
                  (cv.Pair (cv.Num 3)
                    (cv.Pair (cv_fst (cv_snd (cv_snd cv0)))
                      (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv0)))) (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))))))
            (cv.Pair (cv.Num 3)
              (cv.Pair (cv.Num 0)
                (cv.Pair cv_x
                  (cv.Pair (cv.Num 2) (cv.Pair (cv_fst (cv_snd (cv_snd cv0))) (cv_snd (cv_snd (cv_snd cv0)))))))))
          (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 0) (cv.Pair cv_x (cv.Pair (cv.Num 1) (cv_snd (cv_snd cv0)))))))
        (cv.Pair (cv.Num 1) cv_x)))
    (cv.Num 0)

/- HOL4: ∀cv_v cv_k.
    cv_delete cv_k cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
         (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v))
            (cv_if (cv_lt (cv$Num 0) cv_k)
               (cv_if (cv_sub (cv$Num 1) (cv_mod cv_k (cv$Num 2)))
                  (cv_mk_BS (cv_delete (cv_div (cv_sub cv_k (cv$Num 1)) (cv$Num 2)) (cv_fst (cv_snd cv_v)))
                     (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v))))
                  (cv_mk_BS (cv_fst (cv_snd cv_v)) (cv_fst (cv_snd (cv_snd cv_v)))
                     (cv_delete (cv_div (cv_sub cv_k (cv$Num 1)) (cv$Num 2)) (cv_snd (cv_snd (cv_snd cv_v))))))
               (cv$Pair (cv$Num 2) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd (cv_snd cv_v))))))
            (cv_if (cv_lt (cv$Num 0) cv_k)
               (cv_if (cv_sub (cv$Num 1) (cv_mod cv_k (cv$Num 2)))
                  (cv_mk_BN (cv_delete (cv_div (cv_sub cv_k (cv$Num 1)) (cv$Num 2)) (cv_fst (cv_snd cv_v)))
                     (cv_snd (cv_snd cv_v)))
                  (cv_mk_BN (cv_fst (cv_snd cv_v))
                     (cv_delete (cv_div (cv_sub cv_k (cv$Num 1)) (cv$Num 2)) (cv_snd (cv_snd cv_v)))))
               (cv$Pair (cv$Num 2) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))))
         (cv_if (cv_lt (cv$Num 0) cv_k) (cv$Pair (cv$Num 1) (cv_snd cv_v)) (cv$Num 0))) (cv$Num 0) -/
def cv_delete (cv_k : cv) (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_lt (cv.Num 1) (cv_fst cv_v))
      (cv_if (cv_lt (cv.Num 2) (cv_fst cv_v))
        (cv_if (cv_lt (cv.Num 0) cv_k)
          (cv_if (cv_sub (cv.Num 1) (cv_mod cv_k (cv.Num 2)))
            (cv_mk_BS (cv_delete (cv_div (cv_sub cv_k (cv.Num 1)) (cv.Num 2)) (cv_fst (cv_snd cv_v)))
              (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v))))
            (cv_mk_BS (cv_fst (cv_snd cv_v)) (cv_fst (cv_snd (cv_snd cv_v)))
              (cv_delete (cv_div (cv_sub cv_k (cv.Num 1)) (cv.Num 2)) (cv_snd (cv_snd (cv_snd cv_v))))))
          (cv.Pair (cv.Num 2) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd (cv_snd cv_v))))))
        (cv_if (cv_lt (cv.Num 0) cv_k)
          (cv_if (cv_sub (cv.Num 1) (cv_mod cv_k (cv.Num 2)))
            (cv_mk_BN (cv_delete (cv_div (cv_sub cv_k (cv.Num 1)) (cv.Num 2)) (cv_fst (cv_snd cv_v)))
              (cv_snd (cv_snd cv_v)))
            (cv_mk_BN (cv_fst (cv_snd cv_v))
              (cv_delete (cv_div (cv_sub cv_k (cv.Num 1)) (cv.Num 2)) (cv_snd (cv_snd cv_v)))))
          (cv.Pair (cv.Num 2) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))))
      (cv_if (cv_lt (cv.Num 0) cv_k) (cv.Pair (cv.Num 1) (cv_snd cv_v)) (cv.Num 0)))
    (cv.Num 0)

/- HOL4: ∀cv_v cv_t.
    cv_inter cv_v cv_t =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
         (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v))
            (cv_if (cv_ispair cv_t)
               (cv_if (cv_lt (cv$Num 1) (cv_fst cv_t))
                  (cv_if (cv_lt (cv$Num 2) (cv_fst cv_t))
                     (cv_mk_BS (cv_inter (cv_fst (cv_snd cv_v)) (cv_fst (cv_snd cv_t))) (cv_fst (cv_snd (cv_snd cv_v)))
                        (cv_inter (cv_snd (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_t)))))
                     (cv_mk_BN (cv_inter (cv_fst (cv_snd cv_v)) (cv_fst (cv_snd cv_t)))
                        (cv_inter (cv_snd (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd cv_t)))))
                  (cv$Pair (cv$Num 1) (cv_fst (cv_snd (cv_snd cv_v))))) (cv$Num 0))
            (cv_if (cv_ispair cv_t)
               (cv_if (cv_lt (cv$Num 1) (cv_fst cv_t))
                  (cv_if (cv_lt (cv$Num 2) (cv_fst cv_t))
                     (cv_mk_BN (cv_inter (cv_fst (cv_snd cv_v)) (cv_fst (cv_snd cv_t)))
                        (cv_inter (cv_snd (cv_snd cv_v)) (cv_snd (cv_snd (cv_snd cv_t)))))
                     (cv_mk_BN (cv_inter (cv_fst (cv_snd cv_v)) (cv_fst (cv_snd cv_t)))
                        (cv_inter (cv_snd (cv_snd cv_v)) (cv_snd (cv_snd cv_t))))) (cv$Num 0)) (cv$Num 0)))
         (cv_if (cv_ispair cv_t)
            (cv_if (cv_lt (cv$Num 1) (cv_fst cv_t))
               (cv_if (cv_lt (cv$Num 2) (cv_fst cv_t)) (cv$Pair (cv$Num 1) (cv_snd cv_v)) (cv$Num 0))
               (cv$Pair (cv$Num 1) (cv_snd cv_v))) (cv$Num 0))) (cv$Num 0) -/
def cv_inter (cv_v : cv) (cv_t : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_lt (cv.Num 1) (cv_fst cv_v))
      (cv_if (cv_lt (cv.Num 2) (cv_fst cv_v))
        (cv_if (cv_ispair cv_t)
          (cv_if (cv_lt (cv.Num 1) (cv_fst cv_t))
            (cv_if (cv_lt (cv.Num 2) (cv_fst cv_t))
              (cv_mk_BS (cv_inter (cv_fst (cv_snd cv_v)) (cv_fst (cv_snd cv_t))) (cv_fst (cv_snd (cv_snd cv_v)))
                (cv_inter (cv_snd (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_t)))))
              (cv_mk_BN (cv_inter (cv_fst (cv_snd cv_v)) (cv_fst (cv_snd cv_t)))
                (cv_inter (cv_snd (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd cv_t)))))
            (cv.Pair (cv.Num 1) (cv_fst (cv_snd (cv_snd cv_v)))))
          (cv.Num 0))
        (cv_if (cv_ispair cv_t)
          (cv_if (cv_lt (cv.Num 1) (cv_fst cv_t))
            (cv_if (cv_lt (cv.Num 2) (cv_fst cv_t))
              (cv_mk_BN (cv_inter (cv_fst (cv_snd cv_v)) (cv_fst (cv_snd cv_t)))
                (cv_inter (cv_snd (cv_snd cv_v)) (cv_snd (cv_snd (cv_snd cv_t)))))
              (cv_mk_BN (cv_inter (cv_fst (cv_snd cv_v)) (cv_fst (cv_snd cv_t)))
                (cv_inter (cv_snd (cv_snd cv_v)) (cv_snd (cv_snd cv_t)))))
            (cv.Num 0))
          (cv.Num 0)))
      (cv_if (cv_ispair cv_t)
        (cv_if (cv_lt (cv.Num 1) (cv_fst cv_t))
          (cv_if (cv_lt (cv.Num 2) (cv_fst cv_t)) (cv.Pair (cv.Num 1) (cv_snd cv_v)) (cv.Num 0))
          (cv.Pair (cv.Num 1) (cv_snd cv_v)))
        (cv.Num 0)))
    (cv.Num 0)

/- HOL4: ∀cv_v cv_t.
    cv_list_insert cv_v cv_t =
    cv_if (cv_ispair cv_v) (cv_list_insert (cv_snd cv_v) (cv_insert (cv_fst cv_v) (cv$Num 0) cv_t)) cv_t -/
def cv_list_insert (cv_v : cv) (cv_t : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv_list_insert (cv_snd cv_v) (cv_insert (cv_fst cv_v) (cv.Num 0) cv_t)) cv_t

/- HOL4: ∀cv_v cv_acc.
    cv_SUM_ACC cv_v cv_acc = cv_if (cv_ispair cv_v) (cv_SUM_ACC (cv_snd cv_v) (cv_add (cv_fst cv_v) cv_acc)) cv_acc -/
def cv_SUM_ACC (cv_v : cv) (cv_acc : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv_SUM_ACC (cv_snd cv_v) (cv_add (cv_fst cv_v) cv_acc)) cv_acc

/- HOL4: ∀cv_L. cv_SUM cv_L = cv_SUM_ACC cv_L (cv$Num 0) -/
def cv_SUM (cv_L : cv) : cv := cv_SUM_ACC cv_L (cv.Num 0)

/- HOL4: ∀cv_v.
    cv_list_to_num_set cv_v =
    cv_if (cv_ispair cv_v) (cv_insert (cv_fst cv_v) (cv$Num 0) (cv_list_to_num_set (cv_snd cv_v))) (cv$Num 0) -/
def cv_list_to_num_set (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv_insert (cv_fst cv_v) (cv.Num 0) (cv_list_to_num_set (cv_snd cv_v))) (cv.Num 0)

/- HOL4: ∀cv_v cv_t.
    cv_union cv_v cv_t =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
         (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v))
            (cv_if (cv_ispair cv_t)
               (cv_if (cv_lt (cv$Num 1) (cv_fst cv_t))
                  (cv_if (cv_lt (cv$Num 2) (cv_fst cv_t))
                     (cv$Pair (cv$Num 3)
                        (cv$Pair (cv_union (cv_fst (cv_snd cv_v)) (cv_fst (cv_snd cv_t)))
                           (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                              (cv_union (cv_snd (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_t)))))))
                     (cv$Pair (cv$Num 3)
                        (cv$Pair (cv_union (cv_fst (cv_snd cv_v)) (cv_fst (cv_snd cv_t)))
                           (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                              (cv_union (cv_snd (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd cv_t)))))))
                  (cv$Pair (cv$Num 3)
                     (cv$Pair (cv_fst (cv_snd cv_v))
                        (cv$Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v)))))))
               (cv$Pair (cv$Num 3)
                  (cv$Pair (cv_fst (cv_snd cv_v))
                     (cv$Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v)))))))
            (cv_if (cv_ispair cv_t)
               (cv_if (cv_lt (cv$Num 1) (cv_fst cv_t))
                  (cv_if (cv_lt (cv$Num 2) (cv_fst cv_t))
                     (cv$Pair (cv$Num 3)
                        (cv$Pair (cv_union (cv_fst (cv_snd cv_v)) (cv_fst (cv_snd cv_t)))
                           (cv$Pair (cv_fst (cv_snd (cv_snd cv_t)))
                              (cv_union (cv_snd (cv_snd cv_v)) (cv_snd (cv_snd (cv_snd cv_t)))))))
                     (cv$Pair (cv$Num 2)
                        (cv$Pair (cv_union (cv_fst (cv_snd cv_v)) (cv_fst (cv_snd cv_t)))
                           (cv_union (cv_snd (cv_snd cv_v)) (cv_snd (cv_snd cv_t))))))
                  (cv$Pair (cv$Num 3) (cv$Pair (cv_fst (cv_snd cv_v)) (cv$Pair (cv_snd cv_t) (cv_snd (cv_snd cv_v))))))
               (cv$Pair (cv$Num 2) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))))
         (cv_if (cv_ispair cv_t)
            (cv_if (cv_lt (cv$Num 1) (cv_fst cv_t))
               (cv_if (cv_lt (cv$Num 2) (cv_fst cv_t))
                  (cv$Pair (cv$Num 3)
                     (cv$Pair (cv_fst (cv_snd cv_t)) (cv$Pair (cv_snd cv_v) (cv_snd (cv_snd (cv_snd cv_t))))))
                  (cv$Pair (cv$Num 3) (cv$Pair (cv_fst (cv_snd cv_t)) (cv$Pair (cv_snd cv_v) (cv_snd (cv_snd cv_t))))))
               (cv$Pair (cv$Num 1) (cv_snd cv_v))) (cv$Pair (cv$Num 1) (cv_snd cv_v)))) cv_t -/
def cv_union : cv → cv → cv
  | cv_v, cv_t =>
    if h : c2b (cv_ispair cv_v) then
      if h : c2b (cv_lt (cv.Num 1) (cv_fst cv_v)) then
        if h : c2b (cv_lt (cv.Num 2) (cv_fst cv_v)) then
          if h : c2b (cv_ispair cv_t) then
            if h : c2b (cv_lt (cv.Num 1) (cv_fst cv_t)) then
              if h : c2b (cv_lt (cv.Num 2) (cv_fst cv_t)) then
                cv.Pair (cv.Num 3)
                  (cv.Pair (cv_union (cv_fst (cv_snd cv_v)) (cv_fst (cv_snd cv_t)))
                    (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                      (cv_union (cv_snd (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_t))))))
              else
                cv.Pair (cv.Num 3)
                  (cv.Pair (cv_union (cv_fst (cv_snd cv_v)) (cv_fst (cv_snd cv_t)))
                    (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                      (cv_union (cv_snd (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd cv_t)))))
            else
              cv.Pair (cv.Num 3)
                (cv.Pair (cv_fst (cv_snd cv_v)) (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v)))))
          else
            cv.Pair (cv.Num 3)
              (cv.Pair (cv_fst (cv_snd cv_v)) (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v)))))
        else
          if h : c2b (cv_ispair cv_t) then
            if h : c2b (cv_lt (cv.Num 1) (cv_fst cv_t)) then
              if h : c2b (cv_lt (cv.Num 2) (cv_fst cv_t)) then
                cv.Pair (cv.Num 3)
                  (cv.Pair (cv_union (cv_fst (cv_snd cv_v)) (cv_fst (cv_snd cv_t)))
                    (cv.Pair (cv_fst (cv_snd (cv_snd cv_t)))
                      (cv_union (cv_snd (cv_snd cv_v)) (cv_snd (cv_snd (cv_snd cv_t))))))
              else
                cv.Pair (cv.Num 2)
                  (cv.Pair (cv_union (cv_fst (cv_snd cv_v)) (cv_fst (cv_snd cv_t)))
                    (cv_union (cv_snd (cv_snd cv_v)) (cv_snd (cv_snd cv_t))))
            else cv.Pair (cv.Num 3) (cv.Pair (cv_fst (cv_snd cv_v)) (cv.Pair (cv_snd cv_t) (cv_snd (cv_snd cv_v))))
          else cv.Pair (cv.Num 2) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))
      else
        cv_if (cv_ispair cv_t)
          (cv_if (cv_lt (cv.Num 1) (cv_fst cv_t))
            (cv_if (cv_lt (cv.Num 2) (cv_fst cv_t))
              (cv.Pair (cv.Num 3)
                (cv.Pair (cv_fst (cv_snd cv_t)) (cv.Pair (cv_snd cv_v) (cv_snd (cv_snd (cv_snd cv_t))))))
              (cv.Pair (cv.Num 3) (cv.Pair (cv_fst (cv_snd cv_t)) (cv.Pair (cv_snd cv_v) (cv_snd (cv_snd cv_t))))))
            (cv.Pair (cv.Num 1) (cv_snd cv_v)))
          (cv.Pair (cv.Num 1) (cv_snd cv_v))
    else cv_t
  termination_by v _ => sizeOf v
  decreasing_by all_goals decreasing_with cv_less

/- HOL4: ∀n k. count_loop n k = if n = 0 then [] else k::count_loop (n − 1) (k + 1) -/
def count_loop (n : Nat) (k : Nat) : List Nat := if n = 0 then [] else k :: count_loop (n - 1) (k + 1)

/- HOL4: ∀cv_n cv_k.
    cv_count_loop cv_n cv_k =
    cv_if (cv_lt (cv$Num 0) cv_n) (cv$Pair cv_k (cv_count_loop (cv_sub cv_n (cv$Num 1)) (cv_add cv_k (cv$Num 1))))
      (cv$Num 0) -/
def cv_count_loop (cv_n : cv) (cv_k : cv) : cv :=
  cv_if (cv_lt (cv.Num 0) cv_n) (cv.Pair cv_k (cv_count_loop (cv_sub cv_n (cv.Num 1)) (cv_add cv_k (cv.Num 1))))
    (cv.Num 0)

/- HOL4: ∀cv_x_v cv_x_e.
    cv_FOLDL_lam_lam_pair_CASE_lam_la cv_x_v cv_x_e =
    cv_if (cv_ispair cv_x_v)
      (cv_FOLDL_lam_lam_pair_CASE_lam_la (cv_snd cv_x_v)
         (cv_if (cv_ispair cv_x_e)
            (cv$Pair (cv_add (cv_fst cv_x_e) (cv$Num 1)) (cv_insert (cv_fst cv_x_e) (cv_fst cv_x_v) (cv_snd cv_x_e)))
            (cv$Num 0))) cv_x_e -/
def cv_FOLDL_lam_lam_pair_CASE_lam_la (cv_x_v : cv) (cv_x_e : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv_FOLDL_lam_lam_pair_CASE_lam_la (cv_snd cv_x_v)
      (cv_if (cv_ispair cv_x_e)
        (cv.Pair (cv_add (cv_fst cv_x_e) (cv.Num 1)) (cv_insert (cv_fst cv_x_e) (cv_fst cv_x_v) (cv_snd cv_x_e)))
        (cv.Num 0)))
    cv_x_e

/- HOL4: ∀cv_l. cv_fromList cv_l = cv_snd (cv_FOLDL_lam_lam_pair_CASE_lam_la cv_l (cv$Pair (cv$Num 0) (cv$Num 0))) -/
def cv_fromList (cv_l : cv) : cv :=
  cv_snd (cv_FOLDL_lam_lam_pair_CASE_lam_la cv_l (cv.Pair (cv.Num 0) (cv.Num 0)))

/- HOL4: ∀cv_v.
    cv_spt_center cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
         (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v)) (cv$Pair (cv$Num 1) (cv_fst (cv_snd (cv_snd cv_v)))) (cv$Num 0))
         (cv$Pair (cv$Num 1) (cv_snd cv_v))) (cv$Num 0) -/
def cv_spt_center (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_lt (cv.Num 1) (cv_fst cv_v))
      (cv_if (cv_lt (cv.Num 2) (cv_fst cv_v)) (cv.Pair (cv.Num 1) (cv_fst (cv_snd (cv_snd cv_v)))) (cv.Num 0))
      (cv.Pair (cv.Num 1) (cv_snd cv_v)))
    (cv.Num 0)

/- HOL4: ∀cv_v.
    cv_spt_left cv_v =
    cv_if (cv_ispair cv_v) (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v)) (cv_fst (cv_snd cv_v)) (cv$Num 0)) (cv$Num 0) -/
def cv_spt_left (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv_if (cv_lt (cv.Num 1) (cv_fst cv_v)) (cv_fst (cv_snd cv_v)) (cv.Num 0)) (cv.Num 0)

/- HOL4: ∀cv_v.
    cv_spt_right cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
         (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v)) (cv_snd (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd cv_v))) (cv$Num 0))
      (cv$Num 0) -/
def cv_spt_right (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_lt (cv.Num 1) (cv_fst cv_v))
      (cv_if (cv_lt (cv.Num 2) (cv_fst cv_v)) (cv_snd (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd cv_v))) (cv.Num 0))
    (cv.Num 0)

/- HOL4: ∀cv_v cv_t.
    cv_subspt cv_v cv_t =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
         (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v))
            (cv_if (cv_eq (cv_spt_center cv_t) (cv$Pair (cv$Num 1) (cv_fst (cv_snd (cv_snd cv_v)))))
               (cv_if (cv_subspt (cv_fst (cv_snd cv_v)) (cv_spt_left cv_t))
                  (cv_subspt (cv_snd (cv_snd (cv_snd cv_v))) (cv_spt_right cv_t)) (cv$Num 0)) (cv$Num 0))
            (cv_if (cv_subspt (cv_fst (cv_snd cv_v)) (cv_spt_left cv_t))
               (cv_subspt (cv_snd (cv_snd cv_v)) (cv_spt_right cv_t)) (cv$Num 0)))
         (cv_eq (cv_spt_center cv_t) (cv$Pair (cv$Num 1) (cv_snd cv_v)))) (cv$Num 1) -/
def cv_subspt (cv_v : cv) (cv_t : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_lt (cv.Num 1) (cv_fst cv_v))
      (cv_if (cv_lt (cv.Num 2) (cv_fst cv_v))
        (cv_if (cv_eq (cv_spt_center cv_t) (cv.Pair (cv.Num 1) (cv_fst (cv_snd (cv_snd cv_v)))))
          (cv_if (cv_subspt (cv_fst (cv_snd cv_v)) (cv_spt_left cv_t))
            (cv_subspt (cv_snd (cv_snd (cv_snd cv_v))) (cv_spt_right cv_t)) (cv.Num 0))
          (cv.Num 0))
        (cv_if (cv_subspt (cv_fst (cv_snd cv_v)) (cv_spt_left cv_t))
          (cv_subspt (cv_snd (cv_snd cv_v)) (cv_spt_right cv_t)) (cv.Num 0)))
      (cv_eq (cv_spt_center cv_t) (cv.Pair (cv.Num 1) (cv_snd cv_v))))
    (cv.Num 1)

/- HOL4: ∀cv_v cv_l.
    cv_isPREFIX cv_v cv_l =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_ispair cv_l)
         (cv_if (cv_eq (cv_fst cv_v) (cv_fst cv_l)) (cv_isPREFIX (cv_snd cv_v) (cv_snd cv_l)) (cv$Num 0)) (cv$Num 0))
      (cv$Num 1) -/
def cv_isPREFIX (cv_v : cv) (cv_l : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_ispair cv_l)
      (cv_if (cv_eq (cv_fst cv_v) (cv_fst cv_l)) (cv_isPREFIX (cv_snd cv_v) (cv_snd cv_l)) (cv.Num 0)) (cv.Num 0))
    (cv.Num 1)

/- HOL4: ∀cv_v.
    cv_ALL_DISTINCT cv_v =
    cv_if (cv_ispair cv_v) (cv_if (cv_list_mem (cv_fst cv_v) (cv_snd cv_v)) (cv$Num 0) (cv_ALL_DISTINCT (cv_snd cv_v)))
      (cv$Num 1) -/
def cv_ALL_DISTINCT (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv_if (cv_list_mem (cv_fst cv_v) (cv_snd cv_v)) (cv.Num 0) (cv_ALL_DISTINCT (cv_snd cv_v)))
    (cv.Num 1)

/- HOL4: ∀cv_j cv_q.
    cv_spts_to_alist_add_pause cv_j cv_q =
    cv_if (cv_ispair cv_q)
      (cv_if (cv_ispair (cv_fst cv_q))
         (cv$Pair (cv$Pair (cv_add (cv_fst (cv_fst cv_q)) cv_j) (cv_snd (cv_fst cv_q))) (cv_snd cv_q)) (cv$Num 0))
      (cv$Pair (cv$Pair cv_j (cv$Num 0)) (cv$Num 0)) -/
def cv_spts_to_alist_add_pause (cv_j : cv) (cv_q : cv) : cv :=
  cv_if (cv_ispair cv_q)
    (cv_if (cv_ispair (cv_fst cv_q))
      (cv.Pair (cv.Pair (cv_add (cv_fst (cv_fst cv_q)) cv_j) (cv_snd (cv_fst cv_q))) (cv_snd cv_q)) (cv.Num 0))
    (cv.Pair (cv.Pair cv_j (cv.Num 0)) (cv.Num 0))

/- HOL4: ∀cv_i cv_xs cv_acc_cent cv_acc_right cv_acc_left cv_repeat.
    cv_spts_to_alist_aux cv_i cv_xs cv_acc_cent cv_acc_right cv_acc_left cv_repeat =
    cv_if (cv_ispair cv_xs)
      (cv_if (cv_ispair (cv_fst cv_xs))
         (cv_if (cv_eq (cv_snd (cv_fst cv_xs)) (cv$Num 0))
            (cv_spts_to_alist_aux (cv_add cv_i (cv_fst (cv_fst cv_xs))) (cv_snd cv_xs) cv_acc_cent
               (cv_spts_to_alist_add_pause (cv_fst (cv_fst cv_xs)) cv_acc_right)
               (cv_spts_to_alist_add_pause (cv_fst (cv_fst cv_xs)) cv_acc_left) cv_repeat)
            (cv_spts_to_alist_aux (cv_add cv_i (cv_fst (cv_fst cv_xs))) (cv_snd cv_xs)
               (cv_APPEND
                  (let
                     cv0 = cv_spt_center (cv_snd (cv_fst cv_xs))
                   in
                     cv_if (cv_ispair cv0) (cv$Pair (cv$Pair cv_i (cv_snd cv0)) (cv$Num 0)) (cv$Num 0)) cv_acc_cent)
               (cv$Pair (cv$Pair (cv_fst (cv_fst cv_xs)) (cv_spt_right (cv_snd (cv_fst cv_xs)))) cv_acc_right)
               (cv$Pair (cv$Pair (cv_fst (cv_fst cv_xs)) (cv_spt_left (cv_snd (cv_fst cv_xs)))) cv_acc_left) (cv$Num 1)))
         (cv$Num 0))
      (cv$Pair cv_i
         (cv$Pair (cv_APPEND (cv_REVERSE cv_acc_right) (cv_REVERSE cv_acc_left)) (cv$Pair cv_acc_cent cv_repeat))) -/
def cv_spts_to_alist_aux (cv_i : cv) (cv_xs : cv) (cv_acc_cent : cv) (cv_acc_right : cv) (cv_acc_left : cv) (cv_repeat : cv) : cv :=
  cv_if (cv_ispair cv_xs)
    (cv_if (cv_ispair (cv_fst cv_xs))
      (cv_if (cv_eq (cv_snd (cv_fst cv_xs)) (cv.Num 0))
        (cv_spts_to_alist_aux (cv_add cv_i (cv_fst (cv_fst cv_xs))) (cv_snd cv_xs) cv_acc_cent
          (cv_spts_to_alist_add_pause (cv_fst (cv_fst cv_xs)) cv_acc_right)
          (cv_spts_to_alist_add_pause (cv_fst (cv_fst cv_xs)) cv_acc_left) cv_repeat)
        (cv_spts_to_alist_aux (cv_add cv_i (cv_fst (cv_fst cv_xs))) (cv_snd cv_xs)
          (cv_APPEND
            (let cv0 := cv_spt_center (cv_snd (cv_fst cv_xs));
            cv_if (cv_ispair cv0) (cv.Pair (cv.Pair cv_i (cv_snd cv0)) (cv.Num 0)) (cv.Num 0))
            cv_acc_cent)
          (cv.Pair (cv.Pair (cv_fst (cv_fst cv_xs)) (cv_spt_right (cv_snd (cv_fst cv_xs)))) cv_acc_right)
          (cv.Pair (cv.Pair (cv_fst (cv_fst cv_xs)) (cv_spt_left (cv_snd (cv_fst cv_xs)))) cv_acc_left) (cv.Num 1)))
      (cv.Num 0))
    (cv.Pair cv_i
      (cv.Pair (cv_APPEND (cv_REVERSE cv_acc_right) (cv_REVERSE cv_acc_left)) (cv.Pair cv_acc_cent cv_repeat)))

/- HOL4: ∀cv_i cv_xs cv_acc_cent.
    cv_spts_to_alist cv_i cv_xs cv_acc_cent =
    (let
       cv0 = cv_spts_to_alist_aux cv_i cv_xs cv_acc_cent (cv$Num 0) (cv$Num 0) (cv$Num 0)
     in
       cv_if (cv_ispair cv0)
         (cv_if (cv_ispair (cv_snd cv0))
            (cv_if (cv_ispair (cv_snd (cv_snd cv0)))
               (cv_if (cv_snd (cv_snd (cv_snd cv0)))
                  (cv_spts_to_alist (cv_fst cv0) (cv_fst (cv_snd cv0)) (cv_fst (cv_snd (cv_snd cv0))))
                  (cv_REVERSE (cv_fst (cv_snd (cv_snd cv0))))) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) -/
/-- the loop of `cv_spts_to_alist`: the next arguments, or the result -/
def run_cv_spts_to_alist : (cv × cv × cv) → (cv × cv × cv) ⊕ cv
  | (cv_i, cv_xs, cv_acc_cent) =>
    let cv0 := cv_spts_to_alist_aux cv_i cv_xs cv_acc_cent (cv.Num 0) (cv.Num 0) (cv.Num 0)
    if c2b (cv_ispair cv0) then
      if c2b (cv_ispair (cv_snd cv0)) then
        if c2b (cv_ispair (cv_snd (cv_snd cv0))) then
          if c2b (cv_snd (cv_snd (cv_snd cv0))) then
            .inl (cv_fst cv0, cv_fst (cv_snd cv0), cv_fst (cv_snd (cv_snd cv0)))
          else
            .inr (cv_REVERSE (cv_fst (cv_snd (cv_snd cv0))))
        else
          .inr (cv.Num 0)
      else
        .inr (cv.Num 0)
    else
      .inr (cv.Num 0)
def cv_spts_to_alist (cv_i cv_xs cv_acc_cent : cv) : cv := TAILREC run_cv_spts_to_alist (cv_i, cv_xs, cv_acc_cent)

/- HOL4: ∀cv_spt.
    cv_toSortedAList cv_spt = cv_spts_to_alist (cv$Num 0) (cv$Pair (cv$Pair (cv$Num 1) cv_spt) (cv$Num 0)) (cv$Num 0) -/
def cv_toSortedAList (cv_spt : cv) : cv :=
  cv_spts_to_alist (cv.Num 0) (cv.Pair (cv.Pair (cv.Num 1) cv_spt) (cv.Num 0)) (cv.Num 0)

/- HOL4: ∀cv_x cv_v.
    cv_SNOC cv_x cv_v =
    cv_if (cv_ispair cv_v) (cv$Pair (cv_fst cv_v) (cv_SNOC cv_x (cv_snd cv_v))) (cv$Pair cv_x (cv$Num 0)) -/
def cv_SNOC (cv_x : cv) (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv.Pair (cv_fst cv_v) (cv_SNOC cv_x (cv_snd cv_v))) (cv.Pair cv_x (cv.Num 0))

/- HOL4: ∀cv_x cv_v.
    cv_findi cv_x cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_eq cv_x (cv_fst cv_v)) (cv$Num 0) (cv_add (cv$Num 1) (cv_findi cv_x (cv_snd cv_v)))) (cv$Num 0) -/
def cv_findi (cv_x : cv) (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv_if (cv_eq cv_x (cv_fst cv_v)) (cv.Num 0) (cv_add (cv.Num 1) (cv_findi cv_x (cv_snd cv_v))))
    (cv.Num 0)

/- HOL4: ∀cv_v cv_t.
    cv_difference cv_v cv_t =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
         (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v))
            (cv_if (cv_ispair cv_t)
               (cv_if (cv_lt (cv$Num 1) (cv_fst cv_t))
                  (cv_if (cv_lt (cv$Num 2) (cv_fst cv_t))
                     (cv_mk_BN (cv_difference (cv_fst (cv_snd cv_v)) (cv_fst (cv_snd cv_t)))
                        (cv_difference (cv_snd (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_t)))))
                     (cv_mk_BS (cv_difference (cv_fst (cv_snd cv_v)) (cv_fst (cv_snd cv_t)))
                        (cv_fst (cv_snd (cv_snd cv_v)))
                        (cv_difference (cv_snd (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd cv_t)))))
                  (cv$Pair (cv$Num 2) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd (cv_snd cv_v))))))
               (cv$Pair (cv$Num 3)
                  (cv$Pair (cv_fst (cv_snd cv_v))
                     (cv$Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v)))))))
            (cv_if (cv_ispair cv_t)
               (cv_if (cv_lt (cv$Num 1) (cv_fst cv_t))
                  (cv_if (cv_lt (cv$Num 2) (cv_fst cv_t))
                     (cv_mk_BN (cv_difference (cv_fst (cv_snd cv_v)) (cv_fst (cv_snd cv_t)))
                        (cv_difference (cv_snd (cv_snd cv_v)) (cv_snd (cv_snd (cv_snd cv_t)))))
                     (cv_mk_BN (cv_difference (cv_fst (cv_snd cv_v)) (cv_fst (cv_snd cv_t)))
                        (cv_difference (cv_snd (cv_snd cv_v)) (cv_snd (cv_snd cv_t)))))
                  (cv$Pair (cv$Num 2) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))))
               (cv$Pair (cv$Num 2) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))))
         (cv_if (cv_ispair cv_t)
            (cv_if (cv_lt (cv$Num 1) (cv_fst cv_t))
               (cv_if (cv_lt (cv$Num 2) (cv_fst cv_t)) (cv$Num 0) (cv$Pair (cv$Num 1) (cv_snd cv_v))) (cv$Num 0))
            (cv$Pair (cv$Num 1) (cv_snd cv_v)))) (cv$Num 0) -/
def cv_difference (cv_v : cv) (cv_t : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_lt (cv.Num 1) (cv_fst cv_v))
      (cv_if (cv_lt (cv.Num 2) (cv_fst cv_v))
        (cv_if (cv_ispair cv_t)
          (cv_if (cv_lt (cv.Num 1) (cv_fst cv_t))
            (cv_if (cv_lt (cv.Num 2) (cv_fst cv_t))
              (cv_mk_BN (cv_difference (cv_fst (cv_snd cv_v)) (cv_fst (cv_snd cv_t)))
                (cv_difference (cv_snd (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_t)))))
              (cv_mk_BS (cv_difference (cv_fst (cv_snd cv_v)) (cv_fst (cv_snd cv_t))) (cv_fst (cv_snd (cv_snd cv_v)))
                (cv_difference (cv_snd (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd cv_t)))))
            (cv.Pair (cv.Num 2) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd (cv_snd cv_v))))))
          (cv.Pair (cv.Num 3)
            (cv.Pair (cv_fst (cv_snd cv_v)) (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v)))))))
        (cv_if (cv_ispair cv_t)
          (cv_if (cv_lt (cv.Num 1) (cv_fst cv_t))
            (cv_if (cv_lt (cv.Num 2) (cv_fst cv_t))
              (cv_mk_BN (cv_difference (cv_fst (cv_snd cv_v)) (cv_fst (cv_snd cv_t)))
                (cv_difference (cv_snd (cv_snd cv_v)) (cv_snd (cv_snd (cv_snd cv_t)))))
              (cv_mk_BN (cv_difference (cv_fst (cv_snd cv_v)) (cv_fst (cv_snd cv_t)))
                (cv_difference (cv_snd (cv_snd cv_v)) (cv_snd (cv_snd cv_t)))))
            (cv.Pair (cv.Num 2) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))))
          (cv.Pair (cv.Num 2) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))))
      (cv_if (cv_ispair cv_t)
        (cv_if (cv_lt (cv.Num 1) (cv_fst cv_t))
          (cv_if (cv_lt (cv.Num 2) (cv_fst cv_t)) (cv.Num 0) (cv.Pair (cv.Num 1) (cv_snd cv_v))) (cv.Num 0))
        (cv.Pair (cv.Num 1) (cv_snd cv_v))))
    (cv.Num 0)

end cv_std
