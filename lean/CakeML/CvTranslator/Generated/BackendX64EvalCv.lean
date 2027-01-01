import CakeML.CvTranslator.BackendX64Eval
import CakeML.CvTranslator.Generated.BackendWordCv7
noncomputable section
open Classical
set_option linter.unusedVariables false

namespace backend_x64_eval
open HOL
open ast (dec)
open source_cv (from_ast_ast_dec)

/- HOL4: prog_cv x = from_list from_ast_dec prog -/
def prog_cv (x : cv) : cv := from_list from_ast_ast_dec prog

/- HOL4: temp_oracle = [SOME (BS …); …]: the register allocation that HOL4 found when it compiled the empty program for x64 -/
def temp_oracle : List (Option (spt Nat)) :=
  [some
      (BS (BS (BS LN 3 (LS 5)) 1 (BS LN 2 (LS 4))) 0
        (BN
          (BN
            (BS
              (BN (BS (BS (LS 7) 4 (BN LN (LS 4))) 12 (BS LN 12 (BN LN (LS 6))))
                (BN (BN (LS 1) (BN LN (LS 4))) (BN (BS LN 0 (LS 4)) (BS LN 1 (LS 4)))))
              0
              (BS (BS (BS (LS 5) 4 LN) 12 (BN (BN LN (LS 4)) (BS LN 2 (LS 4)))) 2
                (BS (BS (LS 6) 4 (BN LN (LS 4))) 5 (BN (BS LN 1 (LS 7)) (BS LN 1 (LS 6))))))
            (BN
              (BS (BN (BN (LS 3) LN) (BS LN 9 (LS 0))) 3 (BN (BS (LS 3) 10 LN) (BS (BS LN 2 (LS 6)) 1 (BN LN (LS 1)))))
              (BS (BS (BS (LS 5) 11 LN) 5 (BN LN (BS LN 0 (LS 4)))) 4
                (BS (BN (BS LN 4 (LS 4)) (BN LN (LS 6))) 3 (BN (LS 6) (LS 1))))))
          (BN (BN (BN LN (BN (BN LN (LS 12)) LN)) (BN LN (BN (BN LN (LS 10)) LN)))
            (BN (BN LN (BN (BN LN (LS 11)) LN)) (BN (BN LN (LS 9)) (BN (BN LN (LS 9)) LN)))))),
    some
      (BS (BS (BS LN 3 (LS 5)) 1 (BS LN 2 (LS 4))) 0
        (BN
          (BN (BS (BS (LS 2) 4 (BS LN 1 (LS 2))) 0 (BS (BN LN (LS 3)) 2 (BS LN 1 (LS 5))))
            (BN (BS (LS 2) 3 (BN LN (LS 2))) (BN (LS 1) (BS LN 5 (LS 2)))))
          LN)),
    some
      (BS (BS (LS 3) 1 (BS LN 2 (LS 4))) 0
        (BN
          (BN
            (BN
              (BS (BS (BS (LS 4) 0 (BN LN (LS 2))) 1 (BN (BS LN 1 (LS 1)) (BN LN (LS 5)))) 3
                (BN (BN (BS LN 4 (LS 5)) (BS LN 2 (LS 7))) (BS (BS LN 7 (LS 7)) 1 LN)))
              (BS (BS (BS (LS 4) 0 (BN LN (LS 7))) 9 (BN (BS LN 4 (LS 7)) LN)) 1
                (BS (BS (LS 4) 1 (LS 5)) 1 (BS (BN LN (LS 2)) 11 (BN LN (LS 4))))))
            (BN
              (BS (BS (BS (BS LN 1 (LS 3)) 2 (BN LN (LS 2))) 12 (BS (BS LN 3 (LS 2)) 1 (BN LN (LS 7)))) 2
                (BN (BS (BS LN 1 (LS 0)) 1 (BS LN 0 (LS 7))) (BS (BS LN 0 (LS 7)) 1 (BN LN (LS 5)))))
              (BS (BN (BS (BS LN 6 (LS 6)) 1 (BS LN 8 (LS 2))) (BS (BS LN 3 (LS 2)) 1 (BN LN (LS 0)))) 0
                (BN (BS LN 1 (BN LN (LS 5))) (BS (BN LN (LS 7)) 10 (BN LN (LS 4)))))))
          (BN (BN (BN LN (BS LN 9 (BN LN (LS 11)))) (BN LN (BN LN (BN LN (LS 9)))))
            (BN (BN LN (BN LN (BN LN (LS 10)))) (BN (BN LN (BN LN (LS 12))) LN))))),
    some
      (BS (BS (LS 3) 1 (BS LN 2 (LS 4))) 0
        (BN
          (BN (BN (BS (BS LN 4 (LS 1)) 1 (BS LN 4 (LS 4))) (BS (BS LN 1 (LS 5)) 3 (BS LN 4 (LS 4))))
            (BS (BS (BS LN 4 (LS 5)) 1 (BS LN 1 (LS 4))) 0 (BS (BS LN 4 (LS 3)) 2 (BS LN 1 (LS 1)))))
          LN)),
    some
      (BS (BS (LS 3) 1 (BS LN 2 (LS 4))) 0
        (BN (BN (BS (LS 4) 0 (BS LN 2 (LS 1))) (BN (BS LN 3 (LS 1)) (BS (LS 3) 1 LN))) LN)),
    some
      (BS (BS (LS 3) 1 (BS LN 2 (LS 4))) 0
        (BN
          (BN
            (BS
              (BS
                (BS (BS (BS (BS LN 2 (LS 4)) 1 (BS (LS 1) 4 (LS 4))) 4 (BN LN (LS 4))) 4
                  (BS (BN (LS 1) (BS (LS 4) 2 LN)) 4 (BN LN (LS 2))))
                4
                (BS (BS (BN (BS LN 1 (LS 1)) (BS (LS 2) 2 (LS 1))) 1 (BN (BN LN (LS 0)) (LS 2))) 1
                  (BS (BS (BS LN 1 (LS 1)) 2 LN) 11 (BN (BN (LS 2) (LS 3)) (BN LN (LS 2))))))
              0
              (BS
                (BS (BS (BS (BN LN (LS 1)) 3 (BS (LS 1) 4 (LS 2))) 1 (BS LN 1 (BS (LS 3) 2 (LS 2)))) 4
                  (BN (BN (LS 1) (LS 4)) (BN (BN (LS 4) (LS 2)) LN)))
                2
                (BS (BS (BN (LS 1) (BS (LS 3) 4 LN)) 2 (BN (BN LN (LS 1)) (BN LN (LS 2)))) 11
                  (BS (BS (BS LN 1 (LS 2)) 2 (BS (LS 3) 2 LN)) 4 (BN (BS LN 2 (LS 1)) (BN LN (LS 1)))))))
            (BN
              (BS
                (BS (BS (BS LN 2 (BS LN 4 (LS 1))) 1 (BS (BN LN (LS 0)) 1 (LS 4))) 4
                  (BN (BN (BS LN 1 (LS 1)) (BS (LS 3) 2 LN)) (BS LN 4 (BS LN 2 (LS 1)))))
                3
                (BS (BS (BN (BS LN 2 (LS 4)) (BN (LS 3) LN)) 2 (BS (BN LN (LS 0)) 4 (BS LN 2 (LS 2)))) 1
                  (BN (BS (BS LN 1 (LS 4)) 4 (BN (LS 4) LN)) (BS (BS (LS 4) 4 LN) 4 (BN (LS 5) (LS 1))))))
              (BS
                (BS (BS (BN (BS LN 1 (LS 1)) (BN (LS 2) (LS 2))) 1 (BS LN 4 (BS LN 4 (LS 1)))) 4
                  (BS (BN (BN LN (LS 4)) (BS (LS 3) 4 LN)) 4 (BS (BN (LS 4) LN) 10 (BN LN (LS 2)))))
                1
                (BS (BS (BN (BS LN 2 (LS 6)) (BS (LS 1) 4 LN)) 10 (BS LN 4 (BS (LS 3) 2 (LS 2)))) 4
                  (BS (BS (BN LN (LS 3)) 1 (BS (LS 2) 2 LN)) 11 (BS (BN (LS 1) LN) 10 (BS (LS 1) 0 (LS 2))))))))
          (BN
            (BN (BN (BN LN (BN (LS 11) (BN (BN LN (LS 9)) LN))) LN)
              (BN (BN (BN LN (BN (BN LN (LS 9)) LN)) (BN (LS 9) LN)) LN))
            (BN (BN (BN LN (BN (LS 10) LN)) LN) (BN LN (BN (BN (LS 12) LN) LN)))))),
    some (BS (BS (LS 3) 1 (LS 2)) 0 (BN (BN (LS 1) (BS (LS 3) 0 (LS 2))) LN)),
    some (BS (BS (LS 3) 1 (LS 2)) 0 (BN (BN (LS 1) (BS (LS 3) 0 (LS 2))) LN)),
    some (BS (BS (LS 3) 1 (LS 2)) 0 (BN (BN (LS 1) (BS (LS 3) 0 (LS 2))) LN)),
    some (BS (BS (LS 3) 1 (LS 2)) 0 (BN (BN (LS 1) (BS (LS 3) 0 (LS 2))) LN)),
    some (BS (BS (LS 3) 1 (LS 2)) 0 (BN (BN (LS 1) (BS (LS 3) 0 (LS 2))) LN)),
    some
      (BS (BS (LS 3) 1 (LS 2)) 0
        (BN
          (BN (BS (BS (LS 2) 1 (BS LN 5 (LS 1))) 0 (BS (LS 1) 2 (BS LN 4 (LS 3))))
            (BN (BS LN 3 (BS LN 3 (LS 1))) (BS LN 1 (LS 2))))
          LN)),
    some
      (BS (BS (LS 3) 1 (LS 2)) 0
        (BN
          (BN
            (BN (BN (BS (LS 4) 1 (BS LN 1 (LS 1))) (BS (BS LN 2 (LS 1)) 1 (BS LN 1 (LS 1))))
              (BS (BN (LS 6) (BN LN (LS 5))) 1 (BS (BS LN 4 (LS 6)) 2 (BS (LS 1) 1 (LS 3)))))
            (BN (BS (BN (BS LN 3 (LS 1)) (BS LN 1 (LS 3))) 2 (BS (BN LN (LS 2)) 1 (BS (LS 1) 1 (LS 2))))
              (BS (BS (BS LN 2 (LS 1)) 1 (BN LN (LS 2))) 0 (BS (LS 5) 2 (BS (LS 1) 1 (LS 1))))))
          LN)),
    some
      (BS (BS (LS 3) 1 (LS 2)) 0
        (BN
          (BN (BS (BS (BN LN (LS 1)) 11 (BS (LS 3) 2 (LS 4))) 1 (BS (BN LN (LS 1)) 3 (BS (LS 2) 1 (LS 0))))
            (BS (BS LN 1 (BS LN 3 (LS 2))) 0 (BS (BN LN (LS 3)) 2 (LS 4))))
          (BN (BN (BN (LS 11) LN) (BN (LS 9) LN)) (BN (BN (LS 10) LN) (BN LN (BN LN (LS 12))))))),
    some
      (BS (BS (LS 3) 1 (LS 2)) 0
        (BN
          (BN
            (BN
              (BN
                (BS (BS (BS (BS LN 1 (LS 1)) 1 (BN LN (LS 2))) 0 (BN (BS LN 5 (LS 1)) (BS (LS 1) 4 (LS 1)))) 1
                  (BS (BN LN (BS (LS 1) 1 (LS 5))) 13 (BS (BS LN 13 (LS 1)) 1 (BN LN (LS 0)))))
                (BN (BS (BN (BN LN (LS 0)) LN) 0 (BS (BS LN 6 (LS 1)) 1 (BS (LS 3) 2 (LS 5))))
                  (BS (BN LN (LS 7)) 0 (BS (BS LN 2 (LS 4)) 0 (BS (LS 4) 1 LN)))))
              (BN
                (BS (BS (BN (BN LN (LS 2)) LN) 0 (BS (BS LN 3 (LS 1)) 8 (BS (LS 0) 8 LN))) 1
                  (BS (BN (LS 1) (BS (LS 1) 1 LN)) 1 (BS (BS LN 3 (LS 1)) 3 (LS 1))))
                (BN (BS (BN LN (BS (LS 9) 1 (LS 4))) 1 (BS (LS 4) 4 (BS (LS 6) 5 LN)))
                  (BS (BN (LS 1) (BS (LS 1) 0 (LS 1))) 2 (BS (BS LN 0 (LS 0)) 1 (BS (LS 5) 0 (LS 15)))))))
            (BN
              (BN
                (BS (BS (BN (LS 1) (BS LN 4 (LS 0))) 3 (BN (BS LN 1 (LS 1)) (BS (LS 0) 5 LN))) 2
                  (BS (BN (BS LN 1 (LS 0)) (BS (LS 1) 3 (LS 1))) 1 (BS (BN LN (LS 1)) 1 (BN LN (LS 3)))))
                (BN (BS (BS (BS LN 1 (LS 3)) 2 (BN (LS 1) (LS 1))) 2 (BS (LS 1) 5 (BS (LS 4) 5 (LS 4))))
                  (BS (BS LN 8 (LS 4)) 7 (BS (BN LN (LS 3)) 3 (BS LN 0 (LS 14))))))
              (BN
                (BS (BS (BN (LS 1) (BN LN (LS 3))) 0 (BN (BS LN 6 (LS 7)) (BS (LS 3) 8 LN))) 11
                  (BS (BN (BS LN 1 (LS 3)) (BS LN 4 (LS 4))) 1 (BS (BN LN (LS 5)) 3 (BS LN 6 (LS 1)))))
                (BN (BS (BS (BN LN (LS 4)) 1 (BN (LS 10) LN)) 3 (BS (LS 8) 1 (BS (LS 4) 1 LN)))
                  (BS (BN (LS 5) (BS (LS 1) 8 (LS 12))) 7 (BN (BS LN 3 (LS 6)) (BS LN 0 (LS 1))))))))
          LN)),
    some LN, some (BS (BS (LS 3) 1 (LS 2)) 0 (BN (BN (BN (LS 0) (LS 1)) (BS LN 2 (BN LN (LS 3)))) LN)),
    some
      (BS (BS (LS 3) 1 (LS 2)) 0
        (BN
          (BN (BS (BS (LS 2) 3 (BS LN 5 (LS 2))) 0 (BS (BS LN 2 (LS 1)) 2 (BS (LS 0) 2 (LS 5))))
            (BN (BS LN 6 (BS LN 2 (LS 4))) (BS (BS LN 2 (LS 3)) 1 LN)))
          (BN (BN (BN (BN LN (LS 9)) LN) LN) LN))),
    some
      (BS (BS (BS (LS 7) 3 (LS 5)) 1 (BS (LS 6) 2 (LS 4))) 0
        (BN
          (BN
            (BN (BS (BS (LS 0) 7 (LS 0)) 6 (BS (LS 0) 3 (BS LN 0 (LS 6))))
              (BS (BS LN 7 (BS LN 7 (LS 3))) 1 (BS (LS 5) 8 (BS LN 7 (LS 2)))))
            (BN (BS (BS LN 3 (LS 5)) 2 (BS (LS 7) 0 LN)) (BN (BS (LS 5) 3 (LS 5)) (BS (LS 4) 3 (LS 5)))))
          LN)),
    some
      (BS (BS (LS 3) 1 (LS 2)) 0
        (BN
          (BN (BS (BS (LS 4) 2 (BN LN (LS 2))) 1 (BS (LS 4) 3 (BS LN 2 (LS 1))))
            (BS (BN (LS 4) (BS LN 4 (LS 2))) 0 (BS (LS 4) 2 (LS 2))))
          LN)),
    some
      (BS (BS (BS LN 3 (LS 5)) 1 (BS LN 2 (LS 4))) 0
        (BN
          (BN (BS (BS (LS 5) 2 (LS 1)) 0 (BS (LS 1) 2 (BN LN (LS 5))))
            (BN (BS (LS 5) 1 (BS LN 4 (LS 3))) (BS (LS 4) 1 (BS LN 1 (LS 5)))))
          LN)),
    some
      (BS (BS (BS LN 3 (LS 5)) 1 (BS LN 2 (LS 4))) 0
        (BN
          (BN (BS (BS (LS 2) 4 (BS (LS 1) 2 (LS 1))) 0 (BN (BS (LS 1) 7 LN) (BS (LS 1) 6 (BS LN 2 (LS 2)))))
            (BN (BS (BS LN 2 (LS 5)) 3 (BS LN 2 (BN LN (LS 1))))
              (BS (BS LN 2 (BS LN 1 (LS 1))) 1 (BS (LS 4) 5 (BN LN (LS 3))))))
          LN)),
    some
      (BS (BS LN 1 (LS 2)) 0
        (BN
          (BN (BS (BS (LS 3) 3 (BS LN 3 (LS 3))) 1 (BS (BS LN 2 (LS 3)) 3 (BS (BN LN (LS 1)) 3 (BS LN 3 (LS 1)))))
            (BS (BS LN 1 (BS (BN LN (LS 1)) 2 (BS LN 3 (LS 0)))) 0
              (BS (BS (BN LN (LS 2)) 1 LN) 2 (BS (BS LN 4 (LS 1)) 4 (BN LN (LS 2))))))
          (BN (BN (BN LN (BN (LS 10) LN)) LN) (BN (BN LN (BN (LS 9) LN)) (BN (BN (LS 11) LN) LN))))),
    some
      (BS (BS (LS 3) 1 (LS 2)) 0
        (BN
          (BN
            (BS (BS (BS (LS 1) 1 (BN LN (LS 4))) 1 (BS (LS 1) 2 LN)) 0
              (BS (BS (LS 2) 3 (BN LN (LS 7))) 2 (BS (BS LN 2 (LS 1)) 3 LN)))
            (BN (BS (BS (BS LN 4 (LS 1)) 2 LN) 3 (BS (BS LN 5 (LS 1)) 1 (BN LN (LS 3))))
              (BS (BN (BS LN 7 (LS 2)) (BN LN (LS 5))) 1 (BS (BN LN (LS 6)) 2 (BS LN 1 (LS 6))))))
          LN)),
    some LN,
    some
      (BS (BS (BS LN 3 (LS 5)) 1 (BS LN 2 (LS 4))) 0
        (BN (BN (BS (LS 4) 0 (BS LN 6 (LS 1))) (BN (BS (LS 2) 3 (LS 2)) (BS (LS 1) 7 (BS LN 5 (LS 3))))) LN)),
    some
      (BS (BS (LS 3) 1 (BS LN 2 (LS 4))) 0
        (BN
          (BN
            (BN
              (BN (BN (BS (LS 8) 1 (LS 5)) (BS (LS 4) 4 (BS LN 5 (LS 0))))
                (BS (BS (LS 6) 4 (BS LN 5 (LS 0))) 2 (BN (BS LN 0 (LS 3)) (BS LN 3 (LS 3)))))
              (BN (BS (BS (LS 7) 5 (LS 5)) 3 (BS (BS LN 5 (LS 4)) 3 (BS LN 4 (LS 4))))
                (BS (BN (LS 3) (BS LN 5 (LS 1))) 0 (BN (BS LN 5 (LS 2)) (BS LN 2 (LS 7))))))
            (BN
              (BN (BS (BS (LS 6) 3 (LS 6)) 1 (BS (BS LN 1 (LS 1)) 2 (LS 1)))
                (BS (BS (BS LN 7 (LS 4)) 0 (BS LN 6 (LS 3))) 4 (BS (BS LN 2 (LS 0)) 3 LN)))
              (BN (BS (BS (BS LN 6 (LS 0)) 2 (LS 6)) 5 (BS (BS LN 3 (LS 5)) 4 LN))
                (BN (BN (BS LN 1 (LS 3)) (BS LN 1 (LS 4))) (BS (LS 6) 2 (BN LN (LS 6)))))))
          LN)),
    some
      (BS (BS (LS 3) 1 (BS LN 2 (LS 4))) 0
        (BN
          (BN
            (BN
              (BN (BN (BS (LS 3) 1 (LS 5)) (BS (LS 3) 4 (LS 5)))
                (BS (BS (LS 6) 4 (BS LN 5 (LS 2))) 2 (BN (LS 4) (BS LN 3 (LS 1)))))
              (BN (BS (BS (LS 2) 5 (BS LN 5 (LS 3))) 3 (BS (LS 0) 3 (BS LN 4 (LS 4))))
                (BS (BN (LS 2) (BS LN 5 (LS 5))) 0 (BN (LS 5) (BS LN 2 (LS 4))))))
            (BN
              (BN (BS (BS LN 3 (BS LN 6 (LS 1))) 1 (BS (LS 1) 2 (LS 1)))
                (BS (BS (LS 7) 0 (BS LN 6 (LS 4))) 4 (BS (BS LN 5 (LS 3)) 3 (BN LN (LS 3)))))
              (BN (BS (BS LN 2 (BS LN 6 (LS 0))) 5 (BS (BS LN 2 (LS 4)) 4 (BN LN (LS 2))))
                (BN (BN (LS 1) (LS 1)) (BS (BS LN 6 (LS 2)) 2 LN)))))
          LN)),
    some
      (BS (BS (LS 3) 1 (BS LN 2 (LS 4))) 0
        (BN (BN (BS (BS LN 4 (LS 1)) 0 (BS (LS 2) 2 (LS 5))) (BN (BS (LS 3) 3 LN) (BS LN 1 (BS LN 2 (LS 3))))) LN)),
    some
      (BS (BS (BS LN 3 (LS 5)) 1 (BS LN 2 (LS 4))) 0
        (BN
          (BN
            (BN (BS (BS (BS (LS 5) 2 LN) 2 (BS LN 1 (LS 5))) 3 (BS (BS LN 2 (LS 3)) 5 (BN LN (BS LN 4 (LS 3)))))
              (BS (BS (BS (LS 3) 6 (LS 4)) 3 (BS LN 5 (BS LN 3 (LS 4)))) 1 (BS LN 2 (BS LN 7 (LS 6)))))
            (BN (BN (BN (BS (LS 3) 5 LN) (BS LN 5 (LS 3))) (BN (BS LN 4 (LS 6)) (BS LN 5 (BS LN 4 (LS 6)))))
              (BS (BN (BS (LS 1) 2 (LS 4)) (BS LN 1 (BS LN 1 (LS 4)))) 0
                (BS (BS LN 2 (LS 2)) 4 (BN LN (BS LN 5 (LS 2)))))))
          LN)),
    some
      (BS (BS (LS 3) 1 (BS LN 2 (LS 4))) 0
        (BN
          (BN (BN (BS (BN LN (LS 1)) 3 (BS (LS 3) 6 (LS 7))) (BS (BS LN 1 (LS 5)) 1 (BS (LS 2) 1 LN)))
            (BN (BS LN 2 (BN LN (LS 8))) (BS (BS LN 5 (LS 6)) 0 (LS 4))))
          LN)),
    some
      (BS (BS (LS 3) 1 (BS LN 2 (LS 4))) 0
        (BN
          (BN (BN (BS (BN LN (LS 1)) 3 (BS (LS 3) 6 (LS 7))) (BS (BS LN 1 (LS 5)) 1 (BS (LS 2) 1 LN)))
            (BN (BS LN 2 (BN LN (LS 8))) (BS (BS LN 5 (LS 6)) 0 (LS 4))))
          LN)),
    some
      (BS (BS (LS 3) 1 (BS LN 2 (LS 4))) 0
        (BN
          (BN
            (BN
              (BS (BS (BS (LS 4) 0 (BN LN (LS 4))) 11 (BN (BS LN 5 (LS 2)) (BN LN (LS 4)))) 3
                (BN (BN (LS 4) (BS LN 2 (LS 5))) (BS (BS LN 1 (LS 2)) 3 LN)))
              (BS (BS (BS (LS 4) 0 (BN LN (LS 4))) 9 (BN (LS 6) (BN LN (LS 4)))) 1
                (BS (BS (LS 1) 1 (LS 1)) 1 (BS (BS LN 5 (LS 4)) 12 (BN LN (LS 4))))))
            (BN
              (BS (BS (BS (LS 5) 2 (BN LN (LS 5))) 3 (BS (BS LN 6 (LS 3)) 3 LN)) 2
                (BN (BS (BN LN (LS 1)) 1 (BS LN 3 (LS 4))) (BS LN 3 (BN LN (LS 4)))))
              (BS (BN (BS (BS LN 6 (LS 3)) 1 (LS 0)) (BS (BS LN 4 (LS 2)) 3 (BN LN (LS 4)))) 0
                (BN (BS (BN LN (LS 2)) 3 (BN LN (LS 4))) (BS (BN LN (LS 4)) 10 (BN LN (LS 7)))))))
          (BN (BN (BN LN (BS LN 9 (BN LN (LS 11)))) (BN LN (BN LN (BN LN (LS 9)))))
            (BN (BN LN (BN LN (BN LN (LS 10)))) (BN (BN LN (BN LN (LS 12))) LN))))),
    some
      (BS (BS (LS 3) 1 (BS LN 2 (LS 4))) 0
        (BN
          (BN (BS (BS (LS 2) 4 (BS LN 2 (LS 2))) 0 (BS (BS LN 5 (LS 6)) 2 (BS LN 5 (LS 5))))
            (BN (BS (LS 6) 3 (BS LN 3 (LS 3))) (BS (BS LN 6 (LS 3)) 1 (LS 1))))
          LN)),
    some
      (BS (BS (LS 3) 1 (BS LN 2 (LS 4))) 0
        (BN
          (BN (BN (BS (BS LN 2 (LS 0)) 3 (BS LN 2 (LS 2))) (BS (BS LN 2 (LS 3)) 1 (BS (LS 0) 2 (LS 2))))
            (BN (BS (BS (LS 2) 4 (LS 3)) 2 (BS (LS 0) 8 (LS 6)))
              (BS (BS (LS 1) 0 (LS 7)) 9 (BS (LS 0) 10 (BS LN 5 (LS 3))))))
          LN)),
    some
      (BS (BS (LS 3) 1 (BS LN 2 (LS 4))) 0
        (BN (BN (BS (LS 4) 0 (BS LN 2 (LS 5))) (BN (BS (LS 2) 3 (LS 3)) (BS (LS 1) 1 (BS LN 2 (LS 3))))) LN)),
    some
      (BS (BS (LS 3) 1 (BS LN 2 (LS 4))) 0
        (BN (BN (BS (BS LN 4 (LS 3)) 0 (BS (LS 5) 2 (LS 2))) (BN (BS (LS 3) 3 LN) (BS (LS 2) 1 (BN LN (LS 1))))) LN)),
    some
      (BS (BS (BS (LS 7) 3 (LS 5)) 1 (BS (LS 6) 2 (LS 4))) 0
        (BN
          (BN
            (BN
              (BS (BS (BN (LS 6) (LS 0)) 1 (BS (BS LN 2 (LS 2)) 3 (BS LN 3 (LS 0)))) 2
                (BS (BN (LS 2) (BS LN 8 (LS 6))) 4 (BS (LS 3) 5 (BS LN 2 (LS 6)))))
              (BS (BS (BN (LS 0) (LS 8)) 1 (BS (BS LN 3 (LS 1)) 4 (LS 1))) 9
                (BS (BS (BS LN 7 (LS 3)) 3 (BS LN 8 (LS 3))) 11 (BS (LS 3) 4 (BS LN 3 (LS 7))))))
            (BN
              (BS (BS (BN (LS 1) (LS 6)) 0 (BN (LS 1) (BS LN 6 (LS 7)))) 10
                (BS (BS (LS 0) 3 (BS LN 0 (LS 0))) 5 (BS (LS 5) 1 (BS LN 0 (LS 3)))))
              (BN (BS (BN (LS 5) (BS LN 2 (LS 2))) 7 (BS (LS 5) 1 (BS LN 0 (LS 5))))
                (BS (BS LN 4 (BS LN 2 (LS 7))) 12 (BS (LS 1) 3 (LS 0))))))
          LN)),
    some
      (BS (LS 1) 0
        (BN
          (BN
            (BN
              (BN
                (BN
                  (BN
                    (BS (BS (BS (LS 5) 0 (BN (LS 0) (LS 3))) 1 (BS (BS LN 0 (LS 1)) 2 LN)) 2
                      (BS (BN (BN LN (LS 0)) LN) 1 (BN (BN LN (LS 1)) (BS LN 1 (LS 9)))))
                    (BN (BN LN (BS (BS LN 3 (LS 0)) 3 (LS 0)))
                      (BN (BN (BS LN 0 (LS 0)) (BN LN (LS 0))) (BS (BN (LS 0) (LS 1)) 1 (BN LN (LS 1))))))
                  (BN
                    (BN (BS (BS (LS 5) 0 (BN (LS 1) LN)) 1 (BN (BN LN (LS 0)) LN))
                      (BS (BN (BS LN 1 (LS 0)) (BN LN (LS 0))) 2 (BS (BS (LS 0) 3 (LS 9)) 3 (BS LN 2 (BN LN (LS 0))))))
                    (BN (BN (BS (BN (LS 0) (LS 0)) 9 LN) (BS (LS 2) 2 (LS 1)))
                      (BS (BN (BN LN (LS 0)) (BS LN 1 (LS 1))) 4 (BS (BN LN (LS 1)) 0 (BN LN (LS 4)))))))
                (BN
                  (BN
                    (BN (BN (BS (LS 1) 0 LN) (BS (BN LN (LS 0)) 1 (BS LN 1 (LS 2))))
                      (BS (BN LN (BN LN (LS 0))) 1 (BN (BS LN 2 (LS 0)) (BS LN 1 (LS 0)))))
                    (BN (BN (BN (BN LN (LS 9)) LN) (BS (LS 3) 2 LN))
                      (BS (BN (BS LN 0 (LS 0)) (BN (LS 0) LN)) 3 (BN (BN (LS 1) (LS 9)) (BN LN (LS 3))))))
                  (BN
                    (BN (BN (BN (LS 2) (BN (LS 2) LN)) (BS (BS LN 2 (LS 0)) 2 LN))
                      (BS (BN (LS 2) (BN (LS 0) (LS 0))) 4 (BS (LS 1) 1 (LS 0))))
                    (BN (BS (BN (BN LN (LS 1)) (BN LN (LS 1))) 1 (BS LN 2 (BN LN (LS 9))))
                      (BS (BN (LS 0) (BS (LS 0) 2 (LS 2))) 1 (BN (BN (LS 1) (LS 3)) (LS 0)))))))
              (BN
                (BN
                  (BN
                    (BN (BS (BS (LS 3) 0 (BN (LS 1) LN)) 2 (BS (BS LN 1 (LS 1)) 1 (LS 2)))
                      (BS (BN LN (BN LN (BS LN 1 (LS 0)))) 3 (BN (BN (LS 1) (LS 1)) (LS 2))))
                    (BN (BN (BN (BN LN (LS 0)) LN) (BS (BS LN 0 (LS 9)) 1 (LS 9)))
                      (BS (BN (BN LN (LS 0)) (BN (LS 0) LN)) 3 (BS (BN LN (LS 0)) 0 (BN LN (BS LN 1 (LS 1)))))))
                  (BN
                    (BN (BN (BN (LS 6) (BN (LS 2) LN)) (BN (LS 2) (LS 9)))
                      (BS (BN (BS LN 2 (LS 0)) (BN LN (LS 0))) 4 (BS (LS 2) 4 (BS LN 0 (BS LN 1 (LS 1))))))
                    (BN (BN (BN (BN LN (LS 2)) (BN LN (LS 0))) (BN LN (LS 1)))
                      (BN (BN (LS 0) (BS LN 2 (LS 2))) (BS (BN LN (LS 1)) 9 (BS LN 1 (LS 4)))))))
                (BN
                  (BN
                    (BN (BS (BS (LS 6) 1 LN) 1 (BS LN 1 (LS 0)))
                      (BN (BN (BN LN (LS 0)) (BN (LS 0) (BN LN (LS 1)))) (BS (BS LN 2 (LS 0)) 1 (BS LN 1 (LS 9)))))
                    (BN (BN (BN LN (BS (LS 0) 0 LN)) (BS (BS LN 2 (BS LN 0 (LS 0))) 2 (LS 0)))
                      (BS (BN (BS LN 9 (LS 0)) (BN (LS 9) (LS 1))) 3 (BS LN 0 (BN LN (BS LN 5 (LS 1)))))))
                  (BN
                    (BN (BS (BN (BN LN (LS 9)) LN) 1 (BS (BS LN 3 (LS 1)) 2 (LS 0)))
                      (BS (BN (LS 2) (BN (LS 0) (LS 0))) 1 (BS (BN (LS 0) LN) 2 (LS 0))))
                    (BN (BS (BN (BN LN (LS 0)) (BN LN (LS 2))) 2 (BS (BS LN 1 (LS 0)) 1 (BS LN 2 (LS 0))))
                      (BS (BS (BS LN 0 (LS 0)) 1 (BS (LS 0) 2 (LS 3))) 1
                        (BS (BN (LS 0) (LS 3)) 1 (BS LN 0 (LS 4)))))))))
            (BN
              (BN
                (BN
                  (BN
                    (BS (BN (BS (LS 3) 0 (BN LN (LS 3))) (BS (BN LN (LS 1)) 1 (BS LN 1 (LS 2)))) 0
                      (BS (BN (BN LN (LS 0)) (BN (LS 0) (LS 0))) 2 (BN (BS (LS 0) 1 (LS 2)) (LS 1))))
                    (BN (BN (BN (BN LN (LS 0)) LN) (BN (LS 3) LN))
                      (BS (BN (BN LN (LS 0)) (BN (LS 0) (LS 0))) 3 (BN (BN (LS 0) (LS 0)) (BN LN (LS 2))))))
                  (BN
                    (BN (BS (BN (LS 6) (BN (LS 1) (LS 1))) 1 (BS (BN LN (LS 1)) 1 LN))
                      (BN (BN (LS 1) (BN (LS 0) (LS 0))) (BS (BS (LS 0) 2 LN) 3 (BS (LS 9) 2 (LS 1)))))
                    (BN (BS (BN (BN LN (LS 1)) (BN LN (LS 0))) 2 (BN (BS LN 2 (LS 0)) (LS 1)))
                      (BS (BS (BS LN 0 (LS 0)) 9 (BS (LS 0) 1 LN)) 4
                        (BN (BN (LS 1) (LS 1)) (BS LN 1 (BN LN (LS 1))))))))
                (BN
                  (BN
                    (BN (BS (BS (LS 1) 0 (BN LN (LS 1))) 1 (BS (BS LN 1 (LS 0)) 2 (BN LN (LS 2))))
                      (BS (BN LN (BN LN (BS LN 0 (LS 1)))) 1 (BS (BS (LS 0) 1 (LS 0)) 1 (LS 1))))
                    (BN (BS LN 2 (BS (BS LN 2 (LS 0)) 1 (LS 0)))
                      (BN LN (BS (BN (LS 0) LN) 0 (BN LN (BS LN 1 (LS 2)))))))
                  (BN
                    (BN (BS (BN LN (BN (LS 2) LN)) 1 (BN (BS LN 2 (LS 1)) (LS 0)))
                      (BS (BN (BS LN 2 (LS 9)) (BN (LS 0) (LS 0))) 4 (BS (BS LN 2 (LS 0)) 2 (BN LN (LS 1)))))
                    (BN (BS (BN (BN LN (LS 1)) (BN LN (LS 1))) 1 (BS (BN LN (LS 0)) 1 (BS LN 2 (LS 0))))
                      (BS (BN (LS 0) (BS (LS 1) 2 (LS 2))) 1 (BS (BN (LS 0) (LS 1)) 1 (BS LN 0 (LS 4))))))))
              (BN
                (BN
                  (BN
                    (BN (BS (BS (BS LN 5 (LS 9)) 1 (BN (LS 1) (LS 3))) 2 (BS (BS LN 1 (LS 1)) 1 (BS LN 1 (LS 2))))
                      (BS (BN (BN LN (LS 9)) (BN (LS 0) (LS 1))) 3 (BN (BS (LS 1) 2 (LS 1)) (BN LN (LS 0)))))
                    (BN (BN LN (BS (LS 3) 1 LN))
                      (BS (BN (BS LN 0 (LS 0)) (BN (LS 0) (LS 9))) 2 (BN (BN (LS 1) LN) (BN LN (BN LN (LS 1)))))))
                  (BN
                    (BN (BS (BN (LS 2) (BN (LS 1) (LS 2))) 1 (BS (BS LN 2 (LS 0)) 2 LN))
                      (BS (BN (BS LN 1 (LS 0)) (BN (LS 0) (LS 0))) 3
                        (BS (BS (LS 9) 1 (LS 0)) 3 (BN LN (BS LN 3 (LS 1))))))
                    (BN (BS (BN (BN LN (LS 2)) (BN LN (LS 0))) 1 (BS (BS LN 9 (LS 0)) 1 (LS 1)))
                      (BN (BS (BS LN 0 (LS 9)) 9 (BS (LS 0) 1 (LS 2))) (BN (BN (LS 1) (LS 3)) (BS LN 0 (LS 4)))))))
                (BN
                  (BN
                    (BN (BS (BS (LS 5) 1 (BN LN (LS 3))) 2 (BS (BN LN (LS 0)) 1 (BN LN (LS 3))))
                      (BS (BN (BS LN 0 (LS 0)) (BN (LS 0) LN)) 2 (BN (LS 3) (LS 2))))
                    (BN (BS (BN (BS LN 0 (LS 0)) LN) 1 (BS (BS LN 1 (LS 0)) 2 LN))
                      (BS (BN (BN LN (LS 0)) (LS 0)) 3 (BS (BN (LS 1) (LS 1)) 0 (BS LN 0 (BN LN (LS 1)))))))
                  (BN
                    (BN (BN (BN (BN LN (LS 0)) (BN (LS 2) LN)) (BN (BS LN 2 (LS 0)) (LS 0)))
                      (BS (BN LN (BN (LS 0) (LS 0))) 4 (BS (BN (LS 0) (LS 1)) 2 (BS LN 0 (LS 1)))))
                    (BN (BS (BN (BN LN (LS 0)) (BN LN (LS 1))) 1 (BN (BS LN 1 (LS 1)) LN))
                      (BS (BS LN 1 (BN (LS 0) (LS 2))) 2 (BS LN 1 (BS LN 0 (LS 6))))))))))
          (BN
            (BN
              (BN LN
                (BN (BN (BN LN (BN (BN (BN LN (LS 9)) (BN (LS 9) LN)) LN)) (BN LN (BN (BN LN (BN LN (LS 9))) LN)))
                  (BN (BN LN (BN LN (BN (BN (LS 9) LN) LN)))
                    (BN (BN LN (BN (LS 9) LN)) (BN (BS (BN LN (LS 9)) 9 LN) LN)))))
              (BN LN
                (BN (BN (BN LN (BN LN (BN (BN (LS 9) LN) LN))) LN) (BN (BN LN (BN (BN (BN LN (LS 9)) LN) LN)) LN))))
            (BN
              (BN
                (BN (BN (BN LN (BN LN (BN LN (BN LN (LS 9))))) (BN LN (BN (BN (LS 9) LN) LN)))
                  (BN (BN LN (BN LN (BN (BN LN (LS 9)) LN))) LN))
                (BN (BN LN (BN (BN (BN (BN LN (LS 9)) LN) LN) (BN LN (BN (BN LN (LS 9)) LN)))) LN))
              (BN
                (BN (BN LN (BN (BN LN (BN (BN LN (LS 9)) (LS 9))) (BN LN (LS 9))))
                  (BN (BN (BN LN (BN LN (LS 9))) LN) (BN LN (BN LN (LS 9)))))
                (BN
                  (BN (BN (BN LN (BN LN (LS 9))) (BN LN (BN LN (BN LN (LS 9)))))
                    (BN LN (BN (BN (LS 9) (BN (LS 9) LN)) LN)))
                  LN)))))),
    some
      (BS (LS 1) 0
        (BN
          (BN
            (BN (BN (BS (LS 3) 3 (LS 5)) (BS (LS 5) 1 (LS 0)))
              (BS (BS (LS 3) 0 (LS 1)) 4 (BS (BN (LS 0) (LS 2)) 0 (BS LN 2 (LS 3)))))
            (BN (BS (BS (LS 0) 0 (BS LN 5 (LS 1))) 0 (BS LN 2 (BS LN 1 (LS 2))))
              (BN (BS LN 3 (LS 1)) (BS (BS (LS 0) 0 (LS 2)) 0 (BS LN 3 (LS 0))))))
          LN)),
    some
      (BS (LS 1) 0
        (BN
          (BN
            (BN (BS (BS (BS LN 1 (LS 1)) 2 (LS 2)) 1 (BN (LS 4) (BS (LS 3) 1 (LS 2))))
              (BS (BS (BS LN 3 (LS 1)) 4 (BS (LS 2) 3 (LS 1))) 0 (BS (LS 3) 3 (BS (LS 2) 1 LN))))
            (BN (BS (BS (BS LN 3 (LS 1)) 2 (BS LN 2 (LS 1))) 2 (BS (LS 3) 3 (BS (LS 2) 1 LN)))
              (BN (BS (LS 3) 2 (BS (LS 2) 2 LN)) (BS (LS 3) 3 (BN (LS 1) LN)))))
          LN)),
    some
      (BS (LS 1) 0
        (BN
          (BN (BS (BS (BN LN (LS 3)) 1 (BS LN 5 (LS 2))) 0 (BS (BS LN 2 (LS 1)) 4 (BS (LS 2) 3 (LS 4))))
            (BN (BS (BS LN 2 (LS 3)) 3 (BS (LS 2) 5 (LS 5))) (BS (BN LN (LS 3)) 2 (BS LN 3 (LS 4)))))
          LN)),
    some
      (BS (BS (LS 3) 1 (LS 2)) 0
        (BN
          (BN (BN (BS (BS (LS 2) 2 (LS 2)) 1 (BS (LS 2) 2 LN)) (BS (BS (LS 3) 1 (LS 0)) 1 (BN (LS 2) (LS 2))))
            (BN (BN (BS (LS 2) 2 (LS 1)) (BS (LS 1) 1 (LS 1))) (BS (BS (LS 2) 1 LN) 0 (BS (LS 1) 1 (BS LN 3 (LS 0))))))
          (BN LN (BN LN (BN (BN LN (LS 9)) LN))))),
    some
      (BS (BS (LS 3) 1 (LS 2)) 0
        (BN
          (BN
            (BN
              (BN
                (BN (BS (BN LN (BS LN 1 (LS 0))) 1 (BS (BN LN (LS 1)) 2 (BS (LS 1) 1 LN)))
                  (BS (BS LN 4 (BS LN 1 (LS 1))) 1 (BS (BN LN (LS 0)) 1 (BN (LS 1) (LS 1)))))
                (BN (BN (BS LN 4 (BS LN 1 (LS 0))) (BN LN (BN (LS 2) (LS 0))))
                  (BS (BS (BN LN (LS 0)) 2 (BS LN 1 (LS 0))) 3 (BS LN 1 (BN (LS 1) LN)))))
              (BN
                (BN (BN (BS LN 4 (BN LN (LS 0))) (BS LN 2 (BN (LS 2) (LS 0))))
                  (BS (BN (BN LN (LS 0)) (BN LN (LS 0))) 6 (BS (BN LN (LS 1)) 1 (BN (LS 1) (LS 9)))))
                (BN (BS (BS (BN LN (LS 1)) 4 (BS LN 1 (LS 0))) 1 (BS LN 1 (BN (LS 4) (LS 0))))
                  (BS (BS (BN LN (LS 0)) 2 (BS (LS 1) 3 (LS 0))) 0 (BN LN (BN (LS 0) (LS 0)))))))
            (BN
              (BN
                (BN (BS (BS (BN LN (LS 0)) 4 (LS 1)) 2 (BS (BN LN (LS 0)) 4 (BS (LS 1) 1 (LS 0))))
                  (BS (BS (BN LN (LS 0)) 4 (LS 9)) 6 (BS LN 5 (BS (LS 3) 6 LN))))
                (BN (BS (BS (BN LN (LS 1)) 5 (LS 0)) 1 (BS LN 1 (BS (LS 2) 2 (LS 0))))
                  (BS (BS LN 2 (BS (LS 0) 2 (LS 0))) 2 (BS (BN LN (LS 9)) 1 (BS LN 2 (LS 0))))))
              (BN
                (BN (BS (BS (BN LN (LS 0)) 4 (LS 1)) 2 (BS LN 2 (BS (LS 1) 3 (LS 0))))
                  (BS (BS (BN LN (LS 0)) 2 (BN LN (LS 0))) 3 (BS (BN LN (LS 0)) 2 (BS (LS 1) 4 LN))))
                (BN (BS (BN LN (BS LN 0 (LS 0))) 1 (BS (BN LN (LS 0)) 1 (BS (LS 2) 3 (LS 1))))
                  (BN (BS (BN LN (LS 0)) 5 (BS (LS 1) 3 (LS 0))) (BS (LS 9) 1 (LS 1)))))))
          (BN (BN LN (BN (BN LN (BN (BN LN (LS 9)) LN)) (BN LN (BN LN (BN (BN LN (LS 9)) LN)))))
            (BN LN (BN (BN LN (BN LN (BN LN (BN LN (LS 9))))) (BN LN (BN LN (BN LN (BN (LS 9) LN))))))))),
    some
      (BS (BS (LS 3) 1 (LS 2)) 0
        (BN
          (BN
            (BN
              (BN
                (BN (BN (BS (BN LN (LS 1)) 0 (LS 7)) (BS (BS LN 5 (LS 5)) 6 LN))
                  (BS (BS (BN LN (LS 2)) 0 (LS 7)) 1 (BS (BN LN (LS 0)) 0 (LS 1))))
                (BN (BS (BN LN (LS 2)) 2 (BS (BN LN (LS 2)) 1 (LS 3)))
                  (BS (BN (BN LN (LS 2)) (LS 0)) 1 (BS (BN LN (LS 5)) 0 (LS 0)))))
              (BN (BN (BN (BS LN 3 (LS 7)) (LS 3)) (BS (BN LN (LS 3)) 0 (BN (BS LN 7 (LS 1)) (LS 0))))
                (BN (BS LN 1 (BS (BN LN (LS 3)) 0 (LS 3))) (BS (BS (BS LN 1 (LS 2)) 1 (LS 1)) 4 (LS 3)))))
            (BN
              (BN
                (BN (BN (BS (BN LN (LS 1)) 2 (LS 0)) (BN (LS 5) (LS 6)))
                  (BS (BS (BN LN (LS 2)) 2 (LS 7)) 5 (BS (BS LN 1 (LS 3)) 2 (LS 0))))
                (BN (BS LN 1 (BS (BS LN 3 (LS 2)) 0 (LS 0)))
                  (BS (BS (BS LN 1 (LS 0)) 1 (LS 3)) 0 (BS (LS 6) 2 (LS 2)))))
              (BN
                (BN (BS (BS (BN LN (LS 3)) 0 LN) 2 (BN (BS LN 6 (LS 0)) (LS 0)))
                  (BS (BS (BN LN (LS 0)) 6 (LS 3)) 0 (BS (BS LN 7 (LS 5)) 1 (LS 2))))
                (BN (BS (BS (BN LN (LS 1)) 0 (LS 0)) 2 (BS (BN LN (LS 3)) 2 LN))
                  (BN (BN LN (LS 3)) (BS (LS 0) 0 (LS 1)))))))
          LN)),
    some
      (BS (BS (LS 3) 1 (LS 2)) 0
        (BN
          (BN
            (BN
              (BN (BN (BS (BS LN 1 (BN LN (LS 0))) 0 (BN LN (LS 3))) (BS (BS LN 0 (LS 2)) 2 (BS (BS LN 6 (LS 1)) 2 LN)))
                (BN (BS (BS LN 0 (BS LN 1 (LS 1))) 2 (BN (BS LN 0 (LS 0)) (LS 0)))
                  (BS (BS LN 4 (LS 1)) 0 (BS (BN LN (LS 1)) 1 (LS 2)))))
              (BN
                (BN (BN (BS LN 2 (BS LN 1 (LS 3))) (BN LN (LS 4))) (BS (BS LN 2 (LS 1)) 6 (BS (BN LN (LS 2)) 2 (LS 0))))
                (BN (BS (BN LN (BS LN 3 (LS 2))) 1 (BS (BN LN (LS 0)) 0 (LS 0)))
                  (BS (BS LN 1 (LS 1)) 0 (BS (BN LN (LS 0)) 2 (LS 2))))))
            (BN
              (BN (BN (BN (BS LN 0 (BS LN 1 (LS 0))) (LS 4)) (BS (BS LN 0 (LS 1)) 1 (BS (BN LN (LS 0)) 0 (LS 1))))
                (BN (BS (BN LN (BS LN 3 (LS 2))) 2 (BS (BS LN 0 (LS 2)) 1 (LS 3)))
                  (BS (BN LN (LS 3)) 1 (BS LN 0 (LS 0)))))
              (BN
                (BN (BN (BS LN 3 (BS LN 2 (LS 0))) (BS (BN LN (LS 0)) 3 LN))
                  (BS (BN LN (LS 1)) 0 (BN (BN LN (LS 1)) (LS 0))))
                (BN (BS (BN LN (LS 1)) 1 (BS (BS LN 6 (LS 1)) 0 (LS 3)))
                  (BS (BS LN 1 (LS 0)) 5 (BS (BN LN (LS 0)) 3 LN))))))
          LN)),
    some
      (BS (BS (LS 3) 1 (LS 2)) 0
        (BN
          (BN
            (BN
              (BN
                (BN (BS (BN (BS LN 0 (LS 0)) (BS LN 0 (LS 1))) 2 (BS (LS 0) 1 (BS (LS 0) 1 LN)))
                  (BN (BN (BN LN (LS 1)) (LS 2)) (BS (BN LN (LS 2)) 0 (BS (LS 3) 0 LN))))
                (BN (BS (BS (BN LN (LS 0)) 2 (BS (LS 0) 1 (LS 1))) 0 (BS (BN LN (LS 1)) 0 (BS (LS 0) 3 LN)))
                  (BN (LS 5) (BN (BS LN 0 (LS 0)) (BS (LS 3) 0 LN)))))
              (BN
                (BN (BN (BS (LS 3) 7 (BS LN 0 (LS 2))) (BS (BS LN 1 (LS 0)) 0 (BS (LS 0) 1 LN)))
                  (BN (BN (BN LN (LS 2)) (BN LN (LS 0))) (BS (BN LN (LS 1)) 3 (BN (LS 0) LN))))
                (BN (BN (BN (BN LN (LS 1)) (BS (LS 3) 3 (LS 0))) (BN (BN LN (LS 1)) (BS (LS 1) 0 LN)))
                  (BN (BS LN 3 (BN LN (LS 0))) (BN (LS 1) (BS (LS 0) 1 LN))))))
            (BN
              (BN
                (BN (BN (BS (BS LN 0 (LS 3)) 8 (LS 1)) (BS (BS LN 0 (LS 2)) 0 (BS (LS 1) 0 LN)))
                  (BN (BS LN 4 (LS 0)) (BS (BN LN (LS 2)) 4 (BS (LS 0) 2 LN))))
                (BN (BS (BS (BN LN (LS 0)) 5 (BS (LS 0) 4 (LS 1))) 6 (BS (BN LN (LS 0)) 4 (BS (LS 0) 0 LN)))
                  (BN (BN (BN LN (LS 3)) (BS LN 3 (LS 0))) (BS (LS 0) 8 (LS 2)))))
              (BN
                (BN (BS (BS (BS LN 0 (LS 2)) 2 (LS 2)) 0 (BS (BS LN 2 (LS 0)) 4 (BN (LS 0) LN)))
                  (BN (BN (BN LN (LS 2)) (BS LN 1 (LS 0))) (BS (BS LN 0 (LS 3)) 0 (BS (LS 3) 5 LN))))
                (BN (BN (BS (BN LN (LS 0)) 8 (BS (LS 0) 2 (LS 0))) (BS (BN (LS 0) LN) 1 (BS (LS 0) 2 LN)))
                  (BN (BN (BN LN (LS 3)) (BS (LS 0) 0 LN)) (BS (LS 0) 2 (BS (LS 3) 0 LN)))))))
          LN)),
    some
      (BS (BS (LS 3) 1 (LS 2)) 0
        (BN
          (BN
            (BN (BS (BS (LS 0) 0 (BN LN (LS 3))) 4 (BS (LS 0) 1 (BS LN 0 (BS LN 2 (LS 0)))))
              (BN (BS (BN LN (LS 1)) 0 (BN LN (LS 3))) (BS (LS 3) 0 (BS LN 2 (LS 0)))))
            (BN (BN (BS (LS 2) 2 (BN LN (LS 0))) (BS (BS LN 2 (LS 3)) 1 (BS LN 2 (BS LN 0 (LS 0)))))
              (BN (BS (BS LN 5 (LS 1)) 1 (LS 0)) (BS (BS LN 0 (LS 0)) 1 (BS LN 0 (LS 2))))))
          LN)),
    some
      (BS (BS (LS 3) 1 (LS 2)) 0
        (BN
          (BN
            (BN
              (BN (BS (BS (LS 0) 0 (BN (LS 0) LN)) 0 (BS (LS 3) 1 (BS LN 2 (LS 4))))
                (BS (BN (LS 1) (BS (LS 3) 3 LN)) 5 (BS (LS 0) 2 (LS 0))))
              (BN (BS (BS (LS 0) 3 (BS (LS 1) 2 LN)) 0 (BS (LS 2) 0 (BS LN 0 (LS 2))))
                (BN (BN (LS 3) (BS (LS 0) 3 LN)) (BS (LS 0) 0 LN))))
            (BN
              (BN (BS (BS (LS 6) 1 (LS 2)) 4 (BS LN 0 (LS 0)))
                (BN (BN (LS 0) (BN (LS 1) LN)) (BS (LS 1) 0 (BS LN 1 (LS 3)))))
              (BN (BS (BS (LS 2) 0 (BN (LS 1) LN)) 1 (BS (LS 0) 2 (BS LN 1 (LS 2))))
                (BN (BS (LS 0) 1 (BN (LS 2) (LS 4))) (BS (BS (LS 0) 1 LN) 1 (BS LN 2 (LS 0)))))))
          LN)),
    some (BS (LS 1) 0 (BN (BN (BS (BS LN 1 (LS 1)) 1 (BS LN 2 (LS 2))) (BS (BS LN 1 (LS 1)) 0 (BN LN (LS 2)))) LN)),
    some
      (BS (BS (LS 3) 1 (LS 2)) 0
        (BN
          (BN (BN (BS (BS (LS 2) 2 (LS 2)) 1 (BS (LS 2) 2 LN)) (BS (BS (LS 3) 1 (LS 0)) 1 (BN (LS 2) (LS 2))))
            (BN (BN (BS (LS 2) 2 (LS 1)) (BS (LS 1) 1 (LS 1))) (BS (BS (LS 2) 1 LN) 0 (BS (LS 1) 1 (BS LN 3 (LS 0))))))
          (BN LN (BN LN (BN (BN LN (LS 9)) LN))))),
    some
      (BS (LS 1) 0
        (BN
          (BN (BS (BS (LS 1) 2 (BS LN 1 (LS 2))) 0 (BN (LS 1) (BS LN 2 (LS 2))))
            (BN (BS (LS 1) 2 (BS LN 3 (LS 3))) (BS (BS LN 1 (LS 2)) 2 LN)))
          LN)),
    some
      (BS (LS 1) 0
        (BN
          (BN
            (BN (BS (BS (LS 0) 2 (BN LN (LS 1))) 1 (BS (LS 1) 3 (LS 1)))
              (BS (BS (LS 1) 2 (BN LN (LS 1))) 1 (BS (LS 0) 1 (LS 1))))
            (BN (BN (BS (LS 1) 2 (BS LN 1 (LS 2))) (BS LN 2 (LS 1)))
              (BS (BS (LS 2) 2 (LS 1)) 0 (BS (BN LN (LS 1)) 1 LN))))
          (BN LN (BN LN (BN LN (BN (LS 9) LN)))))),
    some
      (BS (BS (LS 3) 1 (LS 2)) 0
        (BN
          (BN
            (BN
              (BN (BS (BN (LS 0) (BN (LS 0) LN)) 1 (BS (LS 2) 2 (BS LN 2 (LS 3))))
                (BS (BS LN 2 (LS 0)) 4 (BS (BS (LS 1) 7 LN) 7 (LS 2))))
              (BN (BS (BS (LS 0) 0 (BN LN (LS 0))) 0 (BS (BS (LS 0) 2 LN) 5 (BS LN 8 (LS 1))))
                (BN (BS (LS 0) 0 (BS LN 2 (LS 0))) (BS (BN (LS 3) LN) 1 (BS LN 0 (LS 0))))))
            (BN
              (BN (BS (BN (LS 3) (BS (LS 2) 3 LN)) 6 (BS (BS (LS 0) 0 LN) 0 LN))
                (BN (BS (LS 7) 2 (BS LN 0 (LS 0))) (BS (BS (LS 1) 0 LN) 1 (LS 3))))
              (BN (BS (BS (LS 3) 0 (BS LN 8 (LS 0))) 1 (BS LN 7 (LS 0)))
                (BN (BS (LS 0) 0 (LS 0)) (BS (BS (LS 1) 3 LN) 2 (BN LN (LS 2)))))))
          LN)),
    some (BS (LS 1) 0 (BN (BN (BS (BS LN 2 (LS 1)) 1 (BS LN 1 (LS 1))) (BS (BS LN 1 (LS 3)) 0 (BN (LS 1) LN))) LN)),
    some
      (BS (LS 1) 0
        (BN
          (BN (BS (BS (LS 1) 1 (LS 1)) 0 (BN (LS 1) (BS LN 1 (LS 1))))
            (BN (BS (LS 1) 1 (BS LN 2 (LS 1))) (BS (LS 1) 1 (BN LN (LS 1)))))
          LN)),
    some
      (BS (LS 1) 0
        (BN
          (BN
            (BN (BS (BS (BN LN (LS 0)) 5 (LS 5)) 0 (BS (LS 2) 4 (LS 4)))
              (BS (BS (LS 2) 0 (LS 5)) 0 (BS (LS 5) 1 (BS LN 4 (LS 1)))))
            (BN (BN (BS (BS LN 2 (LS 0)) 5 (LS 0)) (BS (LS 1) 2 LN))
              (BS (BS (LS 0) 0 LN) 3 (BS (LS 0) 0 (BS LN 0 (LS 1))))))
          LN)),
    some
      (BS (LS 1) 0
        (BN
          (BN
            (BN (BN (BS (LS 3) 3 (LS 5)) (BS (LS 5) 2 (BS LN 5 (LS 2))))
              (BS (BS (LS 3) 0 (BS LN 0 (LS 2))) 4 (BS (BN (LS 0) (LS 1)) 0 (BS LN 1 (LS 3)))))
            (BN (BS (BS (LS 0) 0 (BS LN 5 (LS 2))) 0 (BS LN 1 (BS LN 2 (LS 1))))
              (BN (BS LN 3 (BS LN 0 (LS 0))) (BS (BS (LS 0) 0 (LS 1)) 0 (BS LN 3 (LS 0))))))
          LN)),
    some
      (BS (LS 1) 0
        (BN
          (BN (BN (BS (BS LN 2 (LS 2)) 1 (BS (LS 1) 3 (LS 1))) (BS (BS (LS 1) 2 (LS 1)) 1 (BN (LS 1) (LS 1))))
            (BN (BN (BS (LS 1) 2 (LS 1)) (BS (LS 2) 1 (LS 3))) (BS (BS (LS 1) 2 (LS 1)) 0 (BS (LS 1) 1 LN))))
          LN)),
    some
      (BS (LS 1) 0
        (BN
          (BN
            (BN (BS (BS (LS 1) 3 (LS 3)) 0 (BS (LS 2) 3 (LS 3)))
              (BS (BS (BN LN (LS 0)) 0 (LS 3)) 0 (BS (LS 2) 1 (LS 5))))
            (BN (BN (BS (LS 1) 3 (LS 0)) (BS (LS 0) 2 LN)) (BS (BS (BS LN 2 (LS 0)) 0 (LS 0)) 4 (BS (LS 1) 0 (LS 0)))))
          LN)),
    some
      (BS (LS 1) 0
        (BN
          (BN
            (BN (BN (BS (LS 3) 3 (BS (LS 0) 5 (LS 1))) (BS (LS 3) 2 (BS LN 5 (LS 2))))
              (BS (BS (LS 3) 0 (LS 0)) 4 (BS (LS 5) 0 (BS LN 1 (LS 2)))))
            (BN (BS (BS (LS 0) 0 (BS (LS 0) 5 (LS 1))) 0 (BS LN 1 (BS LN 2 (LS 0))))
              (BN (BS (LS 0) 3 (BS LN 0 (LS 2))) (BS (LS 0) 0 (BS LN 3 (LS 1))))))
          LN)),
    some
      (BS (BS (LS 3) 1 (BS LN 2 (LS 4))) 0
        (BN
          (BN
            (BN
              (BN
                (BS (BS (BN (BN LN (LS 9)) (LS 0)) 9 (BS (LS 3) 3 (LS 2))) 0
                  (BS (BN LN (BN (LS 0) (LS 1))) 2 (BN (LS 11) (LS 1))))
                (BS (BS (BS (LS 3) 3 (LS 0)) 3 (BS (BS LN 13 (LS 11)) 4 (BS (LS 2) 11 (LS 11)))) 1
                  (BS (LS 11) 0 (BS LN 9 (BS (LS 3) 0 LN)))))
              (BN
                (BS (BN (BN LN (BS LN 2 (LS 2))) (BS (BS LN 11 (LS 1)) 0 (BS (LS 2) 9 LN))) 0
                  (BS (BS LN 0 (BN LN (LS 1))) 4 (BN LN (BS (LS 3) 12 LN))))
                (BN (BS (BS LN 2 (BS LN 4 (LS 1))) 3 (BN (LS 13) (BS LN 1 (LS 12))))
                  (BS (BS LN 3 (BN (LS 3) LN)) 9 (BS LN 1 (BN (LS 1) LN))))))
            (BN
              (BN
                (BN (BN (BN (LS 1) (BS LN 1 (LS 0))) (BS (BS LN 9 (LS 9)) 0 (LS 3)))
                  (BS (LS 0) 0 (BN (LS 9) (BS (LS 3) 3 LN))))
                (BS (BS (BS LN 1 (BS LN 3 (LS 1))) 0 (BN (BS LN 3 (LS 2)) (LS 12))) 5
                  (BS LN 2 (BS LN 0 (BS (LS 3) 9 (LS 9))))))
              (BN
                (BS (BN (BN LN (BN LN (LS 0))) (BS (BS LN 12 (LS 10)) 11 (BS (LS 2) 0 (LS 3)))) 2
                  (BS (BN LN (BN (LS 4) (LS 10))) 3 (BS LN 4 (BS LN 11 (LS 13)))))
                (BN (BS (BN LN (BN (LS 1) (LS 1))) 1 (BN (LS 12) (LS 2))) (BS (LS 3) 0 (BS (LS 1) 0 (BN (LS 2) LN)))))))
          (BN
            (BN (BN (BN (BN (LS 11) LN) LN) (BN LN (BN LN (BN (BS LN 11 (LS 12)) LN))))
              (BN (BN (BS (BS (BN LN (LS 10)) 9 LN) 9 LN) (BN LN (BN (LS 13) LN)))
                (BN LN (BN LN (BN (BN LN (LS 10)) (LS 13))))))
            (BN
              (BN (BN (BS (BS (BN LN (LS 11)) 10 LN) 10 LN) (BN (BN LN (BN (LS 9) LN)) LN))
                (BN LN (BN LN (BN (BS LN 9 (LS 11)) LN))))
              (BN (BN (BN (BN (BN LN (LS 9)) LN) LN) (BN LN (BN (BS LN 12 (LS 13)) LN)))
                (BN LN (BN LN (BN (BN LN (LS 9)) (BS LN 12 (LS 9)))))))))),
    some
      (BS (BS LN 1 (LS 2)) 0
        (BN
          (BN
            (BN (BS (BS (LS 1) 1 (BN LN (LS 1))) 2 (BN LN (BN LN (LS 1))))
              (BN (BS (BN LN (LS 1)) 3 (BN (LS 1) LN)) (BS (LS 9) 10 (BN (LS 0) LN))))
            (BN (BS (BS (LS 2) 1 (BN LN (LS 0))) 0 (BN (BN LN (LS 0)) (BN LN (LS 9))))
              (BN (BS LN 1 (BN LN (LS 2))) (BS (BN LN (LS 1)) 1 LN))))
          (BN (BN (BN LN (BN LN (LS 11))) (BN LN (BN LN (BS LN 9 (LS 9)))))
            (BN (BN LN (BN LN (LS 10))) (BN LN (BN LN (BN (LS 9) LN))))))),
    some
      (BS (BS (LS 3) 1 (LS 2)) 0
        (BN
          (BN (BN (BS (LS 4) 1 (BN LN (LS 1))) (BN LN (BS LN 3 (LS 1))))
            (BN (BS (BS LN 4 (LS 2)) 0 (BN LN (LS 4))) (BN (LS 4) (LS 2))))
          LN)),
    some
      (BS (BS (LS 3) 1 (LS 2)) 0
        (BN
          (BN
            (BN (BS (BS LN 4 (LS 4)) 0 (BN LN (BS LN 4 (LS 1))))
              (BN (BS LN 4 (BS LN 2 (LS 1))) (BS (LS 5) 2 (BN LN (LS 4)))))
            (BN (BN (BN (LS 4) (LS 4)) (BS (LS 4) 3 (LS 1)))
              (BN (BN (LS 6) (BS LN 6 (LS 4))) (BS (BS LN 3 (LS 2)) 1 (BS LN 4 (LS 4))))))
          LN)),
    some
      (BS (BS (LS 3) 1 (LS 2)) 0
        (BN
          (BN
            (BN (BS (BN (BN LN (LS 4)) (BN (LS 1) (LS 4))) 1 (BN (BS LN 3 (LS 4)) (BN (LS 4) LN)))
              (BN (BS (LS 2) 5 (BN (LS 1) (LS 2))) (BS (BN (LS 4) (LS 3)) 3 (BS (LS 4) 4 LN))))
            (BN (BS (BS (BS LN 0 (LS 5)) 4 (BN (LS 1) (LS 2))) 0 (BN (BN LN (LS 5)) (BN (LS 4) LN)))
              (BN (BS (BS LN 1 (LS 5)) 4 (BN (LS 4) LN)) (BS (BN LN (LS 4)) 2 (BN (LS 6) LN)))))
          (BN (BN (BN LN (BN LN (LS 9))) (BN (BN LN (LS 11)) LN))
            (BN (BN (BN LN (LS 12)) LN) (BN (BN LN (LS 10)) LN))))),
    some
      (BS (BS LN 1 (LS 2)) 0
        (BN
          (BN
            (BN (BS (BN (BS LN 6 (LS 1)) (BN LN (LS 0))) 1 (BS LN 2 (BS LN 2 (LS 0))))
              (BN (BS (BS LN 0 (LS 1)) 2 (BS LN 2 (LS 6))) (BN (LS 2) (BS (LS 2) 2 (LS 6)))))
            (BN (BS (BS (BS LN 6 (LS 2)) 2 (BS LN 2 (LS 4))) 3 (BN (LS 0) (BS LN 1 (LS 2))))
              (BN (BN (BS LN 0 (LS 0)) (BN LN (LS 5))) (BS (BS LN 0 (LS 4)) 4 (BS (LS 0) 0 (LS 6))))))
          (BN (BN (BN LN (BN (BN LN (LS 10)) LN)) LN) (BN (BN LN (BN (BN LN (LS 9)) LN)) LN)))),
    some
      (BS (BS (BS LN 3 (LS 5)) 1 (BS LN 2 (LS 4))) 0
        (BN
          (BN
            (BN (BN (BN (BS LN 4 (LS 1)) (BS LN 4 (LS 5))) (BS (LS 5) 3 (BS (LS 1) 1 LN)))
              (BN (BN LN (BS (LS 5) 4 LN)) (BS (BS LN 5 (LS 4)) 1 (BS (LS 4) 4 LN))))
            (BN (BN (BS (BN LN (LS 1)) 4 (BS (LS 2) 1 (LS 0))) (BS (BS LN 5 (LS 3)) 2 (BS (LS 1) 12 LN)))
              (BN (BN (BS LN 5 (LS 1)) (LS 4)) (BS (BS LN 4 (LS 2)) 0 (LS 4)))))
          (BN (BN (BN LN (BN LN (BN LN (LS 11)))) (BN (BN LN (BN LN (LS 13))) (BN LN (BN LN (LS 9)))))
            (BN (BN LN (BN LN (BN LN (LS 10)))) (BN (BN LN (BN LN (LS 12))) LN))))),
    some
      (BS (BS (LS 3) 1 (BS LN 2 (LS 4))) 0
        (BN
          (BN
            (BN
              (BN
                (BN
                  (BS (BS (BS (LS 4) 4 (LS 0)) 0 (BS LN 1 (BS LN 16 (LS 0)))) 1 (BN (LS 4) (BS LN 1 (BS LN 3 (LS 3)))))
                  (BS (BN (BS LN 6 (LS 15)) (BS (LS 0) 1 (BS LN 1 (LS 2)))) 2 (BS (BN LN (LS 12)) 10 (BN LN (LS 4)))))
                (BN
                  (BN (BN (BS (LS 1) 14 (LS 1)) (BS (LS 5) 1 (BS LN 9 (LS 2)))) (BN (LS 1) (BS LN 1 (BS LN 2 (LS 1)))))
                  (BN (BN (BS (LS 8) 4 LN) (BS LN 1 (LS 2))) (BS (BS LN 1 (LS 14)) 1 (BN LN (BS LN 4 (LS 1)))))))
              (BN
                (BN (BS (BS (BS (LS 3) 1 (LS 1)) 5 (BS (LS 9) 1 LN)) 1 (BS (BS LN 4 (LS 10)) 2 (BS LN 2 (LS 3))))
                  (BS (BN LN (BN (LS 4) LN)) 1 (BS (LS 2) 1 (BN LN (BN LN (LS 0))))))
                (BN (BN (BN (BS (LS 1) 4 LN) (BS (LS 3) 1 (BN LN (LS 0)))) (BN (LS 10) (BS LN 1 (LS 1))))
                  (BS (BN (BN (LS 1) LN) (BN LN (BS LN 11 (LS 1)))) 0
                    (BN (BS LN 1 (BS LN 1 (LS 1))) (BN (LS 0) (LS 2)))))))
            (BN
              (BN
                (BN (BN (BS (BS (LS 4) 3 LN) 1 (BS LN 1 (LS 17))) (BS (LS 4) 1 (BN LN (BS LN 2 (LS 1)))))
                  (BS (BN (BS (LS 0) 2 LN) (BS (LS 7) 1 (BN LN (LS 2)))) 2
                    (BS (BN LN (LS 13)) 1 (BN LN (BS LN 2 (LS 4))))))
                (BN (BS (BN (BN (LS 1) (LS 1)) (BS (LS 2) 6 (BN LN (LS 2)))) 3 (BN LN (BS LN 1 (BS LN 2 (LS 4)))))
                  (BS (BS (BN (LS 0) LN) 1 (BS LN 2 (BS LN 1 (LS 1)))) 5
                    (BS (BS LN 1 (BN LN (LS 0))) 1 (BN LN (BN LN (LS 4)))))))
              (BN
                (BN (BN (BS (BS (LS 4) 3 (LS 1)) 3 (BS (LS 10) 1 LN)) (BS (BS LN 4 (LS 11)) 1 (LS 2)))
                  (BN (BN (BS (LS 8) 10 LN) (BS LN 1 (BN LN (LS 3)))) (BS LN 4 (BN LN (BS LN 4 (LS 0))))))
                (BN (BS (BN (BN (LS 1) (LS 1)) (BS (LS 6) 2 LN)) 3 (BS (LS 4) 1 (BS LN 4 (BS LN 3 (LS 4)))))
                  (BN (BN (LS 10) (BS LN 1 (BN LN (LS 1))))
                    (BS (BS LN 2 (BN LN (LS 1))) 10 (BN (LS 2) (BS LN 2 (LS 4)))))))))
          (BN
            (BN
              (BN (BN LN (BN (LS 12) (BN LN (BN (LS 13) LN))))
                (BN (BN LN (BN LN (BN (LS 17) LN))) (BN LN (BN LN (BN (LS 9) LN)))))
              (BN (BN LN (BN (LS 10) (BN LN (BN (LS 11) LN))))
                (BN (BN (BN LN (BN LN (LS 9))) (BN LN (BN (LS 15) LN))) LN)))
            (BN
              (BN (BN (BN (BN LN (BN LN (BN LN (LS 9)))) LN) (BN (LS 11) (BN LN (BN (LS 12) LN))))
                (BN (BN LN (BN LN (BN (LS 16) LN))) LN))
              (BN (BN LN (BN (LS 9) (BN LN (BN (LS 10) LN)))) (BN (BN LN (BN LN (BN (LS 14) LN))) LN)))))),
    some
      (BS (BS (LS 3) 1 (BS LN 2 (LS 4))) 0
        (BN
          (BN
            (BN
              (BN
                (BN
                  (BS (BS (BS (LS 3) 3 (BS LN 18 (LS 1))) 5 (BN (LS 1) (BS LN 2 (LS 0)))) 2
                    (BS (BS LN 3 (LS 5)) 3 (BN LN (LS 13))))
                  (BS (BN (BS LN 6 (BN LN (LS 5))) (BN LN (BS LN 7 (LS 11)))) 4
                    (BN (BS LN 5 (LS 2)) (BN (BS LN 14 (LS 1)) LN))))
                (BN
                  (BS (BS (BS (LS 1) 3 LN) 5 (BS LN 1 (BN LN (LS 11)))) 3
                    (BS (BS LN 6 (BS LN 5 (LS 0))) 1 (BN (LS 11) (LS 5))))
                  (BN (BS (BS LN 3 (LS 3)) 1 (BN LN (LS 5))) (BN (BN (LS 0) (BN LN (LS 3))) (BS (LS 3) 13 (LS 3))))))
              (BN
                (BN (BS (BN (BS (LS 5) 3 (BN LN (LS 0))) (BS (LS 1) 4 (BS LN 2 (LS 0)))) 2 (BS LN 1 (BN LN (LS 5))))
                  (BS (BN (BS LN 3 (BN LN (LS 3))) LN) 0 (BS (BN LN (BS LN 6 (LS 4))) 3 (BN (BN LN (LS 0)) (LS 1)))))
                (BN
                  (BN (BN (BS (LS 4) 7 LN) (BN (LS 15) (BS LN 6 (LS 7))))
                    (BS (BS LN 3 (BS LN 2 (LS 5))) 0 (BS (LS 13) 5 (LS 13))))
                  (BN (BS (BS LN 6 (BN LN (LS 5))) 2 LN)
                    (BN (BN (LS 0) (BS LN 2 (LS 0))) (BS (BS LN 16 (LS 2)) 5 (BS LN 3 (LS 8))))))))
            (BN
              (BN
                (BN
                  (BN (BS (BS (LS 2) 3 LN) 5 (BS (LS 1) 0 (BS LN 3 (LS 0))))
                    (BS (BS LN 3 (BS LN 2 (LS 4))) 1 (BS (LS 10) 3 (LS 5))))
                  (BS (BN (BS LN 3 (BN LN (LS 5))) (BN LN (BS LN 3 (LS 0)))) 1
                    (BN (BN LN (BN LN (LS 4))) (BN (BN LN (LS 1)) LN))))
                (BN
                  (BS (BN (BS (LS 6) 3 (BN LN (LS 3))) (BS (LS 1) 3 (LS 5))) 5
                    (BS (BS LN 3 (BN LN (LS 0))) 4 (BS (LS 12) 3 LN)))
                  (BN (BN (BS LN 3 (LS 11)) LN) (BS (BN (LS 2) (BS LN 2 (LS 3))) 2 (BS LN 5 (BS LN 3 (LS 9)))))))
              (BN
                (BN
                  (BS (BS (BS (LS 7) 3 (BS LN 9 (LS 0))) 13 (BS (LS 1) 2 (LS 12))) 3
                    (BS (BS LN 6 (BS LN 5 (LS 4))) 2 (BN LN (LS 5))))
                  (BN (BS (BN LN (BS LN 2 (LS 5))) 3 (BN LN (LS 16))) (BS (BN LN (BS LN 6 (LS 4))) 3 (LS 5))))
                (BN
                  (BN (BN (BS LN 3 (BS LN 1 (LS 5))) (BN LN (BN LN (LS 7))))
                    (BN (BS LN 3 (BS LN 6 (LS 4))) (BS (BN LN (LS 0)) 3 (LS 5))))
                  (BN (BN (BN LN (BS LN 5 (LS 4))) (BN LN (LS 5)))
                    (BN (BN LN (BS LN 6 (LS 0))) (BS (BS LN 17 (LS 2)) 6 (BS LN 1 (LS 10)))))))))
          (BN
            (BN
              (BN (BN LN (BN LN (BS (BN (LS 11) LN) 9 LN)))
                (BN (BN LN (BN (BN (LS 15) LN) LN)) (BN (BN LN (LS 12)) LN)))
              (BN (BN (BN LN (BN (BN (LS 17) LN) LN)) (BN LN (BN (BN (LS 9) LN) LN)))
                (BN (BN LN (BN (BN (LS 13) LN) LN)) (BN (BN LN (LS 10)) LN))))
            (BN
              (BN (BN (BN LN (BN (BN (LS 18) LN) LN)) (BN LN (BN (BN (LS 10) LN) LN)))
                (BN (BN (BN (BN LN (LS 9)) LN) (BN (BN (LS 14) LN) LN)) (BN (BN LN (LS 11)) LN)))
              (BN (BN (BN LN (BN (BN (LS 16) LN) LN)) (BN (BN LN (LS 13)) (BN LN (BN (BN LN (LS 9)) LN))))
                (BN (BN LN (BS (BN (LS 12) LN) 10 LN)) (BN (BN LN (LS 9)) LN))))))),
    some
      (BS (BS (LS 3) 1 (BS LN 2 (LS 4))) 0
        (BN
          (BN
            (BN
              (BN
                (BN
                  (BN (BN (BN (LS 0) LN) (BN (BS LN 3 (LS 2)) (LS 0)))
                    (BS (BS (BN LN (LS 5)) 2 (LS 0)) 2 (BN (LS 4) LN)))
                  (BN (BS (BS (BS LN 17 (LS 3)) 10 (BS LN 0 (LS 5))) 0 (BS (BS LN 3 (LS 12)) 3 (BN LN (LS 1))))
                    (BN (BN (BS LN 2 (LS 0)) LN) (BN (LS 2) (BN LN (LS 11))))))
                (BN
                  (BS (BS (BN LN (BS LN 0 (LS 11))) 3 (BS (BN LN (LS 0)) 1 (BN LN (LS 2)))) 5
                    (BS (BN (BS LN 0 (LS 4)) LN) 0 (BN (LS 2) (BN LN (LS 10)))))
                  (BN (BN (BS (BN LN (LS 5)) 2 (LS 0)) (BS (BN LN (LS 12)) 1 (BS LN 6 (LS 1))))
                    (BS (BN (BS LN 2 (LS 4)) (LS 2)) 0 (BS (LS 2) 4 (BN (LS 1) (LS 13)))))))
              (BN
                (BN
                  (BS (BS (BS (BN LN (LS 2)) 2 (BS LN 1 (LS 10))) 4 (BN (BS LN 7 (LS 0)) LN)) 6
                    (BN (BN (BN LN (LS 4)) (LS 0)) (LS 4)))
                  (BN (BN (BS (BS LN 19 (LS 1)) 2 (BS LN 0 (LS 3))) (BS (BS LN 3 (LS 2)) 1 (BS LN 5 (LS 1))))
                    (BS (BN (BN LN (LS 4)) (LS 0)) 4 (BN (LS 2) (BN (LS 0) LN)))))
                (BN
                  (BN (BS (BN (BS LN 16 (LS 2)) (BS LN 0 (LS 7))) 1 (BS (BS LN 3 (LS 0)) 2 LN))
                    (BS (BN (BN LN (LS 4)) (LS 0)) 2 LN))
                  (BN (BS (BN (BN LN (LS 5)) (LS 0)) 0 (BS (LS 0) 0 (LS 1)))
                    (BS (BN (BS LN 3 (LS 4)) (LS 0)) 2 (BN (LS 10) LN))))))
            (BN
              (BN
                (BN
                  (BS (BS (BS (BN LN (LS 2)) 0 (BN LN (LS 9))) 5 (BN (BN LN (LS 2)) (LS 4))) 1
                    (BN (BN LN (LS 2)) (BN (LS 0) LN)))
                  (BN (BN (BS (LS 18) 2 (BS LN 0 (LS 4))) (BS (LS 0) 1 (BN LN (LS 1))))
                    (BS (BN (BS LN 3 (LS 5)) (LS 0)) 3 (BN (LS 2) (BN LN (LS 12))))))
                (BN
                  (BN (BS (BN (BN LN (LS 2)) (BS LN 0 (LS 1))) 4 (BN (BS LN 3 (LS 0)) (BN LN (LS 0))))
                    (BN (BN (LS 13) (LS 0)) (LS 2)))
                  (BN (BS (BS (BN LN (LS 3)) 2 (LS 0)) 3 (BS (BS LN 2 (LS 0)) 4 (BS LN 8 (LS 15))))
                    (BS (BN (BN LN (LS 4)) (LS 2)) 0 (BS LN 4 (BS (LS 0) 0 LN))))))
              (BN
                (BN
                  (BS (BS (BS (BN LN (LS 0)) 0 (BN LN (LS 6))) 4 (BS (BS LN 7 (LS 0)) 3 (BN LN (LS 0)))) 8
                    (BS (BN (LS 2) (LS 0)) 4 (BS (LS 10) 0 LN)))
                  (BN (BN (BS (BS LN 9 (LS 5)) 4 (BS LN 0 (LS 8))) (BS (BS LN 17 (LS 2)) 2 (LS 0)))
                    (BS (BN (LS 2) LN) 3 (BN (LS 2) (BN (LS 1) LN)))))
                (BN
                  (BN (BS (BS LN 2 (BS LN 1 (LS 2))) 2 (BN (LS 7) (BN LN (LS 1))))
                    (BN (BN (BS LN 3 (LS 0)) (LS 2)) (BN (LS 10) LN)))
                  (BN (BN (BS (LS 1) 10 (LS 7)) (BN LN (LS 3)))
                    (BN (BN (BS LN 7 (LS 2)) (LS 0)) (BS (LS 2) 3 (BN LN (LS 14)))))))))
          (BN
            (BN
              (BN
                (BN (BN (BN LN (BN LN (BN LN (LS 10)))) (BN LN (LS 9)))
                  (BN LN (BN (BN LN (BN LN (LS 18))) (BN LN (LS 12)))))
                (BN LN (BN LN (BN (BN LN (BN LN (LS 14))) LN))))
              (BN (BN LN (BN (LS 10) (BN (BN LN (BN LN (LS 16))) (BN LN (LS 10)))))
                (BN (BN LN (BN LN (BN LN (LS 14)))) (BN LN (BN (BN LN (BN LN (LS 12))) (BN LN (BN (LS 9) LN)))))))
            (BN
              (BN (BN (BN (BN LN (BN LN (BN LN (LS 9)))) LN) (BN (LS 11) (BN (BN LN (BN LN (LS 17))) (BN LN (LS 11)))))
                (BN LN (BN (BN (BN (LS 9) LN) LN) (BN (BN LN (BN LN (LS 13))) LN))))
              (BN (BN LN (BN (LS 9) (BN (BN LN (BN LN (LS 15))) (BN LN (LS 9)))))
                (BN (BN LN (BN (BN LN (BN LN (LS 19))) (BN LN (LS 13))))
                  (BN (BN LN (LS 10)) (BN (BN LN (BN LN (LS 11))) LN)))))))),
    some
      (BS (BS (BS LN 3 (LS 5)) 1 (BS LN 2 (LS 4))) 0
        (BN
          (BN
            (BN
              (BN
                (BN
                  (BN (BS (BS (LS 8) 2 LN) 0 (BS (LS 0) 1 (BN (LS 0) (LS 5))))
                    (BN (BN (LS 1) (BS LN 5 (LS 9))) (BN (BS LN 9 (LS 1)) (BN LN (LS 10)))))
                  (BN (BN (BS (BN LN (LS 6)) 0 (BN (LS 3) (LS 16))) (BS (BN LN (LS 2)) 6 (BN LN (LS 4))))
                    (BN (BN (LS 0) (BS (LS 2) 14 (LS 6))) (BS LN 6 (BN LN (LS 16))))))
                (BN
                  (BN (BN (BS (BS LN 8 (LS 3)) 3 (BN LN (LS 15))) (BN (LS 0) (BN (LS 0) (LS 4))))
                    (BS (BN (LS 1) (BS (LS 4) 7 (LS 1))) 4 (BS (LS 5) 5 LN)))
                  (BN (BS (BS (BS LN 0 (LS 4)) 4 (BS (LS 3) 5 (LS 19))) 7 (BN (BN LN (LS 1)) (BN (LS 8) (LS 4))))
                    (BS (BS (LS 0) 4 (BN (LS 4) (LS 5))) 2 (BS (BN (LS 1) (LS 12)) 5 (BN LN (LS 8)))))))
              (BN
                (BN
                  (BN (BN (BS (BN LN (LS 9)) 4 (BN (LS 2) LN)) (BS (LS 1) 0 (BN (LS 0) LN)))
                    (BS (BN (LS 1) (BS (LS 4) 5 LN)) 4 (BN (LS 2) (BN LN (LS 6)))))
                  (BN (BN (BN (BS LN 1 (LS 8)) (BS (LS 1) 5 (LS 4))) (BS LN 5 (BN LN (LS 5))))
                    (BS (BN LN (BN (LS 4) (LS 13))) 1 (BS (BN (LS 0) LN) 5 LN))))
                (BN
                  (BN (BS (BS (BN LN (LS 1)) 3 (BS (LS 2) 5 LN)) 4 (BN (LS 0) (BN (LS 0) LN)))
                    (BS (BS (LS 1) 4 (BS (LS 4) 5 LN)) 6 (BS (LS 7) 4 (BN LN (LS 6)))))
                  (BN (BN (BN (LS 1) (BN (LS 3) LN)) (BN (BN LN (LS 1)) (BN (LS 0) (LS 8))))
                    (BS (BS LN 3 (BN (LS 4) (LS 4))) 9 (BS LN 1 (BS LN 3 (LS 8))))))))
            (BN
              (BN
                (BN
                  (BN (BN (BN (LS 5) (BN (LS 2) LN)) (BS LN 2 (BN (LS 0) (LS 5))))
                    (BN (BN (LS 1) (BS (LS 3) 14 LN)) (BN (BS LN 3 (LS 17)) LN)))
                  (BN (BS (BN (BS LN 1 (LS 10)) LN) 5 (BN (BN LN (LS 0)) (BN (LS 12) LN)))
                    (BN (BS (LS 0) 3 (BS (LS 3) 5 (LS 4))) (BS (BN LN (LS 11)) 5 (BN LN (LS 8))))))
                (BN
                  (BN (BN (BS (BN LN (LS 5)) 2 (BN (LS 2) LN)) (BN (LS 0) (BN (LS 0) (LS 5))))
                    (BS (BN (LS 8) (LS 5)) 6 (BN (LS 0) (BN LN (LS 7)))))
                  (BN (BS (BS (BS LN 1 (LS 13)) 6 (BN (LS 0) (LS 20))) 6 (BN (BN LN (LS 1)) (BN (LS 12) (LS 5))))
                    (BS (BS (LS 1) 4 (BN (LS 4) (LS 5))) 0 (BS (BN (LS 0) (LS 13)) 3 (BS LN 3 (LS 14)))))))
              (BN
                (BN
                  (BN (BN (BS (BS LN 14 (LS 7)) 3 (BN (LS 0) (LS 14))) (BN (LS 1) (BN (LS 0) (LS 4))))
                    (BS (BN (LS 1) (LS 5)) 7 (BS (LS 6) 5 (BN LN (LS 8)))))
                  (BN (BN (BN (BS LN 1 (LS 2)) (BS (LS 3) 6 (LS 18))) (BN (BN LN (LS 1)) (BN (LS 8) (LS 5))))
                    (BS (BS (LS 0) 5 LN) 3 (BS (BN (LS 1) LN) 4 LN))))
                (BN
                  (BN (BS (BS (BS LN 0 (LS 11)) 1 LN) 6 (BS (BS LN 4 (LS 0)) 4 (BN (LS 0) (LS 4))))
                    (BS (BS (LS 0) 4 (BN (LS 2) LN)) 5 (BN (BN LN (LS 10)) LN)))
                  (BN (BS (BS (LS 1) 5 LN) 5 (BN LN (BN LN (LS 4))))
                    (BN (BS (LS 0) 4 (BN (LS 0) LN)) (BS LN 2 (BN LN (LS 8)))))))))
          (BN
            (BN
              (BN (BN (BN (BN (BN LN (LS 13)) (BN (BN LN (LS 14)) LN)) LN) LN)
                (BN (BN (BS (BN LN (LS 9)) 9 (BS (BN LN (LS 10)) 10 LN)) LN) (BN LN (BN (BN (BN LN (LS 18)) LN) LN))))
              (BN
                (BN (BN (BS (BN LN (LS 11)) 11 (BN (BN LN (LS 12)) LN)) (BN (BN LN (BN LN (LS 9))) LN))
                  (BN (BN (LS 9) LN) (BN (BN (BN LN (LS 20)) LN) LN)))
                (BN LN (BN LN (BN (BN (BN LN (LS 16)) LN) (BN (BS (LS 9) 15 LN) LN))))))
            (BN
              (BN (BN (BN (BS (BN LN (LS 12)) 12 (BN (BN LN (LS 13)) LN)) LN) (BN (BN (LS 10) LN) LN))
                (BN (BN (BN LN (BS (BN LN (LS 9)) 9 LN)) LN) (BN LN (BN (BN (BN LN (LS 17)) LN) LN))))
              (BN
                (BN (BN (BS (BN LN (LS 10)) 10 (BS (BN LN (LS 11)) 11 LN)) LN) (BN LN (BN (BN (BN LN (LS 19)) LN) LN)))
                (BN LN (BN LN (BN (BN (BN LN (LS 15)) LN) (BN (LS 14) LN))))))))),
    some
      (BS (BS (BS LN 3 (LS 5)) 1 (BS (LS 6) 2 (LS 4))) 0
        (BN
          (BN
            (BN
              (BN
                (BN
                  (BN (BS (BN (BN LN (LS 13)) (BN (LS 7) (LS 7))) 2 (BN (BN (LS 0) LN) (LS 4)))
                    (BS (BS (BS (LS 4) 7 (LS 21)) 6 (BS LN 3 (LS 6))) 2 (BS (BN LN (LS 6)) 5 (BN (LS 1) LN))))
                  (BN
                    (BS (BN (BN (LS 1) (LS 18)) (BS (LS 8) 3 (LS 0))) 2 (BS (BN (LS 14) (LS 2)) 6 (BS (LS 2) 3 (LS 6))))
                    (BS (BS (BS (LS 4) 2 LN) 0 (BN LN (LS 7))) 9 (BN LN (BN (LS 10) (BS LN 1 (LS 1)))))))
                (BN
                  (BN (BN (BN (BN (LS 3) (LS 15)) (BN (LS 11) (LS 12))) (BN (BN (LS 0) (LS 2)) (BN LN (LS 6))))
                    (BS (BS (BN (LS 0) LN) 5 (BN LN (LS 6))) 1 (BS (BN LN (LS 7)) 2 (BS LN 2 (LS 5)))))
                  (BN (BS (BS (BN (LS 1) LN) 5 (BS LN 4 (LS 6))) 7 (BN (BN LN (LS 6)) (BS (LS 1) 0 LN)))
                    (BN (BN (BN (LS 3) LN) LN) (BN LN (BN (LS 11) LN))))))
              (BN
                (BN
                  (BN (BN (BN (BN (LS 2) LN) (BN (LS 2) (LS 2))) (BN (BN (LS 0) (LS 6)) (BN LN (LS 7))))
                    (BN (BS (BN (LS 4) LN) 5 (BS LN 0 (LS 6))) (BS LN 3 (BS LN 6 (LS 9)))))
                  (BN (BN (BN (BN (LS 1) LN) (BS (LS 1) 2 (LS 1))) (BN (BN (LS 12) LN) (LS 1)))
                    (BN (BN (BS (LS 4) 2 (LS 7)) (BN LN (LS 6))) (BN (BN LN (LS 7)) LN))))
                (BN
                  (BN (BS (BN (BN (LS 1) (LS 16)) (BN (LS 13) LN)) 6 (BN (BN (LS 12) (LS 6)) (BS LN 4 (LS 7))))
                    (BS (BS (BS (LS 4) 12 LN) 1 (BS LN 6 (LS 7))) 0 (BS (BN LN (LS 8)) 0 (BN LN (BS LN 4 (LS 0))))))
                  (BN (BS (BS (BN (LS 4) LN) 4 (BS LN 3 (LS 6))) 8 (BS (BN LN (LS 6)) 6 (BN (LS 1) LN)))
                    (BN (BS (BS (LS 0) 2 (LS 6)) 6 (BN LN (LS 7))) (BS (BN LN (LS 7)) 6 (BN LN (BN LN (LS 2)))))))))
            (BN
              (BN
                (BN
                  (BN (BN (BN (BN (LS 2) LN) (BN (LS 5) (LS 7))) (BS (BN (LS 0) (LS 6)) 2 (BS LN 4 (LS 7))))
                    (BN (BS (BS LN 2 (LS 9)) 5 (BS LN 1 (LS 6))) (BS (BN LN (LS 16)) 6 (BS (LS 17) 6 LN))))
                  (BN (BN (BN (BN (LS 3) LN) (BN (LS 6) LN)) (BS (BN (LS 14) (LS 2)) 6 (BS (LS 0) 4 (LS 3))))
                    (BN (BN (BS (LS 4) 7 (LS 6)) (BS LN 2 (LS 6))) (BN (BN LN (LS 13)) (BN LN (BS LN 10 (LS 0)))))))
                (BN
                  (BN (BS (BN LN (BN (LS 4) (LS 7))) 7 (BN (BN LN (LS 2)) (BS LN 5 (LS 6))))
                    (BS (BS (BS (LS 1) 2 (LS 1)) 3 (BN LN (LS 7))) 3 (BS LN 4 (BN LN (LS 6)))))
                  (BN (BS (BN LN (BS LN 3 (LS 0))) 6 (BS (BN LN (LS 2)) 7 (BN (LS 1) LN)))
                    (BN (BN (BS (LS 0) 12 (LS 2)) (BN LN (LS 6))) (BS (BN LN (LS 12)) 6 (BN LN (BN LN (LS 2))))))))
              (BN
                (BN
                  (BN (BN (BN (BN LN (LS 14)) (BN (LS 10) LN)) (BN (BN (LS 0) LN) (LS 3)))
                    (BS (BS (BN (LS 0) LN) 4 (BN LN (LS 6))) 5 (BS (BN LN (LS 10)) 1 (BN LN (LS 0)))))
                  (BN (BS (BS (BS LN 2 (LS 19)) 5 (BN (LS 3) (LS 1))) 6 (BS (BN (LS 0) (LS 6)) 5 (BS (LS 1) 2 LN)))
                    (BN (BN (BS (LS 3) 2 (LS 14)) (BN LN (LS 6))) LN)))
                (BN
                  (BN (BN (BN (BN (LS 1) (LS 1)) (BS (LS 12) 3 LN)) (BN LN (BS (LS 0) 4 (LS 6))))
                    (BS (BS (LS 2) 2 (BS LN 6 (LS 8))) 4 (BN (BN LN (LS 8)) (BN LN (BS LN 2 (LS 1))))))
                  (BN (BS (BN (BS LN 2 (LS 20)) (BS LN 2 (LS 6))) 8 (BS (BN LN (LS 7)) 6 LN))
                    (BN (BS (BN (LS 0) (LS 2)) 6 (BN LN (LS 6)))
                      (BN (BN (LS 9) (LS 7)) (BN (LS 12) (BN LN (LS 0))))))))))
          (BN
            (BN
              (BN (BN (BN (BN LN (BN LN (BN (LS 14) LN))) LN) (BN (BN (BN (LS 10) LN) LN) (BN LN (LS 12))))
                (BN (BN (BN (BN (LS 14) LN) (BN LN (BN (LS 10) LN))) (BN (BN LN (LS 9)) LN))
                  (BN LN (BN (BS LN 9 (BN (LS 18) LN)) LN))))
              (BN
                (BN (BN (BN (BN (LS 16) LN) (BN LN (BN (LS 12) LN))) LN)
                  (BN LN (BN (BS LN 11 (BN (LS 20) LN)) (BS LN 10 (BN LN (BN LN (LS 9)))))))
                (BN (BN (BN (BN (LS 12) LN) LN) LN) (BN (BN LN (BN LN (LS 10))) (BN (BN LN (BN (LS 16) LN)) LN)))))
            (BN
              (BN
                (BN (BN (BN LN (BN LN (BN (LS 13) LN))) LN)
                  (BN (BN (BN (LS 9) LN) LN) (BN (BS LN 12 (BN (LS 21) LN)) (LS 11))))
                (BN (BN (BN (BN (LS 13) LN) (BN LN (BN (LS 9) LN))) LN)
                  (BN (BN LN (BN LN (LS 11))) (BN (BN LN (BN (LS 17) LN)) LN))))
              (BN
                (BN (BN (BN (BN (LS 15) LN) (BN LN (BN (LS 11) LN))) (BN (BN (BN LN (LS 9)) (LS 10)) LN))
                  (BN LN (BN (BS LN 10 (BN (LS 19) LN)) (LS 9))))
                (BN (BN (BN (BN (LS 11) LN) LN) (BN LN (LS 13)))
                  (BN (BN LN (BN LN (LS 9))) (BN (BN LN (BN (LS 15) LN)) LN)))))))),
    some
      (BS (BS (BS (LS 7) 3 (LS 5)) 1 (BS (LS 6) 2 (LS 4))) 0
        (BN
          (BN
            (BN
              (BN
                (BN
                  (BN
                    (BN (BS (BN (LS 6) (LS 6)) 6 (BS LN 2 (BN LN (LS 1))))
                      (BS (BN LN (LS 6)) 7 (BN (LS 5) (BN LN (LS 15)))))
                    (BS (BN (BN LN (LS 7)) (BN (LS 1) (BS LN 7 (LS 4)))) 3 (BN (BN LN (LS 3)) LN)))
                  (BN (BS (BS (BN LN (LS 0)) 5 (BN LN (BN LN (LS 4)))) 8 (BS (BN (LS 1) LN) 7 (BS (LS 5) 7 LN)))
                    (BN (BS LN 7 (BS (LS 6) 1 (BS LN 6 (LS 0))))
                      (BN (BS LN 3 (BN LN (LS 0))) (BN (LS 6) (BN LN (LS 5)))))))
                (BN
                  (BN (BS (BN LN (BN (LS 1) (BN LN (LS 4)))) 5 (BS (BS LN 2 (LS 6)) 8 (BN (LS 5) LN)))
                    (BN (BN (BN LN (LS 7)) (BN (LS 8) (BS LN 7 (LS 0))))
                      (BN (BN LN (BS LN 13 (LS 2))) (BN (LS 22) LN))))
                  (BN
                    (BS (BS (BN LN (LS 0)) 2 (BN (LS 9) (BN LN (LS 4)))) 1
                      (BS (BS LN 8 (BN LN (LS 0))) 2 (BN (LS 12) LN)))
                    (BN (BN (LS 3) (BS (LS 6) 3 (LS 17)))
                      (BN (BS (LS 14) 1 (BN LN (LS 1))) (BN (LS 6) (BN LN (LS 7))))))))
              (BN
                (BN
                  (BN (BN (BN (BN (LS 4) LN) LN) (BS (BS (LS 2) 3 (LS 7)) 6 (BN LN (BN LN (LS 0)))))
                    (BS (BN (BN LN (LS 7)) (BS LN 5 (BN LN (LS 3)))) 0 (BN (BN LN (LS 10)) (BN (LS 8) LN))))
                  (BN (BN (BS (BN LN (LS 0)) 3 (BN (LS 22) (BS LN 6 (LS 0)))) (BS (BN (LS 1) LN) 5 (BN (LS 9) LN)))
                    (BN (BN (BN LN (LS 7)) (BS (LS 5) 4 (BS LN 6 (LS 0))))
                      (BN (BS (LS 12) 4 (BN LN (LS 3))) (BN (LS 6) (BN LN (LS 10)))))))
                (BN
                  (BN
                    (BS (BS (BN LN (LS 1)) 1 (BS (LS 19) 6 (BN LN (LS 4)))) 5 (BS (BS (LS 1) 1 LN) 7 (BS (LS 6) 8 LN)))
                    (BN (BS (BN LN (LS 6)) 8 (BN (LS 9) (BS LN 7 (LS 0))))
                      (BS (BS LN 1 (LS 6)) 5 (BN LN (BN LN (LS 9))))))
                  (BN
                    (BS (BS (BN LN (LS 0)) 0 (BN LN (BS LN 7 (LS 4)))) 2
                      (BS (BS LN 7 (BS LN 9 (LS 1))) 0 (BN (LS 8) LN)))
                    (BN (BN (BN LN (LS 7)) (LS 2)) (BS (BS LN 1 (BN LN (LS 1))) 6 (BN LN (BN LN (LS 3)))))))))
            (BN
              (BN
                (BN
                  (BN (BS (BS (BN (LS 14) LN) 1 (LS 0)) 7 (BN (BS (LS 0) 4 (LS 6)) (BN (LS 6) (BN LN (LS 11)))))
                    (BS (BN (BN LN (LS 7)) (BN LN (BN LN (LS 3)))) 4 (BN (BN LN (LS 0)) (BN (LS 7) LN))))
                  (BN (BS (BS (BN LN (LS 0)) 1 (BS (LS 21) 7 (BN LN (LS 0)))) 7 (BS LN 3 (BN (LS 6) LN)))
                    (BN (BN (BN LN (LS 6)) (BS (LS 6) 1 (BS LN 7 (LS 0)))) (BS LN 7 (BN (LS 17) (BN LN (LS 1)))))))
                (BN
                  (BN (BS (BS (BN LN (LS 1)) 6 LN) 6 (BS (BS (LS 1) 3 (LS 1)) 7 (LS 5)))
                    (BN (BS (BN LN (LS 6)) 5 (BS (LS 5) 4 (BS LN 17 (LS 0))))
                      (BN (BS LN 4 (BS LN 4 (LS 8))) (BN (LS 6) LN))))
                  (BN (BS (BS (BN LN (LS 0)) 4 LN) 13 (BS (BN LN (BN LN (LS 1))) 4 LN))
                    (BN (BN (BS LN 3 (LS 7)) (BS (LS 6) 6 (BS LN 7 (LS 11))))
                      (BN (BS (LS 15) 3 (BN LN (LS 1))) (BN (LS 6) (BN LN (LS 13))))))))
              (BN
                (BN
                  (BN
                    (BN (BS (BN (LS 8) (LS 0)) 5 (BN (LS 17) (BN LN (LS 1)))) (BN (BS (LS 0) 3 (LS 6)) (BN (LS 5) LN)))
                    (BN (BN (BN LN (LS 8)) (BS LN 1 (BN LN (LS 0)))) (BN (BN (LS 10) (BS LN 2 (LS 2))) LN)))
                  (BN (BN (BS (BN LN (LS 0)) 7 (BN LN (BN LN (LS 1)))) (BS (BS (LS 18) 5 LN) 1 (BN (LS 5) LN)))
                    (BN (BN (BN LN (LS 6)) (BS LN 1 (BN LN (LS 0))))
                      (BN (BS (LS 13) 1 LN) (BN (LS 6) (BN LN (LS 12)))))))
                (BN
                  (BN (BS (BS (BN LN (LS 1)) 1 (BS (LS 20) 8 LN)) 8 (BS (BS (LS 1) 0 LN) 6 (BN (LS 6) LN)))
                    (BN (BN (BN LN (LS 6)) (BS LN 5 (BS LN 7 (LS 0))))
                      (BS (BN (LS 11) (BN LN (LS 0))) 8 (BN LN (BN LN (LS 2))))))
                  (BN (BS (BN (BN LN (LS 0)) (BN LN (BS LN 6 (LS 4)))) 14 (BN (BN LN (BS LN 5 (LS 0))) (BN (LS 6) LN)))
                    (BN (BS (LS 2) 7 (BS (LS 5) 0 (BN LN (LS 15))))
                      (BS (BS (LS 16) 5 (BN LN (LS 3))) 8 (BN (LS 17) (BN LN (LS 11))))))))))
          (BN
            (BN
              (BN
                (BN (BN (BN (BN LN (BN LN (LS 17))) (BN LN (LS 14))) (BN (LS 12) (BS (BN LN (BN LN (LS 9))) 13 LN)))
                  (BN (BN (BN LN (BN LN (LS 9))) (BN (LS 10) LN)) (BN (BN (BN (LS 16) LN) LN) LN)))
                (BN (BN (BN (BN LN (BS LN 9 (LS 13))) LN) (BN (BN (BN (LS 20) LN) LN) (LS 9)))
                  (BN LN (BN (BN (BN (LS 12) LN) LN) LN))))
              (BN
                (BN (BN (BN (BN LN (BS LN 11 (LS 15))) (BN LN (LS 10))) (BN (BS (BN (LS 22) LN) 10 LN) (LS 11)))
                  (BN LN (BN (BN (BN (LS 14) LN) LN) LN)))
                (BN (BN (BN (BN LN (BN LN (LS 11))) LN) (BN (BN (BN (LS 18) LN) LN) LN))
                  (BN (BN (BN LN (BN (LS 9) LN)) LN) (BN (BN (BN (LS 10) LN) LN) LN)))))
            (BN
              (BN
                (BN (BN (BN (BN LN (BN LN (LS 16))) (BN LN (LS 11))) (BN (LS 11) (LS 12)))
                  (BN (BN LN (BN (LS 9) LN)) (BN (BN (BN (LS 15) LN) LN) LN)))
                (BN (BN (BN (BN LN (BN LN (LS 12))) LN) (BN (BN (BN (LS 19) LN) LN) LN))
                  (BN LN (BN (BN (BN (LS 11) LN) LN) LN))))
              (BN
                (BN (BN (BN (BN LN (BS LN 10 (LS 14))) (BN LN (LS 9))) (BN (BS (BN (LS 21) LN) 9 LN) (LS 10)))
                  (BN LN (BN (BN (BN (LS 13) LN) LN) LN)))
                (BN (BN (BN (BN LN (BN LN (LS 10))) LN) (BN (BN (BN (LS 17) LN) LN) LN))
                  (BN (BN (LS 14) (LS 14)) (BN (BN (BN (LS 9) LN) LN) LN)))))))),
    some
      (BS (BS (BS (LS 7) 3 (LS 5)) 1 (BS (LS 6) 2 (BS LN 4 (LS 8)))) 0
        (BN
          (BN
            (BN
              (BN
                (BN
                  (BN
                    (BS (BS (BS (LS 21) 2 (BN LN (LS 4))) 2 (BN (LS 3) LN)) 7
                      (BS (BN (LS 4) LN) 3 (BS (BN LN (LS 1)) 2 (BN LN (LS 1)))))
                    (BN (BN (BN (LS 4) (BS LN 12 (LS 12))) LN)
                      (BS (BN (LS 4) (BN LN (LS 2))) 7 (BN (BN LN (LS 1)) LN))))
                  (BN
                    (BS (BN (BN LN (BN LN (LS 0))) (BN (LS 7) LN)) 11
                      (BN (BS (LS 7) 8 LN) (BN (LS 11) (BN LN (LS 11)))))
                    (BN (BN (BS (LS 4) 1 (LS 8)) (BN (LS 6) (BN LN (LS 2)))) (BS LN 7 (BS (BN LN (LS 4)) 7 (LS 3))))))
                (BN
                  (BN (BN (BN (BN LN (BN LN (LS 3))) (BN (LS 3) LN)) (BS LN 2 (BN LN (LS 2))))
                    (BN (BN (BN (LS 4) (BS LN 8 (LS 12))) (LS 6))
                      (BN (BN (LS 4) (BN LN (LS 1))) (BS (BN LN (LS 1)) 1 LN))))
                  (BN
                    (BS (BN (BN (LS 0) (BN LN (LS 0))) (BN (LS 7) LN)) 10
                      (BN (BN (LS 4) (BN LN (LS 3))) (BS (BS LN 0 (LS 3)) 8 (LS 7))))
                    (BN (BS (LS 3) 7 (BS (LS 6) 5 (BS LN 3 (LS 1))))
                      (BN (BN (LS 1) LN) (BS (BN LN (LS 0)) 1 (LS 1)))))))
              (BN
                (BN
                  (BN (BS (BS (BN (LS 23) (BN LN (LS 4))) 0 (BN (LS 3) LN)) 8 (BS (BN (LS 0) LN) 1 (BS LN 0 (LS 3))))
                    (BN (BN (BS LN 5 (BS LN 8 (LS 16))) (BN (LS 7) LN))
                      (BS (BN (LS 4) (BN LN (LS 13))) 8 (BN (BN LN (LS 1)) (BN LN (LS 15))))))
                  (BN
                    (BS (BS (BN LN (BS LN 7 (LS 0))) 4 (BN (LS 7) LN)) 1
                      (BN (BN LN (BN LN (LS 10))) (BS (BS LN 2 (LS 2)) 7 LN)))
                    (BN (BN (BS (LS 0) 4 LN) (BS (LS 7) 1 LN)) (BS (BN (LS 3) LN) 8 (BS (BN LN (LS 4)) 1 (LS 4))))))
                (BN
                  (BN
                    (BS (BN (BS LN 7 (BN LN (LS 3))) (BN (LS 3) LN)) 6
                      (BS (BS (LS 4) 7 LN) 0 (BN (BS LN 10 (LS 2)) (BS LN 1 (LS 10)))))
                    (BN (BS (BN (LS 0) LN) 8 (BN (LS 7) LN))
                      (BN (BN (LS 12) (BN LN (LS 14))) (BS (BN LN (LS 4)) 6 (BS LN 1 (LS 1))))))
                  (BN
                    (BN (BN (BN LN (BN LN (LS 0))) (BN (LS 6) LN))
                      (BN (BN LN (BN LN (LS 5))) (BN (BS LN 3 (LS 1)) (BS LN 8 (LS 13)))))
                    (BN (BS (BS (LS 4) 2 LN) 9 (BS (BN LN (LS 0)) 3 (BN LN (LS 1))))
                      (BS (BN (LS 1) LN) 4 (BS (BN LN (LS 4)) 5 (BS LN 1 (LS 20)))))))))
            (BN
              (BN
                (BN
                  (BN
                    (BS (BS (BS (LS 22) 0 (BN LN (LS 4))) 4 (BN (LS 3) LN)) 7
                      (BS (BN (LS 15) LN) 5 (BS (BN LN (LS 0)) 4 (BS LN 4 (LS 17)))))
                    (BN (BN (BN (LS 0) (LS 8)) (BN (LS 6) LN))
                      (BN (BN (LS 4) (BN LN (LS 12))) (BN (BN LN (LS 3)) (BN LN (LS 14))))))
                  (BN
                    (BS (BN (BS LN 8 (BS LN 4 (LS 0))) (BN (LS 7) LN)) 2
                      (BN (BN (LS 7) (BN LN (LS 9))) (BS (BS LN 12 (LS 2)) 0 LN)))
                    (BN (BS (LS 1) 7 (BS (LS 6) 6 (BN LN (LS 0)))) (BN LN (BS LN 1 (BN LN (LS 18)))))))
                (BN
                  (BN
                    (BS (BN (BN LN (BS LN 4 (LS 3))) (BN (LS 3) LN)) 9
                      (BS (BS (LS 8) 0 LN) 4 (BN (BN LN (LS 2)) (LS 3))))
                    (BN (BN (BS LN 4 (BS LN 4 (LS 0))) (BS (LS 7) 1 LN))
                      (BN (BN LN (BN LN (LS 6))) (BN LN (BS LN 4 (LS 16))))))
                  (BN
                    (BN (BS (BN (LS 15) (BN LN (LS 0))) 8 (BN (LS 6) LN))
                      (BN (BN LN (BN LN (LS 11))) (BN (LS 1) (BN LN (LS 12)))))
                    (BN (BS (BS (LS 4) 6 LN) 7 (BS (LS 4) 1 (BS LN 3 (LS 1))))
                      (BS (BN (LS 1) LN) 0 (BS (BN LN (LS 1)) 3 (BS LN 3 (LS 19))))))))
              (BN
                (BN
                  (BN (BN (BN (BN (LS 9) (BN LN (LS 3))) (BN (LS 3) LN)) (BS (BN (LS 20) LN) 6 (BN LN (LS 3))))
                    (BN (BN (BS (LS 4) 1 (BS LN 4 (LS 16))) (BN (LS 6) LN)) (BN (BN (LS 4) (BN LN (LS 4))) (LS 7))))
                  (BN
                    (BS (BS (BN (LS 8) (BS LN 4 (LS 0))) 7 (BN (LS 8) LN)) 5
                      (BN (BN (LS 12) (BN LN (LS 7))) (BN (LS 5) (LS 0))))
                    (BN (BS (BS (LS 0) 1 LN) 8 (BS (LS 6) 1 (BN LN (LS 1)))) (BN LN (BS (BN LN (LS 0)) 6 (LS 1))))))
                (BN
                  (BN (BS (BN (BS (LS 1) 7 (BN LN (LS 3))) (BN (LS 7) LN)) 3 (BN LN (BN (BS LN 6 (LS 0)) (LS 0))))
                    (BN (BS (BS (LS 0) 5 (LS 12)) 8 (BS LN 5 (BN LN (LS 0)))) (BS (BN (LS 4) (BN LN (LS 15))) 4 LN)))
                  (BN
                    (BN (BN (BN (LS 4) (LS 8)) (BN (LS 6) LN))
                      (BS (BN (LS 12) (BN LN (LS 8))) 0 (BN (BS LN 9 (LS 1)) LN)))
                    (BN (BS (BS (LS 0) 0 LN) 7 (BS (BN LN (LS 1)) 7 (LS 2)))
                      (BS (BN (LS 3) LN) 0 (BS LN 8 (LS 5)))))))))
          (BN
            (BN
              (BN
                (BN (BN (BN (BN (BN LN (LS 12)) LN) (BN (LS 12) LN)) (BN (BN LN (BN LN (BN LN (LS 14)))) LN))
                  (BN (BN (BS LN 10 (BN LN (BN LN (LS 22)))) (BS LN 14 (BN LN (LS 9)))) LN))
                (BN (BN (BN (BS (LS 10) 13 LN) (BN LN (LS 12))) (BN (BN LN (BN LN (BN LN (LS 10)))) LN))
                  (BN (BN (BN LN (BN LN (BN LN (LS 18)))) (LS 10)) (BN LN (BN LN (BN (LS 16) LN))))))
              (BN
                (BN
                  (BN (BN (BN (BS LN 11 (LS 9)) LN) (BN (LS 9) (BN (BN LN (LS 9)) LN)))
                    (BN (BN LN (BN LN (BN LN (LS 12)))) LN))
                  (BN (BN (BN LN (BN LN (BN LN (LS 20)))) (LS 12)) (BN LN (BN LN (BN (LS 18) LN)))))
                (BN (BN (BN (LS 9) (BN LN (LS 11))) LN)
                  (BN (BN (BN LN (BN LN (BN LN (LS 16)))) LN) (BN LN (BN LN (BN (LS 14) LN)))))))
            (BN
              (BN
                (BN (BN (BN (BN (BN LN (LS 11)) LN) (BN (LS 11) LN)) (BN (BN LN (BN LN (BN LN (LS 13)))) LN))
                  (BN (BN (BN LN (BN LN (BN LN (LS 21)))) (BS LN 13 (BN LN (LS 10)))) LN))
                (BN (BN (BN (BS (BN (LS 9) LN) 12 LN) (BN LN (LS 9))) (BN (BN LN (BN LN (BN LN (LS 9)))) LN))
                  (BN (BN (BN LN (BN LN (BN LN (LS 17)))) (LS 9)) (BN LN (BN LN (BN (LS 15) LN))))))
              (BN
                (BN (BN (BN (BS (BS LN 9 (LS 10)) 14 LN) (BN (LS 10) (LS 13))) (BN (BN LN (BN LN (BN LN (LS 11)))) LN))
                  (BN (BN (BN LN (BN LN (BN LN (LS 19)))) (LS 11)) (BN LN (BN LN (BN (LS 17) LN)))))
                (BN (BN (BN (BS LN 11 (BN LN (BN LN (LS 23)))) (BS LN 15 (LS 10))) LN)
                  (BN (BN (BN LN (BN LN (BN LN (LS 15)))) LN) (BN LN (BN LN (BN (LS 13) LN)))))))))),
    some
      (BS (BS (BS (LS 7) 3 (BS LN 5 (LS 9))) 1 (BS (LS 6) 2 (BS LN 4 (LS 8)))) 0
        (BN
          (BN
            (BN
              (BN
                (BN
                  (BN
                    (BS (BN (BS (LS 6) 6 LN) (BN (BN LN (LS 13)) (BS LN 1 (LS 0)))) 6
                      (BN (BN (BS LN 5 (LS 3)) (BN LN (LS 12))) (BN (BN LN (LS 11)) (BN LN (LS 5)))))
                    (BN (BS (BN (BS LN 6 (LS 0)) (BN LN (LS 1))) 8 (BS (LS 5) 1 LN))
                      (BS (BN (BN LN (LS 4)) (BS LN 5 (LS 1))) 8 (BS LN 7 (BN LN (LS 1))))))
                  (BN
                    (BN (BN (BS (LS 6) 6 LN) (BS (LS 12) 1 (BS LN 8 (LS 5))))
                      (BS (BN LN (BS LN 1 (LS 15))) 0 (BS (BN LN (LS 6)) 8 (BS LN 1 (LS 5)))))
                    (BN (BS (BN (BN LN (LS 2)) LN) 3 LN) (BS (BN (BN LN (LS 0)) (LS 1)) 0 (BS LN 9 (BS LN 5 (LS 2)))))))
                (BN
                  (BN
                    (BS (BS (BS (LS 6) 7 LN) 5 (BN (BN LN (LS 13)) (BN LN (LS 5)))) 2
                      (BN (BN (BS LN 0 (LS 1)) (LS 3)) (BN (BN LN (LS 13)) (BN LN (LS 12)))))
                    (BN (BS (BS (BN LN (LS 2)) 0 (BN LN (LS 20))) 1 (BS LN 2 (BN LN (LS 5))))
                      (BN (BN (BN LN (LS 3)) (BN LN (LS 23))) (BS LN 1 (BN LN (LS 2))))))
                  (BN
                    (BN (BN (BS LN 4 (BN LN (LS 0))) (BS (LS 5) 7 (BN LN (LS 5))))
                      (BN (BN (BN LN (LS 1)) LN) (BN LN (LS 3))))
                    (BN (BS (BN (LS 9) (BN LN (LS 11))) 2 (BN (BN LN (LS 16)) (BN LN (LS 7))))
                      (BN (BN (BN LN (LS 0)) (LS 4)) (BN LN (BN LN (LS 7))))))))
              (BN
                (BN
                  (BN
                    (BS (BS (BS (LS 8) 5 LN) 7 (BN (BS LN 7 (LS 17)) (LS 2))) 11
                      (BN (BN (LS 6) LN) (BN (BN LN (LS 10)) (LS 5))))
                    (BN (BS (BN (LS 3) LN) 10 (BS LN 5 (BN LN (LS 5))))
                      (BN (BN (BN LN (LS 3)) (BN LN (LS 22))) (BS LN 3 (BN LN (LS 1))))))
                  (BN
                    (BN (BN (BS (LS 7) 1 (BN LN (LS 0))) (BS (LS 5) 6 (BN LN (LS 0))))
                      (BN (BN (BN LN (LS 0)) LN) (BN LN (BS LN 4 (LS 12)))))
                    (BN (BS (BN LN (BN LN (LS 10))) 9 (BN (BN LN (LS 7)) (BN LN (LS 5))))
                      (BS (BN (BN LN (LS 0)) (LS 3)) 7 (BN LN (BN LN (LS 7)))))))
                (BN
                  (BN (BS (BN (BS (LS 6) 6 LN) LN) 10 (BN (BN LN (LS 2)) (BN (BN LN (LS 15)) (BN LN (LS 5)))))
                    (BN (BS (BN (BN LN (LS 0)) LN) 1 (BS LN 0 (BN LN (LS 0))))
                      (BS (BN (BN LN (LS 3)) LN) 0 (BS LN 2 (BS LN 7 (LS 2))))))
                  (BN
                    (BN (BS (BN (BS LN 6 (LS 1)) (BN LN (LS 1))) 1 (BS LN 1 (BN LN (LS 0))))
                      (BN (BN LN (LS 7)) (BS LN 0 (BS LN 2 (LS 2)))))
                    (BN (BS (BN (BS LN 4 (LS 1)) (BS LN 3 (LS 16))) 0 (BS (BN LN (LS 12)) 0 LN))
                      (BS (BN (BN LN (LS 0)) (LS 1)) 9 (BN LN (BN LN (LS 7)))))))))
            (BN
              (BN
                (BN
                  (BN
                    (BS (BS (BN (LS 7) LN) 0 (BN (LS 5) (BS LN 5 (LS 13)))) 4
                      (BN (BN (BS LN 2 (LS 1)) (BS LN 2 (LS 13))) (BS (BN LN (LS 2)) 5 LN)))
                    (BN (BN (BN (LS 6) (BN LN (LS 1))) (BS LN 3 (BN LN (LS 5))))
                      (BS (BN (BN LN (LS 4)) (BN LN (LS 21))) 7 (BS LN 0 (BN LN (LS 1))))))
                  (BN (BN (BN (LS 3) (BN (LS 5) (LS 7))) (BS (BN (BN LN (LS 4)) (BS LN 0 (LS 17))) 7 (BS LN 0 (LS 1))))
                    (BN (BS (BN (BN LN (LS 2)) LN) 5 (BN (BN LN (LS 9)) (BN LN (LS 8))))
                      (BS (BN (BN LN (LS 0)) LN) 7 (BN LN (BN LN (LS 2)))))))
                (BN
                  (BN
                    (BS (BN (LS 6) (BN (BN LN (LS 0)) (BN LN (LS 0)))) 1
                      (BN (BN (BS LN 16 (LS 4)) (BS LN 3 (LS 14))) (BN (BN LN (LS 5)) (BS LN 4 (LS 5)))))
                    (BN (BS (BS (BN LN (LS 2)) 7 LN) 8 (BS LN 4 (BN LN (LS 13))))
                      (BN (BN (BN LN (LS 3)) (BN LN (LS 24))) (BS LN 6 (BS LN 7 (LS 2))))))
                  (BN
                    (BN (BS (BS (BS LN 6 (LS 0)) 0 LN) 1 (BS (LS 5) 1 LN))
                      (BN (BN (BN LN (LS 4)) (BS LN 0 (LS 19))) (BS LN 8 (LS 6))))
                    (BN (BS (BN (BS LN 12 (LS 1)) LN) 4 (BN (BN LN (LS 3)) (BN LN (LS 7))))
                      (BN (BN (BS LN 5 (LS 0)) (LS 1)) (BN LN (BN LN (LS 7))))))))
              (BN
                (BN
                  (BN
                    (BS (BN (BN (LS 6) LN) (BN (BS LN 5 (LS 17)) (BS LN 0 (LS 5)))) 3
                      (BN (BN (LS 11) (LS 4)) (BN (BN LN (LS 8)) (BS LN 1 (LS 5)))))
                    (BN (BS (BN LN (BN LN (LS 1))) 1 (BS LN 8 (BN LN (LS 0))))
                      (BS (BN (BN LN (LS 3)) LN) 5 (BS LN 5 (BN LN (LS 2))))))
                  (BN
                    (BN (BN (BS (LS 7) 2 (BN LN (LS 2))) (BN (LS 8) (BS LN 5 (LS 0))))
                      (BS (BN (BN LN (LS 0)) (BN LN (LS 18))) 5 (BS LN 7 (BS LN 1 (LS 5)))))
                    (BN (BS (BN (BS LN 10 (LS 3)) LN) 6 (BN (BN LN (LS 4)) LN))
                      (BS (BN (BN LN (LS 0)) (BN LN (LS 1))) 5 (BN LN (BN LN (LS 7)))))))
                (BN
                  (BN
                    (BN (BN (BS (LS 7) 5 LN) (BS (LS 5) 7 (BN LN (LS 5))))
                      (BN (BN (BN LN (LS 4)) (LS 3)) (BN (BN LN (LS 1)) (BS LN 5 (LS 5)))))
                    (BN (BS (LS 5) 7 (BN LN (BN LN (LS 12))))
                      (BS (BN (BN LN (LS 0)) (BS LN 4 (LS 9))) 8 (BS LN 4 (BN LN (LS 2))))))
                  (BN
                    (BN (BN (BN (BS LN 7 (LS 1)) (BN LN (LS 1))) (BS (LS 12) 6 (BN LN (LS 0))))
                      (BN (BN (BN LN (LS 4)) LN) (BS LN 0 (LS 0))))
                    (BN (BN (BN (BS LN 1 (LS 1)) (LS 3)) (BS (BN LN (LS 14)) 7 (BN LN (LS 18))))
                      (BS (BN LN (BS LN 3 (LS 8))) 16 (BN LN (BS LN 6 (LS 7))))))))))
          (BN
            (BN
              (BN
                (BN (BN (BN (BN (BN LN (BN LN (LS 17))) LN) (LS 15)) (BN (BN (LS 9) LN) (BN LN (BN LN (LS 12)))))
                  (BN (BN (BN (BN LN (BN LN (LS 9))) LN) LN) (BN (BN LN (LS 13)) (BN (BN (LS 11) LN) LN))))
                (BN (BN (BN (BN (BN LN (BN LN (LS 12))) (BN LN (LS 11))) (LS 11)) (BN LN (BN (BN (LS 16) LN) LN)))
                  (BN LN (BN (BN LN (LS 10)) (BN LN (BS (BN LN (LS 21)) 12 LN))))))
              (BN
                (BN
                  (BN (BN (BN (BN LN (BN LN (LS 14))) LN) (LS 13))
                    (BN (BN (LS 10) LN) (BN (BN (LS 18) LN) (BN LN (LS 9)))))
                  (BN (BN LN (BN (BN LN (LS 11)) LN))
                    (BN (BN LN (LS 9)) (BN (BN (LS 9) LN) (BS (BN LN (LS 23)) 14 LN)))))
                (BN (BN (BN (BN (BN LN (BN LN (LS 11))) (BN LN (LS 10))) (LS 9)) (BN LN (BN (BN (LS 14) LN) LN)))
                  (BN (BN (BN (LS 13) LN) LN) (BN LN (BN LN (BS (BN LN (LS 19)) 11 LN)))))))
            (BN
              (BN
                (BN
                  (BN (BN (BN (BN LN (BN LN (LS 15))) LN) (LS 14))
                    (BN (BN (BS (BN LN (LS 9)) 11 LN) LN) (BN (BN (LS 19) LN) (BN LN (LS 11)))))
                  (BN LN (BN (BN LN (LS 12)) (BN (BN (LS 12) (BN LN (LS 9))) (BS (BN LN (LS 24)) 15 LN)))))
                (BN (BN (BN (BN (BN LN (BN LN (LS 16))) (BN LN (LS 9))) (LS 10)) (BN LN (BN (BN (LS 15) LN) LN)))
                  (BN LN (BN LN (BN LN (BS (BN LN (LS 20)) 10 LN))))))
              (BN
                (BN (BN (BN (BN (BN LN (BN LN (LS 13))) LN) (LS 12)) (BN LN (BN (BN (LS 17) LN) (BN LN (LS 10)))))
                  (BN (BN LN (BN (BN LN (LS 10)) LN))
                    (BN (BN LN (LS 11)) (BN (BN (LS 10) LN) (BS (BN LN (LS 22)) 13 LN)))))
                (BN (BN (BN (BN (BN LN (BN LN (LS 10))) LN) LN) (BN (BN LN (LS 14)) (BN (BN (LS 13) LN) LN)))
                  (BN (BN (BN (LS 12) LN) LN) (BN (LS 16) (BN LN (BS (BN LN (LS 18)) 9 LN)))))))))),
    some
      (BS (BS (BS (LS 7) 3 (BS LN 5 (LS 9))) 1 (BS (BS LN 6 (LS 10)) 2 (BS LN 4 (LS 8)))) 0
        (BN
          (BN
            (BN
              (BN
                (BN
                  (BN
                    (BS (BN (BN (LS 0) LN) (BS (BN LN (LS 1)) 3 (BS (LS 2) 5 (LS 7)))) 10
                      (BS (BN LN (BS LN 5 (LS 1))) 3 (BS (BS LN 3 (LS 22)) 8 (BN (LS 3) LN))))
                    (BN (BS (BS (BN LN (LS 14)) 5 (BN LN (LS 0))) 6 (BN LN (BS (LS 1) 0 (LS 6))))
                      (BS (BS LN 3 (BN LN (LS 6))) 6 (BN (BS LN 4 (LS 0)) (BN (LS 10) LN)))))
                  (BN
                    (BN (BS (BS (BN LN (LS 7)) 6 LN) 8 (BN (BN LN (LS 10)) (BN (LS 4) LN)))
                      (BN (BN LN (BS LN 0 (LS 3))) (BS LN 3 (BN (LS 0) LN))))
                    (BN (BN (BN LN (BN LN (LS 0))) (BN (BS LN 3 (LS 17)) (BN (LS 1) LN)))
                      (BS (BN LN (BS (LS 0) 6 (LS 7))) 8 (BS (BS LN 3 (LS 3)) 1 LN)))))
                (BN
                  (BN
                    (BN (BN (BN (LS 0) (BS LN 0 (LS 3))) (BN LN (BS (LS 2) 2 LN)))
                      (BN (BN LN (BS LN 1 (LS 3))) (BS (BN LN (LS 24)) 0 (BN (LS 0) LN))))
                    (BN (BS (BS (BN LN (LS 1)) 0 (BN LN (LS 0))) 0 (BN LN (BN (LS 1) (LS 1))))
                      (BS (BS LN 2 (BN LN (LS 6))) 0 (BN (BN LN (LS 3)) LN))))
                  (BN
                    (BN (BS (BS (BN LN (LS 4)) 1 (BN LN (LS 7))) 9 (BN LN (BN (LS 2) (LS 10))))
                      (BS (BS LN 8 (BN LN (LS 6))) 0 (BS LN 2 (BN (LS 10) LN))))
                    (BN (BN (BS LN 6 (LS 1)) (BN (BS LN 4 (LS 20)) (BN (LS 1) LN)))
                      (BS (BN LN (BN LN (LS 7))) 2 (BN (BS LN 0 (LS 3)) (BN LN (LS 11))))))))
              (BN
                (BN
                  (BN
                    (BN (BS (BN LN (BS LN 3 (LS 3))) 8 (BS (BN LN (LS 1)) 0 (BS LN 3 (LS 6))))
                      (BS (BN LN (BS LN 1 (LS 1))) 0 (BS (LS 0) 10 (BN (LS 0) LN))))
                    (BN (BS (BS (BN LN (LS 3)) 2 LN) 4 (BN (BN LN (LS 14)) (BN (LS 1) (LS 5))))
                      (BS (BS LN 1 (BN LN (LS 6))) 3 LN)))
                  (BN
                    (BN (BS (BS (BN LN (LS 5)) 7 (BN LN (LS 0))) 11 (BN (BN LN (LS 11)) (BN (LS 2) LN)))
                      (BS (BN LN (BN LN (LS 6))) 3 (BS LN 1 (BN (LS 0) LN))))
                    (BN (BN (BN LN (BN LN (LS 11))) (BN (BS LN 2 (LS 18)) (BN (LS 1) LN)))
                      (BS (BN (BN LN (LS 2)) (BN (LS 1) LN)) 13 (BN (BS LN 5 (LS 1)) LN)))))
                (BN
                  (BN
                    (BN (BN (BS (BN LN (LS 8)) 1 (BN LN (LS 1))) (BN LN (BS (LS 3) 0 LN)))
                      (BN (BS LN 8 (BS LN 6 (LS 3))) (BS (BS LN 1 (LS 25)) 0 (BN (LS 0) LN))))
                    (BN (BN (BN LN (BN LN (LS 0))) (BN LN (BN (LS 0) (LS 3)))) (BN (LS 0) (BN (LS 1) (BN LN (LS 0))))))
                  (BN
                    (BN (BS (BS (BN LN (LS 11)) 1 LN) 5 (BN LN (BS (LS 2) 3 (LS 2))))
                      (BN (BS LN 7 (BS LN 1 (LS 6))) (BS LN 9 (BN (LS 18) LN))))
                    (BN (BN (BN LN (BS LN 4 (LS 3))) (BS (BS LN 3 (LS 21)) 0 (BN (LS 3) LN)))
                      (BS (BN (BN LN (LS 1)) (BS LN 1 (LS 6))) 4 (BN (BN LN (LS 1)) (BN LN (LS 0)))))))))
            (BN
              (BN
                (BN
                  (BN
                    (BN (BN (BN (LS 0) (BS LN 1 (LS 3))) (BN LN (BS (LS 6) 1 (LS 6))))
                      (BN (BN LN (BS LN 1 (LS 1))) (BN (LS 1) (BN (LS 3) LN))))
                    (BN (BS (BS (BN LN (LS 17)) 8 LN) 2 (BN (BN LN (LS 13)) (BN LN (LS 0))))
                      (BS (BS LN 5 (BS LN 0 (LS 8))) 1 (BN (BS LN 1 (LS 12)) (BN (LS 0) (LS 0))))))
                  (BN
                    (BN (BS (BN (BN LN (LS 6)) (BN LN (LS 6))) 8 (BN LN (BN (LS 2) LN)))
                      (BS (BS LN 7 (BN LN (LS 3))) 6 (BS (LS 0) 5 (BN (LS 0) LN))))
                    (BN LN (BS (BN (BN LN (LS 0)) (BS (LS 1) 1 (LS 6))) 17 (BS (LS 1) 3 LN)))))
                (BN
                  (BN
                    (BN (BS (BS (BN LN (LS 9)) 7 (BN LN (LS 0))) 7 (BN LN (LS 4)))
                      (BN (BN LN (BS LN 3 (LS 3))) (BS LN 8 (BN (LS 0) LN))))
                    (BN (BN (BN (BN LN (LS 16)) (BN LN (LS 0))) (BN LN (BN (LS 0) (LS 13))))
                      (BN (BS LN 4 (BN LN (LS 6))) (BN (BS LN 4 (LS 1)) (BN LN (LS 3))))))
                  (BN
                    (BN (BS (BS (BN LN (LS 15)) 6 (BN LN (LS 3))) 3 (BN LN (BS LN 7 (LS 11))))
                      (BN (BS LN 8 (BN LN (LS 6))) (LS 4)))
                    (BN (BN (LS 3) (BS (LS 3) 0 (BN (LS 3) LN)))
                      (BS (BN (BN LN (LS 1)) (LS 6)) 16 (BN LN (BN LN (LS 0))))))))
              (BN
                (BN
                  (BN
                    (BN (BS (BN (LS 11) (BN LN (LS 1))) 8 (BN (BN LN (LS 19)) (BS (LS 2) 7 (LS 12))))
                      (BN (BN LN (BS LN 4 (LS 3))) (BS (BN LN (LS 23)) 0 (BN (LS 0) LN))))
                    (BN (BS (BS (BN LN (LS 12)) 4 (BN LN (LS 11))) 10 (BN (BN LN (LS 15)) (BN LN (LS 9))))
                      (BS (BS LN 6 (BN LN (LS 7))) 3 (BN (BS LN 3 (LS 1)) LN))))
                  (BN
                    (BN (BS (BS (BN LN (LS 13)) 1 LN) 8 (BN LN (BN (LS 3) LN)))
                      (BN (BS LN 9 (BN LN (LS 6))) (BS (BN LN (LS 1)) 6 LN)))
                    (BN (BN (BN LN (BS LN 5 (LS 0))) (BN (BN LN (LS 1)) (BN (LS 1) LN)))
                      (BS (BN (BN LN (LS 0)) (BS (LS 0) 5 (LS 7))) 15 (BS (BS LN 2 (LS 1)) 0 (BN LN (LS 0)))))))
                (BN
                  (BN
                    (BN (BS (BN (BN LN (LS 2)) (BN LN (LS 21))) 7 LN)
                      (BN (BS LN 8 (BS LN 2 (LS 3))) (BS (BS LN 3 (LS 9)) 7 (BN (LS 0) LN))))
                    (BN (BN (BN LN (BN LN (LS 0))) (BN (BS LN 3 (LS 16)) (BN (LS 2) (LS 17))))
                      (BS (BN LN (BN LN (LS 6))) 9 (BN (BS LN 1 (LS 3)) (BN LN (LS 3))))))
                  (BN
                    (BN (BS (BS (BN LN (LS 10)) 3 (BN LN (LS 11))) 1 (BN (BN LN (LS 12)) (BN LN (LS 4))))
                      (BS (BS LN 8 (BS LN 3 (LS 6))) 1 (BN (BN LN (LS 3)) (BN (LS 18) LN))))
                    (BN (BS (LS 0) 3 (BN (LS 2) (BN (LS 3) LN)))
                      (BS (BS (BN LN (LS 1)) 1 (BS (LS 2) 1 (LS 6))) 5 (BN (BN LN (LS 1)) (BN LN (LS 6))))))))))
          (BN
            (BN
              (BN
                (BN (BN LN (BN LN (BN (BN (BN LN (LS 16)) LN) (LS 16))))
                  (BN (BN (BN LN (BN LN (LS 12))) (BN (BN (BN LN (LS 24)) LN) (BN LN (BN LN (LS 16)))))
                    (BN (BS (LS 11) 14 LN) (BN (LS 15) LN))))
                (BN (BN (BN LN (BN LN (BN (LS 11) (BN LN (LS 20))))) (BN LN (BN (BN (BN LN (LS 12)) LN) (LS 11))))
                  (BN (BN LN (BN (BN (BN LN (LS 20)) (LS 10)) (BN LN (BN LN (LS 12)))))
                    (BN (LS 10) (BN (BS LN 9 (BN (LS 9) LN)) LN)))))
              (BN
                (BN (BN LN (BN LN (BN (BN (BN LN (LS 14)) LN) (LS 12))))
                  (BN (BN (BN LN (BN LN (LS 9))) (BN (BN (BN LN (LS 22)) (LS 11)) (BN LN (BN LN (LS 14)))))
                    (BN (BS (LS 10) 12 LN) (BN (LS 13) LN))))
                (BN
                  (BN (BN LN (BN LN (BN LN (BN LN (LS 18)))))
                    (BN (BS (LS 15) 16 LN) (BN (BN (BN LN (LS 10)) LN) (LS 9))))
                  (BN (BN LN (BN (BN (BN LN (LS 18)) LN) (BN LN (BN LN (LS 11))))) (BN LN (BN LN (BN (LS 11) LN)))))))
            (BN
              (BN
                (BN (BN LN (BN LN (BN (BN (BN LN (LS 15)) LN) (LS 15))))
                  (BN (BN (BN LN (BN LN (LS 11))) (BN (BN (BN LN (LS 23)) (LS 16)) (BN (BN LN (LS 9)) (BN LN (LS 15)))))
                    (BN (BS (LS 9) 13 LN) (BN (LS 12) LN))))
                (BN
                  (BN (BN LN (BN LN (BN LN (BN LN (LS 19)))))
                    (BN (BS (LS 16) 17 LN) (BN (BN (BN LN (LS 11)) LN) (LS 10))))
                  (BN (BN LN (BN (BN (BN LN (LS 19)) LN) (BN LN (BN LN (LS 9)))))
                    (BN (LS 9) (BN (LS 10) (BN (LS 12) LN))))))
              (BN
                (BN (BN (BN LN (BN LN (BN (LS 12) LN))) (BN LN (BN (BN (BN LN (LS 13)) LN) (LS 13))))
                  (BN (BN (BN LN (BN LN (LS 10))) (BN (BN (BN LN (LS 21)) (LS 9)) (BN LN (BN LN (LS 13)))))
                    (BN (LS 11) (BN (LS 11) LN))))
                (BN
                  (BN (BN (BN LN (BN LN (LS 16))) (BN (BN (BN LN (LS 25)) LN) (BN LN (BN LN (LS 17)))))
                    (BN (BS (LS 12) 15 LN) (BN (BS (BN LN (LS 9)) 16 LN) LN)))
                  (BN (BN LN (BN (BN (BN LN (LS 17)) LN) (BS LN 17 (BN LN (LS 10)))))
                    (BN LN (BN LN (BN (LS 10) LN)))))))))),
    some
      (BS (BS (BS (BS LN 7 (LS 11)) 3 (BS LN 5 (LS 9))) 1 (BS (BS LN 6 (LS 10)) 2 (BS LN 4 (LS 8)))) 0
        (BN
          (BN
            (BN
              (BN
                (BN
                  (BN
                    (BN (BS (BS (BN LN (LS 15)) 5 (BN (LS 5) (LS 11))) 3 (BN (BS LN 1 (LS 0)) LN))
                      (BN (BS (BN LN (LS 4)) 8 (BN LN (LS 0))) (BS (BS (LS 1) 1 (LS 6)) 6 LN)))
                    (BN (BN (BN LN (BS (LS 0) 7 LN)) (BN (BN LN (LS 4)) LN))
                      (BS (BN (BS LN 4 (LS 0)) (BS (LS 11) 1 (LS 0))) 10 (BS (BN (LS 6) LN) 5 LN))))
                  (BN
                    (BN (BS (BN (BN LN (LS 1)) (BS (LS 0) 5 LN)) 6 LN)
                      (BS (BS (LS 3) 4 LN) 4 (BN (BN LN (LS 7)) (BN (LS 1) LN))))
                    (BN (BS (BS LN 0 (BN (LS 0) LN)) 4 (BS (BS LN 1 (LS 7)) 0 LN))
                      (BS (BN (BN LN (LS 5)) (BN (LS 10) LN)) 2 (BN (BN (LS 5) (LS 9)) (LS 7))))))
                (BN
                  (BN
                    (BN (BS (BS LN 4 (BN (LS 0) (LS 1))) 11 (BN (LS 5) LN))
                      (BN (BS (LS 2) 5 (BS LN 7 (LS 0))) (BS (BS LN 0 (LS 7)) 9 (BN (LS 2) LN))))
                    (BN (BN LN (BN (BN LN (LS 4)) LN)) (BS (BS (BN LN (LS 6)) 5 (BN (LS 5) LN)) 13 LN)))
                  (BN
                    (BN (BS (BN (BN LN (LS 23)) (BS (LS 0) 1 LN)) 0 (BN (BS LN 5 (LS 1)) LN))
                      (BS (BN (BS LN 0 (LS 5)) (BS (LS 9) 6 (LS 0))) 5 (BN (BN (LS 0) (LS 7)) (BN (LS 1) LN))))
                    (BN (BN (BN (BN LN (LS 14)) LN) (BS (BS LN 5 (LS 7)) 7 LN))
                      (BN (BN LN (BS (LS 18) 5 LN)) (BS (BN (LS 4) (LS 10)) 1 (LS 8)))))))
              (BN
                (BN
                  (BN
                    (BN (BS (BS LN 6 (BN (LS 5) (LS 5))) 3 (BN (BS LN 3 (LS 0)) LN))
                      (BS (BS (BS LN 3 (LS 5)) 10 LN) 6 (BS (LS 6) 4 LN)))
                    (BN (BN (BN (BN LN (LS 9)) (LS 4)) (BS (BN LN (LS 4)) 0 LN))
                      (BS (BN (BN LN (LS 15)) (BS (LS 7) 4 (LS 20))) 11 (BS (BN (LS 6) LN) 0 LN))))
                  (BN
                    (BN (BS (BN LN (BS (LS 0) 6 LN)) 4 LN)
                      (BS (BN (BS LN 3 (LS 4)) (BS LN 7 (LS 0))) 4 (BN (BS (LS 2) 4 (LS 6)) (BN (LS 1) LN))))
                    (BN (BN (BN (BN LN (LS 5)) (LS 4)) (BS (BS LN 4 (LS 7)) 1 LN))
                      (BS (BN (BS LN 4 (LS 24)) (BN (LS 6) LN)) 9 (BS (BN (LS 5) (LS 4)) 3 (BS (LS 16) 9 LN))))))
                (BN
                  (BN
                    (BN (BS (BN LN (BS (LS 0) 1 LN)) 2 (BN (BS LN 0 (LS 0)) LN))
                      (BN (BS (BS LN 4 (LS 4)) 6 (BN LN (LS 0))) (BN (BN (LS 2) LN) LN)))
                    (BN (BN (BN (BN LN (LS 1)) (BN (LS 19) LN)) (BN (BN LN (LS 7)) LN))
                      (BS (BS LN 0 (BN (LS 12) LN)) 12 (BN (BN (LS 5) LN) (BS (LS 12) 8 LN)))))
                  (BN
                    (BN (BN (BS (BN LN (LS 25)) 6 (BS (LS 0) 1 LN)) (BN (BS LN 0 (LS 4)) LN))
                      (BN (BN (BN LN (LS 4)) (BS (LS 8) 3 (LS 6))) (BN (BN (LS 1) (LS 6)) LN)))
                    (BN (BN (BS (BN LN (LS 4)) 0 LN) (BS (BS (LS 0) 1 (LS 7)) 5 LN))
                      (BN (BN (BN LN (LS 0)) (LS 0)) (BS (BN (LS 5) (LS 15)) 1 (BS (LS 10) 8 LN))))))))
            (BN
              (BN
                (BN
                  (BN
                    (BN (BS (BS (BN LN (LS 17)) 1 (BN (LS 5) (LS 3))) 12 (BN (BS LN 1 (LS 0)) LN))
                      (BN (BS (LS 3) 0 LN) (BS (BS (LS 0) 3 (LS 6)) 2 LN)))
                    (BN (BN (BS LN 0 (BS (LS 0) 2 LN)) (BN (BN LN (LS 4)) LN))
                      (BS (BN (BS LN 5 (LS 4)) (BS (LS 1) 2 LN)) 8 (BN (BN (LS 0) LN) LN))))
                  (BN
                    (BN (BS (BN LN (BN (LS 0) LN)) 10 (BN (BN LN (LS 4)) LN))
                      (BS (BS (BS LN 2 (LS 4)) 9 (LS 8)) 6 (BN (BN (LS 2) LN) (BN (LS 1) LN))))
                    (BN (BS (LS 0) 5 (BS (BN LN (LS 7)) 0 LN)) (BS (BN LN (BN (LS 4) LN)) 1 (BS (BN LN (LS 0)) 3 LN)))))
                (BN
                  (BN
                    (BN (BS (BS (BN LN (LS 19)) 0 (BS (LS 0) 6 LN)) 5 (BN (BS LN 2 (LS 20)) LN))
                      (BS (BS (BN LN (LS 4)) 1 (BS LN 7 (LS 5))) 0 (BN (BN (LS 2) (LS 6)) (BN (LS 0) LN))))
                    (BN (BN (BN LN (BN (LS 19) LN)) (BS (BN LN (LS 7)) 1 LN))
                      (BS (BN (BN LN (LS 0)) (BN (LS 17) LN)) 3 (BN (BN (LS 6) LN) (LS 8)))))
                  (BN
                    (BN (BN (BN (BN LN (LS 24)) (BS (LS 0) 5 LN)) (BN (BN LN (LS 1)) LN))
                      (BS (BN (BN LN (LS 5)) (BS (LS 13) 7 (LS 0))) 0 (BN (BS LN 0 (LS 6)) (BN (LS 21) LN))))
                    (BN (BN (BS LN 7 (LS 0)) (BS (BS LN 1 (LS 6)) 3 LN))
                      (BN (BN (LS 3) (BN (LS 14) LN)) (BN (BN (LS 6) (LS 2)) (BS (LS 11) 7 LN)))))))
              (BN
                (BN
                  (BN
                    (BN (BS (BS (BN LN (LS 18)) 2 (BN (LS 0) (LS 6))) 7 (BN (BS LN 1 (LS 0)) LN))
                      (BS (BS (BN LN (LS 5)) 3 LN) 5 (BS (BS LN 2 (LS 6)) 11 (BN (LS 0) LN))))
                    (BN (BN (BN LN (BS (LS 10) 0 LN)) (BS (BN LN (LS 4)) 0 LN))
                      (BS (BS (LS 0) 5 (BS (LS 2) 0 (LS 0))) 18 (BN LN (BN (LS 13) LN)))))
                  (BN
                    (BN (BS (BN (BN LN (LS 22)) (BS (LS 0) 1 LN)) 8 (BN (BS LN 4 (LS 1)) LN))
                      (BS (BN (LS 1) (BS LN 7 (LS 20))) 5 (BN (BS LN 5 (LS 6)) LN)))
                    (BN (BS (BS (BN LN (LS 0)) 8 (LS 5)) 0 (BS (BN LN (LS 7)) 0 LN))
                      (BN (BN (BS LN 1 (LS 0)) (BS (LS 3) 7 LN)) (BN (BN (LS 4) (LS 12)) (LS 8))))))
                (BN
                  (BN
                    (BN (BS (BN (BN LN (LS 20)) (BN (LS 0) LN)) 9 LN)
                      (BN (BS (BS LN 3 (LS 5)) 2 (LS 6)) (BN (BN (LS 3) (LS 7)) (BN (LS 1) LN))))
                    (BN (BN (BN LN (BN (LS 10) LN)) (BS (BS LN 5 (LS 7)) 8 LN))
                      (BS (BN (BN LN (LS 7)) (BN (LS 15) LN)) 17 LN)))
                  (BN
                    (BN (BN (BS (BN LN (LS 26)) 5 (BS (LS 0) 3 LN)) (BN (BN LN (LS 4)) LN))
                      (BN (BN (BN LN (LS 5)) (BS (LS 16) 5 (LS 0))) (BS (BN (LS 6) (LS 14)) 4 LN)))
                    (BN (BN (BS (BN LN (LS 5)) 0 LN) (BS (BS (LS 1) 4 (LS 8)) 10 LN))
                      (BN (BN (BS LN 4 (LS 20)) LN) (BS (BN LN (LS 13)) 3 (BS (LS 14) 3 LN)))))))))
          (BN
            (BN
              (BN
                (BN (BN (BN LN (BN LN (BN LN (BN (LS 13) LN)))) (BN (BS LN 15 (BN LN (BN (LS 26) LN))) (BN (LS 12) LN)))
                  (BN (BN (BN (LS 11) (BN (LS 12) LN)) (BN LN (BS (LS 10) 14 LN)))
                    (BN (BN (BN LN (BS LN 9 (LS 15))) (BN LN (BN (LS 18) LN))) (BN (BN LN (LS 12)) LN))))
                (BN
                  (BN LN
                    (BN (BS (BN (BN LN (LS 9)) (BS LN 17 (LS 19))) 11 (BN LN (BN (LS 22) LN))) (BN (BN LN (LS 17)) LN)))
                  (BN (BN (BN (LS 9) LN) (BN (LS 14) (LS 11)))
                    (BN (BN (BN LN (BN LN (LS 12))) (BN LN (BN (LS 12) LN))) LN))))
              (BN
                (BN
                  (BN (BN LN (BN LN (BN (BN (LS 9) LN) LN)))
                    (BN (BS (BN LN (BN LN (LS 21))) 13 (BN LN (BN (LS 24) LN))) LN))
                  (BN (BN (BN (LS 10) LN) (BN (LS 18) (LS 10)))
                    (BN (BN (BN LN (BN LN (LS 13))) (BN LN (BN (LS 15) LN))) LN)))
                (BN
                  (BN (BN (BN (LS 17) LN) (BN LN (BS (LS 12) 17 LN)))
                    (BN (BS (BN LN (BS LN 10 (LS 17))) 9 (BN LN (BN (LS 20) LN))) (BN (BN LN (LS 11)) LN)))
                  (BN (BN (LS 17) (BN (BS (LS 12) 13 LN) LN))
                    (BN (BN (BN LN (BN LN (LS 9))) (BN LN (BN (LS 16) LN))) LN)))))
            (BN
              (BN
                (BN (BN (BN LN (BN LN (BN LN (BN (LS 9) LN)))) (BN (BS LN 14 (BN LN (BN (LS 25) LN))) (BN (LS 9) LN)))
                  (BN (BN (BN (LS 13) (BN (LS 11) LN)) (BN LN (LS 13)))
                    (BN (BN (BN LN (BN LN (LS 14))) (BN LN (BN (LS 17) LN))) (BN (BN LN (LS 9)) LN))))
                (BN
                  (BN (BN LN (BN LN (BS (LS 17) 18 LN)))
                    (BN (BS (BN LN (BS LN 11 (LS 18))) 10 (BN LN (BN (LS 21) LN))) (BN (BN LN (LS 13)) LN)))
                  (BN (BN (LS 18) (BN (BS (LS 13) 11 LN) (LS 9)))
                    (BN (BN (BN LN (BN LN (LS 11))) (BN LN (BN (LS 11) LN))) LN))))
              (BN
                (BN (BN LN (BN (BS (BN LN (BN LN (LS 20))) 12 (BN LN (BN (LS 23) LN))) LN))
                  (BN (BN (BN (LS 12) LN) (BN (LS 17) (LS 12)))
                    (BN (BN (BN LN (BN LN (LS 10))) (BN LN (BN (LS 14) LN))) LN)))
                (BN
                  (BN (BN (BN (LS 14) (BN (LS 13) LN)) (BN LN (BS (LS 11) 15 LN)))
                    (BN (BN (BN LN (BS LN 12 (LS 16))) (BN LN (BN (LS 19) LN))) (BN (BN LN (LS 10)) LN)))
                  (BN (BN (LS 16) (BN (LS 10) LN)) (BN (BN LN (BN LN (BN (LS 10) LN))) LN)))))))),
    some
      (BS (BS (LS 3) 1 (BS LN 2 (LS 4))) 0
        (BN (BN (BS (BS (LS 4) 2 LN) 0 (BN (LS 2) (BS LN 3 (LS 4)))) (BN (BN (LS 3) LN) (BS (LS 2) 1 (BS LN 2 (LS 4)))))
          LN)),
    some
      (BS (BS (BS LN 3 (LS 5)) 1 (BS LN 2 (LS 4))) 0
        (BN
          (BN (BN (BN (LS 3) (BS LN 4 (LS 5))) (BS LN 1 (BS LN 3 (LS 5))))
            (BN (BS (LS 3) 2 (BS LN 3 (LS 5))) (BS LN 0 (BN LN (LS 4)))))
          LN)),
    some
      (BS (BS (BS LN 3 (LS 5)) 1 (BS LN 2 (LS 4))) 0
        (BN
          (BN (BN (BN LN (BN LN (LS 4))) (BS (BS LN 3 (LS 5)) 1 (BS LN 2 (LS 3))))
            (BN (BN (BS LN 2 (LS 5)) (BS LN 4 (LS 3))) (BS (BN LN (LS 5)) 0 (LS 2))))
          LN)),
    some
      (BS (BS (BS LN 3 (LS 5)) 1 (BS (LS 6) 2 (LS 4))) 0
        (BN
          (BN (BN (BS (LS 4) 3 (BS LN 4 (LS 6))) (BS LN 1 (BN LN (LS 5))))
            (BN (BS LN 2 (BS LN 4 (LS 6))) (BS (BS LN 5 (LS 6)) 0 (BN LN (LS 4)))))
          LN)),
    some
      (BS (BS (BS LN 3 (LS 5)) 1 (BS (LS 6) 2 (LS 4))) 0
        (BN
          (BN (BN (BN (BS LN 7 (LS 6)) (BS LN 5 (LS 4))) (BS (BN LN (LS 3)) 1 (LS 3)))
            (BN (BS (BS LN 3 (LS 3)) 2 (BS LN 3 (LS 3))) (BS (BN LN (LS 5)) 0 LN)))
          LN)),
    some
      (BS (BS (BS LN 3 (LS 5)) 1 (BS (LS 6) 2 (LS 4))) 0
        (BN
          (BN (BN (BN (BN LN (LS 5)) LN) (BS (BS LN 4 (LS 4)) 1 (BS (LS 6) 4 (LS 4))))
            (BN (BN (BS LN 2 (LS 4)) (BS (LS 6) 5 (LS 3))) (BS LN 0 (BS (LS 6) 2 LN))))
          LN)),
    some
      (BS (BS (BS (LS 7) 3 (LS 5)) 1 (BS (LS 6) 2 (LS 4))) 0
        (BN
          (BN (BN (BS LN 2 (BN LN (LS 6))) (BS (BS LN 5 (LS 7)) 0 (BS LN 4 (LS 5))))
            (BN (BS (BS LN 6 (LS 7)) 1 (BN LN (LS 5))) (BN (BS LN 5 (LS 7)) (LS 3))))
          LN)),
    some
      (BS (BS (BS (LS 7) 3 (LS 5)) 1 (BS (LS 6) 2 (LS 4))) 0
        (BN
          (BN (BN (BS (BN LN (LS 7)) 2 (LS 5)) (BS (BS LN 6 (LS 5)) 0 (BN (LS 7) (LS 4))))
            (BN (BS (BN LN (LS 6)) 1 LN) (BN (BS LN 5 (LS 5)) (BS (LS 7) 3 (LS 5)))))
          LN)),
    some
      (BS (BS (BS (LS 7) 3 (LS 5)) 1 (BS (LS 6) 2 (LS 4))) 0
        (BN
          (BN (BN (BS (BS LN 5 (LS 5)) 2 (BS (LS 7) 5 (LS 5))) (BS LN 0 (BN (LS 6) LN)))
            (BN (BS LN 1 (BS (LS 7) 5 LN)) (BN (BS (LS 7) 6 (LS 4)) (BN (LS 5) (LS 3)))))
          LN)),
    some
      (BS (BS (BS (LS 7) 3 (LS 5)) 1 (BS (LS 6) 2 (LS 4))) 0
        (BN
          (BN (BN (BN (BS (LS 7) 2 (LS 4)) (BS (LS 5) 6 (LS 3))) (BS (BN (LS 7) LN) 0 (LS 5)))
            (BN (BS (BS (LS 7) 5 (LS 5)) 1 (BS (LS 5) 5 (LS 5))) (BN (BN (LS 6) LN) LN)))
          LN)),
    some
      (BS (BS (BS (LS 7) 3 (LS 5)) 1 (BS (LS 6) 2 (BS LN 4 (LS 8)))) 0
        (BN
          (BN (BN (BS (BS LN 7 (LS 8)) 2 (BN LN (LS 6))) (BS (BS LN 6 (LS 8)) 0 (LS 4)))
            (BN (BS (BS LN 6 (LS 8)) 1 (BS LN 5 (LS 6))) (BN (BN LN (LS 7)) (LS 3))))
          LN)),
    some
      (BS (BS (BS (LS 7) 3 (LS 5)) 1 (BS (LS 6) 2 (BS LN 4 (LS 8)))) 0
        (BN
          (BN (BN (BS (BN LN (LS 7)) 2 LN) (BS (BS LN 6 (LS 6)) 0 (BS (LS 8) 4 (LS 6))))
            (BN (BS (BS LN 7 (LS 6)) 1 (BN (LS 8) (LS 5))) (BN (LS 6) (BS (LS 8) 3 LN))))
          LN)),
    some
      (BS (BS (BS (LS 7) 3 (LS 5)) 1 (BS (LS 6) 2 (BS LN 4 (LS 8)))) 0
        (BN
          (BN (BN (BS LN 2 (BS (LS 8) 6 LN)) (BS (BS (LS 8) 7 (LS 5)) 0 (BN (LS 6) (LS 4))))
            (BN (BS LN 1 (BN (LS 7) LN)) (BN (BS (LS 8) 6 (LS 6)) (BS (LS 6) 3 (LS 6)))))
          LN)),
    some
      (BS (BS (BS (LS 7) 3 (LS 5)) 1 (BS (LS 6) 2 (BS LN 4 (LS 8)))) 0
        (BN
          (BN (BN (BS (BS (LS 8) 6 (LS 6)) 2 (BS (LS 6) 6 (LS 6))) (BS (BN (LS 7) LN) 0 LN))
            (BN (BS (BN (LS 8) LN) 1 (LS 6)) (BN (BS (LS 6) 7 (LS 4)) (BN (LS 5) (BS LN 3 (LS 8))))))
          LN)),
    some
      (BS (BS (BS (LS 7) 3 (LS 5)) 1 (BS (LS 6) 2 (BS LN 4 (LS 8)))) 0
        (BN
          (BN (BN (BN (BS (LS 6) 2 (LS 4)) (BS (LS 5) 7 (BS LN 3 (LS 8)))) (BS LN 0 (BS LN 6 (BN LN (LS 8)))))
            (BN (BS (BS (LS 6) 6 (LS 6)) 1 (BS (LS 6) 6 (BS LN 6 (LS 8)))) (BN LN (BN LN (BN LN (LS 7))))))
          LN)),
    some
      (BS (BS (BS (LS 7) 3 (BS LN 5 (LS 9))) 1 (BS (LS 6) 2 (BS LN 4 (LS 8)))) 0
        (BN
          (BN (BN (BS (BS LN 7 (LS 8)) 1 (LS 5)) (BN (BN LN (LS 7)) (BS (LS 8) 3 (LS 8))))
            (BN (BS (BN LN (LS 9)) 0 (LS 4)) (BN (BS LN 6 (LS 7)) (BS (LS 8) 2 (LS 7)))))
          LN)),
    some
      (BS (BS (BS (LS 7) 3 (BS LN 5 (LS 9))) 1 (BS (LS 6) 2 (BS LN 4 (LS 8)))) 0
        (BN
          (BN (BN (BS (BS LN 7 (LS 7)) 1 (BS (LS 8) 5 (LS 7))) (BN LN (BS (LS 9) 3 LN)))
            (BN (BS (LS 7) 0 (BS (LS 8) 4 LN)) (BN (BN (LS 8) (LS 6)) (BS (LS 7) 2 (LS 8)))))
          LN)),
    some
      (BS (BS (BS (LS 7) 3 (BS LN 5 (LS 9))) 1 (BS (LS 6) 2 (BS LN 4 (LS 8)))) 0
        (BN
          (BN (BN (BS (BS (LS 8) 8 (LS 6)) 1 (BN (LS 7) (LS 5))) (BN (BS (LS 8) 7 LN) (LS 3)))
            (BN (BS (BS (LS 8) 7 (LS 7)) 0 (BS (LS 7) 4 (LS 7))) (BN (BN (LS 9) LN) (LS 2))))
          LN)),
    some
      (BS (BS (BS (LS 7) 3 (BS LN 5 (LS 9))) 1 (BS (LS 6) 2 (BS LN 4 (LS 8)))) 0
        (BN
          (BN (BN (BS (BN (LS 9) LN) 1 LN) (BN (BS (LS 7) 7 (LS 7)) (BS (LS 7) 3 (BS LN 7 (LS 8)))))
            (BN (BS (BS (LS 7) 8 (LS 5)) 0 (BN (LS 6) (BS LN 4 (LS 8)))) (BN (LS 7) (BS LN 2 (BN LN (LS 8))))))
          LN)),
    some
      (BS (BS (BS (LS 7) 3 (BS LN 5 (LS 9))) 1 (BS (LS 6) 2 (BS LN 4 (LS 8)))) 0
        (BN
          (BN (BN (BS LN 1 (BS LN 7 (BN LN (LS 8)))) (BN (BS (LS 6) 8 (BS LN 4 (LS 8))) (BN (LS 5) (BS LN 3 (LS 7)))))
            (BN (BS LN 0 (BN LN (BN LN (LS 9)))) (BN (BS (LS 7) 7 (BS LN 7 (LS 8))) (BS (LS 7) 2 (BS LN 7 (LS 7))))))
          LN)),
    some
      (BS (BS (BS (LS 7) 3 (BS LN 5 (LS 9))) 1 (BS (LS 6) 2 (BS LN 4 (LS 8)))) 0
        (BN
          (BN (BN (BS (BS (LS 7) 7 (BS LN 7 (LS 8))) 1 (BS (LS 7) 7 (BS LN 7 (LS 7)))) (BN (BN LN (BN LN (LS 9))) LN))
            (BN (BS (BN LN (BN LN (LS 8))) 0 (LS 7))
              (BN (BS (LS 5) 8 (BS LN 3 (LS 7))) (BN (BS LN 4 (LS 8)) (BS LN 2 (LS 6))))))
          LN)),
    some
      (BS (BS (BS (LS 7) 3 (BS LN 5 (LS 9))) 1 (BS (BS LN 6 (LS 10)) 2 (BS LN 4 (LS 8)))) 0
        (BN
          (BN (BN (BS (BN LN (LS 0)) 10 (LS 5)) (BN (BS LN 7 (LS 0)) (BS (LS 1) 3 (LS 0))))
            (BN (BS (BN LN (LS 8)) 9 (BS (LS 1) 4 (LS 1))) (BN (LS 6) (BS (LS 1) 2 (LS 0)))))
          LN)),
    some
      (BS (BS (BS (LS 7) 3 (BS LN 5 (LS 9))) 1 (BS (BS LN 6 (LS 10)) 2 (BS LN 4 (LS 8)))) 0
        (BN
          (BN (BN (BS (LS 7) 1 (BS (LS 0) 5 LN)) (BN (BN (LS 0) (LS 10)) (BS (LS 8) 3 (LS 0))))
            (BN (BS LN 9 (BS (LS 7) 4 LN)) (BN (BS (LS 0) 6 (LS 7)) (BS (LS 7) 2 (LS 7)))))
          LN)),
    some
      (BS (BS (BS (LS 7) 3 (BS LN 5 (LS 9))) 1 (BS (BS LN 6 (LS 10)) 2 (BS LN 4 (LS 8)))) 0
        (BN
          (BN (BN (BS (BS (LS 0) 8 (LS 8)) 1 (BS (LS 8) 5 (LS 8))) (BN (BN (LS 10) LN) (LS 3)))
            (BN (BS (BS (LS 0) 8 LN) 9 (LS 4)) (BN (BN (LS 8) (LS 6)) (BS (LS 7) 2 (BS LN 0 (LS 0))))))
          LN)),
    some
      (BS (BS (BS (LS 7) 3 (BS LN 5 (LS 9))) 1 (BS (BS LN 6 (LS 10)) 2 (BS LN 4 (LS 8)))) 0
        (BN
          (BN (BN (BS (BS (LS 8) 0 (LS 6)) 1 (BN (LS 10) (BS LN 5 (LS 0)))) (BN (LS 7) (BS LN 3 (BN LN (LS 0)))))
            (BN (BS (BS (LS 7) 7 (LS 7)) 9 (BS (LS 7) 4 (BS LN 7 (LS 0)))) (BN LN (BS LN 2 (BN LN (LS 7))))))
          LN)),
    some
      (BS (BS (BS (LS 7) 3 (BS LN 5 (LS 9))) 1 (BS (BS LN 6 (LS 10)) 2 (BS LN 4 (LS 8)))) 0
        (BN
          (BN (BN (BS LN 1 (BN LN (BN LN (LS 10)))) (BN (BS (LS 8) 8 (BS LN 8 (LS 0))) (BS (LS 8) 3 (BS LN 8 (LS 8)))))
            (BN (BS (BS (LS 7) 0 (BS LN 5 (LS 0))) 9 (BN (LS 6) (BS LN 4 (LS 8))))
              (BN (BS LN 8 (BN LN (LS 0))) (LS 2))))
          LN)),
    some
      (BS (BS (BS (LS 7) 3 (BS LN 5 (LS 9))) 1 (BS (BS LN 6 (LS 10)) 2 (BS LN 4 (LS 8)))) 0
        (BN
          (BN
            (BN (BS (BN LN (BN LN (LS 0))) 1 (LS 7))
              (BN (BS (LS 6) 0 (BS LN 4 (LS 8))) (BN (BS LN 5 (LS 0)) (BS LN 3 (LS 10)))))
            (BN (BS (BN LN (BN LN (LS 7))) 9 LN)
              (BN (BS (LS 7) 7 (BS LN 7 (LS 7))) (BS (BS LN 7 (LS 0)) 2 (BS LN 7 (LS 7))))))
          LN)),
    some
      (BS (BS (BS (LS 7) 3 (BS LN 5 (LS 9))) 1 (BS (BS LN 6 (LS 10)) 2 (BS LN 4 (LS 8)))) 0
        (BN
          (BN
            (BN (BS (BS (LS 8) 8 (BS LN 8 (LS 8))) 1 (BS (BS LN 8 (LS 0)) 8 (BS LN 8 (LS 8))))
              (BN LN (BN (BN LN (LS 10)) LN)))
            (BN (BS LN 9 (BS (BN LN (LS 0)) 8 LN))
              (BN (BS (BS LN 5 (LS 0)) 0 (BS LN 3 (LS 7))) (BN (BS LN 4 (LS 8)) (BS LN 2 (LS 6))))))
          LN)),
    some
      (BS (BS (BS (BS LN 7 (LS 11)) 3 (BS LN 5 (LS 9))) 1 (BS (BS LN 6 (LS 10)) 2 (BS LN 4 (LS 8)))) 0
        (BN
          (BN (BN (BS (BS LN 11 (LS 1)) 9 (BS (LS 0) 4 (LS 1))) (BN (LS 6) (BS (LS 1) 2 LN)))
            (BN (BN (LS 7) (BS (LS 0) 3 (LS 1))) (BN (BS (LS 0) 5 (LS 0)) (BS (LS 8) 10 LN))))
          LN)),
    some
      (BS (BS (BS (BS LN 7 (LS 11)) 3 (BS LN 5 (LS 9))) 1 (BS (BS LN 6 (LS 10)) 2 (BS LN 4 (LS 8)))) 0
        (BN
          (BN (BN (BS (BN (LS 8) (LS 10)) 9 (BS (LS 0) 4 (LS 8))) (BN (BS (LS 8) 6 LN) (BS LN 2 (LS 0))))
            (BN (BN (BS (LS 8) 7 (LS 0)) (BS (LS 0) 3 (LS 0))) (BN (BS (LS 11) 5 LN) (LS 1))))
          LN)),
    some
      (BS (BS (BS (BS LN 7 (LS 11)) 3 (BS LN 5 (LS 9))) 1 (BS (BS LN 6 (LS 10)) 2 (BS LN 4 (LS 8)))) 0
        (BN
          (BN (BN (BS (BN (LS 11) LN) 9 (LS 4)) (BN (BS (LS 0) 6 (LS 0)) (BS (LS 0) 2 (BS LN 0 (LS 8)))))
            (BN (BN (BN (LS 0) (LS 7)) (BS (LS 10) 3 (BS LN 8 (LS 8)))) (BN (LS 5) (BS LN 1 (BS LN 0 (LS 8))))))
          LN)),
    some
      (BS (BS (BS (BS LN 7 (LS 11)) 3 (BS LN 5 (LS 9))) 1 (BS (BS LN 6 (LS 10)) 2 (BS LN 4 (LS 8)))) 0
        (BN
          (BN
            (BN (BS (LS 0) 9 (BS LN 4 (BN LN (LS 8))))
              (BN (BN (LS 11) (BS LN 6 (LS 8))) (BS (LS 7) 2 (BS LN 8 (LS 0)))))
            (BN (BN LN (BS LN 3 (BN LN (LS 1)))) (BN (BS (LS 0) 5 (BS LN 0 (LS 8))) (BS (LS 0) 10 (BS LN 0 (LS 0))))))
          LN)),
    some
      (BS (BS (BS (BS LN 7 (LS 11)) 3 (BS LN 5 (LS 9))) 1 (BS (BS LN 6 (LS 10)) 2 (BS LN 4 (LS 8)))) 0
        (BN
          (BN
            (BN (BS (BS (LS 0) 0 (BS LN 0 (LS 8))) 9 (BS (LS 0) 4 (BS LN 0 (LS 0))))
              (BN (BN LN (BN LN (LS 11))) (LS 2)))
            (BN (BN (BS LN 0 (BN LN (LS 8))) (LS 3))
              (BN (BN (LS 7) (BS LN 5 (LS 0))) (BS (BS LN 6 (LS 8)) 1 (BS LN 8 (LS 10))))))
          LN)),
    some
      (BS (BS (BS (BS LN 7 (LS 11)) 3 (BS LN 5 (LS 9))) 1 (BS (BS LN 6 (LS 10)) 2 (BS LN 4 (LS 8)))) 0
        (BN
          (BN
            (BN (BS (BS (LS 7) 8 (BS LN 5 (LS 0))) 9 (BN (BS LN 6 (LS 8)) (BS LN 4 (LS 11))))
              (BN (LS 0) (BS (BN LN (LS 8)) 2 LN)))
            (BN (BN (BS (LS 0) 0 (BS LN 0 (LS 0))) (BS (BS LN 0 (LS 8)) 3 (BS LN 0 (LS 0))))
              (BN LN (BS (BN LN (LS 1)) 10 LN))))
          LN)),
    some
      (BS (BS (BS (BS LN 7 (LS 11)) 3 (BS LN 5 (LS 9))) 1 (BS (BS LN 6 (LS 10)) 2 (BS LN 4 (LS 8)))) 0
        (BN
          (BN
            (BN (BS LN 9 (BN (BN LN (LS 11)) LN))
              (BN (BS (BS LN 0 (LS 8)) 0 (BS LN 0 (LS 0))) (BS (BS LN 0 (LS 0)) 2 (BS LN 0 (LS 0)))))
            (BN (BN (BS (BS LN 6 (LS 8)) 8 (BS LN 4 (LS 10))) (BN (BS LN 5 (LS 0)) (BS LN 3 (LS 7))))
              (BN (BS (BN LN (LS 8)) 0 LN) (LS 1))))
          LN)),
    some
      (BS (BS (BS (BS LN 7 (LS 11)) 3 (BS LN 5 (LS 9))) 1 (BS (BS LN 6 (LS 10)) 2 (BS LN 4 (LS 8)))) 0
        (BN
          (BN
            (BN (BS (BN (BN LN (LS 8)) LN) 9 (LS 0))
              (BN (BS (BS LN 5 (LS 0)) 8 (BS LN 3 (LS 7))) (BN (BS LN 4 (LS 11)) (BS (LS 8) 2 (LS 6)))))
            (BN (BN (BN (BN LN (LS 1)) LN) LN)
              (BN (BS (BS LN 0 (LS 0)) 0 (BS LN 0 (LS 0))) (BS (BS LN 0 (LS 0)) 10 (BS (LS 8) 0 (LS 0))))))
          LN)),
    some
      (BS (BS (BS (BS LN 7 (LS 11)) 3 (BS LN 5 (LS 9))) 1 (BS (BS LN 6 (LS 10)) 2 (BS (LS 12) 4 (LS 8)))) 0
        (BN
          (BN (BN (BS (LS 8) 9 (BS (LS 2) 4 (LS 0))) (BN (BS (LS 2) 6 (LS 2)) (BS (LS 0) 11 LN)))
            (BN (BN (LS 7) (BS (LS 1) 3 LN)) (BN (BS (LS 2) 5 (LS 0)) (BS (LS 0) 10 (LS 12)))))
          LN)),
    some
      (BS (BS (BS (BS LN 7 (LS 11)) 3 (BS LN 5 (LS 9))) 1 (BS (BS LN 6 (LS 10)) 2 (BS (LS 12) 4 (LS 8)))) 0
        (BN
          (BN (BN (BS (BS (LS 8) 10 (LS 0)) 9 (BS (LS 0) 4 (LS 0))) (BN (BS (LS 12) 6 LN) (LS 2)))
            (BN (BN (BS (LS 8) 7 LN) (BS LN 3 (LS 0))) (BN (BS (LS 0) 5 (LS 8)) (BS (LS 11) 1 (BN LN (LS 8))))))
          LN)),
    some
      (BS (BS (BS (BS LN 7 (LS 11)) 3 (BS LN 5 (LS 9))) 1 (BS (BS LN 6 (LS 10)) 2 (BS (LS 12) 4 (LS 8)))) 0
        (BN
          (BN (BN (BS (BN (LS 0) (LS 8)) 9 (BS (LS 12) 4 (BS LN 2 (LS 2)))) (BN (LS 6) (BS LN 11 (BS LN 0 (LS 2)))))
            (BN (BN (BS (LS 0) 7 (LS 0)) (BS (LS 0) 3 (BS LN 0 (LS 2)))) (BN (LS 5) (BS LN 10 (BN LN (LS 1))))))
          LN)),
    some
      (BS (BS (BS (BS LN 7 (LS 11)) 3 (BS LN 5 (LS 9))) 1 (BS (BS LN 6 (LS 10)) 2 (BS (LS 12) 4 (LS 8)))) 0
        (BN
          (BN
            (BN (BS LN 9 (BS LN 4 (BN LN (LS 0)))) (BN (BS (LS 8) 6 (BS LN 8 (LS 12))) (BS (LS 8) 2 (BS LN 8 (LS 8)))))
            (BN (BN (BN (LS 11) (BS LN 7 (LS 12))) (BS (LS 10) 3 (BS LN 0 (LS 8))))
              (BN (BS LN 5 (BN LN (LS 12))) (BS LN 1 (LS 8)))))
          LN)),
    some
      (BS (BS (BS (BS LN 7 (LS 11)) 3 (BS LN 5 (LS 9))) 1 (BS (BS LN 6 (LS 10)) 2 (BS (LS 12) 4 (LS 8)))) 0
        (BN
          (BN
            (BN (BS (BS LN 0 (BN LN (LS 1))) 9 (LS 4))
              (BN (BN (LS 8) (BS LN 6 (LS 0))) (BS (BS LN 7 (LS 1)) 2 (BS LN 1 (LS 11)))))
            (BN (BN (BN LN (BN LN (LS 12))) (LS 3))
              (BN (BS (LS 0) 5 (BS LN 0 (LS 0))) (BS (BS LN 0 (LS 1)) 10 (BS LN 0 (LS 0))))))
          LN)),
    some
      (BS (BS (BS (BS LN 7 (LS 11)) 3 (BS LN 5 (LS 9))) 1 (BS (BS LN 6 (LS 10)) 2 (BS (LS 12) 4 (LS 8)))) 0
        (BN
          (BN
            (BN (BS (BS (LS 8) 8 (BS LN 8 (LS 8))) 9 (BS (BS LN 8 (LS 12)) 4 (BS LN 8 (LS 8))))
              (BN LN (BS (BN LN (LS 0)) 2 LN)))
            (BN (BN (LS 8) (BS (BN LN (LS 12)) 3 LN))
              (BN (BN (BS LN 7 (LS 12)) (BS LN 5 (LS 11))) (BS (BS LN 6 (LS 8)) 1 (BS LN 0 (LS 10))))))
          LN)),
    some
      (BS (BS (BS (BS LN 7 (LS 11)) 3 (BS LN 5 (LS 9))) 1 (BS (BS LN 6 (LS 10)) 2 (BS (LS 12) 4 (LS 8)))) 0
        (BN
          (BN
            (BN (BS (BS (BS LN 7 (LS 1)) 1 (BS LN 5 (LS 11))) 9 (BN (BS LN 6 (LS 0)) (BS LN 4 (LS 8))))
              (BN (BS (BN LN (LS 1)) 0 LN) (LS 2)))
            (BN (BN (BS (BS LN 0 (LS 1)) 0 (BS LN 0 (LS 0))) (BS (BS LN 0 (LS 0)) 3 (BS LN 0 (LS 0))))
              (BN (BN (BN LN (LS 12)) LN) (LS 10))))
          LN)),
    some
      (BS (BS (BS (BS LN 7 (LS 11)) 3 (BS LN 5 (LS 9))) 1 (BS (BS LN 6 (LS 10)) 2 (BS (LS 12) 4 (LS 8)))) 0
        (BN
          (BN
            (BN (BS (BN (BN LN (LS 0)) LN) 9 LN)
              (BN (BS (BS LN 8 (LS 8)) 8 (BS LN 8 (LS 8))) (BS (BS LN 8 (LS 8)) 2 (BS (LS 12) 8 (LS 8)))))
            (BN (BN (BS (BS LN 6 (LS 8)) 0 (BS LN 4 (LS 10))) (BN (BS LN 5 (LS 11)) (BS (LS 12) 3 (LS 7))))
              (BN (LS 8) (BS LN 1 (BN (LS 12) LN)))))
          LN)),
    some
      (BS (BS (BS (BS LN 7 (LS 11)) 3 (BS LN 5 (LS 9))) 1 (BS (BS LN 6 (LS 10)) 2 (BS (LS 12) 4 (LS 8)))) 0
        (BN
          (BN
            (BN (BS LN 9 (BS LN 0 (BN (LS 1) LN)))
              (BN (BS (BS LN 5 (LS 11)) 1 (BS (LS 1) 3 (LS 7))) (BN (BS LN 4 (LS 8)) (BS (LS 0) 2 (LS 6)))))
            (BN (BN LN (BN LN (BN (LS 12) LN)))
              (BN (BS (BS LN 0 (LS 0)) 0 (BS (LS 1) 0 (LS 0))) (BS (BS LN 0 (LS 0)) 10 (BS (LS 0) 0 (LS 0))))))
          LN)),
    some
      (BS (BS (LS 3) 1 (LS 2)) 0
        (BN
          (BN
            (BN (BS (BN (BS LN 3 (LS 0)) LN) 0 (BS (BS LN 1 (LS 0)) 2 (LS 3)))
              (BN (BS (LS 0) 1 (LS 1)) (BN (LS 2) (BN (LS 0) (LS 0)))))
            (BN (BN (BN (BS LN 0 (LS 0)) (BN LN (LS 1))) (BS (BS LN 0 (LS 2)) 3 (BS (LS 0) 1 LN)))
              (BN (BS (BN LN (LS 1)) 2 LN) (BS LN 4 (BS (LS 3) 2 (LS 0))))))
          (BN (BN (BN (BN LN (LS 9)) LN) (BN LN (BN (BN LN (LS 10)) LN))) (BN LN (BN LN (BN (BS LN 10 (LS 9)) LN)))))),
    some
      (BS (LS 1) 0
        (BN
          (BN
            (BN
              (BN
                (BN (BS (BS (BS LN 6 (LS 4)) 8 (BS (LS 7) 5 (LS 1))) 0 (BN (BS (LS 0) 0 (LS 2)) (BS (LS 4) 0 (LS 0))))
                  (BN (BS (BS LN 0 (LS 7)) 5 (BS (LS 6) 8 (LS 3))) (BS (BS (LS 4) 8 (LS 6)) 1 (BS (LS 6) 0 (LS 1)))))
                (BN (BN (BS (BS LN 12 (LS 3)) 11 (BS (LS 5) 5 (LS 2))) (BN (BS (LS 4) 4 (LS 2)) (BS (LS 5) 10 (LS 0))))
                  (BN (BS (BS LN 0 (LS 2)) 1 (BS (LS 7) 4 (LS 7))) (BN (BS (LS 7) 5 (LS 1)) (BS (LS 3) 0 (LS 2))))))
              (BN
                (BN (BN (BS (BS LN 1 (LS 4)) 7 (BS (LS 7) 5 (LS 1))) (BN (BS (LS 0) 2 (LS 3)) (BS (LS 5) 7 (LS 1))))
                  (BN (BS (LS 0) 3 (BS (LS 5) 6 (LS 5))) (BN (BN (LS 4) (LS 3)) (BS (LS 5) 0 (LS 0)))))
                (BN (BN (BS (BS LN 0 (LS 5)) 10 (BS (LS 5) 7 (LS 1))) (BN (BS (LS 4) 6 (LS 4)) (BS (LS 4) 0 (LS 0))))
                  (BN (BN (BS (LS 4) 1 (LS 4)) (LS 2)) (BS (BS (LS 7) 0 (LS 1)) 1 (BS (LS 3) 0 (LS 4)))))))
            (BN
              (BN
                (BN (BN (BS (BS LN 7 (LS 4)) 8 (BS (LS 6) 5 (LS 1))) (BS (BS (LS 0) 1 (LS 3)) 9 (BS (LS 4) 11 (LS 0))))
                  (BN (BS (BS LN 0 (LS 4)) 4 (BS (LS 6) 7 (LS 4))) (BS (BS (LS 4) 1 (LS 7)) 0 (BS (LS 7) 0 (LS 1)))))
                (BN (BN (BS (BS LN 0 (LS 4)) 0 (BS (LS 5) 7 (LS 2))) (BS (BS (LS 4) 5 (LS 3)) 1 (BS (LS 5) 0 (LS 0))))
                  (BN (BN (BS (LS 1) 1 (LS 2)) (BS (LS 6) 3 (LS 2))) (BN (BS (LS 7) 5 (LS 1)) (BS (LS 3) 0 (LS 3))))))
              (BN
                (BN (BN (BS (BN LN (LS 4)) 8 (BS LN 5 (LS 2))) (BN (BS (LS 4) 3 (LS 3)) (BN (LS 5) (LS 0))))
                  (BN (BS (BS LN 0 (LS 2)) 2 (BS (LS 6) 5 (LS 6))) (BS (BS (LS 7) 11 LN) 9 (BS LN 0 (LS 1)))))
                (BN (BN (BS (BS LN 1 (LS 6)) 6 (BS (LS 6) 7 (LS 2))) (BS (BS (LS 4) 7 (LS 5)) 0 (BS (LS 5) 1 (LS 1))))
                  (BN (BN (BS LN 1 (LS 2)) (BS (LS 4) 1 (LS 0))) (BN (BS (LS 8) 5 (LS 3)) (BS (LS 5) 8 (LS 5))))))))
          (BN (BN (BN LN (BN LN (BN LN (LS 9)))) LN) (BN LN (BN (BN (BN LN (LS 9)) LN) LN))))),
    some (BS (LS 1) 0 (BN (BN (BS (BN LN (LS 1)) 0 (LS 1)) (BN LN (BN (LS 2) (LS 0)))) (BN (BN (LS 9) LN) LN))),
    some (BS (LS 1) 0 (BN (BN (BN (LS 0) LN) (BS LN 0 (LS 1))) (BN LN (BN (LS 9) LN)))),
    some
      (BS (LS 1) 0
        (BN
          (BN (BS (BN (BN LN (LS 1)) (BN (LS 1) (LS 1))) 0 (BS (BN (LS 2) (LS 1)) 2 (BN LN (LS 1))))
            (BN (BS (BN (LS 1) (LS 3)) 1 (BN (LS 1) (LS 1))) (BS (BS (LS 1) 0 (LS 1)) 1 (BS (LS 1) 1 (LS 2)))))
          (BN LN (BN (BN LN (LS 9)) LN))))]

/- HOL4: temp_oracle_cv x = the same value, encoded with from_list, from_option and from_sptree_spt -/
def temp_oracle_cv (x : cv) : cv := from_list (from_option (from_sptree_sptree_spt cv.Num)) temp_oracle

end backend_x64_eval
