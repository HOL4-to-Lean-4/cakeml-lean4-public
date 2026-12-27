import CakeML.Compiler.Backend.BviToData
import CakeML.Prelude.M16Library

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace from_bviProg
open HOL
open bvi (Call If Let LetCall Op Raise Return Tick Var exp)
open bvi_to_data (compile)
open closLang (op)
open dataLang (prog)
open ml_translator (FALSE)

/- HOL4: bvi_to_data_compile_ind ⇔
  ∀P. (∀v119 v120 v121 v122 v123.
         (∀x64_v118_ x63_v117_.
            v123 = x64_v118_::x63_v117_ ⇒
            ∀x62_v116_ x61_v115_.
              (x63_v117_ = [] ⇒
               ∀x52_v20_ x51_v19_ x50_v18_ x49_v32_ x48_v31_ x47_v38_ x46_v44_ x45_v67_ x44_v66_ x43_v65_ x42_v64_
                   x41_v79_ x40_v78_ x39_v98_ x38_v97_ x37_v96_ x36_v95_ x35_v94_ x34_v104_.
                 (x64_v118_ = If x52_v20_ x51_v19_ x50_v18_ ⇒
                  P v119 v120 FALSE v122 [x52_v20_] ∧
                  ∀x12_v16_ x11_v15_.
                    compile v119 v120 FALSE v122 [x52_v20_] = (x12_v16_,x11_v15_) ⇒
                    ∀x10_v14_ x9_v13_.
                      x11_v15_ = (x10_v14_,x9_v13_) ⇒
                      P x9_v13_ v120 v121 v122 [x51_v19_] ∧
                      ∀x8_v11_ x7_v10_.
                        compile x9_v13_ v120 v121 v122 [x51_v19_] = (x8_v11_,x7_v10_) ⇒
                        ∀x6_v9_ x5_v8_. x7_v10_ = (x6_v9_,x5_v8_) ⇒ P x5_v8_ v120 v121 v122 [x50_v18_]) ∧
                 (x64_v118_ = Let x49_v32_ x48_v31_ ⇒
                  P v119 v120 FALSE v122 x49_v32_ ∧
                  ∀x16_v29_ x15_v28_.
                    compile v119 v120 FALSE v122 x49_v32_ = (x16_v29_,x15_v28_) ⇒
                    ∀x14_v27_ x13_v26_.
                      x15_v28_ = (x14_v27_,x13_v26_) ⇒ P x13_v26_ (x14_v27_ ++ v120) v121 v122 [x48_v31_]) ∧
                 (x64_v118_ = Raise x47_v38_ ⇒ P v119 v120 FALSE v122 [x47_v38_]) ∧
                 (x64_v118_ = Tick x46_v44_ ⇒ P v119 v120 v121 v122 [x46_v44_]) ∧
                 (x64_v118_ = Call x45_v67_ x44_v66_ x43_v65_ x42_v64_ ⇒
                  ∀x29_v63_.
                    (x42_v64_ = NONE ⇒ P v119 v120 FALSE v122 x43_v65_) ∧
                    (x42_v64_ = SOME x29_v63_ ⇒
                     P v119 v120 FALSE v122 x43_v65_ ∧
                     ∀x28_v61_ x27_v60_.
                       compile v119 v120 FALSE v122 x43_v65_ = (x28_v61_,x27_v60_) ⇒
                       ∀x26_v59_ x25_v58_.
                         x27_v60_ = (x26_v59_,x25_v58_) ⇒ P (x25_v58_ + 1) (x25_v58_::v120) FALSE v122 [x29_v63_])) ∧
                 (x64_v118_ = Op x41_v79_ x40_v78_ ⇒ P v119 v120 FALSE v122 x40_v78_) ∧
                 (x64_v118_ = LetCall x39_v98_ x38_v97_ x37_v96_ x36_v95_ x35_v94_ ⇒
                  P v119 v120 FALSE v122 x36_v95_ ∧
                  ∀x33_v92_ x32_v91_.
                    compile v119 v120 FALSE v122 x36_v95_ = (x33_v92_,x32_v91_) ⇒
                    ∀x31_v90_ x30_v89_.
                      x32_v91_ = (x31_v90_,x30_v89_) ⇒
                      x35_v94_ ≠ Return (GENLIST Var x39_v98_) ⇒
                      P (x30_v89_ + x39_v98_) (GENLIST ($+ x30_v89_) x39_v98_ ++ v120) v121 v122 [x35_v94_]) ∧
                 (x64_v118_ = Return x34_v104_ ⇒ P v119 v120 FALSE v122 x34_v104_)) ∧
              (x63_v117_ = x62_v116_::x61_v115_ ⇒
               P v119 v120 FALSE v122 [x64_v118_] ∧
               ∀x60_v113_ x59_v112_.
                 compile v119 v120 FALSE v122 [x64_v118_] = (x60_v113_,x59_v112_) ⇒
                 ∀x58_v111_ x57_v110_.
                   x59_v112_ = (x58_v111_,x57_v110_) ⇒
                   P x57_v110_ v120 FALSE (HD x58_v111_::v122) (x62_v116_::x61_v115_))) ⇒
         P v119 v120 v121 v122 v123) ⇒
      ∀v119 v120 v121 v122 v123. P v119 v120 v121 v122 v123 -/
def bvi_to_data_compile_ind : Prop :=
  ∀ (P : Nat → List Nat → Prop → List Nat → List exp → Prop),
    (∀ (v119 : Nat) (v120 : List Nat) (v121 : Prop) (v122 : List Nat) (v123 : List exp),
        (∀ (x64_v118_ : exp) (x63_v117_ : List exp),
            v123 = x64_v118_ :: x63_v117_ →
              ∀ (x62_v116_ : exp) (x61_v115_ : List exp),
                (x63_v117_ = [] →
                    ∀ (x52_v20_ x51_v19_ x50_v18_ : exp) (x49_v32_ : List exp) (x48_v31_ x47_v38_ x46_v44_ : exp)
                      (x45_v67_ : Nat) (x44_v66_ : Option Nat) (x43_v65_ : List exp) (x42_v64_ : Option exp)
                      (x41_v79_ : op) (x40_v78_ : List exp) (x39_v98_ x38_v97_ x37_v96_ : Nat) (x36_v95_ : List exp)
                      (x35_v94_ : exp) (x34_v104_ : List exp),
                      (x64_v118_ = If x52_v20_ x51_v19_ x50_v18_ →
                          P v119 v120 FALSE v122 [x52_v20_] ∧
                            ∀ (x12_v16_ : prog) (x11_v15_ : List Nat × Nat),
                              compile v119 v120 FALSE v122 [x52_v20_] = (x12_v16_, x11_v15_) →
                                ∀ (x10_v14_ : List Nat) (x9_v13_ : Nat),
                                  x11_v15_ = (x10_v14_, x9_v13_) →
                                    P x9_v13_ v120 v121 v122 [x51_v19_] ∧
                                      ∀ (x8_v11_ : prog) (x7_v10_ : List Nat × Nat),
                                        compile x9_v13_ v120 v121 v122 [x51_v19_] = (x8_v11_, x7_v10_) →
                                          ∀ (x6_v9_ : List Nat) (x5_v8_ : Nat),
                                            x7_v10_ = (x6_v9_, x5_v8_) → P x5_v8_ v120 v121 v122 [x50_v18_]) ∧
                        (x64_v118_ = Let x49_v32_ x48_v31_ →
                            P v119 v120 FALSE v122 x49_v32_ ∧
                              ∀ (x16_v29_ : prog) (x15_v28_ : List Nat × Nat),
                                compile v119 v120 FALSE v122 x49_v32_ = (x16_v29_, x15_v28_) →
                                  ∀ (x14_v27_ : List Nat) (x13_v26_ : Nat),
                                    x15_v28_ = (x14_v27_, x13_v26_) →
                                      P x13_v26_ (APPEND x14_v27_ v120) v121 v122 [x48_v31_]) ∧
                          (x64_v118_ = Raise x47_v38_ → P v119 v120 FALSE v122 [x47_v38_]) ∧
                            (x64_v118_ = Tick x46_v44_ → P v119 v120 v121 v122 [x46_v44_]) ∧
                              (x64_v118_ = Call x45_v67_ x44_v66_ x43_v65_ x42_v64_ →
                                  ∀ (x29_v63_ : exp),
                                    (x42_v64_ = none → P v119 v120 FALSE v122 x43_v65_) ∧
                                      (x42_v64_ = some x29_v63_ →
                                        P v119 v120 FALSE v122 x43_v65_ ∧
                                          ∀ (x28_v61_ : prog) (x27_v60_ : List Nat × Nat),
                                            compile v119 v120 FALSE v122 x43_v65_ = (x28_v61_, x27_v60_) →
                                              ∀ (x26_v59_ : List Nat) (x25_v58_ : Nat),
                                                x27_v60_ = (x26_v59_, x25_v58_) →
                                                  P (x25_v58_ + 1) (x25_v58_ :: v120) FALSE v122 [x29_v63_])) ∧
                                (x64_v118_ = Op x41_v79_ x40_v78_ → P v119 v120 FALSE v122 x40_v78_) ∧
                                  (x64_v118_ = LetCall x39_v98_ x38_v97_ x37_v96_ x36_v95_ x35_v94_ →
                                      P v119 v120 FALSE v122 x36_v95_ ∧
                                        ∀ (x33_v92_ : prog) (x32_v91_ : List Nat × Nat),
                                          compile v119 v120 FALSE v122 x36_v95_ = (x33_v92_, x32_v91_) →
                                            ∀ (x31_v90_ : List Nat) (x30_v89_ : Nat),
                                              x32_v91_ = (x31_v90_, x30_v89_) →
                                                ¬x35_v94_ = Return (GENLIST Var x39_v98_) →
                                                  P (x30_v89_ + x39_v98_)
                                                    (APPEND (GENLIST (HAdd.hAdd x30_v89_) x39_v98_) v120) v121 v122
                                                    [x35_v94_]) ∧
                                    (x64_v118_ = Return x34_v104_ → P v119 v120 FALSE v122 x34_v104_)) ∧
                  (x63_v117_ = x62_v116_ :: x61_v115_ →
                    P v119 v120 FALSE v122 [x64_v118_] ∧
                      ∀ (x60_v113_ : prog) (x59_v112_ : List Nat × Nat),
                        compile v119 v120 FALSE v122 [x64_v118_] = (x60_v113_, x59_v112_) →
                          ∀ (x58_v111_ : List Nat) (x57_v110_ : Nat),
                            x59_v112_ = (x58_v111_, x57_v110_) →
                              P x57_v110_ v120 FALSE (HD x58_v111_ :: v122) (x62_v116_ :: x61_v115_))) →
          P v119 v120 v121 v122 v123) →
      ∀ (v119 : Nat) (v120 : List Nat) (v121 : Prop) (v122 : List Nat) (v123 : List exp), P v119 v120 v121 v122 v123

/- HOL4: ∀a0 a1 a2 a3 a4.
    bvi_to_data_compile_side a0 a1 a2 a3 a4 ⇔
    ∀x64_v118_ x63_v117_.
      a4 = x64_v118_::x63_v117_ ⇒
      ∀x62_v116_ x61_v115_.
        (x63_v117_ = [] ⇒
         ∀x52_v20_ x51_v19_ x50_v18_ x49_v32_ x48_v31_ x47_v38_ x46_v44_ x45_v67_ x44_v66_ x43_v65_ x42_v64_ x41_v79_
             x40_v78_ x39_v98_ x38_v97_ x37_v96_ x36_v95_ x35_v94_ x34_v104_.
           (x64_v118_ = If x52_v20_ x51_v19_ x50_v18_ ⇒
            (T ∧ bvi_to_data_compile_side a0 a1 FALSE a3 [x52_v20_]) ∧
            ∀x12_v16_ x11_v15_.
              compile a0 a1 FALSE a3 [x52_v20_] = (x12_v16_,x11_v15_) ⇒
              ∀x10_v14_ x9_v13_.
                x11_v15_ = (x10_v14_,x9_v13_) ⇒
                (T ∧ bvi_to_data_compile_side x9_v13_ a1 a2 a3 [x51_v19_]) ∧
                ∀x8_v11_ x7_v10_.
                  compile x9_v13_ a1 a2 a3 [x51_v19_] = (x8_v11_,x7_v10_) ⇒
                  ∀x6_v9_ x5_v8_.
                    x7_v10_ = (x6_v9_,x5_v8_) ⇒
                    (T ∧ bvi_to_data_compile_side x5_v8_ a1 a2 a3 [x50_v18_]) ∧
                    ∀x4_v6_ x3_v5_.
                      compile x5_v8_ a1 a2 a3 [x50_v18_] = (x4_v6_,x3_v5_) ⇒
                      ∀x2_v4_ x1_v3_.
                        x3_v5_ = (x2_v4_,x1_v3_) ⇒
                        (a2 ⇒ x10_v14_ ≠ []) ∧ (¬a2 ⇒ (x6_v9_ ≠ [] ∧ x2_v4_ ≠ []) ∧ x10_v14_ ≠ [])) ∧
           (x64_v118_ = Let x49_v32_ x48_v31_ ⇒
            (T ∧ bvi_to_data_compile_side a0 a1 FALSE a3 x49_v32_) ∧
            ∀x16_v29_ x15_v28_.
              compile a0 a1 FALSE a3 x49_v32_ = (x16_v29_,x15_v28_) ⇒
              ∀x14_v27_ x13_v26_.
                x15_v28_ = (x14_v27_,x13_v26_) ⇒ T ∧ bvi_to_data_compile_side x13_v26_ (x14_v27_ ++ a1) a2 a3 [x48_v31_]) ∧
           (x64_v118_ = Raise x47_v38_ ⇒
            (T ∧ bvi_to_data_compile_side a0 a1 FALSE a3 [x47_v38_]) ∧
            ∀x20_v36_ x19_v35_.
              compile a0 a1 FALSE a3 [x47_v38_] = (x20_v36_,x19_v35_) ⇒
              ∀x18_v34_ x17_v33_. x19_v35_ = (x18_v34_,x17_v33_) ⇒ x18_v34_ ≠ []) ∧
           (x64_v118_ = Tick x46_v44_ ⇒ T ∧ bvi_to_data_compile_side a0 a1 a2 a3 [x46_v44_]) ∧
           (x64_v118_ = Call x45_v67_ x44_v66_ x43_v65_ x42_v64_ ⇒
            ∀x29_v63_.
              (x42_v64_ = NONE ⇒ T ∧ bvi_to_data_compile_side a0 a1 FALSE a3 x43_v65_) ∧
              (x42_v64_ = SOME x29_v63_ ⇒
               (T ∧ bvi_to_data_compile_side a0 a1 FALSE a3 x43_v65_) ∧
               ∀x28_v61_ x27_v60_.
                 compile a0 a1 FALSE a3 x43_v65_ = (x28_v61_,x27_v60_) ⇒
                 ∀x26_v59_ x25_v58_.
                   x27_v60_ = (x26_v59_,x25_v58_) ⇒
                   (T ∧ bvi_to_data_compile_side (x25_v58_ + 1) (x25_v58_::a1) FALSE a3 [x29_v63_]) ∧
                   ∀x24_v56_ x23_v55_.
                     compile (x25_v58_ + 1) (x25_v58_::a1) FALSE a3 [x29_v63_] = (x24_v56_,x23_v55_) ⇒
                     ∀x22_v54_ x21_v53_. x23_v55_ = (x22_v54_,x21_v53_) ⇒ x22_v54_ ≠ [])) ∧
           (x64_v118_ = Op x41_v79_ x40_v78_ ⇒ T ∧ bvi_to_data_compile_side a0 a1 FALSE a3 x40_v78_) ∧
           (x64_v118_ = LetCall x39_v98_ x38_v97_ x37_v96_ x36_v95_ x35_v94_ ⇒
            (T ∧ bvi_to_data_compile_side a0 a1 FALSE a3 x36_v95_) ∧
            ∀x33_v92_ x32_v91_.
              compile a0 a1 FALSE a3 x36_v95_ = (x33_v92_,x32_v91_) ⇒
              ∀x31_v90_ x30_v89_.
                x32_v91_ = (x31_v90_,x30_v89_) ⇒
                x35_v94_ ≠ Return (GENLIST Var x39_v98_) ⇒
                T ∧
                bvi_to_data_compile_side (x30_v89_ + x39_v98_) (GENLIST ($+ x30_v89_) x39_v98_ ++ a1) a2 a3 [x35_v94_]) ∧
           (x64_v118_ = Return x34_v104_ ⇒ T ∧ bvi_to_data_compile_side a0 a1 FALSE a3 x34_v104_)) ∧
        (x63_v117_ = x62_v116_::x61_v115_ ⇒
         (T ∧ bvi_to_data_compile_side a0 a1 FALSE a3 [x64_v118_]) ∧
         ∀x60_v113_ x59_v112_.
           compile a0 a1 FALSE a3 [x64_v118_] = (x60_v113_,x59_v112_) ⇒
           ∀x58_v111_ x57_v110_.
             x59_v112_ = (x58_v111_,x57_v110_) ⇒
             ((T ∧ bvi_to_data_compile_side x57_v110_ a1 FALSE (HD x58_v111_::a3) (x62_v116_::x61_v115_)) ∧
              x58_v111_ ≠ []) ∧
             ∀x56_v108_ x55_v107_.
               compile x57_v110_ a1 FALSE (HD x58_v111_::a3) (x62_v116_::x61_v115_) = (x56_v108_,x55_v107_) ⇒
               ∀x54_v106_ x53_v105_. x55_v107_ = (x54_v106_,x53_v105_) ⇒ x58_v111_ ≠ []) -/
def bvi_to_data_compile_side : Nat → List Nat → Prop → List Nat → List exp → Prop
  | a0, a1, a2, a3, a4 =>
    ∀ (x64_v118_ : exp) (x63_v117_ : List exp),
      a4 = x64_v118_ :: x63_v117_ →
        ∀ (x62_v116_ : exp) (x61_v115_ : List exp),
          (x63_v117_ = [] →
              ∀ (x52_v20_ x51_v19_ x50_v18_ : exp) (x49_v32_ : List exp) (x48_v31_ x47_v38_ x46_v44_ : exp)
                (x45_v67_ : Nat) (x44_v66_ : Option Nat) (x43_v65_ : List exp) (x42_v64_ : Option exp) (x41_v79_ : op)
                (x40_v78_ : List exp) (x39_v98_ x38_v97_ x37_v96_ : Nat) (x36_v95_ : List exp) (x35_v94_ : exp)
                (x34_v104_ : List exp),
                (x64_v118_ = If x52_v20_ x51_v19_ x50_v18_ →
                    (True ∧ bvi_to_data_compile_side a0 a1 FALSE a3 [x52_v20_]) ∧
                      ∀ (x12_v16_ : prog) (x11_v15_ : List Nat × Nat),
                        compile a0 a1 FALSE a3 [x52_v20_] = (x12_v16_, x11_v15_) →
                          ∀ (x10_v14_ : List Nat) (x9_v13_ : Nat),
                            x11_v15_ = (x10_v14_, x9_v13_) →
                              (True ∧ bvi_to_data_compile_side x9_v13_ a1 a2 a3 [x51_v19_]) ∧
                                ∀ (x8_v11_ : prog) (x7_v10_ : List Nat × Nat),
                                  compile x9_v13_ a1 a2 a3 [x51_v19_] = (x8_v11_, x7_v10_) →
                                    ∀ (x6_v9_ : List Nat) (x5_v8_ : Nat),
                                      x7_v10_ = (x6_v9_, x5_v8_) →
                                        (True ∧ bvi_to_data_compile_side x5_v8_ a1 a2 a3 [x50_v18_]) ∧
                                          ∀ (x4_v6_ : prog) (x3_v5_ : List Nat × Nat),
                                            compile x5_v8_ a1 a2 a3 [x50_v18_] = (x4_v6_, x3_v5_) →
                                              ∀ (x2_v4_ : List Nat) (x1_v3_ : Nat),
                                                x3_v5_ = (x2_v4_, x1_v3_) →
                                                  (a2 → ¬x10_v14_ = []) ∧
                                                    (¬a2 → (¬x6_v9_ = [] ∧ ¬x2_v4_ = []) ∧ ¬x10_v14_ = [])) ∧
                  (x64_v118_ = Let x49_v32_ x48_v31_ →
                      (True ∧ bvi_to_data_compile_side a0 a1 FALSE a3 x49_v32_) ∧
                        ∀ (x16_v29_ : prog) (x15_v28_ : List Nat × Nat),
                          compile a0 a1 FALSE a3 x49_v32_ = (x16_v29_, x15_v28_) →
                            ∀ (x14_v27_ : List Nat) (x13_v26_ : Nat),
                              x15_v28_ = (x14_v27_, x13_v26_) →
                                True ∧ bvi_to_data_compile_side x13_v26_ (APPEND x14_v27_ a1) a2 a3 [x48_v31_]) ∧
                    (x64_v118_ = Raise x47_v38_ →
                        (True ∧ bvi_to_data_compile_side a0 a1 FALSE a3 [x47_v38_]) ∧
                          ∀ (x20_v36_ : prog) (x19_v35_ : List Nat × Nat),
                            compile a0 a1 FALSE a3 [x47_v38_] = (x20_v36_, x19_v35_) →
                              ∀ (x18_v34_ : List Nat) (x17_v33_ : Nat),
                                x19_v35_ = (x18_v34_, x17_v33_) → ¬x18_v34_ = []) ∧
                      (x64_v118_ = Tick x46_v44_ → True ∧ bvi_to_data_compile_side a0 a1 a2 a3 [x46_v44_]) ∧
                        (x64_v118_ = Call x45_v67_ x44_v66_ x43_v65_ x42_v64_ →
                            ∀ (x29_v63_ : exp),
                              (x42_v64_ = none → True ∧ bvi_to_data_compile_side a0 a1 FALSE a3 x43_v65_) ∧
                                (x42_v64_ = some x29_v63_ →
                                  (True ∧ bvi_to_data_compile_side a0 a1 FALSE a3 x43_v65_) ∧
                                    ∀ (x28_v61_ : prog) (x27_v60_ : List Nat × Nat),
                                      compile a0 a1 FALSE a3 x43_v65_ = (x28_v61_, x27_v60_) →
                                        ∀ (x26_v59_ : List Nat) (x25_v58_ : Nat),
                                          x27_v60_ = (x26_v59_, x25_v58_) →
                                            (True ∧
                                                bvi_to_data_compile_side (x25_v58_ + (1 : Nat)) (x25_v58_ :: a1) FALSE a3
                                                  [x29_v63_]) ∧
                                              ∀ (x24_v56_ : prog) (x23_v55_ : List Nat × Nat),
                                                compile (x25_v58_ + (1 : Nat)) (x25_v58_ :: a1) FALSE a3 [x29_v63_] =
                                                    (x24_v56_, x23_v55_) →
                                                  ∀ (x22_v54_ : List Nat) (x21_v53_ : Nat),
                                                    x23_v55_ = (x22_v54_, x21_v53_) → ¬x22_v54_ = [])) ∧
                          (x64_v118_ = Op x41_v79_ x40_v78_ → True ∧ bvi_to_data_compile_side a0 a1 FALSE a3 x40_v78_) ∧
                            (x64_v118_ = LetCall x39_v98_ x38_v97_ x37_v96_ x36_v95_ x35_v94_ →
                                (True ∧ bvi_to_data_compile_side a0 a1 FALSE a3 x36_v95_) ∧
                                  ∀ (x33_v92_ : prog) (x32_v91_ : List Nat × Nat),
                                    compile a0 a1 FALSE a3 x36_v95_ = (x33_v92_, x32_v91_) →
                                      ∀ (x31_v90_ : List Nat) (x30_v89_ : Nat),
                                        x32_v91_ = (x31_v90_, x30_v89_) →
                                          ¬x35_v94_ = Return (GENLIST Var x39_v98_) →
                                            True ∧
                                              bvi_to_data_compile_side (x30_v89_ + x39_v98_)
                                                (APPEND (GENLIST (HAdd.hAdd x30_v89_) x39_v98_) a1) a2 a3 [x35_v94_]) ∧
                              (x64_v118_ = Return x34_v104_ → True ∧ bvi_to_data_compile_side a0 a1 FALSE a3 x34_v104_)) ∧
            (x63_v117_ = x62_v116_ :: x61_v115_ →
              (True ∧ bvi_to_data_compile_side a0 a1 FALSE a3 [x64_v118_]) ∧
                ∀ (x60_v113_ : prog) (x59_v112_ : List Nat × Nat),
                  compile a0 a1 FALSE a3 [x64_v118_] = (x60_v113_, x59_v112_) →
                    ∀ (x58_v111_ : List Nat) (x57_v110_ : Nat),
                      x59_v112_ = (x58_v111_, x57_v110_) →
                        ((True ∧
                              bvi_to_data_compile_side x57_v110_ a1 FALSE (HD x58_v111_ :: a3) (x62_v116_ :: x61_v115_)) ∧
                            ¬x58_v111_ = []) ∧
                          ∀ (x56_v108_ : prog) (x55_v107_ : List Nat × Nat),
                            compile x57_v110_ a1 FALSE (HD x58_v111_ :: a3) (x62_v116_ :: x61_v115_) =
                                (x56_v108_, x55_v107_) →
                              ∀ (x54_v106_ : List Nat) (x53_v105_ : Nat),
                                x55_v107_ = (x54_v106_, x53_v105_) → ¬x58_v111_ = [])
  termination_by _ _ _ _ x => sizeOf x
  decreasing_by all_goals hol_decreasing

end from_bviProg

namespace from_bviProg
open HOL
open bvi (exp)

/- HOL4: b ≠ [] ∧ x ⇔ if b = [] then F else x -/
theorem NOT_NIL_AND_LEMMA {α : Type} (b : List α) (x : Prop) : (¬b = [] ∧ x) = if b = [] then False else x := by
  by_cases h : b = [] <;> simp [h]

/- HOL4: bvi_to_data_compile_ind -/
theorem bvi_to_data_compile_ind_thm : bvi_to_data_compile_ind := by
  set_option maxHeartbeats 2000000 in
  intro P step a b c d e
  induction e using ( _root_.measure (sizeOf : List exp → Nat)).wf.induction generalizing a b c d with
  | h es ih =>
    apply step
    repeat' (first | apply And.intro | intro _ | apply ih)
    all_goals subst_vars <;> simp_wf <;> first | omega | grind [list_sizeOf_pos]

/- HOL4: ∀a b c d e. bvi_to_data_compile_side a b c d e ⇔ T -/
theorem bvi_to_data_compile_side_thm (a : Nat) (b : List Nat) (c : Prop) (d : List Nat) (e : List exp) :
    bvi_to_data_compile_side a b c d e = True := by
  set_option maxHeartbeats 3000000 in
  have ne {n env t live x p vs k} (h : bvi_to_data.compile n env t live [x] = (p, vs, k)) :
      vs ≠ [] := by
    obtain ⟨v, rfl⟩ := bvi_to_data.compile_SING_IMP _ _ _ _ _ _ _ _ h
    simp
  apply eq_true
  induction e using (_root_.measure (sizeOf : List exp → Nat)).wf.induction generalizing a b c d with
  | h es ih =>
    rw [bvi_to_data_compile_side]
    simp only [true_and]
    repeat' (first | apply And.intro | apply ih | intro _)
    all_goals first | (subst_vars; solve_by_elim [ne]) | hol_decreasing

end from_bviProg
