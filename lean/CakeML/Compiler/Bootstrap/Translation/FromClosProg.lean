import CakeML.Compiler.Backend.Bvl
import CakeML.Compiler.Backend.ClosKnown
import CakeML.Prelude.M16Library

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace from_closProg
open HOL
open backend_common (tra)
open closLang (App Call Fn Handle If Let Letrec Op Raise Tick exp op)
open clos_known (free)
open db_vars (db_var_set)
open mlstring (mlstring)

/- HOL4: ∀a0.
    clos_known_free_side a0 ⇔
    ∀x72_v103_ x71_v102_.
      a0 = x72_v103_::x71_v102_ ⇒
      ∀x70_v101_ x69_v100_.
        (x71_v102_ = [] ⇒
         ∀x66_v15_ x65_v14_ x64_v13_ x63_v12_ x62_v24_ x61_v23_ x60_v22_ x59_v29_ x58_v28_ x57_v38_ x56_v37_ x55_v36_
             x54_v43_ x53_v42_ x52_v50_ x51_v49_ x50_v48_ x49_v47_ x48_v60_ x47_v59_ x46_v58_ x45_v57_ x44_v69_ x43_v68_
             x42_v67_ x41_v66_ x40_v65_ x39_v87_ x38_v86_ x37_v85_ x36_v84_ x35_v83_ x34_v93_ x33_v92_ x32_v91_.
           (x72_v103_ = If x66_v15_ x65_v14_ x64_v13_ x63_v12_ ⇒
            (T ∧ clos_known_free_side [x65_v14_]) ∧
            ∀x6_v10_ x5_v9_.
              free [x65_v14_] = (x6_v10_,x5_v9_) ⇒
              (T ∧ clos_known_free_side [x64_v13_]) ∧
              ∀x4_v7_ x3_v6_.
                free [x64_v13_] = (x4_v7_,x3_v6_) ⇒
                (T ∧ clos_known_free_side [x63_v12_]) ∧
                ∀x2_v4_ x1_v3_. free [x63_v12_] = (x2_v4_,x1_v3_) ⇒ (x4_v7_ ≠ [] ∧ x2_v4_ ≠ []) ∧ x6_v10_ ≠ []) ∧
           (x72_v103_ = Let x62_v24_ x61_v23_ x60_v22_ ⇒
            (T ∧ clos_known_free_side x61_v23_) ∧
            ∀x10_v20_ x9_v19_.
              free x61_v23_ = (x10_v20_,x9_v19_) ⇒
              (T ∧ clos_known_free_side [x60_v22_]) ∧
              ∀x8_v17_ x7_v16_. free [x60_v22_] = (x8_v17_,x7_v16_) ⇒ x8_v17_ ≠ []) ∧
           (x72_v103_ = Raise x59_v29_ x58_v28_ ⇒
            (T ∧ clos_known_free_side [x58_v28_]) ∧
            ∀x12_v26_ x11_v25_. free [x58_v28_] = (x12_v26_,x11_v25_) ⇒ x12_v26_ ≠ []) ∧
           (x72_v103_ = Handle x57_v38_ x56_v37_ x55_v36_ ⇒
            (T ∧ clos_known_free_side [x56_v37_]) ∧
            ∀x16_v34_ x15_v33_.
              free [x56_v37_] = (x16_v34_,x15_v33_) ⇒
              (T ∧ clos_known_free_side [x55_v36_]) ∧
              ∀x14_v31_ x13_v30_. free [x55_v36_] = (x14_v31_,x13_v30_) ⇒ x16_v34_ ≠ [] ∧ x14_v31_ ≠ []) ∧
           (x72_v103_ = Tick x54_v43_ x53_v42_ ⇒
            (T ∧ clos_known_free_side [x53_v42_]) ∧
            ∀x18_v40_ x17_v39_. free [x53_v42_] = (x18_v40_,x17_v39_) ⇒ x18_v40_ ≠ []) ∧
           (x72_v103_ = Call x52_v50_ x51_v49_ x50_v48_ x49_v47_ ⇒ T ∧ clos_known_free_side x49_v47_) ∧
           (x72_v103_ = App x48_v60_ x47_v59_ x46_v58_ x45_v57_ ⇒
            (T ∧ clos_known_free_side [x46_v58_]) ∧
            ∀x22_v55_ x21_v54_.
              free [x46_v58_] = (x22_v55_,x21_v54_) ⇒
              (T ∧ clos_known_free_side x45_v57_) ∧
              ∀x20_v52_ x19_v51_. free x45_v57_ = (x20_v52_,x19_v51_) ⇒ x22_v55_ ≠ []) ∧
           (x72_v103_ = Fn x44_v69_ x43_v68_ x42_v67_ x41_v66_ x40_v65_ ⇒
            (T ∧ clos_known_free_side [x40_v65_]) ∧
            ∀x24_v63_ x23_v62_. free [x40_v65_] = (x24_v63_,x23_v62_) ⇒ x24_v63_ ≠ []) ∧
           (x72_v103_ = Letrec x39_v87_ x38_v86_ x37_v85_ x36_v84_ x35_v83_ ⇒
            ((T ∧ clos_known_free_side [x35_v83_]) ∧
             ∀x26_v71_ x25_v70_. free [x35_v83_] = (x26_v71_,x25_v70_) ⇒ x26_v71_ ≠ []) ∧
            ∀x31_v81_.
              MEM x31_v81_ x36_v84_ ⇒
              ∀x30_v80_ x29_v79_.
                x31_v81_ = (x30_v80_,x29_v79_) ⇒
                (T ∧ clos_known_free_side [x29_v79_]) ∧
                ∀x28_v77_ x27_v76_. free [x29_v79_] = (x28_v77_,x27_v76_) ⇒ x28_v77_ ≠ []) ∧
           (x72_v103_ = Op x34_v93_ x33_v92_ x32_v91_ ⇒ T ∧ clos_known_free_side x32_v91_)) ∧
        (x71_v102_ = x70_v101_::x69_v100_ ⇒
         (T ∧ clos_known_free_side [x72_v103_]) ∧
         ∀x68_v98_ x67_v97_. free [x72_v103_] = (x68_v98_,x67_v97_) ⇒ T ∧ clos_known_free_side (x70_v101_::x69_v100_)) -/
def clos_known_free_side : List exp → Prop
  | a0 =>
    ∀ (x72_v103_ : exp) (x71_v102_ : List exp),
      a0 = x72_v103_ :: x71_v102_ →
        ∀ (x70_v101_ : exp) (x69_v100_ : List exp),
          (x71_v102_ = [] →
              ∀ (x66_v15_ : tra) (x65_v14_ x64_v13_ x63_v12_ : exp) (x62_v24_ : tra) (x61_v23_ : List exp)
                (x60_v22_ : exp) (x59_v29_ : tra) (x58_v28_ : exp) (x57_v38_ : tra) (x56_v37_ x55_v36_ : exp)
                (x54_v43_ : tra) (x53_v42_ : exp) (x52_v50_ : tra) (x51_v49_ x50_v48_ : Nat) (x49_v47_ : List exp)
                (x48_v60_ : tra) (x47_v59_ : Option Nat) (x46_v58_ : exp) (x45_v57_ : List exp) (x44_v69_ : mlstring)
                (x43_v68_ : Option Nat) (x42_v67_ : Option (List Nat)) (x41_v66_ : Nat) (x40_v65_ : exp)
                (x39_v87_ : List mlstring) (x38_v86_ : Option Nat) (x37_v85_ : Option (List Nat))
                (x36_v84_ : List (Nat × exp)) (x35_v83_ : exp) (x34_v93_ : tra) (x33_v92_ : op) (x32_v91_ : List exp),
                (x72_v103_ = If x66_v15_ x65_v14_ x64_v13_ x63_v12_ →
                    (True ∧ clos_known_free_side [x65_v14_]) ∧
                      ∀ (x6_v10_ : List exp) (x5_v9_ : db_var_set),
                        free [x65_v14_] = (x6_v10_, x5_v9_) →
                          (True ∧ clos_known_free_side [x64_v13_]) ∧
                            ∀ (x4_v7_ : List exp) (x3_v6_ : db_var_set),
                              free [x64_v13_] = (x4_v7_, x3_v6_) →
                                (True ∧ clos_known_free_side [x63_v12_]) ∧
                                  ∀ (x2_v4_ : List exp) (x1_v3_ : db_var_set),
                                    free [x63_v12_] = (x2_v4_, x1_v3_) → (¬x4_v7_ = [] ∧ ¬x2_v4_ = []) ∧ ¬x6_v10_ = []) ∧
                  (x72_v103_ = Let x62_v24_ x61_v23_ x60_v22_ →
                      (True ∧ clos_known_free_side x61_v23_) ∧
                        ∀ (x10_v20_ : List exp) (x9_v19_ : db_var_set),
                          free x61_v23_ = (x10_v20_, x9_v19_) →
                            (True ∧ clos_known_free_side [x60_v22_]) ∧
                              ∀ (x8_v17_ : List exp) (x7_v16_ : db_var_set),
                                free [x60_v22_] = (x8_v17_, x7_v16_) → ¬x8_v17_ = []) ∧
                    (x72_v103_ = Raise x59_v29_ x58_v28_ →
                        (True ∧ clos_known_free_side [x58_v28_]) ∧
                          ∀ (x12_v26_ : List exp) (x11_v25_ : db_var_set),
                            free [x58_v28_] = (x12_v26_, x11_v25_) → ¬x12_v26_ = []) ∧
                      (x72_v103_ = Handle x57_v38_ x56_v37_ x55_v36_ →
                          (True ∧ clos_known_free_side [x56_v37_]) ∧
                            ∀ (x16_v34_ : List exp) (x15_v33_ : db_var_set),
                              free [x56_v37_] = (x16_v34_, x15_v33_) →
                                (True ∧ clos_known_free_side [x55_v36_]) ∧
                                  ∀ (x14_v31_ : List exp) (x13_v30_ : db_var_set),
                                    free [x55_v36_] = (x14_v31_, x13_v30_) → ¬x16_v34_ = [] ∧ ¬x14_v31_ = []) ∧
                        (x72_v103_ = Tick x54_v43_ x53_v42_ →
                            (True ∧ clos_known_free_side [x53_v42_]) ∧
                              ∀ (x18_v40_ : List exp) (x17_v39_ : db_var_set),
                                free [x53_v42_] = (x18_v40_, x17_v39_) → ¬x18_v40_ = []) ∧
                          (x72_v103_ = Call x52_v50_ x51_v49_ x50_v48_ x49_v47_ → True ∧ clos_known_free_side x49_v47_) ∧
                            (x72_v103_ = App x48_v60_ x47_v59_ x46_v58_ x45_v57_ →
                                (True ∧ clos_known_free_side [x46_v58_]) ∧
                                  ∀ (x22_v55_ : List exp) (x21_v54_ : db_var_set),
                                    free [x46_v58_] = (x22_v55_, x21_v54_) →
                                      (True ∧ clos_known_free_side x45_v57_) ∧
                                        ∀ (x20_v52_ : List exp) (x19_v51_ : db_var_set),
                                          free x45_v57_ = (x20_v52_, x19_v51_) → ¬x22_v55_ = []) ∧
                              (x72_v103_ = Fn x44_v69_ x43_v68_ x42_v67_ x41_v66_ x40_v65_ →
                                  (True ∧ clos_known_free_side [x40_v65_]) ∧
                                    ∀ (x24_v63_ : List exp) (x23_v62_ : db_var_set),
                                      free [x40_v65_] = (x24_v63_, x23_v62_) → ¬x24_v63_ = []) ∧
                                (x72_v103_ = Letrec x39_v87_ x38_v86_ x37_v85_ x36_v84_ x35_v83_ →
                                    ((True ∧ clos_known_free_side [x35_v83_]) ∧
                                        ∀ (x26_v71_ : List exp) (x25_v70_ : db_var_set),
                                          free [x35_v83_] = (x26_v71_, x25_v70_) → ¬x26_v71_ = []) ∧
                                      ∀ (x31_v81_ : Nat × exp),
                                        MEM x31_v81_ x36_v84_ →
                                          ∀ (x30_v80_ : Nat) (x29_v79_ : exp),
                                            x31_v81_ = (x30_v80_, x29_v79_) →
                                              (True ∧ clos_known_free_side [x29_v79_]) ∧
                                                ∀ (x28_v77_ : List exp) (x27_v76_ : db_var_set),
                                                  free [x29_v79_] = (x28_v77_, x27_v76_) → ¬x28_v77_ = []) ∧
                                  (x72_v103_ = Op x34_v93_ x33_v92_ x32_v91_ → True ∧ clos_known_free_side x32_v91_)) ∧
            (x71_v102_ = x70_v101_ :: x69_v100_ →
              (True ∧ clos_known_free_side [x72_v103_]) ∧
                ∀ (x68_v98_ : List exp) (x67_v97_ : db_var_set),
                  free [x72_v103_] = (x68_v98_, x67_v97_) → True ∧ clos_known_free_side (x70_v101_ :: x69_v100_))
  termination_by x => sizeOf x
  decreasing_by all_goals hol_decreasing

end from_closProg

namespace from_closProg
open HOL
open backend_common (tra)
open closLang (App Call Fn Handle If Let Letrec Op Raise Tick op)
open clos_known (get_size_sc_aux)
open ml_translator (sub_check)
open mllist (drop take)
open mlstring (mlstring)

/- HOL4: clos_known_get_size_sc_aux_ind ⇔
  ∀P. (∀v58 v59.
         (∀x46_v57_ x45_v56_.
            v59 = x46_v57_::x45_v56_ ⇒
            ∀x44_v55_ x43_v54_.
              (x45_v56_ = [] ⇒
               ∀x41_v9_ x40_v8_ x39_v7_ x38_v6_ x37_v14_ x36_v13_ x35_v12_ x34_v17_ x33_v16_ x32_v22_ x31_v21_ x30_v20_
                   x29_v24_ x28_v23_ x27_v29_ x26_v28_ x25_v27_ x24_v26_ x23_v35_ x22_v34_ x21_v33_ x20_v32_ x19_v41_
                   x18_v40_ x17_v39_ x16_v38_ x15_v37_ x14_v48_ x13_v47_ x12_v46_ x11_v45_ x10_v44_ x9_v52_ x8_v51_
                   x7_v50_.
                 (x46_v57_ = If x41_v9_ x40_v8_ x39_v7_ x38_v6_ ⇒
                  sub_check v58 1 ≠ 0 ⇒
                  P (sub_check v58 1) [x40_v8_] ∧
                  ∀x2_n_.
                    get_size_sc_aux (sub_check v58 1) [x40_v8_] = SUC x2_n_ ⇒
                    P (SUC x2_n_) [x39_v7_] ∧
                    ∀x1_n'_. get_size_sc_aux (SUC x2_n_) [x39_v7_] = SUC x1_n'_ ⇒ P (SUC x1_n'_) [x38_v6_]) ∧
                 (x46_v57_ = Let x37_v14_ x36_v13_ x35_v12_ ⇒
                  sub_check v58 1 ≠ 0 ⇒
                  P (sub_check v58 1) x36_v13_ ∧
                  ∀x3_n_. get_size_sc_aux (sub_check v58 1) x36_v13_ = SUC x3_n_ ⇒ P (SUC x3_n_) [x35_v12_]) ∧
                 (x46_v57_ = Raise x34_v17_ x33_v16_ ⇒ sub_check v58 1 ≠ 0 ⇒ P (sub_check v58 1) [x33_v16_]) ∧
                 (x46_v57_ = Handle x32_v22_ x31_v21_ x30_v20_ ⇒
                  sub_check v58 1 ≠ 0 ⇒
                  P (sub_check v58 1) [x31_v21_] ∧
                  ∀x4_n_. get_size_sc_aux (sub_check v58 1) [x31_v21_] = SUC x4_n_ ⇒ P (SUC x4_n_) [x30_v20_]) ∧
                 (x46_v57_ = Tick x29_v24_ x28_v23_ ⇒ P v58 [x28_v23_]) ∧
                 (x46_v57_ = Call x27_v29_ x26_v28_ x25_v27_ x24_v26_ ⇒
                  sub_check v58 1 ≠ 0 ⇒
                  P (sub_check v58 1) x24_v26_) ∧
                 (x46_v57_ = App x23_v35_ x22_v34_ x21_v33_ x20_v32_ ⇒
                  sub_check v58 1 ≠ 0 ⇒
                  P (sub_check v58 1) [x21_v33_] ∧
                  ∀x5_n_. get_size_sc_aux (sub_check v58 1) [x21_v33_] = SUC x5_n_ ⇒ P (SUC x5_n_) x20_v32_) ∧
                 (x46_v57_ = Fn x19_v41_ x18_v40_ x17_v39_ x16_v38_ x15_v37_ ⇒
                  sub_check v58 1 ≠ 0 ⇒
                  P (sub_check v58 1) [x15_v37_]) ∧
                 (x46_v57_ = Letrec x14_v48_ x13_v47_ x12_v46_ x11_v45_ x10_v44_ ⇒
                  sub_check v58 1 ≠ 0 ⇒
                  P (sub_check v58 1) (MAP SND x11_v45_) ∧
                  ∀x6_n_. get_size_sc_aux (sub_check v58 1) (MAP SND x11_v45_) = SUC x6_n_ ⇒ P (SUC x6_n_) [x10_v44_]) ∧
                 (x46_v57_ = Op x9_v52_ x8_v51_ x7_v50_ ⇒ sub_check v58 1 ≠ 0 ⇒ P (sub_check v58 1) x7_v50_)) ∧
              (x45_v56_ = x44_v55_::x43_v54_ ⇒
               v58 ≠ 0 ⇒
               P v58 [x46_v57_] ∧
               ∀x42_n_. get_size_sc_aux v58 [x46_v57_] = SUC x42_n_ ⇒ P (SUC x42_n_) (x44_v55_::x43_v54_))) ⇒
         P v58 v59) ⇒
      ∀v58 v59. P v58 v59 -/
def clos_known_get_size_sc_aux_ind : Prop :=
  ∀ (P : Nat → List closLang.exp → Prop),
    (∀ (v58 : Nat) (v59 : List closLang.exp),
        (∀ (x46_v57_ : closLang.exp) (x45_v56_ : List closLang.exp),
            v59 = x46_v57_ :: x45_v56_ →
              ∀ (x44_v55_ : closLang.exp) (x43_v54_ : List closLang.exp),
                (x45_v56_ = [] →
                    ∀ (x41_v9_ : tra) (x40_v8_ x39_v7_ x38_v6_ : closLang.exp) (x37_v14_ : tra)
                      (x36_v13_ : List closLang.exp) (x35_v12_ : closLang.exp) (x34_v17_ : tra)
                      (x33_v16_ : closLang.exp) (x32_v22_ : tra) (x31_v21_ x30_v20_ : closLang.exp) (x29_v24_ : tra)
                      (x28_v23_ : closLang.exp) (x27_v29_ : tra) (x26_v28_ x25_v27_ : Nat)
                      (x24_v26_ : List closLang.exp) (x23_v35_ : tra) (x22_v34_ : Option Nat) (x21_v33_ : closLang.exp)
                      (x20_v32_ : List closLang.exp) (x19_v41_ : mlstring) (x18_v40_ : Option Nat)
                      (x17_v39_ : Option (List Nat)) (x16_v38_ : Nat) (x15_v37_ : closLang.exp)
                      (x14_v48_ : List mlstring) (x13_v47_ : Option Nat) (x12_v46_ : Option (List Nat))
                      (x11_v45_ : List (Nat × closLang.exp)) (x10_v44_ : closLang.exp) (x9_v52_ : tra) (x8_v51_ : op)
                      (x7_v50_ : List closLang.exp),
                      (x46_v57_ = If x41_v9_ x40_v8_ x39_v7_ x38_v6_ →
                          ¬sub_check v58 1 = 0 →
                            P (sub_check v58 1) [x40_v8_] ∧
                              ∀ (x2_n_ : Nat),
                                get_size_sc_aux (sub_check v58 1) [x40_v8_] = Nat.succ x2_n_ →
                                  P (Nat.succ x2_n_) [x39_v7_] ∧
                                    ∀ (x1_n'_ : Nat),
                                      get_size_sc_aux (Nat.succ x2_n_) [x39_v7_] = Nat.succ x1_n'_ →
                                        P (Nat.succ x1_n'_) [x38_v6_]) ∧
                        (x46_v57_ = Let x37_v14_ x36_v13_ x35_v12_ →
                            ¬sub_check v58 1 = 0 →
                              P (sub_check v58 1) x36_v13_ ∧
                                ∀ (x3_n_ : Nat),
                                  get_size_sc_aux (sub_check v58 1) x36_v13_ = Nat.succ x3_n_ →
                                    P (Nat.succ x3_n_) [x35_v12_]) ∧
                          (x46_v57_ = Raise x34_v17_ x33_v16_ → ¬sub_check v58 1 = 0 → P (sub_check v58 1) [x33_v16_]) ∧
                            (x46_v57_ = Handle x32_v22_ x31_v21_ x30_v20_ →
                                ¬sub_check v58 1 = 0 →
                                  P (sub_check v58 1) [x31_v21_] ∧
                                    ∀ (x4_n_ : Nat),
                                      get_size_sc_aux (sub_check v58 1) [x31_v21_] = Nat.succ x4_n_ →
                                        P (Nat.succ x4_n_) [x30_v20_]) ∧
                              (x46_v57_ = Tick x29_v24_ x28_v23_ → P v58 [x28_v23_]) ∧
                                (x46_v57_ = Call x27_v29_ x26_v28_ x25_v27_ x24_v26_ →
                                    ¬sub_check v58 1 = 0 → P (sub_check v58 1) x24_v26_) ∧
                                  (x46_v57_ = App x23_v35_ x22_v34_ x21_v33_ x20_v32_ →
                                      ¬sub_check v58 1 = 0 →
                                        P (sub_check v58 1) [x21_v33_] ∧
                                          ∀ (x5_n_ : Nat),
                                            get_size_sc_aux (sub_check v58 1) [x21_v33_] = Nat.succ x5_n_ →
                                              P (Nat.succ x5_n_) x20_v32_) ∧
                                    (x46_v57_ = Fn x19_v41_ x18_v40_ x17_v39_ x16_v38_ x15_v37_ →
                                        ¬sub_check v58 1 = 0 → P (sub_check v58 1) [x15_v37_]) ∧
                                      (x46_v57_ = Letrec x14_v48_ x13_v47_ x12_v46_ x11_v45_ x10_v44_ →
                                          ¬sub_check v58 1 = 0 →
                                            P (sub_check v58 1) (MAP Prod.snd x11_v45_) ∧
                                              ∀ (x6_n_ : Nat),
                                                get_size_sc_aux (sub_check v58 1) (MAP Prod.snd x11_v45_) =
                                                    Nat.succ x6_n_ →
                                                  P (Nat.succ x6_n_) [x10_v44_]) ∧
                                        (x46_v57_ = Op x9_v52_ x8_v51_ x7_v50_ →
                                          ¬sub_check v58 1 = 0 → P (sub_check v58 1) x7_v50_)) ∧
                  (x45_v56_ = x44_v55_ :: x43_v54_ →
                    ¬v58 = 0 →
                      P v58 [x46_v57_] ∧
                        ∀ (x42_n_ : Nat),
                          get_size_sc_aux v58 [x46_v57_] = Nat.succ x42_n_ →
                            P (Nat.succ x42_n_) (x44_v55_ :: x43_v54_))) →
          P v58 v59) →
      ∀ (v58 : Nat) (v59 : List closLang.exp), P v58 v59

/- HOL4: bvl_jump_jumplist_ind ⇔
  ∀P. (∀v6 v7.
         (∀x1_n_.
            LENGTH v7 = SUC x1_n_ ⇒
            SUC x1_n_ ≠ 1 ⇒
            P (v6 + SUC x1_n_ DIV 2) (drop v7 (SUC x1_n_ DIV 2)) ∧ P v6 (take v7 (SUC x1_n_ DIV 2))) ⇒
         P v6 v7) ⇒
      ∀v6 v7. P v6 v7 -/
def bvl_jump_jumplist_ind : Prop :=
  ∀ (P : Nat → List bvl.exp → Prop),
    (∀ (v6 : Nat) (v7 : List bvl.exp),
        (∀ (x1_n_ : Nat),
            LENGTH v7 = Nat.succ x1_n_ →
              ¬Nat.succ x1_n_ = 1 →
                P (v6 + Nat.succ x1_n_ / 2) (drop v7 (Nat.succ x1_n_ / 2)) ∧ P v6 (take v7 (Nat.succ x1_n_ / 2))) →
          P v6 v7) →
      ∀ (v6 : Nat) (v7 : List bvl.exp), P v6 v7

end from_closProg

namespace from_closProg
open HOL
open closLang (exp)

/- HOL4: b ≠ [] ∧ x ⇔ if b = [] then F else x -/
theorem NOT_NIL_AND_LEMMA {α : Type} (b : List α) (x : Prop) : (¬b = [] ∧ x) = if b = [] then False else x := by
  by_cases h : b = [] <;> simp [h]

/- HOL4: ∀x. Num x = if 0 ≤ x then Num (ABS x) else Num x -/
theorem num_abs_intro (x : Int) : Num x = if int_of_num 0 ≤ x then Num (ABS x) else Num x := by
  split
  · rename_i h
    rw [ABS, if_neg (by change (0:Int) ≤ x at h; omega)]
  · rfl

/- HOL4: ∀x. clos_known_free_side x -/
theorem clos_known_free_side_thm (x : List exp) : clos_known_free_side x := by
  have nonempty (e : exp) (l v) (h : clos_known.free [e] = (l, v)) : l ≠ [] := by
    simp [clos_known.free] at h
    exact h.1 ▸ List.cons_ne_nil _ _
  induction x using WellFounded.induction (_root_.measure (fun xs : List exp => sizeOf xs)).wf with
  | h x ih =>
    rw [clos_known_free_side]
    repeat' first | apply And.intro | exact True.intro | (refine ih _ ?_) | (apply nonempty <;> assumption) | intro
    all_goals subst_vars
    all_goals hol_decreasing

/- HOL4: clos_known_get_size_sc_aux_ind -/
theorem clos_known_get_size_sc_aux_ind_thm : clos_known_get_size_sc_aux_ind := by
  intro P step n xs
  induction xs using WellFounded.induction (_root_.measure (fun l : List exp => sizeOf l)).wf generalizing n with
  | h xs ih =>
    have smaller (ys : List exp) (k : Nat) (h : sizeOf ys < sizeOf xs) : P k ys := ih ys h k
    apply step
    repeat' first | apply And.intro | apply smaller | intro
    all_goals subst_vars
    all_goals
      first
      | apply Nat.lt_of_le_of_lt (map_snd_sizeOf _)
      | skip
    all_goals simp_wf
    all_goals first | omega | grind only [list_sizeOf_pos]

/- HOL4: bvl_jump_jumplist_ind -/
theorem bvl_jump_jumplist_ind_thm : bvl_jump_jumplist_ind := by
  intro P step n xs
  induction xs using WellFounded.induction (_root_.measure List.length).wf generalizing n with
  | h xs ih =>
    apply step
    intro m hlen hn
    change xs.length = m + 1 at hlen
    have shorter (ys : List bvl.exp) (k : Nat) (h : ys.length < xs.length) : P k ys := ih ys h k
    constructor <;> apply shorter <;> simp [mllist.drop, mllist.take, DROP, TAKE, hlen] <;> omega

end from_closProg
