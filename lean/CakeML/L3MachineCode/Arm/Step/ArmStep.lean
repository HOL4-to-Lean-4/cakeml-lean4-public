import CakeML.L3MachineCode.Arm.Model.Arm

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace arm_step
open HOL
open arm (Next RName arm_state exception)

/- HOL4: ∀s0. NextStateARM s0 = (let s1 = Next s0 in if s1.exception = NoException then SOME s1 else NONE) -/
def NextStateARM (s0 : arm_state) : Option arm_state :=
  let s1 := Next s0;
  if arm_state.exception s1 = exception.NoException then some s1 else none

/- HOL4: ∀m. GoodMode m ⇔ m ∈ {16w; 17w; 18w; 19w; 23w; 27w; 31w} -/
def GoodMode (m : word (Fin 5)) : Prop :=
  IN m
    (INSERT (n2w 16)
      (INSERT (n2w 17) (INSERT (n2w 18) (INSERT (n2w 19) (INSERT (n2w 23) (INSERT (n2w 27) (INSERT (n2w 31) EMPTY)))))))

/- HOL4: ∀m n.
    R_mode m n =
    case (m,n) of
      (v2,0w) => RName_0usr
    | (v2,1w) => RName_1usr
    | (v2,2w) => RName_2usr
    | (v2,3w) => RName_3usr
    | (v2,4w) => RName_4usr
    | (v2,5w) => RName_5usr
    | (v2,6w) => RName_6usr
    | (v2,7w) => RName_7usr
    | (17w,8w) => RName_8fiq
    | (v21,8w) => RName_8usr
    | (17w,9w) => RName_9fiq
    | (v24,9w) => RName_9usr
    | (17w,10w) => RName_10fiq
    | (v27,10w) => RName_10usr
    | (17w,11w) => RName_11fiq
    | (v30,11w) => RName_11usr
    | (17w,12w) => RName_12fiq
    | (v33,12w) => RName_12usr
    | (17w,13w) => RName_SPfiq
    | (18w,13w) => RName_SPirq
    | (19w,13w) => RName_SPsvc
    | (22w,13w) => RName_SPmon
    | (23w,13w) => RName_SPabt
    | (26w,13w) => RName_SPhyp
    | (27w,13w) => RName_SPund
    | (v36,13w) => RName_SPusr
    | (17w,14w) => RName_LRfiq
    | (18w,14w) => RName_LRirq
    | (19w,14w) => RName_LRsvc
    | (22w,14w) => RName_LRmon
    | (23w,14w) => RName_LRabt
    | (27w,14w) => RName_LRund
    | (v45,14w) => RName_LRusr
    | (v2,v4) => RName_PC -/
def R_mode (m : word (Fin 5)) (n : word (Fin 4)) : RName :=
  match (m, n) with
  | (v2, v3) =>
    if v3 = n2w 0 then RName.RName_0usr
    else
      if v3 = n2w 1 then RName.RName_1usr
      else
        if v3 = n2w 2 then RName.RName_2usr
        else
          if v3 = n2w 3 then RName.RName_3usr
          else
            if v3 = n2w 4 then RName.RName_4usr
            else
              if v3 = n2w 5 then RName.RName_5usr
              else
                if v3 = n2w 6 then RName.RName_6usr
                else
                  if v3 = n2w 7 then RName.RName_7usr
                  else
                    if v3 = n2w 8 then if v2 = n2w 17 then RName.RName_8fiq else RName.RName_8usr
                    else
                      if v3 = n2w 9 then if v2 = n2w 17 then RName.RName_9fiq else RName.RName_9usr
                      else
                        if v3 = n2w 10 then if v2 = n2w 17 then RName.RName_10fiq else RName.RName_10usr
                        else
                          if v3 = n2w 11 then if v2 = n2w 17 then RName.RName_11fiq else RName.RName_11usr
                          else
                            if v3 = n2w 12 then if v2 = n2w 17 then RName.RName_12fiq else RName.RName_12usr
                            else
                              if v3 = n2w 13 then
                                if v2 = n2w 17 then RName.RName_SPfiq
                                else
                                  if v2 = n2w 18 then RName.RName_SPirq
                                  else
                                    if v2 = n2w 19 then RName.RName_SPsvc
                                    else
                                      if v2 = n2w 22 then RName.RName_SPmon
                                      else
                                        if v2 = n2w 23 then RName.RName_SPabt
                                        else
                                          if v2 = n2w 26 then RName.RName_SPhyp
                                          else if v2 = n2w 27 then RName.RName_SPund else RName.RName_SPusr
                              else
                                if v3 = n2w 14 then
                                  if v2 = n2w 17 then RName.RName_LRfiq
                                  else
                                    if v2 = n2w 18 then RName.RName_LRirq
                                    else
                                      if v2 = n2w 19 then RName.RName_LRsvc
                                      else
                                        if v2 = n2w 22 then RName.RName_LRmon
                                        else
                                          if v2 = n2w 23 then RName.RName_LRabt
                                          else if v2 = n2w 27 then RName.RName_LRund else RName.RName_LRusr
                                else RName.RName_PC

end arm_step
