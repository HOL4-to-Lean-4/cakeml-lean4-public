import CakeML.Candle.Prover.CandleKernelProg

namespace Aux.M16PartLA
open HOL
open ml_hol_kernel_funsProg
open ml_prog
open mlstring (implode)

theorem lookupBind {k : mlstring} {x : semanticPrimitives.v}
    {env : «namespace».namespace mlstring mlstring semanticPrimitives.v} :
    «namespace».nsLookup («namespace».nsBind k x env) («namespace».Short k) = some x := by
  cases env
  simp [«namespace».nsBind, «namespace».nsLookup, HOL.ALOOKUP]

theorem mergeLookupRight {e b : semanticPrimitives.sem_env semanticPrimitives.v}
    {k : mlstring.mlstring} {x : Nat × semanticPrimitives.stamp}
    (he : «namespace».nsLookup e.c («namespace».Short k) = none)
    (hb : «namespace».nsLookup b.c («namespace».Short k) = some x) :
    «namespace».nsLookup (ml_prog.merge_env e b).c («namespace».Short k) = some x := by
  simp only [ml_prog.merge_env]
  rw [ml_prog.nsLookup_nsAppend_Short]
  simp [he, hb]

theorem mergeLookupLeft {e b : semanticPrimitives.sem_env semanticPrimitives.v}
    {k : mlstring.mlstring} {x : Nat × semanticPrimitives.stamp}
    (he : «namespace».nsLookup e.c («namespace».Short k) = some x) :
    «namespace».nsLookup (ml_prog.merge_env e b).c («namespace».Short k) = some x := by
  simp only [ml_prog.merge_env]
  rw [ml_prog.nsLookup_nsAppend_Short]
  simp [he]

theorem const_69 :
    «namespace».nsLookup
      (ml_prog.merge_env ml_hol_kernel_funsProg_env_69
        (ml_prog.merge_env ml_hol_kernel_funsProg_env_64
          (ml_prog.merge_env ml_hol_kernel_funsProg_env_52
            (ml_prog.merge_env ml_hol_kernel_funsProg_env_49
              (ml_prog.merge_env ml_hol_kernel_funsProg_env_48
                (ml_prog.merge_env ml_hol_kernel_funsProg_env_41
                  (ml_prog.merge_env ml_hol_kernel_funsProg_env_34
                    (ml_prog.merge_env ml_hol_kernel_funsProg_env_29
                      (ml_prog.merge_env ml_hol_kernel_funsProg_env_26
                        (ml_prog.merge_env ml_hol_kernel_funsProg_env_25
                          (ml_prog.merge_env ml_hol_kernel_funsProg_env_23
                            (ml_prog.merge_env ml_hol_kernel_funsProg_env_20
                              (ml_prog.merge_env ml_prog.empty_env
                                (ml_prog.merge_env ml_hol_kernel_funsProg_env_4 ml_prog.init_env)))))))))))))).c
      («namespace».Short (implode (lit "Const"))) =
      some (2, semanticPrimitives.TypeStamp (implode (lit "Const")) 42 1) := by
  simp +decide [ml_hol_kernel_funsProg_env_69, ml_hol_kernel_funsProg_env_68,
    ml_hol_kernel_funsProg_env_67, ml_hol_kernel_funsProg_env_66, ml_hol_kernel_funsProg_env_65,
    ml_hol_kernel_funsProg_env_64, ml_hol_kernel_funsProg_env_63, ml_hol_kernel_funsProg_env_62,
    ml_hol_kernel_funsProg_env_61, ml_hol_kernel_funsProg_env_60, ml_hol_kernel_funsProg_env_59,
    ml_hol_kernel_funsProg_env_58, ml_hol_kernel_funsProg_env_57, ml_hol_kernel_funsProg_env_56,
    ml_hol_kernel_funsProg_env_55, ml_hol_kernel_funsProg_env_54, ml_hol_kernel_funsProg_env_53,
    ml_hol_kernel_funsProg_env_52, ml_hol_kernel_funsProg_env_51, ml_hol_kernel_funsProg_env_50,
    ml_hol_kernel_funsProg_env_49, ml_hol_kernel_funsProg_env_48, ml_hol_kernel_funsProg_env_47,
    ml_hol_kernel_funsProg_env_46, ml_hol_kernel_funsProg_env_45, ml_hol_kernel_funsProg_env_44,
    ml_hol_kernel_funsProg_env_43, ml_hol_kernel_funsProg_env_42, ml_hol_kernel_funsProg_env_41,
    ml_hol_kernel_funsProg_env_40, ml_hol_kernel_funsProg_env_39, ml_hol_kernel_funsProg_env_38,
    ml_hol_kernel_funsProg_env_37, ml_hol_kernel_funsProg_env_36, ml_hol_kernel_funsProg_env_35,
    ml_hol_kernel_funsProg_env_34, ml_hol_kernel_funsProg_env_33, ml_hol_kernel_funsProg_env_32,
    ml_hol_kernel_funsProg_env_31, ml_hol_kernel_funsProg_env_30, ml_hol_kernel_funsProg_env_29,
    ml_hol_kernel_funsProg_env_28, ml_hol_kernel_funsProg_env_27, ml_hol_kernel_funsProg_env_26,
    ml_hol_kernel_funsProg_env_25, ml_hol_kernel_funsProg_env_24, ml_hol_kernel_funsProg_env_23,
    ml_hol_kernel_funsProg_env_22, ml_hol_kernel_funsProg_env_21, ml_hol_kernel_funsProg_env_20,
    ml_hol_kernel_funsProg_env_19, ml_hol_kernel_funsProg_env_18, ml_hol_kernel_funsProg_env_17,
    ml_hol_kernel_funsProg_env_16, ml_hol_kernel_funsProg_env_15, ml_hol_kernel_funsProg_env_14,
    ml_hol_kernel_funsProg_env_13, ml_hol_kernel_funsProg_env_12, ml_hol_kernel_funsProg_env_11,
    ml_hol_kernel_funsProg_env_10, ml_hol_kernel_funsProg_env_9, ml_hol_kernel_funsProg_env_8,
    ml_hol_kernel_funsProg_env_7, ml_hol_kernel_funsProg_env_6, ml_hol_kernel_funsProg_env_5,
    ml_hol_kernel_funsProg_env_4, ml_hol_kernel_funsProg_env_3, ml_hol_kernel_funsProg_env_2,
    ml_hol_kernel_funsProg_env_1, ml_hol_kernel_funsProg_env_0, ml_hol_kernel_funsProg_env,
    basisProg.basisProg_env_9, basisProg.basisProg_env_8, basisProg.basisProg_env_7,
    basisProg.basisProg_env_6, basisProg.basisProg_env_5, basisProg.basisProg_env_4,
    basisProg.basisProg_env_3, basisProg.basisProg_env_2, basisProg.basisProg_env_1,
    basisProg.basisProg_env_0, ml_prog.merge_env, ml_prog.empty_env, ml_prog.init_env,
    ml_prog.write, ml_prog.write_cons, «namespace».nsEmpty, «namespace».nsLookup,
    «namespace».nsSing, ml_prog.nsLookup_nsAppend_Short, «namespace».nsBind,
    HOL.ALOOKUP, mlstring.mlit, HOL.lit]

end Aux.M16PartLA
