import CakeML.Compiler.Backend.BviTmc
import CakeML.Compiler.Backend.BvlInline
import CakeML.Prelude.M16Library

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace from_bvlProg
open HOL
open bvl (Call Handle If Let Op Raise Tick exp)
open bvl_const (dest_simple)
open bvl_inline (remove_ticks tick_compile_prog)
open closLang (BlockOp El GreaterEq IntOp LessEq MemOp Mult block_op int_op mem_op op)

/- HOL4: ∀v89.
    bvl_const_smartop2_side v89 ⇔
    ∀v88 v87.
      v89 = (v88,v87) ⇒
      ∀v86 v85.
        ((v87 = (v86,v85) ∧ v88 ≠ IntOp Add) ∧ v88 ≠ IntOp Sub) ∧ v88 ≠ IntOp Mult ⇒
        ((v88 ≠ IntOp Div ∧ v88 ≠ IntOp Mod ∧ v88 ≠ IntOp Less ∧ v88 ≠ IntOp LessEq ∧ v88 ≠ IntOp Greater ∧
          v88 ≠ IntOp GreaterEq) ∧ v88 ≠ BlockOp Equal) ∧ v88 = MemOp El ⇒
        ∀v17. dest_simple v86 = SOME v17 ∧ ¬(v17 < 0) ⇒ 0 ≤ v17 -/
def bvl_const_smartop2_side (v89 : op × exp × exp) : Prop :=
  ∀ (v88 : op) (v87 : exp × exp),
    v89 = (v88, v87) →
      ∀ (v86 v85 : exp),
        ((v87 = (v86, v85) ∧ ¬v88 = IntOp int_op.Add) ∧ ¬v88 = IntOp int_op.Sub) ∧ ¬v88 = IntOp Mult →
          ((¬v88 = IntOp int_op.Div ∧
                  ¬v88 = IntOp int_op.Mod ∧
                    ¬v88 = IntOp closLang.Less ∧
                      ¬v88 = IntOp LessEq ∧ ¬v88 = IntOp closLang.Greater ∧ ¬v88 = IntOp GreaterEq) ∧
                ¬v88 = BlockOp closLang.Equal) ∧
              v88 = MemOp El →
            ∀ (v17 : Int), dest_simple v86 = some v17 ∧ ¬v17 < int_of_num 0 → int_of_num 0 ≤ v17

/- HOL4: ∀a0.
    bvl_inline_remove_ticks_side a0 ⇔
    ∀x18_v21_ x17_v20_.
      a0 = x18_v21_::x17_v20_ ⇒
      ∀x16_v19_ x15_v18_.
        (x17_v20_ = [] ⇒
         ∀x14_v4_ x13_v3_ x12_v2_ x11_v6_ x10_v5_ x9_v7_ x8_v9_ x7_v8_ x6_v10_ x5_v13_ x4_v12_ x3_v11_ x2_v17_ x1_v16_.
           (x18_v21_ = If x14_v4_ x13_v3_ x12_v2_ ⇒
            (((((((T ∧ T) ∧ T) ∧ remove_ticks [x14_v4_] ≠ []) ∧ remove_ticks [x13_v3_] ≠ []) ∧
               remove_ticks [x12_v2_] ≠ []) ∧ bvl_inline_remove_ticks_side [x14_v4_]) ∧
             bvl_inline_remove_ticks_side [x13_v3_]) ∧ bvl_inline_remove_ticks_side [x12_v2_]) ∧
           (x18_v21_ = Let x11_v6_ x10_v5_ ⇒
            (((T ∧ T) ∧ remove_ticks [x10_v5_] ≠ []) ∧ bvl_inline_remove_ticks_side [x10_v5_]) ∧
            bvl_inline_remove_ticks_side x11_v6_) ∧
           (x18_v21_ = Raise x9_v7_ ⇒ (T ∧ remove_ticks [x9_v7_] ≠ []) ∧ bvl_inline_remove_ticks_side [x9_v7_]) ∧
           (x18_v21_ = Handle x8_v9_ x7_v8_ ⇒
            ((((T ∧ T) ∧ remove_ticks [x8_v9_] ≠ []) ∧ remove_ticks [x7_v8_] ≠ []) ∧
             bvl_inline_remove_ticks_side [x8_v9_]) ∧ bvl_inline_remove_ticks_side [x7_v8_]) ∧
           (x18_v21_ = Tick x6_v10_ ⇒ T ∧ bvl_inline_remove_ticks_side [x6_v10_]) ∧
           (x18_v21_ = Call x5_v13_ x4_v12_ x3_v11_ ⇒ T ∧ bvl_inline_remove_ticks_side x3_v11_) ∧
           (x18_v21_ = Op x2_v17_ x1_v16_ ⇒ T ∧ bvl_inline_remove_ticks_side x1_v16_)) ∧
        (x17_v20_ = x16_v19_::x15_v18_ ⇒
         (((T ∧ T) ∧ remove_ticks [x18_v21_] ≠ []) ∧ bvl_inline_remove_ticks_side [x18_v21_]) ∧
         bvl_inline_remove_ticks_side (x16_v19_::x15_v18_)) -/
def bvl_inline_remove_ticks_side : List exp → Prop
  | a0 =>
    ∀ (x18_v21_ : exp) (x17_v20_ : List exp),
      a0 = x18_v21_ :: x17_v20_ →
        ∀ (x16_v19_ : exp) (x15_v18_ : List exp),
          (x17_v20_ = [] →
              ∀ (x14_v4_ x13_v3_ x12_v2_ : exp) (x11_v6_ : List exp) (x10_v5_ x9_v7_ x8_v9_ x7_v8_ x6_v10_ : exp)
                (x5_v13_ : Nat) (x4_v12_ : Option Nat) (x3_v11_ : List exp) (x2_v17_ : op) (x1_v16_ : List exp),
                (x18_v21_ = If x14_v4_ x13_v3_ x12_v2_ →
                    (((((((True ∧ True) ∧ True) ∧ ¬remove_ticks [x14_v4_] = []) ∧ ¬remove_ticks [x13_v3_] = []) ∧
                            ¬remove_ticks [x12_v2_] = []) ∧
                          bvl_inline_remove_ticks_side [x14_v4_]) ∧
                        bvl_inline_remove_ticks_side [x13_v3_]) ∧
                      bvl_inline_remove_ticks_side [x12_v2_]) ∧
                  (x18_v21_ = Let x11_v6_ x10_v5_ →
                      (((True ∧ True) ∧ ¬remove_ticks [x10_v5_] = []) ∧ bvl_inline_remove_ticks_side [x10_v5_]) ∧
                        bvl_inline_remove_ticks_side x11_v6_) ∧
                    (x18_v21_ = Raise x9_v7_ →
                        (True ∧ ¬remove_ticks [x9_v7_] = []) ∧ bvl_inline_remove_ticks_side [x9_v7_]) ∧
                      (x18_v21_ = Handle x8_v9_ x7_v8_ →
                          ((((True ∧ True) ∧ ¬remove_ticks [x8_v9_] = []) ∧ ¬remove_ticks [x7_v8_] = []) ∧
                              bvl_inline_remove_ticks_side [x8_v9_]) ∧
                            bvl_inline_remove_ticks_side [x7_v8_]) ∧
                        (x18_v21_ = Tick x6_v10_ → True ∧ bvl_inline_remove_ticks_side [x6_v10_]) ∧
                          (x18_v21_ = Call x5_v13_ x4_v12_ x3_v11_ → True ∧ bvl_inline_remove_ticks_side x3_v11_) ∧
                            (x18_v21_ = Op x2_v17_ x1_v16_ → True ∧ bvl_inline_remove_ticks_side x1_v16_)) ∧
            (x17_v20_ = x16_v19_ :: x15_v18_ →
              (((True ∧ True) ∧ ¬remove_ticks [x18_v21_] = []) ∧ bvl_inline_remove_ticks_side [x18_v21_]) ∧
                bvl_inline_remove_ticks_side (x16_v19_ :: x15_v18_))
  termination_by x => sizeOf x
  decreasing_by all_goals hol_decreasing

/- HOL4: ∀v8 v7 v9.
    bvl_inline_optimise_side v8 v7 v9 ⇔
    ∀v6 v5. v9 = (v6,v5) ⇒ ∀v4 v3. v5 = (v4,v3) ⇒ ∀v2 v1. v3 = (v2,v1) ⇒ remove_ticks [v2] ≠ [] -/
def bvl_inline_optimise_side {α β : Type} (v8 : Prop) (v7 : Nat) (v9 : α × Nat × exp × β) : Prop :=
  ∀ (v6 : α) (v5 : Nat × exp × β),
    v9 = (v6, v5) →
      ∀ (v4 : Nat) (v3 : exp × β), v5 = (v4, v3) → ∀ (v2 : exp) (v1 : β), v3 = (v2, v1) → ¬remove_ticks [v2] = []

/- HOL4: ∀v6 v8 v5 v4 v7.
    bvl_inline_compile_inc_side v6 v8 v5 v4 v7 ⇔
    ∀v2 v1.
      tick_compile_prog v6 v4 v7 = (v2,v1) ⇒
      ∀ $var$(%%genvar%%19441). bvl_inline_optimise_side v8 v5 $var$(%%genvar%%19441) -/
def bvl_inline_compile_inc_side {α : Type} (v6 : Nat) (v8 : Prop) (v5 : Nat) (v4 : spt (Nat × exp)) (v7 : List (Nat × Nat × exp × α)) : Prop :=
  ∀ (v2 : spt (Nat × exp)) (v1 : List (Nat × Nat × exp × α)),
    tick_compile_prog v6 v4 v7 = (v2, v1) →
      ∀ («%%genvar%%19441» : Nat × Nat × exp × α), bvl_inline_optimise_side v8 v5 «%%genvar%%19441»

/- HOL4: ∀v2 v4 v1 v3. bvl_inline_compile_prog_side v2 v4 v1 v3 ⇔ bvl_inline_compile_inc_side v2 v4 v1 LN v3 -/
def bvl_inline_compile_prog_side {α : Type} (v2 : Nat) (v4 : Prop) (v1 : Nat) (v3 : List (Nat × Nat × exp × α)) : Prop :=
  bvl_inline_compile_inc_side v2 v4 v1 LN v3

end from_bvlProg

namespace from_bvlProg
open HOL
open bvi (Var)
open bvi_tmc (subst)
open bvl (Call Handle If Let Raise Tick)
open bvl_inline (is_small_aux)
open closLang (op)
open ml_translator (sub_check)

/- HOL4: bvl_inline_is_small_aux_ind ⇔
  ∀P. (∀v33 v34.
         (∀x23_v32_ x22_v31_.
            v34 = x23_v32_::x22_v31_ ⇒
            ∀x21_v30_ x20_v29_.
              (x22_v31_ = [] ⇒
               ∀x18_v7_ x17_v6_ x16_v5_ x15_v11_ x14_v10_ x13_v13_ x12_v17_ x11_v16_ x10_v18_ x9_v22_ x8_v21_ x7_v20_
                   x6_v27_ x5_v26_.
                 (x23_v32_ = If x18_v7_ x17_v6_ x16_v5_ ⇒
                  sub_check v33 1 ≠ 0 ⇒
                  P (sub_check v33 1) [x18_v7_] ∧
                  ∀x2_n_.
                    is_small_aux (sub_check v33 1) [x18_v7_] = SUC x2_n_ ⇒
                    P (SUC x2_n_) [x17_v6_] ∧
                    ∀x1_n'_. is_small_aux (SUC x2_n_) [x17_v6_] = SUC x1_n'_ ⇒ P (SUC x1_n'_) [x16_v5_]) ∧
                 (x23_v32_ = Let x15_v11_ x14_v10_ ⇒
                  sub_check v33 1 ≠ 0 ⇒
                  P (sub_check v33 1) x15_v11_ ∧
                  ∀x3_n_. is_small_aux (sub_check v33 1) x15_v11_ = SUC x3_n_ ⇒ P (SUC x3_n_) [x14_v10_]) ∧
                 (x23_v32_ = Raise x13_v13_ ⇒ sub_check v33 1 ≠ 0 ⇒ P (sub_check v33 1) [x13_v13_]) ∧
                 (x23_v32_ = Handle x12_v17_ x11_v16_ ⇒
                  sub_check v33 1 ≠ 0 ⇒
                  P (sub_check v33 1) [x12_v17_] ∧
                  ∀x4_n_. is_small_aux (sub_check v33 1) [x12_v17_] = SUC x4_n_ ⇒ P (SUC x4_n_) [x11_v16_]) ∧
                 (x23_v32_ = Tick x10_v18_ ⇒ P v33 [x10_v18_]) ∧
                 (x23_v32_ = Call x9_v22_ x8_v21_ x7_v20_ ⇒ sub_check v33 1 ≠ 0 ⇒ P (sub_check v33 1) x7_v20_) ∧
                 (x23_v32_ = Op x6_v27_ x5_v26_ ⇒ sub_check v33 1 ≠ 0 ⇒ P (sub_check v33 1) x5_v26_)) ∧
              (x22_v31_ = x21_v30_::x20_v29_ ⇒
               v33 ≠ 0 ⇒
               P v33 [x23_v32_] ∧
               ∀x19_n_. is_small_aux v33 [x23_v32_] = SUC x19_n_ ⇒ P (SUC x19_n_) (x21_v30_::x20_v29_))) ⇒
         P v33 v34) ⇒
      ∀v33 v34. P v33 v34 -/
def bvl_inline_is_small_aux_ind : Prop :=
  ∀ (P : Nat → List bvl.exp → Prop),
    (∀ (v33 : Nat) (v34 : List bvl.exp),
        (∀ (x23_v32_ : bvl.exp) (x22_v31_ : List bvl.exp),
            v34 = x23_v32_ :: x22_v31_ →
              ∀ (x21_v30_ : bvl.exp) (x20_v29_ : List bvl.exp),
                (x22_v31_ = [] →
                    ∀ (x18_v7_ x17_v6_ x16_v5_ : bvl.exp) (x15_v11_ : List bvl.exp)
                      (x14_v10_ x13_v13_ x12_v17_ x11_v16_ x10_v18_ : bvl.exp) (x9_v22_ : Nat) (x8_v21_ : Option Nat)
                      (x7_v20_ : List bvl.exp) (x6_v27_ : op) (x5_v26_ : List bvl.exp),
                      (x23_v32_ = If x18_v7_ x17_v6_ x16_v5_ →
                          ¬sub_check v33 1 = 0 →
                            P (sub_check v33 1) [x18_v7_] ∧
                              ∀ (x2_n_ : Nat),
                                is_small_aux (sub_check v33 1) [x18_v7_] = Nat.succ x2_n_ →
                                  P (Nat.succ x2_n_) [x17_v6_] ∧
                                    ∀ (x1_n'_ : Nat),
                                      is_small_aux (Nat.succ x2_n_) [x17_v6_] = Nat.succ x1_n'_ →
                                        P (Nat.succ x1_n'_) [x16_v5_]) ∧
                        (x23_v32_ = Let x15_v11_ x14_v10_ →
                            ¬sub_check v33 1 = 0 →
                              P (sub_check v33 1) x15_v11_ ∧
                                ∀ (x3_n_ : Nat),
                                  is_small_aux (sub_check v33 1) x15_v11_ = Nat.succ x3_n_ →
                                    P (Nat.succ x3_n_) [x14_v10_]) ∧
                          (x23_v32_ = Raise x13_v13_ → ¬sub_check v33 1 = 0 → P (sub_check v33 1) [x13_v13_]) ∧
                            (x23_v32_ = Handle x12_v17_ x11_v16_ →
                                ¬sub_check v33 1 = 0 →
                                  P (sub_check v33 1) [x12_v17_] ∧
                                    ∀ (x4_n_ : Nat),
                                      is_small_aux (sub_check v33 1) [x12_v17_] = Nat.succ x4_n_ →
                                        P (Nat.succ x4_n_) [x11_v16_]) ∧
                              (x23_v32_ = Tick x10_v18_ → P v33 [x10_v18_]) ∧
                                (x23_v32_ = Call x9_v22_ x8_v21_ x7_v20_ →
                                    ¬sub_check v33 1 = 0 → P (sub_check v33 1) x7_v20_) ∧
                                  (x23_v32_ = bvl.Op x6_v27_ x5_v26_ →
                                    ¬sub_check v33 1 = 0 → P (sub_check v33 1) x5_v26_)) ∧
                  (x22_v31_ = x21_v30_ :: x20_v29_ →
                    ¬v33 = 0 →
                      P v33 [x23_v32_] ∧
                        ∀ (x19_n_ : Nat),
                          is_small_aux v33 [x23_v32_] = Nat.succ x19_n_ → P (Nat.succ x19_n_) (x21_v30_ :: x20_v29_))) →
          P v33 v34) →
      ∀ (v33 : Nat) (v34 : List bvl.exp), P v33 v34

/- HOL4: (∀a0 a1.
     bvi_tmc_subst_side a0 a1 ⇔
     ∀x3_v2_ x2_v20_ x1_v19_.
       (a1 = Var x3_v2_ ⇒ LLOOKUP a0 x3_v2_ = NONE ⇒ LENGTH a0 ≤ x3_v2_) ∧
       (a1 = Op x2_v20_ x1_v19_ ⇒ T ∧ bvi_tmc_substs_side a0 x1_v19_)) ∧
  ∀a2 a3.
    bvi_tmc_substs_side a2 a3 ⇔
    ∀x5_v8_ x4_v7_.
      a3 = x5_v8_::x4_v7_ ⇒
      ∀x3_v6_.
        (T ∧ bvi_tmc_subst_side a2 x5_v8_) ∧
        (subst a2 x5_v8_ = SOME x3_v6_ ⇒ ∀x2_v5_ x1_v4_. x3_v6_ = (x2_v5_,x1_v4_) ⇒ T ∧ bvi_tmc_substs_side a2 x4_v7_) -/
mutual
def bvi_tmc_subst_side (a0 : List bvi.exp) (a1 : bvi.exp) : Prop :=
  ∀ (x3_v2_ : Nat) (x2_v20_ : op) (x1_v19_ : List bvi.exp),
    (a1 = Var x3_v2_ → oEL x3_v2_ a0 = none → LENGTH a0 ≤ x3_v2_) ∧
      (a1 = bvi.Op x2_v20_ x1_v19_ → True ∧ bvi_tmc_substs_side a0 x1_v19_)
def bvi_tmc_substs_side (a2 : List bvi.exp) (a3 : List bvi.exp) : Prop :=
  ∀ (x5_v8_ : bvi.exp) (x4_v7_ : List bvi.exp),
    a3 = x5_v8_ :: x4_v7_ →
      ∀ (x3_v6_ : bvi.exp × List Nat),
        (True ∧ bvi_tmc_subst_side a2 x5_v8_) ∧
          (subst a2 x5_v8_ = some x3_v6_ →
            ∀ (x2_v5_ : bvi.exp) (x1_v4_ : List Nat), x3_v6_ = (x2_v5_, x1_v4_) → True ∧ bvi_tmc_substs_side a2 x4_v7_)
end

end from_bvlProg

namespace from_bvlProg
open HOL
open bvl_inline (let_op)
open closLang (op)
open mlstring (mlstring)
open semanticPrimitives (ExnStamp TypeStamp same_type stamp)

/- HOL4: b ≠ [] ∧ x ⇔ if b = [] then F else x -/
theorem NOT_NIL_AND_LEMMA {α : Type} (b : List α) (x : Prop) : (¬b = [] ∧ x) = if b = [] then False else x := by
  by_cases h : b = [] <;> simp [h]

/- HOL4: (same_type (TypeStamp v0 n1 pos1) (TypeStamp v1 n2 pos2) ⇔ n1 = n2) ∧ (same_type (ExnStamp v2) (ExnStamp v3) ⇔ T) ∧
  (same_type (TypeStamp v7 v8 v9) (ExnStamp v18) ⇔ F) ∧ (same_type (ExnStamp v10) (TypeStamp v23 v24 v25) ⇔ F) -/
theorem same_type_def (v0 : mlstring) (n1 : Nat) (pos1 : Nat) (v1 : mlstring) (n2 : Nat) (pos2 : Nat) (v2 : Nat) (v3 : Nat) (v7 : mlstring) (v8 : Nat) (v9 : Nat) (v18 : Nat) (v10 : Nat) (v23 : mlstring) (v24 : Nat) (v25 : Nat) :
    same_type (TypeStamp v0 n1 pos1) (TypeStamp v1 n2 pos2) = (n1 = n2) ∧
      same_type (ExnStamp v2) (ExnStamp v3) = True ∧
        same_type (TypeStamp v7 v8 v9) (ExnStamp v18) = False ∧ same_type (ExnStamp v10) (TypeStamp v23 v24 v25) = False := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/- HOL4: bvl_const_smartop2_side v ⇔ T -/
theorem bvl_const_smartop2_size (v : op × bvl.exp × bvl.exp) : bvl_const_smartop2_side v = True := by
  apply eq_true
  intro _ _ _ _ _ _ _ _ h
  exact Int.le_of_not_gt h.2

/- HOL4: bvl_inline_is_small_aux_ind -/
theorem bvl_inline_is_small_aux_ind_thm : bvl_inline_is_small_aux_ind := by
  intro P step n xs
  induction xs using (_root_.measure (sizeOf : List bvl.exp → Nat)).wf.induction generalizing n with
  | h xs ih =>
    apply step
    intro x tail h y ys
    subst xs
    constructor
    · intro ht
      subst tail
      intro a b c ds e f g i j k l ms op args
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals
        intro hx
        subst x
        repeat' (first | intro _ | apply And.intro | apply ih)
      all_goals simp_wf <;> omega
    · intro ht _
      subst tail
      have hy : 0 < sizeOf y := by cases y <;> simp <;> omega
      refine ⟨ih _ ?_ _, fun _ _ => ih _ ?_ _⟩ <;>
        simp_wf <;> omega

/- HOL4: let_op [x] ≠ [] -/
theorem let_op_SING_NOT_NIL (x : bvl.exp) : ¬let_op [x] = [] := by
  simp [let_op]

/- HOL4: ∀a. bvl_inline_remove_ticks_side a -/
theorem bvl_inline_remove_ticks_side_thm (a : List bvl.exp) : bvl_inline_remove_ticks_side a := by
  induction a using (_root_.measure (sizeOf : List bvl.exp → Nat)).wf.induction with
  | h xs ih =>
    rw [bvl_inline_remove_ticks_side]
    intro x tail h y ys
    subst xs
    constructor
    · intro ht
      subst tail
      intro a b c ds e f g i j k l ms op args
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals
        intro hx
        subst x
        simp only [bvl_inline.remove_ticks, List.map_cons, reduceCtorEq,
          not_false_eq_true, true_and, and_true]
        repeat' (first | apply And.intro | apply ih)
      all_goals simp_wf <;> omega
    · intro ht
      subst tail
      have hy : 0 < sizeOf y := by cases y <;> simp <;> omega
      refine ⟨⟨⟨⟨trivial, trivial⟩, by simp [bvl_inline.remove_ticks]⟩,
        ih _ ?_⟩, ih _ ?_⟩ <;> simp_wf <;> omega

/- HOL4: ∀a b c d. bvl_inline_compile_prog_side a b c d -/
theorem bvl_inline_compile_prog_side_thm {α : Type} (a : Nat) (b : Prop) (c : Nat) (d : List (Nat × Nat × bvl.exp × α)) :
    bvl_inline_compile_prog_side a b c d := by
  intro _ _ _ _ _ _ _ _ _ _ x _ _
  simp [bvl_inline.remove_ticks]

/- HOL4: ∀a b c d e. bvl_inline_compile_inc_side a b c d e -/
theorem bvl_inline_compile_inc_side_thm {α : Type} (a : Nat) (b : Prop) (c : Nat) (d : spt (Nat × bvl.exp)) (e : List (Nat × Nat × bvl.exp × α)) :
    bvl_inline_compile_inc_side a b c d e := by
  intro _ _ _ _ _ _ _ _ _ _ x _ _
  simp [bvl_inline.remove_ticks]

/- HOL4: (∀xs e. bvi_tmc_subst_side xs e) ∧ ∀xs es. bvi_tmc_substs_side xs es -/
theorem bvi_tmc_subst_side_thm :
    (∀ (xs : List bvi.exp) (e : bvi.exp), bvi_tmc_subst_side xs e) ∧ ∀ (xs es : List bvi.exp), bvi_tmc_substs_side xs es := by
  have bound (xs : List bvi.exp) (n : Nat) : oEL n xs = none → LENGTH xs ≤ n := by
    induction xs generalizing n with
    | nil => simp [LENGTH]
    | cons x xs ih =>
      cases n with
      | zero => simp [oEL]
      | succ n => exact fun h => Nat.succ_le_succ (ih n h)
  have allLists (xs es : List bvi.exp) : bvi_tmc_substs_side xs es := by
    induction es using (_root_.measure (sizeOf : List bvi.exp → Nat)).wf.induction with
    | h es ih =>
      rw [bvi_tmc_substs_side]
      intro x tail he p
      subst es
      refine ⟨⟨trivial, ?_⟩, fun _ _ _ _ => ⟨trivial, ih _ ?_⟩⟩
      · rw [bvi_tmc_subst_side]
        intro n op args
        refine ⟨fun _ => bound xs n, ?_⟩
        intro hx
        subst x
        exact ⟨trivial, ih _ (by simp_wf <;> omega)⟩
      · simp_wf <;> omega
  refine ⟨?_, allLists⟩
  intro xs e
  rw [bvi_tmc_subst_side]
  intro n op args
  exact ⟨fun _ => bound xs n, fun _ => ⟨trivial, allLists xs args⟩⟩

end from_bvlProg
