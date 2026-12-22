import CakeML.Aux.M7PartA.BuffRead
noncomputable section
namespace Aux.M7PartA
open Classical HOL mlstring ast «namespace» semanticPrimitives cfHeapsBase cfHeaps cfApp cf TextIOProg
open cfNormalise ml_prog ml_translator set_sep mlbasicsProg
open Aux.M6PartD (frameCall frameLeft numTest numInc)
variable {φ : Type} {p : ffi_proj φ} {H J : hprop} {Q : res → hprop}
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

theorem addNums (p : ffi_proj φ) (H : hprop) (n m : Nat) :
    app p plus_v [NUM_v n,NUM_v m] H
      (POSTv fun u => STAR (set_sep.cond (u = NUM_v (n+m))) H) := by
  unfold plus_v
  apply Aux.M6PartD.moreArg
  apply Aux.M6PartD.lastArg
  refine Aux.M6PartD.primVal (vs := [NUM_v n,NUM_v m]) rfl (by simp) ?_
  intro s
  delta do_app
  simp [NUM_v,do_arith,EVERY,check_type,the_Litv_IntLit]

theorem moveCopy (a d rr wr : v) (r w : Nat) (xs ys : List word8) :
    STAR (W8ARRAY d ys) (cells rr wr a r w xs) =
    STAR (STAR (REF rr (NUM_v r)) (REF wr (NUM_v w))) (STAR (W8ARRAY a xs) (W8ARRAY d ys)) := by
  rw [Aux.M6PartD.swapStar, cells,Aux.M5PartB.starAssoc]

theorem copyStep (p : ffi_proj φ) (f rr wr a d : v) (r w off n : Nat) (xs ys : List word8)
    (h : r + n ≤ xs.length) (g : off + n ≤ ys.length) :
    app p TextIO_input_aux_v [Conv instreambuffered_con_stamp [f,rr,wr,a],d,NUM_v off,NUM_v n]
      (STAR (W8ARRAY d ys) (cells rr wr a r w xs))
      (POSTv fun u => STAR (set_sep.cond (NUM n u))
        (STAR (W8ARRAY d (TAKE off ys ++ TAKE n (DROP r xs) ++ DROP (off+n) ys))
          (cells rr wr a (r+n) w xs))) := by
  unfold TextIO_input_aux_v
  apply runMany
  · rfl
  · rfl
  · rfl
  simp only [extend_env_rec,extend_env_v_rec,ZIP]
  apply bufMatch f rr wr a (ctorFast rfl) (lookupFast rfl)
  apply bindKnown _ (readR p (W8ARRAY d ys) rr wr a r w xs)
  · rfl
  · exact lookupFast rfl
  · exact moreArgs (lookupFast rfl) rfl
  have cp := frameLeft (STAR (REF rr (NUM_v r)) (REF wr (NUM_v w)))
    (Word8ArrayProof.w8array_copy_spec p xs a r (NUM_v r) n (NUM_v n) ys d off (NUM_v off)
      ⟨rfl,rfl,rfl,h,g⟩)
  rw [← moveCopy,← moveCopy] at cp
  apply bindKnown (UNIT_v ()) cp
  · rfl
  · exact lookupLong rfl
  · exact moreArgs (lookupFast rfl) (moreArgs (lookupFast rfl) (moreArgs (lookupFast rfl)
      (moreArgs (lookupFast rfl) (moreArgs (lookupFast rfl) rfl))))
  apply bindKnown _ (addNums p _ r n)
  · rfl
  · exact lookupFast rfl
  · exact moreArgs (lookupFast rfl) (moreArgs (lookupFast rfl) rfl)
  apply bindKnown _ (setR p _ rr wr a r w (r+n) xs)
  · rfl
  · exact lookupFast rfl
  · exact moreArgs (lookupFast rfl) (moreArgs (lookupFast rfl) rfl)
  apply returnVar (y := NUM_v n) (lookupFast rfl)
  exact fun _ h => Aux.M6PartD.pureStar rfl h

end Aux.M7PartA
