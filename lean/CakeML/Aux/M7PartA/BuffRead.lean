import CakeML.Aux.M7PartA.Buffer
noncomputable section
namespace Aux.M7PartA
open Classical HOL mlstring ast «namespace» semanticPrimitives cfHeapsBase cfHeaps cfApp cf TextIOProg
open cfNormalise ml_prog ml_translator set_sep mlbasicsProg
open Aux.M6PartD (frameCall frameLeft numTest numInc)
variable {φ : Type} {p : ffi_proj φ} {H J : hprop} {Q : res → hprop}
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

theorem numSub (p : ffi_proj φ) (H : hprop) (n m : Nat) (h : m ≤ n) :
    app p minus_v [NUM_v n,NUM_v m] H
      (POSTv fun u => STAR (set_sep.cond (u = NUM_v (n-m))) H) := by
  unfold minus_v
  apply Aux.M6PartD.moreArg
  apply Aux.M6PartD.lastArg
  refine Aux.M6PartD.primVal (vs := [NUM_v n,NUM_v m]) rfl (by simp) ?_
  intro s
  delta do_app
  simp [NUM_v,do_arith,EVERY,check_type,the_Litv_IntLit,Int.ofNat_sub h]

theorem setR (p : ffi_proj φ) (K : hprop) (rr wr b : v) (r w n : Nat) (xs : List word8) :
    app p assign_v [rr,NUM_v n] (STAR K (cells rr wr b r w xs))
      (POSTv fun u => STAR (set_sep.cond (u = UNIT_v ())) (STAR K (cells rr wr b n w xs))) :=
  frameLeft _ (frameCall _ (frameCall _ (assign_spec p rr (NUM_v r) (NUM_v n))))

theorem buffStep (p : ffi_proj φ) (K : hprop) (f rr wr b : v) (r w : Nat) (xs : List word8)
    (le : r ≤ w) (bd : w ≤ xs.length) :
    app p TextIO_inputBuff_v [Conv instreambuffered_con_stamp [f,rr,wr,b]]
      (STAR K (cells rr wr b r w xs))
      (POSTv fun u => STAR (set_sep.cond
        (STRING_TYPE (implode (MAP (CHR ∘ w2n) (TAKE (w-r) (DROP r xs)))) u))
        (STAR K (cells rr wr b w w xs))) := by
  unfold TextIO_inputBuff_v
  apply runOne rfl
  simp only [extend_env_rec,extend_env_v_rec,ZIP]
  apply bufMatch f rr wr b (ctorFast rfl) (lookupFast rfl)
  apply bindKnown _ (readR p K rr wr b r w xs)
  · rfl
  · exact lookupFast rfl
  · exact moreArgs (lookupFast rfl) rfl
  apply bindKnown _ (readW p K rr wr b r w xs)
  · rfl
  · exact lookupFast rfl
  · exact moreArgs (lookupFast rfl) rfl
  apply bindKnown _ (setR p K rr wr b r w w xs)
  · rfl
  · exact lookupFast rfl
  · exact moreArgs (lookupFast rfl) (moreArgs (lookupFast rfl) rfl)
  apply bindKnown _ (numSub p _ w r le)
  · rfl
  · exact lookupFast rfl
  · exact moreArgs (lookupFast rfl) (moreArgs (lookupFast rfl) rfl)
  rw [cf.cf]
  apply local_elim
  refine ⟨_,_,?_,?_,frameLeft K (frameLeft _ (Word8ArrayProof.w8array_substring_spec
    p xs b r (NUM_v r) (w-r) (NUM_v (w-r)) ⟨rfl,rfl,by omega⟩))⟩
  · exact lookupLong rfl
  · exact moreArgs (lookupFast rfl) (moreArgs (lookupFast rfl) (moreArgs (lookupFast rfl) rfl))

end Aux.M7PartA
