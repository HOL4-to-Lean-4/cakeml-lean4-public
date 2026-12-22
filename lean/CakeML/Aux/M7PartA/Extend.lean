import CakeML.Aux.M7PartA.BuffRead
noncomputable section
namespace Aux.M7PartA
open Classical HOL mlstring ast «namespace» semanticPrimitives cfHeapsBase cfHeaps cfApp cf TextIOProg
open cfNormalise ml_prog ml_translator set_sep mlbasicsProg
open Aux.M6PartD (frameCall frameLeft numTest numInc)
variable {φ : Type} {p : ffi_proj φ} {H J : hprop} {Q : res → hprop}
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

theorem doubleNum (p : ffi_proj φ) (H : hprop) (m : Nat) :
    app p times_v [NUM_v 2,NUM_v m] H
      (POSTv fun u => STAR (set_sep.cond (u = NUM_v (2*m))) H) := by
  unfold times_v
  apply Aux.M6PartD.moreArg
  apply Aux.M6PartD.lastArg
  refine Aux.M6PartD.primVal (vs := [NUM_v 2,NUM_v m]) rfl (by simp) ?_
  intro s
  delta do_app
  simp [NUM_v,do_arith,EVERY,check_type,the_Litv_IntLit]

theorem zeroByte (p : ffi_proj φ) (H : hprop) :
    app p Word8Prog.word8_fromint_v [NUM_v 0] H
      (POSTv fun u => STAR (set_sep.cond (u = Litv (Word8 (n2w 0)))) H) := by
  unfold Word8Prog.word8_fromint_v
  apply Aux.M6PartD.lastArg
  refine Aux.M6PartD.primVal (vs := [NUM_v 0]) rfl (by simp) ?_
  intro s
  delta do_app
  have hn : Num 0 = 0 := by
    have h := Classical.epsilon_spec (p := fun n : Nat => (0 : Int) = ↑n) ⟨0,rfl⟩
    exact (Int.ofNat_inj.mp h.symm)
  simp [NUM_v,check_type,do_conversion,the_Litv_IntLit,n2w,i2w,hn]

theorem newBytes (p : ffi_proj φ) (H : hprop) (n : Nat) :
    app p Word8ArrayProg.Word8Array_array_v [NUM_v n,Litv (Word8 (n2w 0))] H
      (POSTv fun u => STAR H (W8ARRAY u (REPLICATE n (n2w 0)))) := by
  have hw : Word8Prog.WORD8 (n2w 0) (Litv (Word8 (n2w 0))) := by
    simp [Word8Prog.WORD8,WORD,WORD_v,Aux.dimindex_8,w2w,n2w,w2n]
  apply app_wgframe _ _ _ _ _ H _ _ (Word8ArrayProof.w8array_alloc_spec p n (NUM_v n) _ _ ⟨rfl,hw⟩)
  · exact fun t h => ⟨EMPTY,t,(SPLIT_emp1 ..).mpr rfl,rfl,h⟩
  rintro x s ⟨a,b,d,u,v⟩
  cases x with
  | Val y =>
    refine ⟨s,EMPTY,(SPLIT_emp2 ..).mpr rfl,?_,emp,rfl⟩
    change STAR H (W8ARRAY y (REPLICATE n (n2w 0))) s
    rw [Aux.M6PartD.swapStar]
    exact ⟨a,b,d,u,v⟩
  | _ => exact False.elim u.2

theorem extendBytes (p : ffi_proj φ) (a : v) (xs : List word8) :
    app p TextIO_extend_array_v [a] (W8ARRAY a xs)
      (POSTv fun u => STAR (W8ARRAY a xs) (W8ARRAY u (xs ++ REPLICATE xs.length (n2w 0)))) := by
  have rep (n : Nat) : REPLICATE n (n2w 0 : word8) = List.replicate n (n2w 0) := by
    induction n <;> simp_all [REPLICATE,List.replicate_succ]
  unfold TextIO_extend_array_v
  apply runOne rfl
  simp only [extend_env_rec,extend_env_v_rec,ZIP]
  apply bindKnown (NUM_v xs.length) (Word8ArrayProof.w8array_length_spec p xs a)
  · rfl
  · exact lookupLong rfl
  · exact moreArgs (lookupFast rfl) rfl
  apply bindKnown _ (zeroByte p _)
  · rfl
  · exact lookupLong rfl
  · exact moreArgs rfl rfl
  apply bindKnown _ (doubleNum p _ xs.length)
  · rfl
  · exact lookupFast rfl
  · exact moreArgs rfl (moreArgs (lookupFast rfl) rfl)
  apply letCall (newBytes p _ (2*xs.length))
  · rfl
  · exact lookupLong rfl
  · exact moreArgs (lookupFast rfl) (moreArgs (lookupFast rfl) rfl)
  intro b
  apply bindKnown (UNIT_v ()) (Word8ArrayProof.w8array_copy_spec p xs a 0 (NUM_v 0)
    xs.length (NUM_v xs.length) (REPLICATE (2*xs.length) (n2w 0)) b 0 (NUM_v 0)
    ⟨rfl,rfl,rfl,by simp,by simp [rep]; omega⟩)
  · rfl
  · exact lookupLong rfl
  · exact moreArgs (lookupFast rfl) (moreArgs rfl (moreArgs (lookupFast rfl)
      (moreArgs (lookupFast rfl) (moreArgs rfl rfl))))
  apply returnVar (y := b) (lookupFast rfl)
  intro t h
  simpa [TAKE,DROP,rep,List.drop_replicate,show 2*xs.length-xs.length = xs.length by omega] using h

end Aux.M7PartA
