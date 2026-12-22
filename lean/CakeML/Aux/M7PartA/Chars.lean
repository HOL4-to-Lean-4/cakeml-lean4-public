import CakeML.Aux.M7PartA.Buffer
noncomputable section
namespace Aux.M7PartA
open Classical HOL mlstring ast «namespace» semanticPrimitives cfHeapsBase cfHeaps cfApp cf TextIOProg
open cfNormalise ml_prog ml_translator set_sep mlbasicsProg
open Aux.M6PartD (frameCall frameLeft numTest numInc)
variable {φ : Type} {p : ffi_proj φ} {H J : hprop} {Q : res → hprop}
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

theorem step_input1 (i f rr wr b : v) (r w : Nat) (xs : List word8) (K : hprop)
    (hi : i = Conv instreambuffered_con_stamp [f,rr,wr,b])
    (empty : w = r → ∃ J R, SEP_IMP (STAR K (cells rr wr b r w xs)) J ∧
      app p TextIO_refillBuffer_with_read_v [i] J (POSTv R) ∧
      ∀ x, app p TextIO_input1_aux_v [i] (R x) Q)
    (full : w ≠ r → app p TextIO_input1_aux_v [i] (STAR K (cells rr wr b r w xs)) Q) :
    app p TextIO_input1_v [i] (STAR K (cells rr wr b r w xs)) Q := by
  subst i
  unfold TextIO_input1_v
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
  apply bindKnown _ (numTest p _ w r)
  · rfl
  · exact lookupFast rfl
  · exact moreArgs (lookupFast rfl) (moreArgs (lookupFast rfl) rfl)
  rw [cf.cf]
  apply local_elim
  refine ⟨Boolv (w=r),w=r,lookupFast rfl,rfl,?_,?_⟩
  · intro he
    obtain ⟨J,R,d,j,g⟩ := empty he
    apply onHeap
    intro s a
    refine ⟨J,d _ a,?_⟩
    apply letCall j
    · rfl
    · exact lookupFast rfl
    · exact moreArgs (lookupFast rfl) rfl
    intro x
    rw [cf.cf]
    apply local_elim
    exact ⟨_,_,lookupFast rfl,moreArgs (lookupFast rfl) rfl,g x⟩
  · intro hn
    rw [cf.cf]
    apply local_elim
    exact ⟨_,_,lookupFast rfl,moreArgs (lookupFast rfl) rfl,full hn⟩

theorem step_peekChar (i f rr wr b : v) (r w : Nat) (xs : List word8) (K : hprop)
    (hi : i = Conv instreambuffered_con_stamp [f,rr,wr,b])
    (empty : w = r → ∃ J R, SEP_IMP (STAR K (cells rr wr b r w xs)) J ∧
      app p TextIO_refillBuffer_with_read_v [i] J (POSTv R) ∧
      ∀ x, app p TextIO_peekChar_aux_v [i] (R x) Q)
    (full : w ≠ r → app p TextIO_peekChar_aux_v [i] (STAR K (cells rr wr b r w xs)) Q) :
    app p TextIO_peekChar_v [i] (STAR K (cells rr wr b r w xs)) Q := by
  subst i
  unfold TextIO_peekChar_v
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
  apply bindKnown _ (numTest p _ w r)
  · rfl
  · exact lookupFast rfl
  · exact moreArgs (lookupFast rfl) (moreArgs (lookupFast rfl) rfl)
  rw [cf.cf]
  apply local_elim
  refine ⟨Boolv (w=r),w=r,lookupFast rfl,rfl,?_,?_⟩
  · intro he
    obtain ⟨J,R,d,j,g⟩ := empty he
    apply onHeap
    intro s a
    refine ⟨J,d _ a,?_⟩
    apply letCall j
    · rfl
    · exact lookupFast rfl
    · exact moreArgs (lookupFast rfl) rfl
    intro x
    rw [cf.cf]
    apply local_elim
    exact ⟨_,_,lookupFast rfl,moreArgs (lookupFast rfl) rfl,g x⟩
  · intro hn
    rw [cf.cf]
    apply local_elim
    exact ⟨_,_,lookupFast rfl,moreArgs (lookupFast rfl) rfl,full hn⟩

end Aux.M7PartA
