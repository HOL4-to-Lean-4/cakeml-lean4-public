import CakeML.Aux.M7PartA.Copy
noncomputable section
namespace Aux.M7PartA
open Classical HOL mlstring ast «namespace» semanticPrimitives cfHeapsBase cfHeaps cfApp cf TextIOProg
open cfNormalise ml_prog ml_translator set_sep mlbasicsProg
open Aux.M6PartD (frameCall frameLeft numTest numInc)
variable {φ : Type} {p : ffi_proj φ} {H J : hprop} {Q : res → hprop}
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def inVal (z : v) := Conv (some (TypeStamp (mlit "Instream") 13 0)) [z]
def inPat := Pcon (some (Short (mlit "Instream"))) [Pvar (mlit "v1")]

theorem unpackIn (p : ffi_proj φ) (H : hprop) (z : v) :
    app p get_in_v [inVal z] H (POSTv fun u => STAR (set_sep.cond (u = z)) H) := by
  have aux (e : sem_env v) (he : nsLookup e.c (Short (mlit "Instream")) =
      some (1,TypeStamp (mlit "Instream") 13 0)) :
      app p (Closure e (mlit "v2") (Mat (Var (Short (mlit "v2")))
        [(inPat,Var (Short (mlit "v1")))])) [inVal z] H
        (POSTv fun u => STAR (set_sep.cond (u = z)) H) := by
    apply app_of_cf p [mlit "v2"] e (Mat (Var (Short (mlit "v2")))
        [(inPat,Var (Short (mlit "v1")))]) _ _ _ (by simp) rfl
    rw [cf.cf]
    apply local_elim
    refine ⟨inVal z,?_,?_⟩
    · exact lookupFast (by cases e with | mk c x => cases c <;> rfl)
    simp only [List.map_cons,List.map_nil,cf_cases]
    apply local_elim
    constructor
    · have eq : ∀ i j, v_of_pat_norest e.c inPat i j = some (inVal z) ↔ i = [z] ∧ j = [] := by
        intro i j
        rcases i with _|⟨_,_|_⟩ <;> cases j <;> simp [inPat,inVal,v_of_pat_norest,v_of_pat,v_of_pat_list,he]
      rw [if_pos ⟨[z],[],(eq _ _).mpr ⟨rfl,rfl⟩⟩]
      intro i j hij
      obtain ⟨rfl,rfl⟩ := (eq _ _).mp hij
      refine ⟨trivial,?_⟩
      apply returnVar (y := z) (lookupFast (by cases e with | mk c x => cases c <;> rfl))
      exact fun _ a => Aux.M6PartD.pureStar rfl a
    · intro s
      have h0 (u : v) : (extend_env [mlit "v2"] [u] e).c = e.c := rfl
      simp [validate_pat,h0,inPat,inVal,pat_typechecks,pmatch,pmatch_list,he,same_type,same_ctor,
        LENGTH,pat_without_Pref_Pas,pat_bindings,pats_bindings,ALL_DISTINCT]
  exact aux _ (ctorFast rfl)

theorem refillStep (p : ffi_proj φ) (K : hprop) (z rr wr b : v) (r w : Nat) (xs : List word8)
    (lo : 4 ≤ xs.length) {R : v → hprop}
    (read : app p TextIO_read_into_v [z,b,NUM_v (xs.length-4)] (STAR K (cells rr wr b r w xs)) (POSTv R))
    (post : ∀ y t, R y t → ∃ n K' ys, y = NUM_v n ∧ STAR K' (cells rr wr b r w ys) t ∧
      SEP_IMP (STAR K' (cells rr wr b 4 (4+n) ys)) (Q (Val (NUM_v n)))) :
    app p TextIO_refillBuffer_with_read_v [Conv instreambuffered_con_stamp [inVal z,rr,wr,b]]
      (STAR K (cells rr wr b r w xs)) Q := by
  unfold TextIO_refillBuffer_with_read_v
  apply runOne rfl
  simp only [extend_env_rec,extend_env_v_rec,ZIP]
  apply bufMatch (inVal z) rr wr b (ctorFast rfl) (lookupFast rfl)
  apply bindKnown (NUM_v xs.length) (frameLeft K (frameLeft _ (Word8ArrayProof.w8array_length_spec p xs b)))
  · rfl
  · exact lookupLong rfl
  · exact moreArgs (lookupFast rfl) rfl
  apply bindKnown _ (numSub p _ _ _ lo)
  · rfl
  · exact lookupFast rfl
  · exact moreArgs (lookupFast rfl) (moreArgs rfl rfl)
  apply bindKnown _ (unpackIn p _ z)
  · rfl
  · exact lookupFast rfl
  · exact moreArgs (lookupFast rfl) rfl
  apply letCall read
  · rfl
  · exact lookupFast rfl
  · exact moreArgs (lookupFast rfl) (moreArgs (lookupFast rfl) (moreArgs (lookupFast rfl) rfl))
  intro y
  apply onHeap
  intro t a
  obtain ⟨n,K',ys,rfl,u,g⟩ := post y t a
  refine ⟨_,u,?_⟩
  apply bindKnown _ (addNums p _ 4 n)
  · rfl
  · exact lookupFast rfl
  · exact moreArgs rfl (moreArgs (lookupFast rfl) rfl)
  have write : app p assign_v [wr,NUM_v (4+n)] (STAR K' (cells rr wr b r w ys))
      (POSTv fun u => STAR (set_sep.cond (u = UNIT_v ())) (STAR K' (cells rr wr b r (4+n) ys))) :=
    frameLeft _ (frameCall _ (frameLeft _ (assign_spec p wr (NUM_v w) _)))
  apply bindKnown _ write
  · rfl
  · exact lookupFast rfl
  · exact moreArgs (lookupFast rfl) (moreArgs (lookupFast rfl) rfl)
  apply bindKnown _ (setR p K' rr wr b r (4+n) 4 ys)
  · rfl
  · exact lookupFast rfl
  · exact moreArgs (lookupFast rfl) (moreArgs rfl rfl)
  apply bindKnown _ (readW p K' rr wr b 4 (4+n) ys)
  · rfl
  · exact lookupFast rfl
  · exact moreArgs (lookupFast rfl) rfl
  rw [cf.cf]
  apply local_elim
  have sub := numSub p (STAR K' (cells rr wr b 4 (4+n) ys)) (4+n) 4 (by omega)
  rw [show 4+n-4 = n by omega] at sub
  refine ⟨mlbasicsProg.minus_v,[NUM_v (4+n),NUM_v 4],lookupFast rfl,
    moreArgs (lookupFast rfl) (moreArgs rfl rfl),?_⟩
  apply app_weaken _ _ _ _ _ _ sub
  intro x s hx
  cases x with
  | Val u =>
    obtain ⟨_,v,d,⟨rfl,rfl⟩,j⟩ := hx
    rw [(SPLIT_emp1 ..).mp d] at j
    exact g _ j
  | _ => exact False.elim hx.2
end Aux.M7PartA
