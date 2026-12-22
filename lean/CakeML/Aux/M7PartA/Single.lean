import CakeML.Aux.M7PartA.Write
import CakeML.Aux.M7PartA.Byte
noncomputable section
namespace Aux.M7PartA
open Classical HOL mlstring ast «namespace» semanticPrimitives cfHeapsBase cfHeaps cfApp cf TextIOProg
open cfNormalise ml_prog ml_translator set_sep mlbasicsProg
open Aux.M6PartD (frameCall frameLeft numTest numInc)
variable {φ : Type} {p : ffi_proj φ} {H J : hprop} {Q : res → hprop}
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def outVal (z : v) := Conv (some (TypeStamp (mlit "Outstream") 14 0)) [z]
def outPat := Pcon (some (Short (mlit "Outstream"))) [Pvar (mlit "v1")]

theorem unpackOut (p : ffi_proj φ) (H : hprop) (z : v) :
    app p get_out_v [outVal z] H (POSTv fun u => STAR (set_sep.cond (u = z)) H) := by
  have aux (e : sem_env v) (he : nsLookup e.c (Short (mlit "Outstream")) =
      some (1,TypeStamp (mlit "Outstream") 14 0)) :
      app p (Closure e (mlit "v2") (Mat (Var (Short (mlit "v2")))
        [(outPat,Var (Short (mlit "v1")))])) [outVal z] H
        (POSTv fun u => STAR (set_sep.cond (u = z)) H) := by
    apply app_of_cf p [mlit "v2"] e (Mat (Var (Short (mlit "v2")))
        [(outPat,Var (Short (mlit "v1")))]) _ _ _ (by simp) rfl
    rw [cf.cf]
    apply local_elim
    refine ⟨outVal z,?_,?_⟩
    · exact lookupFast (by cases e with | mk c x => cases c <;> rfl)
    simp only [List.map_cons,List.map_nil,cf_cases]
    apply local_elim
    constructor
    · have eq : ∀ i j, v_of_pat_norest e.c outPat i j = some (outVal z) ↔ i = [z] ∧ j = [] := by
        intro i j
        rcases i with _|⟨_,_|_⟩ <;> cases j <;> simp [outPat,outVal,v_of_pat_norest,v_of_pat,v_of_pat_list,he]
      rw [if_pos ⟨[z],[],(eq _ _).mpr ⟨rfl,rfl⟩⟩]
      intro i j hij
      obtain ⟨rfl,rfl⟩ := (eq _ _).mp hij
      refine ⟨trivial,?_⟩
      apply returnVar (y := z) (lookupFast (by cases e with | mk c x => cases c <;> rfl))
      exact fun _ a => Aux.M6PartD.pureStar rfl a
    · intro s
      have h0 (u : v) : (extend_env [mlit "v2"] [u] e).c = e.c := rfl
      simp [validate_pat,h0,outPat,outVal,pat_typechecks,pmatch,pmatch_list,he,same_type,same_ctor,
        LENGTH,pat_without_Pref_Pas,pat_bindings,pats_bindings,ALL_DISTINCT]
  exact aux _ (ctorFast rfl)


theorem ordArrow : Arrow CHAR NUM ORD CharProg.char_ord_v := by
  unfold CharProg.char_ord_v
  apply Aux.M5PartA.funIff.mp
  apply Eval_Fun
  intro u c h
  exact Eval_Ord _ _ c (Eval_Var_general _ _ u h _ (by apply lookupVar; rfl))

theorem castByte (p : ffi_proj φ) (H : hprop) (n : Nat) :
    app p Word8Prog.word8_fromint_v [NUM_v n] H
      (POSTv fun u => STAR (set_sep.cond (u = Litv (Word8 (n2w n)))) H) := by
  unfold Word8Prog.word8_fromint_v
  apply Aux.M6PartD.lastArg
  refine Aux.M6PartD.primVal (vs := [NUM_v n]) rfl (by simp) ?_
  intro s
  delta do_app
  have hn : Num (↑n) = n := by
    unfold Num
    simp only [Int.natCast_nonneg,↓reduceIte]
    have h := Classical.epsilon_spec (p := fun m : Nat => (↑n : Int) = ↑m) ⟨n,rfl⟩
    exact (Int.ofNat_inj.mp h.symm)
  simp [NUM_v,check_type,do_conversion,the_Litv_IntLit,n2w,i2w,hn] <;> omega

theorem singleByte (x : v) (c : char) (xs : List word8) (bd : 4 < xs.length) (K : hprop)
    {R : v → hprop}
    (w : app p TextIO_write_v [x,NUM_v 1,NUM_v 0]
      (STAR K (W8ARRAY iobuff_loc (LUPDATE (n2w (ORD c)) 4 xs))) (POSTv R))
    (k : ∀ z, SEP_IMP (R z) (Q (.Val (UNIT_v ()))) ) :
    app p TextIO_output1_v [outVal x,Litv (ast.Char c)] (STAR K (W8ARRAY iobuff_loc xs)) Q := by
  unfold TextIO_output1_v
  apply runMany
  · rfl
  · rfl
  · rfl
  simp only [extend_env_rec,extend_env_v_rec,ZIP]
  apply letCall (arrowFrame (p := p) (x := c) (xv := Litv (ast.Char c)) ordArrow rfl)
  · rfl
  · exact lookupLong rfl
  · exact moreArgs (lookupFast rfl) rfl
  intro y
  apply onHeap
  rintro t ⟨hy,h⟩
  rw [show y = NUM_v (ORD c) from hy]
  refine ⟨_,h,?_⟩
  apply bindKnown _ (castByte p _ (ORD c))
  · rfl
  · exact lookupLong rfl
  · exact moreArgs (lookupFast rfl) rfl
  have hw : Word8Prog.WORD8 (n2w (ORD c)) (Litv (Word8 (n2w (ORD c)))) := by
    simp [Word8Prog.WORD8,WORD,WORD_v,Aux.dimindex_8,w2w,n2w,w2n,Nat.mod_eq_of_lt (show ORD c < 256 from c.val.isLt)]
  apply bindKnown (UNIT_v ()) (frameLeft K (Word8ArrayProof.w8array_update_spec p xs iobuff_loc 4
    (NUM_v 4) _ _ ⟨rfl,bd,hw⟩))
  · rfl
  · exact lookupLong rfl
  · exact moreArgs (lookupFast rfl) (moreArgs rfl (moreArgs (lookupFast rfl) rfl))
  apply bindKnown _ (unpackOut p _ x)
  · rfl
  · exact lookupFast rfl
  · exact moreArgs (lookupFast rfl) rfl
  apply letCall w
  · rfl
  · exact lookupFast rfl
  · exact moreArgs (lookupFast rfl) (moreArgs rfl (moreArgs rfl rfl))
  exact fun z => finishUnit (k z)
end Aux.M7PartA
