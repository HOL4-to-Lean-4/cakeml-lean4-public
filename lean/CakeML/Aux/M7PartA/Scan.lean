import CakeML.Aux.M7PartA.Buffer
import CakeML.Aux.M7PartA.Optional
noncomputable section
namespace Aux.M7PartA
open Classical HOL mlstring ast «namespace» semanticPrimitives cfHeapsBase cfHeaps cfApp cf TextIOProg
open cfNormalise ml_prog ml_translator set_sep mlbasicsProg
open Aux.M6PartD (frameCall frameLeft numTest numInc)
variable {φ : Type} {p : ffi_proj φ} {H J : hprop} {Q : res → hprop}
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

theorem toByte (p : ffi_proj φ) (H : hprop) (c : char) :
    app p Word8Prog.word8_fromchar_v [Litv (ast.Char c)] H
      (POSTv fun u => STAR (set_sep.cond (u = Litv (Word8 (char_to_word8 c)))) H) := by
  unfold Word8Prog.word8_fromchar_v
  apply Aux.M6PartD.lastArg
  refine Aux.M6PartD.primVal (vs := [Litv (ast.Char c)]) rfl (by simp) ?_
  intro s
  delta do_app
  simp [check_type,do_conversion,the_Litv_Char]

def stopAt (c : char) (xs : List word8) (i j : Nat) :=
  if j ≤ i then j else i + (SPLITP (fun x => x = char_to_word8 c) (DROP i (TAKE j xs))).1.length

theorem scanBytes (p : ffi_proj φ) (xs : List word8) (b : v) (i j : Nat) (c : char)
    (le : i ≤ j) (bd : j ≤ xs.length) :
    app p TextIO_find_surplus_v [Litv (ast.Char c),b,NUM_v i,NUM_v j] (W8ARRAY b xs)
      (POSTv fun y => STAR (set_sep.cond (std_prelude.OPTION_TYPE NUM
        (if stopAt c xs i j = j then none else some (stopAt c xs i j)) y)) (W8ARRAY b xs)) := by
  unfold TextIO_find_surplus_v
  apply runMany
  · rfl
  · rfl
  · rfl
  simp only [extend_env_rec,extend_env_v_rec,ZIP]
  apply bindKnown _ (toByte p _ c)
  · rfl
  · exact lookupLong rfl
  · exact moreArgs (lookupFast rfl) rfl
  have hw : Word8Prog.WORD8 (char_to_word8 c) (Litv (Word8 (char_to_word8 c))) := by
    simp [Word8Prog.WORD8,WORD,WORD_v,Aux.dimindex_8,w2w,n2w,w2n]
  apply bindKnown (NUM_v (stopAt c xs i j)) (Word8ArrayProof.w8array_scanEq_spec p xs b i
    (NUM_v i) j (NUM_v j) _ _ ⟨rfl,rfl,hw,Nat.le_trans le bd,bd⟩)
  · rfl
  · exact lookupLong rfl
  · exact moreArgs (lookupFast rfl) (moreArgs (lookupFast rfl)
      (moreArgs (lookupFast rfl) (moreArgs (lookupFast rfl) rfl)))
  apply bindKnown _ (numTest p _ (stopAt c xs i j) j)
  · rfl
  · exact lookupFast rfl
  · exact moreArgs (lookupFast rfl) (moreArgs (lookupFast rfl) rfl)
  rw [cf.cf]
  apply local_elim
  refine ⟨Boolv (stopAt c xs i j = j),stopAt c xs i j = j,lookupFast rfl,rfl,?_,?_⟩
  · intro e
    apply returnNone (ctorFast rfl)
    intro t h
    exact Aux.M6PartD.pureStar (by rw [if_pos e]; rfl) h
  · intro e
    apply returnSome (NUM_v (stopAt c xs i j)) (ctorFast rfl) (lookupFast rfl)
    intro t h
    exact Aux.M6PartD.pureStar (by rw [if_neg e]; exact ⟨_,rfl,rfl⟩) h

end Aux.M7PartA
