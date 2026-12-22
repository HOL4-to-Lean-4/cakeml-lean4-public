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

open std_prelude CharProg
theorem lookupVar {e : env_val} {n : mlstring} {x : v}
    (h : byName n (match e with | .Bind l _ => l) = some x) :
    nsLookup e (Short n) = some x := by
  cases e with
  | Bind l m => exact (byName_eq n l).trans h

theorem fromByteArr : Arrow Word8Prog.WORD8 CHAR word8_to_char char_frombyte_v := by
  unfold char_frombyte_v
  apply Aux.M5PartA.funIff.mp
  apply Eval_Fun
  intro u c h
  apply Eval_word8_to_char
  exact Eval_Var_general _ _ u h _ (by apply lookupVar; rfl)

theorem charVector : VECTOR_TYPE (OPTION_TYPE CHAR) some_chars_vector some_chars_vector_v := by
  have rep (l : List (Option char)) :
      LIST_REL (OPTION_TYPE CHAR) l (l.map (OPTION_v CHAR_v)) := by
    induction l with
    | nil => exact trivial
    | cons a l ih =>
      refine ⟨?_,ih⟩
      cases a with
      | none => rfl
      | some x => exact ⟨_,rfl,rfl⟩
  exact ⟨_,rfl,(List.length_map ..).symm,rep _⟩

theorem someArr : Arrow CHAR (OPTION_TYPE CHAR) some some_char_v := by
  unfold some_char_v
  apply Aux.M5PartA.funIff.mp
  apply Eval_Fun
  intro u c h
  rw [← some_char_thm]
  apply Eval_sub _ _ _ (OPTION_TYPE CHAR) (ORD c) some_chars_vector
  · exact Eval_Var_general _ _ _ charVector _ (by apply lookupVar; rfl)
  · exact Eval_Ord _ _ _ (Eval_Var_general _ _ u h _ (by apply lookupVar; rfl))
  · exact (some_char_side_thm c).mpr trivial

theorem byte_input1 (p : ffi_proj φ) (f rr wr b : v) (r w : Nat) (xs : List word8)
    (le : r ≤ w) (bd : w ≤ xs.length) :
    app p TextIO_input1_aux_v [Conv instreambuffered_con_stamp [f,rr,wr,b]] (cells rr wr b r w xs)
      (POSTv fun y t => if w = r then OPTION_TYPE CHAR none y ∧ cells rr wr b r w xs t
        else OPTION_TYPE CHAR (some (word8_to_char (EL r xs))) y ∧ cells rr wr b (r+1) w xs t) := by
  unfold TextIO_input1_aux_v
  apply runOne rfl
  simp only [extend_env_rec,extend_env_v_rec,ZIP]
  apply bufMatch f rr wr b (ctorFast rfl) (lookupFast rfl)
  have rd := frameCall (W8ARRAY b xs) (frameCall (REF wr (NUM_v w)) (derefKnown p rr (NUM_v r)))
  apply bindKnown _ rd
  · rfl
  · exact lookupFast rfl
  · exact moreArgs (lookupFast rfl) rfl
  apply bindKnown _ (frameCall (W8ARRAY b xs) (frameLeft (REF rr (NUM_v r)) (derefKnown p wr (NUM_v w))))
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
  · intro h
    apply returnNone (ctorFast rfl)
    intro t a
    change (if w = r then _ else _)
    rw [if_pos h]
    exact ⟨rfl,a⟩
  intro h
  apply bindKnown _ (numInc p _ r)
  · rfl
  · exact lookupFast rfl
  · exact moreArgs (lookupFast rfl) (moreArgs rfl rfl)
  apply bindKnown _ (frameCall (W8ARRAY b xs) (frameCall (REF wr (NUM_v w)) (assign_spec p rr (NUM_v r) (NUM_v (r+1)))))
  · rfl
  · exact lookupFast rfl
  · exact moreArgs (lookupFast rfl) (moreArgs (lookupFast rfl) rfl)
  apply letCall (frameLeft _ (Word8ArrayProof.w8array_sub_spec p xs b r (NUM_v r) ⟨rfl,by omega⟩))
  · rfl
  · exact lookupLong rfl
  · exact moreArgs (lookupFast rfl) (moreArgs (lookupFast rfl) rfl)
  intro x
  apply onHeap
  rintro t ⟨_,u,d,⟨rfl,hx⟩,hu⟩
  rw [(SPLIT_emp1 ..).mp d] at hu
  refine ⟨_,hu,?_⟩
  apply letCall (arrowFrame (p := p) fromByteArr hx)
  · rfl
  · exact lookupLong rfl
  · exact moreArgs (lookupFast rfl) rfl
  intro y
  apply onHeap
  rintro t ⟨hy,ht⟩
  refine ⟨_,ht,?_⟩
  rw [cf.cf]
  apply local_elim
  simp only [if_neg h]
  exact ⟨_,_,lookupLong rfl,moreArgs (lookupFast rfl) rfl,arrowFrame someArr hy⟩

theorem byte_peekChar (p : ffi_proj φ) (f rr wr b : v) (r w : Nat) (xs : List word8)
    (le : r ≤ w) (bd : w ≤ xs.length) :
    app p TextIO_peekChar_aux_v [Conv instreambuffered_con_stamp [f,rr,wr,b]] (cells rr wr b r w xs)
      (POSTv fun y t => if w = r then OPTION_TYPE CHAR none y ∧ cells rr wr b r w xs t
        else OPTION_TYPE CHAR (some (word8_to_char (EL r xs))) y ∧ cells rr wr b r w xs t) := by
  unfold TextIO_peekChar_aux_v
  apply runOne rfl
  simp only [extend_env_rec,extend_env_v_rec,ZIP]
  apply bufMatch f rr wr b (ctorFast rfl) (lookupFast rfl)
  have rd := frameCall (W8ARRAY b xs) (frameCall (REF wr (NUM_v w)) (derefKnown p rr (NUM_v r)))
  apply bindKnown _ rd
  · rfl
  · exact lookupFast rfl
  · exact moreArgs (lookupFast rfl) rfl
  apply bindKnown _ (frameCall (W8ARRAY b xs) (frameLeft (REF rr (NUM_v r)) (derefKnown p wr (NUM_v w))))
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
  · intro h
    apply returnNone (ctorFast rfl)
    intro t a
    change (if w = r then _ else _)
    rw [if_pos h]
    exact ⟨rfl,a⟩
  intro h
  apply bindKnown _ rd
  · rfl
  · exact lookupFast rfl
  · exact moreArgs (lookupFast rfl) rfl
  apply letCall (frameLeft _ (Word8ArrayProof.w8array_sub_spec p xs b r (NUM_v r) ⟨rfl,by omega⟩))
  · rfl
  · exact lookupLong rfl
  · exact moreArgs (lookupFast rfl) (moreArgs (lookupFast rfl) rfl)
  intro x
  apply onHeap
  rintro t ⟨_,u,d,⟨rfl,hx⟩,hu⟩
  rw [(SPLIT_emp1 ..).mp d] at hu
  refine ⟨_,hu,?_⟩
  apply letCall (arrowFrame (p := p) fromByteArr hx)
  · rfl
  · exact lookupLong rfl
  · exact moreArgs (lookupFast rfl) rfl
  intro y
  apply onHeap
  rintro t ⟨hy,ht⟩
  refine ⟨_,ht,?_⟩
  rw [cf.cf]
  apply local_elim
  simp only [if_neg h]
  exact ⟨_,_,lookupLong rfl,moreArgs (lookupFast rfl) rfl,arrowFrame someArr hy⟩

end Aux.M7PartA
