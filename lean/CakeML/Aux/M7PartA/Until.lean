import CakeML.Aux.M7PartA.BuffRead
import CakeML.Aux.M7PartA.Scan
import CakeML.Aux.M7PartA.Optional
noncomputable section
namespace Aux.M7PartA
open Classical HOL mlstring ast «namespace» semanticPrimitives cfHeapsBase cfHeaps cfApp cf TextIOProg
open cfNormalise ml_prog ml_translator set_sep mlbasicsProg
open Aux.M6PartD (frameCall frameLeft numTest numInc)
variable {φ : Type} {p : ffi_proj φ} {H J : hprop} {Q : res → hprop}
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

open std_prelude

theorem untilStep (p : ffi_proj φ) (f rr wr b : v) (r w : Nat) (xs : List word8)
    (c : char) (o : Option Nat) (k : Nat)
    (edge : match o with | none => k = w | some i => k = i+1)
    (le : r ≤ w) (bd : w ≤ xs.length) (lo : r ≤ k) (hi : k ≤ w)
    (opt : (if stopAt c xs r w = w then none else some (stopAt c xs r w)) = o) :
    app p TextIO_inputUntil_1_v [Conv instreambuffered_con_stamp [f,rr,wr,b],Litv (ast.Char c)]
      (cells rr wr b r w xs)
      (POSTv fun y => STAR (set_sep.cond (SUM_TYPE STRING_TYPE STRING_TYPE
        (let s := implode (MAP (CHR ∘ w2n) (TAKE (k-r) (DROP r xs)))
         match o with | none => Sum.inl s | some _ => Sum.inr s) y)) (cells rr wr b k w xs)) := by
  have scan := scanBytes p xs b r w c le bd
  rw [opt] at scan
  unfold TextIO_inputUntil_1_v
  apply runMany
  · rfl
  · rfl
  · rfl
  simp only [extend_env_rec,extend_env_v_rec,ZIP]
  apply bufMatch f rr wr b (ctorFast rfl) (lookupFast rfl)
  apply bindKnown _ (frameCall (W8ARRAY b xs) (frameCall (REF wr (NUM_v w)) (derefKnown p rr (NUM_v r))))
  · rfl
  · exact lookupFast rfl
  · exact moreArgs (lookupFast rfl) rfl
  apply bindKnown _ (frameCall (W8ARRAY b xs) (frameLeft (REF rr (NUM_v r)) (derefKnown p wr (NUM_v w))))
  · rfl
  · exact lookupFast rfl
  · exact moreArgs (lookupFast rfl) rfl
  apply letCall (frameLeft _ scan)
  · rfl
  · exact lookupFast rfl
  · exact moreArgs (lookupFast rfl) (moreArgs (lookupFast rfl)
      (moreArgs (lookupFast rfl) (moreArgs (lookupFast rfl) rfl)))
  intro x
  apply onHeap
  rintro t ⟨_,u,d,⟨rfl,hx⟩,hu⟩
  rw [(SPLIT_emp1 ..).mp d] at hu
  refine ⟨_,hu,?_⟩
  have ass : app p assign_v [rr,NUM_v k] (cells rr wr b r w xs)
      (POSTv fun u => STAR (set_sep.cond (u = UNIT_v ())) (cells rr wr b k w xs)) :=
    frameCall _ (frameCall _ (assign_spec p rr (NUM_v r) (NUM_v k)))
  have sub := frameLeft (STAR (REF rr (NUM_v k)) (REF wr (NUM_v w)))
    (Word8ArrayProof.w8array_substring_spec p xs b r (NUM_v r) (k-r) (NUM_v (k-r)) ⟨rfl,rfl,by omega⟩)
  cases o with
  | none =>
    change k = w at edge
    rw [show x = noneV from hx]
    subst k
    apply emptyOptionCase (ctorFast rfl) (ctorFast rfl) (lookupFast rfl)
    apply bindKnown _ ass
    · rfl
    · exact lookupFast rfl
    · exact moreArgs (lookupFast rfl) (moreArgs (lookupFast rfl) rfl)
    apply bindKnown _ (numSub p _ w r lo)
    · rfl
    · exact lookupFast rfl
    · exact moreArgs (lookupFast rfl) (moreArgs (lookupFast rfl) rfl)
    apply letCall sub
    · rfl
    · exact lookupLong rfl
    · exact moreArgs (lookupFast rfl) (moreArgs (lookupFast rfl) (moreArgs (lookupFast rfl) rfl))
    intro y
    rw [cf.cf]
    apply local_elim
    have ctor : ∀ e : env_ctor, nsLookup e (Short (mlit "Inl")) =
        some (1,TypeStamp (mlit "Inl") 4 0) →
        do_con_check e (some (Short (mlit "Inl"))) 1 ∧
        build_conv e (some (Short (mlit "Inl"))) [y] =
          some (Conv (some (TypeStamp (mlit "Inl") 4 0)) [y]) := by
      intro e he
      simp [do_con_check,build_conv,he]
    refine ⟨[y],Conv (some (TypeStamp (mlit "Inl") 4 0)) [y],(ctor _ (ctorFast rfl)).1,
      (ctor _ (ctorFast rfl)).2,moreArgs (lookupFast rfl) rfl,?_⟩
    rintro s ⟨l,g,sp,⟨a,j⟩,v⟩
    exact ⟨l,g,sp,⟨a,y,rfl,j⟩,v⟩
  | some i =>
    change k = i+1 at edge
    obtain ⟨u,rfl,e⟩ := hx
    rw [show u = NUM_v i from e]
    subst k
    apply fullOptionCase (NUM_v i) (ctorFast rfl) (ctorFast rfl) (lookupFast rfl)
    apply bindKnown _ (numInc p _ i)
    · rfl
    · exact lookupFast rfl
    · exact moreArgs (lookupFast rfl) (moreArgs rfl rfl)
    apply bindKnown _ ass
    · rfl
    · exact lookupFast rfl
    · exact moreArgs (lookupFast rfl) (moreArgs (lookupFast rfl) rfl)
    apply bindKnown _ (numInc p _ i)
    · rfl
    · exact lookupFast rfl
    · exact moreArgs (lookupFast rfl) (moreArgs rfl rfl)
    apply bindKnown _ (numSub p _ (i+1) r lo)
    · rfl
    · exact lookupFast rfl
    · exact moreArgs (lookupFast rfl) (moreArgs (lookupFast rfl) rfl)
    apply letCall sub
    · rfl
    · exact lookupLong rfl
    · exact moreArgs (lookupFast rfl) (moreArgs (lookupFast rfl) (moreArgs (lookupFast rfl) rfl))
    intro y
    rw [cf.cf]
    apply local_elim
    have ctor : ∀ e : env_ctor, nsLookup e (Short (mlit "Inr")) =
        some (1,TypeStamp (mlit "Inr") 4 1) →
        do_con_check e (some (Short (mlit "Inr"))) 1 ∧
        build_conv e (some (Short (mlit "Inr"))) [y] =
          some (Conv (some (TypeStamp (mlit "Inr") 4 1)) [y]) := by
      intro e he
      simp [do_con_check,build_conv,he]
    refine ⟨[y],Conv (some (TypeStamp (mlit "Inr") 4 1)) [y],(ctor _ (ctorFast rfl)).1,
      (ctor _ (ctorFast rfl)).2,moreArgs (lookupFast rfl) rfl,?_⟩
    rintro s ⟨l,g,sp,⟨a,j⟩,v⟩
    exact ⟨l,g,sp,⟨a,y,rfl,j⟩,v⟩

end Aux.M7PartA
