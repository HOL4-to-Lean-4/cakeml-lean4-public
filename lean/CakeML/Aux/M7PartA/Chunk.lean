import CakeML.Aux.M7PartA.Single
noncomputable section
namespace Aux.M7PartA
open Classical HOL mlstring ast «namespace» semanticPrimitives cfHeapsBase cfHeaps cfApp cf TextIOProg
open cfNormalise ml_prog ml_translator set_sep mlbasicsProg
open Aux.M6PartD (frameCall frameLeft numTest numInc)
variable {φ : Type} {p : ffi_proj φ} {H J : hprop} {Q : res → hprop}
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

theorem calcLe (p : ffi_proj φ) (H : hprop) (n m : Nat) :
    app p le_v [NUM_v n,NUM_v m] H
      (POSTv fun u => STAR (set_sep.cond (u = Boolv (n ≤ m))) H) := by
  unfold le_v
  apply Aux.M6PartD.moreArg
  apply Aux.M6PartD.lastArg
  refine Aux.M6PartD.primVal (vs := [NUM_v n,NUM_v m]) rfl (by simp) ?_
  intro s
  delta do_app
  simp [NUM_v,do_test,dest_Litv,int_cmp]

theorem bindMin {e : sem_env v} {n : Option mlstring} {b c : exp} {u : mlstring} (l : Nat)
    (hc : exp2v e c = some (Boolv (l ≤ 2048))) (hu : exp2v e (Var (Short u)) = some (NUM_v l))
    (k : cf.cf p b {e with v := nsOptBind n (NUM_v (min l 2048)) e.v} H Q) :
    cf.cf p (Let n (ast.If c (Var (Short u)) (Lit (IntLit 2048))) b) e H Q := by
  rw [cf.cf,if_neg (by simp [is_bound_Fun])]
  apply local_elim
  refine ⟨POSTv (fun z s => z = NUM_v (min l 2048) ∧ H s),⟨?_,noExit ..⟩,?_⟩
  · rw [cf.cf]
    apply local_elim
    refine ⟨_,_,hc,rfl,?_,?_⟩
    · intro hl
      apply returnVar (y := NUM_v l) hu
      exact fun _ h => ⟨by rw [Nat.min_eq_left hl],h⟩
    · intro hl
      rw [cf.cf]
      apply local_elim
      exact fun _ h => ⟨by rw [Nat.min_eq_right (by omega)]; rfl,h⟩
  intro z
  apply onHeap
  rintro t ⟨rfl,h⟩
  exact ⟨_,h,k⟩

theorem chunkStep (x : v) (s : mlstring) (sv : v) (hs : STRING_TYPE s sv) (i z : Nat)
    (iz : i ≤ z) (sz : z ≤ strlen s) (xs : List word8) (bd : 2052 ≤ xs.length)
    (K : hprop)
    (stop : z = i → SEP_IMP (STAR K (W8ARRAY iobuff_loc xs)) (Q (.Val (UNIT_v ()))))
    (step : ∀ n, 0 < n → n ≤ 2048 → i+n ≤ z → ∃ R,
      app p TextIO_write_v [x,NUM_v n,NUM_v 0]
        (STAR K (W8ARRAY iobuff_loc (TAKE 4 xs ++ MAP (n2w ∘ ORD) (explode (substring s i n)) ++
          DROP (4+n) xs))) (POSTv R) ∧
      ∀ y, app p TextIO_output_aux_v [outVal x,sv,NUM_v (i+n),NUM_v z] (R y) Q) :
    app p TextIO_output_aux_v [outVal x,sv,NUM_v i,NUM_v z] (STAR K (W8ARRAY iobuff_loc xs)) Q := by
  unfold TextIO_output_aux_v
  apply runMany
  · rfl
  · rfl
  · rfl
  simp only [extend_env_rec,extend_env_v_rec,ZIP]
  apply bindKnown _ (calcLe p _ z i)
  · rfl
  · exact lookupFast rfl
  · exact moreArgs (lookupFast rfl) (moreArgs (lookupFast rfl) rfl)
  rw [cf.cf]
  apply local_elim
  refine ⟨Boolv (z ≤ i),z ≤ i,lookupFast rfl,rfl,fun h => finishUnit (stop (by omega)),?_⟩
  intro lt
  apply bindKnown _ (numSub p _ z i iz)
  · rfl
  · exact lookupFast rfl
  · exact moreArgs (lookupFast rfl) (moreArgs (lookupFast rfl) rfl)
  apply bindKnown _ (calcLe p _ (z-i) 2048)
  · rfl
  · exact lookupFast rfl
  · exact moreArgs (lookupFast rfl) (moreArgs rfl rfl)
  apply bindMin (z-i) (lookupFast rfl) (lookupFast rfl)
  let n := min (z-i) 2048
  have lim : n ≤ 2048 ∧ 0 < n ∧ i+n ≤ z := by unfold n; omega
  obtain ⟨R,w,k⟩ := step n lim.2.1 lim.1 lim.2.2
  apply bindKnown (UNIT_v ()) (frameLeft K (Word8ArrayProof.w8array_copyVec_spec p s sv i (NUM_v i)
    n (NUM_v n) xs iobuff_loc 4 (NUM_v 4) ⟨rfl,rfl,rfl,hs,by omega,by omega⟩))
  · rfl
  · exact lookupLong rfl
  · exact moreArgs (lookupFast rfl) (moreArgs (lookupFast rfl) (moreArgs (lookupFast rfl)
      (moreArgs (lookupFast rfl) (moreArgs rfl rfl))))
  apply bindKnown _ (unpackOut p _ x)
  · rfl
  · exact lookupFast rfl
  · exact moreArgs (lookupFast rfl) rfl
  apply letCall w
  · rfl
  · exact lookupFast rfl
  · exact moreArgs (lookupFast rfl) (moreArgs (lookupFast rfl) (moreArgs rfl rfl))
  intro y
  apply bindKnown _ (addNums p _ i n)
  · rfl
  · exact lookupFast rfl
  · exact moreArgs (lookupFast rfl) (moreArgs (lookupFast rfl) rfl)
  rw [cf.cf]
  apply local_elim
  exact ⟨_,_,lookupFast rfl,moreArgs (lookupFast rfl) (moreArgs (lookupFast rfl)
    (moreArgs (lookupFast rfl) (moreArgs (lookupFast rfl) rfl))),k y⟩
end Aux.M7PartA
