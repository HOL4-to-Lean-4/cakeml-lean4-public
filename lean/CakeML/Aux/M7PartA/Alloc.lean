import CakeML.Aux.M7PartA.Copy
import CakeML.Aux.M7PartA.Extend
import CakeML.Aux.M6PartD.Refs
noncomputable section
namespace Aux.M7PartA
open Classical HOL mlstring ast «namespace» semanticPrimitives cfHeapsBase cfHeaps cfApp cf TextIOProg
open cfNormalise ml_prog ml_translator set_sep mlbasicsProg
open Aux.M6PartD (frameCall frameLeft numTest numInc)
variable {φ : Type} {p : ffi_proj φ} {H J : hprop} {Q : res → hprop}
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

open evaluate evaluateProps ml_monadBase Aux.M6PartD

theorem lessEval {e : sem_env v} {xs : List exp} (n m : Nat) (hx : vals e xs = some [NUM_v n,NUM_v m])
    (s : state φ) : evaluate s e [App (Test (Compare Lt) IntT) xs] = (s,Rval [Boolv (n < m)]) := by
  rw [valsEq] at hx
  rw [evaluate,(fix_clock_evaluate _ _ _ []).1,exp2v_list_REVERSE _ _ _ _ hx]
  have hd : do_app (s.refs,s.ffi) (Test (Compare Lt) IntT) [NUM_v n,NUM_v m] =
      some ((s.refs,s.ffi),Rval (Boolv (n < m))) := by
    delta do_app
    simp [NUM_v,do_test,dest_Litv,int_cmp]
  simp [REVERSE,hd,list_result]

theorem calcmin (p : ffi_proj φ) (H : hprop) (n m : Nat) :
    app p std_prelude.min_v [NUM_v n,NUM_v m] H
      (POSTv fun u => STAR (set_sep.cond (u = NUM_v (min n m))) H) := by
  unfold std_prelude.min_v
  apply moreArg
  apply lastArg
  apply ifEval (lessEval n m rfl)
  · intro h
    refine resultVal (x := NUM_v n) rfl (fun _ a => pureStar ?_ a)
    rw [Nat.min_eq_left (by omega)]
  · intro h
    refine resultVal (x := NUM_v m) rfl (fun _ a => pureStar ?_ a)
    rw [Nat.min_eq_right (by omega)]

theorem calcmax (p : ffi_proj φ) (H : hprop) (n m : Nat) :
    app p std_prelude.max_v [NUM_v n,NUM_v m] H
      (POSTv fun u => STAR (set_sep.cond (u = NUM_v (max n m))) H) := by
  unfold std_prelude.max_v
  apply moreArg
  apply lastArg
  apply ifEval (lessEval n m rfl)
  · intro h
    refine resultVal (x := NUM_v m) rfl (fun _ a => pureStar ?_ a)
    rw [Nat.max_eq_right (by omega)]
  · intro h
    refine resultVal (x := NUM_v n) rfl (fun _ a => pureStar ?_ a)
    rw [Nat.max_eq_left (by omega)]

theorem asciiZero (p : ffi_proj φ) (H : hprop) :
    app p Word8Prog.word8_fromint_v [NUM_v 48] H
      (POSTv fun u => STAR (set_sep.cond (u = Litv (Word8 (n2w 48)))) H) := by
  unfold Word8Prog.word8_fromint_v
  apply Aux.M6PartD.lastArg
  refine Aux.M6PartD.primVal (vs := [NUM_v 48]) rfl (by simp) ?_
  intro s
  delta do_app
  have hn : Num 48 = 48 := by
    have h := Classical.epsilon_spec (p := fun n : Nat => (48 : Int) = ↑n) ⟨48,rfl⟩
    exact (Int.ofNat_inj.mp h.symm)
  simp [NUM_v,check_type,do_conversion,the_Litv_IntLit,n2w,i2w,hn]

theorem makeBytes (p : ffi_proj φ) (H : hprop) (n : Nat) :
    app p Word8ArrayProg.Word8Array_array_v [NUM_v n,Litv (Word8 (n2w 48))] H
      (POSTv fun u => STAR H (W8ARRAY u (REPLICATE n (n2w 48)))) := by
  have hw : Word8Prog.WORD8 (n2w 48) (Litv (Word8 (n2w 48))) := by
    simp [Word8Prog.WORD8,WORD,WORD_v,Aux.dimindex_8,w2w,n2w,w2n]
  apply app_wgframe _ _ _ _ _ H _ _ (Word8ArrayProof.w8array_alloc_spec p n (NUM_v n) _ _ ⟨rfl,hw⟩)
  · exact fun t h => ⟨EMPTY,t,(SPLIT_emp1 ..).mpr rfl,rfl,h⟩
  rintro x s ⟨a,b,d,u,v⟩
  cases x with
  | Val y =>
    refine ⟨s,EMPTY,(SPLIT_emp2 ..).mpr rfl,?_,emp,rfl⟩
    change STAR H (W8ARRAY y (REPLICATE n (n2w 48))) s
    rw [Aux.M6PartD.swapStar]
    exact ⟨a,b,d,u,v⟩
  | _ => exact False.elim u.2


theorem letRef {e : sem_env v} {n : Option mlstring} {b : exp}
    (k : ∀ r, cf.cf p b {e with v := nsOptBind n r e.v} (STAR H (REF r (NUM_v 4))) Q) :
    cf.cf p (Let n (App Opref [Lit (IntLit 4)]) b) e H Q := by
  rw [cf.cf,if_neg (by simp [is_bound_Fun])]
  apply local_elim
  refine ⟨POSTv (fun r => STAR H (REF r (NUM_v 4))),⟨?_,noExit ..⟩,k⟩
  rw [cf.cf]
  apply local_elim
  exact ⟨NUM_v 4,rfl,fun _ _ h => h⟩

theorem newStream {e : sem_env v} {u : exp} (f rr wr b : v)
    (hc : nsLookup e.c (Short (mlit "InstreamBuffered")) =
      some (4,TypeStamp (mlit "InstreamBuffered") 15 0))
    (hx : exp2v_list e [u,Var (Short (mlit " v0")),Var (Short (mlit " v1")),Var (Short (mlit " v6"))] =
        some [f,rr,wr,b])
    (k : SEP_IMP H (Q (.Val (Conv instreambuffered_con_stamp [f,rr,wr,b])))) :
    cf.cf p (Con (some (Short (mlit "InstreamBuffered")))
      [u,Var (Short (mlit " v0")),Var (Short (mlit " v1")),Var (Short (mlit " v6"))]) e H Q := by
  rw [cf.cf]
  apply local_elim
  exact ⟨_,_,by simp [do_con_check,hc],by simp [build_conv,hc,instreambuffered_con_stamp,OPTION_MAP],hx,k⟩

def allocated (f : v) (H : hprop) (i : v) : hprop :=
  fun t => ∃ rr wr b xs, i = Conv instreambuffered_con_stamp [f,rr,wr,b] ∧
    1028 ≤ List.length xs ∧ List.length xs ≤ 65535 ∧ STAR (cells rr wr b 4 4 xs) H t

theorem packAlloc (H : hprop) (f rr wr b : v) (n : Nat) (lo : 1028 ≤ n) (hi : n ≤ 65535) :
    SEP_IMP (STAR (STAR (STAR H (W8ARRAY b (REPLICATE n (n2w 48)))) (REF wr (NUM_v 4))) (REF rr (NUM_v 4)))
      (allocated f H (Conv instreambuffered_con_stamp [f,rr,wr,b])) := by
  have len (m : Nat) : (REPLICATE m (n2w 48 : word8)).length = m := by
    induction m <;> simp_all [REPLICATE]
  rw [swapStar,swapStar (STAR H _),swapStar H]
  intro t h
  refine ⟨rr,wr,b,REPLICATE n (n2w 48),rfl,by rwa [len],by rwa [len],?_⟩
  unfold cells
  rw [Aux.M5PartB.starAssoc,Aux.M5PartB.starAssoc]
  exact h

theorem stdAlloc (p : ffi_proj φ) (n : Nat) (H : hprop) :
    app p TextIO_openStdInSetBufferSize_v [NUM_v n] H (POSTv (allocated raw_stdin_v H)) := by
  unfold TextIO_openStdInSetBufferSize_v
  apply runOne rfl
  simp only [extend_env_rec,extend_env_v_rec,ZIP]
  apply bindKnown _ (asciiZero p _)
  · rfl
  · exact lookupLong rfl
  · exact moreArgs rfl rfl
  apply bindKnown _ (addNums p _ n 4)
  · rfl
  · exact lookupFast rfl
  · exact moreArgs (lookupFast rfl) (moreArgs rfl rfl)
  apply bindKnown _ (calcmax p _ (n+4) 1028)
  · rfl
  · exact lookupFast rfl
  · exact moreArgs (lookupFast rfl) (moreArgs rfl rfl)
  apply bindKnown _ (calcmin p _ 65535 (max (n+4) 1028))
  · rfl
  · exact lookupFast rfl
  · exact moreArgs rfl (moreArgs (lookupFast rfl) rfl)
  apply letCall (makeBytes p _ (min 65535 (max (n+4) 1028)))
  · rfl
  · exact lookupLong rfl
  · exact moreArgs (lookupFast rfl) (moreArgs (lookupFast rfl) rfl)
  intro b
  apply letRef
  intro wr
  apply letRef
  intro rr
  apply newStream raw_stdin_v rr wr b (ctorFast rfl)
  · exact moreArgs (lookupFast rfl) (moreArgs (lookupFast rfl) (moreArgs (lookupFast rfl) (moreArgs (lookupFast rfl) rfl)))
  exact packAlloc _ _ _ _ _ (min 65535 (max (n+4) 1028)) (by omega) (by omega)

theorem fileAlloc (s : v) (n : Nat) {R E : v → hprop}
    (op : app p TextIO_raw_openIn_v [s] H (POSTve R E)) :
    app p TextIO_openInSetBufferSize_v [s,NUM_v n] H
      (POSTve (fun i t => ∃ f, allocated f (R f) i t) E) := by
  unfold TextIO_openInSetBufferSize_v
  apply runMany
  · rfl
  · rfl
  · rfl
  simp only [extend_env_rec,extend_env_v_rec,ZIP,Fun_body,Option.getD,Fun_params]
  rw [cf.cf,if_neg (by simp [is_bound_Fun])]
  apply local_elim
  refine ⟨POSTve R E,⟨?_,fun _ _ h => h,fun _ _ _ _ h => h,fun _ _ h => h⟩,?_⟩
  · rw [cf.cf]
    apply local_elim
    exact ⟨_,_,lookupFast rfl,moreArgs (lookupFast rfl) rfl,op⟩
  intro f
  apply bindKnown _ (asciiZero p _)
  · rfl
  · exact lookupLong rfl
  · exact moreArgs rfl rfl
  apply bindKnown _ (addNums p _ n 4)
  · rfl
  · exact lookupFast rfl
  · exact moreArgs (lookupFast rfl) (moreArgs rfl rfl)
  apply bindKnown _ (calcmax p _ (n+4) 1028)
  · rfl
  · exact lookupFast rfl
  · exact moreArgs (lookupFast rfl) (moreArgs rfl rfl)
  apply bindKnown _ (calcmin p _ 65535 (max (n+4) 1028))
  · rfl
  · exact lookupFast rfl
  · exact moreArgs rfl (moreArgs (lookupFast rfl) rfl)
  apply letCall (makeBytes p _ (min 65535 (max (n+4) 1028)))
  · rfl
  · exact lookupLong rfl
  · exact moreArgs (lookupFast rfl) (moreArgs (lookupFast rfl) rfl)
  intro b
  apply letRef
  intro wr
  apply letRef
  intro rr
  apply newStream f rr wr b (ctorFast rfl)
  · exact moreArgs (lookupFast rfl) (moreArgs (lookupFast rfl) (moreArgs (lookupFast rfl) (moreArgs (lookupFast rfl) rfl)))
  intro t h
  exact ⟨f,packAlloc (R f) f _ _ _ (min 65535 (max (n+4) 1028)) (by omega) (by omega) t h⟩

end Aux.M7PartA
