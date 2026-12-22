import CakeML.Aux.M7PartA.All
import CakeML.Aux.M6PartD.Numbers
import CakeML.Basis.Word8ArrayProof
noncomputable section
namespace Aux.M7PartA
open Classical HOL mlstring ast «namespace» semanticPrimitives cfHeapsBase cfHeaps cfApp cf TextIOProg
open cfNormalise ml_prog ml_translator set_sep mlbasicsProg
open Aux.M6PartD (frameCall frameLeft numTest numInc)
variable {φ : Type} {p : ffi_proj φ} {H J : hprop} {Q : res → hprop}
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def bufPat := Pcon (some (Short (mlit "InstreamBuffered")))
  [Pvar (mlit "fd"),Pvar (mlit "rref"),Pvar (mlit "wref"),Pvar (mlit "surplus")]

theorem bufMatch {e : sem_env v} {a u : exp} (f rr wr b : v)
    (h0 : nsLookup e.c (Short (mlit "InstreamBuffered")) =
      some (4,TypeStamp (mlit "InstreamBuffered") 15 0))
    (hx : exp2v e u = some (Conv instreambuffered_con_stamp [f,rr,wr,b]))
    (h : cf.cf p a (extend_env (pat_bindings bufPat).reverse [f,rr,wr,b] e) H Q) :
    cf.cf p (Mat u [(bufPat,a)]) e H Q := by
  rw [cf.cf]
  apply local_elim
  refine ⟨_,hx,?_⟩
  simp only [List.map_cons,List.map_nil,cf_cases]
  apply local_elim
  constructor
  · have eq : ∀ i j, v_of_pat_norest e.c bufPat i j =
        some (Conv instreambuffered_con_stamp [f,rr,wr,b]) ↔ i = [f,rr,wr,b] ∧ j = [] := by
      intro i j
      rcases i with _|⟨_,_|⟨_,_|⟨_,_|⟨_,_|_⟩⟩⟩⟩ <;> cases j <;>
        simp [bufPat,v_of_pat_norest,v_of_pat,v_of_pat_list,h0,instreambuffered_con_stamp,OPTION_MAP]
    rw [if_pos ⟨_,_,(eq _ _).mpr ⟨rfl,rfl⟩⟩]
    intro i j hij
    obtain ⟨rfl,rfl⟩ := (eq _ _).mp hij
    exact ⟨trivial,h⟩
  · intro s
    simp [validate_pat,bufPat,pat_typechecks,pmatch,pmatch_list,h0,same_type,same_ctor,
      LENGTH,pat_without_Pref_Pas,pat_bindings,pats_bindings,ALL_DISTINCT,
      instreambuffered_con_stamp,OPTION_MAP]
    repeat' constructor
    all_goals intro h; have z := congrArg keyOf h; revert z; decide

theorem bindKnown {e : sem_env v} {n : Option mlstring} {b : exp} {xs : List exp}
    {f : v} {ys : List v} {op : exp} {args : List exp} (x : v)
    (h : app p f ys H (POSTv fun u => STAR (set_sep.cond (u = x)) J))
    (hd : dest_opapp (App Opapp xs) = some (op,args))
    (hf : exp2v e op = some f) (ha : exp2v_list e args = some ys)
    (next : cf.cf p b {e with v := nsOptBind n x e.v} J Q) :
    cf.cf p (Let n (App Opapp xs) b) e H Q := by
  apply letCall h hd hf ha
  intro y
  apply onHeap
  rintro s ⟨_,t,d,⟨rfl,rfl⟩,j⟩
  rw [(SPLIT_emp1 ..).mp d] at j
  exact ⟨J,j,next⟩

def cells (rr wr b : v) (r w : Nat) (xs : List word8) :=
  STAR (STAR (REF rr (NUM_v r)) (REF wr (NUM_v w))) (W8ARRAY b xs)

theorem derefKnown (p : ffi_proj φ) (x y : v) :
    app p deref_v [x] (REF x y) (POSTv fun u => STAR (set_sep.cond (u = y)) (REF x y)) := by
  simpa only [eq_comm] using deref_spec p x y

theorem readR (p : ffi_proj φ) (K : hprop) (rr wr b : v) (r w : Nat) (xs : List word8) :
    app p deref_v [rr] (STAR K (cells rr wr b r w xs))
      (POSTv fun u => STAR (set_sep.cond (u = NUM_v r)) (STAR K (cells rr wr b r w xs))) :=
  frameLeft _ (frameCall _ (frameCall _ (derefKnown p rr _)))

theorem readW (p : ffi_proj φ) (K : hprop) (rr wr b : v) (r w : Nat) (xs : List word8) :
    app p deref_v [wr] (STAR K (cells rr wr b r w xs))
      (POSTv fun u => STAR (set_sep.cond (u = NUM_v w)) (STAR K (cells rr wr b r w xs))) :=
  frameLeft _ (frameCall _ (frameLeft _ (derefKnown p wr _)))

theorem guardStep (i : v) {R : v → hprop}
    (h : app p TextIO_refillBuffer_with_read_v [i] H (POSTv R))
    (k : ∀ x s, R x s → ∃ f rr wr b r w xs K, i = Conv instreambuffered_con_stamp [f,rr,wr,b] ∧
      STAR K (cells rr wr b r w xs) s ∧ app p eq_v [NUM_v w,NUM_v r] (STAR K (cells rr wr b r w xs)) Q) :
    app p TextIO_refillBuffer_with_read_guard_v [i] H Q := by
  unfold TextIO_refillBuffer_with_read_guard_v
  apply runOne rfl
  simp only [extend_env_rec,extend_env_v_rec,ZIP]
  apply letCall h
  · rfl
  · exact lookupFast rfl
  · exact moreArgs (lookupFast rfl) rfl
  intro x
  apply onHeap
  intro s a
  obtain ⟨f,rr,wr,b,r,w,xs,K,rfl,j,g⟩ := k x s a
  refine ⟨_,j,?_⟩
  apply bufMatch f rr wr b (ctorFast rfl) (lookupFast rfl)
  apply bindKnown _ (readR p K rr wr b r w xs)
  · rfl
  · exact lookupFast rfl
  · exact moreArgs (lookupFast rfl) rfl
  apply bindKnown _ (readW p K rr wr b r w xs)
  · rfl
  · exact lookupFast rfl
  · exact moreArgs (lookupFast rfl) rfl
  rw [cf.cf]
  apply local_elim
  exact ⟨_,_,lookupFast rfl,moreArgs (lookupFast rfl) (moreArgs (lookupFast rfl) rfl),g⟩
end Aux.M7PartA
