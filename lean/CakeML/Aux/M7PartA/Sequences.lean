import CakeML.Aux.M7PartA.Calls
noncomputable section
namespace Aux.M7PartA
open Classical HOL mlstring ast «namespace» semanticPrimitives cfHeapsBase cfHeaps cfApp cf TextIOProg
open cfNormalise ml_prog
variable {φ : Type} {p : ffi_proj φ} {H : hprop} {Q : res → hprop}
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

theorem letCall {e : sem_env v} {n : Option mlstring} {b : exp} {xs : List exp}
    {f : v} {ys : List v} {R : v → hprop} {op : exp} {args : List exp}
    (h : app p f ys H (POSTv R))
    (hd : dest_opapp (App Opapp xs) = some (op,args))
    (hf : exp2v e op = some f) (ha : exp2v_list e args = some ys)
    (next : ∀ x, cf.cf p b {e with v := nsOptBind n x e.v} (R x) Q) :
    cf.cf p (Let n (App Opapp xs) b) e H Q := by
  rw [cf.cf,if_neg (by cases n <;> simp [is_bound_Fun])]
  apply local_elim
  refine ⟨POSTv R,⟨?_,noExit ..⟩,next⟩
  rw [cf.cf]
  simp only [hd]
  apply local_elim
  exact ⟨_,_,hf,ha,h⟩

theorem via_inputLinesStdIn (c : v) {R : v → hprop}
    (h : app p TextIO_openStdIn_v [Conv none []] H (POSTv R))
    (g : ∀ i, app p TextIO_inputLines_v [c,i] (R i) Q) :
    app p TextIO_inputLinesStdIn_v [c] H Q := by
  unfold TextIO_inputLinesStdIn_v
  apply runOne rfl
  simp only [extend_env_rec,extend_env_v_rec,ZIP]
  rw [cf.cf,if_neg (by simp [is_bound_Fun])]
  apply local_elim
  refine ⟨POSTv (fun x s => x = Conv none [] ∧ H s),⟨?_,noExit ..⟩,?_⟩
  · rw [cf.cf]
    apply local_elim
    exact ⟨[],Conv none [],trivial,rfl,rfl,fun _ a => ⟨rfl,a⟩⟩
  intro x
  apply onHeap
  rintro s ⟨rfl,a⟩
  refine ⟨H,a,?_⟩
  apply letCall h
  · rfl
  · exact lookupFast rfl
  · exact moreArgs (lookupFast rfl) rfl
  intro i
  rw [cf.cf]
  apply local_elim
  exact ⟨_,_,lookupFast rfl,moreArgs (lookupFast rfl) (moreArgs (lookupFast rfl) rfl),g i⟩

def bufferPat :=
  Pcon (some (Short (mlit "InstreamBuffered"))) [Pvar (mlit "fd"), Pvar (mlit "rref"),
    Pvar (mlit "wref"), Pvar (mlit "surplus")]

theorem bufferMatch {e : sem_env v} {x : exp} {fd r w a : v} {body : exp}
    (he : nsLookup e.c (Short (mlit "InstreamBuffered")) =
      some (4,TypeStamp (mlit "InstreamBuffered") 15 0))
    (hx : exp2v e x = some (Conv instreambuffered_con_stamp [fd,r,w,a]))
    (h : cf.cf p body (extend_env (pat_bindings bufferPat).reverse [fd,r,w,a] e) H Q) :
    cf.cf p (Mat x [(bufferPat,body)]) e H Q := by
  have eq : ∀ i j, v_of_pat_norest e.c bufferPat i j =
      some (Conv instreambuffered_con_stamp [fd,r,w,a]) ↔ i = [fd,r,w,a] ∧ j = [] := by
    intro i j
    rcases i with _|⟨y,_|⟨z,_|⟨t,_|⟨u,_|l⟩⟩⟩⟩ <;> cases j <;>
      simp [v_of_pat_norest,bufferPat,v_of_pat,v_of_pat_list,he,instreambuffered_con_stamp,OPTION_MAP]
  rw [cf.cf]
  apply local_elim
  refine ⟨_,hx,?_⟩
  simp only [List.map_cons,List.map_nil,cf_cases]
  apply local_elim
  constructor
  · rw [if_pos ⟨_,_,(eq _ _).mpr ⟨rfl,rfl⟩⟩]
    intro i j hij
    obtain ⟨rfl,rfl⟩ := (eq _ _).mp hij
    exact ⟨trivial,h⟩
  · intro s
    refine ⟨?_,?_,?_⟩
    · simp [pat_typechecks,bufferPat,instreambuffered_con_stamp,OPTION_MAP,pmatch,pmatch_list,
        he,same_type,same_ctor,LENGTH]
    · simp [bufferPat,pat_without_Pref_Pas]
    · simp [bufferPat,pat_bindings,pats_bindings,ALL_DISTINCT]
      repeat' constructor
      all_goals intro ha; have := congrArg keyOf ha; contradiction

theorem via_closeIn (fd r w a : v) (h : app p TextIO_raw_closeIn_v [fd] H Q) :
    app p TextIO_closeIn_v [Conv instreambuffered_con_stamp [fd,r,w,a]] H Q := by
  unfold TextIO_closeIn_v
  apply runOne rfl
  simp only [extend_env_rec,extend_env_v_rec,ZIP]
  apply bufferMatch (fd := fd) (r := r) (w := w) (a := a) (ctorFast rfl) (lookupFast rfl)
  rw [cf.cf]
  apply local_elim
  exact ⟨_,_,lookupFast rfl,moreArgs (lookupFast rfl) rfl,h⟩


end Aux.M7PartA
