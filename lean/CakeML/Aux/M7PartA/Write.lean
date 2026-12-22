import CakeML.Aux.M7PartA.Alloc
import CakeML.Basis.FsFFIProps
noncomputable section
namespace Aux.M7PartA
open Classical HOL mlstring ast «namespace» semanticPrimitives cfHeapsBase cfHeaps cfApp cf TextIOProg
open cfNormalise ml_prog ml_translator set_sep mlbasicsProg
open Aux.M6PartD (frameCall frameLeft numTest numInc)
variable {φ : Type} {p : ffi_proj φ} {H J : hprop} {Q : res → hprop}
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

open fsFFI fsFFIProps

theorem finishUnit {e : sem_env v} (h : SEP_IMP H (Q (.Val (UNIT_v ())))) :
    cf.cf p (Con none []) e H Q := by
  rw [cf.cf]
  apply local_elim
  exact ⟨[],Conv none [],trivial,rfl,rfl,h⟩

theorem stepWrite (fd : v) (n i : Nat)
    (zero : n = 0 → SEP_IMP H (Q (.Val (UNIT_v ()))))
    (step : 0 < n → ∃ R, app p TextIO_writei_v [fd,NUM_v n,NUM_v i] H (POSTv R) ∧
      ∀ y t, R y t → ∃ m K, y = NUM_v m ∧ m ≤ n ∧ K t ∧
        (m < n → app p TextIO_write_v [fd,NUM_v (n-m),NUM_v (i+m)] K Q) ∧
        (m = n → SEP_IMP K (Q (.Val (UNIT_v ()))))) :
    app p TextIO_write_v [fd,NUM_v n,NUM_v i] H Q := by
  unfold TextIO_write_v
  apply runMany
  · rfl
  · rfl
  · rfl
  simp only [extend_env_rec,extend_env_v_rec,ZIP]
  apply bindKnown _ (numTest p _ n 0)
  · rfl
  · exact lookupFast rfl
  · exact moreArgs (lookupFast rfl) (moreArgs rfl rfl)
  rw [cf.cf]
  apply local_elim
  refine ⟨_,_,lookupFast rfl,show BOOL (n=0) (Boolv (n=0)) from rfl,fun h => finishUnit (zero h),?_⟩
  intro hn
  obtain ⟨R,a,k⟩ := step (Nat.pos_of_ne_zero hn)
  apply letCall a
  · rfl
  · exact lookupFast rfl
  · exact moreArgs (lookupFast rfl) (moreArgs (lookupFast rfl) (moreArgs (lookupFast rfl) rfl))
  intro y
  apply onHeap
  intro t h
  obtain ⟨m,K,rfl,le,hk,more,done⟩ := k y t h
  refine ⟨K,hk,?_⟩
  apply bindKnown _ (Aux.M6PartD.numLess p K m n)
  · rfl
  · exact lookupFast rfl
  · exact moreArgs (lookupFast rfl) (moreArgs (lookupFast rfl) rfl)
  rw [cf.cf]
  apply local_elim
  refine ⟨Boolv (m<n),m<n,lookupFast rfl,rfl,?_,fun h => finishUnit (done (by omega))⟩
  intro lt
  apply bindKnown _ (addNums p K i m)
  · rfl
  · exact lookupFast rfl
  · exact moreArgs (lookupFast rfl) (moreArgs (lookupFast rfl) rfl)
  apply bindKnown _ (numSub p K n m le)
  · rfl
  · exact lookupFast rfl
  · exact moreArgs (lookupFast rfl) (moreArgs (lookupFast rfl) rfl)
  rw [cf.cf]
  apply local_elim
  exact ⟨_,_,lookupFast rfl,moreArgs (lookupFast rfl) (moreArgs (lookupFast rfl)
    (moreArgs (lookupFast rfl) rfl)),more lt⟩

theorem splitWrite (xs : List word8) (i n m : Nat) (le : m ≤ n) :
    TAKE m (MAP (CHR ∘ w2n) (DROP i xs)) ++
      TAKE (n-m) (MAP (CHR ∘ w2n) (DROP (i+m) xs)) =
    TAKE n (MAP (CHR ∘ w2n) (DROP i xs)) := by
  have h := List.take_append_drop m ((List.map (CHR ∘ w2n) (xs.drop i)).take n)
  rw [List.take_take,Nat.min_eq_left le,List.drop_take,← List.map_drop,List.drop_drop] at h
  exact h

theorem writeWf {fs : IO_fs} {fd pos : Nat} {l : List char} (wf : wfFS fs)
    (hc : get_fd_content fs fd = some (l,pos)) (k q : Nat) (c : List char) :
    wfFS (fsupdate fs fd k q c) := by
  obtain ⟨_,_,_,h,_⟩ := wf.1 fd (get_fd_content_validFD _ _ _ _ hc)
  exact wfFS_fsupdate _ _ _ _ _ wf (Aux.ALOOKUP_some_MEM_fst _ _ _ h)


theorem withoutError {f : v} {args : List v} {R E : v → hprop}
    (h : app p f args H (POSTve R E)) (g : ∀ e t, E e t → False) :
    app p f args H (POSTv R) := by
  apply app_weaken _ _ _ _ _ _ h
  intro x t a
  cases x with
  | Exn e => exact (g e t a).elim
  | _ => exact a

end Aux.M7PartA
