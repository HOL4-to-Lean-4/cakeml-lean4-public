import CakeML.Aux.M7PartA.Loops
noncomputable section
namespace Aux.M7PartA
open Classical HOL mlstring ast «namespace» semanticPrimitives cfHeapsBase cfHeaps cfApp cf TextIOProg
open cfNormalise ml_prog
variable {φ : Type} {p : ffi_proj φ} {H : hprop} {Q : res → hprop}
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

theorem lookupLong {e : sem_env v} {m n : mlstring} {x : v}
    (h : (do
        let mod ← byName m (match e.v with | .Bind _ l => l)
        byName n (match mod with | .Bind l _ => l)) = some x) :
    exp2v e (Var (Long m (Short n))) = some x := by
  unfold Var exp2v
  cases hv : e.v with
  | Bind l ms =>
    simp only [hv] at h
    simp only [nsLookup,byName_eq]
    cases g : byName m ms with
    | none => simp [g] at h
    | some u =>
      cases u with
      | Bind a b => simp [g] at h; exact (byName_eq n a).trans h

def consV (x y : v) := Conv (some (TypeStamp (mlit "::") 1 1)) [x,y]

theorem bindCons {e : sem_env v} {n : mlstring} {b : exp} {u w : exp} (x y : v)
    (he : nsLookup e.c (Short (mlit "::")) = some (2,TypeStamp (mlit "::") 1 1))
    (hx : exp2v e u = some x) (hy : exp2v e w = some y)
    (h : cf.cf p b {e with v := nsBind n (consV x y) e.v} H Q) :
    cf.cf p (Let (some n) (Con (some (Short (mlit "::"))) [u,w]) b) e H Q := by
  rw [cf.cf,if_neg (by simp [is_bound_Fun])]
  apply local_elim
  refine ⟨POSTv (fun z s => z = consV x y ∧ H s),⟨?_,noExit ..⟩,?_⟩
  · rw [cf.cf]
    apply local_elim
    exact ⟨[x,y],consV x y,by simp [do_con_check,he],by simp [build_conv,he,consV],
      moreArgs hx (moreArgs hy rfl),fun _ a => ⟨rfl,a⟩⟩
  · intro z
    apply onHeap
    rintro s ⟨rfl,a⟩
    exact ⟨_,a,h⟩

theorem step_inputLines_aux (c i a : v) {R : v → hprop}
    (h : app p TextIO_inputLineWith_v [c,i] H (POSTv R))
    (k : ∀ x s, R x s →
      (x = noneV ∧ ∃ J, J s ∧ app p ListProg.reverse_v [a] J Q) ∨
      ∃ z J, x = someV z ∧ J s ∧ app p TextIO_inputLines_aux_v [c,i,consV z a] J Q) :
    app p TextIO_inputLines_aux_v [c,i,a] H Q := by
  unfold TextIO_inputLines_aux_v
  apply runMany
  · rfl
  · rfl
  · rfl
  simp only [extend_env_rec,extend_env_v_rec,ZIP]
  apply letCall h
  · rfl
  · exact lookupFast rfl
  · exact moreArgs (lookupFast rfl) (moreArgs (lookupFast rfl) (rfl))
  intro x
  apply onHeap
  intro s b
  rcases k x s b with ⟨rfl,J,j,u⟩ | ⟨z,J,rfl,j,u⟩
  · refine ⟨J,j,?_⟩
    apply emptyOptionCase (ctorFast rfl) (ctorFast rfl) (lookupFast rfl)
    rw [cf.cf]
    apply local_elim
    exact ⟨_,_,lookupLong rfl,moreArgs (lookupFast rfl) rfl,u⟩
  · refine ⟨J,j,?_⟩
    apply fullOptionCase z (ctorFast rfl) (ctorFast rfl) (lookupFast rfl)
    apply bindCons z a (ctorFast rfl) (lookupFast rfl) (lookupFast rfl)
    rw [cf.cf]
    apply local_elim
    refine ⟨_,_,lookupFast rfl,?_,u⟩
    exact moreArgs (lookupFast rfl) (moreArgs (lookupFast rfl) (moreArgs (lookupFast rfl) (rfl)))

theorem step_inputAllTokens_aux (c i f g a : v) {R : v → hprop}
    (h : app p TextIO_inputLineTokens_v [c,i,f,g] H (POSTv R))
    (k : ∀ x s, R x s →
      (x = noneV ∧ ∃ J, J s ∧ app p ListProg.reverse_v [a] J Q) ∨
      ∃ z J, x = someV z ∧ J s ∧ app p TextIO_inputAllTokens_aux_v [c,i,f,g,consV z a] J Q) :
    app p TextIO_inputAllTokens_aux_v [c,i,f,g,a] H Q := by
  unfold TextIO_inputAllTokens_aux_v
  apply runMany
  · rfl
  · rfl
  · rfl
  simp only [extend_env_rec,extend_env_v_rec,ZIP]
  apply letCall h
  · rfl
  · exact lookupFast rfl
  · exact moreArgs (lookupFast rfl) (moreArgs (lookupFast rfl) (moreArgs (lookupFast rfl) (moreArgs (lookupFast rfl) (rfl))))
  intro x
  apply onHeap
  intro s b
  rcases k x s b with ⟨rfl,J,j,u⟩ | ⟨z,J,rfl,j,u⟩
  · refine ⟨J,j,?_⟩
    apply emptyOptionCase (ctorFast rfl) (ctorFast rfl) (lookupFast rfl)
    rw [cf.cf]
    apply local_elim
    exact ⟨_,_,lookupLong rfl,moreArgs (lookupFast rfl) rfl,u⟩
  · refine ⟨J,j,?_⟩
    apply fullOptionCase z (ctorFast rfl) (ctorFast rfl) (lookupFast rfl)
    apply bindCons z a (ctorFast rfl) (lookupFast rfl) (lookupFast rfl)
    rw [cf.cf]
    apply local_elim
    refine ⟨_,_,lookupFast rfl,?_,u⟩
    exact moreArgs (lookupFast rfl) (moreArgs (lookupFast rfl) (moreArgs (lookupFast rfl) (moreArgs (lookupFast rfl) (moreArgs (lookupFast rfl) (rfl)))))


end Aux.M7PartA
