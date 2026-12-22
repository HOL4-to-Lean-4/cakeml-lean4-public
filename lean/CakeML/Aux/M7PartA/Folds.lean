import CakeML.Aux.M7PartA.Loops
noncomputable section
namespace Aux.M7PartA
open Classical HOL mlstring ast «namespace» semanticPrimitives cfHeapsBase cfHeaps cfApp cf TextIOProg
open cfNormalise ml_prog
variable {φ : Type} {p : ffi_proj φ} {H : hprop} {Q : res → hprop}
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

open ml_translator (Arrow)
open set_sep (STAR emp)

theorem arrowFrame {α β : Type} {a : α → v → Prop} {b : β → v → Prop}
    {f : α → β} {fv xv : v} {x : α} (hf : Arrow a b f fv) (hx : a x xv) :
    app p fv [xv] H (POSTv fun y s => b (f x) y ∧ H s) := by
  have h : app p fv [xv] emp (POSTv fun y => set_sep.cond (b (f x) y)) := by
    rw [app]
    exact Arrow_IMP_app_basic p a b _ _ hf _ _ hx
  apply app_wgframe p _ _ _ _ H _ _ h
  · exact fun t ht => ⟨EMPTY,t,(SPLIT_emp1 ..).mpr rfl,rfl,ht⟩
  rintro r s ⟨i,j,d,g,k⟩
  cases r with
  | Val z =>
    obtain ⟨rfl,w⟩ := g
    rw [(SPLIT_emp1 ..).mp d] at k
    exact ⟨s,EMPTY,(SPLIT_emp2 ..).mpr rfl,⟨w,k⟩,fun _ => True,trivial⟩
  | _ => exact g.2.elim

theorem arrowTwo {α β : Type} {a : α → v → Prop} {b : β → v → Prop}
    {f : α → β → β} {fv xv yv : v} {x : α} {y : β}
    (hf : Arrow a (Arrow b b) f fv) (hx : a x xv) (hy : b y yv) :
    app p fv [xv,yv] H (POSTv fun z s => b (f x y) z ∧ H s) := by
  rw [app]
  have h := arrowFrame (p := p) (H := H) hf hx
  rw [app] at h
  refine app_basic_weaken _ _ _ _ _ _ ?_ h
  intro r t hr
  cases r with
  | Val u => exact ⟨H,t,EMPTY,(SPLIT_emp2 ..).mpr rfl,hr.2,rfl,arrowFrame hr.1 hy⟩
  | _ => exact hr

theorem returnVar {e : sem_env v} {n : mlstring} {y : v}
    (h : exp2v e (Var (Short n)) = some y)
    (k : set_sep.SEP_IMP H (Q (Val y))) : cf.cf p (Var (Short n)) e H Q := by
  unfold Var
  rw [cf.cf]
  apply local_elim
  exact ⟨y,h,k⟩

theorem step_fold_chars_loop (f i y : v) {R : v → hprop}
    (h : app p TextIO_input1_v [i] H (POSTv R))
    (k : ∀ x s, R x s →
      (x = noneV ∧ Q (Val y) s) ∨
      ∃ z J S, x = someV z ∧ J s ∧ app p f [z,y] J (POSTv S) ∧
        ∀ u, app p TextIO_fold_chars_loop_v [f,i,u] (S u) Q) :
    app p TextIO_fold_chars_loop_v [f,i,y] H Q := by
  unfold TextIO_fold_chars_loop_v
  apply runMany
  · rfl
  · rfl
  · rfl
  simp only [extend_env_rec,extend_env_v_rec,ZIP]
  apply letCall h
  · rfl
  · exact lookupFast rfl
  · exact moreArgs (lookupFast rfl) rfl
  intro x
  apply onHeap
  intro s a
  rcases k x s a with ⟨rfl,b⟩ | ⟨z,J,S,rfl,j,g,m⟩
  · refine ⟨_,b,?_⟩
    apply emptyOptionCase (ctorFast rfl) (ctorFast rfl) (lookupFast rfl)
    exact returnVar (lookupFast rfl) (fun _ => id)
  · refine ⟨J,j,?_⟩
    apply fullOptionCase z (ctorFast rfl) (ctorFast rfl) (lookupFast rfl)
    apply letCall g
    · rfl
    · exact lookupFast rfl
    · exact moreArgs (lookupFast rfl) (moreArgs (lookupFast rfl) rfl)
    intro u
    rw [cf.cf]
    apply local_elim
    refine ⟨_,_,lookupFast rfl,?_,m u⟩
    exact moreArgs (lookupFast rfl) (moreArgs (lookupFast rfl) (moreArgs (lookupFast rfl) (rfl)))

theorem step_fold_lines_loop (c f i y : v) {R : v → hprop}
    (h : app p TextIO_inputLineWith_v [c,i] H (POSTv R))
    (k : ∀ x s, R x s →
      (x = noneV ∧ Q (Val y) s) ∨
      ∃ z J S, x = someV z ∧ J s ∧ app p f [z,y] J (POSTv S) ∧
        ∀ u, app p TextIO_fold_lines_loop_v [c,f,i,u] (S u) Q) :
    app p TextIO_fold_lines_loop_v [c,f,i,y] H Q := by
  unfold TextIO_fold_lines_loop_v
  apply runMany
  · rfl
  · rfl
  · rfl
  simp only [extend_env_rec,extend_env_v_rec,ZIP]
  apply letCall h
  · rfl
  · exact lookupFast rfl
  · exact moreArgs (lookupFast rfl) (moreArgs (lookupFast rfl) rfl)
  intro x
  apply onHeap
  intro s a
  rcases k x s a with ⟨rfl,b⟩ | ⟨z,J,S,rfl,j,g,m⟩
  · refine ⟨_,b,?_⟩
    apply emptyOptionCase (ctorFast rfl) (ctorFast rfl) (lookupFast rfl)
    exact returnVar (lookupFast rfl) (fun _ => id)
  · refine ⟨J,j,?_⟩
    apply fullOptionCase z (ctorFast rfl) (ctorFast rfl) (lookupFast rfl)
    apply letCall g
    · rfl
    · exact lookupFast rfl
    · exact moreArgs (lookupFast rfl) (moreArgs (lookupFast rfl) rfl)
    intro u
    rw [cf.cf]
    apply local_elim
    refine ⟨_,_,lookupFast rfl,?_,m u⟩
    exact moreArgs (lookupFast rfl) (moreArgs (lookupFast rfl) (moreArgs (lookupFast rfl) (moreArgs (lookupFast rfl) (rfl))))


end Aux.M7PartA
