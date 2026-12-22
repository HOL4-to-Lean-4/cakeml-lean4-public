import CakeML.Aux.M7PartA.Collect
import CakeML.Aux.M7PartA.Folds
noncomputable section
namespace Aux.M7PartA
open Classical HOL mlstring ast «namespace» semanticPrimitives cfHeapsBase cfHeaps cfApp cf TextIOProg
open cfNormalise ml_prog ml_translator evaluate
variable {φ : Type} {p : ffi_proj φ} {H : hprop} {Q : res → hprop}
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

theorem sizeEval (s : state Unit) (e : sem_env v) (x : mlstring)
    (h : nsLookup e.v (Short (mlit "v1")) = some (Litv (StrLit x))) :
    evaluate s e [App Strlen [Var (Short (mlit "v1"))]] = (s,Rval [NUM_v (strlen x)]) := by
  have rev (a : exp) : REVERSE [a] = [a] := rfl
  have harg : evaluate s e (REVERSE [Var (Short (mlit "v1"))]) =
      (s,Rval [Litv (StrLit x)]) := by rw [rev,Var,evaluate.eq_7,h]
  have hx : fix_clock s (evaluate s e (REVERSE [Var (Short (mlit "v1"))])) =
      (s,Rval [Litv (StrLit x)]) := by rw [harg]; simp [fix_clock]
  have hop : do_app (s.refs,s.ffi) Strlen (REVERSE [Litv (StrLit x)]) =
      some ((s.refs,s.ffi), Rval (NUM_v (strlen x))) := by rfl
  rw [evaluate.eq_9,hx]
  simp only [reduceCtorEq,↓reduceIte,hop]
  rfl

theorem lengthArrow (e : sem_env v) : Arrow STRING_TYPE NUM strlen
    (Closure e (mlit "v1") (App Strlen [Var (Short (mlit "v1"))])) := by
  intro x u hu rs po
  rw [show u = Litv (StrLit x) from hu]
  refine ⟨_,_,[],po,NUM_v (strlen x),rfl,⟨rfl,0,0,?_⟩,rfl⟩
  rw [List.append_nil]
  apply sizeEval
  change nsLookup (nsBind (mlit "v1") (Litv (StrLit x)) e.v) (Short (mlit "v1")) = _
  cases e.v <;> simp [nsBind,nsLookup,ALOOKUP]

theorem outputStart {s : mlstring} (fd x : v)
    (hx : STRING_TYPE s x)
    (h : app p TextIO_output_aux_v [fd,x,NUM_v 0,NUM_v (strlen s)] H Q) :
    app p TextIO_output_v [fd,x] H Q := by
  unfold TextIO_output_v
  apply runMany
  · rfl
  · rfl
  · rfl
  simp only [extend_env_rec,extend_env_v_rec,ZIP]
  have hs : Arrow STRING_TYPE NUM strlen StringProg.string_size_v := lengthArrow _
  apply letCall (arrowFrame hs hx)
  · rfl
  · exact lookupLong rfl
  · exact moreArgs (lookupFast rfl) rfl
  intro y
  apply onHeap
  rintro t ⟨hy,a⟩
  rw [show y = NUM_v (strlen s) from hy]
  refine ⟨H,a,?_⟩
  rw [cf.cf]
  apply local_elim
  exact ⟨_,_,lookupFast rfl,moreArgs (lookupFast rfl) (moreArgs (lookupFast rfl)
    (moreArgs rfl (moreArgs (lookupFast rfl) rfl))),h⟩
end Aux.M7PartA
