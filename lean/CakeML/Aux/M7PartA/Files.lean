import CakeML.Aux.M7PartA.Open
noncomputable section
namespace Aux.M7PartA
open Classical HOL mlstring ast «namespace» semanticPrimitives cfHeapsBase cfHeaps cfApp cf TextIOProg
open cfNormalise ml_prog
variable {φ : Type} {p : ffi_proj φ} {H : hprop} {Q : res → hprop}
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def readFile (p : ffi_proj φ) (file op : v) (args : v → List v) (H : hprop) (R : v → hprop) :=
  app p TextIO_openIn_v [file] H (POSTve (fun _ _ => False) (fun y s => y = badV ∧ R noneV s)) ∨
  ∃ O : v → hprop, app p TextIO_openIn_v [file] H (POSTv O) ∧
    ∀ i, ∃ S, app p op (args i) (O i) (POSTv S) ∧
      ∀ y, app p TextIO_closeIn_v [i] (S y) (POSTv fun _ => R (someV y))

theorem check_inputAllTokensFile (c file f g : v) {R : v → hprop}
    (h : readFile p file TextIO_inputAllTokens_v (fun i => [c,i,f,g]) H R) :
    app p TextIO_inputAllTokensFile_v [c,file,f,g] H (POSTv R) := by
  unfold TextIO_inputAllTokensFile_v
  apply runMany
  · rfl
  · rfl
  · rfl
  simp only [extend_env_rec,extend_env_v_rec,ZIP]
  rcases h with bad | ⟨O,a,b⟩
  · exact failedOpen bad (ctorFast rfl) (ctorFast rfl) (lookupFast rfl) (lookupFast rfl)
  apply handleSuccess
  apply letCall a
  · rfl
  · exact lookupFast rfl
  · exact moreArgs (lookupFast rfl) rfl
  intro i
  obtain ⟨S,g',k⟩ := b i
  apply letCall g'
  · rfl
  · exact lookupFast rfl
  · exact moreArgs (lookupFast rfl) (moreArgs (lookupFast rfl) (moreArgs (lookupFast rfl) (moreArgs (lookupFast rfl) (rfl))))
  intro y
  apply letCall (k y)
  · rfl
  · exact lookupFast rfl
  · exact moreArgs (lookupFast rfl) rfl
  intro w
  exact returnSome y (ctorFast rfl) (lookupFast rfl) (fun _ => id)

theorem check_inputLinesFile (c file : v) {R : v → hprop}
    (h : readFile p file TextIO_inputLines_v (fun i => [c,i]) H R) :
    app p TextIO_inputLinesFile_v [c,file] H (POSTv R) := by
  unfold TextIO_inputLinesFile_v
  apply runMany
  · rfl
  · rfl
  · rfl
  simp only [extend_env_rec,extend_env_v_rec,ZIP]
  rcases h with bad | ⟨O,a,b⟩
  · exact failedOpen bad (ctorFast rfl) (ctorFast rfl) (lookupFast rfl) (lookupFast rfl)
  apply handleSuccess
  apply letCall a
  · rfl
  · exact lookupFast rfl
  · exact moreArgs (lookupFast rfl) rfl
  intro i
  obtain ⟨S,g',k⟩ := b i
  apply letCall g'
  · rfl
  · exact lookupFast rfl
  · exact moreArgs (lookupFast rfl) (moreArgs (lookupFast rfl) (rfl))
  intro y
  apply letCall (k y)
  · rfl
  · exact lookupFast rfl
  · exact moreArgs (lookupFast rfl) rfl
  intro w
  exact returnSome y (ctorFast rfl) (lookupFast rfl) (fun _ => id)


end Aux.M7PartA
