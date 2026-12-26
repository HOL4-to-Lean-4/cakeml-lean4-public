import CakeML.Aux.M13PartN.Eval
import CakeML.Aux.M12PartJ.Loop

/-! Restricting the locals of a wordLang state to a cut-set. -/

open Classical
noncomputable section
namespace Aux.M13PartN
open HOL

theorem cut_state_sub {α C F : Type} {names : HOL.num_set} {s s' : wordSem.state α C F}
    (h : wordSem.cut_state (names, LN) s = some s') :
    ∃ e, s' = {s with locals := e} ∧ sptree.wf e ∧
      ∀ n v, sptree.lookup n e = some v → sptree.lookup n s.locals = some v := by
  unfold wordSem.cut_state at h
  rw [_root_.Aux.M12PartJ.cut_env_single] at h
  unfold wordSem.cut_names at h
  split at h
  · cases h
    refine ⟨_, rfl, _root_.Aux.M12PartC.wf_inter _ _, ?_⟩
    intro n v hv
    rw [_root_.Aux.lookup_inter] at hv
    split at hv
    · exact hv
    · cases hv
  · cases h

end Aux.M13PartN
