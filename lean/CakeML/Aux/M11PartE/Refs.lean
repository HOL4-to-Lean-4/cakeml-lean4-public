import CakeML.Aux.M11PartE.Basic

open Classical HOL
noncomputable section
namespace Aux.M11PartE

theorem update_subset {α β : Type} (r : fmap α β) (k : α) (v : β) :
    SUBSET (FDOM r) (FDOM (FUPDATE r (k, v))) := by
  intro i hi
  by_cases h : i = k
  · subst i
    simp [FDOM, FUPDATE]
  · simpa [FDOM, FUPDATE, h] using hi

theorem install_refs {κ φ α : Type} (vs : List bvlSem.v)
    (s t : bviSem.state κ φ) (v : bvlSem.v)
    (h : bviSem.do_install (α := α) vs s = semanticPrimitives.Rval (v, t)) :
    s.refs = t.refs := by
  unfold bviSem.do_install at h
  repeat' first
    | (split at h)
    | (dsimp only at h; split at h)
    | (contradiction)
    | (cases h; rfl)

theorem app_aux_refs {κ φ : Type} (op : closLang.op) (vs : List bvlSem.v)
    (s t : bviSem.state κ φ) (v : bvlSem.v)
    (h : bviSem.do_app_aux op vs s = some (some (v, t))) :
    SUBSET (FDOM s.refs) (FDOM t.refs) := by
  unfold bviSem.do_app_aux at h
  repeat' first
    | (split at h)
    | (dsimp only at h; split at h)
    | (contradiction)
    | (cases h; done)
    | (cases h; exact fun _ hi => hi)
    | (cases h; exact update_subset _ _ _)
  · obtain ⟨p, hp, he⟩ := Option.map_eq_some_iff.mp h
    cases he
    exact fun _ hi => hi
  · obtain ⟨⟨w, refs⟩, hf, he⟩ := Option.map_eq_some_iff.mp h
    cases he
    exact finalise_fuel_subset _ _ _ _ _ hf

set_option maxHeartbeats 3000000 in
theorem eval_refs {κ φ : Type}
    (happ : ∀ op vs (s t : bviSem.state κ φ) v,
      bviSem.do_app op vs s = semanticPrimitives.Rval (v, t) →
      SUBSET (FDOM s.refs) (FDOM t.refs))
    (p : List bvi.exp × List bvlSem.v × bviSem.state κ φ) :
    SUBSET (FDOM p.2.2.refs) (FDOM (bviSem.evaluate p).2.refs) := by
  induction p using bviSem.evaluate.induct
  all_goals rw [bviSem.evaluate]
  all_goals simp_all only [↓reduceIte]
  all_goals repeat' (split <;> simp_all only [↓reduceIte])
  all_goals simp_all only [bviSem.fix_clock, bviSem.dec_clock, Prod.mk.injEq,
    Prod.fst, Prod.snd, ↓reduceIte, SUBSET]
  all_goals try grind
  all_goals
    have hp := happ _ _ _ _ _ (by assumption)
    grind

end Aux.M11PartE
