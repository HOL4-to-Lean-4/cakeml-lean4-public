import CakeML.Prelude.PatternMatches

noncomputable section
namespace Aux.M15PartC
open HOL Classical

@[simp] theorem option_some_singleton {α : Type} (a : α) :
    option_some (fun v => v = a) = some a := by
  rw [option_some, dif_pos (show ∃ v, v = a from ⟨a,rfl⟩)]
  exact congrArg some (Classical.epsilon_spec (show ∃ v, v = a from ⟨a,rfl⟩))

@[simp] theorem option_some_false {α : Type} :
    option_some (fun _ : α => False) = none := by
  simp [option_some]

theorem row_eq {α β γ : Type} (pat : α → β) (rhs : α → γ) (i : β) (a : α)
    (h : ∀ v, pat v = i ↔ v = a) :
    PMATCH_ROW pat (fun _ => True) rhs i = some (rhs a) := by
  have hp : PMATCH_ROW_COND pat (fun _ => True) i = fun v => v = a := by
    funext v
    exact propext ⟨fun hv => (h v).mp hv.1, fun hv => ⟨(h v).mpr hv, True.intro⟩⟩
  rw [PMATCH_ROW, hp, option_some]
  have hex : ∃ v, v = a := ⟨a,rfl⟩
  rw [dif_pos hex]
  have hs := Classical.epsilon_spec hex
  simp only [hs, Option.map_some]

theorem row_none {α β γ : Type} (pat : α → β) (rhs : α → γ) (i : β)
    (h : ¬ ∃ v, pat v = i) :
    PMATCH_ROW pat (fun _ => True) rhs i = none := by
  have hn : ¬ ∃ v, PMATCH_ROW_COND pat (fun _ => True) i v := by
    simpa only [PMATCH_ROW_COND, and_true] using h
  simp only [PMATCH_ROW, option_some, dif_neg hn, Option.map_none]

@[simp] theorem row_id {α γ : Type} (rhs : α → γ) (i : α) :
    PMATCH_ROW id (fun _ => True) rhs i = some (rhs i) := by
  exact row_eq id rhs i i (fun _ => Iff.rfl)

end Aux.M15PartC
