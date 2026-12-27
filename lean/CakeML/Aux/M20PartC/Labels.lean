import CakeML.Compiler.Backend.Semantics.LabSem

namespace Aux.M20PartC
open HOL

theorem bigImage {α β : Type} (f : α → β → Prop) (l : List α) (y : β) :
    BIGUNION (IMAGE f (LIST_TO_SET l)) y ↔ ∃ x ∈ l, f x y := by
  constructor
  · rintro ⟨_, ⟨x, rfl, hx⟩, hy⟩
    exact ⟨x, hx, hy⟩
  · rintro ⟨x, hx, hy⟩
    exact ⟨_, ⟨x, rfl, hx⟩, hy⟩

theorem flatImage {α β : Type} (f : α → List β) (l : List α) (y : β) :
    y ∈ FLAT (MAP f l) ↔ ∃ x ∈ l, y ∈ f x := by
  induction l with
  | nil => simp [MAP, FLAT]
  | cons x xs ih =>
    change y ∈ (f x ++ FLAT (MAP f xs)) ↔ _
    rw [List.mem_append, ih]
    simp [or_and_right, exists_or]

theorem everyMem {α : Type} {P : α → Prop} {l : List α} (h : EVERY P l)
    {x : α} (hx : x ∈ l) : P x := by
  induction l with
  | nil => cases hx
  | cons a l ih =>
    rcases List.mem_cons.mp hx with e | hx
    · exact e.symm ▸ h.1
    · exact ih h.2 hx

end Aux.M20PartC
