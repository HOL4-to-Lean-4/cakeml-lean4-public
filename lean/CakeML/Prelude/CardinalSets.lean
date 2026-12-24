import CakeML.Prelude.DatatypeSets
import CakeML.Prelude.PredSetExtra

namespace HOL

/- HOL4: pred_set$POW set = {s | s SUBSET set} -/
def POW {α : Type} (s : set α) : set (set α) := fun t => SUBSET t s

/- HOL4: cardinal$cardlt s1 s2 = ~(cardleq s2 s1) -/
abbrev cardlt {α β : Type} (s : set α) (t : set β) : Prop := ¬ cardleq t s

/- HOL4: set_relation$rel_to_reln R = {(x,y) | x,y | R x y} -/
def rel_to_reln {α β : Type} (R : α → β → Prop) : set (α × β) := fun p => R p.1 p.2

/- HOL4: basicSize$sum_size f g (INL x) = f x ∧ sum_size f g (INR y) = g y -/
def sum_size {α β : Type} (f : α → Nat) (g : β → Nat) : Sum α β → Nat := Sum.elim f g

/- HOL4: pred_set$MAX_SET_DEF
   FINITE s ⇒ (s ≠ {} ⇒ MAX_SET s ∈ s ∧ ∀ y. y ∈ s ⇒ y ≤ MAX_SET s) ∧
              (s = {} ⇒ MAX_SET s = 0) -/
noncomputable opaque maxSetPick (s : set Nat) :
    {x : Nat // FINITE s → (s ≠ EMPTY → s x ∧ ∀ y, s y → y ≤ x) ∧ (s = EMPTY → x = 0)} := by
  classical
  apply Classical.choice
  by_cases h : FINITE s
  · induction h with
    | empty => exact ⟨⟨0, fun _ => ⟨fun hn => (hn rfl).elim, fun _ => rfl⟩⟩⟩
    | insert e t ht ih =>
      obtain ⟨⟨x,hx⟩⟩ := ih
      have he : INSERT e t ≠ EMPTY := fun eq => by
        have hem : INSERT e t e := Or.inl rfl
        rw [eq] at hem
        exact hem
      refine ⟨⟨max e x, fun _ => ⟨fun _ => ⟨?_, ?_⟩, fun h' => (he h').elim⟩⟩⟩
      · by_cases hxe : x ≤ e
        · exact Or.inl (Nat.max_eq_left hxe)
        · have hn : t ≠ EMPTY := fun h' => hxe ((hx ht).2 h' ▸ Nat.zero_le e)
          rw [Nat.max_eq_right (Nat.le_of_not_ge hxe)]
          exact Or.inr ((hx ht).1 hn).1
      · intro y hy
        rcases hy with rfl | hy
        · exact Nat.le_max_left _ _
        · have hn : t ≠ EMPTY := fun h' => by rw [h'] at hy; exact hy
          exact Nat.le_trans (((hx ht).1 hn).2 y hy) (Nat.le_max_right _ _)
  · exact ⟨⟨0, fun hs => (h hs).elim⟩⟩

/- HOL4: pred_set$MAX_SET -/
noncomputable def MAX_SET (s : set Nat) := (maxSetPick s).val

end HOL
