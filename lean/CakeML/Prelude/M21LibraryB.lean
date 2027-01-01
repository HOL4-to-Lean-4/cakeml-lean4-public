import CakeML.Prelude.M21Library
/-! What the second part of milestone 21 (interaction trees, Scheme) needs from HOL4's libraries. -/

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace HOL

/- HOL4: sum$SUM_ALL: (SUM_ALL P Q (INL x) <=> P x) /\ (SUM_ALL P Q (INR y) <=> Q y) -/
def SUM_ALL {α β : Type} (P : α → Prop) (Q : β → Prop) : Sum α β → Prop
  | .inl x => P x
  | .inr y => Q y

/-- `LIST_REL` without its recursion. Lean accepts an inductive relation in the right side, and not inside `LIST_REL`. -/
theorem LIST_REL_forall {α β : Type} {R : α → β → Prop} {l : List α} {m : List β} :
    LIST_REL R l m ↔ l.length = m.length ∧ ∀ x y, (x, y) ∈ l.zip m → R x y := by
  induction l generalizing m with
  | nil => cases m <;> simp [LIST_REL]
  | cons a l ih =>
    cases m with
    | nil => simp [LIST_REL]
    | cons b m =>
      simp only [LIST_REL, ih, List.length_cons, List.zip_cons_cons, List.mem_cons, Prod.mk.injEq, Nat.add_right_cancel_iff]
      constructor
      · rintro ⟨h, e, k⟩
        exact ⟨e, fun x y h' => h'.elim (fun p => p.1 ▸ p.2 ▸ h) (k x y)⟩
      · rintro ⟨e, k⟩
        exact ⟨k a b (.inl ⟨rfl, rfl⟩), e, fun x y h' => k x y (.inr h')⟩

end HOL

namespace ffi

instance ffi_state_nonempty {φ : Type} [h : Nonempty φ] : Nonempty (ffi_state φ) :=
  h.elim fun x => ⟨initial_ffi_state (fun _ _ _ _ => .Oracle_final .FFI_failed) x⟩

end ffi
