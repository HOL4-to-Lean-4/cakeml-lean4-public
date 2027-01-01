import CakeML.Prelude.PredSet
import CakeML.Semantics.SemanticPrimitives
/-! A function of a HOL4 library that a statement of milestone 21 uses, and the fact that the type of CakeML's states has an element
(HOL4 has this for every type; `THE (prim_sem_env ffi)` needs it in Lean). -/

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace HOL

/- HOL4: pred_set$PREIMAGE: PREIMAGE f s = {x | f x IN s} -/
def PREIMAGE {α β : Type} (f : α → β) (s : set β) : set α := fun x => s (f x)

/- HOL4: pred_set$IN_PREIMAGE: x IN PREIMAGE f s <=> f x IN s -/
theorem IN_PREIMAGE {α β : Type} (f : α → β) (s : set β) (x : α) : IN x (PREIMAGE f s) ↔ IN (f x) s := Iff.rfl

end HOL

namespace semanticPrimitives

instance state_nonempty {φ : Type} [h : Nonempty φ] : Nonempty (state φ) := by
  obtain ⟨x⟩ := h
  exact ⟨{ clock := 0, refs := [], next_type_stamp := 0, next_exn_stamp := 0,
           ffi := ffi.initial_ffi_state (fun _ _ _ _ => .Oracle_final .FFI_failed) x,
           eval_state := none, ptr_eq_oracle := HOL.K (HOL.K False),
           eval_oracle := HOL.K (False, HOL.K (HOL.K (HOL.K 0))) }⟩

end semanticPrimitives
