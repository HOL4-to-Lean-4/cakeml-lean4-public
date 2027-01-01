import CakeML.Prelude.Words

/-! A name that some translated proofs use and the library no longer has. Until 28 December 2026 `fcp_index` had an unknown value of this name
outside the width of a word. Now it is a bit of the same word, as in HOL4. The proofs unfold `fcp_index`, so they need the name for that part of it.
Lean's kernel checks them against the new definition. New translations don't use the name. -/

/-- The value of `fcp_index w i` for `i` outside the width of `w`. -/
def HOL.fcp_index_unspec {α : Type} (w : HOL.word α) (i : Nat) : Prop := w.getLsbD (HOL.finite_index (α := α) i).val = true
