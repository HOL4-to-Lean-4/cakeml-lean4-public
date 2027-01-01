import CakeML.Prelude.SetSep

/-! Until 28 December 2026 `SEP_T` was a predicate on sets only. Now it has HOL4's more general type. Four files of translated proofs use the old form
under the name `SEP_U`. Lean's kernel checks them against the new definition. New translations don't use the name. -/

/-- `SEP_T` as a predicate on sets. -/
def set_sep.SEP_U {α : Type} : HOL.set (HOL.set α) := set_sep.SEP_T
