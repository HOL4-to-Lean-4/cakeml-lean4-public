import CakeML.Prelude.Core

noncomputable section
namespace HOL

/- HOL4: patternMatches$PMATCH_ROW_COND pat guard inp v = (pat v = inp) /\ guard v -/
def PMATCH_ROW_COND (pat : α → β) (guard : α → Prop) (inp : β) (v : α) :=
  pat v = inp ∧ guard v

/- HOL4: patternMatches$PMATCH_ROW pat guard rhs i =
   OPTION_MAP rhs (some v. PMATCH_ROW_COND pat guard i v) -/
def PMATCH_ROW (pat : α → β) (guard : α → Prop) (rhs : α → γ) (i : β) :=
  (option_some (PMATCH_ROW_COND pat guard i)).map rhs

/- HOL4: patternMatches$PMATCH_INCOMPLETE = ARB -/
def PMATCH_INCOMPLETE {α : Type} [Nonempty α] : α := ARB

/- HOL4: patternMatches$PMATCH v [] = PMATCH_INCOMPLETE /\
   PMATCH v (r::rs) = option_CASE (r v) (PMATCH v rs) I -/
def PMATCH {α β : Type} [Nonempty β] (v : α) : List (α → Option β) → β
  | [] => PMATCH_INCOMPLETE
  | r :: rs => (r v).getD (PMATCH v rs)

end HOL
