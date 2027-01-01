import CakeML.Prelude.M25Library
import CakeML.Translator.TypeRepCanonicalDefs
import CakeML.Translator.StdPrelude
import CakeML.Semantics.Proofs.TypeSoundInvariants
import CakeML.Semantics.TypeSystem
import CakeML.Semantics.SemanticPrimitives
import CakeML.Basis.Pure.Mlstring

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace typeRepPreludeCanonical
open HOL
open mlstring (implode mlstring)
open semanticPrimitives (TypeStamp stamp)

/- HOL4: ∀element_ty. option_rep_signature element_ty = {(TypeStamp «Some» 2 1,[element_ty]); (TypeStamp «None» 2 0,[])} -/
def option_rep_signature {α : Type} (element_ty : α) : stamp × List α → Prop :=
  INSERT (TypeStamp (implode (lit "Some")) 2 1, [element_ty]) (INSERT (TypeStamp (implode (lit "None")) 2 0, []) EMPTY)

/- HOL4: ∀left_ty right_ty.
    sum_rep_signature left_ty right_ty = {(TypeStamp «Inl» 4 0,[left_ty]); (TypeStamp «Inr» 4 1,[right_ty])} -/
def sum_rep_signature {α : Type} (left_ty : α) (right_ty : α) : stamp × List α → Prop :=
  INSERT (TypeStamp (implode (lit "Inl")) 4 0, [left_ty])
    (INSERT (TypeStamp (implode (lit "Inr")) 4 1, [right_ty]) EMPTY)

end typeRepPreludeCanonical
