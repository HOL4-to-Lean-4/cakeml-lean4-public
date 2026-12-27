import CakeML.Basis.AstProg
import CakeML.Prelude.M16Library
import CakeML.Aux.M16PartZ.Declarations

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace decProg
open HOL
open AstProg (DEC_TYPE DEC_v)
open ast (dec)
open ml_translator (EqualityType IsTypeRep LIST_TYPE LIST_v)
open semanticPrimitives (v)

/- HOL4: IsTypeRep a_v a ⇒ IsTypeRep (LIST_v a_v) (LIST_TYPE a) -/
theorem IsTypeRep_LIST_v {α : Type} (a_v : α → v) (a : α → v → Prop) :
    IsTypeRep a_v a → IsTypeRep (LIST_v a_v) (LIST_TYPE a) := by
  intro h xs
  induction xs with
  | nil => rfl
  | cons x xs ih => exact ⟨_, _, rfl, h x, ih⟩

/- HOL4: IsTypeRep DEC_v DEC_TYPE -/
theorem IsTypeRep_DEC_v : IsTypeRep DEC_v DEC_TYPE := by
  exact fun x => ((Aux.M16PartZ.goodDEC x).graph _).mpr rfl

/- HOL4: EqualityType DEC_TYPE -/
theorem EqualityType_DEC_TYPE : EqualityType DEC_TYPE := by
  exact Aux.M16PartZ.equality Aux.M16PartZ.goodDEC

/- HOL4: EqualityType (LIST_TYPE DEC_TYPE) -/
theorem EqualityType_LIST_TYPE_DEC_TYPE : EqualityType (LIST_TYPE DEC_TYPE) := by
  exact Aux.M16PartZ.equality (Aux.M16PartZ.goodList Aux.M16PartZ.goodDEC)

end decProg
