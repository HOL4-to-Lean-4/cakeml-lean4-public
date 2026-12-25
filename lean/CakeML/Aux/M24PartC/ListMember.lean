import CakeML.Basis.ListProgSaved

namespace Aux.M24PartC
open ml_translator semanticPrimitives

theorem memberArrow {α : Type} [Nonempty α] (a : α → v → Prop) (h : EqualityType a) :
    Arrow a (Arrow (LIST_TYPE a) BOOL) MEMBER ListProg.member_v :=
  ListProg.member_v_thm a h

end Aux.M24PartC
