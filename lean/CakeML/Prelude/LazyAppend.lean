import CakeML.Prelude.Llist
noncomputable section
namespace HOL
/- HOL4: llist$LAPPEND -/
def LAPPEND {α : Type} (xs ys : llist α) : llist α :=
  let step (l : llist α) (r : llist α) :=
    (LHD l).bind fun h => (LTL l).map fun t => ((t,r),h)
  LUNFOLD (fun p => match step p.1 p.2 with
    | some z => some z
    | none => (LHD p.2).bind fun h => (LTL p.2).map fun t => ((LNIL,t),h)) (xs,ys)
end HOL
