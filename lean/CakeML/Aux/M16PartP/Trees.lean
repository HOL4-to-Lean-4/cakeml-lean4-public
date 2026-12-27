import CakeML.Aux.M12PartC.Tree
import CakeML.Aux.PartA.Spt

namespace Aux.M16PartP
open HOL

theorem tree_roundtrip {α : Type} (t : spt α) (h : sptree.wf t) :
    sptree.fromAList (sptree.toAList t) = t := by
  apply Aux.M3PartA.tree_eq_of_lookup (Aux.M12PartC.wf_fromAList _) h
  intro k
  rw [Aux.lookup_fromAList, Aux.M12PartC.alookup_toAList]

end Aux.M16PartP
