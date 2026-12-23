import CakeML.Aux.M3PartA.Unification
import CakeML.Aux.M7PartC.Trie

namespace Aux.M8PartB
open HOL sptree Classical

theorem mapRoundtrip {α : Type} [Nonempty α] (m : fmap Nat α) :
    fmsp.sp2fm (fromAList (fmap_to_alist m)) = m := by
  apply Aux.fmap_ext
  intro k
  rw [Aux.M3PartA.sp2fm_look, Aux.lookup_fromAList, fmap_to_alist]
  have look (l : List Nat) :
      ALOOKUP (l.map (fun n => (n,FAPPLY m n))) k =
      if k ∈ l then some (FAPPLY m k) else none := by
    induction l with
    | nil => simp [ALOOKUP]
    | cons a l ih =>
      by_cases e : k = a
      · subst a
        simp [ALOOKUP]
      · simp [ALOOKUP, e, Ne.symm e, ih]
  simp only [look, ← (Aux.M7PartC.domainList m).2 k]
  cases h : m.look k <;> simp [FDOM, FAPPLY, h]

end Aux.M8PartB
