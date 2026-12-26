import CakeML.Aux.M11PartE.Basic
import CakeML.Aux.PartA.Spt

open Classical HOL
noncomputable section
namespace Aux.M11PartE

theorem domain_from_alist {α : Type} (xs : List (Nat × α)) (n : Nat) :
    sptree.domain (sptree.fromAList xs) n ↔ n ∈ xs.map Prod.fst := by
  induction xs with
  | nil => simp [sptree.fromAList, sptree.domain, EMPTY]
  | cons x xs ih =>
    rcases x with ⟨k, v⟩
    rw [sptree.fromAList, Aux.domain_iff, Aux.lookup_insert]
    by_cases h : n = k
    · simp [h]
    · simp [h, ← Aux.domain_iff, ih]

end Aux.M11PartE
