/-
  Auxiliary lemmas (milestone 13) about sparse trees and association lists,
  used by `CakeML/Compiler/Backend/Proofs/WordCopyProof.lean`.
-/
import CakeML.Aux.PartA.Spt
import CakeML.Prelude.FiniteMap

open Classical

namespace Aux.M13PartH

theorem lookup_inter_eq {α : Type} (a b : HOL.spt α) (k : Nat) :
    sptree.lookup k (sptree.inter_eq a b) =
      (sptree.lookup k a).filter (fun x => decide (sptree.lookup k b = some x)) := by
  induction a generalizing b k <;> cases b <;> by_cases hk : k = 0 <;> by_cases he : HOL.EVEN k <;>
    simp_all [sptree.inter_eq, sptree.lookup, Aux.lookup_mk_BN, Option.filter]
  all_goals repeat' first | (simp_all [sptree.lookup, Aux.lookup_mk_BN, Aux.lookup_mk_BS]) | split
  all_goals grind only

/-- a value found in an `inter_eq` is found in both trees -/
theorem lookup_inter_eq_some {α : Type} {a b : HOL.spt α} {k : Nat} {x : α}
    (h : sptree.lookup k (sptree.inter_eq a b) = some x) :
    sptree.lookup k a = some x ∧ sptree.lookup k b = some x := by
  rw [lookup_inter_eq, Option.filter_eq_some_iff] at h
  exact ⟨h.1, by simpa using h.2⟩

theorem lookup_inter_eq_intro {α : Type} {a b : HOL.spt α} {k : Nat} {x : α}
    (ha : sptree.lookup k a = some x) (hb : sptree.lookup k b = some x) :
    sptree.lookup k (sptree.inter_eq a b) = some x := by
  rw [lookup_inter_eq, Option.filter_eq_some_iff]
  exact ⟨ha, by simpa using hb⟩

/-- inserting the value that is already there does not change the tree -/
theorem insert_unchanged {α : Type} (t : HOL.spt α) (k : Nat) (a : α)
    (h : sptree.lookup k t = some a) : sptree.insert k a t = t := by
  induction t generalizing k with
  | LN => simp [Aux.lookup_LN] at h
  | LS b =>
      rcases Aux.key_cases k with rfl | ⟨m, rfl⟩ | ⟨m, rfl⟩
      · simp_all [Aux.lookup_LS_zero, Aux.insert_zero]
      · simp [Aux.lookup_LS_odd] at h
      · simp [Aux.lookup_LS_even] at h
  | BN t1 t2 ih1 ih2 =>
      rcases Aux.key_cases k with rfl | ⟨m, rfl⟩ | ⟨m, rfl⟩
      · simp [Aux.lookup_BN_zero] at h
      · rw [Aux.lookup_BN_odd] at h; simp [Aux.insert_odd, ih2 m h]
      · rw [Aux.lookup_BN_even] at h; simp [Aux.insert_even, ih1 m h]
  | BS t1 b t2 ih1 ih2 =>
      rcases Aux.key_cases k with rfl | ⟨m, rfl⟩ | ⟨m, rfl⟩
      · simp_all [Aux.lookup_BS_zero, Aux.insert_zero]
      · rw [Aux.lookup_BS_odd] at h; simp [Aux.insert_odd, ih2 m h]
      · rw [Aux.lookup_BS_even] at h; simp [Aux.insert_even, ih1 m h]

/-- an entry found in a filtered association list satisfies the filter -/
theorem ALOOKUP_FILTER_some {α β : Type} (P : α × β → Prop) (l : List (α × β)) (k : α) (v : β)
    (h : HOL.ALOOKUP (HOL.FILTER P l) k = some v) : P (k, v) := by
  induction l with
  | nil => simp [HOL.FILTER, HOL.ALOOKUP] at h
  | cons p l ih =>
      rcases p with ⟨x, y⟩
      by_cases hp : P (x, y)
      · by_cases hx : x = k
        · subst hx
          simp [HOL.FILTER, HOL.ALOOKUP, hp] at h
          subst h
          exact hp
        · simp only [HOL.FILTER, hp, if_true, HOL.ALOOKUP, hx, if_false] at h
          exact ih h
      · simp only [HOL.FILTER, hp, if_false] at h
        exact ih h

end Aux.M13PartH
