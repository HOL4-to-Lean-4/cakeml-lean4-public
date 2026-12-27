import CakeML.Aux.PartA.Spt
import CakeML.Compiler.Backend.Proofs.DataLiveProof
import CakeML.Compiler.Backend.Proofs.DataSimpProof
import CakeML.Compiler.Backend.Proofs.DataSpaceProof

namespace Aux.M17PartS
open HOL sptree dataSem dataProps

theorem lookup_mk_wf {α : Type} (t : spt α) (k : Nat) :
    lookup k (mk_wf t) = lookup k t := by
  induction t generalizing k with
  | LN | LS => rfl
  | BN _ _ ih₁ ih₂ | BS _ _ _ ih₁ ih₂ =>
    rcases key_cases k with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩ <;>
      simp only [mk_wf, lookup_mk_BN, lookup_mk_BS, lookup_BN_zero, lookup_BS_zero,
        lookup_BN_odd, lookup_BS_odd, lookup_BN_even, lookup_BS_even, ih₁, ih₂]

theorem vars_iff {α : Type} (vs : List Nat) (t : spt α) (z : List α) :
    get_vars vs t = some z ↔ var_corr z vs t := by
  unfold var_corr
  induction vs generalizing z with
  | nil => cases z <;> simp [get_vars, LIST_REL]
  | cons i vs ih =>
    cases z <;> cases h : get_var i t <;> cases e : get_vars vs t <;>
      simp [get_vars, LIST_REL, h, ← ih, e]

theorem front_map {α β : Type} (f : α → β) (xs : List α) :
    FRONT (MAP f xs) = MAP f (FRONT xs) ∧ LENGTH (FRONT xs) = LENGTH xs - 1 := by
  induction xs with
  | nil => exact ⟨rfl, rfl⟩
  | cons x xs ih =>
    cases xs with
    | nil => exact ⟨rfl, rfl⟩
    | cons y ys =>
      simp only [MAP, List.map_cons, FRONT, LENGTH, List.length_cons] at *
      exact ⟨congrArg (List.cons (f x)) ih.1, by omega⟩

theorem last_map {α β : Type} [Nonempty α] [Nonempty β] (f : α → β) (xs : List α)
    (hne : xs ≠ []) : LAST (MAP f xs) = f (LAST xs) := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys => exact ih (by simp)

end Aux.M17PartS
