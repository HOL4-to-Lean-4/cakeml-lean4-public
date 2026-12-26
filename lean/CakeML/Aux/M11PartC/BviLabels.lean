import CakeML.Compiler.Backend.Semantics.BviProps
import CakeML.Aux.M11PartC.BviEval

open Classical
noncomputable section
namespace Aux.M11PartC.BviLab
open HOL bvi bviSem bviProps

theorem labs_list (xs : List bvi.exp) (n : Nat) :
    get_code_labels_list xs n ↔ ∃ x ∈ xs, get_code_labels x n := by
  induction xs with
  | nil => rw [get_code_labels_list]; simp [HOL.EMPTY]
  | cons x xs ih => rw [get_code_labels_list]; simp [HOL.UNION, ih]

theorem bigunion_iff {α : Type} (f : α → HOL.set Nat) (xs : List α) (n : Nat) :
    BIGUNION (HOL.LIST_TO_SET (xs.map f)) n ↔ ∃ x ∈ xs, f x n := by
  constructor
  · rintro ⟨s, h1, h2⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (by simpa [HOL.LIST_TO_SET] using h1)
    exact ⟨x, hx, h2⟩
  · rintro ⟨x, hx, h⟩
    exact ⟨f x, by simpa [HOL.LIST_TO_SET] using ⟨x, hx, rfl⟩, h⟩

theorem lab_Var (k n : Nat) : get_code_labels (.Var k) n ↔ False := by rw [get_code_labels]; rfl
theorem lab_If (a b c : bvi.exp) (n : Nat) : get_code_labels (.If a b c) n ↔
    get_code_labels a n ∨ get_code_labels b n ∨ get_code_labels c n := by rw [get_code_labels]; rfl
theorem lab_Let (xs : List bvi.exp) (e : bvi.exp) (n : Nat) : get_code_labels (.Let xs e) n ↔
    (∃ x ∈ xs, get_code_labels x n) ∨ get_code_labels e n := by
  rw [get_code_labels, ← labs_list]; rfl
theorem lab_Raise (e : bvi.exp) (n : Nat) : get_code_labels (.Raise e) n ↔ get_code_labels e n := by
  rw [get_code_labels]
theorem lab_Tick (e : bvi.exp) (n : Nat) : get_code_labels (.Tick e) n ↔ get_code_labels e n := by
  rw [get_code_labels]
theorem lab_Force (l v n : Nat) : get_code_labels (.Force l v) n ↔ n = l := by
  rw [get_code_labels]; simp [HOL.INSERT, HOL.EMPTY]
theorem lab_Call (t : Nat) (d : Option Nat) (xs : List bvi.exp) (h : Option bvi.exp) (n : Nat) :
    get_code_labels (.Call t d xs h) n ↔
      d = some n ∨ (∃ e, h = some e ∧ get_code_labels e n) ∨ (∃ x ∈ xs, get_code_labels x n) := by
  cases h <;> cases d <;> rw [get_code_labels, ← labs_list] <;>
    simp [HOL.UNION, HOL.INSERT, HOL.EMPTY, eq_comm]
theorem lab_Op (o : closLang.op) (xs : List bvi.exp) (n : Nat) : get_code_labels (.Op o xs) n ↔
    closLang.assign_get_code_label o n ∨ (∃ x ∈ xs, get_code_labels x n) := by
  rw [get_code_labels, ← labs_list]; rfl
theorem lab_Return (xs : List bvi.exp) (n : Nat) : get_code_labels (.Return xs) n ↔
    (∃ x ∈ xs, get_code_labels x n) := by
  rw [get_code_labels, ← labs_list]
theorem lab_LetCall (r t d : Nat) (xs : List bvi.exp) (y : bvi.exp) (n : Nat) :
    get_code_labels (.LetCall r t d xs y) n ↔
      n = d ∨ get_code_labels y n ∨ (∃ x ∈ xs, get_code_labels x n) := by
  rw [get_code_labels, ← labs_list]; simp [HOL.UNION, HOL.INSERT, HOL.EMPTY]

end Aux.M11PartC.BviLab
