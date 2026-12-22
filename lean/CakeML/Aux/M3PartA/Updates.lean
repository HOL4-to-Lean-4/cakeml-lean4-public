import CakeML.Prelude.FiniteMap

namespace Aux.M3PartA
open HOL

def lookupUpdates [DecidableEq α] (key : α) : List (α × β) → Option β → Option β
  | [], old => old
  | (k, v) :: rest, old => lookupUpdates key rest (if key = k then some v else old)

theorem lookupUpdates_spec [DecidableEq α] (key : α) (xs : List (α × β)) (m : fmap α β) :
    (FUPDATE_LIST m xs).look key = lookupUpdates key xs (m.look key) := by
  induction xs generalizing m with
  | nil => rfl
  | cons p xs ih =>
    rcases p with ⟨k, v⟩
    rw [show FUPDATE_LIST m ((k, v) :: xs) = FUPDATE_LIST (FUPDATE m (k, v)) xs by rfl, ih]
    by_cases h : key = k <;> simp [lookupUpdates, FUPDATE, h]

theorem updated_value [DecidableEq α] [Nonempty β] {xs : List (α × β)} {key : α} {v : β}
    (h : lookupUpdates key xs none = some v) :
    FAPPLY (FUPDATE_LIST FEMPTY xs) key = v := by
  unfold FAPPLY
  rw [lookupUpdates_spec, show (FEMPTY : fmap α β).look key = none by rfl, h]

theorem update_domain (xs : List (α × β)) (m : fmap α β) (x : α) :
    FDOM (FUPDATE_LIST m xs) x ↔ x ∈ xs.map Prod.fst ∨ FDOM m x := by
  induction xs generalizing m with
  | nil => simp [FUPDATE_LIST]
  | cons p xs ih =>
    rcases p with ⟨k, v⟩
    rw [show FUPDATE_LIST m ((k, v) :: xs) = FUPDATE_LIST (FUPDATE m (k, v)) xs by rfl, ih]
    by_cases h : x = k <;> simp [FDOM, FUPDATE, h, or_assoc, or_left_comm, or_comm]

theorem empty_update_domain (xs : List (α × β)) :
    FDOM (FUPDATE_LIST FEMPTY xs) = LIST_TO_SET (xs.map Prod.fst) := by
  funext x
  exact propext (by simpa [FDOM, FEMPTY, LIST_TO_SET] using update_domain xs FEMPTY x)

theorem empty_update_domain_rev (xs : List (α × β)) :
    FDOM (FUPDATE_LIST FEMPTY xs) = LIST_TO_SET (xs.map Prod.fst).reverse := by
  rw [empty_update_domain]
  funext x
  simp [LIST_TO_SET]

theorem absent_value [DecidableEq α] [Nonempty β] {xs : List (α × β)} {key : α}
    (h : lookupUpdates key xs none = none) :
    FAPPLY (FUPDATE_LIST FEMPTY xs) key = FAPPLY (FEMPTY : fmap α β) key := by
  unfold FAPPLY
  rw [lookupUpdates_spec, show (FEMPTY : fmap α β).look key = none by rfl, h]


end Aux.M3PartA
