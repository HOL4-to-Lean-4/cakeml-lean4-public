import CakeML.Aux.M12PartI.Sets

open Classical HOL linear_scan
noncomputable section

namespace Aux.M12PartI

theorem lookup_add_if (l : List Nat) (v : Int) (s : spt Int) (P : Int → Int → Prop) (r : Nat) :
    sptree.lookup r (numset_list_add_if l v s P) =
      if MEM r l then match sptree.lookup r s with
        | none => some v
        | some w => if P v w then some v else some w
      else sptree.lookup r s := by
  induction l generalizing s with
  | nil => simp [numset_list_add_if, MEM]
  | cons a l ih =>
    rw [numset_list_add_if]
    cases ha : sptree.lookup a s with
    | none =>
      rw [ih]
      by_cases hr : r = a
      · subst r
        simp [Aux.lookup_insert, MEM, ha]
      · simp [Aux.lookup_insert, MEM, hr]
    | some w =>
      dsimp only
      by_cases hp : P v w
      · rw [if_pos hp, ih]
        by_cases hr : r = a
        · subst r
          simp [Aux.lookup_insert, MEM, ha, hp]
        · simp [Aux.lookup_insert, MEM, hr]
      · rw [if_neg hp, ih]
        by_cases hr : r = a
        · subst r
          simp [MEM, ha, hp]
        · simp [MEM, hr]

def endpoint_order (b e : spt Int) : Prop :=
  ∀ r v, sptree.lookup r b = some v → ∃ w, sptree.lookup r e = some w ∧ v ≤ w

theorem endpoint_order_writes (b e : spt Int) (l : List Nat) (n : Int)
    (h : endpoint_order b e) :
    endpoint_order (numset_list_add_if_lt l n b) (numset_list_add_if_gt l n e) := by
  intro r v hb
  simp only [numset_list_add_if_lt, numset_list_add_if_gt, lookup_add_if] at hb ⊢
  by_cases hr : MEM r l
  · simp only [if_pos hr] at hb ⊢
    cases hbr : sptree.lookup r b with
    | none =>
      simp only [hbr, Option.some.injEq] at hb
      subst v
      cases her : sptree.lookup r e with
      | none => exact ⟨n, rfl, Int.le_refl _⟩
      | some w =>
        by_cases hw : w ≤ n
        · exact ⟨n, by simp [hw], by omega⟩
        · exact ⟨w, by simp [hw], by omega⟩
    | some u =>
      obtain ⟨w, hw, huw⟩ := h r u hbr
      simp only [hbr] at hb
      rw [hw]
      have hvn : v ≤ n := by split at hb <;> cases hb <;> omega
      have hvu : v ≤ u := by split at hb <;> cases hb <;> omega
      by_cases hwe : w ≤ n
      · exact ⟨n, by simp [hwe], hvn⟩
      · exact ⟨w, by simp [hwe], by omega⟩
  · simp only [if_neg hr] at hb ⊢
    exact h r v hb

theorem endpoint_order_reads (b e : spt Int) (l : List Nat) (n : Int)
    (h : endpoint_order b e) : endpoint_order b (numset_list_add_if_gt l n e) := by
  intro r v hb
  obtain ⟨w, hw, huw⟩ := h r v hb
  simp only [numset_list_add_if_gt, lookup_add_if, hw]
  by_cases hr : MEM r l
  · simp only [if_pos hr]
    split <;> exact ⟨_, rfl, by omega⟩
  · exact ⟨w, by simp [hr], huw⟩

end Aux.M12PartI
