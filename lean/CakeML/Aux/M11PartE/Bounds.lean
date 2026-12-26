import CakeML.Aux.M11PartE.Basic

open Classical HOL
noncomputable section

namespace Aux.M11PartE

theorem fold_sum {α : Type} (f : α → Nat) (xs : List α) (n : Nat) :
    xs.foldl (fun z x => z + f x) n = n + (xs.map f).sum := by
  induction xs generalizing n with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.add_assoc]

theorem sum_subset {α : Type} (f : α → Nat) (xs : List α) (ys : List α)
    (hd : xs.Nodup) (hs : ∀ x ∈ xs, x ∈ ys) : (xs.map f).sum ≤ (ys.map f).sum := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨l, r, hy⟩ := List.mem_iff_append.mp (hs x (by simp))
    subst ys
    have hh := List.nodup_cons.mp hd
    have ht : ∀ a ∈ xs, a ∈ l ++ r := by
      intro a ha
      have hm := hs a (by simp [ha])
      have hn : a ≠ x := by intro he; subst a; exact hh.1 ha
      simpa [List.mem_append, hn] using hm
    have hi := ih (l ++ r) hh.2 ht
    simp only [List.map_cons, List.map_append, List.sum_append, List.sum_cons] at hi ⊢
    omega

theorem sum_indices {α : Type} [Nonempty α] (us : List Nat) (xs : List α) (f : α → Nat)
    (hd : ALL_DISTINCT us) (hb : EVERY (fun i => i < xs.length) us) :
    us.foldl (fun z i => z + f (EL i xs)) 0 ≤ xs.foldl (fun z x => z + f x) 0 := by
  have hmem : ∀ i ∈ us, i < xs.length := by
    induction us with
    | nil => simp
    | cons i us ih =>
      intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact hb.1
      · exact ih hd.2 hb.2 j hj
  have hi := sum_subset (fun i => f (EL i xs)) us (List.range xs.length)
    ((Aux.ALL_DISTINCT_iff us).mp hd) (fun i hi => List.mem_range.mpr (hmem i hi))
  have he : (List.range xs.length).map (fun i => f (EL i xs)) = xs.map f := by
    apply List.ext_getElem
    · simp
    · intro i hi hi'
      simp only [List.getElem_map, List.getElem_range]
      rw [Aux.EL_eq i xs (by simpa using hi')]
  simpa only [fold_sum, Nat.zero_add, he] using hi

end Aux.M11PartE
