import CakeML.Aux.M20PartL.Labels

open Classical HOL stack_to_lab labLang stack_alloc
namespace Aux.M20PartL

theorem every {α : Type} {P : α → Prop} {xs : List α} :
    EVERY P xs ↔ ∀ x ∈ xs, P x := by
  induction xs <;> simp [EVERY, *]

theorem unique {xs : List (Nat × Nat)} :
    ALL_DISTINCT xs ↔ ∀ x, xs.count x ≤ 1 := by
  induction xs with
  | nil => simp [ALL_DISTINCT]
  | cons a xs ih =>
    rw [ALL_DISTINCT,ih]
    constructor
    · rintro ⟨h,k⟩ x
      by_cases he : a = x
      · subst x
        simp [List.count_eq_zero.mpr h]
      · simpa [List.count_cons,he] using k x
    · intro h
      constructor
      · apply List.count_eq_zero.mp
        simpa [List.count_cons] using h a
      · intro x
        have := h x
        rw [List.count_cons] at this
        omega

def Valid (n : Nat) (xs : List (Nat × Nat)) :=
  EVERY (fun (l,k) => l = n ∧ k ≠ 0 ∧ k ≠ 1) xs ∧ ALL_DISTINCT xs

theorem flattened (t : Prop) (p : stackLang.prog) (n m : Nat) (cs bs : List Nat)
    (h : Valid n (stackProps.extract_labels p)) (hm : next_lab p 2 ≤ m)
    (hm2 : 2 ≤ m) (hle : m ≤ (flatten t p n m cs bs).2.2) :
    let f := flatten t p n m cs bs
    ALL_DISTINCT (labs f.1) ∧
      ∀ x ∈ labs f.1, x.1 = n ∧ x.2 ≠ 0 ∧ x.2 < f.2.2 ∧
        (x ∈ stackProps.extract_labels p ∨ m ≤ x.2 ∨ t ∧ x.2 = 1) := by
  intro f
  have aux (x : Nat × Nat) (hx : x ∈ labs f.1) :
      (labs f.1).count x ≤ 1 ∧ x.1 = n ∧ x.2 ≠ 0 ∧ x.2 < f.2.2 ∧
        (x ∈ stackProps.extract_labels p ∨ m ≤ x.2 ∨ t ∧ x.2 = 1) := by
    have he := counts x t p n m cs bs
    have hp := List.count_pos_iff.mpr hx
    have hn := unique.mp h.2 x
    have ma : mark x n 1 = if x.1 = n ∧ x.2 = 1 then 1 else 0 := by
      rcases x with ⟨a,b⟩
      simp [mark,List.count_cons] <;> grind
    dsimp only [f] at *
    simp only [below,ma] at he
    by_cases hs : x ∈ stackProps.extract_labels p
    · have hlt := (bound p 2 x).2 hs
      obtain ⟨hr,h0,h1⟩ := every.mp h.1 x hs
      simp only [hr, h1, and_false, if_false, if_pos (show x.2 < m by omega),
        if_pos (show x.2 < (flatten t p n m cs bs).2.2 by omega), true_and, ite_self] at he
      exact ⟨by omega,hr,h0,by omega,.inl hs⟩
    · rw [List.count_eq_zero.mpr hs] at he
      split at he <;> split at he <;> split at he <;> try split at he
      all_goals grind
  exact ⟨unique.mpr (fun x => by
    by_cases hx : x ∈ labs f.1
    · exact (aux x hx).1
    · simp [List.count_eq_zero.mpr hx]), fun x hx => (aux x hx).2⟩


theorem sectionGood (p : stackLang.prog) (n : Nat) (md : backend_common.metadata)
    (h : Valid n (stackProps.extract_labels p)) (hm : 2 ≤ next_lab p 2)
    (le : ∀ t, next_lab p 2 ≤ (flatten t p n (next_lab p 2) [] []).2.2)
    (same : ¬ is_Seq p → flatten True p n (next_lab p 2) [] [] = flatten False p n (next_lab p 2) [] []) :
    match prog_to_section (n,p,md) with
    | .Section a ls _ => EVERY (fun (l,k) => l = a ∧ k ≠ 0) (labProps.extract_labels ls) ∧
        ALL_DISTINCT (labProps.extract_labels ls) := by
  let f := flatten True p n (next_lab p 2) [] []
  let k := if is_Seq p then f.2.2 else 1
  have hv := flattened True p n _ [] [] h (Nat.le_refl _) hm (le True)
  have hk : k ≠ 0 := by
    have : 2 ≤ f.2.2 := Nat.le_trans hm (le True)
    unfold k
    split <;> omega
  have hf : (n,k) ∉ labs f.1 := by
    intro hx
    by_cases hs : is_Seq p
    · have ht : k < f.2.2 := (hv.2 _ hx).2.2.1
      simp [k,hs] at ht
    · have hu := flattened False p n _ [] [] h (Nat.le_refl _) hm (le False)
      simp only [f,k,if_neg hs,same hs] at hx
      rcases (hu.2 _ hx).2.2.2 with h1 | h1 | h1
      · exact (every.mp h.1 _ h1).2.2 rfl
      · exact (Nat.not_succ_le_self 1) (Nat.le_trans hm h1)
      · exact h1.1
  change EVERY _ (labs (.Append f.1 (.List [Label n k 0]))) ∧ ALL_DISTINCT (labs _)
  rw [labsApp,labsList,labProps.extract_labels,labProps.extract_labels]
  constructor
  · apply every.mpr
    intro x hx
    rcases List.mem_append.mp hx with h1|h1
    · exact ⟨(hv.2 x h1).1,(hv.2 x h1).2.1⟩
    · obtain rfl := List.mem_singleton.mp h1
      exact ⟨rfl,hk⟩
  · apply unique.mpr
    intro x
    rw [List.count_append]
    by_cases he : (n,k) = x
    · subst x
      simp [List.count_eq_zero.mpr hf]
    · simpa [List.count_cons,he] using unique.mp hv.1 x

end Aux.M20PartL
