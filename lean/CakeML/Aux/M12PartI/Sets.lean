import CakeML.Aux.M12PartI.Bijection

open Classical HOL reg_alloc linear_scan
noncomputable section

namespace Aux.M12PartI

theorem domain_insert_list (l : List Nat) (s : num_set) :
    sptree.domain (numset_list_insert l s) = UNION (LIST_TO_SET l) (sptree.domain s) := by
  induction l generalizing s with
  | nil => funext x; simp [numset_list_insert, UNION, LIST_TO_SET]
  | cons a l ih =>
    rw [numset_list_insert, ih, domain_insert_eq]
    funext x
    simp [UNION, INSERT, LIST_TO_SET, or_assoc, or_left_comm, or_comm]

theorem domain_delete_list {α : Type} (l : List Nat) (s : spt α) :
    sptree.domain (numset_list_delete l s) = DIFF (sptree.domain s) (LIST_TO_SET l) := by
  induction l generalizing s with
  | nil => funext x; simp [numset_list_delete, DIFF, LIST_TO_SET]
  | cons a l ih =>
    rw [numset_list_delete, ih]
    funext x
    apply propext
    simp only [DIFF, LIST_TO_SET, List.mem_cons, Aux.domain_iff, Aux.lookup_delete]
    by_cases h : x = a <;> simp [h, and_assoc, and_left_comm, and_comm]

theorem domain_union {α : Type} (s t : spt α) :
    sptree.domain (sptree.union s t) = UNION (sptree.domain s) (sptree.domain t) := by
  funext x
  apply propext
  simp only [Aux.domain_iff, Aux.lookup_union, UNION]
  cases sptree.lookup x s <;> simp

theorem domain_from_units (l : List Nat) :
    sptree.domain (sptree.fromAList (MAP (fun r => (r, ())) l)) = LIST_TO_SET l := by
  induction l with
  | nil => funext x; simp [MAP, sptree.fromAList, sptree.domain, LIST_TO_SET, EMPTY]
  | cons a l ih =>
    simp only [MAP, List.map_cons, sptree.fromAList, domain_insert_eq, ih]
    funext x
    simp [INSERT, LIST_TO_SET]

theorem partial_col_domain (f : Nat → Nat) (l : List Nat) (s t s' t' : num_set)
    (h : check_partial_col f l s t = some (s', t')) :
    sptree.domain s' = UNION (LIST_TO_SET l) (sptree.domain s) := by
  induction l generalizing s t with
  | nil =>
    cases h
    funext x
    simp [UNION, LIST_TO_SET]
  | cons a l ih =>
    rw [check_partial_col] at h
    cases ha : sptree.lookup a s with
    | some u =>
      rw [ha] at h
      rw [ih s t h]
      have hd : sptree.domain s a := (Aux.domain_iff _ _).mpr ⟨u, ha⟩
      funext x
      apply propext
      simp only [UNION, LIST_TO_SET, List.mem_cons]
      constructor
      · intro hx
        exact hx.elim (fun hx => Or.inl (Or.inr hx)) Or.inr
      · rintro ((rfl | hx) | hx)
        · exact Or.inr hd
        · exact Or.inl hx
        · exact Or.inr hx
    | none =>
      rw [ha] at h
      cases ht : sptree.lookup (f a) t with
      | some _ => simp [ht] at h
      | none =>
        rw [ht] at h
        rw [ih _ _ h, domain_insert_eq]
        funext x
        simp [UNION, INSERT, LIST_TO_SET, or_assoc, or_left_comm, or_comm]

theorem partial_col_success (f : Nat → Nat) (l : List Nat) (s t : num_set)
    (ht : sptree.domain t = IMAGE f (sptree.domain s))
    (hinj : INJ f (UNION (LIST_TO_SET l) (sptree.domain s)) UNIV) :
    ∃ s' t', check_partial_col f l s t = some (s', t') := by
  induction l generalizing s t with
  | nil => exact ⟨s, t, rfl⟩
  | cons a l ih =>
    have hsmall : INJ f (UNION (LIST_TO_SET l) (sptree.domain s)) UNIV :=
      ⟨fun _ _ => trivial, fun x y hx hy => hinj.2 x y
        (hx.elim (fun h => Or.inl (List.mem_cons_of_mem _ h)) Or.inr)
        (hy.elim (fun h => Or.inl (List.mem_cons_of_mem _ h)) Or.inr)⟩
    cases ha : sptree.lookup a s with
    | some _ =>
      obtain ⟨s', t', he⟩ := ih s t ht hsmall
      exact ⟨s', t', by simpa [check_partial_col, ha] using he⟩
    | none =>
      have hta : sptree.lookup (f a) t = none := by
        cases he : sptree.lookup (f a) t with
        | none => rfl
        | some u =>
          have hm : sptree.domain t (f a) := (Aux.domain_iff _ _).mpr ⟨u, he⟩
          rw [ht] at hm
          obtain ⟨x, hx, hs⟩ := hm
          have hax := hinj.2 a x (Or.inl (by simp [LIST_TO_SET])) (Or.inr hs) hx
          subst x
          obtain ⟨v, hv⟩ := (Aux.domain_iff _ _).mp hs
          rw [ha] at hv
          contradiction
      have ht' : sptree.domain (sptree.insert (f a) () t) =
          IMAGE f (sptree.domain (sptree.insert a () s)) := by
        rw [domain_insert_eq, domain_insert_eq, ht]
        funext x
        simp [INSERT, IMAGE, and_or_left, exists_or, eq_comm]
      have hinj' : INJ f (UNION (LIST_TO_SET l) (sptree.domain (sptree.insert a () s))) UNIV := by
        rw [domain_insert_eq]
        refine ⟨fun _ _ => trivial, ?_⟩
        intro x y hx hy
        apply hinj.2 x y
        · rcases hx with hx | rfl | hx
          · exact Or.inl (List.mem_cons_of_mem _ hx)
          · exact Or.inl (by simp [LIST_TO_SET])
          · exact Or.inr hx
        · rcases hy with hy | rfl | hy
          · exact Or.inl (List.mem_cons_of_mem _ hy)
          · exact Or.inl (by simp [LIST_TO_SET])
          · exact Or.inr hy
      obtain ⟨s', t', he⟩ := ih _ _ ht' hinj'
      exact ⟨s', t', by simpa [check_partial_col, ha, hta] using he⟩

theorem partial_col_inj (f : Nat → Nat) (l : List Nat) (s t s' t' : num_set)
    (ht : sptree.domain t = IMAGE f (sptree.domain s))
    (hinj : INJ f (sptree.domain s) UNIV)
    (h : check_partial_col f l s t = some (s', t')) :
    INJ f (UNION (LIST_TO_SET l) (sptree.domain s)) UNIV := by
  induction l generalizing s t with
  | nil =>
    have hs : UNION (LIST_TO_SET ([] : List Nat)) (sptree.domain s) = sptree.domain s := by
      funext x
      simp [UNION, LIST_TO_SET]
    rw [hs]
    exact hinj
  | cons a l ih =>
    rw [check_partial_col] at h
    cases ha : sptree.lookup a s with
    | some u =>
      rw [ha] at h
      have hh := ih s t ht hinj h
      have hd : sptree.domain s a := (Aux.domain_iff _ _).mpr ⟨u, ha⟩
      refine ⟨fun _ _ => trivial, ?_⟩
      intro x y hx hy
      simp only [UNION, LIST_TO_SET, List.mem_cons] at hx hy
      apply hh.2 x y
      · rcases hx with (rfl | hx) | hx
        · exact Or.inr hd
        · exact Or.inl hx
        · exact Or.inr hx
      · rcases hy with (rfl | hy) | hy
        · exact Or.inr hd
        · exact Or.inl hy
        · exact Or.inr hy
    | none =>
      rw [ha] at h
      cases hta : sptree.lookup (f a) t with
      | some _ => simp [hta] at h
      | none =>
        rw [hta] at h
        have hfresh : ∀ r, sptree.domain s r → f a ≠ f r := by
          intro r hr heq
          have hm : sptree.domain t (f a) := by rw [ht]; exact ⟨r, heq, hr⟩
          obtain ⟨v, hv⟩ := (Aux.domain_iff _ _).mp hm
          rw [hta] at hv
          contradiction
        have ht' : sptree.domain (sptree.insert (f a) () t) =
            IMAGE f (sptree.domain (sptree.insert a () s)) := by
          rw [domain_insert_eq, domain_insert_eq, ht]
          funext x
          simp [INSERT, IMAGE, and_or_left, exists_or, eq_comm]
        have hinj' : INJ f (sptree.domain (sptree.insert a () s)) UNIV := by
          rw [domain_insert_eq]
          refine ⟨fun _ _ => trivial, ?_⟩
          intro x y hx hy heq
          rcases hx with rfl | hx <;> rcases hy with rfl | hy
          · rfl
          · exact False.elim (hfresh y hy heq)
          · exact False.elim (hfresh x hx heq.symm)
          · exact hinj.2 x y hx hy heq
        have hh := ih _ _ ht' hinj' h
        have hs : UNION (LIST_TO_SET l) (sptree.domain (sptree.insert a () s)) =
            UNION (LIST_TO_SET (a :: l)) (sptree.domain s) := by
          rw [domain_insert_eq]
          funext x
          simp [UNION, LIST_TO_SET, INSERT, or_assoc, or_left_comm]
        rw [hs] at hh
        exact hh

end Aux.M12PartI
