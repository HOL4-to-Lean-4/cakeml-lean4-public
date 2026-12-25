import CakeML.Compiler.Backend.RegAlloc.LinearScan
import CakeML.Aux.PartA.Spt

open Classical
noncomputable section
namespace Aux.M12PartB
open HOL sptree linear_scan reg_alloc

theorem domain_insert {α : Type} (s : spt α) (k : Nat) (v : α) :
    domain (insert k v s) = INSERT k (domain s) := by
  funext x
  apply propext
  simp only [Aux.domain_iff, Aux.lookup_insert, INSERT]
  by_cases h : x = k <;> simp [h]

theorem domain_delete {α : Type} (s : spt α) (k : Nat) :
    domain (delete k s) = fun x => domain s x ∧ x ≠ k := by
  funext x
  apply propext
  simp only [Aux.domain_iff, Aux.lookup_delete]
  by_cases h : x = k <;> simp [h]

theorem lookup_difference {α β : Type} (s : spt α) (t : spt β) (k : Nat) :
    lookup k (difference s t) = if (lookup k t).isSome then none else lookup k s := by
  induction s generalizing t k with
  | LN => simp [difference, Aux.lookup_LN]
  | LS a =>
    cases t <;> rcases Aux.key_cases k with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩ <;>
      simp [difference, Aux.lookup_LN, Aux.lookup_LS_zero, Aux.lookup_LS_odd,
        Aux.lookup_LS_even, Aux.lookup_BN_zero, Aux.lookup_BN_odd, Aux.lookup_BN_even,
        Aux.lookup_BS_zero, Aux.lookup_BS_odd, Aux.lookup_BS_even]
  | BN a b iha ihb | BS a v b iha ihb =>
    cases t <;> rcases Aux.key_cases k with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩ <;>
      simp [difference, Aux.lookup_mk_BN, Aux.lookup_mk_BS, Aux.lookup_LN,
        Aux.lookup_LS_zero, Aux.lookup_LS_odd, Aux.lookup_LS_even,
        Aux.lookup_BN_zero, Aux.lookup_BN_odd, Aux.lookup_BN_even,
        Aux.lookup_BS_zero, Aux.lookup_BS_odd, Aux.lookup_BS_even, iha, ihb]

theorem domain_difference {α β : Type} (s : spt α) (t : spt β) :
    domain (difference s t) = DIFF (domain s) (domain t) := by
  funext x
  apply propext
  simp only [Aux.domain_iff, lookup_difference, DIFF]
  cases lookup x t <;> simp

theorem lookup_list_insert (l : List Nat) (s : num_set) (x : Nat) :
    lookup x (numset_list_insert l s) = if MEM x l then some () else lookup x s := by
  induction l generalizing s with
  | nil => simp [numset_list_insert, MEM]
  | cons a l ih =>
    simp only [numset_list_insert, ih, Aux.lookup_insert, MEM, List.mem_cons]
    by_cases h : x = a <;> by_cases h' : x ∈ l <;> simp [h, h']

theorem inj_subset {α β : Type} {f : α → β} {s t : HOL.set α}
    (hi : INJ f t UNIV) (hs : SUBSET s t) : INJ f s UNIV := by
  exact ⟨fun _ _ => trivial, fun _ _ ha hb he => hi.2 _ _ (hs _ ha) (hs _ hb) he⟩

theorem inj_insert {f : Nat → Nat} {s : num_set} {fs : num_set} {a : Nat}
    (he : domain fs = IMAGE f (domain s)) (hi : INJ f (domain s) UNIV)
    (ha : lookup (f a) fs = none) : INJ f (domain (insert a () s)) UNIV := by
  rw [domain_insert]
  have hn : ∀ b, domain s b → f a ≠ f b := by
    intro b hb hf
    have hm : domain fs (f a) := by rw [he]; exact ⟨b, hf, hb⟩
    obtain ⟨v, hv⟩ := (Aux.domain_iff _ _).1 hm
    simp [ha] at hv
  refine ⟨fun _ _ => trivial, ?_⟩
  intro x y hx hy hxy
  rcases hx with rfl | hx <;> rcases hy with rfl | hy
  · rfl
  · exact False.elim (hn _ hy hxy)
  · exact False.elim (hn _ hx hxy.symm)
  · exact hi.2 _ _ hx hy hxy

theorem image_insert {f : Nat → Nat} {s fs : num_set} {a : Nat}
    (he : domain fs = IMAGE f (domain s)) :
    domain (insert (f a) () fs) = IMAGE f (domain (insert a () s)) := by
  rw [domain_insert, domain_insert, he]
  funext x
  apply propext
  simp only [INSERT, IMAGE]
  constructor
  · rintro (rfl | ⟨b, hb, hs⟩)
    · exact ⟨a, rfl, Or.inl rfl⟩
    · exact ⟨b, hb, Or.inr hs⟩
  · rintro ⟨b, hb, rfl | hs⟩
    · exact Or.inl hb
    · exact Or.inr ⟨b, hb, hs⟩

theorem partial_image (f : Nat → Nat) (l : List Nat) : ∀ live flive live' flive',
    domain flive = IMAGE f (domain live) →
    check_partial_col f l live flive = some (live', flive') →
    domain flive' = IMAGE f (domain live') := by
  induction l with
  | nil =>
    intro live flive live' flive' he h
    cases h
    exact he
  | cons a l ih =>
    intro live flive live' flive' he h
    simp only [check_partial_col] at h
    cases hs : lookup a live with
    | some u => simp only [hs] at h; exact ih _ _ _ _ he h
    | none =>
      simp only [hs] at h
      cases hf : lookup (f a) flive with
      | some u => simp [hf] at h
      | none =>
        simp only [hf] at h
        exact ih _ _ _ _ (image_insert he) h

theorem partial_inj (f : Nat → Nat) (l : List Nat) : ∀ live flive live' flive',
    domain flive = IMAGE f (domain live) → INJ f (domain live) UNIV →
    check_partial_col f l live flive = some (live', flive') →
    INJ f (domain live') UNIV := by
  induction l with
  | nil =>
    intro live flive live' flive' he hi h
    cases h
    exact hi
  | cons a l ih =>
    intro live flive live' flive' he hi h
    simp only [check_partial_col] at h
    cases hs : lookup a live with
    | some u => simp only [hs] at h; exact ih _ _ _ _ he hi h
    | none =>
      simp only [hs] at h
      cases hf : lookup (f a) flive with
      | some u => simp [hf] at h
      | none =>
        simp only [hf] at h
        exact ih _ _ _ _ (image_insert he) (inj_insert he hi hf) h

theorem insert_present (a : Nat) (s : num_set) (h : lookup a s = some ()) :
    insert a () s = s := by
  induction s generalizing a with
  | LN => simp [Aux.lookup_LN] at h
  | LS u =>
    rcases Aux.key_cases a with rfl | ⟨m, rfl⟩ | ⟨m, rfl⟩ <;>
      simp_all [Aux.insert_zero, Aux.lookup_LS_zero, Aux.lookup_LS_odd, Aux.lookup_LS_even]
  | BN l r ihl ihr =>
    rcases Aux.key_cases a with rfl | ⟨m, rfl⟩ | ⟨m, rfl⟩
    · simp [Aux.lookup_BN_zero] at h
    · simp only [Aux.lookup_BN_odd] at h
      simp [Aux.insert_odd, ihr _ h]
    · simp only [Aux.lookup_BN_even] at h
      simp [Aux.insert_even, ihl _ h]
  | BS l u r ihl ihr =>
    rcases Aux.key_cases a with rfl | ⟨m, rfl⟩ | ⟨m, rfl⟩
    · simp [Aux.insert_zero]
    · simp only [Aux.lookup_BS_odd] at h
      simp [Aux.insert_odd, ihr _ h]
    · simp only [Aux.lookup_BS_even] at h
      simp [Aux.insert_even, ihl _ h]

theorem partial_eq (f : Nat → Nat) (l : List Nat) : ∀ live flive live' flive',
    check_partial_col f l live flive = some (live', flive') →
    live' = numset_list_insert l live := by
  induction l with
  | nil => intro live flive live' flive' h; cases h; rfl
  | cons a l ih =>
    intro live flive live' flive' h
    simp only [check_partial_col] at h
    cases hs : lookup a live with
    | some u =>
      simp only [hs] at h
      simpa only [numset_list_insert, insert_present a live hs] using ih _ _ _ _ h
    | none =>
      simp only [hs] at h
      cases hf : lookup (f a) flive with
      | some u => simp [hf] at h
      | none =>
        simp only [hf] at h
        exact ih _ _ _ _ h

theorem insert_filter (P : Nat → Prop) (l : List Nat) : ∀ s,
    (∀ a, ¬ P a → lookup a s = some ()) →
    numset_list_insert (FILTER P l) s = numset_list_insert l s := by
  induction l with
  | nil => intro s h; rfl
  | cons a l ih =>
    intro s h
    by_cases ha : P a
    · simp only [FILTER, if_pos ha, numset_list_insert]
      apply ih
      intro x hx
      by_cases he : x = a <;> simp [Aux.lookup_insert, he, h x hx]
    · simp only [FILTER, if_neg ha, numset_list_insert, insert_present a s (h a ha)]
      exact ih s h

theorem partial_succeeds (f : Nat → Nat) (l : List Nat) : ∀ live flive,
    domain flive = IMAGE f (domain live) →
    INJ f (UNION (LIST_TO_SET l) (domain live)) UNIV →
    ∃ a b, check_partial_col f l live flive = some (a, b) := by
  induction l with
  | nil => intro live flive he hi; exact ⟨live, flive, rfl⟩
  | cons x l ih =>
    intro live flive he hi
    have ht : INJ f (UNION (LIST_TO_SET l) (domain live)) UNIV :=
      inj_subset hi (by
        intro a ha
        rcases ha with ha | ha
        · exact Or.inl (List.mem_cons_of_mem _ ha)
        · exact Or.inr ha)
    cases hs : lookup x live with
    | some u =>
      simpa only [check_partial_col, hs] using ih live flive he ht
    | none =>
      have hf : lookup (f x) flive = none := by
        cases hf : lookup (f x) flive with
        | none => rfl
        | some u =>
          have hm : domain flive (f x) := (Aux.domain_iff _ _).2 ⟨u, hf⟩
          rw [he] at hm
          obtain ⟨y, hy, hm⟩ := hm
          have hxy : x = y := hi.2 _ _ (Or.inl (by simp [LIST_TO_SET])) (Or.inr hm) hy
          subst y
          obtain ⟨v, hv⟩ := (Aux.domain_iff _ _).1 hm
          simp [hs] at hv
      simp only [check_partial_col, hs, hf]
      apply ih _ _ (image_insert he)
      apply inj_subset hi
      intro a ha
      rw [domain_insert] at ha
      rcases ha with ha | (rfl | ha)
      · exact Or.inl (List.mem_cons_of_mem _ ha)
      · exact Or.inl (by simp [LIST_TO_SET])
      · exact Or.inr ha

theorem domain_unit_fromAList (l : List Nat) :
    domain (sptree.fromAList (MAP (fun x => (x, ())) l)) = LIST_TO_SET l := by
  induction l with
  | nil => funext x; simp [sptree.fromAList, MAP, domain, EMPTY, LIST_TO_SET]
  | cons a l ih =>
    change domain (insert a () (sptree.fromAList (MAP (fun x => (x, ())) l))) = _
    rw [domain_insert, ih]
    funext x
    apply propext
    simp [INSERT, LIST_TO_SET]

theorem domain_union {α : Type} (s t : spt α) :
    domain (sptree.union s t) = UNION (domain s) (domain t) := by
  funext x
  apply propext
  simp only [Aux.domain_iff, Aux.lookup_union, UNION]
  cases lookup x s <;> cases lookup x t <;> simp

theorem erasure_bounds (s t : spt Int) (n m : Int) (hn : m ≤ n)
    (hb : ∀ r v, lookup r s = some v → n ≤ v)
    (hk : ∀ r v, lookup r t = some v → lookup r s = some v) :
    (∀ r, (lookup r t).getD m ≤ (lookup r s).getD n) ∧
    (∀ r v, lookup r t = some v → m ≤ v) := by
  constructor
  · intro r
    cases ht : lookup r t with
    | none =>
      cases hs : lookup r s with
      | none => exact hn
      | some v => exact Int.le_trans hn (hb r v hs)
    | some v => simp [hk r v ht]
  · intro r v hv
    exact Int.le_trans hn (hb r v (hk r v hv))

theorem difference_bounds {α : Type} (s : spt Int) (t : spt α) (n : Int)
    (hb : ∀ r v, lookup r s = some v → n ≤ v) :
    (∀ r, (lookup r (difference s t)).getD n ≤ (lookup r s).getD n) ∧
    (∀ r v, lookup r (difference s t) = some v → n ≤ v) := by
  apply erasure_bounds s _ n n (Int.le_refl _) hb
  intro r v hv
  rw [lookup_difference] at hv
  cases lookup r t <;> simp_all

theorem difference_domain_subset {α β γ δ : Type} (a : spt α) (b : spt β)
    (s : spt γ) (t : spt δ)
    (h : SUBSET (domain b) (UNION (domain a) (domain s))) :
    SUBSET (domain (difference b t)) (UNION (domain (difference a t)) (domain s)) := by
  rw [domain_difference, domain_difference]
  intro r hr
  rcases h r hr.1 with ha | hs
  · exact Or.inl ⟨ha, hr.2⟩
  · exact Or.inr hs

theorem lookup_none_of_not_domain {α : Type} (s : spt α) (r : Nat)
    (h : ¬ domain s r) : lookup r s = none := by
  cases hs : lookup r s with
  | none => rfl
  | some v => exact False.elim (h ((Aux.domain_iff _ _).2 ⟨v, hs⟩))

end Aux.M12PartB
