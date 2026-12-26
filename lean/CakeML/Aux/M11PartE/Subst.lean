import CakeML.Aux.M11PartE.Labels

open Classical HOL bvi_tmc bviProps
noncomputable section

namespace Aux.M11PartE

mutual
theorem subst_uses (xs : List bvi.exp) (E e : bvi.exp) (us : List Nat)
    (h : subst xs E = some (e, us)) : EVERY (fun i => i < xs.length) us := by
  cases E <;> simp only [subst] at h
  all_goals try contradiction
  · split at h
    · next x hx =>
        have hl := (misc.LLOOKUP_EQ_EL xs _ x).mp hx
        cases h
        exact ⟨hl.1, trivial⟩
    · cases h
      trivial
  · split at h
    · contradiction
    · next es' us' hs =>
        have hh := substs_uses xs _ es' us' hs
        cases h
        exact hh
termination_by sizeOf E

theorem substs_uses (xs Es es : List bvi.exp) (us : List Nat)
    (h : substs xs Es = some (es, us)) : EVERY (fun i => i < xs.length) us := by
  cases Es with
  | nil => cases h; trivial
  | cons E Es =>
    simp only [substs] at h
    split at h
    · next e' u1 es' u2 he hs =>
        cases h
        have hh := subst_uses xs E e' u1 he
        have ht := substs_uses xs Es es' u2 hs
        clear he hs
        induction u1 with
        | nil => exact ht
        | cons i is ih => exact ⟨hh.1, ih hh.2⟩
    · contradiction
termination_by sizeOf Es
end

mutual
theorem subst_labels (xs : List bvi.exp) (E e : bvi.exp) (us : List Nat)
    (h : subst xs E = some (e, us)) :
    SUBSET (get_code_labels e) (UNION (get_code_labels E) (get_code_labels_list xs)) := by
  cases E <;> simp only [subst] at h
  all_goals try contradiction
  · split at h
    · next x hx =>
        have hm : x ∈ xs := by
          rw [misc.LLOOKUP, Aux.oEL_eq] at hx
          exact List.mem_of_getElem? hx
        cases h
        intro n hn
        right
        rw [← labels_list_set]
        exact ⟨_, List.mem_map.mpr ⟨e, hm, rfl⟩, hn⟩
    · cases h
      intro n hn
      simp [get_code_labels, EMPTY] at hn
  · split at h
    · contradiction
    · next es' us' hs =>
        have hh := substs_labels xs _ es' us' hs
        cases h
        intro n hn
        simp only [get_code_labels, UNION] at hn ⊢
        rcases hn with hn | hn
        · exact Or.inl (Or.inl hn)
        · exact (hh n hn).imp_left Or.inr
termination_by sizeOf E

theorem substs_labels (xs Es es : List bvi.exp) (us : List Nat)
    (h : substs xs Es = some (es, us)) :
    SUBSET (get_code_labels_list es) (UNION (get_code_labels_list Es) (get_code_labels_list xs)) := by
  cases Es with
  | nil =>
    cases h
    intro n hn
    simp [get_code_labels_list, EMPTY] at hn
  | cons E Es =>
    simp only [substs] at h
    split at h
    · next e' u1 es' u2 he hs =>
        cases h
        have hh := subst_labels xs E e' u1 he
        have ht := substs_labels xs Es es' u2 hs
        intro n hn
        simp only [get_code_labels_list, UNION] at hn ⊢
        rcases hn with hn | hn
        · exact (hh n hn).imp_left Or.inl
        · exact (ht n hn).imp_left Or.inr
    · contradiction
termination_by sizeOf Es
end

mutual
theorem subst_pred (P : bvi.exp → Prop) (hv : ∀ i, P (.Var i))
    (ho : ∀ op es es', P (.Op op es) → (∀ e ∈ es', P e) → P (.Op op es'))
    (hc : ∀ op es, P (.Op op es) → ∀ e ∈ es, P e)
    (xs : List bvi.exp) (E e : bvi.exp) (us : List Nat)
    (hs : ∀ x ∈ xs, P x) (hp : P E) (h : subst xs E = some (e, us)) : P e := by
  cases E <;> simp only [subst] at h
  all_goals try contradiction
  · split at h
    · next x hx =>
        have hm : x ∈ xs := by
          rw [misc.LLOOKUP, Aux.oEL_eq] at hx
          exact List.mem_of_getElem? hx
        cases h
        exact hs _ hm
    · cases h
      exact hv _
  · rename_i op es
    split at h
    · contradiction
    · next es' us' he =>
        have hh := substs_pred P hv ho hc xs es es' us' hs (hc op es hp) he
        cases h
        exact ho op es _ hp hh
termination_by sizeOf E

theorem substs_pred (P : bvi.exp → Prop) (hv : ∀ i, P (.Var i))
    (ho : ∀ op es es', P (.Op op es) → (∀ e ∈ es', P e) → P (.Op op es'))
    (hc : ∀ op es, P (.Op op es) → ∀ e ∈ es, P e)
    (xs Es es : List bvi.exp) (us : List Nat)
    (hs : ∀ x ∈ xs, P x) (hp : ∀ x ∈ Es, P x)
    (h : substs xs Es = some (es, us)) : ∀ e ∈ es, P e := by
  cases Es with
  | nil => cases h; simp
  | cons E Es =>
    simp only [substs] at h
    split at h
    · next e' u1 es' u2 he ht =>
        have hh := subst_pred P hv ho hc xs E e' u1 hs (hp E (by simp)) he
        have ht' := substs_pred P hv ho hc xs Es es' u2 hs (fun x hx => hp x (by simp [hx])) ht
        cases h
        simpa using And.intro hh ht'
    · contradiction
termination_by sizeOf Es
end

theorem inline_pred (P : bvi.exp → Prop) (hv : ∀ i, P (.Var i))
    (ho : ∀ op es es', P (.Op op es) → (∀ e ∈ es', P e) → P (.Op op es'))
    (hc : ∀ op es, P (.Op op es) → ∀ e ∈ es, P e)
    (hl : ∀ es E, P (.Let es E) → (∀ e ∈ es, P e) ∧ P E)
    (m : Nat) (b E : bvi.exp) (hp : P b) (h : inline m b = some E) : P E := by
  cases b <;> simp only [bvi_tmc.inline] at h
  all_goals try contradiction
  all_goals try (cases h; exact hp)
  rename_i xs b
  obtain ⟨hxs, hb⟩ := hl xs b hp
  split at h
  · split at h
    · contradiction
    · next b' hbi =>
      have hb' := inline_pred P hv ho hc hl _ b b' hb hbi
      split at h
      · next e us hs =>
        have he := subst_pred P hv ho hc xs b' e us hxs hb' hs
        split at h
        · cases h; exact he
        · contradiction
      · contradiction
  · contradiction
termination_by sizeOf b

theorem inline_labels (m : Nat) (b E : bvi.exp) (h : bvi_tmc.inline m b = some E) :
    SUBSET (get_code_labels E) (get_code_labels b) := by
  cases b <;> simp only [bvi_tmc.inline] at h
  all_goals try contradiction
  all_goals try (cases h; exact fun _ hn => hn)
  rename_i xs b
  split at h
  · split at h
    · contradiction
    · next b' hb =>
      have hh := inline_labels _ b b' hb
      split at h
      · next e us hs =>
        have he := subst_labels xs b' e us hs
        split at h
        · cases h
          intro n hn
          have := he n hn
          simp only [get_code_labels, UNION] at this ⊢
          exact this.elim (fun hn => Or.inr (hh n hn)) Or.inl
        · contradiction
      · contradiction
  · contradiction
termination_by sizeOf b

theorem substs_length (xs Es es : List bvi.exp) (us : List Nat)
    (h : substs xs Es = some (es, us)) : Es.length = es.length := by
  induction Es generalizing es us with
  | nil => cases h; rfl
  | cons E Es ih =>
    simp only [substs] at h
    split at h
    · next e' u1 es' u2 he ht =>
      have hh := ih es' u2 ht
      cases h
      simpa using hh
    · contradiction

theorem pure_op_length (op : closLang.op) (es es' : List bvi.exp)
    (hl : es.length = es'.length) (hp : pure_op op es) : pure_op op es' := by
  unfold pure_op at hp
  split at hp
  · have he : es' = [] := by cases es' <;> simp_all
    subst es'
    exact hp
  · trivial
  · contradiction

mutual
theorem subst_pure (xs : List bvi.exp) (E e : bvi.exp) (us : List Nat) (n : Nat)
    (h : subst xs E = some (e, us)) (hp : pure_exp (n + xs.length) E)
    (hu : ∀ i ∈ us, pure_exp n (EL i xs)) : pure_exp n e := by
  cases E <;> simp only [subst] at h
  all_goals try contradiction
  · rename_i i
    split at h
    · next x hx =>
      have hl := (misc.LLOOKUP_EQ_EL xs i x).mp hx
      cases h
      have hi := hu i (by simp)
      simpa only [hl.2] using hi
    · next hx =>
      cases h
      have hi : xs.length ≤ i := by
        by_cases hlt : i < xs.length
        · rw [misc.LLOOKUP_THM, if_pos hlt] at hx
          contradiction
        · omega
      simp only [pure_exp] at hp ⊢
      omega
  · rename_i op es
    split at h
    · contradiction
    · next es' us' he =>
      have hl := substs_length xs es es' us' he
      have hh := substs_pure xs es es' us' n he hp.2
      cases h
      exact ⟨pure_op_length op es es' hl hp.1, hh hu⟩
termination_by sizeOf E

theorem substs_pure (xs Es es : List bvi.exp) (us : List Nat) (n : Nat)
    (h : substs xs Es = some (es, us)) (hp : pure_exps (n + xs.length) Es)
    (hu : ∀ i ∈ us, pure_exp n (EL i xs)) : pure_exps n es := by
  cases Es with
  | nil => cases h; trivial
  | cons E Es =>
    simp only [substs] at h
    split at h
    · next e' u1 es' u2 he ht =>
      have hh := subst_pure xs E e' u1 n he hp.1
      have htail := substs_pure xs Es es' u2 n ht hp.2
      cases h
      exact ⟨hh (fun i hi => hu i (List.mem_append_left _ hi)),
        htail (fun i hi => hu i (List.mem_append_right _ hi))⟩
    · contradiction
termination_by sizeOf Es
end

end Aux.M11PartE
