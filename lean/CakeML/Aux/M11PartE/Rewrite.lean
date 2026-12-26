import CakeML.Aux.M11PartE.Subst

open Classical HOL bvi_tmc bviProps
noncomputable section

namespace Aux.M11PartE

variable
  (hf : ∀ n loc x e, float_call n loc x = some e → SUBSET (get_code_labels e) (get_code_labels x))
  (hc : ∀ n loc e bs cb, bvi_to_cb n loc e = some (bs, cb) →
    SUBSET (get_code_labels_list bs) (get_code_labels e))

include hf hc

theorem rewrite_wrapper_labels (loc lo n : Nat) (e y : bvi.exp)
    (h : rewrite_wrapper loc lo n e = some y) :
    SUBSET (get_code_labels y) (UNION (get_code_labels e) (INSERT lo EMPTY)) := by
  cases e <;> simp only [rewrite_wrapper] at h
  all_goals try contradiction
  · rename_i xi xt xe
    split at h
    · contradiction
    · next yt ht he =>
      have hi := rewrite_wrapper_labels loc lo n xt yt ht
      cases h
      intro k hk
      simp only [get_code_labels, UNION] at hk ⊢
      rcases hk with hk | hk | hk
      · exact Or.inl (Or.inl hk)
      · exact (hi k hk).imp_left (fun h => Or.inr (Or.inl h))
      · exact Or.inl (Or.inr (Or.inr hk))
    · next ye ht he =>
      have hi := rewrite_wrapper_labels loc lo n xe ye he
      cases h
      intro k hk
      simp only [get_code_labels, UNION] at hk ⊢
      rcases hk with hk | hk | hk
      · exact Or.inl (Or.inl hk)
      · exact Or.inl (Or.inr (Or.inl hk))
      · exact (hi k hk).imp_left (fun h => Or.inr (Or.inr h))
    · next yt ye ht he =>
      have hi := rewrite_wrapper_labels loc lo n xt yt ht
      have hj := rewrite_wrapper_labels loc lo n xe ye he
      cases h
      intro k hk
      simp only [get_code_labels, UNION] at hk ⊢
      rcases hk with hk | hk | hk
      · exact Or.inl (Or.inl hk)
      · exact (hi k hk).imp_left (fun h => Or.inr (Or.inl h))
      · exact (hj k hk).imp_left (fun h => Or.inr (Or.inr h))
  · rename_i xs x
    split at h
    · next z hz =>
      split at h
      · next bs tag left child right hb =>
        have hl := hc n loc z bs _ hb
        have hz' := hf n loc (.Let xs x) z hz
        cases h
        intro k hk
        rw [get_code_labels, wrapper_labels] at hk
        exact hk.elim (fun h => Or.inl (hz' k (hl k h))) Or.inr
      · contradiction
    · split at h
      · contradiction
      · next z hz =>
        have hi := rewrite_wrapper_labels loc lo (n + xs.length) x z hz
        cases h
        intro k hk
        simp only [get_code_labels, UNION] at hk ⊢
        exact hk.elim (fun h => Or.inl (Or.inl h))
          (fun h => (hi k h).imp_left Or.inr)
  · rename_i x
    cases he : rewrite_wrapper loc lo n x with
    | none => simp [he] at h
    | some z =>
      have hi := rewrite_wrapper_labels loc lo n x z he
      simp only [he, Option.map_some, Option.some.injEq] at h
      subst y
      simpa only [get_code_labels] using hi
  · rename_i op args
    split at h
    · next bs tag left child right hb =>
      have hl := hc n loc (.Op op args) bs _ hb
      cases h
      intro k hk
      rw [get_code_labels, wrapper_labels] at hk
      exact hk.elim (fun h => Or.inl (hl k h)) Or.inr
    · contradiction
termination_by sizeOf e

omit hf hc in
theorem fill_labels (p i : Nat) (e : bvi.exp) :
    get_code_labels (fill_hole p i e) = get_code_labels e := by
  funext n
  simp [fill_hole, get_code_labels, get_code_labels_list, UNION, EMPTY,
    closLang.assign_get_code_label]

theorem rewrite_worker_labels (loc lo p i n : Nat) (e : bvi.exp) :
    SUBSET (get_code_labels (rewrite_worker loc lo p i n e))
      (UNION (get_code_labels e) (INSERT lo EMPTY)) := by
  have hcompiled : ∀ (e : bvi.exp) bs cb p i,
      bvi_to_cb n loc e = some (bs, cb) →
      SUBSET (get_code_labels (.Let bs (cb_to_bvi_worker cb lo p i)))
        (UNION (get_code_labels e) (INSERT lo EMPTY)) := by
    intro e bs cb p i hb k hk
    rw [get_code_labels, worker_labels] at hk
    exact hk.elim (fun h => Or.inl (hc n loc e bs cb hb k h)) Or.inr
  cases e with
  | Var v =>
    rw [rewrite_worker.eq_def]
    dsimp only
    rw [fill_labels]
    exact fun _ hk => Or.inl hk
  | If xi xt xe =>
    rw [rewrite_worker]
    have ht := rewrite_worker_labels loc lo p i n xt
    have he := rewrite_worker_labels loc lo p i n xe
    intro k hk
    simp only [get_code_labels, UNION] at hk ⊢
    rcases hk with hk | hk | hk
    · exact Or.inl (Or.inl hk)
    · exact (ht k hk).imp_left (fun h => Or.inr (Or.inl h))
    · exact (he k hk).imp_left (fun h => Or.inr (Or.inr h))
  | Let xs x =>
    rw [rewrite_worker]
    split
    · next z hz =>
      have hz' := hf n loc (.Let xs x) z hz
      split
      · next bs cb hb =>
        intro k hk
        exact (hcompiled z bs cb _ _ hb k hk).imp_left (fun h => hz' k h)
      · rw [fill_labels]
        intro k hk
        exact Or.inl (hz' k hk)
    · have hi := rewrite_worker_labels loc lo (p + xs.length) (i + xs.length)
          (n + xs.length) x
      intro k hk
      simp only [get_code_labels, UNION] at hk ⊢
      exact hk.elim (fun h => Or.inl (Or.inl h))
        (fun h => (hi k h).imp_left Or.inr)
  | Raise x =>
    rw [rewrite_worker]
    exact fun _ hk => Or.inl hk
  | Tick x =>
    rw [rewrite_worker]
    simpa only [get_code_labels] using rewrite_worker_labels loc lo p i n x
  | Call ts dest args handler =>
    rw [rewrite_worker.eq_6]
    split
    · next bs cb hb => exact hcompiled _ bs cb _ _ hb
    · rw [fill_labels]
      exact fun _ hk => Or.inl hk
  | Op op args =>
    rw [rewrite_worker]
    split
    · next bs cb hb => exact hcompiled _ bs cb _ _ hb
    · rw [fill_labels]
      exact fun _ hk => Or.inl hk
  | Force k v =>
    rw [rewrite_worker.eq_def]
    dsimp only
    rw [fill_labels]
    exact fun _ hk => Or.inl hk
  | LetCall r t d xs x =>
    rw [rewrite_worker.eq_def]
    dsimp only
    rw [fill_labels]
    exact fun _ hk => Or.inl hk
  | Return xs =>
    rw [rewrite_worker.eq_def]
    dsimp only
    rw [fill_labels]
    exact fun _ hk => Or.inl hk
termination_by sizeOf e

omit hf hc in
theorem compile_each_mono (n : Nat)
    (xs : List (Nat × Nat × bvi.exp × backend_common.metadata)) :
    n ≤ (compile_each n xs).fst := by
  induction xs generalizing n with
  | nil => exact Nat.le_refl _
  | cons q xs ih =>
    rcases q with ⟨loc, arity, e, md⟩
    simp only [compile_each]
    split
    · exact ih n
    · exact Nat.le_trans (Nat.le_add_right n _) (ih _)

end Aux.M11PartE
