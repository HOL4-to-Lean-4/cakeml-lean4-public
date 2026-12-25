import CakeML.Compiler.Backend.RegAlloc.Proofs.RegAllocProof
import CakeML.Compiler.Backend.RegAlloc.LinearScan

open Classical HOL reg_allocProof
noncomputable section

namespace Aux.M12PartI

theorem inverts_insert (f g : spt Nat) (r v : Nat)
    (h : sp_inverts f g) (hg : sptree.lookup v g = none) :
    sp_inverts (sptree.insert r v f) (sptree.insert v r g) := by
  intro m fm hm
  rw [Aux.lookup_insert] at hm ⊢
  by_cases he : m = r
  · simp only [if_pos he, Option.some.injEq] at hm
    simp [← hm, he]
  · simp only [if_neg he] at hm
    have hi := h m fm hm
    have hne : fm ≠ v := by intro hv; subst fm; rw [hg] at hi; contradiction
    simpa [hne] using hi

theorem domain_insert_eq {α : Type} (s : spt α) (r : Nat) (v : α) :
    sptree.domain (sptree.insert r v s) = INSERT r (sptree.domain s) := by
  funext x
  apply propext
  rw [Aux.domain_iff]
  simp only [Aux.lookup_insert, INSERT]
  by_cases h : x = r <;> simp [h, Aux.domain_iff]

theorem mem_foldi_pair {α : Type} : ∀ (t : spt α) (i : Nat)
    (acc : List (Nat × α)) x v,
    (x, v) ∈ sptree.foldi (fun k v a => (k, v) :: a) i acc t ↔
      (∃ k, sptree.lookup k t = some v ∧ x = i + sptree.lrnext i * k) ∨
      (x, v) ∈ acc := by
  intro t
  induction t with
  | LN => intros; simp [sptree.foldi, Aux.lookup_LN]
  | LS a =>
    intro i acc x v
    simp only [sptree.foldi, List.mem_cons, Prod.mk.injEq]
    constructor
    · rintro (⟨rfl, rfl⟩ | h)
      · exact Or.inl ⟨0, Aux.lookup_LS_zero _, by simp⟩
      · exact Or.inr h
    · rintro (⟨k, hk, hx⟩ | h)
      · rcases Aux.key_cases k with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩
        · rw [Aux.lookup_LS_zero] at hk
          exact Or.inl ⟨by simpa using hx, (Option.some.inj hk).symm⟩
        · rw [Aux.lookup_LS_odd] at hk; cases hk
        · rw [Aux.lookup_LS_even] at hk; cases hk
      · exact Or.inr h
  | BN t1 t2 ih1 ih2 =>
    intro i acc x v
    simp only [sptree.foldi]
    rw [ih2, ih1, (Aux.lrnext_add i).1, (Aux.lrnext_add i).2]
    generalize sptree.lrnext i = L
    have e1 : ∀ k, L * (2 * k + 1) = 2 * L * k + L := fun k => by
      rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm L 2]
    have e2 : ∀ k, L * (2 * k + 2) = 2 * L * k + 2 * L := fun k => by
      rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm L 2]
    constructor
    · rintro (⟨k, hk, hx⟩ | ⟨k, hk, hx⟩ | h)
      · exact Or.inl ⟨2 * k + 1, by rw [Aux.lookup_BN_odd]; exact hk, by rw [e1]; omega⟩
      · exact Or.inl ⟨2 * k + 2, by rw [Aux.lookup_BN_even]; exact hk, by rw [e2]; omega⟩
      · exact Or.inr h
    · rintro (⟨k, hk, hx⟩ | h)
      · rcases Aux.key_cases k with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩
        · rw [Aux.lookup_BN_zero] at hk; cases hk
        · rw [Aux.lookup_BN_odd] at hk
          exact Or.inl ⟨j, hk, by rw [e1] at hx; omega⟩
        · rw [Aux.lookup_BN_even] at hk
          exact Or.inr (Or.inl ⟨j, hk, by rw [e2] at hx; omega⟩)
      · exact Or.inr (Or.inr h)
  | BS t1 a t2 ih1 ih2 =>
    intro i acc x v
    simp only [sptree.foldi]
    rw [ih2]
    simp only [List.mem_cons, Prod.mk.injEq]
    rw [ih1, (Aux.lrnext_add i).1, (Aux.lrnext_add i).2]
    generalize sptree.lrnext i = L
    have e1 : ∀ k, L * (2 * k + 1) = 2 * L * k + L := fun k => by
      rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm L 2]
    have e2 : ∀ k, L * (2 * k + 2) = 2 * L * k + 2 * L := fun k => by
      rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm L 2]
    constructor
    · rintro (⟨k, hk, hx⟩ | ⟨rfl, rfl⟩ | ⟨k, hk, hx⟩ | h)
      · exact Or.inl ⟨2 * k + 1, by rw [Aux.lookup_BS_odd]; exact hk, by rw [e1]; omega⟩
      · exact Or.inl ⟨0, Aux.lookup_BS_zero _ _ _, by simp⟩
      · exact Or.inl ⟨2 * k + 2, by rw [Aux.lookup_BS_even]; exact hk, by rw [e2]; omega⟩
      · exact Or.inr h
    · rintro (⟨k, hk, hx⟩ | h)
      · rcases Aux.key_cases k with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩
        · rw [Aux.lookup_BS_zero] at hk
          exact Or.inr (Or.inl ⟨by simpa using hx, (Option.some.inj hk).symm⟩)
        · rw [Aux.lookup_BS_odd] at hk
          exact Or.inl ⟨j, hk, by rw [e1] at hx; omega⟩
        · rw [Aux.lookup_BS_even] at hk
          exact Or.inr (Or.inr (Or.inl ⟨j, hk, by rw [e2] at hx; omega⟩))
      · exact Or.inr (Or.inr (Or.inr h))

theorem mem_toAList_pair {α : Type} (t : spt α) (x : Nat) (v : α) :
    (x, v) ∈ sptree.toAList t ↔ sptree.lookup x t = some v := by
  simp [sptree.toAList, mem_foldi_pair, Aux.lrnext_zero]

theorem lrnext_pos (i : Nat) : 0 < sptree.lrnext i := by
  rw [Aux.lrnext_eq]
  split
  · omega
  · have := lrnext_pos ((i - 1) / 2)
    omega
termination_by i
decreasing_by omega

theorem foldi_pairs_append {α : Type} (t : spt α) (i : Nat)
    (acc : List (Nat × α)) :
    sptree.foldi (fun k v a => (k, v) :: a) i acc t =
      sptree.foldi (fun k v a => (k, v) :: a) i [] t ++ acc := by
  induction t generalizing i acc with
  | LN => rfl
  | LS a => rfl
  | BN t1 t2 ih1 ih2 =>
    simp only [sptree.foldi]
    rw [ih2, ih1]
    conv => rhs; rw [ih2]
    simp only [List.append_assoc]
  | BS t1 a t2 ih1 ih2 =>
    simp only [sptree.foldi]
    rw [ih2, ih1]
    conv => rhs; rw [ih2]
    simp only [List.append_assoc, List.cons_append]

theorem nodup_foldi_keys {α : Type} (t : spt α) (i : Nat) :
    ((sptree.foldi (fun k v a => (k, v) :: a) i [] t).map Prod.fst).Nodup := by
  induction t generalizing i with
  | LN => simp [sptree.foldi]
  | LS a => simp [sptree.foldi]
  | BN t1 t2 ih1 ih2 =>
    simp only [sptree.foldi]
    rw [foldi_pairs_append t2]
    simp only [List.map_append, List.nodup_append]
    refine ⟨ih2 _, ih1 _, ?_⟩
    intro x hx y hy heq
    subst y
    obtain ⟨k, _, hk⟩ := (Aux.mem_foldi _ _ [] x).mp hx |>.resolve_right (by simp)
    obtain ⟨j, _, hj⟩ := (Aux.mem_foldi _ _ [] x).mp hy |>.resolve_right (by simp)
    rw [(Aux.lrnext_add i).1] at hk
    rw [(Aux.lrnext_add i).2] at hj
    have he : sptree.lrnext i * (2 * k + 1) = sptree.lrnext i * (2 * j + 2) := by
      simp only [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm (sptree.lrnext i) 2]
      omega
    have := Nat.eq_of_mul_eq_mul_left (lrnext_pos i) he
    omega
  | BS t1 a t2 ih1 ih2 =>
    simp only [sptree.foldi]
    rw [foldi_pairs_append t2]
    simp only [List.map_append, List.map_cons, List.nodup_append, List.nodup_cons]
    refine ⟨ih2 _, ⟨?_, ih1 _⟩, ?_⟩
    · intro hi
      obtain ⟨j, _, hj⟩ := (Aux.mem_foldi _ _ [] i).mp hi |>.resolve_right (by simp)
      have := lrnext_pos i
      omega
    · intro x hx y hy heq
      subst y
      obtain ⟨k, _, hk⟩ := (Aux.mem_foldi _ _ [] x).mp hx |>.resolve_right (by simp)
      rcases List.mem_cons.mp hy with heqi | hym
      · subst x
        have := lrnext_pos i
        omega
      · obtain ⟨j, _, hj⟩ := (Aux.mem_foldi _ _ [] x).mp hym |>.resolve_right (by simp)
        rw [(Aux.lrnext_add i).1] at hk
        rw [(Aux.lrnext_add i).2] at hj
        have he : sptree.lrnext i * (2 * k + 1) = sptree.lrnext i * (2 * j + 2) := by
          simp only [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm (sptree.lrnext i) 2]
          omega
        have := Nat.eq_of_mul_eq_mul_left (lrnext_pos i) he
        omega

theorem nodup_toAList_keys {α : Type} (t : spt α) :
    ((sptree.toAList t).map Prod.fst).Nodup := nodup_foldi_keys t 0

theorem nodup_toAList_values (f g : spt Nat) (h : sp_inverts f g) :
    ((sptree.toAList f).map Prod.snd).Nodup := by
  have hmap : ∀ (l : List (Nat × Nat)),
      (l.map Prod.fst).Nodup →
      (∀ p ∈ l, sptree.lookup p.1 f = some p.2) → (l.map Prod.snd).Nodup := by
    intro l
    induction l with
    | nil => simp
    | cons p ps ih =>
      intro hn hl
      simp only [List.map_cons, List.nodup_cons] at hn ⊢
      refine ⟨?_, ih hn.2 (fun q hq => hl q (List.mem_cons_of_mem _ hq))⟩
      intro hm
      obtain ⟨q, hq, he⟩ := List.mem_map.mp hm
      have hp' := h _ _ (hl p (by simp))
      have hq' := h _ _ (hl q (by simp [hq]))
      rw [he] at hq'
      have heq := Option.some.inj (hq'.symm.trans hp')
      exact hn.1 (List.mem_map.mpr ⟨q, hq, heq⟩)
  exact hmap _ (nodup_toAList_keys f) (fun p hp => (mem_toAList_pair f p.1 p.2).mp hp)

theorem nodup_length_le_subset (xs ys : List Nat) (hn : xs.Nodup)
    (hs : ∀ x ∈ xs, x ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    have hd := List.nodup_cons.mp hn
    have hx := hs x (by simp)
    have hh := ih (ys.erase x) hd.2 (by
      intro y hy
      apply List.mem_erase_of_ne (by intro he; subst y; exact hd.1 hy) |>.mpr
      exact hs y (by simp [hy]))
    rw [List.length_erase_of_mem hx] at hh
    have hp : 0 < ys.length := by cases ys <;> simp_all
    simp only [List.length_cons]
    omega

theorem nodup_bounded_length (xs : List Nat) (n : Nat) (hn : xs.Nodup)
    (hb : ∀ x ∈ xs, x < n) : xs.length ≤ n := by
  have hh := nodup_length_le_subset xs (List.range n) hn
    (fun x hx => List.mem_range.mpr (hb x hx))
  simpa using hh

end Aux.M12PartI
