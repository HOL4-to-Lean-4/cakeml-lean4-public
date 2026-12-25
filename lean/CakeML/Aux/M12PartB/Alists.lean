import CakeML.Aux.M12PartB.Sets

open Classical
noncomputable section
namespace Aux.M12PartB
open HOL sptree

theorem lrnext_odd (n : Nat) : lrnext (2 * n + 1) = 2 * lrnext n := by
  rw [lrnext]
  have h : 2 * n + 1 ≠ 0 := by omega
  have hd : (2 * n + 1 - 1) / 2 = n := by omega
  simp only [dif_neg h, hd]

theorem lrnext_even (n : Nat) : lrnext (2 * n + 2) = 2 * lrnext n := by
  rw [lrnext]
  have h : 2 * n + 2 ≠ 0 := by omega
  have hd : (2 * n + 2 - 1) / 2 = n := by omega
  simp only [dif_neg h, hd]

theorem lrnext_steps (i : Nat) :
    lrnext (i + lrnext i) = 2 * lrnext i ∧
    lrnext (i + 2 * lrnext i) = 2 * lrnext i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    rcases Aux.key_cases i with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩
    · simp [lrnext]
    · have hj := ih j (by omega)
      rw [lrnext_odd]
      have h1 : 2 * j + 1 + 2 * lrnext j = 2 * (j + lrnext j) + 1 := by omega
      have h2 : 2 * j + 1 + 2 * (2 * lrnext j) = 2 * (j + 2 * lrnext j) + 1 := by omega
      rw [h1, h2, lrnext_odd, lrnext_odd, hj.1, hj.2]
      exact ⟨rfl, rfl⟩
    · have hj := ih j (by omega)
      rw [lrnext_even]
      have h1 : 2 * j + 2 + 2 * lrnext j = 2 * (j + lrnext j) + 2 := by omega
      have h2 : 2 * j + 2 + 2 * (2 * lrnext j) = 2 * (j + 2 * lrnext j) + 2 := by omega
      rw [h1, h2, lrnext_even, lrnext_even, hj.1, hj.2]
      exact ⟨rfl, rfl⟩

def entries {α : Type} : spt α → List (Nat × α)
  | .LN => []
  | .LS a => [(0, a)]
  | .BN l r => (entries r).map (fun p => (2 * p.1 + 1, p.2)) ++
      (entries l).map (fun p => (2 * p.1 + 2, p.2))
  | .BS l a r => (entries r).map (fun p => (2 * p.1 + 1, p.2)) ++
      (0, a) :: (entries l).map (fun p => (2 * p.1 + 2, p.2))

theorem foldi_entries {α : Type} (t : spt α) (i : Nat) (acc : List (Nat × α)) :
    foldi (fun k v a => (k, v) :: a) i acc t =
      (entries t).map (fun p => (i + lrnext i * p.1, p.2)) ++ acc := by
  induction t generalizing i acc with
  | LN => rfl
  | LS a => simp [foldi, entries]
  | BN l r ihl ihr | BS l a r ihl ihr =>
    simp only [foldi, entries, ihr, ihl, (lrnext_steps i).1, (lrnext_steps i).2,
      List.map_append, List.map_cons, List.map_map, List.append_assoc, List.cons_append]
    congr 2 <;>
      simp [Function.comp_def, Nat.mul_add, Nat.add_mul, Nat.mul_assoc,
        Nat.mul_comm, Nat.mul_left_comm, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem toAList_entries {α : Type} (t : spt α) : toAList t = entries t := by
  rw [toAList, foldi_entries]
  simp [lrnext]

def entry_keys {α : Type} (t : spt α) := (entries t).map Prod.fst

theorem entry_keys_BN {α : Type} (l r : spt α) :
    entry_keys (.BN l r) = (entry_keys r).map (fun k => 2 * k + 1) ++
      (entry_keys l).map (fun k => 2 * k + 2) := by
  simp [entry_keys, entries, List.map_map, Function.comp_def]

theorem entry_keys_BS {α : Type} (l r : spt α) (a : α) :
    entry_keys (.BS l a r) = (entry_keys r).map (fun k => 2 * k + 1) ++
      0 :: (entry_keys l).map (fun k => 2 * k + 2) := by
  simp [entry_keys, entries, List.map_map, Function.comp_def]

theorem list_set_map {α β : Type} (f : α → β) (l : List α) :
    LIST_TO_SET (l.map f) = IMAGE f (LIST_TO_SET l) := by
  funext x
  apply propext
  simp only [LIST_TO_SET, List.mem_map, IMAGE]
  constructor
  · rintro ⟨a, ha, rfl⟩; exact ⟨a, rfl, ha⟩
  · rintro ⟨a, rfl, ha⟩; exact ⟨a, ha, rfl⟩

theorem list_set_append {α : Type} (l r : List α) :
    LIST_TO_SET (l ++ r) = UNION (LIST_TO_SET l) (LIST_TO_SET r) := by
  funext x
  apply propext
  simp [LIST_TO_SET, UNION]

theorem list_set_cons {α : Type} (a : α) (l : List α) :
    LIST_TO_SET (a :: l) = INSERT a (LIST_TO_SET l) := by
  funext x
  apply propext
  simp [LIST_TO_SET, INSERT]

theorem entry_keys_domain {α : Type} (t : spt α) : LIST_TO_SET (entry_keys t) = domain t := by
  induction t with
  | LN => funext x; simp [entry_keys, entries, domain, LIST_TO_SET, EMPTY]
  | LS a => funext x; simp [entry_keys, entries, domain, LIST_TO_SET, INSERT, EMPTY]
  | BN l r ihl ihr =>
    rw [entry_keys_BN, list_set_append, list_set_map, list_set_map, ihl, ihr]
    funext x
    apply propext
    exact or_comm
  | BS l a r ihl ihr =>
    rw [entry_keys_BS, list_set_append, list_set_cons, list_set_map, list_set_map, ihl, ihr]
    funext x
    apply propext
    simp [domain, INSERT, UNION, EMPTY, or_assoc, or_comm, or_left_comm]

theorem nodup_map_of_inj {α β : Type} (f : α → β) (hf : ∀ a b, f a = f b → a = b)
    (l : List α) (h : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a l ih =>
    simp only [List.nodup_cons] at h
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih h.2⟩
    intro hm
    obtain ⟨b, hb, he⟩ := List.mem_map.1 hm
    exact h.1 (hf b a he ▸ hb)

theorem entry_keys_distinct {α : Type} (t : spt α) : (entry_keys t).Nodup := by
  induction t with
  | LN => exact List.nodup_nil
  | LS a => simp [entry_keys, entries]
  | BN l r ihl ihr =>
    rw [entry_keys_BN, List.nodup_append]
    refine ⟨nodup_map_of_inj _ (by intro a b h; omega) _ ihr,
      nodup_map_of_inj _ (by intro a b h; omega) _ ihl, ?_⟩
    intro a ha b hb heq
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
    obtain ⟨y, hy, he⟩ := List.mem_map.1 hb
    omega
  | BS l a r ihl ihr =>
    rw [entry_keys_BS, List.nodup_append]
    refine ⟨nodup_map_of_inj _ (by intro a b h; omega) _ ihr, ?_, ?_⟩
    · rw [List.nodup_cons]
      constructor
      · intro h
        obtain ⟨y, hy, he⟩ := List.mem_map.1 h
        omega
      · exact nodup_map_of_inj _ (by intro a b h; omega) _ ihl
    · intro k hk b hm heq
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hk
      simp only [List.mem_cons] at hm
      rcases hm with hm | hm
      · omega
      · obtain ⟨y, hy, he⟩ := List.mem_map.1 hm
        omega

theorem nodup_map_on {α β : Type} (f : α → β) (l : List α) (h : l.Nodup)
    (hf : ∀ a, a ∈ l → ∀ b, b ∈ l → f a = f b → a = b) : (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a l ih =>
    simp only [List.nodup_cons] at h
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih h.2 (fun x hx y hy he => hf x (by simp [hx]) y (by simp [hy]) he)⟩
    intro hm
    obtain ⟨b, hb, he⟩ := List.mem_map.1 hm
    have heq := hf b (by simp [hb]) a (by simp) he
    exact h.1 (heq ▸ hb)

theorem all_distinct_iff_nodup {α : Type} (l : List α) : ALL_DISTINCT l ↔ l.Nodup := by
  induction l with
  | nil => simp [ALL_DISTINCT]
  | cons a l ih => simp only [ALL_DISTINCT, List.nodup_cons, ih]

end Aux.M12PartB
