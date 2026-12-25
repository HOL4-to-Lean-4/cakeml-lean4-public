import CakeML.Aux.M12PartF.Relations
import CakeML.Compiler.Backend.Semantics.WordSem

open Classical
noncomputable section
namespace Aux.M12PartF
open HOL sptree wordSem

theorem lrnext_odd (n : Nat) : lrnext (2*n+1) = 2*lrnext n := by
  rw [lrnext]
  simp only [show 2*n+1 ≠ 0 by omega, ↓reduceDIte]
  congr 2
  omega

theorem lrnext_even (n : Nat) : lrnext (2*n+2) = 2*lrnext n := by
  rw [lrnext]
  simp only [show 2*n+2 ≠ 0 by omega, ↓reduceDIte]
  congr 2
  omega

theorem foldi_cons_append {α : Type} (t : spt α) (i : Nat)
    (xs ys : List (Nat × α)) :
    foldi (fun k v a => (k,v)::a) i (xs ++ ys) t =
      foldi (fun k v a => (k,v)::a) i xs t ++ ys := by
  induction t generalizing i xs with
  | LN => rfl
  | LS => rfl
  | BN l r il ir => simp only [foldi, il, ir]
  | BS l v r il ir =>
      simp only [foldi, il]
      rw [← List.cons_append, ir]

theorem foldi_cons_map {α : Type} (t : spt α) (i c : Nat)
    (hc : c = 1 ∨ c = 2) (xs : List (Nat × α)) :
    foldi (fun k v a => (k,v)::a) (2*i+c)
      (xs.map (fun p => (2*p.1+c,p.2))) t =
    (foldi (fun k v a => (k,v)::a) i xs t).map (fun p => (2*p.1+c,p.2)) := by
  have hl (i : Nat) : lrnext (2*i+c) = 2*lrnext i := by
    rcases hc with rfl | rfl
    · exact lrnext_odd i
    · exact lrnext_even i
  induction t generalizing i xs with
  | LN => rfl
  | LS => rfl
  | BN l r il ir =>
      simp only [foldi, hl]
      rw [show 2*i+c+2*(2*lrnext i) = 2*(i+2*lrnext i)+c by omega, il]
      rw [show 2*i+c+2*lrnext i = 2*(i+lrnext i)+c by omega, ir]
  | BS l v r il ir =>
      simp only [foldi, hl]
      rw [show 2*i+c+2*(2*lrnext i) = 2*(i+2*lrnext i)+c by omega, il]
      change foldi _ (2*i+c+2*lrnext i)
        (((i,v)::foldi (fun k v a => (k,v)::a) (i+2*lrnext i) xs l).map
          (fun p => (2*p.1+c,p.2))) r = _
      rw [show 2*i+c+2*lrnext i = 2*(i+lrnext i)+c by omega, ir]

theorem toAList_BN {α : Type} (l r : spt α) :
    toAList (.BN l r) =
      (toAList r).map (fun p => (2*p.1+1,p.2)) ++
      (toAList l).map (fun p => (2*p.1+2,p.2)) := by
  conv => lhs; rw [toAList, foldi]; simp only [lrnext, Nat.zero_add, Nat.mul_one, ↓reduceDIte]
  rw [show foldi (fun k v a => (k,v)::a) 2 [] l =
      (toAList l).map (fun p => (2*p.1+2,p.2)) from
        foldi_cons_map l 0 2 (Or.inr rfl) []]
  exact foldi_cons_append r 1 [] _ |>.trans
    (congrArg (fun x => x ++ (toAList l).map (fun p => (2*p.1+2,p.2)))
      (foldi_cons_map r 0 1 (Or.inl rfl) []))

theorem toAList_BS {α : Type} (l r : spt α) (v : α) :
    toAList (.BS l v r) =
      (toAList r).map (fun p => (2*p.1+1,p.2)) ++
      (0,v) :: (toAList l).map (fun p => (2*p.1+2,p.2)) := by
  conv => lhs; rw [toAList, foldi]; simp only [lrnext, Nat.zero_add, Nat.mul_one, ↓reduceDIte]
  rw [show foldi (fun k v a => (k,v)::a) 2 [] l =
      (toAList l).map (fun p => (2*p.1+2,p.2)) from
        foldi_cons_map l 0 2 (Or.inr rfl) []]
  exact foldi_cons_append r 1 [] _ |>.trans
    (congrArg (fun x => x ++ (0,v) :: (toAList l).map (fun p => (2*p.1+2,p.2)))
      (foldi_cons_map r 0 1 (Or.inl rfl) []))

theorem mem_toAList {α : Type} (t : spt α) (k : Nat) (v : α) :
    (k,v) ∈ toAList t ↔ lookup k t = some v := by
  induction t generalizing k with
  | LN => simp [toAList, foldi, lookup]
  | LS a => simp [toAList, foldi, lookup, eq_comm]
  | BN l r il ir =>
      rw [toAList_BN]
      rcases Aux.key_cases k with rfl | ⟨j,rfl⟩ | ⟨j,rfl⟩ <;>
        simp only [List.mem_append, List.mem_map, Prod.mk.injEq,
          Aux.lookup_BN_zero, Aux.lookup_BN_odd, Aux.lookup_BN_even]
      all_goals grind
  | BS l a r il ir =>
      rw [toAList_BS]
      rcases Aux.key_cases k with rfl | ⟨j,rfl⟩ | ⟨j,rfl⟩ <;>
        simp only [List.mem_append, List.mem_cons, List.mem_map, Prod.mk.injEq,
          Aux.lookup_BS_zero, Aux.lookup_BS_odd, Aux.lookup_BS_even]
      all_goals grind

theorem alookup_eq_at {α : Type} (xs : List (Nat × α))
    (f : Nat → Option α) (k : Nat)
    (hs : ∀ v, (k,v) ∈ xs ↔ f k = some v) : ALOOKUP xs k = f k := by
  induction xs with
  | nil =>
      cases hf : f k with
      | none => rfl
      | some v => have := (hs v).mpr hf; cases this
  | cons a xs ih =>
      by_cases hk : a.1 = k
      · rw [ALOOKUP, if_pos hk]
        exact ((hs a.2).mp (by cases a; simp_all)).symm
      · rw [ALOOKUP, if_neg hk]
        apply ih
        intro v
        have hh : (k,v) ≠ a := by intro he; exact hk (congrArg Prod.fst he).symm
        simpa only [List.mem_cons, hh, false_or] using hs v

theorem alookup_toAList {α : Type} (t : spt α) (k : Nat) :
    ALOOKUP (toAList t) k = lookup k t :=
  alookup_eq_at (toAList t) (fun j => lookup j t) k (fun v => mem_toAList t k v)

theorem mem_snoc {α : Type} (xs : List α) (a x : α) :
    x ∈ SNOC a xs ↔ x = a ∨ x ∈ xs := by
  induction xs with
  | nil => simp [SNOC]
  | cons b xs ih => simp [SNOC, ih, or_left_comm, or_comm]

theorem mem_genlist {α : Type} (f : Nat → α) (n : Nat) (x : α) :
    x ∈ GENLIST f n ↔ ∃ i, i < n ∧ f i = x := by
  induction n with
  | zero => simp [GENLIST]
  | succ n ih =>
      rw [GENLIST, mem_snoc, ih]
      constructor
      · rintro (rfl | ⟨i,hi,he⟩)
        · exact ⟨n,by omega,rfl⟩
        · exact ⟨i,by omega,he⟩
      · rintro ⟨i,hi,he⟩
        by_cases hh : i < n
        · exact Or.inr ⟨i,hh,he⟩
        · have : i = n := by omega
          exact Or.inl (this ▸ he.symm)

theorem el_eq {α : Type} [Nonempty α] (xs : List α) (i : Nat)
    (hi : i < xs.length) : HOL.EL i xs = xs[i] := by
  induction i generalizing xs with
  | zero => cases xs with
      | nil => simp at hi
      | cons a xs => rfl
  | succ i ih =>
      cases xs with
      | nil => simp at hi
      | cons a xs => exact ih xs (by simpa using hi)

theorem mem_rearrange {α : Type} [Nonempty α]
    (f : Nat → Nat) (xs : List α) (x : α) :
    x ∈ list_rearrange f xs ↔ x ∈ xs := by
  unfold list_rearrange
  split
  · rename_i hf
    rw [mem_genlist]
    constructor
    · rintro ⟨i,hi,he⟩
      have hb : f i < xs.length := hf.1.1 i hi
      rw [el_eq xs _ hb] at he
      exact he ▸ List.getElem_mem hb
    · intro hx
      obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hx
      obtain ⟨j,hj,hji⟩ := hf.2.2 i hi
      refine ⟨j,hj,?_⟩
      rw [hji, el_eq xs i hi, he]
  · rfl

theorem env_to_list_lookup {α : Type} (t : num_map (word_loc α))
    (f : Nat → Nat → Nat) (k : Nat) :
    ALOOKUP (env_to_list t f).1 k = lookup k t := by
  apply alookup_eq_at
  intro v
  simp only [env_to_list, mem_rearrange, mllist.sort_MEM, mem_toAList]

end Aux.M12PartF
