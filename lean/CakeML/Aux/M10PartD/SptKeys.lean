import CakeML.Prelude.Sptree

namespace Aux.M10PartD
open sptree HOL

theorem lrnext_child (i c : Nat) (hc : c = 1 ∨ c = 2) :
    lrnext (2*i+c) = 2*lrnext i := by
  have hn : 2*i+c ≠ 0 := by rcases hc with rfl | rfl <;> omega
  have hd : (2*i+c-1)/2 = i := by rcases hc with rfl | rfl <;> omega
  rw [lrnext, dif_neg hn, hd]

theorem foldi_child {α β : Type} (f : Nat → α → β → β) (t : spt α)
    (i c : Nat) (acc : β) (hc : c = 1 ∨ c = 2) :
    foldi f (2*i+c) acc t = foldi (fun k v a => f (2*k+c) v a) i acc t := by
  induction t generalizing i acc with
  | LN => rfl
  | LS a => rfl
  | BN l r ihl ihr =>
    rw [foldi,foldi,lrnext_child i c hc]
    have h1 : 2*i+c+2*(2*lrnext i) = 2*(i+2*lrnext i)+c := by omega
    have h2 : 2*i+c+2*lrnext i = 2*(i+lrnext i)+c := by omega
    rw [h1,h2,ihl,ihr]
  | BS l a r ihl ihr =>
    rw [foldi,foldi,lrnext_child i c hc]
    have h1 : 2*i+c+2*(2*lrnext i) = 2*(i+2*lrnext i)+c := by omega
    have h2 : 2*i+c+2*lrnext i = 2*(i+lrnext i)+c := by omega
    rw [h1,h2,ihl,ihr]

theorem foldi_pair_map {α : Type} (t : spt α) (i : Nat)
    (acc : List (Nat × α)) (g : Nat → Nat) :
    foldi (fun k v a => (g k,v)::a) i (acc.map fun p => (g p.1,p.2)) t =
      (foldi (fun k v a => (k,v)::a) i acc t).map (fun p => (g p.1,p.2)) := by
  induction t generalizing i acc with
  | LN => rfl
  | LS a => rfl
  | BN l r ihl ihr => simp only [foldi,← ihl,← ihr]
  | BS l a r ihl ihr => simp only [foldi,← ihl,← ihr,List.map_cons]

theorem foldi_pair_append {α : Type} (t : spt α) (i : Nat)
    (acc : List (Nat × α)) :
    foldi (fun k v a => (k,v)::a) i acc t =
      foldi (fun k v a => (k,v)::a) i [] t ++ acc := by
  induction t generalizing i acc with
  | LN => rfl
  | LS a => rfl
  | BN l r ihl ihr =>
    simp only [foldi]
    rw [ihr _ (foldi _ _ acc l), ihl _ acc, ihr _ (foldi _ _ [] l)]
    simp only [List.append_assoc]
  | BS l a r ihl ihr =>
    simp only [foldi]
    rw [ihr _ ((i,a)::foldi _ _ acc l), ihl _ acc,
      ihr _ ((i,a)::foldi _ _ [] l)]
    simp only [List.cons_append,List.append_assoc]

theorem foldi_pair_child {α : Type} (t : spt α) (c : Nat) (hc : c = 1 ∨ c = 2) :
    foldi (fun k v a => (k,v)::a) c [] t =
      (toAList t).map (fun p => (2*p.1+c,p.2)) := by
  have h := foldi_child (fun k (v : α) a => (k,v)::a) t 0 c [] hc
  simpa only [Nat.mul_zero,Nat.zero_add,toAList] using
    h.trans (foldi_pair_map t 0 [] (fun k => 2*k+c))

def sptKeys {α : Type} (t : spt α) : List Nat := (toAList t).map Prod.fst

theorem sptKeys_BN {α : Type} (l r : spt α) :
    sptKeys (BN l r) = (sptKeys r).map (fun k => 2*k+1) ++
      (sptKeys l).map (fun k => 2*k+2) := by
  simp only [sptKeys,toAList,foldi,lrnext,↓reduceDIte,Nat.zero_add,Nat.mul_one]
  rw [foldi_pair_append r 1, foldi_pair_child r 1 (Or.inl rfl),
    foldi_pair_child l 2 (Or.inr rfl)]
  simp only [sptKeys,List.map_append,List.map_map,Function.comp_def]
  rfl

theorem sptKeys_BS {α : Type} (l r : spt α) (a : α) :
    sptKeys (BS l a r) = (sptKeys r).map (fun k => 2*k+1) ++
      0 :: (sptKeys l).map (fun k => 2*k+2) := by
  simp only [sptKeys,toAList,foldi,lrnext,↓reduceDIte,Nat.zero_add,Nat.mul_one]
  rw [foldi_pair_append r 1, foldi_pair_child r 1 (Or.inl rfl),
    foldi_pair_child l 2 (Or.inr rfl)]
  simp only [sptKeys,List.map_append,List.map_cons,List.map_map,Function.comp_def]
  rfl

theorem even_mod (n : Nat) : EVEN n ↔ n % 2 = 0 := by
  induction n with
  | zero => simp [EVEN]
  | succ n ih => rw [EVEN,ih]; omega

theorem mem_child_one (n : Nat) (xs : List Nat) :
    n ∈ xs.map (fun k => 2*k+1) ↔ n ≠ 0 ∧ ¬ EVEN n ∧ (n-1)/2 ∈ xs := by
  simp only [List.mem_map,even_mod]
  constructor
  · rintro ⟨k,hk,rfl⟩
    have hd : (2*k+1-1)/2 = k := by omega
    exact ⟨by omega,by omega,by simpa only [hd] using hk⟩
  · rintro ⟨hn,he,hk⟩
    exact ⟨(n-1)/2,hk,by omega⟩

theorem mem_child_two (n : Nat) (xs : List Nat) :
    n ∈ xs.map (fun k => 2*k+2) ↔ n ≠ 0 ∧ EVEN n ∧ (n-1)/2 ∈ xs := by
  simp only [List.mem_map,even_mod]
  constructor
  · rintro ⟨k,hk,rfl⟩
    have hd : (2*k+2-1)/2 = k := by omega
    exact ⟨by omega,by omega,by simpa only [hd] using hk⟩
  · rintro ⟨hn,he,hk⟩
    exact ⟨(n-1)/2,hk,by omega⟩

theorem mem_sptKeys {α : Type} (t : spt α) (n : Nat) :
    n ∈ sptKeys t ↔ ∃ a, lookup n t = some a := by
  induction t generalizing n with
  | LN => simp [sptKeys,toAList,foldi,lookup]
  | LS a =>
    by_cases hn : n = 0 <;> simp [sptKeys,toAList,foldi,lookup,hn]
  | BN l r ihl ihr =>
    rw [sptKeys_BN]
    simp only [List.mem_append,mem_child_one,mem_child_two,ihl,ihr]
    by_cases hn : n = 0 <;> by_cases he : EVEN n <;> simp [lookup,hn,he]
  | BS l a r ihl ihr =>
    rw [sptKeys_BS]
    simp only [List.mem_append,List.mem_cons,mem_child_one,mem_child_two,ihl,ihr]
    by_cases hn : n = 0 <;> by_cases he : EVEN n <;> simp [lookup,hn,he]

theorem nodup_sptKeys {α : Type} (t : spt α) : (sptKeys t).Nodup := by
  have inj (c : Nat) : Function.Injective (fun k : Nat => 2*k+c) := by
    intro a b h
    change 2*a+c = 2*b+c at h
    omega
  have ndmap (xs : List Nat) (c : Nat) (h : xs.Nodup) :
      (xs.map (fun k => 2*k+c)).Nodup :=
    List.Pairwise.map _ (fun _ _ hab he => hab (inj c he)) h
  have disj (xs ys : List Nat) :
      ∀ n, n ∈ xs.map (fun k => 2*k+1) →
        ∀ m, m ∈ ys.map (fun k => 2*k+2) → n ≠ m := by
    intro n hn m hm he
    rcases List.mem_map.mp hn with ⟨a,ha,rfl⟩
    rcases List.mem_map.mp hm with ⟨b,hb,rfl⟩
    omega
  induction t with
  | LN => simp [sptKeys,toAList,foldi]
  | LS a => simp [sptKeys,toAList,foldi]
  | BN l r ihl ihr =>
    rw [sptKeys_BN,List.nodup_append]
    exact ⟨ndmap _ _ ihr,ndmap _ _ ihl,disj _ _⟩
  | BS l a r ihl ihr =>
    rw [sptKeys_BS,List.nodup_append]
    refine ⟨ndmap _ _ ihr,?_,?_⟩
    · rw [List.nodup_cons]
      exact ⟨by simp only [List.mem_map]; rintro ⟨k,hk,h⟩; omega,ndmap _ _ ihl⟩
    · intro n hn m hm he
      rcases List.mem_cons.mp hm with hz | hm
      · rcases List.mem_map.mp hn with ⟨k,hk,h⟩
        omega
      · exact disj _ _ n hn m hm he

end Aux.M10PartD
