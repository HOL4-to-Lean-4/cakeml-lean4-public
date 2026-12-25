import CakeML.Aux.M3PartA.Unification

noncomputable section
namespace Aux.M12PartA
open HOL Classical

theorem wf_insert {α : Type} (t : spt α) (n : Nat) (v : α) (h : sptree.wf t) :
    sptree.wf (sptree.insert n v t) := Aux.M3PartA.wf_insert v n t h

theorem wf_delete {α : Type} (t : spt α) (n : Nat) (h : sptree.wf t) :
    sptree.wf (sptree.delete n t) := Aux.M3PartA.wf_delete t n h

theorem tree_ext {α : Type} {s t : spt α} (hs : sptree.wf s) (ht : sptree.wf t)
    (h : ∀ n, sptree.lookup n s = sptree.lookup n t) : s = t :=
  Aux.M3PartA.tree_eq_of_lookup hs ht h

theorem union_eq_empty {α : Type} (s t : spt α) : sptree.union s t = LN ↔ s = LN ∧ t = LN := by
  cases s <;> cases t <;> simp [sptree.union]

theorem wf_union {α : Type} (s t : spt α) (hs : sptree.wf s) (ht : sptree.wf t) :
    sptree.wf (sptree.union s t) := by
  induction s generalizing t <;> cases t <;> simp_all [sptree.union, sptree.wf, sptree.isEmpty, union_eq_empty]

theorem wf_mk_BN {α : Type} (s t : spt α) (hs : sptree.wf s) (ht : sptree.wf t) :
    sptree.wf (sptree.mk_BN s t) := by
  cases s <;> cases t <;> simp_all [sptree.mk_BN, sptree.wf, sptree.isEmpty]

theorem wf_mk_BS {α : Type} (s t : spt α) (v : α) (hs : sptree.wf s) (ht : sptree.wf t) :
    sptree.wf (sptree.mk_BS s v t) := by
  cases s <;> cases t <;> simp_all [sptree.mk_BS, sptree.wf, sptree.isEmpty]

theorem wf_inter {α β : Type} (s : spt α) (t : spt β) : sptree.wf (sptree.inter s t) := by
  induction s generalizing t <;> cases t <;>
    simp only [sptree.inter] <;> first
    | trivial
    | apply wf_mk_BN <;> solve_by_elim
    | apply wf_mk_BS <;> solve_by_elim

theorem lrnext_double (i c : Nat) (hc : c = 1 ∨ c = 2) :
    sptree.lrnext (2 * i + c) = 2 * sptree.lrnext i := by
  have hz : 2 * i + c ≠ 0 := by rcases hc with rfl | rfl <;> omega
  rw [sptree.lrnext, dif_neg hz]
  congr 2
  rcases hc with rfl | rfl <;> omega

theorem foldi_affine {α : Type} (t : spt α) (i : Nat) (acc : List (Nat × α))
    (c : Nat) (hc : c = 1 ∨ c = 2) :
    sptree.foldi (fun k v a => (k, v) :: a) (2 * i + c)
      (acc.map (fun p => (2 * p.1 + c, p.2))) t =
    (sptree.foldi (fun k v a => (k, v) :: a) i acc t).map (fun p => (2 * p.1 + c, p.2)) := by
  induction t generalizing i acc with
  | LN => rfl
  | LS v => rfl
  | BN l r ihl ihr =>
      simp only [sptree.foldi, lrnext_double i c hc]
      have h1 : 2 * i + c + 2 * sptree.lrnext i = 2 * (i + sptree.lrnext i) + c := by omega
      have h2 : 2 * i + c + 2 * (2 * sptree.lrnext i) = 2 * (i + 2 * sptree.lrnext i) + c := by omega
      rw [h1, h2, ihl, ihr]
  | BS l v r ihl ihr =>
      simp only [sptree.foldi, lrnext_double i c hc]
      have h1 : 2 * i + c + 2 * sptree.lrnext i = 2 * (i + sptree.lrnext i) + c := by omega
      have h2 : 2 * i + c + 2 * (2 * sptree.lrnext i) = 2 * (i + 2 * sptree.lrnext i) + c := by omega
      rw [h1, h2, ihl]
      exact ihr (i + sptree.lrnext i) ((i, v) :: sptree.foldi (fun k v a => (k, v) :: a) (i + 2 * sptree.lrnext i) acc l)

theorem foldi_append {α : Type} (t : spt α) (i : Nat) (acc : List (Nat × α)) :
    sptree.foldi (fun k v a => (k, v) :: a) i acc t =
      sptree.foldi (fun k v a => (k, v) :: a) i [] t ++ acc := by
  induction t generalizing i acc with
  | LN => rfl
  | LS v => rfl
  | BN l r ihl ihr =>
      simp only [sptree.foldi]
      conv => lhs; rw [ihr, ihl]
      conv => rhs; rw [ihr]
      simp only [List.append_assoc]
  | BS l v r ihl ihr =>
      simp only [sptree.foldi]
      conv => lhs; rw [ihr, ihl]
      conv => rhs; rw [ihr]
      simp only [List.append_assoc, List.cons_append]

theorem keys_domain {α : Type} (t : spt α) :
    HOL.LIST_TO_SET ((sptree.toAList t).map Prod.fst) = sptree.domain t := by
  have odd (t : spt α) : sptree.foldi (fun k v a => (k, v) :: a) 1 [] t =
      (sptree.toAList t).map (fun p => (2 * p.1 + 1, p.2)) := by
    simpa [sptree.toAList] using foldi_affine t 0 [] 1 (Or.inl rfl)
  have even (t : spt α) : sptree.foldi (fun k v a => (k, v) :: a) 2 [] t =
      (sptree.toAList t).map (fun p => (2 * p.1 + 2, p.2)) := by
    simpa [sptree.toAList] using foldi_affine t 0 [] 2 (Or.inr rfl)
  induction t with
  | LN => funext k; apply propext; simp [sptree.toAList, sptree.foldi, sptree.domain, LIST_TO_SET, EMPTY]
  | LS v => funext k; apply propext; simp [sptree.toAList, sptree.foldi, sptree.domain, LIST_TO_SET, INSERT, EMPTY]
  | BN l r ihl ihr =>
      simp only [sptree.toAList, sptree.foldi, sptree.lrnext, ↓reduceDIte, Nat.zero_add, Nat.mul_one]
      change LIST_TO_SET ((sptree.foldi (fun k v a => (k, v) :: a) 1
        (sptree.foldi (fun k v a => (k, v) :: a) 2 [] l) r).map Prod.fst) = _
      rw [foldi_append r, odd, even]
      funext k
      apply propext
      rw [sptree.domain, ← ihl, ← ihr]
      simp [LIST_TO_SET, UNION, IMAGE, List.map_map, or_comm, and_comm, eq_comm]
  | BS l v r ihl ihr =>
      simp only [sptree.toAList, sptree.foldi, sptree.lrnext, ↓reduceDIte, Nat.zero_add, Nat.mul_one]
      change LIST_TO_SET ((sptree.foldi (fun k v a => (k, v) :: a) 1
        ((0, v) :: sptree.foldi (fun k v a => (k, v) :: a) 2 [] l) r).map Prod.fst) = _
      rw [foldi_append r, odd, even]
      funext k
      apply propext
      rw [sptree.domain, ← ihl, ← ihr]
      simp [LIST_TO_SET, UNION, IMAGE, INSERT, EMPTY, List.map_map, or_comm, or_left_comm, or_assoc, and_comm, eq_comm]

theorem keys_BN {α : Type} (l r : spt α) :
    (sptree.toAList (BN l r)).map Prod.fst =
      ((sptree.toAList r).map Prod.fst).map (fun n => 2 * n + 1) ++
      ((sptree.toAList l).map Prod.fst).map (fun n => 2 * n + 2) := by
  simp only [sptree.toAList, sptree.foldi, sptree.lrnext, ↓reduceDIte, Nat.zero_add, Nat.mul_one]
  rw [foldi_append r]
  have h1 := foldi_affine r 0 [] 1 (Or.inl rfl)
  have h2 := foldi_affine l 0 [] 2 (Or.inr rfl)
  simp only [List.map_nil, Nat.mul_zero, Nat.zero_add] at h1 h2
  rw [h1,h2]
  simp [List.map_map]
  rfl

theorem keys_BS {α : Type} (l r : spt α) (v : α) :
    (sptree.toAList (BS l v r)).map Prod.fst =
      ((sptree.toAList r).map Prod.fst).map (fun n => 2 * n + 1) ++
      0 :: ((sptree.toAList l).map Prod.fst).map (fun n => 2 * n + 2) := by
  simp only [sptree.toAList, sptree.foldi, sptree.lrnext, ↓reduceDIte, Nat.zero_add, Nat.mul_one]
  rw [foldi_append r]
  have h1 := foldi_affine r 0 [] 1 (Or.inl rfl)
  have h2 := foldi_affine l 0 [] 2 (Or.inr rfl)
  simp only [List.map_nil, Nat.mul_zero, Nat.zero_add] at h1 h2
  rw [h1,h2]
  simp [List.map_map]
  rfl

theorem keys_nodup {α : Type} (t : spt α) : ((sptree.toAList t).map Prod.fst).Nodup := by
  have inj1 : Function.Injective (fun n : Nat => 2 * n + 1) := by intro a b h; dsimp at h; omega
  have inj2 : Function.Injective (fun n : Nat => 2 * n + 2) := by intro a b h; dsimp at h; omega
  induction t with
  | LN => simp [sptree.toAList,sptree.foldi]
  | LS v => simp [sptree.toAList,sptree.foldi]
  | BN l r ihl ihr =>
      rw [keys_BN,List.nodup_append]
      refine ⟨List.Pairwise.map _ (fun a b h he => h (inj1 he)) ihr,
        List.Pairwise.map _ (fun a b h he => h (inj2 he)) ihl,?_⟩
      intro n hn m hm heq
      obtain ⟨a,ha,he⟩ := List.mem_map.mp hn
      obtain ⟨b,hb,hf⟩ := List.mem_map.mp hm
      omega
  | BS l v r ihl ihr =>
      rw [keys_BS,List.nodup_append,List.nodup_cons]
      refine ⟨List.Pairwise.map _ (fun a b h he => h (inj1 he)) ihr,
        ⟨?_,List.Pairwise.map _ (fun a b h he => h (inj2 he)) ihl⟩,?_⟩
      · intro hn
        obtain ⟨a,ha,he⟩ := List.mem_map.mp hn
        omega
      · intro n hn m hm heq
        obtain ⟨a,ha,he⟩ := List.mem_map.mp hn
        rcases List.mem_cons.mp hm with hm | hm
        · omega
        · obtain ⟨b,hb,hf⟩ := List.mem_map.mp hm
          omega

theorem alist_BN {α : Type} (l r : spt α) :
    sptree.toAList (BN l r) =
      (sptree.toAList r).map (fun p => (2 * p.1 + 1, p.2)) ++
      (sptree.toAList l).map (fun p => (2 * p.1 + 2, p.2)) := by
  simp only [sptree.toAList, sptree.foldi, sptree.lrnext, ↓reduceDIte, Nat.zero_add, Nat.mul_one]
  rw [foldi_append r]
  have h1 := foldi_affine r 0 [] 1 (Or.inl rfl)
  have h2 := foldi_affine l 0 [] 2 (Or.inr rfl)
  simp only [List.map_nil, Nat.mul_zero, Nat.zero_add] at h1 h2
  rw [h1,h2]

theorem alist_BS {α : Type} (l r : spt α) (v : α) :
    sptree.toAList (BS l v r) =
      (sptree.toAList r).map (fun p => (2 * p.1 + 1, p.2)) ++
      (0,v) :: (sptree.toAList l).map (fun p => (2 * p.1 + 2, p.2)) := by
  simp only [sptree.toAList, sptree.foldi, sptree.lrnext, ↓reduceDIte, Nat.zero_add, Nat.mul_one]
  rw [foldi_append r]
  have h1 := foldi_affine r 0 [] 1 (Or.inl rfl)
  have h2 := foldi_affine l 0 [] 2 (Or.inr rfl)
  simp only [List.map_nil, Nat.mul_zero, Nat.zero_add] at h1 h2
  rw [h1,h2]

theorem lookup_mem_alist {α : Type} (t : spt α) (k : Nat) (v : α)
    (h : sptree.lookup k t = some v) : (k,v) ∈ sptree.toAList t := by
  induction t generalizing k with
  | LN => simp [Aux.lookup_LN] at h
  | LS a =>
      by_cases hk : k = 0
      · subst k
        simp only [Aux.lookup_LS_zero,Option.some.injEq] at h
        subst a
        simp [sptree.toAList,sptree.foldi]
      · simp [sptree.lookup,hk] at h
  | BN l r il ir =>
      rcases Aux.key_cases k with rfl | ⟨j,rfl⟩ | ⟨j,rfl⟩
      · simp [Aux.lookup_BN_zero] at h
      · rw [alist_BN]
        exact List.mem_append_left _ (List.mem_map.mpr ⟨(j,v),ir j (by simpa only [Aux.lookup_BN_odd] using h),rfl⟩)
      · rw [alist_BN]
        exact List.mem_append_right _ (List.mem_map.mpr ⟨(j,v),il j (by simpa only [Aux.lookup_BN_even] using h),rfl⟩)
  | BS l a r il ir =>
      rcases Aux.key_cases k with rfl | ⟨j,rfl⟩ | ⟨j,rfl⟩
      · simp only [Aux.lookup_BS_zero,Option.some.injEq] at h
        subst a
        rw [alist_BS]
        exact List.mem_append_right _ (by simp)
      · rw [alist_BS]
        exact List.mem_append_left _ (List.mem_map.mpr ⟨(j,v),ir j (by simpa only [Aux.lookup_BS_odd] using h),rfl⟩)
      · rw [alist_BS]
        exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(j,v),il j (by simpa only [Aux.lookup_BS_even] using h),rfl⟩))

theorem mem_alist_lookup {α : Type} (t : spt α) (k : Nat) (v : α)
    (h : (k,v) ∈ sptree.toAList t) : sptree.lookup k t = some v := by
  induction t generalizing k with
  | LN => simp [sptree.toAList,sptree.foldi] at h
  | LS a =>
      simp only [sptree.toAList,sptree.foldi,List.mem_cons,List.not_mem_nil,or_false,
        Prod.mk.injEq] at h
      rcases h with ⟨rfl,rfl⟩
      exact Aux.lookup_LS_zero _
  | BN l r il ir =>
      rw [alist_BN,List.mem_append] at h
      rcases h with h | h
      · obtain ⟨⟨j,w⟩,hm,he⟩ := List.mem_map.mp h
        cases he
        simpa only [Aux.lookup_BN_odd] using ir j hm
      · obtain ⟨⟨j,w⟩,hm,he⟩ := List.mem_map.mp h
        cases he
        simpa only [Aux.lookup_BN_even] using il j hm
  | BS l a r il ir =>
      rw [alist_BS,List.mem_append,List.mem_cons] at h
      rcases h with h | h | h
      · obtain ⟨⟨j,w⟩,hm,he⟩ := List.mem_map.mp h
        cases he
        simpa only [Aux.lookup_BS_odd] using ir j hm
      · cases h
        exact Aux.lookup_BS_zero _ _ _
      · obtain ⟨⟨j,w⟩,hm,he⟩ := List.mem_map.mp h
        cases he
        simpa only [Aux.lookup_BS_even] using il j hm

theorem merge_mem {α : Type} (R : α → α → Prop) (xs ys : List α) (a : α) :
    a ∈ HOL.merge R xs ys ↔ a ∈ xs ∨ a ∈ ys := by
  match xs,ys with
  | [],[] => simp [HOL.merge]
  | x::xs,[] => simp [HOL.merge]
  | [],y::ys => simp [HOL.merge]
  | x::xs,y::ys =>
      rw [HOL.merge]
      split
      · rw [List.mem_cons,merge_mem R xs (y::ys) a]
        simp [or_assoc]
      · rw [List.mem_cons,merge_mem R (x::xs) ys a]
        simp [or_assoc,or_comm,or_left_comm]
termination_by xs.length + ys.length
decreasing_by all_goals simp_wf

theorem mergesortN_mem {α : Type} (R : α → α → Prop) (n : Nat) (xs : List α) (a : α) :
    a ∈ HOL.mergesortN R n xs ↔ a ∈ xs.take n := by
  induction n using Nat.strongRecOn generalizing xs with
  | ind n ih =>
      match n,xs with
      | 0,_ => simp [HOL.mergesortN]
      | 1,[] => simp [HOL.mergesortN]
      | 1,x::xs => simp [HOL.mergesortN]
      | 2,[] => simp [HOL.mergesortN]
      | 2,[x] => simp [HOL.mergesortN]
      | 2,x::y::xs => simp [HOL.mergesortN,HOL.sort2]; split <;> simp [or_comm]
      | 3,[] => simp [HOL.mergesortN]
      | 3,[x] => simp [HOL.mergesortN]
      | 3,[x,y] => simp [HOL.mergesortN,HOL.sort2]; split <;> simp [or_comm]
      | 3,x::y::z::xs =>
          simp only [HOL.mergesortN,HOL.sort3]
          split <;> split
          all_goals try split
          all_goals simp [or_comm,or_left_comm,or_assoc]
      | n+4,xs =>
          rw [HOL.mergesortN,merge_mem,ih _ (by simp [DIV2]; omega),ih _ (by simp [DIV2]; omega)]
          have he : (xs.take (DIV2 (n+4))) ++ ((xs.drop (DIV2 (n+4))).take (n+4-DIV2 (n+4))) = xs.take (n+4) := by
            rw [← List.take_add]
            congr 1
            simp [DIV2]
            omega
          rw [← List.mem_append,he]

end Aux.M12PartA
