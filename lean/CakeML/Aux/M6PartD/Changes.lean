import CakeML.Aux.M6PartD.Trees

noncomputable section
namespace Aux.M6PartD
open HOL balanced_map Classical
variable {α β : Type} {c : C α} {l r t : Tree α β}
set_option maxHeartbeats 4000000

abbrev Ordered (c : C α) (xs : List (α × β)) :=
  xs.Pairwise (fun x y => c x.1 y.1 = LESS)

theorem orderedNode {ls rs : List (α × β)} {x : α} {a : β} (hc : TotOrd c)
    (hl : Ordered c ls) (hr : Ordered c rs)
    (al : ∀ z ∈ ls, c x z.1 = GREATER) (ar : ∀ z ∈ rs, c x z.1 = LESS) :
    Ordered c (ls ++ (x,a)::rs) := by
  rw [Ordered,List.pairwise_append,List.pairwise_cons]
  refine ⟨hl,⟨ar,hr⟩,?_⟩
  intro u hu v hv
  have h := (hc.2.1 _ _).mp (al u hu)
  rcases List.mem_cons.mp hv with he|hm
  · subst v; exact h
  · exact hc.2.2 _ _ _ h (ar v hm)

theorem invParts (hc : TotOrd c) (h : invariant c t) : Fit t ∧ Ordered c (toAscList t) := by
  induction t with
  | Tip => exact ⟨trivial,.nil⟩
  | Bin n x a l r il ir =>
    rw [invariant] at h
    obtain ⟨hn,hb,al,ar,hl,hr⟩ := h
    rw [treeBin]
    exact ⟨⟨hn,hb,(il hl).1,(ir hr).1⟩,orderedNode hc (il hl).2 (ir hr).2 al ar⟩

theorem restore (hc : TotOrd c) (h : Fit t) (ho : Ordered c (toAscList t)) :
    invariant c t := by
  induction t with
  | Tip => trivial
  | Bin n x a l r il ir =>
    rw [treeBin,Ordered,List.pairwise_append,List.pairwise_cons] at ho
    obtain ⟨hl,⟨ar,hr⟩,all⟩ := ho
    rw [Fit] at h
    exact ⟨h.1,h.2.1,fun z hz => (hc.2.1 _ _).mpr (all z hz (x,a) (by simp)),
      ar,il h.2.2.1 hl,ir h.2.2.2 hr⟩

theorem nodeOK (hc : TotOrd c) {x : α} {a : β} (hl : invariant c l) (hr : invariant c r)
    (al : every (fun k _ => c x k = GREATER) l) (ar : every (fun k _ => c x k = LESS) r)
    (ht : Fit t) (he : toAscList t = toAscList l ++ (x,a)::toAscList r) : invariant c t := by
  apply restore hc ht
  rw [he]
  exact orderedNode hc (invParts hc hl).2 (invParts hc hr).2 al ar

theorem leftNe (hc : TotOrd c) {x y : α} (h : c x y = LESS) : x ≠ y := by
  intro e
  rw [(hc.1 x y).mpr e] at h
  contradiction

theorem rightNe (hc : TotOrd c) {x y : α} (h : c x y = GREATER) : x ≠ y :=
  Ne.symm (leftNe hc ((hc.2.1 _ _).mp h))

theorem inserted (hc : TotOrd c) (k : α) (v : β) (h : invariant c t) :
    invariant c (balanced_map.insert c k v t) ∧
    size t ≤ size (balanced_map.insert c k v t) ∧ size (balanced_map.insert c k v t) ≤ size t + 1 ∧
    ∀ z, z ∈ toAscList (balanced_map.insert c k v t) ↔
      z = (k,v) ∨ z.1 ≠ k ∧ z ∈ toAscList t := by
  induction t with
  | Tip =>
    simp [balanced_map.insert,balanced_map.singleton,invariant,every,treeBin,treeTip,sizeEmpty,sizeNode]
  | Bin n x a l r il ir =>
    rw [invariant] at h
    obtain ⟨hn,hb,al,ar,hl,hr⟩ := h
    simp only [delta] at hb
    rw [balanced_map.insert,sizeNode,treeBin]
    cases he : c k x with
    | EQUAL =>
      obtain rfl := (hc.1 k x).mp he
      refine ⟨⟨hn,hb,al,ar,hl,hr⟩,Nat.le_refl _,Nat.le_succ _,?_⟩
      intro z
      have h1 (hz : z ∈ toAscList l) := rightNe hc (al z hz)
      have h2 (hz : z ∈ toAscList r) := leftNe hc (ar z hz)
      rw [treeBin]
      simp only [List.mem_append,List.mem_cons]
      grind
    | LESS =>
      dsimp only
      obtain ⟨hi,lo,up,mem⟩ := il hl
      obtain ⟨ht,hs,eq⟩ := rotateL x a _ _ (invParts hc hi).1 (invParts hc hr).1
        (by omega) (by omega)
      refine ⟨nodeOK hc hi hr ?_ ar ht eq,by omega,by omega,?_⟩
      · intro z hz
        rcases (mem z).mp hz with rfl|⟨_,hz⟩
        · exact (hc.2.1 _ _).mpr he
        · exact al z hz
      intro z
      have ne := leftNe hc he
      have other (hz : z ∈ toAscList r) : z.1 ≠ k := by
        intro h
        have hu := ar z hz
        rw [h,(hc.2.1 _ _).mpr he] at hu
        contradiction
      rw [eq]
      simp only [List.mem_append,List.mem_cons,mem]
      grind
    | GREATER =>
      dsimp only
      obtain ⟨hi,lo,up,mem⟩ := ir hr
      obtain ⟨ht,hs,eq⟩ := rotateR x a _ _ (invParts hc hl).1 (invParts hc hi).1
        (by omega) (by omega)
      refine ⟨nodeOK hc hl hi al ?_ ht eq,by omega,by omega,?_⟩
      · intro z hz
        rcases (mem z).mp hz with rfl|⟨_,hz⟩
        · exact (hc.2.1 _ _).mp he
        · exact ar z hz
      intro z
      have ne := rightNe hc he
      have other (hz : z ∈ toAscList l) : z.1 ≠ k := by
        intro h
        have hu := al z hz
        rw [h,(hc.2.1 _ _).mp he] at hu
        contradiction
      rw [eq]
      simp only [List.mem_append,List.mem_cons,mem]
      grind

variable [Nonempty α] [Nonempty β]

theorem extractMin (h : Fit t) (hne : t ≠ Tip) :
    Fit (deleteFindMin t).2 ∧ size (deleteFindMin t).2 + 1 = size t ∧
    toAscList t = (deleteFindMin t).1 :: toAscList (deleteFindMin t).2 := by
  induction t with
  | Tip => contradiction
  | Bin n x a l r il ir =>
    rw [Fit] at h
    obtain ⟨hn,hb,hl,hr⟩ := h
    simp only [delta] at hb
    rw [deleteFindMin,treeBin,sizeNode]
    split
    · subst l
      simp only [treeTip,sizeEmpty] at *
      exact ⟨hr,by omega,rfl⟩
    · rename_i ne
      obtain ⟨hi,hs,eq⟩ := il hl ne
      obtain ⟨ht,hz,he⟩ := rotateR x a _ _ hi hr (by omega) (by omega)
      dsimp only
      refine ⟨ht,by omega,?_⟩
      rw [eq,he]
      simp

theorem extractMax (h : Fit t) (hne : t ≠ Tip) :
    Fit (deleteFindMax t).2 ∧ size (deleteFindMax t).2 + 1 = size t ∧
    toAscList t = toAscList (deleteFindMax t).2 ++ [(deleteFindMax t).1] := by
  induction t with
  | Tip => contradiction
  | Bin n x a l r il ir =>
    rw [Fit] at h
    obtain ⟨hn,hb,hl,hr⟩ := h
    simp only [delta] at hb
    rw [deleteFindMax,treeBin,sizeNode]
    split
    · subst r
      simp only [treeTip,sizeEmpty] at *
      exact ⟨hl,by omega,trivial⟩
    · rename_i ne
      obtain ⟨hi,hs,eq⟩ := ir hr ne
      obtain ⟨ht,hz,he⟩ := rotateL x a _ _ hl hi (by omega) (by omega)
      dsimp only
      refine ⟨ht,by omega,?_⟩
      rw [eq,he]
      simp [List.append_assoc]

theorem glued (hl : Fit l) (hr : Fit r) (hb : size l + size r ≤ 1 ∨
    size l ≤ 3 * size r ∧ size r ≤ 3 * size l) :
    Fit (glue l r) ∧ size (glue l r) = size l + size r ∧
    toAscList (glue l r) = toAscList l ++ toAscList r := by
  unfold glue
  split
  · subst l; simp [sizeEmpty,treeTip,hr]
  rename_i nl
  split
  · subst r; simp [sizeEmpty,treeTip,hl]
  rename_i nr
  have pl := fitPos hl nl
  have pr := fitPos hr nr
  split
  · obtain ⟨hi,hs,he⟩ := extractMax hl nl
    obtain ⟨ht,hz,eq⟩ := rotateR (deleteFindMax l).1.1 (deleteFindMax l).1.2 _ _ hi hr
      (by omega) (by omega)
    dsimp only
    refine ⟨ht,by omega,?_⟩
    rw [eq,he,List.append_assoc]; rfl
  · obtain ⟨hi,hs,he⟩ := extractMin hr nr
    obtain ⟨ht,hz,eq⟩ := rotateL (deleteFindMin r).1.1 (deleteFindMin r).1.2 _ _ hl hi
      (by omega) (by omega)
    dsimp only
    refine ⟨ht,by omega,?_⟩
    rw [eq,he]

theorem deleted (hc : TotOrd c) (k : α) (h : invariant c t) :
    Fit (balanced_map.delete c k t) ∧
    size (balanced_map.delete c k t) ≤ size t ∧ size t ≤ size (balanced_map.delete c k t) + 1 ∧
    toAscList (balanced_map.delete c k t) = (toAscList t).filter (fun z => decide (z.1 ≠ k)) := by
  induction t with
  | Tip => simp [balanced_map.delete,Fit,treeTip]
  | Bin n x a l r il ir =>
    rw [invariant] at h
    obtain ⟨hn,hb,al,ar,hl,hr⟩ := h
    simp only [delta] at hb
    rw [balanced_map.delete,sizeNode,treeBin,List.filter_append,List.filter_cons]
    cases he : c k x with
    | EQUAL =>
      obtain rfl := (hc.1 k x).mp he
      obtain ⟨ht,hz,eq⟩ := glued (invParts hc hl).1 (invParts hc hr).1 hb
      dsimp only
      refine ⟨ht,by omega,by omega,?_⟩
      have a1 : (toAscList l).filter (fun z => decide (z.1 ≠ k)) = toAscList l :=
        List.filter_eq_self.mpr fun z hz => decide_eq_true (Ne.symm (rightNe hc (al z hz)))
      have a2 : (toAscList r).filter (fun z => decide (z.1 ≠ k)) = toAscList r :=
        List.filter_eq_self.mpr fun z hz => decide_eq_true (Ne.symm (leftNe hc (ar z hz)))
      rw [eq,a1,a2]; simp
    | LESS =>
      dsimp only
      obtain ⟨hi,lo,up,mem⟩ := il hl
      obtain ⟨ht,hs,eq⟩ := rotateR x a _ _ hi (invParts hc hr).1
        (by omega) (by omega)
      refine ⟨ht,by omega,by omega,?_⟩
      have ne := Ne.symm (leftNe hc he)
      have other : (toAscList r).filter (fun z => decide (z.1 ≠ k)) = toAscList r := by
        apply List.filter_eq_self.mpr
        intro z hz
        apply decide_eq_true
        intro h
        have hu := ar z hz
        rw [h,(hc.2.1 _ _).mpr he] at hu
        contradiction
      rw [eq,other,mem]; simp [ne]
    | GREATER =>
      dsimp only
      obtain ⟨hi,lo,up,mem⟩ := ir hr
      obtain ⟨ht,hs,eq⟩ := rotateL x a _ _ (invParts hc hl).1 hi
        (by omega) (by omega)
      refine ⟨ht,by omega,by omega,?_⟩
      have ne := Ne.symm (rightNe hc he)
      have other : (toAscList l).filter (fun z => decide (z.1 ≠ k)) = toAscList l := by
        apply List.filter_eq_self.mpr
        intro z hz
        apply decide_eq_true
        intro h
        have hu := al z hz
        rw [h,(hc.2.1 _ _).mp he] at hu
        contradiction
      rw [eq,other,mem]; simp [ne]

theorem removed (hc : TotOrd c) (k : α) (h : invariant c t) :
    invariant c (balanced_map.delete c k t) ∧
    ∀ z, z ∈ toAscList (balanced_map.delete c k t) ↔ z ∈ toAscList t ∧ z.1 ≠ k := by
  obtain ⟨ht,_,_,eq⟩ := deleted hc k h
  refine ⟨restore hc ht ?_,?_⟩
  · rw [eq]
    exact (invParts hc h).2.sublist (List.filter_sublist)
  · simp [eq]

end Aux.M6PartD
