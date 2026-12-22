import CakeML.Aux.M6PartD.Changes

noncomputable section
namespace Aux.M6PartD
open HOL balanced_map Classical
variable {α β : Type} {c : C α} {l r t : Tree α β}
set_option maxHeartbeats 4000000

theorem addMin (x : α) (a : β) (h : Fit t) :
    Fit (insertMin x a t) ∧ size (insertMin x a t) = size t + 1 ∧
    toAscList (insertMin x a t) = (x,a)::toAscList t := by
  induction t with
  | Tip => simp [insertMin,balanced_map.singleton,Fit,sizeEmpty,sizeNode,treeBin,treeTip]
  | Bin n k v l r il ir =>
    rw [Fit] at h
    obtain ⟨hn,hb,hl,hr⟩ := h
    simp only [delta] at hb
    obtain ⟨hi,hs,he⟩ := il hl
    obtain ⟨ht,hz,eq⟩ := rotateL k v _ _ hi hr (by omega) (by omega)
    rw [insertMin,treeBin,sizeNode,eq,he]
    exact ⟨ht,by omega,by simp⟩

theorem addMax (x : α) (a : β) (h : Fit t) :
    Fit (insertMax x a t) ∧ size (insertMax x a t) = size t + 1 ∧
    toAscList (insertMax x a t) = toAscList t ++ [(x,a)] := by
  induction t with
  | Tip => simp [insertMax,balanced_map.singleton,Fit,sizeEmpty,sizeNode,treeBin,treeTip]
  | Bin n k v l r il ir =>
    rw [Fit] at h
    obtain ⟨hn,hb,hl,hr⟩ := h
    simp only [delta] at hb
    obtain ⟨hi,hs,he⟩ := ir hr
    obtain ⟨ht,hz,eq⟩ := rotateR k v _ _ hl hi (by omega) (by omega)
    rw [insertMax,treeBin,sizeNode,eq,he]
    exact ⟨ht,by omega,by simp⟩

theorem linked (x : α) (a : β) (l r : Tree α β) (hl : Fit l) (hr : Fit r) :
    Fit (link x a l r) ∧ size (link x a l r) = 1 + size l + size r ∧
    toAscList (link x a l r) = toAscList l ++ (x,a)::toAscList r := by
  induction l,r using link.induct with
  | case1 r =>
    obtain ⟨h,s,e⟩ := addMin x a hr
    rw [link,sizeEmpty,treeTip,e] <;> try assumption
    exact ⟨h,by omega,rfl⟩
  | case2 l ne =>
    obtain ⟨h,z,e⟩ := addMax x a hl
    rw [link,sizeEmpty,treeTip,e]
    exact ⟨h,by omega,rfl⟩
    exact ne
  | case3 n y b s t m z d u w h ihl =>
    have pn := fitPos hl (by simp)
    have pm := fitPos hr (by simp)
    rw [sizeNode] at pn pm
    rw [link,if_pos h]
    obtain ⟨hu,hs,he⟩ := ihl hl hr.2.2.1
    obtain ⟨hm,hb,_,hw⟩ := hr
    simp only [delta,sizeNode] at h hs hb
    obtain ⟨ht,hz,eq⟩ := rotateL z d _ _ hu hw (by omega) (by omega)
    rw [eq,he,treeBin m,sizeNode,sizeNode]
    exact ⟨ht,by omega,by simp [List.append_assoc]⟩
  | case4 n y b s t m z d u w h h' ihr =>
      have pn := fitPos hl (by simp)
      have pm := fitPos hr (by simp)
      rw [sizeNode] at pn pm
      rw [link,if_neg h,if_pos h']
      obtain ⟨hu,hs,he⟩ := ihr hl.2.2.2 hr
      obtain ⟨hn,hb,hs',_⟩ := hl
      simp only [delta,sizeNode] at h' hs hb
      obtain ⟨ht,hz,eq⟩ := rotateR y b _ _ hs' hu (by omega) (by omega)
      rw [eq,he,treeBin n,sizeNode,sizeNode]
      exact ⟨ht,by omega,by simp [List.append_assoc]⟩
  | case5 n y b s t m z d u w h h' =>
      rw [link,if_neg h,if_neg h']
      simp only [delta] at h h'
      exact ⟨⟨rfl,Or.inr ⟨Nat.le_of_not_gt h',Nat.le_of_not_gt h⟩,hl,hr⟩,rfl,treeBin _ _ _ _ _⟩

theorem joined [Nonempty α] [Nonempty β] (l r : Tree α β) (hl : Fit l) (hr : Fit r) :
    Fit (link2 l r) ∧ size (link2 l r) = size l + size r ∧
    toAscList (link2 l r) = toAscList l ++ toAscList r := by
  induction l,r using link2.induct with
  | case1 r =>
    simp [link2,hr,sizeEmpty,treeTip]
  | case2 l ne =>
    rw [link2] <;> simp [hl,sizeEmpty,treeTip] <;> exact ne
  | case3 n y b s t m z d u w h ihl =>
    have pn := fitPos hl (by simp)
    have pm := fitPos hr (by simp)
    rw [sizeNode] at pn pm
    rw [link2,if_pos h]
    obtain ⟨hu,hs,he⟩ := ihl hl hr.2.2.1
    obtain ⟨hm,hb,_,hw⟩ := hr
    simp only [delta,sizeNode] at h hs hb
    obtain ⟨ht,hz,eq⟩ := rotateL z d _ _ hu hw (by omega) (by omega)
    rw [eq,he,treeBin m,sizeNode,sizeNode]
    exact ⟨ht,by omega,by simp [List.append_assoc]⟩
  | case4 n y b s t m z d u w h h' ihr =>
      have pn := fitPos hl (by simp)
      have pm := fitPos hr (by simp)
      rw [sizeNode] at pn pm
      rw [link2,if_neg h,if_pos h']
      obtain ⟨hu,hs,he⟩ := ihr hl.2.2.2 hr
      obtain ⟨hn,hb,hs',_⟩ := hl
      simp only [delta,sizeNode] at h' hs hb
      obtain ⟨ht,hz,eq⟩ := rotateR y b _ _ hs' hu (by omega) (by omega)
      rw [eq,he,treeBin n,sizeNode,sizeNode]
      exact ⟨ht,by omega,by simp [List.append_assoc]⟩
  | case5 n y b s t m z d u w h h' =>
      rw [link2,if_neg h,if_neg h']
      simp only [delta] at h h'
      exact glued hl hr (by simp only [sizeNode]; omega)

theorem filtered [Nonempty α] [Nonempty β] (p : α → β → Prop) (h : Fit t) :
    Fit (filterWithKey p t) ∧ toAscList (filterWithKey p t) =
      (toAscList t).filter (fun z => decide (p z.1 z.2)) := by
  induction t with
  | Tip => simp [filterWithKey,Fit,treeTip]
  | Bin n x a l r il ir =>
    obtain ⟨hl,el⟩ := il h.2.2.1
    obtain ⟨hr,er⟩ := ir h.2.2.2
    rw [filterWithKey,treeBin,List.filter_append,List.filter_cons,← el,← er]
    dsimp only
    split
    · rename_i hp
      obtain ⟨ht,_,he⟩ := linked x a _ _ hl hr
      exact ⟨ht,by simpa [hp] using he⟩
    · rename_i hp
      obtain ⟨ht,_,he⟩ := joined _ _ hl hr
      exact ⟨ht,by simpa [hp] using he⟩

end Aux.M6PartD
