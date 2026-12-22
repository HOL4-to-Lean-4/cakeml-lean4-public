import CakeML.Prelude.BalancedMap

noncomputable section
namespace Aux.M6PartD
open HOL balanced_map Classical
variable {α β : Type}
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

theorem sizeEmpty : size (Tip : Tree α β) = 0 := rfl
theorem sizeNode (n : Nat) (k : α) (v : β) (l r : Tree α β) : size (Bin n k v l r) = n := rfl

def Fit : Tree α β → Prop
  | .Tip => True
  | .Bin n _ _ l r =>
    n = 1 + size l + size r ∧ (size l + size r ≤ 1 ∨ (size l ≤ delta * size r ∧ size r ≤ delta * size l)) ∧
    Fit l ∧ Fit r

theorem fitPos {t : Tree α β} (h : Fit t) (ne : t ≠ Tip) : 0 < size t := by
  cases t with
  | Tip => contradiction
  | Bin => simp only [Fit,sizeNode] at *; omega

theorem ascZero {t : Tree α β} (h : Fit t) (hs : size t = 0) :
    toAscList t = [] := by
  have ht : t = Tip := by
    apply Classical.byContradiction
    intro hn
    have := fitPos h hn
    omega
  rw [ht]; rfl

theorem treeTip : toAscList (Tip : Tree α β) = [] := rfl

theorem treeFold (t : Tree α β) (z : List (α × β)) :
    balanced_map.foldrWithKey (fun k v l => (k,v)::l) z t = balanced_map.toAscList t ++ z := by
  induction t generalizing z with
  | Tip => rfl
  | Bin n k v l r hl hr =>
    unfold balanced_map.toAscList
    simp only [balanced_map.foldrWithKey,hl,hr,List.append_nil,List.append_assoc,List.cons_append]

theorem treeBin (n : Nat) (k : α) (v : β) (l r : Tree α β) :
    balanced_map.toAscList (Bin n k v l r) =
      balanced_map.toAscList l ++ (k,v)::balanced_map.toAscList r := by
  unfold balanced_map.toAscList
  rw [balanced_map.foldrWithKey,treeFold]
  rfl


theorem rotateL (x : α) (a : β) (l r : Tree α β) (hl : Fit l) (hr : Fit r)
    (h1 : size r ≤ 1 ∨ size r ≤ 3 * size l)
    (h2 : size l ≤ 3 ∨ 2 * size l ≤ 9 * size r + 5) :
    Fit (balanceL x a l r) ∧ size (balanceL x a l r) = 1 + size l + size r ∧
    toAscList (balanceL x a l r) = toAscList l ++ (x,a)::toAscList r := by
  cases l with
  | Tip =>
    simp only [balanceL,bin,Fit,sizeNode,sizeEmpty,treeBin,delta] at *
    repeat' first | assumption | trivial | apply And.intro | omega
  | Bin n y b s t =>
    rw [balanceL.eq_def]
    dsimp only
    simp only [sizeNode] at h1 h2
    rw [Fit] at hl
    obtain ⟨hn,hb,hs,ht⟩ := hl
    simp only [delta] at hb
    split
    · rename_i rot
      have growth : n > 3 * size r := by
        rcases rot with h|h
        · subst r; simp [sizeEmpty]; omega
        · exact h
      cases s <;> cases t
      all_goals
        try dsimp only at *
        try split
      all_goals
        try subst r
        try have pos := fitPos hr (by assumption)
        simp only [sizeNode,sizeEmpty,Fit,delta,ratio,balanced_map.singleton,treeBin,treeTip,List.append_assoc,
          List.cons_append,List.nil_append] at *
        try obtain ⟨_,_,hu,hv⟩ := ht
        try rw [ascZero hu (by omega),ascZero hv (by omega)]
        try simp only [List.nil_append]
        repeat' first | assumption | trivial | apply And.intro | omega
    · rename_i small
      have hne : r ≠ Tip := fun h => small (Or.inl h)
      have pos := fitPos hr hne
      have hn' : n ≤ 3 * size r := Nat.le_of_not_gt fun h => small (Or.inr h)
      simp only [bin,Fit,sizeNode,delta,treeBin]
      repeat' first | assumption | trivial | apply And.intro | omega

theorem rotateR (x : α) (a : β) (l r : Tree α β) (hl : Fit l) (hr : Fit r)
    (h1 : size l ≤ 1 ∨ size l ≤ 3 * size r)
    (h2 : size r ≤ 3 ∨ 2 * size r ≤ 9 * size l + 5) :
    Fit (balanceR x a l r) ∧ size (balanceR x a l r) = 1 + size l + size r ∧
    toAscList (balanceR x a l r) = toAscList l ++ (x,a)::toAscList r := by
  cases r with
  | Tip =>
    simp only [balanceR,bin,Fit,sizeNode,sizeEmpty,treeBin,delta] at *
    repeat' first | assumption | trivial | apply And.intro | omega
  | Bin n y b t s =>
    rw [balanceR.eq_def]
    dsimp only
    simp only [sizeNode] at h1 h2
    rw [Fit] at hr
    obtain ⟨hn,hb,ht,hs⟩ := hr
    simp only [delta] at hb
    split
    · rename_i rot
      have growth : n > 3 * size l := by
        rcases rot with h|h
        · subst l; simp [sizeEmpty]; omega
        · exact h
      cases s <;> cases t
      all_goals
        try dsimp only at *
        try split
      all_goals
        try subst l
        try have pos := fitPos hl (by assumption)
        simp only [sizeNode,sizeEmpty,Fit,delta,ratio,balanced_map.singleton,treeBin,treeTip,List.append_assoc,
          List.cons_append,List.nil_append] at *
        try obtain ⟨_,_,hu,hv⟩ := ht
        try rw [ascZero hu (by omega),ascZero hv (by omega)]
        try simp only [List.nil_append]
        repeat' first | assumption | trivial | apply And.intro | omega
    · rename_i small
      have hne : l ≠ Tip := fun h => small (Or.inl h)
      have pos := fitPos hl hne
      have hn' : n ≤ 3 * size l := Nat.le_of_not_gt fun h => small (Or.inr h)
      simp only [bin,Fit,sizeNode,delta,treeBin]
      repeat' first | assumption | trivial | apply And.intro | omega

end Aux.M6PartD
