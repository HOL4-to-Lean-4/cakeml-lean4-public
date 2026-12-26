import CakeML.Compiler.Backend.WordCse
import CakeML.Basis.Pure.Mlmap

open Classical
noncomputable section
namespace Aux.M13PartE
open HOL word_cse
open balanced_map (Tree invariant to_fmap)

theorem cmpEq (x y : List Nat) : listCmp x y = .EQUAL ↔ x = y := by
  induction x generalizing y with
  | nil => cases y <;> simp [listCmp]
  | cons a xs ih =>
      cases y with
      | nil => simp [listCmp]
      | cons b ys =>
          by_cases h : a = b
          · subst b
            simpa [listCmp] using ih ys
          · by_cases hba : b < a <;> simp [listCmp, h, hba]

theorem cmpAnti (x y : List Nat) : listCmp x y = .GREATER ↔ listCmp y x = .LESS := by
  induction x generalizing y with
  | nil => cases y <;> simp [listCmp]
  | cons a xs ih =>
      cases y with
      | nil => simp [listCmp]
      | cons b ys =>
          by_cases h : a = b
          · subst b
            simpa [listCmp] using ih ys
          · have h' : ¬ b = a := Ne.symm h
            by_cases hab : b < a
            · have hba : ¬ a < b := by omega
              simp [listCmp, h, h', hab, hba]
            · have hba : a < b := by omega
              simp [listCmp, h, h', hab, hba]

theorem cmpLess (a b : Nat) (xs ys : List Nat) :
    listCmp (a :: xs) (b :: ys) = .LESS ↔ a < b ∨ (a = b ∧ listCmp xs ys = .LESS) := by
  by_cases h : a = b
  · subst b; simp [listCmp]
  · by_cases hba : b < a
    · simp [listCmp, h, hba]; omega
    · simp [listCmp, h, hba]; omega

theorem cmpTrans (x y z : List Nat) :
    listCmp x y = .LESS → listCmp y z = .LESS → listCmp x z = .LESS := by
  induction x generalizing y z with
  | nil => cases y <;> cases z <;> simp [listCmp]
  | cons a xs ih =>
    cases y with
    | nil => simp [listCmp]
    | cons b ys =>
      cases z with
      | nil => simp [listCmp]
      | cons c zs =>
        rw [cmpLess, cmpLess, cmpLess]
        rintro (h | ⟨h, h'⟩) (g | ⟨g, g'⟩)
        · left; omega
        · left; omega
        · left; omega
        · right; exact ⟨h.trans g, ih _ _ h' g'⟩

theorem cmpTot : HOL.TotOrd listCmp := ⟨cmpEq, cmpAnti, cmpTrans⟩

theorem treeInsert {α : Type} (k i : List Nat) (v : α) (m : Tree (List Nat) α)
    (h : invariant listCmp m) :
    invariant listCmp (balanced_map.insert listCmp i v m) ∧
      balanced_map.lookup listCmp k (balanced_map.insert listCmp i v m) =
        (if k = i then some v else balanced_map.lookup listCmp k m) := by
  obtain ⟨hi, _, _, hm⟩ := Aux.M6PartD.inserted cmpTot i v h
  refine ⟨hi, Aux.M6PartD.optExt fun z => ?_⟩
  rw [(Aux.M6PartD.treeLook _ cmpTot _ _ _ hi).1, hm]
  by_cases e : k = i
  · subst k
    simp [eq_comm]
  · simp [e, (Aux.M6PartD.treeLook _ cmpTot _ _ _ h).1]

theorem interAcc {α : Type} (m2 m1 acc : Tree (List Nat) α)
    (h1 : invariant listCmp m1) (ha : invariant listCmp acc) :
    invariant listCmp (bm_inter_eq_acc m2 m1 acc) ∧
      ∀ x, balanced_map.lookup listCmp x (bm_inter_eq_acc m2 m1 acc) =
        match balanced_map.lookup listCmp x m1 with
        | none => balanced_map.lookup listCmp x acc
        | some v => if balanced_map.lookup listCmp x m2 = some v then some v
            else balanced_map.lookup listCmp x acc := by
  induction m1 generalizing acc with
  | Tip => exact ⟨ha, fun _ => rfl⟩
  | Bin n k v l r hl hr =>
    rw [invariant] at h1
    obtain ⟨_, _, al, ar, il, ir⟩ := h1
    rw [bm_inter_eq_acc]
    generalize hacc : (if balanced_map.lookup listCmp k m2 = some v
      then balanced_map.insert listCmp k v acc else acc) = acc'
    have ha' : invariant listCmp acc' ∧ ∀ x, balanced_map.lookup listCmp x acc' =
        if x = k ∧ balanced_map.lookup listCmp k m2 = some v then some v
        else balanced_map.lookup listCmp x acc := by
      subst acc'
      by_cases e : balanced_map.lookup listCmp k m2 = some v
      · simp only [e, if_true, and_true]
        exact ⟨(treeInsert k k v acc ha).1, fun x => (treeInsert x k v acc ha).2⟩
      · simp only [e, if_false, and_false]
        exact ⟨ha, fun _ => trivial⟩
    obtain ⟨ir', er⟩ := hr acc' ir ha'.1
    obtain ⟨il', el⟩ := hl _ il ir'
    refine ⟨il', fun x => ?_⟩
    rw [el, er, ha'.2, balanced_map.lookup]
    have nl (hne : listCmp x k ≠ .LESS) : balanced_map.lookup listCmp x l = none := by
      cases e : balanced_map.lookup listCmp x l with
      | none => rfl
      | some w =>
        exact (hne ((cmpAnti _ _).mp
          (al _ ((Aux.M6PartD.treeLook _ cmpTot _ _ _ il).1.mp e)))).elim
    have nr (hne : listCmp x k ≠ .GREATER) : balanced_map.lookup listCmp x r = none := by
      cases e : balanced_map.lookup listCmp x r with
      | none => rfl
      | some w =>
        exact (hne ((cmpAnti _ _).mpr
          (ar _ ((Aux.M6PartD.treeLook _ cmpTot _ _ _ ir).1.mp e)))).elim
    have eq := cmpEq x k
    cases e : listCmp x k with
    | EQUAL =>
      have ex := eq.mp e
      subst x
      simp [nl (by simp [e]), nr (by simp [e])]
    | LESS =>
      have ne : x ≠ k := fun h => by simp [eq.mpr h] at e
      simp [nr (by simp [e]), ne]
    | GREATER =>
      have ne : x ≠ k := fun h => by simp [eq.mpr h] at e
      simp [nl (by simp [e]), ne]

theorem interEq {α : Type} (m1 m2 : Tree (List Nat) α) (h1 : invariant listCmp m1) :
    invariant listCmp (bm_inter_eq m1 m2) ∧ ∀ k v,
      (balanced_map.lookup listCmp k (bm_inter_eq m1 m2) = some v ↔
        balanced_map.lookup listCmp k m1 = some v ∧ balanced_map.lookup listCmp k m2 = some v) := by
  obtain ⟨hi, he⟩ := interAcc m2 m1 balanced_map.empty h1 trivial
  refine ⟨hi, fun k v => ?_⟩
  rw [bm_inter_eq, he]
  have hn : balanced_map.lookup listCmp k (balanced_map.empty : Tree (List Nat) α) = none := rfl
  rw [hn]
  cases e : balanced_map.lookup listCmp k m1 with
  | none => simp
  | some w =>
    by_cases g : balanced_map.lookup listCmp k m2 = some w
    · simp [g]
    · simp only [g, if_false, Option.some.injEq]
      constructor
      · intro h; cases h
      · rintro ⟨rfl, h⟩; exact (g h).elim

theorem fmapLook {α : Type} [Nonempty α] (m : Tree (List Nat) α) (h : invariant listCmp m) :
    (∀ x, FLOOKUP (to_fmap listCmp m) (INSERT x EMPTY) = balanced_map.lookup listCmp x m) ∧
    (∀ s, ¬ SING s → FLOOKUP (to_fmap listCmp m) s = none) := by
  rw [mlmap.to_fmap_thm m listCmp cmpTot]
  refine ⟨fun x => ?_, fun s hs => Aux.M6PartD.otherLook _ _ hs⟩
  refine (Aux.M6PartD.singLook _ x).trans (Aux.M6PartD.optExt fun z => ?_)
  exact (Aux.M6PartD.treeLook _ cmpTot x z _ h).2.trans
    (Aux.M6PartD.treeLook _ cmpTot x z _ h).1.symm

theorem interAccFmap {α : Type} (m2 m1 acc : Tree (List Nat) α)
    (h2 : invariant listCmp m2) (h1 : invariant listCmp m1) (ha : invariant listCmp acc) :
    ∀ ks, FLOOKUP (to_fmap listCmp (bm_inter_eq_acc m2 m1 acc)) ks =
      match FLOOKUP (to_fmap listCmp m1) ks with
      | none => FLOOKUP (to_fmap listCmp acc) ks
      | some v => if FLOOKUP (to_fmap listCmp m2) ks = some v then some v
                  else FLOOKUP (to_fmap listCmp acc) ks := by
  intro ks
  cases m1 with
  | Tip => rfl
  | Bin n k v l r =>
    haveI : Nonempty α := ⟨v⟩
    obtain ⟨hi, he⟩ := interAcc m2 _ acc h1 ha
    by_cases hs : SING ks
    · obtain ⟨x, rfl⟩ := hs
      rw [(fmapLook _ hi).1, (fmapLook _ h1).1, (fmapLook _ h2).1, (fmapLook _ ha).1, he]
    · rw [(fmapLook _ hi).2 _ hs, (fmapLook _ h1).2 _ hs, (fmapLook _ ha).2 _ hs]

end Aux.M13PartE
