import CakeML.Compiler.Backend.Semantics.BvlSem
import CakeML.Prelude.RichListSublist
import CakeML.Aux.PartA.Spt

open Classical
noncomputable section
namespace Aux.M11PartB

theorem every_iff {α : Type} (P : α → Prop) (xs : List α) :
    HOL.EVERY P xs ↔ ∀ x ∈ xs, P x := by
  induction xs with
  | nil => simp [HOL.EVERY]
  | cons x xs ih => simp [HOL.EVERY, ih]

theorem fdom_update_same {α β : Type} (r : HOL.fmap α β) (p : α) (v : β)
    (h : HOL.FDOM r p) : HOL.FDOM (HOL.FUPDATE r (p,v)) = HOL.FDOM r := by
  funext k
  apply propext
  by_cases hk : k = p
  · subst k
    simp [HOL.FDOM, HOL.FUPDATE] at *
    exact h
  · simp [HOL.FDOM, HOL.FUPDATE, hk]

theorem fdom_update_subset {α β : Type} (r : HOL.fmap α β) (p : α) (v : β) :
    HOL.SUBSET (HOL.FDOM r) (HOL.FDOM (HOL.FUPDATE r (p,v))) := by
  intro k hk
  simp only [HOL.FDOM, HOL.FUPDATE]
  split <;> first | rfl | exact hk

theorem flookup_update {α β : Type} (r : HOL.fmap α β) (p : α) (v : β) (k : α) :
    HOL.FLOOKUP (HOL.FUPDATE r (p,v)) k = if k = p then some v else HOL.FLOOKUP r k := by
  rfl

theorem inj_update {α β : Type} (r : HOL.fmap Nat α) (s : HOL.fmap Nat β)
    (b : Nat → Nat) (p q : Nat) (x : α) (y : β)
    (hi : HOL.INJ b (HOL.FDOM r) (HOL.FDOM s))
    (hp : ¬ HOL.FDOM r p) (hq : ¬ HOL.FDOM s q) :
    HOL.INJ (HOL.UPDATE p q b) (HOL.FDOM (HOL.FUPDATE r (p,x)))
      (HOL.FDOM (HOL.FUPDATE s (q,y))) := by
  have old (k) (hk : k ≠ p) (h : HOL.FDOM (HOL.FUPDATE r (p,x)) k) : HOL.FDOM r k := by
    simpa [HOL.FDOM,HOL.FUPDATE,hk] using h
  constructor
  · intro k hk
    by_cases he : k = p
    · subst k
      simp [HOL.UPDATE,HOL.FDOM,HOL.FUPDATE]
    · simp only [HOL.UPDATE,if_neg (Ne.symm he)]
      exact fdom_update_subset s q y _ (hi.1 k (old k he hk))
  · intro k l hk hl he
    by_cases hkp : k = p <;> by_cases hlp : l = p
    · exact hkp.trans hlp.symm
    · subst k
      have hm := hi.1 l (old l hlp hl)
      simp only [HOL.UPDATE,ite_true,eq_self,if_neg (Ne.symm hlp)] at he
      exact False.elim (hq (he.symm ▸ hm))
    · subst l
      have hm := hi.1 k (old k hkp hk)
      simp only [HOL.UPDATE,ite_true,eq_self,if_neg (Ne.symm hkp)] at he
      exact False.elim (hq (he ▸ hm))
    · apply hi.2 k l (old k hkp hk) (old l hlp hl)
      simpa only [HOL.UPDATE,if_neg (Ne.symm hkp),if_neg (Ne.symm hlp)] using he

theorem prefix_mem {α : Type} (xs ys : List α) (h : HOL.isPREFIX xs ys) :
    ∀ x ∈ xs, x ∈ ys := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    cases ys with
    | nil => contradiction
    | cons b ys =>
      rcases h with ⟨rfl,h⟩
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · simp
      · exact List.mem_cons_of_mem _ (ih ys h x hx)

theorem sublist_mem {α : Type} (xs ys : List α) (h : HOL.IS_SUBLIST xs ys) :
    ∀ x ∈ ys, x ∈ xs := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [HOL.IS_SUBLIST]
  | cons a xs ih =>
    cases ys with
    | nil => simp
    | cons b ys =>
      rcases h with ⟨rfl,h⟩ | h
      · intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · simp
        · exact List.mem_cons_of_mem _ (prefix_mem ys xs h x hx)
      · exact fun x hx => List.mem_cons_of_mem _ (ih _ h x hx)

theorem lookup_fromAList_mem {α : Type} (xs : List (Nat × α)) (n : Nat) (v : α)
    (hd : HOL.ALL_DISTINCT (xs.map Prod.fst)) (hm : (n,v) ∈ xs) :
    sptree.lookup n (sptree.fromAList xs) = some v := by
  rw [_root_.Aux.lookup_fromAList]
  induction xs with
  | nil => contradiction
  | cons p xs ih =>
    rcases p with ⟨k,a⟩
    rcases hd with ⟨hn,hd⟩
    rcases List.mem_cons.1 hm with he | htail
    · cases he
      simp [HOL.ALOOKUP]
    · by_cases hk : k = n
      · subst k
        exact False.elim (hn (List.mem_map.2 ⟨(n,v),htail,rfl⟩))
      · simp only [HOL.ALOOKUP, if_neg hk]
        exact ih hd htail

theorem lookup_subspt {α : Type} (s t : HOL.spt α) (h : sptree.subspt s t) :
    ∀ n x, sptree.lookup n s = some x → sptree.lookup n t = some x := by
  induction s generalizing t with
  | LN => simp [sptree.lookup]
  | LS a =>
    intro n x he
    simp only [sptree.lookup] at he
    split at he <;> simp_all
    cases t <;> simp_all [sptree.subspt, sptree.spt_center, sptree.lookup]
  | BN s1 s2 ih1 ih2 =>
    intro n x he
    simp only [sptree.lookup] at he
    split at he
    · contradiction
    · rcases h with ⟨h1,h2⟩
      by_cases hp : HOL.EVEN n
      · simp only [hp, if_true] at he
        have hx := ih1 _ h1 _ _ he
        cases t <;> simp only [sptree.spt_left, sptree.lookup, reduceCtorEq] at hx <;>
          simp_all [sptree.lookup]
      · simp only [hp, if_false] at he
        have hx := ih2 _ h2 _ _ he
        cases t <;> simp only [sptree.spt_right, sptree.lookup, reduceCtorEq] at hx <;>
          simp_all [sptree.lookup]
  | BS s1 a s2 ih1 ih2 =>
    intro n x he
    rcases h with ⟨hc,h1,h2⟩
    simp only [sptree.lookup] at he
    split at he
    · cases t <;> simp_all [sptree.spt_center, sptree.lookup]
    · by_cases hp : HOL.EVEN n
      · simp only [hp, if_true] at he
        have hx := ih1 _ h1 _ _ he
        cases t <;> simp only [sptree.spt_left, sptree.lookup, reduceCtorEq] at hx <;>
          simp_all [sptree.lookup, sptree.spt_center]
      · simp only [hp, if_false] at he
        have hx := ih2 _ h2 _ _ he
        cases t <;> simp only [sptree.spt_right, sptree.lookup, reduceCtorEq] at hx <;>
          simp_all [sptree.lookup, sptree.spt_center]

end Aux.M11PartB
