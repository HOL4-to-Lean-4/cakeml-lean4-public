import CakeML.Aux.M12PartF.Conventions
import CakeML.Aux.PartA.Spt

open Classical
noncomputable section
namespace Aux.M12PartF
open HOL

theorem rel_refl {α : Type} (R : α → α → Prop) (hr : ∀ a, R a a)
    (xs : List α) : HOL.LIST_REL R xs xs := by
  induction xs with
  | nil => trivial
  | cons a xs ih => exact ⟨hr a, ih⟩

theorem rel_trans {α : Type} (R : α → α → Prop)
    (ht : ∀ a b c, R a b → R b c → R a c)
    (xs ys zs : List α) : HOL.LIST_REL R xs ys → HOL.LIST_REL R ys zs → HOL.LIST_REL R xs zs := by
  induction xs generalizing ys zs with
  | nil => cases ys <;> cases zs <;> simp [HOL.LIST_REL]
  | cons a xs ih =>
      cases ys with
      | nil => simp [HOL.LIST_REL]
      | cons b ys =>
          cases zs with
          | nil => simp [HOL.LIST_REL]
          | cons c zs =>
              intro h g
              exact ⟨ht a b c h.1 g.1, ih ys zs h.2 g.2⟩

theorem rel_alookup {κ α : Type} (P : α → Prop) (xs ys : List (κ × α))
    (k : κ) (v : α) :
    HOL.LIST_REL (fun a b => a.1 = b.1 ∧ (P a.2 → b.2 = a.2)) xs ys →
    HOL.ALOOKUP xs k = some v → P v → HOL.ALOOKUP ys k = some v := by
  induction xs generalizing ys with
  | nil => simp [HOL.ALOOKUP]
  | cons a xs ih =>
      cases ys with
      | nil => simp [HOL.LIST_REL]
      | cons b ys =>
          intro hr hv hp
          simp only [HOL.LIST_REL] at hr
          simp only [HOL.ALOOKUP, ← hr.1.1]
          by_cases hk : a.1 = k
          · simp only [HOL.ALOOKUP, hk, ↓reduceIte, Option.some.injEq] at hv
            simp [hk, hr.1.2 (hv ▸ hp), hv]
          · simp only [HOL.ALOOKUP, hk, ↓reduceIte] at hv
            simpa [hk] using ih ys hr.2 hv hp

theorem rel_alookup_none {κ α : Type} (P : α → Prop) (xs ys : List (κ × α))
    (k : κ) :
    HOL.LIST_REL (fun a b => a.1 = b.1 ∧ (P a.2 → b.2 = a.2)) xs ys →
    HOL.ALOOKUP xs k = none → HOL.ALOOKUP ys k = none := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [HOL.LIST_REL, HOL.ALOOKUP]
  | cons a xs ih =>
      cases ys with
      | nil => simp [HOL.LIST_REL]
      | cons b ys =>
          intro hr hv
          simp only [HOL.LIST_REL] at hr
          simp only [HOL.ALOOKUP, ← hr.1.1]
          by_cases hk : a.1 = k
          · simp [HOL.ALOOKUP, hk] at hv
          · simpa [hk] using ih ys hr.2 (by simpa [HOL.ALOOKUP, hk] using hv)

theorem lookup_filter {α : Type} (P : α → Prop) (t : spt α) (k : Nat) :
    sptree.lookup k (sptree.filter_v P t) =
      (sptree.lookup k t).filter (fun a => decide (P a)) := by
  induction t generalizing k <;> by_cases hk : k = 0 <;> by_cases he : HOL.EVEN k <;>
    simp_all [sptree.filter_v, sptree.lookup, Aux.lookup_mk_BN, Aux.lookup_mk_BS, Option.filter]
  all_goals repeat' first | (simp_all [sptree.lookup, Aux.lookup_mk_BN, Aux.lookup_mk_BS, Option.filter]) | split

theorem lookup_inter_eq {α : Type} (a b : spt α) (k : Nat) :
    sptree.lookup k (sptree.inter_eq a b) =
      (sptree.lookup k a).filter (fun x => decide (sptree.lookup k b = some x)) := by
  induction a generalizing b k <;> cases b <;> by_cases hk : k = 0 <;> by_cases he : HOL.EVEN k <;>
    simp_all [sptree.inter_eq, sptree.lookup, Aux.lookup_mk_BN, Aux.lookup_mk_BS, Option.filter]
  all_goals repeat' first | (simp_all [sptree.lookup, Aux.lookup_mk_BN, Aux.lookup_mk_BS, Option.filter]) | split
  all_goals grind only

theorem alookup_perm {κ α : Type} (xs ys : List (κ × α))
    (hp : xs.Perm ys) (hd : (xs.map Prod.fst).Nodup) :
    HOL.ALOOKUP xs = HOL.ALOOKUP ys := by
  induction hp with
  | nil => rfl
  | cons a hp ih =>
      have ht := ih (by simpa using hd.tail)
      funext k
      simp only [HOL.ALOOKUP, ht]
  | swap a b xs =>
      funext k
      have hab : a.1 ≠ b.1 := by
        have h := (List.nodup_cons.mp hd).1
        simp only [List.map_cons, List.mem_cons] at h
        exact fun he => h (Or.inl he.symm)
      simp only [HOL.ALOOKUP]
      by_cases ha : a.1 = k <;> by_cases hb : b.1 = k <;> simp_all
  | trans hp hq ihp ihq =>
      exact (ihp hd).trans (ihq ((hp.map Prod.fst).nodup_iff.mp hd))

theorem rel_length {α β : Type} (R : α → β → Prop) (xs : List α) (ys : List β)
    (hr : HOL.LIST_REL R xs ys) : xs.length = ys.length := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [HOL.LIST_REL]
  | cons a xs ih =>
      cases ys with
      | nil => cases hr
      | cons b ys => exact congrArg Nat.succ (ih ys hr.2)

theorem rel_drop {α β : Type} (R : α → β → Prop) (xs : List α) (ys : List β)
    (n : Nat) (hr : HOL.LIST_REL R xs ys) :
    HOL.LIST_REL R (xs.drop n) (ys.drop n) := by
  induction n generalizing xs ys with
  | zero => exact hr
  | succ n ih =>
      cases xs <;> cases ys <;> simp_all [HOL.LIST_REL, List.drop_succ_cons]

theorem rel_lastn {α β : Type} (R : α → β → Prop) (xs : List α) (ys : List β)
    (n : Nat) (hr : HOL.LIST_REL R xs ys) :
    HOL.LIST_REL R (HOL.LASTN n xs) (HOL.LASTN n ys) := by
  simp only [HOL.LASTN, List.take_reverse, List.reverse_reverse]
  rw [← rel_length R xs ys hr]
  exact rel_drop R xs ys _ hr

theorem rel_el {α β : Type} [Nonempty α] [Nonempty β]
    (R : α → β → Prop) (xs : List α) (ys : List β) (n : Nat)
    (hn : n < xs.length) (hr : HOL.LIST_REL R xs ys) :
    R (HOL.EL n xs) (HOL.EL n ys) := by
  induction n generalizing xs ys with
  | zero => cases xs <;> cases ys <;> simp_all [HOL.LIST_REL, HOL.EL, HOL.HD]
  | succ n ih =>
      cases xs <;> cases ys <;> simp_all [HOL.LIST_REL, HOL.EL, HOL.TL]

theorem rel_zip {κ α β : Type} (R : α → β → Prop)
    (xs : List (κ × α)) (ys : List β)
    (hr : HOL.LIST_REL R (xs.map Prod.snd) ys) :
    HOL.LIST_REL (fun a b => a.1 = b.1 ∧ R a.2 b.2)
      xs ((xs.map Prod.fst).zip ys) := by
  induction xs generalizing ys with
  | nil => trivial
  | cons a xs ih =>
      cases ys with
      | nil => cases hr
      | cons b ys => exact ⟨⟨rfl,hr.1⟩, ih ys hr.2⟩

theorem insert_lookup_self {α : Type} (t : HOL.spt α) (k : Nat) (v : α)
    (h : sptree.lookup k t = some v) : sptree.insert k v t = t := by
  induction t generalizing k <;> by_cases hk : k = 0 <;> by_cases he : HOL.EVEN k <;>
    simp_all [sptree.lookup, sptree.insert]

end Aux.M12PartF
