import CakeML.Misc.Misc

open Classical HOL
noncomputable section

namespace Aux.M12PartI

theorem foldi_as_foldr {α β : Type} (f : Nat → α → β → β) (s : spt α)
    (i : Nat) (acc : β) :
    sptree.foldi f i acc s =
      (sptree.foldi (fun k v xs => (k, v) :: xs) i [] s).foldr
        (fun p b => f p.1 p.2 b) acc := by
  have hf : ∀ (s : spt α) i (xs : List (Nat × α)) (acc : β),
      (sptree.foldi (fun k v xs => (k, v) :: xs) i xs s).foldr
        (fun p b => f p.1 p.2 b) acc =
      sptree.foldi f i (xs.foldr (fun p b => f p.1 p.2 b) acc) s := by
    intro s
    induction s with
    | LN => intros; rfl
    | LS a => intros; rfl
    | BN t1 t2 ih1 ih2 => intros; simp only [sptree.foldi]; rw [ih2, ih1]
    | BS t1 a t2 ih1 ih2 =>
      intros
      simp only [sptree.foldi]
      rw [ih2]
      simp only [List.foldr_cons]
      rw [ih1]
  exact (hf s i [] acc).symm

theorem foldi_eq_foldl_keys {α β : Type} (f : β → Nat → β) (s : spt α) (acc : β) :
    sptree.foldi (fun k _ b => f b k) 0 acc s =
      FOLDL f acc (REVERSE (MAP Prod.fst (sptree.toAList s))) := by
  rw [foldi_as_foldr]
  simp [FOLDL, MAP, REVERSE, sptree.toAList, List.foldl_reverse, List.foldr_map]

theorem domain_foldi_insert {α : Type} (s : spt α) (f : Nat → Nat) :
    sptree.domain (sptree.foldi (fun r _ acc => sptree.insert (f r) () acc) 0 .LN s) =
      IMAGE f (sptree.domain s) := by
  rw [foldi_eq_foldl_keys]
  have hf := misc.domain_nat_set_from_list
    (MAP f (REVERSE (MAP Prod.fst (sptree.toAList s)))) .LN
  simp only [FOLDL, MAP, List.foldl_map] at hf
  rw [hf]
  funext c
  apply propext
  change (False ∨ _) ↔ ∃ r, c = f r ∧ sptree.domain s r
  simp only [false_or, LIST_TO_SET, List.mem_map, REVERSE, List.mem_reverse]
  constructor
  · rintro ⟨r, hr, he⟩
    exact ⟨r, he.symm, (misc.toAList_domain s r).mp (List.mem_map.mpr hr)⟩
  · rintro ⟨r, he, hr⟩
    exact ⟨r, List.mem_map.mp ((misc.toAList_domain s r).mpr hr), he.symm⟩

end Aux.M12PartI
