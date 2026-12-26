import CakeML.Aux.M11PartE.Basic

open Classical HOL
noncomputable section
namespace Aux.M11PartE

theorem card_delete_lt {α β : Type} (f : fmap α β) (p : α) (v : β)
    (hp : FLOOKUP f p = some v) : FCARD (fdomsub f p) < FCARD f := by
  obtain ⟨support, hs⟩ := f.finite
  have hf : FINITE (FDOM f) := Aux.FINITE_of_list
    (support.filter (fun x => (f.look x).isSome)) _ (by
      intro x
      simp only [List.mem_filter]
      exact ⟨fun h => ⟨hs x h, h⟩, fun h => h.2⟩)
  obtain ⟨l, hn, hl⟩ := Aux.FINITE_list hf
  have hm : p ∈ l := (hl p).mp (lookup_dom f p v hp)
  have hnot : ∀ l : List α, l.Nodup → ¬p ∈ l.erase p := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      intro hn
      obtain ⟨ha, ht⟩ := List.nodup_cons.mp hn
      by_cases he : a = p
      · subst a
        simpa using ha
      · simpa [List.erase_cons, he, Ne.symm he] using ih ht
  have he : ∀ x, FDOM (fdomsub f p) x ↔ x ∈ l.erase p := by
    intro x
    by_cases hx : x = p
    · subst x
      simp [FDOM, fdomsub, DRESTRICT, COMPL, INSERT, EMPTY, hnot l hn]
    · rw [List.mem_erase_of_ne hx]
      simpa [FDOM, fdomsub, DRESTRICT, COMPL, INSERT, EMPTY, hx] using hl x
  rw [FCARD, Aux.CARD_eq _ (l.erase p) (hn.erase p) he,
    FCARD, Aux.CARD_eq _ l hn hl, List.length_erase_of_mem hm]
  have := List.length_pos_of_mem hm
  omega

end Aux.M11PartE
