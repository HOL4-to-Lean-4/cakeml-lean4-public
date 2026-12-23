import CakeML.Aux.M3PartA.Unification
import CakeML.Aux.MCUPartB.CvBasics
import CakeML.Prelude.CvInference

/-! Lookup and update of finite maps in their `cv` encoding. -/

noncomputable section
open Classical
namespace Aux.M8PartC
open HOL

theorem fuelMem {α : Type} [Nonempty α] : ∀ (n : Nat) (s : set α) (l : List α), l.Nodup → l.length = n →
    (∀ x, s x ↔ x ∈ l) → ∀ x, x ∈ Aux.SET_TO_LIST_fuel n s ↔ s x := by
  intro n
  induction n with
  | zero =>
    intro s l _ hl h x
    rw [List.length_eq_zero_iff.mp hl] at h
    simp [Aux.SET_TO_LIST_fuel, h]
  | succ n ih =>
    intro s l nd hl h x
    obtain ⟨y,hy⟩ : ∃ y, s y := by
      cases l with
      | nil => cases hl
      | cons y l => exact ⟨y, (h y).mpr (by simp)⟩
    have ne : s ≠ EMPTY := by rintro rfl; exact hy
    have hc : s (CHOICE s) := (CHOICE_pick s).property ne
    have rest := ih (REST s) (l.erase (CHOICE s)) (nd.erase _)
      (by rw [List.length_erase_of_mem ((h _).mp hc), hl]; rfl)
      (fun z => by
        rw [nd.mem_erase_iff, ← h z]
        exact and_comm)
    rw [Aux.SET_TO_LIST_fuel, if_neg ne, List.mem_cons, rest]
    constructor
    · rintro (rfl | hx)
      · exact hc
      · exact hx.1
    · intro hx
      by_cases e : x = CHOICE s
      · exact .inl e
      · exact .inr ⟨hx,e⟩

theorem alistLook {α : Type} [Nonempty α] (m : fmap Nat α) (k : Nat) :
    ALOOKUP (fmap_to_alist m) k = FLOOKUP m k := by
  have fin : FINITE (FDOM m) := by
    obtain ⟨l,hl⟩ := m.finite
    exact Aux.FINITE_of_list (l.filter fun x => (m.look x).isSome) _ fun x => by
      simp only [List.mem_filter, FDOM]
      exact ⟨fun h => ⟨hl x h,h⟩, fun h => h.2⟩
  have mem : k ∈ SET_TO_LIST (FDOM m) ↔ FDOM m k := by
    obtain ⟨l,nd,hl⟩ := Aux.FINITE_list fin
    rw [SET_TO_LIST, if_pos fin]
    exact fuelMem _ _ l nd (Aux.CARD_eq _ l nd hl).symm hl k
  have look : ∀ ks : List Nat, ALOOKUP (ks.map fun k => (k, FAPPLY m k)) k =
      if k ∈ ks then some (FAPPLY m k) else none := by
    intro ks
    induction ks with
    | nil => simp [ALOOKUP]
    | cons x ks ih =>
      simp only [List.map_cons, ALOOKUP, ih, List.mem_cons]
      by_cases h : x = k
      · subst h; simp
      · simp [h, Ne.symm h]
  rw [fmap_to_alist, look]
  cases e : m.look k with
  | none => rw [if_neg (by rw [mem]; simp [FDOM, e])]; exact e.symm
  | some v => rw [if_pos (by rw [mem]; simp [FDOM, e]), FAPPLY, e]; exact e.symm

theorem wfList {α : Type} (l : List (Nat × α)) : sptree.wf (sptree.fromAList l) := by
  induction l with
  | nil => exact trivial
  | cons p l ih => cases p; exact Aux.M3PartA.wf_insert _ _ _ ih

theorem fmapLookup {α : Type} [Nonempty α] (f : α → cv) (m : fmap Nat α) (k : Nat) :
    cv_lookup (.Num k) (from_fmap f m) = from_option f (FLOOKUP m k) := by
  rw [from_fmap, Aux.MCUPartB.cvLookup, Aux.lookup_fromAList, alistLook]

theorem fmapInsert {α : Type} [Nonempty α] (f : α → cv) (m : fmap Nat α) (k : Nat) (v : α) :
    from_fmap f (FUPDATE m (k,v)) = cv_insert (.Num k) (f v) (from_fmap f m) := by
  rw [from_fmap, from_fmap, Aux.MCUPartB.cvInsert]
  congr 1
  apply Aux.M3PartA.tree_eq_of_lookup (wfList _) (Aux.M3PartA.wf_insert _ _ _ (wfList _))
  intro j
  simp only [Aux.lookup_insert, Aux.lookup_fromAList, alistLook, FLOOKUP, FUPDATE]

end Aux.M8PartC
