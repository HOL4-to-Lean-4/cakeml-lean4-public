import CakeML.Compiler.Backend.SourceLiftConsts
import CakeML.Compiler.Backend.FlatPattern
noncomputable section
open Classical HOL
namespace Aux.M16PartE

theorem pattern_budget {α : Type} (xs : List (flatLang.pat × α)) :
    SUM (MAP (flatLang.pat_size ∘ Prod.fst) xs) + LENGTH xs =
      flatLang.Aux.pats_size (MAP Prod.fst xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [MAP, List.map_cons, SUM, LENGTH, List.length_cons,
      flatLang.Aux.pats_size, Function.comp_apply] at *
    omega

theorem finite_list_set {α : Type} (xs : List α) : FINITE (LIST_TO_SET xs) := by
  induction xs with
  | nil =>
    have h : LIST_TO_SET ([] : List α) = EMPTY := by funext x; simp [LIST_TO_SET, EMPTY]
    rw [h]; exact FINITE.empty
  | cons x xs ih =>
    have h : LIST_TO_SET (x :: xs) = INSERT x (LIST_TO_SET xs) := by
      funext y; simp [LIST_TO_SET, INSERT]
    rw [h]
    exact FINITE.insert x _ ih

theorem finite_subset_list {α : Type} (s : set α) (xs : List α)
    (h : ∀ x, s x → x ∈ xs) : FINITE s := by
  have he : s = LIST_TO_SET (xs.filter (fun x => s x)) := by
    funext x; simp only [LIST_TO_SET, List.mem_filter, decide_eq_true_eq]
    exact propext ⟨fun hx => ⟨h x hx, hx⟩, And.right⟩
  rw [he]
  exact finite_list_set _

theorem finite_witness {α : Type} {s : set α} (h : FINITE s) :
    ∃ xs : List α, ALL_DISTINCT xs ∧ (∀ x, s x ↔ x ∈ xs) := by
  induction h with
  | empty => exact ⟨[], by simp [ALL_DISTINCT], by simp [EMPTY]⟩
  | insert x s hs ih =>
    obtain ⟨xs, hd, he⟩ := ih
    by_cases hx : x ∈ xs
    · refine ⟨xs, hd, ?_⟩
      intro y; simp only [INSERT, he]
      exact ⟨fun h => h.elim (fun h => h ▸ hx) id, Or.inr⟩
    · refine ⟨x :: xs, ?_, ?_⟩
      · simp_all [ALL_DISTINCT]
      · intro y; simp [INSERT, he]

theorem fmap_card_zero {α β : Type} (f : fmap α β) :
    FCARD f = 0 ↔ f = FEMPTY := by
  have hf : FINITE (FDOM f) := by
    obtain ⟨xs, hx⟩ := f.finite
    exact finite_subset_list _ xs hx
  obtain ⟨xs, hd, he⟩ := finite_witness hf
  have hw : ∃ n, ∃ l : List α, ALL_DISTINCT l ∧ (∀ x, FDOM f x ↔ x ∈ l) ∧ l.length = n :=
    ⟨xs.length, xs, hd, he, rfl⟩
  have hc := Classical.epsilon_spec hw
  change ∃ l : List α, ALL_DISTINCT l ∧ (∀ x, FDOM f x ↔ x ∈ l) ∧
    l.length = Classical.epsilon (fun n => ∃ l : List α, ALL_DISTINCT l ∧ (∀ x, FDOM f x ↔ x ∈ l) ∧ l.length = n) at hc
  unfold FCARD CARD
  rw [if_pos hf]
  constructor
  · intro hz
    obtain ⟨l, _, hl, hn⟩ := hc
    have hn : l = [] := List.length_eq_zero_iff.mp (hn.trans hz)
    have heq : f.look = FEMPTY.look := by
      funext x
      have hx : ¬ FDOM f x := by rw [hl, hn]; simp
      cases h : f.look x <;> simp_all [FDOM, FEMPTY]
    cases f with
    | mk look finite =>
      change look = (fun _ => none) at heq
      cases heq
      rfl
  · intro heq
    obtain ⟨l, _, hl, hn⟩ := hc
    have hnul : l = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro x hx
      have := (hl x).mpr hx
      simp [heq, FDOM, FEMPTY] at this
    simpa [hnul] using hn.symm

end Aux.M16PartE
