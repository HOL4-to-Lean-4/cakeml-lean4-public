import CakeML.Prelude.FiniteMap

open Classical HOL

namespace Aux.M10PartD

theorem fmap_lookup_optrel {α β γ : Type} (R : β → γ → Prop)
    (f : fmap α β) (g : fmap α γ)
    (hd : FDOM f = FDOM g)
    (hr : ∀ k x, FLOOKUP f k = some x → ∃ y, FLOOKUP g k = some y ∧ R x y)
    (k : α) : OPTREL R (FLOOKUP f k) (FLOOKUP g k) := by
  cases hf : FLOOKUP f k with
  | none =>
    have hh := congrFun hd k
    cases hg : FLOOKUP g k <;> simp_all [FDOM, FLOOKUP, OPTREL]
  | some x =>
    obtain ⟨y, hy, hR⟩ := hr k x hf
    simpa [hf, hy, OPTREL] using hR

theorem lookup_alist_to_fmap {α β : Type} (xs : List (α × β)) (k : α) :
    FLOOKUP (alist_to_fmap xs) k = ALOOKUP xs k := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨a,b⟩
    by_cases hk : a = k <;> simp_all [alist_to_fmap, FLOOKUP, FUPDATE, ALOOKUP, Ne.symm]

theorem lookup_alist_map {α β γ : Type} (f : β → γ) (xs : List (α × β)) (k : α) :
    FLOOKUP (alist_to_fmap (xs.map (fun p => (p.1, f p.2)))) k =
      (FLOOKUP (alist_to_fmap xs) k).map f := by
  simp only [lookup_alist_to_fmap]
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨a,b⟩
    by_cases hk : a = k <;> simp [ALOOKUP, hk, ih]

theorem lookup_alist_mem {α β : Type} {xs : List (α × β)} {k : α} {b : β}
    (h : FLOOKUP (alist_to_fmap xs) k = some b) : (k,b) ∈ xs := by
  rw [lookup_alist_to_fmap] at h
  induction xs with
  | nil => cases h
  | cons p xs ih =>
    rcases p with ⟨a,c⟩
    by_cases hk : a = k
    · simp [ALOOKUP, hk] at h
      simp [hk, h]
    · simp [ALOOKUP, hk] at h
      exact List.mem_cons_of_mem _ (ih h)

theorem fupdate_list_map_lookup {α β γ : Type} (trans : β → γ)
    (xs : List (α × β)) (f : fmap α β) (g : fmap α γ)
    (h : ∀ k, FLOOKUP g k = (FLOOKUP f k).map trans) (k : α) :
    FLOOKUP (FUPDATE_LIST g (xs.map (fun p => (p.1,trans p.2)))) k =
      (FLOOKUP (FUPDATE_LIST f xs) k).map trans := by
  induction xs generalizing f g with
  | nil => exact h k
  | cons x xs ih =>
    apply ih
    intro q
    by_cases hq : q = x.1
    · simp [FLOOKUP, FUPDATE, hq]
    · simpa [FLOOKUP, FUPDATE, hq] using h q

theorem fdom_of_lookup_map {α β γ : Type} (trans : β → γ)
    (f : fmap α β) (g : fmap α γ)
    (h : ∀ k, FLOOKUP g k = (FLOOKUP f k).map trans) : FDOM f = FDOM g := by
  funext k
  have hh := congrArg Option.isSome (h k)
  simpa [FDOM,FLOOKUP] using hh.symm

end Aux.M10PartD
