import CakeML.Aux.M15PartC.Induction
import CakeML.Candle.Prover.Compute.ComputeEval

namespace Aux.M15PartC

theorem lookup_mem {α β : Type} [DecidableEq α] (xs : List (α × β)) (k : α) (v : β)
    (h : HOL.ALOOKUP xs k = some v) : (k,v) ∈ xs := by
  induction xs with
  | nil => cases h
  | cons p xs ih =>
    rcases p with ⟨a,b⟩
    simp only [HOL.ALOOKUP] at h
    split at h
    · next he => cases he; cases h; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

theorem lookup_none {α β : Type} [DecidableEq α] (xs : List (α × β)) (k : α) :
    HOL.ALOOKUP xs k = none ↔ k ∉ xs.map Prod.fst := by
  induction xs with
  | nil => simp [HOL.ALOOKUP]
  | cons p xs ih =>
    rcases p with ⟨a,b⟩
    by_cases he : a = k <;> simp [HOL.ALOOKUP, he, ih, Ne.symm]

theorem every_snd_filter {α β : Type} (P : β → Prop) (Q : α × β → Prop)
    (xs : List (α × β)) (h : HOL.EVERY P (HOL.MAP Prod.snd xs)) :
    HOL.EVERY P (HOL.MAP Prod.snd (HOL.FILTER Q xs)) := by
  rw [every_iff] at h ⊢
  intro b hb
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hb
  exact h _ (List.mem_map.mpr ⟨p,(filter_mem Q xs p).mp hp |>.1,rfl⟩)

theorem every_snd_lookup {α β : Type} [DecidableEq α] (P : β → Prop)
    (xs : List (α × β)) (k : α) (v : β)
    (h : HOL.EVERY P (HOL.MAP Prod.snd xs)) (hv : HOL.ALOOKUP xs k = some v) : P v := by
  exact (every_iff P _).mp h v (List.mem_map.mpr ⟨(k,v),lookup_mem xs k v hv,rfl⟩)

theorem mem_keys_filter {α β : Type} (xs : List (α × β)) (s x : α) :
    x ∈ (HOL.FILTER (fun p => p.1 ≠ s) xs).map Prod.fst ↔ x ∈ xs.map Prod.fst ∧ x ≠ s := by
  simp only [List.mem_map, filter_mem]
  constructor
  · rintro ⟨p,⟨hp,hs⟩,rfl⟩
    exact ⟨⟨p,hp,rfl⟩,hs⟩
  · rintro ⟨⟨p,hp,rfl⟩,hs⟩
    exact ⟨p,⟨hp,hs⟩,rfl⟩

theorem bind_success {α β σ ε : Type} (m : ml_monadBase.M σ α ε)
    (f : α → ml_monadBase.M σ β ε) (s : σ) (b : β) (s' : σ)
    (h : ml_monadBase.st_ex_bind m f s = (ml_monadBase.M_success b,s')) :
    ∃ a t, m s = (ml_monadBase.M_success a,t) ∧ f a t = (ml_monadBase.M_success b,s') := by
  rcases hm : m s with ⟨r,t⟩
  cases r with
  | M_failure e => simp [ml_monadBase.st_ex_bind, hm] at h
  | M_success a => exact ⟨a,t,rfl,by simpa only [ml_monadBase.st_ex_bind, hm] using h⟩

end Aux.M15PartC
