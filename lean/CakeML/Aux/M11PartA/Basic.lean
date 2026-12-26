/-
  Helper lemmas for the first part of `BviTmcProof` (domains of `fromAList`, atomic results of the
  primitive integer and word operations, and list relations). They do not mention `BviTmcProof`.
-/
import CakeML.Aux.PartA.Basic
import CakeML.Aux.PartA.Spt
import CakeML.Compiler.Backend.BviTmc
import CakeML.Compiler.Backend.Semantics.BvlSem

open Classical

namespace Aux.M11PartA
open HOL

theorem mem_domain_fromAList {α : Type} (l : List (Nat × α)) (k : Nat) :
    k ∈ sptree.domain (sptree.fromAList l) ↔ k ∈ l.map Prod.fst := by
  rw [Aux.mem_domain, Aux.lookup_fromAList]
  constructor
  · rintro ⟨v, hv⟩
    exact List.mem_map.2 ⟨_, Aux.ALOOKUP_some_mem _ _ _ hv, rfl⟩
  · intro h
    cases hl : ALOOKUP l k with
    | none => exact absurd h ((Aux.ALOOKUP_none_iff l k).1 hl)
    | some v => exact ⟨v, rfl⟩

theorem compile_each_keeps (xs : List (Nat × Nat × bvi.exp × backend_common.metadata)) :
    ∀ (n k : Nat), k ∈ xs.map Prod.fst → k ∈ (bvi_tmc.compile_each n xs).2.map Prod.fst := by
  induction xs with
  | nil => intro n k h; simp at h
  | cons p ps ih =>
    intro n k h
    simp only [List.map_cons, List.mem_cons] at h
    simp only [bvi_tmc.compile_each]
    split
    · rcases h with h | h
      · simp [h]
      · simp only [List.map_cons, List.mem_cons]; exact Or.inr (ih _ _ h)
    · rcases h with h | h
      · simp [h]
      · simp only [List.map_cons, List.mem_cons]; exact Or.inr (Or.inr (ih _ _ h))

/-- Values without pointers and without children. -/
def atomic (x : bvlSem.v) : Prop :=
  (∃ i, x = .Number i) ∨ (∃ w, x = .Word64 w) ∨ ∃ t, x = .Block t []

theorem atomic_Number (i : Int) : atomic (.Number i) := Or.inl ⟨i, rfl⟩
theorem atomic_Word64 (w : HOL.word64) : atomic (.Word64 w) := Or.inr (Or.inl ⟨w, rfl⟩)
theorem atomic_Boolv (b : Prop) : atomic (bvlSem.Boolv b) := Or.inr (Or.inr ⟨_, rfl⟩)

theorem do_int_app_atomic (o : closLang.int_op) (vs : List bvlSem.v) (res : bvlSem.v)
    (h : bvlSem.do_int_app o vs = some res) : atomic res ∧ ∀ x ∈ vs, atomic x := by
  unfold bvlSem.do_int_app at h
  split at h
  case h_11 =>
    rename_i o i j
    cases hb : backendProps.bounded_smallnum_app none o i j with
    | none => simp [hb, OPTION_MAP] at h
    | some r =>
      cases r <;> simp [hb, OPTION_MAP] at h <;> subst h <;>
        simp [atomic_Number, atomic_Boolv]
  all_goals first
    | (split at h <;> simp at h; subst h; simp [atomic_Number]; done)
    | (simp at h; done)
    | (simp at h; subst h; simp [atomic_Number, atomic_Boolv]; done)

theorem do_word_app_atomic (o : closLang.word_op) (vs : List bvlSem.v) (res : bvlSem.v)
    (h : bvlSem.do_word_app o vs = some res) : atomic res ∧ ∀ x ∈ vs, atomic x := by
  unfold bvlSem.do_word_app at h
  split at h
  all_goals repeat' split at h
  all_goals first
    | (simp at h; done)
    | (simp at h; subst h; simp [atomic_Number, atomic_Word64, atomic_Boolv]; done)

/-! ## list relations -/

theorem LIST_REL_EL {α β : Type} [Nonempty α] [Nonempty β] {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : LIST_REL R xs ys) (n : Nat) (hn : n < xs.length) : R (EL n xs) (EL n ys) := by
  obtain ⟨hl, hr⟩ := (Aux.LIST_REL_iff R xs ys).1 h
  rw [Aux.EL_eq n xs hn, Aux.EL_eq n ys (hl ▸ hn)]
  exact hr n hn

theorem LIST_REL_REPLICATE {α β : Type} {R : α → β → Prop} {x : α} {y : β} (h : R x y) :
    ∀ n, LIST_REL R (REPLICATE n x) (REPLICATE n y)
  | 0 => trivial
  | n + 1 => ⟨h, LIST_REL_REPLICATE h n⟩

theorem LIST_REL_append {α β : Type} {R : α → β → Prop} :
    ∀ {a : List α} {b : List β} {c : List α} {d : List β}, LIST_REL R a b → LIST_REL R c d →
      LIST_REL R (a ++ c) (b ++ d)
  | [], [], _, _, _, h => h
  | [], _ :: _, _, _, h, _ => h.elim
  | _ :: _, [], _, _, h, _ => h.elim
  | _ :: _, _ :: _, _, _, h, h' => ⟨h.1, LIST_REL_append h.2 h'⟩

theorem LIST_REL_take {α β : Type} {R : α → β → Prop} :
    ∀ (n : Nat) {a : List α} {b : List β}, LIST_REL R a b → LIST_REL R (a.take n) (b.take n)
  | 0, _, _, _ => by simp [LIST_REL]
  | _ + 1, [], [], _ => by simp [LIST_REL]
  | _ + 1, [], _ :: _, h => h.elim
  | _ + 1, _ :: _, [], h => h.elim
  | n + 1, _ :: _, _ :: _, h => ⟨h.1, LIST_REL_take n h.2⟩

theorem LIST_REL_drop {α β : Type} {R : α → β → Prop} :
    ∀ (n : Nat) {a : List α} {b : List β}, LIST_REL R a b → LIST_REL R (a.drop n) (b.drop n)
  | 0, _, _, h => by simpa using h
  | _ + 1, [], [], _ => by simp [LIST_REL]
  | _ + 1, [], _ :: _, h => h.elim
  | _ + 1, _ :: _, [], h => h.elim
  | n + 1, _ :: _, _ :: _, h => by simpa using LIST_REL_drop n h.2

end Aux.M11PartA
