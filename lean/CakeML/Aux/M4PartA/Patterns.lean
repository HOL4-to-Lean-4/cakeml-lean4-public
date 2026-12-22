import CakeML.Compiler.Backend.Semantics.FlatSem

open Classical HOL flatLang flatSem
open ast (varN)
open semanticPrimitives (Match No_match Match_type_error)
open semanticPrimitivesProps (map_match)

namespace Aux.M4PartA

variable {κ κ' φ : Type}

theorem pats_ind (P : pat → Prop) (Q : List pat → Prop)
    (a : P Pany) (b : ∀ x, P (Pvar x)) (c : ∀ l, P (Plit l))
    (d : ∀ t ps, Q ps → P (Pcon t ps)) (e : ∀ p i, P p → P (Pas p i))
    (f : ∀ p, P p → P (Pref p)) (g : Q [])
    (h : ∀ p ps, P p → Q ps → Q (p :: ps)) : (∀ p, P p) ∧ (∀ ps, Q ps) := by
  have hp : ∀ p, P p := pat.rec a b c d e f g h
  refine ⟨hp, ?_⟩
  intro ps
  induction ps with
  | nil => exact g
  | cons p ps ih => exact h p ps (hp p) ih

theorem pm_sim (s : state κ φ) (t : state κ' φ) (eq : s.refs = t.refs)
    (tail : List (varN × v)) :
    (∀ p x bs, map_match (C APPEND tail) (pmatch s p x bs) = pmatch t p x (bs ++ tail)) ∧
    (∀ ps xs bs, map_match (C APPEND tail) (pmatch_list s ps xs bs) =
      pmatch_list t ps xs (bs ++ tail)) := by
  apply pats_ind
  · intros; rfl
  · intros; rfl
  · intro l x bs
    cases x <;> simp only [pmatch] <;> try rfl
    split <;> try rfl
    split <;> rfl
  · intro c ps ih x bs
    cases x <;> simp only [pmatch] <;> try rfl
    split
    · rfl
    split
    · apply ih
    · rfl
  · intro p i ih x bs
    exact ih x ((i, x) :: bs)
  · intro p ih x bs
    cases x <;> simp only [pmatch] <;> try rfl
    rw [eq]
    split
    · apply ih
    · rfl
  · intro xs bs; cases xs <;> rfl
  · intro p ps ih ihs xs bs
    cases xs with
    | nil => rfl
    | cons x xs =>
      simp only [pmatch_list, ← ih, ← ihs]
      cases pmatch s p x bs with
      | Match_type_error => rfl
      | Match ys => exact ihs xs ys
      | No_match => cases pmatch_list s ps xs bs <;> rfl

theorem pm_ext (s : state κ φ) :
    (∀ p x bs r, pmatch s p x bs = Match r →
      ∃ zs, r = zs ++ bs ∧ MAP Prod.fst zs = pat_bindings p) ∧
    (∀ ps xs bs r, pmatch_list s ps xs bs = Match r →
      ∃ zs, r = zs ++ bs ∧ MAP Prod.fst zs = pats_bindings ps) := by
  apply pats_ind
  · intro x bs r h
    cases h
    exact ⟨[], rfl, rfl⟩
  · intro i x bs r h
    cases h
    exact ⟨[(i, x)], rfl, rfl⟩
  · intro l x bs r h
    cases x <;> simp only [pmatch] at h <;> try contradiction
    split at h
    · cases h
      exact ⟨[], rfl, rfl⟩
    · split at h <;> contradiction
  · intro c ps ih x bs r h
    cases x <;> simp only [pmatch] at h <;> try contradiction
    split at h <;> try contradiction
    split at h <;> try contradiction
    exact ih _ _ _ h
  · intro p i ih x bs r h
    obtain ⟨zs, hr, hz⟩ := ih x ((i,x)::bs) r h
    exact ⟨zs ++ [(i,x)], by simp [hr], by simp [MAP, pat_bindings, ← hz]⟩
  · intro p ih x bs r h
    cases x <;> simp only [pmatch] at h <;> try contradiction
    split at h <;> try contradiction
    exact ih _ _ _ h
  · intro xs bs r h
    cases xs <;> simp only [pmatch_list] at h <;> try contradiction
    cases h
    exact ⟨[], rfl, rfl⟩
  · intro p ps ih ihs xs bs r h
    cases xs <;> simp only [pmatch_list] at h <;> try contradiction
    split at h
    · contradiction
    · rename_i hp
      obtain ⟨a, rfl, ha⟩ := ih _ _ _ hp
      obtain ⟨b, rfl, hb⟩ := ihs _ _ _ h
      exact ⟨b ++ a, by simp, by simp [pats_bindings, ← ha, ← hb, MAP]⟩
    · split at h <;> contradiction

theorem snoc_eq {α : Type} (x : α) (xs : List α) : SNOC x xs = xs ++ [x] := by
  induction xs <;> simp_all [SNOC]

end Aux.M4PartA
