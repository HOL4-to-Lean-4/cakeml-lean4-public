import CakeML.Compiler.Backend.Semantics.ClosProps

open Classical HOL closSem closProps

namespace Aux.M10PartD

theorem update_thunk_rel {κ κ' φ : Type} {vr : v → v → Prop}
    {sr : state κ' φ → state κ φ → Prop}
    (hv : simple_val_rel vr) (hs : simple_state_rel vr sr)
    {s : state κ' φ} {t : state κ φ} (hr : sr s t)
    {xs ys : List v} (hl : LIST_REL vr xs ys) (b : Prop) (p : Nat) :
    match update_thunk [RefPtr b p] s.refs xs, update_thunk [RefPtr b p] t.refs ys with
    | none, none => True
    | some f, some g => sr {s with refs := f} {t with refs := g}
    | _, _ => False := by
  rcases xs with _ | ⟨x, _ | ⟨x',xs⟩⟩ <;>
    rcases ys with _ | ⟨y, _ | ⟨y',ys⟩⟩ <;>
    simp_all only [LIST_REL, update_thunk, and_false, and_true]
  by_cases hb : b
  · simp [hb]
  simp only [if_neg hb]
  have ht := _root_.Aux.M9PartB.thunkIff hv hs hr hl
  by_cases hd : dest_thunk [x] s.refs = NotThunk
  · have hd' := ht.mp hd
    rw [hd, hd']
    cases he : FLOOKUP t.refs p with
    | none =>
      have he' := hs.1 s t p ⟨he,hr⟩
      simp [store_thunk,he,he']
    | some z =>
      cases z with
      | ByteArray w =>
        have he' := hs.2.1 w t s p ⟨he,hr⟩
        simp [store_thunk,he,he']
      | ValueArray w =>
        obtain ⟨w',he',_⟩ := hs.2.2.1 w t s p ⟨he,hr⟩
        simp [store_thunk,he,he']
      | Thunk m w =>
        obtain ⟨w',he',_⟩ := hs.2.2.2.1 m w t s p ⟨he,hr⟩
        cases m with
        | Evaluated => simp [store_thunk,he,he']
        | NotEvaluated =>
          simp only [store_thunk,he,he']
          exact simple_state_rel_update_thunks ⟨hs,hr,hl⟩
  · have hd' : dest_thunk [y] t.refs ≠ NotThunk := fun h => hd (ht.mpr h)
    cases he : dest_thunk [x] s.refs <;>
      cases he' : dest_thunk [y] t.refs <;> simp_all

end Aux.M10PartD
