/-
  Auxiliary (part B of the saved certificates): certificates for all later arguments from certificates for each of them.
-/
import CakeML.Aux.M7PartE.Cert

noncomputable section
open Classical
namespace Aux.MCUPartB
open HOL mlstring «namespace» semanticPrimitives ml_prog
open ml_translator hiding Eq And
open Aux.M7PartE
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

variable {ι α β γ δ : Type} {P : v → Prop} {u : v} {A : α → v → Prop} {B : β → v → Prop} {C : γ → v → Prop}
  {D : δ → v → Prop}

theorem apAll [hi : Nonempty ι] {Q : ι → v → Prop} (h : ∀ i, Ap P (Q i) u) : Ap P (fun w => ∀ i, Q i w) u := by
  intro x hx rs po
  obtain ⟨i0⟩ := hi
  obtain ⟨e, a, m, p, w, h1, h2, _⟩ := h i0 x hx rs po
  refine ⟨e, a, m, p, w, h1, h2, fun i => ?_⟩
  obtain ⟨e', a', m', p', w', h1', h2', h3'⟩ := h i x hx rs po
  rw [h1] at h1'
  cases h1'
  rw [(eval_rel_11 _ _ _ _ _ _ _ ⟨h2, h2'⟩).2]
  exact h3'

theorem toArr2 [Nonempty β] {f : α → β → γ} (h : ∀ x y, Ap (A x) (Ap (B y) (C (f x y))) u) :
    Arrow A (Arrow B C) f u := fun x => apAll (h x)

theorem toArr3 [Nonempty β] [Nonempty γ] {f : α → β → γ → δ}
    (h : ∀ x y z, Ap (A x) (Ap (B y) (Ap (C z) (D (f x y z)))) u) :
    Arrow A (Arrow B (Arrow C D)) f u := fun x =>
  ap_mono (apAll (ι := β × γ) (Q := fun p => Ap (B p.1) (Ap (C p.2) (D (f x p.1 p.2)))) fun p => h x p.1 p.2)
    fun _ hw => toArr2 fun y z => hw (y, z)

theorem eqArr1 {f : α → β} {x : α} (h : Ap (A x) (B (f x)) u) : Arrow (ml_translator.Eq A x) B f u := by
  rintro x' w ⟨rfl, hx⟩
  exact h w hx

theorem eqArr2 {f : α → β → γ} {x : α} {y : β} (h : Ap (A x) (Ap (B y) (C (f x y))) u) :
    Arrow (ml_translator.Eq A x) (Arrow (ml_translator.Eq B y) C) f u := by
  rintro x' w ⟨rfl, hx⟩
  exact ap_mono h (fun w hw => eqArr1 hw) w hx

end Aux.MCUPartB
end
