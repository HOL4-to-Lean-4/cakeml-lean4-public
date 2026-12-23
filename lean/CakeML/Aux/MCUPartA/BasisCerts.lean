/-
  Auxiliary (certificates of the translated programs, part A): certificates of the functions of the standard
  prelude and of `ListProg` that the string library calls.
-/
import CakeML.Aux.MCUPartA.Rules
import CakeML.Basis.StringProg

noncomputable section
open Classical
namespace Aux.MCUPartA
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog std_prelude
open ml_translator hiding Eq And
open Aux.M7PartE
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {α β γ : Type}

theorem min_cert : Arrow NUM (Arrow NUM NUM) MIN min_v := by
  refine clA fun x u h => funA fun y w g => ?_
  exact congrE (ifT (numLt (varE rfl h) (varE rfl g)) (varE rfl h) (varE rfl g))
    (by unfold MIN; split <;> simp_all)

theorem lflat_cert (A : α → v → Prop) : ∀ xs : List (List α),
    Ap (LIST_TYPE (LIST_TYPE A) xs) (LIST_TYPE A (FLAT xs)) ListProg.flat_v := by
  intro xs
  induction xs with
  | nil =>
    unfold ListProg.flat_v
    refine recE rfl rfl fun u hu => ?_
    obtain rfl : u = Conv (some (TypeStamp (mlit "[]") 1 0)) [] := hu
    cert_go []
    rfl
  | cons x xs ih =>
    unfold ListProg.flat_v
    refine recE rfl rfl fun u hu => ?_
    obtain ⟨u1, u2, rfl, h1, h2⟩ := hu
    cert_go [ih]
    simp [FLAT]

theorem lmap_cert (A : α → v → Prop) (B : β → v → Prop) (f : α → β) : ∀ xs : List α,
    Ap (Arrow A B f) (Ap (LIST_TYPE A xs) (LIST_TYPE B (xs.map f))) ListProg.map_1_v := by
  intro xs
  induction xs with
  | nil =>
    unfold ListProg.map_1_v
    refine recE rfl rfl fun u hu => funE fun w hw => ?_
    obtain rfl : w = Conv (some (TypeStamp (mlit "[]") 1 0)) [] := hw
    cert_go []
    rfl
  | cons x xs ih =>
    unfold ListProg.map_1_v
    refine recE rfl rfl fun u hu => funE fun w hw => ?_
    obtain ⟨u1, u2, rfl, h1, h2⟩ := hw
    refine matV rfl rfl (letE (P := B (f x)) (by cert_syn []) fun y hy => ?_)
    exact consE rfl (varE rfl hy) (by cert_syn [ih])

theorem intersperse_cert (A : α → v → Prop) (x : α) : ∀ xs : List α,
    Ap (A x) (Ap (LIST_TYPE A xs) (LIST_TYPE A (mllist.intersperse x xs))) ListProg.intersperse_v := by
  intro xs
  induction xs with
  | nil =>
    unfold ListProg.intersperse_v
    refine recE rfl rfl fun u hu => funE fun w hw => ?_
    obtain rfl : w = Conv (some (TypeStamp (mlit "[]") 1 0)) [] := hw
    cert_go []
    rfl
  | cons y xs ih =>
    unfold ListProg.intersperse_v
    refine recE rfl rfl fun u hu => funE fun w hw => ?_
    obtain ⟨u1, u2, rfl, h1, h2⟩ := hw
    cases xs with
    | nil =>
      obtain rfl : u2 = Conv (some (TypeStamp (mlit "[]") 1 0)) [] := h2
      cert_go []
      rfl
    | cons z xs =>
      obtain ⟨u3, u4, rfl, h3, h4⟩ := h2
      cert_go [ih]
      rfl

end Aux.MCUPartA
