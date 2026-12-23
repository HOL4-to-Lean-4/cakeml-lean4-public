/-
  Auxiliary (part D): certificates of the functions of `MlTranslatorDemo`.
-/
import CakeML.Aux.MCUPartD.Tactic
import CakeML.Translator.MlTranslatorDemo

noncomputable section
open Classical
namespace Aux.MCUPartD
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog ml_translator_demo
open ml_translator hiding Eq And
open Aux.M7PartE
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {α : Type} {A : α → v → Prop}

theorem part_cert (p : α → Prop) : ∀ xs l1 l2 : List α,
    Ap (Arrow A BOOL p) (Ap (LIST_TYPE A xs) (Ap (LIST_TYPE A l1) (Ap (LIST_TYPE A l2)
      (PAIR_TYPE (LIST_TYPE A) (LIST_TYPE A) (PART p xs l1 l2))))) part_v := by
  intro xs
  unfold part_v
  induction xs with
  | nil =>
    intro l1 l2
    refine recE rfl rfl fun u1 h1 => funE fun u2 h2 => funE fun u3 h3 => funE fun u4 h4 => ?_
    obtain rfl : u2 = _ := h2
    mcf []
    all_goals rfl
  | cons x xs ih =>
    intro l1 l2
    refine recE rfl rfl fun u1 h1 => funE fun u2 h2 => funE fun u3 h3 => funE fun u4 h4 => ?_
    obtain ⟨w1, w2, rfl, g1, g2⟩ := h2
    mcf [ih _ _]
    · rw [PART, if_pos (by assumption)]
    · rw [PART, if_neg (by assumption)]

theorem c_ml_translator_demo_part_v {p : α → Prop} {xs l1 l2 : List α} :
    Ap (Arrow A BOOL p) (Ap (LIST_TYPE A xs) (Ap (LIST_TYPE A l1) (Ap (LIST_TYPE A l2)
      (PAIR_TYPE (LIST_TYPE A) (LIST_TYPE A) (PART p xs l1 l2))))) part_v := part_cert p xs l1 l2

theorem c_ml_translator_demo_partition_v :
    Arrow (Arrow A BOOL) (Arrow (LIST_TYPE A) (PAIR_TYPE (LIST_TYPE A) (LIST_TYPE A))) PARTITION partition_v := by
  refine clA fun p u1 h1 => funA fun xs u2 h2 => ?_
  mcf []
  all_goals rfl

end Aux.MCUPartD
