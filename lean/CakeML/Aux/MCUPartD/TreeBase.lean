/-
  Auxiliary (part D): the constructors of the balanced trees and sets of `SetProg` and the simplest certificates.
-/
import CakeML.Aux.MCUPartD.Tactic
import CakeML.Basis.SetProg

noncomputable section
open Classical
namespace Aux.MCUPartD
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog std_prelude
open ml_translator hiding Eq And
open Aux.M7PartE
open balanced_map (balanced_map Tree)
open balanced_map.balanced_map (Bin Tip)
open MapProg (BALANCED_MAP_TYPE)
open SetProg (MLSET_TYPE)
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {α β γ δ : Type} {A : α → v → Prop} {B : β → v → Prop} {C : γ → v → Prop} {D : δ → v → Prop}

section
variable {env : sem_env v} {a b c d e : exp}

theorem con_Tip (h : getName env.c (Short (mlit "Tip")) = some (0, TypeStamp (mlit "Tip") 9 0)) :
    Eval env (ast.Con (some (Short (mlit "Tip"))) []) (BALANCED_MAP_TYPE A B Tip) := con0 h rfl

theorem con_Bin {n : Nat} {k : α} {x : β} {l r : Tree α β}
    (h : getName env.c (Short (mlit "Bin")) = some (5, TypeStamp (mlit "Bin") 9 1))
    (h1 : Eval env a (NUM n)) (h2 : Eval env b (A k)) (h3 : Eval env c (B x))
    (h4 : Eval env d (BALANCED_MAP_TYPE A B l)) (h5 : Eval env e (BALANCED_MAP_TYPE A B r)) :
    Eval env (ast.Con (some (Short (mlit "Bin"))) [a, b, c, d, e]) (BALANCED_MAP_TYPE A B (Bin n k x l r)) :=
  con5 h h1 h2 h3 h4 h5 fun u1 u2 u3 u4 u5 g1 g2 g3 g4 g5 => ⟨u1, u2, u3, u4, u5, rfl, g1, g2, g3, g4, g5⟩

theorem con_Set {f : α → α → ordering} {t : Tree α Unit}
    (h : getName env.c (Short (mlit "Set")) = some (2, TypeStamp (mlit "Set") 11 0))
    (h1 : Eval env a (Arrow A (Arrow A ORDERING_TYPE) f)) (h2 : Eval env b (BALANCED_MAP_TYPE A UNIT_TYPE t)) :
    Eval env (ast.Con (some (Short (mlit "Set"))) [a, b]) (MLSET_TYPE A (mlset.mlset.Set f t)) :=
  con2 h h1 h2 fun u1 u2 g1 g2 => ⟨u1, u2, rfl, g1, g2⟩
end

theorem inv_BALANCED_MAP_TYPE {x : Tree α β} {w : v} (h : BALANCED_MAP_TYPE A B x w) :
    (x = Tip ∧ w = Conv (some (TypeStamp (mlit "Tip") 9 0)) []) ∨
    ∃ n k y l r i j u z t, x = Bin n k y l r ∧ w = Conv (some (TypeStamp (mlit "Bin") 9 1)) [i, j, u, z, t] ∧
      NUM n i ∧ A k j ∧ B y u ∧ BALANCED_MAP_TYPE A B l z ∧ BALANCED_MAP_TYPE A B r t := by
  cases x with
  | Tip => exact .inl ⟨rfl, h⟩
  | Bin n k y l r =>
    obtain ⟨i, j, u, z, t, h, g⟩ := h
    exact .inr ⟨n, k, y, l, r, i, j, u, z, t, rfl, h, g⟩

theorem inv_MLSET_TYPE {x : mlset.mlset α} {w : v} (h : MLSET_TYPE A x w) :
    ∃ u z, w = Conv (some (TypeStamp (mlit "Set") 11 0)) [u, z] ∧ Arrow A (Arrow A ORDERING_TYPE) x.cmp u ∧
      BALANCED_MAP_TYPE A UNIT_TYPE x.tree z := h

theorem tip_eq {w : v} (h : BALANCED_MAP_TYPE A B Tip w) : w = Conv (some (TypeStamp (mlit "Tip") 9 0)) [] := h

/-- the value of a tree with a known root -/
macro "mcx_bin" h:ident : tactic =>
  `(tactic| (have h0 := $h; obtain ⟨_, _, _, _, _, hw, _, _, _, _, _⟩ := $h; subst hw))
macro "mcx_tip" h:ident : tactic => `(tactic| (have h0 := $h; have hw := tip_eq $h; subst hw))

open SetProg

theorem c_SetProg_size_1_v : Arrow (BALANCED_MAP_TYPE A B) NUM balanced_map.size size_1_v := by
  refine clA fun _ _ h1 => ?_
  mcf []
  all_goals rfl

theorem c_SetProg_singleton_1_v : Arrow A (Arrow B (BALANCED_MAP_TYPE A B)) balanced_map.singleton singleton_1_v := by
  refine clA fun _ _ h1 => funA fun _ _ h2 => ?_
  mcf []
  all_goals rfl

theorem c_SetProg_foldl_1_v {f : β → α → β} {e : β} {l : List α} :
    Ap (Arrow B (Arrow A B) f) (Ap (B e) (Ap (LIST_TYPE A l) (B (FOLDL f e l)))) foldl_1_v := by
  unfold foldl_1_v
  induction l generalizing e with
  | nil =>
    refine recE rfl rfl fun _ h1 => funE fun _ h2 => funE fun u h3 => ?_
    obtain rfl : u = _ := h3
    mcf []
    all_goals rfl
  | cons x l ih =>
    refine recE rfl rfl fun _ h1 => funE fun _ h2 => funE fun u h3 => ?_
    obtain ⟨_, _, rfl, _, _⟩ := h3
    mcf [ih]
    all_goals rfl

theorem c_SetProg_ratio_v : NUM balanced_map.ratio ratio_v := rfl
theorem c_SetProg_delta_v : NUM balanced_map.delta delta_v := rfl
theorem c_SetProg_empty_1_v : BALANCED_MAP_TYPE A B Tip empty_1_v := rfl

end Aux.MCUPartD
