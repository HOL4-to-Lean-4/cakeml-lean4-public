/-
  Auxiliary (part C of the saved certificates): representation of balanced trees and maps, and the
  certificates of the basic functions of `MapProg` up to `bin`.
-/
import CakeML.Basis.MapProg
import CakeML.Aux.MCUPartC.Tactic

noncomputable section
open Classical
namespace Aux.MCUPartC
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog
open ml_translator hiding Eq And
open std_prelude MapProg
open balanced_map (Tree Bin Tip)
open _root_.Aux.M7PartE (Ap getName clA funA)

variable {α β γ δ : Type} {env : sem_env v}

inductive BalancedMapV (a : α → v → Prop) (b : β → v → Prop) : Tree α β → v → Prop
  | tip (h0 : BALANCED_MAP_TYPE a b Tip (Conv (some (TypeStamp (mlit "Tip") 9 0)) [])) :
      BalancedMapV a b Tip (Conv (some (TypeStamp (mlit "Tip") 9 0)) [])
  | bin {n : Nat} {x : α} {y : β} {l r : Tree α β} {i j u w z : v} (h1 : NUM n i) (h2 : a x j) (h3 : b y u)
      (h4 : BALANCED_MAP_TYPE a b l w) (h5 : BALANCED_MAP_TYPE a b r z)
      (h0 : BALANCED_MAP_TYPE a b (Bin n x y l r) (Conv (some (TypeStamp (mlit "Bin") 9 1)) [i,j,u,w,z])) :
      BalancedMapV a b (Bin n x y l r) (Conv (some (TypeStamp (mlit "Bin") 9 1)) [i,j,u,w,z])

theorem inv_BALANCED_MAP_TYPE {a : α → v → Prop} {b : β → v → Prop} {t : Tree α β} {u : v}
    (h : BALANCED_MAP_TYPE a b t u) : BalancedMapV a b t u := by
  cases t with
  | Tip => cases h; exact .tip rfl
  | Bin n x y l r =>
    obtain ⟨i,j,u,w,z,rfl,h1,h2,h3,h4,h5⟩ := h
    exact .bin h1 h2 h3 h4 h5 ⟨i,j,u,w,z,rfl,h1,h2,h3,h4,h5⟩

inductive MapV (a : α → v → Prop) (b : β → v → Prop) (m : mlmap.map α β) : v → Prop
  | mk {u w : v} (h1 : Arrow a (Arrow a ORDERING_TYPE) m.cmp u) (h2 : BALANCED_MAP_TYPE a b m.tree w) :
      MapV a b m (Conv (some (TypeStamp (mlit "Map") 10 0)) [u,w])

theorem inv_MAP_TYPE {a : α → v → Prop} {b : β → v → Prop} {t : mlmap.map α β} {u : v}
    (h : MAP_TYPE a b t u) : MapV a b t u := by
  obtain ⟨x,y,rfl,h1,h2⟩ := h; exact .mk h1 h2

theorem con_Tip {a : α → v → Prop} {b : β → v → Prop}
    (h : getName env.c (Short (mlit "Tip")) = some (0,TypeStamp (mlit "Tip") 9 0)) :
    Eval env (Con (some (Short (mlit "Tip"))) []) (BALANCED_MAP_TYPE a b Tip) :=
  _root_.Aux.M7PartE.con0 h rfl

theorem con_Bin {a : α → v → Prop} {b : β → v → Prop} {n : Nat} {x : α} {y : β} {l r : Tree α β}
    {e1 e2 e3 e4 e5 : exp}
    (h : getName env.c (Short (mlit "Bin")) = some (5,TypeStamp (mlit "Bin") 9 1))
    (h1 : Eval env e1 (NUM n)) (h2 : Eval env e2 (a x)) (h3 : Eval env e3 (b y))
    (h4 : Eval env e4 (BALANCED_MAP_TYPE a b l)) (h5 : Eval env e5 (BALANCED_MAP_TYPE a b r)) :
    Eval env (Con (some (Short (mlit "Bin"))) [e1,e2,e3,e4,e5]) (BALANCED_MAP_TYPE a b (Bin n x y l r)) := by
  refine Eval_Con env _ _ [(NUM n,e1),(a x,e2),(b y,e3),(BALANCED_MAP_TYPE a b l,e4),(BALANCED_MAP_TYPE a b r,e5)]
    (TypeStamp (mlit "Bin") 9 1) ⟨?_, ⟨h1,h2,h3,h4,h5,trivial⟩, ?_⟩
  · rw [_root_.Aux.M7PartE.getName_eq] at h; exact h
  · rintro (_ | ⟨u1, _ | ⟨u2, _ | ⟨u3, _ | ⟨u4, _ | ⟨u5, _ | _⟩⟩⟩⟩⟩) hv <;> simp [LIST_REL] at hv
    exact ⟨_,_,_,_,_,rfl,hv.1,hv.2.1,hv.2.2.1,hv.2.2.2.1,hv.2.2.2.2⟩

theorem con_Map {a : α → v → Prop} {b : β → v → Prop} {c : balanced_map.C α} {t : Tree α β} {e1 e2 : exp}
    (h : getName env.c (Short (mlit "Map")) = some (2,TypeStamp (mlit "Map") 10 0))
    (h1 : Eval env e1 (Arrow a (Arrow a ORDERING_TYPE) c)) (h2 : Eval env e2 (BALANCED_MAP_TYPE a b t)) :
    Eval env (Con (some (Short (mlit "Map"))) [e1,e2]) (MAP_TYPE a b (mlmap.Map c t)) :=
  _root_.Aux.M7PartE.con2 h h1 h2 fun u w hu hw => ⟨u, w, rfl, hu, hw⟩

theorem c_MapProg_delta_v : NUM balanced_map.delta delta_v := rfl
theorem c_MapProg_ratio_v : NUM balanced_map.ratio ratio_v := rfl
theorem c_MapProg_empty_v (a : α → v → Prop) (b : β → v → Prop) : BALANCED_MAP_TYPE a b balanced_map.empty empty_v := rfl

theorem c_MapProg_size_1_v (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (BALANCED_MAP_TYPE a b) NUM balanced_map.size size_1_v := by mc []

theorem c_MapProg_singleton_v (a : α → v → Prop) (b : β → v → Prop) :
    Arrow a (Arrow b (BALANCED_MAP_TYPE a b)) balanced_map.singleton singleton_v := by mc []

theorem c_MapProg_bin_v (a : α → v → Prop) (b : β → v → Prop) :
    Arrow a (Arrow b (Arrow (BALANCED_MAP_TYPE a b) (Arrow (BALANCED_MAP_TYPE a b) (BALANCED_MAP_TYPE a b))))
      balanced_map.bin bin_v := by
  mc_core []
  simp only [balanced_map.bin]
  congr 1
  omega

theorem c_MapProg_balancel_v (a : α → v → Prop) (b : β → v → Prop) :
    Arrow a (Arrow b (Arrow (BALANCED_MAP_TYPE a b) (Arrow (BALANCED_MAP_TYPE a b) (BALANCED_MAP_TYPE a b))))
      balanced_map.balanceL balancel_v := by
  mc_core []
  all_goals simp only [balanced_map.balanceL]
  all_goals try rfl
  all_goals repeat' split
  all_goals simp_all [balanced_map.bin, balanced_map.size, balanced_map.singleton, balanced_map.delta, balanced_map.ratio]
  all_goals omega

theorem c_MapProg_balancer_v (a : α → v → Prop) (b : β → v → Prop) :
    Arrow a (Arrow b (Arrow (BALANCED_MAP_TYPE a b) (Arrow (BALANCED_MAP_TYPE a b) (BALANCED_MAP_TYPE a b))))
      balanced_map.balanceR balancer_v := by
  mc_core []
  all_goals simp only [balanced_map.balanceR]
  all_goals try rfl
  all_goals repeat' split
  all_goals simp_all [balanced_map.bin, balanced_map.size, balanced_map.singleton, balanced_map.delta, balanced_map.ratio]
  all_goals omega

end Aux.MCUPartC
