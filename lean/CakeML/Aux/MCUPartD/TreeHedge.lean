/-
  Auxiliary (part D): the certificates of `hedgeUnion` and `hedgeUnionWithKey` of `SetProg`.
-/
import CakeML.Aux.MCUPartD.TreeTrim
import CakeML.Aux.MCUPartD.TreeLink

noncomputable section
open Classical
namespace Aux.MCUPartD
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog std_prelude
open ml_translator hiding Eq And
open Aux.M7PartE
open balanced_map (balanced_map Tree)
open balanced_map.balanced_map (Bin Tip)
open MapProg (BALANCED_MAP_TYPE)
open SetProg
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option pp.deepTerms false
set_option pp.deepTerms.threshold 6
variable {α β : Type} {A : α → v → Prop} {B : β → v → Prop}

theorem hedge_tip {c : α → α → ordering} {f : Option (α → β → β → β)} {lo hi : Option α} (t : Tree α β) :
    balanced_map.hedge c f lo hi t Tip = t := by
  cases t <;> simp [balanced_map.hedge]

theorem hedgeunion_cert {f : α → α → ordering} : ∀ (s t : Tree α β) (lo hi : Option α),
    Ap (Arrow A (Arrow A ORDERING_TYPE) f) (Ap (OPTION_TYPE A lo) (Ap (OPTION_TYPE A hi)
      (Ap (BALANCED_MAP_TYPE A B s) (Ap (BALANCED_MAP_TYPE A B t)
        (BALANCED_MAP_TYPE A B (balanced_map.hedgeUnion f lo hi s t)))))) hedgeunion_v := by
  intro s
  unfold hedgeunion_v
  induction s with
  | Tip =>
    intro t lo hi
    refine recE rfl rfl fun _ h1 => funE fun _ h2 => funE fun _ h3 => funE fun _ h4 => funE fun _ h5 => ?_
    mcx_tip h4
    cases t with
    | Tip =>
      mcx_tip h5
      mcf []
      all_goals simp [balanced_map.hedgeUnion, balanced_map.hedge]
    | Bin m y b u w =>
      mcx_bin h5
      mcf []
      all_goals simp [balanced_map.hedgeUnion, balanced_map.hedge]
  | Bin n x a l r ihl ihr =>
    intro t lo hi
    refine recE rfl rfl fun _ h1 => funE fun _ h2 => funE fun _ h3 => funE fun _ h4 => funE fun _ h5 => ?_
    mcx_bin h4
    cases t with
    | Tip =>
      mcx_tip h5
      mcf []
      all_goals simp [balanced_map.hedgeUnion, balanced_map.hedge]
    | Bin m y b u w =>
      cases u with
      | Tip =>
        cases w with
        | Tip =>
          mcx_bin h5
          mcf []
          all_goals simp [balanced_map.hedgeUnion, balanced_map.hedge]
        | Bin _ _ _ _ _ =>
          mcx_bin h5
          mcf [ihl _ _ _, ihr _ _ _]
          all_goals simp [balanced_map.hedgeUnion, balanced_map.hedge]
      | Bin _ _ _ _ _ =>
        mcx_bin h5
        mcf [ihl _ _ _, ihr _ _ _]
        all_goals simp [balanced_map.hedgeUnion, balanced_map.hedge]

theorem c_SetProg_hedgeunion_v {f : α → α → ordering} {s t : Tree α β} {lo hi : Option α} :
    Ap (Arrow A (Arrow A ORDERING_TYPE) f) (Ap (OPTION_TYPE A lo) (Ap (OPTION_TYPE A hi)
      (Ap (BALANCED_MAP_TYPE A B s) (Ap (BALANCED_MAP_TYPE A B t)
        (BALANCED_MAP_TYPE A B (balanced_map.hedgeUnion f lo hi s t)))))) hedgeunion_v := hedgeunion_cert s t lo hi

/-- the element that `hedgeUnionWithKey` puts at the root -/
def hedgeVal (g : α → β → β → β) (x : α) (a : β) : Option β → β
  | none => a
  | some z => g x a z

theorem hedge_bin {f : α → α → ordering} {g : α → β → β → β} {lo hi : Option α} {n m : Nat} {x y : α} {a b : β}
    {l r u w : Tree α β} : balanced_map.hedgeUnionWithKey f g lo hi (Bin n x a l r) (Bin m y b u w) =
      balanced_map.link x (hedgeVal g x a (balanced_map.lookup f x (Bin m y b u w)))
        (balanced_map.hedgeUnionWithKey f g lo (some x) l (balanced_map.trim f lo (some x) (Bin m y b u w)))
        (balanced_map.hedgeUnionWithKey f g (some x) hi r (balanced_map.trim f (some x) hi (Bin m y b u w))) := by
  unfold balanced_map.hedgeUnionWithKey
  rw [balanced_map.hedge, if_neg (fun h => nomatch h.1)]
  dsimp only
  cases h : balanced_map.lookup f x (Bin m y b u w) <;> simp only [hedgeVal]

theorem hedgekey_cert {f : α → α → ordering} {g : α → β → β → β} : ∀ (s t : Tree α β) (lo hi : Option α),
    Ap (Arrow A (Arrow A ORDERING_TYPE) f) (Ap (Arrow A (Arrow B (Arrow B B)) g) (Ap (OPTION_TYPE A lo)
      (Ap (OPTION_TYPE A hi) (Ap (BALANCED_MAP_TYPE A B s) (Ap (BALANCED_MAP_TYPE A B t)
        (BALANCED_MAP_TYPE A B (balanced_map.hedgeUnionWithKey f g lo hi s t))))))) hedgeunionwithkey_v := by
  intro s
  unfold hedgeunionwithkey_v
  induction s with
  | Tip =>
    intro t lo hi
    refine recE rfl rfl fun _ h1 => funE fun _ hg => funE fun _ h2 => funE fun _ h3 => funE fun _ h4 =>
      funE fun _ h5 => ?_
    cases t with
    | Tip =>
      mcf []
      all_goals simp [balanced_map.hedgeUnionWithKey, balanced_map.hedge]
    | Bin m y b u w =>
      mcf []
      all_goals simp [balanced_map.hedgeUnionWithKey, balanced_map.hedge]
  | Bin n x a l r ihl ihr =>
    intro t lo hi
    refine recE rfl rfl fun _ h1 => funE fun _ hg => funE fun _ h2 => funE fun _ h3 => funE fun _ h4 =>
      funE fun _ h5 => ?_
    cases t with
    | Tip =>
      mcf []
      all_goals simp [balanced_map.hedgeUnionWithKey, balanced_map.hedge]
    | Bin m y b u w =>
      mcf []
      refine letE (P := B (hedgeVal g x a (balanced_map.lookup f x (Bin m y b u w)))) ?_ fun _ hv => ?_
      · mcf []
        all_goals simp [hedgeVal, *]
      · rw [hedge_bin]
        mcx [ihl _ _ _, ihr _ _ _]

theorem c_SetProg_hedgeunionwithkey_v {f : α → α → ordering} {g : α → β → β → β} {s t : Tree α β} {lo hi : Option α} :
    Ap (Arrow A (Arrow A ORDERING_TYPE) f) (Ap (Arrow A (Arrow B (Arrow B B)) g) (Ap (OPTION_TYPE A lo)
      (Ap (OPTION_TYPE A hi) (Ap (BALANCED_MAP_TYPE A B s) (Ap (BALANCED_MAP_TYPE A B t)
        (BALANCED_MAP_TYPE A B (balanced_map.hedgeUnionWithKey f g lo hi s t))))))) hedgeunionwithkey_v :=
  hedgekey_cert s t lo hi

end Aux.MCUPartD
