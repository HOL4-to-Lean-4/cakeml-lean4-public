/-
  Auxiliary (part D): the certificates of the set functions of `SetProg`.
-/
import CakeML.Aux.MCUPartD.TreeFold
import CakeML.Aux.MCUPartD.TreeHedge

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
set_option maxHeartbeats 400000
set_option pp.deepTerms false
set_option pp.deepTerms.threshold 6
variable {α β : Type} {A : α → v → Prop} {B : β → v → Prop}

/-- the value of a set -/
macro "mcx_set" h:ident : tactic =>
  `(tactic| (have h0 := $h; obtain ⟨_, _, hw, _, _⟩ := $h; subst hw))

theorem c_SetProg_null_1_v : Arrow (BALANCED_MAP_TYPE A B) BOOL balanced_map.null null_1_v := by
  refine clA fun _ _ h1 => ?_
  mcf []
  all_goals simp [balanced_map.null]

theorem c_SetProg_union_1_v {f : α → α → ordering} {s t : Tree α β} :
    Ap (Arrow A (Arrow A ORDERING_TYPE) f) (Ap (BALANCED_MAP_TYPE A B s) (Ap (BALANCED_MAP_TYPE A B t)
      (BALANCED_MAP_TYPE A B (balanced_map.union f s t)))) union_1_v := by
  refine clE fun _ h1 => funE fun _ h2 => funE fun _ h3 => ?_
  mcf []
  all_goals simp [balanced_map.union, balanced_map.hedgeUnion, hedge_tip]

theorem c_SetProg_empty_1_v_0 : Arrow (Arrow A (Arrow A ORDERING_TYPE)) (MLSET_TYPE A) mlset.empty empty_1_v_0 := by
  refine clA fun _ _ h1 => ?_
  mcf []
  all_goals rfl

theorem c_SetProg_singleton_1_v_0 :
    Arrow (Arrow A (Arrow A ORDERING_TYPE)) (Arrow A (MLSET_TYPE A)) mlset.singleton singleton_1_v_0 := by
  refine clA fun _ _ h1 => funA fun _ _ h2 => ?_
  mcf []
  all_goals rfl

theorem c_SetProg_member_1_v_0 : Arrow A (Arrow (MLSET_TYPE A) BOOL) mlset.member member_1_v_0 := by
  refine clA fun _ _ h1 => funA fun _ _ h2 => ?_
  mcf []
  all_goals rfl

theorem c_SetProg_insert_1_v_0 : Arrow A (Arrow (MLSET_TYPE A) (MLSET_TYPE A)) mlset.insert insert_1_v_0 := by
  refine clA fun _ _ h1 => funA fun _ _ h2 => ?_
  mcf []
  all_goals rfl

theorem c_SetProg_delete_1_v_0 [Nonempty α] :
    Arrow A (Arrow (MLSET_TYPE A) (MLSET_TYPE A)) mlset.delete delete_1_v_0 := by
  refine clA fun _ _ h1 => funA fun _ _ h2 => ?_
  mcf []
  all_goals rfl

theorem c_SetProg_union_1_v_0 :
    Arrow (MLSET_TYPE A) (Arrow (MLSET_TYPE A) (MLSET_TYPE A)) mlset.union union_1_v_0 := by
  refine clA fun _ _ h1 => funA fun _ _ h2 => ?_
  mcf []
  all_goals rfl

theorem unit_eqtype : EqualityType UNIT_TYPE := (EqualityType_NUM_BOOL (α := Unit) (β := Unit)).2.2.2.2.2.2.1

theorem c_SetProg_issubset_v : Arrow (MLSET_TYPE A) (Arrow (MLSET_TYPE A) BOOL) mlset.isSubset issubset_v := by
  refine clA fun s _ h1 => funA fun t _ h2 => ?_
  mcf [c_SetProg_issubmapof_v (A := A) (B := A) unit_eqtype]
  all_goals rfl

theorem c_SetProg_compare_1_v_0 :
    Arrow (MLSET_TYPE A) (Arrow (MLSET_TYPE A) ORDERING_TYPE) mlset.compare compare_1_v_0 := by
  refine clA fun s _ h1 => funA fun t _ h2 => ?_
  mcx_set h1
  mcx_set h2
  refine matV rfl rfl (matV rfl rfl ?_)
  refine congrE (T := ORDERING_TYPE) (x := balanced_map.compare s.cmp (fun _ _ => EQUAL) s.tree t.tree) ?_ rfl
  mcx [c_SetProg_compare_1_v (A := A) (B := A) (C := UNIT_TYPE) (D := UNIT_TYPE)]

theorem c_SetProg_all_1_v : Arrow (Arrow A BOOL) (Arrow (MLSET_TYPE A) BOOL) mlset.all all_1_v := by
  refine clA fun p _ h1 => funA fun s _ h2 => ?_
  mcx_set h2
  refine matV rfl rfl ?_
  refine congrE (T := BOOL) (x := balanced_map.every (fun x _ => p x) s.tree) ?_ rfl
  mcx [c_SetProg_every_1_v (A := A) (B := UNIT_TYPE)]

theorem c_SetProg_exists_1_v_0 : Arrow (Arrow A BOOL) (Arrow (MLSET_TYPE A) BOOL) mlset.exists exists_1_v_0 := by
  refine clA fun p _ h1 => funA fun s _ h2 => ?_
  mcx_set h2
  refine matV rfl rfl ?_
  refine congrE (T := BOOL) (x := balanced_map.exists (fun x _ => p x) s.tree) ?_ rfl
  mcx [c_SetProg_exists_1_v (A := A) (B := UNIT_TYPE)]

theorem c_SetProg_translate_1_v : Arrow (Arrow B A) (Arrow (Arrow A (Arrow A ORDERING_TYPE))
    (Arrow (MLSET_TYPE B) (MLSET_TYPE A))) mlset.translate translate_1_v := by
  refine clA fun f _ h1 => funA fun c _ h2 => funA fun s _ h3 => ?_
  mcx_set h3
  refine matV rfl rfl ?_
  refine congrE (T := MLSET_TYPE A) (x := mlset.mlset.Set c
    (balanced_map.foldrWithKey (fun k _ => balanced_map.insert c (f k) ()) Tip s.tree)) ?_ rfl
  mcx [c_SetProg_foldrwithkey_v (B := B) (C := UNIT_TYPE)]

theorem c_SetProg_map_1_v : Arrow (Arrow A A) (Arrow (MLSET_TYPE A) (MLSET_TYPE A)) mlset.map map_1_v := by
  refine clA fun _ _ h1 => funA fun _ _ h2 => ?_
  mcf []
  all_goals rfl

theorem c_SetProg_filter_1_v [Nonempty α] :
    Arrow (Arrow A BOOL) (Arrow (MLSET_TYPE A) (MLSET_TYPE A)) mlset.filter filter_1_v := by
  refine clA fun p _ h1 => funA fun s _ h2 => ?_
  mcx_set h2
  refine matV rfl rfl ?_
  refine congrE (T := MLSET_TYPE A) (x := mlset.mlset.Set s.cmp
    (balanced_map.filterWithKey (fun k _ => p k) s.tree)) ?_ rfl
  mcx [c_SetProg_filterwithkey_v (A := A) (B := UNIT_TYPE)]

theorem c_SetProg_fromlist_v_0 :
    Arrow (Arrow A (Arrow A ORDERING_TYPE)) (Arrow (LIST_TYPE A) (MLSET_TYPE A)) mlset.fromList fromlist_v_0 := by
  refine clA fun c _ h1 => funA fun l _ h2 => ?_
  refine congrE (T := MLSET_TYPE A) (x := mlset.mlset.Set c
    (FOLDL (fun t k => balanced_map.insert c k () t) Tip l)) ?_ rfl
  mcx [c_SetProg_foldl_1_v (A := A)]

theorem c_SetProg_tolist_v : Arrow (MLSET_TYPE A) (LIST_TYPE A) mlset.toList tolist_v := by
  refine clA fun s _ h1 => ?_
  mcx_set h1
  refine matV rfl rfl ?_
  refine congrE (T := LIST_TYPE A) (x := balanced_map.foldrWithKey (fun k _ xs => k :: xs) [] s.tree) ?_ rfl
  mcx [c_SetProg_foldrwithkey_v (B := A) (C := UNIT_TYPE)]

theorem c_SetProg_null_1_v_0 : Arrow (MLSET_TYPE A) BOOL mlset.null null_1_v_0 := by
  refine clA fun _ _ h1 => ?_
  mcf []
  all_goals rfl

theorem c_SetProg_size_1_v_0 : Arrow (MLSET_TYPE A) NUM mlset.size size_1_v_0 := by
  refine clA fun _ _ h1 => ?_
  mcf []
  all_goals rfl

theorem c_SetProg_fold_v : Arrow (Arrow B (Arrow A A)) (Arrow A (Arrow (MLSET_TYPE B) A)) mlset.fold fold_v := by
  refine clA fun f _ h1 => funA fun e _ h2 => funA fun s _ h3 => ?_
  mcx_set h3
  refine matV rfl rfl ?_
  refine congrE (T := A) (x := balanced_map.foldrWithKey (fun k _ => f k) e s.tree) ?_ rfl
  mcx [c_SetProg_foldrwithkey_v (B := B) (C := UNIT_TYPE)]

end Aux.MCUPartD
