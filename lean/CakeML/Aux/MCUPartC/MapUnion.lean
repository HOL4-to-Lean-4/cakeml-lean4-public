/-
  Auxiliary (part C of the saved certificates): certificates of `MapProg`, unions.
-/
import CakeML.Aux.MCUPartC.MapSplit

noncomputable section
open Classical
namespace Aux.MCUPartC
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog
open ml_translator hiding Eq And
open std_prelude MapProg
open balanced_map (Tree Bin Tip)

variable {α β γ δ : Type}

theorem c_MapProg_hedgeunion_v (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (Arrow a (Arrow a ORDERING_TYPE)) (Arrow (OPTION_TYPE a) (Arrow (OPTION_TYPE a)
      (Arrow (BALANCED_MAP_TYPE a b) (Arrow (BALANCED_MAP_TYPE a b) (BALANCED_MAP_TYPE a b)))))
      balanced_map.hedgeUnion hedgeunion_v := by
  unfold hedgeunion_v
  refine recA5 (fun _ _ _ s _ => sizeOf s) rfl rfl ?_
  mc [] <;> simp_all [balanced_map.hedgeUnion, balanced_map.hedge]

theorem c_MapProg_hedgeunionwithkey_v (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (Arrow a (Arrow a ORDERING_TYPE)) (Arrow (Arrow a (Arrow b (Arrow b b)))
      (Arrow (OPTION_TYPE a) (Arrow (OPTION_TYPE a) (Arrow (BALANCED_MAP_TYPE a b)
      (Arrow (BALANCED_MAP_TYPE a b) (BALANCED_MAP_TYPE a b))))))
      balanced_map.hedgeUnionWithKey hedgeunionwithkey_v := by
  unfold hedgeunionwithkey_v
  refine recA6 (fun _ _ _ _ s _ => sizeOf s) rfl rfl ?_
  mc_core [pairProj, @matOpt β β b b]
  all_goals simp only [] at *
  all_goals subst_vars
  all_goals first
    | rfl
    | (simp <;> omega)
    | (simp only [balanced_map.hedgeUnionWithKey, balanced_map.hedge]; done)
    | (simp only [balanced_map.hedgeUnionWithKey, balanced_map.hedge]
       (try rw [if_neg (by simp)]) <;> congr 1 <;> (generalize balanced_map.lookup _ _ _ = o; cases o <;> rfl))

theorem c_MapProg_union_v (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (Arrow a (Arrow a ORDERING_TYPE)) (Arrow (BALANCED_MAP_TYPE a b)
      (Arrow (BALANCED_MAP_TYPE a b) (BALANCED_MAP_TYPE a b))) balanced_map.union union_v := by
  mc [] <;> simp [balanced_map.union, balanced_map.hedgeUnion, balanced_map.hedge]

theorem c_MapProg_unionwithkey_v (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (Arrow a (Arrow a ORDERING_TYPE)) (Arrow (Arrow a (Arrow b (Arrow b b))) (Arrow (BALANCED_MAP_TYPE a b)
      (Arrow (BALANCED_MAP_TYPE a b) (BALANCED_MAP_TYPE a b)))) balanced_map.unionWithKey unionwithkey_v := by
  mc_core [pairProj] <;> simp_all [balanced_map.unionWithKey, balanced_map.hedgeUnionWithKey, balanced_map.hedge]

theorem c_MapProg_unionwith_v (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (Arrow a (Arrow a ORDERING_TYPE)) (Arrow (Arrow b (Arrow b b)) (Arrow (BALANCED_MAP_TYPE a b)
      (Arrow (BALANCED_MAP_TYPE a b) (BALANCED_MAP_TYPE a b)))) balanced_map.unionWith unionwith_v := by
  mc [c_MapProg_unionwithkey_v a b]

end Aux.MCUPartC
