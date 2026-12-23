/-
  Auxiliary (part D): the certificate of `balanceL` of `SetProg`.
-/
import CakeML.Aux.MCUPartD.TreeBase

noncomputable section
open Classical
namespace Aux.MCUPartD
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog std_prelude
open ml_translator hiding Eq And
open Aux.M7PartE
open MapProg (BALANCED_MAP_TYPE)
open SetProg
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {α β : Type} {A : α → v → Prop} {B : β → v → Prop}

theorem c_SetProg_balancel_v :
    Arrow A (Arrow B (Arrow (BALANCED_MAP_TYPE A B) (Arrow (BALANCED_MAP_TYPE A B) (BALANCED_MAP_TYPE A B))))
      balanced_map.balanceL balancel_v := by
  refine clA fun _ _ h1 => funA fun _ _ h2 => funA fun _ _ h3 => funA fun _ _ h4 => ?_
  mcf []
  all_goals try simp [balanced_map.balanceL, balanced_map.bin, balanced_map.size, balanced_map.singleton, *]
  all_goals first | omega | (split <;> simp_all)

end Aux.MCUPartD
