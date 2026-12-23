/-
  Auxiliary (part D): certificates of the functions of `OptionProg`.
-/
import CakeML.Aux.MCUPartD.Tactic
import CakeML.Basis.OptionProg

noncomputable section
open Classical
namespace Aux.MCUPartD
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog std_prelude OptionProg
open ml_translator hiding Eq And
open Aux.M7PartE
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {α β γ : Type} {A : α → v → Prop} {B : β → v → Prop} {C : γ → v → Prop}

theorem the_cert (x : α) : Ap (OPTION_TYPE A (some x)) (A x) the_v := by
  refine clE fun u h => ?_
  obtain ⟨w, rfl, hw⟩ := h
  mcf []

theorem c_OptionProg_the_v [Nonempty α] {x : Option α} (h : IS_SOME x) : Ap (OPTION_TYPE A x) (A (THE x)) the_v := by
  cases x with
  | none => exact h.elim
  | some x => exact the_cert x

theorem c_OptionProg_option_map_v :
    Arrow (Arrow A B) (Arrow (OPTION_TYPE A) (OPTION_TYPE B)) OPTION_MAP option_map_v := by
  refine clA fun _ _ h1 => funA fun _ _ h2 => ?_
  mcf []
  all_goals rfl

theorem c_OptionProg_option_join_v :
    Arrow (OPTION_TYPE (OPTION_TYPE A)) (OPTION_TYPE A) OPTION_JOIN option_join_v := by
  refine clA fun _ _ h1 => ?_
  mcf []
  all_goals rfl

theorem c_OptionProg_mappartial_v :
    Arrow (Arrow B (OPTION_TYPE A)) (Arrow (OPTION_TYPE B) (OPTION_TYPE A)) mloption.mapPartial mappartial_v := by
  refine clA fun _ _ h1 => funA fun _ _ h2 => ?_
  mcf []
  all_goals rfl

theorem c_OptionProg_is_some_v : Arrow (OPTION_TYPE A) BOOL IS_SOME is_some_v := by
  refine clA fun _ _ h1 => ?_
  mcf []
  all_goals rfl

theorem c_OptionProg_is_none_v : Arrow (OPTION_TYPE A) BOOL IS_NONE is_none_v := by
  refine clA fun _ _ h1 => ?_
  mcf []
  all_goals rfl

theorem c_OptionProg_getopt_v : Arrow (OPTION_TYPE A) (Arrow A A) mloption.getOpt getopt_v := by
  refine clA fun _ _ h1 => funA fun _ _ h2 => ?_
  mcf []
  all_goals rfl

theorem c_OptionProg_filter_v :
    Arrow (Arrow A BOOL) (Arrow A (OPTION_TYPE A)) mloption.filter filter_v := by
  refine clA fun _ _ h1 => funA fun _ _ h2 => ?_
  mcf []
  · exact (if_pos (by assumption)).symm
  · exact (if_neg (by assumption)).symm

theorem c_OptionProg_composepartial_v :
    Arrow (Arrow B (OPTION_TYPE A)) (Arrow (Arrow C (OPTION_TYPE B)) (Arrow C (OPTION_TYPE A)))
      mloption.composePartial composepartial_v := by
  refine clA fun _ _ h1 => funA fun _ _ h2 => funA fun _ _ h3 => ?_
  mcf []
  all_goals simp [mloption.composePartial, *]

theorem c_OptionProg_compose_v :
    Arrow (Arrow B A) (Arrow (Arrow C (OPTION_TYPE B)) (Arrow C (OPTION_TYPE A)))
      mloption.compose compose_v := by
  refine clA fun _ _ h1 => funA fun _ _ h2 => funA fun _ _ h3 => ?_
  mcf []
  all_goals simp [mloption.compose, *]

theorem c_OptionProg_compare_v :
    Arrow (Arrow A (Arrow B ORDERING_TYPE)) (Arrow (OPTION_TYPE A) (Arrow (OPTION_TYPE B) ORDERING_TYPE))
      mloption.compare compare_v := by
  refine clA fun _ _ h1 => funA fun _ _ h2 => funA fun _ _ h3 => ?_
  mcf []
  all_goals rfl

theorem c_OptionProg_option_map2_v :
    Arrow (Arrow B (Arrow C A)) (Arrow (OPTION_TYPE B) (Arrow (OPTION_TYPE C) (OPTION_TYPE A)))
      OPTION_MAP2 option_map2_v := by
  refine clA fun f u1 h1 => funA fun o u2 h2 => funA fun q u3 h3 => ?_
  refine ifE (p := IS_SOME o ∧ IS_SOME q) (by mcx []) (fun h => ?_) (fun h => ?_)
  · cases o with
    | none => exact h.1.elim
    | some x =>
      cases q with
      | none => exact h.2.elim
      | some y => mcx [the_cert x, the_cert y]
  · have e : OPTION_MAP2 f o q = none := by
      cases o <;> cases q <;> simp_all [OPTION_MAP2, IS_SOME]
    rw [e]
    mcx []

end Aux.MCUPartD
