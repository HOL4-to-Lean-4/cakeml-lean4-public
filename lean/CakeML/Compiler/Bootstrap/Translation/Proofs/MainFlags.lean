import CakeML.Compiler.Bootstrap.Translation.CompilerMainProgDefs
import CakeML.Compiler.Bootstrap.Translation.Proofs.FromWordProgThms1
import CakeML.Compiler.Bootstrap.Translation.Proofs.FromWordProgThms2
import CakeML.Compiler.Bootstrap.Translation.Proofs.FromWordProgThms3
import CakeML.Basis.ListProgSaved
import CakeML.Aux.MCUPartA.Rules
import CakeML.Aux.MCUPartC.Rules

noncomputable section
open Classical

/-! Two functions of compiler_mainProg that read the command line; the main program calls them. Proved by AI. -/
namespace MainFacts
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open from_wordProg (compiler_common_find_str_v_thm)
open HOL mlstring ast «namespace» semanticPrimitives ml_prog
open compiler_mainProg
open compiler_common (find_str)
open Aux.M7PartE Aux.MCUPartA
open std_prelude
open ml_translator hiding Eq And


theorem compiler_mainprog_has_repl_flag_v_thm :
    Arrow (LIST_TYPE STRING_TYPE) BOOL has_repl_flag compiler_mainprog_has_repl_flag_v := by
  refine clA fun cl u h => ?_
  exact orG
    (apE (apE (varE rfl (arr2 (ListProg.member_v_thm STRING_TYPE eqString))) (strE _)) (varE rfl h))
    (fun _ => apE (apE (varE rfl (arr2 (ListProg.member_v_thm STRING_TYPE eqString))) (strE _)) (varE rfl h))

theorem eqHost : EqualityType COMPILER_MAINPROG_COMPILER_HOST_TYPE := by
  refine ⟨?_, ?_, ?_⟩
  · intro x u hx
    cases x <;> simp only [COMPILER_MAINPROG_COMPILER_HOST_TYPE] at hx <;> subst hx <;>
      simp [ml_translator.no_closures]
  · rintro x u y w ⟨hx, hy⟩
    cases x <;> cases y <;> simp only [COMPILER_MAINPROG_COMPILER_HOST_TYPE] at hx hy <;> subst hx hy <;>
      simp
  · rintro x u y w ⟨hx, hy⟩
    cases x <;> cases y <;> simp only [COMPILER_MAINPROG_COMPILER_HOST_TYPE] at hx hy <;> subst hx hy <;>
      simp [ml_translator.types_match, ml_translator.types_match_list, ctor_same_type, same_type]

theorem compiler_mainprog_host_args_v_thm :
    Arrow COMPILER_MAINPROG_COMPILER_HOST_TYPE (Arrow (LIST_TYPE STRING_TYPE) (LIST_TYPE STRING_TYPE))
      host_args compiler_mainprog_host_args_v := by
  refine clA fun host u h => funA fun cl w g => ?_
  unfold host_args
  refine ifD
    (andG (polyEq eqHost (varE rfl h) (con0 rfl rfl)) (fun _ =>
      polyEq (Aux.MCUPartC.eqty_OPTION_TYPE eqString)
        (apE (apE (varE rfl (arr2 compiler_common_find_str_v_thm)) (strE _)) (varE rfl g))
        (Aux.MCUPartA.noneE rfl)))
    (fun _ => consE rfl (strE _) (varE rfl g)) (fun _ => varE rfl g)

end MainFacts
