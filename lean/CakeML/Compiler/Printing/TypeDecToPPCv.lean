import CakeML.Prelude.M21LibraryB
import CakeML.Compiler.Printing.TypeDecToPPCvDefs
import CakeML.Compiler.Inference.InferCv
import CakeML.Compiler.Printing.TypeDecToPP
import CakeML.Semantics.Ast
import CakeML.Basis.Pure.Mlstring

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace typeDecToPP_cv
open HOL
open ast (ast_t)
open mlstring (mlstring)

mutual
theorem pp_t (fixes : «namespace».namespace mlstring mlstring (Option («namespace».id mlstring mlstring))) (v : ast_t) :
    pp_of_ast_t_pre fixes v :=
  .rule1 _ _ (fun ts _ => pp_ts fixes ts) (fun ts _ _ _ _ _ => pp_ts fixes ts) (fun ts _ _ _ _ _ _ _ _ => pp_ts fixes ts)
termination_by sizeOf v
decreasing_by all_goals subst_vars; simp; try omega

theorem pp_ts (fixes : «namespace».namespace mlstring mlstring (Option («namespace».id mlstring mlstring))) (v : List ast_t) :
    pp_of_ast_ts_pre fixes v :=
  .rule2 _ _ (fun t _ _ => pp_t fixes t) (fun _ ts _ => pp_ts fixes ts)
termination_by sizeOf v
decreasing_by all_goals subst_vars; simp; try omega
end

/- HOL4: (∀fixes v. pp_of_ast_t_pre fixes v) ∧ ∀fixes v. pp_of_ast_ts_pre fixes v -/
theorem pp_of_ast_t_pre_thm :
    (∀ (fixes : «namespace».namespace mlstring mlstring (Option («namespace».id mlstring mlstring))) (v : ast_t),
        pp_of_ast_t_pre fixes v) ∧
      ∀ (fixes : «namespace».namespace mlstring mlstring (Option («namespace».id mlstring mlstring))) (v : List ast_t),
        pp_of_ast_ts_pre fixes v := ⟨pp_t, pp_ts⟩

end typeDecToPP_cv
