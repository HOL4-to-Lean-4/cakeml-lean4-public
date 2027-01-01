import CakeML.Prelude.M21LibraryB
import CakeML.Compiler.Printing.AddPrintValsCvDefs
import CakeML.Compiler.Inference.InferCv
import CakeML.Compiler.Printing.TypeDecToPPCv
import CakeML.Compiler.Printing.AddPrintVals
import CakeML.Compiler.Inference.Infer
import CakeML.Compiler.Inference.InferT
import CakeML.Basis.Pure.Mlstring

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace addPrintVals_cv
open HOL
open addPrintVals (type_names)
open infer (inf_env)
open infer_t (infer_t)
open mlstring (mlstring)

/- HOL4: ∀ienv id nm. tn_current_pre ienv id nm -/
theorem tn_current_pre_thm (ienv : inf_env) (id : Nat) (nm : «namespace».id mlstring mlstring) :
    tn_current_pre ienv id nm :=
  .rule1 _ _ _ fun _ _ _ _ _ _ _ _ _ _ _ _ h => fun e => h (e ▸ trivial)

mutual
theorem mono_t (ienv : inf_env) (tn : type_names) (v : infer_t) : inf_t_to_ast_t_mono_pre ienv tn v :=
  .rule1 _ _ _ fun ts _ _ => mono_ts ienv tn ts
termination_by sizeOf v
decreasing_by all_goals subst_vars; simp; try omega

theorem mono_ts (ienv : inf_env) (tn : type_names) (v : List infer_t) : inf_t_to_ast_t_mono_map_pre ienv tn v :=
  .rule2 _ _ _ (fun t _ _ => mono_t ienv tn t) (fun _ ts _ _ _ _ _ => mono_ts ienv tn ts)
termination_by sizeOf v
decreasing_by all_goals subst_vars; simp; try omega
end

/- HOL4: (∀ienv tn v. inf_t_to_ast_t_mono_pre ienv tn v) ∧ ∀ienv tn v. inf_t_to_ast_t_mono_map_pre ienv tn v -/
theorem inf_t_to_ast_t_mono_pre_thm :
    (∀ (ienv : inf_env) (tn : type_names) (v : infer_t), inf_t_to_ast_t_mono_pre ienv tn v) ∧
      ∀ (ienv : inf_env) (tn : type_names) (v : List infer_t), inf_t_to_ast_t_mono_map_pre ienv tn v := ⟨mono_t, mono_ts⟩

/- HOL4: ∀tn ti. type_con_name_pre tn ti -/
theorem type_con_name_pre_thm (tn : type_names) (ti : Nat) : type_con_name_pre tn ti :=
  .rule1 _ _ fun _ _ _ _ _ _ _ => List.cons_ne_nil _ _

mutual
theorem string_t (tn : type_names) (v : infer_t) : inf_type_to_string_pre tn v := by
  constructor <;> intros <;> first | exact string_t tn _ | exact string_ts tn _
termination_by sizeOf v
decreasing_by all_goals subst_vars; simp; try omega

theorem string_ts (tn : type_names) (v : List infer_t) : inf_type_to_string_list_pre tn v :=
  .rule2 _ _ (fun t _ _ => string_t tn t) (fun _ ts _ => string_ts tn ts)
termination_by sizeOf v
decreasing_by all_goals subst_vars; simp; try omega
end

/- HOL4: (∀tn v. inf_type_to_string_pre tn v) ∧ ∀tn v. inf_type_to_string_list_pre tn v -/
theorem inf_type_to_string_pre_thm :
    (∀ (tn : type_names) (v : infer_t), inf_type_to_string_pre tn v) ∧
      ∀ (tn : type_names) (v : List infer_t), inf_type_to_string_list_pre tn v := ⟨string_t, string_ts⟩

end addPrintVals_cv
