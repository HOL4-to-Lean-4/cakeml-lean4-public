import CakeML.Prelude.M21LibraryB
import CakeML.Compiler.Inference.InferCv
import CakeML.Compiler.Printing.TypeDecToPPCvDefs
import CakeML.Compiler.Printing.AddPrintVals
import CakeML.Semantics.Ast
import CakeML.Compiler.Inference.Infer
import CakeML.Compiler.Inference.InferT
import CakeML.Basis.Pure.Mlstring
import CakeML.Compiler.Printing.TypeDecToPP
import CakeML.Semantics.TypeSystem

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace addPrintVals_cv
open HOL
open addPrintVals (inf_t_to_ast_t_mono strip_tapp_fun type_names)
open ast (ast_t)
open infer (inf_env)
open infer_t (Infer_Tapp infer_t)
open mlstring (mlstring)
open sptree (lookup)
open typeDecToPP (pp_prefix)
open typeSystem (Tfn_num Ttup_num)

/- HOL4: ∀ienv id nm.
    (∀v. v = nsLookup ienv.inf_v (pp_prefix nm) ⇒
         ∀v0.
           v = SOME v0 ⇒ ∀v0' v1. v0 = (v0',v1) ⇒ ∀v. v = strip_tapp_fun v1 ⇒ ∀v0 v1. v = (v0,v1) ⇒ ¬NULL v0 ⇒ v0 ≠ []) ⇒
    tn_current_pre ienv id nm -/
inductive tn_current_pre : inf_env → Nat → «namespace».id mlstring mlstring → Prop where
  | rule1 : ∀ (ienv : inf_env) (id : Nat) (nm : «namespace».id mlstring mlstring),
        (∀ (v : Option (Nat × infer_t)),
            v = «namespace».nsLookup (inf_env.inf_v ienv) (pp_prefix nm) →
              ∀ (v0 : Nat × infer_t),
                v = some v0 →
                  ∀ (v0' : Nat) (v1 : infer_t),
                    v0 = (v0', v1) →
                      ∀ (v : List infer_t × infer_t),
                        v = strip_tapp_fun v1 → ∀ (v0 : List infer_t) (v1 : infer_t), v = (v0, v1) → ¬NULL v0 → ¬v0 = []) →
          tn_current_pre ienv id nm

/- HOL4: ∀tn ti.
    (∀v. v = lookup ti tn.id_map ⇒ ∀v0. v = SOME v0 ⇒ ∀v0' v1. v0 = v0'::v1 ⇒ v0'::v1 ≠ []) ⇒ type_con_name_pre tn ti -/
inductive type_con_name_pre : type_names → Nat → Prop where
  | rule1 : ∀ (tn : type_names) (ti : Nat),
        (∀ (v : Option (List («namespace».id mlstring mlstring))),
            v = lookup ti (type_names.id_map tn) →
              ∀ (v0 : List («namespace».id mlstring mlstring)),
                v = some v0 →
                  ∀ (v0' : «namespace».id mlstring mlstring) (v1 : List («namespace».id mlstring mlstring)),
                    v0 = v0' :: v1 → ¬v0' :: v1 = []) →
          type_con_name_pre tn ti

/- HOL4: (∀tn v.
     (∀v0 v1.
        v = Infer_Tapp v0 v1 ⇒
        (v1 = Tfn_num ⇒
         ∀v0' v1.
           v0 = v0'::v1 ⇒
           ∀v0'' v1'. v1 = v0''::v1' ⇒ v1' = [] ⇒ inf_type_to_string_pre tn v0' ∧ inf_type_to_string_pre tn v0'') ∧
        (v1 ≠ Tfn_num ⇒
         (v1 = Ttup_num ⇒
          ∀v0' v1.
            v0 = v0'::v1 ⇒
            (v1 = [] ⇒ inf_type_to_string_pre tn v0') ∧ ∀v0' v1'. v1 = v0'::v1' ⇒ inf_type_to_string_list_pre tn v0) ∧
         (v1 ≠ Ttup_num ⇒
          ∀v0' v1'.
            v0 = v0'::v1' ⇒
            (v1' = [] ⇒ inf_type_to_string_pre tn v0') ∧ ∀v0' v1''. v1' = v0'::v1'' ⇒ inf_type_to_string_list_pre tn v0))) ⇒
     inf_type_to_string_pre tn v) ∧
  ∀tn v.
    (∀v0 v1. v = v0::v1 ⇒ inf_type_to_string_pre tn v0 ∧ inf_type_to_string_list_pre tn v1) ⇒
    inf_type_to_string_list_pre tn v -/
mutual
inductive inf_type_to_string_pre : type_names → infer_t → Prop where
  | rule1 : ∀ (tn : type_names) (v : infer_t),
        (∀ (v0 : List infer_t) (v1 : Nat),
            v = Infer_Tapp v0 v1 →
              v1 = Tfn_num →
                ∀ (v0' : infer_t) (v1 : List infer_t),
                  v0 = v0' :: v1 →
                    ∀ (v0'' : infer_t) (v1' : List infer_t), v1 = v0'' :: v1' → v1' = [] → inf_type_to_string_pre tn v0') →
          (∀ (v0 : List infer_t) (v1 : Nat),
              v = Infer_Tapp v0 v1 →
                v1 = Tfn_num →
                  ∀ (v0' : infer_t) (v1 : List infer_t),
                    v0 = v0' :: v1 →
                      ∀ (v0'' : infer_t) (v1' : List infer_t),
                        v1 = v0'' :: v1' → v1' = [] → inf_type_to_string_pre tn v0'') →
            (∀ (v0 : List infer_t) (v1 : Nat),
                v = Infer_Tapp v0 v1 →
                  ¬v1 = Tfn_num →
                    v1 = Ttup_num →
                      ∀ (v0' : infer_t) (v1 : List infer_t), v0 = v0' :: v1 → v1 = [] → inf_type_to_string_pre tn v0') →
              (∀ (v0 : List infer_t) (v1 : Nat),
                  v = Infer_Tapp v0 v1 →
                    ¬v1 = Tfn_num →
                      v1 = Ttup_num →
                        ∀ (v0' : infer_t) (v1 : List infer_t),
                          v0 = v0' :: v1 →
                            ∀ (v0' : infer_t) (v1' : List infer_t), v1 = v0' :: v1' → inf_type_to_string_list_pre tn v0) →
                (∀ (v0 : List infer_t) (v1 : Nat),
                    v = Infer_Tapp v0 v1 →
                      ¬v1 = Tfn_num →
                        ¬v1 = Ttup_num →
                          ∀ (v0' : infer_t) (v1' : List infer_t),
                            v0 = v0' :: v1' → v1' = [] → inf_type_to_string_pre tn v0') →
                  (∀ (v0 : List infer_t) (v1 : Nat),
                      v = Infer_Tapp v0 v1 →
                        ¬v1 = Tfn_num →
                          ¬v1 = Ttup_num →
                            ∀ (v0' : infer_t) (v1' : List infer_t),
                              v0 = v0' :: v1' →
                                ∀ (v0' : infer_t) (v1'' : List infer_t),
                                  v1' = v0' :: v1'' → inf_type_to_string_list_pre tn v0) →
                    inf_type_to_string_pre tn v
inductive inf_type_to_string_list_pre : type_names → List infer_t → Prop where
  | rule2 : ∀ (tn : type_names) (v : List infer_t),
        (∀ (v0 : infer_t) (v1 : List infer_t), v = v0 :: v1 → inf_type_to_string_pre tn v0) →
          (∀ (v0 : infer_t) (v1 : List infer_t), v = v0 :: v1 → inf_type_to_string_list_pre tn v1) →
            inf_type_to_string_list_pre tn v
end

/- HOL4: (∀ienv tn v.
     (∀v0 v1. v = Infer_Tapp v0 v1 ⇒ inf_t_to_ast_t_mono_map_pre ienv tn v0) ⇒ inf_t_to_ast_t_mono_pre ienv tn v) ∧
  ∀ienv tn v.
    (∀v0 v1.
       v = v0::v1 ⇒
       inf_t_to_ast_t_mono_pre ienv tn v0 ∧
       ∀v. v = inf_t_to_ast_t_mono ienv tn v0 ⇒ ∀v0. v = SOME v0 ⇒ inf_t_to_ast_t_mono_map_pre ienv tn v1) ⇒
    inf_t_to_ast_t_mono_map_pre ienv tn v -/
mutual
inductive inf_t_to_ast_t_mono_pre : inf_env → type_names → infer_t → Prop where
  | rule1 : ∀ (ienv : inf_env) (tn : type_names) (v : infer_t),
        (∀ (v0 : List infer_t) (v1 : Nat), v = Infer_Tapp v0 v1 → inf_t_to_ast_t_mono_map_pre ienv tn v0) →
          inf_t_to_ast_t_mono_pre ienv tn v
inductive inf_t_to_ast_t_mono_map_pre : inf_env → type_names → List infer_t → Prop where
  | rule2 : ∀ (ienv : inf_env) (tn : type_names) (v : List infer_t),
        (∀ (v0 : infer_t) (v1 : List infer_t), v = v0 :: v1 → inf_t_to_ast_t_mono_pre ienv tn v0) →
          (∀ (v0 : infer_t) (v1 : List infer_t),
              v = v0 :: v1 →
                ∀ (v : Option ast_t),
                  v = inf_t_to_ast_t_mono ienv tn v0 →
                    ∀ (v0 : ast_t), v = some v0 → inf_t_to_ast_t_mono_map_pre ienv tn v1) →
            inf_t_to_ast_t_mono_map_pre ienv tn v
end

end addPrintVals_cv
