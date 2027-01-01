import CakeML.Prelude.M21LibraryB
import CakeML.Compiler.Inference.InferCv
import CakeML.Compiler.Printing.TypeDecToPP
import CakeML.Semantics.Ast
import CakeML.Basis.Pure.Mlstring

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace typeDecToPP_cv
open HOL
open ast (Atapp Attup ast_t)
open mlstring (mlstring)

/- HOL4: (∀fixes v.
     (∀v0. v = Attup v0 ⇒ pp_of_ast_ts_pre fixes v0) ∧
     (∀v0 v1.
        v = Atapp v0 v1 ⇒
        ∀v. v = nsLookup fixes v1 ⇒
            (v = NONE ⇒ pp_of_ast_ts_pre fixes v0) ∧
            ∀v0'. v = SOME v0' ⇒ ∀v0''. v0' = SOME v0'' ⇒ pp_of_ast_ts_pre fixes v0) ⇒
     pp_of_ast_t_pre fixes v) ∧
  ∀fixes v. (∀v0 v1. v = v0::v1 ⇒ pp_of_ast_t_pre fixes v0 ∧ pp_of_ast_ts_pre fixes v1) ⇒ pp_of_ast_ts_pre fixes v -/
mutual
inductive pp_of_ast_t_pre : «namespace».namespace mlstring mlstring (Option («namespace».id mlstring mlstring)) → ast_t → Prop where
  | rule1 : ∀ (fixes : «namespace».namespace mlstring mlstring (Option («namespace».id mlstring mlstring))) (v : ast_t),
        (∀ (v0 : List ast_t), v = Attup v0 → pp_of_ast_ts_pre fixes v0) →
          (∀ (v0 : List ast_t) (v1 : «namespace».id mlstring mlstring),
              v = Atapp v0 v1 →
                ∀ (v : Option (Option («namespace».id mlstring mlstring))),
                  v = «namespace».nsLookup fixes v1 → v = none → pp_of_ast_ts_pre fixes v0) →
            (∀ (v0 : List ast_t) (v1 : «namespace».id mlstring mlstring),
                v = Atapp v0 v1 →
                  ∀ (v : Option (Option («namespace».id mlstring mlstring))),
                    v = «namespace».nsLookup fixes v1 →
                      ∀ (v0' : Option («namespace».id mlstring mlstring)),
                        v = some v0' →
                          ∀ (v0'' : «namespace».id mlstring mlstring), v0' = some v0'' → pp_of_ast_ts_pre fixes v0) →
              pp_of_ast_t_pre fixes v
inductive pp_of_ast_ts_pre : «namespace».namespace mlstring mlstring (Option («namespace».id mlstring mlstring)) → List ast_t → Prop where
  | rule2 : ∀ (fixes : «namespace».namespace mlstring mlstring (Option («namespace».id mlstring mlstring))) (v : List ast_t),
        (∀ (v0 : ast_t) (v1 : List ast_t), v = v0 :: v1 → pp_of_ast_t_pre fixes v0) →
          (∀ (v0 : ast_t) (v1 : List ast_t), v = v0 :: v1 → pp_of_ast_ts_pre fixes v1) → pp_of_ast_ts_pre fixes v
end

end typeDecToPP_cv
