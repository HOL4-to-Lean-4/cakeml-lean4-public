import CakeML.Prelude.M23Library
import CakeML.Compiler.Scheme.SchemeValuesDefs
import CakeML.Prelude.SemanticsSizes
import CakeML.Hol4.Facts
import CakeML.Hol4.Lists

noncomputable section
open Classical
set_option linter.unusedVariables false

open scoped Hol4
set_option maxHeartbeats 4000000
set_option Elab.async false  -- the commands keep notes about the proof they are in
hol4_ancestors scheme_values
set_option hol4.v2 true
set_option hol4.v3 true

namespace scheme_values
set_option autoImplicit false
open HOL

/- HOL4: (∀a0 a1. v_size (Pair a0 a1) = 1 + (v_size a0 + v_size a1)) ∧ (∀a0. v_size (Num a0) = 1) ∧
  (∀a0. v_size (Bool a0) = 1 + bool_size a0) ∧ (∀a0. v_size (Word a0) = 1 + string_size a0) ∧ v_size Nil = 0 -/
theorem v_size_def :
    (∀ (a0 a1 : v), v_size (v.Pair a0 a1) = 1 + (v_size a0 + v_size a1)) ∧
      (∀ (a0 : Int), v_size (v.Num a0) = 1) ∧
        (∀ (a0 : Prop), v_size (v.Bool a0) = 1 + bool_size a0) ∧
          (∀ (a0 : List char), v_size (v.Word a0) = 1 + list_size char_size a0) ∧ v_size v.Nil = 0 := by
  simp [v_size]

end scheme_values
