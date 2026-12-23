import CakeML.Translator.MlModuleDemo
import CakeML.Aux.M7PartE.Cert

open Classical
noncomputable section

namespace ml_module_demo

open HOL semanticPrimitives
open ml_translator hiding Eq And

/- HOL4: ⊢ EVEN_TYPE zero zero_v -/
theorem zero_v_thm :
    EVEN_TYPE zero zero_v := by exact ⟨_, rfl, rfl⟩

/- HOL4: ⊢ EVEN_TYPE two two_v -/
theorem two_v_thm :
    EVEN_TYPE two two_v := by exact ⟨_, rfl, rfl⟩

/- HOL4: ⊢ (EVEN_TYPE --> EVEN_TYPE --> EVEN_TYPE) add add_v -/
theorem add_v_thm :
    Arrow EVEN_TYPE (Arrow EVEN_TYPE EVEN_TYPE) add add_v := by
  open Aux.M7PartE in
  refine clA fun x u1 h1 => funA fun y u2 h2 => ?_
  obtain ⟨m⟩ := x
  obtain ⟨n⟩ := y
  obtain ⟨w1, rfl, hw1⟩ := h1
  obtain ⟨w2, rfl, hw2⟩ := h2
  refine matV rfl rfl (matV rfl rfl (con1 rfl (numAdd (varE rfl hw1) (varE rfl hw2)) ?_))
  exact fun w hw => ⟨w, rfl, hw⟩

end ml_module_demo
