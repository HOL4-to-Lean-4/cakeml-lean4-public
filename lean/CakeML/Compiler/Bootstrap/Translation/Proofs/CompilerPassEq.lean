import CakeML.Compiler.Bootstrap.Translation.Ag32Prog
/-! CakeML's equality test decides equality of the values that stand for an architecture. -/
namespace ag32Prog
open ml_translator
theorem EqualityType_ASM_ARCHITECTURE_TYPE : EqualityType ASM_ARCHITECTURE_TYPE := by
  refine ⟨?_, ?_, ?_⟩
  · intro x u h; cases x <;> cases h <;> simp [no_closures]
  · rintro x u y w ⟨h, k⟩; cases x <;> cases y <;> cases h <;> cases k <;> simp
  · rintro x u y w ⟨h, k⟩; cases x <;> cases y <;> cases h <;> cases k <;> simp [types_match, types_match_list, semanticPrimitives.ctor_same_type, semanticPrimitives.same_type]
end ag32Prog
