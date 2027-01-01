import CakeML.Compiler.Bootstrap.Translation.Ag32Prog
import CakeML.Compiler.Encoders.Mips.MipsTarget
import CakeML.Aux.M16PartZ.MipsValue

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace mipsProg
open HOL
open ag32Prog (ASM_ASM_CONFIG_TYPE)
open asm (asm_config)
open mips_target (mips_config)
open semanticPrimitives (v)

end mipsProg

namespace mipsProg
open HOL
open ag32Prog (ASM_ASM_CONFIG_TYPE)
open asm (asm_config)
open mips_target (mips_config)
open semanticPrimitives (v)

/- HOL4: b ≠ [] ∧ x ⇔ if b = [] then F else x -/
theorem NOT_NIL_AND_LEMMA {α : Type} (b : List α) (x : Prop) : (¬b = [] ∧ x) = if b = [] then False else x := by
  by_cases h : b = [] <;> simp [h]

/- HOL4: ∀i. Num i = Num (ABS i) -/
theorem Num_shift_abs (i : Int) : Num i = Num (ABS i) := by
  unfold ABS
  split
  · rename_i h
    unfold Num
    simp only [if_neg (show ¬0 ≤ i by omega), if_pos (show 0 ≤ -i by omega)]
    apply congrArg Classical.epsilon
    funext n
    apply propext
    omega
  · rfl


end mipsProg
