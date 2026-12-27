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

/- HOL4: ASM_ASM_CONFIG_TYPE mips_config mips_config_v -/
/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
def mips_config_v : v := (HOL.Aux.specPick fun x => ASM_ASM_CONFIG_TYPE mips_config x).val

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

/- HOL4: ASM_ASM_CONFIG_TYPE mips_config mips_config_v -/
theorem mips_config_v_thm : ASM_ASM_CONFIG_TYPE mips_config mips_config_v := by
  obtain ⟨enc, he⟩ := Aux.M16PartZ.encClosure
  obtain ⟨imm, hi⟩ := Aux.M16PartZ.immClosure
  unfold mips_config_v
  apply (HOL.Aux.specPick (ASM_ASM_CONFIG_TYPE mips_config)).property
  simp only [ASM_ASM_CONFIG_TYPE, mips_config]
  repeat' first | apply Exists.intro | apply And.intro | rfl
  · exact he
  · exact hi

end mipsProg
