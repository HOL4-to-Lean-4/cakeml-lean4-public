import CakeML.Compiler.Bootstrap.Translation.CompilerMainProgDefs

/-! Constants that milestone 25 uses first and that lie outside its own scripts: `sum$SUM_REL` of the HOL4 library, and `COMPILER_MAINPROG_COMPILER_HOST_v`, which `compiler_mainProg` defines. Written by a program and compared with HOL4 by the kernel. -/
noncomputable section
open Classical
set_option linter.unusedVariables false

namespace sum
open HOL

/- HOL4: (∀R1 R2 x ab. (R1 +++ R2) (INL x) ab ⇔ ISL ab ∧ R1 x (OUTL ab)) ∧
  ∀R1 R2 y ab. (R1 +++ R2) (INR y) ab ⇔ ISR ab ∧ R2 y (OUTR ab) -/
def SUM_REL {α γ β δ : Type} [Nonempty γ] [Nonempty δ] : (α → γ → Prop) → (β → δ → Prop) → α ⊕ β → γ ⊕ δ → Prop
  | R1, R2, Sum.inl x, ab => ISL ab ∧ R1 x (OUTL ab)
  | R1, R2, Sum.inr y, ab => ISR ab ∧ R2 y (OUTR ab)

end sum


namespace compiler_mainProg
open HOL
open mlstring (implode mlstring)
open semanticPrimitives (Conv TypeStamp stamp v)

/- HOL4: COMPILER_MAINPROG_COMPILER_HOST_v HostArm8 = Conv (SOME (TypeStamp «Hostarm8» 187 1)) [] ∧
  COMPILER_MAINPROG_COMPILER_HOST_v HostX64 = Conv (SOME (TypeStamp «Hostx64» 187 0)) [] -/
def COMPILER_MAINPROG_COMPILER_HOST_v : compiler_host → v
  | compiler_host.HostArm8 => Conv (some (TypeStamp (implode (lit "Hostarm8")) 187 1)) []
  | compiler_host.HostX64 => Conv (some (TypeStamp (implode (lit "Hostx64")) 187 0)) []

end compiler_mainProg
