import CakeML.Compiler.Backend.DataToWord
import CakeML.Prelude.M16Library

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace from_dataProg
open HOL
open asm (arch_width arch_width_bits)
open data_to_word (config)

/- HOL4: ∀v12 v9 v14 v13 v16 v15 v10 v11.
    data_to_word_assign_boundscheckbyte_side v12 v9 v14 v13 v16 v15 v10 v11 ⇔ arch_width_bits v12.arch_width ≠ 0 -/
def data_to_word_assign_boundscheckbyte_side (v12 : config) (v9 : Nat) (v14 : Nat) (v13 : Nat) (v16 : Option (spt Unit)) (v15 : Prop) (v10 : Nat) (v11 : Nat) : Prop :=
  ¬arch_width_bits (data_to_word.recordtype.config.seldef.arch_width v12) = 0

/- HOL4: ∀v5 v9 v7 v6 v8 v10 v4.
    data_to_word_assign_boundscheckblock_side v5 v9 v7 v6 v8 v10 v4 ⇔ arch_width_bits v5.arch_width ≠ 0 -/
def data_to_word_assign_boundscheckblock_side (v5 : config) (v9 : Nat) (v7 : Nat) (v6 : Nat) (v8 : Option (spt Unit)) (v10 : Nat) (v4 : Nat) : Prop :=
  ¬arch_width_bits (data_to_word.recordtype.config.seldef.arch_width v5) = 0

/- HOL4: ∀v7 v11 v9 v8 v10 v5 v6.
    data_to_word_assign_boundscheckbit_side v7 v11 v9 v8 v10 v5 v6 ⇔ arch_width_bits v7.arch_width ≠ 0 -/
def data_to_word_assign_boundscheckbit_side (v7 : config) (v11 : Nat) (v9 : Nat) (v8 : Nat) (v10 : Option (spt Unit)) (v5 : Nat) (v6 : Nat) : Prop :=
  ¬arch_width_bits (data_to_word.recordtype.config.seldef.arch_width v7) = 0

/- HOL4: ∀v5 v9 v7 v6 v8 v10 v4.
    data_to_word_assign_boundscheckarray_side v5 v9 v7 v6 v8 v10 v4 ⇔ arch_width_bits v5.arch_width ≠ 0 -/
def data_to_word_assign_boundscheckarray_side (v5 : config) (v9 : Nat) (v7 : Nat) (v6 : Nat) (v8 : Option (spt Unit)) (v10 : Nat) (v4 : Nat) : Prop :=
  ¬arch_width_bits (data_to_word.recordtype.config.seldef.arch_width v5) = 0

end from_dataProg

namespace from_dataProg
open HOL
open ast (Ror shift)

/- HOL4: ∀v2 v4 v5 v3. data_to_word_shiftvar_side v2 v4 v5 v3 ⇔ v4 = Ror ∧ ¬(v3 < v2) ⇒ v2 ≠ 0 -/
def data_to_word_shiftvar_side (v2 : Nat) (v4 : shift) (v5 : Nat) (v3 : Nat) : Prop :=
  v4 = Ror ∧ ¬v3 < v2 → ¬v2 = 0

end from_dataProg

namespace from_dataProg
open HOL
open asm (arch_width arch_width_bits)
open ast (Ror shift)
open data_to_word (config)

/- HOL4: b ≠ [] ∧ x ⇔ if b = [] then F else x -/
theorem NOT_NIL_AND_LEMMA {α : Type} (b : List α) (x : Prop) : (¬b = [] ∧ x) = if b = [] then False else x := by
  by_cases h : b = [] <;> simp [h]

/- HOL4: ∀bits sh v n. data_to_word_shiftvar_side bits sh v n ⇔ bits ≠ 0 ∨ sh ≠ Ror -/
theorem data_to_word_shiftvar_side_thm (bits : Nat) (sh : shift) (v : Nat) (n : Nat) :
    data_to_word_shiftvar_side bits sh v n = (¬bits = 0 ∨ ¬sh = Ror) := by
  by_cases h : bits = 0
  · subst bits
    simp [data_to_word_shiftvar_side]
  · simp [data_to_word_shiftvar_side, h]

/- HOL4: arch_width_bits aw ≠ 0 -/
theorem arch_width_bits_nonzero (aw : arch_width) : ¬arch_width_bits aw = 0 := by
  cases aw <;> decide

/- HOL4: ∀v12 v9 v14 v13 v16 v15 v10 v11. data_to_word_assign_boundscheckbyte_side v12 v9 v14 v13 v16 v15 v10 v11 -/
theorem data_to_word_assign_boundscheckbyte_side_total (v12 : config) (v9 : Nat) (v14 : Nat) (v13 : Nat) (v16 : Option (spt Unit)) (v15 : Prop) (v10 : Nat) (v11 : Nat) :
    data_to_word_assign_boundscheckbyte_side v12 v9 v14 v13 v16 v15 v10 v11 := by
  exact arch_width_bits_nonzero (data_to_word.recordtype.config.seldef.arch_width v12)

/- HOL4: ∀v5 v9 v7 v6 v8 v10 v4. data_to_word_assign_boundscheckblock_side v5 v9 v7 v6 v8 v10 v4 -/
theorem data_to_word_assign_boundscheckblock_side_total (v5 : config) (v9 : Nat) (v7 : Nat) (v6 : Nat) (v8 : Option (spt Unit)) (v10 : Nat) (v4 : Nat) :
    data_to_word_assign_boundscheckblock_side v5 v9 v7 v6 v8 v10 v4 := by
  exact arch_width_bits_nonzero (data_to_word.recordtype.config.seldef.arch_width v5)

/- HOL4: ∀v7 v11 v9 v8 v10 v5 v6. data_to_word_assign_boundscheckbit_side v7 v11 v9 v8 v10 v5 v6 -/
theorem data_to_word_assign_boundscheckbit_side_total (v7 : config) (v11 : Nat) (v9 : Nat) (v8 : Nat) (v10 : Option (spt Unit)) (v5 : Nat) (v6 : Nat) :
    data_to_word_assign_boundscheckbit_side v7 v11 v9 v8 v10 v5 v6 := by
  exact arch_width_bits_nonzero (data_to_word.recordtype.config.seldef.arch_width v7)

/- HOL4: ∀v5 v9 v7 v6 v8 v10 v4. data_to_word_assign_boundscheckarray_side v5 v9 v7 v6 v8 v10 v4 -/
theorem data_to_word_assign_boundscheckarray_side_total (v5 : config) (v9 : Nat) (v7 : Nat) (v6 : Nat) (v8 : Option (spt Unit)) (v10 : Nat) (v4 : Nat) :
    data_to_word_assign_boundscheckarray_side v5 v9 v7 v6 v8 v10 v4 := by
  exact arch_width_bits_nonzero (data_to_word.recordtype.config.seldef.arch_width v5)

end from_dataProg
