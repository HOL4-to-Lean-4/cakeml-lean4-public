import CakeML.L3MachineCode.Arm.Model.Arm

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace arm7Prog
open HOL
open arm (MachineCode)

/- HOL4: b ≠ [] ∧ x ⇔ if b = [] then F else x -/
theorem NOT_NIL_AND_LEMMA {α : Type} (b : List α) (x : Prop) : (¬b = [] ∧ x) = if b = [] then False else x := by
  by_cases h : b = [] <;> simp [h]

/- HOL4: v2w [P] = if P then 1w else 0w -/
theorem v2w_rw {α : Type} (P : Prop) : (v2w [P] : word α) = if P then n2w 1 else n2w 0 := by
  by_cases h : P <;> simp [v2w, h]

/- HOL4: ∀a. ¬a = -1w ⊕ a -/
theorem notw {α : Type} (a : word α) : word_1comp a = word_xor (word_2comp (n2w 1)) a := by
  change ~~~a = -1#(dimindex α) ^^^ a
  simp [BitVec.neg_one_eq_allOnes]

/- HOL4: (case if P then ARM c else BadCode d of ARM w => f w | BadCode w' => g w' | Thumb w'' => h w'' | Thumb2 w'³' => i w'³' | ThumbEE w'⁴' => j w'⁴') =
  if P then f c else g d -/
theorem if_ARM_BadCode {α : Type} (P : Prop) (c : word (Fin 32)) (d : List char) (f : word (Fin 32) → α) (g : List char → α) (h : word (Fin 16) → α) (i : word (Fin 16) × word (Fin 16) → α) (j : word (Fin 16) → α) :
    (match if P then MachineCode.ARM c else MachineCode.BadCode d with
      | .ARM w => f w
      | .BadCode w' => g w'
      | .Thumb w'' => h w''
      | .Thumb2 w''' => i w'''
      | .ThumbEE w'''' => j w'''') =
      if P then f c else g d := by
  by_cases hP : P <;> simp [hP]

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

end arm7Prog
