import CakeML.Compiler.Bootstrap.Translation.Ag32Prog
import CakeML.Compiler.Encoders.Riscv.RiscvTarget
import CakeML.Aux.M16PartY.Config

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace riscvProg
open HOL
open ag32Prog (ASM_ASM_CONFIG_TYPE)
open asm (asm_config)
open riscv_target (riscv_config)
open semanticPrimitives (v)

/- HOL4: ASM_ASM_CONFIG_TYPE riscv_config riscv_config_v -/
/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
def riscv_config_v : v := (HOL.Aux.specPick fun x => ASM_ASM_CONFIG_TYPE riscv_config x).val

end riscvProg

namespace riscvProg
open HOL
open ag32Prog (ASM_ASM_CONFIG_TYPE)
open asm (asm_config)
open riscv_target (riscv_config)
open semanticPrimitives (v)

/- HOL4: b ≠ [] ∧ x ⇔ if b = [] then F else x -/
theorem NOT_NIL_AND_LEMMA {α : Type} (b : List α) (x : Prop) : (¬b = [] ∧ x) = if b = [] then False else x := by
  by_cases h : b = [] <;> simp [h]

/- HOL4: v2w [P] = if P then 1w else 0w -/
theorem v2w_rw {α : Type} (P : Prop) : (v2w [P] : word α) = if P then n2w 1 else n2w 0 := by
  by_cases h : P <;> simp [v2w, h]

/- HOL4: ∀i. Num i = Num (ABS i) -/
theorem Num_shift_abs (i : Int) : Num i = Num (ABS i) := by
  unfold Num
  congr 1
  funext n
  apply propext
  unfold ABS
  repeat' split
  all_goals omega

/- HOL4: ∀a. ¬w2w a = -1w ⊕ w2w a -/
theorem notw2w {β α : Type} (a : word α) :
    (word_1comp (w2w a) : word β) = word_xor (word_2comp (n2w 1)) (w2w a) := by
  change ~~~(w2w a : word β) = (-1 : BitVec (dimindex β)) ^^^ w2w a
  have h : (-1 : BitVec (dimindex β)) = BitVec.allOnes _ := BitVec.neg_one_eq_allOnes
  rw [h]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [hi]

/- HOL4: (if w2w (c ⋙ m && 1w) = 1w then 1w else 0w) && 1w = w2w (c ⋙ m && 1w) -/
theorem if_eq1w (c : word (Fin 64)) (m : Nat) :
    (word_and (if (w2w (word_and (word_lsr c m) (n2w 1)) : word (Fin 20)) = n2w 1 then n2w 1 else n2w 0) (n2w 1) :
        word (Fin 1)) =
      w2w (word_and (word_lsr c m) (n2w 1)) := by
  have h : (word_and (word_lsr c m) (n2w 1)).toNat ≤ 1 := by
    rw [word_and, BitVec.toNat_and]
    exact Nat.le_trans Nat.and_le_right (Nat.mod_le _ _)
  unfold w2w n2w w2n word_and word_lsr word
  rw [Aux.dimindex_fin 1 (by decide), Aux.dimindex_fin 20 (by decide)]
  have hh : (word_and (word_lsr c m) (n2w 1)).toNat = 0 ∨
      (word_and (word_lsr c m) (n2w 1)).toNat = 1 := by omega
  unfold word_and word_lsr n2w word at hh
  rcases hh with h0 | h1
  · rw [h0]; decide
  · rw [h1]; decide

/- HOL4: ASM_ASM_CONFIG_TYPE riscv_config riscv_config_v -/
theorem riscv_config_v_thm : ASM_ASM_CONFIG_TYPE riscv_config riscv_config_v := by
  exact (HOL.Aux.specPick (fun x => ASM_ASM_CONFIG_TYPE riscv_config x)).property
    Aux.M16PartY.configExists

end riscvProg
