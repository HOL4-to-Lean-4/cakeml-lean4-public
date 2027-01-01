import CakeML.Prelude.M22Library
import CakeML.Compiler.Encoders.Ag32.Ag32Target
import CakeML.Compiler.Encoders.Ag32.Ag32
import CakeML.Compiler.Encoders.Asm.AsmProps
import CakeML.Compiler.Encoders.Asm.AsmSem
import CakeML.Misc.Misc
import CakeML.Replay.EncoderProofsB3
import CakeML.Replay.LoadProofs

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace ag32_targetProof
set_option autoImplicit false
open HOL
open ag32 (Decode Encode Next Run ag32_state funcT funcT2num instruction num2funcT num2shiftT shiftT shiftT2num)
open ag32_target (ag32_encode1 ag32_target)
open asmProps (all_pcs encoder_correct target target_ok target_state_rel)
open asmSem (asm_state)
open misc (bytes_in_memory)
open set_sep (fun2set)

/- HOL4: ∀w s state a b c d.
    target_state_rel ag32_target s state ∧ bytes_in_memory s.pc [a; b; c; d] s.mem s.mem_domain ⇒
    aligned 2 state.PC ∧ state.MEM state.PC = a ∧ state.MEM (state.PC + 1w) = b ∧ state.MEM (state.PC + 2w) = c ∧ state.MEM (state.PC + 3w) = d ∧
    state.PC + 3w ∈ s.mem_domain ∧ state.PC + 2w ∈ s.mem_domain ∧ state.PC + 1w ∈ s.mem_domain ∧ state.PC ∈ s.mem_domain -/
theorem bytes_in_memory_thm {α : Type} [Nonempty α] (w : α) (s : asm_state (Fin 32)) (state : ag32_state) (a : word (Fin 8)) (b : word (Fin 8)) (c : word (Fin 8)) (d : word (Fin 8)) :
    target_state_rel ag32_target s state ∧
        bytes_in_memory (asm_state.pc s) [a, b, c, d] (asm_state.mem s) (asm_state.mem_domain s) →
      aligned 2 (ag32_state.PC state) ∧
        ag32_state.MEM state (ag32_state.PC state) = a ∧
          ag32_state.MEM state (word_add (ag32_state.PC state) (n2w 1)) = b ∧
            ag32_state.MEM state (word_add (ag32_state.PC state) (n2w 2)) = c ∧
              ag32_state.MEM state (word_add (ag32_state.PC state) (n2w 3)) = d ∧
                IN (word_add (ag32_state.PC state) (n2w 3)) (asm_state.mem_domain s) ∧
                  IN (word_add (ag32_state.PC state) (n2w 2)) (asm_state.mem_domain s) ∧
                    IN (word_add (ag32_state.PC state) (n2w 1)) (asm_state.mem_domain s) ∧
                      IN (ag32_state.PC state) (asm_state.mem_domain s) := by replayed

/- HOL4: ∀w s state a b c d.
    target_state_rel ag32_target s state ∧ bytes_in_memory (s.pc + w) [a; b; c; d] s.mem s.mem_domain ⇒
    state.MEM (state.PC + w) = a ∧ state.MEM (state.PC + w + 1w) = b ∧ state.MEM (state.PC + w + 2w) = c ∧ state.MEM (state.PC + w + 3w) = d ∧
    state.PC + w + 3w ∈ s.mem_domain ∧ state.PC + w + 2w ∈ s.mem_domain ∧ state.PC + w + 1w ∈ s.mem_domain ∧ state.PC + w ∈ s.mem_domain -/
theorem bytes_in_memory_thm2 (w : word (Fin 32)) (s : asm_state (Fin 32)) (state : ag32_state) (a : word (Fin 8)) (b : word (Fin 8)) (c : word (Fin 8)) (d : word (Fin 8)) :
    target_state_rel ag32_target s state ∧
        bytes_in_memory (word_add (asm_state.pc s) w) [a, b, c, d] (asm_state.mem s) (asm_state.mem_domain s) →
      ag32_state.MEM state (word_add (ag32_state.PC state) w) = a ∧
        ag32_state.MEM state (word_add (word_add (ag32_state.PC state) w) (n2w 1)) = b ∧
          ag32_state.MEM state (word_add (word_add (ag32_state.PC state) w) (n2w 2)) = c ∧
            ag32_state.MEM state (word_add (word_add (ag32_state.PC state) w) (n2w 3)) = d ∧
              IN (word_add (word_add (ag32_state.PC state) w) (n2w 3)) (asm_state.mem_domain s) ∧
                IN (word_add (word_add (ag32_state.PC state) w) (n2w 2)) (asm_state.mem_domain s) ∧
                  IN (word_add (word_add (ag32_state.PC state) w) (n2w 1)) (asm_state.mem_domain s) ∧
                    IN (word_add (ag32_state.PC state) w) (asm_state.mem_domain s) := by replayed

/- HOL4: ∀w. 4294967296 ≤ w2n w + 4294967295 ⇔ w ≠ 0w -/
theorem add_carry_lem (w : word (Fin 32)) : (4294967296 ≤ w2n w + 4294967295) = ¬w = n2w 0 := by replayed

/- HOL4: ∀a b. n2w (w2n a + (w2n b + 1)) = a + b + 1w -/
theorem add_carry_lem2 {α : Type} [Nonempty α] (a : word α) (b : word α) :
    n2w (w2n a + (w2n b + 1)) = word_add (word_add a b) (n2w 1) := by replayed

/- HOL4: ∀n. n < 32 ⇒ w2n (sw2sw (n2w n)) = n -/
theorem shift_lem (n : Nat) : n < 32 → w2n (sw2sw (n2w n : word (Fin 6)) : word (Fin 32)) = n := by replayed

/- HOL4: ∀a b. n2w (w2n a * w2n b DIV 4294967296) = (63 >< 32) (w2w a * w2w b) -/
theorem long_mul_lem (a : word (Fin 32)) (b : word (Fin 32)) :
    (n2w (w2n a * w2n b / (4294967296 : Nat)) : word (Fin 32)) =
      word_extract 63 32 (word_mul (w2w a) (w2w b) : word (Fin 64)) := by replayed

/- HOL4: ∀c. aligned 2 c ⇒ (31 >< 2) c @@ 0w = c -/
theorem load_lem2 (c : word (Fin 32)) :
    aligned 2 c → word_concat (word_extract 31 2 c : word (Fin 30)) (n2w 0 : word (Fin 2)) = c := by replayed

/- HOL4: ∀i. -32 ≤ i ∧ i < 32 ⇒ -32w ≤ i2w i ∧ i2w i < 32w -/
theorem imm6_lem (i : Int) :
    -int_of_num 32 ≤ i ∧ i < int_of_num 32 →
      word_le (word_2comp (n2w 32) : word (Fin 32)) (i2w i) ∧ word_lt (i2w i : word (Fin 32)) (n2w 32) := by replayed

/- HOL4: ∀i. -8388607 ≤ i ∧ i < 8388607 ⇒ -0x7FFFFFw ≤ i2w i ∧ i2w i < 0x7FFFFFw -/
theorem imm23_lem (i : Int) :
    -int_of_num 8388607 ≤ i ∧ i < int_of_num 8388607 →
      word_le (word_2comp (n2w 8388607) : word (Fin 32)) (i2w i) ∧ word_lt (i2w i : word (Fin 32)) (n2w 8388607) := by replayed

/- HOL4: ∀i. LENGTH (ag32_encode1 i) = 4 ∧ ag32_encode1 i ≠ [] -/
theorem length_ag32_encode (i : instruction) : LENGTH (ag32_encode1 i) = 4 ∧ ¬ag32_encode1 i = [] := by replayed

/- HOL4: target_ok ag32_target -/
theorem ag32_target_ok : target_ok ag32_target := by replayed

/- HOL4: ∀a. aligned 2 a ⇒ (31 >< 2) a @@ 0w = a -/
theorem aligned_pc (a : word (Fin 32)) :
    aligned 2 a → word_concat (word_extract 31 2 a : word (Fin 30)) (n2w 0 : word (Fin 2)) = a := by replayed

/- HOL4: ∀w. (31 >< 24) w @@ (23 >< 16) w @@ (15 >< 8) w @@ (7 >< 0) w = w -/
theorem concat_bytes (w : word (Fin 32)) :
    word_concat (word_extract 31 24 w : word (Fin 8))
        (word_concat (word_extract 23 16 w : word (Fin 8))
            (word_concat (word_extract 15 8 w : word (Fin 8)) (word_extract 7 0 w : word (Fin 8)) : word (Fin 16)) :
          word (Fin 24)) =
      w := by replayed

/- HOL4: ∀func. num2funcT (w2n (v2w [BIT 3 (funcT2num func); BIT 2 (funcT2num func); BIT 1 (funcT2num func); BIT 0 (funcT2num func)])) = func -/
theorem funcT_thm (func : funcT) :
    num2funcT
        (w2n
          (v2w [BIT 3 (funcT2num func), BIT 2 (funcT2num func), BIT 1 (funcT2num func), BIT 0 (funcT2num func)] :
            word (Fin 4))) =
      func := by replayed

/- HOL4: ∀shiftOp.
    num2shiftT (w2n ((1 >< 0) (v2w [BIT 3 (shiftT2num shiftOp); BIT 2 (shiftT2num shiftOp); BIT 1 (shiftT2num shiftOp); BIT 0 (shiftT2num shiftOp)]))) = shiftOp -/
theorem shiftT_thm (shiftOp : shiftT) :
    num2shiftT
        (w2n
          (word_extract 1 0
              (v2w
                  [BIT 3 (shiftT2num shiftOp), BIT 2 (shiftT2num shiftOp), BIT 1 (shiftT2num shiftOp),
                    BIT 0 (shiftT2num shiftOp)] :
                word (Fin 4)) :
            word (Fin 2))) =
      shiftOp := by replayed

/- HOL4: ∀i. Decode (Encode i) = i -/
theorem Decode_Encode (i : instruction) : Decode (Encode i) = i := by replayed

/- HOL4: ∀i ms.
    ms.MEM ms.PC = (7 >< 0) (Encode i) ∧ ms.MEM (ms.PC + 1w) = (15 >< 8) (Encode i) ∧ ms.MEM (ms.PC + 2w) = (23 >< 16) (Encode i) ∧
    ms.MEM (ms.PC + 3w) = (31 >< 24) (Encode i) ∧ aligned 2 ms.PC ⇒
    Next ms = Run i ms -/
theorem ag32_run (i : instruction) (ms : ag32_state) :
    ag32_state.MEM ms (ag32_state.PC ms) = word_extract 7 0 (Encode i) ∧
        ag32_state.MEM ms (word_add (ag32_state.PC ms) (n2w 1)) = word_extract 15 8 (Encode i) ∧
          ag32_state.MEM ms (word_add (ag32_state.PC ms) (n2w 2)) = word_extract 23 16 (Encode i) ∧
            ag32_state.MEM ms (word_add (ag32_state.PC ms) (n2w 3)) = word_extract 31 24 (Encode i) ∧
              aligned 2 (ag32_state.PC ms) →
      Next ms = Run i ms := by replayed

/- HOL4: 4 int_divides i ⇒ aligned 2 (i2w i) -/
theorem aligned_i2w (i : Int) : int_divides (int_of_num 4) i → aligned 2 (i2w i : word (Fin 32)) := by replayed

/- HOL4: ∀env a xs m dm.
    bytes_in_memory a xs m dm ∧ (∀i ms'. fun2set ((env i ms').MEM,dm) = fun2set (ms'.MEM,dm)) ⇒
    ∀i ms' pc. pc ∈ all_pcs (LENGTH xs) a 0 ⇒ (env i ms').MEM pc = ms'.MEM pc -/
theorem bytes_in_memory_IMP_all_pcs_MEM (env : Nat → ag32_state → ag32_state) (a : word (Fin 32)) (xs : List (word (Fin 8))) (m : word (Fin 32) → word (Fin 8)) (dm : word (Fin 32) → Prop) :
    (bytes_in_memory a xs m dm ∧
        ∀ (i : Nat) (ms' : ag32_state), fun2set (ag32_state.MEM (env i ms'), dm) = fun2set (ag32_state.MEM ms', dm)) →
      ∀ (i : Nat) (ms' : ag32_state) (pc : word (Fin 32)),
        IN pc (all_pcs (LENGTH xs) a 0) → ag32_state.MEM (env i ms') pc = ag32_state.MEM ms' pc := by replayed

/- HOL4: encoder_correct ag32_target -/
theorem ag32_encoder_correct : encoder_correct ag32_target := by replayed

end ag32_targetProof
