import CakeML.Prelude.M22Library
import CakeML.Compiler.Encoders.Mips.MipsTarget
import CakeML.Compiler.Encoders.Asm.AsmSigned
import CakeML.Compiler.Encoders.Asm.AsmProps
import CakeML.Compiler.Encoders.Asm.AsmSem
import CakeML.L3MachineCode.Mips.Model.Mips
import CakeML.Misc.Misc
import CakeML.Replay.EncoderProofsF27
import CakeML.Replay.LoadProofs

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace mips_targetProof
set_option autoImplicit false
open HOL
open asmProps (encoder_correct target target_ok target_state_rel)
open asmSem (asm_state)
open mips (CP0 ConfigRegister FCSR StatusRegister exception instruction mips_state)
open mips_target (mips_encode mips_reg_ok mips_target)
open misc (bytes_in_memory)

/- HOL4:  []
∀w s state a b c d.
    target_state_rel mips_target s state ∧ bytes_in_memory s.pc [a; b; c; d] s.mem s.mem_domain ⇒
    state.exception = NoException ∧ state.CP0.Config.BE ∧ ¬state.CP0.Status.RE ∧ state.CP0.Status.CU1 ∧ state.fcsr.ABS2008 ∧ ¬state.fcsr.FS ∧
    state.fcsr.RM = 0w ∧ ¬state.exceptionSignalled ∧ state.BranchDelay = NONE ∧ state.BranchTo = NONE ∧ (1 >< 0) state.PC = 0w ∧ aligned 2 state.PC ∧
    state.MEM state.PC = a ∧ state.MEM (state.PC + 1w) = b ∧ state.MEM (state.PC + 2w) = c ∧ state.MEM (state.PC + 3w) = d ∧ state.PC + 3w ∈ s.mem_domain ∧
    state.PC + 2w ∈ s.mem_domain ∧ state.PC + 1w ∈ s.mem_domain ∧ state.PC ∈ s.mem_domain -/
theorem bytes_in_memory_thm {α : Type} [Nonempty α] (w : α) (s : asm_state (Fin 64)) (state : mips_state) (a : word (Fin 8)) (b : word (Fin 8)) (c : word (Fin 8)) (d : word (Fin 8)) :
    target_state_rel mips_target s state ∧
        bytes_in_memory (asm_state.pc s) [a, b, c, d] (asm_state.mem s) (asm_state.mem_domain s) →
      mips_state.exception state = exception.NoException ∧
        ConfigRegister.BE (CP0.Config (mips_state.CP0 state)) ∧
          ¬StatusRegister.RE (CP0.Status (mips_state.CP0 state)) ∧
            StatusRegister.CU1 (CP0.Status (mips_state.CP0 state)) ∧
              FCSR.ABS2008 (mips_state.fcsr state) ∧
                ¬FCSR.FS (mips_state.fcsr state) ∧
                  FCSR.RM (mips_state.fcsr state) = n2w 0 ∧
                    ¬mips_state.exceptionSignalled state ∧
                      mips_state.BranchDelay state = none ∧
                        mips_state.BranchTo state = none ∧
                          (word_extract 1 0 (mips_state.PC state) : word (Fin 2)) = n2w 0 ∧
                            aligned 2 (mips_state.PC state) ∧
                              mips_state.MEM state (mips_state.PC state) = a ∧
                                mips_state.MEM state (word_add (mips_state.PC state) (n2w 1)) = b ∧
                                  mips_state.MEM state (word_add (mips_state.PC state) (n2w 2)) = c ∧
                                    mips_state.MEM state (word_add (mips_state.PC state) (n2w 3)) = d ∧
                                      IN (word_add (mips_state.PC state) (n2w 3)) (asm_state.mem_domain s) ∧
                                        IN (word_add (mips_state.PC state) (n2w 2)) (asm_state.mem_domain s) ∧
                                          IN (word_add (mips_state.PC state) (n2w 1)) (asm_state.mem_domain s) ∧
                                            IN (mips_state.PC state) (asm_state.mem_domain s) := by replayed

/- HOL4:  []
∀w s state a b c d.
    target_state_rel mips_target s state ∧ bytes_in_memory (s.pc + w) [a; b; c; d] s.mem s.mem_domain ⇒
    state.MEM (state.PC + w) = a ∧ state.MEM (state.PC + w + 1w) = b ∧ state.MEM (state.PC + w + 2w) = c ∧ state.MEM (state.PC + w + 3w) = d ∧
    state.PC + w + 3w ∈ s.mem_domain ∧ state.PC + w + 2w ∈ s.mem_domain ∧ state.PC + w + 1w ∈ s.mem_domain ∧ state.PC + w ∈ s.mem_domain -/
theorem bytes_in_memory_thm2 (w : word (Fin 64)) (s : asm_state (Fin 64)) (state : mips_state) (a : word (Fin 8)) (b : word (Fin 8)) (c : word (Fin 8)) (d : word (Fin 8)) :
    target_state_rel mips_target s state ∧
        bytes_in_memory (word_add (asm_state.pc s) w) [a, b, c, d] (asm_state.mem s) (asm_state.mem_domain s) →
      mips_state.MEM state (word_add (mips_state.PC state) w) = a ∧
        mips_state.MEM state (word_add (word_add (mips_state.PC state) w) (n2w 1)) = b ∧
          mips_state.MEM state (word_add (word_add (mips_state.PC state) w) (n2w 2)) = c ∧
            mips_state.MEM state (word_add (word_add (mips_state.PC state) w) (n2w 3)) = d ∧
              IN (word_add (word_add (mips_state.PC state) w) (n2w 3)) (asm_state.mem_domain s) ∧
                IN (word_add (word_add (mips_state.PC state) w) (n2w 2)) (asm_state.mem_domain s) ∧
                  IN (word_add (word_add (mips_state.PC state) w) (n2w 1)) (asm_state.mem_domain s) ∧
                    IN (word_add (mips_state.PC state) w) (asm_state.mem_domain s) := by replayed

/- HOL4:  [] ∀s state. target_state_rel mips_target s state ⇒ ∀n. n < 32 ∧ mips_reg_ok n ⇒ s.regs n = state.gpr (n2w n) ∧ n ≠ 0 ∧ n2w n ≠ 1w ∧ n2w n ≠ 30w -/
theorem lem5 (s : asm_state (Fin 64)) (state : mips_state) :
    target_state_rel mips_target s state →
      ∀ (n : Nat),
        n < 32 ∧ mips_reg_ok n →
          asm_state.regs s n = mips_state.gpr state (n2w n) ∧
            ¬n = 0 ∧ ¬(n2w n : word (Fin 5)) = n2w 1 ∧ ¬(n2w n : word (Fin 5)) = n2w 30 := by replayed

/- HOL4:  [] (∀c. aligned 3 c ⇒ (2 >< 0) c = 0w) ∧ ∀c. aligned 2 c ⇒ (1 >< 0) c = 0w -/
theorem lem7 :
    (∀ (c : word (Fin 64)), aligned 3 c → (word_extract 2 0 c : word (Fin 3)) = n2w 0) ∧
      ∀ (c : word (Fin 64)), aligned 2 c → (word_extract 1 0 c : word (Fin 2)) = n2w 0 := by replayed

/- HOL4:  [] ∀i. -32768 ≤ i ∧ i ≤ 32767 ⇒ 0xFFFFFFFFFFFF8000w ≤ i2w i ∧ i2w i ≤ 32767w ∧ (-32768 < i ⇒ 0xFFFFFFFFFFFF8000w < i2w i) -/
theorem imm16s_lem (i : Int) :
    -int_of_num 32768 ≤ i ∧ i ≤ int_of_num 32767 →
      word_le (n2w 18446744073709518848 : word (Fin 64)) (i2w i) ∧
        word_le (i2w i : word (Fin 64)) (n2w 32767) ∧
          (-int_of_num 32768 < i → word_lt (n2w 18446744073709518848 : word (Fin 64)) (i2w i)) := by replayed

/- HOL4:  [] ∀i. 0 ≤ i ∧ i ≤ 65535 ⇒ 0w ≤ i2w i ∧ i2w i ≤ 65535w -/
theorem imm16u_lem (i : Int) :
    int_of_num 0 ≤ i ∧ i ≤ int_of_num 65535 →
      word_le (n2w 0 : word (Fin 64)) (i2w i) ∧ word_le (i2w i : word (Fin 64)) (n2w 65535) := by replayed

/- HOL4:  [] (if b then 1w else 0w) = v2w [x] ‖ v2w [y] ⇔ (b ⇔ x ∨ y) -/
theorem adc_lem1 (b : Prop) (x : Prop) (y : Prop) :
    ((if b then n2w 1 else n2w 0 : word (Fin 64)) = word_or (v2w [x]) (v2w [y])) = (b = (x ∨ y)) := by replayed

/- HOL4:  []
∀r2 r3.
    (18446744073709551616 ≤ w2n r2 + w2n r3 + 1 ⇔ 0x10000000000000000w ≤₊ w2w r2 + w2w r3 + 1w) ∧
    (18446744073709551616 ≤ w2n r2 + w2n r3 ⇔ 0x10000000000000000w ≤₊ w2w r2 + w2w r3) -/
theorem adc_lem2 (r2 : word (Fin 64)) (r3 : word (Fin 64)) :
    (18446744073709551616 ≤ w2n r2 + w2n r3 + (1 : Nat)) =
        word_ls (n2w 18446744073709551616 : word (Fin 65)) (word_add (word_add (w2w r2) (w2w r3)) (n2w 1)) ∧
      (18446744073709551616 ≤ w2n r2 + w2n r3) =
        word_ls (n2w 18446744073709551616 : word (Fin 65)) (word_add (w2w r2) (w2w r3)) := by replayed

/- HOL4:  [] ∀a b. (63 >< 0) (w2w a * w2w b) = a * b -/
theorem mul_long1 (a : word (Fin 64)) (b : word (Fin 64)) :
    word_extract 63 0 (word_mul (w2w a) (w2w b) : word (Fin 128)) = word_mul a b := by replayed

/- HOL4:  [] ∀a b. n2w (w2n a * w2n b DIV 18446744073709551616) = (127 >< 64) (w2w a * w2w b) -/
theorem mul_long2 (a : word (Fin 64)) (b : word (Fin 64)) :
    (n2w (w2n a * w2n b / (18446744073709551616 : Nat)) : word (Fin 64)) =
      word_extract 127 64 (word_mul (w2w a) (w2w b) : word (Fin 128)) := by replayed

/- HOL4:  [] ∀w n. n < 64 ⇒ w ≪ (64 − n) ‖ w ⋙ n = w ⇄ n -/
theorem ror (w : word (Fin 64)) (n : Nat) :
    n < 64 → word_or (word_lsl w (64 - n)) (word_lsr w n) = word_ror w n := by replayed

/- HOL4:  [] ∀i w. w2i w = i ⇒ -9223372036854775808 ≤ i ∧ i ≤ 9223372036854775807 -/
theorem fp_to_int_lem (i : Int) (w : word (Fin 64)) :
    w2i w = i → -int_of_num 9223372036854775808 ≤ i ∧ i ≤ int_of_num 9223372036854775807 := by replayed

/- HOL4:  [] ∀i. LENGTH (mips_encode i) = 4 -/
theorem length_mips_encode (i : instruction) : LENGTH (mips_encode i) = 4 := by replayed

/- HOL4:  [] ∀l. LENGTH (LIST_BIND l mips_encode) = 4 * LENGTH l -/
theorem length_mips_enc (l : List instruction) : LENGTH (LIST_BIND l mips_encode) = 4 * LENGTH l := by replayed

/- HOL4:  [] -2147483636 ≤ i ∧ i ≤ 2147483655 ⇒ w2i (i2w i) = i -/
theorem offset_i2w_signed (i : Int) :
    -int_of_num 2147483636 ≤ i ∧ i ≤ int_of_num 2147483655 → w2i (i2w i : word (Fin 64)) = i := by replayed

/- HOL4:  [] target_ok mips_target -/
theorem mips_target_ok : target_ok mips_target := by replayed

/- HOL4: w <₊ 64w ⇒ (5 >< 0) w = w2w w -/
theorem word_extract_6 (w : word (Fin 64)) :
    word_lo w (n2w 64) → (word_extract 5 0 w : word (Fin 6)) = w2w w := by replayed

/- HOL4:  []
rq < 32 ∧ rr < 32 ∧ rq ≠ rr ∧ (∀i. i < 32 ∧ mips_reg_ok i ⇒ src i = dst (n2w i)) ⇒
  ∀i. i < 32 ∧ mips_reg_ok i ⇒ src⦇rq ↦ quotient; rr ↦ remainder⦈ i = dst⦇n2w rr ↦ remainder; n2w rq ↦ quotient⦈ (n2w i) -/
theorem register_pair_update_64 (rq : Nat) (rr : Nat) (src : Nat → word (Fin 64)) (dst : word (Fin 5) → word (Fin 64)) (quotient : word (Fin 64)) (remainder : word (Fin 64)) :
    (rq < 32 ∧ rr < 32 ∧ ¬rq = rr ∧ ∀ (i : Nat), i < 32 ∧ mips_reg_ok i → src i = dst (n2w i)) →
      ∀ (i : Nat),
        i < 32 ∧ mips_reg_ok i →
          UPDATE rq quotient (UPDATE rr remainder src) i =
            UPDATE (n2w rr) remainder (UPDATE (n2w rq) quotient dst) (n2w i) := by replayed

/- HOL4:  [] v2w [(a * b) ≫ 63 ⊕ (127 >< 64) (sw2sw a * sw2sw b) ≠ 0w] = if w2i (a * b) ≠ w2i a * w2i b then 1w else 0w -/
theorem signed_mul_flag_64 (a : word (Fin 64)) (b : word (Fin 64)) :
    (v2w
          [¬word_xor (word_asr (word_mul a b) 63) (word_extract 127 64 (word_mul (sw2sw a) (sw2sw b) : word (Fin 128))) =
                n2w 0] :
        word (Fin 64)) =
      if ¬w2i (word_mul a b) = w2i a * w2i b then n2w 1 else n2w 0 := by replayed

/- HOL4:  []
rd < 32 ∧ ro < 32 ∧ (∀i. i < 32 ∧ mips_reg_ok i ⇒ src i = dst (n2w i)) ⇒
  ∀i. i < 32 ∧ mips_reg_ok i ⇒ src⦇ro ↦ flag; rd ↦ product⦈ i = dst⦇n2w ro ↦ flag; 1w ↦ scratch; n2w ro ↦ high; n2w rd ↦ product⦈ (n2w i) -/
theorem register_pair_update_scratch_64 (rd : Nat) (ro : Nat) (src : Nat → word (Fin 64)) (dst : word (Fin 5) → word (Fin 64)) (flag : word (Fin 64)) (product : word (Fin 64)) (scratch : word (Fin 64)) (high : word (Fin 64)) :
    (rd < 32 ∧ ro < 32 ∧ ∀ (i : Nat), i < 32 ∧ mips_reg_ok i → src i = dst (n2w i)) →
      ∀ (i : Nat),
        i < 32 ∧ mips_reg_ok i →
          UPDATE ro flag (UPDATE rd product src) i =
            UPDATE (n2w ro) flag (UPDATE (n2w 1) scratch (UPDATE (n2w ro) high (UPDATE (n2w rd) product dst))) (n2w i) := by replayed

/- HOL4: encoder_correct mips_target -/
theorem mips_encoder_correct : encoder_correct mips_target := by replayed

/- HOL4:  [] 4 int_divides i ⇒ aligned 2 (i2w i) -/
theorem aligned_i2w (i : Int) : int_divides (int_of_num 4) i → aligned 2 (i2w i : word (Fin 64)) := by replayed

/- HOL4:  []
(-2147483636 ≤ i ∧ i ≤ 2147483655 ∧ 4 int_divides i ⇒ 0xFFFFFFFF8000000Cw ≤ i2w i ∧ i2w i ≤ 0x80000007w ∧ aligned 2 (i2w i)) ∧
  (-131064 ≤ i ∧ i ≤ 131075 ∧ 4 int_divides i ⇒ 0xFFFFFFFFFFFE0008w ≤ i2w i ∧ i2w i ≤ 0x20003w ∧ aligned 2 (i2w i)) -/
theorem branch_offset_i2w (i : Int) :
    (-int_of_num 2147483636 ≤ i ∧ i ≤ int_of_num 2147483655 ∧ int_divides (int_of_num 4) i →
        word_le (n2w 18446744071562067980 : word (Fin 64)) (i2w i) ∧
          word_le (i2w i : word (Fin 64)) (n2w 2147483655) ∧ aligned 2 (i2w i : word (Fin 64))) ∧
      (-int_of_num 131064 ≤ i ∧ i ≤ int_of_num 131075 ∧ int_divides (int_of_num 4) i →
        word_le (n2w 18446744073709420552 : word (Fin 64)) (i2w i) ∧
          word_le (i2w i : word (Fin 64)) (n2w 131075) ∧ aligned 2 (i2w i : word (Fin 64))) := by replayed

end mips_targetProof
