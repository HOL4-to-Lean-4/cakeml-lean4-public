import CakeML.Prelude.M22Library
import CakeML.Compiler.Encoders.Riscv.RiscvTarget
import CakeML.Compiler.Encoders.Asm.AsmSigned
import CakeML.Compiler.Encoders.Asm.Asm
import CakeML.Compiler.Encoders.Asm.AsmProps
import CakeML.Compiler.Encoders.Asm.AsmSem
import CakeML.Misc.Misc
import CakeML.L3MachineCode.Riscv.Model.Riscv
import CakeML.Replay.EncoderProofsG26
import CakeML.Replay.LoadProofs

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace riscv_targetProof
set_option autoImplicit false
open HOL
open asm (asm_config reg_ok)
open asmProps (all_pcs encoder_correct target target_ok target_state_rel)
open asmSem (asm_state)
open misc (bytes_in_memory)
open riscv (MachineCSR TransferControl exception instruction mcpuid mstatus riscv_state)
open riscv_target (riscv_config riscv_encode riscv_target)

/- HOL4:  []
∀w s state a b c d.
    target_state_rel riscv_target s state ∧ bytes_in_memory s.pc [a; b; c; d] s.mem s.mem_domain ⇒
    state.exception = NoException ∧ (state.c_MCSR state.procID).mstatus.VM = 0w ∧ (state.c_MCSR state.procID).mcpuid.ArchBase = 2w ∧
    state.c_NextFetch state.procID = NONE ∧ aligned 2 (state.c_PC state.procID) ∧ state.MEM8 (state.c_PC state.procID) = a ∧
    state.MEM8 (state.c_PC state.procID + 1w) = b ∧ state.MEM8 (state.c_PC state.procID + 2w) = c ∧ state.MEM8 (state.c_PC state.procID + 3w) = d ∧
    state.c_PC state.procID + 3w ∈ s.mem_domain ∧ state.c_PC state.procID + 2w ∈ s.mem_domain ∧ state.c_PC state.procID + 1w ∈ s.mem_domain ∧
    state.c_PC state.procID ∈ s.mem_domain -/
theorem bytes_in_memory_thm {α : Type} [Nonempty α] (w : α) (s : asm_state (Fin 64)) (state : riscv_state) (a : word (Fin 8)) (b : word (Fin 8)) (c : word (Fin 8)) (d : word (Fin 8)) :
    target_state_rel riscv_target s state ∧
        bytes_in_memory (asm_state.pc s) [a, b, c, d] (asm_state.mem s) (asm_state.mem_domain s) →
      riscv_state.exception state = exception.NoException ∧
        mstatus.VM (MachineCSR.mstatus (riscv_state.c_MCSR state (riscv_state.procID state))) = n2w 0 ∧
          mcpuid.ArchBase (MachineCSR.mcpuid (riscv_state.c_MCSR state (riscv_state.procID state))) = n2w 2 ∧
            riscv_state.c_NextFetch state (riscv_state.procID state) = none ∧
              aligned 2 (riscv_state.c_PC state (riscv_state.procID state)) ∧
                riscv_state.MEM8 state (riscv_state.c_PC state (riscv_state.procID state)) = a ∧
                  riscv_state.MEM8 state (word_add (riscv_state.c_PC state (riscv_state.procID state)) (n2w 1)) = b ∧
                    riscv_state.MEM8 state (word_add (riscv_state.c_PC state (riscv_state.procID state)) (n2w 2)) = c ∧
                      riscv_state.MEM8 state (word_add (riscv_state.c_PC state (riscv_state.procID state)) (n2w 3)) = d ∧
                        IN (word_add (riscv_state.c_PC state (riscv_state.procID state)) (n2w 3))
                            (asm_state.mem_domain s) ∧
                          IN (word_add (riscv_state.c_PC state (riscv_state.procID state)) (n2w 2))
                              (asm_state.mem_domain s) ∧
                            IN (word_add (riscv_state.c_PC state (riscv_state.procID state)) (n2w 1))
                                (asm_state.mem_domain s) ∧
                              IN (riscv_state.c_PC state (riscv_state.procID state)) (asm_state.mem_domain s) := by replayed

/- HOL4:  []
∀w s state a b c d.
    target_state_rel riscv_target s state ∧ bytes_in_memory (s.pc + w) [a; b; c; d] s.mem s.mem_domain ⇒
    state.MEM8 (state.c_PC state.procID + w) = a ∧ state.MEM8 (state.c_PC state.procID + w + 1w) = b ∧ state.MEM8 (state.c_PC state.procID + w + 2w) = c ∧
    state.MEM8 (state.c_PC state.procID + w + 3w) = d ∧ state.c_PC state.procID + w + 3w ∈ s.mem_domain ∧ state.c_PC state.procID + w + 2w ∈ s.mem_domain ∧
    state.c_PC state.procID + w + 1w ∈ s.mem_domain ∧ state.c_PC state.procID + w ∈ s.mem_domain -/
theorem bytes_in_memory_thm2 (w : word (Fin 64)) (s : asm_state (Fin 64)) (state : riscv_state) (a : word (Fin 8)) (b : word (Fin 8)) (c : word (Fin 8)) (d : word (Fin 8)) :
    target_state_rel riscv_target s state ∧
        bytes_in_memory (word_add (asm_state.pc s) w) [a, b, c, d] (asm_state.mem s) (asm_state.mem_domain s) →
      riscv_state.MEM8 state (word_add (riscv_state.c_PC state (riscv_state.procID state)) w) = a ∧
        riscv_state.MEM8 state (word_add (word_add (riscv_state.c_PC state (riscv_state.procID state)) w) (n2w 1)) = b ∧
          riscv_state.MEM8 state (word_add (word_add (riscv_state.c_PC state (riscv_state.procID state)) w) (n2w 2)) = c ∧
            riscv_state.MEM8 state (word_add (word_add (riscv_state.c_PC state (riscv_state.procID state)) w) (n2w 3)) =
                d ∧
              IN (word_add (word_add (riscv_state.c_PC state (riscv_state.procID state)) w) (n2w 3))
                  (asm_state.mem_domain s) ∧
                IN (word_add (word_add (riscv_state.c_PC state (riscv_state.procID state)) w) (n2w 2))
                    (asm_state.mem_domain s) ∧
                  IN (word_add (word_add (riscv_state.c_PC state (riscv_state.procID state)) w) (n2w 1))
                      (asm_state.mem_domain s) ∧
                    IN (word_add (riscv_state.c_PC state (riscv_state.procID state)) w) (asm_state.mem_domain s) := by replayed

/- HOL4:  [] aligned 2 c ⇒ ¬c ' 1 -/
theorem lem5 (c : word (Fin 64)) : aligned 2 c → ¬fcp_index c 1 := by replayed

/- HOL4:  [] (if b then 1w else 0w) = v2w [x] ‖ v2w [y] ⇔ (b ⇔ x ∨ y) -/
theorem lem8 (b : Prop) (x : Prop) (y : Prop) :
    ((if b then n2w 1 else n2w 0 : word (Fin 64)) = word_or (v2w [x]) (v2w [y])) = (b = (x ∨ y)) := by replayed

/- HOL4:  []
∀r2 r3.
    (18446744073709551616 ≤ w2n r2 + (w2n r3 + 1) ⇔ 0x10000000000000000w ≤₊ w2w r2 + w2w r3 + 1w) ∧
    (18446744073709551616 ≤ w2n r2 + w2n r3 ⇔ 0x10000000000000000w ≤₊ w2w r2 + w2w r3) -/
theorem lem9 (r2 : word (Fin 64)) (r3 : word (Fin 64)) :
    (18446744073709551616 ≤ w2n r2 + (w2n r3 + (1 : Nat))) =
        word_ls (n2w 18446744073709551616 : word (Fin 65)) (word_add (word_add (w2w r2) (w2w r3)) (n2w 1)) ∧
      (18446744073709551616 ≤ w2n r2 + w2n r3) =
        word_ls (n2w 18446744073709551616 : word (Fin 65)) (word_add (w2w r2) (w2w r3)) := by replayed

/- HOL4:  [] ∀a b. n2w (w2n a * w2n b DIV 18446744073709551616) = (127 >< 64) (w2w a * w2w b) -/
theorem mul_long (a : word (Fin 64)) (b : word (Fin 64)) :
    (n2w (w2n a * w2n b / (18446744073709551616 : Nat)) : word (Fin 64)) =
      word_extract 127 64 (word_mul (w2w a) (w2w b) : word (Fin 128)) := by replayed

/- HOL4:  [] ∀w n. n < 64 ⇒ w ≪ (64 − n) ‖ w ⋙ n = w ⇄ n -/
theorem ror (w : word (Fin 64)) (n : Nat) :
    n < 64 → word_or (word_lsl w (64 - n)) (word_lsr w n) = word_ror w n := by replayed

/- HOL4:  [] ∀i. -2048 ≤ i ∧ i ≤ 2047 ⇒ 0xFFFFFFFFFFFFF800w ≤ i2w i ∧ i2w i ≤ 2047w ∧ (-2048 < i ⇒ 0xFFFFFFFFFFFFF800w < i2w i) -/
theorem imm12_lem (i : Int) :
    -int_of_num 2048 ≤ i ∧ i ≤ int_of_num 2047 →
      word_le (n2w 18446744073709549568 : word (Fin 64)) (i2w i) ∧
        word_le (i2w i : word (Fin 64)) (n2w 2047) ∧
          (-int_of_num 2048 < i → word_lt (n2w 18446744073709549568 : word (Fin 64)) (i2w i)) := by replayed

/- HOL4:  []
(word_bit 0 (w + 4w) ⇔ word_bit 0 w) ∧ (word_bit 0 (w + 8w) ⇔ word_bit 0 w) ∧ (word_bit 0 (w + 12w) ⇔ word_bit 0 w) ∧ (word_bit 0 (w + 16w) ⇔ word_bit 0 w) ∧
  (word_bit 0 (w + 20w) ⇔ word_bit 0 w) ∧ (word_bit 0 (w + 24w) ⇔ word_bit 0 w) ∧ (word_bit 0 (w + 28w) ⇔ word_bit 0 w) ∧ (word_bit 0 (w + 32w) ⇔ word_bit 0 w) -/
theorem word_bit_0_add4 (w : word (Fin 64)) :
    word_bit 0 (word_add w (n2w 4)) = word_bit 0 w ∧
      word_bit 0 (word_add w (n2w 8)) = word_bit 0 w ∧
        word_bit 0 (word_add w (n2w 12)) = word_bit 0 w ∧
          word_bit 0 (word_add w (n2w 16)) = word_bit 0 w ∧
            word_bit 0 (word_add w (n2w 20)) = word_bit 0 w ∧
              word_bit 0 (word_add w (n2w 24)) = word_bit 0 w ∧
                word_bit 0 (word_add w (n2w 28)) = word_bit 0 w ∧ word_bit 0 (word_add w (n2w 32)) = word_bit 0 w := by replayed

/- HOL4: ∀w. ¬word_bit 0 (0xFFFFFFFFFFFFFFFEw && w) ∧ (word_bit 0 ((0xFFFFFFFFFFFFFFFEw && w) + v) ⇔ word_bit 0 v) -/
theorem word_bit_0_lemmas (v : word (Fin 64)) (w : word (Fin 64)) :
    ¬word_bit 0 (word_and (n2w 18446744073709551614) w) ∧
      word_bit 0 (word_add (word_and (n2w 18446744073709551614) w) v) = word_bit 0 v := by replayed

/- HOL4:  []
∀env a xs m dm.
    bytes_in_memory a xs m dm ∧ (∀i ms' a. a ∈ dm ⇒ (env i ms').MEM8 a = ms'.MEM8 a) ⇒
    ∀i ms' pc. pc ∈ all_pcs (LENGTH xs) a 0 ⇒ (env i ms').MEM8 pc = ms'.MEM8 pc -/
theorem bytes_in_memory_IMP_all_pcs_MEM8 (env : Nat → riscv_state → riscv_state) (a : word (Fin 64)) (xs : List (word (Fin 8))) (m : word (Fin 64) → word (Fin 8)) (dm : word (Fin 64) → Prop) :
    (bytes_in_memory a xs m dm ∧
        ∀ (i : Nat) (ms' : riscv_state) (a : word (Fin 64)),
          IN a dm → riscv_state.MEM8 (env i ms') a = riscv_state.MEM8 ms' a) →
      ∀ (i : Nat) (ms' : riscv_state) (pc : word (Fin 64)),
        IN pc (all_pcs (LENGTH xs) a 0) → riscv_state.MEM8 (env i ms') pc = riscv_state.MEM8 ms' pc := by replayed

/- HOL4:  [] ∀i. LENGTH (riscv_encode i) = 4 -/
theorem length_riscv_encode (i : instruction) : LENGTH (riscv_encode i) = 4 := by replayed

/- HOL4:  [] ∀i. riscv_encode i ≠ [] -/
theorem riscv_encode_not_nil (i : instruction) : ¬riscv_encode i = [] := by replayed

/- HOL4:  [] -2147483648 ≤ i ∧ i ≤ 2147481599 ⇒ w2i (i2w i) = i -/
theorem offset_i2w_signed (i : Int) :
    -int_of_num 2147483648 ≤ i ∧ i ≤ int_of_num 2147481599 → w2i (i2w i : word (Fin 64)) = i := by replayed

/- HOL4:  [] target_ok riscv_target -/
theorem riscv_target_ok : target_ok riscv_target := by replayed

/- HOL4: w <₊ 64w ⇒ (5 >< 0) w = w2w w -/
theorem word_extract_6 (w : word (Fin 64)) :
    word_lo w (n2w 64) → (word_extract 5 0 w : word (Fin 6)) = w2w w := by replayed

/- HOL4:  [] v2w [0w <₊ (a * b) ≫ 63 ⊕ (127 >< 64) (sw2sw a * sw2sw b)] = if w2i (a * b) ≠ w2i a * w2i b then 1w else 0w -/
theorem signed_mul_sltu_64 (a : word (Fin 64)) (b : word (Fin 64)) :
    (v2w
          [word_lo (n2w 0)
              (word_xor (word_asr (word_mul a b) 63)
                (word_extract 127 64 (word_mul (sw2sw a) (sw2sw b) : word (Fin 128))))] :
        word (Fin 64)) =
      if ¬w2i (word_mul a b) = w2i a * w2i b then n2w 1 else n2w 0 := by replayed

/- HOL4:  [] target_state_rel riscv_target s ms ⇒ ∀r. reg_ok r riscv_config ⇒ s.regs r = ms.c_gpr ms.procID (n2w r) -/
theorem riscv_reg_read_64 (s : asm_state (Fin 64)) (ms : riscv_state) :
    target_state_rel riscv_target s ms →
      ∀ (r : Nat), reg_ok r riscv_config → asm_state.regs s r = riscv_state.c_gpr ms (riscv_state.procID ms) (n2w r) := by replayed

/- HOL4: encoder_correct riscv_target -/
theorem riscv_encoder_correct : encoder_correct riscv_target := by replayed

/- HOL4:  [] 4 int_divides i ⇒ aligned 2 (i2w i) -/
theorem aligned_i2w (i : Int) : int_divides (int_of_num 4) i → aligned 2 (i2w i : word (Fin 64)) := by replayed

/- HOL4:  []
(-2147483648 ≤ i ∧ i ≤ 2147481599 ∧ 4 int_divides i ⇒ 0xFFFFFFFF80000000w ≤ i2w i ∧ i2w i ≤ 0x7FFFF7FFw ∧ aligned 2 (i2w i)) ∧
  (-1048568 ≤ i ∧ i ≤ 1048579 ∧ 4 int_divides i ⇒ 0xFFFFFFFFFFF00008w ≤ i2w i ∧ i2w i ≤ 0x100003w ∧ aligned 2 (i2w i)) -/
theorem branch_offset_i2w (i : Int) :
    (-int_of_num 2147483648 ≤ i ∧ i ≤ int_of_num 2147481599 ∧ int_divides (int_of_num 4) i →
        word_le (n2w 18446744071562067968 : word (Fin 64)) (i2w i) ∧
          word_le (i2w i : word (Fin 64)) (n2w 2147481599) ∧ aligned 2 (i2w i : word (Fin 64))) ∧
      (-int_of_num 1048568 ≤ i ∧ i ≤ int_of_num 1048579 ∧ int_divides (int_of_num 4) i →
        word_le (n2w 18446744073708503048 : word (Fin 64)) (i2w i) ∧
          word_le (i2w i : word (Fin 64)) (n2w 1048579) ∧ aligned 2 (i2w i : word (Fin 64))) := by replayed

end riscv_targetProof
