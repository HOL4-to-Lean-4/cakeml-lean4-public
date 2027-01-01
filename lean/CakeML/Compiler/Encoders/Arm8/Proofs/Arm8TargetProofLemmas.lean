import CakeML.Prelude.M22Library
import CakeML.Compiler.Encoders.Arm8.Arm8Target
import CakeML.L3MachineCode.Arm8.Model.Arm8
import CakeML.Compiler.Encoders.Asm.Asm
import CakeML.Compiler.Encoders.Asm.AsmProps
import CakeML.Compiler.Encoders.Asm.AsmSem
import CakeML.Misc.Misc
import CakeML.Replay.EncoderProofsB3
import CakeML.Replay.LoadProofs

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace arm8_targetProofLemmas
set_option autoImplicit false
open HOL
open arm8 (DecodeBitMasks DecodeShift EncodeBitMask ProcState SCTLRType ShiftType ShiftValue TCR_EL1 arm8_state exception)
open arm8_target (arm8_enc_mov_imm arm8_target valid_immediate)
open asm (Lower NotEqual NotLess NotLower binop cmp)
open asmProps (target target_state_rel)
open asmSem (asm_state)
open misc (bytes_in_memory)

/- HOL4: ∀n. v2w [BIT 4 n; BIT 3 n; BIT 2 n; BIT 1 n; BIT 0 n] = n2w n -/
theorem lem1 (n : Nat) : (v2w [BIT 4 n, BIT 3 n, BIT 2 n, BIT 1 n, BIT 0 n] : word (Fin 5)) = n2w n := by replayed

/- HOL4: ∀n. v2w [BIT 5 n; BIT 4 n; BIT 3 n; BIT 2 n; BIT 1 n; BIT 0 n] = n2w n -/
theorem lem5 (n : Nat) : (v2w [BIT 5 n, BIT 4 n, BIT 3 n, BIT 2 n, BIT 1 n, BIT 0 n] : word (Fin 6)) = n2w n := by replayed

/- HOL4: ∀s. word_log2 (1w @@ s) = 6w -/
theorem word_log2_7 (s : word (Fin 6)) :
    (word_log2 (word_concat (n2w 1 : word (Fin 1)) s) : word (Fin 7)) = n2w 6 := by replayed

/- HOL4: ∀r s. ∃wmask tmask. DecodeBitMasks (1w,s,r,F) = SOME (wmask,tmask) -/
theorem DecodeBitMasks_SOME (r : word (Fin (6 : Nat))) (s : word (Fin (6 : Nat))) :
    ∃ (wmask : word (Fin (64 : Nat))),
      ∃ (tmask : word (Fin (64 : Nat))), DecodeBitMasks (n2w (1 : Nat), s, r, False) = some (wmask, tmask) := by replayed

/- HOL4: ∀x. ShiftValue (x,DecodeShift 0w,0) = x -/
theorem ShiftValue0 {α : Type} [Nonempty α] (x : word α) : ShiftValue (x, DecodeShift (n2w 0), 0) = x := by replayed

/- HOL4: ∀b c.
    valid_immediate b c ⇔
    if
      b = INL Add ∨ b = INL Sub ∨ b = INR Less ∨ b = INR Lower ∨ b = INR Equal ∨ b = INR NotLess ∨ b = INR NotLower ∨
      b = INR NotEqual
    then
      0xFFFFFFFFFFFFF000w && c = 0w ∨ 0xFFFFFFFFFFFFF000w && c ≠ 0w ∧ 0xFFFFFFFFFF000FFFw && c = 0w
    else ∃N imms immr. EncodeBitMask c = SOME (N,imms,immr) -/
theorem valid_immediate_thm (b : binop ⊕ cmp) (c : word (Fin 64)) :
    valid_immediate b c =
      if
          b = Sum.inl asm.Add ∨
            b = Sum.inl asm.Sub ∨
              b = Sum.inr asm.Less ∨
                b = Sum.inr Lower ∨
                  b = Sum.inr asm.Equal ∨ b = Sum.inr NotLess ∨ b = Sum.inr NotLower ∨ b = Sum.inr NotEqual then
        word_and (n2w 18446744073709547520) c = n2w 0 ∨
          ¬word_and (n2w 18446744073709547520) c = n2w 0 ∧ word_and (n2w 18446744073692778495) c = n2w 0
      else ∃ N imms immr, EncodeBitMask c = some (N, imms, immr) := by replayed

/- HOL4: ∀w. aligned 2 w ⇒ (1 >< 0) w = 0w -/
theorem lem8 (w : word (Fin 64)) : aligned 2 w → (word_extract 1 0 w : word (Fin 2)) = n2w 0 := by replayed

/- HOL4: ∀c. c = w2w ((11 >< 0) (c ⋙ 3)) ≪ 3 ⇒
      w2w (v2w [c ' 14; c ' 13; c ' 12; c ' 11; c ' 10; c ' 9; c ' 8; c ' 7; c ' 6; c ' 5; c ' 4; c ' 3]) ≪ 3 = c -/
theorem lem13 (c : word (Fin 64)) :
    c = word_lsl (w2w (word_extract 11 0 (word_lsr c 3) : word (Fin 12))) 3 →
      word_lsl
          (w2w
            (v2w
                [fcp_index c 14, fcp_index c 13, fcp_index c 12, fcp_index c 11, fcp_index c 10, fcp_index c 9,
                  fcp_index c 8, fcp_index c 7, fcp_index c 6, fcp_index c 5, fcp_index c 4, fcp_index c 3] :
              word (Fin 12)))
          3 =
        c := by replayed

/- HOL4: ∀s state c n.
    target_state_rel arm8_target s state ∧ n ≠ 18 ∧ n ≠ 26 ∧ n ≠ 31 ∧ n < 32 ∧ aligned 3 (c + s.regs n) ⇒
    aligned 3 (c + state.REG (n2w n)) -/
theorem lem14 (s : asm_state (Fin 64)) (state : arm8_state) (c : word (Fin 64)) (n : Nat) :
    target_state_rel arm8_target s state ∧
        ¬n = 18 ∧ ¬n = 26 ∧ ¬n = 31 ∧ n < 32 ∧ aligned 3 (word_add c (asm_state.regs s n)) →
      aligned 3 (word_add c (arm8_state.REG state (n2w n))) := by replayed

/- HOL4: ∀s state c n.
    target_state_rel arm8_target s state ∧ n ≠ 18 ∧ n ≠ 31 ∧ n ≠ 26 ∧ n < 32 ∧ aligned 2 (c + s.regs n) ⇒
    aligned 2 (c + state.REG (n2w n)) -/
theorem lem14b (s : asm_state (Fin 64)) (state : arm8_state) (c : word (Fin 64)) (n : Nat) :
    target_state_rel arm8_target s state ∧
        ¬n = 18 ∧ ¬n = 31 ∧ ¬n = 26 ∧ n < 32 ∧ aligned 2 (word_add c (asm_state.regs s n)) →
      aligned 2 (word_add c (arm8_state.REG state (n2w n))) := by replayed

/- HOL4: ∀s state c n.
    target_state_rel arm8_target s state ∧ n ≠ 18 ∧ n ≠ 31 ∧ n ≠ 26 ∧ n < 32 ∧ aligned 1 (c + s.regs n) ⇒
    aligned 1 (c + state.REG (n2w n)) -/
theorem lem14c (s : asm_state (Fin 64)) (state : arm8_state) (c : word (Fin 64)) (n : Nat) :
    target_state_rel arm8_target s state ∧
        ¬n = 18 ∧ ¬n = 31 ∧ ¬n = 26 ∧ n < 32 ∧ aligned 1 (word_add c (asm_state.regs s n)) →
      aligned 1 (word_add c (arm8_state.REG state (n2w n))) := by replayed

/- HOL4: ∀c. c = w2w ((11 >< 0) c) ⇒
      w2w (v2w [c ' 11; c ' 10; c ' 9; c ' 8; c ' 7; c ' 6; c ' 5; c ' 4; c ' 3; c ' 2; c ' 1; c ' 0]) = c -/
theorem lem17 (c : word (Fin 64)) :
    c = w2w (word_extract 11 0 c : word (Fin 12)) →
      w2w
          (v2w
              [fcp_index c 11, fcp_index c 10, fcp_index c 9, fcp_index c 8, fcp_index c 7, fcp_index c 6, fcp_index c 5,
                fcp_index c 4, fcp_index c 3, fcp_index c 2, fcp_index c 1, fcp_index c 0] :
            word (Fin 12)) =
        c := by replayed

/- HOL4: ∀c. c = w2w ((11 >< 0) (c ⋙ 2)) ≪ 2 ⇒
      w2w (v2w [c ' 13; c ' 12; c ' 11; c ' 10; c ' 9; c ' 8; c ' 7; c ' 6; c ' 5; c ' 4; c ' 3; c ' 2]) ≪ 2 = c -/
theorem lem18 (c : word (Fin 64)) :
    c = word_lsl (w2w (word_extract 11 0 (word_lsr c 2) : word (Fin 12))) 2 →
      word_lsl
          (w2w
            (v2w
                [fcp_index c 13, fcp_index c 12, fcp_index c 11, fcp_index c 10, fcp_index c 9, fcp_index c 8,
                  fcp_index c 7, fcp_index c 6, fcp_index c 5, fcp_index c 4, fcp_index c 3, fcp_index c 2] :
              word (Fin 12)))
          2 =
        c := by replayed

/- HOL4: ∀c. c = w2w ((11 >< 0) (c ⋙ 1)) ≪ 1 ⇒
      w2w (v2w [c ' 12; c ' 11; c ' 10; c ' 9; c ' 8; c ' 7; c ' 6; c ' 5; c ' 4; c ' 3; c ' 2; c ' 1]) ≪ 1 = c -/
theorem lem18b (c : word (Fin 64)) :
    c = word_lsl (w2w (word_extract 11 0 (word_lsr c 1) : word (Fin 12))) 1 →
      word_lsl
          (w2w
            (v2w
                [fcp_index c 12, fcp_index c 11, fcp_index c 10, fcp_index c 9, fcp_index c 8, fcp_index c 7,
                  fcp_index c 6, fcp_index c 5, fcp_index c 4, fcp_index c 3, fcp_index c 2, fcp_index c 1] :
              word (Fin 12)))
          1 =
        c := by replayed

/- HOL4: ∀c q r.
    arm8_enc_mov_imm c = SOME (q,r) ⇒
    c =
    bit_field_insert (w2n (v2w [r ' 1; r ' 0] @@ 0w) + 15) (w2n (v2w [r ' 1; r ' 0] @@ 0w))
      (v2w
         [q ' 15; q ' 14; q ' 13; q ' 12; q ' 11; q ' 10; q ' 9; q ' 8; q ' 7; q ' 6; q ' 5; q ' 4; q ' 3; q ' 2; q ' 1;
          q ' 0]) 0w -/
theorem lem27 (c : word (Fin 64)) (q : word (Fin 16)) (r : word (Fin 2)) :
    arm8_enc_mov_imm c = some (q, r) →
      c =
        bit_field_insert
          (w2n (word_concat (v2w [fcp_index r 1, fcp_index r 0] : word (Fin 2)) (n2w 0 : word (Fin 4)) : word (Fin 6)) +
            (15 : Nat))
          (w2n (word_concat (v2w [fcp_index r 1, fcp_index r 0] : word (Fin 2)) (n2w 0 : word (Fin 4)) : word (Fin 6)))
          (v2w
              [fcp_index q 15, fcp_index q 14, fcp_index q 13, fcp_index q 12, fcp_index q 11, fcp_index q 10,
                fcp_index q 9, fcp_index q 8, fcp_index q 7, fcp_index q 6, fcp_index q 5, fcp_index q 4, fcp_index q 3,
                fcp_index q 2, fcp_index q 1, fcp_index q 0] :
            word (Fin 16))
          (n2w 0) := by replayed

/- HOL4: ∀i. i < 31 ⇒ i MOD 32 ≠ 31 -/
theorem lem29 (i : Nat) : i < 31 → ¬i % 32 = 31 := by replayed

/- HOL4: ∀s state a b c d.
    target_state_rel arm8_target s state ∧ bytes_in_memory s.pc [a; b; c; d] s.mem s.mem_domain ⇒
    state.exception = NoException ∧ state.PSTATE.EL = 0w ∧ ¬state.SCTLR_EL1.E0E ∧ ¬state.SCTLR_EL1.SA0 ∧
    ¬state.TCR_EL1.TBI1 ∧ ¬state.TCR_EL1.TBI0 ∧ aligned 2 state.PC ∧ state.MEM (state.PC + 3w) = d ∧
    state.MEM (state.PC + 2w) = c ∧ state.MEM (state.PC + 1w) = b ∧ state.MEM state.PC = a ∧
    state.PC + 3w ∈ s.mem_domain ∧ state.PC + 2w ∈ s.mem_domain ∧ state.PC + 1w ∈ s.mem_domain ∧ state.PC ∈ s.mem_domain -/
theorem bytes_in_memory_thm (s : asm_state (Fin 64)) (state : arm8_state) (a : word (Fin 8)) (b : word (Fin 8)) (c : word (Fin 8)) (d : word (Fin 8)) :
    target_state_rel arm8_target s state ∧
        bytes_in_memory (asm_state.pc s) [a, b, c, d] (asm_state.mem s) (asm_state.mem_domain s) →
      arm8_state.exception state = exception.NoException ∧
        ProcState.EL (arm8_state.PSTATE state) = n2w 0 ∧
          ¬SCTLRType.E0E (arm8_state.SCTLR_EL1 state) ∧
            ¬SCTLRType.SA0 (arm8_state.SCTLR_EL1 state) ∧
              ¬TCR_EL1.TBI1 (arm8_state.TCR_EL1 state) ∧
                ¬TCR_EL1.TBI0 (arm8_state.TCR_EL1 state) ∧
                  aligned 2 (arm8_state.PC state) ∧
                    arm8_state.MEM state (word_add (arm8_state.PC state) (n2w 3)) = d ∧
                      arm8_state.MEM state (word_add (arm8_state.PC state) (n2w 2)) = c ∧
                        arm8_state.MEM state (word_add (arm8_state.PC state) (n2w 1)) = b ∧
                          arm8_state.MEM state (arm8_state.PC state) = a ∧
                            IN (word_add (arm8_state.PC state) (n2w 3)) (asm_state.mem_domain s) ∧
                              IN (word_add (arm8_state.PC state) (n2w 2)) (asm_state.mem_domain s) ∧
                                IN (word_add (arm8_state.PC state) (n2w 1)) (asm_state.mem_domain s) ∧
                                  IN (arm8_state.PC state) (asm_state.mem_domain s) := by replayed

/- HOL4: ∀w s state a b c d.
    target_state_rel arm8_target s state ∧ bytes_in_memory (s.pc + w) [a; b; c; d] s.mem s.mem_domain ⇒
    state.MEM (state.PC + w + 3w) = d ∧ state.MEM (state.PC + w + 2w) = c ∧ state.MEM (state.PC + w + 1w) = b ∧
    state.MEM (state.PC + w) = a ∧ state.PC + w + 3w ∈ s.mem_domain ∧ state.PC + w + 2w ∈ s.mem_domain ∧
    state.PC + w + 1w ∈ s.mem_domain ∧ state.PC + w ∈ s.mem_domain -/
theorem bytes_in_memory_thm2 (w : word (Fin 64)) (s : asm_state (Fin 64)) (state : arm8_state) (a : word (Fin 8)) (b : word (Fin 8)) (c : word (Fin 8)) (d : word (Fin 8)) :
    target_state_rel arm8_target s state ∧
        bytes_in_memory (word_add (asm_state.pc s) w) [a, b, c, d] (asm_state.mem s) (asm_state.mem_domain s) →
      arm8_state.MEM state (word_add (word_add (arm8_state.PC state) w) (n2w 3)) = d ∧
        arm8_state.MEM state (word_add (word_add (arm8_state.PC state) w) (n2w 2)) = c ∧
          arm8_state.MEM state (word_add (word_add (arm8_state.PC state) w) (n2w 1)) = b ∧
            arm8_state.MEM state (word_add (arm8_state.PC state) w) = a ∧
              IN (word_add (word_add (arm8_state.PC state) w) (n2w 3)) (asm_state.mem_domain s) ∧
                IN (word_add (word_add (arm8_state.PC state) w) (n2w 2)) (asm_state.mem_domain s) ∧
                  IN (word_add (word_add (arm8_state.PC state) w) (n2w 1)) (asm_state.mem_domain s) ∧
                    IN (word_add (arm8_state.PC state) w) (asm_state.mem_domain s) := by replayed

/- HOL4: ¬c = n ⇔ c = ¬n -/
theorem lem28 {α : Type} [Nonempty α] (c : word α) (n : word α) : (word_1comp c = n) = (c = word_1comp n) := by replayed

end arm8_targetProofLemmas
