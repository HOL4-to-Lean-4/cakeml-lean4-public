import CakeML.Prelude.M22Library
import CakeML.Compiler.Encoders.X64.X64Target
import CakeML.Compiler.Encoders.Asm.AsmSigned
import CakeML.Compiler.Encoders.Asm.Asm
import CakeML.Compiler.Encoders.Asm.AsmProps
import CakeML.Compiler.Encoders.Asm.AsmSem
import CakeML.L3MachineCode.X64.Model.X64
import CakeML.Replay.EncoderProofsXC20
import CakeML.Replay.LoadProofs

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace x64_targetProof
set_option autoImplicit false
open HOL
open asm (asm cmp)
open asmProps (encoder_correct target target_ok target_state_rel)
open asmSem (asm_state)
open x64 (MXCSR RexReg Zcond Zeflags Zreg Zrm exception is_rax num2Zreg x64_state)
open x64_step (RegNot4 RegNot4or5 read_mem16 read_mem32 read_mem64)
open x64_target (x64_cmp x64_enc x64_target)

/- HOL4:  [] ∀c. [(7 >< 0) c; (15 >< 8) c; (23 >< 16) c; (31 >< 24) c] = [(7 >< 0) (w2w c); (15 >< 8) (w2w c); (23 >< 16) (w2w c); (31 >< 24) (w2w c)] -/
theorem const_lem2 (c : word (Fin 64)) :
    ([word_extract 7 0 c, word_extract 15 8 c, word_extract 23 16 c, word_extract 31 24 c] : List (word (Fin 8))) =
      [word_extract 7 0 (w2w c : word (Fin 32)), word_extract 15 8 (w2w c : word (Fin 32)),
        word_extract 23 16 (w2w c : word (Fin 32)), word_extract 31 24 (w2w c : word (Fin 32))] := by replayed

/- HOL4:  [] (if b then [x] else []) ≠ [] ⇔ b -/
theorem binop_lem1 {α : Type} [Nonempty α] (b : Prop) (x : α) : (¬(if b then [x] else []) = []) = b := by replayed

/- HOL4:  [] ∀c. [(7 >< 0) c] = [I (w2w c)] -/
theorem binop_lem5 (c : word (Fin 64)) : ([word_extract 7 0 c] : List (word (Fin 8))) = [I (w2w c)] := by replayed

/- HOL4:  [] ∀n. n < 64 ⇒ 0xFFFFFFFFFFFFFF80w ≤ n2w n ∧ n2w n ≤ 127w -/
theorem binop_lem9b (n : Nat) :
    n < 64 → word_le (n2w 18446744073709551488 : word (Fin 64)) (n2w n) ∧ word_le (n2w n : word (Fin 64)) (n2w 127) := by replayed

/- HOL4:  [] ∀i n. n < 64 ∧ Abbrev (i = n2w n) ⇒ 0xFFFFFFFFFFFFFF80w ≤ i ∧ i ≤ 127w ∧ i <₊ 64w ∧ w2n (w2w i) = n -/
theorem binop_lem9 (i : word (Fin 64)) (n : Nat) :
    n < 64 ∧ Abbrev (i = n2w n) →
      word_le (n2w 18446744073709551488) i ∧ word_le i (n2w 127) ∧ word_lo i (n2w 64) ∧ w2n (w2w i : word (Fin 6)) = n := by replayed

/- HOL4:  []
∀a n s state.
    target_state_rel x64_target s state ∧ n < 16 ∧ n ≠ 4 ∧ n ≠ 5 ∧ s.regs n + a ∈ s.mem_domain ⇒ state.MEM (state.REG (num2Zreg n) + a) = s.mem (s.regs n + a) -/
theorem mem_lem1 (a : word (Fin 64)) (n : Nat) (s : asm_state (Fin 64)) (state : x64_state) :
    target_state_rel x64_target s state ∧
        n < 16 ∧ ¬n = 4 ∧ ¬n = 5 ∧ IN (word_add (asm_state.regs s n) a) (asm_state.mem_domain s) →
      x64_state.MEM state (word_add (x64_state.REG state (num2Zreg n)) a) =
        asm_state.mem s (word_add (asm_state.regs s n) a) := by replayed

/- HOL4:  []
∀a n s state.
    target_state_rel x64_target s state ∧ n < 16 ∧ n ≠ 4 ∧ n ≠ 5 ∧ s.regs n + a ∈ s.mem_domain ∧ s.regs n + a + 1w ∈ s.mem_domain ∧
    s.regs n + a + 2w ∈ s.mem_domain ∧ s.regs n + a + 3w ∈ s.mem_domain ⇒
    read_mem32 state.MEM (state.REG (num2Zreg n) + a) =
    s.mem (s.regs n + a + 3w) @@ s.mem (s.regs n + a + 2w) @@ s.mem (s.regs n + a + 1w) @@ s.mem (s.regs n + a) -/
theorem mem_lem2 (a : word (Fin 64)) (n : Nat) (s : asm_state (Fin 64)) (state : x64_state) :
    target_state_rel x64_target s state ∧
        n < 16 ∧
          ¬n = 4 ∧
            ¬n = 5 ∧
              IN (word_add (asm_state.regs s n) a) (asm_state.mem_domain s) ∧
                IN (word_add (word_add (asm_state.regs s n) a) (n2w 1)) (asm_state.mem_domain s) ∧
                  IN (word_add (word_add (asm_state.regs s n) a) (n2w 2)) (asm_state.mem_domain s) ∧
                    IN (word_add (word_add (asm_state.regs s n) a) (n2w 3)) (asm_state.mem_domain s) →
      read_mem32 (x64_state.MEM state) (word_add (x64_state.REG state (num2Zreg n)) a) =
        word_concat (asm_state.mem s (word_add (word_add (asm_state.regs s n) a) (n2w 3)))
          (word_concat (asm_state.mem s (word_add (word_add (asm_state.regs s n) a) (n2w 2)))
              (word_concat (asm_state.mem s (word_add (word_add (asm_state.regs s n) a) (n2w 1)))
                  (asm_state.mem s (word_add (asm_state.regs s n) a)) :
                word (Fin 16)) :
            word (Fin 24)) := by replayed

/- HOL4:  []
∀a n s state.
    target_state_rel x64_target s state ∧ n < 16 ∧ n ≠ 4 ∧ n ≠ 5 ∧ s.regs n + a ∈ s.mem_domain ∧ s.regs n + a + 1w ∈ s.mem_domain ⇒
    read_mem16 state.MEM (state.REG (num2Zreg n) + a) = s.mem (s.regs n + a + 1w) @@ s.mem (s.regs n + a) -/
theorem mem_lem2b (a : word (Fin 64)) (n : Nat) (s : asm_state (Fin 64)) (state : x64_state) :
    target_state_rel x64_target s state ∧
        n < 16 ∧
          ¬n = 4 ∧
            ¬n = 5 ∧
              IN (word_add (asm_state.regs s n) a) (asm_state.mem_domain s) ∧
                IN (word_add (word_add (asm_state.regs s n) a) (n2w 1)) (asm_state.mem_domain s) →
      read_mem16 (x64_state.MEM state) (word_add (x64_state.REG state (num2Zreg n)) a) =
        word_concat (asm_state.mem s (word_add (word_add (asm_state.regs s n) a) (n2w 1)))
          (asm_state.mem s (word_add (asm_state.regs s n) a)) := by replayed

/- HOL4:  []
∀a n s state.
    target_state_rel x64_target s state ∧ n < 16 ∧ n ≠ 4 ∧ n ≠ 5 ∧ s.regs n + a ∈ s.mem_domain ∧ s.regs n + a + 1w ∈ s.mem_domain ∧
    s.regs n + a + 2w ∈ s.mem_domain ∧ s.regs n + a + 3w ∈ s.mem_domain ∧ s.regs n + a + 4w ∈ s.mem_domain ∧ s.regs n + a + 5w ∈ s.mem_domain ∧
    s.regs n + a + 6w ∈ s.mem_domain ∧ s.regs n + a + 7w ∈ s.mem_domain ⇒
    read_mem64 state.MEM (state.REG (num2Zreg n) + a) =
    s.mem (s.regs n + a + 7w) @@ s.mem (s.regs n + a + 6w) @@ s.mem (s.regs n + a + 5w) @@ s.mem (s.regs n + a + 4w) @@ s.mem (s.regs n + a + 3w) @@
    s.mem (s.regs n + a + 2w) @@ s.mem (s.regs n + a + 1w) @@ s.mem (s.regs n + a) -/
theorem mem_lem3 (a : word (Fin 64)) (n : Nat) (s : asm_state (Fin 64)) (state : x64_state) :
    target_state_rel x64_target s state ∧
        n < 16 ∧
          ¬n = 4 ∧
            ¬n = 5 ∧
              IN (word_add (asm_state.regs s n) a) (asm_state.mem_domain s) ∧
                IN (word_add (word_add (asm_state.regs s n) a) (n2w 1)) (asm_state.mem_domain s) ∧
                  IN (word_add (word_add (asm_state.regs s n) a) (n2w 2)) (asm_state.mem_domain s) ∧
                    IN (word_add (word_add (asm_state.regs s n) a) (n2w 3)) (asm_state.mem_domain s) ∧
                      IN (word_add (word_add (asm_state.regs s n) a) (n2w 4)) (asm_state.mem_domain s) ∧
                        IN (word_add (word_add (asm_state.regs s n) a) (n2w 5)) (asm_state.mem_domain s) ∧
                          IN (word_add (word_add (asm_state.regs s n) a) (n2w 6)) (asm_state.mem_domain s) ∧
                            IN (word_add (word_add (asm_state.regs s n) a) (n2w 7)) (asm_state.mem_domain s) →
      read_mem64 (x64_state.MEM state) (word_add (x64_state.REG state (num2Zreg n)) a) =
        word_concat (asm_state.mem s (word_add (word_add (asm_state.regs s n) a) (n2w 7)))
          (word_concat (asm_state.mem s (word_add (word_add (asm_state.regs s n) a) (n2w 6)))
              (word_concat (asm_state.mem s (word_add (word_add (asm_state.regs s n) a) (n2w 5)))
                  (word_concat (asm_state.mem s (word_add (word_add (asm_state.regs s n) a) (n2w 4)))
                      (word_concat (asm_state.mem s (word_add (word_add (asm_state.regs s n) a) (n2w 3)))
                          (word_concat (asm_state.mem s (word_add (word_add (asm_state.regs s n) a) (n2w 2)))
                              (word_concat (asm_state.mem s (word_add (word_add (asm_state.regs s n) a) (n2w 1)))
                                  (asm_state.mem s (word_add (asm_state.regs s n) a)) :
                                word (Fin 16)) :
                            word (Fin 24)) :
                        word (Fin 32)) :
                    word (Fin 40)) :
                word (Fin 48)) :
            word (Fin 56)) := by replayed

/- HOL4:  [] ∀r. (2 >< 0) r ≠ 4w ∧ (2 >< 0) r ≠ 5w ⇒ r = RegNot4or5 r -/
theorem mem_lem6 (r : word (Fin 4)) :
    ¬(word_extract 2 0 r : word (Fin 3)) = n2w 4 ∧ ¬(word_extract 2 0 r : word (Fin 3)) = n2w 5 → r = RegNot4or5 r := by replayed

/- HOL4:  [] ∀r. (2 >< 0) r ≠ 4w ⇒ r = RegNot4 r -/
theorem mem_lem7 (r : word (Fin 4)) : ¬(word_extract 2 0 r : word (Fin 3)) = n2w 4 → r = RegNot4 r := by replayed

/- HOL4:  [] ∀r n. ¬(3 < n) ∧ Abbrev (r = n2w n) ⇒ num2Zreg (w2n r) ≠ RSP ∧ num2Zreg (w2n r) ≠ RBP ∧ num2Zreg (w2n r) ≠ RSI ∧ num2Zreg (w2n r) ≠ RDI -/
theorem mem_lem8 (r : word (Fin 4)) (n : Nat) :
    ¬3 < n ∧ Abbrev (r = n2w n) →
      ¬num2Zreg (w2n r) = Zreg.RSP ∧
        ¬num2Zreg (w2n r) = Zreg.RBP ∧ ¬num2Zreg (w2n r) = Zreg.RSI ∧ ¬num2Zreg (w2n r) = Zreg.RDI := by replayed

/- HOL4:  []
∀w m.
    m⦇w + 7w ↦ b7; w + 6w ↦ b6; w + 5w ↦ b5; w + 4w ↦ b4; w + 3w ↦ b3; w + 2w ↦ b2; w + 1w ↦ b1; w ↦ b0⦈ =
    m⦇w ↦ b0; w + 1w ↦ b1; w + 2w ↦ b2; w + 3w ↦ b3; w + 4w ↦ b4; w + 5w ↦ b5; w + 6w ↦ b6; w + 7w ↦ b7⦈ -/
theorem mem_lem14 (b7 : word (Fin 8)) (b6 : word (Fin 8)) (b5 : word (Fin 8)) (b4 : word (Fin 8)) (b3 : word (Fin 8)) (b2 : word (Fin 8)) (b1 : word (Fin 8)) (b0 : word (Fin 8)) (w : word (Fin 64)) (m : word (Fin 64) → word (Fin 8)) :
    UPDATE (word_add w (n2w 7)) b7
        (UPDATE (word_add w (n2w 6)) b6
          (UPDATE (word_add w (n2w 5)) b5
            (UPDATE (word_add w (n2w 4)) b4
              (UPDATE (word_add w (n2w 3)) b3
                (UPDATE (word_add w (n2w 2)) b2 (UPDATE (word_add w (n2w 1)) b1 (UPDATE w b0 m))))))) =
      UPDATE w b0
        (UPDATE (word_add w (n2w 1)) b1
          (UPDATE (word_add w (n2w 2)) b2
            (UPDATE (word_add w (n2w 3)) b3
              (UPDATE (word_add w (n2w 4)) b4
                (UPDATE (word_add w (n2w 5)) b5 (UPDATE (word_add w (n2w 6)) b6 (UPDATE (word_add w (n2w 7)) b7 m))))))) := by replayed

/- HOL4:  [] ∀w v m. m⦇w + 3w ↦ b3; w + 2w ↦ b2; w + 1w ↦ b1; w ↦ b0⦈ = m⦇w ↦ b0; w + 1w ↦ b1; w + 2w ↦ b2; w + 3w ↦ b3⦈ -/
theorem mem_lem15 (b3 : word (Fin 8)) (b2 : word (Fin 8)) (b1 : word (Fin 8)) (b0 : word (Fin 8)) (w : word (Fin 64)) (v : word (Fin 64)) (m : word (Fin 64) → word (Fin 8)) :
    UPDATE (word_add w (n2w 3)) b3 (UPDATE (word_add w (n2w 2)) b2 (UPDATE (word_add w (n2w 1)) b1 (UPDATE w b0 m))) =
      UPDATE w b0 (UPDATE (word_add w (n2w 1)) b1 (UPDATE (word_add w (n2w 2)) b2 (UPDATE (word_add w (n2w 3)) b3 m))) := by replayed

/- HOL4:  [] ∀w v m. m⦇w + 1w ↦ b1; w ↦ b0⦈ = m⦇w ↦ b0; w + 1w ↦ b1⦈ -/
theorem mem_lem15b (b1 : word (Fin 8)) (b0 : word (Fin 8)) (w : word (Fin 64)) (v : word (Fin 64)) (m : word (Fin 64) → word (Fin 8)) :
    UPDATE (word_add w (n2w 1)) b1 (UPDATE w b0 m) = UPDATE w b0 (UPDATE (word_add w (n2w 1)) b1 m) := by replayed

/- HOL4:  [] ∀w a b. (7 >< 0) w::a::b = I (w2w w)::a::b -/
theorem cmp_lem4 (w : word (Fin 64)) (a : word (Fin 8)) (b : List (word (Fin 8))) :
    word_extract 7 0 w :: a :: b = I (w2w w) :: a :: b := by replayed

/- HOL4:  [] ∀c. 0xFFFFFFFFFFFFFF80w ≤ c ∧ c ≤ 127w ⇒ (if (7 >< 7) c = 1w then 0xFFFFFFFFFFFFFF00w else 0w) ‖ (7 >< 0) c = c -/
theorem cmp_lem5 (c : word (Fin 64)) :
    word_le (n2w 18446744073709551488) c ∧ word_le c (n2w 127) →
      word_or (if (word_extract 7 7 c : word (Fin 8)) = n2w 1 then n2w 18446744073709551360 else n2w 0)
          (word_extract 7 0 c) =
        c := by replayed

/- HOL4:  [] ∀c. 0xFFFFFFFF80000000w ≤ c ∧ c ≤ 0x7FFFFFFFw ⇒ (if (31 >< 31) c = 1w then 0xFFFFFFFF00000000w else 0w) ‖ (31 >< 0) c = c -/
theorem cmp_lem6 (c : word (Fin 64)) :
    word_le (n2w 18446744071562067968) c ∧ word_le c (n2w 2147483647) →
      word_or (if (word_extract 31 31 c : word (Fin 32)) = n2w 1 then n2w 18446744069414584320 else n2w 0)
          (word_extract 31 0 c) =
        c := by replayed

/- HOL4:  [] ∀rm. is_rax rm ⇔ Zr RAX = rm -/
theorem cmp_lem7 (rm : Zrm) : x64.is_rax rm = (Zrm.Zr Zreg.RAX = rm) := by replayed

/- HOL4:  [] ∀n. n < 16 ⇒ (RAX = num2Zreg n ⇔ n = 0) -/
theorem is_rax (n : Nat) : n < 16 → (Zreg.RAX = num2Zreg n) = (n = 0) := by replayed

/- HOL4:  [] ∀n. n < 16 ⇒ (RDX = num2Zreg n ⇔ n = 2) -/
theorem is_rdx (n : Nat) : n < 16 → (Zreg.RDX = num2Zreg n) = (n = 2) := by replayed

/- HOL4:  []
(∀n. n < 8 ⇒ (3 >< 3) (n2w n) = 0w) ∧ (∀n. n < 8 ⇒ (3 >< 3) (w2w (n2w n)) = 0w) ∧ (∀n. n < 8 ⇒ ¬word_bit 3 (n2w n)) ∧
  (∀n. n < 16 ∧ ¬(n < 8) ⇒ (3 >< 3) (n2w n) = 1w) ∧ ∀n. n < 16 ∧ ¬(n < 8) ⇒ word_bit 3 (n2w n) -/
theorem xmm_reg :
    (∀ (n : Nat), n < 8 → (word_extract 3 3 (n2w n : word (Fin 4)) : word (Fin 1)) = n2w 0) ∧
      (∀ (n : Nat), n < 8 → (word_extract 3 3 (w2w (n2w n : word (Fin 3)) : word (Fin 4)) : word (Fin 1)) = n2w 0) ∧
        (∀ (n : Nat), n < 8 → ¬word_bit 3 (n2w n : word (Fin 4))) ∧
          (∀ (n : Nat), n < 16 ∧ ¬n < 8 → (word_extract 3 3 (n2w n : word (Fin 4)) : word (Fin 1)) = n2w 1) ∧
            ∀ (n : Nat), n < 16 ∧ ¬n < 8 → word_bit 3 (n2w n : word (Fin 4)) := by replayed

/- HOL4:  []
(∀n r. n < 8 ∧ Abbrev (r = n2w n) ⇒ RexReg (F,v2w [r ' 2; r ' 1; r ' 0]) = num2Zreg n) ∧
  ∀n r. ¬(n < 8) ∧ n < 16 ∧ Abbrev (r = n2w n) ⇒ RexReg (T,v2w [r ' 2; r ' 1; r ' 0]) = num2Zreg n -/
theorem xmm_reg2 :
    (∀ (n : Nat) (r : word (Fin 4)),
        n < 8 ∧ Abbrev (r = n2w n) → RexReg (False, v2w [fcp_index r 2, fcp_index r 1, fcp_index r 0]) = num2Zreg n) ∧
      ∀ (n : Nat) (r : word (Fin 4)),
        ¬n < 8 ∧ n < 16 ∧ Abbrev (r = n2w n) →
          RexReg (True, v2w [fcp_index r 2, fcp_index r 1, fcp_index r 0]) = num2Zreg n := by replayed

/- HOL4:  [] ∀n. n < 8 ⇒ w2w (n2w n) = n2w n -/
theorem xmm_reg3 (n : Nat) : n < 8 → (w2w (n2w n : word (Fin 3)) : word (Fin 4)) = n2w n := by replayed

/- HOL4:  [] ∀w. fp64_abs w = 0x7FFFFFFFFFFFFFFFw && w -/
theorem fp_abs (w : word (Fin 64)) : fp64_abs w = word_and (n2w 9223372036854775807) w := by replayed

/- HOL4:  [] ∀w. fp64_negate w = 0x8000000000000000w ⊕ w -/
theorem fp_neg (w : word (Fin 64)) : fp64_negate w = word_xor (n2w 9223372036854775808) w := by replayed

/- HOL4:  []
(∀a b. fp64_equal a b ⇔ fp64_compare a b = EQ) ∧ (∀a b. fp64_lessThan a b ⇔ fp64_compare a b = LT) ∧
  ∀a b. fp64_lessEqual a b ⇔ fp64_compare a b = LT ∨ fp64_compare a b = EQ -/
theorem fp_compare :
    (∀ (a b : word (Fin 64)), fp64_equal a b = (fp64_compare a b = float_compare_t.EQ)) ∧
      (∀ (a b : word (Fin 64)), fp64_lessThan a b = (fp64_compare a b = float_compare_t.LT)) ∧
        ∀ (a b : word (Fin 64)),
          fp64_lessEqual a b = (fp64_compare a b = float_compare_t.LT ∨ fp64_compare a b = float_compare_t.EQ) := by replayed

/- HOL4:  [] ∀value. fp64_compare value value = if fp64_isNan value then UN else EQ -/
theorem fp64_compare_self (value : word (Fin 64)) :
    fp64_compare value value = if fp64_isNan value then float_compare_t.UN else float_compare_t.EQ := by replayed

/- HOL4:  [] ∀i w. w2i w = i ⇒ -2147483648 ≤ i ∧ i ≤ 2147483647 -/
theorem fp_to_int_lem (i : Int) (w : word (Fin 32)) :
    w2i w = i → -int_of_num 2147483648 ≤ i ∧ i ≤ int_of_num 2147483647 := by replayed

/- HOL4:  [] ∀i. -2147483648 ≤ i ∧ i ≤ 2147483647 ⇒ 0xFFFFFFFF80000000w ≤ i2w i ∧ i2w i ≤ 0x7FFFFFFFw -/
theorem imm_lem (i : Int) :
    -int_of_num 2147483648 ≤ i ∧ i ≤ int_of_num 2147483647 →
      word_le (n2w 18446744071562067968 : word (Fin 64)) (i2w i) ∧ word_le (i2w i : word (Fin 64)) (n2w 2147483647) := by replayed

/- HOL4:  [] ∀i. x64_enc i ≠ [] -/
theorem x64_encoding (i : asm) : ¬x64_enc i = [] := by replayed

/- HOL4:  [] ∀cmp. x64_cmp cmp ≠ Z_P -/
theorem x64_cmp_neq_p (cmp : asm.cmp) : ¬x64_cmp cmp = Zcond.Z_P := by replayed

/- HOL4:  [] -2147483648 ≤ i ∧ i ≤ 2147483654 ⇒ w2i (i2w i) = i -/
theorem offset_i2w_signed (i : Int) :
    -int_of_num 2147483648 ≤ i ∧ i ≤ int_of_num 2147483654 → w2i (i2w i : word (Fin 64)) = i := by replayed

/- HOL4:  []
(-2147483635 ≤ i ∧ i ≤ 2147483652 ⇒ 0xFFFFFFFF8000000Dw ≤ i2w i ∧ i2w i ≤ 0x80000004w) ∧
  (-2147483641 ≤ i ∧ i ≤ 2147483654 ⇒ 0xFFFFFFFF80000007w ≤ i2w i ∧ i2w i ≤ 0x80000006w) -/
theorem branch_offset_i2w (i : Int) :
    (-int_of_num 2147483635 ≤ i ∧ i ≤ int_of_num 2147483652 →
        word_le (n2w 18446744071562067981 : word (Fin 64)) (i2w i) ∧ word_le (i2w i : word (Fin 64)) (n2w 2147483652)) ∧
      (-int_of_num 2147483641 ≤ i ∧ i ≤ int_of_num 2147483654 →
        word_le (n2w 18446744071562067975 : word (Fin 64)) (i2w i) ∧ word_le (i2w i : word (Fin 64)) (n2w 2147483654)) := by replayed

/- HOL4:  [] target_ok x64_target -/
theorem x64_target_ok : target_ok x64_target := by replayed

/- HOL4: w <₊ 64w ⇒ (5 >< 0) w = w2w w -/
theorem word_extract_6 (w : word (Fin 64)) :
    word_lo w (n2w 64) → (word_extract 5 0 w : word (Fin 6)) = w2w w := by replayed

/- HOL4: encoder_correct x64_target -/
theorem x64_encoder_correct : encoder_correct x64_target := by replayed

end x64_targetProof
