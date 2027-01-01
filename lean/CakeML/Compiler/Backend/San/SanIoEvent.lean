import CakeML.Compiler.Backend.San.SanDefs
import CakeML.Aux.PartA.Concat

/-! Proof of `San.san_io_event_length`, written by an AI prover (milestone 22): the translator does not replay HOL4's evaluation of this example. -/

noncomputable section
open Classical
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace San
set_option autoImplicit false
open HOL
open asm (Addr Arith Binop Const Imm Inst Jump Load Mem Store addr arith asm binop inst memop reg_imm)
open ffi (MappedRead MappedWrite SharedMem ffi_state ffiname io_event shmem_op)
open riscv (TransferControl exception riscv_state instruction Encode Itype Stype UJtype opc ArithI)
open riscv_target (riscv_ast riscv_encode riscv_target riscv_enc)
open targetSem (ffi_interfer_ok machine_config machine_result mmio_pcs_min_index start_pc_ok evaluate)

namespace IoEvent


theorem d_fin (n : Nat) (h : 1 ≤ n) : dimindex (Fin n) = n := _root_.Aux.dimindex_fin n h

theorem num_i (n : Nat) : Num (int_of_num n) = n := by
  have h : (fun m : Nat => if (0:Int) ≤ (n:Int) then (n:Int) = (m : Int) else (n:Int) = -(m : Int)) n := by
    simp
  have := Classical.epsilon_spec (p := fun m : Nat => if (0:Int) ≤ (n:Int) then (n:Int) = (m : Int) else (n:Int) = -(m : Int)) ⟨n, h⟩
  simp only [Int.natCast_nonneg, if_true] at this
  unfold Num int_of_num
  simp only [Int.natCast_nonneg, if_true]
  exact (Int.ofNat.inj this).symm

theorem i2w_ofNat {α : Type} (n : Nat) : (i2w (int_of_num n) : word α) = n2w n := by
  unfold i2w
  rw [if_neg (by simp [int_of_num]), num_i]

theorem i2w_neg {α : Type} (n : Nat) (h : 0 < n) : (i2w (-int_of_num n) : word α) = -(n2w n) := by
  unfold i2w
  rw [if_pos (by simp only [int_of_num]; omega)]
  rw [Int.neg_neg, num_i]

theorem toNat_w2w {α β : Type} (w : word α) : (w2w w : word β).toNat = w.toNat % 2 ^ dimindex β := by
  simp [w2w, n2w, w2n, BitVec.toNat_ofNat]
theorem toNat_ext {α β : Type} (h l : Nat) (w : word α) :
    (word_extract h l w : word β).toNat = ((w.toNat / 2 ^ l % 2 ^ (h + 1 - l)) % 2 ^ dimindex α) % 2 ^ dimindex β := by
  simp [word_extract, toNat_w2w, word_bits, BITS, n2w, w2n, BitVec.toNat_ofNat]
theorem toNat_cat {γ : Type} {n m : Nat} (v : word (Fin n)) (w : word (Fin m)) (hn : 0 < n) (hm : 0 < m) :
    (word_concat v w : word γ).toNat = (v.toNat * 2 ^ m + w.toNat) % 2 ^ dimindex γ := by
  rw [_root_.Aux.word_concat_eq v w (_root_.Aux.dimindex_sum_fin n m hn hm)]
  have e : 2 ^ dimindex (Fin m) = 2 ^ m := congrArg _ (d_fin m hm)
  simp only [n2w, w2n, BitVec.toNat_ofNat, e]

theorem b1 {a b : word (Fin 8)} (h : a.toNat = b.toNat) : a = b := BitVec.eq_of_toNat_eq h

local macro "wsimp" : tactic =>
  `(tactic| simp (discharger := decide) only [toNat_ext, toNat_cat, toNat_w2w, d_fin, n2w, BitVec.toNat_ofNat])

theorem enc1 : riscv_encode (instruction.ArithI (ArithI.ORI (n2w 5, n2w 0, n2w 0))) = [n2w 0x93, n2w 0x62, n2w 0, n2w 0] := by
  simp only [riscv_encode, Encode, Itype, opc, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply BitVec.eq_of_toNat_eq <;> wsimp

theorem enc2 : riscv_encode (instruction.Load (riscv.Load.LD (n2w 6, n2w 5, n2w 3616))) = [n2w 0x03, n2w 0xB3, n2w 0x02, n2w 0xE2] := by
  simp only [riscv_encode, Encode, Itype, opc, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply BitVec.eq_of_toNat_eq <;> wsimp
theorem enc3 : riscv_encode (instruction.ArithI (ArithI.ADDI (n2w 7, n2w 6, n2w 1))) = [n2w 0x93, n2w 0x03, n2w 0x13, n2w 0x00] := by
  simp only [riscv_encode, Encode, Itype, opc, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply BitVec.eq_of_toNat_eq <;> wsimp
theorem enc4 : riscv_encode (instruction.Store (riscv.Store.SD (n2w 5, n2w 7, n2w 3624))) = [n2w 0x23, n2w 0xB4, n2w 0x72, n2w 0xE2] := by
  simp only [riscv_encode, Encode, Stype, opc, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply BitVec.eq_of_toNat_eq <;> wsimp
theorem msb_iff {α : Type} (w : word α) : word_msb w ↔ w.toNat.testBit (dimindex α - 1) = true := by
  have := _root_.Aux.dimindex_pos α
  unfold word_msb fcp_index
  rw [if_pos (by omega), BitVec.getLsbD]
theorem bit_iff {α : Type} (b : Nat) (w : word α) (h : b < dimindex α) : word_bit b w ↔ w.toNat.testBit b = true := by
  unfold word_bit fcp_index
  rw [if_pos h, BitVec.getLsbD]
  exact ⟨fun h => h.2, fun x => ⟨by omega, x⟩⟩

theorem enc5 : riscv_encode (instruction.Branch (riscv.Branch.JAL (n2w 0, n2w 0xFFFF0))) = [n2w 0x6F, n2w 0xF0, n2w 0x1F, n2w 0xFE] := by
  have h : ∀ b, b < 20 → (word_bit b (n2w 0xFFFF0 : word (Fin 20)) ↔ Nat.testBit 0xFFFF0 b = true) := by
    intro b hb
    rw [bit_iff _ _ (by rw [d_fin 20 (by decide)]; exact hb)]
    have e : 2 ^ dimindex (Fin 20) = 2 ^ 20 := congrArg _ (d_fin 20 (by decide))
    simp only [n2w, BitVec.toNat_ofNat, e]
  have v : ∀ (p : Prop), p → (v2w [p] : word (Fin 1)) = n2w 1 := by
    intro p hp; simp [v2w, hp]
  simp only [riscv_encode, Encode, UJtype, opc, List.cons.injEq, and_true]
  rw [v _ ((h 19 (by decide)).2 (by decide)), v _ ((h 10 (by decide)).2 (by decide))]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply BitVec.eq_of_toNat_eq <;> wsimp

theorem sw0 : (sw2sw (word_extract 11 0 (n2w 0 : word (Fin 64)) : word (Fin 12)) : word (Fin 64)) = n2w 0 := by
  have h0 : (word_extract 11 0 (n2w 0 : word (Fin 64)) : word (Fin 12)) = n2w 0 := by
    apply BitVec.eq_of_toNat_eq; wsimp
  have h1 : ¬ word_msb (n2w 0 : word (Fin 12)) := by simp [msb_iff, n2w]
  have h2 : w2n (n2w 0 : word (Fin 12)) = 0 := by simp [n2w, w2n]
  rw [h0]; unfold sw2sw w2i; rw [if_neg h1, h2]
  exact i2w_ofNat 0

theorem ast1 : riscv_ast (Inst (Const 5 (int_of_num 0))) = [instruction.ArithI (ArithI.ORI (n2w 5, n2w 0, n2w 0))] := by
  have h0 : (word_extract 11 0 (n2w 0 : word (Fin 64)) : word (Fin 12)) = n2w 0 := by
    apply BitVec.eq_of_toNat_eq; wsimp
  simp only [riscv_ast, i2w_ofNat]
  rw [if_pos sw0.symm, h0]
theorem ast2 : riscv_ast (Inst (Mem Load 6 (Addr 5 (int_of_num 20000)))) = [instruction.Load (riscv.Load.LD (n2w 6, n2w 5, n2w 3616))] := by
  have h : (w2w (n2w 20000 : word (Fin 64)) : word (Fin 12)) = n2w 3616 := by
    apply BitVec.eq_of_toNat_eq; wsimp
  simp only [riscv_ast, riscv_target.riscv_memop, i2w_ofNat, h]
theorem ast3 : riscv_ast (Inst (Arith (Binop asm.Add 7 6 (Imm (int_of_num 1))))) = [instruction.ArithI (ArithI.ADDI (n2w 7, n2w 6, n2w 1))] := by
  have h : (w2w (n2w 1 : word (Fin 64)) : word (Fin 12)) = n2w 1 := by
    apply BitVec.eq_of_toNat_eq; wsimp
  simp only [riscv_ast, riscv_target.riscv_bop_i, i2w_ofNat, h]
theorem ast4 : riscv_ast (Inst (Mem Store 7 (Addr 5 (int_of_num 20008)))) = [instruction.Store (riscv.Store.SD (n2w 5, n2w 7, n2w 3624))] := by
  have h : (w2w (n2w 20008 : word (Fin 64)) : word (Fin 12)) = n2w 3624 := by
    apply BitVec.eq_of_toNat_eq; wsimp
  simp only [riscv_ast, riscv_target.riscv_memop, i2w_ofNat, h]
theorem ast5 : riscv_ast (Jump (-int_of_num 32)) = [instruction.Branch (riscv.Branch.JAL (n2w 0, n2w 0xFFFF0))] := by
  have e64 : 2 ^ dimindex (Fin 64) = 2 ^ 64 := congrArg _ (d_fin 64 (by decide))
  have d64 := d_fin 64 (by decide)
  have i32 : (i2w (-int_of_num 32) : word (Fin 64)) = -(n2w 32) := i2w_neg 32 (by decide)
  have t : (-(n2w 32 : word (Fin 64))).toNat = 2 ^ 64 - 32 := by
    simp only [BitVec.toNat_neg, n2w, BitVec.toNat_ofNat, e64]
  have tb : (n2w 18446744073708503040 : word (Fin 64)).toNat = 18446744073708503040 := by
    simp only [n2w, BitVec.toNat_ofNat, e64]
  have ts : (n2w 1048575 : word (Fin 64)).toNat = 1048575 := by
    simp only [n2w, BitVec.toNat_ofNat, e64]
  have c : word_le (n2w 18446744073708503040 : word (Fin 64)) (-(n2w 32)) ∧ word_le (-(n2w 32) : word (Fin 64)) (n2w 1048575) := by
    have m1 : word_msb (n2w 18446744073708503040 : word (Fin 64)) := by rw [msb_iff, tb, d64]; decide
    have m2 : word_msb (-(n2w 32) : word (Fin 64)) := by rw [msb_iff, t, d64]; decide
    have m3 : ¬ word_msb (n2w 1048575 : word (Fin 64)) := by rw [msb_iff, ts, d64]; decide
    constructor
    · unfold word_le
      rw [if_pos (propext ⟨fun _ => m2, fun _ => m1⟩)]
      unfold w2n; rw [tb, t]; decide
    · unfold word_le
      rw [if_neg (fun h => m3 (h.mp m2))]
      exact m2
  have j : (w2w (word_lsr (-(n2w 32) : word (Fin 64)) 1) : word (Fin 20)) = n2w 0xFFFF0 := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_w2w, word_lsr, BitVec.toNat_ushiftRight, t]
    wsimp
    rfl
  simp only [riscv_ast, i32]
  rw [if_pos c, j]

theorem bool32 (w : word (Fin 32)) : riscv.boolify32 w = (word_bit 31 w, word_bit 30 w, word_bit 29 w, word_bit 28 w, word_bit 27 w, word_bit 26 w, word_bit 25 w, word_bit 24 w, word_bit 23 w, word_bit 22 w, word_bit 21 w, word_bit 20 w, word_bit 19 w, word_bit 18 w, word_bit 17 w, word_bit 16 w, word_bit 15 w, word_bit 14 w, word_bit 13 w, word_bit 12 w, word_bit 11 w, word_bit 10 w, word_bit 9 w, word_bit 8 w, word_bit 7 w, word_bit 6 w, word_bit 5 w, word_bit 4 w, word_bit 3 w, word_bit 2 w, word_bit 1 w, word_bit 0 w) := rfl

theorem bits32 (c b : Nat) (hb : b < 32) {v : Bool} (h : Nat.testBit (c % 2 ^ 32) b = v) :
    word_bit b (n2w c : word (Fin 32)) ↔ v = true := by
  have d32 := d_fin 32 (by decide)
  have e32 : 2 ^ dimindex (Fin 32) = 2 ^ 32 := congrArg _ d32
  rw [bit_iff _ _ (by rw [d32]; exact hb)]
  simp only [n2w, BitVec.toNat_ofNat, e32, h]
theorem eq_true' {p : Prop} (h : p ↔ true = true) : p = True := propext ⟨fun _ => trivial, fun _ => h.2 rfl⟩
theorem eq_false' {p : Prop} (h : p ↔ false = true) : p = False := propext ⟨fun x => by simpa using h.1 x, False.elim⟩

theorem dec1 : riscv.Decode (n2w 25235) = instruction.ArithI (ArithI.ORI (n2w 5, n2w 0, n2w 0)) := by
  have h0 : word_bit 0 (n2w 25235 : word (Fin 32)) = True := eq_true' (bits32 25235 0 (by decide) (by decide))
  have h1 : word_bit 1 (n2w 25235 : word (Fin 32)) = True := eq_true' (bits32 25235 1 (by decide) (by decide))
  have h2 : word_bit 2 (n2w 25235 : word (Fin 32)) = False := eq_false' (bits32 25235 2 (by decide) (by decide))
  have h3 : word_bit 3 (n2w 25235 : word (Fin 32)) = False := eq_false' (bits32 25235 3 (by decide) (by decide))
  have h4 : word_bit 4 (n2w 25235 : word (Fin 32)) = True := eq_true' (bits32 25235 4 (by decide) (by decide))
  have h5 : word_bit 5 (n2w 25235 : word (Fin 32)) = False := eq_false' (bits32 25235 5 (by decide) (by decide))
  have h6 : word_bit 6 (n2w 25235 : word (Fin 32)) = False := eq_false' (bits32 25235 6 (by decide) (by decide))
  have h7 : word_bit 7 (n2w 25235 : word (Fin 32)) = True := eq_true' (bits32 25235 7 (by decide) (by decide))
  have h8 : word_bit 8 (n2w 25235 : word (Fin 32)) = False := eq_false' (bits32 25235 8 (by decide) (by decide))
  have h9 : word_bit 9 (n2w 25235 : word (Fin 32)) = True := eq_true' (bits32 25235 9 (by decide) (by decide))
  have h10 : word_bit 10 (n2w 25235 : word (Fin 32)) = False := eq_false' (bits32 25235 10 (by decide) (by decide))
  have h11 : word_bit 11 (n2w 25235 : word (Fin 32)) = False := eq_false' (bits32 25235 11 (by decide) (by decide))
  have h12 : word_bit 12 (n2w 25235 : word (Fin 32)) = False := eq_false' (bits32 25235 12 (by decide) (by decide))
  have h13 : word_bit 13 (n2w 25235 : word (Fin 32)) = True := eq_true' (bits32 25235 13 (by decide) (by decide))
  have h14 : word_bit 14 (n2w 25235 : word (Fin 32)) = True := eq_true' (bits32 25235 14 (by decide) (by decide))
  have h15 : word_bit 15 (n2w 25235 : word (Fin 32)) = False := eq_false' (bits32 25235 15 (by decide) (by decide))
  have h16 : word_bit 16 (n2w 25235 : word (Fin 32)) = False := eq_false' (bits32 25235 16 (by decide) (by decide))
  have h17 : word_bit 17 (n2w 25235 : word (Fin 32)) = False := eq_false' (bits32 25235 17 (by decide) (by decide))
  have h18 : word_bit 18 (n2w 25235 : word (Fin 32)) = False := eq_false' (bits32 25235 18 (by decide) (by decide))
  have h19 : word_bit 19 (n2w 25235 : word (Fin 32)) = False := eq_false' (bits32 25235 19 (by decide) (by decide))
  have h20 : word_bit 20 (n2w 25235 : word (Fin 32)) = False := eq_false' (bits32 25235 20 (by decide) (by decide))
  have h21 : word_bit 21 (n2w 25235 : word (Fin 32)) = False := eq_false' (bits32 25235 21 (by decide) (by decide))
  have h22 : word_bit 22 (n2w 25235 : word (Fin 32)) = False := eq_false' (bits32 25235 22 (by decide) (by decide))
  have h23 : word_bit 23 (n2w 25235 : word (Fin 32)) = False := eq_false' (bits32 25235 23 (by decide) (by decide))
  have h24 : word_bit 24 (n2w 25235 : word (Fin 32)) = False := eq_false' (bits32 25235 24 (by decide) (by decide))
  have h25 : word_bit 25 (n2w 25235 : word (Fin 32)) = False := eq_false' (bits32 25235 25 (by decide) (by decide))
  have h26 : word_bit 26 (n2w 25235 : word (Fin 32)) = False := eq_false' (bits32 25235 26 (by decide) (by decide))
  have h27 : word_bit 27 (n2w 25235 : word (Fin 32)) = False := eq_false' (bits32 25235 27 (by decide) (by decide))
  have h28 : word_bit 28 (n2w 25235 : word (Fin 32)) = False := eq_false' (bits32 25235 28 (by decide) (by decide))
  have h29 : word_bit 29 (n2w 25235 : word (Fin 32)) = False := eq_false' (bits32 25235 29 (by decide) (by decide))
  have h30 : word_bit 30 (n2w 25235 : word (Fin 32)) = False := eq_false' (bits32 25235 30 (by decide) (by decide))
  have h31 : word_bit 31 (n2w 25235 : word (Fin 32)) = False := eq_false' (bits32 25235 31 (by decide) (by decide))
  unfold riscv.Decode
  rw [bool32]
  simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31]
  simp only [↓reduceIte, not_true_eq_false, not_false_eq_true, and_true, and_false, true_and, false_and, and_self, or_true, true_or, or_false, false_or]
  simp [v2w]


theorem dec3 : riscv.Decode (n2w 1246099) = instruction.ArithI (ArithI.ADDI (n2w 7, n2w 6, n2w 1)) := by
  have h0 : word_bit 0 (n2w 1246099 : word (Fin 32)) = True := eq_true' (bits32 1246099 0 (by decide) (by decide))
  have h1 : word_bit 1 (n2w 1246099 : word (Fin 32)) = True := eq_true' (bits32 1246099 1 (by decide) (by decide))
  have h2 : word_bit 2 (n2w 1246099 : word (Fin 32)) = False := eq_false' (bits32 1246099 2 (by decide) (by decide))
  have h3 : word_bit 3 (n2w 1246099 : word (Fin 32)) = False := eq_false' (bits32 1246099 3 (by decide) (by decide))
  have h4 : word_bit 4 (n2w 1246099 : word (Fin 32)) = True := eq_true' (bits32 1246099 4 (by decide) (by decide))
  have h5 : word_bit 5 (n2w 1246099 : word (Fin 32)) = False := eq_false' (bits32 1246099 5 (by decide) (by decide))
  have h6 : word_bit 6 (n2w 1246099 : word (Fin 32)) = False := eq_false' (bits32 1246099 6 (by decide) (by decide))
  have h7 : word_bit 7 (n2w 1246099 : word (Fin 32)) = True := eq_true' (bits32 1246099 7 (by decide) (by decide))
  have h8 : word_bit 8 (n2w 1246099 : word (Fin 32)) = True := eq_true' (bits32 1246099 8 (by decide) (by decide))
  have h9 : word_bit 9 (n2w 1246099 : word (Fin 32)) = True := eq_true' (bits32 1246099 9 (by decide) (by decide))
  have h10 : word_bit 10 (n2w 1246099 : word (Fin 32)) = False := eq_false' (bits32 1246099 10 (by decide) (by decide))
  have h11 : word_bit 11 (n2w 1246099 : word (Fin 32)) = False := eq_false' (bits32 1246099 11 (by decide) (by decide))
  have h12 : word_bit 12 (n2w 1246099 : word (Fin 32)) = False := eq_false' (bits32 1246099 12 (by decide) (by decide))
  have h13 : word_bit 13 (n2w 1246099 : word (Fin 32)) = False := eq_false' (bits32 1246099 13 (by decide) (by decide))
  have h14 : word_bit 14 (n2w 1246099 : word (Fin 32)) = False := eq_false' (bits32 1246099 14 (by decide) (by decide))
  have h15 : word_bit 15 (n2w 1246099 : word (Fin 32)) = False := eq_false' (bits32 1246099 15 (by decide) (by decide))
  have h16 : word_bit 16 (n2w 1246099 : word (Fin 32)) = True := eq_true' (bits32 1246099 16 (by decide) (by decide))
  have h17 : word_bit 17 (n2w 1246099 : word (Fin 32)) = True := eq_true' (bits32 1246099 17 (by decide) (by decide))
  have h18 : word_bit 18 (n2w 1246099 : word (Fin 32)) = False := eq_false' (bits32 1246099 18 (by decide) (by decide))
  have h19 : word_bit 19 (n2w 1246099 : word (Fin 32)) = False := eq_false' (bits32 1246099 19 (by decide) (by decide))
  have h20 : word_bit 20 (n2w 1246099 : word (Fin 32)) = True := eq_true' (bits32 1246099 20 (by decide) (by decide))
  have h21 : word_bit 21 (n2w 1246099 : word (Fin 32)) = False := eq_false' (bits32 1246099 21 (by decide) (by decide))
  have h22 : word_bit 22 (n2w 1246099 : word (Fin 32)) = False := eq_false' (bits32 1246099 22 (by decide) (by decide))
  have h23 : word_bit 23 (n2w 1246099 : word (Fin 32)) = False := eq_false' (bits32 1246099 23 (by decide) (by decide))
  have h24 : word_bit 24 (n2w 1246099 : word (Fin 32)) = False := eq_false' (bits32 1246099 24 (by decide) (by decide))
  have h25 : word_bit 25 (n2w 1246099 : word (Fin 32)) = False := eq_false' (bits32 1246099 25 (by decide) (by decide))
  have h26 : word_bit 26 (n2w 1246099 : word (Fin 32)) = False := eq_false' (bits32 1246099 26 (by decide) (by decide))
  have h27 : word_bit 27 (n2w 1246099 : word (Fin 32)) = False := eq_false' (bits32 1246099 27 (by decide) (by decide))
  have h28 : word_bit 28 (n2w 1246099 : word (Fin 32)) = False := eq_false' (bits32 1246099 28 (by decide) (by decide))
  have h29 : word_bit 29 (n2w 1246099 : word (Fin 32)) = False := eq_false' (bits32 1246099 29 (by decide) (by decide))
  have h30 : word_bit 30 (n2w 1246099 : word (Fin 32)) = False := eq_false' (bits32 1246099 30 (by decide) (by decide))
  have h31 : word_bit 31 (n2w 1246099 : word (Fin 32)) = False := eq_false' (bits32 1246099 31 (by decide) (by decide))
  unfold riscv.Decode
  rw [bool32]
  simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31]
  simp only [↓reduceIte, not_true_eq_false, not_false_eq_true, and_true, and_false, true_and, false_and, and_self, or_true, true_or, or_false, false_or]
  simp [v2w]

theorem dec5 : riscv.Decode (n2w 4263506031) = instruction.Branch (riscv.Branch.JAL (n2w 0, n2w 0xFFFF0)) := by
  have h0 : word_bit 0 (n2w 4263506031 : word (Fin 32)) = True := eq_true' (bits32 4263506031 0 (by decide) (by decide))
  have h1 : word_bit 1 (n2w 4263506031 : word (Fin 32)) = True := eq_true' (bits32 4263506031 1 (by decide) (by decide))
  have h2 : word_bit 2 (n2w 4263506031 : word (Fin 32)) = True := eq_true' (bits32 4263506031 2 (by decide) (by decide))
  have h3 : word_bit 3 (n2w 4263506031 : word (Fin 32)) = True := eq_true' (bits32 4263506031 3 (by decide) (by decide))
  have h4 : word_bit 4 (n2w 4263506031 : word (Fin 32)) = False := eq_false' (bits32 4263506031 4 (by decide) (by decide))
  have h5 : word_bit 5 (n2w 4263506031 : word (Fin 32)) = True := eq_true' (bits32 4263506031 5 (by decide) (by decide))
  have h6 : word_bit 6 (n2w 4263506031 : word (Fin 32)) = True := eq_true' (bits32 4263506031 6 (by decide) (by decide))
  have h7 : word_bit 7 (n2w 4263506031 : word (Fin 32)) = False := eq_false' (bits32 4263506031 7 (by decide) (by decide))
  have h8 : word_bit 8 (n2w 4263506031 : word (Fin 32)) = False := eq_false' (bits32 4263506031 8 (by decide) (by decide))
  have h9 : word_bit 9 (n2w 4263506031 : word (Fin 32)) = False := eq_false' (bits32 4263506031 9 (by decide) (by decide))
  have h10 : word_bit 10 (n2w 4263506031 : word (Fin 32)) = False := eq_false' (bits32 4263506031 10 (by decide) (by decide))
  have h11 : word_bit 11 (n2w 4263506031 : word (Fin 32)) = False := eq_false' (bits32 4263506031 11 (by decide) (by decide))
  have h12 : word_bit 12 (n2w 4263506031 : word (Fin 32)) = True := eq_true' (bits32 4263506031 12 (by decide) (by decide))
  have h13 : word_bit 13 (n2w 4263506031 : word (Fin 32)) = True := eq_true' (bits32 4263506031 13 (by decide) (by decide))
  have h14 : word_bit 14 (n2w 4263506031 : word (Fin 32)) = True := eq_true' (bits32 4263506031 14 (by decide) (by decide))
  have h15 : word_bit 15 (n2w 4263506031 : word (Fin 32)) = True := eq_true' (bits32 4263506031 15 (by decide) (by decide))
  have h16 : word_bit 16 (n2w 4263506031 : word (Fin 32)) = True := eq_true' (bits32 4263506031 16 (by decide) (by decide))
  have h17 : word_bit 17 (n2w 4263506031 : word (Fin 32)) = True := eq_true' (bits32 4263506031 17 (by decide) (by decide))
  have h18 : word_bit 18 (n2w 4263506031 : word (Fin 32)) = True := eq_true' (bits32 4263506031 18 (by decide) (by decide))
  have h19 : word_bit 19 (n2w 4263506031 : word (Fin 32)) = True := eq_true' (bits32 4263506031 19 (by decide) (by decide))
  have h20 : word_bit 20 (n2w 4263506031 : word (Fin 32)) = True := eq_true' (bits32 4263506031 20 (by decide) (by decide))
  have h21 : word_bit 21 (n2w 4263506031 : word (Fin 32)) = False := eq_false' (bits32 4263506031 21 (by decide) (by decide))
  have h22 : word_bit 22 (n2w 4263506031 : word (Fin 32)) = False := eq_false' (bits32 4263506031 22 (by decide) (by decide))
  have h23 : word_bit 23 (n2w 4263506031 : word (Fin 32)) = False := eq_false' (bits32 4263506031 23 (by decide) (by decide))
  have h24 : word_bit 24 (n2w 4263506031 : word (Fin 32)) = False := eq_false' (bits32 4263506031 24 (by decide) (by decide))
  have h25 : word_bit 25 (n2w 4263506031 : word (Fin 32)) = True := eq_true' (bits32 4263506031 25 (by decide) (by decide))
  have h26 : word_bit 26 (n2w 4263506031 : word (Fin 32)) = True := eq_true' (bits32 4263506031 26 (by decide) (by decide))
  have h27 : word_bit 27 (n2w 4263506031 : word (Fin 32)) = True := eq_true' (bits32 4263506031 27 (by decide) (by decide))
  have h28 : word_bit 28 (n2w 4263506031 : word (Fin 32)) = True := eq_true' (bits32 4263506031 28 (by decide) (by decide))
  have h29 : word_bit 29 (n2w 4263506031 : word (Fin 32)) = True := eq_true' (bits32 4263506031 29 (by decide) (by decide))
  have h30 : word_bit 30 (n2w 4263506031 : word (Fin 32)) = True := eq_true' (bits32 4263506031 30 (by decide) (by decide))
  have h31 : word_bit 31 (n2w 4263506031 : word (Fin 32)) = True := eq_true' (bits32 4263506031 31 (by decide) (by decide))
  unfold riscv.Decode
  rw [bool32]
  simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31]
  simp only [↓reduceIte, not_true_eq_false, not_false_eq_true, and_true, and_false, true_and, false_and, and_self, or_true, true_or, or_false, false_or]
  have a : (v2w [True] : word (Fin 1)) = n2w 1 := by simp [v2w]
  have b : (v2w [True, True, True, True, True, True, True, True] : word (Fin 8)) = n2w 255 := by simp [v2w]
  have c : (v2w [True, True, True, True, True, True, False, False, False, False] : word (Fin 10)) = n2w 1008 := by simp [v2w]
  have d : (v2w [False, False, False, False, False] : word (Fin 5)) = n2w 0 := by simp [v2w]
  have e : riscv.asImm20 (n2w 1, n2w 255, n2w 1, n2w 1008) = n2w 0xFFFF0 := by
    unfold riscv.asImm20
    apply BitVec.eq_of_toNat_eq
    wsimp
  rw [a, b, c, d, e]

/-! program -/

def bytes : List (word (Fin 8)) :=
  [n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
   n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
   n2w 0x93, n2w 0x62, n2w 0, n2w 0,
   n2w 0x03, n2w 0xB3, n2w 0x02, n2w 0xE2,
   n2w 0x93, n2w 0x03, n2w 0x13, n2w 0x00,
   n2w 0x23, n2w 0xB4, n2w 0x72, n2w 0xE2,
   n2w 0x6F, n2w 0xF0, n2w 0x1F, n2w 0xFE]

theorem enc_res : san_enc_result = ([36, 44], [40, 48], bytes) := by
  have z : GENLIST (K (False, GENLIST (K (n2w 0 : word (Fin 8))) lab_to_target.ffi_offset)) 2
      = [(False, List.replicate 16 (n2w 0)), (False, List.replicate 16 (n2w 0))] := rfl
  unfold san_enc_result C add_halt_and_install asts_encode asm2ast san_prog_asm
  simp only [Function.comp_apply, MAP, List.map_cons, List.map_nil, ast1, ast2, ast3, ast4, ast5, FLAT, enc1, enc2, enc3, enc4, enc5, z, APPEND,
    List.append_nil, List.cons_append, List.nil_append, san_flat, if_true, if_false, LENGTH, List.length_cons,
    List.length_nil, List.replicate, bytes]

theorem prog_eq : san_program = bytes := by
  unfold san_program; rw [Function.comp_apply, enc_res]
def M : word (Fin 64) → word (Fin 8) := word_EL san_program (n2w 0 : word (Fin 64))

theorem toN (k : Nat) (h : k < 2 ^ 64) : (n2w k : word (Fin 64)).toNat = k := by
  have e64 : 2 ^ dimindex (Fin 64) = 2 ^ 64 := congrArg _ (d_fin 64 (by decide))
  simp only [n2w, BitVec.toNat_ofNat, e64]
  exact Nat.mod_eq_of_lt h
theorem ne64 (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) : (n2w a : word (Fin 64)) = n2w b ↔ a = b := by
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    rwa [toN a ha, toN b hb] at this
  · intro h; rw [h]
theorem add_n (a b : Nat) : (n2w a : word (Fin 64)) + n2w b = n2w (a + b) := by
  simp only [n2w, BitVec.ofNat_add]
theorem M_at (k : Nat) (h : k < 52) : M (n2w k) = bytes.getD k (n2w 0) := by
  have hl : LENGTH bytes = 52 := rfl
  have hs : word_sub (n2w k : word (Fin 64)) (n2w 0) = n2w k := by
    simp [word_sub, n2w]
  unfold M word_EL
  rw [hs, prog_eq]
  unfold w2n
  rw [toN k (by omega), hl, if_pos h]
  have el : ∀ (l : List (word (Fin 8))) (k : Nat), k < l.length → EL k l = l.getD k (n2w 0) := by
    intro l
    induction l with
    | nil => intro k hk; simp at hk
    | cons a l ih =>
      intro k hk
      cases k with
      | zero => rfl
      | succ k => exact ih k (by simpa using hk)
  exact el bytes k (by simp only [bytes, List.length_cons, List.length_nil]; omega)

/-- the parts of the machine state that execution depends on -/
structure Inv (s : riscv_state) (p : Nat) : Prop where
  proc : s.procID = n2w 0
  mem : s.MEM8 = M
  csr : s.c_MCSR = san_MCSR
  nf : s.c_NextFetch s.procID = none
  ex : s.exception = exception.NoException
  pc : s.c_PC s.procID = n2w p
  r5 : p = 32 ∨ s.c_gpr s.procID (n2w 5) = n2w 0

theorem al (p : Nat) (h : p < 1000) (h4 : p % 4 = 0) : aligned 2 (n2w p : word (Fin 64)) := by
  have d64 := d_fin 64 (by decide)
  have e64 : 2 ^ dimindex (Fin 64) = 2 ^ 64 := congrArg _ d64
  unfold aligned align word_slice
  apply BitVec.eq_of_toNat_eq
  unfold w2n
  rw [toN p (by omega)]
  have : SLICE (dimindex (Fin 64) - 1) 2 p = p := by
    unfold SLICE MOD_2EXP
    rw [show dimindex (Fin 64) - 1 + 1 = 64 by omega]
    rw [Nat.mod_eq_of_lt (by omega : p < 2 ^ 64)]
    omega
  rw [this, toN p (by omega)]

theorem csr_vals {s : riscv_state} {p : Nat} (I : Inv s p) :
    (s.c_MCSR s.procID).mstatus.VM = n2w 0 ∧ (s.c_MCSR s.procID).mcpuid.ArchBase = n2w 2 := by
  rw [I.csr, I.proc]
  unfold san_MCSR san_procID UPDATE
  rw [if_pos rfl]
  exact ⟨rfl, rfl⟩

theorem ok {s : riscv_state} {p : Nat} (I : Inv s p) (h : p < 1000) (h4 : p % 4 = 0) : riscv_target.riscv_ok s := by
  refine ⟨(csr_vals I).1, (csr_vals I).2, I.nf, I.ex, ?_⟩
  rw [I.pc]; exact al p h h4

/-! instruction fetch -/

theorem fetch {s : riscv_state} {p : Nat} (I : Inv s p) (w : Nat)
    (hb : word_bit 1 (M (n2w p)) ∧ word_bit 0 (M (n2w p)))
    (hw : (word_concat (M (n2w p + n2w 3))
            (word_concat (M (n2w p + n2w 2))
              (word_concat (M (n2w p + n2w 1)) (M (n2w p)) : word (Fin 16)) : word (Fin 24)) : word (Fin 32)) = n2w w) :
    riscv_step.Fetch s = (riscv.rawInstType.Word (n2w w), riscv.write'Skip (n2w 4) s) := by
  have v := (csr_vals I).1
  have t : riscv.translateAddr (riscv.PC s, riscv.fetchType.Instruction, riscv.accessType.Read) s
      = (some (riscv.PC s), s) := by
    unfold riscv.translateAddr riscv.vmType riscv.MCSR
    simp only [v, if_true]
  have pc : riscv.PC s = n2w p := I.pc
  unfold riscv_step.Fetch
  rw [t]
  simp only [THE]
  unfold riscv.rawReadInst riscv.boolify8
  simp only [I.mem, pc]
  rw [if_pos hb]
  have m : (riscv.write'Skip (n2w 4) s).MEM8 = M := I.mem
  simp only [m, word_add, hw]

theorem fetch_at {s : riscv_state} {p : Nat} (I : Inv s p) (w : Nat) (b0 b1 b2 b3 : word (Fin 8))
    (hp : p + 3 < 52)
    (h0 : bytes.getD p (n2w 0) = b0) (h1 : bytes.getD (p+1) (n2w 0) = b1)
    (h2 : bytes.getD (p+2) (n2w 0) = b2) (h3 : bytes.getD (p+3) (n2w 0) = b3)
    (hb : word_bit 1 b0 ∧ word_bit 0 b0)
    (hw : (word_concat b3 (word_concat b2 (word_concat b1 b0 : word (Fin 16)) : word (Fin 24)) : word (Fin 32)) = n2w w) :
    riscv_step.Fetch s = (riscv.rawInstType.Word (n2w w), riscv.write'Skip (n2w 4) s) := by
  apply fetch I w <;> simp only [add_n, M_at p (by omega), M_at (p+1) (by omega), M_at (p+2) (by omega),
    M_at (p+3) (by omega), h0, h1, h2, h3]
  · exact hb
  · exact hw

theorem bit8 (c b : Nat) (hb : b < 8) (h : Nat.testBit (c % 2 ^ 8) b = true) : word_bit b (n2w c : word (Fin 8)) := by
  have d8 := d_fin 8 (by decide)
  have e8 : 2 ^ dimindex (Fin 8) = 2 ^ 8 := congrArg _ d8
  rw [bit_iff _ _ (by rw [d8]; exact hb)]
  simp only [n2w, BitVec.toNat_ofNat, e8, h]

theorem f1 {s : riscv_state} (I : Inv s 32) :
    riscv_step.Fetch s = (riscv.rawInstType.Word (n2w 0x00006293), riscv.write'Skip (n2w 4) s) := by
  refine fetch_at I _ (n2w 0x93) (n2w 0x62) (n2w 0) (n2w 0) (by decide) rfl rfl rfl rfl
    ⟨bit8 _ _ (by decide) (by decide), bit8 _ _ (by decide) (by decide)⟩ ?_
  apply BitVec.eq_of_toNat_eq; wsimp
theorem f3 {s : riscv_state} (I : Inv s 40) :
    riscv_step.Fetch s = (riscv.rawInstType.Word (n2w 0x00130393), riscv.write'Skip (n2w 4) s) := by
  refine fetch_at I _ (n2w 0x93) (n2w 0x03) (n2w 0x13) (n2w 0) (by decide) rfl rfl rfl rfl
    ⟨bit8 _ _ (by decide) (by decide), bit8 _ _ (by decide) (by decide)⟩ ?_
  apply BitVec.eq_of_toNat_eq; wsimp
theorem f5 {s : riscv_state} (I : Inv s 48) :
    riscv_step.Fetch s = (riscv.rawInstType.Word (n2w 0xFE1FF06F), riscv.write'Skip (n2w 4) s) := by
  refine fetch_at I _ (n2w 0x6F) (n2w 0xF0) (n2w 0x1F) (n2w 0xFE) (by decide) rfl rfl rfl rfl
    ⟨bit8 _ _ (by decide) (by decide), bit8 _ _ (by decide) (by decide)⟩ ?_
  apply BitVec.eq_of_toNat_eq; wsimp

/-! one machine step -/

/-- an instruction that writes a register and falls through -/
theorem step_reg {s : riscv_state} {p : Nat} (I : Inv s p) (hp : p < 900)
    (w : Nat) (i : instruction) (rd : word (Fin 5)) (val : riscv_state → word (Fin 64))
    (hf : riscv_step.Fetch s = (riscv.rawInstType.Word (n2w w), riscv.write'Skip (n2w 4) s))
    (hd : riscv.Decode (n2w w) = i)
    (hr : ∀ t, riscv.Run i t = riscv.write'GPR (val t, rd) t)
    (hrd : ¬ rd = n2w 0) (h32 : rd = n2w 5 ∨ p ≠ 32)
    (h5 : (n2w 5 : word (Fin 5)) = rd → val (riscv.write'Skip (n2w 4) s) = n2w 0) :
    Inv (riscv_target.riscv_next s) (p + 4) := by
  have key : riscv_step.NextRISCV s =
      some (riscv.write'PC (n2w (p+4)) (riscv.write'gpr (val (riscv.write'Skip (n2w 4) s), rd) (riscv.write'Skip (n2w 4) s))) := by
    unfold riscv_step.NextRISCV
    rw [hf]
    simp only [riscv_step.DecodeAny, hd, hr, riscv.write'GPR, if_pos hrd]
    have ex : (riscv.write'gpr (val (riscv.write'Skip (n2w 4) s), rd) (riscv.write'Skip (n2w 4) s)).exception
        = exception.NoException := I.ex
    have nf : riscv.NextFetch (riscv.write'gpr (val (riscv.write'Skip (n2w 4) s), rd) (riscv.write'Skip (n2w 4) s))
        = none := I.nf
    have sk : riscv.Skip (riscv.write'gpr (val (riscv.write'Skip (n2w 4) s), rd) (riscv.write'Skip (n2w 4) s))
        = n2w 4 := by
      show UPDATE s.procID (n2w 4) s.c_Skip s.procID = n2w 4
      unfold UPDATE; rw [if_pos rfl]
    have pc : riscv.PC (riscv.write'gpr (val (riscv.write'Skip (n2w 4) s), rd) (riscv.write'Skip (n2w 4) s))
        = n2w p := I.pc
    rw [if_neg (not_not_intro ex), nf, sk, pc]
    simp only [riscv_step.update_pc, word_add, add_n]
  unfold riscv_target.riscv_next
  rw [key]
  show Inv (riscv.write'PC (n2w (p+4)) (riscv.write'gpr (val (riscv.write'Skip (n2w 4) s), rd) (riscv.write'Skip (n2w 4) s))) (p+4)
  refine ⟨I.proc, I.mem, I.csr, I.nf, I.ex, ?_, ?_⟩
  · show UPDATE s.procID (n2w (p+4)) s.c_PC s.procID = n2w (p+4)
    unfold UPDATE; rw [if_pos rfl]
  · refine Or.inr ?_
    show UPDATE s.procID (UPDATE rd (val (riscv.write'Skip (n2w 4) s)) (s.c_gpr s.procID)) s.c_gpr s.procID (n2w 5) = n2w 0
    unfold UPDATE; rw [if_pos rfl]
    split
    · rename_i h; exact h5 h.symm
    · rename_i h
      exact I.r5.resolve_left (h32.resolve_left (fun e => h e))

theorem sw12 : (sw2sw (n2w 0 : word (Fin 12)) : word (Fin 64)) = n2w 0 := by
  have h0 : (word_extract 11 0 (n2w 0 : word (Fin 64)) : word (Fin 12)) = n2w 0 := by
    apply BitVec.eq_of_toNat_eq; wsimp
  rw [← h0]; exact sw0

theorem s1 {s : riscv_state} (I : Inv s 32) : Inv (riscv_target.riscv_next s) 36 := by
  refine step_reg I (by decide) 0x00006293 _ (n2w 5)
    (fun t => word_or (riscv.GPR (n2w 0) t) (sw2sw (n2w 0 : word (Fin 12)))) (f1 I) dec1 (fun t => rfl) ?_ (Or.inl rfl) ?_
  · intro h
    have := congrArg BitVec.toNat h
    revert this; wsimp; try decide
  · intro _
    show word_or (riscv.GPR (n2w 0) _) _ = _
    unfold riscv.GPR
    rw [if_pos rfl, sw12]
    simp [word_or, n2w]

theorem s3 {s : riscv_state} (I : Inv s 40) : Inv (riscv_target.riscv_next s) 44 := by
  refine step_reg I (by decide) 0x00130393 _ (n2w 7)
    (fun t => word_add (riscv.GPR (n2w 6) t) (sw2sw (n2w 1 : word (Fin 12)))) (f3 I) dec3 (fun t => rfl) ?_ (Or.inr (by decide)) ?_
  · intro h
    have := congrArg BitVec.toNat h
    revert this; wsimp; try decide
  · intro h
    have := congrArg BitVec.toNat h
    revert this; wsimp; exact fun x => absurd x (by decide)

theorem s5 {s : riscv_state} (I : Inv s 48) : Inv (riscv_target.riscv_next s) 16 := by
  have key : riscv_step.NextRISCV s =
      some (riscv.write'PC (n2w 16) (riscv.write'NextFetch none
        (riscv.branchTo (n2w 16) (riscv.write'Skip (n2w 4) s)))) := by
    unfold riscv_step.NextRISCV
    rw [f5 I]
    have d64 := d_fin 64 (by decide)
    have e64 : 2 ^ dimindex (Fin 64) = 2 ^ 64 := congrArg _ d64
    have pc : riscv.PC (riscv.write'Skip (n2w 4) s) = n2w 48 := I.pc
    have off : (sw2sw (n2w 0xFFFF0 : word (Fin 20)) : word (Fin 64)) = n2w (2 ^ 64 - 16) := by
      have d20 := d_fin 20 (by decide)
      have e20 : 2 ^ dimindex (Fin 20) = 2 ^ 20 := congrArg _ d20
      have t : (n2w 0xFFFF0 : word (Fin 20)).toNat = 0xFFFF0 := by
        simp only [n2w, BitVec.toNat_ofNat, e20]
      have m : word_msb (n2w 0xFFFF0 : word (Fin 20)) := by rw [msb_iff, t, d20]; decide
      have neg : w2n (word_2comp (n2w 0xFFFF0 : word (Fin 20))) = 16 := by
        unfold w2n word_2comp
        rw [BitVec.toNat_neg, t, e20]
      unfold sw2sw w2i
      rw [if_pos m, neg]
      show i2w (-int_of_num 16) = _
      rw [i2w_neg 16 (by decide)]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_neg, toN 16 (by omega), toN _ (by omega), e64]
    have tgt : word_add (n2w 48 : word (Fin 64)) (word_lsl (sw2sw (n2w 0xFFFF0 : word (Fin 20))) 1) = n2w 16 := by
      rw [off]
      apply BitVec.eq_of_toNat_eq
      unfold word_add word_lsl
      rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, toN _ (by omega), toN _ (by omega), toN _ (by omega), e64]
      rfl
    have nb : ¬ word_bit 0 (n2w 16 : word (Fin 64)) := by
      rw [bit_iff 0 _ (by omega), toN _ (by omega)]; decide
    have r : riscv.Run (instruction.Branch (riscv.Branch.JAL (n2w 0, n2w 0xFFFF0))) (riscv.write'Skip (n2w 4) s)
        = riscv.branchTo (n2w 16) (riscv.write'Skip (n2w 4) s) := by
      show riscv.dfn'JAL (n2w 0, n2w 0xFFFF0) _ = _
      simp only [riscv.dfn'JAL, pc, tgt]
      rw [if_neg nb]
      unfold riscv.write'GPR
      simp only [not_true_eq_false, if_false]
    simp only [riscv_step.DecodeAny, dec5, r]
    have ex : (riscv.branchTo (n2w 16) (riscv.write'Skip (n2w 4) s)).exception = exception.NoException := I.ex
    have nf : riscv.NextFetch (riscv.branchTo (n2w 16) (riscv.write'Skip (n2w 4) s))
        = some (riscv.TransferControl.BranchTo (n2w 16)) := by
      show UPDATE s.procID _ s.c_NextFetch s.procID = _
      unfold UPDATE; rw [if_pos rfl]
    rw [if_neg (not_not_intro ex), nf]
    rfl
  unfold riscv_target.riscv_next
  rw [key]
  show Inv (riscv.write'PC (n2w 16) (riscv.write'NextFetch none (riscv.branchTo (n2w 16) (riscv.write'Skip (n2w 4) s)))) 16
  refine ⟨I.proc, I.mem, I.csr, ?_, I.ex, ?_, Or.inr (I.r5.resolve_left (by decide))⟩
  · show UPDATE s.procID none _ s.procID = none
    unfold UPDATE; rw [if_pos rfl]
  · show UPDATE s.procID (n2w 16) s.c_PC s.procID = n2w 16
    unfold UPDATE; rw [if_pos rfl]

/-! the target semantics -/

theorem in_prog (p : Nat) (h : p < 1000) (h0 : p ≠ 0) (h16 : p ≠ 16) : san_config.prog_addresses (n2w p) := by
  have d64 := d_fin 64 (by decide)
  show (((GSPEC fun x : word (Fin 64) => (x, word_lt x (n2w 1000))) (n2w p) ∧ ¬ (n2w p : word (Fin 64)) = n2w 0) ∧
    ¬ (n2w p : word (Fin 64)) = n2w lab_to_target.ffi_offset)
  refine ⟨⟨⟨n2w p, ?_⟩, ?_⟩, ?_⟩
  · have m : ∀ q, q ≤ 1000 → ¬ word_msb (n2w q : word (Fin 64)) := by
      intro q hq
      rw [msb_iff, toN q (by omega), d64, Nat.testBit_lt_two_pow (by omega)]
      decide
    have : word_lt (n2w p : word (Fin 64)) (n2w 1000) := by
      unfold word_lt
      rw [if_pos (propext ⟨fun x => absurd x (m p (by omega)), fun x => absurd x (m 1000 (by omega))⟩)]
      unfold w2n
      rw [toN p (by omega), toN 1000 (by omega)]; exact h
    show (n2w p, True) = (n2w p, _)
    rw [eq_true this]
  · rw [ne64 p 0 (by omega) (by omega)]; exact h0
  · show ¬ (n2w p : word (Fin 64)) = n2w 16
    rw [ne64 p 16 (by omega) (by omega)]; exact h16

theorem pcs : (san_config.ffi_entry_pcs : List (word (Fin 64))) = [n2w 36, n2w 44] := by
  show (MAP n2w ∘ Prod.fst) san_enc_result = _
  rw [Function.comp_apply, enc_res]; rfl
theorem ends : (san_end_ffi_pcs : List (word (Fin 64))) = [n2w 40, n2w 48] := by
  show (MAP n2w ∘ Prod.fst ∘ Prod.snd) san_enc_result = _
  rw [Function.comp_apply, enc_res]; rfl

theorem bim (p : Nat) (h : p + 4 ≤ 52) (h16 : 16 < p) (b0 b1 b2 b3 : word (Fin 8))
    (h0 : bytes.getD p (n2w 0) = b0) (h1 : bytes.getD (p+1) (n2w 0) = b1)
    (h2 : bytes.getD (p+2) (n2w 0) = b2) (h3 : bytes.getD (p+3) (n2w 0) = b3) :
    misc.bytes_in_memory (n2w p) [b0, b1, b2, b3] M san_config.prog_addresses := by
  have one : (1 : word (Fin 64)) = n2w 1 := rfl
  simp only [misc.bytes_in_memory, one, add_n, Nat.add_assoc, Nat.reduceAdd]
  refine ⟨?_, in_prog _ (by omega) (by omega) (by omega), ?_, in_prog _ (by omega) (by omega) (by omega),
    ?_, in_prog _ (by omega) (by omega) (by omega), ?_, in_prog _ (by omega) (by omega) (by omega), trivial⟩
  · rw [M_at _ (by omega), h0]
  · rw [M_at _ (by omega), h1]
  · rw [M_at _ (by omega), h2]
  · rw [M_at _ (by omega), h3]

theorem ev_instr {s : riscv_state} {p p' : Nat} (ffi : ffi_state Unit) (k : Nat) (I : Inv s p)
    (I' : Inv (riscv_target.riscv_next s) p') (hp : p < 1000) (hp4 : p % 4 = 0) (hp' : p' < 1000) (hp'4 : p' % 4 = 0)
    (h0 : p ≠ 0) (h16 : p ≠ 16) (h36 : p ≠ 36) (h44 : p ≠ 44)
    (a : asm) (hb : misc.bytes_in_memory (n2w p) (riscv_enc a) M san_config.prog_addresses)
    (hl : 0 < (riscv_enc a).length) :
    evaluate san_config ffi (k+1) s = evaluate san_config ffi k (riscv_target.riscv_next s) := by
  have gpc : san_config.target.get_pc s = n2w p := I.pc
  have c1 : IN (san_config.target.get_pc s) (DIFF san_config.prog_addresses (LIST_TO_SET san_config.ffi_entry_pcs)) := by
    rw [gpc, pcs]
    refine ⟨in_prog p hp h0 h16, ?_⟩
    show ¬ (n2w p : word (Fin 64)) ∈ [n2w 36, n2w 44]
    simp only [List.mem_cons, List.not_mem_nil, or_false, ne64 p 36 (by omega) (by omega),
      ne64 p 44 (by omega) (by omega)]
    omega
  have c2 : targetSem.encoded_bytes_in_mem san_config.target.config (san_config.target.get_pc s)
      (san_config.target.get_byte s) san_config.prog_addresses := by
    refine ⟨a, 0, ?_, ?_⟩
    · show 0 * 2 ^ 2 < (riscv_enc a).length
      omega
    · rw [gpc]
      show misc.bytes_in_memory (n2w p) (riscv_enc a) s.MEM8 san_config.prog_addresses
      rw [I.mem]; exact hb
  have nx : san_config.next_interfer = K HOL.I := rfl
  have ap : targetSem.apply_oracle san_config.next_interfer (san_config.target.next s)
      = (riscv_target.riscv_next s, san_config.next_interfer) := rfl
  have c3 : EVERY (san_config.target.state_ok) [s, san_config.target.next s, riscv_target.riscv_next s] ∧
      ∀ x : word (Fin 64), ¬ IN x san_config.prog_addresses →
        san_config.target.get_byte (san_config.target.next s) x = san_config.target.get_byte s x := by
    refine ⟨⟨ok I hp hp4, ok I' hp' hp'4, ok I' hp' hp'4, trivial⟩, ?_⟩
    intro x _
    show (riscv_target.riscv_next s).MEM8 x = s.MEM8 x
    rw [I.mem, I'.mem]
  rw [evaluate]
  rw [if_neg (Nat.succ_ne_zero k), if_pos c1, if_pos c2]
  simp only [ap]
  rw [if_pos c3]
  rfl

theorem encs (a : asm) (i : instruction) (l : List (word (Fin 8))) (h : riscv_ast a = [i]) (h' : riscv_encode i = l) :
    riscv_enc a = l := by
  show FLAT (List.map riscv_encode (riscv_ast a)) = l
  rw [h]
  simp [FLAT, h']

theorem e1 {s : riscv_state} (ffi : ffi_state Unit) (k : Nat) (I : Inv s 32) :
    evaluate san_config ffi (k+1) s = evaluate san_config ffi k (riscv_target.riscv_next s) := by
  refine ev_instr ffi k I (s1 I) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (Inst (Const 5 (int_of_num 0))) ?_ ?_
  · rw [encs _ _ _ ast1 enc1]; exact bim 32 (by decide) (by decide) _ _ _ _ rfl rfl rfl rfl
  · rw [encs _ _ _ ast1 enc1]; decide
theorem e3 {s : riscv_state} (ffi : ffi_state Unit) (k : Nat) (I : Inv s 40) :
    evaluate san_config ffi (k+1) s = evaluate san_config ffi k (riscv_target.riscv_next s) := by
  refine ev_instr ffi k I (s3 I) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (Inst (Arith (Binop asm.Add 7 6 (Imm (int_of_num 1))))) ?_ ?_
  · rw [encs _ _ _ ast3 enc3]; exact bim 40 (by decide) (by decide) _ _ _ _ rfl rfl rfl rfl
  · rw [encs _ _ _ ast3 enc3]; simp
theorem e5 {s : riscv_state} (ffi : ffi_state Unit) (k : Nat) (I : Inv s 48) :
    evaluate san_config ffi (k+1) s = evaluate san_config ffi k (riscv_target.riscv_next s) := by
  refine ev_instr ffi k I (s5 I) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (Jump (-int_of_num 32)) ?_ ?_
  · rw [encs _ _ _ ast5 enc5]; exact bim 48 (by decide) (by decide) _ _ _ _ rfl rfl rfl rfl
  · rw [encs _ _ _ ast5 enc5]; simp

theorem mmio : (san_config.mmio_info : List (Nat × word (Fin 8) × addr × Nat × word (Fin 64))) =
    [(0, n2w 0, Addr 5 (int_of_num 20000), 6, n2w 40), (1, n2w 0, Addr 5 (int_of_num 20008), 7, n2w 48)] := by
  show [(0, n2w 0, Addr 5 (int_of_num 20000), 6, EL 0 san_end_ffi_pcs),
    (1, n2w 0, Addr 5 (int_of_num 20008), 7, EL 1 san_end_ffi_pcs)] = _
  rw [ends]; rfl

theorem shared (p : Nat) (h : 20000 ≤ p) (h' : p < 20016) : IN (n2w p : word (Fin 64)) san_config.shared_addresses := by
  have d64 := d_fin 64 (by decide)
  have m : ∀ q, q ≤ 20016 → ¬ word_msb (n2w q : word (Fin 64)) := by
    intro q hq
    rw [msb_iff, toN q (by omega), d64, Nat.testBit_lt_two_pow (by omega)]
    decide
  have eq : ∀ a b, a ≤ 20016 → b ≤ 20016 → word_msb (n2w a : word (Fin 64)) = word_msb (n2w b : word (Fin 64)) :=
    fun a b ha hb => propext ⟨fun x => absurd x (m a ha), fun x => absurd x (m b hb)⟩
  have a1 : word_le (n2w 20000 : word (Fin 64)) (n2w p) := by
    unfold word_le
    rw [if_pos (eq 20000 p (by omega) (by omega))]
    unfold w2n; rw [toN p (by omega), toN 20000 (by omega)]; exact h
  have a2 : word_lt (n2w p : word (Fin 64)) (n2w 20016) := by
    unfold word_lt
    rw [if_pos (eq p 20016 (by omega) (by omega))]
    unfold w2n; rw [toN p (by omega), toN 20016 (by omega)]; exact h'
  refine ⟨n2w p, ?_⟩
  show (n2w p, True) = (n2w p, _)
  rw [eq_true (And.intro a1 a2)]

theorem len_bytes (w : word (Fin 64)) : (word_to_bytes w False).length = 8 := by
  have d64 := d_fin 64 (by decide)
  have l : ∀ n, (word_to_bytes_aux n w False).length = n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => simp [word_to_bytes_aux, ih]
  unfold word_to_bytes
  rw [l, d64]

theorem ffi_call (ffi : ffi_state Unit) (ho : ffi.oracle = san_oracle) (op : _root_.ffi.shmem_op)
    (conf l : List (word (Fin 8))) (hl : l.length = 8) :
    ∃ ffi' l', _root_.ffi.call_FFI ffi (SharedMem op) conf l = _root_.ffi.ffi_result.FFI_return ffi' l' ∧ ffi'.oracle = san_oracle ∧
      ffi'.io_events.length = ffi.io_events.length + 1 := by
  have key : ∃ l', san_oracle (SharedMem op) ffi.ffi_state conf l = _root_.ffi.oracle_result.Oracle_return () l' ∧
      LENGTH l' = LENGTH l := by
    refine ⟨_, rfl, ?_⟩
    split
    · have g : ∀ n, (GENLIST (K (n2w 0 : word (Fin 8))) n).length = n := _root_.Aux.length_GENLIST _
      show (PAD_RIGHT (n2w 0) l.length [n2w 20]).length = l.length
      unfold PAD_RIGHT
      rw [List.length_append, g, hl]; rfl
    · rfl
  obtain ⟨l', h1, h2⟩ := key
  unfold _root_.ffi.call_FFI
  rw [if_pos (by simp), ho, h1]
  simp only [if_pos h2]
  exact ⟨_, _, rfl, rfl, by simp⟩

theorem e2 {s : riscv_state} (ffi : ffi_state Unit) (ho : ffi.oracle = san_oracle) (k : Nat) (I : Inv s 36) :
    ∃ s' ffi', Inv s' 40 ∧ ffi'.oracle = san_oracle ∧ ffi'.io_events.length = ffi.io_events.length + 1 ∧
      evaluate san_config ffi (k+1) s = evaluate san_config ffi' k s' := by
  obtain ⟨ffi', l', hc, ho', hlen⟩ := ffi_call ffi ho MappedRead [n2w 0]
    (word_to_bytes (n2w 20000 : word (Fin 64)) False) (len_bytes _)
  refine ⟨san_ffi_interfer (san_mmio_info (α := Fin 64)) (0 : Nat) (0, (l', s)), ffi', ?_, ho', hlen, ?_⟩
  · have info : (san_mmio_info : List (Nat × word (Fin 8) × addr × Nat × word (Fin 64))) =
        [(0, n2w 0, Addr 5 (int_of_num 20000), 6, n2w 40), (1, n2w 0, Addr 5 (int_of_num 20008), 7, n2w 48)] := mmio
    unfold san_ffi_interfer K
    simp only [if_true, info, ALOOKUP, THE]
    refine ⟨I.proc, I.mem, I.csr, I.nf, I.ex, ?_, Or.inr ?_⟩
    · show UPDATE s.procID (n2w 40) s.c_PC s.procID = n2w 40
      unfold UPDATE; rw [if_pos rfl]
    · show (if s.procID = s.procID ∧ (n2w 5 : word (Fin 5)) = n2w 6 then _ else s.c_gpr s.procID (n2w 5)) = n2w 0
      rw [if_neg]
      · exact I.r5.resolve_left (by decide)
      · intro h
        have := congrArg BitVec.toNat h.2
        revert this; wsimp; exact fun x => absurd x (by decide)
  · have gpc : san_config.target.get_pc s = n2w 36 := I.pc
    have c1 : ¬ IN (san_config.target.get_pc s) (DIFF san_config.prog_addresses (LIST_TO_SET san_config.ffi_entry_pcs)) := by
      rw [gpc, pcs]
      intro h
      exact h.2 (List.mem_cons_self ..)
    have c2 : ¬ san_config.target.get_pc s = san_config.halt_pc := by
      rw [gpc]
      show ¬ (n2w 36 : word (Fin 64)) = n2w 16
      rw [ne64 36 16 (by omega) (by omega)]; omega
    have c3 : ¬ san_config.target.get_pc s = san_config.install_pc := by
      rw [gpc]
      show ¬ (n2w 36 : word (Fin 64)) = n2w 0
      rw [ne64 36 0 (by omega) (by omega)]; omega
    have fi : misc.find_index (san_config.target.get_pc s) san_config.ffi_entry_pcs 0 = some 0 := by
      rw [gpc, pcs]
      unfold misc.find_index
      rw [if_pos rfl]
    have nm : EL 0 san_config.ffi_names = SharedMem MappedRead := rfl
    have al : ALOOKUP san_config.mmio_info 0 = some (n2w 0, Addr 5 (int_of_num 20000), 6, (n2w 40 : word (Fin 64))) := by
      rw [mmio]; simp [ALOOKUP]
    have ad : word_add (san_config.target.get_reg s 5) (i2w (int_of_num 20000)) = (n2w 20000 : word (Fin 64)) := by
      have r : san_config.target.get_reg s 5 = n2w 0 := I.r5.resolve_left (by decide)
      rw [r, i2w_ofNat, word_add, add_n]
    have valid : targetSem.is_valid_mapped_read (san_config.target.get_pc s) (n2w 0) (Addr 5 (int_of_num 20000)) 6
        (n2w 40 : word (Fin 64)) san_config.target s san_config.prog_addresses := by
      unfold targetSem.is_valid_mapped_read
      have n1 : ¬ (n2w 0 : word (Fin 8)) = n2w 1 := by
        intro h
        have := congrArg BitVec.toNat h
        revert this; wsimp; exact fun x => absurd x (by decide)
      rw [if_neg n1, if_pos rfl, gpc]
      show misc.bytes_in_memory (n2w 36) (riscv_enc (Inst (Mem Load 6 (Addr 5 (int_of_num 20000))))) s.MEM8
        san_config.prog_addresses
      rw [encs _ _ _ ast2 enc2, I.mem]
      exact bim 36 (by decide) (by decide) _ _ _ _ rfl rfl rfl rfl
    have cond : (if True then w2n (n2w 20000 : word (Fin 64)) % (dimindex (Fin 64) / 8) = 0 else True) ∧
        IN (n2w 20000 : word (Fin 64)) san_config.shared_addresses ∧
        targetSem.is_valid_mapped_read (san_config.target.get_pc s) (n2w 0) (Addr 5 (int_of_num 20000)) 6
          (n2w 40 : word (Fin 64)) san_config.target s san_config.prog_addresses := by
      refine ⟨?_, shared _ (by omega) (by omega), valid⟩
      rw [if_pos trivial, d_fin 64 (by decide)]
      unfold w2n; rw [toN _ (by omega)]
    rw [evaluate]
    rw [if_neg (Nat.succ_ne_zero k), if_neg c1, if_neg c2, if_neg c3, fi]
    simp only [nm, al, ad]
    rw [if_pos cond, hc]
    rfl

theorem e4 {s : riscv_state} (ffi : ffi_state Unit) (ho : ffi.oracle = san_oracle) (k : Nat) (I : Inv s 44) :
    ∃ s' ffi', Inv s' 48 ∧ ffi'.oracle = san_oracle ∧ ffi'.io_events.length = ffi.io_events.length + 1 ∧
      evaluate san_config ffi (k+1) s = evaluate san_config ffi' k s' := by
  have key : ∃ ffi' l', _root_.ffi.call_FFI ffi (SharedMem MappedWrite) [n2w 0]
      (APPEND (word_to_bytes (san_config.target.get_reg s 7) False) (word_to_bytes (n2w 20008 : word (Fin 64)) False))
      = _root_.ffi.ffi_result.FFI_return ffi' l' ∧ ffi'.oracle = san_oracle ∧
      ffi'.io_events.length = ffi.io_events.length + 1 := by
    unfold _root_.ffi.call_FFI
    have o : ∀ (conf l : List (word (Fin 8))), san_oracle (SharedMem MappedWrite) ffi.ffi_state conf l = _root_.ffi.oracle_result.Oracle_return () l := by
      intro conf l
      show _root_.ffi.oracle_result.Oracle_return () (if _ then _ else l) = _
      rw [if_neg (by simp)]
    rw [if_pos (by simp), ho, o]
    simp only [if_true]
    exact ⟨_, _, rfl, rfl, by simp⟩
  obtain ⟨ffi', l', hc, ho', hlen⟩ := key
  refine ⟨san_ffi_interfer (san_mmio_info (α := Fin 64)) (0 : Nat) (1, (l', s)), ffi', ?_, ho', hlen, ?_⟩
  · have info : (san_mmio_info : List (Nat × word (Fin 8) × addr × Nat × word (Fin 64))) =
        [(0, n2w 0, Addr 5 (int_of_num 20000), 6, n2w 40), (1, n2w 0, Addr 5 (int_of_num 20008), 7, n2w 48)] := mmio
    unfold san_ffi_interfer K
    simp only [Nat.one_ne_zero, if_false, if_true, info, ALOOKUP, THE, Nat.zero_ne_one]
    refine ⟨I.proc, I.mem, I.csr, I.nf, I.ex, ?_, Or.inr (I.r5.resolve_left (by decide))⟩
    show UPDATE s.procID (n2w 48) s.c_PC s.procID = n2w 48
    unfold UPDATE; rw [if_pos rfl]
  · have gpc : san_config.target.get_pc s = n2w 44 := I.pc
    have c1 : ¬ IN (san_config.target.get_pc s) (DIFF san_config.prog_addresses (LIST_TO_SET san_config.ffi_entry_pcs)) := by
      rw [gpc, pcs]
      intro h
      exact h.2 (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have c2 : ¬ san_config.target.get_pc s = san_config.halt_pc := by
      rw [gpc]
      show ¬ (n2w 44 : word (Fin 64)) = n2w 16
      rw [ne64 44 16 (by omega) (by omega)]; omega
    have c3 : ¬ san_config.target.get_pc s = san_config.install_pc := by
      rw [gpc]
      show ¬ (n2w 44 : word (Fin 64)) = n2w 0
      rw [ne64 44 0 (by omega) (by omega)]; omega
    have fi : misc.find_index (san_config.target.get_pc s) san_config.ffi_entry_pcs 0 = some 1 := by
      rw [gpc, pcs]
      unfold misc.find_index
      rw [if_neg (by rw [ne64 36 44 (by omega) (by omega)]; omega)]
      unfold misc.find_index
      rw [if_pos rfl]
    have nm : EL 1 san_config.ffi_names = SharedMem MappedWrite := rfl
    have al : ALOOKUP san_config.mmio_info 1 = some (n2w 0, Addr 5 (int_of_num 20008), 7, (n2w 48 : word (Fin 64))) := by
      rw [mmio]; simp [ALOOKUP]
    have ad : word_add (san_config.target.get_reg s 5) (i2w (int_of_num 20008)) = (n2w 20008 : word (Fin 64)) := by
      have r : san_config.target.get_reg s 5 = n2w 0 := I.r5.resolve_left (by decide)
      rw [r, i2w_ofNat, word_add, add_n]
    have valid : targetSem.is_valid_mapped_write (san_config.target.get_pc s) (n2w 0) (Addr 5 (int_of_num 20008)) 7
        (n2w 48 : word (Fin 64)) san_config.target s san_config.prog_addresses := by
      unfold targetSem.is_valid_mapped_write
      have n1 : ¬ (n2w 0 : word (Fin 8)) = n2w 1 := by
        intro h
        have := congrArg BitVec.toNat h
        revert this; wsimp; exact fun x => absurd x (by decide)
      rw [if_neg n1, if_pos rfl, gpc]
      show misc.bytes_in_memory (n2w 44) (riscv_enc (Inst (Mem Store 7 (Addr 5 (int_of_num 20008))))) s.MEM8
        san_config.prog_addresses
      rw [encs _ _ _ ast4 enc4, I.mem]
      exact bim 44 (by decide) (by decide) _ _ _ _ rfl rfl rfl rfl
    have cond : (if True then w2n (n2w 20008 : word (Fin 64)) % (dimindex (Fin 64) / 8) = 0 else True) ∧
        IN (n2w 20008 : word (Fin 64)) san_config.shared_addresses ∧
        targetSem.is_valid_mapped_write (san_config.target.get_pc s) (n2w 0) (Addr 5 (int_of_num 20008)) 7
          (n2w 48 : word (Fin 64)) san_config.target s san_config.prog_addresses := by
      refine ⟨?_, shared _ (by omega) (by omega), valid⟩
      rw [if_pos trivial, d_fin 64 (by decide)]
      unfold w2n; rw [toN _ (by omega)]
    rw [evaluate]
    rw [if_neg (Nat.succ_ne_zero k), if_neg c1, if_neg c2, if_neg c3, fi]
    simp only [nm, al, ad]
    rw [if_pos cond]
    simp only [if_true]
    rw [hc]
    rfl

theorem halt {s : riscv_state} (ffi : ffi_state Unit) (k : Nat) (I : Inv s 16) :
    Prod.snd (Prod.snd (evaluate san_config ffi (k+1) s)) = ffi := by
  have gpc : san_config.target.get_pc s = n2w 16 := I.pc
  have c1 : ¬ IN (san_config.target.get_pc s) (DIFF san_config.prog_addresses (LIST_TO_SET san_config.ffi_entry_pcs)) := by
    rw [gpc]
    intro h
    exact h.1.2 rfl
  have c2 : san_config.target.get_pc s = san_config.halt_pc := gpc
  rw [evaluate, if_neg (Nat.succ_ne_zero k), if_neg c1, if_pos c2]

theorem init : Inv san_init_machine_state 32 := by
  refine ⟨rfl, rfl, rfl, ?_, rfl, ?_, Or.inl rfl⟩
  · unfold san_init_machine_state
    simp only [UPDATE, if_true]
  · unfold san_init_machine_state
    simp only [UPDATE, if_true]
    rfl

/-- HOL4 computes this with EVAL. Here the ten steps of the machine are followed one by one. -/
theorem san_io_event_length : LENGTH (ffi_state.io_events (Prod.snd (Prod.snd (san_result 10)))) = 2 := by
  unfold san_result
  have o0 : san_init_ffi_state.oracle = san_oracle := rfl
  have I0 := init
  have I1 := s1 I0
  rw [e1 _ 9 I0]
  obtain ⟨t2, f2, I2, o2, l2, h2⟩ := e2 san_init_ffi_state o0 8 I1
  rw [h2, e3 _ 7 I2]
  obtain ⟨t4, f4, I4, o4, l4, h4⟩ := e4 f2 o2 6 (s3 I2)
  rw [h4, e5 _ 5 I4, halt _ 4 (s5 I4)]
  show f4.io_events.length = 2
  rw [l4, l2]; rfl

end IoEvent
end San
