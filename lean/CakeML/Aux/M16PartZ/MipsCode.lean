import CakeML.Aux.M16PartZ.ReadAsm

noncomputable section
namespace Aux.M16PartZ
open Classical HOL semanticPrimitives mlstring ml_prog «namespace» ast
open ml_translator hiding Eq And
open Aux.M5PartA
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

open mips_target

theorem capWord (r : Nat) : (n2w (cap r) : word (Fin 5)) = n2w r := by
  apply BitVec.eq_of_toNat_eq
  simp only [n2w, BitVec.toNat_ofNat, _root_.Aux.dimindex_fin 5 (by decide)]
  unfold cap modulus
  split <;> omega

theorem capMinus32 (r : Nat) : (n2w (cap r - 32) : word (Fin 5)) = n2w (r - 32) := by
  apply BitVec.eq_of_toNat_eq
  simp only [n2w, BitVec.toNat_ofNat, _root_.Aux.dimindex_fin 5 (by decide)]
  unfold cap modulus
  split <;> omega

theorem cap64 (r : Nat) : (n2w (cap r) : word64) = n2w r := by
  apply BitVec.eq_of_toNat_eq
  simp only [n2w, BitVec.toNat_ofNat, _root_.Aux.dimindex_64]
  unfold cap modulus
  split <;> omega

theorem clipAbs (x : Int) : Num (clip x) = cap (Num x) := by
  rw [numAbs, numAbs, clip]
  split <;> omega

theorem clipWord (x : Int) : (i2w (clip x) : word64) = i2w x := by
  have hs : clip x < 0 ↔ x < 0 := by
    unfold clip cap modulus
    split <;> split <;> omega
  have neg (i : Int) : Num (-i) = Num i := by simp [numAbs]
  simp only [i2w, hs, neg, clipAbs, cap64]

theorem cap31 (x : Nat) : cap x = 31 ↔ x = 31 := by
  unfold cap modulus
  split <;> omega

theorem clipNegOne (x : Int) : clip x = -int_of_num 1 ↔ x = -int_of_num 1 := by
  unfold clip cap modulus int_of_num
  split <;> split <;> omega

theorem normShiftEq (s : shift) : normShift s = s := by cases s <;> rfl
theorem normMemopEq (m : asm.memop) : normMemop m = m := by cases m <;> rfl
theorem normCmpEq (m : asm.cmp) : normCmp m = m := by cases m <;> rfl
theorem normBinopEq (m : asm.binop) : normBinop m = m := by cases m <;> rfl
theorem normSumEq (m : Sum asm.binop asm.cmp) : normSum m = m := by
  cases m <;> simp [normSum, normCmpEq, normBinopEq]

theorem shiftImm (s : shift) (r t : Nat) (i : Int) :
    mips_ast (.Inst (.Arith (.Shift s (cap r) (cap t) (.Imm (clip i))))) =
      mips_ast (.Inst (.Arith (.Shift s r t (.Imm i)))) := by
  have h1 : cap (Num i) < 32 ↔ Num i < 32 := by unfold cap modulus; split <;> omega
  have h2 : cap (Num i) = 32 ↔ Num i = 32 := by unfold cap modulus; split <;> omega
  have h3 : 32 - cap (Num i) = 32 - Num i := by unfold cap modulus; split <;> omega
  have h4 : 64 - cap (Num i) = 64 - Num i := by unfold cap modulus; split <;> omega
  by_cases h : Num i < 32 <;>
    simp only [mips_ast, clipAbs, h1, h2, h3, h4, h, if_true, if_false, capWord, capMinus32]

theorem arithCap (a : asm.arith) :
    mips_ast (.Inst (.Arith (normArith a))) = mips_ast (.Inst (.Arith a)) := by
  cases a
  case Binop b r t ri =>
    cases ri <;> cases b <;>
      simp only [normArith, normBinopEq, normRegImm, mips_ast, capWord, clipWord, clipNegOne]
  case Shift s r t ri =>
    cases ri
    · simp only [normArith, normShiftEq, normRegImm, mips_ast, capWord]
    · simp only [normArith, normShiftEq, normRegImm, shiftImm]
  all_goals simp only [normArith, mips_ast, capWord]

theorem instCap (a : asm.inst) :
    mips_ast (.Inst (normInst a)) = mips_ast (.Inst a) := by
  cases a
  case Arith => exact arithCap _
  case Mem m r a => cases a; simp only [normInst, normMemopEq, normAddr, mips_ast, capWord, clipWord]
  case FP f => cases f <;> simp only [normInst, normFp, mips_ast, mips_fp_cmp, capWord]
  all_goals simp only [normInst, mips_ast, capWord, clipWord]

theorem encCap (a : asm.asm) : mips_enc (normAsm a) = mips_enc a := by
  unfold mips_enc Function.comp
  apply congrArg
  cases a
  case Inst => exact instCap _
  case JumpCmp b r ri i =>
    cases ri <;> simp only [normAsm, normCmpEq, normRegImm, mips_ast, capWord, clipWord]
  all_goals simp only [normAsm, mips_ast, capWord, clipWord, cap31]

theorem immClip (b : Sum asm.binop asm.cmp) (i : Int) :
    mips_config.valid_imm b (clip i) = mips_config.valid_imm b i := by
  simp only [mips_config, int_of_num]
  unfold clip cap modulus
  apply propext
  repeat' split
  all_goals omega

end Aux.M16PartZ
