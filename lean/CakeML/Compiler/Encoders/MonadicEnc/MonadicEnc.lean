import CakeML.Compiler.Encoders.Asm.Asm
import CakeML.Prelude.M16Library

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace monadic_enc
open HOL
open asm (AddCarry AddOverflow Addr Arith Binop Call Const FP FPAbs FPAdd FPDiv FPEqual FPFma FPFromInt FPLess FPLessEqual FPMov FPMovFromReg FPMovToReg FPMul FPNeg FPSqrt FPSub FPToInt IDiv IMul Imm Inst Jump JumpCmp JumpReg Load Load16 Load32 Load8 Loc LongDiv LongMul Lower Mem NotEqual NotLess NotLower NotTest Reg Shift Skip Store Store16 Store32 Store8 SubOverflow Test Xor addr arith asm binop cmp fp inst memop reg_imm)
open ast (Asr Lsl Lsr Ror shift)

/- HOL4: (∀m reg. hash_reg_imm m (Reg reg) = reg) ∧ ∀m imm. hash_reg_imm m (Imm imm) = 67 + Num (ABS imm) MOD m -/
def hash_reg_imm : Nat → reg_imm → Nat
  | m, Reg reg => reg
  | m, Imm imm => 67 + Num (ABS imm) % m

/- HOL4: hash_binop Add = 0 ∧ hash_binop Sub = 1 ∧ hash_binop And = 2 ∧ hash_binop Or = 3 ∧ hash_binop Xor = 4 -/
def hash_binop : binop → Nat
  | asm.Add => 0
  | asm.Sub => 1
  | asm.And => 2
  | asm.Or => 3
  | Xor => 4

/- HOL4: hash_cmp Equal = 5 ∧ hash_cmp Lower = 6 ∧ hash_cmp Less = 7 ∧ hash_cmp Test = 8 ∧ hash_cmp NotEqual = 9 ∧
  hash_cmp NotLower = 10 ∧ hash_cmp NotLess = 11 ∧ hash_cmp NotTest = 12 -/
def hash_cmp : cmp → Nat
  | asm.Equal => 5
  | Lower => 6
  | asm.Less => 7
  | Test => 8
  | NotEqual => 9
  | NotLower => 10
  | NotLess => 11
  | NotTest => 12

/- HOL4: hash_shift Lsl = 13 ∧ hash_shift Lsr = 14 ∧ hash_shift Asr = 15 ∧ hash_shift Ror = 16 -/
def hash_shift : shift → Nat
  | Lsl => 13
  | Lsr => 14
  | Asr => 15
  | Ror => 16

/- HOL4: hash_memop Load = 17 ∧ hash_memop Load8 = 18 ∧ hash_memop Load16 = 57 ∧ hash_memop Load32 = 56 ∧
  hash_memop Store = 19 ∧ hash_memop Store8 = 20 ∧ hash_memop Store16 = 57 ∧ hash_memop Store32 = 56 -/
def hash_memop : memop → Nat
  | Load => 17
  | Load8 => 18
  | Load16 => 57
  | Load32 => 56
  | Store => 19
  | Store8 => 20
  | Store16 => 57
  | Store32 => 56

/- HOL4: (∀acc. roll_hash [] acc = acc) ∧ ∀x xs acc. roll_hash (x::xs) acc = roll_hash xs (31 * acc + x) -/
def roll_hash : List Nat → Nat → Nat
  | [], acc => acc
  | x :: xs, acc => roll_hash xs (31 * acc + x)

/- HOL4: (∀m bop r1 r2 ri. hash_arith m (Binop bop r1 r2 ri) = roll_hash [hash_binop bop; r1; r2; hash_reg_imm m ri] 21) ∧
  (∀m sh r1 r2 ri. hash_arith m (Shift sh r1 r2 ri) = roll_hash [hash_shift sh; r1; r2; hash_reg_imm m ri] 22) ∧
  (∀m r1 r2 r3. hash_arith m (Div r1 r2 r3) = roll_hash [r1; r2; r3] 23) ∧
  (∀m r1 r2 r3 r4. hash_arith m (LongMul r1 r2 r3 r4) = roll_hash [r1; r2; r3; r4] 24) ∧
  (∀m r1 r2 r3 r4 r5. hash_arith m (LongDiv r1 r2 r3 r4 r5) = roll_hash [r1; r2; r3; r4; r5] 25) ∧
  (∀m r1 r2 r3 r4. hash_arith m (AddCarry r1 r2 r3 r4) = roll_hash [r1; r2; r3; r4] 26) ∧
  (∀m r1 r2 r3 r4. hash_arith m (AddOverflow r1 r2 r3 r4) = roll_hash [r1; r2; r3; r4] 27) ∧
  (∀m r1 r2 r3 r4. hash_arith m (SubOverflow r1 r2 r3 r4) = roll_hash [r1; r2; r3; r4] 28) ∧
  (∀m rd ra rb ro. hash_arith m (IMul rd ra rb ro) = roll_hash [rd; ra; rb; ro] 58) ∧
  ∀m rq rr ra rb. hash_arith m (IDiv rq rr ra rb) = roll_hash [rq; rr; ra; rb] 59 -/
def hash_arith : Nat → arith → Nat
  | m, Binop bop r1 r2 ri => roll_hash [hash_binop bop, r1, r2, hash_reg_imm m ri] 21
  | m, Shift sh r1 r2 ri => roll_hash [hash_shift sh, r1, r2, hash_reg_imm m ri] 22
  | m, asm.Div r1 r2 r3 => roll_hash [r1, r2, r3] 23
  | m, LongMul r1 r2 r3 r4 => roll_hash [r1, r2, r3, r4] 24
  | m, LongDiv r1 r2 r3 r4 r5 => roll_hash [r1, r2, r3, r4, r5] 25
  | m, AddCarry r1 r2 r3 r4 => roll_hash [r1, r2, r3, r4] 26
  | m, AddOverflow r1 r2 r3 r4 => roll_hash [r1, r2, r3, r4] 27
  | m, SubOverflow r1 r2 r3 r4 => roll_hash [r1, r2, r3, r4] 28
  | m, IMul rd ra rb ro => roll_hash [rd, ra, rb, ro] 58
  | m, IDiv rq rr ra rb => roll_hash [rq, rr, ra, rb] 59

/- HOL4: (∀r f1 f2. hash_fp (FPLess r f1 f2) = roll_hash [r; f1; f2] 29) ∧
  (∀r f1 f2. hash_fp (FPLessEqual r f1 f2) = roll_hash [r; f1; f2] 30) ∧
  (∀r f1 f2. hash_fp (FPEqual r f1 f2) = roll_hash [r; f1; f2] 31) ∧
  (∀f1 f2. hash_fp (FPAbs f1 f2) = roll_hash [f1; f2] 32) ∧ (∀f1 f2. hash_fp (FPNeg f1 f2) = roll_hash [f1; f2] 33) ∧
  (∀f1 f2. hash_fp (FPSqrt f1 f2) = roll_hash [f1; f2] 34) ∧
  (∀f1 f2 f3. hash_fp (FPAdd f1 f2 f3) = roll_hash [f1; f2; f3] 35) ∧
  (∀f1 f2 f3. hash_fp (FPSub f1 f2 f3) = roll_hash [f1; f2; f3] 36) ∧
  (∀f1 f2 f3. hash_fp (FPMul f1 f2 f3) = roll_hash [f1; f2; f3] 37) ∧
  (∀f1 f2 f3. hash_fp (FPDiv f1 f2 f3) = roll_hash [f1; f2; f3] 38) ∧
  (∀f1 f2 f3. hash_fp (FPFma f1 f2 f3) = roll_hash [f1; f2; f3] 39) ∧
  (∀f1 f2. hash_fp (FPMov f1 f2) = roll_hash [f1; f2] 40) ∧
  (∀r1 r2 f. hash_fp (FPMovToReg r1 r2 f) = roll_hash [r1; r2; f] 41) ∧
  (∀f r1 r2. hash_fp (FPMovFromReg f r1 r2) = roll_hash [f; r1; r2] 42) ∧
  (∀f1 f2. hash_fp (FPToInt f1 f2) = roll_hash [f1; f2] 43) ∧ ∀f1 f2. hash_fp (FPFromInt f1 f2) = roll_hash [f1; f2] 44 -/
def hash_fp : fp → Nat
  | FPLess r f1 f2 => roll_hash [r, f1, f2] 29
  | FPLessEqual r f1 f2 => roll_hash [r, f1, f2] 30
  | FPEqual r f1 f2 => roll_hash [r, f1, f2] 31
  | FPAbs f1 f2 => roll_hash [f1, f2] 32
  | FPNeg f1 f2 => roll_hash [f1, f2] 33
  | FPSqrt f1 f2 => roll_hash [f1, f2] 34
  | FPAdd f1 f2 f3 => roll_hash [f1, f2, f3] 35
  | FPSub f1 f2 f3 => roll_hash [f1, f2, f3] 36
  | FPMul f1 f2 f3 => roll_hash [f1, f2, f3] 37
  | FPDiv f1 f2 f3 => roll_hash [f1, f2, f3] 38
  | FPFma f1 f2 f3 => roll_hash [f1, f2, f3] 39
  | FPMov f1 f2 => roll_hash [f1, f2] 40
  | FPMovToReg r1 r2 f => roll_hash [r1, r2, f] 41
  | FPMovFromReg f r1 r2 => roll_hash [f, r1, r2] 42
  | FPToInt f1 f2 => roll_hash [f1, f2] 43
  | FPFromInt f1 f2 => roll_hash [f1, f2] 44

/- HOL4: hash_inst m Skip = 45 ∧ hash_inst m (Const r w) = roll_hash [r; Num (ABS w) MOD m] 46 ∧
  hash_inst m (Arith a) = roll_hash [hash_arith m a] 47 ∧
  hash_inst m (Mem mop r (Addr rr w)) = roll_hash [hash_memop mop; r; rr; Num (ABS w) MOD m] 48 ∧
  hash_inst m (FP fp) = roll_hash [hash_fp fp] 49 -/
def hash_inst : Nat → inst → Nat
  | m, Skip => 45
  | m, Const r w => roll_hash [r, Num (ABS w) % m] 46
  | m, Arith a => roll_hash [hash_arith m a] 47
  | m, Mem mop r (Addr rr w) => roll_hash [hash_memop mop, r, rr, Num (ABS w) % m] 48
  | m, FP fp => roll_hash [hash_fp fp] 49

/- HOL4: (∀m i. hash_asm m (Inst i) = roll_hash [hash_inst m i] 50) ∧
  (∀m w. hash_asm m (Jump w) = roll_hash [Num (ABS w) MOD m] 51) ∧
  (∀m c r ri w. hash_asm m (JumpCmp c r ri w) = roll_hash [hash_cmp c; r; hash_reg_imm m ri; Num (ABS w) MOD m] 52) ∧
  (∀m w. hash_asm m (Call w) = roll_hash [Num (ABS w) MOD m] 53) ∧ (∀m r. hash_asm m (JumpReg r) = roll_hash [r] 54) ∧
  ∀m r w. hash_asm m (Loc r w) = roll_hash [r; Num (ABS w) MOD m] 55 -/
def hash_asm : Nat → asm → Nat
  | m, Inst i => roll_hash [hash_inst m i] 50
  | m, Jump w => roll_hash [Num (ABS w) % m] 51
  | m, JumpCmp c r ri w => roll_hash [hash_cmp c, r, hash_reg_imm m ri, Num (ABS w) % m] 52
  | m, Call w => roll_hash [Num (ABS w) % m] 53
  | m, JumpReg r => roll_hash [r] 54
  | m, Loc r w => roll_hash [r, Num (ABS w) % m] 55

end monadic_enc
