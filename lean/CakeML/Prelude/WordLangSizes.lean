import CakeML.Compiler.Encoders.Asm.Asm
import CakeML.Prelude.SemanticsSizes
import CakeML.Prelude.Sptree

namespace sptree
open HOL
/- HOL4: sptree$spt_size
  spt_size f LN = 0 ∧ spt_size f (LS x) = 1 + f x ∧
  spt_size f (BN l r) = 1 + (spt_size f l + spt_size f r) ∧
  spt_size f (BS l x r) = 1 + (spt_size f l + (f x + spt_size f r)) -/
def spt_size {α : Type} (f : α → Nat) : spt α → Nat
  | .LN => 0
  | .LS x => 1 + f x
  | .BN l r => 1 + (spt_size f l + spt_size f r)
  | .BS l x r => 1 + (spt_size f l + (f x + spt_size f r))
end sptree

namespace asm
/- HOL4: asm$reg_imm_size (Reg r) = 1 + r ∧ reg_imm_size (Imm i) = 1 -/
def reg_imm_size : reg_imm → Nat
  | .Reg r => 1 + r
  | .Imm _ => 1
/- HOL4: asm$binop_size Add = 0 ∧ binop_size Sub = 0 ∧ binop_size And = 0 ∧
  binop_size Or = 0 ∧ binop_size Xor = 0 -/
def binop_size (_ : binop) : Nat := 0
/- HOL4: asm$cmp_size Equal = 0 ∧ cmp_size Lower = 0 ∧ cmp_size Less = 0 ∧
  cmp_size Test = 0 ∧ cmp_size NotEqual = 0 ∧ cmp_size NotLower = 0 ∧
  cmp_size NotLess = 0 ∧ cmp_size NotTest = 0 -/
def cmp_size (_ : cmp) : Nat := 0
/- HOL4: asm$arith_size
  arith_size (Binop b r s i) = 1 + (binop_size b + (r + (s + reg_imm_size i))) ∧
  arith_size (Shift sh r s i) = 1 + (shift_size sh + (r + (s + reg_imm_size i))) ∧
  arith_size (Div r s t) = 1 + (r + (s + t)) ∧
  arith_size (LongMul a b c d) = 1 + (a + (b + (c + d))) ∧
  arith_size (LongDiv a b c d e) = 1 + (a + (b + (c + (d + e)))) ∧
  arith_size (AddCarry a b c d) = 1 + (a + (b + (c + d))) ∧
  arith_size (AddOverflow a b c d) = 1 + (a + (b + (c + d))) ∧
  arith_size (SubOverflow a b c d) = 1 + (a + (b + (c + d))) ∧
  arith_size (IMul a b c d) = 1 + (a + (b + (c + d))) ∧
  arith_size (IDiv a b c d) = 1 + (a + (b + (c + d))) -/
def arith_size : arith → Nat
  | .Binop b r s i => 1 + (binop_size b + (r + (s + reg_imm_size i)))
  | .Shift sh r s i => 1 + (ast.shift_size sh + (r + (s + reg_imm_size i)))
  | .Div r s t => 1 + (r + (s + t))
  | .LongMul a b c d | .AddCarry a b c d | .AddOverflow a b c d
  | .SubOverflow a b c d | .IMul a b c d | .IDiv a b c d => 1 + (a + (b + (c + d)))
  | .LongDiv a b c d e => 1 + (a + (b + (c + (d + e))))
/- HOL4: asm$fp_size, generated datatype size, 1 plus the sum of register arguments -/
def fp_size : fp → Nat
  | .FPLess a b c | .FPLessEqual a b c | .FPEqual a b c
  | .FPAdd a b c | .FPSub a b c | .FPMul a b c | .FPDiv a b c
  | .FPFma a b c | .FPMovToReg a b c | .FPMovFromReg a b c => 1 + (a + (b + c))
  | .FPAbs a b | .FPNeg a b | .FPSqrt a b | .FPMov a b
  | .FPToInt a b | .FPFromInt a b => 1 + (a + b)
/- HOL4: asm$addr_size (Addr r i) = 1 + r -/
def addr_size : addr → Nat | .Addr r _ => 1 + r
/- HOL4: asm$memop_size, generated size of the enumeration, is zero -/
def memop_size (_ : memop) : Nat := 0
/- HOL4: asm$inst_size Skip = 0 ∧ inst_size (Const r i) = 1 + r ∧
  inst_size (Arith a) = 1 + arith_size a ∧
  inst_size (Mem m r a) = 1 + (memop_size m + (r + addr_size a)) ∧
  inst_size (FP f) = 1 + fp_size f -/
def inst_size : inst → Nat
  | .Skip => 0
  | .Const r _ => 1 + r
  | .Arith a => 1 + arith_size a
  | .Mem m r a => 1 + (memop_size m + (r + addr_size a))
  | .FP f => 1 + fp_size f
end asm
