import CakeML.Prelude.WordLangSizes

namespace asm

/- HOL4: asm$asm_size
  (∀a0. asm_size (Inst a0) = 1 + inst_size a0) ∧ (∀a0. asm_size (Jump a0) = 1) ∧
  (∀a0 a1 a2 a3. asm_size (JumpCmp a0 a1 a2 a3) = 1 + (cmp_size a0 + (a1 + reg_imm_size a2))) ∧
  (∀a0. asm_size (Call a0) = 1) ∧ (∀a0. asm_size (JumpReg a0) = 1 + a0) ∧ ∀a0 a1. asm_size (Loc a0 a1) = 1 + a0
-/
def asm_size : asm → Nat
  | .Inst i => 1 + inst_size i
  | .Jump _ | .Call _ => 1
  | .JumpCmp c r ri _ => 1 + (cmp_size c + (r + reg_imm_size ri))
  | .JumpReg r | .Loc r _ => 1 + r

end asm
