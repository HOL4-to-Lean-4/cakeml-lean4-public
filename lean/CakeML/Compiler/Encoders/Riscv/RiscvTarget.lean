import CakeML.Compiler.Encoders.Asm.AsmProps
import CakeML.L3MachineCode.Riscv.Step.RiscvStep

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace riscv_target
open HOL
open asm (AddCarry AddOverflow Addr Arith Binop Call Const FP IDiv IMul Imm Inst Jump JumpCmp JumpReg Load16 Load32 Load8 Loc LongDiv LongMul Mem RISC_V Reg Skip Store16 Store32 Store8 SubOverflow Xor addr architecture arith asm asm_config binop cmp fp inst memop reg_imm)
open asmProps (target)
open ast (Asr Lsl Lsr Ror shift)
open riscv (ArithI ArithR Branch Encode MachineCSR MulDiv TransferControl exception instruction mcpuid mstatus riscv_state)
open riscv_step (NextRISCV)
open set_sep (fun2set)

/- HOL4: ∀s. riscv_next s = THE (NextRISCV s) -/
def riscv_next (s : riscv_state) : riscv_state := THE (NextRISCV s)

/- HOL4: ∀ms.
    riscv_ok ms ⇔
    (ms.c_MCSR ms.procID).mstatus.VM = 0w ∧ (ms.c_MCSR ms.procID).mcpuid.ArchBase = 2w ∧
    ms.c_NextFetch ms.procID = NONE ∧ ms.exception = NoException ∧ aligned 2 (ms.c_PC ms.procID) -/
def riscv_ok (ms : riscv_state) : Prop :=
  mstatus.VM (MachineCSR.mstatus (riscv_state.c_MCSR ms (riscv_state.procID ms))) = n2w 0 ∧
    mcpuid.ArchBase (MachineCSR.mcpuid (riscv_state.c_MCSR ms (riscv_state.procID ms))) = n2w 2 ∧
      riscv_state.c_NextFetch ms (riscv_state.procID ms) = none ∧
        riscv_state.exception ms = exception.NoException ∧ aligned 2 (riscv_state.c_PC ms (riscv_state.procID ms))

/- HOL4: riscv_encode_fail = [ArithI (ADDI (0w,0w,0w))] -/
def riscv_encode_fail : List instruction := [instruction.ArithI (ArithI.ADDI (n2w 0, n2w 0, n2w 0))]

/- HOL4: ∀i. riscv_encode i = (let w = Encode i in [(7 >< 0) w; (15 >< 8) w; (23 >< 16) w; (31 >< 24) w]) -/
def riscv_encode (i : instruction) : List (word (Fin 8)) :=
  let w := Encode i;
  [word_extract 7 0 w, word_extract 15 8 w, word_extract 23 16 w, word_extract 31 24 w]

/- HOL4: riscv_bop_r Add = ADD ∧ riscv_bop_r Sub = SUB ∧ riscv_bop_r And = AND ∧ riscv_bop_r Or = OR ∧ riscv_bop_r Xor = XOR -/
def riscv_bop_r : binop → word (Fin 5) × word (Fin 5) × word (Fin 5) → ArithR
  | asm.Add => ArithR.ADD
  | asm.Sub => ArithR.SUB
  | asm.And => ArithR.AND
  | asm.Or => ArithR.OR
  | Xor => ArithR.XOR

/- HOL4: riscv_bop_i Add = ADDI ∧ riscv_bop_i And = ANDI ∧ riscv_bop_i Or = ORI ∧ riscv_bop_i Xor = XORI -/
/-- HOL4 gives no value for the remaining arguments. -/
opaque riscv_bop_i_unspecified : binop → word (Fin 5) × word (Fin 5) × word (Fin 12) → ArithI
def riscv_bop_i : binop → word (Fin 5) × word (Fin 5) × word (Fin 12) → ArithI
  | asm.Add => ArithI.ADDI
  | asm.And => ArithI.ANDI
  | asm.Or => ArithI.ORI
  | Xor => ArithI.XORI
  | x1 => riscv_bop_i_unspecified x1

/- HOL4: riscv_sh Lsl = SLLI ∧ riscv_sh Lsr = SRLI ∧ riscv_sh Asr = SRAI -/
/-- HOL4 gives no value for the remaining arguments. -/
opaque riscv_sh_unspecified : shift → word (Fin 5) × word (Fin 5) × word (Fin 6) → riscv.Shift
def riscv_sh : shift → word (Fin 5) × word (Fin 5) × word (Fin 6) → riscv.Shift
  | Lsl => riscv.Shift.SLLI
  | Lsr => riscv.Shift.SRLI
  | Asr => riscv.Shift.SRAI
  | x1 => riscv_sh_unspecified x1

/- HOL4: riscv_shv Lsl = SLL ∧ riscv_shv Lsr = SRL ∧ riscv_shv Asr = SRA -/
/-- HOL4 gives no value for the remaining arguments. -/
opaque riscv_shv_unspecified : shift → word (Fin 5) × word (Fin 5) × word (Fin 5) → riscv.Shift
def riscv_shv : shift → word (Fin 5) × word (Fin 5) × word (Fin 5) → riscv.Shift
  | Lsl => riscv.Shift.SLL
  | Lsr => riscv.Shift.SRL
  | Asr => riscv.Shift.SRA
  | x1 => riscv_shv_unspecified x1

/- HOL4: riscv_memop Load = INL LD ∧ riscv_memop Load32 = INL LWU ∧ riscv_memop Load16 = INL LHU ∧
  riscv_memop Load8 = INL LBU ∧ riscv_memop Store = INR SD ∧ riscv_memop Store32 = INR SW ∧
  riscv_memop Store16 = INR SH ∧ riscv_memop Store8 = INR SB -/
def riscv_memop : memop → (word (Fin 5) × word (Fin 5) × word (Fin 12) → riscv.Load) ⊕
  (word (Fin 5) × word (Fin 5) × word (Fin 12) → riscv.Store)
  | asm.Load => Sum.inl riscv.Load.LD
  | Load32 => Sum.inl riscv.Load.LWU
  | Load16 => Sum.inl riscv.Load.LHU
  | Load8 => Sum.inl riscv.Load.LBU
  | asm.Store => Sum.inr riscv.Store.SD
  | Store32 => Sum.inr riscv.Store.SW
  | Store16 => Sum.inr riscv.Store.SH
  | Store8 => Sum.inr riscv.Store.SB

/- HOL4: ∀r i.
    riscv_const32 r i =
    if i ' 11 then [ArithI (LUI (r,¬(31 >< 12) i)); ArithI (XORI (r,r,(11 >< 0) i))]
    else [ArithI (LUI (r,(31 >< 12) i)); ArithI (ADDI (r,r,(11 >< 0) i))] -/
def riscv_const32 (r : word (Fin 5)) (i : word (Fin 32)) : List instruction :=
  if fcp_index i 11 then
    [instruction.ArithI (ArithI.LUI (r, word_1comp (word_extract 31 12 i))),
      instruction.ArithI (ArithI.XORI (r, r, word_extract 11 0 i))]
  else
    [instruction.ArithI (ArithI.LUI (r, word_extract 31 12 i)),
      instruction.ArithI (ArithI.ADDI (r, r, word_extract 11 0 i))]

/- HOL4: riscv_ast (Inst Skip) = [ArithI (ADDI (0w,0w,0w))] ∧
  riscv_ast (Inst (Const r i)) =
  (let
     i = i2w i;
     imm12 = (11 >< 0) i
   in
     if i = sw2sw imm12 then [ArithI (ORI (n2w r,0w,imm12))]
     else if (63 >< 32) i = 0w ∧ ¬i ' 31 ∨ (63 >< 32) i = -1w ∧ i ' 31 then riscv_const32 (n2w r) ((31 >< 0) i)
     else if i ' 31 then
       riscv_const32 31w ((31 >< 0) i) ++ riscv_const32 (n2w r) (¬(63 >< 32) i) ++
       [Shift (SLLI (n2w r,n2w r,32w)); ArithR (XOR (n2w r,n2w r,31w))]
     else
       riscv_const32 31w ((31 >< 0) i) ++ riscv_const32 (n2w r) ((63 >< 32) i) ++
       [Shift (SLLI (n2w r,n2w r,32w)); ArithR (OR (n2w r,n2w r,31w))]) ∧
  riscv_ast (Inst (Arith (Binop bop r1 r2 (Reg r3)))) = [ArithR (riscv_bop_r bop (n2w r1,n2w r2,n2w r3))] ∧
  riscv_ast (Inst (Arith (Binop Sub r1 r2 (Imm i)))) = [ArithI (ADDI (n2w r1,n2w r2,-w2w (i2w i)))] ∧
  riscv_ast (Inst (Arith (Binop Add r1 r2 (Imm i)))) = [ArithI (riscv_bop_i Add (n2w r1,n2w r2,w2w (i2w i)))] ∧
  riscv_ast (Inst (Arith (Binop And r1 r2 (Imm i)))) = [ArithI (riscv_bop_i And (n2w r1,n2w r2,w2w (i2w i)))] ∧
  riscv_ast (Inst (Arith (Binop Or r1 r2 (Imm i)))) = [ArithI (riscv_bop_i Or (n2w r1,n2w r2,w2w (i2w i)))] ∧
  riscv_ast (Inst (Arith (Binop Xor r1 r2 (Imm i)))) = [ArithI (riscv_bop_i Xor (n2w r1,n2w r2,w2w (i2w i)))] ∧
  riscv_ast (Inst (Arith (Shift sh r1 r2 (Imm i)))) =
  (let
     n = Num i
   in
     if sh = Ror then
       [Shift (SRLI (31w,n2w r2,n2w n)); Shift (SLLI (n2w r1,n2w r2,n2w (64 − n))); ArithR (OR (n2w r1,n2w r1,31w))]
     else [Shift (riscv_sh sh (n2w r1,n2w r2,n2w n))]) ∧
  riscv_ast (Inst (Arith (Shift sh r1 r2 (Reg r)))) =
  (if sh = Ror then
     [ArithI (ORI (31w,0w,64w)); ArithR (SUB (31w,31w,n2w r)); Shift (SLL (31w,n2w r2,31w));
      Shift (SRL (n2w r1,n2w r2,n2w r)); ArithR (OR (n2w r1,n2w r1,31w))]
   else [Shift (riscv_shv sh (n2w r1,n2w r2,n2w r))]) ∧
  riscv_ast (Inst (Arith (Div r1 r2 r3))) = [MulDiv ($DIV (n2w r1,n2w r2,n2w r3))] ∧
  riscv_ast (Inst (Arith (LongMul r1 r2 r3 r4))) =
  [MulDiv (MULHU (n2w r1,n2w r3,n2w r4)); MulDiv (MUL (n2w r2,n2w r3,n2w r4))] ∧
  riscv_ast (Inst (Arith (LongDiv v0 v1 v2 v3 v4))) = riscv_encode_fail ∧
  riscv_ast (Inst (Arith (IMul rd ra rb ro))) =
  [MulDiv (MULH (31w,n2w ra,n2w rb)); MulDiv (MUL (n2w rd,n2w ra,n2w rb)); Shift (SRAI (n2w ro,n2w rd,63w));
   ArithR (XOR (n2w ro,n2w ro,31w)); ArithR (SLTU (n2w ro,0w,n2w ro))] ∧
  riscv_ast (Inst (Arith (IDiv rq rr ra rb))) =
  (let
     q = if rq = ra ∨ rq = rb then 31w else n2w rq
   in
     [MulDiv ($DIV (q,n2w ra,n2w rb)); MulDiv (REM (n2w rr,n2w ra,n2w rb))] ++
     if rq = ra ∨ rq = rb then [ArithI (ADDI (n2w rq,31w,0w))] else []) ∧
  riscv_ast (Inst (Arith (AddCarry r1 r2 r3 r4))) =
  [ArithR (SLTU (31w,0w,n2w r4)); ArithR (ADD (n2w r1,n2w r2,n2w r3)); ArithR (SLTU (n2w r4,n2w r1,n2w r3));
   ArithR (ADD (n2w r1,n2w r1,31w)); ArithR (SLTU (31w,n2w r1,31w)); ArithR (OR (n2w r4,n2w r4,31w))] ∧
  riscv_ast (Inst (Arith (AddOverflow r1 r2 r3 r4))) =
  [ArithR (XOR (31w,n2w r2,n2w r3)); ArithI (XORI (31w,31w,-1w)); ArithR (ADD (n2w r1,n2w r2,n2w r3));
   ArithR (XOR (n2w r4,n2w r3,n2w r1)); ArithR (AND (n2w r4,31w,n2w r4)); Shift (SRLI (n2w r4,n2w r4,63w))] ∧
  riscv_ast (Inst (Arith (SubOverflow r1 r2 r3 r4))) =
  [ArithR (XOR (31w,n2w r2,n2w r3)); ArithR (SUB (n2w r1,n2w r2,n2w r3)); ArithR (XOR (n2w r4,n2w r3,n2w r1));
   ArithI (XORI (n2w r4,n2w r4,-1w)); ArithR (AND (n2w r4,31w,n2w r4)); Shift (SRLI (n2w r4,n2w r4,63w))] ∧
  riscv_ast (Inst (Mem mop r1 (Addr r2 a))) =
  (let
     c = i2w a
   in
     case riscv_memop mop of INL f => [Load (f (n2w r1,n2w r2,w2w c))] | INR f' => [Store (f' (n2w r2,n2w r1,w2w c))]) ∧
  riscv_ast (Inst (FP v5)) = riscv_encode_fail ∧
  riscv_ast (Jump a) =
  (let
     a = i2w a
   in
     if 0xFFFFFFFFFFF00000w ≤ a ∧ a ≤ 0xFFFFFw then [Branch (JAL (0w,w2w (a ⋙ 1)))]
     else
       (let
          imm12 = (11 >< 0) a
        in
          [ArithI (AUIPC (31w,(31 >< 12) (a − sw2sw imm12))); Branch (JALR (0w,31w,(11 >< 0) a))])) ∧
  riscv_ast (JumpCmp c r1 (Reg r2) a) =
  (let
     a = i2w a
   in
     if -4092w ≤ a ∧ a ≤ 4095w then
       (let
          off12 = w2w (a ⋙ 1)
        in
          case c of
            Equal => [Branch (BEQ (n2w r1,n2w r2,off12))]
          | Lower => [Branch (BLTU (n2w r1,n2w r2,off12))]
          | Less => [Branch (BLT (n2w r1,n2w r2,off12))]
          | Test => [ArithR (AND (31w,n2w r1,n2w r2)); Branch (BEQ (31w,0w,off12 − 2w))]
          | NotEqual => [Branch (BNE (n2w r1,n2w r2,off12))]
          | NotLower => [Branch (BGEU (n2w r1,n2w r2,off12))]
          | NotLess => [Branch (BGE (n2w r1,n2w r2,off12))]
          | NotTest => [ArithR (AND (31w,n2w r1,n2w r2)); Branch (BNE (31w,0w,off12 − 2w))])
     else
       (let
          off20 = w2w (a ⋙ 1) − 2w
        in
          case c of
            Equal => [Branch (BNE (n2w r1,n2w r2,4w)); Branch (JAL (0w,off20))]
          | Lower => [Branch (BGEU (n2w r1,n2w r2,4w)); Branch (JAL (0w,off20))]
          | Less => [Branch (BGE (n2w r1,n2w r2,4w)); Branch (JAL (0w,off20))]
          | Test => [ArithR (AND (31w,n2w r1,n2w r2)); Branch (BNE (31w,0w,4w)); Branch (JAL (0w,off20 − 2w))]
          | NotEqual => [Branch (BEQ (n2w r1,n2w r2,4w)); Branch (JAL (0w,off20))]
          | NotLower => [Branch (BLTU (n2w r1,n2w r2,4w)); Branch (JAL (0w,off20))]
          | NotLess => [Branch (BLT (n2w r1,n2w r2,4w)); Branch (JAL (0w,off20))]
          | NotTest => [ArithR (AND (31w,n2w r1,n2w r2)); Branch (BEQ (31w,0w,4w)); Branch (JAL (0w,off20 − 2w))])) ∧
  riscv_ast (JumpCmp c r (Imm i) a) =
  (let
     a = i2w a
   in
     if -4092w ≤ a ∧ a ≤ 4095w then
       (let
          off12 = w2w (a ⋙ 1) − 2w
        in
          case c of
            Equal => [ArithI (ORI (31w,0w,w2w (i2w i))); Branch (BEQ (n2w r,31w,off12))]
          | Lower => [ArithI (ORI (31w,0w,w2w (i2w i))); Branch (BLTU (n2w r,31w,off12))]
          | Less => [ArithI (ORI (31w,0w,w2w (i2w i))); Branch (BLT (n2w r,31w,off12))]
          | Test => [ArithI (ANDI (31w,n2w r,w2w (i2w i))); Branch (BEQ (31w,0w,off12))]
          | NotEqual => [ArithI (ORI (31w,0w,w2w (i2w i))); Branch (BNE (n2w r,31w,off12))]
          | NotLower => [ArithI (ORI (31w,0w,w2w (i2w i))); Branch (BGEU (n2w r,31w,off12))]
          | NotLess => [ArithI (ORI (31w,0w,w2w (i2w i))); Branch (BGE (n2w r,31w,off12))]
          | NotTest => [ArithI (ANDI (31w,n2w r,w2w (i2w i))); Branch (BNE (31w,0w,off12))])
     else
       (let
          off20 = w2w (a ⋙ 1) − 4w
        in
          case c of
            Equal => [ArithI (ORI (31w,0w,w2w (i2w i))); Branch (BNE (n2w r,31w,4w)); Branch (JAL (0w,off20))]
          | Lower => [ArithI (ORI (31w,0w,w2w (i2w i))); Branch (BGEU (n2w r,31w,4w)); Branch (JAL (0w,off20))]
          | Less => [ArithI (ORI (31w,0w,w2w (i2w i))); Branch (BGE (n2w r,31w,4w)); Branch (JAL (0w,off20))]
          | Test => [ArithI (ANDI (31w,n2w r,w2w (i2w i))); Branch (BNE (31w,0w,4w)); Branch (JAL (0w,off20))]
          | NotEqual => [ArithI (ORI (31w,0w,w2w (i2w i))); Branch (BEQ (n2w r,31w,4w)); Branch (JAL (0w,off20))]
          | NotLower => [ArithI (ORI (31w,0w,w2w (i2w i))); Branch (BLTU (n2w r,31w,4w)); Branch (JAL (0w,off20))]
          | NotLess => [ArithI (ORI (31w,0w,w2w (i2w i))); Branch (BLT (n2w r,31w,4w)); Branch (JAL (0w,off20))]
          | NotTest => [ArithI (ANDI (31w,n2w r,w2w (i2w i))); Branch (BEQ (31w,0w,4w)); Branch (JAL (0w,off20))])) ∧
  riscv_ast (Call a) =
  (let
     a = i2w a
   in
     if 0xFFFFFFFFFFF00000w ≤ a ∧ a ≤ 0xFFFFFw then [Branch (JAL (1w,w2w (a ⋙ 1)))]
     else
       (let
          imm12 = (11 >< 0) a
        in
          [ArithI (AUIPC (1w,(31 >< 12) (a − sw2sw imm12))); Branch (JALR (1w,1w,(11 >< 0) a))])) ∧
  riscv_ast (JumpReg r) = [Branch (JALR (0w,n2w r,0w))] ∧
  riscv_ast (Loc r i) =
  (let
     i = i2w i;
     imm12 = (11 >< 0) i
   in
     [ArithI (AUIPC (n2w r,(31 >< 12) (i − sw2sw imm12))); ArithI (ADDI (n2w r,n2w r,imm12))]) -/
def riscv_ast : asm → List instruction
  | Inst Skip => [instruction.ArithI (ArithI.ADDI (n2w 0, n2w 0, n2w 0))]
  | Inst (Const r i) =>
    let i := (i2w i : word (Fin 64));
    let imm12 := (word_extract 11 0 i : word (Fin 12));
    if i = sw2sw imm12 then [instruction.ArithI (ArithI.ORI (n2w r, n2w 0, imm12))]
    else
      if
          (word_extract 63 32 i : word (Fin 32)) = n2w 0 ∧ ¬fcp_index i 31 ∨
            (word_extract 63 32 i : word (Fin 32)) = word_2comp (n2w 1) ∧ fcp_index i 31 then
        riscv_const32 (n2w r) (word_extract 31 0 i)
      else
        if fcp_index i 31 then
          APPEND
            (APPEND (riscv_const32 (n2w 31) (word_extract 31 0 i))
              (riscv_const32 (n2w r) (word_1comp (word_extract 63 32 i))))
            [instruction.Shift (riscv.Shift.SLLI (n2w r, n2w r, n2w 32)),
              instruction.ArithR (ArithR.XOR (n2w r, n2w r, n2w 31))]
        else
          APPEND (APPEND (riscv_const32 (n2w 31) (word_extract 31 0 i)) (riscv_const32 (n2w r) (word_extract 63 32 i)))
            [instruction.Shift (riscv.Shift.SLLI (n2w r, n2w r, n2w 32)),
              instruction.ArithR (ArithR.OR (n2w r, n2w r, n2w 31))]
  | Inst (Arith (Binop bop r1 r2 (Reg r3))) =>
    [instruction.ArithR (riscv_bop_r bop (n2w r1, n2w r2, n2w r3))]
  | Inst (Arith (Binop asm.Sub r1 r2 (Imm i))) =>
    [instruction.ArithI (ArithI.ADDI (n2w r1, n2w r2, word_2comp (w2w (i2w i : word (Fin 64)))))]
  | Inst (Arith (Binop asm.Add r1 r2 (Imm i))) =>
    [instruction.ArithI (riscv_bop_i asm.Add (n2w r1, n2w r2, w2w (i2w i : word (Fin 64))))]
  | Inst (Arith (Binop asm.And r1 r2 (Imm i))) =>
    [instruction.ArithI (riscv_bop_i asm.And (n2w r1, n2w r2, w2w (i2w i : word (Fin 64))))]
  | Inst (Arith (Binop asm.Or r1 r2 (Imm i))) =>
    [instruction.ArithI (riscv_bop_i asm.Or (n2w r1, n2w r2, w2w (i2w i : word (Fin 64))))]
  | Inst (Arith (Binop Xor r1 r2 (Imm i))) =>
    [instruction.ArithI (riscv_bop_i Xor (n2w r1, n2w r2, w2w (i2w i : word (Fin 64))))]
  | Inst (Arith (asm.Shift sh r1 r2 (Imm i))) =>
    let n := Num i;
    if sh = Ror then
      [instruction.Shift (riscv.Shift.SRLI (n2w 31, n2w r2, n2w n)),
        instruction.Shift (riscv.Shift.SLLI (n2w r1, n2w r2, n2w ((64 : Nat) - n))),
        instruction.ArithR (ArithR.OR (n2w r1, n2w r1, n2w 31))]
    else [instruction.Shift (riscv_sh sh (n2w r1, n2w r2, n2w n))]
  | Inst (Arith (asm.Shift sh r1 r2 (Reg r))) =>
    if sh = Ror then
      [instruction.ArithI (ArithI.ORI (n2w 31, n2w 0, n2w 64)), instruction.ArithR (ArithR.SUB (n2w 31, n2w 31, n2w r)),
        instruction.Shift (riscv.Shift.SLL (n2w 31, n2w r2, n2w 31)),
        instruction.Shift (riscv.Shift.SRL (n2w r1, n2w r2, n2w r)),
        instruction.ArithR (ArithR.OR (n2w r1, n2w r1, n2w 31))]
    else [instruction.Shift (riscv_shv sh (n2w r1, n2w r2, n2w r))]
  | Inst (Arith (asm.Div r1 r2 r3)) => [instruction.MulDiv (MulDiv.DIV (n2w r1, n2w r2, n2w r3))]
  | Inst (Arith (LongMul r1 r2 r3 r4)) =>
    [instruction.MulDiv (MulDiv.MULHU (n2w r1, n2w r3, n2w r4)), instruction.MulDiv (MulDiv.MUL (n2w r2, n2w r3, n2w r4))]
  | Inst (Arith (LongDiv v0 v1 v2 v3 v4)) => riscv_encode_fail
  | Inst (Arith (IMul rd ra rb ro)) =>
    [instruction.MulDiv (MulDiv.MULH (n2w 31, n2w ra, n2w rb)), instruction.MulDiv (MulDiv.MUL (n2w rd, n2w ra, n2w rb)),
      instruction.Shift (riscv.Shift.SRAI (n2w ro, n2w rd, n2w 63)),
      instruction.ArithR (ArithR.XOR (n2w ro, n2w ro, n2w 31)), instruction.ArithR (ArithR.SLTU (n2w ro, n2w 0, n2w ro))]
  | Inst (Arith (IDiv rq rr ra rb)) =>
    let q := (if rq = ra ∨ rq = rb then n2w 31 else n2w rq : word (Fin 5));
    APPEND [instruction.MulDiv (MulDiv.DIV (q, n2w ra, n2w rb)), instruction.MulDiv (MulDiv.REM (n2w rr, n2w ra, n2w rb))]
      (if rq = ra ∨ rq = rb then [instruction.ArithI (ArithI.ADDI (n2w rq, n2w 31, n2w 0))] else [])
  | Inst (Arith (AddCarry r1 r2 r3 r4)) =>
    [instruction.ArithR (ArithR.SLTU (n2w 31, n2w 0, n2w r4)), instruction.ArithR (ArithR.ADD (n2w r1, n2w r2, n2w r3)),
      instruction.ArithR (ArithR.SLTU (n2w r4, n2w r1, n2w r3)), instruction.ArithR (ArithR.ADD (n2w r1, n2w r1, n2w 31)),
      instruction.ArithR (ArithR.SLTU (n2w 31, n2w r1, n2w 31)), instruction.ArithR (ArithR.OR (n2w r4, n2w r4, n2w 31))]
  | Inst (Arith (AddOverflow r1 r2 r3 r4)) =>
    [instruction.ArithR (ArithR.XOR (n2w 31, n2w r2, n2w r3)),
      instruction.ArithI (ArithI.XORI (n2w 31, n2w 31, word_2comp (n2w 1))),
      instruction.ArithR (ArithR.ADD (n2w r1, n2w r2, n2w r3)), instruction.ArithR (ArithR.XOR (n2w r4, n2w r3, n2w r1)),
      instruction.ArithR (ArithR.AND (n2w r4, n2w 31, n2w r4)),
      instruction.Shift (riscv.Shift.SRLI (n2w r4, n2w r4, n2w 63))]
  | Inst (Arith (SubOverflow r1 r2 r3 r4)) =>
    [instruction.ArithR (ArithR.XOR (n2w 31, n2w r2, n2w r3)), instruction.ArithR (ArithR.SUB (n2w r1, n2w r2, n2w r3)),
      instruction.ArithR (ArithR.XOR (n2w r4, n2w r3, n2w r1)),
      instruction.ArithI (ArithI.XORI (n2w r4, n2w r4, word_2comp (n2w 1))),
      instruction.ArithR (ArithR.AND (n2w r4, n2w 31, n2w r4)),
      instruction.Shift (riscv.Shift.SRLI (n2w r4, n2w r4, n2w 63))]
  | Inst (Mem mop r1 (Addr r2 a)) =>
    let c := (i2w a : word (Fin 64));
    match riscv_memop mop with
    | .inl f => [instruction.Load (f (n2w r1, n2w r2, w2w c))]
    | .inr f' => [instruction.Store (f' (n2w r2, n2w r1, w2w c))]
  | Inst (FP v5) => riscv_encode_fail
  | Jump a =>
    let a := (i2w a : word (Fin 64));
    if word_le (n2w 18446744073708503040) a ∧ word_le a (n2w 1048575) then
      [instruction.Branch (Branch.JAL (n2w 0, w2w (word_lsr a 1)))]
    else
      let imm12 := (word_extract 11 0 a : word (Fin 12));
      [instruction.ArithI (ArithI.AUIPC (n2w 31, word_extract 31 12 (word_sub a (sw2sw imm12)))),
        instruction.Branch (Branch.JALR (n2w 0, n2w 31, word_extract 11 0 a))]
  | JumpCmp c r1 (Reg r2) a =>
    let a := (i2w a : word (Fin 64));
    if word_le (word_2comp (n2w 4092)) a ∧ word_le a (n2w 4095) then
      let off12 := (w2w (word_lsr a 1) : word (Fin 12));
      match c with
      | .Equal => [instruction.Branch (Branch.BEQ (n2w r1, n2w r2, off12))]
      | .Lower => [instruction.Branch (Branch.BLTU (n2w r1, n2w r2, off12))]
      | .Less => [instruction.Branch (Branch.BLT (n2w r1, n2w r2, off12))]
      | .Test =>
        [instruction.ArithR (ArithR.AND (n2w 31, n2w r1, n2w r2)),
          instruction.Branch (Branch.BEQ (n2w 31, n2w 0, word_sub off12 (n2w 2)))]
      | .NotEqual => [instruction.Branch (Branch.BNE (n2w r1, n2w r2, off12))]
      | .NotLower => [instruction.Branch (Branch.BGEU (n2w r1, n2w r2, off12))]
      | .NotLess => [instruction.Branch (Branch.BGE (n2w r1, n2w r2, off12))]
      | .NotTest =>
        [instruction.ArithR (ArithR.AND (n2w 31, n2w r1, n2w r2)),
          instruction.Branch (Branch.BNE (n2w 31, n2w 0, word_sub off12 (n2w 2)))]
    else
      let off20 := (word_sub (w2w (word_lsr a 1)) (n2w 2) : word (Fin 20));
      match c with
      | .Equal =>
        [instruction.Branch (Branch.BNE (n2w r1, n2w r2, n2w 4)), instruction.Branch (Branch.JAL (n2w 0, off20))]
      | .Lower =>
        [instruction.Branch (Branch.BGEU (n2w r1, n2w r2, n2w 4)), instruction.Branch (Branch.JAL (n2w 0, off20))]
      | .Less => [instruction.Branch (Branch.BGE (n2w r1, n2w r2, n2w 4)), instruction.Branch (Branch.JAL (n2w 0, off20))]
      | .Test =>
        [instruction.ArithR (ArithR.AND (n2w 31, n2w r1, n2w r2)), instruction.Branch (Branch.BNE (n2w 31, n2w 0, n2w 4)),
          instruction.Branch (Branch.JAL (n2w 0, word_sub off20 (n2w 2)))]
      | .NotEqual =>
        [instruction.Branch (Branch.BEQ (n2w r1, n2w r2, n2w 4)), instruction.Branch (Branch.JAL (n2w 0, off20))]
      | .NotLower =>
        [instruction.Branch (Branch.BLTU (n2w r1, n2w r2, n2w 4)), instruction.Branch (Branch.JAL (n2w 0, off20))]
      | .NotLess =>
        [instruction.Branch (Branch.BLT (n2w r1, n2w r2, n2w 4)), instruction.Branch (Branch.JAL (n2w 0, off20))]
      | .NotTest =>
        [instruction.ArithR (ArithR.AND (n2w 31, n2w r1, n2w r2)), instruction.Branch (Branch.BEQ (n2w 31, n2w 0, n2w 4)),
          instruction.Branch (Branch.JAL (n2w 0, word_sub off20 (n2w 2)))]
  | JumpCmp c r (Imm i) a =>
    let a := (i2w a : word (Fin 64));
    if word_le (word_2comp (n2w 4092)) a ∧ word_le a (n2w 4095) then
      let off12 := (word_sub (w2w (word_lsr a 1)) (n2w 2) : word (Fin 12));
      match c with
      | .Equal =>
        [instruction.ArithI (ArithI.ORI (n2w 31, n2w 0, w2w (i2w i : word (Fin 64)))),
          instruction.Branch (Branch.BEQ (n2w r, n2w 31, off12))]
      | .Lower =>
        [instruction.ArithI (ArithI.ORI (n2w 31, n2w 0, w2w (i2w i : word (Fin 64)))),
          instruction.Branch (Branch.BLTU (n2w r, n2w 31, off12))]
      | .Less =>
        [instruction.ArithI (ArithI.ORI (n2w 31, n2w 0, w2w (i2w i : word (Fin 64)))),
          instruction.Branch (Branch.BLT (n2w r, n2w 31, off12))]
      | .Test =>
        [instruction.ArithI (ArithI.ANDI (n2w 31, n2w r, w2w (i2w i : word (Fin 64)))),
          instruction.Branch (Branch.BEQ (n2w 31, n2w 0, off12))]
      | .NotEqual =>
        [instruction.ArithI (ArithI.ORI (n2w 31, n2w 0, w2w (i2w i : word (Fin 64)))),
          instruction.Branch (Branch.BNE (n2w r, n2w 31, off12))]
      | .NotLower =>
        [instruction.ArithI (ArithI.ORI (n2w 31, n2w 0, w2w (i2w i : word (Fin 64)))),
          instruction.Branch (Branch.BGEU (n2w r, n2w 31, off12))]
      | .NotLess =>
        [instruction.ArithI (ArithI.ORI (n2w 31, n2w 0, w2w (i2w i : word (Fin 64)))),
          instruction.Branch (Branch.BGE (n2w r, n2w 31, off12))]
      | .NotTest =>
        [instruction.ArithI (ArithI.ANDI (n2w 31, n2w r, w2w (i2w i : word (Fin 64)))),
          instruction.Branch (Branch.BNE (n2w 31, n2w 0, off12))]
    else
      let off20 := (word_sub (w2w (word_lsr a 1)) (n2w 4) : word (Fin 20));
      match c with
      | .Equal =>
        [instruction.ArithI (ArithI.ORI (n2w 31, n2w 0, w2w (i2w i : word (Fin 64)))),
          instruction.Branch (Branch.BNE (n2w r, n2w 31, n2w 4)), instruction.Branch (Branch.JAL (n2w 0, off20))]
      | .Lower =>
        [instruction.ArithI (ArithI.ORI (n2w 31, n2w 0, w2w (i2w i : word (Fin 64)))),
          instruction.Branch (Branch.BGEU (n2w r, n2w 31, n2w 4)), instruction.Branch (Branch.JAL (n2w 0, off20))]
      | .Less =>
        [instruction.ArithI (ArithI.ORI (n2w 31, n2w 0, w2w (i2w i : word (Fin 64)))),
          instruction.Branch (Branch.BGE (n2w r, n2w 31, n2w 4)), instruction.Branch (Branch.JAL (n2w 0, off20))]
      | .Test =>
        [instruction.ArithI (ArithI.ANDI (n2w 31, n2w r, w2w (i2w i : word (Fin 64)))),
          instruction.Branch (Branch.BNE (n2w 31, n2w 0, n2w 4)), instruction.Branch (Branch.JAL (n2w 0, off20))]
      | .NotEqual =>
        [instruction.ArithI (ArithI.ORI (n2w 31, n2w 0, w2w (i2w i : word (Fin 64)))),
          instruction.Branch (Branch.BEQ (n2w r, n2w 31, n2w 4)), instruction.Branch (Branch.JAL (n2w 0, off20))]
      | .NotLower =>
        [instruction.ArithI (ArithI.ORI (n2w 31, n2w 0, w2w (i2w i : word (Fin 64)))),
          instruction.Branch (Branch.BLTU (n2w r, n2w 31, n2w 4)), instruction.Branch (Branch.JAL (n2w 0, off20))]
      | .NotLess =>
        [instruction.ArithI (ArithI.ORI (n2w 31, n2w 0, w2w (i2w i : word (Fin 64)))),
          instruction.Branch (Branch.BLT (n2w r, n2w 31, n2w 4)), instruction.Branch (Branch.JAL (n2w 0, off20))]
      | .NotTest =>
        [instruction.ArithI (ArithI.ANDI (n2w 31, n2w r, w2w (i2w i : word (Fin 64)))),
          instruction.Branch (Branch.BEQ (n2w 31, n2w 0, n2w 4)), instruction.Branch (Branch.JAL (n2w 0, off20))]
  | Call a =>
    let a := (i2w a : word (Fin 64));
    if word_le (n2w 18446744073708503040) a ∧ word_le a (n2w 1048575) then
      [instruction.Branch (Branch.JAL (n2w 1, w2w (word_lsr a 1)))]
    else
      let imm12 := (word_extract 11 0 a : word (Fin 12));
      [instruction.ArithI (ArithI.AUIPC (n2w 1, word_extract 31 12 (word_sub a (sw2sw imm12)))),
        instruction.Branch (Branch.JALR (n2w 1, n2w 1, word_extract 11 0 a))]
  | JumpReg r => [instruction.Branch (Branch.JALR (n2w 0, n2w r, n2w 0))]
  | Loc r i =>
    let i := (i2w i : word (Fin 64));
    let imm12 := (word_extract 11 0 i : word (Fin 12));
    [instruction.ArithI (ArithI.AUIPC (n2w r, word_extract 31 12 (word_sub i (sw2sw imm12)))),
      instruction.ArithI (ArithI.ADDI (n2w r, n2w r, imm12))]

/- HOL4: riscv_enc = flip LIST_BIND riscv_encode ∘ riscv_ast -/
def riscv_enc : asm → List (word (Fin 8)) := C LIST_BIND riscv_encode ∘ riscv_ast

/- HOL4: riscv_config =
  <|ISA := RISC_V; encode := riscv_enc; reg_count := 32; avoid_regs := [0; 2; 3; 4; 31]; fp_reg_count := 0;
    link_reg := SOME 1; two_reg_arith := F; big_endian := F;
    valid_imm := (λb i. (if b = INL Sub then -2048 < i else -2048 ≤ i) ∧ i ≤ 2047); addr_offset := (-2048,2047);
    hw_offset := (-2048,2047); byte_offset := (-2048,2047); jump_offset := (-2147483648,2147481599);
    cjump_offset := (-1048568,1048579); loc_offset := (-2147483648,2147481599); code_alignment := 2|> -/
def riscv_config : asm_config :=
  {
    code_alignment := 2, loc_offset := (-int_of_num 2147483648, int_of_num 2147481599),
    cjump_offset := (-int_of_num 1048568, int_of_num 1048579),
    jump_offset := (-int_of_num 2147483648, int_of_num 2147481599), byte_offset := (-int_of_num 2048, int_of_num 2047),
    hw_offset := (-int_of_num 2048, int_of_num 2047), addr_offset := (-int_of_num 2048, int_of_num 2047),
    valid_imm := fun b i =>
      (if b = Sum.inl asm.Sub then -int_of_num 2048 < i else -int_of_num 2048 ≤ i) ∧ i ≤ int_of_num 2047,
    big_endian := False, two_reg_arith := False, link_reg := some 1, fp_reg_count := 0, avoid_regs := [0, 2, 3, 4, 31],
    reg_count := 32, encode := riscv_enc, ISA := RISC_V : asm_config }

/- HOL4: ∀d s.
    riscv_proj d s =
    ((s.c_MCSR s.procID).mstatus.VM,(s.c_MCSR s.procID).mcpuid.ArchBase,s.c_NextFetch s.procID,s.exception,
     s.c_gpr s.procID,fun2set (s.MEM8,d),s.c_PC s.procID) -/
def riscv_proj (d : word (Fin 64) → Prop) (s : riscv_state) : word (Fin 5) ×
  word (Fin 2) ×
    Option TransferControl ×
      exception × (word (Fin 5) → word (Fin 64)) × (word (Fin 64) × word (Fin 8) → Prop) × word (Fin 64) :=
  (mstatus.VM (MachineCSR.mstatus (riscv_state.c_MCSR s (riscv_state.procID s))),
    mcpuid.ArchBase (MachineCSR.mcpuid (riscv_state.c_MCSR s (riscv_state.procID s))),
    riscv_state.c_NextFetch s (riscv_state.procID s), riscv_state.exception s,
    riscv_state.c_gpr s (riscv_state.procID s), fun2set (riscv_state.MEM8 s, d),
    riscv_state.c_PC s (riscv_state.procID s))

/- HOL4: riscv_target =
  <|next := riscv_next; config := riscv_config; get_pc := (λs. s.c_PC s.procID);
    get_reg := (λs. s.c_gpr s.procID ∘ n2w); get_byte := riscv_state_MEM8; state_ok := riscv_ok; proj := riscv_proj|> -/
def riscv_target : target (Fin 64) riscv_state
  (word (Fin 5) ×
    word (Fin 2) ×
      Option TransferControl ×
        exception × (word (Fin 5) → word (Fin 64)) × (word (Fin 64) × word (Fin 8) → Prop) × word (Fin 64)) :=
  target.next_fupd (K riscv_next)
    (target.config_fupd (K riscv_config)
      (target.get_pc_fupd (K fun s => riscv_state.c_PC s (riscv_state.procID s))
        (target.get_reg_fupd (K fun s => riscv_state.c_gpr s (riscv_state.procID s) ∘ n2w)
          (target.get_byte_fupd (K riscv_state.MEM8)
            (target.state_ok_fupd (K riscv_ok)
              (target.proj_fupd
                (K riscv_proj :
                  ((word (Fin 64) → Prop) →
                      riscv_state →
                        word (Fin 5) ×
                          word (Fin 2) ×
                            Option TransferControl ×
                              exception ×
                                (word (Fin 5) → word (Fin 64)) ×
                                  (word (Fin 64) × word (Fin 8) → Prop) × word (Fin 64)) →
                    (word (Fin 64) → Prop) →
                      riscv_state →
                        word (Fin 5) ×
                          word (Fin 2) ×
                            Option TransferControl ×
                              exception ×
                                (word (Fin 5) → word (Fin 64)) × (word (Fin 64) × word (Fin 8) → Prop) × word (Fin 64))
                ARB))))))

end riscv_target

namespace riscv_target
open HOL
open asm (AddCarry AddOverflow Addr Arith Binop Call Const FP FPAbs FPAdd FPDiv FPEqual FPFma FPFromInt FPLess FPLessEqual FPMov FPMovFromReg FPMovToReg FPMul FPNeg FPSqrt FPSub FPToInt IDiv IMul Imm Inst Jump JumpCmp JumpReg Load Load16 Load32 Load8 Loc LongDiv LongMul Mem RISC_V Reg Shift Skip Store Store16 Store32 Store8 SubOverflow Xor addr arch_width arch_width_bits arch_wordsize architecture arith asm asm_config asm_ok binop cmp fp inst memop reg_imm)
open ast (Lsl shift)

/- HOL4: riscv_config.ISA = RISC_V ∧ riscv_config.encode = riscv_enc ∧ (riscv_config.big_endian ⇔ F) ∧
  riscv_config.code_alignment = 2 ∧ riscv_config.link_reg = SOME 1 ∧ riscv_config.avoid_regs = [0; 2; 3; 4; 31] ∧
  riscv_config.reg_count = 32 ∧ riscv_config.fp_reg_count = 0 ∧ (riscv_config.two_reg_arith ⇔ F) ∧
  riscv_config.valid_imm = (λb i. (if b = INL Sub then -2048 < i else -2048 ≤ i) ∧ i ≤ 2047) ∧
  riscv_config.addr_offset = (-2048,2047) ∧ riscv_config.hw_offset = (-2048,2047) ∧
  riscv_config.byte_offset = (-2048,2047) ∧ riscv_config.jump_offset = (-2147483648,2147481599) ∧
  riscv_config.cjump_offset = (-1048568,1048579) ∧ riscv_config.loc_offset = (-2147483648,2147481599) -/
theorem riscv_config_thm :
    asm_config.ISA riscv_config = RISC_V ∧
      asm_config.encode riscv_config = riscv_enc ∧
        asm_config.big_endian riscv_config = False ∧
          asm_config.code_alignment riscv_config = 2 ∧
            asm_config.link_reg riscv_config = some 1 ∧
              asm_config.avoid_regs riscv_config = [0, 2, 3, 4, 31] ∧
                asm_config.reg_count riscv_config = 32 ∧
                  asm_config.fp_reg_count riscv_config = 0 ∧
                    asm_config.two_reg_arith riscv_config = False ∧
                      (asm_config.valid_imm riscv_config = fun b i =>
                          (if b = Sum.inl asm.Sub then -int_of_num 2048 < i else -int_of_num 2048 ≤ i) ∧
                            i ≤ int_of_num 2047) ∧
                        asm_config.addr_offset riscv_config = (-int_of_num 2048, int_of_num 2047) ∧
                          asm_config.hw_offset riscv_config = (-int_of_num 2048, int_of_num 2047) ∧
                            asm_config.byte_offset riscv_config = (-int_of_num 2048, int_of_num 2047) ∧
                              asm_config.jump_offset riscv_config = (-int_of_num 2147483648, int_of_num 2147481599) ∧
                                asm_config.cjump_offset riscv_config = (-int_of_num 1048568, int_of_num 1048579) ∧
                                  asm_config.loc_offset riscv_config = (-int_of_num 2147483648, int_of_num 2147481599) := by
  repeat' apply And.intro
  all_goals rfl

/- HOL4: (asm_ok (Inst Skip) riscv_config ⇔ T) ∧
  (asm_ok (Inst (Const r w)) riscv_config ⇔ r < 32 ∧ r ≠ 0 ∧ r ≠ 2 ∧ r ≠ 3 ∧ r ≠ 4 ∧ r ≠ 31) ∧
  (asm_ok (Inst (Arith (Binop b r1 r2 (Reg r3)))) riscv_config ⇔
   (r1 < 32 ∧ r1 ≠ 0 ∧ r1 ≠ 2 ∧ r1 ≠ 3 ∧ r1 ≠ 4 ∧ r1 ≠ 31) ∧ (r2 < 32 ∧ r2 ≠ 0 ∧ r2 ≠ 2 ∧ r2 ≠ 3 ∧ r2 ≠ 4 ∧ r2 ≠ 31) ∧
   r3 < 32 ∧ r3 ≠ 0 ∧ r3 ≠ 2 ∧ r3 ≠ 3 ∧ r3 ≠ 4 ∧ r3 ≠ 31) ∧
  (asm_ok (Inst (Arith (Binop b r1 r2 (Imm w)))) riscv_config ⇔
   (r1 < 32 ∧ r1 ≠ 0 ∧ r1 ≠ 2 ∧ r1 ≠ 3 ∧ r1 ≠ 4 ∧ r1 ≠ 31) ∧ (r2 < 32 ∧ r2 ≠ 0 ∧ r2 ≠ 2 ∧ r2 ≠ 3 ∧ r2 ≠ 4 ∧ r2 ≠ 31) ∧
   (b = Xor ∧ w = -1 ∨ (if b = Sub then -2048 < w else -2048 ≤ w) ∧ w ≤ 2047)) ∧
  (asm_ok (Inst (Arith (Shift s r1 r2 n))) riscv_config ⇔
   (r1 < 32 ∧ r1 ≠ 0 ∧ r1 ≠ 2 ∧ r1 ≠ 3 ∧ r1 ≠ 4 ∧ r1 ≠ 31) ∧ (r2 < 32 ∧ r2 ≠ 0 ∧ r2 ≠ 2 ∧ r2 ≠ 3 ∧ r2 ≠ 4 ∧ r2 ≠ 31) ∧
   case n of
     Reg r => r < 32 ∧ r ≠ 0 ∧ r ≠ 2 ∧ r ≠ 3 ∧ r ≠ 4 ∧ r ≠ 31
   | Imm i => (i = 0 ⇒ s = Lsl) ∧ 0 ≤ i ∧ i < &arch_width_bits (arch_wordsize RISC_V)) ∧
  (asm_ok (Inst (Arith (Div r1 r2 r3))) riscv_config ⇔
   (r1 < 32 ∧ r1 ≠ 0 ∧ r1 ≠ 2 ∧ r1 ≠ 3 ∧ r1 ≠ 4 ∧ r1 ≠ 31) ∧ (r2 < 32 ∧ r2 ≠ 0 ∧ r2 ≠ 2 ∧ r2 ≠ 3 ∧ r2 ≠ 4 ∧ r2 ≠ 31) ∧
   r3 < 32 ∧ r3 ≠ 0 ∧ r3 ≠ 2 ∧ r3 ≠ 3 ∧ r3 ≠ 4 ∧ r3 ≠ 31) ∧
  (asm_ok (Inst (Arith (LongMul r1 r2 r3 r4))) riscv_config ⇔
   (r1 < 32 ∧ r1 ≠ 0 ∧ r1 ≠ 2 ∧ r1 ≠ 3 ∧ r1 ≠ 4 ∧ r1 ≠ 31) ∧ (r2 < 32 ∧ r2 ≠ 0 ∧ r2 ≠ 2 ∧ r2 ≠ 3 ∧ r2 ≠ 4 ∧ r2 ≠ 31) ∧
   (r3 < 32 ∧ r3 ≠ 0 ∧ r3 ≠ 2 ∧ r3 ≠ 3 ∧ r3 ≠ 4 ∧ r3 ≠ 31) ∧ (r4 < 32 ∧ r4 ≠ 0 ∧ r4 ≠ 2 ∧ r4 ≠ 3 ∧ r4 ≠ 4 ∧ r4 ≠ 31) ∧
   r1 ≠ r3 ∧ r1 ≠ r4) ∧ (asm_ok (Inst (Arith (LongDiv r1 r2 r3 r4 r5))) riscv_config ⇔ F) ∧
  (asm_ok (Inst (Arith (AddCarry r1 r2 r3 r4))) riscv_config ⇔
   (r1 < 32 ∧ r1 ≠ 0 ∧ r1 ≠ 2 ∧ r1 ≠ 3 ∧ r1 ≠ 4 ∧ r1 ≠ 31) ∧ (r2 < 32 ∧ r2 ≠ 0 ∧ r2 ≠ 2 ∧ r2 ≠ 3 ∧ r2 ≠ 4 ∧ r2 ≠ 31) ∧
   (r3 < 32 ∧ r3 ≠ 0 ∧ r3 ≠ 2 ∧ r3 ≠ 3 ∧ r3 ≠ 4 ∧ r3 ≠ 31) ∧ (r4 < 32 ∧ r4 ≠ 0 ∧ r4 ≠ 2 ∧ r4 ≠ 3 ∧ r4 ≠ 4 ∧ r4 ≠ 31) ∧
   r1 ≠ r3 ∧ r1 ≠ r4) ∧
  (asm_ok (Inst (Arith (AddOverflow r1 r2 r3 r4))) riscv_config ⇔
   (r1 < 32 ∧ r1 ≠ 0 ∧ r1 ≠ 2 ∧ r1 ≠ 3 ∧ r1 ≠ 4 ∧ r1 ≠ 31) ∧ (r2 < 32 ∧ r2 ≠ 0 ∧ r2 ≠ 2 ∧ r2 ≠ 3 ∧ r2 ≠ 4 ∧ r2 ≠ 31) ∧
   (r3 < 32 ∧ r3 ≠ 0 ∧ r3 ≠ 2 ∧ r3 ≠ 3 ∧ r3 ≠ 4 ∧ r3 ≠ 31) ∧ (r4 < 32 ∧ r4 ≠ 0 ∧ r4 ≠ 2 ∧ r4 ≠ 3 ∧ r4 ≠ 4 ∧ r4 ≠ 31) ∧
   r1 ≠ r3) ∧
  (asm_ok (Inst (Arith (SubOverflow r1 r2 r3 r4))) riscv_config ⇔
   (r1 < 32 ∧ r1 ≠ 0 ∧ r1 ≠ 2 ∧ r1 ≠ 3 ∧ r1 ≠ 4 ∧ r1 ≠ 31) ∧ (r2 < 32 ∧ r2 ≠ 0 ∧ r2 ≠ 2 ∧ r2 ≠ 3 ∧ r2 ≠ 4 ∧ r2 ≠ 31) ∧
   (r3 < 32 ∧ r3 ≠ 0 ∧ r3 ≠ 2 ∧ r3 ≠ 3 ∧ r3 ≠ 4 ∧ r3 ≠ 31) ∧ (r4 < 32 ∧ r4 ≠ 0 ∧ r4 ≠ 2 ∧ r4 ≠ 3 ∧ r4 ≠ 4 ∧ r4 ≠ 31) ∧
   r1 ≠ r3) ∧
  (asm_ok (Inst (Arith (IMul rd ra rb ro))) riscv_config ⇔
   (rd < 32 ∧ rd ≠ 0 ∧ rd ≠ 2 ∧ rd ≠ 3 ∧ rd ≠ 4 ∧ rd ≠ 31) ∧ (ra < 32 ∧ ra ≠ 0 ∧ ra ≠ 2 ∧ ra ≠ 3 ∧ ra ≠ 4 ∧ ra ≠ 31) ∧
   (rb < 32 ∧ rb ≠ 0 ∧ rb ≠ 2 ∧ rb ≠ 3 ∧ rb ≠ 4 ∧ rb ≠ 31) ∧ (ro < 32 ∧ ro ≠ 0 ∧ ro ≠ 2 ∧ ro ≠ 3 ∧ ro ≠ 4 ∧ ro ≠ 31) ∧
   rd ≠ ro) ∧
  (asm_ok (Inst (Arith (IDiv rq rr ra rb))) riscv_config ⇔
   (rq < 32 ∧ rq ≠ 0 ∧ rq ≠ 2 ∧ rq ≠ 3 ∧ rq ≠ 4 ∧ rq ≠ 31) ∧ (rr < 32 ∧ rr ≠ 0 ∧ rr ≠ 2 ∧ rr ≠ 3 ∧ rr ≠ 4 ∧ rr ≠ 31) ∧
   (ra < 32 ∧ ra ≠ 0 ∧ ra ≠ 2 ∧ ra ≠ 3 ∧ ra ≠ 4 ∧ ra ≠ 31) ∧ (rb < 32 ∧ rb ≠ 0 ∧ rb ≠ 2 ∧ rb ≠ 3 ∧ rb ≠ 4 ∧ rb ≠ 31) ∧
   rq ≠ rr) ∧
  (asm_ok (Inst (Mem Load r1 (Addr r2 w))) riscv_config ⇔
   (r1 < 32 ∧ r1 ≠ 0 ∧ r1 ≠ 2 ∧ r1 ≠ 3 ∧ r1 ≠ 4 ∧ r1 ≠ 31) ∧ (r2 < 32 ∧ r2 ≠ 0 ∧ r2 ≠ 2 ∧ r2 ≠ 3 ∧ r2 ≠ 4 ∧ r2 ≠ 31) ∧
   -2048 ≤ w ∧ w ≤ 2047) ∧
  (asm_ok (Inst (Mem Load8 r1 (Addr r2 w))) riscv_config ⇔
   (r1 < 32 ∧ r1 ≠ 0 ∧ r1 ≠ 2 ∧ r1 ≠ 3 ∧ r1 ≠ 4 ∧ r1 ≠ 31) ∧ (r2 < 32 ∧ r2 ≠ 0 ∧ r2 ≠ 2 ∧ r2 ≠ 3 ∧ r2 ≠ 4 ∧ r2 ≠ 31) ∧
   -2048 ≤ w ∧ w ≤ 2047) ∧
  (asm_ok (Inst (Mem Load16 r1 (Addr r2 w))) riscv_config ⇔
   (r1 < 32 ∧ r1 ≠ 0 ∧ r1 ≠ 2 ∧ r1 ≠ 3 ∧ r1 ≠ 4 ∧ r1 ≠ 31) ∧ (r2 < 32 ∧ r2 ≠ 0 ∧ r2 ≠ 2 ∧ r2 ≠ 3 ∧ r2 ≠ 4 ∧ r2 ≠ 31) ∧
   -2048 ≤ w ∧ w ≤ 2047) ∧
  (asm_ok (Inst (Mem Load32 r1 (Addr r2 w))) riscv_config ⇔
   (r1 < 32 ∧ r1 ≠ 0 ∧ r1 ≠ 2 ∧ r1 ≠ 3 ∧ r1 ≠ 4 ∧ r1 ≠ 31) ∧ (r2 < 32 ∧ r2 ≠ 0 ∧ r2 ≠ 2 ∧ r2 ≠ 3 ∧ r2 ≠ 4 ∧ r2 ≠ 31) ∧
   -2048 ≤ w ∧ w ≤ 2047) ∧
  (asm_ok (Inst (Mem Store r1 (Addr r2 w))) riscv_config ⇔
   (r1 < 32 ∧ r1 ≠ 0 ∧ r1 ≠ 2 ∧ r1 ≠ 3 ∧ r1 ≠ 4 ∧ r1 ≠ 31) ∧ (r2 < 32 ∧ r2 ≠ 0 ∧ r2 ≠ 2 ∧ r2 ≠ 3 ∧ r2 ≠ 4 ∧ r2 ≠ 31) ∧
   -2048 ≤ w ∧ w ≤ 2047) ∧
  (asm_ok (Inst (Mem Store8 r1 (Addr r2 w))) riscv_config ⇔
   (r1 < 32 ∧ r1 ≠ 0 ∧ r1 ≠ 2 ∧ r1 ≠ 3 ∧ r1 ≠ 4 ∧ r1 ≠ 31) ∧ (r2 < 32 ∧ r2 ≠ 0 ∧ r2 ≠ 2 ∧ r2 ≠ 3 ∧ r2 ≠ 4 ∧ r2 ≠ 31) ∧
   -2048 ≤ w ∧ w ≤ 2047) ∧
  (asm_ok (Inst (Mem Store16 r1 (Addr r2 w))) riscv_config ⇔
   (r1 < 32 ∧ r1 ≠ 0 ∧ r1 ≠ 2 ∧ r1 ≠ 3 ∧ r1 ≠ 4 ∧ r1 ≠ 31) ∧ (r2 < 32 ∧ r2 ≠ 0 ∧ r2 ≠ 2 ∧ r2 ≠ 3 ∧ r2 ≠ 4 ∧ r2 ≠ 31) ∧
   -2048 ≤ w ∧ w ≤ 2047) ∧
  (asm_ok (Inst (Mem Store32 r1 (Addr r2 w))) riscv_config ⇔
   (r1 < 32 ∧ r1 ≠ 0 ∧ r1 ≠ 2 ∧ r1 ≠ 3 ∧ r1 ≠ 4 ∧ r1 ≠ 31) ∧ (r2 < 32 ∧ r2 ≠ 0 ∧ r2 ≠ 2 ∧ r2 ≠ 3 ∧ r2 ≠ 4 ∧ r2 ≠ 31) ∧
   -2048 ≤ w ∧ w ≤ 2047) ∧ (asm_ok (Inst (FP (FPLess r d1 d2))) riscv_config ⇔ F) ∧
  (asm_ok (Inst (FP (FPLessEqual r d1 d2))) riscv_config ⇔ F) ∧
  (asm_ok (Inst (FP (FPEqual r d1 d2))) riscv_config ⇔ F) ∧ (asm_ok (Inst (FP (FPMov d1 d2))) riscv_config ⇔ F) ∧
  (asm_ok (Inst (FP (FPMovToReg r1 r2 d))) riscv_config ⇔ F) ∧
  (asm_ok (Inst (FP (FPMovFromReg d r1 r2))) riscv_config ⇔ F) ∧ (asm_ok (Inst (FP (FPToInt r d))) riscv_config ⇔ F) ∧
  (asm_ok (Inst (FP (FPFromInt d r))) riscv_config ⇔ F) ∧ (asm_ok (Inst (FP (FPAbs d1 d2))) riscv_config ⇔ F) ∧
  (asm_ok (Inst (FP (FPNeg d1 d2))) riscv_config ⇔ F) ∧ (asm_ok (Inst (FP (FPSqrt d1 d2))) riscv_config ⇔ F) ∧
  (asm_ok (Inst (FP (FPAdd d1 d2 d3))) riscv_config ⇔ F) ∧ (asm_ok (Inst (FP (FPSub d1 d2 d3))) riscv_config ⇔ F) ∧
  (asm_ok (Inst (FP (FPMul d1 d2 d3))) riscv_config ⇔ F) ∧ (asm_ok (Inst (FP (FPDiv d1 d2 d3))) riscv_config ⇔ F) ∧
  (asm_ok (Inst (FP (FPFma d1 d2 d3))) riscv_config ⇔ F) ∧
  (asm_ok (Jump w) riscv_config ⇔ -2147483648 ≤ w ∧ w ≤ 2147481599 ∧ 4 int_divides w) ∧
  (asm_ok (JumpCmp x r1 (Reg r2) w) riscv_config ⇔
   (-1048568 ≤ w ∧ w ≤ 1048579 ∧ 4 int_divides w) ∧ (r1 < 32 ∧ r1 ≠ 0 ∧ r1 ≠ 2 ∧ r1 ≠ 3 ∧ r1 ≠ 4 ∧ r1 ≠ 31) ∧ r2 < 32 ∧
   r2 ≠ 0 ∧ r2 ≠ 2 ∧ r2 ≠ 3 ∧ r2 ≠ 4 ∧ r2 ≠ 31) ∧
  (asm_ok (JumpCmp x r1 (Imm i) w) riscv_config ⇔
   (-1048568 ≤ w ∧ w ≤ 1048579 ∧ 4 int_divides w) ∧ (r1 < 32 ∧ r1 ≠ 0 ∧ r1 ≠ 2 ∧ r1 ≠ 3 ∧ r1 ≠ 4 ∧ r1 ≠ 31) ∧
   -2048 ≤ i ∧ i ≤ 2047) ∧ (asm_ok (Call r) riscv_config ⇔ -2147483648 ≤ r ∧ r ≤ 2147481599 ∧ 4 int_divides r) ∧
  (asm_ok (JumpReg r) riscv_config ⇔ r < 32 ∧ r ≠ 0 ∧ r ≠ 2 ∧ r ≠ 3 ∧ r ≠ 4 ∧ r ≠ 31) ∧
  (asm_ok (Loc r w) riscv_config ⇔
   (r < 32 ∧ r ≠ 0 ∧ r ≠ 2 ∧ r ≠ 3 ∧ r ≠ 4 ∧ r ≠ 31) ∧ -2147483648 ≤ w ∧ w ≤ 2147481599 ∧ 4 int_divides w) -/
theorem riscv_asm_ok (r : Nat) (w : Int) (b : binop) (r1 : Nat) (r2 : Nat) (r3 : Nat) (s : shift) (n : reg_imm) (r4 : Nat) (r5 : Nat) (rd : Nat) (ra : Nat) (rb : Nat) (ro : Nat) (rq : Nat) (rr : Nat) (d1 : Nat) (d2 : Nat) (d : Nat) (d3 : Nat) (x : cmp) (i : Int) :
    ∀ (r_1 : Int),
      asm_ok (Inst Skip) riscv_config = True ∧
        asm_ok (Inst (Const r w)) riscv_config = (r < 32 ∧ ¬r = 0 ∧ ¬r = 2 ∧ ¬r = 3 ∧ ¬r = 4 ∧ ¬r = 31) ∧
          asm_ok (Inst (Arith (Binop b r1 r2 (Reg r3)))) riscv_config =
              ((r1 < 32 ∧ ¬r1 = 0 ∧ ¬r1 = 2 ∧ ¬r1 = 3 ∧ ¬r1 = 4 ∧ ¬r1 = 31) ∧
                (r2 < 32 ∧ ¬r2 = 0 ∧ ¬r2 = 2 ∧ ¬r2 = 3 ∧ ¬r2 = 4 ∧ ¬r2 = 31) ∧
                  r3 < 32 ∧ ¬r3 = 0 ∧ ¬r3 = 2 ∧ ¬r3 = 3 ∧ ¬r3 = 4 ∧ ¬r3 = 31) ∧
            asm_ok (Inst (Arith (Binop b r1 r2 (Imm w)))) riscv_config =
                ((r1 < 32 ∧ ¬r1 = 0 ∧ ¬r1 = 2 ∧ ¬r1 = 3 ∧ ¬r1 = 4 ∧ ¬r1 = 31) ∧
                  (r2 < 32 ∧ ¬r2 = 0 ∧ ¬r2 = 2 ∧ ¬r2 = 3 ∧ ¬r2 = 4 ∧ ¬r2 = 31) ∧
                    (b = Xor ∧ w = -int_of_num 1 ∨
                      (if b = asm.Sub then -int_of_num 2048 < w else -int_of_num 2048 ≤ w) ∧ w ≤ int_of_num 2047)) ∧
              asm_ok (Inst (Arith (Shift s r1 r2 n))) riscv_config =
                  ((r1 < 32 ∧ ¬r1 = 0 ∧ ¬r1 = 2 ∧ ¬r1 = 3 ∧ ¬r1 = 4 ∧ ¬r1 = 31) ∧
                    (r2 < 32 ∧ ¬r2 = 0 ∧ ¬r2 = 2 ∧ ¬r2 = 3 ∧ ¬r2 = 4 ∧ ¬r2 = 31) ∧
                      match n with
                      | .Reg r => r < 32 ∧ ¬r = 0 ∧ ¬r = 2 ∧ ¬r = 3 ∧ ¬r = 4 ∧ ¬r = 31
                      | .Imm i =>
                        (i = int_of_num 0 → s = Lsl) ∧
                          int_of_num 0 ≤ i ∧ i < int_of_num (arch_width_bits (arch_wordsize RISC_V))) ∧
                asm_ok (Inst (Arith (asm.Div r1 r2 r3))) riscv_config =
                    ((r1 < 32 ∧ ¬r1 = 0 ∧ ¬r1 = 2 ∧ ¬r1 = 3 ∧ ¬r1 = 4 ∧ ¬r1 = 31) ∧
                      (r2 < 32 ∧ ¬r2 = 0 ∧ ¬r2 = 2 ∧ ¬r2 = 3 ∧ ¬r2 = 4 ∧ ¬r2 = 31) ∧
                        r3 < 32 ∧ ¬r3 = 0 ∧ ¬r3 = 2 ∧ ¬r3 = 3 ∧ ¬r3 = 4 ∧ ¬r3 = 31) ∧
                  asm_ok (Inst (Arith (LongMul r1 r2 r3 r4))) riscv_config =
                      ((r1 < 32 ∧ ¬r1 = 0 ∧ ¬r1 = 2 ∧ ¬r1 = 3 ∧ ¬r1 = 4 ∧ ¬r1 = 31) ∧
                        (r2 < 32 ∧ ¬r2 = 0 ∧ ¬r2 = 2 ∧ ¬r2 = 3 ∧ ¬r2 = 4 ∧ ¬r2 = 31) ∧
                          (r3 < 32 ∧ ¬r3 = 0 ∧ ¬r3 = 2 ∧ ¬r3 = 3 ∧ ¬r3 = 4 ∧ ¬r3 = 31) ∧
                            (r4 < 32 ∧ ¬r4 = 0 ∧ ¬r4 = 2 ∧ ¬r4 = 3 ∧ ¬r4 = 4 ∧ ¬r4 = 31) ∧ ¬r1 = r3 ∧ ¬r1 = r4) ∧
                    asm_ok (Inst (Arith (LongDiv r1 r2 r3 r4 r5))) riscv_config = False ∧
                      asm_ok (Inst (Arith (AddCarry r1 r2 r3 r4))) riscv_config =
                          ((r1 < 32 ∧ ¬r1 = 0 ∧ ¬r1 = 2 ∧ ¬r1 = 3 ∧ ¬r1 = 4 ∧ ¬r1 = 31) ∧
                            (r2 < 32 ∧ ¬r2 = 0 ∧ ¬r2 = 2 ∧ ¬r2 = 3 ∧ ¬r2 = 4 ∧ ¬r2 = 31) ∧
                              (r3 < 32 ∧ ¬r3 = 0 ∧ ¬r3 = 2 ∧ ¬r3 = 3 ∧ ¬r3 = 4 ∧ ¬r3 = 31) ∧
                                (r4 < 32 ∧ ¬r4 = 0 ∧ ¬r4 = 2 ∧ ¬r4 = 3 ∧ ¬r4 = 4 ∧ ¬r4 = 31) ∧ ¬r1 = r3 ∧ ¬r1 = r4) ∧
                        asm_ok (Inst (Arith (AddOverflow r1 r2 r3 r4))) riscv_config =
                            ((r1 < 32 ∧ ¬r1 = 0 ∧ ¬r1 = 2 ∧ ¬r1 = 3 ∧ ¬r1 = 4 ∧ ¬r1 = 31) ∧
                              (r2 < 32 ∧ ¬r2 = 0 ∧ ¬r2 = 2 ∧ ¬r2 = 3 ∧ ¬r2 = 4 ∧ ¬r2 = 31) ∧
                                (r3 < 32 ∧ ¬r3 = 0 ∧ ¬r3 = 2 ∧ ¬r3 = 3 ∧ ¬r3 = 4 ∧ ¬r3 = 31) ∧
                                  (r4 < 32 ∧ ¬r4 = 0 ∧ ¬r4 = 2 ∧ ¬r4 = 3 ∧ ¬r4 = 4 ∧ ¬r4 = 31) ∧ ¬r1 = r3) ∧
                          asm_ok (Inst (Arith (SubOverflow r1 r2 r3 r4))) riscv_config =
                              ((r1 < 32 ∧ ¬r1 = 0 ∧ ¬r1 = 2 ∧ ¬r1 = 3 ∧ ¬r1 = 4 ∧ ¬r1 = 31) ∧
                                (r2 < 32 ∧ ¬r2 = 0 ∧ ¬r2 = 2 ∧ ¬r2 = 3 ∧ ¬r2 = 4 ∧ ¬r2 = 31) ∧
                                  (r3 < 32 ∧ ¬r3 = 0 ∧ ¬r3 = 2 ∧ ¬r3 = 3 ∧ ¬r3 = 4 ∧ ¬r3 = 31) ∧
                                    (r4 < 32 ∧ ¬r4 = 0 ∧ ¬r4 = 2 ∧ ¬r4 = 3 ∧ ¬r4 = 4 ∧ ¬r4 = 31) ∧ ¬r1 = r3) ∧
                            asm_ok (Inst (Arith (IMul rd ra rb ro))) riscv_config =
                                ((rd < 32 ∧ ¬rd = 0 ∧ ¬rd = 2 ∧ ¬rd = 3 ∧ ¬rd = 4 ∧ ¬rd = 31) ∧
                                  (ra < 32 ∧ ¬ra = 0 ∧ ¬ra = 2 ∧ ¬ra = 3 ∧ ¬ra = 4 ∧ ¬ra = 31) ∧
                                    (rb < 32 ∧ ¬rb = 0 ∧ ¬rb = 2 ∧ ¬rb = 3 ∧ ¬rb = 4 ∧ ¬rb = 31) ∧
                                      (ro < 32 ∧ ¬ro = 0 ∧ ¬ro = 2 ∧ ¬ro = 3 ∧ ¬ro = 4 ∧ ¬ro = 31) ∧ ¬rd = ro) ∧
                              asm_ok (Inst (Arith (IDiv rq rr ra rb))) riscv_config =
                                  ((rq < 32 ∧ ¬rq = 0 ∧ ¬rq = 2 ∧ ¬rq = 3 ∧ ¬rq = 4 ∧ ¬rq = 31) ∧
                                    (rr < 32 ∧ ¬rr = 0 ∧ ¬rr = 2 ∧ ¬rr = 3 ∧ ¬rr = 4 ∧ ¬rr = 31) ∧
                                      (ra < 32 ∧ ¬ra = 0 ∧ ¬ra = 2 ∧ ¬ra = 3 ∧ ¬ra = 4 ∧ ¬ra = 31) ∧
                                        (rb < 32 ∧ ¬rb = 0 ∧ ¬rb = 2 ∧ ¬rb = 3 ∧ ¬rb = 4 ∧ ¬rb = 31) ∧ ¬rq = rr) ∧
                                asm_ok (Inst (Mem Load r1 (Addr r2 w))) riscv_config =
                                    ((r1 < 32 ∧ ¬r1 = 0 ∧ ¬r1 = 2 ∧ ¬r1 = 3 ∧ ¬r1 = 4 ∧ ¬r1 = 31) ∧
                                      (r2 < 32 ∧ ¬r2 = 0 ∧ ¬r2 = 2 ∧ ¬r2 = 3 ∧ ¬r2 = 4 ∧ ¬r2 = 31) ∧
                                        -int_of_num 2048 ≤ w ∧ w ≤ int_of_num 2047) ∧
                                  asm_ok (Inst (Mem Load8 r1 (Addr r2 w))) riscv_config =
                                      ((r1 < 32 ∧ ¬r1 = 0 ∧ ¬r1 = 2 ∧ ¬r1 = 3 ∧ ¬r1 = 4 ∧ ¬r1 = 31) ∧
                                        (r2 < 32 ∧ ¬r2 = 0 ∧ ¬r2 = 2 ∧ ¬r2 = 3 ∧ ¬r2 = 4 ∧ ¬r2 = 31) ∧
                                          -int_of_num 2048 ≤ w ∧ w ≤ int_of_num 2047) ∧
                                    asm_ok (Inst (Mem Load16 r1 (Addr r2 w))) riscv_config =
                                        ((r1 < 32 ∧ ¬r1 = 0 ∧ ¬r1 = 2 ∧ ¬r1 = 3 ∧ ¬r1 = 4 ∧ ¬r1 = 31) ∧
                                          (r2 < 32 ∧ ¬r2 = 0 ∧ ¬r2 = 2 ∧ ¬r2 = 3 ∧ ¬r2 = 4 ∧ ¬r2 = 31) ∧
                                            -int_of_num 2048 ≤ w ∧ w ≤ int_of_num 2047) ∧
                                      asm_ok (Inst (Mem Load32 r1 (Addr r2 w))) riscv_config =
                                          ((r1 < 32 ∧ ¬r1 = 0 ∧ ¬r1 = 2 ∧ ¬r1 = 3 ∧ ¬r1 = 4 ∧ ¬r1 = 31) ∧
                                            (r2 < 32 ∧ ¬r2 = 0 ∧ ¬r2 = 2 ∧ ¬r2 = 3 ∧ ¬r2 = 4 ∧ ¬r2 = 31) ∧
                                              -int_of_num 2048 ≤ w ∧ w ≤ int_of_num 2047) ∧
                                        asm_ok (Inst (Mem Store r1 (Addr r2 w))) riscv_config =
                                            ((r1 < 32 ∧ ¬r1 = 0 ∧ ¬r1 = 2 ∧ ¬r1 = 3 ∧ ¬r1 = 4 ∧ ¬r1 = 31) ∧
                                              (r2 < 32 ∧ ¬r2 = 0 ∧ ¬r2 = 2 ∧ ¬r2 = 3 ∧ ¬r2 = 4 ∧ ¬r2 = 31) ∧
                                                -int_of_num 2048 ≤ w ∧ w ≤ int_of_num 2047) ∧
                                          asm_ok (Inst (Mem Store8 r1 (Addr r2 w))) riscv_config =
                                              ((r1 < 32 ∧ ¬r1 = 0 ∧ ¬r1 = 2 ∧ ¬r1 = 3 ∧ ¬r1 = 4 ∧ ¬r1 = 31) ∧
                                                (r2 < 32 ∧ ¬r2 = 0 ∧ ¬r2 = 2 ∧ ¬r2 = 3 ∧ ¬r2 = 4 ∧ ¬r2 = 31) ∧
                                                  -int_of_num 2048 ≤ w ∧ w ≤ int_of_num 2047) ∧
                                            asm_ok (Inst (Mem Store16 r1 (Addr r2 w))) riscv_config =
                                                ((r1 < 32 ∧ ¬r1 = 0 ∧ ¬r1 = 2 ∧ ¬r1 = 3 ∧ ¬r1 = 4 ∧ ¬r1 = 31) ∧
                                                  (r2 < 32 ∧ ¬r2 = 0 ∧ ¬r2 = 2 ∧ ¬r2 = 3 ∧ ¬r2 = 4 ∧ ¬r2 = 31) ∧
                                                    -int_of_num 2048 ≤ w ∧ w ≤ int_of_num 2047) ∧
                                              asm_ok (Inst (Mem Store32 r1 (Addr r2 w))) riscv_config =
                                                  ((r1 < 32 ∧ ¬r1 = 0 ∧ ¬r1 = 2 ∧ ¬r1 = 3 ∧ ¬r1 = 4 ∧ ¬r1 = 31) ∧
                                                    (r2 < 32 ∧ ¬r2 = 0 ∧ ¬r2 = 2 ∧ ¬r2 = 3 ∧ ¬r2 = 4 ∧ ¬r2 = 31) ∧
                                                      -int_of_num 2048 ≤ w ∧ w ≤ int_of_num 2047) ∧
                                                asm_ok (Inst (FP (FPLess r d1 d2))) riscv_config = False ∧
                                                  asm_ok (Inst (FP (FPLessEqual r d1 d2))) riscv_config = False ∧
                                                    asm_ok (Inst (FP (FPEqual r d1 d2))) riscv_config = False ∧
                                                      asm_ok (Inst (FP (FPMov d1 d2))) riscv_config = False ∧
                                                        asm_ok (Inst (FP (FPMovToReg r1 r2 d))) riscv_config = False ∧
                                                          asm_ok (Inst (FP (FPMovFromReg d r1 r2))) riscv_config = False ∧
                                                            asm_ok (Inst (FP (FPToInt r d))) riscv_config = False ∧
                                                              asm_ok (Inst (FP (FPFromInt d r))) riscv_config = False ∧
                                                                asm_ok (Inst (FP (FPAbs d1 d2))) riscv_config = False ∧
                                                                  asm_ok (Inst (FP (FPNeg d1 d2))) riscv_config = False ∧
                                                                    asm_ok (Inst (FP (FPSqrt d1 d2))) riscv_config =
                                                                        False ∧
                                                                      asm_ok (Inst (FP (FPAdd d1 d2 d3))) riscv_config =
                                                                          False ∧
                                                                        asm_ok (Inst (FP (FPSub d1 d2 d3))) riscv_config =
                                                                            False ∧
                                                                          asm_ok (Inst (FP (FPMul d1 d2 d3)))
                                                                                riscv_config =
                                                                              False ∧
                                                                            asm_ok (Inst (FP (FPDiv d1 d2 d3)))
                                                                                  riscv_config =
                                                                                False ∧
                                                                              asm_ok (Inst (FP (FPFma d1 d2 d3)))
                                                                                    riscv_config =
                                                                                  False ∧
                                                                                asm_ok (Jump w) riscv_config =
                                                                                    (-int_of_num 2147483648 ≤ w ∧
                                                                                      w ≤ int_of_num 2147481599 ∧
                                                                                        int_divides (int_of_num 4) w) ∧
                                                                                  asm_ok (JumpCmp x r1 (Reg r2) w)
                                                                                        riscv_config =
                                                                                      ((-int_of_num 1048568 ≤ w ∧
                                                                                          w ≤ int_of_num 1048579 ∧
                                                                                            int_divides (int_of_num 4)
                                                                                              w) ∧
                                                                                        (r1 < 32 ∧
                                                                                            ¬r1 = 0 ∧
                                                                                              ¬r1 = 2 ∧
                                                                                                ¬r1 = 3 ∧
                                                                                                  ¬r1 = 4 ∧ ¬r1 = 31) ∧
                                                                                          r2 < 32 ∧
                                                                                            ¬r2 = 0 ∧
                                                                                              ¬r2 = 2 ∧
                                                                                                ¬r2 = 3 ∧
                                                                                                  ¬r2 = 4 ∧ ¬r2 = 31) ∧
                                                                                    asm_ok (JumpCmp x r1 (Imm i) w)
                                                                                          riscv_config =
                                                                                        ((-int_of_num 1048568 ≤ w ∧
                                                                                            w ≤ int_of_num 1048579 ∧
                                                                                              int_divides (int_of_num 4)
                                                                                                w) ∧
                                                                                          (r1 < 32 ∧
                                                                                              ¬r1 = 0 ∧
                                                                                                ¬r1 = 2 ∧
                                                                                                  ¬r1 = 3 ∧
                                                                                                    ¬r1 = 4 ∧ ¬r1 = 31) ∧
                                                                                            -int_of_num 2048 ≤ i ∧
                                                                                              i ≤ int_of_num 2047) ∧
                                                                                      asm_ok (Call r_1) riscv_config =
                                                                                          (-int_of_num 2147483648 ≤ r_1 ∧
                                                                                            r_1 ≤ int_of_num 2147481599 ∧
                                                                                              int_divides (int_of_num 4)
                                                                                                r_1) ∧
                                                                                        asm_ok (JumpReg r) riscv_config =
                                                                                            (r < 32 ∧
                                                                                              ¬r = 0 ∧
                                                                                                ¬r = 2 ∧
                                                                                                  ¬r = 3 ∧
                                                                                                    ¬r = 4 ∧ ¬r = 31) ∧
                                                                                          asm_ok (Loc r w) riscv_config =
                                                                                            ((r < 32 ∧
                                                                                                ¬r = 0 ∧
                                                                                                  ¬r = 2 ∧
                                                                                                    ¬r = 3 ∧
                                                                                                      ¬r = 4 ∧ ¬r = 31) ∧
                                                                                              -int_of_num 2147483648 ≤ w ∧
                                                                                                w ≤
                                                                                                    int_of_num
                                                                                                      2147481599 ∧
                                                                                                  int_divides
                                                                                                    (int_of_num 4) w) := by
  set_option maxHeartbeats 3000000 in
  intro j
  simp [asm_ok, asm.inst_ok, asm.arith_ok, asm.fp_ok, asm.reg_ok, asm.fp_reg_ok,
    asm.reg_imm_ok, asm.cmp_ok, asm.addr_offset_ok, asm.byte_offset_ok, asm.hw_offset_ok,
    asm.int_offset_ok, asm.jump_offset_ok, asm.cjump_offset_ok, asm.loc_offset_ok,
    asm.offset_ok, asm.isa_bits, arch_width_bits, arch_wordsize, riscv_config,
    MEM, int_of_num, and_assoc]
  repeat' apply And.intro
  all_goals first | grind | (cases n <;> simp <;> grind)

end riscv_target
