import CakeML.Compiler.Encoders.Ag32.Ag32
import CakeML.Compiler.Encoders.Asm.AsmProps

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace ag32_target
open HOL
open ag32 (Encode Next ag32_state funcT instruction reg_immT shiftT)
open asm (AddCarry AddOverflow Addr Ag32 Arith Binop Call Const FP IDiv IMul Inst JumpCmp JumpReg Load Load16 Load32 Load8 Loc LongDiv LongMul Lower Mem NotEqual NotLess NotLower NotTest Skip Store Store16 Store32 Store8 SubOverflow Test Xor addr architecture arith asm asm_config binop cmp fp inst memop reg_imm)
open asmProps (target)
open ast (Asr Lsl Lsr Ror shift)
open set_sep (fun2set)

/- HOL4: ∀ms. ag32_ok ms ⇔ aligned 2 ms.PC -/
def ag32_ok (ms : ag32_state) : Prop := aligned 2 (ag32_state.PC ms)

/- HOL4: ∀mem s. is_ag32_init_state mem s ⇔ s.PC = 0w ∧ s.MEM = mem ∧ s.R = K 0w ∧ s.io_events = [] -/
def is_ag32_init_state (mem : word (Fin 32) → word (Fin 8)) (s : ag32_state) : Prop :=
  ag32_state.PC s = n2w 0 ∧ ag32_state.MEM s = mem ∧ ag32_state.R s = K (n2w 0) ∧ ag32_state.io_events s = []

/- HOL4: ∀i. ag32_encode1 i = (let w = Encode i in [(7 >< 0) w; (15 >< 8) w; (23 >< 16) w; (31 >< 24) w]) -/
def ag32_encode1 (i : instruction) : List (word (Fin 8)) :=
  let w := Encode i;
  [word_extract 7 0 w, word_extract 15 8 w, word_extract 23 16 w, word_extract 31 24 w]

/- HOL4: ag32_encode = flip LIST_BIND ag32_encode1 -/
def ag32_encode : List instruction → List (word (Fin 8)) := C LIST_BIND ag32_encode1

/- HOL4: ag32_bop Add = fAdd ∧ ag32_bop Sub = fSub ∧ ag32_bop And = fAnd ∧ ag32_bop Or = fOr ∧ ag32_bop Xor = fXor -/
def ag32_bop : binop → funcT
  | asm.Add => funcT.fAdd
  | asm.Sub => funcT.fSub
  | asm.And => funcT.fAnd
  | asm.Or => funcT.fOr
  | Xor => funcT.fXor

/- HOL4: ag32_sh Lsl = shiftLL ∧ ag32_sh Lsr = shiftLR ∧ ag32_sh Asr = shiftAR ∧ ag32_sh Ror = shiftRor -/
def ag32_sh : shift → shiftT
  | Lsl => shiftT.shiftLL
  | Lsr => shiftT.shiftLR
  | Asr => shiftT.shiftAR
  | Ror => shiftT.shiftRor

/- HOL4: ag32_cmp Equal = fEqual ∧ ag32_cmp Less = fLess ∧ ag32_cmp Lower = fLower ∧ ag32_cmp Test = fAnd ∧
  ag32_cmp NotEqual = fEqual ∧ ag32_cmp NotLess = fLess ∧ ag32_cmp NotLower = fLower ∧ ag32_cmp NotTest = fAnd -/
def ag32_cmp : cmp → funcT
  | asm.Equal => funcT.fEqual
  | asm.Less => funcT.fLess
  | Lower => funcT.fLower
  | Test => funcT.fAnd
  | NotEqual => funcT.fEqual
  | NotLess => funcT.fLess
  | NotLower => funcT.fLower
  | NotTest => funcT.fAnd

/- HOL4: ∀r v.
    ag32_constant (r,v) =
    if -0x7FFFFFw ≤ v ∧ v < 0x7FFFFFw then (let (b,n) = if 0w ≤ v then (F,v) else (T,-v) in [LoadConstant (r,b,w2w n)])
    else [LoadConstant (r,F,(22 >< 0) v); LoadUpperConstant (r,(31 >< 23) v)] -/
def ag32_constant : word (Fin 6) × word (Fin 32) → List instruction
  | (r, v) =>
    if word_le (word_2comp (n2w 8388607)) v ∧ word_lt v (n2w 8388607) then
      let (b, n) := if word_le (n2w 0) v then (False, v) else (True, word_2comp v);
      [instruction.LoadConstant (r, b, w2w n)]
    else
      [instruction.LoadConstant (r, False, word_extract 22 0 v), instruction.LoadUpperConstant (r, word_extract 31 23 v)]

/- HOL4: ∀r v adjust_offset.
    ag32_jump_constant (r,v,adjust_offset) =
    (let
       v = if adjust_offset then v − 8w else v
     in
       [LoadConstant (r,F,(22 >< 0) v); LoadUpperConstant (r,(31 >< 23) v)]) -/
def ag32_jump_constant : word (Fin 6) × word (Fin 32) × Prop → List instruction
  | (r, v, adjust_offset) =>
    let v := if adjust_offset then word_sub v (n2w 8) else v;
    [instruction.LoadConstant (r, False, word_extract 22 0 v), instruction.LoadUpperConstant (r, word_extract 31 23 v)]

/- HOL4: ag32_enc (Inst Skip) = ag32_encode1 (Normal (fOr,0w,Reg 0w,Imm 0w)) ∧
  ag32_enc (Inst (Const r i)) = ag32_encode (ag32_constant (n2w r,i2w i)) ∧
  ag32_enc (Inst (Arith (Binop bop r1 r2 (Reg r3)))) =
  ag32_encode1 (Normal (ag32_bop bop,n2w r1,Reg (n2w r2),Reg (n2w r3))) ∧
  ag32_enc (Inst (Arith (Binop bop r1 r2 (Imm i)))) =
  (if -32w ≤ i2w i ∧ i2w i < 32w then ag32_encode1 (Normal (ag32_bop bop,n2w r1,Reg (n2w r2),Imm (w2w (i2w i))))
   else ag32_encode (ag32_constant (63w,i2w i) ++ [Normal (ag32_bop bop,n2w r1,Reg (n2w r2),Reg 63w)])) ∧
  ag32_enc (Inst (Arith (Shift sh r1 r2 (Imm i)))) =
  ag32_encode1 (Shift (ag32_sh sh,n2w r1,Reg (n2w r2),Imm (w2w (i2w i)))) ∧
  ag32_enc (Inst (Arith (Shift sh r1 r2 (Reg r3)))) = ag32_encode1 (Shift (ag32_sh sh,n2w r1,Reg (n2w r2),Reg (n2w r3))) ∧
  ag32_enc (Inst (Arith (Div v0 v1 v2))) = ag32_encode1 ReservedInstr ∧
  ag32_enc (Inst (Arith (LongMul r1 r2 r3 r4))) =
  ag32_encode [Normal (fMulHU,n2w r1,Reg (n2w r3),Reg (n2w r4)); Normal (fMul,n2w r2,Reg (n2w r3),Reg (n2w r4))] ∧
  ag32_enc (Inst (Arith (LongDiv v3 v4 v5 v6 v7))) = ag32_encode1 ReservedInstr ∧
  ag32_enc (Inst (Arith (IMul v8 v9 v10 v11))) = ag32_encode1 ReservedInstr ∧
  ag32_enc (Inst (Arith (IDiv v12 v13 v14 v15))) = ag32_encode1 ReservedInstr ∧
  ag32_enc (Inst (Arith (AddCarry r1 r2 r3 r4))) =
  ag32_encode
    [Normal (fAdd,63w,Imm (-1w),Reg (n2w r4)); Normal (fAddWithCarry,n2w r1,Reg (n2w r2),Reg (n2w r3));
     Normal (fCarry,n2w r4,Imm 0w,Imm 0w)] ∧
  ag32_enc (Inst (Arith (AddOverflow r1 r2 r3 r4))) =
  ag32_encode [Normal (fAdd,n2w r1,Reg (n2w r2),Reg (n2w r3)); Normal (fOverflow,n2w r4,Imm 0w,Imm 0w)] ∧
  ag32_enc (Inst (Arith (SubOverflow r1 r2 r3 r4))) =
  ag32_encode [Normal (fSub,n2w r1,Reg (n2w r2),Reg (n2w r3)); Normal (fOverflow,n2w r4,Imm 0w,Imm 0w)] ∧
  ag32_enc (Inst (Mem Load r1 (Addr r2 a))) =
  (if -32 ≤ a ∧ a < 32 then
     ag32_encode [Normal (fAdd,n2w r1,Reg (n2w r2),Imm (w2w (i2w a))); LoadMEM (n2w r1,Reg (n2w r1))]
   else
     ag32_encode
       (ag32_constant (63w,i2w a) ++ [Normal (fAdd,n2w r1,Reg (n2w r2),Reg 63w); LoadMEM (n2w r1,Reg (n2w r1))])) ∧
  ag32_enc (Inst (Mem Load32 r1 (Addr r2 a))) =
  (if -32 ≤ a ∧ a < 32 then
     ag32_encode [Normal (fAdd,n2w r1,Reg (n2w r2),Imm (w2w (i2w a))); LoadMEM (n2w r1,Reg (n2w r1))]
   else
     ag32_encode
       (ag32_constant (63w,i2w a) ++ [Normal (fAdd,n2w r1,Reg (n2w r2),Reg 63w); LoadMEM (n2w r1,Reg (n2w r1))])) ∧
  ag32_enc (Inst (Mem Load16 r1 (Addr r2 a))) =
  (if -32 ≤ a ∧ a < 32 then
     ag32_encode [Normal (fAdd,n2w r1,Reg (n2w r2),Imm (w2w (i2w a))); LoadMEM (n2w r1,Reg (n2w r1))]
   else
     ag32_encode
       (ag32_constant (63w,i2w a) ++ [Normal (fAdd,n2w r1,Reg (n2w r2),Reg 63w); LoadMEM (n2w r1,Reg (n2w r1))])) ∧
  ag32_enc (Inst (Mem Load8 r1 (Addr r2 a))) =
  (if -32 ≤ a ∧ a < 32 then
     ag32_encode [Normal (fAdd,n2w r1,Reg (n2w r2),Imm (w2w (i2w a))); LoadMEMByte (n2w r1,Reg (n2w r1))]
   else
     ag32_encode
       (ag32_constant (63w,i2w a) ++ [Normal (fAdd,n2w r1,Reg (n2w r2),Reg 63w); LoadMEMByte (n2w r1,Reg (n2w r1))])) ∧
  ag32_enc (Inst (Mem Store r1 (Addr r2 a))) =
  (if -32 ≤ a ∧ a < 32 then
     ag32_encode [Normal (fAdd,63w,Reg (n2w r2),Imm (w2w (i2w a))); StoreMEM (Reg (n2w r1),Reg 63w)]
   else
     ag32_encode
       (ag32_constant (63w,i2w a) ++ [Normal (fAdd,63w,Reg (n2w r2),Reg 63w); StoreMEM (Reg (n2w r1),Reg 63w)])) ∧
  ag32_enc (Inst (Mem Store32 r1 (Addr r2 a))) =
  (if -32 ≤ a ∧ a < 32 then
     ag32_encode [Normal (fAdd,63w,Reg (n2w r2),Imm (w2w (i2w a))); StoreMEM (Reg (n2w r1),Reg 63w)]
   else
     ag32_encode
       (ag32_constant (63w,i2w a) ++ [Normal (fAdd,63w,Reg (n2w r2),Reg 63w); StoreMEM (Reg (n2w r1),Reg 63w)])) ∧
  ag32_enc (Inst (Mem Store16 r1 (Addr r2 a))) =
  (if -32 ≤ a ∧ a < 32 then
     ag32_encode [Normal (fAdd,63w,Reg (n2w r2),Imm (w2w (i2w a))); StoreMEM (Reg (n2w r1),Reg 63w)]
   else
     ag32_encode
       (ag32_constant (63w,i2w a) ++ [Normal (fAdd,63w,Reg (n2w r2),Reg 63w); StoreMEM (Reg (n2w r1),Reg 63w)])) ∧
  ag32_enc (Inst (Mem Store8 r1 (Addr r2 a))) =
  (if -32 ≤ a ∧ a < 32 then
     ag32_encode [Normal (fAdd,63w,Reg (n2w r2),Imm (w2w (i2w a))); StoreMEMByte (Reg (n2w r1),Reg 63w)]
   else
     ag32_encode
       (ag32_constant (63w,i2w a) ++ [Normal (fAdd,63w,Reg (n2w r2),Reg 63w); StoreMEMByte (Reg (n2w r1),Reg 63w)])) ∧
  ag32_enc (Inst (FP v16)) = ag32_encode1 ReservedInstr ∧
  ag32_enc (Jump a) = ag32_encode (ag32_jump_constant (63w,i2w a,T) ++ [Jump (fAdd,63w,Reg 63w)]) ∧
  ag32_enc (Call a) = ag32_encode (ag32_jump_constant (63w,i2w a,T) ++ [Jump (fAdd,0w,Reg 63w)]) ∧
  ag32_enc (JumpReg r) = ag32_encode1 (Jump (fSnd,63w,Reg (n2w r))) ∧
  ag32_enc (Loc r i) =
  (let
     j = i2w i − 4w
   in
     ag32_encode (Jump (fAdd,n2w r,Imm 4w)::(ag32_jump_constant (63w,j,F) ++ [Normal (fAdd,n2w r,Reg (n2w r),Reg 63w)]))) ∧
  ag32_enc (JumpCmp cmp r1 (Reg r2) a) =
  (let
     arg = (ag32_cmp cmp,Reg 63w,Reg (n2w r1),Reg (n2w r2))
   in
     ag32_encode
       (ag32_jump_constant (63w,i2w a,T) ++
        [if cmp ∈ {Test; NotEqual; NotLess; NotLower} then JumpIfZero arg else JumpIfNotZero arg])) ∧
  ag32_enc (JumpCmp cmp r (Imm i) a) =
  (let
     arg = (ag32_cmp cmp,Reg 63w,Reg (n2w r),Imm (w2w (i2w i)))
   in
     ag32_encode
       (ag32_jump_constant (63w,i2w a,T) ++
        [if cmp ∈ {Test; NotEqual; NotLess; NotLower} then JumpIfZero arg else JumpIfNotZero arg])) -/
def ag32_enc : asm → List (word (Fin 8))
  | Inst Skip =>
    ag32_encode1 (instruction.Normal (funcT.fOr, n2w 0, reg_immT.Reg (n2w 0), reg_immT.Imm (n2w 0)))
  | Inst (Const r i) => ag32_encode (ag32_constant (n2w r, i2w i))
  | Inst (Arith (Binop bop r1 r2 (asm.Reg r3))) =>
    ag32_encode1 (instruction.Normal (ag32_bop bop, n2w r1, reg_immT.Reg (n2w r2), reg_immT.Reg (n2w r3)))
  | Inst (Arith (Binop bop r1 r2 (asm.Imm i))) =>
    if word_le (word_2comp (n2w 32) : word (Fin 32)) (i2w i) ∧ word_lt (i2w i : word (Fin 32)) (n2w 32) then
      ag32_encode1
        (instruction.Normal (ag32_bop bop, n2w r1, reg_immT.Reg (n2w r2), reg_immT.Imm (w2w (i2w i : word (Fin 32)))))
    else
      ag32_encode
        (APPEND (ag32_constant (n2w 63, i2w i))
          [instruction.Normal (ag32_bop bop, n2w r1, reg_immT.Reg (n2w r2), reg_immT.Reg (n2w 63))])
  | Inst (Arith (asm.Shift sh r1 r2 (asm.Imm i))) =>
    ag32_encode1
      (instruction.Shift (ag32_sh sh, n2w r1, reg_immT.Reg (n2w r2), reg_immT.Imm (w2w (i2w i : word (Fin 32)))))
  | Inst (Arith (asm.Shift sh r1 r2 (asm.Reg r3))) =>
    ag32_encode1 (instruction.Shift (ag32_sh sh, n2w r1, reg_immT.Reg (n2w r2), reg_immT.Reg (n2w r3)))
  | Inst (Arith (asm.Div v0 v1 v2)) => ag32_encode1 instruction.ReservedInstr
  | Inst (Arith (LongMul r1 r2 r3 r4)) =>
    ag32_encode
      [instruction.Normal (funcT.fMulHU, n2w r1, reg_immT.Reg (n2w r3), reg_immT.Reg (n2w r4)),
        instruction.Normal (funcT.fMul, n2w r2, reg_immT.Reg (n2w r3), reg_immT.Reg (n2w r4))]
  | Inst (Arith (LongDiv v3 v4 v5 v6 v7)) => ag32_encode1 instruction.ReservedInstr
  | Inst (Arith (IMul v8 v9 v10 v11)) => ag32_encode1 instruction.ReservedInstr
  | Inst (Arith (IDiv v12 v13 v14 v15)) => ag32_encode1 instruction.ReservedInstr
  | Inst (Arith (AddCarry r1 r2 r3 r4)) =>
    ag32_encode
      [instruction.Normal (funcT.fAdd, n2w 63, reg_immT.Imm (word_2comp (n2w 1)), reg_immT.Reg (n2w r4)),
        instruction.Normal (funcT.fAddWithCarry, n2w r1, reg_immT.Reg (n2w r2), reg_immT.Reg (n2w r3)),
        instruction.Normal (funcT.fCarry, n2w r4, reg_immT.Imm (n2w 0), reg_immT.Imm (n2w 0))]
  | Inst (Arith (AddOverflow r1 r2 r3 r4)) =>
    ag32_encode
      [instruction.Normal (funcT.fAdd, n2w r1, reg_immT.Reg (n2w r2), reg_immT.Reg (n2w r3)),
        instruction.Normal (funcT.fOverflow, n2w r4, reg_immT.Imm (n2w 0), reg_immT.Imm (n2w 0))]
  | Inst (Arith (SubOverflow r1 r2 r3 r4)) =>
    ag32_encode
      [instruction.Normal (funcT.fSub, n2w r1, reg_immT.Reg (n2w r2), reg_immT.Reg (n2w r3)),
        instruction.Normal (funcT.fOverflow, n2w r4, reg_immT.Imm (n2w 0), reg_immT.Imm (n2w 0))]
  | Inst (Mem Load r1 (Addr r2 a)) =>
    if -int_of_num 32 ≤ a ∧ a < int_of_num 32 then
      ag32_encode
        [instruction.Normal (funcT.fAdd, n2w r1, reg_immT.Reg (n2w r2), reg_immT.Imm (w2w (i2w a : word (Fin 32)))),
          instruction.LoadMEM (n2w r1, reg_immT.Reg (n2w r1))]
    else
      ag32_encode
        (APPEND (ag32_constant (n2w 63, i2w a))
          [instruction.Normal (funcT.fAdd, n2w r1, reg_immT.Reg (n2w r2), reg_immT.Reg (n2w 63)),
            instruction.LoadMEM (n2w r1, reg_immT.Reg (n2w r1))])
  | Inst (Mem Load32 r1 (Addr r2 a)) =>
    if -int_of_num 32 ≤ a ∧ a < int_of_num 32 then
      ag32_encode
        [instruction.Normal (funcT.fAdd, n2w r1, reg_immT.Reg (n2w r2), reg_immT.Imm (w2w (i2w a : word (Fin 32)))),
          instruction.LoadMEM (n2w r1, reg_immT.Reg (n2w r1))]
    else
      ag32_encode
        (APPEND (ag32_constant (n2w 63, i2w a))
          [instruction.Normal (funcT.fAdd, n2w r1, reg_immT.Reg (n2w r2), reg_immT.Reg (n2w 63)),
            instruction.LoadMEM (n2w r1, reg_immT.Reg (n2w r1))])
  | Inst (Mem Load16 r1 (Addr r2 a)) =>
    if -int_of_num 32 ≤ a ∧ a < int_of_num 32 then
      ag32_encode
        [instruction.Normal (funcT.fAdd, n2w r1, reg_immT.Reg (n2w r2), reg_immT.Imm (w2w (i2w a : word (Fin 32)))),
          instruction.LoadMEM (n2w r1, reg_immT.Reg (n2w r1))]
    else
      ag32_encode
        (APPEND (ag32_constant (n2w 63, i2w a))
          [instruction.Normal (funcT.fAdd, n2w r1, reg_immT.Reg (n2w r2), reg_immT.Reg (n2w 63)),
            instruction.LoadMEM (n2w r1, reg_immT.Reg (n2w r1))])
  | Inst (Mem Load8 r1 (Addr r2 a)) =>
    if -int_of_num 32 ≤ a ∧ a < int_of_num 32 then
      ag32_encode
        [instruction.Normal (funcT.fAdd, n2w r1, reg_immT.Reg (n2w r2), reg_immT.Imm (w2w (i2w a : word (Fin 32)))),
          instruction.LoadMEMByte (n2w r1, reg_immT.Reg (n2w r1))]
    else
      ag32_encode
        (APPEND (ag32_constant (n2w 63, i2w a))
          [instruction.Normal (funcT.fAdd, n2w r1, reg_immT.Reg (n2w r2), reg_immT.Reg (n2w 63)),
            instruction.LoadMEMByte (n2w r1, reg_immT.Reg (n2w r1))])
  | Inst (Mem Store r1 (Addr r2 a)) =>
    if -int_of_num 32 ≤ a ∧ a < int_of_num 32 then
      ag32_encode
        [instruction.Normal (funcT.fAdd, n2w 63, reg_immT.Reg (n2w r2), reg_immT.Imm (w2w (i2w a : word (Fin 32)))),
          instruction.StoreMEM (reg_immT.Reg (n2w r1), reg_immT.Reg (n2w 63))]
    else
      ag32_encode
        (APPEND (ag32_constant (n2w 63, i2w a))
          [instruction.Normal (funcT.fAdd, n2w 63, reg_immT.Reg (n2w r2), reg_immT.Reg (n2w 63)),
            instruction.StoreMEM (reg_immT.Reg (n2w r1), reg_immT.Reg (n2w 63))])
  | Inst (Mem Store32 r1 (Addr r2 a)) =>
    if -int_of_num 32 ≤ a ∧ a < int_of_num 32 then
      ag32_encode
        [instruction.Normal (funcT.fAdd, n2w 63, reg_immT.Reg (n2w r2), reg_immT.Imm (w2w (i2w a : word (Fin 32)))),
          instruction.StoreMEM (reg_immT.Reg (n2w r1), reg_immT.Reg (n2w 63))]
    else
      ag32_encode
        (APPEND (ag32_constant (n2w 63, i2w a))
          [instruction.Normal (funcT.fAdd, n2w 63, reg_immT.Reg (n2w r2), reg_immT.Reg (n2w 63)),
            instruction.StoreMEM (reg_immT.Reg (n2w r1), reg_immT.Reg (n2w 63))])
  | Inst (Mem Store16 r1 (Addr r2 a)) =>
    if -int_of_num 32 ≤ a ∧ a < int_of_num 32 then
      ag32_encode
        [instruction.Normal (funcT.fAdd, n2w 63, reg_immT.Reg (n2w r2), reg_immT.Imm (w2w (i2w a : word (Fin 32)))),
          instruction.StoreMEM (reg_immT.Reg (n2w r1), reg_immT.Reg (n2w 63))]
    else
      ag32_encode
        (APPEND (ag32_constant (n2w 63, i2w a))
          [instruction.Normal (funcT.fAdd, n2w 63, reg_immT.Reg (n2w r2), reg_immT.Reg (n2w 63)),
            instruction.StoreMEM (reg_immT.Reg (n2w r1), reg_immT.Reg (n2w 63))])
  | Inst (Mem Store8 r1 (Addr r2 a)) =>
    if -int_of_num 32 ≤ a ∧ a < int_of_num 32 then
      ag32_encode
        [instruction.Normal (funcT.fAdd, n2w 63, reg_immT.Reg (n2w r2), reg_immT.Imm (w2w (i2w a : word (Fin 32)))),
          instruction.StoreMEMByte (reg_immT.Reg (n2w r1), reg_immT.Reg (n2w 63))]
    else
      ag32_encode
        (APPEND (ag32_constant (n2w 63, i2w a))
          [instruction.Normal (funcT.fAdd, n2w 63, reg_immT.Reg (n2w r2), reg_immT.Reg (n2w 63)),
            instruction.StoreMEMByte (reg_immT.Reg (n2w r1), reg_immT.Reg (n2w 63))])
  | Inst (FP v16) => ag32_encode1 instruction.ReservedInstr
  | asm.Jump a =>
    ag32_encode
      (APPEND (ag32_jump_constant (n2w 63, i2w a, True)) [instruction.Jump (funcT.fAdd, n2w 63, reg_immT.Reg (n2w 63))])
  | Call a =>
    ag32_encode
      (APPEND (ag32_jump_constant (n2w 63, i2w a, True)) [instruction.Jump (funcT.fAdd, n2w 0, reg_immT.Reg (n2w 63))])
  | JumpReg r => ag32_encode1 (instruction.Jump (funcT.fSnd, n2w 63, reg_immT.Reg (n2w r)))
  | Loc r i =>
    let j := (word_sub (i2w i) (n2w 4) : word (Fin 32));
    ag32_encode
      (instruction.Jump (funcT.fAdd, n2w r, reg_immT.Imm (n2w 4)) ::
        APPEND (ag32_jump_constant (n2w 63, j, False))
          [instruction.Normal (funcT.fAdd, n2w r, reg_immT.Reg (n2w r), reg_immT.Reg (n2w 63))])
  | JumpCmp cmp r1 (asm.Reg r2) a =>
    let arg := (ag32_cmp cmp, reg_immT.Reg (n2w 63), reg_immT.Reg (n2w r1), reg_immT.Reg (n2w r2));
    ag32_encode
      (APPEND (ag32_jump_constant (n2w 63, i2w a, True))
        [if IN cmp (INSERT Test (INSERT NotEqual (INSERT NotLess (INSERT NotLower EMPTY)))) then
            instruction.JumpIfZero arg
          else instruction.JumpIfNotZero arg])
  | JumpCmp cmp r (asm.Imm i) a =>
    let arg := (ag32_cmp cmp, reg_immT.Reg (n2w 63), reg_immT.Reg (n2w r), reg_immT.Imm (w2w (i2w i : word (Fin 32))));
    ag32_encode
      (APPEND (ag32_jump_constant (n2w 63, i2w a, True))
        [if IN cmp (INSERT Test (INSERT NotEqual (INSERT NotLess (INSERT NotLower EMPTY)))) then
            instruction.JumpIfZero arg
          else instruction.JumpIfNotZero arg])

/- HOL4: ag32_config =
  <|ISA := Ag32; encode := ag32_enc; code_alignment := 2; reg_count := 64; fp_reg_count := 0; avoid_regs := [63];
    link_reg := SOME 0; two_reg_arith := F; big_endian := F;
    valid_imm := (λi n. if ISL i then -8388607 ≤ n ∧ n < 8388607 else -32 ≤ n ∧ n < 32);
    addr_offset := (-8388607,8388607); hw_offset := (-8388607,8388607); byte_offset := (-32,31);
    jump_offset := (-2147483643,2147483647); cjump_offset := (-2147483643,2147483647);
    loc_offset := (-2147483643,2147483647)|> -/
def ag32_config : asm_config :=
  {
    loc_offset := (-int_of_num 2147483643, int_of_num 2147483647),
    cjump_offset := (-int_of_num 2147483643, int_of_num 2147483647),
    jump_offset := (-int_of_num 2147483643, int_of_num 2147483647), byte_offset := (-int_of_num 32, int_of_num 31),
    hw_offset := (-int_of_num 8388607, int_of_num 8388607), addr_offset := (-int_of_num 8388607, int_of_num 8388607),
    valid_imm := fun i n =>
      if ISL i then -int_of_num 8388607 ≤ n ∧ n < int_of_num 8388607 else -int_of_num 32 ≤ n ∧ n < int_of_num 32,
    big_endian := False, two_reg_arith := False, link_reg := some 0, avoid_regs := [63], fp_reg_count := 0,
    reg_count := 64, code_alignment := 2, encode := ag32_enc, ISA := Ag32 : asm_config }

/- HOL4: ∀d s. ag32_proj d s = (s.PC,s.R,fun2set (s.MEM,d),s.CarryFlag,s.OverflowFlag) -/
def ag32_proj (d : word (Fin 32) → Prop) (s : ag32_state) : word (Fin 32) × (word (Fin 6) → word (Fin 32)) × (word (Fin 32) × word (Fin 8) → Prop) × Prop × Prop :=
  (ag32_state.PC s, ag32_state.R s, fun2set (ag32_state.MEM s, d), ag32_state.CarryFlag s, ag32_state.OverflowFlag s)

/- HOL4: ag32_target =
  <|next := Next; config := ag32_config; get_pc := ag32_state_PC; get_reg := (λs. s.R ∘ n2w);
    get_byte := ag32_state_MEM; state_ok := ag32_ok; proj := ag32_proj|> -/
def ag32_target : target (Fin 32) ag32_state
  (word (Fin 32) × (word (Fin 6) → word (Fin 32)) × (word (Fin 32) × word (Fin 8) → Prop) × Prop × Prop) :=
  target.next_fupd (K Next)
    (target.config_fupd (K ag32_config)
      (target.get_pc_fupd (K ag32_state.PC)
        (target.get_reg_fupd (K fun s => ag32_state.R s ∘ n2w)
          (target.get_byte_fupd (K ag32_state.MEM)
            (target.state_ok_fupd (K ag32_ok)
              (target.proj_fupd
                (K ag32_proj :
                  ((word (Fin 32) → Prop) →
                      ag32_state →
                        word (Fin 32) ×
                          (word (Fin 6) → word (Fin 32)) × (word (Fin 32) × word (Fin 8) → Prop) × Prop × Prop) →
                    (word (Fin 32) → Prop) →
                      ag32_state →
                        word (Fin 32) ×
                          (word (Fin 6) → word (Fin 32)) × (word (Fin 32) × word (Fin 8) → Prop) × Prop × Prop)
                ARB))))))

end ag32_target

namespace ag32_target
open HOL
open asm (AddCarry AddOverflow Addr Ag32 Arith Binop Call Const FP FPAbs FPAdd FPDiv FPEqual FPFma FPFromInt FPLess FPLessEqual FPMov FPMovFromReg FPMovToReg FPMul FPNeg FPSqrt FPSub FPToInt IDiv IMul Imm Inst Jump JumpCmp JumpReg Load Load16 Load32 Load8 Loc LongDiv LongMul Mem Reg Shift Skip Store Store16 Store32 Store8 SubOverflow Xor addr arch_width arch_width_bits arch_wordsize architecture arith asm asm_config asm_ok binop cmp fp inst memop reg_imm)
open ast (Lsl shift)

/- HOL4: ag32_config.ISA = Ag32 ∧ ag32_config.encode = ag32_enc ∧ (ag32_config.big_endian ⇔ F) ∧
  ag32_config.code_alignment = 2 ∧ ag32_config.link_reg = SOME 0 ∧ ag32_config.avoid_regs = [63] ∧
  ag32_config.reg_count = 64 ∧ ag32_config.fp_reg_count = 0 ∧ (ag32_config.two_reg_arith ⇔ F) ∧
  ag32_config.valid_imm = (λi n. if ISL i then -8388607 ≤ n ∧ n < 8388607 else -32 ≤ n ∧ n < 32) ∧
  ag32_config.addr_offset = (-8388607,8388607) ∧ ag32_config.hw_offset = (-8388607,8388607) ∧
  ag32_config.byte_offset = (-32,31) ∧ ag32_config.jump_offset = (-2147483643,2147483647) ∧
  ag32_config.cjump_offset = (-2147483643,2147483647) ∧ ag32_config.loc_offset = (-2147483643,2147483647) -/
theorem ag32_config_thm :
    asm_config.ISA ag32_config = Ag32 ∧
      asm_config.encode ag32_config = ag32_enc ∧
        asm_config.big_endian ag32_config = False ∧
          asm_config.code_alignment ag32_config = 2 ∧
            asm_config.link_reg ag32_config = some 0 ∧
              asm_config.avoid_regs ag32_config = [63] ∧
                asm_config.reg_count ag32_config = 64 ∧
                  asm_config.fp_reg_count ag32_config = 0 ∧
                    asm_config.two_reg_arith ag32_config = False ∧
                      (asm_config.valid_imm ag32_config = fun i n =>
                          if ISL i then -int_of_num 8388607 ≤ n ∧ n < int_of_num 8388607
                          else -int_of_num 32 ≤ n ∧ n < int_of_num 32) ∧
                        asm_config.addr_offset ag32_config = (-int_of_num 8388607, int_of_num 8388607) ∧
                          asm_config.hw_offset ag32_config = (-int_of_num 8388607, int_of_num 8388607) ∧
                            asm_config.byte_offset ag32_config = (-int_of_num 32, int_of_num 31) ∧
                              asm_config.jump_offset ag32_config = (-int_of_num 2147483643, int_of_num 2147483647) ∧
                                asm_config.cjump_offset ag32_config = (-int_of_num 2147483643, int_of_num 2147483647) ∧
                                  asm_config.loc_offset ag32_config = (-int_of_num 2147483643, int_of_num 2147483647) := by
  simp [ag32_config]

/- HOL4: (asm_ok (Inst Skip) ag32_config ⇔ T) ∧ (asm_ok (Inst (Const r w)) ag32_config ⇔ r < 64 ∧ r ≠ 63) ∧
  (asm_ok (Inst (Arith (Binop b r1 r2 (Reg r3)))) ag32_config ⇔
   (r1 < 64 ∧ r1 ≠ 63) ∧ (r2 < 64 ∧ r2 ≠ 63) ∧ r3 < 64 ∧ r3 ≠ 63) ∧
  (asm_ok (Inst (Arith (Binop b r1 r2 (Imm w)))) ag32_config ⇔
   (r1 < 64 ∧ r1 ≠ 63) ∧ (r2 < 64 ∧ r2 ≠ 63) ∧ (b = Xor ∧ w = -1 ∨ -8388607 ≤ w ∧ w < 8388607)) ∧
  (asm_ok (Inst (Arith (Shift s r1 r2 n))) ag32_config ⇔
   (r1 < 64 ∧ r1 ≠ 63) ∧ (r2 < 64 ∧ r2 ≠ 63) ∧
   case n of Reg r => r < 64 ∧ r ≠ 63 | Imm i => (i = 0 ⇒ s = Lsl) ∧ 0 ≤ i ∧ i < &arch_width_bits (arch_wordsize Ag32)) ∧
  (asm_ok (Inst (Arith (Div r1 r2 r3))) ag32_config ⇔ F) ∧
  (asm_ok (Inst (Arith (LongMul r1 r2 r3 r4))) ag32_config ⇔
   (r1 < 64 ∧ r1 ≠ 63) ∧ (r2 < 64 ∧ r2 ≠ 63) ∧ (r3 < 64 ∧ r3 ≠ 63) ∧ (r4 < 64 ∧ r4 ≠ 63) ∧ r1 ≠ r3 ∧ r1 ≠ r4) ∧
  (asm_ok (Inst (Arith (LongDiv r1 r2 r3 r4 r5))) ag32_config ⇔ F) ∧
  (asm_ok (Inst (Arith (AddCarry r1 r2 r3 r4))) ag32_config ⇔
   (r1 < 64 ∧ r1 ≠ 63) ∧ (r2 < 64 ∧ r2 ≠ 63) ∧ (r3 < 64 ∧ r3 ≠ 63) ∧ r4 < 64 ∧ r4 ≠ 63) ∧
  (asm_ok (Inst (Arith (AddOverflow r1 r2 r3 r4))) ag32_config ⇔
   (r1 < 64 ∧ r1 ≠ 63) ∧ (r2 < 64 ∧ r2 ≠ 63) ∧ (r3 < 64 ∧ r3 ≠ 63) ∧ r4 < 64 ∧ r4 ≠ 63) ∧
  (asm_ok (Inst (Arith (SubOverflow r1 r2 r3 r4))) ag32_config ⇔
   (r1 < 64 ∧ r1 ≠ 63) ∧ (r2 < 64 ∧ r2 ≠ 63) ∧ (r3 < 64 ∧ r3 ≠ 63) ∧ r4 < 64 ∧ r4 ≠ 63) ∧
  (asm_ok (Inst (Arith (IMul rd ra rb ro))) ag32_config ⇔ F) ∧
  (asm_ok (Inst (Arith (IDiv rq rr ra rb))) ag32_config ⇔ F) ∧
  (asm_ok (Inst (Mem Load r1 (Addr r2 w))) ag32_config ⇔
   (r1 < 64 ∧ r1 ≠ 63) ∧ (r2 < 64 ∧ r2 ≠ 63) ∧ -8388607 ≤ w ∧ w ≤ 8388607) ∧
  (asm_ok (Inst (Mem Load8 r1 (Addr r2 w))) ag32_config ⇔ (r1 < 64 ∧ r1 ≠ 63) ∧ (r2 < 64 ∧ r2 ≠ 63) ∧ -32 ≤ w ∧ w ≤ 31) ∧
  (asm_ok (Inst (Mem Load16 r1 (Addr r2 w))) ag32_config ⇔ F) ∧
  (asm_ok (Inst (Mem Load32 r1 (Addr r2 w))) ag32_config ⇔
   (r1 < 64 ∧ r1 ≠ 63) ∧ (r2 < 64 ∧ r2 ≠ 63) ∧ -8388607 ≤ w ∧ w ≤ 8388607) ∧
  (asm_ok (Inst (Mem Store r1 (Addr r2 w))) ag32_config ⇔
   (r1 < 64 ∧ r1 ≠ 63) ∧ (r2 < 64 ∧ r2 ≠ 63) ∧ -8388607 ≤ w ∧ w ≤ 8388607) ∧
  (asm_ok (Inst (Mem Store8 r1 (Addr r2 w))) ag32_config ⇔ (r1 < 64 ∧ r1 ≠ 63) ∧ (r2 < 64 ∧ r2 ≠ 63) ∧ -32 ≤ w ∧ w ≤ 31) ∧
  (asm_ok (Inst (Mem Store16 r1 (Addr r2 w))) ag32_config ⇔ F) ∧
  (asm_ok (Inst (Mem Store32 r1 (Addr r2 w))) ag32_config ⇔
   (r1 < 64 ∧ r1 ≠ 63) ∧ (r2 < 64 ∧ r2 ≠ 63) ∧ -8388607 ≤ w ∧ w ≤ 8388607) ∧
  (asm_ok (Inst (FP (FPLess r d1 d2))) ag32_config ⇔ F) ∧ (asm_ok (Inst (FP (FPLessEqual r d1 d2))) ag32_config ⇔ F) ∧
  (asm_ok (Inst (FP (FPEqual r d1 d2))) ag32_config ⇔ F) ∧ (asm_ok (Inst (FP (FPMov d1 d2))) ag32_config ⇔ F) ∧
  (asm_ok (Inst (FP (FPMovToReg r1 r2 d))) ag32_config ⇔ F) ∧
  (asm_ok (Inst (FP (FPMovFromReg d r1 r2))) ag32_config ⇔ F) ∧ (asm_ok (Inst (FP (FPToInt r d))) ag32_config ⇔ F) ∧
  (asm_ok (Inst (FP (FPFromInt d r))) ag32_config ⇔ F) ∧ (asm_ok (Inst (FP (FPAbs d1 d2))) ag32_config ⇔ F) ∧
  (asm_ok (Inst (FP (FPNeg d1 d2))) ag32_config ⇔ F) ∧ (asm_ok (Inst (FP (FPSqrt d1 d2))) ag32_config ⇔ F) ∧
  (asm_ok (Inst (FP (FPAdd d1 d2 d3))) ag32_config ⇔ F) ∧ (asm_ok (Inst (FP (FPSub d1 d2 d3))) ag32_config ⇔ F) ∧
  (asm_ok (Inst (FP (FPMul d1 d2 d3))) ag32_config ⇔ F) ∧ (asm_ok (Inst (FP (FPDiv d1 d2 d3))) ag32_config ⇔ F) ∧
  (asm_ok (Inst (FP (FPFma d1 d2 d3))) ag32_config ⇔ F) ∧
  (asm_ok (Jump w) ag32_config ⇔ -2147483643 ≤ w ∧ w ≤ 2147483647 ∧ 4 int_divides w) ∧
  (asm_ok (JumpCmp x r1 (Reg r2) w) ag32_config ⇔
   (-2147483643 ≤ w ∧ w ≤ 2147483647 ∧ 4 int_divides w) ∧ (r1 < 64 ∧ r1 ≠ 63) ∧ r2 < 64 ∧ r2 ≠ 63) ∧
  (asm_ok (JumpCmp x r1 (Imm i) w) ag32_config ⇔
   (-2147483643 ≤ w ∧ w ≤ 2147483647 ∧ 4 int_divides w) ∧ (r1 < 64 ∧ r1 ≠ 63) ∧ -32 ≤ i ∧ i < 32) ∧
  (asm_ok (Call r) ag32_config ⇔ -2147483643 ≤ r ∧ r ≤ 2147483647 ∧ 4 int_divides r) ∧
  (asm_ok (JumpReg r) ag32_config ⇔ r < 64 ∧ r ≠ 63) ∧
  (asm_ok (Loc r w) ag32_config ⇔ (r < 64 ∧ r ≠ 63) ∧ -2147483643 ≤ w ∧ w ≤ 2147483647 ∧ 4 int_divides w) -/
theorem ag32_asm_ok (r : Nat) (w : Int) (b : binop) (r1 : Nat) (r2 : Nat) (r3 : Nat) (s : shift) (n : reg_imm) (r4 : Nat) (r5 : Nat) (rd : Nat) (ra : Nat) (rb : Nat) (ro : Nat) (rq : Nat) (rr : Nat) (d1 : Nat) (d2 : Nat) (d : Nat) (d3 : Nat) (x : cmp) (i : Int) :
    ∀ (r_1 : Int),
      asm_ok (Inst Skip) ag32_config = True ∧
        asm_ok (Inst (Const r w)) ag32_config = (r < 64 ∧ ¬r = 63) ∧
          asm_ok (Inst (Arith (Binop b r1 r2 (Reg r3)))) ag32_config =
              ((r1 < 64 ∧ ¬r1 = 63) ∧ (r2 < 64 ∧ ¬r2 = 63) ∧ r3 < 64 ∧ ¬r3 = 63) ∧
            asm_ok (Inst (Arith (Binop b r1 r2 (Imm w)))) ag32_config =
                ((r1 < 64 ∧ ¬r1 = 63) ∧
                  (r2 < 64 ∧ ¬r2 = 63) ∧
                    (b = Xor ∧ w = -int_of_num 1 ∨ -int_of_num 8388607 ≤ w ∧ w < int_of_num 8388607)) ∧
              asm_ok (Inst (Arith (Shift s r1 r2 n))) ag32_config =
                  ((r1 < 64 ∧ ¬r1 = 63) ∧
                    (r2 < 64 ∧ ¬r2 = 63) ∧
                      match n with
                      | .Reg r => r < 64 ∧ ¬r = 63
                      | .Imm i =>
                        (i = int_of_num 0 → s = Lsl) ∧
                          int_of_num 0 ≤ i ∧ i < int_of_num (arch_width_bits (arch_wordsize Ag32))) ∧
                asm_ok (Inst (Arith (asm.Div r1 r2 r3))) ag32_config = False ∧
                  asm_ok (Inst (Arith (LongMul r1 r2 r3 r4))) ag32_config =
                      ((r1 < 64 ∧ ¬r1 = 63) ∧
                        (r2 < 64 ∧ ¬r2 = 63) ∧ (r3 < 64 ∧ ¬r3 = 63) ∧ (r4 < 64 ∧ ¬r4 = 63) ∧ ¬r1 = r3 ∧ ¬r1 = r4) ∧
                    asm_ok (Inst (Arith (LongDiv r1 r2 r3 r4 r5))) ag32_config = False ∧
                      asm_ok (Inst (Arith (AddCarry r1 r2 r3 r4))) ag32_config =
                          ((r1 < 64 ∧ ¬r1 = 63) ∧ (r2 < 64 ∧ ¬r2 = 63) ∧ (r3 < 64 ∧ ¬r3 = 63) ∧ r4 < 64 ∧ ¬r4 = 63) ∧
                        asm_ok (Inst (Arith (AddOverflow r1 r2 r3 r4))) ag32_config =
                            ((r1 < 64 ∧ ¬r1 = 63) ∧ (r2 < 64 ∧ ¬r2 = 63) ∧ (r3 < 64 ∧ ¬r3 = 63) ∧ r4 < 64 ∧ ¬r4 = 63) ∧
                          asm_ok (Inst (Arith (SubOverflow r1 r2 r3 r4))) ag32_config =
                              ((r1 < 64 ∧ ¬r1 = 63) ∧ (r2 < 64 ∧ ¬r2 = 63) ∧ (r3 < 64 ∧ ¬r3 = 63) ∧ r4 < 64 ∧ ¬r4 = 63) ∧
                            asm_ok (Inst (Arith (IMul rd ra rb ro))) ag32_config = False ∧
                              asm_ok (Inst (Arith (IDiv rq rr ra rb))) ag32_config = False ∧
                                asm_ok (Inst (Mem Load r1 (Addr r2 w))) ag32_config =
                                    ((r1 < 64 ∧ ¬r1 = 63) ∧
                                      (r2 < 64 ∧ ¬r2 = 63) ∧ -int_of_num 8388607 ≤ w ∧ w ≤ int_of_num 8388607) ∧
                                  asm_ok (Inst (Mem Load8 r1 (Addr r2 w))) ag32_config =
                                      ((r1 < 64 ∧ ¬r1 = 63) ∧
                                        (r2 < 64 ∧ ¬r2 = 63) ∧ -int_of_num 32 ≤ w ∧ w ≤ int_of_num 31) ∧
                                    asm_ok (Inst (Mem Load16 r1 (Addr r2 w))) ag32_config = False ∧
                                      asm_ok (Inst (Mem Load32 r1 (Addr r2 w))) ag32_config =
                                          ((r1 < 64 ∧ ¬r1 = 63) ∧
                                            (r2 < 64 ∧ ¬r2 = 63) ∧ -int_of_num 8388607 ≤ w ∧ w ≤ int_of_num 8388607) ∧
                                        asm_ok (Inst (Mem Store r1 (Addr r2 w))) ag32_config =
                                            ((r1 < 64 ∧ ¬r1 = 63) ∧
                                              (r2 < 64 ∧ ¬r2 = 63) ∧ -int_of_num 8388607 ≤ w ∧ w ≤ int_of_num 8388607) ∧
                                          asm_ok (Inst (Mem Store8 r1 (Addr r2 w))) ag32_config =
                                              ((r1 < 64 ∧ ¬r1 = 63) ∧
                                                (r2 < 64 ∧ ¬r2 = 63) ∧ -int_of_num 32 ≤ w ∧ w ≤ int_of_num 31) ∧
                                            asm_ok (Inst (Mem Store16 r1 (Addr r2 w))) ag32_config = False ∧
                                              asm_ok (Inst (Mem Store32 r1 (Addr r2 w))) ag32_config =
                                                  ((r1 < 64 ∧ ¬r1 = 63) ∧
                                                    (r2 < 64 ∧ ¬r2 = 63) ∧
                                                      -int_of_num 8388607 ≤ w ∧ w ≤ int_of_num 8388607) ∧
                                                asm_ok (Inst (FP (FPLess r d1 d2))) ag32_config = False ∧
                                                  asm_ok (Inst (FP (FPLessEqual r d1 d2))) ag32_config = False ∧
                                                    asm_ok (Inst (FP (FPEqual r d1 d2))) ag32_config = False ∧
                                                      asm_ok (Inst (FP (FPMov d1 d2))) ag32_config = False ∧
                                                        asm_ok (Inst (FP (FPMovToReg r1 r2 d))) ag32_config = False ∧
                                                          asm_ok (Inst (FP (FPMovFromReg d r1 r2))) ag32_config = False ∧
                                                            asm_ok (Inst (FP (FPToInt r d))) ag32_config = False ∧
                                                              asm_ok (Inst (FP (FPFromInt d r))) ag32_config = False ∧
                                                                asm_ok (Inst (FP (FPAbs d1 d2))) ag32_config = False ∧
                                                                  asm_ok (Inst (FP (FPNeg d1 d2))) ag32_config = False ∧
                                                                    asm_ok (Inst (FP (FPSqrt d1 d2))) ag32_config =
                                                                        False ∧
                                                                      asm_ok (Inst (FP (FPAdd d1 d2 d3))) ag32_config =
                                                                          False ∧
                                                                        asm_ok (Inst (FP (FPSub d1 d2 d3))) ag32_config =
                                                                            False ∧
                                                                          asm_ok (Inst (FP (FPMul d1 d2 d3)))
                                                                                ag32_config =
                                                                              False ∧
                                                                            asm_ok (Inst (FP (FPDiv d1 d2 d3)))
                                                                                  ag32_config =
                                                                                False ∧
                                                                              asm_ok (Inst (FP (FPFma d1 d2 d3)))
                                                                                    ag32_config =
                                                                                  False ∧
                                                                                asm_ok (Jump w) ag32_config =
                                                                                    (-int_of_num 2147483643 ≤ w ∧
                                                                                      w ≤ int_of_num 2147483647 ∧
                                                                                        int_divides (int_of_num 4) w) ∧
                                                                                  asm_ok (JumpCmp x r1 (Reg r2) w)
                                                                                        ag32_config =
                                                                                      ((-int_of_num 2147483643 ≤ w ∧
                                                                                          w ≤ int_of_num 2147483647 ∧
                                                                                            int_divides (int_of_num 4)
                                                                                              w) ∧
                                                                                        (r1 < 64 ∧ ¬r1 = 63) ∧
                                                                                          r2 < 64 ∧ ¬r2 = 63) ∧
                                                                                    asm_ok (JumpCmp x r1 (Imm i) w)
                                                                                          ag32_config =
                                                                                        ((-int_of_num 2147483643 ≤ w ∧
                                                                                            w ≤ int_of_num 2147483647 ∧
                                                                                              int_divides (int_of_num 4)
                                                                                                w) ∧
                                                                                          (r1 < 64 ∧ ¬r1 = 63) ∧
                                                                                            -int_of_num 32 ≤ i ∧
                                                                                              i < int_of_num 32) ∧
                                                                                      asm_ok (Call r_1) ag32_config =
                                                                                          (-int_of_num 2147483643 ≤ r_1 ∧
                                                                                            r_1 ≤ int_of_num 2147483647 ∧
                                                                                              int_divides (int_of_num 4)
                                                                                                r_1) ∧
                                                                                        asm_ok (JumpReg r) ag32_config =
                                                                                            (r < 64 ∧ ¬r = 63) ∧
                                                                                          asm_ok (Loc r w) ag32_config =
                                                                                            ((r < 64 ∧ ¬r = 63) ∧
                                                                                              -int_of_num 2147483643 ≤ w ∧
                                                                                                w ≤
                                                                                                    int_of_num
                                                                                                      2147483647 ∧
                                                                                                  int_divides
                                                                                                    (int_of_num 4) w) := by
  intro j
  cases n <;>
    simp [asm_ok, asm.inst_ok, asm.arith_ok, asm.reg_ok, asm.reg_imm_ok, asm.cmp_ok,
      asm.fp_ok, asm.fp_reg_ok, ag32_config, MEM, ISL, asm.isa_bits,
      asm.addr_offset_ok, asm.byte_offset_ok, asm.hw_offset_ok, asm.int_offset_ok,
      asm.jump_offset_ok, asm.cjump_offset_ok, asm.loc_offset_ok, asm.offset_ok, int_of_num]

end ag32_target
