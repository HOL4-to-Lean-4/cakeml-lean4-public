import CakeML.Compiler.Encoders.Asm.AsmProps
import CakeML.L3MachineCode.Arm8.Step.Arm8Step

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace arm8_target
open HOL
open arm8 (AccType Branch BranchType Data DecodeBitMasks Encode EncodeBitMask FloatingPoint LoadStore LogicalOp MachineCode MemOp MoveWideOp NoOperation ProcState SCTLRType ShiftType TCR_EL1 arm8_state exception instruction)
open arm8_step (NextStateARM8)
open asm (ARMv8 AddCarry AddOverflow Addr Arith Binop Call Const FP FPAbs FPAdd FPDiv FPEqual FPFma FPFromInt FPLess FPLessEqual FPMov FPMovFromReg FPMovToReg FPMul FPNeg FPSqrt FPSub FPToInt IDiv IMul Imm Inst Jump JumpCmp JumpReg Load Load16 Load32 Load8 Loc LongDiv LongMul Lower Mem NotEqual NotLess NotLower NotTest Reg Shift Skip Store Store16 Store32 Store8 SubOverflow Test Xor addr architecture arith asm asm_config binop cmp fp inst memop reg_imm)
open asmProps (target)
open asmSem (is_test)
open ast (Asr Lsl Lsr Ror shift)
open set_sep (fun2set)

/- HOL4: arm8_next = THE ∘ NextStateARM8 -/
def arm8_next : arm8_state → arm8_state := THE ∘ NextStateARM8

/- HOL4: ∀ms.
    arm8_ok ms ⇔
    ms.PSTATE.EL = 0w ∧ ¬ms.SCTLR_EL1.E0E ∧ ¬ms.SCTLR_EL1.SA0 ∧ ¬ms.TCR_EL1.TBI1 ∧ ¬ms.TCR_EL1.TBI0 ∧
    ms.exception = NoException ∧ ms.FPCR = 0w ∧ aligned 2 ms.PC -/
def arm8_ok (ms : arm8_state) : Prop :=
  ProcState.EL (arm8_state.PSTATE ms) = n2w 0 ∧
    ¬SCTLRType.E0E (arm8_state.SCTLR_EL1 ms) ∧
      ¬SCTLRType.SA0 (arm8_state.SCTLR_EL1 ms) ∧
        ¬TCR_EL1.TBI1 (arm8_state.TCR_EL1 ms) ∧
          ¬TCR_EL1.TBI0 (arm8_state.TCR_EL1 ms) ∧
            arm8_state.exception ms = exception.NoException ∧ arm8_state.FPCR ms = n2w 0 ∧ aligned 2 (arm8_state.PC ms)

/- HOL4: arm8_encode_fail = [NoOperation] -/
def arm8_encode_fail : List instruction := [NoOperation]

/- HOL4: ∀i. arm8_encode i =
      case Encode i of ARM8 w => [(7 >< 0) w; (15 >< 8) w; (23 >< 16) w; (31 >< 24) w] | BadCode v3 => [0w; 0w; 0w; 0w] -/
def arm8_encode (i : instruction) : List (word (Fin 8)) :=
  match Encode i with
  | .ARM8 w => [word_extract 7 0 w, word_extract 15 8 w, word_extract 23 16 w, word_extract 31 24 w]
  | .BadCode _ => [n2w 0, n2w 0, n2w 0, n2w 0]

/- HOL4: bop_enc And = LogicalOp_AND ∧ bop_enc Or = LogicalOp_ORR ∧ bop_enc Xor = LogicalOp_EOR -/
/-- HOL4 gives no value for the remaining arguments. -/
opaque bop_enc_unspecified : binop → LogicalOp
def bop_enc : binop → LogicalOp
  | asm.And => LogicalOp.LogicalOp_AND
  | asm.Or => LogicalOp.LogicalOp_ORR
  | Xor => LogicalOp.LogicalOp_EOR
  | x1 => bop_enc_unspecified x1

/- HOL4: cmp_cond Less = 11w ∧ cmp_cond Lower = 3w ∧ cmp_cond Equal = 0w ∧ cmp_cond Test = 0w ∧ cmp_cond NotLess = 10w ∧
  cmp_cond NotLower = 2w ∧ cmp_cond NotEqual = 1w ∧ cmp_cond NotTest = 1w -/
def cmp_cond : cmp → word (Fin 4)
  | asm.Less => n2w 11
  | Lower => n2w 3
  | asm.Equal => n2w 0
  | Test => n2w 0
  | NotLess => n2w 10
  | NotLower => n2w 2
  | NotEqual => n2w 1
  | NotTest => n2w 1

/- HOL4: arm8_shv Lsl = ShiftType_LSL ∧ arm8_shv Lsr = ShiftType_LSR ∧ arm8_shv Asr = ShiftType_ASR ∧
  arm8_shv Ror = ShiftType_ROR -/
def arm8_shv : shift → ShiftType
  | Lsl => ShiftType.ShiftType_LSL
  | Lsr => ShiftType.ShiftType_LSR
  | Asr => ShiftType.ShiftType_ASR
  | Ror => ShiftType.ShiftType_ROR

/- HOL4: ∀i. arm8_enc_mov_imm i =
      if i && 0xFFFFFFFFFFFF0000w = 0w then SOME ((15 >< 0) i,0w)
      else if i && 0xFFFFFFFF0000FFFFw = 0w then SOME ((31 >< 16) i,1w)
      else if i && 0xFFFF0000FFFFFFFFw = 0w then SOME ((47 >< 32) i,2w)
      else if i && 0xFFFFFFFFFFFFw = 0w then SOME ((63 >< 48) i,3w)
      else NONE -/
def arm8_enc_mov_imm (i : word (Fin 64)) : Option (word (Fin 16) × word (Fin 2)) :=
  if word_and i (n2w 18446744073709486080) = n2w 0 then some (word_extract 15 0 i, n2w 0)
  else
    if word_and i (n2w 18446744069414649855) = n2w 0 then some (word_extract 31 16 i, n2w 1)
    else
      if word_and i (n2w 18446462603027808255) = n2w 0 then some (word_extract 47 32 i, n2w 2)
      else if word_and i (n2w 281474976710655) = n2w 0 then some (word_extract 63 48 i, n2w 3) else none

/- HOL4: ∀dst.
    arm8_fix_nan_ast dst =
    [FloatingPoint (FCompare (dst,dst)); Branch (BranchConditional (12w,7w));
     Data (MoveWide@64 (1w,MoveWideOp_N,0w,0w,26w)); FloatingPoint (FMovFromGeneral@64 (1w,26w,dst))] -/
def arm8_fix_nan_ast (dst : word (Fin 5)) : List instruction :=
  [instruction.FloatingPoint (FloatingPoint.FCompare (dst, dst)),
    instruction.Branch (Branch.BranchConditional (n2w 12, n2w 7)),
    instruction.Data (Data.«MoveWide@64» (n2w 1, MoveWideOp.MoveWideOp_N, n2w 0, n2w 0, n2w 26)),
    instruction.FloatingPoint (FloatingPoint.«FMovFromGeneral@64» (n2w 1, n2w 26, dst))]

/- HOL4: ∀ls r1 r2 a.
    arm8_load_store_ast ls r1 r2 a =
    (let
       unsigned = ¬word_msb a
     in
       if a ≠ sw2sw ((8 >< 0) a) ∧ (unsigned ⇒ a ≠ w2w ((11 >< 0) (a ⋙ 3)) ≪ 3) then
         (let
            (b,c) = if unsigned then (a − 255w,255w) else (-a − 256w,-256w)
          in
            [Data (AddSubImmediate@64 (1w,¬unsigned,F,b,n2w r2,26w));
             LoadStore (LoadStoreImmediate@64 (3w,F,ls,AccType_NORMAL,F,F,F,F,F,unsigned,c,26w,n2w r1))])
       else [LoadStore (LoadStoreImmediate@64 (3w,F,ls,AccType_NORMAL,F,F,F,F,F,unsigned,a,n2w r2,n2w r1))]) -/
def arm8_load_store_ast (ls : MemOp) (r1 : Nat) (r2 : Nat) (a : word (Fin 64)) : List instruction :=
  let unsigned := ¬word_msb a;
  if
      ¬a = sw2sw (word_extract 8 0 a : word (Fin 9)) ∧
        (unsigned → ¬a = word_lsl (w2w (word_extract 11 0 (word_lsr a 3) : word (Fin 12))) 3) then
    let (b, c) :=
      (if unsigned then (word_sub a (n2w 255), n2w 255) else (word_sub (word_2comp a) (n2w 256), word_2comp (n2w 256)) :
        word (Fin 64) × word (Fin 64));
    [instruction.Data (Data.«AddSubImmediate@64» (n2w 1, ¬unsigned, False, b, n2w r2, n2w 26)),
      instruction.LoadStore
        (LoadStore.«LoadStoreImmediate@64»
          (n2w 3, False, ls, AccType.AccType_NORMAL, False, False, False, False, False, unsigned, c, n2w 26, n2w r1))]
  else
    [instruction.LoadStore
        (LoadStore.«LoadStoreImmediate@64»
          (n2w 3, False, ls, AccType.AccType_NORMAL, False, False, False, False, False, unsigned, a, n2w r2, n2w r1))]

/- HOL4: ∀ls r1 r2 a.
    arm8_load_store_ast32 ls r1 r2 a =
    (let
       unsigned = ¬word_msb a
     in
       if a ≠ sw2sw ((8 >< 0) a) ∧ (unsigned ⇒ a ≠ w2w ((11 >< 0) (a ⋙ 2)) ≪ 2) then
         (let
            (b,c) = if unsigned then (a − 255w,255w) else (-a − 256w,-256w)
          in
            [Data (AddSubImmediate@64 (1w,¬unsigned,F,b,n2w r2,26w));
             LoadStore (LoadStoreImmediate@32 (2w,T,ls,AccType_NORMAL,F,F,F,F,F,unsigned,c,26w,n2w r1))])
       else [LoadStore (LoadStoreImmediate@32 (2w,T,ls,AccType_NORMAL,F,F,F,F,F,unsigned,a,n2w r2,n2w r1))]) -/
def arm8_load_store_ast32 (ls : MemOp) (r1 : Nat) (r2 : Nat) (a : word (Fin 64)) : List instruction :=
  let unsigned := ¬word_msb a;
  if
      ¬a = sw2sw (word_extract 8 0 a : word (Fin 9)) ∧
        (unsigned → ¬a = word_lsl (w2w (word_extract 11 0 (word_lsr a 2) : word (Fin 12))) 2) then
    let (b, c) :=
      (if unsigned then (word_sub a (n2w 255), n2w 255) else (word_sub (word_2comp a) (n2w 256), word_2comp (n2w 256)) :
        word (Fin 64) × word (Fin 64));
    [instruction.Data (Data.«AddSubImmediate@64» (n2w 1, ¬unsigned, False, b, n2w r2, n2w 26)),
      instruction.LoadStore
        (LoadStore.«LoadStoreImmediate@32»
          (n2w 2, True, ls, AccType.AccType_NORMAL, False, False, False, False, False, unsigned, c, n2w 26, n2w r1))]
  else
    [instruction.LoadStore
        (LoadStore.«LoadStoreImmediate@32»
          (n2w 2, True, ls, AccType.AccType_NORMAL, False, False, False, False, False, unsigned, a, n2w r2, n2w r1))]

/- HOL4: ∀ls r1 r2 a.
    arm8_load_store_ast16 ls r1 r2 a =
    (let
       unsigned = ¬word_msb a
     in
       if a ≠ sw2sw ((8 >< 0) a) ∧ (unsigned ⇒ a ≠ w2w ((11 >< 0) (a ⋙ 1)) ≪ 1) then
         (let
            (b,c) = if unsigned then (a − 255w,255w) else (-a − 256w,-256w)
          in
            [Data (AddSubImmediate@64 (1w,¬unsigned,F,b,n2w r2,26w));
             LoadStore (LoadStoreImmediate@16 (1w,T,ls,AccType_NORMAL,F,F,F,F,F,unsigned,c,26w,n2w r1))])
       else [LoadStore (LoadStoreImmediate@16 (1w,T,ls,AccType_NORMAL,F,F,F,F,F,unsigned,a,n2w r2,n2w r1))]) -/
def arm8_load_store_ast16 (ls : MemOp) (r1 : Nat) (r2 : Nat) (a : word (Fin 64)) : List instruction :=
  let unsigned := ¬word_msb a;
  if
      ¬a = sw2sw (word_extract 8 0 a : word (Fin 9)) ∧
        (unsigned → ¬a = word_lsl (w2w (word_extract 11 0 (word_lsr a 1) : word (Fin 12))) 1) then
    let (b, c) :=
      (if unsigned then (word_sub a (n2w 255), n2w 255) else (word_sub (word_2comp a) (n2w 256), word_2comp (n2w 256)) :
        word (Fin 64) × word (Fin 64));
    [instruction.Data (Data.«AddSubImmediate@64» (n2w 1, ¬unsigned, False, b, n2w r2, n2w 26)),
      instruction.LoadStore
        (LoadStore.«LoadStoreImmediate@16»
          (n2w 1, True, ls, AccType.AccType_NORMAL, False, False, False, False, False, unsigned, c, n2w 26, n2w r1))]
  else
    [instruction.LoadStore
        (LoadStore.«LoadStoreImmediate@16»
          (n2w 1, True, ls, AccType.AccType_NORMAL, False, False, False, False, False, unsigned, a, n2w r2, n2w r1))]

/- HOL4: arm8_ast (Inst Skip) = [NoOperation] ∧
  arm8_ast (Inst (Const r i)) =
  (let
     i = i2w i
   in
     case arm8_enc_mov_imm i of
       NONE =>
         (case arm8_enc_mov_imm (¬i) of
            NONE =>
              if IS_SOME (EncodeBitMask i) then [Data (LogicalImmediate@64 (1w,LogicalOp_ORR,F,i,31w,n2w r))]
              else
                [Data (MoveWide@64 (1w,MoveWideOp_K,0w,(15 >< 0) i,n2w r));
                 Data (MoveWide@64 (1w,MoveWideOp_K,1w,(31 >< 16) i,n2w r));
                 Data (MoveWide@64 (1w,MoveWideOp_K,2w,(47 >< 32) i,n2w r));
                 Data (MoveWide@64 (1w,MoveWideOp_K,3w,(63 >< 48) i,n2w r))]
          | SOME (imm16,hw) => [Data (MoveWide@64 (1w,MoveWideOp_N,hw,imm16,n2w r))])
     | SOME (imm16,hw) => [Data (MoveWide@64 (1w,MoveWideOp_Z,hw,imm16,n2w r))]) ∧
  arm8_ast (Inst (Arith (Binop bop r1 r2 (Reg r3)))) =
  [Data
     (case bop of
        Add => AddSubShiftedRegister@64 (1w,F,F,ShiftType_LSL,n2w r3,0w,n2w r2,n2w r1)
      | Sub => AddSubShiftedRegister@64 (1w,T,F,ShiftType_LSL,n2w r3,0w,n2w r2,n2w r1)
      | And => LogicalShiftedRegister@64 (1w,bop_enc And,F,F,ShiftType_LSL,0,n2w r3,n2w r2,n2w r1)
      | Or => LogicalShiftedRegister@64 (1w,bop_enc Or,F,F,ShiftType_LSL,0,n2w r3,n2w r2,n2w r1)
      | Xor => LogicalShiftedRegister@64 (1w,bop_enc Xor,F,F,ShiftType_LSL,0,n2w r3,n2w r2,n2w r1))] ∧
  arm8_ast (Inst (Arith (Binop bop r1 r2 (Imm i)))) =
  [Data
     (case bop of
        Add => AddSubImmediate@64 (1w,F,F,i2w i,n2w r2,n2w r1)
      | Sub => AddSubImmediate@64 (1w,T,F,i2w i,n2w r2,n2w r1)
      | And => LogicalImmediate@64 (1w,bop_enc And,F,i2w i,n2w r2,n2w r1)
      | Or => LogicalImmediate@64 (1w,bop_enc Or,F,i2w i,n2w r2,n2w r1)
      | Xor =>
        if i = -1 then LogicalShiftedRegister@64 (1w,LogicalOp_ORR,T,F,ShiftType_LSL,0,n2w r2,31w,n2w r1)
        else LogicalImmediate@64 (1w,LogicalOp_EOR,F,i2w i,n2w r2,n2w r1))] ∧
  arm8_ast (Inst (Arith (Shift sh r1 r2 (Imm i)))) =
  (let
     n = Num i
   in
     case sh of
       Lsl =>
         (let
            i = n2w n;
            r = -i and s = 63w − i
          in
            case DecodeBitMasks (1w,s,r,F) of
              NONE => arm8_encode_fail
            | SOME (wmask,tmask) => [Data (BitfieldMove@64 (1w,T,F,wmask,tmask,w2n r,w2n s,n2w r2,n2w r1))])
     | Lsr =>
       (case DecodeBitMasks (1w,63w,n2w n,F) of
          NONE => arm8_encode_fail
        | SOME (wmask,tmask) => [Data (BitfieldMove@64 (1w,T,Lsr = Asr,wmask,tmask,n,63,n2w r2,n2w r1))])
     | Asr =>
       (case DecodeBitMasks (1w,63w,n2w n,F) of
          NONE => arm8_encode_fail
        | SOME (wmask,tmask) => [Data (BitfieldMove@64 (1w,T,Asr = Asr,wmask,tmask,n,63,n2w r2,n2w r1))])
     | Ror => [Data (ExtractRegister@64 (1w,n2w n,n2w r2,n2w r2,n2w r1))]) ∧
  arm8_ast (Inst (Arith (Shift sh r1 r2 (Reg r)))) = [Data (Shift@64 (1w,arm8_shv sh,n2w r,n2w r2,n2w r1))] ∧
  arm8_ast (Inst (Arith (Div r1 r2 r3))) = [Data (Division@64 (1w,F,n2w r3,n2w r2,n2w r1))] ∧
  arm8_ast (Inst (Arith (LongMul r1 r2 r3 r4))) =
  [Data (MultiplyHigh (F,n2w r4,n2w r3,n2w r1)); Data (MultiplyAddSub@64 (1w,F,n2w r4,31w,n2w r3,n2w r2))] ∧
  arm8_ast (Inst (Arith (LongDiv v0 v1 v2 v3 v4))) = arm8_encode_fail ∧
  arm8_ast (Inst (Arith (IMul rd ra rb ro))) =
  [Data (MultiplyHigh (T,n2w rb,n2w ra,26w)); Data (MultiplyAddSub@64 (1w,F,n2w rb,31w,n2w ra,n2w rd));
   Data (AddSubShiftedRegister@64 (1w,T,T,ShiftType_ASR,n2w rd,63w,26w,31w));
   Data (ConditionalSelect@64 (1w,F,T,0w,31w,31w,n2w ro))] ∧
  arm8_ast (Inst (Arith (IDiv rq rr ra rb))) =
  (let
     q = if rq = ra ∨ rq = rb then 26w else n2w rq
   in
     [Data (Division@64 (1w,F,n2w rb,n2w ra,q)); Data (MultiplyAddSub@64 (1w,T,n2w rb,n2w ra,q,n2w rr))] ++
     if rq = ra ∨ rq = rb then [Data (LogicalShiftedRegister@64 (1w,LogicalOp_ORR,F,F,ShiftType_LSL,0,26w,31w,n2w rq))]
     else []) ∧
  arm8_ast (Inst (Arith (AddCarry r1 r2 r3 r4))) =
  [Data (AddSubImmediate@64 (1w,T,T,0w,n2w r4,31w));
   Data (ConditionalCompareImmediate@64 (1w,F,0w,0w,(F,F,T,F),n2w r2));
   Data (AddSubCarry@64 (1w,F,T,n2w r3,n2w r2,n2w r1)); Data (MoveWide@64 (1w,MoveWideOp_Z,0w,0w,n2w r4));
   Data (AddSubCarry@64 (1w,F,F,31w,n2w r4,n2w r4))] ∧
  arm8_ast (Inst (Arith (AddOverflow r1 r2 r3 r4))) =
  [Data (AddSubShiftedRegister@64 (1w,F,T,ShiftType_LSL,n2w r3,0w,n2w r2,n2w r1));
   Data (ConditionalSelect@64 (1w,F,T,7w,31w,31w,n2w r4))] ∧
  arm8_ast (Inst (Arith (SubOverflow r1 r2 r3 r4))) =
  [Data (AddSubShiftedRegister@64 (1w,T,T,ShiftType_LSL,n2w r3,0w,n2w r2,n2w r1));
   Data (ConditionalSelect@64 (1w,F,T,7w,31w,31w,n2w r4))] ∧
  arm8_ast (Inst (Mem Load r1 (Addr r2 a))) = arm8_load_store_ast MemOp_LOAD r1 r2 (i2w a) ∧
  arm8_ast (Inst (Mem Load32 r1 (Addr r2 a))) = arm8_load_store_ast32 MemOp_LOAD r1 r2 (i2w a) ∧
  arm8_ast (Inst (Mem Load16 r1 (Addr r2 a))) = arm8_load_store_ast16 MemOp_LOAD r1 r2 (i2w a) ∧
  arm8_ast (Inst (Mem Load8 r1 (Addr r2 a))) =
  [LoadStore (LoadStoreImmediate@8 (0w,F,MemOp_LOAD,AccType_NORMAL,F,F,F,F,F,¬word_msb (i2w a),i2w a,n2w r2,n2w r1))] ∧
  arm8_ast (Inst (Mem Store r1 (Addr r2 a))) = arm8_load_store_ast MemOp_STORE r1 r2 (i2w a) ∧
  arm8_ast (Inst (Mem Store32 r1 (Addr r2 a))) = arm8_load_store_ast32 MemOp_STORE r1 r2 (i2w a) ∧
  arm8_ast (Inst (Mem Store16 r1 (Addr r2 a))) = arm8_load_store_ast16 MemOp_STORE r1 r2 (i2w a) ∧
  arm8_ast (Inst (Mem Store8 r1 (Addr r2 a))) =
  [LoadStore (LoadStoreImmediate@8 (0w,F,MemOp_STORE,AccType_NORMAL,F,F,F,F,F,¬word_msb (i2w a),i2w a,n2w r2,n2w r1))] ∧
  arm8_ast (Inst (FP (FPAbs d n))) = [FloatingPoint (FAbs (n2w n,n2w d))] ∧
  arm8_ast (Inst (FP (FPNeg d n))) = [FloatingPoint (FNeg (n2w n,n2w d))] ∧
  arm8_ast (Inst (FP (FPSqrt d n))) = FloatingPoint (FSqrt (n2w n,n2w d))::arm8_fix_nan_ast (n2w d) ∧
  arm8_ast (Inst (FP (FPMov d n))) = [FloatingPoint (FMov (n2w n,n2w d))] ∧
  arm8_ast (Inst (FP (FPAdd d n m))) = FloatingPoint (FAdd (n2w m,n2w n,n2w d))::arm8_fix_nan_ast (n2w d) ∧
  arm8_ast (Inst (FP (FPSub d n m))) = FloatingPoint (FSub (n2w m,n2w n,n2w d))::arm8_fix_nan_ast (n2w d) ∧
  arm8_ast (Inst (FP (FPMul d n m))) = FloatingPoint (FMul (n2w m,n2w n,n2w d))::arm8_fix_nan_ast (n2w d) ∧
  arm8_ast (Inst (FP (FPDiv d n m))) = FloatingPoint (FDiv (n2w m,n2w n,n2w d))::arm8_fix_nan_ast (n2w d) ∧
  arm8_ast (Inst (FP (FPFma d n m))) = FloatingPoint (FMAdd (n2w m,n2w d,n2w n,n2w d))::arm8_fix_nan_ast (n2w d) ∧
  arm8_ast (Inst (FP (FPLess r n m))) =
  [FloatingPoint (FCompare (n2w n,n2w m)); Data (ConditionalSelect@64 (1w,F,T,5w,31w,31w,n2w r))] ∧
  arm8_ast (Inst (FP (FPLessEqual r n m))) =
  [FloatingPoint (FCompare (n2w n,n2w m)); Data (ConditionalSelect@64 (1w,F,T,8w,31w,31w,n2w r))] ∧
  arm8_ast (Inst (FP (FPEqual r n m))) =
  [FloatingPoint (FCompare (n2w n,n2w m)); Data (ConditionalSelect@64 (1w,F,T,1w,31w,31w,n2w r))] ∧
  arm8_ast (Inst (FP (FPMovToReg r unused d))) = [FloatingPoint (FMovToGeneral@64 (1w,n2w d,n2w r))] ∧
  arm8_ast (Inst (FP (FPMovFromReg d r unused))) = [FloatingPoint (FMovFromGeneral@64 (1w,n2w r,n2w d))] ∧
  arm8_ast (Inst (FP (FPToInt d n))) =
  [FloatingPoint (FToInt32 (n2w n,26w)); FloatingPoint (FMovFromGeneral@32 (0w,26w,n2w d))] ∧
  arm8_ast (Inst (FP (FPFromInt d n))) =
  [FloatingPoint (FMovToGeneral@32 (0w,n2w n,26w)); FloatingPoint (FFromInt32 (26w,n2w d))] ∧
  arm8_ast (Jump a) = [Branch (BranchImmediate (i2w a,BranchType_JMP))] ∧
  arm8_ast (JumpCmp cmp r1 (Reg r2) a) =
  (let
     a = i2w a
   in
     [Data
        (if is_test cmp then LogicalShiftedRegister@64 (1w,LogicalOp_AND,F,T,ShiftType_LSL,0,n2w r2,n2w r1,31w)
         else AddSubShiftedRegister@64 (1w,T,T,ShiftType_LSL,n2w r2,0w,n2w r1,31w));
      Branch (BranchConditional (a − 4w,cmp_cond cmp))]) ∧
  arm8_ast (JumpCmp cmp r (Imm i) a) =
  (let
     a = i2w a
   in
     [Data
        (if is_test cmp then LogicalImmediate@64 (1w,LogicalOp_AND,T,i2w i,n2w r,31w)
         else AddSubImmediate@64 (1w,T,T,i2w i,n2w r,31w)); Branch (BranchConditional (a − 4w,cmp_cond cmp))]) ∧
  arm8_ast (Call a) = [Branch (BranchImmediate (i2w a,BranchType_CALL))] ∧
  arm8_ast (JumpReg r) = [Branch (BranchRegister (n2w r,BranchType_JMP))] ∧
  arm8_ast (Loc r i) =
  (let
     i = i2w i
   in
     if sw2sw INT_MINw ≤ i ∧ i ≤ sw2sw INT_MAXw then [Address (F,i,n2w r)]
     else
       [Address (F,0w,n2w r); Data (MoveWide@64 (1w,MoveWideOp_K,0w,(15 >< 0) i,26w));
        Data (MoveWide@64 (1w,MoveWideOp_K,1w,(31 >< 16) i,26w));
        Data (MoveWide@64 (1w,MoveWideOp_K,2w,(47 >< 32) i,26w));
        Data (MoveWide@64 (1w,MoveWideOp_K,3w,(63 >< 48) i,26w));
        Data (AddSubShiftedRegister@64 (1w,F,F,ShiftType_LSL,26w,0w,n2w r,n2w r))]) -/
def arm8_ast : asm → List instruction
  | Inst Skip => [NoOperation]
  | Inst (Const r i) =>
    let i := (i2w i : word (Fin 64));
    match arm8_enc_mov_imm i with
    | none =>
      (match arm8_enc_mov_imm (word_1comp i) with
      | none =>
        if IS_SOME (EncodeBitMask i) then
          [instruction.Data (Data.«LogicalImmediate@64» (n2w 1, LogicalOp.LogicalOp_ORR, False, i, n2w 31, n2w r))]
        else
          [instruction.Data (Data.«MoveWide@64» (n2w 1, MoveWideOp.MoveWideOp_K, n2w 0, word_extract 15 0 i, n2w r)),
            instruction.Data (Data.«MoveWide@64» (n2w 1, MoveWideOp.MoveWideOp_K, n2w 1, word_extract 31 16 i, n2w r)),
            instruction.Data (Data.«MoveWide@64» (n2w 1, MoveWideOp.MoveWideOp_K, n2w 2, word_extract 47 32 i, n2w r)),
            instruction.Data (Data.«MoveWide@64» (n2w 1, MoveWideOp.MoveWideOp_K, n2w 3, word_extract 63 48 i, n2w r))]
      | some v =>
        match v with
        | (imm16, hw) => [instruction.Data (Data.«MoveWide@64» (n2w 1, MoveWideOp.MoveWideOp_N, hw, imm16, n2w r))])
    | some v1 =>
      match v1 with
      | (imm16, hw) => [instruction.Data (Data.«MoveWide@64» (n2w 1, MoveWideOp.MoveWideOp_Z, hw, imm16, n2w r))]
  | Inst (Arith (Binop bop r1 r2 (Reg r3))) =>
    [instruction.Data
        (match bop with
        | .Add =>
          Data.«AddSubShiftedRegister@64» (n2w 1, False, False, ShiftType.ShiftType_LSL, n2w r3, n2w 0, n2w r2, n2w r1)
        | .Sub =>
          Data.«AddSubShiftedRegister@64» (n2w 1, True, False, ShiftType.ShiftType_LSL, n2w r3, n2w 0, n2w r2, n2w r1)
        | .And =>
          Data.«LogicalShiftedRegister@64»
            (n2w 1, bop_enc asm.And, False, False, ShiftType.ShiftType_LSL, 0, n2w r3, n2w r2, n2w r1)
        | .Or =>
          Data.«LogicalShiftedRegister@64»
            (n2w 1, bop_enc asm.Or, False, False, ShiftType.ShiftType_LSL, 0, n2w r3, n2w r2, n2w r1)
        | .Xor =>
          Data.«LogicalShiftedRegister@64»
            (n2w 1, bop_enc Xor, False, False, ShiftType.ShiftType_LSL, 0, n2w r3, n2w r2, n2w r1))]
  | Inst (Arith (Binop bop r1 r2 (Imm i))) =>
    [instruction.Data
        (match bop with
        | .Add => Data.«AddSubImmediate@64» (n2w 1, False, False, i2w i, n2w r2, n2w r1)
        | .Sub => Data.«AddSubImmediate@64» (n2w 1, True, False, i2w i, n2w r2, n2w r1)
        | .And => Data.«LogicalImmediate@64» (n2w 1, bop_enc asm.And, False, i2w i, n2w r2, n2w r1)
        | .Or => Data.«LogicalImmediate@64» (n2w 1, bop_enc asm.Or, False, i2w i, n2w r2, n2w r1)
        | .Xor =>
          if i = -int_of_num 1 then
            Data.«LogicalShiftedRegister@64»
              (n2w 1, LogicalOp.LogicalOp_ORR, True, False, ShiftType.ShiftType_LSL, 0, n2w r2, n2w 31, n2w r1)
          else Data.«LogicalImmediate@64» (n2w 1, LogicalOp.LogicalOp_EOR, False, i2w i, n2w r2, n2w r1))]
  | Inst (Arith (Shift sh r1 r2 (Imm i))) =>
    let n := Num i;
    match sh with
    | .Lsl =>
      (let i := (n2w n : word (Fin 6));
      let r := word_2comp i;
      let s := word_sub (n2w 63) i;
      match (DecodeBitMasks (n2w 1, s, r, False) : Option (word (Fin 64) × word (Fin 64))) with
      | none => arm8_encode_fail
      | some v =>
        match v with
        | (wmask, tmask) =>
          [instruction.Data (Data.«BitfieldMove@64» (n2w 1, True, False, wmask, tmask, w2n r, w2n s, n2w r2, n2w r1))])
    | .Lsr =>
      (match (DecodeBitMasks (n2w 1, n2w 63, n2w n, False) : Option (word (Fin 64) × word (Fin 64))) with
      | none => arm8_encode_fail
      | some v =>
        match v with
        | (wmask, tmask) =>
          [instruction.Data (Data.«BitfieldMove@64» (n2w 1, True, Lsr = Asr, wmask, tmask, n, 63, n2w r2, n2w r1))])
    | .Asr =>
      (match (DecodeBitMasks (n2w 1, n2w 63, n2w n, False) : Option (word (Fin 64) × word (Fin 64))) with
      | none => arm8_encode_fail
      | some v =>
        match v with
        | (wmask, tmask) =>
          [instruction.Data (Data.«BitfieldMove@64» (n2w 1, True, Asr = Asr, wmask, tmask, n, 63, n2w r2, n2w r1))])
    | .Ror => [instruction.Data (Data.«ExtractRegister@64» (n2w 1, n2w n, n2w r2, n2w r2, n2w r1))]
  | Inst (Arith (Shift sh r1 r2 (Reg r))) =>
    [instruction.Data (Data.«Shift@64» (n2w 1, arm8_shv sh, n2w r, n2w r2, n2w r1))]
  | Inst (Arith (asm.Div r1 r2 r3)) =>
    [instruction.Data (Data.«Division@64» (n2w 1, False, n2w r3, n2w r2, n2w r1))]
  | Inst (Arith (LongMul r1 r2 r3 r4)) =>
    [instruction.Data (Data.MultiplyHigh (False, n2w r4, n2w r3, n2w r1)),
      instruction.Data (Data.«MultiplyAddSub@64» (n2w 1, False, n2w r4, n2w 31, n2w r3, n2w r2))]
  | Inst (Arith (LongDiv v0 v1 v2 v3 v4)) => arm8_encode_fail
  | Inst (Arith (IMul rd ra rb ro)) =>
    [instruction.Data (Data.MultiplyHigh (True, n2w rb, n2w ra, n2w 26)),
      instruction.Data (Data.«MultiplyAddSub@64» (n2w 1, False, n2w rb, n2w 31, n2w ra, n2w rd)),
      instruction.Data
        (Data.«AddSubShiftedRegister@64» (n2w 1, True, True, ShiftType.ShiftType_ASR, n2w rd, n2w 63, n2w 26, n2w 31)),
      instruction.Data (Data.«ConditionalSelect@64» (n2w 1, False, True, n2w 0, n2w 31, n2w 31, n2w ro))]
  | Inst (Arith (IDiv rq rr ra rb)) =>
    let q := (if rq = ra ∨ rq = rb then n2w 26 else n2w rq : word (Fin 5));
    APPEND
      [instruction.Data (Data.«Division@64» (n2w 1, False, n2w rb, n2w ra, q)),
        instruction.Data (Data.«MultiplyAddSub@64» (n2w 1, True, n2w rb, n2w ra, q, n2w rr))]
      (if rq = ra ∨ rq = rb then
        [instruction.Data
            (Data.«LogicalShiftedRegister@64»
              (n2w 1, LogicalOp.LogicalOp_ORR, False, False, ShiftType.ShiftType_LSL, 0, n2w 26, n2w 31, n2w rq))]
      else [])
  | Inst (Arith (AddCarry r1 r2 r3 r4)) =>
    [instruction.Data (Data.«AddSubImmediate@64» (n2w 1, True, True, n2w 0, n2w r4, n2w 31)),
      instruction.Data
        (Data.«ConditionalCompareImmediate@64» (n2w 1, False, n2w 0, n2w 0, (False, False, True, False), n2w r2)),
      instruction.Data (Data.«AddSubCarry@64» (n2w 1, False, True, n2w r3, n2w r2, n2w r1)),
      instruction.Data (Data.«MoveWide@64» (n2w 1, MoveWideOp.MoveWideOp_Z, n2w 0, n2w 0, n2w r4)),
      instruction.Data (Data.«AddSubCarry@64» (n2w 1, False, False, n2w 31, n2w r4, n2w r4))]
  | Inst (Arith (AddOverflow r1 r2 r3 r4)) =>
    [instruction.Data
        (Data.«AddSubShiftedRegister@64» (n2w 1, False, True, ShiftType.ShiftType_LSL, n2w r3, n2w 0, n2w r2, n2w r1)),
      instruction.Data (Data.«ConditionalSelect@64» (n2w 1, False, True, n2w 7, n2w 31, n2w 31, n2w r4))]
  | Inst (Arith (SubOverflow r1 r2 r3 r4)) =>
    [instruction.Data
        (Data.«AddSubShiftedRegister@64» (n2w 1, True, True, ShiftType.ShiftType_LSL, n2w r3, n2w 0, n2w r2, n2w r1)),
      instruction.Data (Data.«ConditionalSelect@64» (n2w 1, False, True, n2w 7, n2w 31, n2w 31, n2w r4))]
  | Inst (Mem Load r1 (Addr r2 a)) => arm8_load_store_ast MemOp.MemOp_LOAD r1 r2 (i2w a)
  | Inst (Mem Load32 r1 (Addr r2 a)) => arm8_load_store_ast32 MemOp.MemOp_LOAD r1 r2 (i2w a)
  | Inst (Mem Load16 r1 (Addr r2 a)) => arm8_load_store_ast16 MemOp.MemOp_LOAD r1 r2 (i2w a)
  | Inst (Mem Load8 r1 (Addr r2 a)) =>
    [instruction.LoadStore
        (LoadStore.«LoadStoreImmediate@8»
          (n2w 0, False, MemOp.MemOp_LOAD, AccType.AccType_NORMAL, False, False, False, False, False,
            ¬word_msb (i2w a : word (Fin 64)), i2w a, n2w r2, n2w r1))]
  | Inst (Mem Store r1 (Addr r2 a)) => arm8_load_store_ast MemOp.MemOp_STORE r1 r2 (i2w a)
  | Inst (Mem Store32 r1 (Addr r2 a)) => arm8_load_store_ast32 MemOp.MemOp_STORE r1 r2 (i2w a)
  | Inst (Mem Store16 r1 (Addr r2 a)) => arm8_load_store_ast16 MemOp.MemOp_STORE r1 r2 (i2w a)
  | Inst (Mem Store8 r1 (Addr r2 a)) =>
    [instruction.LoadStore
        (LoadStore.«LoadStoreImmediate@8»
          (n2w 0, False, MemOp.MemOp_STORE, AccType.AccType_NORMAL, False, False, False, False, False,
            ¬word_msb (i2w a : word (Fin 64)), i2w a, n2w r2, n2w r1))]
  | Inst (FP (FPAbs d n)) => [instruction.FloatingPoint (FloatingPoint.FAbs (n2w n, n2w d))]
  | Inst (FP (FPNeg d n)) => [instruction.FloatingPoint (FloatingPoint.FNeg (n2w n, n2w d))]
  | Inst (FP (FPSqrt d n)) =>
    instruction.FloatingPoint (FloatingPoint.FSqrt (n2w n, n2w d)) :: arm8_fix_nan_ast (n2w d)
  | Inst (FP (FPMov d n)) => [instruction.FloatingPoint (FloatingPoint.FMov (n2w n, n2w d))]
  | Inst (FP (FPAdd d n m)) =>
    instruction.FloatingPoint (FloatingPoint.FAdd (n2w m, n2w n, n2w d)) :: arm8_fix_nan_ast (n2w d)
  | Inst (FP (FPSub d n m)) =>
    instruction.FloatingPoint (FloatingPoint.FSub (n2w m, n2w n, n2w d)) :: arm8_fix_nan_ast (n2w d)
  | Inst (FP (FPMul d n m)) =>
    instruction.FloatingPoint (FloatingPoint.FMul (n2w m, n2w n, n2w d)) :: arm8_fix_nan_ast (n2w d)
  | Inst (FP (FPDiv d n m)) =>
    instruction.FloatingPoint (FloatingPoint.FDiv (n2w m, n2w n, n2w d)) :: arm8_fix_nan_ast (n2w d)
  | Inst (FP (FPFma d n m)) =>
    instruction.FloatingPoint (FloatingPoint.FMAdd (n2w m, n2w d, n2w n, n2w d)) :: arm8_fix_nan_ast (n2w d)
  | Inst (FP (FPLess r n m)) =>
    [instruction.FloatingPoint (FloatingPoint.FCompare (n2w n, n2w m)),
      instruction.Data (Data.«ConditionalSelect@64» (n2w 1, False, True, n2w 5, n2w 31, n2w 31, n2w r))]
  | Inst (FP (FPLessEqual r n m)) =>
    [instruction.FloatingPoint (FloatingPoint.FCompare (n2w n, n2w m)),
      instruction.Data (Data.«ConditionalSelect@64» (n2w 1, False, True, n2w 8, n2w 31, n2w 31, n2w r))]
  | Inst (FP (FPEqual r n m)) =>
    [instruction.FloatingPoint (FloatingPoint.FCompare (n2w n, n2w m)),
      instruction.Data (Data.«ConditionalSelect@64» (n2w 1, False, True, n2w 1, n2w 31, n2w 31, n2w r))]
  | Inst (FP (FPMovToReg r unused d)) =>
    [instruction.FloatingPoint (FloatingPoint.«FMovToGeneral@64» (n2w 1, n2w d, n2w r))]
  | Inst (FP (FPMovFromReg d r unused)) =>
    [instruction.FloatingPoint (FloatingPoint.«FMovFromGeneral@64» (n2w 1, n2w r, n2w d))]
  | Inst (FP (FPToInt d n)) =>
    [instruction.FloatingPoint (FloatingPoint.FToInt32 (n2w n, n2w 26)),
      instruction.FloatingPoint (FloatingPoint.«FMovFromGeneral@32» (n2w 0, n2w 26, n2w d))]
  | Inst (FP (FPFromInt d n)) =>
    [instruction.FloatingPoint (FloatingPoint.«FMovToGeneral@32» (n2w 0, n2w n, n2w 26)),
      instruction.FloatingPoint (FloatingPoint.FFromInt32 (n2w 26, n2w d))]
  | Jump a => [instruction.Branch (Branch.BranchImmediate (i2w a, BranchType.BranchType_JMP))]
  | JumpCmp cmp r1 (Reg r2) a =>
    let a := (i2w a : word (Fin 64));
    [instruction.Data
        (if is_test cmp then
          Data.«LogicalShiftedRegister@64»
            (n2w 1, LogicalOp.LogicalOp_AND, False, True, ShiftType.ShiftType_LSL, 0, n2w r2, n2w r1, n2w 31)
        else Data.«AddSubShiftedRegister@64» (n2w 1, True, True, ShiftType.ShiftType_LSL, n2w r2, n2w 0, n2w r1, n2w 31)),
      instruction.Branch (Branch.BranchConditional (word_sub a (n2w 4), cmp_cond cmp))]
  | JumpCmp cmp r (Imm i) a =>
    let a := (i2w a : word (Fin 64));
    [instruction.Data
        (if is_test cmp then Data.«LogicalImmediate@64» (n2w 1, LogicalOp.LogicalOp_AND, True, i2w i, n2w r, n2w 31)
        else Data.«AddSubImmediate@64» (n2w 1, True, True, i2w i, n2w r, n2w 31)),
      instruction.Branch (Branch.BranchConditional (word_sub a (n2w 4), cmp_cond cmp))]
  | Call a => [instruction.Branch (Branch.BranchImmediate (i2w a, BranchType.BranchType_CALL))]
  | JumpReg r => [instruction.Branch (Branch.BranchRegister (n2w r, BranchType.BranchType_JMP))]
  | Loc r i =>
    let i := (i2w i : word (Fin 64));
    if word_le (sw2sw (word_L : word (Fin 20))) i ∧ word_le i (sw2sw (word_H : word (Fin 20))) then
      [instruction.Address (False, i, n2w r)]
    else
      [instruction.Address (False, n2w 0, n2w r),
        instruction.Data (Data.«MoveWide@64» (n2w 1, MoveWideOp.MoveWideOp_K, n2w 0, word_extract 15 0 i, n2w 26)),
        instruction.Data (Data.«MoveWide@64» (n2w 1, MoveWideOp.MoveWideOp_K, n2w 1, word_extract 31 16 i, n2w 26)),
        instruction.Data (Data.«MoveWide@64» (n2w 1, MoveWideOp.MoveWideOp_K, n2w 2, word_extract 47 32 i, n2w 26)),
        instruction.Data (Data.«MoveWide@64» (n2w 1, MoveWideOp.MoveWideOp_K, n2w 3, word_extract 63 48 i, n2w 26)),
        instruction.Data
          (Data.«AddSubShiftedRegister@64» (n2w 1, False, False, ShiftType.ShiftType_LSL, n2w 26, n2w 0, n2w r, n2w r))]

/- HOL4: arm8_enc = flip LIST_BIND arm8_encode ∘ arm8_ast -/
def arm8_enc : asm → List (word (Fin 8)) := C LIST_BIND arm8_encode ∘ arm8_ast

/- HOL4: ∀c i.
    valid_immediate c i ⇔
    if c ∈ {INL Add; INL Sub; INR Less; INR Lower; INR Equal; INR NotLess; INR NotLower; INR NotEqual} then
      ¬4095w && i = 0w ∨ ¬0xFFF000w && i = 0w
    else IS_SOME (EncodeBitMask i) -/
def valid_immediate (c : binop ⊕ cmp) (i : word (Fin 64)) : Prop :=
  if
      IN c
        (INSERT (Sum.inl asm.Add)
          (INSERT (Sum.inl asm.Sub)
            (INSERT (Sum.inr asm.Less)
              (INSERT (Sum.inr Lower)
                (INSERT (Sum.inr asm.Equal)
                  (INSERT (Sum.inr NotLess) (INSERT (Sum.inr NotLower) (INSERT (Sum.inr NotEqual) EMPTY)))))))) then
    word_and (word_1comp (n2w 4095)) i = n2w 0 ∨ word_and (word_1comp (n2w 16773120)) i = n2w 0
  else IS_SOME (EncodeBitMask i)

/- HOL4: ∀c i. arm8_valid_imm c i ⇔ valid_immediate c (i2w i) -/
def arm8_valid_imm (c : binop ⊕ cmp) (i : Int) : Prop := valid_immediate c (i2w i)

/- HOL4: arm8_config =
  <|ISA := ARMv8; encode := arm8_enc; reg_count := 32; fp_reg_count := 32; avoid_regs := [18; 26; 31];
    link_reg := SOME 30; two_reg_arith := F; big_endian := F; code_alignment := 2; valid_imm := arm8_valid_imm;
    addr_offset := (-4351,4350); hw_offset := (-4351,4350); byte_offset := (-256,4095);
    jump_offset := (-134217728,134217727); cjump_offset := (-1048572,1048579); loc_offset := (-2147483648,2147483647)|> -/
def arm8_config : asm_config :=
  {
    loc_offset := (-int_of_num 2147483648, int_of_num 2147483647),
    cjump_offset := (-int_of_num 1048572, int_of_num 1048579),
    jump_offset := (-int_of_num 134217728, int_of_num 134217727), byte_offset := (-int_of_num 256, int_of_num 4095),
    hw_offset := (-int_of_num 4351, int_of_num 4350), addr_offset := (-int_of_num 4351, int_of_num 4350),
    valid_imm := arm8_valid_imm, code_alignment := 2, big_endian := False, two_reg_arith := False, link_reg := some 30,
    avoid_regs := [18, 26, 31], fp_reg_count := 32, reg_count := 32, encode := arm8_enc, ISA := ARMv8 : asm_config }

/- HOL4: ∀d s. arm8_proj d s = (s.PSTATE,s.SCTLR_EL1,s.TCR_EL1,s.exception,s.REG,s.FP_REG,s.FPCR,fun2set (s.MEM,d),s.PC) -/
def arm8_proj (d : word (Fin 64) → Prop) (s : arm8_state) : ProcState ×
  SCTLRType ×
    TCR_EL1 ×
      exception ×
        (word (Fin 5) → word (Fin 64)) ×
          (word (Fin 5) → word (Fin 64)) × word (Fin 32) × (word (Fin 64) × word (Fin 8) → Prop) × word (Fin 64) :=
  (arm8_state.PSTATE s, arm8_state.SCTLR_EL1 s, arm8_state.TCR_EL1 s, arm8_state.exception s, arm8_state.REG s,
    arm8_state.FP_REG s, arm8_state.FPCR s, fun2set (arm8_state.MEM s, d), arm8_state.PC s)

/- HOL4: arm8_target =
  <|next := arm8_next; config := arm8_config; get_pc := arm8_state_PC; get_reg := (λs. s.REG ∘ n2w);
    get_fp_reg := (λs. s.FP_REG ∘ n2w); get_byte := arm8_state_MEM; state_ok := arm8_ok; proj := arm8_proj|> -/
def arm8_target : target (Fin 64) arm8_state
  (ProcState ×
    SCTLRType ×
      TCR_EL1 ×
        exception ×
          (word (Fin 5) → word (Fin 64)) ×
            (word (Fin 5) → word (Fin 64)) × word (Fin 32) × (word (Fin 64) × word (Fin 8) → Prop) × word (Fin 64)) :=
  target.next_fupd (K arm8_next)
    (target.config_fupd (K arm8_config)
      (target.get_pc_fupd (K arm8_state.PC)
        (target.get_reg_fupd (K fun s => arm8_state.REG s ∘ n2w)
          (target.get_fp_reg_fupd (K fun s => arm8_state.FP_REG s ∘ n2w)
            (target.get_byte_fupd (K arm8_state.MEM)
              (target.state_ok_fupd (K arm8_ok)
                (target.proj_fupd
                  (K arm8_proj :
                    ((word (Fin 64) → Prop) →
                        arm8_state →
                          ProcState ×
                            SCTLRType ×
                              TCR_EL1 ×
                                exception ×
                                  (word (Fin 5) → word (Fin 64)) ×
                                    (word (Fin 5) → word (Fin 64)) ×
                                      word (Fin 32) × (word (Fin 64) × word (Fin 8) → Prop) × word (Fin 64)) →
                      (word (Fin 64) → Prop) →
                        arm8_state →
                          ProcState ×
                            SCTLRType ×
                              TCR_EL1 ×
                                exception ×
                                  (word (Fin 5) → word (Fin 64)) ×
                                    (word (Fin 5) → word (Fin 64)) ×
                                      word (Fin 32) × (word (Fin 64) × word (Fin 8) → Prop) × word (Fin 64))
                  ARB)))))))

/- HOL4: ∀n. log2 n = if n < 2 then 0 else log2 (n DIV 2) + 1 -/
def log2 (n : Nat) : Nat := if n < 2 then 0 else log2 (n / 2) + 1

end arm8_target

namespace arm8_target
open HOL
open arm8 (HighestSetBit Ones)
open asm (ARMv8 AddCarry AddOverflow Addr Arith Binop Call Const FP FPAbs FPAdd FPDiv FPEqual FPFma FPFromInt FPLess FPLessEqual FPMov FPMovFromReg FPMovToReg FPMul FPNeg FPSqrt FPSub FPToInt IDiv IMul Imm Inst Jump JumpCmp JumpReg Load Load16 Load32 Load8 Loc LongDiv LongMul Mem Reg Shift Skip Store Store16 Store32 Store8 SubOverflow Xor addr arch_width arch_width_bits arch_wordsize architecture arith asm asm_config asm_ok binop cmp fp inst memop reg_imm)
open ast (Lsl shift)

/- HOL4: arm8_config.ISA = ARMv8 ∧ arm8_config.encode = arm8_enc ∧ (arm8_config.big_endian ⇔ F) ∧
  arm8_config.code_alignment = 2 ∧ arm8_config.link_reg = SOME 30 ∧ arm8_config.avoid_regs = [18; 26; 31] ∧
  arm8_config.reg_count = 32 ∧ arm8_config.fp_reg_count = 32 ∧ (arm8_config.two_reg_arith ⇔ F) ∧
  arm8_config.valid_imm = arm8_valid_imm ∧ arm8_config.addr_offset = (-4351,4350) ∧
  arm8_config.hw_offset = (-4351,4350) ∧ arm8_config.byte_offset = (-256,4095) ∧
  arm8_config.jump_offset = (-134217728,134217727) ∧ arm8_config.cjump_offset = (-1048572,1048579) ∧
  arm8_config.loc_offset = (-2147483648,2147483647) -/
theorem arm8_config_thm :
    asm_config.ISA arm8_config = ARMv8 ∧
      asm_config.encode arm8_config = arm8_enc ∧
        asm_config.big_endian arm8_config = False ∧
          asm_config.code_alignment arm8_config = 2 ∧
            asm_config.link_reg arm8_config = some 30 ∧
              asm_config.avoid_regs arm8_config = [18, 26, 31] ∧
                asm_config.reg_count arm8_config = 32 ∧
                  asm_config.fp_reg_count arm8_config = 32 ∧
                    asm_config.two_reg_arith arm8_config = False ∧
                      asm_config.valid_imm arm8_config = arm8_valid_imm ∧
                        asm_config.addr_offset arm8_config = (-int_of_num 4351, int_of_num 4350) ∧
                          asm_config.hw_offset arm8_config = (-int_of_num 4351, int_of_num 4350) ∧
                            asm_config.byte_offset arm8_config = (-int_of_num 256, int_of_num 4095) ∧
                              asm_config.jump_offset arm8_config = (-int_of_num 134217728, int_of_num 134217727) ∧
                                asm_config.cjump_offset arm8_config = (-int_of_num 1048572, int_of_num 1048579) ∧
                                  asm_config.loc_offset arm8_config = (-int_of_num 2147483648, int_of_num 2147483647) := by
  simp [arm8_config]

/- HOL4: (asm_ok (Inst Skip) arm8_config ⇔ T) ∧ (asm_ok (Inst (Const r w)) arm8_config ⇔ r < 32 ∧ r ≠ 18 ∧ r ≠ 26 ∧ r ≠ 31) ∧
  (asm_ok (Inst (Arith (Binop b r1 r2 (Reg r3)))) arm8_config ⇔
   (r1 < 32 ∧ r1 ≠ 18 ∧ r1 ≠ 26 ∧ r1 ≠ 31) ∧ (r2 < 32 ∧ r2 ≠ 18 ∧ r2 ≠ 26 ∧ r2 ≠ 31) ∧ r3 < 32 ∧ r3 ≠ 18 ∧ r3 ≠ 26 ∧
   r3 ≠ 31) ∧
  (asm_ok (Inst (Arith (Binop b r1 r2 (Imm w)))) arm8_config ⇔
   (r1 < 32 ∧ r1 ≠ 18 ∧ r1 ≠ 26 ∧ r1 ≠ 31) ∧ (r2 < 32 ∧ r2 ≠ 18 ∧ r2 ≠ 26 ∧ r2 ≠ 31) ∧
   (b = Xor ∧ w = -1 ∨ arm8_valid_imm (INL b) w)) ∧
  (asm_ok (Inst (Arith (Shift s r1 r2 n))) arm8_config ⇔
   (r1 < 32 ∧ r1 ≠ 18 ∧ r1 ≠ 26 ∧ r1 ≠ 31) ∧ (r2 < 32 ∧ r2 ≠ 18 ∧ r2 ≠ 26 ∧ r2 ≠ 31) ∧
   case n of
     Reg r => r < 32 ∧ r ≠ 18 ∧ r ≠ 26 ∧ r ≠ 31
   | Imm i => (i = 0 ⇒ s = Lsl) ∧ 0 ≤ i ∧ i < &arch_width_bits (arch_wordsize ARMv8)) ∧
  (asm_ok (Inst (Arith (Div r1 r2 r3))) arm8_config ⇔
   (r1 < 32 ∧ r1 ≠ 18 ∧ r1 ≠ 26 ∧ r1 ≠ 31) ∧ (r2 < 32 ∧ r2 ≠ 18 ∧ r2 ≠ 26 ∧ r2 ≠ 31) ∧ r3 < 32 ∧ r3 ≠ 18 ∧ r3 ≠ 26 ∧
   r3 ≠ 31) ∧
  (asm_ok (Inst (Arith (LongMul r1 r2 r3 r4))) arm8_config ⇔
   (r1 < 32 ∧ r1 ≠ 18 ∧ r1 ≠ 26 ∧ r1 ≠ 31) ∧ (r2 < 32 ∧ r2 ≠ 18 ∧ r2 ≠ 26 ∧ r2 ≠ 31) ∧
   (r3 < 32 ∧ r3 ≠ 18 ∧ r3 ≠ 26 ∧ r3 ≠ 31) ∧ (r4 < 32 ∧ r4 ≠ 18 ∧ r4 ≠ 26 ∧ r4 ≠ 31) ∧ r1 ≠ r3 ∧ r1 ≠ r4) ∧
  (asm_ok (Inst (Arith (LongDiv r1 r2 r3 r4 r5))) arm8_config ⇔ F) ∧
  (asm_ok (Inst (Arith (AddCarry r1 r2 r3 r4))) arm8_config ⇔
   (r1 < 32 ∧ r1 ≠ 18 ∧ r1 ≠ 26 ∧ r1 ≠ 31) ∧ (r2 < 32 ∧ r2 ≠ 18 ∧ r2 ≠ 26 ∧ r2 ≠ 31) ∧
   (r3 < 32 ∧ r3 ≠ 18 ∧ r3 ≠ 26 ∧ r3 ≠ 31) ∧ r4 < 32 ∧ r4 ≠ 18 ∧ r4 ≠ 26 ∧ r4 ≠ 31) ∧
  (asm_ok (Inst (Arith (AddOverflow r1 r2 r3 r4))) arm8_config ⇔
   (r1 < 32 ∧ r1 ≠ 18 ∧ r1 ≠ 26 ∧ r1 ≠ 31) ∧ (r2 < 32 ∧ r2 ≠ 18 ∧ r2 ≠ 26 ∧ r2 ≠ 31) ∧
   (r3 < 32 ∧ r3 ≠ 18 ∧ r3 ≠ 26 ∧ r3 ≠ 31) ∧ r4 < 32 ∧ r4 ≠ 18 ∧ r4 ≠ 26 ∧ r4 ≠ 31) ∧
  (asm_ok (Inst (Arith (SubOverflow r1 r2 r3 r4))) arm8_config ⇔
   (r1 < 32 ∧ r1 ≠ 18 ∧ r1 ≠ 26 ∧ r1 ≠ 31) ∧ (r2 < 32 ∧ r2 ≠ 18 ∧ r2 ≠ 26 ∧ r2 ≠ 31) ∧
   (r3 < 32 ∧ r3 ≠ 18 ∧ r3 ≠ 26 ∧ r3 ≠ 31) ∧ r4 < 32 ∧ r4 ≠ 18 ∧ r4 ≠ 26 ∧ r4 ≠ 31) ∧
  (asm_ok (Inst (Arith (IMul rd ra rb ro))) arm8_config ⇔
   (rd < 32 ∧ rd ≠ 18 ∧ rd ≠ 26 ∧ rd ≠ 31) ∧ (ra < 32 ∧ ra ≠ 18 ∧ ra ≠ 26 ∧ ra ≠ 31) ∧
   (rb < 32 ∧ rb ≠ 18 ∧ rb ≠ 26 ∧ rb ≠ 31) ∧ (ro < 32 ∧ ro ≠ 18 ∧ ro ≠ 26 ∧ ro ≠ 31) ∧ rd ≠ ro) ∧
  (asm_ok (Inst (Arith (IDiv rq rr ra rb))) arm8_config ⇔
   (rq < 32 ∧ rq ≠ 18 ∧ rq ≠ 26 ∧ rq ≠ 31) ∧ (rr < 32 ∧ rr ≠ 18 ∧ rr ≠ 26 ∧ rr ≠ 31) ∧
   (ra < 32 ∧ ra ≠ 18 ∧ ra ≠ 26 ∧ ra ≠ 31) ∧ (rb < 32 ∧ rb ≠ 18 ∧ rb ≠ 26 ∧ rb ≠ 31) ∧ rq ≠ rr) ∧
  (asm_ok (Inst (Mem Load r1 (Addr r2 w))) arm8_config ⇔
   (r1 < 32 ∧ r1 ≠ 18 ∧ r1 ≠ 26 ∧ r1 ≠ 31) ∧ (r2 < 32 ∧ r2 ≠ 18 ∧ r2 ≠ 26 ∧ r2 ≠ 31) ∧ -4351 ≤ w ∧ w ≤ 4350) ∧
  (asm_ok (Inst (Mem Load8 r1 (Addr r2 w))) arm8_config ⇔
   (r1 < 32 ∧ r1 ≠ 18 ∧ r1 ≠ 26 ∧ r1 ≠ 31) ∧ (r2 < 32 ∧ r2 ≠ 18 ∧ r2 ≠ 26 ∧ r2 ≠ 31) ∧ -256 ≤ w ∧ w ≤ 4095) ∧
  (asm_ok (Inst (Mem Load16 r1 (Addr r2 w))) arm8_config ⇔
   (r1 < 32 ∧ r1 ≠ 18 ∧ r1 ≠ 26 ∧ r1 ≠ 31) ∧ (r2 < 32 ∧ r2 ≠ 18 ∧ r2 ≠ 26 ∧ r2 ≠ 31) ∧ -4351 ≤ w ∧ w ≤ 4350) ∧
  (asm_ok (Inst (Mem Load32 r1 (Addr r2 w))) arm8_config ⇔
   (r1 < 32 ∧ r1 ≠ 18 ∧ r1 ≠ 26 ∧ r1 ≠ 31) ∧ (r2 < 32 ∧ r2 ≠ 18 ∧ r2 ≠ 26 ∧ r2 ≠ 31) ∧ -4351 ≤ w ∧ w ≤ 4350) ∧
  (asm_ok (Inst (Mem Store r1 (Addr r2 w))) arm8_config ⇔
   (r1 < 32 ∧ r1 ≠ 18 ∧ r1 ≠ 26 ∧ r1 ≠ 31) ∧ (r2 < 32 ∧ r2 ≠ 18 ∧ r2 ≠ 26 ∧ r2 ≠ 31) ∧ -4351 ≤ w ∧ w ≤ 4350) ∧
  (asm_ok (Inst (Mem Store8 r1 (Addr r2 w))) arm8_config ⇔
   (r1 < 32 ∧ r1 ≠ 18 ∧ r1 ≠ 26 ∧ r1 ≠ 31) ∧ (r2 < 32 ∧ r2 ≠ 18 ∧ r2 ≠ 26 ∧ r2 ≠ 31) ∧ -256 ≤ w ∧ w ≤ 4095) ∧
  (asm_ok (Inst (Mem Store16 r1 (Addr r2 w))) arm8_config ⇔
   (r1 < 32 ∧ r1 ≠ 18 ∧ r1 ≠ 26 ∧ r1 ≠ 31) ∧ (r2 < 32 ∧ r2 ≠ 18 ∧ r2 ≠ 26 ∧ r2 ≠ 31) ∧ -4351 ≤ w ∧ w ≤ 4350) ∧
  (asm_ok (Inst (Mem Store32 r1 (Addr r2 w))) arm8_config ⇔
   (r1 < 32 ∧ r1 ≠ 18 ∧ r1 ≠ 26 ∧ r1 ≠ 31) ∧ (r2 < 32 ∧ r2 ≠ 18 ∧ r2 ≠ 26 ∧ r2 ≠ 31) ∧ -4351 ≤ w ∧ w ≤ 4350) ∧
  (asm_ok (Inst (FP (FPLess r d1 d2))) arm8_config ⇔ (r < 32 ∧ r ≠ 18 ∧ r ≠ 26 ∧ r ≠ 31) ∧ d1 < 32 ∧ d2 < 32) ∧
  (asm_ok (Inst (FP (FPLessEqual r d1 d2))) arm8_config ⇔ (r < 32 ∧ r ≠ 18 ∧ r ≠ 26 ∧ r ≠ 31) ∧ d1 < 32 ∧ d2 < 32) ∧
  (asm_ok (Inst (FP (FPEqual r d1 d2))) arm8_config ⇔ (r < 32 ∧ r ≠ 18 ∧ r ≠ 26 ∧ r ≠ 31) ∧ d1 < 32 ∧ d2 < 32) ∧
  (asm_ok (Inst (FP (FPMov d1 d2))) arm8_config ⇔ d1 < 32 ∧ d2 < 32) ∧
  (asm_ok (Inst (FP (FPMovToReg r1 r2 d))) arm8_config ⇔
   (r1 < 32 ∧ r1 ≠ 18 ∧ r1 ≠ 26 ∧ r1 ≠ 31) ∧
   (arch_width_bits (arch_wordsize ARMv8) = 32 ⇒ r1 ≠ r2 ∧ r2 < 32 ∧ r2 ≠ 18 ∧ r2 ≠ 26 ∧ r2 ≠ 31) ∧ d < 32) ∧
  (asm_ok (Inst (FP (FPMovFromReg d r1 r2))) arm8_config ⇔
   (r1 < 32 ∧ r1 ≠ 18 ∧ r1 ≠ 26 ∧ r1 ≠ 31) ∧
   (arch_width_bits (arch_wordsize ARMv8) = 32 ⇒ r1 ≠ r2 ∧ r2 < 32 ∧ r2 ≠ 18 ∧ r2 ≠ 26 ∧ r2 ≠ 31) ∧ d < 32) ∧
  (asm_ok (Inst (FP (FPToInt r d))) arm8_config ⇔ r < 32 ∧ d < 32) ∧
  (asm_ok (Inst (FP (FPFromInt d r))) arm8_config ⇔ r < 32 ∧ d < 32) ∧
  (asm_ok (Inst (FP (FPAbs d1 d2))) arm8_config ⇔ d1 < 32 ∧ d2 < 32) ∧
  (asm_ok (Inst (FP (FPNeg d1 d2))) arm8_config ⇔ d1 < 32 ∧ d2 < 32) ∧
  (asm_ok (Inst (FP (FPSqrt d1 d2))) arm8_config ⇔ d1 < 32 ∧ d2 < 32) ∧
  (asm_ok (Inst (FP (FPAdd d1 d2 d3))) arm8_config ⇔ d1 < 32 ∧ d2 < 32 ∧ d3 < 32) ∧
  (asm_ok (Inst (FP (FPSub d1 d2 d3))) arm8_config ⇔ d1 < 32 ∧ d2 < 32 ∧ d3 < 32) ∧
  (asm_ok (Inst (FP (FPMul d1 d2 d3))) arm8_config ⇔ d1 < 32 ∧ d2 < 32 ∧ d3 < 32) ∧
  (asm_ok (Inst (FP (FPDiv d1 d2 d3))) arm8_config ⇔ d1 < 32 ∧ d2 < 32 ∧ d3 < 32) ∧
  (asm_ok (Inst (FP (FPFma d1 d2 d3))) arm8_config ⇔ F) ∧
  (asm_ok (Jump w) arm8_config ⇔ -134217728 ≤ w ∧ w ≤ 134217727 ∧ 4 int_divides w) ∧
  (asm_ok (JumpCmp x r1 (Reg r2) w) arm8_config ⇔
   (-1048572 ≤ w ∧ w ≤ 1048579 ∧ 4 int_divides w) ∧ (r1 < 32 ∧ r1 ≠ 18 ∧ r1 ≠ 26 ∧ r1 ≠ 31) ∧ r2 < 32 ∧ r2 ≠ 18 ∧
   r2 ≠ 26 ∧ r2 ≠ 31) ∧
  (asm_ok (JumpCmp x r1 (Imm i) w) arm8_config ⇔
   (-1048572 ≤ w ∧ w ≤ 1048579 ∧ 4 int_divides w) ∧ (r1 < 32 ∧ r1 ≠ 18 ∧ r1 ≠ 26 ∧ r1 ≠ 31) ∧ arm8_valid_imm (INR x) i) ∧
  (asm_ok (Call r) arm8_config ⇔ -134217728 ≤ r ∧ r ≤ 134217727 ∧ 4 int_divides r) ∧
  (asm_ok (JumpReg r) arm8_config ⇔ r < 32 ∧ r ≠ 18 ∧ r ≠ 26 ∧ r ≠ 31) ∧
  (asm_ok (Loc r w) arm8_config ⇔
   (r < 32 ∧ r ≠ 18 ∧ r ≠ 26 ∧ r ≠ 31) ∧ -2147483648 ≤ w ∧ w ≤ 2147483647 ∧ 4 int_divides w) -/
theorem arm8_asm_ok (r : Nat) (w : Int) (b : binop) (r1 : Nat) (r2 : Nat) (r3 : Nat) (s : shift) (n : reg_imm) (r4 : Nat) (r5 : Nat) (rd : Nat) (ra : Nat) (rb : Nat) (ro : Nat) (rq : Nat) (rr : Nat) (d1 : Nat) (d2 : Nat) (d : Nat) (d3 : Nat) (x : cmp) (i : Int) :
    ∀ (r_1 : Int),
      asm_ok (Inst Skip) arm8_config = True ∧
        asm_ok (Inst (Const r w)) arm8_config = (r < 32 ∧ ¬r = 18 ∧ ¬r = 26 ∧ ¬r = 31) ∧
          asm_ok (Inst (Arith (Binop b r1 r2 (Reg r3)))) arm8_config =
              ((r1 < 32 ∧ ¬r1 = 18 ∧ ¬r1 = 26 ∧ ¬r1 = 31) ∧
                (r2 < 32 ∧ ¬r2 = 18 ∧ ¬r2 = 26 ∧ ¬r2 = 31) ∧ r3 < 32 ∧ ¬r3 = 18 ∧ ¬r3 = 26 ∧ ¬r3 = 31) ∧
            asm_ok (Inst (Arith (Binop b r1 r2 (Imm w)))) arm8_config =
                ((r1 < 32 ∧ ¬r1 = 18 ∧ ¬r1 = 26 ∧ ¬r1 = 31) ∧
                  (r2 < 32 ∧ ¬r2 = 18 ∧ ¬r2 = 26 ∧ ¬r2 = 31) ∧
                    (b = Xor ∧ w = -int_of_num 1 ∨ arm8_valid_imm (Sum.inl b) w)) ∧
              asm_ok (Inst (Arith (Shift s r1 r2 n))) arm8_config =
                  ((r1 < 32 ∧ ¬r1 = 18 ∧ ¬r1 = 26 ∧ ¬r1 = 31) ∧
                    (r2 < 32 ∧ ¬r2 = 18 ∧ ¬r2 = 26 ∧ ¬r2 = 31) ∧
                      match n with
                      | .Reg r => r < 32 ∧ ¬r = 18 ∧ ¬r = 26 ∧ ¬r = 31
                      | .Imm i =>
                        (i = int_of_num 0 → s = Lsl) ∧
                          int_of_num 0 ≤ i ∧ i < int_of_num (arch_width_bits (arch_wordsize ARMv8))) ∧
                asm_ok (Inst (Arith (asm.Div r1 r2 r3))) arm8_config =
                    ((r1 < 32 ∧ ¬r1 = 18 ∧ ¬r1 = 26 ∧ ¬r1 = 31) ∧
                      (r2 < 32 ∧ ¬r2 = 18 ∧ ¬r2 = 26 ∧ ¬r2 = 31) ∧ r3 < 32 ∧ ¬r3 = 18 ∧ ¬r3 = 26 ∧ ¬r3 = 31) ∧
                  asm_ok (Inst (Arith (LongMul r1 r2 r3 r4))) arm8_config =
                      ((r1 < 32 ∧ ¬r1 = 18 ∧ ¬r1 = 26 ∧ ¬r1 = 31) ∧
                        (r2 < 32 ∧ ¬r2 = 18 ∧ ¬r2 = 26 ∧ ¬r2 = 31) ∧
                          (r3 < 32 ∧ ¬r3 = 18 ∧ ¬r3 = 26 ∧ ¬r3 = 31) ∧
                            (r4 < 32 ∧ ¬r4 = 18 ∧ ¬r4 = 26 ∧ ¬r4 = 31) ∧ ¬r1 = r3 ∧ ¬r1 = r4) ∧
                    asm_ok (Inst (Arith (LongDiv r1 r2 r3 r4 r5))) arm8_config = False ∧
                      asm_ok (Inst (Arith (AddCarry r1 r2 r3 r4))) arm8_config =
                          ((r1 < 32 ∧ ¬r1 = 18 ∧ ¬r1 = 26 ∧ ¬r1 = 31) ∧
                            (r2 < 32 ∧ ¬r2 = 18 ∧ ¬r2 = 26 ∧ ¬r2 = 31) ∧
                              (r3 < 32 ∧ ¬r3 = 18 ∧ ¬r3 = 26 ∧ ¬r3 = 31) ∧ r4 < 32 ∧ ¬r4 = 18 ∧ ¬r4 = 26 ∧ ¬r4 = 31) ∧
                        asm_ok (Inst (Arith (AddOverflow r1 r2 r3 r4))) arm8_config =
                            ((r1 < 32 ∧ ¬r1 = 18 ∧ ¬r1 = 26 ∧ ¬r1 = 31) ∧
                              (r2 < 32 ∧ ¬r2 = 18 ∧ ¬r2 = 26 ∧ ¬r2 = 31) ∧
                                (r3 < 32 ∧ ¬r3 = 18 ∧ ¬r3 = 26 ∧ ¬r3 = 31) ∧ r4 < 32 ∧ ¬r4 = 18 ∧ ¬r4 = 26 ∧ ¬r4 = 31) ∧
                          asm_ok (Inst (Arith (SubOverflow r1 r2 r3 r4))) arm8_config =
                              ((r1 < 32 ∧ ¬r1 = 18 ∧ ¬r1 = 26 ∧ ¬r1 = 31) ∧
                                (r2 < 32 ∧ ¬r2 = 18 ∧ ¬r2 = 26 ∧ ¬r2 = 31) ∧
                                  (r3 < 32 ∧ ¬r3 = 18 ∧ ¬r3 = 26 ∧ ¬r3 = 31) ∧ r4 < 32 ∧ ¬r4 = 18 ∧ ¬r4 = 26 ∧ ¬r4 = 31) ∧
                            asm_ok (Inst (Arith (IMul rd ra rb ro))) arm8_config =
                                ((rd < 32 ∧ ¬rd = 18 ∧ ¬rd = 26 ∧ ¬rd = 31) ∧
                                  (ra < 32 ∧ ¬ra = 18 ∧ ¬ra = 26 ∧ ¬ra = 31) ∧
                                    (rb < 32 ∧ ¬rb = 18 ∧ ¬rb = 26 ∧ ¬rb = 31) ∧
                                      (ro < 32 ∧ ¬ro = 18 ∧ ¬ro = 26 ∧ ¬ro = 31) ∧ ¬rd = ro) ∧
                              asm_ok (Inst (Arith (IDiv rq rr ra rb))) arm8_config =
                                  ((rq < 32 ∧ ¬rq = 18 ∧ ¬rq = 26 ∧ ¬rq = 31) ∧
                                    (rr < 32 ∧ ¬rr = 18 ∧ ¬rr = 26 ∧ ¬rr = 31) ∧
                                      (ra < 32 ∧ ¬ra = 18 ∧ ¬ra = 26 ∧ ¬ra = 31) ∧
                                        (rb < 32 ∧ ¬rb = 18 ∧ ¬rb = 26 ∧ ¬rb = 31) ∧ ¬rq = rr) ∧
                                asm_ok (Inst (Mem Load r1 (Addr r2 w))) arm8_config =
                                    ((r1 < 32 ∧ ¬r1 = 18 ∧ ¬r1 = 26 ∧ ¬r1 = 31) ∧
                                      (r2 < 32 ∧ ¬r2 = 18 ∧ ¬r2 = 26 ∧ ¬r2 = 31) ∧
                                        -int_of_num 4351 ≤ w ∧ w ≤ int_of_num 4350) ∧
                                  asm_ok (Inst (Mem Load8 r1 (Addr r2 w))) arm8_config =
                                      ((r1 < 32 ∧ ¬r1 = 18 ∧ ¬r1 = 26 ∧ ¬r1 = 31) ∧
                                        (r2 < 32 ∧ ¬r2 = 18 ∧ ¬r2 = 26 ∧ ¬r2 = 31) ∧
                                          -int_of_num 256 ≤ w ∧ w ≤ int_of_num 4095) ∧
                                    asm_ok (Inst (Mem Load16 r1 (Addr r2 w))) arm8_config =
                                        ((r1 < 32 ∧ ¬r1 = 18 ∧ ¬r1 = 26 ∧ ¬r1 = 31) ∧
                                          (r2 < 32 ∧ ¬r2 = 18 ∧ ¬r2 = 26 ∧ ¬r2 = 31) ∧
                                            -int_of_num 4351 ≤ w ∧ w ≤ int_of_num 4350) ∧
                                      asm_ok (Inst (Mem Load32 r1 (Addr r2 w))) arm8_config =
                                          ((r1 < 32 ∧ ¬r1 = 18 ∧ ¬r1 = 26 ∧ ¬r1 = 31) ∧
                                            (r2 < 32 ∧ ¬r2 = 18 ∧ ¬r2 = 26 ∧ ¬r2 = 31) ∧
                                              -int_of_num 4351 ≤ w ∧ w ≤ int_of_num 4350) ∧
                                        asm_ok (Inst (Mem Store r1 (Addr r2 w))) arm8_config =
                                            ((r1 < 32 ∧ ¬r1 = 18 ∧ ¬r1 = 26 ∧ ¬r1 = 31) ∧
                                              (r2 < 32 ∧ ¬r2 = 18 ∧ ¬r2 = 26 ∧ ¬r2 = 31) ∧
                                                -int_of_num 4351 ≤ w ∧ w ≤ int_of_num 4350) ∧
                                          asm_ok (Inst (Mem Store8 r1 (Addr r2 w))) arm8_config =
                                              ((r1 < 32 ∧ ¬r1 = 18 ∧ ¬r1 = 26 ∧ ¬r1 = 31) ∧
                                                (r2 < 32 ∧ ¬r2 = 18 ∧ ¬r2 = 26 ∧ ¬r2 = 31) ∧
                                                  -int_of_num 256 ≤ w ∧ w ≤ int_of_num 4095) ∧
                                            asm_ok (Inst (Mem Store16 r1 (Addr r2 w))) arm8_config =
                                                ((r1 < 32 ∧ ¬r1 = 18 ∧ ¬r1 = 26 ∧ ¬r1 = 31) ∧
                                                  (r2 < 32 ∧ ¬r2 = 18 ∧ ¬r2 = 26 ∧ ¬r2 = 31) ∧
                                                    -int_of_num 4351 ≤ w ∧ w ≤ int_of_num 4350) ∧
                                              asm_ok (Inst (Mem Store32 r1 (Addr r2 w))) arm8_config =
                                                  ((r1 < 32 ∧ ¬r1 = 18 ∧ ¬r1 = 26 ∧ ¬r1 = 31) ∧
                                                    (r2 < 32 ∧ ¬r2 = 18 ∧ ¬r2 = 26 ∧ ¬r2 = 31) ∧
                                                      -int_of_num 4351 ≤ w ∧ w ≤ int_of_num 4350) ∧
                                                asm_ok (Inst (FP (FPLess r d1 d2))) arm8_config =
                                                    ((r < 32 ∧ ¬r = 18 ∧ ¬r = 26 ∧ ¬r = 31) ∧ d1 < 32 ∧ d2 < 32) ∧
                                                  asm_ok (Inst (FP (FPLessEqual r d1 d2))) arm8_config =
                                                      ((r < 32 ∧ ¬r = 18 ∧ ¬r = 26 ∧ ¬r = 31) ∧ d1 < 32 ∧ d2 < 32) ∧
                                                    asm_ok (Inst (FP (FPEqual r d1 d2))) arm8_config =
                                                        ((r < 32 ∧ ¬r = 18 ∧ ¬r = 26 ∧ ¬r = 31) ∧ d1 < 32 ∧ d2 < 32) ∧
                                                      asm_ok (Inst (FP (FPMov d1 d2))) arm8_config = (d1 < 32 ∧ d2 < 32) ∧
                                                        asm_ok (Inst (FP (FPMovToReg r1 r2 d))) arm8_config =
                                                            ((r1 < 32 ∧ ¬r1 = 18 ∧ ¬r1 = 26 ∧ ¬r1 = 31) ∧
                                                              (arch_width_bits (arch_wordsize ARMv8) = 32 →
                                                                  ¬r1 = r2 ∧ r2 < 32 ∧ ¬r2 = 18 ∧ ¬r2 = 26 ∧ ¬r2 = 31) ∧
                                                                d < 32) ∧
                                                          asm_ok (Inst (FP (FPMovFromReg d r1 r2))) arm8_config =
                                                              ((r1 < 32 ∧ ¬r1 = 18 ∧ ¬r1 = 26 ∧ ¬r1 = 31) ∧
                                                                (arch_width_bits (arch_wordsize ARMv8) = 32 →
                                                                    ¬r1 = r2 ∧ r2 < 32 ∧ ¬r2 = 18 ∧ ¬r2 = 26 ∧ ¬r2 = 31) ∧
                                                                  d < 32) ∧
                                                            asm_ok (Inst (FP (FPToInt r d))) arm8_config =
                                                                (r < 32 ∧ d < 32) ∧
                                                              asm_ok (Inst (FP (FPFromInt d r))) arm8_config =
                                                                  (r < 32 ∧ d < 32) ∧
                                                                asm_ok (Inst (FP (FPAbs d1 d2))) arm8_config =
                                                                    (d1 < 32 ∧ d2 < 32) ∧
                                                                  asm_ok (Inst (FP (FPNeg d1 d2))) arm8_config =
                                                                      (d1 < 32 ∧ d2 < 32) ∧
                                                                    asm_ok (Inst (FP (FPSqrt d1 d2))) arm8_config =
                                                                        (d1 < 32 ∧ d2 < 32) ∧
                                                                      asm_ok (Inst (FP (FPAdd d1 d2 d3))) arm8_config =
                                                                          (d1 < 32 ∧ d2 < 32 ∧ d3 < 32) ∧
                                                                        asm_ok (Inst (FP (FPSub d1 d2 d3))) arm8_config =
                                                                            (d1 < 32 ∧ d2 < 32 ∧ d3 < 32) ∧
                                                                          asm_ok (Inst (FP (FPMul d1 d2 d3)))
                                                                                arm8_config =
                                                                              (d1 < 32 ∧ d2 < 32 ∧ d3 < 32) ∧
                                                                            asm_ok (Inst (FP (FPDiv d1 d2 d3)))
                                                                                  arm8_config =
                                                                                (d1 < 32 ∧ d2 < 32 ∧ d3 < 32) ∧
                                                                              asm_ok (Inst (FP (FPFma d1 d2 d3)))
                                                                                    arm8_config =
                                                                                  False ∧
                                                                                asm_ok (Jump w) arm8_config =
                                                                                    (-int_of_num 134217728 ≤ w ∧
                                                                                      w ≤ int_of_num 134217727 ∧
                                                                                        int_divides (int_of_num 4) w) ∧
                                                                                  asm_ok (JumpCmp x r1 (Reg r2) w)
                                                                                        arm8_config =
                                                                                      ((-int_of_num 1048572 ≤ w ∧
                                                                                          w ≤ int_of_num 1048579 ∧
                                                                                            int_divides (int_of_num 4)
                                                                                              w) ∧
                                                                                        (r1 < 32 ∧
                                                                                            ¬r1 = 18 ∧
                                                                                              ¬r1 = 26 ∧ ¬r1 = 31) ∧
                                                                                          r2 < 32 ∧
                                                                                            ¬r2 = 18 ∧
                                                                                              ¬r2 = 26 ∧ ¬r2 = 31) ∧
                                                                                    asm_ok (JumpCmp x r1 (Imm i) w)
                                                                                          arm8_config =
                                                                                        ((-int_of_num 1048572 ≤ w ∧
                                                                                            w ≤ int_of_num 1048579 ∧
                                                                                              int_divides (int_of_num 4)
                                                                                                w) ∧
                                                                                          (r1 < 32 ∧
                                                                                              ¬r1 = 18 ∧
                                                                                                ¬r1 = 26 ∧ ¬r1 = 31) ∧
                                                                                            arm8_valid_imm (Sum.inr x)
                                                                                              i) ∧
                                                                                      asm_ok (Call r_1) arm8_config =
                                                                                          (-int_of_num 134217728 ≤ r_1 ∧
                                                                                            r_1 ≤ int_of_num 134217727 ∧
                                                                                              int_divides (int_of_num 4)
                                                                                                r_1) ∧
                                                                                        asm_ok (JumpReg r) arm8_config =
                                                                                            (r < 32 ∧
                                                                                              ¬r = 18 ∧
                                                                                                ¬r = 26 ∧ ¬r = 31) ∧
                                                                                          asm_ok (Loc r w) arm8_config =
                                                                                            ((r < 32 ∧
                                                                                                ¬r = 18 ∧
                                                                                                  ¬r = 26 ∧ ¬r = 31) ∧
                                                                                              -int_of_num 2147483648 ≤ w ∧
                                                                                                w ≤
                                                                                                    int_of_num
                                                                                                      2147483647 ∧
                                                                                                  int_divides
                                                                                                    (int_of_num 4) w) := by
  intro r_1
  cases n <;>
    simp [asm_ok, asm.inst_ok, asm.arith_ok, asm.fp_ok, asm.reg_ok, asm.reg_imm_ok,
      asm.fp_reg_ok, asm.cmp_ok, asm.isa_bits, asm.addr_offset_ok, asm.hw_offset_ok,
      asm.byte_offset_ok, asm.int_offset_ok, asm.jump_offset_ok, asm.cjump_offset_ok,
      asm.loc_offset_ok, asm.offset_ok, arm8_config, MEM, not_or, and_assoc, int_of_num]

/- HOL4: ∀n. n ≠ 0 ⇒ log2 n = LOG2 n -/
theorem LOG2_log2 (n : Nat) : ¬n = 0 → log2 n = LOG2 n := by
  intro hn
  have bounds (m : Nat) (hm : m ≠ 0) : 2 ^ log2 m ≤ m ∧ m < 2 ^ (log2 m + 1) := by
    induction m using Nat.strongRecOn with
    | ind m ih =>
      rw [log2]
      split
      · simp only [Nat.pow_zero]
        omega
      · have h := ih (m / 2) (by omega) (by omega)
        rw [Nat.pow_succ 2 (log2 (m / 2) + 1), Nat.pow_succ]
        rw [Nat.pow_succ] at h
        omega
  unfold LOG2 LOG
  rw [if_pos (show 1 < 2 ∧ 0 < n by omega)]
  have spec := Classical.epsilon_spec (show ∃ k : Nat, 2 ^ k ≤ n ∧ n < 2 ^ (k+1) from ⟨_, bounds n hn⟩)
  have h := bounds n hn
  apply Nat.le_antisymm
  · apply Classical.byContradiction
    intro hlt
    exact (Nat.not_lt.mpr (Nat.le_trans (Nat.pow_le_pow_right (by decide) (Nat.lt_of_not_ge hlt)) h.1)) spec.2
  · apply Classical.byContradiction
    intro hlt
    exact (Nat.not_lt.mpr (Nat.le_trans (Nat.pow_le_pow_right (by decide) (Nat.lt_of_not_ge hlt)) spec.1)) h.2

/- HOL4: HighestSetBit w = if w = 0w then -1 else w2i (n2w (log2 (w2n w))) -/
theorem hsb_compute (w : word (Fin 7)) :
    HighestSetBit w = if w = n2w 0 then -int_of_num 1 else w2i (n2w (log2 (w2n w)) : word (Fin 7)) := by
  unfold HighestSetBit word_log2
  split
  · rfl
  · rename_i h
    rw [LOG2_log2 _ (by
      intro hz
      apply h
      apply BitVec.eq_of_toNat_eq
      simpa [n2w] using hz)]

/- HOL4: v2w (Ones n) = n2w (2 ** n − 1) -/
theorem v2w_Ones (n : Nat) : (v2w (Ones n) : word (Fin 6)) = n2w ((2 : Nat) ^ n - (1 : Nat)) := by
  simp only [v2w, Ones, PAD_LEFT, LENGTH, List.length_nil, Nat.sub_zero, List.append_nil]
  congr 1
  induction n with
  | zero => simp [GENLIST]
  | succ n ih =>
    have snoc (l : List Prop) : SNOC True l = l ++ [True] := by
      induction l <;> simp_all [SNOC]
    rw [GENLIST, show K True n = True from rfl, snoc, List.foldl_append, ih, Nat.pow_succ]
    simp only [List.foldl_cons, List.foldl_nil, if_true]
    have : 0 < 2 ^ n := Nat.pow_pos (by decide)
    omega

end arm8_target
