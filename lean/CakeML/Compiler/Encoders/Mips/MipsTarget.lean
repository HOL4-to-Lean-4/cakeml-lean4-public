import CakeML.Compiler.Encoders.Asm.AsmProps
import CakeML.L3MachineCode.Mips.Step.MipsStep

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace mips_target
open HOL
open asm (AddCarry AddOverflow Addr Arith Binop Call Const FP FPAbs FPAdd FPDiv FPEqual FPFma FPFromInt FPLess FPLessEqual FPMov FPMovFromReg FPMovToReg FPMul FPNeg FPSqrt FPSub FPToInt IDiv IMul Imm Inst Jump JumpCmp JumpReg Load16 Load32 Load8 Loc LongDiv LongMul Lower MIPS Mem NotEqual NotLess NotLower NotTest Reg Skip Store16 Store32 Store8 SubOverflow Test Xor addr architecture arith asm asm_config binop cmp fp inst memop reg_imm)
open asmProps (target)
open ast (Asr Lsl Lsr Ror shift)
open mips (ArithI ArithR Branch COP1 CP0 ConfigRegister Encode FCSR MultDiv StatusRegister exception instruction mips_state)
open mips_step (NextStateMIPS)
open set_sep (fun2set)

/- HOL4: ∀s. mips_next s = (let s' = THE (NextStateMIPS s) in if IS_SOME s'.BranchDelay then THE (NextStateMIPS s') else s') -/
def mips_next (s : mips_state) : mips_state :=
  let s' := THE (NextStateMIPS s);
  if IS_SOME (mips_state.BranchDelay s') then THE (NextStateMIPS s') else s'

/- HOL4: ∀ms.
    mips_ok ms ⇔
    ms.CP0.Config.BE ∧ ¬ms.CP0.Status.RE ∧ ms.CP0.Status.CU1 ∧ ms.fcsr.ABS2008 ∧ ¬ms.fcsr.FS ∧ ms.fcsr.RM = 0w ∧
    ms.BranchDelay = NONE ∧ ms.BranchTo = NONE ∧ ¬ms.exceptionSignalled ∧ ms.exception = NoException ∧ aligned 2 ms.PC -/
def mips_ok (ms : mips_state) : Prop :=
  ConfigRegister.BE (CP0.Config (mips_state.CP0 ms)) ∧
    ¬StatusRegister.RE (CP0.Status (mips_state.CP0 ms)) ∧
      StatusRegister.CU1 (CP0.Status (mips_state.CP0 ms)) ∧
        FCSR.ABS2008 (mips_state.fcsr ms) ∧
          ¬FCSR.FS (mips_state.fcsr ms) ∧
            FCSR.RM (mips_state.fcsr ms) = n2w 0 ∧
              mips_state.BranchDelay ms = none ∧
                mips_state.BranchTo ms = none ∧
                  ¬mips_state.exceptionSignalled ms ∧
                    mips_state.exception ms = exception.NoException ∧ aligned 2 (mips_state.PC ms)

/- HOL4: mips_encode_fail = [Shift (SLL (0w,0w,0w))] -/
def mips_encode_fail : List instruction := [instruction.Shift (mips.Shift.SLL (n2w 0, n2w 0, n2w 0))]

/- HOL4: ∀i. mips_encode i = (let w = Encode i in [(31 >< 24) w; (23 >< 16) w; (15 >< 8) w; (7 >< 0) w]) -/
def mips_encode (i : instruction) : List (word (Fin 8)) :=
  let w := Encode i;
  [word_extract 31 24 w, word_extract 23 16 w, word_extract 15 8 w, word_extract 7 0 w]

/- HOL4: mips_bop_r Add = DADDU ∧ mips_bop_r Sub = DSUBU ∧ mips_bop_r And = AND ∧ mips_bop_r Or = OR ∧ mips_bop_r Xor = XOR -/
def mips_bop_r : binop → word (Fin 5) × word (Fin 5) × word (Fin 5) → ArithR
  | asm.Add => ArithR.DADDU
  | asm.Sub => ArithR.DSUBU
  | asm.And => ArithR.AND
  | asm.Or => ArithR.OR
  | Xor => ArithR.XOR

/- HOL4: mips_bop_i Add = DADDIU ∧ mips_bop_i And = ANDI ∧ mips_bop_i Or = ORI ∧ mips_bop_i Xor = XORI -/
/-- HOL4 gives no value for the remaining arguments. -/
opaque mips_bop_i_unspecified : binop → word (Fin 5) × word (Fin 5) × word (Fin 16) → ArithI
def mips_bop_i : binop → word (Fin 5) × word (Fin 5) × word (Fin 16) → ArithI
  | asm.Add => ArithI.DADDIU
  | asm.And => ArithI.ANDI
  | asm.Or => ArithI.ORI
  | Xor => ArithI.XORI
  | x1 => mips_bop_i_unspecified x1

/- HOL4: mips_sh Lsl = DSLL ∧ mips_sh Lsr = DSRL ∧ mips_sh Asr = DSRA ∧ mips_sh Ror = DSRA -/
def mips_sh : shift → word (Fin 5) × word (Fin 5) × word (Fin 5) → mips.Shift
  | Lsl => mips.Shift.DSLL
  | Lsr => mips.Shift.DSRL
  | Asr => mips.Shift.DSRA
  | Ror => mips.Shift.DSRA

/- HOL4: mips_sh32 Lsl = DSLL32 ∧ mips_sh32 Lsr = DSRL32 ∧ mips_sh32 Asr = DSRA32 ∧ mips_sh32 Ror = DSRA32 -/
def mips_sh32 : shift → word (Fin 5) × word (Fin 5) × word (Fin 5) → mips.Shift
  | Lsl => mips.Shift.DSLL32
  | Lsr => mips.Shift.DSRL32
  | Asr => mips.Shift.DSRA32
  | Ror => mips.Shift.DSRA32

/- HOL4: mips_shv Lsl = DSLLV ∧ mips_shv Lsr = DSRLV ∧ mips_shv Asr = DSRAV ∧ mips_shv Ror = DSRAV -/
def mips_shv : shift → word (Fin 5) × word (Fin 5) × word (Fin 5) → mips.Shift
  | Lsl => mips.Shift.DSLLV
  | Lsr => mips.Shift.DSRLV
  | Asr => mips.Shift.DSRAV
  | Ror => mips.Shift.DSRAV

/- HOL4: mips_memop Load = INL LD ∧ mips_memop Load32 = INL LWU ∧ mips_memop Load16 = INL LHU ∧ mips_memop Load8 = INL LBU ∧
  mips_memop Store = INR SD ∧ mips_memop Store32 = INR SW ∧ mips_memop Store16 = INR SH ∧ mips_memop Store8 = INR SB -/
def mips_memop : memop → (word (Fin 5) × word (Fin 5) × word (Fin 16) → mips.Load) ⊕ (word (Fin 5) × word (Fin 5) × word (Fin 16) → mips.Store)
  | asm.Load => Sum.inl mips.Load.LD
  | Load32 => Sum.inl mips.Load.LWU
  | Load16 => Sum.inl mips.Load.LHU
  | Load8 => Sum.inl mips.Load.LBU
  | asm.Store => Sum.inr mips.Store.SD
  | Store32 => Sum.inr mips.Store.SW
  | Store16 => Sum.inr mips.Store.SH
  | Store8 => Sum.inr mips.Store.SB

/- HOL4: mips_cmp Equal = (NONE,BEQ) ∧ mips_cmp Less = (SOME (SLT,SLTI),BNE) ∧ mips_cmp Lower = (SOME (SLTU,SLTIU),BNE) ∧
  mips_cmp Test = (SOME (AND,ANDI),BEQ) ∧ mips_cmp NotEqual = (NONE,BNE) ∧ mips_cmp NotLess = (SOME (SLT,SLTI),BEQ) ∧
  mips_cmp NotLower = (SOME (SLTU,SLTIU),BEQ) ∧ mips_cmp NotTest = (SOME (AND,ANDI),BNE) -/
def mips_cmp : cmp → Option
    ((word (Fin 5) × word (Fin 5) × word (Fin 5) → ArithR) × (word (Fin 5) × word (Fin 5) × word (Fin 16) → ArithI)) ×
  (word (Fin 5) × word (Fin 5) × word (Fin 16) → Branch)
  | asm.Equal => (none, Branch.BEQ)
  | asm.Less => (some (ArithR.SLT, ArithI.SLTI), Branch.BNE)
  | Lower => (some (ArithR.SLTU, ArithI.SLTIU), Branch.BNE)
  | Test => (some (ArithR.AND, ArithI.ANDI), Branch.BEQ)
  | NotEqual => (none, Branch.BNE)
  | NotLess => (some (ArithR.SLT, ArithI.SLTI), Branch.BEQ)
  | NotLower => (some (ArithR.SLTU, ArithI.SLTIU), Branch.BEQ)
  | NotTest => (some (ArithR.AND, ArithI.ANDI), Branch.BNE)

/- HOL4: ∀c n d1 d2.
    mips_fp_cmp c n d1 d2 =
    [COP1 (C_cond_D (n2w d1,n2w d2,c,0w)); ArithI (ORI (0w,n2w n,1w)); COP1 (MOVF (n2w n,0w,0w))] -/
def mips_fp_cmp (c : word (Fin 3)) (n : Nat) (d1 : Nat) (d2 : Nat) : List instruction :=
  [instruction.COP1 (COP1.C_cond_D (n2w d1, n2w d2, c, n2w 0)), instruction.ArithI (ArithI.ORI (n2w 0, n2w n, n2w 1)),
    instruction.COP1 (COP1.MOVF (n2w n, n2w 0, n2w 0))]

/- HOL4: mips_ast (Inst Skip) = [Shift (SLL (0w,0w,0w))] ∧
  mips_ast (Inst (Const r i)) =
  (let
     i = i2w i;
     top = (63 >< 32) i and middle = (31 >< 16) i and bottom = (15 >< 0) i
   in
     if top = 0w ∧ middle = 0w then [ArithI (ORI (0w,n2w r,bottom))]
     else if top = -1w ∧ middle = -1w ∧ bottom ' 15 then [ArithI (ADDIU (0w,n2w r,bottom))]
     else if top = 0w ∧ ¬middle ' 15 ∨ top = -1w ∧ middle ' 15 then
       [ArithI (LUI (n2w r,middle)); ArithI (XORI (n2w r,n2w r,bottom))]
     else
       [ArithI (LUI (n2w r,(31 >< 16) top)); ArithI (ORI (n2w r,n2w r,(15 >< 0) top)); Shift (DSLL (n2w r,n2w r,16w));
        ArithI (ORI (n2w r,n2w r,middle)); Shift (DSLL (n2w r,n2w r,16w)); ArithI (ORI (n2w r,n2w r,bottom))]) ∧
  mips_ast (Inst (Arith (Binop bop r1 r2 (Reg r3)))) = [ArithR (mips_bop_r bop (n2w r2,n2w r3,n2w r1))] ∧
  mips_ast (Inst (Arith (Binop Sub r1 r2 (Imm i)))) = [ArithI (DADDIU (n2w r2,n2w r1,-w2w (i2w i)))] ∧
  mips_ast (Inst (Arith (Binop Add r1 r2 (Imm i)))) =
  (if Add = Xor ∧ i = -1 then [ArithR (NOR (n2w r2,0w,n2w r1))]
   else [ArithI (mips_bop_i Add (n2w r2,n2w r1,w2w (i2w i)))]) ∧
  mips_ast (Inst (Arith (Binop And r1 r2 (Imm i)))) =
  (if And = Xor ∧ i = -1 then [ArithR (NOR (n2w r2,0w,n2w r1))]
   else [ArithI (mips_bop_i And (n2w r2,n2w r1,w2w (i2w i)))]) ∧
  mips_ast (Inst (Arith (Binop Or r1 r2 (Imm i)))) =
  (if Or = Xor ∧ i = -1 then [ArithR (NOR (n2w r2,0w,n2w r1))] else [ArithI (mips_bop_i Or (n2w r2,n2w r1,w2w (i2w i)))]) ∧
  mips_ast (Inst (Arith (Binop Xor r1 r2 (Imm i)))) =
  (if Xor = Xor ∧ i = -1 then [ArithR (NOR (n2w r2,0w,n2w r1))]
   else [ArithI (mips_bop_i Xor (n2w r2,n2w r1,w2w (i2w i)))]) ∧
  mips_ast (Inst (Arith (Shift sh r1 r2 (Imm i)))) =
  (let
     n = Num i
   in
     if sh = Ror then
       if n < 32 then
         [Shift (DSRL (n2w r2,1w,n2w n)); Shift (DSLL32 (n2w r2,n2w r1,n2w (32 − n))); ArithR (OR (n2w r1,1w,n2w r1))]
       else if n = 32 then
         [Shift (DSRL32 (n2w r2,1w,0w)); Shift (DSLL32 (n2w r2,n2w r1,0w)); ArithR (OR (n2w r1,1w,n2w r1))]
       else
         [Shift (DSRL32 (n2w r2,1w,n2w (n − 32))); Shift (DSLL (n2w r2,n2w r1,n2w (64 − n)));
          ArithR (OR (n2w r1,1w,n2w r1))]
     else (let (f,n) = if n < 32 then (mips_sh,n) else (mips_sh32,n − 32) in [Shift (f sh (n2w r2,n2w r1,n2w n))])) ∧
  mips_ast (Inst (Arith (Shift sh r1 r2 (Reg r)))) =
  (if sh = Ror then
     [ArithI (ORI (0w,30w,64w)); ArithR (DSUBU (30w,n2w r,30w)); Shift (DSRLV (n2w r,n2w r2,1w));
      Shift (DSLLV (30w,n2w r2,n2w r1)); ArithR (OR (n2w r1,1w,n2w r1))]
   else [Shift (mips_shv sh (n2w r,n2w r2,n2w r1))]) ∧
  mips_ast (Inst (Arith (Div r1 r2 r3))) = [MultDiv (DDIV (n2w r2,n2w r3)); MultDiv (MFLO (n2w r1))] ∧
  mips_ast (Inst (Arith (LongMul r1 r2 r3 r4))) =
  [MultDiv (DMULTU (n2w r3,n2w r4)); MultDiv (MFHI (n2w r1)); MultDiv (MFLO (n2w r2))] ∧
  mips_ast (Inst (Arith (LongDiv v0 v1 v2 v3 v4))) = mips_encode_fail ∧
  mips_ast (Inst (Arith (IMul rd ra rb ro))) =
  [MultDiv (DMULT (n2w ra,n2w rb)); MultDiv (MFLO (n2w rd)); MultDiv (MFHI (n2w ro)); Shift (DSRA32 (n2w rd,1w,31w));
   ArithR (XOR (n2w ro,1w,n2w ro)); ArithR (SLTU (0w,n2w ro,n2w ro))] ∧
  mips_ast (Inst (Arith (IDiv rq rr ra rb))) =
  [MultDiv (DDIV (n2w ra,n2w rb)); MultDiv (MFLO (n2w rq)); MultDiv (MFHI (n2w rr))] ∧
  mips_ast (Inst (Arith (AddCarry r1 r2 r3 r4))) =
  [ArithR (SLTU (0w,n2w r4,1w)); ArithR (DADDU (n2w r2,n2w r3,n2w r1)); ArithR (SLTU (n2w r1,n2w r3,n2w r4));
   ArithR (DADDU (n2w r1,1w,n2w r1)); ArithR (SLTU (n2w r1,1w,1w)); ArithR (OR (n2w r4,1w,n2w r4))] ∧
  mips_ast (Inst (Arith (AddOverflow r1 r2 r3 r4))) =
  [ArithR (XOR (n2w r2,n2w r3,1w)); ArithR (NOR (1w,0w,1w)); ArithR (DADDU (n2w r2,n2w r3,n2w r1));
   ArithR (XOR (n2w r3,n2w r1,n2w r4)); ArithR (AND (1w,n2w r4,n2w r4)); Shift (DSRL32 (n2w r4,n2w r4,31w))] ∧
  mips_ast (Inst (Arith (SubOverflow r1 r2 r3 r4))) =
  [ArithR (XOR (n2w r2,n2w r3,1w)); ArithR (DSUBU (n2w r2,n2w r3,n2w r1)); ArithR (XOR (n2w r3,n2w r1,n2w r4));
   ArithR (NOR (n2w r4,0w,n2w r4)); ArithR (AND (1w,n2w r4,n2w r4)); Shift (DSRL32 (n2w r4,n2w r4,31w))] ∧
  mips_ast (Inst (Mem mop r1 (Addr r2 a))) =
  (let
     c = i2w a
   in
     case mips_memop mop of INL f => [Load (f (n2w r2,n2w r1,w2w c))] | INR f' => [Store (f' (n2w r2,n2w r1,w2w c))]) ∧
  mips_ast (Inst (FP (FPLess n d1 d2))) = mips_fp_cmp 4w n d1 d2 ∧
  mips_ast (Inst (FP (FPLessEqual n d1 d2))) = mips_fp_cmp 6w n d1 d2 ∧
  mips_ast (Inst (FP (FPEqual n d1 d2))) = mips_fp_cmp 2w n d1 d2 ∧
  mips_ast (Inst (FP (FPMov d1 d2))) = [COP1 (MOV_D (n2w d1,n2w d2))] ∧
  mips_ast (Inst (FP (FPAbs d1 d2))) = [COP1 (ABS_D (n2w d1,n2w d2))] ∧
  mips_ast (Inst (FP (FPNeg d1 d2))) = [COP1 (NEG_D (n2w d1,n2w d2))] ∧
  mips_ast (Inst (FP (FPSqrt d1 d2))) = [COP1 (SQRT_D (n2w d1,n2w d2))] ∧
  mips_ast (Inst (FP (FPAdd d1 d2 d3))) = [COP1 (ADD_D (n2w d1,n2w d2,n2w d3))] ∧
  mips_ast (Inst (FP (FPSub d1 d2 d3))) = [COP1 (SUB_D (n2w d1,n2w d2,n2w d3))] ∧
  mips_ast (Inst (FP (FPMul d1 d2 d3))) = [COP1 (MUL_D (n2w d1,n2w d2,n2w d3))] ∧
  mips_ast (Inst (FP (FPDiv d1 d2 d3))) = [COP1 (DIV_D (n2w d1,n2w d2,n2w d3))] ∧
  mips_ast (Inst (FP (FPFma d1 d2 d3))) = [Shift (SLL (0w,0w,0w))] ∧
  mips_ast (Inst (FP (FPMovToReg r v5 d))) = [COP1 (DMFC1 (n2w r,n2w d))] ∧
  mips_ast (Inst (FP (FPMovFromReg d r v6))) = [COP1 (DMTC1 (n2w r,n2w d))] ∧
  mips_ast (Inst (FP (FPToInt d1 d2))) = [COP1 (CVT_L_D (n2w d1,n2w d2))] ∧
  mips_ast (Inst (FP (FPFromInt d1 d2))) = [COP1 (CVT_D_L (n2w d1,n2w d2))] ∧
  mips_ast (Jump a) =
  (let
     a = i2w a
   in
     if 0xFFFFFFFFFFFE0000w + 4w ≤ a ∧ a ≤ 0x1FFFFw + 4w then
       [Branch (BEQ (0w,0w,w2w (a ⋙ 2) − 1w)); Shift (SLL (0w,0w,0w))]
     else
       (let
          b = a − 12w
        in
          [ArithI (ORI (31w,30w,0w)); Branch (BLTZAL (0w,0w)); ArithI (LUI (1w,(31 >< 16) b));
           ArithI (ORI (1w,1w,(15 >< 0) b)); ArithR (DADDU (31w,1w,1w)); Branch (JR 1w); ArithI (ORI (30w,31w,0w))])) ∧
  mips_ast (JumpCmp c r1 (Reg r2) a) =
  (let
     a = i2w a;
     b = w2w (a ⋙ 2) − 2w
   in
     case mips_cmp c of
       (NONE,f2) => [Branch (f2 (n2w r1,n2w r2,b + 1w)); Shift (SLL (0w,0w,0w))]
     | (SOME (f1,v4),f2) => [ArithR (f1 (n2w r1,n2w r2,1w)); Branch (f2 (1w,0w,b)); Shift (SLL (0w,0w,0w))]) ∧
  mips_ast (JumpCmp c r (Imm i) a) =
  (let
     a = i2w a;
     b = w2w (a ⋙ 2) − 2w
   in
     case mips_cmp c of
       (NONE,f2) => [ArithI (DADDIU (0w,1w,w2w (i2w i))); Branch (f2 (n2w r,1w,b)); Shift (SLL (0w,0w,0w))]
     | (SOME (v3,f1),f2) => [ArithI (f1 (n2w r,1w,w2w (i2w i))); Branch (f2 (1w,0w,b)); Shift (SLL (0w,0w,0w))]) ∧
  mips_ast (Call a) =
  (let
     a = i2w a
   in
     if 0xFFFFFFFFFFFE0000w + 4w ≤ a ∧ a ≤ 0x1FFFFw + 4w then
       [Branch (BGEZAL (0w,w2w (a ⋙ 2) − 1w)); Shift (SLL (0w,0w,0w))]
     else
       (let
          b = a − 8w
        in
          [Branch (BLTZAL (0w,0w)); ArithI (LUI (1w,(31 >< 16) b)); ArithI (ORI (1w,1w,(15 >< 0) b));
           ArithR (DADDU (31w,1w,1w)); Branch (JALR (1w,31w)); Shift (SLL (0w,0w,0w))])) ∧
  mips_ast (JumpReg r) = [Branch (JR (n2w r)); Shift (SLL (0w,0w,0w))] ∧
  mips_ast (Loc r i) =
  (let
     i = i2w i
   in
     if r = 31 then
       if 0xFFFFFFFFFFFF8000w + 8w ≤ i ∧ i ≤ 32767w + 8w then
         [Branch (BLTZAL (0w,0w)); ArithI (DADDIU (31w,n2w r,w2w (i − 8w)))]
       else
         (let
            b = i − 8w
          in
            [Branch (BLTZAL (0w,0w)); ArithI (LUI (1w,(31 >< 16) b)); ArithI (ORI (1w,1w,(15 >< 0) b));
             ArithR (DADDU (1w,31w,n2w r))])
     else if 0xFFFFFFFFFFFF8000w + 12w ≤ i ∧ i ≤ 32767w + 12w then
       [ArithI (ORI (31w,1w,0w)); Branch (BLTZAL (0w,0w)); ArithI (DADDIU (31w,n2w r,w2w (i − 12w)));
        ArithI (ORI (1w,31w,0w))]
     else
       (let
          b = i − 12w
        in
          [ArithI (ORI (31w,1w,0w)); Branch (BLTZAL (0w,0w)); ArithI (LUI (n2w r,(31 >< 16) b));
           ArithI (ORI (n2w r,n2w r,(15 >< 0) b)); ArithR (DADDU (n2w r,31w,n2w r)); ArithI (ORI (1w,31w,0w))])) -/
def mips_ast : asm → List instruction
  | Inst Skip => [instruction.Shift (mips.Shift.SLL (n2w 0, n2w 0, n2w 0))]
  | Inst (Const r i) =>
    let i := (i2w i : word (Fin 64));
    let top := (word_extract 63 32 i : word (Fin 32));
    let middle := (word_extract 31 16 i : word (Fin 16));
    let bottom := (word_extract 15 0 i : word (Fin 16));
    if top = n2w 0 ∧ middle = n2w 0 then [instruction.ArithI (ArithI.ORI (n2w 0, n2w r, bottom))]
    else
      if top = word_2comp (n2w 1) ∧ middle = word_2comp (n2w 1) ∧ fcp_index bottom 15 then
        [instruction.ArithI (ArithI.ADDIU (n2w 0, n2w r, bottom))]
      else
        if top = n2w 0 ∧ ¬fcp_index middle 15 ∨ top = word_2comp (n2w 1) ∧ fcp_index middle 15 then
          [instruction.ArithI (ArithI.LUI (n2w r, middle)), instruction.ArithI (ArithI.XORI (n2w r, n2w r, bottom))]
        else
          [instruction.ArithI (ArithI.LUI (n2w r, word_extract 31 16 top)),
            instruction.ArithI (ArithI.ORI (n2w r, n2w r, word_extract 15 0 top)),
            instruction.Shift (mips.Shift.DSLL (n2w r, n2w r, n2w 16)),
            instruction.ArithI (ArithI.ORI (n2w r, n2w r, middle)),
            instruction.Shift (mips.Shift.DSLL (n2w r, n2w r, n2w 16)),
            instruction.ArithI (ArithI.ORI (n2w r, n2w r, bottom))]
  | Inst (Arith (Binop bop r1 r2 (Reg r3))) =>
    [instruction.ArithR (mips_bop_r bop (n2w r2, n2w r3, n2w r1))]
  | Inst (Arith (Binop asm.Sub r1 r2 (Imm i))) =>
    [instruction.ArithI (ArithI.DADDIU (n2w r2, n2w r1, word_2comp (w2w (i2w i : word (Fin 64)))))]
  | Inst (Arith (Binop asm.Add r1 r2 (Imm i))) =>
    if asm.Add = Xor ∧ i = -int_of_num 1 then [instruction.ArithR (ArithR.NOR (n2w r2, n2w 0, n2w r1))]
    else [instruction.ArithI (mips_bop_i asm.Add (n2w r2, n2w r1, w2w (i2w i : word (Fin 64))))]
  | Inst (Arith (Binop asm.And r1 r2 (Imm i))) =>
    if asm.And = Xor ∧ i = -int_of_num 1 then [instruction.ArithR (ArithR.NOR (n2w r2, n2w 0, n2w r1))]
    else [instruction.ArithI (mips_bop_i asm.And (n2w r2, n2w r1, w2w (i2w i : word (Fin 64))))]
  | Inst (Arith (Binop asm.Or r1 r2 (Imm i))) =>
    if asm.Or = Xor ∧ i = -int_of_num 1 then [instruction.ArithR (ArithR.NOR (n2w r2, n2w 0, n2w r1))]
    else [instruction.ArithI (mips_bop_i asm.Or (n2w r2, n2w r1, w2w (i2w i : word (Fin 64))))]
  | Inst (Arith (Binop Xor r1 r2 (Imm i))) =>
    if Xor = Xor ∧ i = -int_of_num 1 then [instruction.ArithR (ArithR.NOR (n2w r2, n2w 0, n2w r1))]
    else [instruction.ArithI (mips_bop_i Xor (n2w r2, n2w r1, w2w (i2w i : word (Fin 64))))]
  | Inst (Arith (asm.Shift sh r1 r2 (Imm i))) =>
    let n := Num i;
    if sh = Ror then
      if n < 32 then
        [instruction.Shift (mips.Shift.DSRL (n2w r2, n2w 1, n2w n)),
          instruction.Shift (mips.Shift.DSLL32 (n2w r2, n2w r1, n2w ((32 : Nat) - n))),
          instruction.ArithR (ArithR.OR (n2w r1, n2w 1, n2w r1))]
      else
        if n = 32 then
          [instruction.Shift (mips.Shift.DSRL32 (n2w r2, n2w 1, n2w 0)),
            instruction.Shift (mips.Shift.DSLL32 (n2w r2, n2w r1, n2w 0)),
            instruction.ArithR (ArithR.OR (n2w r1, n2w 1, n2w r1))]
        else
          [instruction.Shift (mips.Shift.DSRL32 (n2w r2, n2w 1, n2w (n - (32 : Nat)))),
            instruction.Shift (mips.Shift.DSLL (n2w r2, n2w r1, n2w ((64 : Nat) - n))),
            instruction.ArithR (ArithR.OR (n2w r1, n2w 1, n2w r1))]
    else
      let (f, n) := if n < 32 then (mips_sh, n) else (mips_sh32, n - (32 : Nat));
      [instruction.Shift (f sh (n2w r2, n2w r1, n2w n))]
  | Inst (Arith (asm.Shift sh r1 r2 (Reg r))) =>
    if sh = Ror then
      [instruction.ArithI (ArithI.ORI (n2w 0, n2w 30, n2w 64)), instruction.ArithR (ArithR.DSUBU (n2w 30, n2w r, n2w 30)),
        instruction.Shift (mips.Shift.DSRLV (n2w r, n2w r2, n2w 1)),
        instruction.Shift (mips.Shift.DSLLV (n2w 30, n2w r2, n2w r1)),
        instruction.ArithR (ArithR.OR (n2w r1, n2w 1, n2w r1))]
    else [instruction.Shift (mips_shv sh (n2w r, n2w r2, n2w r1))]
  | Inst (Arith (asm.Div r1 r2 r3)) =>
    [instruction.MultDiv (MultDiv.DDIV (n2w r2, n2w r3)), instruction.MultDiv (MultDiv.MFLO (n2w r1))]
  | Inst (Arith (LongMul r1 r2 r3 r4)) =>
    [instruction.MultDiv (MultDiv.DMULTU (n2w r3, n2w r4)), instruction.MultDiv (MultDiv.MFHI (n2w r1)),
      instruction.MultDiv (MultDiv.MFLO (n2w r2))]
  | Inst (Arith (LongDiv v0 v1 v2 v3 v4)) => mips_encode_fail
  | Inst (Arith (IMul rd ra rb ro)) =>
    [instruction.MultDiv (MultDiv.DMULT (n2w ra, n2w rb)), instruction.MultDiv (MultDiv.MFLO (n2w rd)),
      instruction.MultDiv (MultDiv.MFHI (n2w ro)), instruction.Shift (mips.Shift.DSRA32 (n2w rd, n2w 1, n2w 31)),
      instruction.ArithR (ArithR.XOR (n2w ro, n2w 1, n2w ro)), instruction.ArithR (ArithR.SLTU (n2w 0, n2w ro, n2w ro))]
  | Inst (Arith (IDiv rq rr ra rb)) =>
    [instruction.MultDiv (MultDiv.DDIV (n2w ra, n2w rb)), instruction.MultDiv (MultDiv.MFLO (n2w rq)),
      instruction.MultDiv (MultDiv.MFHI (n2w rr))]
  | Inst (Arith (AddCarry r1 r2 r3 r4)) =>
    [instruction.ArithR (ArithR.SLTU (n2w 0, n2w r4, n2w 1)), instruction.ArithR (ArithR.DADDU (n2w r2, n2w r3, n2w r1)),
      instruction.ArithR (ArithR.SLTU (n2w r1, n2w r3, n2w r4)),
      instruction.ArithR (ArithR.DADDU (n2w r1, n2w 1, n2w r1)), instruction.ArithR (ArithR.SLTU (n2w r1, n2w 1, n2w 1)),
      instruction.ArithR (ArithR.OR (n2w r4, n2w 1, n2w r4))]
  | Inst (Arith (AddOverflow r1 r2 r3 r4)) =>
    [instruction.ArithR (ArithR.XOR (n2w r2, n2w r3, n2w 1)), instruction.ArithR (ArithR.NOR (n2w 1, n2w 0, n2w 1)),
      instruction.ArithR (ArithR.DADDU (n2w r2, n2w r3, n2w r1)),
      instruction.ArithR (ArithR.XOR (n2w r3, n2w r1, n2w r4)), instruction.ArithR (ArithR.AND (n2w 1, n2w r4, n2w r4)),
      instruction.Shift (mips.Shift.DSRL32 (n2w r4, n2w r4, n2w 31))]
  | Inst (Arith (SubOverflow r1 r2 r3 r4)) =>
    [instruction.ArithR (ArithR.XOR (n2w r2, n2w r3, n2w 1)), instruction.ArithR (ArithR.DSUBU (n2w r2, n2w r3, n2w r1)),
      instruction.ArithR (ArithR.XOR (n2w r3, n2w r1, n2w r4)), instruction.ArithR (ArithR.NOR (n2w r4, n2w 0, n2w r4)),
      instruction.ArithR (ArithR.AND (n2w 1, n2w r4, n2w r4)),
      instruction.Shift (mips.Shift.DSRL32 (n2w r4, n2w r4, n2w 31))]
  | Inst (Mem mop r1 (Addr r2 a)) =>
    let c := (i2w a : word (Fin 64));
    match mips_memop mop with
    | .inl f => [instruction.Load (f (n2w r2, n2w r1, w2w c))]
    | .inr f' => [instruction.Store (f' (n2w r2, n2w r1, w2w c))]
  | Inst (FP (FPLess n d1 d2)) => mips_fp_cmp (n2w 4) n d1 d2
  | Inst (FP (FPLessEqual n d1 d2)) => mips_fp_cmp (n2w 6) n d1 d2
  | Inst (FP (FPEqual n d1 d2)) => mips_fp_cmp (n2w 2) n d1 d2
  | Inst (FP (FPMov d1 d2)) => [instruction.COP1 (COP1.MOV_D (n2w d1, n2w d2))]
  | Inst (FP (FPAbs d1 d2)) => [instruction.COP1 (COP1.ABS_D (n2w d1, n2w d2))]
  | Inst (FP (FPNeg d1 d2)) => [instruction.COP1 (COP1.NEG_D (n2w d1, n2w d2))]
  | Inst (FP (FPSqrt d1 d2)) => [instruction.COP1 (COP1.SQRT_D (n2w d1, n2w d2))]
  | Inst (FP (FPAdd d1 d2 d3)) => [instruction.COP1 (COP1.ADD_D (n2w d1, n2w d2, n2w d3))]
  | Inst (FP (FPSub d1 d2 d3)) => [instruction.COP1 (COP1.SUB_D (n2w d1, n2w d2, n2w d3))]
  | Inst (FP (FPMul d1 d2 d3)) => [instruction.COP1 (COP1.MUL_D (n2w d1, n2w d2, n2w d3))]
  | Inst (FP (FPDiv d1 d2 d3)) => [instruction.COP1 (COP1.DIV_D (n2w d1, n2w d2, n2w d3))]
  | Inst (FP (FPFma d1 d2 d3)) => [instruction.Shift (mips.Shift.SLL (n2w 0, n2w 0, n2w 0))]
  | Inst (FP (FPMovToReg r v5 d)) => [instruction.COP1 (COP1.DMFC1 (n2w r, n2w d))]
  | Inst (FP (FPMovFromReg d r v6)) => [instruction.COP1 (COP1.DMTC1 (n2w r, n2w d))]
  | Inst (FP (FPToInt d1 d2)) => [instruction.COP1 (COP1.CVT_L_D (n2w d1, n2w d2))]
  | Inst (FP (FPFromInt d1 d2)) => [instruction.COP1 (COP1.CVT_D_L (n2w d1, n2w d2))]
  | Jump a =>
    let a := (i2w a : word (Fin 64));
    if word_le (word_add (n2w 18446744073709420544) (n2w 4)) a ∧ word_le a (word_add (n2w 131071) (n2w 4)) then
      [instruction.Branch (Branch.BEQ (n2w 0, n2w 0, word_sub (w2w (word_lsr a 2)) (n2w 1))),
        instruction.Shift (mips.Shift.SLL (n2w 0, n2w 0, n2w 0))]
    else
      let b := word_sub a (n2w 12);
      [instruction.ArithI (ArithI.ORI (n2w 31, n2w 30, n2w 0)), instruction.Branch (Branch.BLTZAL (n2w 0, n2w 0)),
        instruction.ArithI (ArithI.LUI (n2w 1, word_extract 31 16 b)),
        instruction.ArithI (ArithI.ORI (n2w 1, n2w 1, word_extract 15 0 b)),
        instruction.ArithR (ArithR.DADDU (n2w 31, n2w 1, n2w 1)), instruction.Branch (Branch.JR (n2w 1)),
        instruction.ArithI (ArithI.ORI (n2w 30, n2w 31, n2w 0))]
  | JumpCmp c r1 (Reg r2) a =>
    let a := (i2w a : word (Fin 64));
    let b := (word_sub (w2w (word_lsr a 2)) (n2w 2) : word (Fin 16));
    match mips_cmp c with
    | (v, f2) =>
      match v with
      | none =>
        [instruction.Branch (f2 (n2w r1, n2w r2, word_add b (n2w 1))),
          instruction.Shift (mips.Shift.SLL (n2w 0, n2w 0, n2w 0))]
      | some v2 =>
        match v2 with
        | (f1, _) =>
          [instruction.ArithR (f1 (n2w r1, n2w r2, n2w 1)), instruction.Branch (f2 (n2w 1, n2w 0, b)),
            instruction.Shift (mips.Shift.SLL (n2w 0, n2w 0, n2w 0))]
  | JumpCmp c r (Imm i) a =>
    let a := (i2w a : word (Fin 64));
    let b := (word_sub (w2w (word_lsr a 2)) (n2w 2) : word (Fin 16));
    match mips_cmp c with
    | (v, f2) =>
      match v with
      | none =>
        [instruction.ArithI (ArithI.DADDIU (n2w 0, n2w 1, w2w (i2w i : word (Fin 64)))),
          instruction.Branch (f2 (n2w r, n2w 1, b)), instruction.Shift (mips.Shift.SLL (n2w 0, n2w 0, n2w 0))]
      | some v2 =>
        match v2 with
        | (_, f1) =>
          [instruction.ArithI (f1 (n2w r, n2w 1, w2w (i2w i : word (Fin 64)))), instruction.Branch (f2 (n2w 1, n2w 0, b)),
            instruction.Shift (mips.Shift.SLL (n2w 0, n2w 0, n2w 0))]
  | Call a =>
    let a := (i2w a : word (Fin 64));
    if word_le (word_add (n2w 18446744073709420544) (n2w 4)) a ∧ word_le a (word_add (n2w 131071) (n2w 4)) then
      [instruction.Branch (Branch.BGEZAL (n2w 0, word_sub (w2w (word_lsr a 2)) (n2w 1))),
        instruction.Shift (mips.Shift.SLL (n2w 0, n2w 0, n2w 0))]
    else
      let b := word_sub a (n2w 8);
      [instruction.Branch (Branch.BLTZAL (n2w 0, n2w 0)), instruction.ArithI (ArithI.LUI (n2w 1, word_extract 31 16 b)),
        instruction.ArithI (ArithI.ORI (n2w 1, n2w 1, word_extract 15 0 b)),
        instruction.ArithR (ArithR.DADDU (n2w 31, n2w 1, n2w 1)), instruction.Branch (Branch.JALR (n2w 1, n2w 31)),
        instruction.Shift (mips.Shift.SLL (n2w 0, n2w 0, n2w 0))]
  | JumpReg r =>
    [instruction.Branch (Branch.JR (n2w r)), instruction.Shift (mips.Shift.SLL (n2w 0, n2w 0, n2w 0))]
  | Loc r i =>
    let i := (i2w i : word (Fin 64));
    if r = 31 then
      if word_le (word_add (n2w 18446744073709518848) (n2w 8)) i ∧ word_le i (word_add (n2w 32767) (n2w 8)) then
        [instruction.Branch (Branch.BLTZAL (n2w 0, n2w 0)),
          instruction.ArithI (ArithI.DADDIU (n2w 31, n2w r, w2w (word_sub i (n2w 8))))]
      else
        let b := word_sub i (n2w 8);
        [instruction.Branch (Branch.BLTZAL (n2w 0, n2w 0)), instruction.ArithI (ArithI.LUI (n2w 1, word_extract 31 16 b)),
          instruction.ArithI (ArithI.ORI (n2w 1, n2w 1, word_extract 15 0 b)),
          instruction.ArithR (ArithR.DADDU (n2w 1, n2w 31, n2w r))]
    else
      if word_le (word_add (n2w 18446744073709518848) (n2w 12)) i ∧ word_le i (word_add (n2w 32767) (n2w 12)) then
        [instruction.ArithI (ArithI.ORI (n2w 31, n2w 1, n2w 0)), instruction.Branch (Branch.BLTZAL (n2w 0, n2w 0)),
          instruction.ArithI (ArithI.DADDIU (n2w 31, n2w r, w2w (word_sub i (n2w 12)))),
          instruction.ArithI (ArithI.ORI (n2w 1, n2w 31, n2w 0))]
      else
        let b := word_sub i (n2w 12);
        [instruction.ArithI (ArithI.ORI (n2w 31, n2w 1, n2w 0)), instruction.Branch (Branch.BLTZAL (n2w 0, n2w 0)),
          instruction.ArithI (ArithI.LUI (n2w r, word_extract 31 16 b)),
          instruction.ArithI (ArithI.ORI (n2w r, n2w r, word_extract 15 0 b)),
          instruction.ArithR (ArithR.DADDU (n2w r, n2w 31, n2w r)),
          instruction.ArithI (ArithI.ORI (n2w 1, n2w 31, n2w 0))]

/- HOL4: mips_enc = flip LIST_BIND mips_encode ∘ mips_ast -/
def mips_enc : asm → List (word (Fin 8)) := C LIST_BIND mips_encode ∘ mips_ast

/- HOL4: mips_config =
  <|ISA := MIPS; encode := mips_enc; reg_count := 32; fp_reg_count := 0; avoid_regs := [0; 1; 25; 26; 27; 28; 29; 30];
    link_reg := SOME 31; two_reg_arith := F; big_endian := T;
    valid_imm :=
      (λb i.
         if b ∈ {INL And; INL Or; INL Xor; INR Test; INR NotTest} then 0 ≤ i ∧ i ≤ 65535
         else (if b = INL Sub then -32768 < i else -32768 ≤ i) ∧ i ≤ 32767); addr_offset := (-32768,32767);
    hw_offset := (-32768,32767); byte_offset := (-32768,32767); jump_offset := (-2147483636,2147483655);
    cjump_offset := (-131064,131075); loc_offset := (-2147483636,2147483655); code_alignment := 2|> -/
def mips_config : asm_config :=
  {
    code_alignment := 2, loc_offset := (-int_of_num 2147483636, int_of_num 2147483655),
    cjump_offset := (-int_of_num 131064, int_of_num 131075),
    jump_offset := (-int_of_num 2147483636, int_of_num 2147483655),
    byte_offset := (-int_of_num 32768, int_of_num 32767), hw_offset := (-int_of_num 32768, int_of_num 32767),
    addr_offset := (-int_of_num 32768, int_of_num 32767),
    valid_imm := fun b i =>
      if
          IN b
            (INSERT (Sum.inl asm.And)
              (INSERT (Sum.inl asm.Or)
                (INSERT (Sum.inl Xor) (INSERT (Sum.inr Test) (INSERT (Sum.inr NotTest) EMPTY))))) then
        int_of_num 0 ≤ i ∧ i ≤ int_of_num 65535
      else (if b = Sum.inl asm.Sub then -int_of_num 32768 < i else -int_of_num 32768 ≤ i) ∧ i ≤ int_of_num 32767,
    big_endian := True, two_reg_arith := False, link_reg := some 31, avoid_regs := [0, 1, 25, 26, 27, 28, 29, 30],
    fp_reg_count := 0, reg_count := 32, encode := mips_enc, ISA := MIPS : asm_config }

/- HOL4: ∀d s.
    mips_proj d s =
    (s.CP0.Config,s.CP0.Status.RE,s.CP0.Status.CU1,s.fcsr.ABS2008,s.fcsr.FS,s.fcsr.RM,s.fcsr.FCC,s.exceptionSignalled,
     s.BranchDelay,s.BranchTo,s.exception,s.gpr,s.lo,s.hi,s.FGR,fun2set (s.MEM,d),s.PC) -/
def mips_proj (d : word (Fin 64) → Prop) (s : mips_state) : ConfigRegister ×
  Prop ×
    Prop ×
      Prop ×
        Prop ×
          word (Fin 2) ×
            word (Fin 8) ×
              Prop ×
                Option (Option (word (Fin 64))) ×
                  Option (Prop × word (Fin 64)) ×
                    exception ×
                      (word (Fin 5) → word (Fin 64)) ×
                        Option (word (Fin 64)) ×
                          Option (word (Fin 64)) ×
                            (word (Fin 5) → word (Fin 64)) × (word (Fin 64) × word (Fin 8) → Prop) × word (Fin 64) :=
  (CP0.Config (mips_state.CP0 s), StatusRegister.RE (CP0.Status (mips_state.CP0 s)),
    StatusRegister.CU1 (CP0.Status (mips_state.CP0 s)), FCSR.ABS2008 (mips_state.fcsr s), FCSR.FS (mips_state.fcsr s),
    FCSR.RM (mips_state.fcsr s), FCSR.FCC (mips_state.fcsr s), mips_state.exceptionSignalled s,
    mips_state.BranchDelay s, mips_state.BranchTo s, mips_state.exception s, mips_state.gpr s, mips_state.lo s,
    mips_state.hi s, mips_state.FGR s, fun2set (mips_state.MEM s, d), mips_state.PC s)

/- HOL4: mips_target =
  <|next := mips_next; config := mips_config; get_pc := mips_state_PC; get_reg := (λs. s.gpr ∘ n2w);
    get_fp_reg := (λs. s.FGR ∘ n2w); get_byte := mips_state_MEM; state_ok := mips_ok; proj := mips_proj|> -/
def mips_target : target (Fin 64) mips_state
  (ConfigRegister ×
    Prop ×
      Prop ×
        Prop ×
          Prop ×
            word (Fin 2) ×
              word (Fin 8) ×
                Prop ×
                  Option (Option (word (Fin 64))) ×
                    Option (Prop × word (Fin 64)) ×
                      exception ×
                        (word (Fin 5) → word (Fin 64)) ×
                          Option (word (Fin 64)) ×
                            Option (word (Fin 64)) ×
                              (word (Fin 5) → word (Fin 64)) × (word (Fin 64) × word (Fin 8) → Prop) × word (Fin 64)) :=
  target.next_fupd (K mips_next)
    (target.config_fupd (K mips_config)
      (target.get_pc_fupd (K mips_state.PC)
        (target.get_reg_fupd (K fun s => mips_state.gpr s ∘ n2w)
          (target.get_fp_reg_fupd (K fun s => mips_state.FGR s ∘ n2w)
            (target.get_byte_fupd (K mips_state.MEM)
              (target.state_ok_fupd (K mips_ok)
                (target.proj_fupd
                  (K mips_proj :
                    ((word (Fin 64) → Prop) →
                        mips_state →
                          ConfigRegister ×
                            Prop ×
                              Prop ×
                                Prop ×
                                  Prop ×
                                    word (Fin 2) ×
                                      word (Fin 8) ×
                                        Prop ×
                                          Option (Option (word (Fin 64))) ×
                                            Option (Prop × word (Fin 64)) ×
                                              exception ×
                                                (word (Fin 5) → word (Fin 64)) ×
                                                  Option (word (Fin 64)) ×
                                                    Option (word (Fin 64)) ×
                                                      (word (Fin 5) → word (Fin 64)) ×
                                                        (word (Fin 64) × word (Fin 8) → Prop) × word (Fin 64)) →
                      (word (Fin 64) → Prop) →
                        mips_state →
                          ConfigRegister ×
                            Prop ×
                              Prop ×
                                Prop ×
                                  Prop ×
                                    word (Fin 2) ×
                                      word (Fin 8) ×
                                        Prop ×
                                          Option (Option (word (Fin 64))) ×
                                            Option (Prop × word (Fin 64)) ×
                                              exception ×
                                                (word (Fin 5) → word (Fin 64)) ×
                                                  Option (word (Fin 64)) ×
                                                    Option (word (Fin 64)) ×
                                                      (word (Fin 5) → word (Fin 64)) ×
                                                        (word (Fin 64) × word (Fin 8) → Prop) × word (Fin 64))
                  ARB)))))))

/- HOL4: ∀n. mips_reg_ok n ⇔ ¬MEM n mips_config.avoid_regs -/
def mips_reg_ok (n : Nat) : Prop := ¬MEM n (asm_config.avoid_regs mips_config)

end mips_target

namespace mips_target
open HOL
open asm (AddCarry AddOverflow Addr Arith Binop Call Const FP FPAbs FPAdd FPDiv FPEqual FPFma FPFromInt FPLess FPLessEqual FPMov FPMovFromReg FPMovToReg FPMul FPNeg FPSqrt FPSub FPToInt IDiv IMul Imm Inst Jump JumpCmp JumpReg Load Load16 Load32 Load8 Loc LongDiv LongMul MIPS Mem NotTest Reg Shift Skip Store Store16 Store32 Store8 SubOverflow Test Xor addr arch_width arch_width_bits arch_wordsize architecture arith asm asm_config asm_ok binop cmp fp inst memop reg_imm)
open ast (Lsl shift)

/- HOL4: ∀n. n ≠ 0 ∧ n ≠ 1 ∧ n ≠ 25 ∧ n ≠ 26 ∧ n ≠ 27 ∧ n ≠ 28 ∧ n ≠ 29 ∧ n ≠ 30 ⇔ mips_reg_ok n -/
theorem mips_reg_ok_thm (n : Nat) :
    (¬n = 0 ∧ ¬n = 1 ∧ ¬n = 25 ∧ ¬n = 26 ∧ ¬n = 27 ∧ ¬n = 28 ∧ ¬n = 29 ∧ ¬n = 30) = mips_reg_ok n := by
  simp [mips_reg_ok, mips_config, MEM, not_or]

/- HOL4: mips_config.ISA = MIPS ∧ mips_config.encode = mips_enc ∧ (mips_config.big_endian ⇔ T) ∧
  mips_config.code_alignment = 2 ∧ mips_config.link_reg = SOME 31 ∧
  mips_config.avoid_regs = [0; 1; 25; 26; 27; 28; 29; 30] ∧ mips_config.reg_count = 32 ∧ mips_config.fp_reg_count = 0 ∧
  (mips_config.two_reg_arith ⇔ F) ∧
  mips_config.valid_imm =
  (λb i.
     if b ∈ {INL And; INL Or; INL Xor; INR Test; INR NotTest} then 0 ≤ i ∧ i ≤ 65535
     else (if b = INL Sub then -32768 < i else -32768 ≤ i) ∧ i ≤ 32767) ∧ mips_config.addr_offset = (-32768,32767) ∧
  mips_config.hw_offset = (-32768,32767) ∧ mips_config.byte_offset = (-32768,32767) ∧
  mips_config.jump_offset = (-2147483636,2147483655) ∧ mips_config.cjump_offset = (-131064,131075) ∧
  mips_config.loc_offset = (-2147483636,2147483655) -/
theorem mips_config_thm :
    asm_config.ISA mips_config = MIPS ∧
      asm_config.encode mips_config = mips_enc ∧
        asm_config.big_endian mips_config = True ∧
          asm_config.code_alignment mips_config = 2 ∧
            asm_config.link_reg mips_config = some 31 ∧
              asm_config.avoid_regs mips_config = [0, 1, 25, 26, 27, 28, 29, 30] ∧
                asm_config.reg_count mips_config = 32 ∧
                  asm_config.fp_reg_count mips_config = 0 ∧
                    asm_config.two_reg_arith mips_config = False ∧
                      (asm_config.valid_imm mips_config = fun b i =>
                          if
                              IN b
                                (INSERT (Sum.inl asm.And)
                                  (INSERT (Sum.inl asm.Or)
                                    (INSERT (Sum.inl Xor) (INSERT (Sum.inr Test) (INSERT (Sum.inr NotTest) EMPTY))))) then
                            int_of_num 0 ≤ i ∧ i ≤ int_of_num 65535
                          else
                            (if b = Sum.inl asm.Sub then -int_of_num 32768 < i else -int_of_num 32768 ≤ i) ∧
                              i ≤ int_of_num 32767) ∧
                        asm_config.addr_offset mips_config = (-int_of_num 32768, int_of_num 32767) ∧
                          asm_config.hw_offset mips_config = (-int_of_num 32768, int_of_num 32767) ∧
                            asm_config.byte_offset mips_config = (-int_of_num 32768, int_of_num 32767) ∧
                              asm_config.jump_offset mips_config = (-int_of_num 2147483636, int_of_num 2147483655) ∧
                                asm_config.cjump_offset mips_config = (-int_of_num 131064, int_of_num 131075) ∧
                                  asm_config.loc_offset mips_config = (-int_of_num 2147483636, int_of_num 2147483655) := by
  simp [mips_config]

/- HOL4: (asm_ok (Inst Skip) mips_config ⇔ T) ∧ (asm_ok (Inst (Const r w)) mips_config ⇔ r < 32 ∧ mips_reg_ok r) ∧
  (asm_ok (Inst (Arith (Binop b r1 r2 (Reg r3)))) mips_config ⇔
   (r1 < 32 ∧ mips_reg_ok r1) ∧ (r2 < 32 ∧ mips_reg_ok r2) ∧ r3 < 32 ∧ mips_reg_ok r3) ∧
  (asm_ok (Inst (Arith (Binop b r1 r2 (Imm w)))) mips_config ⇔
   (r1 < 32 ∧ mips_reg_ok r1) ∧ (r2 < 32 ∧ mips_reg_ok r2) ∧
   (b = Xor ∧ w = -1 ∨
    if b = And ∨ b = Or ∨ b = Xor then 0 ≤ w ∧ w ≤ 65535 else (if b = Sub then -32768 < w else -32768 ≤ w) ∧ w ≤ 32767)) ∧
  (asm_ok (Inst (Arith (Shift s r1 r2 n))) mips_config ⇔
   (r1 < 32 ∧ mips_reg_ok r1) ∧ (r2 < 32 ∧ mips_reg_ok r2) ∧
   case n of
     Reg r => r < 32 ∧ mips_reg_ok r
   | Imm i => (i = 0 ⇒ s = Lsl) ∧ 0 ≤ i ∧ i < &arch_width_bits (arch_wordsize MIPS)) ∧
  (asm_ok (Inst (Arith (Div r1 r2 r3))) mips_config ⇔
   (r1 < 32 ∧ mips_reg_ok r1) ∧ (r2 < 32 ∧ mips_reg_ok r2) ∧ r3 < 32 ∧ mips_reg_ok r3) ∧
  (asm_ok (Inst (Arith (LongMul r1 r2 r3 r4))) mips_config ⇔
   (r1 < 32 ∧ mips_reg_ok r1) ∧ (r2 < 32 ∧ mips_reg_ok r2) ∧ (r3 < 32 ∧ mips_reg_ok r3) ∧ r4 < 32 ∧ mips_reg_ok r4) ∧
  (asm_ok (Inst (Arith (LongDiv r1 r2 r3 r4 r5))) mips_config ⇔ F) ∧
  (asm_ok (Inst (Arith (AddCarry r1 r2 r3 r4))) mips_config ⇔
   (r1 < 32 ∧ mips_reg_ok r1) ∧ (r2 < 32 ∧ mips_reg_ok r2) ∧ (r3 < 32 ∧ mips_reg_ok r3) ∧ (r4 < 32 ∧ mips_reg_ok r4) ∧
   r1 ≠ r3 ∧ r1 ≠ r4) ∧
  (asm_ok (Inst (Arith (AddOverflow r1 r2 r3 r4))) mips_config ⇔
   (r1 < 32 ∧ mips_reg_ok r1) ∧ (r2 < 32 ∧ mips_reg_ok r2) ∧ (r3 < 32 ∧ mips_reg_ok r3) ∧ (r4 < 32 ∧ mips_reg_ok r4) ∧
   r1 ≠ r3) ∧
  (asm_ok (Inst (Arith (SubOverflow r1 r2 r3 r4))) mips_config ⇔
   (r1 < 32 ∧ mips_reg_ok r1) ∧ (r2 < 32 ∧ mips_reg_ok r2) ∧ (r3 < 32 ∧ mips_reg_ok r3) ∧ (r4 < 32 ∧ mips_reg_ok r4) ∧
   r1 ≠ r3) ∧
  (asm_ok (Inst (Arith (IMul rd ra rb ro))) mips_config ⇔
   (rd < 32 ∧ mips_reg_ok rd) ∧ (ra < 32 ∧ mips_reg_ok ra) ∧ (rb < 32 ∧ mips_reg_ok rb) ∧ (ro < 32 ∧ mips_reg_ok ro) ∧
   rd ≠ ro) ∧
  (asm_ok (Inst (Arith (IDiv rq rr ra rb))) mips_config ⇔
   (rq < 32 ∧ mips_reg_ok rq) ∧ (rr < 32 ∧ mips_reg_ok rr) ∧ (ra < 32 ∧ mips_reg_ok ra) ∧ (rb < 32 ∧ mips_reg_ok rb) ∧
   rq ≠ rr) ∧
  (asm_ok (Inst (Mem Load r1 (Addr r2 w))) mips_config ⇔
   (r1 < 32 ∧ mips_reg_ok r1) ∧ (r2 < 32 ∧ mips_reg_ok r2) ∧ -32768 ≤ w ∧ w ≤ 32767) ∧
  (asm_ok (Inst (Mem Load8 r1 (Addr r2 w))) mips_config ⇔
   (r1 < 32 ∧ mips_reg_ok r1) ∧ (r2 < 32 ∧ mips_reg_ok r2) ∧ -32768 ≤ w ∧ w ≤ 32767) ∧
  (asm_ok (Inst (Mem Load16 r1 (Addr r2 w))) mips_config ⇔
   (r1 < 32 ∧ mips_reg_ok r1) ∧ (r2 < 32 ∧ mips_reg_ok r2) ∧ -32768 ≤ w ∧ w ≤ 32767) ∧
  (asm_ok (Inst (Mem Load32 r1 (Addr r2 w))) mips_config ⇔
   (r1 < 32 ∧ mips_reg_ok r1) ∧ (r2 < 32 ∧ mips_reg_ok r2) ∧ -32768 ≤ w ∧ w ≤ 32767) ∧
  (asm_ok (Inst (Mem Store r1 (Addr r2 w))) mips_config ⇔
   (r1 < 32 ∧ mips_reg_ok r1) ∧ (r2 < 32 ∧ mips_reg_ok r2) ∧ -32768 ≤ w ∧ w ≤ 32767) ∧
  (asm_ok (Inst (Mem Store8 r1 (Addr r2 w))) mips_config ⇔
   (r1 < 32 ∧ mips_reg_ok r1) ∧ (r2 < 32 ∧ mips_reg_ok r2) ∧ -32768 ≤ w ∧ w ≤ 32767) ∧
  (asm_ok (Inst (Mem Store16 r1 (Addr r2 w))) mips_config ⇔
   (r1 < 32 ∧ mips_reg_ok r1) ∧ (r2 < 32 ∧ mips_reg_ok r2) ∧ -32768 ≤ w ∧ w ≤ 32767) ∧
  (asm_ok (Inst (Mem Store32 r1 (Addr r2 w))) mips_config ⇔
   (r1 < 32 ∧ mips_reg_ok r1) ∧ (r2 < 32 ∧ mips_reg_ok r2) ∧ -32768 ≤ w ∧ w ≤ 32767) ∧
  (asm_ok (Inst (FP (FPLess r d1 d2))) mips_config ⇔ F) ∧ (asm_ok (Inst (FP (FPLessEqual r d1 d2))) mips_config ⇔ F) ∧
  (asm_ok (Inst (FP (FPEqual r d1 d2))) mips_config ⇔ F) ∧ (asm_ok (Inst (FP (FPMov d1 d2))) mips_config ⇔ F) ∧
  (asm_ok (Inst (FP (FPMovToReg r1 r2 d))) mips_config ⇔ F) ∧
  (asm_ok (Inst (FP (FPMovFromReg d r1 r2))) mips_config ⇔ F) ∧ (asm_ok (Inst (FP (FPToInt r d))) mips_config ⇔ F) ∧
  (asm_ok (Inst (FP (FPFromInt d r))) mips_config ⇔ F) ∧ (asm_ok (Inst (FP (FPAbs d1 d2))) mips_config ⇔ F) ∧
  (asm_ok (Inst (FP (FPNeg d1 d2))) mips_config ⇔ F) ∧ (asm_ok (Inst (FP (FPSqrt d1 d2))) mips_config ⇔ F) ∧
  (asm_ok (Inst (FP (FPAdd d1 d2 d3))) mips_config ⇔ F) ∧ (asm_ok (Inst (FP (FPSub d1 d2 d3))) mips_config ⇔ F) ∧
  (asm_ok (Inst (FP (FPMul d1 d2 d3))) mips_config ⇔ F) ∧ (asm_ok (Inst (FP (FPDiv d1 d2 d3))) mips_config ⇔ F) ∧
  (asm_ok (Inst (FP (FPFma d1 d2 d3))) mips_config ⇔ F) ∧
  (asm_ok (Jump w) mips_config ⇔ -2147483636 ≤ w ∧ w ≤ 2147483655 ∧ 4 int_divides w) ∧
  (asm_ok (JumpCmp x r1 (Reg r2) w) mips_config ⇔
   (-131064 ≤ w ∧ w ≤ 131075 ∧ 4 int_divides w) ∧ (r1 < 32 ∧ mips_reg_ok r1) ∧ r2 < 32 ∧ mips_reg_ok r2) ∧
  (asm_ok (JumpCmp x r1 (Imm i) w) mips_config ⇔
   (-131064 ≤ w ∧ w ≤ 131075 ∧ 4 int_divides w) ∧ (r1 < 32 ∧ mips_reg_ok r1) ∧
   if x = Test ∨ x = NotTest then 0 ≤ i ∧ i ≤ 65535 else -32768 ≤ i ∧ i ≤ 32767) ∧
  (asm_ok (Call r) mips_config ⇔ mips_reg_ok 31 ∧ -2147483636 ≤ r ∧ r ≤ 2147483655 ∧ 4 int_divides r) ∧
  (asm_ok (JumpReg r) mips_config ⇔ r < 32 ∧ mips_reg_ok r) ∧
  (asm_ok (Loc r w) mips_config ⇔ (r < 32 ∧ mips_reg_ok r) ∧ -2147483636 ≤ w ∧ w ≤ 2147483655 ∧ 4 int_divides w) -/
theorem mips_asm_ok (r : Nat) (w : Int) (b : binop) (r1 : Nat) (r2 : Nat) (r3 : Nat) (s : shift) (n : reg_imm) (r4 : Nat) (r5 : Nat) (rd : Nat) (ra : Nat) (rb : Nat) (ro : Nat) (rq : Nat) (rr : Nat) (d1 : Nat) (d2 : Nat) (d : Nat) (d3 : Nat) (x : cmp) (i : Int) :
    ∀ (r_1 : Int),
      asm_ok (Inst Skip) mips_config = True ∧
        asm_ok (Inst (Const r w)) mips_config = (r < 32 ∧ mips_reg_ok r) ∧
          asm_ok (Inst (Arith (Binop b r1 r2 (Reg r3)))) mips_config =
              ((r1 < 32 ∧ mips_reg_ok r1) ∧ (r2 < 32 ∧ mips_reg_ok r2) ∧ r3 < 32 ∧ mips_reg_ok r3) ∧
            asm_ok (Inst (Arith (Binop b r1 r2 (Imm w)))) mips_config =
                ((r1 < 32 ∧ mips_reg_ok r1) ∧
                  (r2 < 32 ∧ mips_reg_ok r2) ∧
                    (b = Xor ∧ w = -int_of_num 1 ∨
                      if b = asm.And ∨ b = asm.Or ∨ b = Xor then int_of_num 0 ≤ w ∧ w ≤ int_of_num 65535
                      else
                        (if b = asm.Sub then -int_of_num 32768 < w else -int_of_num 32768 ≤ w) ∧ w ≤ int_of_num 32767)) ∧
              asm_ok (Inst (Arith (Shift s r1 r2 n))) mips_config =
                  ((r1 < 32 ∧ mips_reg_ok r1) ∧
                    (r2 < 32 ∧ mips_reg_ok r2) ∧
                      match n with
                      | .Reg r => r < 32 ∧ mips_reg_ok r
                      | .Imm i =>
                        (i = int_of_num 0 → s = Lsl) ∧
                          int_of_num 0 ≤ i ∧ i < int_of_num (arch_width_bits (arch_wordsize MIPS))) ∧
                asm_ok (Inst (Arith (asm.Div r1 r2 r3))) mips_config =
                    ((r1 < 32 ∧ mips_reg_ok r1) ∧ (r2 < 32 ∧ mips_reg_ok r2) ∧ r3 < 32 ∧ mips_reg_ok r3) ∧
                  asm_ok (Inst (Arith (LongMul r1 r2 r3 r4))) mips_config =
                      ((r1 < 32 ∧ mips_reg_ok r1) ∧
                        (r2 < 32 ∧ mips_reg_ok r2) ∧ (r3 < 32 ∧ mips_reg_ok r3) ∧ r4 < 32 ∧ mips_reg_ok r4) ∧
                    asm_ok (Inst (Arith (LongDiv r1 r2 r3 r4 r5))) mips_config = False ∧
                      asm_ok (Inst (Arith (AddCarry r1 r2 r3 r4))) mips_config =
                          ((r1 < 32 ∧ mips_reg_ok r1) ∧
                            (r2 < 32 ∧ mips_reg_ok r2) ∧
                              (r3 < 32 ∧ mips_reg_ok r3) ∧ (r4 < 32 ∧ mips_reg_ok r4) ∧ ¬r1 = r3 ∧ ¬r1 = r4) ∧
                        asm_ok (Inst (Arith (AddOverflow r1 r2 r3 r4))) mips_config =
                            ((r1 < 32 ∧ mips_reg_ok r1) ∧
                              (r2 < 32 ∧ mips_reg_ok r2) ∧
                                (r3 < 32 ∧ mips_reg_ok r3) ∧ (r4 < 32 ∧ mips_reg_ok r4) ∧ ¬r1 = r3) ∧
                          asm_ok (Inst (Arith (SubOverflow r1 r2 r3 r4))) mips_config =
                              ((r1 < 32 ∧ mips_reg_ok r1) ∧
                                (r2 < 32 ∧ mips_reg_ok r2) ∧
                                  (r3 < 32 ∧ mips_reg_ok r3) ∧ (r4 < 32 ∧ mips_reg_ok r4) ∧ ¬r1 = r3) ∧
                            asm_ok (Inst (Arith (IMul rd ra rb ro))) mips_config =
                                ((rd < 32 ∧ mips_reg_ok rd) ∧
                                  (ra < 32 ∧ mips_reg_ok ra) ∧
                                    (rb < 32 ∧ mips_reg_ok rb) ∧ (ro < 32 ∧ mips_reg_ok ro) ∧ ¬rd = ro) ∧
                              asm_ok (Inst (Arith (IDiv rq rr ra rb))) mips_config =
                                  ((rq < 32 ∧ mips_reg_ok rq) ∧
                                    (rr < 32 ∧ mips_reg_ok rr) ∧
                                      (ra < 32 ∧ mips_reg_ok ra) ∧ (rb < 32 ∧ mips_reg_ok rb) ∧ ¬rq = rr) ∧
                                asm_ok (Inst (Mem Load r1 (Addr r2 w))) mips_config =
                                    ((r1 < 32 ∧ mips_reg_ok r1) ∧
                                      (r2 < 32 ∧ mips_reg_ok r2) ∧ -int_of_num 32768 ≤ w ∧ w ≤ int_of_num 32767) ∧
                                  asm_ok (Inst (Mem Load8 r1 (Addr r2 w))) mips_config =
                                      ((r1 < 32 ∧ mips_reg_ok r1) ∧
                                        (r2 < 32 ∧ mips_reg_ok r2) ∧ -int_of_num 32768 ≤ w ∧ w ≤ int_of_num 32767) ∧
                                    asm_ok (Inst (Mem Load16 r1 (Addr r2 w))) mips_config =
                                        ((r1 < 32 ∧ mips_reg_ok r1) ∧
                                          (r2 < 32 ∧ mips_reg_ok r2) ∧ -int_of_num 32768 ≤ w ∧ w ≤ int_of_num 32767) ∧
                                      asm_ok (Inst (Mem Load32 r1 (Addr r2 w))) mips_config =
                                          ((r1 < 32 ∧ mips_reg_ok r1) ∧
                                            (r2 < 32 ∧ mips_reg_ok r2) ∧ -int_of_num 32768 ≤ w ∧ w ≤ int_of_num 32767) ∧
                                        asm_ok (Inst (Mem Store r1 (Addr r2 w))) mips_config =
                                            ((r1 < 32 ∧ mips_reg_ok r1) ∧
                                              (r2 < 32 ∧ mips_reg_ok r2) ∧ -int_of_num 32768 ≤ w ∧ w ≤ int_of_num 32767) ∧
                                          asm_ok (Inst (Mem Store8 r1 (Addr r2 w))) mips_config =
                                              ((r1 < 32 ∧ mips_reg_ok r1) ∧
                                                (r2 < 32 ∧ mips_reg_ok r2) ∧
                                                  -int_of_num 32768 ≤ w ∧ w ≤ int_of_num 32767) ∧
                                            asm_ok (Inst (Mem Store16 r1 (Addr r2 w))) mips_config =
                                                ((r1 < 32 ∧ mips_reg_ok r1) ∧
                                                  (r2 < 32 ∧ mips_reg_ok r2) ∧
                                                    -int_of_num 32768 ≤ w ∧ w ≤ int_of_num 32767) ∧
                                              asm_ok (Inst (Mem Store32 r1 (Addr r2 w))) mips_config =
                                                  ((r1 < 32 ∧ mips_reg_ok r1) ∧
                                                    (r2 < 32 ∧ mips_reg_ok r2) ∧
                                                      -int_of_num 32768 ≤ w ∧ w ≤ int_of_num 32767) ∧
                                                asm_ok (Inst (FP (FPLess r d1 d2))) mips_config = False ∧
                                                  asm_ok (Inst (FP (FPLessEqual r d1 d2))) mips_config = False ∧
                                                    asm_ok (Inst (FP (FPEqual r d1 d2))) mips_config = False ∧
                                                      asm_ok (Inst (FP (FPMov d1 d2))) mips_config = False ∧
                                                        asm_ok (Inst (FP (FPMovToReg r1 r2 d))) mips_config = False ∧
                                                          asm_ok (Inst (FP (FPMovFromReg d r1 r2))) mips_config = False ∧
                                                            asm_ok (Inst (FP (FPToInt r d))) mips_config = False ∧
                                                              asm_ok (Inst (FP (FPFromInt d r))) mips_config = False ∧
                                                                asm_ok (Inst (FP (FPAbs d1 d2))) mips_config = False ∧
                                                                  asm_ok (Inst (FP (FPNeg d1 d2))) mips_config = False ∧
                                                                    asm_ok (Inst (FP (FPSqrt d1 d2))) mips_config =
                                                                        False ∧
                                                                      asm_ok (Inst (FP (FPAdd d1 d2 d3))) mips_config =
                                                                          False ∧
                                                                        asm_ok (Inst (FP (FPSub d1 d2 d3))) mips_config =
                                                                            False ∧
                                                                          asm_ok (Inst (FP (FPMul d1 d2 d3)))
                                                                                mips_config =
                                                                              False ∧
                                                                            asm_ok (Inst (FP (FPDiv d1 d2 d3)))
                                                                                  mips_config =
                                                                                False ∧
                                                                              asm_ok (Inst (FP (FPFma d1 d2 d3)))
                                                                                    mips_config =
                                                                                  False ∧
                                                                                asm_ok (Jump w) mips_config =
                                                                                    (-int_of_num 2147483636 ≤ w ∧
                                                                                      w ≤ int_of_num 2147483655 ∧
                                                                                        int_divides (int_of_num 4) w) ∧
                                                                                  asm_ok (JumpCmp x r1 (Reg r2) w)
                                                                                        mips_config =
                                                                                      ((-int_of_num 131064 ≤ w ∧
                                                                                          w ≤ int_of_num 131075 ∧
                                                                                            int_divides (int_of_num 4)
                                                                                              w) ∧
                                                                                        (r1 < 32 ∧ mips_reg_ok r1) ∧
                                                                                          r2 < 32 ∧ mips_reg_ok r2) ∧
                                                                                    asm_ok (JumpCmp x r1 (Imm i) w)
                                                                                          mips_config =
                                                                                        ((-int_of_num 131064 ≤ w ∧
                                                                                            w ≤ int_of_num 131075 ∧
                                                                                              int_divides (int_of_num 4)
                                                                                                w) ∧
                                                                                          (r1 < 32 ∧ mips_reg_ok r1) ∧
                                                                                            if x = Test ∨ x = NotTest then
                                                                                              int_of_num 0 ≤ i ∧
                                                                                                i ≤ int_of_num 65535
                                                                                            else
                                                                                              -int_of_num 32768 ≤ i ∧
                                                                                                i ≤ int_of_num 32767) ∧
                                                                                      asm_ok (Call r_1) mips_config =
                                                                                          (mips_reg_ok 31 ∧
                                                                                            -int_of_num 2147483636 ≤ r_1 ∧
                                                                                              r_1 ≤
                                                                                                  int_of_num 2147483655 ∧
                                                                                                int_divides (int_of_num 4)
                                                                                                  r_1) ∧
                                                                                        asm_ok (JumpReg r) mips_config =
                                                                                            (r < 32 ∧ mips_reg_ok r) ∧
                                                                                          asm_ok (Loc r w) mips_config =
                                                                                            ((r < 32 ∧ mips_reg_ok r) ∧
                                                                                              -int_of_num 2147483636 ≤ w ∧
                                                                                                w ≤
                                                                                                    int_of_num
                                                                                                      2147483655 ∧
                                                                                                  int_divides
                                                                                                    (int_of_num 4) w) := by
  intro r_1
  cases n <;>
    simp [asm_ok, asm.inst_ok, asm.arith_ok, asm.fp_ok, asm.reg_ok, asm.reg_imm_ok,
      asm.fp_reg_ok, asm.cmp_ok, asm.isa_bits, asm.addr_offset_ok, asm.hw_offset_ok,
      asm.byte_offset_ok, asm.int_offset_ok, asm.jump_offset_ok, asm.cjump_offset_ok,
      asm.loc_offset_ok, asm.offset_ok, mips_reg_ok, mips_config, IN, INSERT, EMPTY, MEM, not_or, and_assoc, int_of_num]

end mips_target
