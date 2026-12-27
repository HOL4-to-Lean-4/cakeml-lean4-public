import CakeML.Compiler.Encoders.Asm.AsmProps
import CakeML.L3MachineCode.Arm.Step.ArmStep

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace arm7_target
open HOL
open arm (Architecture Branch Data EncodeARMImmediate Extensions FPSCR InstrSet MachineCode Multiply PSR RName SRType VFP VFPExtension arm_state encode exception instruction offset1)
open arm_step (GoodMode NextStateARM R_mode)
open asm (ARMv7 AddCarry AddOverflow Addr Arith Binop Call Const FPAbs FPAdd FPDiv FPEqual FPFma FPFromInt FPLess FPLessEqual FPMov FPMovFromReg FPMovToReg FPMul FPNeg FPSqrt FPSub FPToInt IDiv IMul Imm Inst Jump JumpCmp JumpReg Load16 Load32 Load8 Loc LongDiv LongMul Lower Mem NotEqual NotLess NotLower NotTest Reg Shift Skip Store16 Store32 Store8 SubOverflow Test Xor addr architecture arith asm asm_config binop cmp fp inst memop reg_imm)
open asmProps (target)
open ast (Asr Lsl Lsr Ror shift)
open set_sep (fun2set)

/- HOL4: arm7_next = THE ∘ NextStateARM -/
def arm7_next : arm_state → arm_state := THE ∘ NextStateARM

/- HOL4: ∀ms.
    arm7_ok ms ⇔
    GoodMode ms.CPSR.M ∧ ¬ms.CPSR.E ∧ ¬ms.CPSR.J ∧ ¬ms.CPSR.T ∧ ms.FP.FPSCR.RMode = 0w ∧ ¬ms.FP.FPSCR.FZ ∧
    ¬ms.FP.FPSCR.IXE ∧ ¬ms.FP.FPSCR.UFE ∧ ¬ms.FP.FPSCR.OFE ∧ ¬ms.FP.FPSCR.DZE ∧ ¬ms.FP.FPSCR.IOE ∧
    ms.Architecture = ARMv7_R ∧ ¬ms.Extensions Extension_Security ∧ ms.VFPExtension = VFPv4 ∧
    ms.exception = NoException ∧ aligned 2 (ms.REG RName_PC) -/
def arm7_ok (ms : arm_state) : Prop :=
  GoodMode (PSR.M (arm_state.CPSR ms)) ∧
    ¬PSR.E (arm_state.CPSR ms) ∧
      ¬PSR.J (arm_state.CPSR ms) ∧
        ¬PSR.T (arm_state.CPSR ms) ∧
          FPSCR.RMode (arm.FP.FPSCR (arm_state.FP ms)) = n2w 0 ∧
            ¬FPSCR.FZ (arm.FP.FPSCR (arm_state.FP ms)) ∧
              ¬FPSCR.IXE (arm.FP.FPSCR (arm_state.FP ms)) ∧
                ¬FPSCR.UFE (arm.FP.FPSCR (arm_state.FP ms)) ∧
                  ¬FPSCR.OFE (arm.FP.FPSCR (arm_state.FP ms)) ∧
                    ¬FPSCR.DZE (arm.FP.FPSCR (arm_state.FP ms)) ∧
                      ¬FPSCR.IOE (arm.FP.FPSCR (arm_state.FP ms)) ∧
                        arm_state.Architecture ms = Architecture.ARMv7_R ∧
                          ¬arm_state.Extensions ms Extensions.Extension_Security ∧
                            arm_state.VFPExtension ms = VFPExtension.VFPv4 ∧
                              arm_state.exception ms = exception.NoException ∧
                                aligned 2 (arm_state.REG ms RName.RName_PC)

/- HOL4: arm7_encode_fail = [0w; 0w; 0w; 0w] -/
def arm7_encode_fail : List (word (Fin 8)) := [n2w 0, n2w 0, n2w 0, n2w 0]

/- HOL4: ∀c i.
    arm7_encode1 c i =
    case encode (c,i) of
      ARM w => [(7 >< 0) w; (15 >< 8) w; (23 >< 16) w; (31 >< 24) w]
    | BadCode v6 => arm7_encode_fail
    | Thumb v7 => arm7_encode_fail
    | Thumb2 v8 => arm7_encode_fail
    | ThumbEE v9 => arm7_encode_fail -/
def arm7_encode1 (c : word (Fin 4)) (i : instruction) : List (word (Fin 8)) :=
  match encode (c, i) with
  | .ARM w => [word_extract 7 0 w, word_extract 15 8 w, word_extract 23 16 w, word_extract 31 24 w]
  | _ => arm7_encode_fail

/- HOL4: arm7_encode = flip LIST_BIND (UNCURRY arm7_encode1) -/
def arm7_encode : List (word (Fin 4) × instruction) → List (word (Fin 8)) :=
  C LIST_BIND fun (c, i) => arm7_encode1 c i

/- HOL4: arm7_bop Add = 4w ∧ arm7_bop Sub = 2w ∧ arm7_bop And = 0w ∧ arm7_bop Or = 12w ∧ arm7_bop Xor = 1w -/
def arm7_bop : binop → word (Fin 4)
  | asm.Add => n2w 4
  | asm.Sub => n2w 2
  | asm.And => n2w 0
  | asm.Or => n2w 12
  | Xor => n2w 1

/- HOL4: arm7_sh Lsl = SRType_LSL ∧ arm7_sh Lsr = SRType_LSR ∧ arm7_sh Asr = SRType_ASR ∧ arm7_sh Ror = SRType_ROR -/
def arm7_sh : shift → SRType
  | Lsl => SRType.SRType_LSL
  | Lsr => SRType.SRType_LSR
  | Asr => SRType.SRType_ASR
  | Ror => SRType.SRType_ROR

/- HOL4: arm7_cmp Less = (2w,11w) ∧ arm7_cmp Lower = (2w,3w) ∧ arm7_cmp Equal = (2w,0w) ∧ arm7_cmp Test = (0w,0w) ∧
  arm7_cmp NotLess = (2w,10w) ∧ arm7_cmp NotLower = (2w,2w) ∧ arm7_cmp NotEqual = (2w,1w) ∧ arm7_cmp NotTest = (0w,1w) -/
def arm7_cmp : cmp → word (Fin 2) × word (Fin 4)
  | asm.Less => (n2w 2, n2w 11)
  | Lower => (n2w 2, n2w 3)
  | asm.Equal => (n2w 2, n2w 0)
  | Test => (n2w 0, n2w 0)
  | NotLess => (n2w 2, n2w 10)
  | NotLower => (n2w 2, n2w 2)
  | NotEqual => (n2w 2, n2w 1)
  | NotTest => (n2w 0, n2w 1)

/- HOL4: ∀c n d1 d2.
    arm7_vfp_cmp c n d1 d2 =
    arm7_encode
      [(14w,VFP (vcmp (T,n2w d1,SOME (n2w d2)))); (14w,VFP (vmrs 15w)); (14w,Data (Move (F,F,n2w n,0w)));
       (c,Data (Move (F,F,n2w n,1w))); (6w,Data (Move (F,F,n2w n,0w)))] -/
def arm7_vfp_cmp (c : word (Fin 4)) (n : Nat) (d1 : Nat) (d2 : Nat) : List (word (Fin 8)) :=
  arm7_encode
    [(n2w 14, instruction.VFP (VFP.vcmp (True, n2w d1, some (n2w d2)))), (n2w 14, instruction.VFP (VFP.vmrs (n2w 15))),
      (n2w 14, instruction.Data (Data.Move (False, False, n2w n, n2w 0))),
      (c, instruction.Data (Data.Move (False, False, n2w n, n2w 1))),
      (n2w 6, instruction.Data (Data.Move (False, False, n2w n, n2w 0)))]

/- HOL4: ∀dst.
    arm7_fix_nan dst =
    arm7_encode
      [(14w,VFP (vcmp (T,n2w dst,SOME (n2w dst)))); (14w,VFP (vmrs 15w)); (6w,VFP (vmov_double (F,12w,13w,31w)));
       (6w,Data (Move (F,T,12w,0w))); (6w,VFP (vmov_double (F,12w,12w,n2w dst)));
       (6w,VFP (vmov_double (T,12w,13w,31w)))] -/
def arm7_fix_nan (dst : Nat) : List (word (Fin 8)) :=
  arm7_encode
    [(n2w 14, instruction.VFP (VFP.vcmp (True, n2w dst, some (n2w dst)))),
      (n2w 14, instruction.VFP (VFP.vmrs (n2w 15))),
      (n2w 6, instruction.VFP (VFP.vmov_double (False, n2w 12, n2w 13, n2w 31))),
      (n2w 6, instruction.Data (Data.Move (False, True, n2w 12, n2w 0))),
      (n2w 6, instruction.VFP (VFP.vmov_double (False, n2w 12, n2w 12, n2w dst))),
      (n2w 6, instruction.VFP (VFP.vmov_double (True, n2w 12, n2w 13, n2w 31)))]

/- HOL4: arm7_enc (Inst Skip) = arm7_encode1 14w (Data (ShiftImmediate (F,F,0w,0w,SRType_LSL,0))) ∧
  arm7_enc (Inst (Const r i)) =
  (let
     i = i2w i
   in
     case EncodeARMImmediate i of
       NONE =>
         (case EncodeARMImmediate (¬i) of
            NONE =>
              arm7_encode [(14w,Load (LoadLiteral (T,n2w r,0w))); (14w,Branch (BranchTarget 0w))] ++
              [(7 >< 0) i; (15 >< 8) i; (23 >< 16) i; (31 >< 24) i]
          | SOME imm12 => arm7_encode1 14w (Data (Move (F,T,n2w r,imm12))))
     | SOME imm12 => arm7_encode1 14w (Data (Move (F,F,n2w r,imm12)))) ∧
  arm7_enc (Inst (Arith (Binop bop r1 r2 (Reg r3)))) =
  arm7_encode1 14w (Data (Register (arm7_bop bop,F,n2w r1,n2w r2,n2w r3,SRType_LSL,0))) ∧
  arm7_enc (Inst (Arith (Binop bop r1 r2 (Imm i)))) =
  (if bop = Xor ∧ i = -1 then arm7_encode1 14w (Data (ShiftImmediate (T,F,n2w r1,n2w r2,SRType_LSL,0)))
   else
     (case EncodeARMImmediate (i2w i) of
        NONE => arm7_encode_fail
      | SOME imm12 => arm7_encode1 14w (Data (ArithLogicImmediate (arm7_bop bop,F,n2w r1,n2w r2,imm12))))) ∧
  arm7_enc (Inst (Arith (Shift sh r1 r2 (Imm i)))) =
  arm7_encode1 14w (Data (ShiftImmediate (F,F,n2w r1,n2w r2,arm7_sh sh,Num i))) ∧
  arm7_enc (Inst (Arith (Shift sh r1 r2 (Reg r3)))) =
  arm7_encode1 14w (Data (ShiftRegister (F,F,n2w r1,n2w r2,arm7_sh sh,n2w r3))) ∧
  arm7_enc (Inst (Arith (Div v0 v1 v2))) = arm7_encode_fail ∧
  arm7_enc (Inst (Arith (LongMul r1 r2 r3 r4))) =
  arm7_encode1 14w (Multiply (MultiplyLong (F,F,F,n2w r1,n2w r2,n2w r3,n2w r4))) ∧
  arm7_enc (Inst (Arith (LongDiv v3 v4 v5 v6 v7))) = arm7_encode_fail ∧
  arm7_enc (Inst (Arith (IMul rd ra rb ro))) =
  arm7_encode
    [(14w,Multiply (MultiplyLong (F,T,F,n2w ro,n2w rd,n2w ra,n2w rb)));
     (14w,Data (TestCompareRegister (2w,n2w ro,n2w rd,SRType_ASR,31))); (0w,Data (Move (F,F,n2w ro,0w)));
     (1w,Data (Move (F,F,n2w ro,1w)))] ∧ arm7_enc (Inst (Arith (IDiv v8 v9 v10 v11))) = arm7_encode_fail ∧
  arm7_enc (Inst (Arith (AddCarry r1 r2 r3 r4))) =
  arm7_encode
    [(14w,Data (TestCompareImmediate (2w,n2w r4,0w))); (0w,Data (TestCompareImmediate (3w,n2w r4,0w)));
     (14w,Data (Register (5w,T,n2w r1,n2w r2,n2w r3,SRType_LSL,0))); (3w,Data (Move (F,F,n2w r4,0w)));
     (2w,Data (Move (F,F,n2w r4,1w)))] ∧
  arm7_enc (Inst (Arith (AddOverflow r1 r2 r3 r4))) =
  arm7_encode
    [(14w,Data (Register (4w,T,n2w r1,n2w r2,n2w r3,SRType_LSL,0))); (7w,Data (Move (F,F,n2w r4,0w)));
     (6w,Data (Move (F,F,n2w r4,1w)))] ∧
  arm7_enc (Inst (Arith (SubOverflow r1 r2 r3 r4))) =
  arm7_encode
    [(14w,Data (Register (2w,T,n2w r1,n2w r2,n2w r3,SRType_LSL,0))); (7w,Data (Move (F,F,n2w r4,0w)));
     (6w,Data (Move (F,F,n2w r4,1w)))] ∧
  arm7_enc (Inst (Mem Load r1 (Addr r2 a))) =
  (let
     c = i2w a;
     (add,imm12) = if 0w ≤ c then (T,c) else (F,-c)
   in
     arm7_encode1 14w (Load (LoadWord (add,T,F,n2w r1,n2w r2,immediate_form1 imm12)))) ∧
  arm7_enc (Inst (Mem Load32 r1 (Addr r2 a))) =
  (let
     c = i2w a;
     (add,imm12) = if 0w ≤ c then (T,c) else (F,-c)
   in
     arm7_encode1 14w (Load (LoadWord (add,T,F,n2w r1,n2w r2,immediate_form1 imm12)))) ∧
  arm7_enc (Inst (Mem Load16 r1 (Addr r2 a))) =
  (let
     c = i2w a;
     (add,imm12) = if 0w ≤ c then (T,c) else (F,-c)
   in
     arm7_encode1 14w (Load (LoadHalf (T,add,T,F,n2w r1,n2w r2,immediate_form1 imm12)))) ∧
  arm7_enc (Inst (Mem Load8 r1 (Addr r2 a))) =
  (let
     c = i2w a;
     (add,imm12) = if 0w ≤ c then (T,c) else (F,-c)
   in
     arm7_encode1 14w (Load (LoadByte (T,add,T,F,n2w r1,n2w r2,immediate_form1 imm12)))) ∧
  arm7_enc (Inst (Mem Store r1 (Addr r2 a))) =
  (let
     c = i2w a;
     (add,imm12) = if 0w ≤ c then (T,c) else (F,-c)
   in
     arm7_encode1 14w (Store (StoreWord (add,T,F,n2w r1,n2w r2,immediate_form1 imm12)))) ∧
  arm7_enc (Inst (Mem Store32 r1 (Addr r2 a))) =
  (let
     c = i2w a;
     (add,imm12) = if 0w ≤ c then (T,c) else (F,-c)
   in
     arm7_encode1 14w (Store (StoreWord (add,T,F,n2w r1,n2w r2,immediate_form1 imm12)))) ∧
  arm7_enc (Inst (Mem Store16 r1 (Addr r2 a))) =
  (let
     c = i2w a;
     (add,imm12) = if 0w ≤ c then (T,c) else (F,-c)
   in
     arm7_encode1 14w (Store (StoreHalf (add,T,F,n2w r1,n2w r2,immediate_form1 imm12)))) ∧
  arm7_enc (Inst (Mem Store8 r1 (Addr r2 a))) =
  (let
     c = i2w a;
     (add,imm12) = if 0w ≤ c then (T,c) else (F,-c)
   in
     arm7_encode1 14w (Store (StoreByte (add,T,F,n2w r1,n2w r2,immediate_form1 imm12)))) ∧
  arm7_enc (Inst (FP (FPLess n d1 d2))) = arm7_vfp_cmp 11w n d1 d2 ∧
  arm7_enc (Inst (FP (FPLessEqual n d1 d2))) = arm7_vfp_cmp 13w n d1 d2 ∧
  arm7_enc (Inst (FP (FPEqual n d1 d2))) = arm7_vfp_cmp 0w n d1 d2 ∧
  arm7_enc (Inst (FP (FPMov d1 d2))) = arm7_encode1 14w (VFP (vmov (F,n2w d1,n2w d2))) ∧
  arm7_enc (Inst (FP (FPAbs d1 d2))) = arm7_encode1 14w (VFP (vabs (T,n2w d1,n2w d2))) ∧
  arm7_enc (Inst (FP (FPNeg d1 d2))) = arm7_encode1 14w (VFP (vneg (T,n2w d1,n2w d2))) ∧
  arm7_enc (Inst (FP (FPSqrt d1 d2))) = arm7_encode1 14w (VFP (vsqrt (T,n2w d1,n2w d2))) ++ arm7_fix_nan d1 ∧
  arm7_enc (Inst (FP (FPAdd d1 d2 d3))) = arm7_encode1 14w (VFP (vadd (T,n2w d1,n2w d2,n2w d3))) ++ arm7_fix_nan d1 ∧
  arm7_enc (Inst (FP (FPSub d1 d2 d3))) = arm7_encode1 14w (VFP (vsub (T,n2w d1,n2w d2,n2w d3))) ++ arm7_fix_nan d1 ∧
  arm7_enc (Inst (FP (FPMul d1 d2 d3))) = arm7_encode1 14w (VFP (vmul (T,n2w d1,n2w d2,n2w d3))) ++ arm7_fix_nan d1 ∧
  arm7_enc (Inst (FP (FPDiv d1 d2 d3))) = arm7_encode1 14w (VFP (vdiv (T,n2w d1,n2w d2,n2w d3))) ++ arm7_fix_nan d1 ∧
  arm7_enc (Inst (FP (FPFma d1 d2 d3))) =
  arm7_encode1 14w (VFP (vfma_vfms (T,T,n2w d1,n2w d2,n2w d3))) ++ arm7_fix_nan d1 ∧
  arm7_enc (Inst (FP (FPMovToReg r1 r2 d))) = arm7_encode1 14w (VFP (vmov_double (T,n2w r1,n2w r2,n2w d))) ∧
  arm7_enc (Inst (FP (FPMovFromReg d r1 r2))) = arm7_encode1 14w (VFP (vmov_double (F,n2w r1,n2w r2,n2w d))) ∧
  arm7_enc (Inst (FP (FPToInt d1 d2))) = arm7_encode1 14w (VFP (vcvt_to_integer (T,F,F,n2w d1,n2w d2))) ∧
  arm7_enc (Inst (FP (FPFromInt d1 d2))) = arm7_encode1 14w (VFP (vcvt_from_integer (T,F,n2w d1,n2w d2))) ∧
  arm7_enc (Jump a) = arm7_encode1 14w (Branch (BranchTarget (i2w a − 8w))) ∧
  arm7_enc (JumpCmp cmp r1 (Reg r2) a) =
  (let
     (opc,c) = arm7_cmp cmp
   in
     arm7_encode
       [(14w,Data (TestCompareRegister (opc,n2w r1,n2w r2,SRType_LSL,0))); (c,Branch (BranchTarget (i2w a − 12w)))]) ∧
  arm7_enc (JumpCmp cmp r (Imm i) a) =
  (let
     (opc,c) = arm7_cmp cmp
   in
     case EncodeARMImmediate (i2w i) of
       NONE => arm7_encode_fail
     | SOME imm12 =>
       arm7_encode [(14w,Data (TestCompareImmediate (opc,n2w r,imm12))); (c,Branch (BranchTarget (i2w a − 12w)))]) ∧
  arm7_enc (Call a) = arm7_encode1 14w (Branch (BranchLinkExchangeImmediate (InstrSet_ARM,i2w a − 8w))) ∧
  arm7_enc (JumpReg r) = arm7_encode1 14w (Branch (BranchExchange (n2w r))) ∧
  arm7_enc (Loc r i) =
  (let
     i = i2w i;
     (opc,imm32) = if 8w ≤ i then (4w,i − 8w) else (2w,8w − i);
     imm32b3 = (31 >< 24) imm32 and imm32b2 = (23 >< 16) imm32 and imm32b1 = (15 >< 8) imm32 and
     imm32b0 = (7 >< 0) imm32
   in
     flip LIST_BIND (λx. arm7_encode1 14w (Data (ArithLogicImmediate (opc,F,n2w r,x))))
       (if imm32b3 ≠ 0w then [(15w,4w @@ imm32b3); (n2w r,8w @@ imm32b2); (n2w r,12w @@ imm32b1); (n2w r,imm32b0)]
        else if imm32b2 ≠ 0w then [(15w,8w @@ imm32b2); (n2w r,12w @@ imm32b1); (n2w r,imm32b0)]
        else if imm32b1 ≠ 0w then [(15w,12w @@ imm32b1); (n2w r,imm32b0)]
        else [(15w,imm32b0)])) -/
def arm7_enc : asm → List (word (Fin 8))
  | Inst Skip =>
    arm7_encode1 (n2w 14) (instruction.Data (Data.ShiftImmediate (False, False, n2w 0, n2w 0, SRType.SRType_LSL, 0)))
  | Inst (Const r i) =>
    let i := (i2w i : word (Fin 32));
    match EncodeARMImmediate i with
    | none =>
      (match EncodeARMImmediate (word_1comp i) with
      | none =>
        APPEND
          (arm7_encode
            [(n2w 14, instruction.Load (arm.Load.LoadLiteral (True, n2w r, n2w 0))),
              (n2w 14, instruction.Branch (Branch.BranchTarget (n2w 0)))])
          [word_extract 7 0 i, word_extract 15 8 i, word_extract 23 16 i, word_extract 31 24 i]
      | some imm12 => arm7_encode1 (n2w 14) (instruction.Data (Data.Move (False, True, n2w r, imm12))))
    | some imm12 => arm7_encode1 (n2w 14) (instruction.Data (Data.Move (False, False, n2w r, imm12)))
  | Inst (Arith (Binop bop r1 r2 (Reg r3))) =>
    arm7_encode1 (n2w 14)
      (instruction.Data (Data.Register (arm7_bop bop, False, n2w r1, n2w r2, n2w r3, SRType.SRType_LSL, 0)))
  | Inst (Arith (Binop bop r1 r2 (Imm i))) =>
    if bop = Xor ∧ i = -int_of_num 1 then
      arm7_encode1 (n2w 14) (instruction.Data (Data.ShiftImmediate (True, False, n2w r1, n2w r2, SRType.SRType_LSL, 0)))
    else
      match EncodeARMImmediate (i2w i) with
      | none => arm7_encode_fail
      | some imm12 =>
        arm7_encode1 (n2w 14) (instruction.Data (Data.ArithLogicImmediate (arm7_bop bop, False, n2w r1, n2w r2, imm12)))
  | Inst (Arith (Shift sh r1 r2 (Imm i))) =>
    arm7_encode1 (n2w 14) (instruction.Data (Data.ShiftImmediate (False, False, n2w r1, n2w r2, arm7_sh sh, Num i)))
  | Inst (Arith (Shift sh r1 r2 (Reg r3))) =>
    arm7_encode1 (n2w 14) (instruction.Data (Data.ShiftRegister (False, False, n2w r1, n2w r2, arm7_sh sh, n2w r3)))
  | Inst (Arith (asm.Div v0 v1 v2)) => arm7_encode_fail
  | Inst (Arith (LongMul r1 r2 r3 r4)) =>
    arm7_encode1 (n2w 14)
      (instruction.Multiply (Multiply.MultiplyLong (False, False, False, n2w r1, n2w r2, n2w r3, n2w r4)))
  | Inst (Arith (LongDiv v3 v4 v5 v6 v7)) => arm7_encode_fail
  | Inst (Arith (IMul rd ra rb ro)) =>
    arm7_encode
      [(n2w 14, instruction.Multiply (Multiply.MultiplyLong (False, True, False, n2w ro, n2w rd, n2w ra, n2w rb))),
        (n2w 14, instruction.Data (Data.TestCompareRegister (n2w 2, n2w ro, n2w rd, SRType.SRType_ASR, 31))),
        (n2w 0, instruction.Data (Data.Move (False, False, n2w ro, n2w 0))),
        (n2w 1, instruction.Data (Data.Move (False, False, n2w ro, n2w 1)))]
  | Inst (Arith (IDiv v8 v9 v10 v11)) => arm7_encode_fail
  | Inst (Arith (AddCarry r1 r2 r3 r4)) =>
    arm7_encode
      [(n2w 14, instruction.Data (Data.TestCompareImmediate (n2w 2, n2w r4, n2w 0))),
        (n2w 0, instruction.Data (Data.TestCompareImmediate (n2w 3, n2w r4, n2w 0))),
        (n2w 14, instruction.Data (Data.Register (n2w 5, True, n2w r1, n2w r2, n2w r3, SRType.SRType_LSL, 0))),
        (n2w 3, instruction.Data (Data.Move (False, False, n2w r4, n2w 0))),
        (n2w 2, instruction.Data (Data.Move (False, False, n2w r4, n2w 1)))]
  | Inst (Arith (AddOverflow r1 r2 r3 r4)) =>
    arm7_encode
      [(n2w 14, instruction.Data (Data.Register (n2w 4, True, n2w r1, n2w r2, n2w r3, SRType.SRType_LSL, 0))),
        (n2w 7, instruction.Data (Data.Move (False, False, n2w r4, n2w 0))),
        (n2w 6, instruction.Data (Data.Move (False, False, n2w r4, n2w 1)))]
  | Inst (Arith (SubOverflow r1 r2 r3 r4)) =>
    arm7_encode
      [(n2w 14, instruction.Data (Data.Register (n2w 2, True, n2w r1, n2w r2, n2w r3, SRType.SRType_LSL, 0))),
        (n2w 7, instruction.Data (Data.Move (False, False, n2w r4, n2w 0))),
        (n2w 6, instruction.Data (Data.Move (False, False, n2w r4, n2w 1)))]
  | Inst (Mem asm.Load r1 (Addr r2 a)) =>
    let c := (i2w a : word (Fin 32));
    let (add, imm12) := if word_le (n2w 0) c then (True, c) else (False, word_2comp c);
    arm7_encode1 (n2w 14)
      (instruction.Load (arm.Load.LoadWord (add, True, False, n2w r1, n2w r2, offset1.immediate_form1 imm12)))
  | Inst (Mem Load32 r1 (Addr r2 a)) =>
    let c := (i2w a : word (Fin 32));
    let (add, imm12) := if word_le (n2w 0) c then (True, c) else (False, word_2comp c);
    arm7_encode1 (n2w 14)
      (instruction.Load (arm.Load.LoadWord (add, True, False, n2w r1, n2w r2, offset1.immediate_form1 imm12)))
  | Inst (Mem Load16 r1 (Addr r2 a)) =>
    let c := (i2w a : word (Fin 32));
    let (add, imm12) := if word_le (n2w 0) c then (True, c) else (False, word_2comp c);
    arm7_encode1 (n2w 14)
      (instruction.Load (arm.Load.LoadHalf (True, add, True, False, n2w r1, n2w r2, offset1.immediate_form1 imm12)))
  | Inst (Mem Load8 r1 (Addr r2 a)) =>
    let c := (i2w a : word (Fin 32));
    let (add, imm12) := if word_le (n2w 0) c then (True, c) else (False, word_2comp c);
    arm7_encode1 (n2w 14)
      (instruction.Load (arm.Load.LoadByte (True, add, True, False, n2w r1, n2w r2, offset1.immediate_form1 imm12)))
  | Inst (Mem asm.Store r1 (Addr r2 a)) =>
    let c := (i2w a : word (Fin 32));
    let (add, imm12) := if word_le (n2w 0) c then (True, c) else (False, word_2comp c);
    arm7_encode1 (n2w 14)
      (instruction.Store (arm.Store.StoreWord (add, True, False, n2w r1, n2w r2, offset1.immediate_form1 imm12)))
  | Inst (Mem Store32 r1 (Addr r2 a)) =>
    let c := (i2w a : word (Fin 32));
    let (add, imm12) := if word_le (n2w 0) c then (True, c) else (False, word_2comp c);
    arm7_encode1 (n2w 14)
      (instruction.Store (arm.Store.StoreWord (add, True, False, n2w r1, n2w r2, offset1.immediate_form1 imm12)))
  | Inst (Mem Store16 r1 (Addr r2 a)) =>
    let c := (i2w a : word (Fin 32));
    let (add, imm12) := if word_le (n2w 0) c then (True, c) else (False, word_2comp c);
    arm7_encode1 (n2w 14)
      (instruction.Store (arm.Store.StoreHalf (add, True, False, n2w r1, n2w r2, offset1.immediate_form1 imm12)))
  | Inst (Mem Store8 r1 (Addr r2 a)) =>
    let c := (i2w a : word (Fin 32));
    let (add, imm12) := if word_le (n2w 0) c then (True, c) else (False, word_2comp c);
    arm7_encode1 (n2w 14)
      (instruction.Store (arm.Store.StoreByte (add, True, False, n2w r1, n2w r2, offset1.immediate_form1 imm12)))
  | Inst (asm.FP (FPLess n d1 d2)) => arm7_vfp_cmp (n2w 11) n d1 d2
  | Inst (asm.FP (FPLessEqual n d1 d2)) => arm7_vfp_cmp (n2w 13) n d1 d2
  | Inst (asm.FP (FPEqual n d1 d2)) => arm7_vfp_cmp (n2w 0) n d1 d2
  | Inst (asm.FP (FPMov d1 d2)) =>
    arm7_encode1 (n2w 14) (instruction.VFP (VFP.vmov (False, n2w d1, n2w d2)))
  | Inst (asm.FP (FPAbs d1 d2)) =>
    arm7_encode1 (n2w 14) (instruction.VFP (VFP.vabs (True, n2w d1, n2w d2)))
  | Inst (asm.FP (FPNeg d1 d2)) =>
    arm7_encode1 (n2w 14) (instruction.VFP (VFP.vneg (True, n2w d1, n2w d2)))
  | Inst (asm.FP (FPSqrt d1 d2)) =>
    APPEND (arm7_encode1 (n2w 14) (instruction.VFP (VFP.vsqrt (True, n2w d1, n2w d2)))) (arm7_fix_nan d1)
  | Inst (asm.FP (FPAdd d1 d2 d3)) =>
    APPEND (arm7_encode1 (n2w 14) (instruction.VFP (VFP.vadd (True, n2w d1, n2w d2, n2w d3)))) (arm7_fix_nan d1)
  | Inst (asm.FP (FPSub d1 d2 d3)) =>
    APPEND (arm7_encode1 (n2w 14) (instruction.VFP (VFP.vsub (True, n2w d1, n2w d2, n2w d3)))) (arm7_fix_nan d1)
  | Inst (asm.FP (FPMul d1 d2 d3)) =>
    APPEND (arm7_encode1 (n2w 14) (instruction.VFP (VFP.vmul (True, n2w d1, n2w d2, n2w d3)))) (arm7_fix_nan d1)
  | Inst (asm.FP (FPDiv d1 d2 d3)) =>
    APPEND (arm7_encode1 (n2w 14) (instruction.VFP (VFP.vdiv (True, n2w d1, n2w d2, n2w d3)))) (arm7_fix_nan d1)
  | Inst (asm.FP (FPFma d1 d2 d3)) =>
    APPEND (arm7_encode1 (n2w 14) (instruction.VFP (VFP.vfma_vfms (True, True, n2w d1, n2w d2, n2w d3))))
      (arm7_fix_nan d1)
  | Inst (asm.FP (FPMovToReg r1 r2 d)) =>
    arm7_encode1 (n2w 14) (instruction.VFP (VFP.vmov_double (True, n2w r1, n2w r2, n2w d)))
  | Inst (asm.FP (FPMovFromReg d r1 r2)) =>
    arm7_encode1 (n2w 14) (instruction.VFP (VFP.vmov_double (False, n2w r1, n2w r2, n2w d)))
  | Inst (asm.FP (FPToInt d1 d2)) =>
    arm7_encode1 (n2w 14) (instruction.VFP (VFP.vcvt_to_integer (True, False, False, n2w d1, n2w d2)))
  | Inst (asm.FP (FPFromInt d1 d2)) =>
    arm7_encode1 (n2w 14) (instruction.VFP (VFP.vcvt_from_integer (True, False, n2w d1, n2w d2)))
  | Jump a => arm7_encode1 (n2w 14) (instruction.Branch (Branch.BranchTarget (word_sub (i2w a) (n2w 8))))
  | JumpCmp cmp r1 (Reg r2) a =>
    let (opc, c) := arm7_cmp cmp;
    arm7_encode
      [(n2w 14, instruction.Data (Data.TestCompareRegister (opc, n2w r1, n2w r2, SRType.SRType_LSL, 0))),
        (c, instruction.Branch (Branch.BranchTarget (word_sub (i2w a) (n2w 12))))]
  | JumpCmp cmp r (Imm i) a =>
    let (opc, c) := arm7_cmp cmp;
    match EncodeARMImmediate (i2w i) with
    | none => arm7_encode_fail
    | some imm12 =>
      arm7_encode
        [(n2w 14, instruction.Data (Data.TestCompareImmediate (opc, n2w r, imm12))),
          (c, instruction.Branch (Branch.BranchTarget (word_sub (i2w a) (n2w 12))))]
  | Call a =>
    arm7_encode1 (n2w 14)
      (instruction.Branch (Branch.BranchLinkExchangeImmediate (InstrSet.InstrSet_ARM, word_sub (i2w a) (n2w 8))))
  | JumpReg r => arm7_encode1 (n2w 14) (instruction.Branch (Branch.BranchExchange (n2w r)))
  | Loc r i =>
    let i := (i2w i : word (Fin 32));
    let (opc, imm32) :=
      (if word_le (n2w 8) i then (n2w 4, word_sub i (n2w 8)) else (n2w 2, word_sub (n2w 8) i) :
        word (Fin 4) × word (Fin 32));
    let imm32b3 := (word_extract 31 24 imm32 : word (Fin 8));
    let imm32b2 := (word_extract 23 16 imm32 : word (Fin 8));
    let imm32b1 := (word_extract 15 8 imm32 : word (Fin 8));
    let imm32b0 := (word_extract 7 0 imm32 : word (Fin 12));
    C
      (LIST_BIND :
        List (word (Fin 4) × word (Fin 12)) → (word (Fin 4) × word (Fin 12) → List (word (Fin 8))) → List (word (Fin 8)))
      (fun x => arm7_encode1 (n2w 14) (instruction.Data (Data.ArithLogicImmediate (opc, False, n2w r, x))))
      (if ¬imm32b3 = n2w 0 then
        [(n2w 15, word_concat (n2w 4 : word (Fin 4)) imm32b3), (n2w r, word_concat (n2w 8 : word (Fin 4)) imm32b2),
          (n2w r, word_concat (n2w 12 : word (Fin 4)) imm32b1), (n2w r, imm32b0)]
      else
        if ¬imm32b2 = n2w 0 then
          [(n2w 15, word_concat (n2w 8 : word (Fin 4)) imm32b2), (n2w r, word_concat (n2w 12 : word (Fin 4)) imm32b1),
            (n2w r, imm32b0)]
        else
          if ¬imm32b1 = n2w 0 then [(n2w 15, word_concat (n2w 12 : word (Fin 4)) imm32b1), (n2w r, imm32b0)]
          else [(n2w 15, imm32b0)])

/- HOL4: valid_immediate = IS_SOME ∘ EncodeARMImmediate -/
def valid_immediate : word (Fin 32) → Prop := IS_SOME ∘ EncodeARMImmediate

/- HOL4: ∀c i. arm7_valid_imm c i ⇔ valid_immediate (i2w i) -/
def arm7_valid_imm (c : binop ⊕ cmp) (i : Int) : Prop := valid_immediate (i2w i)

/- HOL4: arm7_config =
  <|ISA := ARMv7; encode := arm7_enc; code_alignment := 2; reg_count := 16; fp_reg_count := 31; avoid_regs := [13; 15];
    link_reg := SOME 14; two_reg_arith := F; big_endian := F; valid_imm := arm7_valid_imm; addr_offset := (-4095,4095);
    hw_offset := (-255,255); byte_offset := (-4095,4095); jump_offset := (-33554424,33554439);
    cjump_offset := (-33554420,33554443); loc_offset := (-2147483648,2147483647)|> -/
def arm7_config : asm_config :=
  {
    loc_offset := (-int_of_num 2147483648, int_of_num 2147483647),
    cjump_offset := (-int_of_num 33554420, int_of_num 33554443),
    jump_offset := (-int_of_num 33554424, int_of_num 33554439), byte_offset := (-int_of_num 4095, int_of_num 4095),
    hw_offset := (-int_of_num 255, int_of_num 255), addr_offset := (-int_of_num 4095, int_of_num 4095),
    valid_imm := arm7_valid_imm, big_endian := False, two_reg_arith := False, link_reg := some 14,
    avoid_regs := [13, 15], fp_reg_count := 31, reg_count := 16, code_alignment := 2, encode := arm7_enc, ISA := ARMv7 :
    asm_config }

/- HOL4: ∀d s.
    arm7_proj d s =
    (s.CPSR,s.FP.FPSCR,s.Architecture,s.Extensions,s.VFPExtension,s.exception,s.REG ∘ R_mode s.CPSR.M,s.FP.REG,
     fun2set (s.MEM,d)) -/
def arm7_proj (d : word (Fin 32) → Prop) (s : arm_state) : PSR ×
  FPSCR ×
    Architecture ×
      (Extensions → Prop) ×
        VFPExtension ×
          exception ×
            (word (Fin 4) → word (Fin 32)) × (word (Fin 5) → word (Fin 64)) × (word (Fin 32) × word (Fin 8) → Prop) :=
  (arm_state.CPSR s, arm.FP.FPSCR (arm_state.FP s), arm_state.Architecture s, arm_state.Extensions s,
    arm_state.VFPExtension s, arm_state.exception s, arm_state.REG s ∘ R_mode (PSR.M (arm_state.CPSR s)),
    arm.FP.REG (arm_state.FP s), fun2set (arm_state.MEM s, d))

/- HOL4: arm7_target =
  <|next := arm7_next; config := arm7_config; get_pc := (λs. s.REG RName_PC);
    get_reg := (λs. s.REG ∘ R_mode s.CPSR.M ∘ n2w); get_fp_reg := (λs. s.FP.REG ∘ n2w); get_byte := arm_state_MEM;
    state_ok := arm7_ok; proj := arm7_proj|> -/
def arm7_target : target (Fin 32) arm_state
  (PSR ×
    FPSCR ×
      Architecture ×
        (Extensions → Prop) ×
          VFPExtension ×
            exception ×
              (word (Fin 4) → word (Fin 32)) × (word (Fin 5) → word (Fin 64)) × (word (Fin 32) × word (Fin 8) → Prop)) :=
  target.next_fupd (K arm7_next)
    (target.config_fupd (K arm7_config)
      (target.get_pc_fupd (K fun s => arm_state.REG s RName.RName_PC)
        (target.get_reg_fupd (K fun s => arm_state.REG s ∘ R_mode (PSR.M (arm_state.CPSR s)) ∘ n2w)
          (target.get_fp_reg_fupd (K fun s => arm.FP.REG (arm_state.FP s) ∘ n2w)
            (target.get_byte_fupd (K arm_state.MEM)
              (target.state_ok_fupd (K arm7_ok)
                (target.proj_fupd
                  (K arm7_proj :
                    ((word (Fin 32) → Prop) →
                        arm_state →
                          PSR ×
                            FPSCR ×
                              Architecture ×
                                (Extensions → Prop) ×
                                  VFPExtension ×
                                    exception ×
                                      (word (Fin 4) → word (Fin 32)) ×
                                        (word (Fin 5) → word (Fin 64)) × (word (Fin 32) × word (Fin 8) → Prop)) →
                      (word (Fin 32) → Prop) →
                        arm_state →
                          PSR ×
                            FPSCR ×
                              Architecture ×
                                (Extensions → Prop) ×
                                  VFPExtension ×
                                    exception ×
                                      (word (Fin 4) → word (Fin 32)) ×
                                        (word (Fin 5) → word (Fin 64)) × (word (Fin 32) × word (Fin 8) → Prop))
                  ARB)))))))

end arm7_target

namespace arm7_target
open HOL
open asm (ARMv7 AddCarry AddOverflow Addr Arith Binop Call Const FP FPAbs FPAdd FPDiv FPEqual FPFma FPFromInt FPLess FPLessEqual FPMov FPMovFromReg FPMovToReg FPMul FPNeg FPSqrt FPSub FPToInt IDiv IMul Imm Inst Jump JumpCmp JumpReg Load Load16 Load32 Load8 Loc LongDiv LongMul Mem Reg Shift Skip Store Store16 Store32 Store8 SubOverflow Xor addr arch_width arch_width_bits arch_wordsize architecture arith asm asm_config asm_ok binop cmp fp inst memop reg_imm)
open ast (Lsl shift)

/- HOL4: arm7_config.ISA = ARMv7 ∧ arm7_config.encode = arm7_enc ∧ (arm7_config.big_endian ⇔ F) ∧
  arm7_config.code_alignment = 2 ∧ arm7_config.link_reg = SOME 14 ∧ arm7_config.avoid_regs = [13; 15] ∧
  arm7_config.reg_count = 16 ∧ arm7_config.fp_reg_count = 31 ∧ (arm7_config.two_reg_arith ⇔ F) ∧
  arm7_config.valid_imm = arm7_valid_imm ∧ arm7_config.addr_offset = (-4095,4095) ∧ arm7_config.hw_offset = (-255,255) ∧
  arm7_config.byte_offset = (-4095,4095) ∧ arm7_config.jump_offset = (-33554424,33554439) ∧
  arm7_config.cjump_offset = (-33554420,33554443) ∧ arm7_config.loc_offset = (-2147483648,2147483647) -/
theorem arm7_config_thm :
    asm_config.ISA arm7_config = ARMv7 ∧
      asm_config.encode arm7_config = arm7_enc ∧
        asm_config.big_endian arm7_config = False ∧
          asm_config.code_alignment arm7_config = 2 ∧
            asm_config.link_reg arm7_config = some 14 ∧
              asm_config.avoid_regs arm7_config = [13, 15] ∧
                asm_config.reg_count arm7_config = 16 ∧
                  asm_config.fp_reg_count arm7_config = 31 ∧
                    asm_config.two_reg_arith arm7_config = False ∧
                      asm_config.valid_imm arm7_config = arm7_valid_imm ∧
                        asm_config.addr_offset arm7_config = (-int_of_num 4095, int_of_num 4095) ∧
                          asm_config.hw_offset arm7_config = (-int_of_num 255, int_of_num 255) ∧
                            asm_config.byte_offset arm7_config = (-int_of_num 4095, int_of_num 4095) ∧
                              asm_config.jump_offset arm7_config = (-int_of_num 33554424, int_of_num 33554439) ∧
                                asm_config.cjump_offset arm7_config = (-int_of_num 33554420, int_of_num 33554443) ∧
                                  asm_config.loc_offset arm7_config = (-int_of_num 2147483648, int_of_num 2147483647) := by
  repeat' first | constructor | rfl

/- HOL4: (asm_ok (Inst Skip) arm7_config ⇔ T) ∧ (asm_ok (Inst (Const r w)) arm7_config ⇔ r < 16 ∧ r ≠ 13 ∧ r ≠ 15) ∧
  (asm_ok (Inst (Arith (Binop b r1 r2 (Reg r3)))) arm7_config ⇔
   (r1 < 16 ∧ r1 ≠ 13 ∧ r1 ≠ 15) ∧ (r2 < 16 ∧ r2 ≠ 13 ∧ r2 ≠ 15) ∧ r3 < 16 ∧ r3 ≠ 13 ∧ r3 ≠ 15) ∧
  (asm_ok (Inst (Arith (Binop b r1 r2 (Imm w)))) arm7_config ⇔
   (r1 < 16 ∧ r1 ≠ 13 ∧ r1 ≠ 15) ∧ (r2 < 16 ∧ r2 ≠ 13 ∧ r2 ≠ 15) ∧ (b = Xor ∧ w = -1 ∨ arm7_valid_imm (INL b) w)) ∧
  (asm_ok (Inst (Arith (Shift s r1 r2 n))) arm7_config ⇔
   (r1 < 16 ∧ r1 ≠ 13 ∧ r1 ≠ 15) ∧ (r2 < 16 ∧ r2 ≠ 13 ∧ r2 ≠ 15) ∧
   case n of
     Reg r => r < 16 ∧ r ≠ 13 ∧ r ≠ 15
   | Imm i => (i = 0 ⇒ s = Lsl) ∧ 0 ≤ i ∧ i < &arch_width_bits (arch_wordsize ARMv7)) ∧
  (asm_ok (Inst (Arith (Div r1 r2 r3))) arm7_config ⇔ F) ∧
  (asm_ok (Inst (Arith (LongMul r1 r2 r3 r4))) arm7_config ⇔
   (r1 < 16 ∧ r1 ≠ 13 ∧ r1 ≠ 15) ∧ (r2 < 16 ∧ r2 ≠ 13 ∧ r2 ≠ 15) ∧ (r3 < 16 ∧ r3 ≠ 13 ∧ r3 ≠ 15) ∧
   (r4 < 16 ∧ r4 ≠ 13 ∧ r4 ≠ 15) ∧ r1 ≠ r2) ∧ (asm_ok (Inst (Arith (LongDiv r1 r2 r3 r4 r5))) arm7_config ⇔ F) ∧
  (asm_ok (Inst (Arith (AddCarry r1 r2 r3 r4))) arm7_config ⇔
   (r1 < 16 ∧ r1 ≠ 13 ∧ r1 ≠ 15) ∧ (r2 < 16 ∧ r2 ≠ 13 ∧ r2 ≠ 15) ∧ (r3 < 16 ∧ r3 ≠ 13 ∧ r3 ≠ 15) ∧ r4 < 16 ∧ r4 ≠ 13 ∧
   r4 ≠ 15) ∧
  (asm_ok (Inst (Arith (AddOverflow r1 r2 r3 r4))) arm7_config ⇔
   (r1 < 16 ∧ r1 ≠ 13 ∧ r1 ≠ 15) ∧ (r2 < 16 ∧ r2 ≠ 13 ∧ r2 ≠ 15) ∧ (r3 < 16 ∧ r3 ≠ 13 ∧ r3 ≠ 15) ∧ r4 < 16 ∧ r4 ≠ 13 ∧
   r4 ≠ 15) ∧
  (asm_ok (Inst (Arith (SubOverflow r1 r2 r3 r4))) arm7_config ⇔
   (r1 < 16 ∧ r1 ≠ 13 ∧ r1 ≠ 15) ∧ (r2 < 16 ∧ r2 ≠ 13 ∧ r2 ≠ 15) ∧ (r3 < 16 ∧ r3 ≠ 13 ∧ r3 ≠ 15) ∧ r4 < 16 ∧ r4 ≠ 13 ∧
   r4 ≠ 15) ∧
  (asm_ok (Inst (Arith (IMul rd ra rb ro))) arm7_config ⇔
   (rd < 16 ∧ rd ≠ 13 ∧ rd ≠ 15) ∧ (ra < 16 ∧ ra ≠ 13 ∧ ra ≠ 15) ∧ (rb < 16 ∧ rb ≠ 13 ∧ rb ≠ 15) ∧
   (ro < 16 ∧ ro ≠ 13 ∧ ro ≠ 15) ∧ rd ≠ ro) ∧ (asm_ok (Inst (Arith (IDiv rq rr ra rb))) arm7_config ⇔ F) ∧
  (asm_ok (Inst (Mem Load r1 (Addr r2 w))) arm7_config ⇔
   (r1 < 16 ∧ r1 ≠ 13 ∧ r1 ≠ 15) ∧ (r2 < 16 ∧ r2 ≠ 13 ∧ r2 ≠ 15) ∧ -4095 ≤ w ∧ w ≤ 4095) ∧
  (asm_ok (Inst (Mem Load8 r1 (Addr r2 w))) arm7_config ⇔
   (r1 < 16 ∧ r1 ≠ 13 ∧ r1 ≠ 15) ∧ (r2 < 16 ∧ r2 ≠ 13 ∧ r2 ≠ 15) ∧ -4095 ≤ w ∧ w ≤ 4095) ∧
  (asm_ok (Inst (Mem Load16 r1 (Addr r2 w))) arm7_config ⇔
   (r1 < 16 ∧ r1 ≠ 13 ∧ r1 ≠ 15) ∧ (r2 < 16 ∧ r2 ≠ 13 ∧ r2 ≠ 15) ∧ -255 ≤ w ∧ w ≤ 255) ∧
  (asm_ok (Inst (Mem Load32 r1 (Addr r2 w))) arm7_config ⇔
   (r1 < 16 ∧ r1 ≠ 13 ∧ r1 ≠ 15) ∧ (r2 < 16 ∧ r2 ≠ 13 ∧ r2 ≠ 15) ∧ -4095 ≤ w ∧ w ≤ 4095) ∧
  (asm_ok (Inst (Mem Store r1 (Addr r2 w))) arm7_config ⇔
   (r1 < 16 ∧ r1 ≠ 13 ∧ r1 ≠ 15) ∧ (r2 < 16 ∧ r2 ≠ 13 ∧ r2 ≠ 15) ∧ -4095 ≤ w ∧ w ≤ 4095) ∧
  (asm_ok (Inst (Mem Store8 r1 (Addr r2 w))) arm7_config ⇔
   (r1 < 16 ∧ r1 ≠ 13 ∧ r1 ≠ 15) ∧ (r2 < 16 ∧ r2 ≠ 13 ∧ r2 ≠ 15) ∧ -4095 ≤ w ∧ w ≤ 4095) ∧
  (asm_ok (Inst (Mem Store16 r1 (Addr r2 w))) arm7_config ⇔
   (r1 < 16 ∧ r1 ≠ 13 ∧ r1 ≠ 15) ∧ (r2 < 16 ∧ r2 ≠ 13 ∧ r2 ≠ 15) ∧ -255 ≤ w ∧ w ≤ 255) ∧
  (asm_ok (Inst (Mem Store32 r1 (Addr r2 w))) arm7_config ⇔
   (r1 < 16 ∧ r1 ≠ 13 ∧ r1 ≠ 15) ∧ (r2 < 16 ∧ r2 ≠ 13 ∧ r2 ≠ 15) ∧ -4095 ≤ w ∧ w ≤ 4095) ∧
  (asm_ok (Inst (FP (FPLess r d1 d2))) arm7_config ⇔ (r < 16 ∧ r ≠ 13 ∧ r ≠ 15) ∧ d1 < 31 ∧ d2 < 31) ∧
  (asm_ok (Inst (FP (FPLessEqual r d1 d2))) arm7_config ⇔ (r < 16 ∧ r ≠ 13 ∧ r ≠ 15) ∧ d1 < 31 ∧ d2 < 31) ∧
  (asm_ok (Inst (FP (FPEqual r d1 d2))) arm7_config ⇔ (r < 16 ∧ r ≠ 13 ∧ r ≠ 15) ∧ d1 < 31 ∧ d2 < 31) ∧
  (asm_ok (Inst (FP (FPMov d1 d2))) arm7_config ⇔ d1 < 31 ∧ d2 < 31) ∧
  (asm_ok (Inst (FP (FPMovToReg r1 r2 d))) arm7_config ⇔
   (r1 < 16 ∧ r1 ≠ 13 ∧ r1 ≠ 15) ∧
   (arch_width_bits (arch_wordsize ARMv7) = 32 ⇒ r1 ≠ r2 ∧ r2 < 16 ∧ r2 ≠ 13 ∧ r2 ≠ 15) ∧ d < 31) ∧
  (asm_ok (Inst (FP (FPMovFromReg d r1 r2))) arm7_config ⇔
   (r1 < 16 ∧ r1 ≠ 13 ∧ r1 ≠ 15) ∧
   (arch_width_bits (arch_wordsize ARMv7) = 32 ⇒ r1 ≠ r2 ∧ r2 < 16 ∧ r2 ≠ 13 ∧ r2 ≠ 15) ∧ d < 31) ∧
  (asm_ok (Inst (FP (FPToInt r d))) arm7_config ⇔ r < 31 ∧ d < 31) ∧
  (asm_ok (Inst (FP (FPFromInt d r))) arm7_config ⇔ r < 31 ∧ d < 31) ∧
  (asm_ok (Inst (FP (FPAbs d1 d2))) arm7_config ⇔ d1 < 31 ∧ d2 < 31) ∧
  (asm_ok (Inst (FP (FPNeg d1 d2))) arm7_config ⇔ d1 < 31 ∧ d2 < 31) ∧
  (asm_ok (Inst (FP (FPSqrt d1 d2))) arm7_config ⇔ d1 < 31 ∧ d2 < 31) ∧
  (asm_ok (Inst (FP (FPAdd d1 d2 d3))) arm7_config ⇔ d1 < 31 ∧ d2 < 31 ∧ d3 < 31) ∧
  (asm_ok (Inst (FP (FPSub d1 d2 d3))) arm7_config ⇔ d1 < 31 ∧ d2 < 31 ∧ d3 < 31) ∧
  (asm_ok (Inst (FP (FPMul d1 d2 d3))) arm7_config ⇔ d1 < 31 ∧ d2 < 31 ∧ d3 < 31) ∧
  (asm_ok (Inst (FP (FPDiv d1 d2 d3))) arm7_config ⇔ d1 < 31 ∧ d2 < 31 ∧ d3 < 31) ∧
  (asm_ok (Inst (FP (FPFma d1 d2 d3))) arm7_config ⇔ d1 < 31 ∧ d2 < 31 ∧ d3 < 31) ∧
  (asm_ok (Jump w) arm7_config ⇔ -33554424 ≤ w ∧ w ≤ 33554439 ∧ 4 int_divides w) ∧
  (asm_ok (JumpCmp x r1 (Reg r2) w) arm7_config ⇔
   (-33554420 ≤ w ∧ w ≤ 33554443 ∧ 4 int_divides w) ∧ (r1 < 16 ∧ r1 ≠ 13 ∧ r1 ≠ 15) ∧ r2 < 16 ∧ r2 ≠ 13 ∧ r2 ≠ 15) ∧
  (asm_ok (JumpCmp x r1 (Imm i) w) arm7_config ⇔
   (-33554420 ≤ w ∧ w ≤ 33554443 ∧ 4 int_divides w) ∧ (r1 < 16 ∧ r1 ≠ 13 ∧ r1 ≠ 15) ∧ arm7_valid_imm (INR x) i) ∧
  (asm_ok (Call r) arm7_config ⇔ -33554424 ≤ r ∧ r ≤ 33554439 ∧ 4 int_divides r) ∧
  (asm_ok (JumpReg r) arm7_config ⇔ r < 16 ∧ r ≠ 13 ∧ r ≠ 15) ∧
  (asm_ok (Loc r w) arm7_config ⇔ (r < 16 ∧ r ≠ 13 ∧ r ≠ 15) ∧ -2147483648 ≤ w ∧ w ≤ 2147483647 ∧ 4 int_divides w) -/
theorem arm7_asm_ok (r : Nat) (w : Int) (b : binop) (r1 : Nat) (r2 : Nat) (r3 : Nat) (s : shift) (n : reg_imm) (r4 : Nat) (r5 : Nat) (rd : Nat) (ra : Nat) (rb : Nat) (ro : Nat) (rq : Nat) (rr : Nat) (d1 : Nat) (d2 : Nat) (d : Nat) (d3 : Nat) (x : cmp) (i : Int) :
    ∀ (r_1 : Int),
      asm_ok (Inst Skip) arm7_config = True ∧
        asm_ok (Inst (Const r w)) arm7_config = (r < 16 ∧ ¬r = 13 ∧ ¬r = 15) ∧
          asm_ok (Inst (Arith (Binop b r1 r2 (Reg r3)))) arm7_config =
              ((r1 < 16 ∧ ¬r1 = 13 ∧ ¬r1 = 15) ∧ (r2 < 16 ∧ ¬r2 = 13 ∧ ¬r2 = 15) ∧ r3 < 16 ∧ ¬r3 = 13 ∧ ¬r3 = 15) ∧
            asm_ok (Inst (Arith (Binop b r1 r2 (Imm w)))) arm7_config =
                ((r1 < 16 ∧ ¬r1 = 13 ∧ ¬r1 = 15) ∧
                  (r2 < 16 ∧ ¬r2 = 13 ∧ ¬r2 = 15) ∧ (b = Xor ∧ w = -int_of_num 1 ∨ arm7_valid_imm (Sum.inl b) w)) ∧
              asm_ok (Inst (Arith (Shift s r1 r2 n))) arm7_config =
                  ((r1 < 16 ∧ ¬r1 = 13 ∧ ¬r1 = 15) ∧
                    (r2 < 16 ∧ ¬r2 = 13 ∧ ¬r2 = 15) ∧
                      match n with
                      | .Reg r => r < 16 ∧ ¬r = 13 ∧ ¬r = 15
                      | .Imm i =>
                        (i = int_of_num 0 → s = Lsl) ∧
                          int_of_num 0 ≤ i ∧ i < int_of_num (arch_width_bits (arch_wordsize ARMv7))) ∧
                asm_ok (Inst (Arith (asm.Div r1 r2 r3))) arm7_config = False ∧
                  asm_ok (Inst (Arith (LongMul r1 r2 r3 r4))) arm7_config =
                      ((r1 < 16 ∧ ¬r1 = 13 ∧ ¬r1 = 15) ∧
                        (r2 < 16 ∧ ¬r2 = 13 ∧ ¬r2 = 15) ∧
                          (r3 < 16 ∧ ¬r3 = 13 ∧ ¬r3 = 15) ∧ (r4 < 16 ∧ ¬r4 = 13 ∧ ¬r4 = 15) ∧ ¬r1 = r2) ∧
                    asm_ok (Inst (Arith (LongDiv r1 r2 r3 r4 r5))) arm7_config = False ∧
                      asm_ok (Inst (Arith (AddCarry r1 r2 r3 r4))) arm7_config =
                          ((r1 < 16 ∧ ¬r1 = 13 ∧ ¬r1 = 15) ∧
                            (r2 < 16 ∧ ¬r2 = 13 ∧ ¬r2 = 15) ∧
                              (r3 < 16 ∧ ¬r3 = 13 ∧ ¬r3 = 15) ∧ r4 < 16 ∧ ¬r4 = 13 ∧ ¬r4 = 15) ∧
                        asm_ok (Inst (Arith (AddOverflow r1 r2 r3 r4))) arm7_config =
                            ((r1 < 16 ∧ ¬r1 = 13 ∧ ¬r1 = 15) ∧
                              (r2 < 16 ∧ ¬r2 = 13 ∧ ¬r2 = 15) ∧
                                (r3 < 16 ∧ ¬r3 = 13 ∧ ¬r3 = 15) ∧ r4 < 16 ∧ ¬r4 = 13 ∧ ¬r4 = 15) ∧
                          asm_ok (Inst (Arith (SubOverflow r1 r2 r3 r4))) arm7_config =
                              ((r1 < 16 ∧ ¬r1 = 13 ∧ ¬r1 = 15) ∧
                                (r2 < 16 ∧ ¬r2 = 13 ∧ ¬r2 = 15) ∧
                                  (r3 < 16 ∧ ¬r3 = 13 ∧ ¬r3 = 15) ∧ r4 < 16 ∧ ¬r4 = 13 ∧ ¬r4 = 15) ∧
                            asm_ok (Inst (Arith (IMul rd ra rb ro))) arm7_config =
                                ((rd < 16 ∧ ¬rd = 13 ∧ ¬rd = 15) ∧
                                  (ra < 16 ∧ ¬ra = 13 ∧ ¬ra = 15) ∧
                                    (rb < 16 ∧ ¬rb = 13 ∧ ¬rb = 15) ∧ (ro < 16 ∧ ¬ro = 13 ∧ ¬ro = 15) ∧ ¬rd = ro) ∧
                              asm_ok (Inst (Arith (IDiv rq rr ra rb))) arm7_config = False ∧
                                asm_ok (Inst (Mem Load r1 (Addr r2 w))) arm7_config =
                                    ((r1 < 16 ∧ ¬r1 = 13 ∧ ¬r1 = 15) ∧
                                      (r2 < 16 ∧ ¬r2 = 13 ∧ ¬r2 = 15) ∧ -int_of_num 4095 ≤ w ∧ w ≤ int_of_num 4095) ∧
                                  asm_ok (Inst (Mem Load8 r1 (Addr r2 w))) arm7_config =
                                      ((r1 < 16 ∧ ¬r1 = 13 ∧ ¬r1 = 15) ∧
                                        (r2 < 16 ∧ ¬r2 = 13 ∧ ¬r2 = 15) ∧ -int_of_num 4095 ≤ w ∧ w ≤ int_of_num 4095) ∧
                                    asm_ok (Inst (Mem Load16 r1 (Addr r2 w))) arm7_config =
                                        ((r1 < 16 ∧ ¬r1 = 13 ∧ ¬r1 = 15) ∧
                                          (r2 < 16 ∧ ¬r2 = 13 ∧ ¬r2 = 15) ∧ -int_of_num 255 ≤ w ∧ w ≤ int_of_num 255) ∧
                                      asm_ok (Inst (Mem Load32 r1 (Addr r2 w))) arm7_config =
                                          ((r1 < 16 ∧ ¬r1 = 13 ∧ ¬r1 = 15) ∧
                                            (r2 < 16 ∧ ¬r2 = 13 ∧ ¬r2 = 15) ∧
                                              -int_of_num 4095 ≤ w ∧ w ≤ int_of_num 4095) ∧
                                        asm_ok (Inst (Mem Store r1 (Addr r2 w))) arm7_config =
                                            ((r1 < 16 ∧ ¬r1 = 13 ∧ ¬r1 = 15) ∧
                                              (r2 < 16 ∧ ¬r2 = 13 ∧ ¬r2 = 15) ∧
                                                -int_of_num 4095 ≤ w ∧ w ≤ int_of_num 4095) ∧
                                          asm_ok (Inst (Mem Store8 r1 (Addr r2 w))) arm7_config =
                                              ((r1 < 16 ∧ ¬r1 = 13 ∧ ¬r1 = 15) ∧
                                                (r2 < 16 ∧ ¬r2 = 13 ∧ ¬r2 = 15) ∧
                                                  -int_of_num 4095 ≤ w ∧ w ≤ int_of_num 4095) ∧
                                            asm_ok (Inst (Mem Store16 r1 (Addr r2 w))) arm7_config =
                                                ((r1 < 16 ∧ ¬r1 = 13 ∧ ¬r1 = 15) ∧
                                                  (r2 < 16 ∧ ¬r2 = 13 ∧ ¬r2 = 15) ∧
                                                    -int_of_num 255 ≤ w ∧ w ≤ int_of_num 255) ∧
                                              asm_ok (Inst (Mem Store32 r1 (Addr r2 w))) arm7_config =
                                                  ((r1 < 16 ∧ ¬r1 = 13 ∧ ¬r1 = 15) ∧
                                                    (r2 < 16 ∧ ¬r2 = 13 ∧ ¬r2 = 15) ∧
                                                      -int_of_num 4095 ≤ w ∧ w ≤ int_of_num 4095) ∧
                                                asm_ok (Inst (FP (FPLess r d1 d2))) arm7_config =
                                                    ((r < 16 ∧ ¬r = 13 ∧ ¬r = 15) ∧ d1 < 31 ∧ d2 < 31) ∧
                                                  asm_ok (Inst (FP (FPLessEqual r d1 d2))) arm7_config =
                                                      ((r < 16 ∧ ¬r = 13 ∧ ¬r = 15) ∧ d1 < 31 ∧ d2 < 31) ∧
                                                    asm_ok (Inst (FP (FPEqual r d1 d2))) arm7_config =
                                                        ((r < 16 ∧ ¬r = 13 ∧ ¬r = 15) ∧ d1 < 31 ∧ d2 < 31) ∧
                                                      asm_ok (Inst (FP (FPMov d1 d2))) arm7_config = (d1 < 31 ∧ d2 < 31) ∧
                                                        asm_ok (Inst (FP (FPMovToReg r1 r2 d))) arm7_config =
                                                            ((r1 < 16 ∧ ¬r1 = 13 ∧ ¬r1 = 15) ∧
                                                              (arch_width_bits (arch_wordsize ARMv7) = 32 →
                                                                  ¬r1 = r2 ∧ r2 < 16 ∧ ¬r2 = 13 ∧ ¬r2 = 15) ∧
                                                                d < 31) ∧
                                                          asm_ok (Inst (FP (FPMovFromReg d r1 r2))) arm7_config =
                                                              ((r1 < 16 ∧ ¬r1 = 13 ∧ ¬r1 = 15) ∧
                                                                (arch_width_bits (arch_wordsize ARMv7) = 32 →
                                                                    ¬r1 = r2 ∧ r2 < 16 ∧ ¬r2 = 13 ∧ ¬r2 = 15) ∧
                                                                  d < 31) ∧
                                                            asm_ok (Inst (FP (FPToInt r d))) arm7_config =
                                                                (r < 31 ∧ d < 31) ∧
                                                              asm_ok (Inst (FP (FPFromInt d r))) arm7_config =
                                                                  (r < 31 ∧ d < 31) ∧
                                                                asm_ok (Inst (FP (FPAbs d1 d2))) arm7_config =
                                                                    (d1 < 31 ∧ d2 < 31) ∧
                                                                  asm_ok (Inst (FP (FPNeg d1 d2))) arm7_config =
                                                                      (d1 < 31 ∧ d2 < 31) ∧
                                                                    asm_ok (Inst (FP (FPSqrt d1 d2))) arm7_config =
                                                                        (d1 < 31 ∧ d2 < 31) ∧
                                                                      asm_ok (Inst (FP (FPAdd d1 d2 d3))) arm7_config =
                                                                          (d1 < 31 ∧ d2 < 31 ∧ d3 < 31) ∧
                                                                        asm_ok (Inst (FP (FPSub d1 d2 d3))) arm7_config =
                                                                            (d1 < 31 ∧ d2 < 31 ∧ d3 < 31) ∧
                                                                          asm_ok (Inst (FP (FPMul d1 d2 d3)))
                                                                                arm7_config =
                                                                              (d1 < 31 ∧ d2 < 31 ∧ d3 < 31) ∧
                                                                            asm_ok (Inst (FP (FPDiv d1 d2 d3)))
                                                                                  arm7_config =
                                                                                (d1 < 31 ∧ d2 < 31 ∧ d3 < 31) ∧
                                                                              asm_ok (Inst (FP (FPFma d1 d2 d3)))
                                                                                    arm7_config =
                                                                                  (d1 < 31 ∧ d2 < 31 ∧ d3 < 31) ∧
                                                                                asm_ok (Jump w) arm7_config =
                                                                                    (-int_of_num 33554424 ≤ w ∧
                                                                                      w ≤ int_of_num 33554439 ∧
                                                                                        int_divides (int_of_num 4) w) ∧
                                                                                  asm_ok (JumpCmp x r1 (Reg r2) w)
                                                                                        arm7_config =
                                                                                      ((-int_of_num 33554420 ≤ w ∧
                                                                                          w ≤ int_of_num 33554443 ∧
                                                                                            int_divides (int_of_num 4)
                                                                                              w) ∧
                                                                                        (r1 < 16 ∧ ¬r1 = 13 ∧ ¬r1 = 15) ∧
                                                                                          r2 < 16 ∧ ¬r2 = 13 ∧ ¬r2 = 15) ∧
                                                                                    asm_ok (JumpCmp x r1 (Imm i) w)
                                                                                          arm7_config =
                                                                                        ((-int_of_num 33554420 ≤ w ∧
                                                                                            w ≤ int_of_num 33554443 ∧
                                                                                              int_divides (int_of_num 4)
                                                                                                w) ∧
                                                                                          (r1 < 16 ∧
                                                                                              ¬r1 = 13 ∧ ¬r1 = 15) ∧
                                                                                            arm7_valid_imm (Sum.inr x)
                                                                                              i) ∧
                                                                                      asm_ok (Call r_1) arm7_config =
                                                                                          (-int_of_num 33554424 ≤ r_1 ∧
                                                                                            r_1 ≤ int_of_num 33554439 ∧
                                                                                              int_divides (int_of_num 4)
                                                                                                r_1) ∧
                                                                                        asm_ok (JumpReg r) arm7_config =
                                                                                            (r < 16 ∧ ¬r = 13 ∧ ¬r = 15) ∧
                                                                                          asm_ok (Loc r w) arm7_config =
                                                                                            ((r < 16 ∧
                                                                                                ¬r = 13 ∧ ¬r = 15) ∧
                                                                                              -int_of_num 2147483648 ≤ w ∧
                                                                                                w ≤
                                                                                                    int_of_num
                                                                                                      2147483647 ∧
                                                                                                  int_divides
                                                                                                    (int_of_num 4) w) := by
  intro r_1
  cases n <;>
    simp [asm_ok, asm.inst_ok, asm.arith_ok, asm.reg_imm_ok, asm.reg_ok, MEM,
      asm.fp_ok, asm.fp_reg_ok, asm.cmp_ok, arm7_config, asm.isa_bits,
      asm.addr_offset_ok, asm.hw_offset_ok, asm.byte_offset_ok, asm.int_offset_ok,
      asm.jump_offset_ok, asm.cjump_offset_ok, asm.loc_offset_ok, asm.offset_ok,
      arch_width_bits, arch_wordsize, int_of_num, ne_eq, and_assoc]

end arm7_target
