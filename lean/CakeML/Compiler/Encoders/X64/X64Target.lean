import CakeML.Compiler.Encoders.Asm.AsmProps
import CakeML.L3MachineCode.X64.Step.X64Step

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace x64_target
open HOL
open asm (AddCarry AddOverflow Addr Arith Binop Call Const FP FPAbs FPAdd FPDiv FPEqual FPFma FPFromInt FPLess FPLessEqual FPMov FPMovFromReg FPMovToReg FPMul FPNeg FPSqrt FPSub FPToInt IDiv IMul Imm Inst Jump JumpCmp JumpReg Load Load16 Load32 Load8 Loc LongDiv LongMul Lower Mem NotEqual NotLess NotLower NotTest Reg Shift Skip Store Store16 Store32 Store8 SubOverflow Test Xor addr architecture arith asm asm_config binop cmp fp inst memop reg_imm x86_64)
open asmProps (target)
open asmSem (is_test)
open ast (Asr Lsl Lsr Ror shift)
open set_sep (fun2set)
open x64 (MXCSR SSE Zbase Zbinop_name Zbit_test_name Zcond Zcond2num Zdest_src Zeflags Zimm_rm Zmonop_name Zreg Zrm Zsize e_imm32 encode exception instruction num2Zreg sse_binop sse_logic x64_state xmm_mem)
open x64_step (NextStateX64)

/- HOL4: x64_next = THE ∘ NextStateX64 -/
def x64_next : x64_state → x64_state := THE ∘ NextStateX64

/- HOL4: ∀ms.
    x64_ok ms ⇔
    ¬ms.MXCSR.FZ ∧ ms.MXCSR.PM ∧ ms.MXCSR.UM ∧ ms.MXCSR.OM ∧ ms.MXCSR.ZM ∧ ms.MXCSR.DM ∧ ms.MXCSR.IM ∧ ¬ms.MXCSR.DAZ ∧
    ms.MXCSR.RC = 0w ∧ ms.exception = NoException -/
def x64_ok (ms : x64_state) : Prop :=
  ¬MXCSR.FZ (x64_state.MXCSR ms) ∧
    MXCSR.PM (x64_state.MXCSR ms) ∧
      MXCSR.UM (x64_state.MXCSR ms) ∧
        MXCSR.OM (x64_state.MXCSR ms) ∧
          MXCSR.ZM (x64_state.MXCSR ms) ∧
            MXCSR.DM (x64_state.MXCSR ms) ∧
              MXCSR.IM (x64_state.MXCSR ms) ∧
                ¬MXCSR.DAZ (x64_state.MXCSR ms) ∧
                  MXCSR.RC (x64_state.MXCSR ms) = n2w 0 ∧ x64_state.exception ms = exception.NoException

/- HOL4: ∀n. total_num2Zreg n = if n < 16 then num2Zreg n else RAX -/
def total_num2Zreg (n : Nat) : Zreg := if n < 16 then num2Zreg n else Zreg.RAX

/- HOL4: x64_bop Add = Zadd ∧ x64_bop Sub = Zsub ∧ x64_bop And = Zand ∧ x64_bop Or = Zor ∧ x64_bop Xor = Zxor -/
def x64_bop : binop → Zbinop_name
  | asm.Add => Zbinop_name.Zadd
  | asm.Sub => Zbinop_name.Zsub
  | asm.And => Zbinop_name.Zand
  | asm.Or => Zbinop_name.Zor
  | Xor => Zbinop_name.Zxor

/- HOL4: x64_sh Lsl = Zshl ∧ x64_sh Lsr = Zshr ∧ x64_sh Asr = Zsar ∧ x64_sh Ror = Zror -/
def x64_sh : shift → Zbinop_name
  | Lsl => Zbinop_name.Zshl
  | Lsr => Zbinop_name.Zshr
  | Asr => Zbinop_name.Zsar
  | Ror => Zbinop_name.Zror

/- HOL4: x64_cmp Less = Z_L ∧ x64_cmp Lower = Z_B ∧ x64_cmp Equal = Z_E ∧ x64_cmp Test = Z_E ∧ x64_cmp NotLess = Z_NL ∧
  x64_cmp NotLower = Z_NB ∧ x64_cmp NotEqual = Z_NE ∧ x64_cmp NotTest = Z_NE -/
def x64_cmp : cmp → Zcond
  | asm.Less => Zcond.Z_L
  | Lower => Zcond.Z_B
  | asm.Equal => Zcond.Z_E
  | Test => Zcond.Z_E
  | NotLess => Zcond.Z_NL
  | NotLower => Zcond.Z_NB
  | NotEqual => Zcond.Z_NE
  | NotTest => Zcond.Z_NE

/- HOL4: ∀dst.
    x64_fix_nan_ast dst =
    [SSE (COMISD (n2w dst,xmm_reg (n2w dst))); Zjcc (Z_NP,5w); SSE (PCMPEQQ (n2w dst,xmm_reg (n2w dst)))] -/
def x64_fix_nan_ast (dst : Nat) : List instruction :=
  [instruction.SSE (SSE.COMISD (n2w dst, xmm_mem.xmm_reg (n2w dst))), instruction.Zjcc (Zcond.Z_NP, n2w 5),
    instruction.SSE (SSE.PCMPEQQ (n2w dst, xmm_mem.xmm_reg (n2w dst)))]

/- HOL4: x64_ast (Inst Skip) = [Znop 1] ∧
  x64_ast (Inst (Const r i)) =
  (let
     i = i2w i;
     sz = if (63 >< 31) i = 0w then Z32 else Z64
   in
     if i = 0w then [Zbinop (Zxor,Z32,Zrm_r (Zr (total_num2Zreg r),total_num2Zreg r))]
     else [Zmov (Z_ALWAYS,sz,Zrm_i (Zr (total_num2Zreg r),i))]) ∧
  x64_ast (Inst (Arith (Binop bop r1 r2 (Reg r3)))) =
  (let
     a = (Z64,Zrm_r (Zr (total_num2Zreg r1),total_num2Zreg r3))
   in
     [if bop = Or ∧ r2 = r3 then Zmov (Z_ALWAYS,a) else Zbinop (x64_bop bop,a)]) ∧
  x64_ast (Inst (Arith (Binop bop r v0 (Imm i)))) =
  [if bop = Xor ∧ i = -1 then Zmonop (Znot,Z64,Zr (total_num2Zreg r))
   else Zbinop (x64_bop bop,Z64,Zrm_i (Zr (total_num2Zreg r),i2w i))] ∧
  x64_ast (Inst (Arith (Shift sh r v1 (Imm i)))) = [Zbinop (x64_sh sh,Z64,Zrm_i (Zr (total_num2Zreg r),i2w i))] ∧
  x64_ast (Inst (Arith (Shift sh r1 v2 (Reg r2)))) =
  [Zbinop (x64_sh sh,Z64,Zrm_r (Zr (total_num2Zreg r1),total_num2Zreg r2))] ∧
  x64_ast (Inst (Arith (Div v3 v4 v5))) = [] ∧
  x64_ast (Inst (Arith (LongMul v6 v7 v8 r))) = [Zmul (Z64,Zr (total_num2Zreg r))] ∧
  x64_ast (Inst (Arith (LongDiv v9 v10 v11 v12 r))) = [Zdiv (Z64,Zr (total_num2Zreg r))] ∧
  x64_ast (Inst (Arith (IMul rd v13 rb ro))) =
  [Zimul2 (Z64,total_num2Zreg rd,Zr (total_num2Zreg rb)); Zset (Z_O,4 ≤ ro,Zr (total_num2Zreg ro));
   Zmovzx (Z8 T,Zr_rm (total_num2Zreg ro,Zr (total_num2Zreg ro)),if ro < 4 then Z32 else Z64)] ∧
  x64_ast (Inst (Arith (IDiv v14 v15 v16 rb))) =
  [Zmov (Z_ALWAYS,Z64,Zrm_r (Zr (total_num2Zreg 2),total_num2Zreg 0));
   Zbinop (Zsar,Z64,Zrm_i (Zr (total_num2Zreg 2),63w)); Zidiv (Z64,Zr (total_num2Zreg rb))] ∧
  x64_ast (Inst (Arith (AddCarry r1 r2 r3 r4))) =
  [Zbinop (Zcmp,Z64,Zrm_i (Zr (total_num2Zreg r4),1w)); Zcmc;
   Zbinop (Zadc,Z64,Zrm_r (Zr (total_num2Zreg r1),total_num2Zreg r3));
   Zmov (Z_ALWAYS,Z32,Zrm_i (Zr (total_num2Zreg r4),0w)); Zset (Z_B,T,Zr (total_num2Zreg r4))] ∧
  x64_ast (Inst (Arith (AddOverflow r1 v17 r2 r3))) =
  [Zbinop (Zadd,Z64,Zrm_r (Zr (total_num2Zreg r1),total_num2Zreg r2));
   Zmov (Z_ALWAYS,Z32,Zrm_i (Zr (total_num2Zreg r3),0w)); Zset (Z_O,T,Zr (total_num2Zreg r3))] ∧
  x64_ast (Inst (Arith (SubOverflow r1 v18 r2 r3))) =
  [Zbinop (Zsub,Z64,Zrm_r (Zr (total_num2Zreg r1),total_num2Zreg r2));
   Zmov (Z_ALWAYS,Z32,Zrm_i (Zr (total_num2Zreg r3),0w)); Zset (Z_O,T,Zr (total_num2Zreg r3))] ∧
  x64_ast (Inst (Mem Load r1 (Addr r2 a))) =
  [Zmov (Z_ALWAYS,Z64,Zr_rm (total_num2Zreg r1,Zm (NONE,ZregBase (total_num2Zreg r2),i2w a)))] ∧
  x64_ast (Inst (Mem Load32 r1 (Addr r2 a))) =
  [Zmov (Z_ALWAYS,Z32,Zr_rm (total_num2Zreg r1,Zm (NONE,ZregBase (total_num2Zreg r2),i2w a)))] ∧
  x64_ast (Inst (Mem Load16 r1 (Addr r2 a))) =
  [Zmovzx (Z16,Zr_rm (total_num2Zreg r1,Zm (NONE,ZregBase (total_num2Zreg r2),i2w a)),Z64)] ∧
  x64_ast (Inst (Mem Load8 r1 (Addr r2 a))) =
  [Zmovzx (Z8 T,Zr_rm (total_num2Zreg r1,Zm (NONE,ZregBase (total_num2Zreg r2),i2w a)),Z64)] ∧
  x64_ast (Inst (Mem Store r1 (Addr r2 a))) =
  [Zmov (Z_ALWAYS,Z64,Zrm_r (Zm (NONE,ZregBase (total_num2Zreg r2),i2w a),total_num2Zreg r1))] ∧
  x64_ast (Inst (Mem Store32 r1 (Addr r2 a))) =
  [Zmov (Z_ALWAYS,Z32,Zrm_r (Zm (NONE,ZregBase (total_num2Zreg r2),i2w a),total_num2Zreg r1))] ∧
  x64_ast (Inst (Mem Store16 r1 (Addr r2 a))) =
  [Zmov (Z_ALWAYS,Z16,Zrm_r (Zm (NONE,ZregBase (total_num2Zreg r2),i2w a),total_num2Zreg r1))] ∧
  x64_ast (Inst (Mem Store8 r1 (Addr r2 a))) =
  [Zmov (Z_ALWAYS,Z8 (3 < r1),Zrm_r (Zm (NONE,ZregBase (total_num2Zreg r2),i2w a),total_num2Zreg r1))] ∧
  x64_ast (Inst (FP (FPLess n d1 d2))) =
  [SSE (COMISD (n2w d1,xmm_reg (n2w d2))); Zmov (Z_ALWAYS,Z32,Zrm_i (Zr (total_num2Zreg n),0w)); Zjcc (Z_P,4w);
   Zset (Z_B,T,Zr (total_num2Zreg n))] ∧
  x64_ast (Inst (FP (FPLessEqual n d1 d2))) =
  [SSE (COMISD (n2w d1,xmm_reg (n2w d2))); Zmov (Z_ALWAYS,Z32,Zrm_i (Zr (total_num2Zreg n),0w)); Zjcc (Z_P,4w);
   Zset (Z_NA,T,Zr (total_num2Zreg n))] ∧
  x64_ast (Inst (FP (FPEqual n d1 d2))) =
  [SSE (COMISD (n2w d1,xmm_reg (n2w d2))); Zmov (Z_ALWAYS,Z32,Zrm_i (Zr (total_num2Zreg n),0w)); Zjcc (Z_P,4w);
   Zset (Z_E,T,Zr (total_num2Zreg n))] ∧
  x64_ast (Inst (FP (FPMov d1 d2))) = [SSE (MOVSD (xmm_reg (n2w d1),xmm_reg (n2w d2)))] ∧
  x64_ast (Inst (FP (FPAbs d1 d2))) =
  [SSE (PCMPEQQ (n2w d1,xmm_reg (n2w d1))); SSE (PSRLQ_imm (n2w d1,1w));
   SSE (logic_PD (sse_and,n2w d1,xmm_reg (n2w d2)))] ∧
  x64_ast (Inst (FP (FPNeg d1 d2))) =
  [SSE (PCMPEQQ (n2w d1,xmm_reg (n2w d1))); SSE (PSLLQ_imm (n2w d1,63w));
   SSE (logic_PD (sse_xor,n2w d1,xmm_reg (n2w d2)))] ∧
  x64_ast (Inst (FP (FPSqrt d1 d2))) = SSE (SQRTSD (n2w d1,xmm_reg (n2w d2)))::x64_fix_nan_ast d1 ∧
  x64_ast (Inst (FP (FPAdd d1 v19 d2))) = SSE (bin_SD (sse_add,n2w d1,xmm_reg (n2w d2)))::x64_fix_nan_ast d1 ∧
  x64_ast (Inst (FP (FPSub d1 v20 d2))) = SSE (bin_SD (sse_sub,n2w d1,xmm_reg (n2w d2)))::x64_fix_nan_ast d1 ∧
  x64_ast (Inst (FP (FPMul d1 v21 d2))) = SSE (bin_SD (sse_mul,n2w d1,xmm_reg (n2w d2)))::x64_fix_nan_ast d1 ∧
  x64_ast (Inst (FP (FPDiv d1 v22 d2))) = SSE (bin_SD (sse_div,n2w d1,xmm_reg (n2w d2)))::x64_fix_nan_ast d1 ∧
  x64_ast (Inst (FP (FPFma v23 v24 v25))) = [Znop 1] ∧
  x64_ast (Inst (FP (FPMovToReg r1 r2 d))) = [SSE (MOV_D_Q (F,T,n2w d,Zr (total_num2Zreg r1)))] ∧
  x64_ast (Inst (FP (FPMovFromReg d r1 r2))) = [SSE (MOV_D_Q (T,T,n2w d,Zr (total_num2Zreg r1)))] ∧
  x64_ast (Inst (FP (FPToInt d1 d2))) =
  [SSE (CVTPD2DQ (F,n2w d1,xmm_reg (n2w d2))); SSE (PSLLDQ (n2w d1,12w)); SSE (PSRLDQ (n2w d1,12w))] ∧
  x64_ast (Inst (FP (FPFromInt d1 d2))) = [SSE (CVTDQ2PD (n2w d1,xmm_reg (n2w d2)))] ∧
  x64_ast (Jump a) = [Zjcc (Z_ALWAYS,i2w a − 5w)] ∧
  x64_ast (JumpCmp cmp r1 (Reg r2) a) =
  [Zbinop (if is_test cmp then Ztest else Zcmp,Z64,Zrm_r (Zr (total_num2Zreg r1),total_num2Zreg r2));
   Zjcc (x64_cmp cmp,i2w a − 9w)] ∧
  x64_ast (JumpCmp cmp r (Imm i) a) =
  (let
     width = if ¬is_test cmp ∧ 0xFFFFFFFFFFFFFF80w ≤ i2w i ∧ i2w i ≤ 127w then 10w else if r = 0 then 12w else 13w
   in
     [Zbinop (if is_test cmp then Ztest else Zcmp,Z64,Zrm_i (Zr (total_num2Zreg r),i2w i));
      Zjcc (x64_cmp cmp,i2w a − width)]) ∧ x64_ast (Call v26) = [] ∧
  x64_ast (JumpReg r) = [Zjmp (Zr (total_num2Zreg r))] ∧
  x64_ast (Loc r i) = [Zlea (Z64,Zr_rm (total_num2Zreg r,Zm (NONE,ZripBase,i2w i − 7w)))] -/
def x64_ast : asm → List instruction
  | Inst Skip => [instruction.Znop 1]
  | Inst (Const r i) =>
    let i := (i2w i : word (Fin 64));
    let sz := if (word_extract 63 31 i : word (Fin 33)) = n2w 0 then Zsize.Z32 else Zsize.Z64;
    if i = n2w 0 then
      [instruction.Zbinop (Zbinop_name.Zxor, Zsize.Z32, Zdest_src.Zrm_r (Zrm.Zr (total_num2Zreg r), total_num2Zreg r))]
    else [instruction.Zmov (Zcond.Z_ALWAYS, sz, Zdest_src.Zrm_i (Zrm.Zr (total_num2Zreg r), i))]
  | Inst (Arith (Binop bop r1 r2 (Reg r3))) =>
    let a := (Zsize.Z64, Zdest_src.Zrm_r (Zrm.Zr (total_num2Zreg r1), total_num2Zreg r3));
    [if bop = asm.Or ∧ r2 = r3 then instruction.Zmov (Zcond.Z_ALWAYS, a) else instruction.Zbinop (x64_bop bop, a)]
  | Inst (Arith (Binop bop r v0 (Imm i))) =>
    [if bop = Xor ∧ i = -int_of_num 1 then instruction.Zmonop (Zmonop_name.Znot, Zsize.Z64, Zrm.Zr (total_num2Zreg r))
      else instruction.Zbinop (x64_bop bop, Zsize.Z64, Zdest_src.Zrm_i (Zrm.Zr (total_num2Zreg r), i2w i))]
  | Inst (Arith (Shift sh r v1 (Imm i))) =>
    [instruction.Zbinop (x64_sh sh, Zsize.Z64, Zdest_src.Zrm_i (Zrm.Zr (total_num2Zreg r), i2w i))]
  | Inst (Arith (Shift sh r1 v2 (Reg r2))) =>
    [instruction.Zbinop (x64_sh sh, Zsize.Z64, Zdest_src.Zrm_r (Zrm.Zr (total_num2Zreg r1), total_num2Zreg r2))]
  | Inst (Arith (asm.Div v3 v4 v5)) => []
  | Inst (Arith (LongMul v6 v7 v8 r)) => [instruction.Zmul (Zsize.Z64, Zrm.Zr (total_num2Zreg r))]
  | Inst (Arith (LongDiv v9 v10 v11 v12 r)) => [instruction.Zdiv (Zsize.Z64, Zrm.Zr (total_num2Zreg r))]
  | Inst (Arith (IMul rd v13 rb ro)) =>
    [instruction.Zimul2 (Zsize.Z64, total_num2Zreg rd, Zrm.Zr (total_num2Zreg rb)),
      instruction.Zset (Zcond.Z_O, 4 ≤ ro, Zrm.Zr (total_num2Zreg ro)),
      instruction.Zmovzx
        (Zsize.Z8 True, Zdest_src.Zr_rm (total_num2Zreg ro, Zrm.Zr (total_num2Zreg ro)),
          if ro < 4 then Zsize.Z32 else Zsize.Z64)]
  | Inst (Arith (IDiv v14 v15 v16 rb)) =>
    [instruction.Zmov (Zcond.Z_ALWAYS, Zsize.Z64, Zdest_src.Zrm_r (Zrm.Zr (total_num2Zreg 2), total_num2Zreg 0)),
      instruction.Zbinop (Zbinop_name.Zsar, Zsize.Z64, Zdest_src.Zrm_i (Zrm.Zr (total_num2Zreg 2), n2w 63)),
      instruction.Zidiv (Zsize.Z64, Zrm.Zr (total_num2Zreg rb))]
  | Inst (Arith (AddCarry r1 r2 r3 r4)) =>
    [instruction.Zbinop (Zbinop_name.Zcmp, Zsize.Z64, Zdest_src.Zrm_i (Zrm.Zr (total_num2Zreg r4), n2w 1)),
      instruction.Zcmc,
      instruction.Zbinop (Zbinop_name.Zadc, Zsize.Z64, Zdest_src.Zrm_r (Zrm.Zr (total_num2Zreg r1), total_num2Zreg r3)),
      instruction.Zmov (Zcond.Z_ALWAYS, Zsize.Z32, Zdest_src.Zrm_i (Zrm.Zr (total_num2Zreg r4), n2w 0)),
      instruction.Zset (Zcond.Z_B, True, Zrm.Zr (total_num2Zreg r4))]
  | Inst (Arith (AddOverflow r1 v17 r2 r3)) =>
    [instruction.Zbinop (Zbinop_name.Zadd, Zsize.Z64, Zdest_src.Zrm_r (Zrm.Zr (total_num2Zreg r1), total_num2Zreg r2)),
      instruction.Zmov (Zcond.Z_ALWAYS, Zsize.Z32, Zdest_src.Zrm_i (Zrm.Zr (total_num2Zreg r3), n2w 0)),
      instruction.Zset (Zcond.Z_O, True, Zrm.Zr (total_num2Zreg r3))]
  | Inst (Arith (SubOverflow r1 v18 r2 r3)) =>
    [instruction.Zbinop (Zbinop_name.Zsub, Zsize.Z64, Zdest_src.Zrm_r (Zrm.Zr (total_num2Zreg r1), total_num2Zreg r2)),
      instruction.Zmov (Zcond.Z_ALWAYS, Zsize.Z32, Zdest_src.Zrm_i (Zrm.Zr (total_num2Zreg r3), n2w 0)),
      instruction.Zset (Zcond.Z_O, True, Zrm.Zr (total_num2Zreg r3))]
  | Inst (Mem Load r1 (Addr r2 a)) =>
    [instruction.Zmov
        (Zcond.Z_ALWAYS, Zsize.Z64,
          Zdest_src.Zr_rm (total_num2Zreg r1, Zrm.Zm (none, Zbase.ZregBase (total_num2Zreg r2), i2w a)))]
  | Inst (Mem Load32 r1 (Addr r2 a)) =>
    [instruction.Zmov
        (Zcond.Z_ALWAYS, Zsize.Z32,
          Zdest_src.Zr_rm (total_num2Zreg r1, Zrm.Zm (none, Zbase.ZregBase (total_num2Zreg r2), i2w a)))]
  | Inst (Mem Load16 r1 (Addr r2 a)) =>
    [instruction.Zmovzx
        (Zsize.Z16, Zdest_src.Zr_rm (total_num2Zreg r1, Zrm.Zm (none, Zbase.ZregBase (total_num2Zreg r2), i2w a)),
          Zsize.Z64)]
  | Inst (Mem Load8 r1 (Addr r2 a)) =>
    [instruction.Zmovzx
        (Zsize.Z8 True, Zdest_src.Zr_rm (total_num2Zreg r1, Zrm.Zm (none, Zbase.ZregBase (total_num2Zreg r2), i2w a)),
          Zsize.Z64)]
  | Inst (Mem Store r1 (Addr r2 a)) =>
    [instruction.Zmov
        (Zcond.Z_ALWAYS, Zsize.Z64,
          Zdest_src.Zrm_r (Zrm.Zm (none, Zbase.ZregBase (total_num2Zreg r2), i2w a), total_num2Zreg r1))]
  | Inst (Mem Store32 r1 (Addr r2 a)) =>
    [instruction.Zmov
        (Zcond.Z_ALWAYS, Zsize.Z32,
          Zdest_src.Zrm_r (Zrm.Zm (none, Zbase.ZregBase (total_num2Zreg r2), i2w a), total_num2Zreg r1))]
  | Inst (Mem Store16 r1 (Addr r2 a)) =>
    [instruction.Zmov
        (Zcond.Z_ALWAYS, Zsize.Z16,
          Zdest_src.Zrm_r (Zrm.Zm (none, Zbase.ZregBase (total_num2Zreg r2), i2w a), total_num2Zreg r1))]
  | Inst (Mem Store8 r1 (Addr r2 a)) =>
    [instruction.Zmov
        (Zcond.Z_ALWAYS, Zsize.Z8 (3 < r1),
          Zdest_src.Zrm_r (Zrm.Zm (none, Zbase.ZregBase (total_num2Zreg r2), i2w a), total_num2Zreg r1))]
  | Inst (FP (FPLess n d1 d2)) =>
    [instruction.SSE (SSE.COMISD (n2w d1, xmm_mem.xmm_reg (n2w d2))),
      instruction.Zmov (Zcond.Z_ALWAYS, Zsize.Z32, Zdest_src.Zrm_i (Zrm.Zr (total_num2Zreg n), n2w 0)),
      instruction.Zjcc (Zcond.Z_P, n2w 4), instruction.Zset (Zcond.Z_B, True, Zrm.Zr (total_num2Zreg n))]
  | Inst (FP (FPLessEqual n d1 d2)) =>
    [instruction.SSE (SSE.COMISD (n2w d1, xmm_mem.xmm_reg (n2w d2))),
      instruction.Zmov (Zcond.Z_ALWAYS, Zsize.Z32, Zdest_src.Zrm_i (Zrm.Zr (total_num2Zreg n), n2w 0)),
      instruction.Zjcc (Zcond.Z_P, n2w 4), instruction.Zset (Zcond.Z_NA, True, Zrm.Zr (total_num2Zreg n))]
  | Inst (FP (FPEqual n d1 d2)) =>
    [instruction.SSE (SSE.COMISD (n2w d1, xmm_mem.xmm_reg (n2w d2))),
      instruction.Zmov (Zcond.Z_ALWAYS, Zsize.Z32, Zdest_src.Zrm_i (Zrm.Zr (total_num2Zreg n), n2w 0)),
      instruction.Zjcc (Zcond.Z_P, n2w 4), instruction.Zset (Zcond.Z_E, True, Zrm.Zr (total_num2Zreg n))]
  | Inst (FP (FPMov d1 d2)) =>
    [instruction.SSE (SSE.MOVSD (xmm_mem.xmm_reg (n2w d1), xmm_mem.xmm_reg (n2w d2)))]
  | Inst (FP (FPAbs d1 d2)) =>
    [instruction.SSE (SSE.PCMPEQQ (n2w d1, xmm_mem.xmm_reg (n2w d1))), instruction.SSE (SSE.PSRLQ_imm (n2w d1, n2w 1)),
      instruction.SSE (SSE.logic_PD (sse_logic.sse_and, n2w d1, xmm_mem.xmm_reg (n2w d2)))]
  | Inst (FP (FPNeg d1 d2)) =>
    [instruction.SSE (SSE.PCMPEQQ (n2w d1, xmm_mem.xmm_reg (n2w d1))), instruction.SSE (SSE.PSLLQ_imm (n2w d1, n2w 63)),
      instruction.SSE (SSE.logic_PD (sse_logic.sse_xor, n2w d1, xmm_mem.xmm_reg (n2w d2)))]
  | Inst (FP (FPSqrt d1 d2)) =>
    instruction.SSE (SSE.SQRTSD (n2w d1, xmm_mem.xmm_reg (n2w d2))) :: x64_fix_nan_ast d1
  | Inst (FP (FPAdd d1 v19 d2)) =>
    instruction.SSE (SSE.bin_SD (sse_binop.sse_add, n2w d1, xmm_mem.xmm_reg (n2w d2))) :: x64_fix_nan_ast d1
  | Inst (FP (FPSub d1 v20 d2)) =>
    instruction.SSE (SSE.bin_SD (sse_binop.sse_sub, n2w d1, xmm_mem.xmm_reg (n2w d2))) :: x64_fix_nan_ast d1
  | Inst (FP (FPMul d1 v21 d2)) =>
    instruction.SSE (SSE.bin_SD (sse_binop.sse_mul, n2w d1, xmm_mem.xmm_reg (n2w d2))) :: x64_fix_nan_ast d1
  | Inst (FP (FPDiv d1 v22 d2)) =>
    instruction.SSE (SSE.bin_SD (sse_binop.sse_div, n2w d1, xmm_mem.xmm_reg (n2w d2))) :: x64_fix_nan_ast d1
  | Inst (FP (FPFma v23 v24 v25)) => [instruction.Znop 1]
  | Inst (FP (FPMovToReg r1 r2 d)) =>
    [instruction.SSE (SSE.MOV_D_Q (False, True, n2w d, Zrm.Zr (total_num2Zreg r1)))]
  | Inst (FP (FPMovFromReg d r1 r2)) =>
    [instruction.SSE (SSE.MOV_D_Q (True, True, n2w d, Zrm.Zr (total_num2Zreg r1)))]
  | Inst (FP (FPToInt d1 d2)) =>
    [instruction.SSE (SSE.CVTPD2DQ (False, n2w d1, xmm_mem.xmm_reg (n2w d2))),
      instruction.SSE (SSE.PSLLDQ (n2w d1, n2w 12)), instruction.SSE (SSE.PSRLDQ (n2w d1, n2w 12))]
  | Inst (FP (FPFromInt d1 d2)) => [instruction.SSE (SSE.CVTDQ2PD (n2w d1, xmm_mem.xmm_reg (n2w d2)))]
  | Jump a => [instruction.Zjcc (Zcond.Z_ALWAYS, word_sub (i2w a) (n2w 5))]
  | JumpCmp cmp r1 (Reg r2) a =>
    [instruction.Zbinop
        (if is_test cmp then Zbinop_name.Ztest else Zbinop_name.Zcmp, Zsize.Z64,
          Zdest_src.Zrm_r (Zrm.Zr (total_num2Zreg r1), total_num2Zreg r2)),
      instruction.Zjcc (x64_cmp cmp, word_sub (i2w a) (n2w 9))]
  | JumpCmp cmp r (Imm i) a =>
    let width :=
      (if
            ¬is_test cmp ∧
              word_le (n2w 18446744073709551488 : word (Fin 64)) (i2w i) ∧ word_le (i2w i : word (Fin 64)) (n2w 127) then
          n2w 10
        else if r = 0 then n2w 12 else n2w 13 :
        word (Fin 64));
    [instruction.Zbinop
        (if is_test cmp then Zbinop_name.Ztest else Zbinop_name.Zcmp, Zsize.Z64,
          Zdest_src.Zrm_i (Zrm.Zr (total_num2Zreg r), i2w i)),
      instruction.Zjcc (x64_cmp cmp, word_sub (i2w a) width)]
  | Call v26 => []
  | JumpReg r => [instruction.Zjmp (Zrm.Zr (total_num2Zreg r))]
  | Loc r i =>
    [instruction.Zlea
        (Zsize.Z64, Zdest_src.Zr_rm (total_num2Zreg r, Zrm.Zm (none, Zbase.ZripBase, word_sub (i2w i) (n2w 7))))]

/- HOL4: x64_encode (Zjcc (cond',imm)) =
  (if cond' = Z_ALWAYS then 233w::e_imm32 imm
   else if cond' = Z_P then encode (Zjcc (cond',imm))
   else [15w; 128w ‖ n2w (Zcond2num cond')] ++ e_imm32 imm) ∧ x64_encode (SSE v) = encode (SSE v) ∧
  x64_encode (Zbinop v1) = encode (Zbinop v1) ∧ x64_encode (Zbit_test v2) = encode (Zbit_test v2) ∧
  x64_encode (Zcall v3) = encode (Zcall v3) ∧ x64_encode Zclc = encode Zclc ∧ x64_encode Zcmc = encode Zcmc ∧
  x64_encode (Zcmpxchg v4) = encode (Zcmpxchg v4) ∧ x64_encode (Zdiv v5) = encode (Zdiv v5) ∧
  x64_encode (Zidiv v6) = encode (Zidiv v6) ∧ x64_encode (Zimul v7) = encode (Zimul v7) ∧
  x64_encode (Zimul2 v8) = encode (Zimul2 v8) ∧ x64_encode (Zimul3 v9) = encode (Zimul3 v9) ∧
  x64_encode (Zjmp v11) = encode (Zjmp v11) ∧ x64_encode (Zlea v12) = encode (Zlea v12) ∧
  x64_encode Zleave = encode Zleave ∧ x64_encode (Zloop v13) = encode (Zloop v13) ∧
  x64_encode (Zmonop v14) = encode (Zmonop v14) ∧ x64_encode (Zmov v15) = encode (Zmov v15) ∧
  x64_encode (Zmovsx v16) = encode (Zmovsx v16) ∧ x64_encode (Zmovzx v17) = encode (Zmovzx v17) ∧
  x64_encode (Zmul v18) = encode (Zmul v18) ∧ x64_encode (Znop v19) = encode (Znop v19) ∧
  x64_encode (Zpop v20) = encode (Zpop v20) ∧ x64_encode (Zpush v21) = encode (Zpush v21) ∧
  x64_encode (Zret v22) = encode (Zret v22) ∧ x64_encode (Zset v23) = encode (Zset v23) ∧
  x64_encode Zstc = encode Zstc ∧ x64_encode (Zxadd v24) = encode (Zxadd v24) ∧
  x64_encode (Zxchg v25) = encode (Zxchg v25) -/
def x64_encode : instruction → List (word (Fin 8))
  | instruction.Zjcc (cond', imm) =>
    if cond' = Zcond.Z_ALWAYS then n2w 233 :: e_imm32 imm
    else
      if cond' = Zcond.Z_P then encode (instruction.Zjcc (cond', imm))
      else APPEND [n2w 15, word_or (n2w 128) (n2w (Zcond2num cond'))] (e_imm32 imm)
  | instruction.SSE v => encode (instruction.SSE v)
  | instruction.Zbinop v1 => encode (instruction.Zbinop v1)
  | instruction.Zbit_test v2 => encode (instruction.Zbit_test v2)
  | instruction.Zcall v3 => encode (instruction.Zcall v3)
  | instruction.Zclc => encode instruction.Zclc
  | instruction.Zcmc => encode instruction.Zcmc
  | instruction.Zcmpxchg v4 => encode (instruction.Zcmpxchg v4)
  | instruction.Zdiv v5 => encode (instruction.Zdiv v5)
  | instruction.Zidiv v6 => encode (instruction.Zidiv v6)
  | instruction.Zimul v7 => encode (instruction.Zimul v7)
  | instruction.Zimul2 v8 => encode (instruction.Zimul2 v8)
  | instruction.Zimul3 v9 => encode (instruction.Zimul3 v9)
  | instruction.Zjmp v11 => encode (instruction.Zjmp v11)
  | instruction.Zlea v12 => encode (instruction.Zlea v12)
  | instruction.Zleave => encode instruction.Zleave
  | instruction.Zloop v13 => encode (instruction.Zloop v13)
  | instruction.Zmonop v14 => encode (instruction.Zmonop v14)
  | instruction.Zmov v15 => encode (instruction.Zmov v15)
  | instruction.Zmovsx v16 => encode (instruction.Zmovsx v16)
  | instruction.Zmovzx v17 => encode (instruction.Zmovzx v17)
  | instruction.Zmul v18 => encode (instruction.Zmul v18)
  | instruction.Znop v19 => encode (instruction.Znop v19)
  | instruction.Zpop v20 => encode (instruction.Zpop v20)
  | instruction.Zpush v21 => encode (instruction.Zpush v21)
  | instruction.Zret v22 => encode (instruction.Zret v22)
  | instruction.Zset v23 => encode (instruction.Zset v23)
  | instruction.Zstc => encode instruction.Zstc
  | instruction.Zxadd v24 => encode (instruction.Zxadd v24)
  | instruction.Zxchg v25 => encode (instruction.Zxchg v25)

/- HOL4: x64_dec_fail = [0w] -/
def x64_dec_fail : List (word (Fin 8)) := [n2w 0]

/- HOL4: ∀i. x64_enc i = case LIST_BIND (x64_ast i) x64_encode of [] => x64_dec_fail | v2::v3 => v2::v3 -/
def x64_enc (i : asm) : List (word (Fin 8)) :=
  match LIST_BIND (x64_ast i) x64_encode with
  | [] => x64_dec_fail
  | v2 :: v3 => v2 :: v3

/- HOL4: x64_config =
  <|ISA := x86_64; encode := x64_enc; reg_count := 16; fp_reg_count := 8; avoid_regs := [4; 5]; link_reg := NONE;
    two_reg_arith := T; big_endian := F; valid_imm := (λb i. -2147483648 ≤ i ∧ i ≤ 2147483647);
    addr_offset := (-2147483648,2147483647); hw_offset := (-2147483648,2147483647);
    byte_offset := (-2147483648,2147483647); jump_offset := (-2147483635,2147483652);
    cjump_offset := (-2147483635,2147483652); loc_offset := (-2147483641,2147483654); code_alignment := 0|> -/
def x64_config : asm_config :=
  {
    code_alignment := 0, loc_offset := (-int_of_num 2147483641, int_of_num 2147483654),
    cjump_offset := (-int_of_num 2147483635, int_of_num 2147483652),
    jump_offset := (-int_of_num 2147483635, int_of_num 2147483652),
    byte_offset := (-int_of_num 2147483648, int_of_num 2147483647),
    hw_offset := (-int_of_num 2147483648, int_of_num 2147483647),
    addr_offset := (-int_of_num 2147483648, int_of_num 2147483647),
    valid_imm := fun b i => -int_of_num 2147483648 ≤ i ∧ i ≤ int_of_num 2147483647, big_endian := False,
    two_reg_arith := True, link_reg := none, avoid_regs := [4, 5], fp_reg_count := 8, reg_count := 16,
    encode := x64_enc, ISA := x86_64 : asm_config }

/- HOL4: ∀d s. x64_proj d s = (s.RIP,s.REG,s.XMM_REG,fun2set (s.MEM,d),s.EFLAGS,s.MXCSR,s.exception) -/
def x64_proj (d : word (Fin 64) → Prop) (s : x64_state) : word (Fin 64) ×
  (Zreg → word (Fin 64)) ×
    (word (Fin 3) → word (Fin 128)) ×
      (word (Fin 64) × word (Fin 8) → Prop) × (Zeflags → Option Prop) × MXCSR × exception :=
  (x64_state.RIP s, x64_state.REG s, x64_state.XMM_REG s, fun2set (x64_state.MEM s, d), x64_state.EFLAGS s,
    x64_state.MXCSR s, x64_state.exception s)

/- HOL4: x64_target =
  <|next := x64_next; config := x64_config; get_pc := x64_state_RIP; get_reg := (λs. s.REG ∘ num2Zreg);
    get_fp_reg := (λs n. (63 >< 0) (s.XMM_REG (n2w n))); get_byte := x64_state_MEM; state_ok := x64_ok;
    proj := x64_proj|> -/
def x64_target : target (Fin 64) x64_state
  (word (Fin 64) ×
    (Zreg → word (Fin 64)) ×
      (word (Fin 3) → word (Fin 128)) ×
        (word (Fin 64) × word (Fin 8) → Prop) × (Zeflags → Option Prop) × MXCSR × exception) :=
  target.next_fupd (K x64_next)
    (target.config_fupd (K x64_config)
      (target.get_pc_fupd (K x64_state.RIP)
        (target.get_reg_fupd (K fun s => x64_state.REG s ∘ num2Zreg)
          (target.get_fp_reg_fupd (K fun s n => word_extract 63 0 (x64_state.XMM_REG s (n2w n)))
            (target.get_byte_fupd (K x64_state.MEM)
              (target.state_ok_fupd (K x64_ok)
                (target.proj_fupd
                  (K x64_proj :
                    ((word (Fin 64) → Prop) →
                        x64_state →
                          word (Fin 64) ×
                            (Zreg → word (Fin 64)) ×
                              (word (Fin 3) → word (Fin 128)) ×
                                (word (Fin 64) × word (Fin 8) → Prop) × (Zeflags → Option Prop) × MXCSR × exception) →
                      (word (Fin 64) → Prop) →
                        x64_state →
                          word (Fin 64) ×
                            (Zreg → word (Fin 64)) ×
                              (word (Fin 3) → word (Fin 128)) ×
                                (word (Fin 64) × word (Fin 8) → Prop) × (Zeflags → Option Prop) × MXCSR × exception)
                  ARB)))))))

end x64_target

namespace x64_target
open HOL
open asm (AddCarry AddOverflow Addr Arith Binop Call Const FP FPAbs FPAdd FPDiv FPEqual FPFma FPFromInt FPLess FPLessEqual FPMov FPMovFromReg FPMovToReg FPMul FPNeg FPSqrt FPSub FPToInt IDiv IMul Imm Inst Jump JumpCmp JumpReg Load Load16 Load32 Load8 Loc LongDiv LongMul Mem Reg Shift Skip Store Store16 Store32 Store8 SubOverflow Xor addr arch_width arch_width_bits arch_wordsize architecture arith asm asm_config asm_ok binop cmp fp inst memop reg_imm x86_64)
open ast (Lsl shift)

/- HOL4: x64_config.ISA = x86_64 ∧ x64_config.encode = x64_enc ∧ (x64_config.big_endian ⇔ F) ∧ x64_config.code_alignment = 0 ∧
  x64_config.link_reg = NONE ∧ x64_config.avoid_regs = [4; 5] ∧ x64_config.reg_count = 16 ∧
  x64_config.fp_reg_count = 8 ∧ (x64_config.two_reg_arith ⇔ T) ∧
  x64_config.valid_imm = (λb i. -2147483648 ≤ i ∧ i ≤ 2147483647) ∧ x64_config.addr_offset = (-2147483648,2147483647) ∧
  x64_config.hw_offset = (-2147483648,2147483647) ∧ x64_config.byte_offset = (-2147483648,2147483647) ∧
  x64_config.jump_offset = (-2147483635,2147483652) ∧ x64_config.cjump_offset = (-2147483635,2147483652) ∧
  x64_config.loc_offset = (-2147483641,2147483654) -/
theorem x64_config_thm :
    asm_config.ISA x64_config = x86_64 ∧
      asm_config.encode x64_config = x64_enc ∧
        asm_config.big_endian x64_config = False ∧
          asm_config.code_alignment x64_config = 0 ∧
            asm_config.link_reg x64_config = none ∧
              asm_config.avoid_regs x64_config = [4, 5] ∧
                asm_config.reg_count x64_config = 16 ∧
                  asm_config.fp_reg_count x64_config = 8 ∧
                    asm_config.two_reg_arith x64_config = True ∧
                      (asm_config.valid_imm x64_config = fun b i =>
                          -int_of_num 2147483648 ≤ i ∧ i ≤ int_of_num 2147483647) ∧
                        asm_config.addr_offset x64_config = (-int_of_num 2147483648, int_of_num 2147483647) ∧
                          asm_config.hw_offset x64_config = (-int_of_num 2147483648, int_of_num 2147483647) ∧
                            asm_config.byte_offset x64_config = (-int_of_num 2147483648, int_of_num 2147483647) ∧
                              asm_config.jump_offset x64_config = (-int_of_num 2147483635, int_of_num 2147483652) ∧
                                asm_config.cjump_offset x64_config = (-int_of_num 2147483635, int_of_num 2147483652) ∧
                                  asm_config.loc_offset x64_config = (-int_of_num 2147483641, int_of_num 2147483654) := by
  repeat' apply And.intro
  all_goals rfl

/- HOL4: (asm_ok (Inst Skip) x64_config ⇔ T) ∧ (asm_ok (Inst (Const r w)) x64_config ⇔ r < 16 ∧ r ≠ 4 ∧ r ≠ 5) ∧
  (asm_ok (Inst (Arith (Binop b r1 r2 (Reg r3)))) x64_config ⇔
   (r1 = r2 ∨ b = Or ∧ r3 = r2) ∧ (r1 < 16 ∧ r1 ≠ 4 ∧ r1 ≠ 5) ∧ (r2 < 16 ∧ r2 ≠ 4 ∧ r2 ≠ 5) ∧ r3 < 16 ∧ r3 ≠ 4 ∧ r3 ≠ 5) ∧
  (asm_ok (Inst (Arith (Binop b r1 r2 (Imm w)))) x64_config ⇔
   r1 = r2 ∧ (r2 < 16 ∧ r2 ≠ 4 ∧ r2 ≠ 5) ∧ (b = Xor ∧ w = -1 ∨ -2147483648 ≤ w ∧ w ≤ 2147483647)) ∧
  (asm_ok (Inst (Arith (Shift s r1 r2 n))) x64_config ⇔
   r1 = r2 ∧ (r2 < 16 ∧ r2 ≠ 4 ∧ r2 ≠ 5) ∧
   case n of Reg r => r = 1 | Imm i => (i = 0 ⇒ s = Lsl) ∧ 0 ≤ i ∧ i < &arch_width_bits (arch_wordsize x86_64)) ∧
  (asm_ok (Inst (Arith (Div r1 r2 r3))) x64_config ⇔ F) ∧
  (asm_ok (Inst (Arith (LongMul r1 r2 r3 r4))) x64_config ⇔ (r4 < 16 ∧ r4 ≠ 4 ∧ r4 ≠ 5) ∧ r1 = 2 ∧ r2 = 0 ∧ r3 = 0) ∧
  (asm_ok (Inst (Arith (LongDiv r1 r2 r3 r4 r5))) x64_config ⇔
   r1 = 0 ∧ r2 = 2 ∧ r3 = 2 ∧ r4 = 0 ∧ r5 < 16 ∧ r5 ≠ 4 ∧ r5 ≠ 5) ∧
  (asm_ok (Inst (Arith (AddCarry r1 r2 r3 r4))) x64_config ⇔
   r1 = r2 ∧ (r2 < 16 ∧ r2 ≠ 4 ∧ r2 ≠ 5) ∧ (r3 < 16 ∧ r3 ≠ 4 ∧ r3 ≠ 5) ∧ r4 < 16 ∧ r4 ≠ 4 ∧ r4 ≠ 5) ∧
  (asm_ok (Inst (Arith (AddOverflow r1 r2 r3 r4))) x64_config ⇔
   r1 = r2 ∧ (r2 < 16 ∧ r2 ≠ 4 ∧ r2 ≠ 5) ∧ (r3 < 16 ∧ r3 ≠ 4 ∧ r3 ≠ 5) ∧ r4 < 16 ∧ r4 ≠ 4 ∧ r4 ≠ 5) ∧
  (asm_ok (Inst (Arith (SubOverflow r1 r2 r3 r4))) x64_config ⇔
   r1 = r2 ∧ (r2 < 16 ∧ r2 ≠ 4 ∧ r2 ≠ 5) ∧ (r3 < 16 ∧ r3 ≠ 4 ∧ r3 ≠ 5) ∧ r4 < 16 ∧ r4 ≠ 4 ∧ r4 ≠ 5) ∧
  (asm_ok (Inst (Arith (IMul rd ra rb ro))) x64_config ⇔
   (ra < 16 ∧ ra ≠ 4 ∧ ra ≠ 5) ∧ (rb < 16 ∧ rb ≠ 4 ∧ rb ≠ 5) ∧ (ro < 16 ∧ ro ≠ 4 ∧ ro ≠ 5) ∧ ra ≠ ro ∧ rd = ra) ∧
  (asm_ok (Inst (Arith (IDiv rq rr ra rb))) x64_config ⇔ (rb < 16 ∧ rb ≠ 4 ∧ rb ≠ 5) ∧ rq = 0 ∧ rr = 2 ∧ ra = 0 ∧ rb ≠ 2) ∧
  (asm_ok (Inst (Mem Load r1 (Addr r2 w))) x64_config ⇔
   (r1 < 16 ∧ r1 ≠ 4 ∧ r1 ≠ 5) ∧ (r2 < 16 ∧ r2 ≠ 4 ∧ r2 ≠ 5) ∧ -2147483648 ≤ w ∧ w ≤ 2147483647) ∧
  (asm_ok (Inst (Mem Load8 r1 (Addr r2 w))) x64_config ⇔
   (r1 < 16 ∧ r1 ≠ 4 ∧ r1 ≠ 5) ∧ (r2 < 16 ∧ r2 ≠ 4 ∧ r2 ≠ 5) ∧ -2147483648 ≤ w ∧ w ≤ 2147483647) ∧
  (asm_ok (Inst (Mem Load16 r1 (Addr r2 w))) x64_config ⇔
   (r1 < 16 ∧ r1 ≠ 4 ∧ r1 ≠ 5) ∧ (r2 < 16 ∧ r2 ≠ 4 ∧ r2 ≠ 5) ∧ -2147483648 ≤ w ∧ w ≤ 2147483647) ∧
  (asm_ok (Inst (Mem Load32 r1 (Addr r2 w))) x64_config ⇔
   (r1 < 16 ∧ r1 ≠ 4 ∧ r1 ≠ 5) ∧ (r2 < 16 ∧ r2 ≠ 4 ∧ r2 ≠ 5) ∧ -2147483648 ≤ w ∧ w ≤ 2147483647) ∧
  (asm_ok (Inst (Mem Store r1 (Addr r2 w))) x64_config ⇔
   (r1 < 16 ∧ r1 ≠ 4 ∧ r1 ≠ 5) ∧ (r2 < 16 ∧ r2 ≠ 4 ∧ r2 ≠ 5) ∧ -2147483648 ≤ w ∧ w ≤ 2147483647) ∧
  (asm_ok (Inst (Mem Store8 r1 (Addr r2 w))) x64_config ⇔
   (r1 < 16 ∧ r1 ≠ 4 ∧ r1 ≠ 5) ∧ (r2 < 16 ∧ r2 ≠ 4 ∧ r2 ≠ 5) ∧ -2147483648 ≤ w ∧ w ≤ 2147483647) ∧
  (asm_ok (Inst (Mem Store16 r1 (Addr r2 w))) x64_config ⇔
   (r1 < 16 ∧ r1 ≠ 4 ∧ r1 ≠ 5) ∧ (r2 < 16 ∧ r2 ≠ 4 ∧ r2 ≠ 5) ∧ -2147483648 ≤ w ∧ w ≤ 2147483647) ∧
  (asm_ok (Inst (Mem Store32 r1 (Addr r2 w))) x64_config ⇔
   (r1 < 16 ∧ r1 ≠ 4 ∧ r1 ≠ 5) ∧ (r2 < 16 ∧ r2 ≠ 4 ∧ r2 ≠ 5) ∧ -2147483648 ≤ w ∧ w ≤ 2147483647) ∧
  (asm_ok (Inst (FP (FPLess r d1 d2))) x64_config ⇔ (r < 16 ∧ r ≠ 4 ∧ r ≠ 5) ∧ d1 < 8 ∧ d2 < 8) ∧
  (asm_ok (Inst (FP (FPLessEqual r d1 d2))) x64_config ⇔ (r < 16 ∧ r ≠ 4 ∧ r ≠ 5) ∧ d1 < 8 ∧ d2 < 8) ∧
  (asm_ok (Inst (FP (FPEqual r d1 d2))) x64_config ⇔ (r < 16 ∧ r ≠ 4 ∧ r ≠ 5) ∧ d1 < 8 ∧ d2 < 8) ∧
  (asm_ok (Inst (FP (FPMov d1 d2))) x64_config ⇔ d1 < 8 ∧ d2 < 8) ∧
  (asm_ok (Inst (FP (FPMovToReg r1 r2 d))) x64_config ⇔
   (r1 < 16 ∧ r1 ≠ 4 ∧ r1 ≠ 5) ∧ (arch_width_bits (arch_wordsize x86_64) = 32 ⇒ r1 ≠ r2 ∧ r2 < 16 ∧ r2 ≠ 4 ∧ r2 ≠ 5) ∧
   d < 8) ∧
  (asm_ok (Inst (FP (FPMovFromReg d r1 r2))) x64_config ⇔
   (r1 < 16 ∧ r1 ≠ 4 ∧ r1 ≠ 5) ∧ (arch_width_bits (arch_wordsize x86_64) = 32 ⇒ r1 ≠ r2 ∧ r2 < 16 ∧ r2 ≠ 4 ∧ r2 ≠ 5) ∧
   d < 8) ∧ (asm_ok (Inst (FP (FPToInt r d))) x64_config ⇔ r < 8 ∧ d < 8) ∧
  (asm_ok (Inst (FP (FPFromInt d r))) x64_config ⇔ r < 8 ∧ d < 8) ∧
  (asm_ok (Inst (FP (FPAbs d1 d2))) x64_config ⇔ d1 ≠ d2 ∧ d1 < 8 ∧ d2 < 8) ∧
  (asm_ok (Inst (FP (FPNeg d1 d2))) x64_config ⇔ d1 ≠ d2 ∧ d1 < 8 ∧ d2 < 8) ∧
  (asm_ok (Inst (FP (FPSqrt d1 d2))) x64_config ⇔ d1 < 8 ∧ d2 < 8) ∧
  (asm_ok (Inst (FP (FPAdd d1 d2 d3))) x64_config ⇔ d1 = d2 ∧ d2 < 8 ∧ d3 < 8) ∧
  (asm_ok (Inst (FP (FPSub d1 d2 d3))) x64_config ⇔ d1 = d2 ∧ d2 < 8 ∧ d3 < 8) ∧
  (asm_ok (Inst (FP (FPMul d1 d2 d3))) x64_config ⇔ d1 = d2 ∧ d2 < 8 ∧ d3 < 8) ∧
  (asm_ok (Inst (FP (FPDiv d1 d2 d3))) x64_config ⇔ d1 = d2 ∧ d2 < 8 ∧ d3 < 8) ∧
  (asm_ok (Inst (FP (FPFma d1 d2 d3))) x64_config ⇔ F) ∧
  (asm_ok (Jump w) x64_config ⇔ -2147483635 ≤ w ∧ w ≤ 2147483652) ∧
  (asm_ok (JumpCmp x r1 (Reg r2) w) x64_config ⇔
   (-2147483635 ≤ w ∧ w ≤ 2147483652) ∧ (r1 < 16 ∧ r1 ≠ 4 ∧ r1 ≠ 5) ∧ r2 < 16 ∧ r2 ≠ 4 ∧ r2 ≠ 5) ∧
  (asm_ok (JumpCmp x r1 (Imm i) w) x64_config ⇔
   (-2147483635 ≤ w ∧ w ≤ 2147483652) ∧ (r1 < 16 ∧ r1 ≠ 4 ∧ r1 ≠ 5) ∧ -2147483648 ≤ i ∧ i ≤ 2147483647) ∧
  (asm_ok (Call r) x64_config ⇔ F) ∧ (asm_ok (JumpReg r) x64_config ⇔ r < 16 ∧ r ≠ 4 ∧ r ≠ 5) ∧
  (asm_ok (Loc r w) x64_config ⇔ (r < 16 ∧ r ≠ 4 ∧ r ≠ 5) ∧ -2147483641 ≤ w ∧ w ≤ 2147483654) -/
theorem x64_asm_ok (r : Nat) (w : Int) (b : binop) (r1 : Nat) (r2 : Nat) (r3 : Nat) (s : shift) (n : reg_imm) (r4 : Nat) (r5 : Nat) (rd : Nat) (ra : Nat) (rb : Nat) (ro : Nat) (rq : Nat) (rr : Nat) (d1 : Nat) (d2 : Nat) (d : Nat) (d3 : Nat) (x : cmp) (i : Int) :
    ∀ (r_1 : Int),
      asm_ok (Inst Skip) x64_config = True ∧
        asm_ok (Inst (Const r w)) x64_config = (r < 16 ∧ ¬r = 4 ∧ ¬r = 5) ∧
          asm_ok (Inst (Arith (Binop b r1 r2 (Reg r3)))) x64_config =
              ((r1 = r2 ∨ b = asm.Or ∧ r3 = r2) ∧
                (r1 < 16 ∧ ¬r1 = 4 ∧ ¬r1 = 5) ∧ (r2 < 16 ∧ ¬r2 = 4 ∧ ¬r2 = 5) ∧ r3 < 16 ∧ ¬r3 = 4 ∧ ¬r3 = 5) ∧
            asm_ok (Inst (Arith (Binop b r1 r2 (Imm w)))) x64_config =
                (r1 = r2 ∧
                  (r2 < 16 ∧ ¬r2 = 4 ∧ ¬r2 = 5) ∧
                    (b = Xor ∧ w = -int_of_num 1 ∨ -int_of_num 2147483648 ≤ w ∧ w ≤ int_of_num 2147483647)) ∧
              asm_ok (Inst (Arith (Shift s r1 r2 n))) x64_config =
                  (r1 = r2 ∧
                    (r2 < 16 ∧ ¬r2 = 4 ∧ ¬r2 = 5) ∧
                      match n with
                      | .Reg r => r = 1
                      | .Imm i =>
                        (i = int_of_num 0 → s = Lsl) ∧
                          int_of_num 0 ≤ i ∧ i < int_of_num (arch_width_bits (arch_wordsize x86_64))) ∧
                asm_ok (Inst (Arith (asm.Div r1 r2 r3))) x64_config = False ∧
                  asm_ok (Inst (Arith (LongMul r1 r2 r3 r4))) x64_config =
                      ((r4 < 16 ∧ ¬r4 = 4 ∧ ¬r4 = 5) ∧ r1 = 2 ∧ r2 = 0 ∧ r3 = 0) ∧
                    asm_ok (Inst (Arith (LongDiv r1 r2 r3 r4 r5))) x64_config =
                        (r1 = 0 ∧ r2 = 2 ∧ r3 = 2 ∧ r4 = 0 ∧ r5 < 16 ∧ ¬r5 = 4 ∧ ¬r5 = 5) ∧
                      asm_ok (Inst (Arith (AddCarry r1 r2 r3 r4))) x64_config =
                          (r1 = r2 ∧
                            (r2 < 16 ∧ ¬r2 = 4 ∧ ¬r2 = 5) ∧ (r3 < 16 ∧ ¬r3 = 4 ∧ ¬r3 = 5) ∧ r4 < 16 ∧ ¬r4 = 4 ∧ ¬r4 = 5) ∧
                        asm_ok (Inst (Arith (AddOverflow r1 r2 r3 r4))) x64_config =
                            (r1 = r2 ∧
                              (r2 < 16 ∧ ¬r2 = 4 ∧ ¬r2 = 5) ∧
                                (r3 < 16 ∧ ¬r3 = 4 ∧ ¬r3 = 5) ∧ r4 < 16 ∧ ¬r4 = 4 ∧ ¬r4 = 5) ∧
                          asm_ok (Inst (Arith (SubOverflow r1 r2 r3 r4))) x64_config =
                              (r1 = r2 ∧
                                (r2 < 16 ∧ ¬r2 = 4 ∧ ¬r2 = 5) ∧
                                  (r3 < 16 ∧ ¬r3 = 4 ∧ ¬r3 = 5) ∧ r4 < 16 ∧ ¬r4 = 4 ∧ ¬r4 = 5) ∧
                            asm_ok (Inst (Arith (IMul rd ra rb ro))) x64_config =
                                ((ra < 16 ∧ ¬ra = 4 ∧ ¬ra = 5) ∧
                                  (rb < 16 ∧ ¬rb = 4 ∧ ¬rb = 5) ∧ (ro < 16 ∧ ¬ro = 4 ∧ ¬ro = 5) ∧ ¬ra = ro ∧ rd = ra) ∧
                              asm_ok (Inst (Arith (IDiv rq rr ra rb))) x64_config =
                                  ((rb < 16 ∧ ¬rb = 4 ∧ ¬rb = 5) ∧ rq = 0 ∧ rr = 2 ∧ ra = 0 ∧ ¬rb = 2) ∧
                                asm_ok (Inst (Mem Load r1 (Addr r2 w))) x64_config =
                                    ((r1 < 16 ∧ ¬r1 = 4 ∧ ¬r1 = 5) ∧
                                      (r2 < 16 ∧ ¬r2 = 4 ∧ ¬r2 = 5) ∧
                                        -int_of_num 2147483648 ≤ w ∧ w ≤ int_of_num 2147483647) ∧
                                  asm_ok (Inst (Mem Load8 r1 (Addr r2 w))) x64_config =
                                      ((r1 < 16 ∧ ¬r1 = 4 ∧ ¬r1 = 5) ∧
                                        (r2 < 16 ∧ ¬r2 = 4 ∧ ¬r2 = 5) ∧
                                          -int_of_num 2147483648 ≤ w ∧ w ≤ int_of_num 2147483647) ∧
                                    asm_ok (Inst (Mem Load16 r1 (Addr r2 w))) x64_config =
                                        ((r1 < 16 ∧ ¬r1 = 4 ∧ ¬r1 = 5) ∧
                                          (r2 < 16 ∧ ¬r2 = 4 ∧ ¬r2 = 5) ∧
                                            -int_of_num 2147483648 ≤ w ∧ w ≤ int_of_num 2147483647) ∧
                                      asm_ok (Inst (Mem Load32 r1 (Addr r2 w))) x64_config =
                                          ((r1 < 16 ∧ ¬r1 = 4 ∧ ¬r1 = 5) ∧
                                            (r2 < 16 ∧ ¬r2 = 4 ∧ ¬r2 = 5) ∧
                                              -int_of_num 2147483648 ≤ w ∧ w ≤ int_of_num 2147483647) ∧
                                        asm_ok (Inst (Mem Store r1 (Addr r2 w))) x64_config =
                                            ((r1 < 16 ∧ ¬r1 = 4 ∧ ¬r1 = 5) ∧
                                              (r2 < 16 ∧ ¬r2 = 4 ∧ ¬r2 = 5) ∧
                                                -int_of_num 2147483648 ≤ w ∧ w ≤ int_of_num 2147483647) ∧
                                          asm_ok (Inst (Mem Store8 r1 (Addr r2 w))) x64_config =
                                              ((r1 < 16 ∧ ¬r1 = 4 ∧ ¬r1 = 5) ∧
                                                (r2 < 16 ∧ ¬r2 = 4 ∧ ¬r2 = 5) ∧
                                                  -int_of_num 2147483648 ≤ w ∧ w ≤ int_of_num 2147483647) ∧
                                            asm_ok (Inst (Mem Store16 r1 (Addr r2 w))) x64_config =
                                                ((r1 < 16 ∧ ¬r1 = 4 ∧ ¬r1 = 5) ∧
                                                  (r2 < 16 ∧ ¬r2 = 4 ∧ ¬r2 = 5) ∧
                                                    -int_of_num 2147483648 ≤ w ∧ w ≤ int_of_num 2147483647) ∧
                                              asm_ok (Inst (Mem Store32 r1 (Addr r2 w))) x64_config =
                                                  ((r1 < 16 ∧ ¬r1 = 4 ∧ ¬r1 = 5) ∧
                                                    (r2 < 16 ∧ ¬r2 = 4 ∧ ¬r2 = 5) ∧
                                                      -int_of_num 2147483648 ≤ w ∧ w ≤ int_of_num 2147483647) ∧
                                                asm_ok (Inst (FP (FPLess r d1 d2))) x64_config =
                                                    ((r < 16 ∧ ¬r = 4 ∧ ¬r = 5) ∧ d1 < 8 ∧ d2 < 8) ∧
                                                  asm_ok (Inst (FP (FPLessEqual r d1 d2))) x64_config =
                                                      ((r < 16 ∧ ¬r = 4 ∧ ¬r = 5) ∧ d1 < 8 ∧ d2 < 8) ∧
                                                    asm_ok (Inst (FP (FPEqual r d1 d2))) x64_config =
                                                        ((r < 16 ∧ ¬r = 4 ∧ ¬r = 5) ∧ d1 < 8 ∧ d2 < 8) ∧
                                                      asm_ok (Inst (FP (FPMov d1 d2))) x64_config = (d1 < 8 ∧ d2 < 8) ∧
                                                        asm_ok (Inst (FP (FPMovToReg r1 r2 d))) x64_config =
                                                            ((r1 < 16 ∧ ¬r1 = 4 ∧ ¬r1 = 5) ∧
                                                              (arch_width_bits (arch_wordsize x86_64) = 32 →
                                                                  ¬r1 = r2 ∧ r2 < 16 ∧ ¬r2 = 4 ∧ ¬r2 = 5) ∧
                                                                d < 8) ∧
                                                          asm_ok (Inst (FP (FPMovFromReg d r1 r2))) x64_config =
                                                              ((r1 < 16 ∧ ¬r1 = 4 ∧ ¬r1 = 5) ∧
                                                                (arch_width_bits (arch_wordsize x86_64) = 32 →
                                                                    ¬r1 = r2 ∧ r2 < 16 ∧ ¬r2 = 4 ∧ ¬r2 = 5) ∧
                                                                  d < 8) ∧
                                                            asm_ok (Inst (FP (FPToInt r d))) x64_config =
                                                                (r < 8 ∧ d < 8) ∧
                                                              asm_ok (Inst (FP (FPFromInt d r))) x64_config =
                                                                  (r < 8 ∧ d < 8) ∧
                                                                asm_ok (Inst (FP (FPAbs d1 d2))) x64_config =
                                                                    (¬d1 = d2 ∧ d1 < 8 ∧ d2 < 8) ∧
                                                                  asm_ok (Inst (FP (FPNeg d1 d2))) x64_config =
                                                                      (¬d1 = d2 ∧ d1 < 8 ∧ d2 < 8) ∧
                                                                    asm_ok (Inst (FP (FPSqrt d1 d2))) x64_config =
                                                                        (d1 < 8 ∧ d2 < 8) ∧
                                                                      asm_ok (Inst (FP (FPAdd d1 d2 d3))) x64_config =
                                                                          (d1 = d2 ∧ d2 < 8 ∧ d3 < 8) ∧
                                                                        asm_ok (Inst (FP (FPSub d1 d2 d3))) x64_config =
                                                                            (d1 = d2 ∧ d2 < 8 ∧ d3 < 8) ∧
                                                                          asm_ok (Inst (FP (FPMul d1 d2 d3))) x64_config =
                                                                              (d1 = d2 ∧ d2 < 8 ∧ d3 < 8) ∧
                                                                            asm_ok (Inst (FP (FPDiv d1 d2 d3)))
                                                                                  x64_config =
                                                                                (d1 = d2 ∧ d2 < 8 ∧ d3 < 8) ∧
                                                                              asm_ok (Inst (FP (FPFma d1 d2 d3)))
                                                                                    x64_config =
                                                                                  False ∧
                                                                                asm_ok (Jump w) x64_config =
                                                                                    (-int_of_num 2147483635 ≤ w ∧
                                                                                      w ≤ int_of_num 2147483652) ∧
                                                                                  asm_ok (JumpCmp x r1 (Reg r2) w)
                                                                                        x64_config =
                                                                                      ((-int_of_num 2147483635 ≤ w ∧
                                                                                          w ≤ int_of_num 2147483652) ∧
                                                                                        (r1 < 16 ∧ ¬r1 = 4 ∧ ¬r1 = 5) ∧
                                                                                          r2 < 16 ∧ ¬r2 = 4 ∧ ¬r2 = 5) ∧
                                                                                    asm_ok (JumpCmp x r1 (Imm i) w)
                                                                                          x64_config =
                                                                                        ((-int_of_num 2147483635 ≤ w ∧
                                                                                            w ≤ int_of_num 2147483652) ∧
                                                                                          (r1 < 16 ∧ ¬r1 = 4 ∧ ¬r1 = 5) ∧
                                                                                            -int_of_num 2147483648 ≤ i ∧
                                                                                              i ≤ int_of_num 2147483647) ∧
                                                                                      asm_ok (Call r_1) x64_config =
                                                                                          False ∧
                                                                                        asm_ok (JumpReg r) x64_config =
                                                                                            (r < 16 ∧ ¬r = 4 ∧ ¬r = 5) ∧
                                                                                          asm_ok (Loc r w) x64_config =
                                                                                            ((r < 16 ∧ ¬r = 4 ∧ ¬r = 5) ∧
                                                                                              -int_of_num 2147483641 ≤ w ∧
                                                                                                w ≤ int_of_num 2147483654) := by
  set_option maxHeartbeats 3000000 in
  intro j
  have one (z : Int) : int_divides 1 z := ⟨z, (Int.mul_one z).symm⟩
  simp [asm_ok, asm.inst_ok, asm.arith_ok, asm.fp_ok, asm.reg_ok, asm.fp_reg_ok,
    asm.reg_imm_ok, asm.cmp_ok, asm.addr_offset_ok, asm.byte_offset_ok, asm.hw_offset_ok,
    asm.int_offset_ok, asm.jump_offset_ok, asm.cjump_offset_ok, asm.loc_offset_ok,
    asm.offset_ok, asm.isa_bits, arch_width_bits, arch_wordsize, x64_config,
    MEM, int_of_num, one, and_assoc]
  repeat' apply And.intro
  all_goals first | grind | (cases n <;> simp <;> grind)

end x64_target
