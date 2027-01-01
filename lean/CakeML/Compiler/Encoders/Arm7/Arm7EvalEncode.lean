import CakeML.Prelude.M22Library
import CakeML.L3MachineCode.Arm.Model.Arm
import CakeML.Compiler.Encoders.Arm7.Arm7Target
import CakeML.Compiler.Encoders.Asm.Asm
import CakeML.Semantics.Ast
import CakeML.Replay.EncoderProofs2
import CakeML.Replay.LoadProofs
import CakeML.Replay.ReplayedByKernel

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace arm7_eval_encode
set_option autoImplicit false
open HOL
open arm (EncodeARMImmediate EncodeRegShift MachineCode SRType)
open arm7_target (arm7_bop arm7_cmp arm7_enc arm7_encode_fail arm7_sh)
open asm (AddCarry AddOverflow Addr Arith Binop Call Const FP FPAbs FPAdd FPDiv FPEqual FPFma FPFromInt FPLess FPLessEqual FPMov FPMovFromReg FPMovToReg FPMul FPNeg FPSqrt FPSub FPToInt IDiv IMul Imm Inst Jump JumpCmp JumpReg Load Load16 Load32 Load8 Loc LongMul Mem Reg Shift Skip Store Store16 Store32 Store8 SubOverflow Xor addr arith asm binop cmp fp inst memop reg_imm)
open ast (shift)

/- HOL4: arm7_enc (Inst Skip) = [0w; 0w; 160w; 225w] ∧
  arm7_enc (Inst (Const r i)) =
  (let
     i = i2w i
   in
     case EncodeARMImmediate i of
       NONE =>
         (case EncodeARMImmediate (¬i) of
            NONE =>
              [0w; n2w (MOD_2EXP 4 r * 16); 159w; 229w; 0w; 0w; 0w; 234w; (7 >< 0) i; (15 >< 8) i; (23 >< 16) i;
               (31 >< 24) i]
          | SOME imm12 => [(7 >< 0) imm12; n2w (MOD_2EXP 4 r * 16) ‖ (11 >< 8) imm12; 224w; 227w])
     | SOME imm12 => [(7 >< 0) imm12; n2w (MOD_2EXP 4 r * 16) ‖ (11 >< 8) imm12; 160w; 227w]) ∧
  arm7_enc (Inst (Arith (Binop bop r1 r2 (Reg r3)))) =
  [n2w (MOD_2EXP 4 r3); n2w (MOD_2EXP 4 r1 * 16); n2w (MOD_2EXP 4 r2) ‖ (2 >< 0) (arm7_bop bop) ≪ 5;
   (3 >< 3) (arm7_bop bop) ‖ 224w] ∧
  arm7_enc (Inst (Arith (Binop bop r1 r2 (Imm i)))) =
  (if bop = Xor ∧ i = -1 then [n2w (MOD_2EXP 4 r2); n2w (MOD_2EXP 4 r1 * 16); 224w; 225w]
   else
     (case EncodeARMImmediate (i2w i) of
        NONE => arm7_encode_fail
      | SOME imm12 =>
        [(7 >< 0) imm12; n2w (MOD_2EXP 4 r1 * 16) ‖ (11 >< 8) imm12; n2w (MOD_2EXP 4 r2) ‖ (2 >< 0) (arm7_bop bop) ≪ 5;
         (3 >< 3) (arm7_bop bop) ‖ 226w])) ∧
  arm7_enc (Inst (Arith (Shift sh r1 r2 (Reg r3)))) =
  (case
     case arm7_sh sh of
       SRType_LSL =>
         ARM
           (n2w (MOD_2EXP 4 r1 * 4096) ‖ n2w (MOD_2EXP 4 r3 * 256) ‖ n2w (MOD_2EXP 4 r2) ‖
            (1 >< 0) (EncodeRegShift SRType_LSL) ≪ 5 ‖ 0xE1A00010w)
     | SRType_LSR =>
       ARM
         (n2w (MOD_2EXP 4 r1 * 4096) ‖ n2w (MOD_2EXP 4 r3 * 256) ‖ n2w (MOD_2EXP 4 r2) ‖
          (1 >< 0) (EncodeRegShift SRType_LSR) ≪ 5 ‖ 0xE1A00010w)
     | SRType_ASR =>
       ARM
         (n2w (MOD_2EXP 4 r1 * 4096) ‖ n2w (MOD_2EXP 4 r3 * 256) ‖ n2w (MOD_2EXP 4 r2) ‖
          (1 >< 0) (EncodeRegShift SRType_ASR) ≪ 5 ‖ 0xE1A00010w)
     | SRType_ROR =>
       ARM
         (n2w (MOD_2EXP 4 r1 * 4096) ‖ n2w (MOD_2EXP 4 r3 * 256) ‖ n2w (MOD_2EXP 4 r2) ‖
          (1 >< 0) (EncodeRegShift SRType_ROR) ≪ 5 ‖ 0xE1A00010w)
     | SRType_RRX => BadCode "ShiftRegister: rrx"
   of
     ARM w => [(7 >< 0) w; (15 >< 8) w; (23 >< 16) w; (31 >< 24) w]
   | BadCode v6 => arm7_encode_fail
   | Thumb v7 => arm7_encode_fail
   | Thumb2 v8 => arm7_encode_fail
   | ThumbEE v9 => arm7_encode_fail) ∧
  arm7_enc (Inst (Arith (Shift sh r1 r2 (Imm i)))) =
  (case
     (λ(typ,imm5).
        ARM (n2w (MOD_2EXP 4 r1 * 4096) ‖ n2w (MOD_2EXP 4 r2) ‖ (1 >< 0) typ ≪ 5 ‖ (4 >< 0) imm5 ≪ 7 ‖ 0xE1A00000w))
       (case arm7_sh sh of
          SRType_LSL => (0w,n2w (Num i))
        | SRType_LSR => (1w,if Num i = 32 then 0w else n2w (Num i))
        | SRType_ASR => (2w,if Num i = 32 then 0w else n2w (Num i))
        | SRType_ROR => (3w,n2w (Num i))
        | SRType_RRX => (3w,0w))
   of
     ARM w => [(7 >< 0) w; (15 >< 8) w; (23 >< 16) w; (31 >< 24) w]
   | BadCode v6 => arm7_encode_fail
   | Thumb v7 => arm7_encode_fail
   | Thumb2 v8 => arm7_encode_fail
   | ThumbEE v9 => arm7_encode_fail) ∧
  arm7_enc (Inst (Arith (LongMul r1 r2 r3 r4))) =
  [n2w (MOD_2EXP 4 r3) ‖ 144w; n2w (MOD_2EXP 4 r2 * 16) ‖ n2w (MOD_2EXP 4 r4); n2w (MOD_2EXP 4 r1) ‖ 128w; 224w] ∧
  arm7_enc (Inst (Arith (IMul rd ra rb ro))) =
  [n2w (MOD_2EXP 4 ra) ‖ 144w; n2w (MOD_2EXP 4 rd * 16) ‖ n2w (MOD_2EXP 4 rb); n2w (MOD_2EXP 4 ro) ‖ 192w; 224w;
   n2w (MOD_2EXP 4 rd) ‖ 192w; 15w; n2w (MOD_2EXP 4 ro) ‖ 80w; 225w; 0w; n2w (MOD_2EXP 4 ro * 16); 160w; 3w; 1w;
   n2w (MOD_2EXP 4 ro * 16); 160w; 19w] ∧ arm7_enc (Inst (Arith (IDiv v8 v9 v10 v11))) = arm7_encode_fail ∧
  arm7_enc (Inst (Arith (AddCarry r1 r2 r3 r4))) =
  [0w; 0w; n2w (MOD_2EXP 4 r4) ‖ 80w; 227w; 0w; 0w; n2w (MOD_2EXP 4 r4) ‖ 112w; 3w; n2w (MOD_2EXP 4 r3);
   n2w (MOD_2EXP 4 r1 * 16); n2w (MOD_2EXP 4 r2) ‖ 176w; 224w; 0w; n2w (MOD_2EXP 4 r4 * 16); 160w; 51w; 1w;
   n2w (MOD_2EXP 4 r4 * 16); 160w; 35w] ∧
  arm7_enc (Inst (Arith (AddOverflow r1 r2 r3 r4))) =
  [n2w (MOD_2EXP 4 r3); n2w (MOD_2EXP 4 r1 * 16); n2w (MOD_2EXP 4 r2) ‖ 144w; 224w; 0w; n2w (MOD_2EXP 4 r4 * 16); 160w;
   115w; 1w; n2w (MOD_2EXP 4 r4 * 16); 160w; 99w] ∧
  arm7_enc (Inst (Arith (SubOverflow r1 r2 r3 r4))) =
  [n2w (MOD_2EXP 4 r3); n2w (MOD_2EXP 4 r1 * 16); n2w (MOD_2EXP 4 r2) ‖ 80w; 224w; 0w; n2w (MOD_2EXP 4 r4 * 16); 160w;
   115w; 1w; n2w (MOD_2EXP 4 r4 * 16); 160w; 99w] ∧
  arm7_enc (Inst (Mem Load r1 (Addr r2 a))) =
  (let
     c = i2w a;
     (add,imm12) = if 0w ≤ c then (T,c) else (F,0xFFFFFFFFw * c)
   in
     case
       if imm12 ≤₊ 4095w then
         ARM
           (n2w (MOD_2EXP 4 r1 * 4096) ‖ n2w (MOD_2EXP 4 r2 * 65536) ‖ (0 >< 0) (v2w [add]) ≪ 23 ‖ (11 >< 0) imm12 ‖
            0xE5100000w)
       else BadCode "LoadWord"
     of
       ARM w => [(7 >< 0) w; (15 >< 8) w; (23 >< 16) w; (31 >< 24) w]
     | BadCode v6 => arm7_encode_fail
     | Thumb v7 => arm7_encode_fail
     | Thumb2 v8 => arm7_encode_fail
     | ThumbEE v9 => arm7_encode_fail) ∧
  arm7_enc (Inst (Mem Load16 r1 (Addr r2 a))) =
  (let
     c = i2w a;
     (add,imm12) = if 0w ≤ c then (T,c) else (F,0xFFFFFFFFw * c)
   in
     case
       if imm12 ≤₊ 255w then
         ARM
           (n2w (MOD_2EXP 4 r1 * 4096) ‖ n2w (MOD_2EXP 4 r2 * 65536) ‖ (7 >< 4) imm12 ≪ 8 ‖ (0 >< 0) (v2w [add]) ≪ 23 ‖
            (3 >< 0) imm12 ‖ 0xE15000B0w)
       else BadCode "LoadHalf"
     of
       ARM w => [(7 >< 0) w; (15 >< 8) w; (23 >< 16) w; (31 >< 24) w]
     | BadCode v6 => arm7_encode_fail
     | Thumb v7 => arm7_encode_fail
     | Thumb2 v8 => arm7_encode_fail
     | ThumbEE v9 => arm7_encode_fail) ∧
  arm7_enc (Inst (Mem Load8 r1 (Addr r2 a))) =
  (let
     c = i2w a;
     (add,imm12) = if 0w ≤ c then (T,c) else (F,0xFFFFFFFFw * c)
   in
     case
       if imm12 ≤₊ 4095w then
         ARM
           (n2w (MOD_2EXP 4 r1 * 4096) ‖ n2w (MOD_2EXP 4 r2 * 65536) ‖ (0 >< 0) (v2w [add]) ≪ 23 ‖ (11 >< 0) imm12 ‖
            0xE5500000w)
       else if imm12 ≤₊ 255w then
         ARM
           (n2w (MOD_2EXP 4 r1 * 4096) ‖ n2w (MOD_2EXP 4 r2 * 65536) ‖ (7 >< 4) imm12 ≪ 8 ‖ (0 >< 0) (v2w [add]) ≪ 23 ‖
            (3 >< 0) imm12 ‖ 0xE15000D0w)
       else BadCode "LoadByte"
     of
       ARM w => [(7 >< 0) w; (15 >< 8) w; (23 >< 16) w; (31 >< 24) w]
     | BadCode v6 => arm7_encode_fail
     | Thumb v7 => arm7_encode_fail
     | Thumb2 v8 => arm7_encode_fail
     | ThumbEE v9 => arm7_encode_fail) ∧
  arm7_enc (Inst (Mem Store r1 (Addr r2 a))) =
  (let
     c = i2w a;
     (add,imm12) = if 0w ≤ c then (T,c) else (F,0xFFFFFFFFw * c)
   in
     case
       if imm12 ≤₊ 4095w then
         ARM
           (n2w (MOD_2EXP 4 r1 * 4096) ‖ n2w (MOD_2EXP 4 r2 * 65536) ‖ (0 >< 0) (v2w [add]) ≪ 23 ‖ (11 >< 0) imm12 ‖
            0xE5000000w)
       else BadCode "StoreWord"
     of
       ARM w => [(7 >< 0) w; (15 >< 8) w; (23 >< 16) w; (31 >< 24) w]
     | BadCode v6 => arm7_encode_fail
     | Thumb v7 => arm7_encode_fail
     | Thumb2 v8 => arm7_encode_fail
     | ThumbEE v9 => arm7_encode_fail) ∧
  arm7_enc (Inst (Mem Store16 r1 (Addr r2 a))) =
  (let
     c = i2w a;
     (add,imm12) = if 0w ≤ c then (T,c) else (F,0xFFFFFFFFw * c)
   in
     case
       if imm12 ≤₊ 255w then
         ARM
           (n2w (MOD_2EXP 4 r1 * 4096) ‖ n2w (MOD_2EXP 4 r2 * 65536) ‖ (7 >< 4) imm12 ≪ 8 ‖ (0 >< 0) (v2w [add]) ≪ 23 ‖
            (3 >< 0) imm12 ‖ 0xE14000B0w)
       else BadCode "StoreHalf"
     of
       ARM w => [(7 >< 0) w; (15 >< 8) w; (23 >< 16) w; (31 >< 24) w]
     | BadCode v6 => arm7_encode_fail
     | Thumb v7 => arm7_encode_fail
     | Thumb2 v8 => arm7_encode_fail
     | ThumbEE v9 => arm7_encode_fail) ∧
  arm7_enc (Inst (Mem Store8 r1 (Addr r2 a))) =
  (let
     c = i2w a;
     (add,imm12) = if 0w ≤ c then (T,c) else (F,0xFFFFFFFFw * c)
   in
     case
       if imm12 ≤₊ 4095w then
         ARM
           (n2w (MOD_2EXP 4 r1 * 4096) ‖ n2w (MOD_2EXP 4 r2 * 65536) ‖ (0 >< 0) (v2w [add]) ≪ 23 ‖ (11 >< 0) imm12 ‖
            0xE5400000w)
       else BadCode "StoreByte"
     of
       ARM w => [(7 >< 0) w; (15 >< 8) w; (23 >< 16) w; (31 >< 24) w]
     | BadCode v6 => arm7_encode_fail
     | Thumb v7 => arm7_encode_fail
     | Thumb2 v8 => arm7_encode_fail
     | ThumbEE v9 => arm7_encode_fail) ∧
  arm7_enc (Inst (Mem Load32 r1 (Addr r2 a))) =
  (let
     c = i2w a;
     (add,imm12) = if 0w ≤ c then (T,c) else (F,0xFFFFFFFFw * c)
   in
     case
       if imm12 ≤₊ 4095w then
         ARM
           (n2w (MOD_2EXP 4 r1 * 4096) ‖ n2w (MOD_2EXP 4 r2 * 65536) ‖ (0 >< 0) (v2w [add]) ≪ 23 ‖ (11 >< 0) imm12 ‖
            0xE5100000w)
       else BadCode "LoadWord"
     of
       ARM w => [(7 >< 0) w; (15 >< 8) w; (23 >< 16) w; (31 >< 24) w]
     | BadCode v6 => arm7_encode_fail
     | Thumb v7 => arm7_encode_fail
     | Thumb2 v8 => arm7_encode_fail
     | ThumbEE v9 => arm7_encode_fail) ∧
  arm7_enc (Inst (Mem Store32 r1 (Addr r2 a))) =
  (let
     c = i2w a;
     (add,imm12) = if 0w ≤ c then (T,c) else (F,0xFFFFFFFFw * c)
   in
     case
       if imm12 ≤₊ 4095w then
         ARM
           (n2w (MOD_2EXP 4 r1 * 4096) ‖ n2w (MOD_2EXP 4 r2 * 65536) ‖ (0 >< 0) (v2w [add]) ≪ 23 ‖ (11 >< 0) imm12 ‖
            0xE5000000w)
       else BadCode "StoreWord"
     of
       ARM w => [(7 >< 0) w; (15 >< 8) w; (23 >< 16) w; (31 >< 24) w]
     | BadCode v6 => arm7_encode_fail
     | Thumb v7 => arm7_encode_fail
     | Thumb2 v8 => arm7_encode_fail
     | ThumbEE v9 => arm7_encode_fail) ∧
  arm7_enc (Jump a) =
  (case
     if 0xFE000000w ≤ i2w a + 0xFFFFFFF8w ∧ i2w a + 0xFFFFFFF8w ≤ 0x1FFFFFCw ∧ aligned 2 (i2w a) then
       ARM ((25 >< 2) (i2w a + 0xFFFFFFF8w) ‖ 0xEA000000w)
     else BadCode "B: bad offset"
   of
     ARM w => [(7 >< 0) w; (15 >< 8) w; (23 >< 16) w; (31 >< 24) w]
   | BadCode v6 => arm7_encode_fail
   | Thumb v7 => arm7_encode_fail
   | Thumb2 v8 => arm7_encode_fail
   | ThumbEE v9 => arm7_encode_fail) ∧
  arm7_enc (JumpCmp cmp r1 (Reg r2) a) =
  (let
     (opc,c) = arm7_cmp cmp
   in
     n2w (MOD_2EXP 4 r2)::0w::(n2w (MOD_2EXP 4 r1) ‖ (1 >< 0) opc ≪ 5 ‖ 16w)::225w::
       case
         if 0xFE000000w ≤ i2w a + 0xFFFFFFF4w ∧ i2w a + 0xFFFFFFF4w ≤ 0x1FFFFFCw ∧ aligned 2 (i2w a) then
           ARM ((3 >< 0) c ≪ 28 ‖ (25 >< 2) (i2w a + 0xFFFFFFF4w) ‖ 0xA000000w)
         else BadCode "B: bad offset"
       of
         ARM w => [(7 >< 0) w; (15 >< 8) w; (23 >< 16) w; (31 >< 24) w]
       | BadCode v6 => arm7_encode_fail
       | Thumb v7 => arm7_encode_fail
       | Thumb2 v8 => arm7_encode_fail
       | ThumbEE v9 => arm7_encode_fail) ∧
  arm7_enc (JumpCmp cmp r (Imm i) a) =
  (let
     (opc,c) = arm7_cmp cmp
   in
     case EncodeARMImmediate (i2w i) of
       NONE => arm7_encode_fail
     | SOME imm12 =>
       (7 >< 0) imm12::(11 >< 8) imm12::(n2w (MOD_2EXP 4 r) ‖ (1 >< 0) opc ≪ 5 ‖ 16w)::227w::
         case
           if 0xFE000000w ≤ i2w a + 0xFFFFFFF4w ∧ i2w a + 0xFFFFFFF4w ≤ 0x1FFFFFCw ∧ aligned 2 (i2w a) then
             ARM ((3 >< 0) c ≪ 28 ‖ (25 >< 2) (i2w a + 0xFFFFFFF4w) ‖ 0xA000000w)
           else BadCode "B: bad offset"
         of
           ARM w => [(7 >< 0) w; (15 >< 8) w; (23 >< 16) w; (31 >< 24) w]
         | BadCode v6 => arm7_encode_fail
         | Thumb v7 => arm7_encode_fail
         | Thumb2 v8 => arm7_encode_fail
         | ThumbEE v9 => arm7_encode_fail) ∧
  arm7_enc (Call a) =
  (case
     if 0xFE000000w ≤ i2w a + 0xFFFFFFF8w ∧ i2w a + 0xFFFFFFF8w ≤ 0x1FFFFFCw ∧ aligned 2 (i2w a) then
       ARM ((25 >< 2) (i2w a + 0xFFFFFFF8w) ‖ 0xEB000000w)
     else BadCode "BL: bad offset"
   of
     ARM w => [(7 >< 0) w; (15 >< 8) w; (23 >< 16) w; (31 >< 24) w]
   | BadCode v6 => arm7_encode_fail
   | Thumb v7 => arm7_encode_fail
   | Thumb2 v8 => arm7_encode_fail
   | ThumbEE v9 => arm7_encode_fail) ∧ arm7_enc (JumpReg r) = [n2w (MOD_2EXP 4 r) ‖ 16w; 255w; 47w; 225w] ∧
  arm7_enc (Loc r i) =
  (let
     i = i2w i;
     (opc,imm32) = if 8w ≤ i then (4w,i + 0xFFFFFFF8w) else (2w,0xFFFFFFFFw * i + 8w);
     imm32b0 = (7 >< 0) imm32
   in
     if (31 >< 24) imm32 ≠ 0w then
       [(31 >< 24) imm32; n2w (MOD_2EXP 4 r * 16) ‖ 4w; (2 >< 0) opc ≪ 5 ‖ 15w; (3 >< 3) opc ‖ 226w; (23 >< 16) imm32;
        n2w (MOD_2EXP 4 r * 16) ‖ 8w; n2w (MOD_2EXP 4 r) ‖ (2 >< 0) opc ≪ 5; (3 >< 3) opc ‖ 226w; (15 >< 8) imm32;
        n2w (MOD_2EXP 4 r * 16) ‖ 12w; n2w (MOD_2EXP 4 r) ‖ (2 >< 0) opc ≪ 5; (3 >< 3) opc ‖ 226w; (7 >< 0) imm32b0;
        n2w (MOD_2EXP 4 r * 16) ‖ (11 >< 8) imm32b0; n2w (MOD_2EXP 4 r) ‖ (2 >< 0) opc ≪ 5; (3 >< 3) opc ‖ 226w]
     else if (23 >< 16) imm32 ≠ 0w then
       [(23 >< 16) imm32; n2w (MOD_2EXP 4 r * 16) ‖ 8w; (2 >< 0) opc ≪ 5 ‖ 15w; (3 >< 3) opc ‖ 226w; (15 >< 8) imm32;
        n2w (MOD_2EXP 4 r * 16) ‖ 12w; n2w (MOD_2EXP 4 r) ‖ (2 >< 0) opc ≪ 5; (3 >< 3) opc ‖ 226w; (7 >< 0) imm32b0;
        n2w (MOD_2EXP 4 r * 16) ‖ (11 >< 8) imm32b0; n2w (MOD_2EXP 4 r) ‖ (2 >< 0) opc ≪ 5; (3 >< 3) opc ‖ 226w]
     else if (15 >< 8) imm32 ≠ 0w then
       [(15 >< 8) imm32; n2w (MOD_2EXP 4 r * 16) ‖ 12w; (2 >< 0) opc ≪ 5 ‖ 15w; (3 >< 3) opc ‖ 226w; (7 >< 0) imm32b0;
        n2w (MOD_2EXP 4 r * 16) ‖ (11 >< 8) imm32b0; n2w (MOD_2EXP 4 r) ‖ (2 >< 0) opc ≪ 5; (3 >< 3) opc ‖ 226w]
     else [(7 >< 0) imm32b0; n2w (MOD_2EXP 4 r * 16) ‖ (11 >< 8) imm32b0; (2 >< 0) opc ≪ 5 ‖ 15w; (3 >< 3) opc ‖ 226w]) ∧
  arm7_enc (Inst (FP (FPLess n d1 d2))) =
  [n2w (BITS 4 4 d2 * 32) ‖ n2w (MOD_2EXP 4 d2) ‖ 192w; n2w (MOD_2EXP 4 d1 * 16) ‖ 11w; n2w (BITS 4 4 d1 * 64) ‖ 180w;
   238w; 16w; 250w; 241w; 238w; 0w; n2w (MOD_2EXP 4 n * 16); 160w; 227w; 1w; n2w (MOD_2EXP 4 n * 16); 160w; 179w; 0w;
   n2w (MOD_2EXP 4 n * 16); 160w; 99w] ∧
  arm7_enc (Inst (FP (FPLessEqual n d1 d2))) =
  [n2w (BITS 4 4 d2 * 32) ‖ n2w (MOD_2EXP 4 d2) ‖ 192w; n2w (MOD_2EXP 4 d1 * 16) ‖ 11w; n2w (BITS 4 4 d1 * 64) ‖ 180w;
   238w; 16w; 250w; 241w; 238w; 0w; n2w (MOD_2EXP 4 n * 16); 160w; 227w; 1w; n2w (MOD_2EXP 4 n * 16); 160w; 211w; 0w;
   n2w (MOD_2EXP 4 n * 16); 160w; 99w] ∧
  arm7_enc (Inst (FP (FPEqual n d1 d2))) =
  [n2w (BITS 4 4 d2 * 32) ‖ n2w (MOD_2EXP 4 d2) ‖ 192w; n2w (MOD_2EXP 4 d1 * 16) ‖ 11w; n2w (BITS 4 4 d1 * 64) ‖ 180w;
   238w; 16w; 250w; 241w; 238w; 0w; n2w (MOD_2EXP 4 n * 16); 160w; 227w; 1w; n2w (MOD_2EXP 4 n * 16); 160w; 3w; 0w;
   n2w (MOD_2EXP 4 n * 16); 160w; 99w] ∧
  arm7_enc (Inst (FP (FPMov d1 d2))) =
  [n2w (BITS 4 4 d2 * 32) ‖ n2w (MOD_2EXP 4 d2) ‖ 64w; n2w (MOD_2EXP 4 d1 * 16) ‖ 11w; n2w (BITS 4 4 d1 * 64) ‖ 176w;
   238w] ∧
  arm7_enc (Inst (FP (FPAbs d1 d2))) =
  [n2w (BITS 4 4 d2 * 32) ‖ n2w (MOD_2EXP 4 d2) ‖ 192w; n2w (MOD_2EXP 4 d1 * 16) ‖ 11w; n2w (BITS 4 4 d1 * 64) ‖ 176w;
   238w] ∧
  arm7_enc (Inst (FP (FPNeg d1 d2))) =
  [n2w (BITS 4 4 d2 * 32) ‖ n2w (MOD_2EXP 4 d2) ‖ 64w; n2w (MOD_2EXP 4 d1 * 16) ‖ 11w; n2w (BITS 4 4 d1 * 64) ‖ 177w;
   238w] ∧
  arm7_enc (Inst (FP (FPSqrt d1 d2))) =
  [n2w (BITS 4 4 d2 * 32) ‖ n2w (MOD_2EXP 4 d2) ‖ 192w; n2w (MOD_2EXP 4 d1 * 16) ‖ 11w; n2w (BITS 4 4 d1 * 64) ‖ 177w;
   238w; n2w (BITS 4 4 d1 * 32) ‖ n2w (MOD_2EXP 4 d1) ‖ 192w; n2w (MOD_2EXP 4 d1 * 16) ‖ 11w;
   n2w (BITS 4 4 d1 * 64) ‖ 180w; 238w; 16w; 250w; 241w; 238w; 63w; 203w; 77w; 108w; 0w; 192w; 224w; 99w;
   n2w (BITS 4 4 d1 * 32) ‖ n2w (MOD_2EXP 4 d1) ‖ 16w; 203w; 76w; 108w; 63w; 203w; 93w; 108w] ∧
  arm7_enc (Inst (FP (FPAdd d1 d2 d3))) =
  [n2w (BITS 4 4 d2 * 128) ‖ n2w (BITS 4 4 d3 * 32) ‖ n2w (MOD_2EXP 4 d3); n2w (MOD_2EXP 4 d1 * 16) ‖ 11w;
   n2w (BITS 4 4 d1 * 64) ‖ n2w (MOD_2EXP 4 d2) ‖ 48w; 238w; n2w (BITS 4 4 d1 * 32) ‖ n2w (MOD_2EXP 4 d1) ‖ 192w;
   n2w (MOD_2EXP 4 d1 * 16) ‖ 11w; n2w (BITS 4 4 d1 * 64) ‖ 180w; 238w; 16w; 250w; 241w; 238w; 63w; 203w; 77w; 108w; 0w;
   192w; 224w; 99w; n2w (BITS 4 4 d1 * 32) ‖ n2w (MOD_2EXP 4 d1) ‖ 16w; 203w; 76w; 108w; 63w; 203w; 93w; 108w] ∧
  arm7_enc (Inst (FP (FPSub d1 d2 d3))) =
  [n2w (BITS 4 4 d2 * 128) ‖ n2w (BITS 4 4 d3 * 32) ‖ n2w (MOD_2EXP 4 d3) ‖ 64w; n2w (MOD_2EXP 4 d1 * 16) ‖ 11w;
   n2w (BITS 4 4 d1 * 64) ‖ n2w (MOD_2EXP 4 d2) ‖ 48w; 238w; n2w (BITS 4 4 d1 * 32) ‖ n2w (MOD_2EXP 4 d1) ‖ 192w;
   n2w (MOD_2EXP 4 d1 * 16) ‖ 11w; n2w (BITS 4 4 d1 * 64) ‖ 180w; 238w; 16w; 250w; 241w; 238w; 63w; 203w; 77w; 108w; 0w;
   192w; 224w; 99w; n2w (BITS 4 4 d1 * 32) ‖ n2w (MOD_2EXP 4 d1) ‖ 16w; 203w; 76w; 108w; 63w; 203w; 93w; 108w] ∧
  arm7_enc (Inst (FP (FPMul d1 d2 d3))) =
  [n2w (BITS 4 4 d2 * 128) ‖ n2w (BITS 4 4 d3 * 32) ‖ n2w (MOD_2EXP 4 d3); n2w (MOD_2EXP 4 d1 * 16) ‖ 11w;
   n2w (BITS 4 4 d1 * 64) ‖ n2w (MOD_2EXP 4 d2) ‖ 32w; 238w; n2w (BITS 4 4 d1 * 32) ‖ n2w (MOD_2EXP 4 d1) ‖ 192w;
   n2w (MOD_2EXP 4 d1 * 16) ‖ 11w; n2w (BITS 4 4 d1 * 64) ‖ 180w; 238w; 16w; 250w; 241w; 238w; 63w; 203w; 77w; 108w; 0w;
   192w; 224w; 99w; n2w (BITS 4 4 d1 * 32) ‖ n2w (MOD_2EXP 4 d1) ‖ 16w; 203w; 76w; 108w; 63w; 203w; 93w; 108w] ∧
  arm7_enc (Inst (FP (FPDiv d1 d2 d3))) =
  [n2w (BITS 4 4 d2 * 128) ‖ n2w (BITS 4 4 d3 * 32) ‖ n2w (MOD_2EXP 4 d3); n2w (MOD_2EXP 4 d1 * 16) ‖ 11w;
   n2w (BITS 4 4 d1 * 64) ‖ n2w (MOD_2EXP 4 d2) ‖ 128w; 238w; n2w (BITS 4 4 d1 * 32) ‖ n2w (MOD_2EXP 4 d1) ‖ 192w;
   n2w (MOD_2EXP 4 d1 * 16) ‖ 11w; n2w (BITS 4 4 d1 * 64) ‖ 180w; 238w; 16w; 250w; 241w; 238w; 63w; 203w; 77w; 108w; 0w;
   192w; 224w; 99w; n2w (BITS 4 4 d1 * 32) ‖ n2w (MOD_2EXP 4 d1) ‖ 16w; 203w; 76w; 108w; 63w; 203w; 93w; 108w] ∧
  arm7_enc (Inst (FP (FPFma d1 d2 d3))) =
  [n2w (BITS 4 4 d2 * 128) ‖ n2w (BITS 4 4 d3 * 32) ‖ n2w (MOD_2EXP 4 d3); n2w (MOD_2EXP 4 d1 * 16) ‖ 11w;
   n2w (BITS 4 4 d1 * 64) ‖ n2w (MOD_2EXP 4 d2) ‖ 160w; 238w; n2w (BITS 4 4 d1 * 32) ‖ n2w (MOD_2EXP 4 d1) ‖ 192w;
   n2w (MOD_2EXP 4 d1 * 16) ‖ 11w; n2w (BITS 4 4 d1 * 64) ‖ 180w; 238w; 16w; 250w; 241w; 238w; 63w; 203w; 77w; 108w; 0w;
   192w; 224w; 99w; n2w (BITS 4 4 d1 * 32) ‖ n2w (MOD_2EXP 4 d1) ‖ 16w; 203w; 76w; 108w; 63w; 203w; 93w; 108w] ∧
  arm7_enc (Inst (FP (FPMovToReg r1 r2 d))) =
  [n2w (BITS 4 4 d * 32) ‖ n2w (MOD_2EXP 4 d) ‖ 16w; n2w (MOD_2EXP 4 r1 * 16) ‖ 11w; n2w (MOD_2EXP 4 r2) ‖ 80w; 236w] ∧
  arm7_enc (Inst (FP (FPMovFromReg d r1 r2))) =
  [n2w (BITS 4 4 d * 32) ‖ n2w (MOD_2EXP 4 d) ‖ 16w; n2w (MOD_2EXP 4 r1 * 16) ‖ 11w; n2w (MOD_2EXP 4 r2) ‖ 64w; 236w] ∧
  arm7_enc (Inst (FP (FPToInt d1 d2))) =
  [n2w (BITS 4 4 d2 * 32) ‖ n2w (MOD_2EXP 4 d2) ‖ 64w; n2w (BITS 4 1 d1 * 16) ‖ 11w; n2w (BITS 0 0 d1 * 64) ‖ 189w;
   238w] ∧
  arm7_enc (Inst (FP (FPFromInt d1 d2))) =
  [n2w (BITS 0 0 d2 * 32) ‖ n2w (BITS 4 1 d2) ‖ 192w; n2w (MOD_2EXP 4 d1 * 16) ‖ 11w; n2w (BITS 4 4 d1 * 64) ‖ 184w;
   238w] -/
theorem arm7_encode_rwts (r : Nat) (i : Int) (bop : binop) (r1 : Nat) (r2 : Nat) (r3 : Nat) (sh : shift) (r4 : Nat) (rd : Nat) (ra : Nat) (rb : Nat) (ro : Nat) (v8 : Nat) (v9 : Nat) (v10 : Nat) (v11 : Nat) (a : Int) (cmp : asm.cmp) (n : Nat) (d1 : Nat) (d2 : Nat) (d3 : Nat) (d : Nat) :
    arm7_enc (Inst Skip) = [n2w 0, n2w 0, n2w 160, n2w 225] ∧
      (arm7_enc (Inst (Const r i)) =
          let i := (i2w i : word (Fin 32));
          match EncodeARMImmediate i with
          | none =>
            (match EncodeARMImmediate (word_1comp i) with
            | none =>
              [n2w 0, n2w (MOD_2EXP 4 r * (16 : Nat)), n2w 159, n2w 229, n2w 0, n2w 0, n2w 0, n2w 234, word_extract 7 0 i,
                word_extract 15 8 i, word_extract 23 16 i, word_extract 31 24 i]
            | some imm12 =>
              [word_extract 7 0 imm12, word_or (n2w (MOD_2EXP 4 r * (16 : Nat))) (word_extract 11 8 imm12), n2w 224,
                n2w 227])
          | some imm12 =>
            [word_extract 7 0 imm12, word_or (n2w (MOD_2EXP 4 r * (16 : Nat))) (word_extract 11 8 imm12), n2w 160,
              n2w 227]) ∧
        arm7_enc (Inst (Arith (Binop bop r1 r2 (Reg r3)))) =
            [n2w (MOD_2EXP 4 r3), n2w (MOD_2EXP 4 r1 * (16 : Nat)),
              word_or (n2w (MOD_2EXP 4 r2)) (word_lsl (word_extract 2 0 (arm7_bop bop)) 5),
              word_or (word_extract 3 3 (arm7_bop bop)) (n2w 224)] ∧
          (arm7_enc (Inst (Arith (Binop bop r1 r2 (Imm i)))) =
              if bop = Xor ∧ i = -int_of_num 1 then
                [n2w (MOD_2EXP 4 r2), n2w (MOD_2EXP 4 r1 * (16 : Nat)), n2w 224, n2w 225]
              else
                match EncodeARMImmediate (i2w i) with
                | none => arm7_encode_fail
                | some imm12 =>
                  [word_extract 7 0 imm12, word_or (n2w (MOD_2EXP 4 r1 * (16 : Nat))) (word_extract 11 8 imm12),
                    word_or (n2w (MOD_2EXP 4 r2)) (word_lsl (word_extract 2 0 (arm7_bop bop)) 5),
                    word_or (word_extract 3 3 (arm7_bop bop)) (n2w 226)]) ∧
            (arm7_enc (Inst (Arith (Shift sh r1 r2 (Reg r3)))) =
                match
                  match arm7_sh sh with
                  | .SRType_LSL =>
                    MachineCode.ARM
                      (word_or (n2w (MOD_2EXP 4 r1 * (4096 : Nat)))
                        (word_or (n2w (MOD_2EXP 4 r3 * (256 : Nat)))
                          (word_or (n2w (MOD_2EXP 4 r2))
                            (word_or (word_lsl (word_extract 1 0 (EncodeRegShift SRType.SRType_LSL)) 5)
                              (n2w 3785359376)))))
                  | .SRType_LSR =>
                    MachineCode.ARM
                      (word_or (n2w (MOD_2EXP 4 r1 * (4096 : Nat)))
                        (word_or (n2w (MOD_2EXP 4 r3 * (256 : Nat)))
                          (word_or (n2w (MOD_2EXP 4 r2))
                            (word_or (word_lsl (word_extract 1 0 (EncodeRegShift SRType.SRType_LSR)) 5)
                              (n2w 3785359376)))))
                  | .SRType_ASR =>
                    MachineCode.ARM
                      (word_or (n2w (MOD_2EXP 4 r1 * (4096 : Nat)))
                        (word_or (n2w (MOD_2EXP 4 r3 * (256 : Nat)))
                          (word_or (n2w (MOD_2EXP 4 r2))
                            (word_or (word_lsl (word_extract 1 0 (EncodeRegShift SRType.SRType_ASR)) 5)
                              (n2w 3785359376)))))
                  | .SRType_ROR =>
                    MachineCode.ARM
                      (word_or (n2w (MOD_2EXP 4 r1 * (4096 : Nat)))
                        (word_or (n2w (MOD_2EXP 4 r3 * (256 : Nat)))
                          (word_or (n2w (MOD_2EXP 4 r2))
                            (word_or (word_lsl (word_extract 1 0 (EncodeRegShift SRType.SRType_ROR)) 5)
                              (n2w 3785359376)))))
                  | .SRType_RRX => MachineCode.BadCode (lit "ShiftRegister: rrx") with
                | .ARM w => [word_extract 7 0 w, word_extract 15 8 w, word_extract 23 16 w, word_extract 31 24 w]
                | .BadCode _ => arm7_encode_fail
                | .Thumb _ => arm7_encode_fail
                | .Thumb2 _ => arm7_encode_fail
                | .ThumbEE _ => arm7_encode_fail) ∧
              (arm7_enc (Inst (Arith (Shift sh r1 r2 (Imm i)))) =
                  match
                    let (typ, imm5) :=
                      match arm7_sh sh with
                      | .SRType_LSL => ((n2w 0, n2w (Num i)) : word (Fin 2) × word (Fin 5))
                      | .SRType_LSR => ((n2w 1, if Num i = 32 then n2w 0 else n2w (Num i)) : word (Fin 2) × word (Fin 5))
                      | .SRType_ASR => ((n2w 2, if Num i = 32 then n2w 0 else n2w (Num i)) : word (Fin 2) × word (Fin 5))
                      | .SRType_ROR => ((n2w 3, n2w (Num i)) : word (Fin 2) × word (Fin 5))
                      | .SRType_RRX => ((n2w 3, n2w 0) : word (Fin 2) × word (Fin 5));
                    MachineCode.ARM
                      (word_or (n2w (MOD_2EXP 4 r1 * (4096 : Nat)))
                        (word_or (n2w (MOD_2EXP 4 r2))
                          (word_or (word_lsl (word_extract 1 0 typ) 5)
                            (word_or (word_lsl (word_extract 4 0 imm5) 7) (n2w 3785359360))))) with
                  | .ARM w => [word_extract 7 0 w, word_extract 15 8 w, word_extract 23 16 w, word_extract 31 24 w]
                  | .BadCode _ => arm7_encode_fail
                  | .Thumb _ => arm7_encode_fail
                  | .Thumb2 _ => arm7_encode_fail
                  | .ThumbEE _ => arm7_encode_fail) ∧
                arm7_enc (Inst (Arith (LongMul r1 r2 r3 r4))) =
                    [word_or (n2w (MOD_2EXP 4 r3)) (n2w 144),
                      word_or (n2w (MOD_2EXP 4 r2 * (16 : Nat))) (n2w (MOD_2EXP 4 r4)),
                      word_or (n2w (MOD_2EXP 4 r1)) (n2w 128), n2w 224] ∧
                  arm7_enc (Inst (Arith (IMul rd ra rb ro))) =
                      [word_or (n2w (MOD_2EXP 4 ra)) (n2w 144),
                        word_or (n2w (MOD_2EXP 4 rd * (16 : Nat))) (n2w (MOD_2EXP 4 rb)),
                        word_or (n2w (MOD_2EXP 4 ro)) (n2w 192), n2w 224, word_or (n2w (MOD_2EXP 4 rd)) (n2w 192), n2w 15,
                        word_or (n2w (MOD_2EXP 4 ro)) (n2w 80), n2w 225, n2w 0, n2w (MOD_2EXP 4 ro * (16 : Nat)), n2w 160,
                        n2w 3, n2w 1, n2w (MOD_2EXP 4 ro * (16 : Nat)), n2w 160, n2w 19] ∧
                    arm7_enc (Inst (Arith (IDiv v8 v9 v10 v11))) = arm7_encode_fail ∧
                      arm7_enc (Inst (Arith (AddCarry r1 r2 r3 r4))) =
                          [n2w 0, n2w 0, word_or (n2w (MOD_2EXP 4 r4)) (n2w 80), n2w 227, n2w 0, n2w 0,
                            word_or (n2w (MOD_2EXP 4 r4)) (n2w 112), n2w 3, n2w (MOD_2EXP 4 r3),
                            n2w (MOD_2EXP 4 r1 * (16 : Nat)), word_or (n2w (MOD_2EXP 4 r2)) (n2w 176), n2w 224, n2w 0,
                            n2w (MOD_2EXP 4 r4 * (16 : Nat)), n2w 160, n2w 51, n2w 1, n2w (MOD_2EXP 4 r4 * (16 : Nat)),
                            n2w 160, n2w 35] ∧
                        arm7_enc (Inst (Arith (AddOverflow r1 r2 r3 r4))) =
                            [n2w (MOD_2EXP 4 r3), n2w (MOD_2EXP 4 r1 * (16 : Nat)),
                              word_or (n2w (MOD_2EXP 4 r2)) (n2w 144), n2w 224, n2w 0, n2w (MOD_2EXP 4 r4 * (16 : Nat)),
                              n2w 160, n2w 115, n2w 1, n2w (MOD_2EXP 4 r4 * (16 : Nat)), n2w 160, n2w 99] ∧
                          arm7_enc (Inst (Arith (SubOverflow r1 r2 r3 r4))) =
                              [n2w (MOD_2EXP 4 r3), n2w (MOD_2EXP 4 r1 * (16 : Nat)),
                                word_or (n2w (MOD_2EXP 4 r2)) (n2w 80), n2w 224, n2w 0, n2w (MOD_2EXP 4 r4 * (16 : Nat)),
                                n2w 160, n2w 115, n2w 1, n2w (MOD_2EXP 4 r4 * (16 : Nat)), n2w 160, n2w 99] ∧
                            (arm7_enc (Inst (Mem Load r1 (Addr r2 a))) =
                                let c := (i2w a : word (Fin 32));
                                let (add, imm12) :=
                                  if word_le (n2w 0) c then (True, c) else (False, word_mul (n2w 4294967295) c);
                                match
                                  if word_ls imm12 (n2w 4095) then
                                    MachineCode.ARM
                                      (word_or (n2w (MOD_2EXP 4 r1 * (4096 : Nat)))
                                        (word_or (n2w (MOD_2EXP 4 r2 * (65536 : Nat)))
                                          (word_or (word_lsl (word_extract 0 0 (v2w [add] : word (Fin 1))) 23)
                                            (word_or (word_extract 11 0 imm12) (n2w 3843031040)))))
                                  else MachineCode.BadCode (lit "LoadWord") with
                                | .ARM w =>
                                  [word_extract 7 0 w, word_extract 15 8 w, word_extract 23 16 w, word_extract 31 24 w]
                                | .BadCode _ => arm7_encode_fail
                                | .Thumb _ => arm7_encode_fail
                                | .Thumb2 _ => arm7_encode_fail
                                | .ThumbEE _ => arm7_encode_fail) ∧
                              (arm7_enc (Inst (Mem Load16 r1 (Addr r2 a))) =
                                  let c := (i2w a : word (Fin 32));
                                  let (add, imm12) :=
                                    if word_le (n2w 0) c then (True, c) else (False, word_mul (n2w 4294967295) c);
                                  match
                                    if word_ls imm12 (n2w 255) then
                                      MachineCode.ARM
                                        (word_or (n2w (MOD_2EXP 4 r1 * (4096 : Nat)))
                                          (word_or (n2w (MOD_2EXP 4 r2 * (65536 : Nat)))
                                            (word_or (word_lsl (word_extract 7 4 imm12) 8)
                                              (word_or (word_lsl (word_extract 0 0 (v2w [add] : word (Fin 1))) 23)
                                                (word_or (word_extract 3 0 imm12) (n2w 3780116656))))))
                                    else MachineCode.BadCode (lit "LoadHalf") with
                                  | .ARM w =>
                                    [word_extract 7 0 w, word_extract 15 8 w, word_extract 23 16 w, word_extract 31 24 w]
                                  | .BadCode _ => arm7_encode_fail
                                  | .Thumb _ => arm7_encode_fail
                                  | .Thumb2 _ => arm7_encode_fail
                                  | .ThumbEE _ => arm7_encode_fail) ∧
                                (arm7_enc (Inst (Mem Load8 r1 (Addr r2 a))) =
                                    let c := (i2w a : word (Fin 32));
                                    let (add, imm12) :=
                                      if word_le (n2w 0) c then (True, c) else (False, word_mul (n2w 4294967295) c);
                                    match
                                      if word_ls imm12 (n2w 4095) then
                                        MachineCode.ARM
                                          (word_or (n2w (MOD_2EXP 4 r1 * (4096 : Nat)))
                                            (word_or (n2w (MOD_2EXP 4 r2 * (65536 : Nat)))
                                              (word_or (word_lsl (word_extract 0 0 (v2w [add] : word (Fin 1))) 23)
                                                (word_or (word_extract 11 0 imm12) (n2w 3847225344)))))
                                      else
                                        if word_ls imm12 (n2w 255) then
                                          MachineCode.ARM
                                            (word_or (n2w (MOD_2EXP 4 r1 * (4096 : Nat)))
                                              (word_or (n2w (MOD_2EXP 4 r2 * (65536 : Nat)))
                                                (word_or (word_lsl (word_extract 7 4 imm12) 8)
                                                  (word_or (word_lsl (word_extract 0 0 (v2w [add] : word (Fin 1))) 23)
                                                    (word_or (word_extract 3 0 imm12) (n2w 3780116688))))))
                                        else MachineCode.BadCode (lit "LoadByte") with
                                    | .ARM w =>
                                      [word_extract 7 0 w, word_extract 15 8 w, word_extract 23 16 w,
                                        word_extract 31 24 w]
                                    | .BadCode _ => arm7_encode_fail
                                    | .Thumb _ => arm7_encode_fail
                                    | .Thumb2 _ => arm7_encode_fail
                                    | .ThumbEE _ => arm7_encode_fail) ∧
                                  (arm7_enc (Inst (Mem Store r1 (Addr r2 a))) =
                                      let c := (i2w a : word (Fin 32));
                                      let (add, imm12) :=
                                        if word_le (n2w 0) c then (True, c) else (False, word_mul (n2w 4294967295) c);
                                      match
                                        if word_ls imm12 (n2w 4095) then
                                          MachineCode.ARM
                                            (word_or (n2w (MOD_2EXP 4 r1 * (4096 : Nat)))
                                              (word_or (n2w (MOD_2EXP 4 r2 * (65536 : Nat)))
                                                (word_or (word_lsl (word_extract 0 0 (v2w [add] : word (Fin 1))) 23)
                                                  (word_or (word_extract 11 0 imm12) (n2w 3841982464)))))
                                        else MachineCode.BadCode (lit "StoreWord") with
                                      | .ARM w =>
                                        [word_extract 7 0 w, word_extract 15 8 w, word_extract 23 16 w,
                                          word_extract 31 24 w]
                                      | .BadCode _ => arm7_encode_fail
                                      | .Thumb _ => arm7_encode_fail
                                      | .Thumb2 _ => arm7_encode_fail
                                      | .ThumbEE _ => arm7_encode_fail) ∧
                                    (arm7_enc (Inst (Mem Store16 r1 (Addr r2 a))) =
                                        let c := (i2w a : word (Fin 32));
                                        let (add, imm12) :=
                                          if word_le (n2w 0) c then (True, c) else (False, word_mul (n2w 4294967295) c);
                                        match
                                          if word_ls imm12 (n2w 255) then
                                            MachineCode.ARM
                                              (word_or (n2w (MOD_2EXP 4 r1 * (4096 : Nat)))
                                                (word_or (n2w (MOD_2EXP 4 r2 * (65536 : Nat)))
                                                  (word_or (word_lsl (word_extract 7 4 imm12) 8)
                                                    (word_or (word_lsl (word_extract 0 0 (v2w [add] : word (Fin 1))) 23)
                                                      (word_or (word_extract 3 0 imm12) (n2w 3779068080))))))
                                          else MachineCode.BadCode (lit "StoreHalf") with
                                        | .ARM w =>
                                          [word_extract 7 0 w, word_extract 15 8 w, word_extract 23 16 w,
                                            word_extract 31 24 w]
                                        | .BadCode _ => arm7_encode_fail
                                        | .Thumb _ => arm7_encode_fail
                                        | .Thumb2 _ => arm7_encode_fail
                                        | .ThumbEE _ => arm7_encode_fail) ∧
                                      (arm7_enc (Inst (Mem Store8 r1 (Addr r2 a))) =
                                          let c := (i2w a : word (Fin 32));
                                          let (add, imm12) :=
                                            if word_le (n2w 0) c then (True, c) else (False, word_mul (n2w 4294967295) c);
                                          match
                                            if word_ls imm12 (n2w 4095) then
                                              MachineCode.ARM
                                                (word_or (n2w (MOD_2EXP 4 r1 * (4096 : Nat)))
                                                  (word_or (n2w (MOD_2EXP 4 r2 * (65536 : Nat)))
                                                    (word_or (word_lsl (word_extract 0 0 (v2w [add] : word (Fin 1))) 23)
                                                      (word_or (word_extract 11 0 imm12) (n2w 3846176768)))))
                                            else MachineCode.BadCode (lit "StoreByte") with
                                          | .ARM w =>
                                            [word_extract 7 0 w, word_extract 15 8 w, word_extract 23 16 w,
                                              word_extract 31 24 w]
                                          | .BadCode _ => arm7_encode_fail
                                          | .Thumb _ => arm7_encode_fail
                                          | .Thumb2 _ => arm7_encode_fail
                                          | .ThumbEE _ => arm7_encode_fail) ∧
                                        (arm7_enc (Inst (Mem Load32 r1 (Addr r2 a))) =
                                            let c := (i2w a : word (Fin 32));
                                            let (add, imm12) :=
                                              if word_le (n2w 0) c then (True, c)
                                              else (False, word_mul (n2w 4294967295) c);
                                            match
                                              if word_ls imm12 (n2w 4095) then
                                                MachineCode.ARM
                                                  (word_or (n2w (MOD_2EXP 4 r1 * (4096 : Nat)))
                                                    (word_or (n2w (MOD_2EXP 4 r2 * (65536 : Nat)))
                                                      (word_or (word_lsl (word_extract 0 0 (v2w [add] : word (Fin 1))) 23)
                                                        (word_or (word_extract 11 0 imm12) (n2w 3843031040)))))
                                              else MachineCode.BadCode (lit "LoadWord") with
                                            | .ARM w =>
                                              [word_extract 7 0 w, word_extract 15 8 w, word_extract 23 16 w,
                                                word_extract 31 24 w]
                                            | .BadCode _ => arm7_encode_fail
                                            | .Thumb _ => arm7_encode_fail
                                            | .Thumb2 _ => arm7_encode_fail
                                            | .ThumbEE _ => arm7_encode_fail) ∧
                                          (arm7_enc (Inst (Mem Store32 r1 (Addr r2 a))) =
                                              let c := (i2w a : word (Fin 32));
                                              let (add, imm12) :=
                                                if word_le (n2w 0) c then (True, c)
                                                else (False, word_mul (n2w 4294967295) c);
                                              match
                                                if word_ls imm12 (n2w 4095) then
                                                  MachineCode.ARM
                                                    (word_or (n2w (MOD_2EXP 4 r1 * (4096 : Nat)))
                                                      (word_or (n2w (MOD_2EXP 4 r2 * (65536 : Nat)))
                                                        (word_or
                                                          (word_lsl (word_extract 0 0 (v2w [add] : word (Fin 1))) 23)
                                                          (word_or (word_extract 11 0 imm12) (n2w 3841982464)))))
                                                else MachineCode.BadCode (lit "StoreWord") with
                                              | .ARM w =>
                                                [word_extract 7 0 w, word_extract 15 8 w, word_extract 23 16 w,
                                                  word_extract 31 24 w]
                                              | .BadCode _ => arm7_encode_fail
                                              | .Thumb _ => arm7_encode_fail
                                              | .Thumb2 _ => arm7_encode_fail
                                              | .ThumbEE _ => arm7_encode_fail) ∧
                                            (arm7_enc (Jump a) =
                                                match
                                                  if
                                                      word_le (n2w 4261412864 : word (Fin 32))
                                                          (word_add (i2w a) (n2w 4294967288)) ∧
                                                        word_le (word_add (i2w a) (n2w 4294967288) : word (Fin 32))
                                                            (n2w 33554428) ∧
                                                          aligned 2 (i2w a : word (Fin 32)) then
                                                    MachineCode.ARM
                                                      (word_or
                                                        (word_extract 25 2
                                                          (word_add (i2w a) (n2w 4294967288) : word (Fin 32)))
                                                        (n2w 3925868544))
                                                  else MachineCode.BadCode (lit "B: bad offset") with
                                                | .ARM w =>
                                                  [word_extract 7 0 w, word_extract 15 8 w, word_extract 23 16 w,
                                                    word_extract 31 24 w]
                                                | .BadCode _ => arm7_encode_fail
                                                | .Thumb _ => arm7_encode_fail
                                                | .Thumb2 _ => arm7_encode_fail
                                                | .ThumbEE _ => arm7_encode_fail) ∧
                                              (arm7_enc (JumpCmp cmp r1 (Reg r2) a) =
                                                  let (opc, c) := arm7_cmp cmp;
                                                  n2w (MOD_2EXP 4 r2) ::
                                                    n2w 0 ::
                                                      word_or (n2w (MOD_2EXP 4 r1))
                                                          (word_or (word_lsl (word_extract 1 0 opc) 5) (n2w 16)) ::
                                                        n2w 225 ::
                                                          match
                                                            if
                                                                word_le (n2w 4261412864 : word (Fin 32))
                                                                    (word_add (i2w a) (n2w 4294967284)) ∧
                                                                  word_le
                                                                      (word_add (i2w a) (n2w 4294967284) : word (Fin 32))
                                                                      (n2w 33554428) ∧
                                                                    aligned 2 (i2w a : word (Fin 32)) then
                                                              MachineCode.ARM
                                                                (word_or (word_lsl (word_extract 3 0 c) 28)
                                                                  (word_or
                                                                    (word_extract 25 2
                                                                      (word_add (i2w a) (n2w 4294967284) : word (Fin 32)))
                                                                    (n2w 167772160)))
                                                            else MachineCode.BadCode (lit "B: bad offset") with
                                                          | .ARM w =>
                                                            [word_extract 7 0 w, word_extract 15 8 w,
                                                              word_extract 23 16 w, word_extract 31 24 w]
                                                          | .BadCode _ => arm7_encode_fail
                                                          | .Thumb _ => arm7_encode_fail
                                                          | .Thumb2 _ => arm7_encode_fail
                                                          | .ThumbEE _ => arm7_encode_fail) ∧
                                                (arm7_enc (JumpCmp cmp r (Imm i) a) =
                                                    let (opc, c) := arm7_cmp cmp;
                                                    match EncodeARMImmediate (i2w i) with
                                                    | none => arm7_encode_fail
                                                    | some imm12 =>
                                                      word_extract 7 0 imm12 ::
                                                        word_extract 11 8 imm12 ::
                                                          word_or (n2w (MOD_2EXP 4 r))
                                                              (word_or (word_lsl (word_extract 1 0 opc) 5) (n2w 16)) ::
                                                            n2w 227 ::
                                                              match
                                                                if
                                                                    word_le (n2w 4261412864 : word (Fin 32))
                                                                        (word_add (i2w a) (n2w 4294967284)) ∧
                                                                      word_le
                                                                          (word_add (i2w a) (n2w 4294967284) :
                                                                            word (Fin 32))
                                                                          (n2w 33554428) ∧
                                                                        aligned 2 (i2w a : word (Fin 32)) then
                                                                  MachineCode.ARM
                                                                    (word_or (word_lsl (word_extract 3 0 c) 28)
                                                                      (word_or
                                                                        (word_extract 25 2
                                                                          (word_add (i2w a) (n2w 4294967284) :
                                                                            word (Fin 32)))
                                                                        (n2w 167772160)))
                                                                else MachineCode.BadCode (lit "B: bad offset") with
                                                              | .ARM w =>
                                                                [word_extract 7 0 w, word_extract 15 8 w,
                                                                  word_extract 23 16 w, word_extract 31 24 w]
                                                              | .BadCode _ => arm7_encode_fail
                                                              | .Thumb _ => arm7_encode_fail
                                                              | .Thumb2 _ => arm7_encode_fail
                                                              | .ThumbEE _ => arm7_encode_fail) ∧
                                                  (arm7_enc (Call a) =
                                                      match
                                                        if
                                                            word_le (n2w 4261412864 : word (Fin 32))
                                                                (word_add (i2w a) (n2w 4294967288)) ∧
                                                              word_le (word_add (i2w a) (n2w 4294967288) : word (Fin 32))
                                                                  (n2w 33554428) ∧
                                                                aligned 2 (i2w a : word (Fin 32)) then
                                                          MachineCode.ARM
                                                            (word_or
                                                              (word_extract 25 2
                                                                (word_add (i2w a) (n2w 4294967288) : word (Fin 32)))
                                                              (n2w 3942645760))
                                                        else MachineCode.BadCode (lit "BL: bad offset") with
                                                      | .ARM w =>
                                                        [word_extract 7 0 w, word_extract 15 8 w, word_extract 23 16 w,
                                                          word_extract 31 24 w]
                                                      | .BadCode _ => arm7_encode_fail
                                                      | .Thumb _ => arm7_encode_fail
                                                      | .Thumb2 _ => arm7_encode_fail
                                                      | .ThumbEE _ => arm7_encode_fail) ∧
                                                    arm7_enc (JumpReg r) =
                                                        [word_or (n2w (MOD_2EXP 4 r)) (n2w 16), n2w 255, n2w 47,
                                                          n2w 225] ∧
                                                      (arm7_enc (Loc r i) =
                                                          let i := (i2w i : word (Fin 32));
                                                          let (opc, imm32) :=
                                                            (if word_le (n2w 8) i then
                                                                (n2w 4, word_add i (n2w 4294967288))
                                                              else
                                                                (n2w 2, word_add (word_mul (n2w 4294967295) i) (n2w 8)) :
                                                              word (Fin 4) × word (Fin 32));
                                                          let imm32b0 := (word_extract 7 0 imm32 : word (Fin 12));
                                                          if ¬(word_extract 31 24 imm32 : word (Fin 8)) = n2w 0 then
                                                            [word_extract 31 24 imm32,
                                                              word_or (n2w (MOD_2EXP 4 r * (16 : Nat))) (n2w 4),
                                                              word_or (word_lsl (word_extract 2 0 opc) 5) (n2w 15),
                                                              word_or (word_extract 3 3 opc) (n2w 226),
                                                              word_extract 23 16 imm32,
                                                              word_or (n2w (MOD_2EXP 4 r * (16 : Nat))) (n2w 8),
                                                              word_or (n2w (MOD_2EXP 4 r))
                                                                (word_lsl (word_extract 2 0 opc) 5),
                                                              word_or (word_extract 3 3 opc) (n2w 226),
                                                              word_extract 15 8 imm32,
                                                              word_or (n2w (MOD_2EXP 4 r * (16 : Nat))) (n2w 12),
                                                              word_or (n2w (MOD_2EXP 4 r))
                                                                (word_lsl (word_extract 2 0 opc) 5),
                                                              word_or (word_extract 3 3 opc) (n2w 226),
                                                              word_extract 7 0 imm32b0,
                                                              word_or (n2w (MOD_2EXP 4 r * (16 : Nat)))
                                                                (word_extract 11 8 imm32b0),
                                                              word_or (n2w (MOD_2EXP 4 r))
                                                                (word_lsl (word_extract 2 0 opc) 5),
                                                              word_or (word_extract 3 3 opc) (n2w 226)]
                                                          else
                                                            if ¬(word_extract 23 16 imm32 : word (Fin 8)) = n2w 0 then
                                                              [word_extract 23 16 imm32,
                                                                word_or (n2w (MOD_2EXP 4 r * (16 : Nat))) (n2w 8),
                                                                word_or (word_lsl (word_extract 2 0 opc) 5) (n2w 15),
                                                                word_or (word_extract 3 3 opc) (n2w 226),
                                                                word_extract 15 8 imm32,
                                                                word_or (n2w (MOD_2EXP 4 r * (16 : Nat))) (n2w 12),
                                                                word_or (n2w (MOD_2EXP 4 r))
                                                                  (word_lsl (word_extract 2 0 opc) 5),
                                                                word_or (word_extract 3 3 opc) (n2w 226),
                                                                word_extract 7 0 imm32b0,
                                                                word_or (n2w (MOD_2EXP 4 r * (16 : Nat)))
                                                                  (word_extract 11 8 imm32b0),
                                                                word_or (n2w (MOD_2EXP 4 r))
                                                                  (word_lsl (word_extract 2 0 opc) 5),
                                                                word_or (word_extract 3 3 opc) (n2w 226)]
                                                            else
                                                              if ¬(word_extract 15 8 imm32 : word (Fin 8)) = n2w 0 then
                                                                [word_extract 15 8 imm32,
                                                                  word_or (n2w (MOD_2EXP 4 r * (16 : Nat))) (n2w 12),
                                                                  word_or (word_lsl (word_extract 2 0 opc) 5) (n2w 15),
                                                                  word_or (word_extract 3 3 opc) (n2w 226),
                                                                  word_extract 7 0 imm32b0,
                                                                  word_or (n2w (MOD_2EXP 4 r * (16 : Nat)))
                                                                    (word_extract 11 8 imm32b0),
                                                                  word_or (n2w (MOD_2EXP 4 r))
                                                                    (word_lsl (word_extract 2 0 opc) 5),
                                                                  word_or (word_extract 3 3 opc) (n2w 226)]
                                                              else
                                                                [word_extract 7 0 imm32b0,
                                                                  word_or (n2w (MOD_2EXP 4 r * (16 : Nat)))
                                                                    (word_extract 11 8 imm32b0),
                                                                  word_or (word_lsl (word_extract 2 0 opc) 5) (n2w 15),
                                                                  word_or (word_extract 3 3 opc) (n2w 226)]) ∧
                                                        arm7_enc (Inst (FP (FPLess n d1 d2))) =
                                                            [word_or (n2w (BITS 4 4 d2 * (32 : Nat)))
                                                                (word_or (n2w (MOD_2EXP 4 d2)) (n2w 192)),
                                                              word_or (n2w (MOD_2EXP 4 d1 * (16 : Nat))) (n2w 11),
                                                              word_or (n2w (BITS 4 4 d1 * (64 : Nat))) (n2w 180), n2w 238,
                                                              n2w 16, n2w 250, n2w 241, n2w 238, n2w 0,
                                                              n2w (MOD_2EXP 4 n * (16 : Nat)), n2w 160, n2w 227, n2w 1,
                                                              n2w (MOD_2EXP 4 n * (16 : Nat)), n2w 160, n2w 179, n2w 0,
                                                              n2w (MOD_2EXP 4 n * (16 : Nat)), n2w 160, n2w 99] ∧
                                                          arm7_enc (Inst (FP (FPLessEqual n d1 d2))) =
                                                              [word_or (n2w (BITS 4 4 d2 * (32 : Nat)))
                                                                  (word_or (n2w (MOD_2EXP 4 d2)) (n2w 192)),
                                                                word_or (n2w (MOD_2EXP 4 d1 * (16 : Nat))) (n2w 11),
                                                                word_or (n2w (BITS 4 4 d1 * (64 : Nat))) (n2w 180),
                                                                n2w 238, n2w 16, n2w 250, n2w 241, n2w 238, n2w 0,
                                                                n2w (MOD_2EXP 4 n * (16 : Nat)), n2w 160, n2w 227, n2w 1,
                                                                n2w (MOD_2EXP 4 n * (16 : Nat)), n2w 160, n2w 211, n2w 0,
                                                                n2w (MOD_2EXP 4 n * (16 : Nat)), n2w 160, n2w 99] ∧
                                                            arm7_enc (Inst (FP (FPEqual n d1 d2))) =
                                                                [word_or (n2w (BITS 4 4 d2 * (32 : Nat)))
                                                                    (word_or (n2w (MOD_2EXP 4 d2)) (n2w 192)),
                                                                  word_or (n2w (MOD_2EXP 4 d1 * (16 : Nat))) (n2w 11),
                                                                  word_or (n2w (BITS 4 4 d1 * (64 : Nat))) (n2w 180),
                                                                  n2w 238, n2w 16, n2w 250, n2w 241, n2w 238, n2w 0,
                                                                  n2w (MOD_2EXP 4 n * (16 : Nat)), n2w 160, n2w 227,
                                                                  n2w 1, n2w (MOD_2EXP 4 n * (16 : Nat)), n2w 160, n2w 3,
                                                                  n2w 0, n2w (MOD_2EXP 4 n * (16 : Nat)), n2w 160,
                                                                  n2w 99] ∧
                                                              arm7_enc (Inst (FP (FPMov d1 d2))) =
                                                                  [word_or (n2w (BITS 4 4 d2 * (32 : Nat)))
                                                                      (word_or (n2w (MOD_2EXP 4 d2)) (n2w 64)),
                                                                    word_or (n2w (MOD_2EXP 4 d1 * (16 : Nat))) (n2w 11),
                                                                    word_or (n2w (BITS 4 4 d1 * (64 : Nat))) (n2w 176),
                                                                    n2w 238] ∧
                                                                arm7_enc (Inst (FP (FPAbs d1 d2))) =
                                                                    [word_or (n2w (BITS 4 4 d2 * (32 : Nat)))
                                                                        (word_or (n2w (MOD_2EXP 4 d2)) (n2w 192)),
                                                                      word_or (n2w (MOD_2EXP 4 d1 * (16 : Nat))) (n2w 11),
                                                                      word_or (n2w (BITS 4 4 d1 * (64 : Nat))) (n2w 176),
                                                                      n2w 238] ∧
                                                                  arm7_enc (Inst (FP (FPNeg d1 d2))) =
                                                                      [word_or (n2w (BITS 4 4 d2 * (32 : Nat)))
                                                                          (word_or (n2w (MOD_2EXP 4 d2)) (n2w 64)),
                                                                        word_or (n2w (MOD_2EXP 4 d1 * (16 : Nat)))
                                                                          (n2w 11),
                                                                        word_or (n2w (BITS 4 4 d1 * (64 : Nat)))
                                                                          (n2w 177),
                                                                        n2w 238] ∧
                                                                    arm7_enc (Inst (FP (FPSqrt d1 d2))) =
                                                                        [word_or (n2w (BITS 4 4 d2 * (32 : Nat)))
                                                                            (word_or (n2w (MOD_2EXP 4 d2)) (n2w 192)),
                                                                          word_or (n2w (MOD_2EXP 4 d1 * (16 : Nat)))
                                                                            (n2w 11),
                                                                          word_or (n2w (BITS 4 4 d1 * (64 : Nat)))
                                                                            (n2w 177),
                                                                          n2w 238,
                                                                          word_or (n2w (BITS 4 4 d1 * (32 : Nat)))
                                                                            (word_or (n2w (MOD_2EXP 4 d1)) (n2w 192)),
                                                                          word_or (n2w (MOD_2EXP 4 d1 * (16 : Nat)))
                                                                            (n2w 11),
                                                                          word_or (n2w (BITS 4 4 d1 * (64 : Nat)))
                                                                            (n2w 180),
                                                                          n2w 238, n2w 16, n2w 250, n2w 241, n2w 238,
                                                                          n2w 63, n2w 203, n2w 77, n2w 108, n2w 0,
                                                                          n2w 192, n2w 224, n2w 99,
                                                                          word_or (n2w (BITS 4 4 d1 * (32 : Nat)))
                                                                            (word_or (n2w (MOD_2EXP 4 d1)) (n2w 16)),
                                                                          n2w 203, n2w 76, n2w 108, n2w 63, n2w 203,
                                                                          n2w 93, n2w 108] ∧
                                                                      arm7_enc (Inst (FP (FPAdd d1 d2 d3))) =
                                                                          [word_or (n2w (BITS 4 4 d2 * (128 : Nat)))
                                                                              (word_or (n2w (BITS 4 4 d3 * (32 : Nat)))
                                                                                (n2w (MOD_2EXP 4 d3))),
                                                                            word_or (n2w (MOD_2EXP 4 d1 * (16 : Nat)))
                                                                              (n2w 11),
                                                                            word_or (n2w (BITS 4 4 d1 * (64 : Nat)))
                                                                              (word_or (n2w (MOD_2EXP 4 d2)) (n2w 48)),
                                                                            n2w 238,
                                                                            word_or (n2w (BITS 4 4 d1 * (32 : Nat)))
                                                                              (word_or (n2w (MOD_2EXP 4 d1)) (n2w 192)),
                                                                            word_or (n2w (MOD_2EXP 4 d1 * (16 : Nat)))
                                                                              (n2w 11),
                                                                            word_or (n2w (BITS 4 4 d1 * (64 : Nat)))
                                                                              (n2w 180),
                                                                            n2w 238, n2w 16, n2w 250, n2w 241, n2w 238,
                                                                            n2w 63, n2w 203, n2w 77, n2w 108, n2w 0,
                                                                            n2w 192, n2w 224, n2w 99,
                                                                            word_or (n2w (BITS 4 4 d1 * (32 : Nat)))
                                                                              (word_or (n2w (MOD_2EXP 4 d1)) (n2w 16)),
                                                                            n2w 203, n2w 76, n2w 108, n2w 63, n2w 203,
                                                                            n2w 93, n2w 108] ∧
                                                                        arm7_enc (Inst (FP (FPSub d1 d2 d3))) =
                                                                            [word_or (n2w (BITS 4 4 d2 * (128 : Nat)))
                                                                                (word_or (n2w (BITS 4 4 d3 * (32 : Nat)))
                                                                                  (word_or (n2w (MOD_2EXP 4 d3))
                                                                                    (n2w 64))),
                                                                              word_or (n2w (MOD_2EXP 4 d1 * (16 : Nat)))
                                                                                (n2w 11),
                                                                              word_or (n2w (BITS 4 4 d1 * (64 : Nat)))
                                                                                (word_or (n2w (MOD_2EXP 4 d2)) (n2w 48)),
                                                                              n2w 238,
                                                                              word_or (n2w (BITS 4 4 d1 * (32 : Nat)))
                                                                                (word_or (n2w (MOD_2EXP 4 d1)) (n2w 192)),
                                                                              word_or (n2w (MOD_2EXP 4 d1 * (16 : Nat)))
                                                                                (n2w 11),
                                                                              word_or (n2w (BITS 4 4 d1 * (64 : Nat)))
                                                                                (n2w 180),
                                                                              n2w 238, n2w 16, n2w 250, n2w 241, n2w 238,
                                                                              n2w 63, n2w 203, n2w 77, n2w 108, n2w 0,
                                                                              n2w 192, n2w 224, n2w 99,
                                                                              word_or (n2w (BITS 4 4 d1 * (32 : Nat)))
                                                                                (word_or (n2w (MOD_2EXP 4 d1)) (n2w 16)),
                                                                              n2w 203, n2w 76, n2w 108, n2w 63, n2w 203,
                                                                              n2w 93, n2w 108] ∧
                                                                          arm7_enc (Inst (FP (FPMul d1 d2 d3))) =
                                                                              [word_or (n2w (BITS 4 4 d2 * (128 : Nat)))
                                                                                  (word_or
                                                                                    (n2w (BITS 4 4 d3 * (32 : Nat)))
                                                                                    (n2w (MOD_2EXP 4 d3))),
                                                                                word_or (n2w (MOD_2EXP 4 d1 * (16 : Nat)))
                                                                                  (n2w 11),
                                                                                word_or (n2w (BITS 4 4 d1 * (64 : Nat)))
                                                                                  (word_or (n2w (MOD_2EXP 4 d2))
                                                                                    (n2w 32)),
                                                                                n2w 238,
                                                                                word_or (n2w (BITS 4 4 d1 * (32 : Nat)))
                                                                                  (word_or (n2w (MOD_2EXP 4 d1))
                                                                                    (n2w 192)),
                                                                                word_or (n2w (MOD_2EXP 4 d1 * (16 : Nat)))
                                                                                  (n2w 11),
                                                                                word_or (n2w (BITS 4 4 d1 * (64 : Nat)))
                                                                                  (n2w 180),
                                                                                n2w 238, n2w 16, n2w 250, n2w 241,
                                                                                n2w 238, n2w 63, n2w 203, n2w 77, n2w 108,
                                                                                n2w 0, n2w 192, n2w 224, n2w 99,
                                                                                word_or (n2w (BITS 4 4 d1 * (32 : Nat)))
                                                                                  (word_or (n2w (MOD_2EXP 4 d1))
                                                                                    (n2w 16)),
                                                                                n2w 203, n2w 76, n2w 108, n2w 63, n2w 203,
                                                                                n2w 93, n2w 108] ∧
                                                                            arm7_enc (Inst (FP (FPDiv d1 d2 d3))) =
                                                                                [word_or (n2w (BITS 4 4 d2 * (128 : Nat)))
                                                                                    (word_or
                                                                                      (n2w (BITS 4 4 d3 * (32 : Nat)))
                                                                                      (n2w (MOD_2EXP 4 d3))),
                                                                                  word_or
                                                                                    (n2w (MOD_2EXP 4 d1 * (16 : Nat)))
                                                                                    (n2w 11),
                                                                                  word_or (n2w (BITS 4 4 d1 * (64 : Nat)))
                                                                                    (word_or (n2w (MOD_2EXP 4 d2))
                                                                                      (n2w 128)),
                                                                                  n2w 238,
                                                                                  word_or (n2w (BITS 4 4 d1 * (32 : Nat)))
                                                                                    (word_or (n2w (MOD_2EXP 4 d1))
                                                                                      (n2w 192)),
                                                                                  word_or
                                                                                    (n2w (MOD_2EXP 4 d1 * (16 : Nat)))
                                                                                    (n2w 11),
                                                                                  word_or (n2w (BITS 4 4 d1 * (64 : Nat)))
                                                                                    (n2w 180),
                                                                                  n2w 238, n2w 16, n2w 250, n2w 241,
                                                                                  n2w 238, n2w 63, n2w 203, n2w 77,
                                                                                  n2w 108, n2w 0, n2w 192, n2w 224,
                                                                                  n2w 99,
                                                                                  word_or (n2w (BITS 4 4 d1 * (32 : Nat)))
                                                                                    (word_or (n2w (MOD_2EXP 4 d1))
                                                                                      (n2w 16)),
                                                                                  n2w 203, n2w 76, n2w 108, n2w 63,
                                                                                  n2w 203, n2w 93, n2w 108] ∧
                                                                              arm7_enc (Inst (FP (FPFma d1 d2 d3))) =
                                                                                  [word_or
                                                                                      (n2w (BITS 4 4 d2 * (128 : Nat)))
                                                                                      (word_or
                                                                                        (n2w (BITS 4 4 d3 * (32 : Nat)))
                                                                                        (n2w (MOD_2EXP 4 d3))),
                                                                                    word_or
                                                                                      (n2w (MOD_2EXP 4 d1 * (16 : Nat)))
                                                                                      (n2w 11),
                                                                                    word_or
                                                                                      (n2w (BITS 4 4 d1 * (64 : Nat)))
                                                                                      (word_or (n2w (MOD_2EXP 4 d2))
                                                                                        (n2w 160)),
                                                                                    n2w 238,
                                                                                    word_or
                                                                                      (n2w (BITS 4 4 d1 * (32 : Nat)))
                                                                                      (word_or (n2w (MOD_2EXP 4 d1))
                                                                                        (n2w 192)),
                                                                                    word_or
                                                                                      (n2w (MOD_2EXP 4 d1 * (16 : Nat)))
                                                                                      (n2w 11),
                                                                                    word_or
                                                                                      (n2w (BITS 4 4 d1 * (64 : Nat)))
                                                                                      (n2w 180),
                                                                                    n2w 238, n2w 16, n2w 250, n2w 241,
                                                                                    n2w 238, n2w 63, n2w 203, n2w 77,
                                                                                    n2w 108, n2w 0, n2w 192, n2w 224,
                                                                                    n2w 99,
                                                                                    word_or
                                                                                      (n2w (BITS 4 4 d1 * (32 : Nat)))
                                                                                      (word_or (n2w (MOD_2EXP 4 d1))
                                                                                        (n2w 16)),
                                                                                    n2w 203, n2w 76, n2w 108, n2w 63,
                                                                                    n2w 203, n2w 93, n2w 108] ∧
                                                                                arm7_enc
                                                                                      (Inst (FP (FPMovToReg r1 r2 d))) =
                                                                                    [word_or
                                                                                        (n2w (BITS 4 4 d * (32 : Nat)))
                                                                                        (word_or (n2w (MOD_2EXP 4 d))
                                                                                          (n2w 16)),
                                                                                      word_or
                                                                                        (n2w (MOD_2EXP 4 r1 * (16 : Nat)))
                                                                                        (n2w 11),
                                                                                      word_or (n2w (MOD_2EXP 4 r2))
                                                                                        (n2w 80),
                                                                                      n2w 236] ∧
                                                                                  arm7_enc
                                                                                        (Inst
                                                                                          (FP (FPMovFromReg d r1 r2))) =
                                                                                      [word_or
                                                                                          (n2w (BITS 4 4 d * (32 : Nat)))
                                                                                          (word_or (n2w (MOD_2EXP 4 d))
                                                                                            (n2w 16)),
                                                                                        word_or
                                                                                          (n2w
                                                                                            (MOD_2EXP 4 r1 * (16 : Nat)))
                                                                                          (n2w 11),
                                                                                        word_or (n2w (MOD_2EXP 4 r2))
                                                                                          (n2w 64),
                                                                                        n2w 236] ∧
                                                                                    arm7_enc (Inst (FP (FPToInt d1 d2))) =
                                                                                        [word_or
                                                                                            (n2w
                                                                                              (BITS 4 4 d2 * (32 : Nat)))
                                                                                            (word_or (n2w (MOD_2EXP 4 d2))
                                                                                              (n2w 64)),
                                                                                          word_or
                                                                                            (n2w
                                                                                              (BITS 4 1 d1 * (16 : Nat)))
                                                                                            (n2w 11),
                                                                                          word_or
                                                                                            (n2w
                                                                                              (BITS 0 0 d1 * (64 : Nat)))
                                                                                            (n2w 189),
                                                                                          n2w 238] ∧
                                                                                      arm7_enc
                                                                                          (Inst (FP (FPFromInt d1 d2))) =
                                                                                        [word_or
                                                                                            (n2w
                                                                                              (BITS 0 0 d2 * (32 : Nat)))
                                                                                            (word_or (n2w (BITS 4 1 d2))
                                                                                              (n2w 192)),
                                                                                          word_or
                                                                                            (n2w
                                                                                              (MOD_2EXP 4 d1 *
                                                                                                (16 : Nat)))
                                                                                            (n2w 11),
                                                                                          word_or
                                                                                            (n2w
                                                                                              (BITS 4 4 d1 * (64 : Nat)))
                                                                                            (n2w 184),
                                                                                          n2w 238] := by replayed_by_kernel

end arm7_eval_encode
