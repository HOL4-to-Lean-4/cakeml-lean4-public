import CakeML.Prelude.M22Library
import CakeML.L3MachineCode.X64.Model.X64
import CakeML.Compiler.Encoders.X64.X64Target
import CakeML.Compiler.Encoders.Asm.Asm
import CakeML.Compiler.Encoders.Asm.AsmSem
import CakeML.Semantics.Ast
import CakeML.Replay.EncoderProofs2
import CakeML.Replay.LoadProofs
import CakeML.Replay.ReplayedByKernel

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace x64_eval_encode
set_option autoImplicit false
open HOL
open asm (AddCarry AddOverflow Addr Arith Binop Call Const FP FPAbs FPAdd FPDiv FPEqual FPFma FPFromInt FPLess FPLessEqual FPMov FPMovFromReg FPMovToReg FPMul FPNeg FPSqrt FPSub FPToInt IDiv IMul Imm Inst Jump JumpCmp JumpReg Load Load16 Load32 Load8 Loc LongDiv LongMul Mem Reg Shift Skip Store Store16 Store32 Store8 SubOverflow Xor addr arith asm binop cmp fp inst memop reg_imm)
open asmSem (is_test)
open ast (shift)
open x64 (Zbinop_name Zbinop_name2num Zcond Zcond2num Zdest_src Zreg Zreg2num Zrm Zsize Zsize_width e_imm32 e_imm8 e_imm_8_32 e_rax_imm e_rm_imm e_rm_imm8 instruction is_rax rex_prefix)
open x64_target (total_num2Zreg x64_bop x64_cmp x64_dec_fail x64_enc x64_encode x64_sh)

/- HOL4: (case a ++ b::c of [] => x64_dec_fail | v2::v3 => v2::v3) = a ++ b::c -/
theorem not_fail (a : List (word (Fin 8))) (b : word (Fin 8)) (c : List (word (Fin 8))) :
    (match APPEND a (b :: c) with
      | [] => x64_dec_fail
      | v2 :: v3 => v2 :: v3) =
      APPEND a (b :: c) := by replayed_by_kernel

/- HOL4: ∀n. n MOD 8 < 16 -/
theorem lem (n : Nat) : n % 8 < 16 := by replayed

/- HOL4: ∀n. (3 >< 3) (n2w (n MOD 8)) = 0w -/
theorem xmm_reg2 (n : Nat) : (word_extract 3 3 (n2w (n % (8 : Nat)) : word (Fin 4)) : word (Fin 1)) = n2w 0 := by replayed

/- HOL4: x64_enc (Inst Skip) = [144w] ∧ x64_enc (Inst (Arith (Div v3 v4 v5))) = x64_dec_fail ∧
  x64_enc (Inst (Const r i)) =
  (case
     FLAT
       (MAP x64_encode
          (if i2w i = 0w then [Zbinop (Zxor,Z32,Zrm_r (Zr (total_num2Zreg r),total_num2Zreg r))]
           else [Zmov (Z_ALWAYS,if (63 >< 31) (i2w i) = 0w then Z32 else Z64,Zrm_i (Zr (total_num2Zreg r),i2w i))]))
   of
     [] => x64_dec_fail
   | v2::v3 => v2::v3) ∧
  x64_enc (Inst (Arith (Binop bop r1 r2 (Reg r3)))) =
  (if bop = Or ∧ r2 = r3 then
     [4w @@
      (0w @@ (3 >< 3) (n2w (Zreg2num (total_num2Zreg r3))) @@ 0w @@ (3 >< 3) (n2w (Zreg2num (total_num2Zreg r1))) ‖ 8w);
      137w; 3w @@ (2 >< 0) (n2w (Zreg2num (total_num2Zreg r3))) @@ (2 >< 0) (n2w (Zreg2num (total_num2Zreg r1)))]
   else
     (case
        (let
           opc = n2w (Zbinop_name2num (x64_bop bop))
         in
           if word_bit 3 opc then
             if total_num2Zreg r3 = RCX then
               [4w @@ (0w @@ (3 >< 3) (7w && opc) @@ 0w @@ (3 >< 3) (n2w (Zreg2num (total_num2Zreg r1))) ‖ 8w); 211w;
                3w @@ (2 >< 0) (7w && opc) @@ (2 >< 0) (n2w (Zreg2num (total_num2Zreg r1)))]
             else []
           else
             [4w @@
              (0w @@ (3 >< 3) (n2w (Zreg2num (total_num2Zreg r3))) @@ 0w @@
               (3 >< 3) (n2w (Zreg2num (total_num2Zreg r1))) ‖ 8w); 0w @@ (2 >< 0) opc @@ 0w ‖ 1w;
              3w @@ (2 >< 0) (n2w (Zreg2num (total_num2Zreg r3))) @@ (2 >< 0) (n2w (Zreg2num (total_num2Zreg r1)))])
      of
        [] => x64_dec_fail
      | v2::v3 => v2::v3)) ∧
  x64_enc (Inst (Arith (Binop bop r v0 (Imm i)))) =
  (case
     if bop = Xor ∧ i = -1 then
       [4w @@ (0w @@ 0w @@ 0w @@ (3 >< 3) (n2w (Zreg2num (total_num2Zreg r))) ‖ 8w); 247w;
        3w @@ 2w @@ (2 >< 0) (n2w (Zreg2num (total_num2Zreg r)))]
     else
       (let
          opc = n2w (Zbinop_name2num (x64_bop bop))
        in
          if word_bit 3 opc then
            if i2w i = 1w then
              [4w @@ (0w @@ (3 >< 3) (7w && opc) @@ 0w @@ (3 >< 3) (n2w (Zreg2num (total_num2Zreg r))) ‖ 8w); 209w;
               3w @@ (2 >< 0) (7w && opc) @@ (2 >< 0) (n2w (Zreg2num (total_num2Zreg r)))]
            else e_rm_imm8 (Z64,Zr (total_num2Zreg r),i2w i,7w && opc,192w)
          else if e_imm8 (i2w i) ≠ [] then e_rm_imm8 (Z64,Zr (total_num2Zreg r),i2w i,opc,131w)
          else if is_rax (Zr (total_num2Zreg r)) then e_rax_imm (Z64,i2w i,0w @@ (2 >< 0) opc @@ 4w)
          else e_rm_imm (Z64,Zr (total_num2Zreg r),i2w i,opc,128w))
   of
     [] => x64_dec_fail
   | v2::v3 => v2::v3) ∧
  x64_enc (Inst (Arith (Shift sh r v1 (Imm i)))) =
  (case
     (let
        opc = n2w (Zbinop_name2num (x64_sh sh))
      in
        if word_bit 3 opc then
          if i2w i = 1w then
            [4w @@ (0w @@ (3 >< 3) (7w && opc) @@ 0w @@ (3 >< 3) (n2w (Zreg2num (total_num2Zreg r))) ‖ 8w); 209w;
             3w @@ (2 >< 0) (7w && opc) @@ (2 >< 0) (n2w (Zreg2num (total_num2Zreg r)))]
          else e_rm_imm8 (Z64,Zr (total_num2Zreg r),i2w i,7w && opc,192w)
        else if e_imm8 (i2w i) ≠ [] then e_rm_imm8 (Z64,Zr (total_num2Zreg r),i2w i,opc,131w)
        else if is_rax (Zr (total_num2Zreg r)) then
          case case e_imm32 (i2w i) of [] => NONE | v3::v4 => SOME ([72w],1w,v3::v4) of
            NONE => []
          | SOME (prefixes,v,l) => prefixes ++ [v ‖ 0w @@ (2 >< 0) opc @@ 4w] ++ l
        else e_rm_imm (Z64,Zr (total_num2Zreg r),i2w i,opc,128w))
   of
     [] => x64_dec_fail
   | v2::v3 => v2::v3) ∧
  x64_enc (Inst (Arith (Shift sh r1 v2 (Reg r2)))) =
  (case
     (let
        opc = n2w (Zbinop_name2num (x64_sh sh))
      in
        if word_bit 3 opc then
          if total_num2Zreg r2 = RCX then
            [4w @@ (0w @@ (3 >< 3) (7w && opc) @@ 0w @@ (3 >< 3) (n2w (Zreg2num (total_num2Zreg r1))) ‖ 8w); 211w;
             3w @@ (2 >< 0) (7w && opc) @@ (2 >< 0) (n2w (Zreg2num (total_num2Zreg r1)))]
          else []
        else
          [4w @@
           (0w @@ (3 >< 3) (n2w (Zreg2num (total_num2Zreg r2))) @@ 0w @@ (3 >< 3) (n2w (Zreg2num (total_num2Zreg r1))) ‖
            8w); 0w @@ (2 >< 0) opc @@ 0w ‖ 1w;
           3w @@ (2 >< 0) (n2w (Zreg2num (total_num2Zreg r2))) @@ (2 >< 0) (n2w (Zreg2num (total_num2Zreg r1)))])
   of
     [] => x64_dec_fail
   | v2::v3 => v2::v3) ∧
  x64_enc (Inst (Arith (LongDiv v9 v10 v11 v12 r))) =
  [4w @@ (0w @@ 0w @@ 0w @@ (3 >< 3) (n2w (Zreg2num (total_num2Zreg r))) ‖ 8w); 247w;
   3w @@ 6w @@ (2 >< 0) (n2w (Zreg2num (total_num2Zreg r)))] ∧
  x64_enc (Inst (Arith (LongMul v6 v7 v8 r))) =
  [4w @@ (0w @@ 0w @@ 0w @@ (3 >< 3) (n2w (Zreg2num (total_num2Zreg r))) ‖ 8w); 247w;
   3w @@ 4w @@ (2 >< 0) (n2w (Zreg2num (total_num2Zreg r)))] ∧
  x64_enc (Inst (Arith (IMul rd v13 rb ro))) =
  4w @@
  (0w @@ (3 >< 3) (n2w (Zreg2num (total_num2Zreg rd))) @@ 0w @@ (3 >< 3) (n2w (Zreg2num (total_num2Zreg rb))) ‖ 8w)::
    15w::175w::3w @@ (2 >< 0) (n2w (Zreg2num (total_num2Zreg rd))) @@ (2 >< 0) (n2w (Zreg2num (total_num2Zreg rb)))::
    ((if 4 ≤ ro ∧ rex_prefix (0w @@ 0w @@ 0w @@ (3 >< 3) (n2w (Zreg2num (total_num2Zreg ro)))) = [] then [64w]
      else rex_prefix (0w @@ 0w @@ 0w @@ (3 >< 3) (n2w (Zreg2num (total_num2Zreg ro))))) ++ [15w] ++ [144w] ++
     [3w @@ 0w @@ (2 >< 0) (n2w (Zreg2num (total_num2Zreg ro)))] ++
     if Zsize_width (Z8 T) < Zsize_width (if ro < 4 then Z32 else Z64) then
       (λ(prefixes,v).
          prefixes ++ [15w] ++ [182w] ++
          [3w @@ (2 >< 0) (n2w (Zreg2num (total_num2Zreg ro))) @@ (2 >< 0) (n2w (Zreg2num (total_num2Zreg ro)))])
         (case if ro < 4 then Z32 else Z64 of
            Z16 =>
              (102w::
                 rex_prefix
                   (7w &&
                    0w @@ (3 >< 3) (n2w (Zreg2num (total_num2Zreg ro))) @@ 0w @@
                    (3 >< 3) (n2w (Zreg2num (total_num2Zreg ro)))),1w)
          | Z32 =>
            (rex_prefix
               (7w &&
                0w @@ (3 >< 3) (n2w (Zreg2num (total_num2Zreg ro))) @@ 0w @@
                (3 >< 3) (n2w (Zreg2num (total_num2Zreg ro)))),1w)
          | Z64 =>
            ([4w @@
              (0w @@ (3 >< 3) (n2w (Zreg2num (total_num2Zreg ro))) @@ 0w @@
               (3 >< 3) (n2w (Zreg2num (total_num2Zreg ro))) ‖ 8w)],1w)
          | Z8 have_rex =>
            (if
               have_rex ∧
               rex_prefix
                 (0w @@ (3 >< 3) (n2w (Zreg2num (total_num2Zreg ro))) @@ 0w @@
                  (3 >< 3) (n2w (Zreg2num (total_num2Zreg ro)))) = []
             then
               [64w]
             else
               rex_prefix
                 (0w @@ (3 >< 3) (n2w (Zreg2num (total_num2Zreg ro))) @@ 0w @@
                  (3 >< 3) (n2w (Zreg2num (total_num2Zreg ro)))),0w))
     else []) ∧
  x64_enc (Inst (Arith (IDiv v14 v15 v16 rb))) =
  [4w @@ (0w @@ (3 >< 3) (n2w (Zreg2num (total_num2Zreg 0))) @@ 0w @@ (3 >< 3) (n2w (Zreg2num (total_num2Zreg 2))) ‖ 8w);
   137w; 3w @@ (2 >< 0) (n2w (Zreg2num (total_num2Zreg 0))) @@ (2 >< 0) (n2w (Zreg2num (total_num2Zreg 2)));
   4w @@ (0w @@ 0w @@ 0w @@ (3 >< 3) (n2w (Zreg2num (total_num2Zreg 2))) ‖ 8w); 193w;
   3w @@ 7w @@ (2 >< 0) (n2w (Zreg2num (total_num2Zreg 2))); 63w;
   4w @@ (0w @@ 0w @@ 0w @@ (3 >< 3) (n2w (Zreg2num (total_num2Zreg rb))) ‖ 8w); 247w;
   3w @@ 7w @@ (2 >< 0) (n2w (Zreg2num (total_num2Zreg rb)))] ∧
  x64_enc (Inst (Arith (AddCarry r1 r2 r3 r4))) =
  4w @@ (0w @@ 0w @@ 0w @@ (3 >< 3) (n2w (Zreg2num (total_num2Zreg r4))) ‖ 8w)::131w::
    3w @@ 7w @@ (2 >< 0) (n2w (Zreg2num (total_num2Zreg r4)))::1w::245w::
    4w @@
    (0w @@ (3 >< 3) (n2w (Zreg2num (total_num2Zreg r3))) @@ 0w @@ (3 >< 3) (n2w (Zreg2num (total_num2Zreg r1))) ‖ 8w)::
    17w::3w @@ (2 >< 0) (n2w (Zreg2num (total_num2Zreg r3))) @@ (2 >< 0) (n2w (Zreg2num (total_num2Zreg r1)))::
    (rex_prefix (7w && if word_bit 3 (n2w (Zreg2num (total_num2Zreg r4))) then 1w else 0w) ++
     [11w @@ 1w @@ (2 >< 0) (n2w (Zreg2num (total_num2Zreg r4)))] ++ [0w; 0w; 0w; 0w] ++
     (if rex_prefix (0w @@ 0w @@ 0w @@ (3 >< 3) (n2w (Zreg2num (total_num2Zreg r4)))) = [] then [64w]
      else rex_prefix (0w @@ 0w @@ 0w @@ (3 >< 3) (n2w (Zreg2num (total_num2Zreg r4))))) ++ [15w] ++ [146w] ++
     [3w @@ 0w @@ (2 >< 0) (n2w (Zreg2num (total_num2Zreg r4)))]) ∧
  x64_enc (Inst (Arith (AddOverflow r1 v17 r2 r3))) =
  4w @@
  (0w @@ (3 >< 3) (n2w (Zreg2num (total_num2Zreg r2))) @@ 0w @@ (3 >< 3) (n2w (Zreg2num (total_num2Zreg r1))) ‖ 8w)::
    1w::3w @@ (2 >< 0) (n2w (Zreg2num (total_num2Zreg r2))) @@ (2 >< 0) (n2w (Zreg2num (total_num2Zreg r1)))::
    (rex_prefix (7w && if word_bit 3 (n2w (Zreg2num (total_num2Zreg r3))) then 1w else 0w) ++
     [11w @@ 1w @@ (2 >< 0) (n2w (Zreg2num (total_num2Zreg r3)))] ++ [0w; 0w; 0w; 0w] ++
     (if rex_prefix (0w @@ 0w @@ 0w @@ (3 >< 3) (n2w (Zreg2num (total_num2Zreg r3)))) = [] then [64w]
      else rex_prefix (0w @@ 0w @@ 0w @@ (3 >< 3) (n2w (Zreg2num (total_num2Zreg r3))))) ++ [15w] ++ [144w] ++
     [3w @@ 0w @@ (2 >< 0) (n2w (Zreg2num (total_num2Zreg r3)))]) ∧
  x64_enc (Inst (Arith (SubOverflow r1 v18 r2 r3))) =
  4w @@
  (0w @@ (3 >< 3) (n2w (Zreg2num (total_num2Zreg r2))) @@ 0w @@ (3 >< 3) (n2w (Zreg2num (total_num2Zreg r1))) ‖ 8w)::
    41w::3w @@ (2 >< 0) (n2w (Zreg2num (total_num2Zreg r2))) @@ (2 >< 0) (n2w (Zreg2num (total_num2Zreg r1)))::
    (rex_prefix (7w && if word_bit 3 (n2w (Zreg2num (total_num2Zreg r3))) then 1w else 0w) ++
     [11w @@ 1w @@ (2 >< 0) (n2w (Zreg2num (total_num2Zreg r3)))] ++ [0w; 0w; 0w; 0w] ++
     (if rex_prefix (0w @@ 0w @@ 0w @@ (3 >< 3) (n2w (Zreg2num (total_num2Zreg r3)))) = [] then [64w]
      else rex_prefix (0w @@ 0w @@ 0w @@ (3 >< 3) (n2w (Zreg2num (total_num2Zreg r3))))) ++ [15w] ++ [144w] ++
     [3w @@ 0w @@ (2 >< 0) (n2w (Zreg2num (total_num2Zreg r3)))]) ∧
  x64_enc (Inst (Mem Load r1 (Addr r2 a))) =
  (case
     case
       (let
          base = n2w (Zreg2num (total_num2Zreg r2));
          base20 = (2 >< 0) base;
          (s,l) = if i2w a = 0w ∧ base20 ≠ 5w then (0,[]) else e_imm_8_32 (i2w a)
        in
          if s = 0 ∨ s = 1 ∨ s = 4 then
            SOME
              (0w @@ (3 >< 3) (n2w (Zreg2num (total_num2Zreg r1))) @@ 0w @@ (3 >< 3) base,
               (if s = 0 then 0w else if s = 1 then 1w else 2w) @@ (2 >< 0) (n2w (Zreg2num (total_num2Zreg r1))) @@
               base20::((if base20 = 4w then [36w] else []) ++ l))
          else NONE)
     of
       NONE => []
     | SOME (rex,strm) => (let (prefixes,v) = ([4w @@ (rex ‖ 8w)],1w) in prefixes ++ [v ‖ 138w] ++ strm)
   of
     [] => x64_dec_fail
   | v2::v3 => v2::v3) ∧
  x64_enc (Inst (Mem Load32 r1 (Addr r2 a))) =
  (case
     case
       (let
          base = n2w (Zreg2num (total_num2Zreg r2));
          base20 = (2 >< 0) base;
          (s,l) = if i2w a = 0w ∧ base20 ≠ 5w then (0,[]) else e_imm_8_32 (i2w a)
        in
          if s = 0 ∨ s = 1 ∨ s = 4 then
            SOME
              (0w @@ (3 >< 3) (n2w (Zreg2num (total_num2Zreg r1))) @@ 0w @@ (3 >< 3) base,
               (if s = 0 then 0w else if s = 1 then 1w else 2w) @@ (2 >< 0) (n2w (Zreg2num (total_num2Zreg r1))) @@
               base20::((if base20 = 4w then [36w] else []) ++ l))
          else NONE)
     of
       NONE => []
     | SOME (rex,strm) => rex_prefix (7w && rex) ++ [139w] ++ strm
   of
     [] => x64_dec_fail
   | v2::v3 => v2::v3) ∧
  x64_enc (Inst (Mem Load16 r1 (Addr r2 a))) =
  (case
     if Zsize_width Z16 < Zsize_width Z64 then
       case
         (let
            base = n2w (Zreg2num (total_num2Zreg r2));
            base20 = (2 >< 0) base;
            (s,l) = if i2w a = 0w ∧ base20 ≠ 5w then (0,[]) else e_imm_8_32 (i2w a)
          in
            if s = 0 ∨ s = 1 ∨ s = 4 then
              SOME
                (0w @@ (3 >< 3) (n2w (Zreg2num (total_num2Zreg r1))) @@ 0w @@ (3 >< 3) base,
                 (if s = 0 then 0w else if s = 1 then 1w else 2w) @@ (2 >< 0) (n2w (Zreg2num (total_num2Zreg r1))) @@
                 base20::((if base20 = 4w then [36w] else []) ++ l))
            else NONE)
       of
         NONE => []
       | SOME (rex,strm) => (let (prefixes,v) = ([4w @@ (rex ‖ 8w)],1w) in prefixes ++ [15w] ++ [183w] ++ strm)
     else []
   of
     [] => x64_dec_fail
   | v2::v3 => v2::v3) ∧
  x64_enc (Inst (Mem Load8 r1 (Addr r2 a))) =
  (case
     if Zsize_width (Z8 T) < Zsize_width Z64 then
       case
         (let
            base = n2w (Zreg2num (total_num2Zreg r2));
            base20 = (2 >< 0) base;
            (s,l) = if i2w a = 0w ∧ base20 ≠ 5w then (0,[]) else e_imm_8_32 (i2w a)
          in
            if s = 0 ∨ s = 1 ∨ s = 4 then
              SOME
                (0w @@ (3 >< 3) (n2w (Zreg2num (total_num2Zreg r1))) @@ 0w @@ (3 >< 3) base,
                 (if s = 0 then 0w else if s = 1 then 1w else 2w) @@ (2 >< 0) (n2w (Zreg2num (total_num2Zreg r1))) @@
                 base20::((if base20 = 4w then [36w] else []) ++ l))
            else NONE)
       of
         NONE => []
       | SOME (rex,strm) => (let (prefixes,v) = ([4w @@ (rex ‖ 8w)],1w) in prefixes ++ [15w] ++ [182w] ++ strm)
     else []
   of
     [] => x64_dec_fail
   | v2::v3 => v2::v3) ∧
  x64_enc (Inst (Mem Store r1 (Addr r2 a))) =
  (case
     case
       (let
          base = n2w (Zreg2num (total_num2Zreg r2));
          base20 = (2 >< 0) base;
          (s,l) = if i2w a = 0w ∧ base20 ≠ 5w then (0,[]) else e_imm_8_32 (i2w a)
        in
          if s = 0 ∨ s = 1 ∨ s = 4 then
            SOME
              (0w @@ (3 >< 3) (n2w (Zreg2num (total_num2Zreg r1))) @@ 0w @@ (3 >< 3) base,
               (if s = 0 then 0w else if s = 1 then 1w else 2w) @@ (2 >< 0) (n2w (Zreg2num (total_num2Zreg r1))) @@
               base20::((if base20 = 4w then [36w] else []) ++ l))
          else NONE)
     of
       NONE => []
     | SOME (rex,strm) => (let (prefixes,v) = ([4w @@ (rex ‖ 8w)],1w) in prefixes ++ [v ‖ 136w] ++ strm)
   of
     [] => x64_dec_fail
   | v2::v3 => v2::v3) ∧
  x64_enc (Inst (Mem Store32 r1 (Addr r2 a))) =
  (case
     case
       (let
          base = n2w (Zreg2num (total_num2Zreg r2));
          base20 = (2 >< 0) base;
          (s,l) = if i2w a = 0w ∧ base20 ≠ 5w then (0,[]) else e_imm_8_32 (i2w a)
        in
          if s = 0 ∨ s = 1 ∨ s = 4 then
            SOME
              (0w @@ (3 >< 3) (n2w (Zreg2num (total_num2Zreg r1))) @@ 0w @@ (3 >< 3) base,
               (if s = 0 then 0w else if s = 1 then 1w else 2w) @@ (2 >< 0) (n2w (Zreg2num (total_num2Zreg r1))) @@
               base20::((if base20 = 4w then [36w] else []) ++ l))
          else NONE)
     of
       NONE => []
     | SOME (rex,strm) => rex_prefix (7w && rex) ++ [137w] ++ strm
   of
     [] => x64_dec_fail
   | v2::v3 => v2::v3) ∧
  x64_enc (Inst (Mem Store16 r1 (Addr r2 a))) =
  (case
     case
       (let
          base = n2w (Zreg2num (total_num2Zreg r2));
          base20 = (2 >< 0) base;
          (s,l) = if i2w a = 0w ∧ base20 ≠ 5w then (0,[]) else e_imm_8_32 (i2w a)
        in
          if s = 0 ∨ s = 1 ∨ s = 4 then
            SOME
              (0w @@ (3 >< 3) (n2w (Zreg2num (total_num2Zreg r1))) @@ 0w @@ (3 >< 3) base,
               (if s = 0 then 0w else if s = 1 then 1w else 2w) @@ (2 >< 0) (n2w (Zreg2num (total_num2Zreg r1))) @@
               base20::((if base20 = 4w then [36w] else []) ++ l))
          else NONE)
     of
       NONE => []
     | SOME (rex,strm) => (let (prefixes,v) = (102w::rex_prefix (7w && rex),1w) in prefixes ++ [v ‖ 136w] ++ strm)
   of
     [] => x64_dec_fail
   | v2::v3 => v2::v3) ∧
  x64_enc (Inst (Mem Store8 r1 (Addr r2 a))) =
  (case
     case
       (let
          base = n2w (Zreg2num (total_num2Zreg r2));
          base20 = (2 >< 0) base;
          (s,l) = if i2w a = 0w ∧ base20 ≠ 5w then (0,[]) else e_imm_8_32 (i2w a)
        in
          if s = 0 ∨ s = 1 ∨ s = 4 then
            SOME
              (0w @@ (3 >< 3) (n2w (Zreg2num (total_num2Zreg r1))) @@ 0w @@ (3 >< 3) base,
               (if s = 0 then 0w else if s = 1 then 1w else 2w) @@ (2 >< 0) (n2w (Zreg2num (total_num2Zreg r1))) @@
               base20::((if base20 = 4w then [36w] else []) ++ l))
          else NONE)
     of
       NONE => []
     | SOME (rex,strm) =>
       (let
          (prefixes,v) = (let p = rex_prefix rex in (if 3 < r1 ∧ p = [] then [64w] else p,0w))
        in
          prefixes ++ [v ‖ 136w] ++ strm)
   of
     [] => x64_dec_fail
   | v2::v3 => v2::v3) ∧ x64_enc (Jump a) = 233w::e_imm32 (i2w a + 0xFFFFFFFFFFFFFFFBw) ∧
  x64_enc (JumpCmp cmp r1 (Reg r2) a) =
  (if is_test cmp then
     case
       rex_prefix
         (0w @@ (3 >< 3) (n2w (Zreg2num (total_num2Zreg r2))) @@ 0w @@ (3 >< 3) (n2w (Zreg2num (total_num2Zreg r1))) ‖
          8w) ++ [133w] ++
       [3w @@ (2 >< 0) (n2w (Zreg2num (total_num2Zreg r2))) @@ (2 >< 0) (n2w (Zreg2num (total_num2Zreg r1)))] ++
       if x64_cmp cmp = Z_P then
         (λ(s,l). if s = 1 then 122w::l else if s = 4 then 15w::138w::l else [])
           (e_imm_8_32 (i2w a + 0xFFFFFFFFFFFFFFF7w))
       else 15w::(n2w (Zcond2num (x64_cmp cmp)) ‖ 128w)::e_imm32 (i2w a + 0xFFFFFFFFFFFFFFF7w)
     of
       [] => x64_dec_fail
     | v2::v3 => v2::v3
   else
     (case
        rex_prefix
          (0w @@ (3 >< 3) (n2w (Zreg2num (total_num2Zreg r2))) @@ 0w @@ (3 >< 3) (n2w (Zreg2num (total_num2Zreg r1))) ‖
           8w) ++ [57w] ++
        [3w @@ (2 >< 0) (n2w (Zreg2num (total_num2Zreg r2))) @@ (2 >< 0) (n2w (Zreg2num (total_num2Zreg r1)))] ++
        if x64_cmp cmp = Z_P then
          (λ(s,l). if s = 1 then 122w::l else if s = 4 then 15w::138w::l else [])
            (e_imm_8_32 (i2w a + 0xFFFFFFFFFFFFFFF7w))
        else 15w::(n2w (Zcond2num (x64_cmp cmp)) ‖ 128w)::e_imm32 (i2w a + 0xFFFFFFFFFFFFFFF7w)
      of
        [] => x64_dec_fail
      | v2::v3 => v2::v3)) ∧
  x64_enc (JumpCmp cmp r (Imm i) a) =
  (if is_test cmp then
     case
       (if is_rax (Zr (total_num2Zreg r)) then e_rax_imm (Z64,i2w i,168w)
        else e_rm_imm (Z64,Zr (total_num2Zreg r),i2w i,0w,246w)) ++
       if x64_cmp cmp = Z_P then
         (λ(s,l). if s = 1 then 122w::l else if s = 4 then 15w::138w::l else [])
           (e_imm_8_32 (i2w a + -1w * if r = 0 then 12w else 13w))
       else 15w::(n2w (Zcond2num (x64_cmp cmp)) ‖ 128w)::e_imm32 (i2w a + -1w * if r = 0 then 12w else 13w)
     of
       [] => x64_dec_fail
     | v2::v3 => v2::v3
   else
     (case
        (if e_imm8 (i2w i) ≠ [] then e_rm_imm8 (Z64,Zr (total_num2Zreg r),i2w i,7w,131w)
         else if is_rax (Zr (total_num2Zreg r)) then e_rax_imm (Z64,i2w i,60w)
         else e_rm_imm (Z64,Zr (total_num2Zreg r),i2w i,7w,128w)) ++
        if x64_cmp cmp = Z_P then
          (λ(s,l). if s = 1 then 122w::l else if s = 4 then 15w::138w::l else [])
            (e_imm_8_32
               (i2w a + -1w * if 0xFFFFFFFFFFFFFF80w ≤ i2w i ∧ i2w i ≤ 127w then 10w else if r = 0 then 12w else 13w))
        else
          15w::(n2w (Zcond2num (x64_cmp cmp)) ‖ 128w)::
            e_imm32
              (i2w a + -1w * if 0xFFFFFFFFFFFFFF80w ≤ i2w i ∧ i2w i ≤ 127w then 10w else if r = 0 then 12w else 13w)
      of
        [] => x64_dec_fail
      | v2::v3 => v2::v3)) ∧ x64_enc (Call v26) = x64_dec_fail ∧
  x64_enc (JumpReg r) =
  rex_prefix (0w @@ 0w @@ 0w @@ (3 >< 3) (n2w (Zreg2num (total_num2Zreg r)))) ++
  [255w; 3w @@ 4w @@ (2 >< 0) (n2w (Zreg2num (total_num2Zreg r)))] ∧
  x64_enc (Loc r i) =
  4w @@ (0w @@ (3 >< 3) (n2w (Zreg2num (total_num2Zreg r))) @@ 0w ‖ 8w)::141w::
    0w @@ (2 >< 0) (n2w (Zreg2num (total_num2Zreg r))) @@ 5w::e_imm32 (i2w i + 0xFFFFFFFFFFFFFFF9w) ∧
  x64_enc (Inst (FP (FPLess n d1 d2))) =
  102w::15w::47w::3w @@ (2 >< 0) (w2w (n2w d1)) @@ (2 >< 0) (n2w (d2 MOD 8))::
    (rex_prefix (7w && if word_bit 3 (n2w (Zreg2num (total_num2Zreg n))) then 1w else 0w) ++
     [11w @@ 1w @@ (2 >< 0) (n2w (Zreg2num (total_num2Zreg n)))] ++ [0w; 0w; 0w; 0w] ++
     122w::4w::
       ((if rex_prefix (0w @@ 0w @@ 0w @@ (3 >< 3) (n2w (Zreg2num (total_num2Zreg n)))) = [] then [64w]
         else rex_prefix (0w @@ 0w @@ 0w @@ (3 >< 3) (n2w (Zreg2num (total_num2Zreg n))))) ++ [15w] ++ [146w] ++
        [3w @@ 0w @@ (2 >< 0) (n2w (Zreg2num (total_num2Zreg n)))])) ∧
  x64_enc (Inst (FP (FPLessEqual n d1 d2))) =
  102w::15w::47w::3w @@ (2 >< 0) (w2w (n2w d1)) @@ (2 >< 0) (n2w (d2 MOD 8))::
    (rex_prefix (7w && if word_bit 3 (n2w (Zreg2num (total_num2Zreg n))) then 1w else 0w) ++
     [11w @@ 1w @@ (2 >< 0) (n2w (Zreg2num (total_num2Zreg n)))] ++ [0w; 0w; 0w; 0w] ++
     122w::4w::
       ((if rex_prefix (0w @@ 0w @@ 0w @@ (3 >< 3) (n2w (Zreg2num (total_num2Zreg n)))) = [] then [64w]
         else rex_prefix (0w @@ 0w @@ 0w @@ (3 >< 3) (n2w (Zreg2num (total_num2Zreg n))))) ++ [15w] ++ [150w] ++
        [3w @@ 0w @@ (2 >< 0) (n2w (Zreg2num (total_num2Zreg n)))])) ∧
  x64_enc (Inst (FP (FPEqual n d1 d2))) =
  102w::15w::47w::3w @@ (2 >< 0) (w2w (n2w d1)) @@ (2 >< 0) (n2w (d2 MOD 8))::
    (rex_prefix (7w && if word_bit 3 (n2w (Zreg2num (total_num2Zreg n))) then 1w else 0w) ++
     [11w @@ 1w @@ (2 >< 0) (n2w (Zreg2num (total_num2Zreg n)))] ++ [0w; 0w; 0w; 0w] ++
     122w::4w::
       ((if rex_prefix (0w @@ 0w @@ 0w @@ (3 >< 3) (n2w (Zreg2num (total_num2Zreg n)))) = [] then [64w]
         else rex_prefix (0w @@ 0w @@ 0w @@ (3 >< 3) (n2w (Zreg2num (total_num2Zreg n))))) ++ [15w] ++ [148w] ++
        [3w @@ 0w @@ (2 >< 0) (n2w (Zreg2num (total_num2Zreg n)))])) ∧
  x64_enc (Inst (FP (FPMov d1 d2))) = [242w; 15w; 16w; 3w @@ (2 >< 0) (w2w (n2w d1)) @@ (2 >< 0) (n2w (d2 MOD 8))] ∧
  x64_enc (Inst (FP (FPAbs d1 d2))) =
  [102w; 15w; 56w; 41w; 3w @@ (2 >< 0) (w2w (n2w d1)) @@ (2 >< 0) (n2w (d1 MOD 8)); 102w; 15w; 115w;
   3w @@ 2w @@ (2 >< 0) (n2w (d1 MOD 8)); 1w; 102w; 15w; 84w;
   3w @@ (2 >< 0) (w2w (n2w d1)) @@ (2 >< 0) (n2w (d2 MOD 8))] ∧
  x64_enc (Inst (FP (FPNeg d1 d2))) =
  [102w; 15w; 56w; 41w; 3w @@ (2 >< 0) (w2w (n2w d1)) @@ (2 >< 0) (n2w (d1 MOD 8)); 102w; 15w; 115w;
   3w @@ 6w @@ (2 >< 0) (n2w (d1 MOD 8)); 63w; 102w; 15w; 87w;
   3w @@ (2 >< 0) (w2w (n2w d1)) @@ (2 >< 0) (n2w (d2 MOD 8))] ∧
  x64_enc (Inst (FP (FPSqrt d1 d2))) =
  [242w; 15w; 81w; 3w @@ (2 >< 0) (w2w (n2w d1)) @@ (2 >< 0) (n2w (d2 MOD 8)); 102w; 15w; 47w;
   3w @@ (2 >< 0) (w2w (n2w d1)) @@ (2 >< 0) (n2w (d1 MOD 8)); 15w; 139w; 5w; 0w; 0w; 0w; 102w; 15w; 56w; 41w;
   3w @@ (2 >< 0) (w2w (n2w d1)) @@ (2 >< 0) (n2w (d1 MOD 8))] ∧
  x64_enc (Inst (FP (FPAdd d1 v19 d2))) =
  [242w; 15w; 88w; 3w @@ (2 >< 0) (w2w (n2w d1)) @@ (2 >< 0) (n2w (d2 MOD 8)); 102w; 15w; 47w;
   3w @@ (2 >< 0) (w2w (n2w d1)) @@ (2 >< 0) (n2w (d1 MOD 8)); 15w; 139w; 5w; 0w; 0w; 0w; 102w; 15w; 56w; 41w;
   3w @@ (2 >< 0) (w2w (n2w d1)) @@ (2 >< 0) (n2w (d1 MOD 8))] ∧
  x64_enc (Inst (FP (FPSub d1 v20 d2))) =
  [242w; 15w; 92w; 3w @@ (2 >< 0) (w2w (n2w d1)) @@ (2 >< 0) (n2w (d2 MOD 8)); 102w; 15w; 47w;
   3w @@ (2 >< 0) (w2w (n2w d1)) @@ (2 >< 0) (n2w (d1 MOD 8)); 15w; 139w; 5w; 0w; 0w; 0w; 102w; 15w; 56w; 41w;
   3w @@ (2 >< 0) (w2w (n2w d1)) @@ (2 >< 0) (n2w (d1 MOD 8))] ∧
  x64_enc (Inst (FP (FPMul d1 v21 d2))) =
  [242w; 15w; 89w; 3w @@ (2 >< 0) (w2w (n2w d1)) @@ (2 >< 0) (n2w (d2 MOD 8)); 102w; 15w; 47w;
   3w @@ (2 >< 0) (w2w (n2w d1)) @@ (2 >< 0) (n2w (d1 MOD 8)); 15w; 139w; 5w; 0w; 0w; 0w; 102w; 15w; 56w; 41w;
   3w @@ (2 >< 0) (w2w (n2w d1)) @@ (2 >< 0) (n2w (d1 MOD 8))] ∧
  x64_enc (Inst (FP (FPDiv d1 v22 d2))) =
  [242w; 15w; 94w; 3w @@ (2 >< 0) (w2w (n2w d1)) @@ (2 >< 0) (n2w (d2 MOD 8)); 102w; 15w; 47w;
   3w @@ (2 >< 0) (w2w (n2w d1)) @@ (2 >< 0) (n2w (d1 MOD 8)); 15w; 139w; 5w; 0w; 0w; 0w; 102w; 15w; 56w; 41w;
   3w @@ (2 >< 0) (w2w (n2w d1)) @@ (2 >< 0) (n2w (d1 MOD 8))] ∧ x64_enc (Inst (FP (FPFma v23 v24 v25))) = [144w] ∧
  x64_enc (Inst (FP (FPMovToReg r1 r2 d))) =
  [102w; 4w @@ (0w @@ 0w @@ 0w @@ (3 >< 3) (n2w (Zreg2num (total_num2Zreg r1))) ‖ 8w); 15w; 126w;
   3w @@ (2 >< 0) (w2w (n2w d)) @@ (2 >< 0) (n2w (Zreg2num (total_num2Zreg r1)))] ∧
  x64_enc (Inst (FP (FPMovFromReg d r1 r2))) =
  [102w; 4w @@ (0w @@ 0w @@ 0w @@ (3 >< 3) (n2w (Zreg2num (total_num2Zreg r1))) ‖ 8w); 15w; 110w;
   3w @@ (2 >< 0) (w2w (n2w d)) @@ (2 >< 0) (n2w (Zreg2num (total_num2Zreg r1)))] ∧
  x64_enc (Inst (FP (FPToInt d1 d2))) =
  [242w; 15w; 230w; 3w @@ (2 >< 0) (w2w (n2w d1)) @@ (2 >< 0) (n2w (d2 MOD 8)); 102w; 15w; 115w;
   3w @@ 7w @@ (2 >< 0) (n2w (d1 MOD 8)); 12w; 102w; 15w; 115w; 3w @@ 3w @@ (2 >< 0) (n2w (d1 MOD 8)); 12w] ∧
  x64_enc (Inst (FP (FPFromInt d1 d2))) = [243w; 15w; 230w; 3w @@ (2 >< 0) (w2w (n2w d1)) @@ (2 >< 0) (n2w (d2 MOD 8))] -/
theorem x64_encode_rwts (v3 : Nat) (v4 : Nat) (v5 : Nat) (r : Nat) (i : Int) (bop : binop) (r1 : Nat) (r2 : Nat) (r3 : Nat) (v0 : Nat) (sh : shift) (v1 : Nat) (v2 : Nat) (v9 : Nat) (v10 : Nat) (v11 : Nat) (v12 : Nat) (v6 : Nat) (v7 : Nat) (v8 : Nat) (rd : Nat) (v13 : Nat) (rb : Nat) (ro : Nat) (v14 : Nat) (v15 : Nat) (v16 : Nat) (r4 : Nat) (v17 : Nat) (v18 : Nat) (a : Int) (cmp : asm.cmp) (v26 : Int) (n : Nat) (d1 : Nat) (d2 : Nat) (v19 : Nat) (v20 : Nat) (v21 : Nat) (v22 : Nat) (v23 : Nat) (v24 : Nat) (v25 : Nat) (d : Nat) :
    x64_enc (Inst Skip) = [n2w 144] ∧
      x64_enc (Inst (Arith (asm.Div v3 v4 v5))) = x64_dec_fail ∧
        (x64_enc (Inst (Const r i)) =
            match
              FLAT
                (MAP x64_encode
                  (if (i2w i : word (Fin 64)) = n2w 0 then
                    [instruction.Zbinop
                        (Zbinop_name.Zxor, Zsize.Z32, Zdest_src.Zrm_r (Zrm.Zr (total_num2Zreg r), total_num2Zreg r))]
                  else
                    [instruction.Zmov
                        (Zcond.Z_ALWAYS,
                          if (word_extract 63 31 (i2w i : word (Fin 64)) : word (Fin 33)) = n2w 0 then Zsize.Z32
                          else Zsize.Z64,
                          Zdest_src.Zrm_i (Zrm.Zr (total_num2Zreg r), i2w i))])) with
            | [] => x64_dec_fail
            | v2 :: v3 => v2 :: v3) ∧
          (x64_enc (Inst (Arith (Binop bop r1 r2 (Reg r3)))) =
              if bop = asm.Or ∧ r2 = r3 then
                [word_concat (n2w 4 : word (Fin 4))
                    (word_or
                        (word_concat (n2w 0 : word (Fin 1))
                          (word_concat
                              (word_extract 3 3 (n2w (Zreg2num (total_num2Zreg r3)) : word (Fin 4)) : word (Fin 1))
                              (word_concat (n2w 0 : word (Fin 1))
                                  (word_extract 3 3 (n2w (Zreg2num (total_num2Zreg r1)) : word (Fin 4)) : word (Fin 1)) :
                                word (Fin 2)) :
                            word (Fin 3)))
                        (n2w 8) :
                      word (Fin 4)),
                  n2w 137,
                  word_concat (n2w 3 : word (Fin 2))
                    (word_concat (word_extract 2 0 (n2w (Zreg2num (total_num2Zreg r3)) : word (Fin 4)) : word (Fin 3))
                        (word_extract 2 0 (n2w (Zreg2num (total_num2Zreg r1)) : word (Fin 4)) : word (Fin 3)) :
                      word (Fin 6))]
              else
                match
                  let opc := (n2w (Zbinop_name2num (x64_bop bop)) : word (Fin 4));
                  (if word_bit 3 opc then
                      if total_num2Zreg r3 = Zreg.RCX then
                        [word_concat (n2w 4 : word (Fin 4))
                            (word_or
                                (word_concat (n2w 0 : word (Fin 1))
                                  (word_concat (word_extract 3 3 (word_and (n2w 7) opc) : word (Fin 1))
                                      (word_concat (n2w 0 : word (Fin 1))
                                          (word_extract 3 3 (n2w (Zreg2num (total_num2Zreg r1)) : word (Fin 4)) :
                                            word (Fin 1)) :
                                        word (Fin 2)) :
                                    word (Fin 3)))
                                (n2w 8) :
                              word (Fin 4)),
                          n2w 211,
                          word_concat (n2w 3 : word (Fin 2))
                            (word_concat (word_extract 2 0 (word_and (n2w 7) opc) : word (Fin 3))
                                (word_extract 2 0 (n2w (Zreg2num (total_num2Zreg r1)) : word (Fin 4)) : word (Fin 3)) :
                              word (Fin 6))]
                      else []
                    else
                      [word_concat (n2w 4 : word (Fin 4))
                          (word_or
                              (word_concat (n2w 0 : word (Fin 1))
                                (word_concat
                                    (word_extract 3 3 (n2w (Zreg2num (total_num2Zreg r3)) : word (Fin 4)) : word (Fin 1))
                                    (word_concat (n2w 0 : word (Fin 1))
                                        (word_extract 3 3 (n2w (Zreg2num (total_num2Zreg r1)) : word (Fin 4)) :
                                          word (Fin 1)) :
                                      word (Fin 2)) :
                                  word (Fin 3)))
                              (n2w 8) :
                            word (Fin 4)),
                        word_or
                          (word_concat (n2w 0 : word (Fin 2))
                            (word_concat (word_extract 2 0 opc : word (Fin 3)) (n2w 0 : word (Fin 3)) : word (Fin 6)))
                          (n2w 1),
                        word_concat (n2w 3 : word (Fin 2))
                          (word_concat
                              (word_extract 2 0 (n2w (Zreg2num (total_num2Zreg r3)) : word (Fin 4)) : word (Fin 3))
                              (word_extract 2 0 (n2w (Zreg2num (total_num2Zreg r1)) : word (Fin 4)) : word (Fin 3)) :
                            word (Fin 6))] :
                    List (word (Fin 8))) with
                | [] => x64_dec_fail
                | v2 :: v3 => v2 :: v3) ∧
            (x64_enc (Inst (Arith (Binop bop r v0 (Imm i)))) =
                match
                  if bop = Xor ∧ i = -int_of_num 1 then
                    [word_concat (n2w 4 : word (Fin 4))
                        (word_or
                            (word_concat (n2w 0 : word (Fin 1))
                              (word_concat (n2w 0 : word (Fin 1))
                                  (word_concat (n2w 0 : word (Fin 1))
                                      (word_extract 3 3 (n2w (Zreg2num (total_num2Zreg r)) : word (Fin 4)) :
                                        word (Fin 1)) :
                                    word (Fin 2)) :
                                word (Fin 3)))
                            (n2w 8) :
                          word (Fin 4)),
                      n2w 247,
                      word_concat (n2w 3 : word (Fin 2))
                        (word_concat (n2w 2 : word (Fin 3))
                            (word_extract 2 0 (n2w (Zreg2num (total_num2Zreg r)) : word (Fin 4)) : word (Fin 3)) :
                          word (Fin 6))]
                  else
                    let opc := (n2w (Zbinop_name2num (x64_bop bop)) : word (Fin 4));
                    if word_bit 3 opc then
                      if (i2w i : word (Fin 64)) = n2w 1 then
                        [word_concat (n2w 4 : word (Fin 4))
                            (word_or
                                (word_concat (n2w 0 : word (Fin 1))
                                  (word_concat (word_extract 3 3 (word_and (n2w 7) opc) : word (Fin 1))
                                      (word_concat (n2w 0 : word (Fin 1))
                                          (word_extract 3 3 (n2w (Zreg2num (total_num2Zreg r)) : word (Fin 4)) :
                                            word (Fin 1)) :
                                        word (Fin 2)) :
                                    word (Fin 3)))
                                (n2w 8) :
                              word (Fin 4)),
                          n2w 209,
                          word_concat (n2w 3 : word (Fin 2))
                            (word_concat (word_extract 2 0 (word_and (n2w 7) opc) : word (Fin 3))
                                (word_extract 2 0 (n2w (Zreg2num (total_num2Zreg r)) : word (Fin 4)) : word (Fin 3)) :
                              word (Fin 6))]
                      else e_rm_imm8 (Zsize.Z64, Zrm.Zr (total_num2Zreg r), i2w i, word_and (n2w 7) opc, n2w 192)
                    else
                      if ¬e_imm8 (i2w i) = [] then e_rm_imm8 (Zsize.Z64, Zrm.Zr (total_num2Zreg r), i2w i, opc, n2w 131)
                      else
                        if is_rax (Zrm.Zr (total_num2Zreg r)) then
                          e_rax_imm
                            (Zsize.Z64, i2w i,
                              word_concat (n2w 0 : word (Fin 2))
                                (word_concat (word_extract 2 0 opc : word (Fin 3)) (n2w 4 : word (Fin 3)) : word (Fin 6)))
                        else e_rm_imm (Zsize.Z64, Zrm.Zr (total_num2Zreg r), i2w i, opc, n2w 128) with
                | [] => x64_dec_fail
                | v2 :: v3 => v2 :: v3) ∧
              (x64_enc (Inst (Arith (Shift sh r v1 (Imm i)))) =
                  match
                    let opc := (n2w (Zbinop_name2num (x64_sh sh)) : word (Fin 4));
                    if word_bit 3 opc then
                      if (i2w i : word (Fin 64)) = n2w 1 then
                        [word_concat (n2w 4 : word (Fin 4))
                            (word_or
                                (word_concat (n2w 0 : word (Fin 1))
                                  (word_concat (word_extract 3 3 (word_and (n2w 7) opc) : word (Fin 1))
                                      (word_concat (n2w 0 : word (Fin 1))
                                          (word_extract 3 3 (n2w (Zreg2num (total_num2Zreg r)) : word (Fin 4)) :
                                            word (Fin 1)) :
                                        word (Fin 2)) :
                                    word (Fin 3)))
                                (n2w 8) :
                              word (Fin 4)),
                          n2w 209,
                          word_concat (n2w 3 : word (Fin 2))
                            (word_concat (word_extract 2 0 (word_and (n2w 7) opc) : word (Fin 3))
                                (word_extract 2 0 (n2w (Zreg2num (total_num2Zreg r)) : word (Fin 4)) : word (Fin 3)) :
                              word (Fin 6))]
                      else e_rm_imm8 (Zsize.Z64, Zrm.Zr (total_num2Zreg r), i2w i, word_and (n2w 7) opc, n2w 192)
                    else
                      if ¬e_imm8 (i2w i) = [] then e_rm_imm8 (Zsize.Z64, Zrm.Zr (total_num2Zreg r), i2w i, opc, n2w 131)
                      else
                        if is_rax (Zrm.Zr (total_num2Zreg r)) then
                          match
                            match e_imm32 (i2w i) with
                            | [] => (none : Option (List (word (Fin 8)) × word (Fin 8) × List (word (Fin 8))))
                            | v3 :: v4 =>
                              (some ([n2w 72], n2w 1, v3 :: v4) :
                                Option (List (word (Fin 8)) × word (Fin 8) × List (word (Fin 8)))) with
                          | none => []
                          | some v1 =>
                            match v1 with
                            | (prefixes, v3) =>
                              match v3 with
                              | (v, l) =>
                                APPEND
                                  (APPEND prefixes
                                    [word_or v
                                        (word_concat (n2w 0 : word (Fin 2))
                                          (word_concat (word_extract 2 0 opc : word (Fin 3)) (n2w 4 : word (Fin 3)) :
                                            word (Fin 6)))])
                                  l
                        else e_rm_imm (Zsize.Z64, Zrm.Zr (total_num2Zreg r), i2w i, opc, n2w 128) with
                  | [] => x64_dec_fail
                  | v2 :: v3 => v2 :: v3) ∧
                (x64_enc (Inst (Arith (Shift sh r1 v2 (Reg r2)))) =
                    match
                      let opc := (n2w (Zbinop_name2num (x64_sh sh)) : word (Fin 4));
                      (if word_bit 3 opc then
                          if total_num2Zreg r2 = Zreg.RCX then
                            [word_concat (n2w 4 : word (Fin 4))
                                (word_or
                                    (word_concat (n2w 0 : word (Fin 1))
                                      (word_concat (word_extract 3 3 (word_and (n2w 7) opc) : word (Fin 1))
                                          (word_concat (n2w 0 : word (Fin 1))
                                              (word_extract 3 3 (n2w (Zreg2num (total_num2Zreg r1)) : word (Fin 4)) :
                                                word (Fin 1)) :
                                            word (Fin 2)) :
                                        word (Fin 3)))
                                    (n2w 8) :
                                  word (Fin 4)),
                              n2w 211,
                              word_concat (n2w 3 : word (Fin 2))
                                (word_concat (word_extract 2 0 (word_and (n2w 7) opc) : word (Fin 3))
                                    (word_extract 2 0 (n2w (Zreg2num (total_num2Zreg r1)) : word (Fin 4)) :
                                      word (Fin 3)) :
                                  word (Fin 6))]
                          else []
                        else
                          [word_concat (n2w 4 : word (Fin 4))
                              (word_or
                                  (word_concat (n2w 0 : word (Fin 1))
                                    (word_concat
                                        (word_extract 3 3 (n2w (Zreg2num (total_num2Zreg r2)) : word (Fin 4)) :
                                          word (Fin 1))
                                        (word_concat (n2w 0 : word (Fin 1))
                                            (word_extract 3 3 (n2w (Zreg2num (total_num2Zreg r1)) : word (Fin 4)) :
                                              word (Fin 1)) :
                                          word (Fin 2)) :
                                      word (Fin 3)))
                                  (n2w 8) :
                                word (Fin 4)),
                            word_or
                              (word_concat (n2w 0 : word (Fin 2))
                                (word_concat (word_extract 2 0 opc : word (Fin 3)) (n2w 0 : word (Fin 3)) : word (Fin 6)))
                              (n2w 1),
                            word_concat (n2w 3 : word (Fin 2))
                              (word_concat
                                  (word_extract 2 0 (n2w (Zreg2num (total_num2Zreg r2)) : word (Fin 4)) : word (Fin 3))
                                  (word_extract 2 0 (n2w (Zreg2num (total_num2Zreg r1)) : word (Fin 4)) : word (Fin 3)) :
                                word (Fin 6))] :
                        List (word (Fin 8))) with
                    | [] => x64_dec_fail
                    | v2 :: v3 => v2 :: v3) ∧
                  x64_enc (Inst (Arith (LongDiv v9 v10 v11 v12 r))) =
                      [word_concat (n2w 4 : word (Fin 4))
                          (word_or
                              (word_concat (n2w 0 : word (Fin 1))
                                (word_concat (n2w 0 : word (Fin 1))
                                    (word_concat (n2w 0 : word (Fin 1))
                                        (word_extract 3 3 (n2w (Zreg2num (total_num2Zreg r)) : word (Fin 4)) :
                                          word (Fin 1)) :
                                      word (Fin 2)) :
                                  word (Fin 3)))
                              (n2w 8) :
                            word (Fin 4)),
                        n2w 247,
                        word_concat (n2w 3 : word (Fin 2))
                          (word_concat (n2w 6 : word (Fin 3))
                              (word_extract 2 0 (n2w (Zreg2num (total_num2Zreg r)) : word (Fin 4)) : word (Fin 3)) :
                            word (Fin 6))] ∧
                    x64_enc (Inst (Arith (LongMul v6 v7 v8 r))) =
                        [word_concat (n2w 4 : word (Fin 4))
                            (word_or
                                (word_concat (n2w 0 : word (Fin 1))
                                  (word_concat (n2w 0 : word (Fin 1))
                                      (word_concat (n2w 0 : word (Fin 1))
                                          (word_extract 3 3 (n2w (Zreg2num (total_num2Zreg r)) : word (Fin 4)) :
                                            word (Fin 1)) :
                                        word (Fin 2)) :
                                    word (Fin 3)))
                                (n2w 8) :
                              word (Fin 4)),
                          n2w 247,
                          word_concat (n2w 3 : word (Fin 2))
                            (word_concat (n2w 4 : word (Fin 3))
                                (word_extract 2 0 (n2w (Zreg2num (total_num2Zreg r)) : word (Fin 4)) : word (Fin 3)) :
                              word (Fin 6))] ∧
                      x64_enc (Inst (Arith (IMul rd v13 rb ro))) =
                          word_concat (n2w 4 : word (Fin 4))
                              (word_or
                                  (word_concat (n2w 0 : word (Fin 1))
                                    (word_concat
                                        (word_extract 3 3 (n2w (Zreg2num (total_num2Zreg rd)) : word (Fin 4)) :
                                          word (Fin 1))
                                        (word_concat (n2w 0 : word (Fin 1))
                                            (word_extract 3 3 (n2w (Zreg2num (total_num2Zreg rb)) : word (Fin 4)) :
                                              word (Fin 1)) :
                                          word (Fin 2)) :
                                      word (Fin 3)))
                                  (n2w 8) :
                                word (Fin 4)) ::
                            n2w 15 ::
                              n2w 175 ::
                                word_concat (n2w 3 : word (Fin 2))
                                    (word_concat
                                        (word_extract 2 0 (n2w (Zreg2num (total_num2Zreg rd)) : word (Fin 4)) :
                                          word (Fin 3))
                                        (word_extract 2 0 (n2w (Zreg2num (total_num2Zreg rb)) : word (Fin 4)) :
                                          word (Fin 3)) :
                                      word (Fin 6)) ::
                                  APPEND
                                    (APPEND
                                      (APPEND
                                        (APPEND
                                          (if
                                              4 ≤ ro ∧
                                                rex_prefix
                                                    (word_concat (n2w 0 : word (Fin 1))
                                                      (word_concat (n2w 0 : word (Fin 1))
                                                          (word_concat (n2w 0 : word (Fin 1))
                                                              (word_extract 3 3
                                                                  (n2w (Zreg2num (total_num2Zreg ro)) : word (Fin 4)) :
                                                                word (Fin 1)) :
                                                            word (Fin 2)) :
                                                        word (Fin 3))) =
                                                  [] then
                                            [n2w 64]
                                          else
                                            rex_prefix
                                              (word_concat (n2w 0 : word (Fin 1))
                                                (word_concat (n2w 0 : word (Fin 1))
                                                    (word_concat (n2w 0 : word (Fin 1))
                                                        (word_extract 3 3
                                                            (n2w (Zreg2num (total_num2Zreg ro)) : word (Fin 4)) :
                                                          word (Fin 1)) :
                                                      word (Fin 2)) :
                                                  word (Fin 3))))
                                          [n2w 15])
                                        [n2w 144])
                                      [word_concat (n2w 3 : word (Fin 2))
                                          (word_concat (n2w 0 : word (Fin 3))
                                              (word_extract 2 0 (n2w (Zreg2num (total_num2Zreg ro)) : word (Fin 4)) :
                                                word (Fin 3)) :
                                            word (Fin 6))])
                                    (if
                                        Zsize_width (Zsize.Z8 True) <
                                          Zsize_width (if ro < 4 then Zsize.Z32 else Zsize.Z64) then
                                      let (prefixes, _) :=
                                        match if ro < 4 then Zsize.Z32 else Zsize.Z64 with
                                        | .Z16 =>
                                          ((n2w 102 ::
                                                rex_prefix
                                                  (word_and (n2w 7)
                                                    (word_concat (n2w 0 : word (Fin 1))
                                                      (word_concat
                                                          (word_extract 3 3
                                                              (n2w (Zreg2num (total_num2Zreg ro)) : word (Fin 4)) :
                                                            word (Fin 1))
                                                          (word_concat (n2w 0 : word (Fin 1))
                                                              (word_extract 3 3
                                                                  (n2w (Zreg2num (total_num2Zreg ro)) : word (Fin 4)) :
                                                                word (Fin 1)) :
                                                            word (Fin 2)) :
                                                        word (Fin 3)))),
                                              n2w 1) :
                                            List (word (Fin 8)) × word (Fin 8))
                                        | .Z32 =>
                                          ((rex_prefix
                                                (word_and (n2w 7)
                                                  (word_concat (n2w 0 : word (Fin 1))
                                                    (word_concat
                                                        (word_extract 3 3
                                                            (n2w (Zreg2num (total_num2Zreg ro)) : word (Fin 4)) :
                                                          word (Fin 1))
                                                        (word_concat (n2w 0 : word (Fin 1))
                                                            (word_extract 3 3
                                                                (n2w (Zreg2num (total_num2Zreg ro)) : word (Fin 4)) :
                                                              word (Fin 1)) :
                                                          word (Fin 2)) :
                                                      word (Fin 3)))),
                                              n2w 1) :
                                            List (word (Fin 8)) × word (Fin 8))
                                        | .Z64 =>
                                          (([word_concat (n2w 4 : word (Fin 4))
                                                  (word_or
                                                      (word_concat (n2w 0 : word (Fin 1))
                                                        (word_concat
                                                            (word_extract 3 3
                                                                (n2w (Zreg2num (total_num2Zreg ro)) : word (Fin 4)) :
                                                              word (Fin 1))
                                                            (word_concat (n2w 0 : word (Fin 1))
                                                                (word_extract 3 3
                                                                    (n2w (Zreg2num (total_num2Zreg ro)) : word (Fin 4)) :
                                                                  word (Fin 1)) :
                                                              word (Fin 2)) :
                                                          word (Fin 3)))
                                                      (n2w 8) :
                                                    word (Fin 4))],
                                              n2w 1) :
                                            List (word (Fin 8)) × word (Fin 8))
                                        | .Z8 have_rex =>
                                          ((if
                                                  have_rex ∧
                                                    rex_prefix
                                                        (word_concat (n2w 0 : word (Fin 1))
                                                          (word_concat
                                                              (word_extract 3 3
                                                                  (n2w (Zreg2num (total_num2Zreg ro)) : word (Fin 4)) :
                                                                word (Fin 1))
                                                              (word_concat (n2w 0 : word (Fin 1))
                                                                  (word_extract 3 3
                                                                      (n2w (Zreg2num (total_num2Zreg ro)) :
                                                                        word (Fin 4)) :
                                                                    word (Fin 1)) :
                                                                word (Fin 2)) :
                                                            word (Fin 3))) =
                                                      [] then
                                                [n2w 64]
                                              else
                                                rex_prefix
                                                  (word_concat (n2w 0 : word (Fin 1))
                                                    (word_concat
                                                        (word_extract 3 3
                                                            (n2w (Zreg2num (total_num2Zreg ro)) : word (Fin 4)) :
                                                          word (Fin 1))
                                                        (word_concat (n2w 0 : word (Fin 1))
                                                            (word_extract 3 3
                                                                (n2w (Zreg2num (total_num2Zreg ro)) : word (Fin 4)) :
                                                              word (Fin 1)) :
                                                          word (Fin 2)) :
                                                      word (Fin 3))),
                                              n2w 0) :
                                            List (word (Fin 8)) × word (Fin 8));
                                      APPEND (APPEND (APPEND prefixes [n2w 15]) [n2w 182])
                                        [word_concat (n2w 3 : word (Fin 2))
                                            (word_concat
                                                (word_extract 2 0 (n2w (Zreg2num (total_num2Zreg ro)) : word (Fin 4)) :
                                                  word (Fin 3))
                                                (word_extract 2 0 (n2w (Zreg2num (total_num2Zreg ro)) : word (Fin 4)) :
                                                  word (Fin 3)) :
                                              word (Fin 6))]
                                    else []) ∧
                        x64_enc (Inst (Arith (IDiv v14 v15 v16 rb))) =
                            [word_concat (n2w 4 : word (Fin 4))
                                (word_or
                                    (word_concat (n2w 0 : word (Fin 1))
                                      (word_concat
                                          (word_extract 3 3 (n2w (Zreg2num (total_num2Zreg 0)) : word (Fin 4)) :
                                            word (Fin 1))
                                          (word_concat (n2w 0 : word (Fin 1))
                                              (word_extract 3 3 (n2w (Zreg2num (total_num2Zreg 2)) : word (Fin 4)) :
                                                word (Fin 1)) :
                                            word (Fin 2)) :
                                        word (Fin 3)))
                                    (n2w 8) :
                                  word (Fin 4)),
                              n2w 137,
                              word_concat (n2w 3 : word (Fin 2))
                                (word_concat
                                    (word_extract 2 0 (n2w (Zreg2num (total_num2Zreg 0)) : word (Fin 4)) : word (Fin 3))
                                    (word_extract 2 0 (n2w (Zreg2num (total_num2Zreg 2)) : word (Fin 4)) : word (Fin 3)) :
                                  word (Fin 6)),
                              word_concat (n2w 4 : word (Fin 4))
                                (word_or
                                    (word_concat (n2w 0 : word (Fin 1))
                                      (word_concat (n2w 0 : word (Fin 1))
                                          (word_concat (n2w 0 : word (Fin 1))
                                              (word_extract 3 3 (n2w (Zreg2num (total_num2Zreg 2)) : word (Fin 4)) :
                                                word (Fin 1)) :
                                            word (Fin 2)) :
                                        word (Fin 3)))
                                    (n2w 8) :
                                  word (Fin 4)),
                              n2w 193,
                              word_concat (n2w 3 : word (Fin 2))
                                (word_concat (n2w 7 : word (Fin 3))
                                    (word_extract 2 0 (n2w (Zreg2num (total_num2Zreg 2)) : word (Fin 4)) : word (Fin 3)) :
                                  word (Fin 6)),
                              n2w 63,
                              word_concat (n2w 4 : word (Fin 4))
                                (word_or
                                    (word_concat (n2w 0 : word (Fin 1))
                                      (word_concat (n2w 0 : word (Fin 1))
                                          (word_concat (n2w 0 : word (Fin 1))
                                              (word_extract 3 3 (n2w (Zreg2num (total_num2Zreg rb)) : word (Fin 4)) :
                                                word (Fin 1)) :
                                            word (Fin 2)) :
                                        word (Fin 3)))
                                    (n2w 8) :
                                  word (Fin 4)),
                              n2w 247,
                              word_concat (n2w 3 : word (Fin 2))
                                (word_concat (n2w 7 : word (Fin 3))
                                    (word_extract 2 0 (n2w (Zreg2num (total_num2Zreg rb)) : word (Fin 4)) :
                                      word (Fin 3)) :
                                  word (Fin 6))] ∧
                          x64_enc (Inst (Arith (AddCarry r1 r2 r3 r4))) =
                              word_concat (n2w 4 : word (Fin 4))
                                  (word_or
                                      (word_concat (n2w 0 : word (Fin 1))
                                        (word_concat (n2w 0 : word (Fin 1))
                                            (word_concat (n2w 0 : word (Fin 1))
                                                (word_extract 3 3 (n2w (Zreg2num (total_num2Zreg r4)) : word (Fin 4)) :
                                                  word (Fin 1)) :
                                              word (Fin 2)) :
                                          word (Fin 3)))
                                      (n2w 8) :
                                    word (Fin 4)) ::
                                n2w 131 ::
                                  word_concat (n2w 3 : word (Fin 2))
                                      (word_concat (n2w 7 : word (Fin 3))
                                          (word_extract 2 0 (n2w (Zreg2num (total_num2Zreg r4)) : word (Fin 4)) :
                                            word (Fin 3)) :
                                        word (Fin 6)) ::
                                    n2w 1 ::
                                      n2w 245 ::
                                        word_concat (n2w 4 : word (Fin 4))
                                            (word_or
                                                (word_concat (n2w 0 : word (Fin 1))
                                                  (word_concat
                                                      (word_extract 3 3
                                                          (n2w (Zreg2num (total_num2Zreg r3)) : word (Fin 4)) :
                                                        word (Fin 1))
                                                      (word_concat (n2w 0 : word (Fin 1))
                                                          (word_extract 3 3
                                                              (n2w (Zreg2num (total_num2Zreg r1)) : word (Fin 4)) :
                                                            word (Fin 1)) :
                                                        word (Fin 2)) :
                                                    word (Fin 3)))
                                                (n2w 8) :
                                              word (Fin 4)) ::
                                          n2w 17 ::
                                            word_concat (n2w 3 : word (Fin 2))
                                                (word_concat
                                                    (word_extract 2 0
                                                        (n2w (Zreg2num (total_num2Zreg r3)) : word (Fin 4)) :
                                                      word (Fin 3))
                                                    (word_extract 2 0
                                                        (n2w (Zreg2num (total_num2Zreg r1)) : word (Fin 4)) :
                                                      word (Fin 3)) :
                                                  word (Fin 6)) ::
                                              APPEND
                                                (APPEND
                                                  (APPEND
                                                    (APPEND
                                                      (APPEND
                                                        (APPEND
                                                          (rex_prefix
                                                            (word_and (n2w 7)
                                                              (if
                                                                  word_bit 3
                                                                    (n2w (Zreg2num (total_num2Zreg r4)) :
                                                                      word (Fin 4)) then
                                                                n2w 1
                                                              else n2w 0)))
                                                          [word_concat (n2w 11 : word (Fin 4))
                                                              (word_concat (n2w 1 : word (Fin 1))
                                                                  (word_extract 2 0
                                                                      (n2w (Zreg2num (total_num2Zreg r4)) :
                                                                        word (Fin 4)) :
                                                                    word (Fin 3)) :
                                                                word (Fin 4))])
                                                        [n2w 0, n2w 0, n2w 0, n2w 0])
                                                      (if
                                                          rex_prefix
                                                              (word_concat (n2w 0 : word (Fin 1))
                                                                (word_concat (n2w 0 : word (Fin 1))
                                                                    (word_concat (n2w 0 : word (Fin 1))
                                                                        (word_extract 3 3
                                                                            (n2w (Zreg2num (total_num2Zreg r4)) :
                                                                              word (Fin 4)) :
                                                                          word (Fin 1)) :
                                                                      word (Fin 2)) :
                                                                  word (Fin 3))) =
                                                            [] then
                                                        [n2w 64]
                                                      else
                                                        rex_prefix
                                                          (word_concat (n2w 0 : word (Fin 1))
                                                            (word_concat (n2w 0 : word (Fin 1))
                                                                (word_concat (n2w 0 : word (Fin 1))
                                                                    (word_extract 3 3
                                                                        (n2w (Zreg2num (total_num2Zreg r4)) :
                                                                          word (Fin 4)) :
                                                                      word (Fin 1)) :
                                                                  word (Fin 2)) :
                                                              word (Fin 3)))))
                                                    [n2w 15])
                                                  [n2w 146])
                                                [word_concat (n2w 3 : word (Fin 2))
                                                    (word_concat (n2w 0 : word (Fin 3))
                                                        (word_extract 2 0
                                                            (n2w (Zreg2num (total_num2Zreg r4)) : word (Fin 4)) :
                                                          word (Fin 3)) :
                                                      word (Fin 6))] ∧
                            x64_enc (Inst (Arith (AddOverflow r1 v17 r2 r3))) =
                                word_concat (n2w 4 : word (Fin 4))
                                    (word_or
                                        (word_concat (n2w 0 : word (Fin 1))
                                          (word_concat
                                              (word_extract 3 3 (n2w (Zreg2num (total_num2Zreg r2)) : word (Fin 4)) :
                                                word (Fin 1))
                                              (word_concat (n2w 0 : word (Fin 1))
                                                  (word_extract 3 3 (n2w (Zreg2num (total_num2Zreg r1)) : word (Fin 4)) :
                                                    word (Fin 1)) :
                                                word (Fin 2)) :
                                            word (Fin 3)))
                                        (n2w 8) :
                                      word (Fin 4)) ::
                                  n2w 1 ::
                                    word_concat (n2w 3 : word (Fin 2))
                                        (word_concat
                                            (word_extract 2 0 (n2w (Zreg2num (total_num2Zreg r2)) : word (Fin 4)) :
                                              word (Fin 3))
                                            (word_extract 2 0 (n2w (Zreg2num (total_num2Zreg r1)) : word (Fin 4)) :
                                              word (Fin 3)) :
                                          word (Fin 6)) ::
                                      APPEND
                                        (APPEND
                                          (APPEND
                                            (APPEND
                                              (APPEND
                                                (APPEND
                                                  (rex_prefix
                                                    (word_and (n2w 7)
                                                      (if
                                                          word_bit 3
                                                            (n2w (Zreg2num (total_num2Zreg r3)) : word (Fin 4)) then
                                                        n2w 1
                                                      else n2w 0)))
                                                  [word_concat (n2w 11 : word (Fin 4))
                                                      (word_concat (n2w 1 : word (Fin 1))
                                                          (word_extract 2 0
                                                              (n2w (Zreg2num (total_num2Zreg r3)) : word (Fin 4)) :
                                                            word (Fin 3)) :
                                                        word (Fin 4))])
                                                [n2w 0, n2w 0, n2w 0, n2w 0])
                                              (if
                                                  rex_prefix
                                                      (word_concat (n2w 0 : word (Fin 1))
                                                        (word_concat (n2w 0 : word (Fin 1))
                                                            (word_concat (n2w 0 : word (Fin 1))
                                                                (word_extract 3 3
                                                                    (n2w (Zreg2num (total_num2Zreg r3)) : word (Fin 4)) :
                                                                  word (Fin 1)) :
                                                              word (Fin 2)) :
                                                          word (Fin 3))) =
                                                    [] then
                                                [n2w 64]
                                              else
                                                rex_prefix
                                                  (word_concat (n2w 0 : word (Fin 1))
                                                    (word_concat (n2w 0 : word (Fin 1))
                                                        (word_concat (n2w 0 : word (Fin 1))
                                                            (word_extract 3 3
                                                                (n2w (Zreg2num (total_num2Zreg r3)) : word (Fin 4)) :
                                                              word (Fin 1)) :
                                                          word (Fin 2)) :
                                                      word (Fin 3)))))
                                            [n2w 15])
                                          [n2w 144])
                                        [word_concat (n2w 3 : word (Fin 2))
                                            (word_concat (n2w 0 : word (Fin 3))
                                                (word_extract 2 0 (n2w (Zreg2num (total_num2Zreg r3)) : word (Fin 4)) :
                                                  word (Fin 3)) :
                                              word (Fin 6))] ∧
                              x64_enc (Inst (Arith (SubOverflow r1 v18 r2 r3))) =
                                  word_concat (n2w 4 : word (Fin 4))
                                      (word_or
                                          (word_concat (n2w 0 : word (Fin 1))
                                            (word_concat
                                                (word_extract 3 3 (n2w (Zreg2num (total_num2Zreg r2)) : word (Fin 4)) :
                                                  word (Fin 1))
                                                (word_concat (n2w 0 : word (Fin 1))
                                                    (word_extract 3 3
                                                        (n2w (Zreg2num (total_num2Zreg r1)) : word (Fin 4)) :
                                                      word (Fin 1)) :
                                                  word (Fin 2)) :
                                              word (Fin 3)))
                                          (n2w 8) :
                                        word (Fin 4)) ::
                                    n2w 41 ::
                                      word_concat (n2w 3 : word (Fin 2))
                                          (word_concat
                                              (word_extract 2 0 (n2w (Zreg2num (total_num2Zreg r2)) : word (Fin 4)) :
                                                word (Fin 3))
                                              (word_extract 2 0 (n2w (Zreg2num (total_num2Zreg r1)) : word (Fin 4)) :
                                                word (Fin 3)) :
                                            word (Fin 6)) ::
                                        APPEND
                                          (APPEND
                                            (APPEND
                                              (APPEND
                                                (APPEND
                                                  (APPEND
                                                    (rex_prefix
                                                      (word_and (n2w 7)
                                                        (if
                                                            word_bit 3
                                                              (n2w (Zreg2num (total_num2Zreg r3)) : word (Fin 4)) then
                                                          n2w 1
                                                        else n2w 0)))
                                                    [word_concat (n2w 11 : word (Fin 4))
                                                        (word_concat (n2w 1 : word (Fin 1))
                                                            (word_extract 2 0
                                                                (n2w (Zreg2num (total_num2Zreg r3)) : word (Fin 4)) :
                                                              word (Fin 3)) :
                                                          word (Fin 4))])
                                                  [n2w 0, n2w 0, n2w 0, n2w 0])
                                                (if
                                                    rex_prefix
                                                        (word_concat (n2w 0 : word (Fin 1))
                                                          (word_concat (n2w 0 : word (Fin 1))
                                                              (word_concat (n2w 0 : word (Fin 1))
                                                                  (word_extract 3 3
                                                                      (n2w (Zreg2num (total_num2Zreg r3)) :
                                                                        word (Fin 4)) :
                                                                    word (Fin 1)) :
                                                                word (Fin 2)) :
                                                            word (Fin 3))) =
                                                      [] then
                                                  [n2w 64]
                                                else
                                                  rex_prefix
                                                    (word_concat (n2w 0 : word (Fin 1))
                                                      (word_concat (n2w 0 : word (Fin 1))
                                                          (word_concat (n2w 0 : word (Fin 1))
                                                              (word_extract 3 3
                                                                  (n2w (Zreg2num (total_num2Zreg r3)) : word (Fin 4)) :
                                                                word (Fin 1)) :
                                                            word (Fin 2)) :
                                                        word (Fin 3)))))
                                              [n2w 15])
                                            [n2w 144])
                                          [word_concat (n2w 3 : word (Fin 2))
                                              (word_concat (n2w 0 : word (Fin 3))
                                                  (word_extract 2 0 (n2w (Zreg2num (total_num2Zreg r3)) : word (Fin 4)) :
                                                    word (Fin 3)) :
                                                word (Fin 6))] ∧
                                (x64_enc (Inst (Mem Load r1 (Addr r2 a))) =
                                    match
                                      match
                                        let base := (n2w (Zreg2num (total_num2Zreg r2)) : word (Fin 4));
                                        let base20 := (word_extract 2 0 base : word (Fin 3));
                                        let (s, l) :=
                                          if (i2w a : word (Fin 64)) = n2w 0 ∧ ¬base20 = n2w 5 then (0, [])
                                          else e_imm_8_32 (i2w a);
                                        (if s = 0 ∨ s = 1 ∨ s = 4 then
                                            some
                                              (word_concat (n2w 0 : word (Fin 1))
                                                  (word_concat
                                                      (word_extract 3 3
                                                          (n2w (Zreg2num (total_num2Zreg r1)) : word (Fin 4)) :
                                                        word (Fin 1))
                                                      (word_concat (n2w 0 : word (Fin 1))
                                                          (word_extract 3 3 base : word (Fin 1)) :
                                                        word (Fin 2)) :
                                                    word (Fin 3)),
                                                word_concat
                                                    (if s = 0 then n2w 0 else if s = 1 then n2w 1 else n2w 2 :
                                                      word (Fin 2))
                                                    (word_concat
                                                        (word_extract 2 0
                                                            (n2w (Zreg2num (total_num2Zreg r1)) : word (Fin 4)) :
                                                          word (Fin 3))
                                                        base20 :
                                                      word (Fin 6)) ::
                                                  APPEND (if base20 = n2w 4 then [n2w 36] else []) l)
                                          else none :
                                          Option (word (Fin 4) × List (word (Fin 8)))) with
                                      | none => ([] : List (word (Fin 8)))
                                      | some v1 =>
                                        match v1 with
                                        | (rex, strm) =>
                                          let (prefixes, v) :=
                                            (([word_concat (n2w 4 : word (Fin 4)) (word_or rex (n2w 8))], n2w 1) :
                                              List (word (Fin 8)) × word (Fin 8));
                                          APPEND (APPEND prefixes [word_or v (n2w 138)]) strm with
                                    | [] => x64_dec_fail
                                    | v2 :: v3 => v2 :: v3) ∧
                                  (x64_enc (Inst (Mem Load32 r1 (Addr r2 a))) =
                                      match
                                        match
                                          let base := (n2w (Zreg2num (total_num2Zreg r2)) : word (Fin 4));
                                          let base20 := (word_extract 2 0 base : word (Fin 3));
                                          let (s, l) :=
                                            if (i2w a : word (Fin 64)) = n2w 0 ∧ ¬base20 = n2w 5 then (0, [])
                                            else e_imm_8_32 (i2w a);
                                          (if s = 0 ∨ s = 1 ∨ s = 4 then
                                              some
                                                (word_concat (n2w 0 : word (Fin 1))
                                                    (word_concat
                                                        (word_extract 3 3
                                                            (n2w (Zreg2num (total_num2Zreg r1)) : word (Fin 4)) :
                                                          word (Fin 1))
                                                        (word_concat (n2w 0 : word (Fin 1))
                                                            (word_extract 3 3 base : word (Fin 1)) :
                                                          word (Fin 2)) :
                                                      word (Fin 3)),
                                                  word_concat
                                                      (if s = 0 then n2w 0 else if s = 1 then n2w 1 else n2w 2 :
                                                        word (Fin 2))
                                                      (word_concat
                                                          (word_extract 2 0
                                                              (n2w (Zreg2num (total_num2Zreg r1)) : word (Fin 4)) :
                                                            word (Fin 3))
                                                          base20 :
                                                        word (Fin 6)) ::
                                                    APPEND (if base20 = n2w 4 then [n2w 36] else []) l)
                                            else none :
                                            Option (word (Fin 4) × List (word (Fin 8)))) with
                                        | none => ([] : List (word (Fin 8)))
                                        | some v1 =>
                                          match v1 with
                                          | (rex, strm) =>
                                            APPEND (APPEND (rex_prefix (word_and (n2w 7) rex)) [n2w 139]) strm with
                                      | [] => x64_dec_fail
                                      | v2 :: v3 => v2 :: v3) ∧
                                    (x64_enc (Inst (Mem Load16 r1 (Addr r2 a))) =
                                        match
                                          if Zsize_width Zsize.Z16 < Zsize_width Zsize.Z64 then
                                            match
                                              let base := (n2w (Zreg2num (total_num2Zreg r2)) : word (Fin 4));
                                              let base20 := (word_extract 2 0 base : word (Fin 3));
                                              let (s, l) :=
                                                if (i2w a : word (Fin 64)) = n2w 0 ∧ ¬base20 = n2w 5 then (0, [])
                                                else e_imm_8_32 (i2w a);
                                              (if s = 0 ∨ s = 1 ∨ s = 4 then
                                                  some
                                                    (word_concat (n2w 0 : word (Fin 1))
                                                        (word_concat
                                                            (word_extract 3 3
                                                                (n2w (Zreg2num (total_num2Zreg r1)) : word (Fin 4)) :
                                                              word (Fin 1))
                                                            (word_concat (n2w 0 : word (Fin 1))
                                                                (word_extract 3 3 base : word (Fin 1)) :
                                                              word (Fin 2)) :
                                                          word (Fin 3)),
                                                      word_concat
                                                          (if s = 0 then n2w 0 else if s = 1 then n2w 1 else n2w 2 :
                                                            word (Fin 2))
                                                          (word_concat
                                                              (word_extract 2 0
                                                                  (n2w (Zreg2num (total_num2Zreg r1)) : word (Fin 4)) :
                                                                word (Fin 3))
                                                              base20 :
                                                            word (Fin 6)) ::
                                                        APPEND (if base20 = n2w 4 then [n2w 36] else []) l)
                                                else none :
                                                Option (word (Fin 4) × List (word (Fin 8)))) with
                                            | none => []
                                            | some v1 =>
                                              match v1 with
                                              | (rex, strm) =>
                                                let (prefixes, _) :=
                                                  (([word_concat (n2w 4 : word (Fin 4)) (word_or rex (n2w 8))], n2w 1) :
                                                    List (word (Fin 8)) × word (Fin 8));
                                                APPEND (APPEND (APPEND prefixes [n2w 15]) [n2w 183]) strm
                                          else [] with
                                        | [] => x64_dec_fail
                                        | v2 :: v3 => v2 :: v3) ∧
                                      (x64_enc (Inst (Mem Load8 r1 (Addr r2 a))) =
                                          match
                                            if Zsize_width (Zsize.Z8 True) < Zsize_width Zsize.Z64 then
                                              match
                                                let base := (n2w (Zreg2num (total_num2Zreg r2)) : word (Fin 4));
                                                let base20 := (word_extract 2 0 base : word (Fin 3));
                                                let (s, l) :=
                                                  if (i2w a : word (Fin 64)) = n2w 0 ∧ ¬base20 = n2w 5 then (0, [])
                                                  else e_imm_8_32 (i2w a);
                                                (if s = 0 ∨ s = 1 ∨ s = 4 then
                                                    some
                                                      (word_concat (n2w 0 : word (Fin 1))
                                                          (word_concat
                                                              (word_extract 3 3
                                                                  (n2w (Zreg2num (total_num2Zreg r1)) : word (Fin 4)) :
                                                                word (Fin 1))
                                                              (word_concat (n2w 0 : word (Fin 1))
                                                                  (word_extract 3 3 base : word (Fin 1)) :
                                                                word (Fin 2)) :
                                                            word (Fin 3)),
                                                        word_concat
                                                            (if s = 0 then n2w 0 else if s = 1 then n2w 1 else n2w 2 :
                                                              word (Fin 2))
                                                            (word_concat
                                                                (word_extract 2 0
                                                                    (n2w (Zreg2num (total_num2Zreg r1)) : word (Fin 4)) :
                                                                  word (Fin 3))
                                                                base20 :
                                                              word (Fin 6)) ::
                                                          APPEND (if base20 = n2w 4 then [n2w 36] else []) l)
                                                  else none :
                                                  Option (word (Fin 4) × List (word (Fin 8)))) with
                                              | none => []
                                              | some v1 =>
                                                match v1 with
                                                | (rex, strm) =>
                                                  let (prefixes, _) :=
                                                    (([word_concat (n2w 4 : word (Fin 4)) (word_or rex (n2w 8))], n2w 1) :
                                                      List (word (Fin 8)) × word (Fin 8));
                                                  APPEND (APPEND (APPEND prefixes [n2w 15]) [n2w 182]) strm
                                            else [] with
                                          | [] => x64_dec_fail
                                          | v2 :: v3 => v2 :: v3) ∧
                                        (x64_enc (Inst (Mem Store r1 (Addr r2 a))) =
                                            match
                                              match
                                                let base := (n2w (Zreg2num (total_num2Zreg r2)) : word (Fin 4));
                                                let base20 := (word_extract 2 0 base : word (Fin 3));
                                                let (s, l) :=
                                                  if (i2w a : word (Fin 64)) = n2w 0 ∧ ¬base20 = n2w 5 then (0, [])
                                                  else e_imm_8_32 (i2w a);
                                                (if s = 0 ∨ s = 1 ∨ s = 4 then
                                                    some
                                                      (word_concat (n2w 0 : word (Fin 1))
                                                          (word_concat
                                                              (word_extract 3 3
                                                                  (n2w (Zreg2num (total_num2Zreg r1)) : word (Fin 4)) :
                                                                word (Fin 1))
                                                              (word_concat (n2w 0 : word (Fin 1))
                                                                  (word_extract 3 3 base : word (Fin 1)) :
                                                                word (Fin 2)) :
                                                            word (Fin 3)),
                                                        word_concat
                                                            (if s = 0 then n2w 0 else if s = 1 then n2w 1 else n2w 2 :
                                                              word (Fin 2))
                                                            (word_concat
                                                                (word_extract 2 0
                                                                    (n2w (Zreg2num (total_num2Zreg r1)) : word (Fin 4)) :
                                                                  word (Fin 3))
                                                                base20 :
                                                              word (Fin 6)) ::
                                                          APPEND (if base20 = n2w 4 then [n2w 36] else []) l)
                                                  else none :
                                                  Option (word (Fin 4) × List (word (Fin 8)))) with
                                              | none => ([] : List (word (Fin 8)))
                                              | some v1 =>
                                                match v1 with
                                                | (rex, strm) =>
                                                  let (prefixes, v) :=
                                                    (([word_concat (n2w 4 : word (Fin 4)) (word_or rex (n2w 8))], n2w 1) :
                                                      List (word (Fin 8)) × word (Fin 8));
                                                  APPEND (APPEND prefixes [word_or v (n2w 136)]) strm with
                                            | [] => x64_dec_fail
                                            | v2 :: v3 => v2 :: v3) ∧
                                          (x64_enc (Inst (Mem Store32 r1 (Addr r2 a))) =
                                              match
                                                match
                                                  let base := (n2w (Zreg2num (total_num2Zreg r2)) : word (Fin 4));
                                                  let base20 := (word_extract 2 0 base : word (Fin 3));
                                                  let (s, l) :=
                                                    if (i2w a : word (Fin 64)) = n2w 0 ∧ ¬base20 = n2w 5 then (0, [])
                                                    else e_imm_8_32 (i2w a);
                                                  (if s = 0 ∨ s = 1 ∨ s = 4 then
                                                      some
                                                        (word_concat (n2w 0 : word (Fin 1))
                                                            (word_concat
                                                                (word_extract 3 3
                                                                    (n2w (Zreg2num (total_num2Zreg r1)) : word (Fin 4)) :
                                                                  word (Fin 1))
                                                                (word_concat (n2w 0 : word (Fin 1))
                                                                    (word_extract 3 3 base : word (Fin 1)) :
                                                                  word (Fin 2)) :
                                                              word (Fin 3)),
                                                          word_concat
                                                              (if s = 0 then n2w 0 else if s = 1 then n2w 1 else n2w 2 :
                                                                word (Fin 2))
                                                              (word_concat
                                                                  (word_extract 2 0
                                                                      (n2w (Zreg2num (total_num2Zreg r1)) :
                                                                        word (Fin 4)) :
                                                                    word (Fin 3))
                                                                  base20 :
                                                                word (Fin 6)) ::
                                                            APPEND (if base20 = n2w 4 then [n2w 36] else []) l)
                                                    else none :
                                                    Option (word (Fin 4) × List (word (Fin 8)))) with
                                                | none => ([] : List (word (Fin 8)))
                                                | some v1 =>
                                                  match v1 with
                                                  | (rex, strm) =>
                                                    APPEND (APPEND (rex_prefix (word_and (n2w 7) rex)) [n2w 137])
                                                      strm with
                                              | [] => x64_dec_fail
                                              | v2 :: v3 => v2 :: v3) ∧
                                            (x64_enc (Inst (Mem Store16 r1 (Addr r2 a))) =
                                                match
                                                  match
                                                    let base := (n2w (Zreg2num (total_num2Zreg r2)) : word (Fin 4));
                                                    let base20 := (word_extract 2 0 base : word (Fin 3));
                                                    let (s, l) :=
                                                      if (i2w a : word (Fin 64)) = n2w 0 ∧ ¬base20 = n2w 5 then (0, [])
                                                      else e_imm_8_32 (i2w a);
                                                    (if s = 0 ∨ s = 1 ∨ s = 4 then
                                                        some
                                                          (word_concat (n2w 0 : word (Fin 1))
                                                              (word_concat
                                                                  (word_extract 3 3
                                                                      (n2w (Zreg2num (total_num2Zreg r1)) :
                                                                        word (Fin 4)) :
                                                                    word (Fin 1))
                                                                  (word_concat (n2w 0 : word (Fin 1))
                                                                      (word_extract 3 3 base : word (Fin 1)) :
                                                                    word (Fin 2)) :
                                                                word (Fin 3)),
                                                            word_concat
                                                                (if s = 0 then n2w 0 else if s = 1 then n2w 1 else n2w 2 :
                                                                  word (Fin 2))
                                                                (word_concat
                                                                    (word_extract 2 0
                                                                        (n2w (Zreg2num (total_num2Zreg r1)) :
                                                                          word (Fin 4)) :
                                                                      word (Fin 3))
                                                                    base20 :
                                                                  word (Fin 6)) ::
                                                              APPEND (if base20 = n2w 4 then [n2w 36] else []) l)
                                                      else none :
                                                      Option (word (Fin 4) × List (word (Fin 8)))) with
                                                  | none => ([] : List (word (Fin 8)))
                                                  | some v1 =>
                                                    match v1 with
                                                    | (rex, strm) =>
                                                      let (prefixes, v) :=
                                                        ((n2w 102 :: rex_prefix (word_and (n2w 7) rex), n2w 1) :
                                                          List (word (Fin 8)) × word (Fin 8));
                                                      APPEND (APPEND prefixes [word_or v (n2w 136)]) strm with
                                                | [] => x64_dec_fail
                                                | v2 :: v3 => v2 :: v3) ∧
                                              (x64_enc (Inst (Mem Store8 r1 (Addr r2 a))) =
                                                  match
                                                    match
                                                      let base := (n2w (Zreg2num (total_num2Zreg r2)) : word (Fin 4));
                                                      let base20 := (word_extract 2 0 base : word (Fin 3));
                                                      let (s, l) :=
                                                        if (i2w a : word (Fin 64)) = n2w 0 ∧ ¬base20 = n2w 5 then (0, [])
                                                        else e_imm_8_32 (i2w a);
                                                      (if s = 0 ∨ s = 1 ∨ s = 4 then
                                                          some
                                                            (word_concat (n2w 0 : word (Fin 1))
                                                                (word_concat
                                                                    (word_extract 3 3
                                                                        (n2w (Zreg2num (total_num2Zreg r1)) :
                                                                          word (Fin 4)) :
                                                                      word (Fin 1))
                                                                    (word_concat (n2w 0 : word (Fin 1))
                                                                        (word_extract 3 3 base : word (Fin 1)) :
                                                                      word (Fin 2)) :
                                                                  word (Fin 3)),
                                                              word_concat
                                                                  (if s = 0 then n2w 0
                                                                    else if s = 1 then n2w 1 else n2w 2 :
                                                                    word (Fin 2))
                                                                  (word_concat
                                                                      (word_extract 2 0
                                                                          (n2w (Zreg2num (total_num2Zreg r1)) :
                                                                            word (Fin 4)) :
                                                                        word (Fin 3))
                                                                      base20 :
                                                                    word (Fin 6)) ::
                                                                APPEND (if base20 = n2w 4 then [n2w 36] else []) l)
                                                        else none :
                                                        Option (word (Fin 4) × List (word (Fin 8)))) with
                                                    | none => ([] : List (word (Fin 8)))
                                                    | some v1 =>
                                                      match v1 with
                                                      | (rex, strm) =>
                                                        let (prefixes, v) :=
                                                          let p := rex_prefix rex;
                                                          ((if 3 < r1 ∧ p = [] then [n2w 64] else p, n2w 0) :
                                                            List (word (Fin 8)) × word (Fin 8));
                                                        APPEND (APPEND prefixes [word_or v (n2w 136)]) strm with
                                                  | [] => x64_dec_fail
                                                  | v2 :: v3 => v2 :: v3) ∧
                                                x64_enc (Jump a) =
                                                    n2w 233 :: e_imm32 (word_add (i2w a) (n2w 18446744073709551611)) ∧
                                                  (x64_enc (JumpCmp cmp r1 (Reg r2) a) =
                                                      if is_test cmp then
                                                        match
                                                          APPEND
                                                            (APPEND
                                                              (APPEND
                                                                (rex_prefix
                                                                  (word_or
                                                                    (word_concat (n2w 0 : word (Fin 1))
                                                                      (word_concat
                                                                          (word_extract 3 3
                                                                              (n2w (Zreg2num (total_num2Zreg r2)) :
                                                                                word (Fin 4)) :
                                                                            word (Fin 1))
                                                                          (word_concat (n2w 0 : word (Fin 1))
                                                                              (word_extract 3 3
                                                                                  (n2w (Zreg2num (total_num2Zreg r1)) :
                                                                                    word (Fin 4)) :
                                                                                word (Fin 1)) :
                                                                            word (Fin 2)) :
                                                                        word (Fin 3)))
                                                                    (n2w 8)))
                                                                [n2w 133])
                                                              [word_concat (n2w 3 : word (Fin 2))
                                                                  (word_concat
                                                                      (word_extract 2 0
                                                                          (n2w (Zreg2num (total_num2Zreg r2)) :
                                                                            word (Fin 4)) :
                                                                        word (Fin 3))
                                                                      (word_extract 2 0
                                                                          (n2w (Zreg2num (total_num2Zreg r1)) :
                                                                            word (Fin 4)) :
                                                                        word (Fin 3)) :
                                                                    word (Fin 6))])
                                                            (if x64_cmp cmp = Zcond.Z_P then
                                                              let (s, l) :=
                                                                e_imm_8_32 (word_add (i2w a) (n2w 18446744073709551607));
                                                              if s = 1 then n2w 122 :: l
                                                              else if s = 4 then n2w 15 :: n2w 138 :: l else []
                                                            else
                                                              n2w 15 ::
                                                                word_or (n2w (Zcond2num (x64_cmp cmp))) (n2w 128) ::
                                                                  e_imm32
                                                                    (word_add (i2w a) (n2w 18446744073709551607))) with
                                                        | [] => x64_dec_fail
                                                        | v2 :: v3 => v2 :: v3
                                                      else
                                                        match
                                                          APPEND
                                                            (APPEND
                                                              (APPEND
                                                                (rex_prefix
                                                                  (word_or
                                                                    (word_concat (n2w 0 : word (Fin 1))
                                                                      (word_concat
                                                                          (word_extract 3 3
                                                                              (n2w (Zreg2num (total_num2Zreg r2)) :
                                                                                word (Fin 4)) :
                                                                            word (Fin 1))
                                                                          (word_concat (n2w 0 : word (Fin 1))
                                                                              (word_extract 3 3
                                                                                  (n2w (Zreg2num (total_num2Zreg r1)) :
                                                                                    word (Fin 4)) :
                                                                                word (Fin 1)) :
                                                                            word (Fin 2)) :
                                                                        word (Fin 3)))
                                                                    (n2w 8)))
                                                                [n2w 57])
                                                              [word_concat (n2w 3 : word (Fin 2))
                                                                  (word_concat
                                                                      (word_extract 2 0
                                                                          (n2w (Zreg2num (total_num2Zreg r2)) :
                                                                            word (Fin 4)) :
                                                                        word (Fin 3))
                                                                      (word_extract 2 0
                                                                          (n2w (Zreg2num (total_num2Zreg r1)) :
                                                                            word (Fin 4)) :
                                                                        word (Fin 3)) :
                                                                    word (Fin 6))])
                                                            (if x64_cmp cmp = Zcond.Z_P then
                                                              let (s, l) :=
                                                                e_imm_8_32 (word_add (i2w a) (n2w 18446744073709551607));
                                                              if s = 1 then n2w 122 :: l
                                                              else if s = 4 then n2w 15 :: n2w 138 :: l else []
                                                            else
                                                              n2w 15 ::
                                                                word_or (n2w (Zcond2num (x64_cmp cmp))) (n2w 128) ::
                                                                  e_imm32
                                                                    (word_add (i2w a) (n2w 18446744073709551607))) with
                                                        | [] => x64_dec_fail
                                                        | v2 :: v3 => v2 :: v3) ∧
                                                    (x64_enc (JumpCmp cmp r (Imm i) a) =
                                                        if is_test cmp then
                                                          match
                                                            APPEND
                                                              (if is_rax (Zrm.Zr (total_num2Zreg r)) then
                                                                e_rax_imm (Zsize.Z64, i2w i, n2w 168)
                                                              else
                                                                e_rm_imm
                                                                  (Zsize.Z64, Zrm.Zr (total_num2Zreg r), i2w i, n2w 0,
                                                                    n2w 246))
                                                              (if x64_cmp cmp = Zcond.Z_P then
                                                                let (s, l) :=
                                                                  e_imm_8_32
                                                                    (word_add (i2w a)
                                                                      (word_mul (word_2comp (n2w 1))
                                                                        (if r = 0 then n2w 12 else n2w 13)));
                                                                if s = 1 then n2w 122 :: l
                                                                else if s = 4 then n2w 15 :: n2w 138 :: l else []
                                                              else
                                                                n2w 15 ::
                                                                  word_or (n2w (Zcond2num (x64_cmp cmp))) (n2w 128) ::
                                                                    e_imm32
                                                                      (word_add (i2w a)
                                                                        (word_mul (word_2comp (n2w 1))
                                                                          (if r = 0 then n2w 12 else n2w 13)))) with
                                                          | [] => x64_dec_fail
                                                          | v2 :: v3 => v2 :: v3
                                                        else
                                                          match
                                                            APPEND
                                                              (if ¬e_imm8 (i2w i) = [] then
                                                                e_rm_imm8
                                                                  (Zsize.Z64, Zrm.Zr (total_num2Zreg r), i2w i, n2w 7,
                                                                    n2w 131)
                                                              else
                                                                if is_rax (Zrm.Zr (total_num2Zreg r)) then
                                                                  e_rax_imm (Zsize.Z64, i2w i, n2w 60)
                                                                else
                                                                  e_rm_imm
                                                                    (Zsize.Z64, Zrm.Zr (total_num2Zreg r), i2w i, n2w 7,
                                                                      n2w 128))
                                                              (if x64_cmp cmp = Zcond.Z_P then
                                                                let (s, l) :=
                                                                  e_imm_8_32
                                                                    (word_add (i2w a)
                                                                      (word_mul (word_2comp (n2w 1))
                                                                        (if
                                                                            word_le
                                                                                (n2w 18446744073709551488 : word (Fin 64))
                                                                                (i2w i) ∧
                                                                              word_le (i2w i : word (Fin 64))
                                                                                (n2w 127) then
                                                                          n2w 10
                                                                        else if r = 0 then n2w 12 else n2w 13)));
                                                                if s = 1 then n2w 122 :: l
                                                                else if s = 4 then n2w 15 :: n2w 138 :: l else []
                                                              else
                                                                n2w 15 ::
                                                                  word_or (n2w (Zcond2num (x64_cmp cmp))) (n2w 128) ::
                                                                    e_imm32
                                                                      (word_add (i2w a)
                                                                        (word_mul (word_2comp (n2w 1))
                                                                          (if
                                                                              word_le
                                                                                  (n2w 18446744073709551488 :
                                                                                    word (Fin 64))
                                                                                  (i2w i) ∧
                                                                                word_le (i2w i : word (Fin 64))
                                                                                  (n2w 127) then
                                                                            n2w 10
                                                                          else if r = 0 then n2w 12 else n2w 13)))) with
                                                          | [] => x64_dec_fail
                                                          | v2 :: v3 => v2 :: v3) ∧
                                                      x64_enc (Call v26) = x64_dec_fail ∧
                                                        x64_enc (JumpReg r) =
                                                            APPEND
                                                              (rex_prefix
                                                                (word_concat (n2w 0 : word (Fin 1))
                                                                  (word_concat (n2w 0 : word (Fin 1))
                                                                      (word_concat (n2w 0 : word (Fin 1))
                                                                          (word_extract 3 3
                                                                              (n2w (Zreg2num (total_num2Zreg r)) :
                                                                                word (Fin 4)) :
                                                                            word (Fin 1)) :
                                                                        word (Fin 2)) :
                                                                    word (Fin 3))))
                                                              [n2w 255,
                                                                word_concat (n2w 3 : word (Fin 2))
                                                                  (word_concat (n2w 4 : word (Fin 3))
                                                                      (word_extract 2 0
                                                                          (n2w (Zreg2num (total_num2Zreg r)) :
                                                                            word (Fin 4)) :
                                                                        word (Fin 3)) :
                                                                    word (Fin 6))] ∧
                                                          x64_enc (Loc r i) =
                                                              word_concat (n2w 4 : word (Fin 4))
                                                                  (word_or
                                                                      (word_concat (n2w 0 : word (Fin 1))
                                                                        (word_concat
                                                                            (word_extract 3 3
                                                                                (n2w (Zreg2num (total_num2Zreg r)) :
                                                                                  word (Fin 4)) :
                                                                              word (Fin 1))
                                                                            (n2w 0 : word (Fin 2)) :
                                                                          word (Fin 3)))
                                                                      (n2w 8) :
                                                                    word (Fin 4)) ::
                                                                n2w 141 ::
                                                                  word_concat (n2w 0 : word (Fin 2))
                                                                      (word_concat
                                                                          (word_extract 2 0
                                                                              (n2w (Zreg2num (total_num2Zreg r)) :
                                                                                word (Fin 4)) :
                                                                            word (Fin 3))
                                                                          (n2w 5 : word (Fin 3)) :
                                                                        word (Fin 6)) ::
                                                                    e_imm32
                                                                      (word_add (i2w i) (n2w 18446744073709551609)) ∧
                                                            x64_enc (Inst (FP (FPLess n d1 d2))) =
                                                                n2w 102 ::
                                                                  n2w 15 ::
                                                                    n2w 47 ::
                                                                      word_concat (n2w 3 : word (Fin 2))
                                                                          (word_concat
                                                                              (word_extract 2 0
                                                                                  (w2w (n2w d1 : word (Fin 3)) :
                                                                                    word (Fin 4)) :
                                                                                word (Fin 3))
                                                                              (word_extract 2 0
                                                                                  (n2w (d2 % (8 : Nat)) : word (Fin 4)) :
                                                                                word (Fin 3)) :
                                                                            word (Fin 6)) ::
                                                                        APPEND
                                                                          (APPEND
                                                                            (APPEND
                                                                              (rex_prefix
                                                                                (word_and (n2w 7)
                                                                                  (if
                                                                                      word_bit 3
                                                                                        (n2w
                                                                                            (Zreg2num
                                                                                              (total_num2Zreg n)) :
                                                                                          word (Fin 4)) then
                                                                                    n2w 1
                                                                                  else n2w 0)))
                                                                              [word_concat (n2w 11 : word (Fin 4))
                                                                                  (word_concat (n2w 1 : word (Fin 1))
                                                                                      (word_extract 2 0
                                                                                          (n2w
                                                                                              (Zreg2num
                                                                                                (total_num2Zreg n)) :
                                                                                            word (Fin 4)) :
                                                                                        word (Fin 3)) :
                                                                                    word (Fin 4))])
                                                                            [n2w 0, n2w 0, n2w 0, n2w 0])
                                                                          (n2w 122 ::
                                                                            n2w 4 ::
                                                                              APPEND
                                                                                (APPEND
                                                                                  (APPEND
                                                                                    (if
                                                                                        rex_prefix
                                                                                            (word_concat
                                                                                              (n2w 0 : word (Fin 1))
                                                                                              (word_concat
                                                                                                  (n2w 0 : word (Fin 1))
                                                                                                  (word_concat
                                                                                                      (n2w 0 :
                                                                                                        word (Fin 1))
                                                                                                      (word_extract 3 3
                                                                                                          (n2w
                                                                                                              (Zreg2num
                                                                                                                (total_num2Zreg
                                                                                                                  n)) :
                                                                                                            word
                                                                                                              (Fin 4)) :
                                                                                                        word (Fin 1)) :
                                                                                                    word (Fin 2)) :
                                                                                                word (Fin 3))) =
                                                                                          [] then
                                                                                      [n2w 64]
                                                                                    else
                                                                                      rex_prefix
                                                                                        (word_concat
                                                                                          (n2w 0 : word (Fin 1))
                                                                                          (word_concat
                                                                                              (n2w 0 : word (Fin 1))
                                                                                              (word_concat
                                                                                                  (n2w 0 : word (Fin 1))
                                                                                                  (word_extract 3 3
                                                                                                      (n2w
                                                                                                          (Zreg2num
                                                                                                            (total_num2Zreg
                                                                                                              n)) :
                                                                                                        word (Fin 4)) :
                                                                                                    word (Fin 1)) :
                                                                                                word (Fin 2)) :
                                                                                            word (Fin 3))))
                                                                                    [n2w 15])
                                                                                  [n2w 146])
                                                                                [word_concat (n2w 3 : word (Fin 2))
                                                                                    (word_concat (n2w 0 : word (Fin 3))
                                                                                        (word_extract 2 0
                                                                                            (n2w
                                                                                                (Zreg2num
                                                                                                  (total_num2Zreg n)) :
                                                                                              word (Fin 4)) :
                                                                                          word (Fin 3)) :
                                                                                      word (Fin 6))]) ∧
                                                              x64_enc (Inst (FP (FPLessEqual n d1 d2))) =
                                                                  n2w 102 ::
                                                                    n2w 15 ::
                                                                      n2w 47 ::
                                                                        word_concat (n2w 3 : word (Fin 2))
                                                                            (word_concat
                                                                                (word_extract 2 0
                                                                                    (w2w (n2w d1 : word (Fin 3)) :
                                                                                      word (Fin 4)) :
                                                                                  word (Fin 3))
                                                                                (word_extract 2 0
                                                                                    (n2w (d2 % (8 : Nat)) :
                                                                                      word (Fin 4)) :
                                                                                  word (Fin 3)) :
                                                                              word (Fin 6)) ::
                                                                          APPEND
                                                                            (APPEND
                                                                              (APPEND
                                                                                (rex_prefix
                                                                                  (word_and (n2w 7)
                                                                                    (if
                                                                                        word_bit 3
                                                                                          (n2w
                                                                                              (Zreg2num
                                                                                                (total_num2Zreg n)) :
                                                                                            word (Fin 4)) then
                                                                                      n2w 1
                                                                                    else n2w 0)))
                                                                                [word_concat (n2w 11 : word (Fin 4))
                                                                                    (word_concat (n2w 1 : word (Fin 1))
                                                                                        (word_extract 2 0
                                                                                            (n2w
                                                                                                (Zreg2num
                                                                                                  (total_num2Zreg n)) :
                                                                                              word (Fin 4)) :
                                                                                          word (Fin 3)) :
                                                                                      word (Fin 4))])
                                                                              [n2w 0, n2w 0, n2w 0, n2w 0])
                                                                            (n2w 122 ::
                                                                              n2w 4 ::
                                                                                APPEND
                                                                                  (APPEND
                                                                                    (APPEND
                                                                                      (if
                                                                                          rex_prefix
                                                                                              (word_concat
                                                                                                (n2w 0 : word (Fin 1))
                                                                                                (word_concat
                                                                                                    (n2w 0 : word (Fin 1))
                                                                                                    (word_concat
                                                                                                        (n2w 0 :
                                                                                                          word (Fin 1))
                                                                                                        (word_extract 3 3
                                                                                                            (n2w
                                                                                                                (Zreg2num
                                                                                                                  (total_num2Zreg
                                                                                                                    n)) :
                                                                                                              word
                                                                                                                (Fin 4)) :
                                                                                                          word (Fin 1)) :
                                                                                                      word (Fin 2)) :
                                                                                                  word (Fin 3))) =
                                                                                            [] then
                                                                                        [n2w 64]
                                                                                      else
                                                                                        rex_prefix
                                                                                          (word_concat
                                                                                            (n2w 0 : word (Fin 1))
                                                                                            (word_concat
                                                                                                (n2w 0 : word (Fin 1))
                                                                                                (word_concat
                                                                                                    (n2w 0 : word (Fin 1))
                                                                                                    (word_extract 3 3
                                                                                                        (n2w
                                                                                                            (Zreg2num
                                                                                                              (total_num2Zreg
                                                                                                                n)) :
                                                                                                          word (Fin 4)) :
                                                                                                      word (Fin 1)) :
                                                                                                  word (Fin 2)) :
                                                                                              word (Fin 3))))
                                                                                      [n2w 15])
                                                                                    [n2w 150])
                                                                                  [word_concat (n2w 3 : word (Fin 2))
                                                                                      (word_concat (n2w 0 : word (Fin 3))
                                                                                          (word_extract 2 0
                                                                                              (n2w
                                                                                                  (Zreg2num
                                                                                                    (total_num2Zreg n)) :
                                                                                                word (Fin 4)) :
                                                                                            word (Fin 3)) :
                                                                                        word (Fin 6))]) ∧
                                                                x64_enc (Inst (FP (FPEqual n d1 d2))) =
                                                                    n2w 102 ::
                                                                      n2w 15 ::
                                                                        n2w 47 ::
                                                                          word_concat (n2w 3 : word (Fin 2))
                                                                              (word_concat
                                                                                  (word_extract 2 0
                                                                                      (w2w (n2w d1 : word (Fin 3)) :
                                                                                        word (Fin 4)) :
                                                                                    word (Fin 3))
                                                                                  (word_extract 2 0
                                                                                      (n2w (d2 % (8 : Nat)) :
                                                                                        word (Fin 4)) :
                                                                                    word (Fin 3)) :
                                                                                word (Fin 6)) ::
                                                                            APPEND
                                                                              (APPEND
                                                                                (APPEND
                                                                                  (rex_prefix
                                                                                    (word_and (n2w 7)
                                                                                      (if
                                                                                          word_bit 3
                                                                                            (n2w
                                                                                                (Zreg2num
                                                                                                  (total_num2Zreg n)) :
                                                                                              word (Fin 4)) then
                                                                                        n2w 1
                                                                                      else n2w 0)))
                                                                                  [word_concat (n2w 11 : word (Fin 4))
                                                                                      (word_concat (n2w 1 : word (Fin 1))
                                                                                          (word_extract 2 0
                                                                                              (n2w
                                                                                                  (Zreg2num
                                                                                                    (total_num2Zreg n)) :
                                                                                                word (Fin 4)) :
                                                                                            word (Fin 3)) :
                                                                                        word (Fin 4))])
                                                                                [n2w 0, n2w 0, n2w 0, n2w 0])
                                                                              (n2w 122 ::
                                                                                n2w 4 ::
                                                                                  APPEND
                                                                                    (APPEND
                                                                                      (APPEND
                                                                                        (if
                                                                                            rex_prefix
                                                                                                (word_concat
                                                                                                  (n2w 0 : word (Fin 1))
                                                                                                  (word_concat
                                                                                                      (n2w 0 :
                                                                                                        word (Fin 1))
                                                                                                      (word_concat
                                                                                                          (n2w 0 :
                                                                                                            word (Fin 1))
                                                                                                          (word_extract 3
                                                                                                              3
                                                                                                              (n2w
                                                                                                                  (Zreg2num
                                                                                                                    (total_num2Zreg
                                                                                                                      n)) :
                                                                                                                word
                                                                                                                  (Fin
                                                                                                                    4)) :
                                                                                                            word
                                                                                                              (Fin 1)) :
                                                                                                        word (Fin 2)) :
                                                                                                    word (Fin 3))) =
                                                                                              [] then
                                                                                          [n2w 64]
                                                                                        else
                                                                                          rex_prefix
                                                                                            (word_concat
                                                                                              (n2w 0 : word (Fin 1))
                                                                                              (word_concat
                                                                                                  (n2w 0 : word (Fin 1))
                                                                                                  (word_concat
                                                                                                      (n2w 0 :
                                                                                                        word (Fin 1))
                                                                                                      (word_extract 3 3
                                                                                                          (n2w
                                                                                                              (Zreg2num
                                                                                                                (total_num2Zreg
                                                                                                                  n)) :
                                                                                                            word
                                                                                                              (Fin 4)) :
                                                                                                        word (Fin 1)) :
                                                                                                    word (Fin 2)) :
                                                                                                word (Fin 3))))
                                                                                        [n2w 15])
                                                                                      [n2w 148])
                                                                                    [word_concat (n2w 3 : word (Fin 2))
                                                                                        (word_concat
                                                                                            (n2w 0 : word (Fin 3))
                                                                                            (word_extract 2 0
                                                                                                (n2w
                                                                                                    (Zreg2num
                                                                                                      (total_num2Zreg
                                                                                                        n)) :
                                                                                                  word (Fin 4)) :
                                                                                              word (Fin 3)) :
                                                                                          word (Fin 6))]) ∧
                                                                  x64_enc (Inst (FP (FPMov d1 d2))) =
                                                                      [n2w 242, n2w 15, n2w 16,
                                                                        word_concat (n2w 3 : word (Fin 2))
                                                                          (word_concat
                                                                              (word_extract 2 0
                                                                                  (w2w (n2w d1 : word (Fin 3)) :
                                                                                    word (Fin 4)) :
                                                                                word (Fin 3))
                                                                              (word_extract 2 0
                                                                                  (n2w (d2 % (8 : Nat)) : word (Fin 4)) :
                                                                                word (Fin 3)) :
                                                                            word (Fin 6))] ∧
                                                                    x64_enc (Inst (FP (FPAbs d1 d2))) =
                                                                        [n2w 102, n2w 15, n2w 56, n2w 41,
                                                                          word_concat (n2w 3 : word (Fin 2))
                                                                            (word_concat
                                                                                (word_extract 2 0
                                                                                    (w2w (n2w d1 : word (Fin 3)) :
                                                                                      word (Fin 4)) :
                                                                                  word (Fin 3))
                                                                                (word_extract 2 0
                                                                                    (n2w (d1 % (8 : Nat)) :
                                                                                      word (Fin 4)) :
                                                                                  word (Fin 3)) :
                                                                              word (Fin 6)),
                                                                          n2w 102, n2w 15, n2w 115,
                                                                          word_concat (n2w 3 : word (Fin 2))
                                                                            (word_concat (n2w 2 : word (Fin 3))
                                                                                (word_extract 2 0
                                                                                    (n2w (d1 % (8 : Nat)) :
                                                                                      word (Fin 4)) :
                                                                                  word (Fin 3)) :
                                                                              word (Fin 6)),
                                                                          n2w 1, n2w 102, n2w 15, n2w 84,
                                                                          word_concat (n2w 3 : word (Fin 2))
                                                                            (word_concat
                                                                                (word_extract 2 0
                                                                                    (w2w (n2w d1 : word (Fin 3)) :
                                                                                      word (Fin 4)) :
                                                                                  word (Fin 3))
                                                                                (word_extract 2 0
                                                                                    (n2w (d2 % (8 : Nat)) :
                                                                                      word (Fin 4)) :
                                                                                  word (Fin 3)) :
                                                                              word (Fin 6))] ∧
                                                                      x64_enc (Inst (FP (FPNeg d1 d2))) =
                                                                          [n2w 102, n2w 15, n2w 56, n2w 41,
                                                                            word_concat (n2w 3 : word (Fin 2))
                                                                              (word_concat
                                                                                  (word_extract 2 0
                                                                                      (w2w (n2w d1 : word (Fin 3)) :
                                                                                        word (Fin 4)) :
                                                                                    word (Fin 3))
                                                                                  (word_extract 2 0
                                                                                      (n2w (d1 % (8 : Nat)) :
                                                                                        word (Fin 4)) :
                                                                                    word (Fin 3)) :
                                                                                word (Fin 6)),
                                                                            n2w 102, n2w 15, n2w 115,
                                                                            word_concat (n2w 3 : word (Fin 2))
                                                                              (word_concat (n2w 6 : word (Fin 3))
                                                                                  (word_extract 2 0
                                                                                      (n2w (d1 % (8 : Nat)) :
                                                                                        word (Fin 4)) :
                                                                                    word (Fin 3)) :
                                                                                word (Fin 6)),
                                                                            n2w 63, n2w 102, n2w 15, n2w 87,
                                                                            word_concat (n2w 3 : word (Fin 2))
                                                                              (word_concat
                                                                                  (word_extract 2 0
                                                                                      (w2w (n2w d1 : word (Fin 3)) :
                                                                                        word (Fin 4)) :
                                                                                    word (Fin 3))
                                                                                  (word_extract 2 0
                                                                                      (n2w (d2 % (8 : Nat)) :
                                                                                        word (Fin 4)) :
                                                                                    word (Fin 3)) :
                                                                                word (Fin 6))] ∧
                                                                        x64_enc (Inst (FP (FPSqrt d1 d2))) =
                                                                            [n2w 242, n2w 15, n2w 81,
                                                                              word_concat (n2w 3 : word (Fin 2))
                                                                                (word_concat
                                                                                    (word_extract 2 0
                                                                                        (w2w (n2w d1 : word (Fin 3)) :
                                                                                          word (Fin 4)) :
                                                                                      word (Fin 3))
                                                                                    (word_extract 2 0
                                                                                        (n2w (d2 % (8 : Nat)) :
                                                                                          word (Fin 4)) :
                                                                                      word (Fin 3)) :
                                                                                  word (Fin 6)),
                                                                              n2w 102, n2w 15, n2w 47,
                                                                              word_concat (n2w 3 : word (Fin 2))
                                                                                (word_concat
                                                                                    (word_extract 2 0
                                                                                        (w2w (n2w d1 : word (Fin 3)) :
                                                                                          word (Fin 4)) :
                                                                                      word (Fin 3))
                                                                                    (word_extract 2 0
                                                                                        (n2w (d1 % (8 : Nat)) :
                                                                                          word (Fin 4)) :
                                                                                      word (Fin 3)) :
                                                                                  word (Fin 6)),
                                                                              n2w 15, n2w 139, n2w 5, n2w 0, n2w 0, n2w 0,
                                                                              n2w 102, n2w 15, n2w 56, n2w 41,
                                                                              word_concat (n2w 3 : word (Fin 2))
                                                                                (word_concat
                                                                                    (word_extract 2 0
                                                                                        (w2w (n2w d1 : word (Fin 3)) :
                                                                                          word (Fin 4)) :
                                                                                      word (Fin 3))
                                                                                    (word_extract 2 0
                                                                                        (n2w (d1 % (8 : Nat)) :
                                                                                          word (Fin 4)) :
                                                                                      word (Fin 3)) :
                                                                                  word (Fin 6))] ∧
                                                                          x64_enc (Inst (FP (FPAdd d1 v19 d2))) =
                                                                              [n2w 242, n2w 15, n2w 88,
                                                                                word_concat (n2w 3 : word (Fin 2))
                                                                                  (word_concat
                                                                                      (word_extract 2 0
                                                                                          (w2w (n2w d1 : word (Fin 3)) :
                                                                                            word (Fin 4)) :
                                                                                        word (Fin 3))
                                                                                      (word_extract 2 0
                                                                                          (n2w (d2 % (8 : Nat)) :
                                                                                            word (Fin 4)) :
                                                                                        word (Fin 3)) :
                                                                                    word (Fin 6)),
                                                                                n2w 102, n2w 15, n2w 47,
                                                                                word_concat (n2w 3 : word (Fin 2))
                                                                                  (word_concat
                                                                                      (word_extract 2 0
                                                                                          (w2w (n2w d1 : word (Fin 3)) :
                                                                                            word (Fin 4)) :
                                                                                        word (Fin 3))
                                                                                      (word_extract 2 0
                                                                                          (n2w (d1 % (8 : Nat)) :
                                                                                            word (Fin 4)) :
                                                                                        word (Fin 3)) :
                                                                                    word (Fin 6)),
                                                                                n2w 15, n2w 139, n2w 5, n2w 0, n2w 0,
                                                                                n2w 0, n2w 102, n2w 15, n2w 56, n2w 41,
                                                                                word_concat (n2w 3 : word (Fin 2))
                                                                                  (word_concat
                                                                                      (word_extract 2 0
                                                                                          (w2w (n2w d1 : word (Fin 3)) :
                                                                                            word (Fin 4)) :
                                                                                        word (Fin 3))
                                                                                      (word_extract 2 0
                                                                                          (n2w (d1 % (8 : Nat)) :
                                                                                            word (Fin 4)) :
                                                                                        word (Fin 3)) :
                                                                                    word (Fin 6))] ∧
                                                                            x64_enc (Inst (FP (FPSub d1 v20 d2))) =
                                                                                [n2w 242, n2w 15, n2w 92,
                                                                                  word_concat (n2w 3 : word (Fin 2))
                                                                                    (word_concat
                                                                                        (word_extract 2 0
                                                                                            (w2w (n2w d1 : word (Fin 3)) :
                                                                                              word (Fin 4)) :
                                                                                          word (Fin 3))
                                                                                        (word_extract 2 0
                                                                                            (n2w (d2 % (8 : Nat)) :
                                                                                              word (Fin 4)) :
                                                                                          word (Fin 3)) :
                                                                                      word (Fin 6)),
                                                                                  n2w 102, n2w 15, n2w 47,
                                                                                  word_concat (n2w 3 : word (Fin 2))
                                                                                    (word_concat
                                                                                        (word_extract 2 0
                                                                                            (w2w (n2w d1 : word (Fin 3)) :
                                                                                              word (Fin 4)) :
                                                                                          word (Fin 3))
                                                                                        (word_extract 2 0
                                                                                            (n2w (d1 % (8 : Nat)) :
                                                                                              word (Fin 4)) :
                                                                                          word (Fin 3)) :
                                                                                      word (Fin 6)),
                                                                                  n2w 15, n2w 139, n2w 5, n2w 0, n2w 0,
                                                                                  n2w 0, n2w 102, n2w 15, n2w 56, n2w 41,
                                                                                  word_concat (n2w 3 : word (Fin 2))
                                                                                    (word_concat
                                                                                        (word_extract 2 0
                                                                                            (w2w (n2w d1 : word (Fin 3)) :
                                                                                              word (Fin 4)) :
                                                                                          word (Fin 3))
                                                                                        (word_extract 2 0
                                                                                            (n2w (d1 % (8 : Nat)) :
                                                                                              word (Fin 4)) :
                                                                                          word (Fin 3)) :
                                                                                      word (Fin 6))] ∧
                                                                              x64_enc (Inst (FP (FPMul d1 v21 d2))) =
                                                                                  [n2w 242, n2w 15, n2w 89,
                                                                                    word_concat (n2w 3 : word (Fin 2))
                                                                                      (word_concat
                                                                                          (word_extract 2 0
                                                                                              (w2w
                                                                                                  (n2w d1 :
                                                                                                    word (Fin 3)) :
                                                                                                word (Fin 4)) :
                                                                                            word (Fin 3))
                                                                                          (word_extract 2 0
                                                                                              (n2w (d2 % (8 : Nat)) :
                                                                                                word (Fin 4)) :
                                                                                            word (Fin 3)) :
                                                                                        word (Fin 6)),
                                                                                    n2w 102, n2w 15, n2w 47,
                                                                                    word_concat (n2w 3 : word (Fin 2))
                                                                                      (word_concat
                                                                                          (word_extract 2 0
                                                                                              (w2w
                                                                                                  (n2w d1 :
                                                                                                    word (Fin 3)) :
                                                                                                word (Fin 4)) :
                                                                                            word (Fin 3))
                                                                                          (word_extract 2 0
                                                                                              (n2w (d1 % (8 : Nat)) :
                                                                                                word (Fin 4)) :
                                                                                            word (Fin 3)) :
                                                                                        word (Fin 6)),
                                                                                    n2w 15, n2w 139, n2w 5, n2w 0, n2w 0,
                                                                                    n2w 0, n2w 102, n2w 15, n2w 56,
                                                                                    n2w 41,
                                                                                    word_concat (n2w 3 : word (Fin 2))
                                                                                      (word_concat
                                                                                          (word_extract 2 0
                                                                                              (w2w
                                                                                                  (n2w d1 :
                                                                                                    word (Fin 3)) :
                                                                                                word (Fin 4)) :
                                                                                            word (Fin 3))
                                                                                          (word_extract 2 0
                                                                                              (n2w (d1 % (8 : Nat)) :
                                                                                                word (Fin 4)) :
                                                                                            word (Fin 3)) :
                                                                                        word (Fin 6))] ∧
                                                                                x64_enc (Inst (FP (FPDiv d1 v22 d2))) =
                                                                                    [n2w 242, n2w 15, n2w 94,
                                                                                      word_concat (n2w 3 : word (Fin 2))
                                                                                        (word_concat
                                                                                            (word_extract 2 0
                                                                                                (w2w
                                                                                                    (n2w d1 :
                                                                                                      word (Fin 3)) :
                                                                                                  word (Fin 4)) :
                                                                                              word (Fin 3))
                                                                                            (word_extract 2 0
                                                                                                (n2w (d2 % (8 : Nat)) :
                                                                                                  word (Fin 4)) :
                                                                                              word (Fin 3)) :
                                                                                          word (Fin 6)),
                                                                                      n2w 102, n2w 15, n2w 47,
                                                                                      word_concat (n2w 3 : word (Fin 2))
                                                                                        (word_concat
                                                                                            (word_extract 2 0
                                                                                                (w2w
                                                                                                    (n2w d1 :
                                                                                                      word (Fin 3)) :
                                                                                                  word (Fin 4)) :
                                                                                              word (Fin 3))
                                                                                            (word_extract 2 0
                                                                                                (n2w (d1 % (8 : Nat)) :
                                                                                                  word (Fin 4)) :
                                                                                              word (Fin 3)) :
                                                                                          word (Fin 6)),
                                                                                      n2w 15, n2w 139, n2w 5, n2w 0,
                                                                                      n2w 0, n2w 0, n2w 102, n2w 15,
                                                                                      n2w 56, n2w 41,
                                                                                      word_concat (n2w 3 : word (Fin 2))
                                                                                        (word_concat
                                                                                            (word_extract 2 0
                                                                                                (w2w
                                                                                                    (n2w d1 :
                                                                                                      word (Fin 3)) :
                                                                                                  word (Fin 4)) :
                                                                                              word (Fin 3))
                                                                                            (word_extract 2 0
                                                                                                (n2w (d1 % (8 : Nat)) :
                                                                                                  word (Fin 4)) :
                                                                                              word (Fin 3)) :
                                                                                          word (Fin 6))] ∧
                                                                                  x64_enc
                                                                                        (Inst (FP (FPFma v23 v24 v25))) =
                                                                                      [n2w 144] ∧
                                                                                    x64_enc
                                                                                          (Inst
                                                                                            (FP (FPMovToReg r1 r2 d))) =
                                                                                        [n2w 102,
                                                                                          word_concat
                                                                                            (n2w 4 : word (Fin 4))
                                                                                            (word_or
                                                                                                (word_concat
                                                                                                  (n2w 0 : word (Fin 1))
                                                                                                  (word_concat
                                                                                                      (n2w 0 :
                                                                                                        word (Fin 1))
                                                                                                      (word_concat
                                                                                                          (n2w 0 :
                                                                                                            word (Fin 1))
                                                                                                          (word_extract 3
                                                                                                              3
                                                                                                              (n2w
                                                                                                                  (Zreg2num
                                                                                                                    (total_num2Zreg
                                                                                                                      r1)) :
                                                                                                                word
                                                                                                                  (Fin
                                                                                                                    4)) :
                                                                                                            word
                                                                                                              (Fin 1)) :
                                                                                                        word (Fin 2)) :
                                                                                                    word (Fin 3)))
                                                                                                (n2w 8) :
                                                                                              word (Fin 4)),
                                                                                          n2w 15, n2w 126,
                                                                                          word_concat
                                                                                            (n2w 3 : word (Fin 2))
                                                                                            (word_concat
                                                                                                (word_extract 2 0
                                                                                                    (w2w
                                                                                                        (n2w d :
                                                                                                          word (Fin 3)) :
                                                                                                      word (Fin 4)) :
                                                                                                  word (Fin 3))
                                                                                                (word_extract 2 0
                                                                                                    (n2w
                                                                                                        (Zreg2num
                                                                                                          (total_num2Zreg
                                                                                                            r1)) :
                                                                                                      word (Fin 4)) :
                                                                                                  word (Fin 3)) :
                                                                                              word (Fin 6))] ∧
                                                                                      x64_enc
                                                                                            (Inst
                                                                                              (FP
                                                                                                (FPMovFromReg d r1 r2))) =
                                                                                          [n2w 102,
                                                                                            word_concat
                                                                                              (n2w 4 : word (Fin 4))
                                                                                              (word_or
                                                                                                  (word_concat
                                                                                                    (n2w 0 : word (Fin 1))
                                                                                                    (word_concat
                                                                                                        (n2w 0 :
                                                                                                          word (Fin 1))
                                                                                                        (word_concat
                                                                                                            (n2w 0 :
                                                                                                              word
                                                                                                                (Fin 1))
                                                                                                            (word_extract
                                                                                                                3 3
                                                                                                                (n2w
                                                                                                                    (Zreg2num
                                                                                                                      (total_num2Zreg
                                                                                                                        r1)) :
                                                                                                                  word
                                                                                                                    (Fin
                                                                                                                      4)) :
                                                                                                              word
                                                                                                                (Fin 1)) :
                                                                                                          word (Fin 2)) :
                                                                                                      word (Fin 3)))
                                                                                                  (n2w 8) :
                                                                                                word (Fin 4)),
                                                                                            n2w 15, n2w 110,
                                                                                            word_concat
                                                                                              (n2w 3 : word (Fin 2))
                                                                                              (word_concat
                                                                                                  (word_extract 2 0
                                                                                                      (w2w
                                                                                                          (n2w d :
                                                                                                            word
                                                                                                              (Fin 3)) :
                                                                                                        word (Fin 4)) :
                                                                                                    word (Fin 3))
                                                                                                  (word_extract 2 0
                                                                                                      (n2w
                                                                                                          (Zreg2num
                                                                                                            (total_num2Zreg
                                                                                                              r1)) :
                                                                                                        word (Fin 4)) :
                                                                                                    word (Fin 3)) :
                                                                                                word (Fin 6))] ∧
                                                                                        x64_enc
                                                                                              (Inst
                                                                                                (FP (FPToInt d1 d2))) =
                                                                                            [n2w 242, n2w 15, n2w 230,
                                                                                              word_concat
                                                                                                (n2w 3 : word (Fin 2))
                                                                                                (word_concat
                                                                                                    (word_extract 2 0
                                                                                                        (w2w
                                                                                                            (n2w d1 :
                                                                                                              word
                                                                                                                (Fin 3)) :
                                                                                                          word (Fin 4)) :
                                                                                                      word (Fin 3))
                                                                                                    (word_extract 2 0
                                                                                                        (n2w
                                                                                                            (d2 %
                                                                                                              (8 : Nat)) :
                                                                                                          word (Fin 4)) :
                                                                                                      word (Fin 3)) :
                                                                                                  word (Fin 6)),
                                                                                              n2w 102, n2w 15, n2w 115,
                                                                                              word_concat
                                                                                                (n2w 3 : word (Fin 2))
                                                                                                (word_concat
                                                                                                    (n2w 7 : word (Fin 3))
                                                                                                    (word_extract 2 0
                                                                                                        (n2w
                                                                                                            (d1 %
                                                                                                              (8 : Nat)) :
                                                                                                          word (Fin 4)) :
                                                                                                      word (Fin 3)) :
                                                                                                  word (Fin 6)),
                                                                                              n2w 12, n2w 102, n2w 15,
                                                                                              n2w 115,
                                                                                              word_concat
                                                                                                (n2w 3 : word (Fin 2))
                                                                                                (word_concat
                                                                                                    (n2w 3 : word (Fin 3))
                                                                                                    (word_extract 2 0
                                                                                                        (n2w
                                                                                                            (d1 %
                                                                                                              (8 : Nat)) :
                                                                                                          word (Fin 4)) :
                                                                                                      word (Fin 3)) :
                                                                                                  word (Fin 6)),
                                                                                              n2w 12] ∧
                                                                                          x64_enc
                                                                                              (Inst
                                                                                                (FP (FPFromInt d1 d2))) =
                                                                                            [n2w 243, n2w 15, n2w 230,
                                                                                              word_concat
                                                                                                (n2w 3 : word (Fin 2))
                                                                                                (word_concat
                                                                                                    (word_extract 2 0
                                                                                                        (w2w
                                                                                                            (n2w d1 :
                                                                                                              word
                                                                                                                (Fin 3)) :
                                                                                                          word (Fin 4)) :
                                                                                                      word (Fin 3))
                                                                                                    (word_extract 2 0
                                                                                                        (n2w
                                                                                                            (d2 %
                                                                                                              (8 : Nat)) :
                                                                                                          word (Fin 4)) :
                                                                                                      word (Fin 3)) :
                                                                                                  word (Fin 6))] := by replayed_by_kernel

end x64_eval_encode
