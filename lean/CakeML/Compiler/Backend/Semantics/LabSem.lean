import CakeML.Compiler.Backend.Semantics.TargetSem

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace labSem
open HOL
open asm (AddCarry AddOverflow Addr Arith Binop Const FP FPAbs FPAdd FPDiv FPEqual FPFma FPFromInt FPLess FPLessEqual FPMov FPMovFromReg FPMovToReg FPMul FPNeg FPSqrt FPSub FPToInt IDiv IMul Imm Load Load16 Load32 Load8 LongDiv LongMul Mem Reg Shift Skip Store Store16 Store32 Store8 SubOverflow Xor arith asm binop cmp fp inst memop)
open asmSem (word_shift)
open ast (exp shift)
open backend_common (metadata)
open ffi (Diverge ExtCall FFI_final FFI_outcome FFI_return Fail MappedRead MappedWrite Resource_limit_hit SharedMem Success Terminate behaviour call_FFI ffi_result ffi_state ffiname final_event io_event outcome shmem_op)
open fpSem (fix_NaN fpfma)
open labLang (Asm Lab LabAsm Label Section asm_or_shmem asm_with_lab lab line sec)
open misc (read_bytearray shift_seq)
open mlstring (mlstring)
open semanticPrimitives (Closure Conv Env Litv Recclosure Vectorv sem_env stamp v)
open targetSem (get_reg_value machine_result)
open wordSem (Word buffer code_buffer_install mem_load_32 mem_load_byte_aux mem_store_32 mem_store_byte_aux word_cmp word_loc write_bytearray)

/- HOL4: (is_Label (Label v0 v1 v2) ⇔ T) ∧ (is_Label (Asm v6 v7 v8) ⇔ F) ∧ (is_Label (LabAsm v9 v10 v11 v12) ⇔ F) -/
def is_Label : line → Prop
  | Label v0 v1 v2 => True
  | Asm v6 v7 v8 => False
  | LabAsm v9 v10 v11 v12 => False

/- HOL4: (∀pos. asm_fetch_aux pos [] = NONE) ∧ (∀xs pos md k. asm_fetch_aux pos (Section k [] md::xs) = asm_fetch_aux pos xs) ∧
  ∀ys y xs pos md k.
    asm_fetch_aux pos (Section k (y::ys) md::xs) =
    if is_Label y then asm_fetch_aux pos (Section k ys md::xs)
    else if pos = 0 then SOME y
    else asm_fetch_aux (pos − 1) (Section k ys md::xs) -/
def asm_fetch_aux : Nat → List sec → Option line
  | pos, [] => none
  | pos, Section k [] md :: xs => asm_fetch_aux pos xs
  | pos, Section k (y :: ys) md :: xs =>
    if is_Label y then asm_fetch_aux pos (Section k ys md :: xs)
    else if pos = 0 then some y else asm_fetch_aux (pos - 1) (Section k ys md :: xs)

structure state (α γ ffi : Type) where
  regs : Nat → word_loc α
  fp_regs : Nat → word (Fin 64)
  mem : word α → word_loc α
  mem_domain : word α → Prop
  shared_mem_domain : word α → Prop
  pc : Nat
  be : Prop
  ffi : ffi_state ffi
  io_regs : Nat → ffiname → Nat → Option (word α)
  cc_regs : Nat → Nat → Option (word α)
  io_fp_regs : Nat → Nat → word (Fin 64)
  cc_fp_regs : Nat → Nat → word (Fin 64)
  code : List sec
  compile : γ → List sec → Option (List (word (Fin 8)) × γ)
  compile_oracle : Nat → γ × List sec
  code_buffer : buffer α (Fin 8)
  clock : Nat
  failed : Prop
  ptr_reg : Nat
  len_reg : Nat
  ptr2_reg : Nat
  len2_reg : Nat
  link_reg : Nat

/- HOL4: ∀s. asm_fetch s = asm_fetch_aux s.pc s.code -/
def asm_fetch {α β γ : Type} (s : state α β γ) : Option line := asm_fetch_aux (state.pc s) (state.code s)

/- HOL4: ∀pc s. upd_pc pc s = s with pc := pc -/
def upd_pc {α β γ : Type} (pc : Nat) (s : state α β γ) : state α β γ := { s with pc := pc }

/- HOL4: ∀r w s. upd_reg r w s = s with regs := s.regs⦇r ↦ w⦈ -/
def upd_reg {α β γ : Type} (r : Nat) (w : word_loc α) (s : state α β γ) : state α β γ :=
  { s with regs := UPDATE r w (state.regs s) }

/- HOL4: ∀a w s. upd_mem a w s = s with mem := s.mem⦇a ↦ w⦈ -/
def upd_mem {α β γ : Type} (a : word α) (w : word_loc α) (s : state α β γ) : state α β γ :=
  { s with mem := UPDATE a w (state.mem s) }

/- HOL4: ∀b s. assert b s = s with failed := (¬b ∨ s.failed) -/
def assert {α β γ : Type} (b : Prop) (s : state α β γ) : state α β γ :=
  { s with failed := ¬b ∨ state.failed s }

/- HOL4: (∀r s. reg_imm (Reg r) s = read_reg r s) ∧ ∀w s. reg_imm (Imm w) s = Word (i2w w) -/
def reg_imm {α β γ : Type} : asm.reg_imm → state α β γ → word_loc α
  | Reg r, s => state.regs s r
  | Imm w, s => Word (i2w w)

/- HOL4: (∀r w1 w2. binop_upd r Add w1 w2 = upd_reg r (Word (w1 + w2))) ∧
  (∀r w1 w2. binop_upd r Sub w1 w2 = upd_reg r (Word (w1 − w2))) ∧
  (∀r w1 w2. binop_upd r And w1 w2 = upd_reg r (Word (w1 && w2))) ∧
  (∀r w1 w2. binop_upd r Or w1 w2 = upd_reg r (Word (w1 ‖ w2))) ∧
  ∀r w1 w2. binop_upd r Xor w1 w2 = upd_reg r (Word (w1 ⊕ w2)) -/
def binop_upd {α β γ : Type} : Nat → binop → word α → word α → state α β γ → state α β γ
  | r, asm.Add, w1, w2 => upd_reg r (Word (word_add w1 w2))
  | r, asm.Sub, w1, w2 => upd_reg r (Word (word_sub w1 w2))
  | r, asm.And, w1, w2 => upd_reg r (Word (word_and w1 w2))
  | r, asm.Or, w1, w2 => upd_reg r (Word (word_or w1 w2))
  | r, Xor, w1, w2 => upd_reg r (Word (word_xor w1 w2))

/- HOL4: (∀b r1 r2 ri s.
     arith_upd (Binop b r1 r2 ri) s =
     case (read_reg r2 s,reg_imm ri s) of
       (Word w1,Word w2) => binop_upd r1 b w1 w2 s
     | (Loc v12 v13,Word w2) => if b = Or ∧ ri = Reg r2 then upd_reg r1 (Loc v12 v13) s else assert F s
     | (v,Loc v6 v7) => if b = Or ∧ ri = Reg r2 then upd_reg r1 v s else assert F s) ∧
  (∀l r1 r2 ri s.
     arith_upd (Shift l r1 r2 ri) s =
     case (read_reg r2 s,reg_imm ri s) of
       (Word w1,Word w2) => assert (w2n w2 < dimindex (:α)) (upd_reg r1 (Word (word_shift l w1 (w2n w2))) s)
     | (Word w1,Loc v14 v15) => assert F s
     | (Loc v8 v9,v3) => assert F s) ∧
  (∀r1 r2 r3 s.
     arith_upd (Div r1 r2 r3) s =
     case (read_reg r3 s,read_reg r2 s) of
       (Word q,Word w2) => assert (q ≠ 0w) (upd_reg r1 (Word (w2 / q)) s)
     | (Word q,Loc v14 v15) => assert F s
     | (Loc v8 v9,v3) => assert F s) ∧
  (∀r1 r2 r3 r4 s.
     arith_upd (AddCarry r1 r2 r3 r4) s =
     case (read_reg r2 s,read_reg r3 s,read_reg r4 s) of
       (Word w2,Word w3,Word w4) =>
         (let
            r = w2n w2 + w2n w3 + if w4 = 0w then 0 else 1
          in
            upd_reg r4 (Word (if dimword (:α) ≤ r then 1w else 0w)) (upd_reg r1 (Word (n2w r)) s))
     | (Word w2,Word w3,Loc v24 v25) => assert F s
     | (Word w2,Loc v18 v19,v13) => assert F s
     | (Loc v8 v9,v3) => assert F s) ∧
  (∀r1 r2 r3 r4 s.
     arith_upd (LongMul r1 r2 r3 r4) s =
     case (read_reg r3 s,read_reg r4 s) of
       (Word w3,Word w4) =>
         (let r = w2n w3 * w2n w4 in upd_reg r2 (Word (n2w r)) (upd_reg r1 (Word (n2w (r DIV dimword (:α)))) s))
     | (Word w3,Loc v14 v15) => assert F s
     | (Loc v8 v9,v3) => assert F s) ∧
  (∀r1 r2 r3 r4 r5 s.
     arith_upd (LongDiv r1 r2 r3 r4 r5) s =
     case (read_reg r3 s,read_reg r4 s,read_reg r5 s) of
       (Word w3,Word w4,Word w5) =>
         (let
            n = w2n w3 * dimword (:α) + w2n w4;
            d = w2n w5;
            q = n DIV d
          in
            assert (d ≠ 0 ∧ q < dimword (:α)) (upd_reg r1 (Word (n2w q)) (upd_reg r2 (Word (n2w (n MOD d))) s)))
     | (Word w3,Word w4,Loc v24 v25) => assert F s
     | (Word w3,Loc v18 v19,v13) => assert F s
     | (Loc v8 v9,v3) => assert F s) ∧
  (∀r1 r2 r3 r4 s.
     arith_upd (AddOverflow r1 r2 r3 r4) s =
     case (read_reg r2 s,read_reg r3 s) of
       (Word w2,Word w3) =>
         upd_reg r4 (Word (if w2i (w2 + w3) ≠ w2i w2 + w2i w3 then 1w else 0w)) (upd_reg r1 (Word (w2 + w3)) s)
     | (Word w2,Loc v14 v15) => assert F s
     | (Loc v8 v9,v3) => assert F s) ∧
  (∀r1 r2 r3 r4 s.
     arith_upd (SubOverflow r1 r2 r3 r4) s =
     case (read_reg r2 s,read_reg r3 s) of
       (Word w2,Word w3) =>
         upd_reg r4 (Word (if w2i (w2 − w3) ≠ w2i w2 − w2i w3 then 1w else 0w)) (upd_reg r1 (Word (w2 − w3)) s)
     | (Word w2,Loc v14 v15) => assert F s
     | (Loc v8 v9,v3) => assert F s) ∧
  (∀rd ra rb ro s.
     arith_upd (IMul rd ra rb ro) s =
     case (read_reg ra s,read_reg rb s) of
       (Word a,Word b) =>
         upd_reg ro (Word (if w2i (a * b) ≠ w2i a * w2i b then 1w else 0w)) (upd_reg rd (Word (a * b)) s)
     | (Word a,Loc v14 v15) => assert F s
     | (Loc v8 v9,v3) => assert F s) ∧
  ∀rq rr ra rb s.
    arith_upd (IDiv rq rr ra rb) s =
    case (read_reg ra s,read_reg rb s) of
      (Word wa,Word wb) =>
        (let
           a = w2i wa;
           b = w2i wb;
           q = a quot b;
           wq = i2w q
         in
           assert (b ≠ 0 ∧ w2i wq = q) (upd_reg rq (Word wq) (upd_reg rr (Word (i2w (a rem b))) s)))
    | (Word wa,Loc v14 v15) => assert F s
    | (Loc v8 v9,v3) => assert F s -/
def arith_upd {α γ ffi : Type} : arith → state α γ ffi → state α γ ffi
  | Binop b r1 r2 ri, s =>
    match (state.regs s r2, reg_imm ri s) with
    | (v, v1) =>
      match v1 with
      | .Word w2 =>
        (match v with
        | .Word w1 => binop_upd r1 b w1 w2 s
        | .Loc v12 v13 => if b = asm.Or ∧ ri = Reg r2 then upd_reg r1 (wordSem.Loc v12 v13) s else assert False s)
      | .Loc _ _ => if b = asm.Or ∧ ri = Reg r2 then upd_reg r1 v s else assert False s
  | Shift l r1 r2 ri, s =>
    match (state.regs s r2, reg_imm ri s) with
    | (v2, v3) =>
      match v2 with
      | .Word w1 =>
        (match v3 with
        | .Word w2 => assert (w2n w2 < dimindex α) (upd_reg r1 (Word (word_shift l w1 (w2n w2))) s)
        | .Loc _ _ => assert False s)
      | .Loc _ _ => assert False s
  | asm.Div r1 r2 r3, s =>
    match (state.regs s r3, state.regs s r2) with
    | (v2, v3) =>
      match v2 with
      | .Word q =>
        (match v3 with
        | .Word w2 => assert (¬q = n2w 0) (upd_reg r1 (Word (word_quot w2 q)) s)
        | .Loc _ _ => assert False s)
      | .Loc _ _ => assert False s
  | AddCarry r1 r2 r3 r4, s =>
    match (state.regs s r2, state.regs s r3, state.regs s r4) with
    | (v2, v3) =>
      match v2 with
      | .Word w2 =>
        (match v3 with
        | (v12, v13) =>
          match v12 with
          | .Word w3 =>
            (match v13 with
            | .Word w4 =>
              let r := w2n w2 + w2n w3 + if w4 = n2w 0 then 0 else 1;
              upd_reg r4 (Word (if dimword α ≤ r then n2w 1 else n2w 0)) (upd_reg r1 (Word (n2w r)) s)
            | .Loc _ _ => assert False s)
          | .Loc _ _ => assert False s)
      | .Loc _ _ => assert False s
  | LongMul r1 r2 r3 r4, s =>
    match (state.regs s r3, state.regs s r4) with
    | (v2, v3) =>
      match v2 with
      | .Word w3 =>
        (match v3 with
        | .Word w4 =>
          let r := w2n w3 * w2n w4;
          upd_reg r2 (Word (n2w r)) (upd_reg r1 (Word (n2w (r / dimword α))) s)
        | .Loc _ _ => assert False s)
      | .Loc _ _ => assert False s
  | LongDiv r1 r2 r3 r4 r5, s =>
    match (state.regs s r3, state.regs s r4, state.regs s r5) with
    | (v2, v3) =>
      match v2 with
      | .Word w3 =>
        (match v3 with
        | (v12, v13) =>
          match v12 with
          | .Word w4 =>
            (match v13 with
            | .Word w5 =>
              let n := w2n w3 * dimword α + w2n w4;
              let d := w2n w5;
              let q := n / d;
              assert (¬d = 0 ∧ q < dimword α) (upd_reg r1 (Word (n2w q)) (upd_reg r2 (Word (n2w (n % d))) s))
            | .Loc _ _ => assert False s)
          | .Loc _ _ => assert False s)
      | .Loc _ _ => assert False s
  | AddOverflow r1 r2 r3 r4, s =>
    match (state.regs s r2, state.regs s r3) with
    | (v2, v3) =>
      match v2 with
      | .Word w2 =>
        (match v3 with
        | .Word w3 =>
          upd_reg r4 (Word (if ¬w2i (word_add w2 w3) = w2i w2 + w2i w3 then n2w 1 else n2w 0))
            (upd_reg r1 (Word (word_add w2 w3)) s)
        | .Loc _ _ => assert False s)
      | .Loc _ _ => assert False s
  | SubOverflow r1 r2 r3 r4, s =>
    match (state.regs s r2, state.regs s r3) with
    | (v2, v3) =>
      match v2 with
      | .Word w2 =>
        (match v3 with
        | .Word w3 =>
          upd_reg r4 (Word (if ¬w2i (word_sub w2 w3) = w2i w2 - w2i w3 then n2w 1 else n2w 0))
            (upd_reg r1 (Word (word_sub w2 w3)) s)
        | .Loc _ _ => assert False s)
      | .Loc _ _ => assert False s
  | IMul rd ra rb ro, s =>
    match (state.regs s ra, state.regs s rb) with
    | (v2, v3) =>
      match v2 with
      | .Word a =>
        (match v3 with
        | .Word b =>
          upd_reg ro (Word (if ¬w2i (word_mul a b) = w2i a * w2i b then n2w 1 else n2w 0))
            (upd_reg rd (Word (word_mul a b)) s)
        | .Loc _ _ => assert False s)
      | .Loc _ _ => assert False s
  | IDiv rq rr ra rb, s =>
    match (state.regs s ra, state.regs s rb) with
    | (v2, v3) =>
      match v2 with
      | .Word wa =>
        (match v3 with
        | .Word wb =>
          let a := w2i wa;
          let b := w2i wb;
          let q := int_quot a b;
          let wq := i2w q;
          assert (¬b = int_of_num 0 ∧ w2i wq = q) (upd_reg rq (Word wq) (upd_reg rr (Word (i2w (int_rem a b))) s))
        | .Loc _ _ => assert False s)
      | .Loc _ _ => assert False s

/- HOL4: ∀r v s. upd_fp_reg r v s = s with fp_regs := s.fp_regs⦇r ↦ v⦈ -/
def upd_fp_reg {α β γ : Type} (r : Nat) (v : word (Fin 64)) (s : state α β γ) : state α β γ :=
  { s with fp_regs := UPDATE r v (state.fp_regs s) }

/- HOL4: ∀r s. read_fp_reg r s = s.fp_regs r -/
def read_fp_reg {α β γ : Type} (r : Nat) (s : state α β γ) : word (Fin 64) := state.fp_regs s r

/- HOL4: (∀r d1 d2 s.
     fp_upd (FPLess r d1 d2) s =
     upd_reg r (Word (if fp64_lessThan (read_fp_reg d1 s) (read_fp_reg d2 s) then 1w else 0w)) s) ∧
  (∀r d1 d2 s.
     fp_upd (FPLessEqual r d1 d2) s =
     upd_reg r (Word (if fp64_lessEqual (read_fp_reg d1 s) (read_fp_reg d2 s) then 1w else 0w)) s) ∧
  (∀r d1 d2 s.
     fp_upd (FPEqual r d1 d2) s =
     upd_reg r (Word (if fp64_equal (read_fp_reg d1 s) (read_fp_reg d2 s) then 1w else 0w)) s) ∧
  (∀d1 d2 s. fp_upd (FPMov d1 d2) s = upd_fp_reg d1 (read_fp_reg d2 s) s) ∧
  (∀d1 d2 s. fp_upd (FPAbs d1 d2) s = upd_fp_reg d1 (fp64_abs (read_fp_reg d2 s)) s) ∧
  (∀d1 d2 s. fp_upd (FPNeg d1 d2) s = upd_fp_reg d1 (fp64_negate (read_fp_reg d2 s)) s) ∧
  (∀d1 d2 s. fp_upd (FPSqrt d1 d2) s = upd_fp_reg d1 (fix_NaN (fp64_sqrt roundTiesToEven (read_fp_reg d2 s))) s) ∧
  (∀d1 d2 d3 s.
     fp_upd (FPAdd d1 d2 d3) s =
     upd_fp_reg d1 (fix_NaN (fp64_add roundTiesToEven (read_fp_reg d2 s) (read_fp_reg d3 s))) s) ∧
  (∀d1 d2 d3 s.
     fp_upd (FPSub d1 d2 d3) s =
     upd_fp_reg d1 (fix_NaN (fp64_sub roundTiesToEven (read_fp_reg d2 s) (read_fp_reg d3 s))) s) ∧
  (∀d1 d2 d3 s.
     fp_upd (FPMul d1 d2 d3) s =
     upd_fp_reg d1 (fix_NaN (fp64_mul roundTiesToEven (read_fp_reg d2 s) (read_fp_reg d3 s))) s) ∧
  (∀d1 d2 d3 s.
     fp_upd (FPDiv d1 d2 d3) s =
     upd_fp_reg d1 (fix_NaN (fp64_div roundTiesToEven (read_fp_reg d2 s) (read_fp_reg d3 s))) s) ∧
  (∀d1 d2 d3 s.
     fp_upd (FPFma d1 d2 d3) s = upd_fp_reg d1 (fpfma (read_fp_reg d1 s) (read_fp_reg d2 s) (read_fp_reg d3 s)) s) ∧
  (∀r1 r2 d s.
     fp_upd (FPMovToReg r1 r2 d) s =
     if dimindex (:α) = 64 then upd_reg r1 (Word (w2w (read_fp_reg d s))) s
     else (let v = read_fp_reg d s in upd_reg r2 (Word ((63 >< 32) v)) (upd_reg r1 (Word ((31 >< 0) v)) s))) ∧
  (∀d r1 r2 s.
     fp_upd (FPMovFromReg d r1 r2) s =
     if dimindex (:α) = 64 then case read_reg r1 s of Word w1 => upd_fp_reg d (w2w w1) s | Loc v4 v5 => assert F s
     else
       case (read_reg r1 s,read_reg r2 s) of
         (Word w1,Word w2) => upd_fp_reg d (w2 @@ w1) s
       | (Word w1,Loc v14 v15) => assert F s
       | (Loc v8 v9,v3) => assert F s) ∧
  (∀d1 d2 s.
     fp_upd (FPToInt d1 d2) s =
     case fp64_to_int roundTiesToEven (read_fp_reg d2 s) of
       NONE => assert F s
     | SOME i =>
       (let
          w = i2w i
        in
          (if dimindex (:α) = 64 then upd_fp_reg d1 (w2w w)
           else
             (let
                (h,l) = if ODD d1 then (63,32) else (31,0)
              in
                upd_fp_reg (d1 DIV 2) (bit_field_insert h l w (read_fp_reg (d1 DIV 2) s)))) (assert (w2i w = i) s))) ∧
  ∀d1 d2 s.
    fp_upd (FPFromInt d1 d2) s =
    (let
       i =
         if dimindex (:α) = 64 then w2i ((31 >< 0) (read_fp_reg d2 s))
         else (let v = read_fp_reg (d2 DIV 2) s in w2i (if ODD d2 then (63 >< 32) v else (31 >< 0) v))
     in
       upd_fp_reg d1 (int_to_fp64 roundTiesToEven i) s) -/
def fp_upd {α γ ffi : Type} : fp → state α γ ffi → state α γ ffi
  | FPLess r d1 d2, s =>
    upd_reg r (Word (if fp64_lessThan (read_fp_reg d1 s) (read_fp_reg d2 s) then n2w 1 else n2w 0)) s
  | FPLessEqual r d1 d2, s =>
    upd_reg r (Word (if fp64_lessEqual (read_fp_reg d1 s) (read_fp_reg d2 s) then n2w 1 else n2w 0)) s
  | FPEqual r d1 d2, s =>
    upd_reg r (Word (if fp64_equal (read_fp_reg d1 s) (read_fp_reg d2 s) then n2w 1 else n2w 0)) s
  | FPMov d1 d2, s => upd_fp_reg d1 (read_fp_reg d2 s) s
  | FPAbs d1 d2, s => upd_fp_reg d1 (fp64_abs (read_fp_reg d2 s)) s
  | FPNeg d1 d2, s => upd_fp_reg d1 (fp64_negate (read_fp_reg d2 s)) s
  | FPSqrt d1 d2, s => upd_fp_reg d1 (fix_NaN (fp64_sqrt roundTiesToEven (read_fp_reg d2 s))) s
  | FPAdd d1 d2 d3, s =>
    upd_fp_reg d1 (fix_NaN (fp64_add roundTiesToEven (read_fp_reg d2 s) (read_fp_reg d3 s))) s
  | FPSub d1 d2 d3, s =>
    upd_fp_reg d1 (fix_NaN (fp64_sub roundTiesToEven (read_fp_reg d2 s) (read_fp_reg d3 s))) s
  | FPMul d1 d2 d3, s =>
    upd_fp_reg d1 (fix_NaN (fp64_mul roundTiesToEven (read_fp_reg d2 s) (read_fp_reg d3 s))) s
  | FPDiv d1 d2 d3, s =>
    upd_fp_reg d1 (fix_NaN (fp64_div roundTiesToEven (read_fp_reg d2 s) (read_fp_reg d3 s))) s
  | FPFma d1 d2 d3, s => upd_fp_reg d1 (fpfma (read_fp_reg d1 s) (read_fp_reg d2 s) (read_fp_reg d3 s)) s
  | FPMovToReg r1 r2 d, s =>
    if dimindex α = 64 then upd_reg r1 (Word (w2w (read_fp_reg d s))) s
    else
      let v := read_fp_reg d s;
      upd_reg r2 (Word (word_extract 63 32 v)) (upd_reg r1 (Word (word_extract 31 0 v)) s)
  | FPMovFromReg d r1 r2, s =>
    if dimindex α = 64 then
      match state.regs s r1 with
      | .Word w1 => upd_fp_reg d (w2w w1) s
      | .Loc _ _ => assert False s
    else
      match (state.regs s r1, state.regs s r2) with
      | (v2, v3) =>
        match v2 with
        | .Word w1 =>
          (match v3 with
          | .Word w2 => upd_fp_reg d (w2w (word_or (word_lsl (w2w w2) (dimindex α)) (w2w w1) : word (α ⊕ α))) s
          | .Loc _ _ => assert False s)
        | .Loc _ _ => assert False s
  | FPToInt d1 d2, s =>
    match fp64_to_int roundTiesToEven (read_fp_reg d2 s) with
    | none => assert False s
    | some i =>
      let w := (i2w i : word (Fin 32));
      (if dimindex α = 64 then upd_fp_reg d1 (w2w w)
          else
            let (h, l) := (if ODD d1 then (63, 32) else (31, 0) : Nat × Nat);
            upd_fp_reg (d1 / (2 : Nat)) (bit_field_insert h l w (read_fp_reg (d1 / (2 : Nat)) s)) :
          state α γ ffi → state α γ ffi)
        (assert (w2i w = i) s)
  | FPFromInt d1 d2, s =>
    let i :=
      if dimindex α = 64 then w2i (word_extract 31 0 (read_fp_reg d2 s) : word (Fin 32))
      else
        let v := read_fp_reg (d2 / (2 : Nat)) s;
        w2i (if ODD d2 then word_extract 63 32 v else word_extract 31 0 v : word α);
    upd_fp_reg d1 (int_to_fp64 roundTiesToEven i) s

/- HOL4: ∀r offset s. addr (Addr r offset) s = case read_reg r s of Word w => SOME (w + i2w offset) | Loc v4 v5 => NONE -/
def addr {α β γ : Type} : asm.addr → state α β γ → Option (word α)
  | Addr r offset, s =>
    match state.regs s r with
    | .Word w => some (word_add w (i2w offset))
    | .Loc _ _ => none

/- HOL4: (is_Loc (Loc v0 v1) ⇔ T) ∧ (is_Loc (Litv v) ⇔ F) ∧ (is_Loc (Conv v3 v4) ⇔ F) ∧ (is_Loc (Closure v5 v6 v7) ⇔ F) ∧
  (is_Loc (Recclosure v8 v9 v10) ⇔ F) ∧ (is_Loc (Vectorv v13) ⇔ F) ∧ (is_Loc (Env v14 v15) ⇔ F) -/
def is_Loc : semanticPrimitives.v → Prop
  | semanticPrimitives.Loc v0 v1 => True
  | Litv v => False
  | Conv v3 v4 => False
  | Closure v5 v6 v7 => False
  | Recclosure v8 v9 v10 => False
  | Vectorv v13 => False
  | Env v14 v15 => False

/- HOL4: ∀r a s.
    mem_store r a s =
    case addr a s of
      NONE => assert F s
    | SOME w => assert (w2n w MOD (dimindex (:α) DIV 8) = 0 ∧ w ∈ s.mem_domain) (upd_mem w (read_reg r s) s) -/
def mem_store {α γ ffi : Type} (r : Nat) (a : asm.addr) (s : state α γ ffi) : state α γ ffi :=
  match addr a s with
  | none => assert False s
  | some w => assert (w2n w % (dimindex α / 8) = 0 ∧ IN w (state.mem_domain s)) (upd_mem w (state.regs s r) s)

/- HOL4: ∀r a s.
    mem_load r a s =
    case addr a s of
      NONE => assert F s
    | SOME w => assert (w2n w MOD (dimindex (:α) DIV 8) = 0 ∧ w ∈ s.mem_domain) (upd_reg r (s.mem w) s) -/
def mem_load {α γ ffi : Type} (r : Nat) (a : asm.addr) (s : state α γ ffi) : state α γ ffi :=
  match addr a s with
  | none => assert False s
  | some w => assert (w2n w % (dimindex α / 8) = 0 ∧ IN w (state.mem_domain s)) (upd_reg r (state.mem s w) s)

/- HOL4: ∀r a s.
    mem_load32 r a s =
    case addr a s of
      NONE => assert F s
    | SOME w => case mem_load_32 s.mem s.mem_domain s.be w of NONE => assert F s | SOME v => upd_reg r (Word (w2w v)) s -/
def mem_load32 {α γ ffi : Type} (r : Nat) (a : asm.addr) (s : state α γ ffi) : state α γ ffi :=
  match addr a s with
  | none => assert False s
  | some w =>
    match mem_load_32 (state.mem s) (state.mem_domain s) (state.be s) w with
    | none => assert False s
    | some v => upd_reg r (Word (w2w v)) s

/- HOL4: ∀r a s.
    mem_store32 r a s =
    case addr a s of
      NONE => assert F s
    | SOME w =>
      case read_reg r s of
        Word b =>
          (case mem_store_32 s.mem s.mem_domain s.be w (w2w b) of NONE => assert F s | SOME m => s with mem := m)
      | Loc v4 v5 => assert F s -/
def mem_store32 {α γ ffi : Type} (r : Nat) (a : asm.addr) (s : state α γ ffi) : state α γ ffi :=
  match addr a s with
  | none => assert False s
  | some w =>
    match state.regs s r with
    | .Word b =>
      (match mem_store_32 (state.mem s) (state.mem_domain s) (state.be s) w (w2w b) with
      | none => assert False s
      | some m => { s with mem := m })
    | .Loc _ _ => assert False s

/- HOL4: ∀r a s.
    mem_load_byte r a s =
    case addr a s of
      NONE => assert F s
    | SOME w =>
      case mem_load_byte_aux s.mem s.mem_domain s.be w of NONE => assert F s | SOME v => upd_reg r (Word (w2w v)) s -/
def mem_load_byte {α γ ffi : Type} (r : Nat) (a : asm.addr) (s : state α γ ffi) : state α γ ffi :=
  match addr a s with
  | none => assert False s
  | some w =>
    match mem_load_byte_aux (state.mem s) (state.mem_domain s) (state.be s) w with
    | none => assert False s
    | some v => upd_reg r (Word (w2w v)) s

/- HOL4: ∀r a s.
    mem_store_byte r a s =
    case addr a s of
      NONE => assert F s
    | SOME w =>
      case read_reg r s of
        Word b =>
          (case mem_store_byte_aux s.mem s.mem_domain s.be w (w2w b) of NONE => assert F s | SOME m => s with mem := m)
      | Loc v4 v5 => assert F s -/
def mem_store_byte {α γ ffi : Type} (r : Nat) (a : asm.addr) (s : state α γ ffi) : state α γ ffi :=
  match addr a s with
  | none => assert False s
  | some w =>
    match state.regs s r with
    | .Word b =>
      (match mem_store_byte_aux (state.mem s) (state.mem_domain s) (state.be s) w (w2w b) with
      | none => assert False s
      | some m => { s with mem := m })
    | .Loc _ _ => assert False s

/- HOL4: (∀r a. mem_op Load r a = mem_load r a) ∧ (∀r a. mem_op Store r a = mem_store r a) ∧
  (∀r a. mem_op Load32 r a = mem_load32 r a) ∧ (∀r a. mem_op Store32 r a = mem_store32 r a) ∧
  (∀r a. mem_op Load8 r a = mem_load_byte r a) ∧ (∀r a. mem_op Store8 r a = mem_store_byte r a) ∧
  (∀r a. mem_op Load16 r a = assert F) ∧ ∀r a. mem_op Store16 r a = assert F -/
def mem_op {α β γ : Type} : memop → Nat → asm.addr → state α β γ → state α β γ
  | Load, r, a => mem_load r a
  | Store, r, a => mem_store r a
  | Load32, r, a => mem_load32 r a
  | Store32, r, a => mem_store32 r a
  | Load8, r, a => mem_load_byte r a
  | Store8, r, a => mem_store_byte r a
  | Load16, r, a => assert False
  | Store16, r, a => assert False

/- HOL4: (∀s. asm_inst Skip s = s) ∧ (∀r imm s. asm_inst (Const r imm) s = upd_reg r (Word (i2w imm)) s) ∧
  (∀x s. asm_inst (Arith x) s = arith_upd x s) ∧ (∀m r a s. asm_inst (Mem m r a) s = mem_op m r a s) ∧
  ∀fp s. asm_inst (FP fp) s = fp_upd fp s -/
def asm_inst {α γ ffi : Type} : asm.inst → state α γ ffi → state α γ ffi
  | Skip, s => s
  | Const r imm, s => upd_reg r (Word (i2w imm)) s
  | Arith x, s => arith_upd x s
  | Mem m r a, s => mem_op m r a s
  | FP fp, s => fp_upd fp s

/- HOL4: ∀s. dec_clock s = s with clock := s.clock − 1 -/
def dec_clock {α β γ : Type} (s : state α β γ) : state α β γ := { s with clock := state.clock s - 1 }

/- HOL4: ∀s. inc_pc s = s with pc := s.pc + 1 -/
def inc_pc {α β γ : Type} (s : state α β γ) : state α β γ := { s with pc := state.pc s + 1 }

/- HOL4: asm_code_length [] = 0 ∧ (∀xs md k. asm_code_length (Section k [] md::xs) = asm_code_length xs) ∧
  ∀ys y xs md k.
    asm_code_length (Section k (y::ys) md::xs) = asm_code_length (Section k ys md::xs) + if is_Label y then 0 else 1 -/
def asm_code_length : List sec → Nat
  | [] => 0
  | Section k [] md :: xs => asm_code_length xs
  | Section k (y :: ys) md :: xs => asm_code_length (Section k ys md :: xs) + if is_Label y then 0 else 1

/- HOL4: ∀n1 n2. lab_to_loc (Lab n1 n2) = Loc n1 n2 -/
def lab_to_loc {α : Type} : lab → word_loc α
  | Lab n1 n2 => wordSem.Loc n1 n2

/- HOL4: (∀n2 n1. loc_to_pc n1 n2 [] = NONE) ∧
  ∀ys xs n2 n1 md k.
    loc_to_pc n1 n2 (Section k xs md::ys) =
    if k = n1 ∧ n2 = 0 then SOME 0
    else
      case xs of
        [] => loc_to_pc n1 n2 ys
      | z::zs =>
        if (∃k. z = Label n1 n2 k) ∧ n2 ≠ 0 then SOME 0
        else if is_Label z then loc_to_pc n1 n2 (Section k zs md::ys)
        else case loc_to_pc n1 n2 (Section k zs md::ys) of NONE => NONE | SOME pos' => SOME (pos' + 1) -/
def loc_to_pc : Nat → Nat → List sec → Option Nat
  | n1, n2, [] => none
  | n1, n2, Section k xs md :: ys =>
    if k = n1 ∧ n2 = 0 then some 0
    else
      match xs with
      | [] => loc_to_pc n1 n2 ys
      | z :: zs =>
        if (∃ k, z = Label n1 n2 k) ∧ ¬n2 = 0 then some 0
        else
          if is_Label z then loc_to_pc n1 n2 (Section k zs md :: ys)
          else
            match loc_to_pc n1 n2 (Section k zs md :: ys) with
            | none => none
            | some pos' => some (pos' + 1)

/- HOL4: ∀lab s. get_pc_value lab s = case lab of Lab n1 n2 => loc_to_pc n1 n2 s.code -/
def get_pc_value {α γ ffi : Type} (lab : labLang.lab) (s : state α γ ffi) : Option Nat :=
  match lab with
  | .Lab n1 n2 => loc_to_pc n1 n2 (state.code s)

/- HOL4: next_label [] = NONE ∧ (∀xs md k. next_label (Section k [] md::xs) = next_label xs) ∧
  (∀ys xs v0 n2 n1 md k. next_label (Section k (Label n1 n2 v0::ys) md::xs) = SOME (Loc n1 n2)) ∧
  (∀ys xs v12 v11 v10 md k. next_label (Section k (Asm v10 v11 v12::ys) md::xs) = next_label (Section k ys md::xs)) ∧
  ∀ys xs v16 v15 v14 v13 md k.
    next_label (Section k (LabAsm v13 v14 v15 v16::ys) md::xs) = next_label (Section k ys md::xs) -/
def next_label {α : Type} : List sec → Option (word_loc α)
  | [] => none
  | Section k [] md :: xs => next_label xs
  | Section k (Label n1 n2 v0 :: ys) md :: xs => some (wordSem.Loc n1 n2)
  | Section k (Asm v10 v11 v12 :: ys) md :: xs => next_label (Section k ys md :: xs)
  | Section k (LabAsm v13 v14 v15 v16 :: ys) md :: xs => next_label (Section k ys md :: xs)

/- HOL4: (∀pos. get_lab_after pos [] = NONE) ∧ (∀xs pos md k. get_lab_after pos (Section k [] md::xs) = get_lab_after pos xs) ∧
  ∀ys y xs pos md k.
    get_lab_after pos (Section k (y::ys) md::xs) =
    if is_Label y then get_lab_after pos (Section k ys md::xs)
    else if pos = 0 then next_label (Section k ys md::xs)
    else get_lab_after (pos − 1) (Section k ys md::xs) -/
def get_lab_after {α : Type} : Nat → List sec → Option (word_loc α)
  | pos, [] => none
  | pos, Section k [] md :: xs => get_lab_after pos xs
  | pos, Section k (y :: ys) md :: xs =>
    if is_Label y then get_lab_after pos (Section k ys md :: xs)
    else if pos = 0 then next_label (Section k ys md :: xs) else get_lab_after (pos - 1) (Section k ys md :: xs)

/- HOL4: ∀s. get_ret_Loc s = get_lab_after s.pc s.code -/
def get_ret_Loc {α β γ δ : Type} (s : state β γ δ) : Option (word_loc α) :=
  get_lab_after (state.pc s) (state.code s)

/- HOL4: ∀r ad s n.
    share_mem_load r ad s n =
    case addr ad s of
      NONE => NONE
    | SOME v =>
      if
        if n = 0 then w2n v MOD (dimindex (:α) DIV 8) = 0 ∧ v ∈ s.shared_mem_domain
        else byte_align v ∈ s.shared_mem_domain
      then
        case call_FFI s.ffi (SharedMem MappedRead) [n2w n] (word_to_bytes v F) of
          FFI_return new_ffi new_bytes =>
            SOME
              (FFI_return new_ffi new_bytes,
               s with
               <|ffi := new_ffi; regs := s.regs⦇r ↦ Word (word_of_bytes F 0w new_bytes)⦈; pc := s.pc + 1;
                 clock := s.clock − 1|>)
        | FFI_final outcome => SOME (FFI_final outcome,s)
      else NONE -/
def share_mem_load {α γ ffi : Type} (r : Nat) (ad : asm.addr) (s : state α γ ffi) (n : Nat) : Option (ffi_result ffi × state α γ ffi) :=
  match addr ad s with
  | none => none
  | some v =>
    if
        if n = 0 then w2n v % (dimindex α / 8) = 0 ∧ IN v (state.shared_mem_domain s)
        else IN (byte_align v) (state.shared_mem_domain s) then
      match call_FFI (state.ffi s) (SharedMem MappedRead) [n2w n] (word_to_bytes v False) with
      | .FFI_return new_ffi new_bytes =>
        some
          (FFI_return new_ffi new_bytes,
            { s with
              regs := UPDATE r (Word (word_of_bytes False (n2w 0) new_bytes)) (state.regs s),
              pc := state.pc s + 1, ffi := new_ffi, clock := state.clock s - 1 })
      | .FFI_final outcome => some (FFI_final outcome, s)
    else none

/- HOL4: ∀r ad s n.
    share_mem_store r ad s n =
    case read_reg r s of
      Word w =>
        (case addr ad s of
           NONE => NONE
         | SOME v =>
           if
             if n = 0 then w2n v MOD (dimindex (:α) DIV 8) = 0 ∧ v ∈ s.shared_mem_domain
             else byte_align v ∈ s.shared_mem_domain
           then
             case
               call_FFI s.ffi (SharedMem MappedWrite) [n2w n]
                 ((if n = 0 then word_to_bytes w F else TAKE n (word_to_bytes w F)) ++ word_to_bytes v F)
             of
               FFI_return new_ffi new_bytes =>
                 SOME (FFI_return new_ffi new_bytes,inc_pc (dec_clock (s with ffi := new_ffi)))
             | FFI_final outcome => SOME (FFI_final outcome,s)
           else NONE)
    | Loc v5 v6 => NONE -/
def share_mem_store {α γ ffi : Type} (r : Nat) (ad : asm.addr) (s : state α γ ffi) (n : Nat) : Option (ffi_result ffi × state α γ ffi) :=
  match state.regs s r with
  | .Word w =>
    (match addr ad s with
    | none => none
    | some v =>
      if
          if n = 0 then w2n v % (dimindex α / 8) = 0 ∧ IN v (state.shared_mem_domain s)
          else IN (byte_align v) (state.shared_mem_domain s) then
        match
          call_FFI (state.ffi s) (SharedMem MappedWrite) [n2w n]
            (APPEND (if n = 0 then word_to_bytes w False else TAKE n (word_to_bytes w False))
              (word_to_bytes v False)) with
        | .FFI_return new_ffi new_bytes =>
          some (FFI_return new_ffi new_bytes, inc_pc (dec_clock { s with ffi := new_ffi }))
        | .FFI_final outcome => some (FFI_final outcome, s)
      else none)
  | .Loc _ _ => none

/- HOL4: (∀r ad s. share_mem_op Load r ad s = share_mem_load r ad s 0) ∧
  (∀r ad s. share_mem_op Load8 r ad s = share_mem_load r ad s 1) ∧
  (∀r ad s. share_mem_op Load16 r ad s = share_mem_load r ad s 2) ∧
  (∀r ad s. share_mem_op Store r ad s = share_mem_store r ad s 0) ∧
  (∀r ad s. share_mem_op Store8 r ad s = share_mem_store r ad s 1) ∧
  (∀r ad s. share_mem_op Store16 r ad s = share_mem_store r ad s 2) ∧
  (∀r ad s. share_mem_op Load32 r ad s = share_mem_load r ad s 4) ∧
  ∀r ad s. share_mem_op Store32 r ad s = share_mem_store r ad s 4 -/
def share_mem_op {α γ ffi : Type} : memop → Nat → asm.addr → state α γ ffi → Option (ffi_result ffi × state α γ ffi)
  | Load, r, ad, s => share_mem_load r ad s 0
  | Load8, r, ad, s => share_mem_load r ad s 1
  | Load16, r, ad, s => share_mem_load r ad s 2
  | Store, r, ad, s => share_mem_store r ad s 0
  | Store8, r, ad, s => share_mem_store r ad s 1
  | Store16, r, ad, s => share_mem_store r ad s 2
  | Load32, r, ad, s => share_mem_load r ad s 4
  | Store32, r, ad, s => share_mem_store r ad s 4

/- HOL4: ∀s. evaluate s =
      if s.clock = 0 then (TimeOut,s)
      else
        case asm_fetch s of
          NONE => (Error,s)
        | SOME (Label v39 v40 v42) => (Error,s)
        | SOME (Asm (Asmi (Inst i)) v44 v45) =>
          (let s1 = asm_inst i s in if s1.failed then (Error,s) else evaluate (inc_pc (dec_clock s1)))
        | SOME (Asm (Asmi (Jump v12)) v44 v45) => (Error,s)
        | SOME (Asm (Asmi (JumpCmp v13 v14 v15 v16)) v44 v45) => (Error,s)
        | SOME (Asm (Asmi (Call v17)) v44 v45) => (Error,s)
        | SOME (Asm (Asmi (JumpReg r)) v44 v45) =>
          (case read_reg r s of
             Word v3 => (Error,s)
           | Loc n1 n2 => case loc_to_pc n1 n2 s.code of NONE => (Error,s) | SOME p => evaluate (upd_pc p (dec_clock s)))
        | SOME (Asm (Asmi (Loc v19 v20)) v44 v45) => (Error,s)
        | SOME (Asm (ShareMem m r ad) v44 v45) =>
          (case share_mem_op m r ad s of
             NONE => (Error,s)
           | SOME (FFI_return v3 v4,s') =>
             evaluate (s' with <|io_regs := shift_seq 1 s'.io_regs; io_fp_regs := shift_seq 1 s'.io_fp_regs|>)
           | SOME (FFI_final outcome,s') => (Halt (FFI_outcome outcome),s'))
        | SOME (LabAsm (Jump l) v47 v50 v51) =>
          (case get_pc_value l s of NONE => (Error,s) | SOME p => evaluate (upd_pc p (dec_clock s)))
        | SOME (LabAsm (JumpCmp c r'' ri l') v47 v50 v51) =>
          (case word_cmp c (read_reg r'' s) (reg_imm ri s) of
             NONE => (Error,s)
           | SOME T => (case get_pc_value l' s of NONE => (Error,s) | SOME p => evaluate (upd_pc p (dec_clock s)))
           | SOME F => evaluate (inc_pc (dec_clock s)))
        | SOME (LabAsm (Call l'') v47 v50 v51) =>
          (case get_pc_value l'' s of
             NONE => (Error,s)
           | SOME p =>
             case get_ret_Loc s of
               NONE => (Error,s)
             | SOME k => (let s1 = upd_reg s.link_reg k s in evaluate (upd_pc p (dec_clock s1))))
        | SOME (LabAsm (LocValue r' lab) v47 v50 v51) =>
          if get_pc_value lab s = NONE then (Error,s)
          else (let s1 = upd_reg r' (lab_to_loc lab) s in evaluate (inc_pc (dec_clock s1)))
        | SOME (LabAsm (CallFFI ffi_index) v47 v50 v51) =>
          (case
             (read_reg s.len_reg s,read_reg s.ptr_reg s,read_reg s.len2_reg s,read_reg s.ptr2_reg s,
              read_reg s.link_reg s)
           of
             (Word w,Word w2,Word w3,v36,Word v41) => (Error,s)
           | (Word w,Word w2,Word w3,Word w4,Loc n1 n2) =>
             (case
                (read_bytearray w2 (w2n w) (mem_load_byte_aux s.mem s.mem_domain s.be),
                 read_bytearray w4 (w2n w3) (mem_load_byte_aux s.mem s.mem_domain s.be),loc_to_pc n1 n2 s.code)
              of
                (NONE,v3) => (Error,s)
              | (SOME bytes,NONE,v9) => (Error,s)
              | (SOME bytes,SOME bytes2,NONE) => (Error,s)
              | (SOME bytes,SOME bytes2,SOME new_pc) =>
                case call_FFI s.ffi (ExtCall ffi_index) bytes bytes2 of
                  FFI_return new_ffi new_bytes =>
                    (let
                       new_io_regs = shift_seq 1 s.io_regs;
                       new_io_fp_regs = shift_seq 1 s.io_fp_regs;
                       new_m = write_bytearray w4 new_bytes s.mem s.mem_domain s.be
                     in
                       evaluate
                         (s with
                          <|mem := new_m; ffi := new_ffi; io_regs := new_io_regs; io_fp_regs := new_io_fp_regs;
                            regs := (λa. get_reg_value (s.io_regs 0 (ExtCall ffi_index) a) (read_reg a s) Word);
                            fp_regs := (λn. s.io_fp_regs 0 n); pc := new_pc; clock := s.clock − 1|>))
                | FFI_final outcome => (Halt (FFI_outcome outcome),s))
           | (Word w,Word w2,Word w3,Loc v48 v49,Loc n1 n2) => (Error,s)
           | (Word w,Word w2,Loc v32 v33,v27) => (Error,s)
           | (Word w,Loc v22 v23,v17) => (Error,s)
           | (Loc v12 v13,v5) => (Error,s))
        | SOME (LabAsm Install v47 v50 v51) =>
          (case
             (code_buffer_install (SOME (read_reg s.ptr_reg s)) (SOME (read_reg s.len_reg s))
                (SOME (read_reg s.ptr2_reg s)) (mem_load_byte_aux s.mem s.mem_domain s.be) s.code_buffer,
              read_reg s.link_reg s)
           of
             (v4,Word v12) => (Error,s)
           | (NONE,Loc n1 n2) => (Error,s)
           | (SOME (bytes,cb),Loc n1 n2) =>
             case loc_to_pc n1 n2 s.code of
               NONE => (Error,s)
             | SOME new_pc =>
               (let
                  (cfg,prog) = s.compile_oracle 0;
                  new_oracle = shift_seq 1 s.compile_oracle
                in
                  case (s.compile cfg prog,prog) of
                    (v2,[]) => (Error,s)
                  | (NONE,v6::v7) => (Error,s)
                  | (SOME (bytes',cfg'),Section k v14 v15::v7) =>
                    if bytes = bytes' ∧ FST (new_oracle 0) = cfg' then
                      evaluate
                        (s with
                         <|pc := new_pc; code_buffer := cb; code := s.code ++ prog; cc_regs := shift_seq 1 s.cc_regs;
                           cc_fp_regs := shift_seq 1 s.cc_fp_regs;
                           regs := (λa. get_reg_value (s.cc_regs 0 a) (read_reg a s) Word)⦇s.ptr_reg ↦ Loc k 0⦈;
                           fp_regs := (λn. s.cc_fp_regs 0 n); compile_oracle := new_oracle; clock := s.clock − 1|>)
                    else (Error,s)))
        | SOME (LabAsm Halt v47 v50 v51) =>
          case read_reg s.ptr_reg s of
            Word 0w => (Halt Success,s)
          | Word v6 => (Halt Resource_limit_hit,s)
          | Loc v4 v5 => (Error,s) -/
theorem asm_inst_clock {α γ φ : Type} (i : asm.inst) (s : state α γ φ) : (asm_inst i s).clock = s.clock := by
  have ha : ∀ (b : Prop) (s : state α γ φ), (assert b s).clock = s.clock := fun _ _ => rfl
  have hr : ∀ r w (s : state α γ φ), (upd_reg r w s).clock = s.clock := fun _ _ _ => rfl
  have hm : ∀ r w (s : state α γ φ), (upd_mem r w s).clock = s.clock := fun _ _ _ => rfl
  have hf : ∀ r w (s : state α γ φ), (upd_fp_reg r w s).clock = s.clock := fun _ _ _ => rfl
  have hb : ∀ r b w1 w2 (s : state α γ φ), (binop_upd r b w1 w2 s).clock = s.clock := by intro r b _ _ _; cases b <;> rfl
  cases i with
  | Skip => rfl
  | Const => rfl
  | Arith x => cases x <;> simp only [asm_inst, arith_upd] <;> (repeat' split) <;> simp only [ha, hr, hb]
  | Mem m r a =>
    cases m <;> simp only [asm_inst, mem_op, mem_load, mem_store, mem_load32, mem_store32, mem_load_byte, mem_store_byte] <;>
      (repeat' split) <;> simp only [ha, hr, hm] <;> rfl
  | FP x => cases x <;> simp only [asm_inst, fp_upd] <;> (repeat' split) <;> simp only [ha, hr, hf]

theorem share_mem_op_clock {α γ φ : Type} {m : asm.memop} {r : Nat} {ad : asm.addr} {s s' : state α γ φ} {f : ffi.ffi_state φ}
    {b : List (word (Fin 8))} (h : share_mem_op m r ad s = some (ffi.ffi_result.FFI_return f b, s')) : s'.clock = s.clock - 1 := by
  cases m <;> simp only [share_mem_op, share_mem_load, share_mem_store] at h <;> (repeat' split at h) <;>
    simp at h <;> (obtain ⟨_, rfl⟩ := h; rfl)
def evaluate {α γ ffi : Type} : state α γ ffi → machine_result × state α γ ffi
  | s =>
    if state.clock s = 0 then (machine_result.TimeOut, s)
    else
      match asm_fetch s with
      | none => (machine_result.Error, s)
      | some v11 =>
        match v11 with
        | .Label _ _ _ => (machine_result.Error, s)
        | .Asm v43 _ _ =>
          (match v43 with
          | .Asmi v56 =>
            (match v56 with
            | .Inst i =>
              let s1 := asm_inst i s;
              if state.failed s1 then (machine_result.Error, s) else evaluate (inc_pc (dec_clock s1))
            | .JumpReg r =>
              (match state.regs s r with
              | .Word _ => (machine_result.Error, s)
              | .Loc n1 n2 =>
                match loc_to_pc n1 n2 (state.code s) with
                | none => (machine_result.Error, s)
                | some p => evaluate (upd_pc p (dec_clock s)))
            | _ => (machine_result.Error, s))
          | .ShareMem m r ad =>
            match _h : share_mem_op m r ad s with
            | none => (machine_result.Error, s)
            | some (.FFI_return _ _, s') =>
              evaluate
                { s' with io_regs := shift_seq 1 (state.io_regs s'), io_fp_regs := shift_seq 1 (state.io_fp_regs s') }
            | some (.FFI_final outcome, s') => (machine_result.Halt (FFI_outcome outcome), s'))
        | .LabAsm v46 _ _ _ =>
          match v46 with
          | .Jump l =>
            (match get_pc_value l s with
            | none => (machine_result.Error, s)
            | some p => evaluate (upd_pc p (dec_clock s)))
          | .JumpCmp c r'' ri l' =>
            (match word_cmp c (state.regs s r'') (reg_imm ri s) with
            | none => (machine_result.Error, s)
            | some v =>
              if v then
                match get_pc_value l' s with
                | none => (machine_result.Error, s)
                | some p => evaluate (upd_pc p (dec_clock s))
              else evaluate (inc_pc (dec_clock s)))
          | .Call l'' =>
            (match get_pc_value l'' s with
            | none => (machine_result.Error, s)
            | some p =>
              match (get_ret_Loc s : Option (word_loc α)) with
              | none => (machine_result.Error, s)
              | some k =>
                let s1 := upd_reg (state.link_reg s) k s;
                evaluate (upd_pc p (dec_clock s1)))
          | .LocValue r' lab =>
            if get_pc_value lab s = none then (machine_result.Error, s)
            else
              let s1 := upd_reg r' (lab_to_loc lab) s;
              evaluate (inc_pc (dec_clock s1))
          | .CallFFI ffi_index =>
            (match
              (state.regs s (state.len_reg s), state.regs s (state.ptr_reg s), state.regs s (state.len2_reg s),
                state.regs s (state.ptr2_reg s), state.regs s (state.link_reg s)) with
            | (v4, v5) =>
              match v4 with
              | .Word w =>
                (match v5 with
                | (v16, v17) =>
                  match v16 with
                  | .Word w2 =>
                    (match v17 with
                    | (v26, v27) =>
                      match v26 with
                      | .Word w3 =>
                        (match v27 with
                        | (v36, v37) =>
                          match v37 with
                          | .Word _ => (machine_result.Error, s)
                          | .Loc n1 n2 =>
                            match v36 with
                            | .Word w4 =>
                              (match
                                (read_bytearray w2 (w2n w)
                                    (mem_load_byte_aux (state.mem s) (state.mem_domain s) (state.be s)),
                                  read_bytearray w4 (w2n w3)
                                    (mem_load_byte_aux (state.mem s) (state.mem_domain s) (state.be s)),
                                  loc_to_pc n1 n2 (state.code s)) with
                              | (v2, v3) =>
                                match v2 with
                                | none => (machine_result.Error, s)
                                | some bytes =>
                                  match v3 with
                                  | (v8, v9) =>
                                    match v8 with
                                    | none => (machine_result.Error, s)
                                    | some bytes2 =>
                                      match v9 with
                                      | none => (machine_result.Error, s)
                                      | some new_pc =>
                                        match call_FFI (state.ffi s) (ExtCall ffi_index) bytes bytes2 with
                                        | .FFI_return new_ffi new_bytes =>
                                          let new_io_regs := shift_seq 1 (state.io_regs s);
                                          let new_io_fp_regs := shift_seq 1 (state.io_fp_regs s);
                                          let new_m :=
                                            write_bytearray w4 new_bytes (state.mem s) (state.mem_domain s) (state.be s);
                                          evaluate
                                            { s with
                                              regs := fun a =>
                                                get_reg_value (state.io_regs s 0 (ExtCall ffi_index) a) (state.regs s a)
                                                  Word,
                                              fp_regs := fun n => state.io_fp_regs s 0 n, mem := new_m, pc := new_pc,
                                              ffi := new_ffi, io_regs := new_io_regs, io_fp_regs := new_io_fp_regs,
                                              clock := state.clock s - (1 : Nat) }
                                        | .FFI_final outcome => (machine_result.Halt (FFI_outcome outcome), s))
                            | .Loc _ _ => (machine_result.Error, s))
                      | .Loc _ _ => (machine_result.Error, s))
                  | .Loc _ _ => (machine_result.Error, s))
              | .Loc _ _ => (machine_result.Error, s))
          | .Install =>
            (match
              ((code_buffer_install (some (state.regs s (state.ptr_reg s))) (some (state.regs s (state.len_reg s)))
                    (some (state.regs s (state.ptr2_reg s)))
                    (mem_load_byte_aux (state.mem s) (state.mem_domain s) (state.be s)) (state.code_buffer s),
                  state.regs s (state.link_reg s)) :
                Option (List (word (Fin 8)) × buffer α (Fin 8)) × word_loc α) with
            | (v4, v5) =>
              match v5 with
              | .Word _ => (machine_result.Error, s)
              | .Loc n1 n2 =>
                match v4 with
                | none => (machine_result.Error, s)
                | some v18 =>
                  match v18 with
                  | (bytes, cb) =>
                    match loc_to_pc n1 n2 (state.code s) with
                    | none => (machine_result.Error, s)
                    | some new_pc =>
                      let (cfg, prog) := state.compile_oracle s 0;
                      let new_oracle := shift_seq 1 (state.compile_oracle s);
                      match (state.compile s cfg prog, prog) with
                      | (v2, v3) =>
                        match v3 with
                        | [] => (machine_result.Error, s)
                        | v6 :: _ =>
                          match v2 with
                          | none => (machine_result.Error, s)
                          | some v9 =>
                            match v6 with
                            | .Section k _ _ =>
                              match v9 with
                              | (bytes', cfg') =>
                                if bytes = bytes' ∧ Prod.fst (new_oracle 0) = cfg' then
                                  evaluate
                                    { s with
                                      regs :=
                                        UPDATE (state.ptr_reg s) (wordSem.Loc k 0) fun a =>
                                          get_reg_value (state.cc_regs s 0 a) (state.regs s a) Word,
                                      fp_regs := fun n => state.cc_fp_regs s 0 n, pc := new_pc,
                                      cc_regs := shift_seq 1 (state.cc_regs s),
                                      cc_fp_regs := shift_seq 1 (state.cc_fp_regs s), code := APPEND (state.code s) prog,
                                      compile_oracle := new_oracle, code_buffer := cb,
                                      clock := state.clock s - (1 : Nat) }
                                else (machine_result.Error, s))
          | .Halt =>
            match state.regs s (state.ptr_reg s) with
            | .Word v3 =>
              if v3 = n2w 0 then (machine_result.Halt Success, s) else (machine_result.Halt Resource_limit_hit, s)
            | .Loc _ _ => (machine_result.Error, s)
  termination_by s => s.clock
  decreasing_by
    all_goals first
      | (simp only [inc_pc, dec_clock, upd_pc, upd_reg, asm_inst_clock]; exact Nat.sub_lt (Nat.pos_of_ne_zero (by assumption)) Nat.one_pos)
      | exact Nat.sub_lt (Nat.pos_of_ne_zero (by assumption)) Nat.one_pos
      | (subst_vars
         refine Nat.lt_of_le_of_lt (Nat.le_of_eq (share_mem_op_clock (by assumption))) ?_
         exact Nat.sub_lt (Nat.pos_of_ne_zero (by assumption)) Nat.one_pos)

/- HOL4: ∀s. semantics s =
      if ∃k. FST (evaluate (s with clock := k)) = Error then Fail
      else
        case
          some res. ∃k t outcome.
            evaluate (s with clock := k) = (Halt outcome,t) ∧ res = Terminate outcome t.ffi.io_events
        of
          NONE => Diverge (LUB (IMAGE (λk. fromList (SND (evaluate (s with clock := k))).ffi.io_events) 𝕌(:num)))
        | SOME res => res -/
def semantics {α β γ : Type} (s : state α β γ) : behaviour :=
  if ∃ k, Prod.fst (evaluate { s with clock := k }) = machine_result.Error then Fail
  else
    match
      option_some fun res =>
        ∃ k t outcome,
          evaluate { s with clock := k } = (machine_result.Halt outcome, t) ∧
            res = Terminate outcome (ffi_state.io_events (state.ffi t)) with
    | none =>
      Diverge
        (build_lprefix_lub
          (IMAGE (fun k => llist.fromList (ffi_state.io_events (state.ffi (Prod.snd (evaluate { s with clock := k })))))
            UNIV))
    | some res => res

inductive word8_loc where
  | Byte (_ : word (Fin 8))
  | LocByte (_ : Nat) (_ : Nat) (_ : Nat)
  deriving Inhabited

end labSem

namespace labSem
open HOL
open asm (inst)
open ffi (ffi_state ffiname)
open labLang (line sec)

/- HOL4: asm_fetch s = SOME x ⇒ s.pc < asm_code_length s.code -/
theorem asm_fetch_IMP {γ β α : Type} (s : state α β γ) (x : line) :
    asm_fetch s = some x → state.pc s < asm_code_length (state.code s) := by
  have aux : ∀ (pc : Nat) (code : List sec),
      asm_fetch_aux pc code = some x → pc < asm_code_length code := by
    intro pc code
    induction code generalizing pc with
    | nil => simp [asm_fetch_aux]
    | cons sec rest ih =>
        cases sec with
        | Section k lines md =>
            cases lines with
            | nil =>
                simp only [asm_fetch_aux, asm_code_length]
                intro h
                exact ih pc h
            | cons y ys =>
                have inner : ∀ (pc : Nat) (lines : List line),
                    asm_fetch_aux pc (labLang.Section k lines md :: rest) = some x →
                      pc < asm_code_length (labLang.Section k lines md :: rest) := by
                  intro pc lines
                  induction lines generalizing pc with
                  | nil =>
                      simp [asm_fetch_aux, asm_code_length]
                      exact ih pc
                  | cons y ys ihys =>
                      by_cases hy : is_Label y
                      · simp [asm_fetch_aux, hy, asm_code_length]
                        exact ihys pc
                      · simp [asm_fetch_aux, hy, asm_code_length]
                        by_cases hp : pc = 0
                        · simp [hp]
                        · simp only [hp, ↓reduceIte]
                          intro h
                          have hi := ihys (pc - 1) h
                          omega
                exact inner pc (y :: ys)
  intro h
  exact aux (state.pc s) (state.code s) (by simpa [asm_fetch] using h)

/- HOL4: (asm_inst i s).pc = s.pc ∧ (asm_inst i s).code = s.code ∧ (asm_inst i s).clock = s.clock ∧
  (asm_inst i s).ffi = s.ffi ∧ (asm_inst i s).io_regs = s.io_regs ∧ (asm_inst i s).io_fp_regs = s.io_fp_regs ∧
  (asm_inst i s).cc_regs = s.cc_regs ∧ (asm_inst i s).cc_fp_regs = s.cc_fp_regs ∧ (asm_inst i s).ptr_reg = s.ptr_reg ∧
  (asm_inst i s).len_reg = s.len_reg ∧ (asm_inst i s).ptr2_reg = s.ptr2_reg ∧ (asm_inst i s).len2_reg = s.len2_reg ∧
  (asm_inst i s).link_reg = s.link_reg -/
theorem asm_inst_consts {α β γ : Type} (i : asm.inst) (s : state α β γ) :
    state.pc (asm_inst i s) = state.pc s ∧
      state.code (asm_inst i s) = state.code s ∧
        state.clock (asm_inst i s) = state.clock s ∧
          state.ffi (asm_inst i s) = state.ffi s ∧
            state.io_regs (asm_inst i s) = state.io_regs s ∧
              state.io_fp_regs (asm_inst i s) = state.io_fp_regs s ∧
                state.cc_regs (asm_inst i s) = state.cc_regs s ∧
                  state.cc_fp_regs (asm_inst i s) = state.cc_fp_regs s ∧
                    state.ptr_reg (asm_inst i s) = state.ptr_reg s ∧
                      state.len_reg (asm_inst i s) = state.len_reg s ∧
                        state.ptr2_reg (asm_inst i s) = state.ptr2_reg s ∧
                          state.len2_reg (asm_inst i s) = state.len2_reg s ∧
                            state.link_reg (asm_inst i s) = state.link_reg s := by
  let C : state α β γ → Prop := fun t =>
    state.pc t = state.pc s ∧ state.code t = state.code s ∧ state.clock t = state.clock s ∧
      state.ffi t = state.ffi s ∧ state.io_regs t = state.io_regs s ∧
      state.io_fp_regs t = state.io_fp_regs s ∧ state.cc_regs t = state.cc_regs s ∧
      state.cc_fp_regs t = state.cc_fp_regs s ∧ state.ptr_reg t = state.ptr_reg s ∧
      state.len_reg t = state.len_reg s ∧ state.ptr2_reg t = state.ptr2_reg s ∧
      state.len2_reg t = state.len2_reg s ∧ state.link_reg t = state.link_reg s
  have hupr : ∀ r w, C (upd_reg r w s) := by intro r w; simp [C, upd_reg]
  have hupm : ∀ a w, C (upd_mem a w s) := by intro a w; simp [C, upd_mem]
  have hassert : ∀ b, C (assert b s) := by intro b; simp [C, assert]
  have hml : ∀ r a, C (mem_load r a s) := by
    intro r a
    unfold mem_load
    split <;> simp [C, assert, upd_reg]
  have hms : ∀ r a, C (mem_store r a s) := by
    intro r a
    unfold mem_store
    split <;> simp [C, assert, upd_mem]
  have hml32 : ∀ r a, C (mem_load32 r a s) := by
    intro r a
    unfold mem_load32
    split <;> simp [C, assert, upd_reg]
    split <;> simp [C, assert, upd_reg]
  have hms32 : ∀ r a, C (mem_store32 r a s) := by
    intro r a
    unfold mem_store32
    split <;> simp [C, assert, upd_mem]
    cases h : state.regs s r <;> simp [h, C, assert, upd_mem]
    split <;> simp [C, assert, upd_mem]
  have hmlb : ∀ r a, C (mem_load_byte r a s) := by
    intro r a
    unfold mem_load_byte
    split <;> simp [C, assert, upd_reg]
    split <;> simp [C, assert, upd_reg]
  have hmsb : ∀ r a, C (mem_store_byte r a s) := by
    intro r a
    unfold mem_store_byte
    split <;> simp [C, assert, upd_mem]
    cases h : state.regs s r <;> simp [h, C, assert, upd_mem]
    split <;> simp [C, assert, upd_mem]
  have harith : ∀ a, C (arith_upd a s) := by
    intro a
    cases a <;> simp [arith_upd, C, assert, upd_reg, binop_upd] <;>
      (repeat' split) <;> try simp [C, assert, upd_reg, binop_upd]
  have hfp : ∀ a, C (fp_upd a s) := by
    intro a
    cases a <;> simp [fp_upd, C, assert, upd_reg, upd_fp_reg] <;>
      (repeat' split) <;> try simp [C, assert, upd_reg, upd_fp_reg]
  cases i with
  | Skip => simp [asm_inst, C]
  | Const r w => exact hupr r (wordSem.Word (i2w w))
  | Arith a => exact harith a
  | Mem m r a =>
      cases m with
      | Load => exact hml r a
      | Store => exact hms r a
      | Load32 => exact hml32 r a
      | Store32 => exact hms32 r a
      | Load8 => exact hmlb r a
      | Store8 => exact hmsb r a
      | Load16 => exact hassert False
      | Store16 => exact hassert False
  | FP a => exact hfp a

end labSem
