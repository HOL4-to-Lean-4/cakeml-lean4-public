import CakeML.Compiler.Encoders.Asm.Asm
import CakeML.Prelude.IeeeConversions
import CakeML.Prelude.WordDivision
import CakeML.Prelude.SemanticsSizes
import CakeML.Prelude.TypeDefinition
import CakeML.Semantics.FpSem
import CakeML.Misc.Misc

open Classical
noncomputable section
namespace asmSem
open HOL

/- HOL4: Datatype:
  asm_state =
    <| regs       : num -> 'a word
     ; fp_regs    : num -> word64
     ; mem        : 'a word -> word8
     ; mem_domain : 'a word set
     ; pc         : 'a word
     ; lr         : reg
     ; align      : num
     ; be         : bool
     ; failed     : bool
     |> -/
structure asm_state (α : Type) where
  regs : Nat → word α
  fp_regs : Nat → word64
  mem : word α → word8
  mem_domain : set (word α)
  pc : word α
  lr : asm.reg
  align : Nat
  be : Prop
  failed : Prop

variable {α β : Type}

instance : Inhabited (asm_state α) :=
  ⟨⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => False, 0, 0, 0, False, False⟩⟩

/- HOL4: asm_state_CASE (asm_state a0 a1 a2 a3 a4 a5 a6 a7 a8) f =
    f a0 a1 a2 a3 a4 a5 a6 a7 a8 -/
def asm_state_CASE (s : asm_state α)
    (f : (Nat → word α) → (Nat → word64) → (word α → word8) → set (word α) →
         word α → asm.reg → Nat → Prop → Prop → β) : β :=
  f s.regs s.fp_regs s.mem s.mem_domain s.pc s.lr s.align s.be s.failed

/- HOL4: asm_state_size f0 (asm_state a0 a1 a2 a3 a4 a5 a6 a7 a8) =
    1 + (w2n a4 + (a5 + (a6 + (bool_size a7 + bool_size a8)))) -/
def asm_state_size (_f0 : α → Nat) (s : asm_state α) : Nat :=
  1 + (w2n s.pc + (s.lr + (s.align + (bool_size s.be + bool_size s.failed))))

/- HOL4: (∀a. asm_state_ABS (asm_state_REP a) = a) ∧
    ∀r. (λx. T) r ⇔ asm_state_REP (asm_state_ABS r) = r -/
opaque asm_state_bij : HOL.Aux.DatatypeBijection
    ((Nat → word α) × (Nat → word64) × (word α → word8) × set (word α) ×
      word α × asm.reg × Nat × Prop × Prop) (asm_state α) := {
  abs := fun (a,b,c,d,e,f,g,h,i) => ⟨a,b,c,d,e,f,g,h,i⟩
  rep := fun s => (s.regs,s.fp_regs,s.mem,s.mem_domain,s.pc,s.lr,s.align,s.be,s.failed)
  abs_rep := by intro s; rfl
  rep_abs := by intro r; rfl
}

/- HOL4: ∀a. asm_state_ABS (asm_state_REP a) = a -/
def asm_state_ABS := (asm_state_bij (α := α)).abs

/- HOL4: ∀r. (λx. T) r ⇔ asm_state_REP (asm_state_ABS r) = r -/
def asm_state_REP := (asm_state_bij (α := α)).rep

/- HOL4: asm_state_CONS = asm_state_ABS -/
abbrev asm_state_CONS := asm_state_ABS (α := α)

namespace asm_state

/- HOL4: asm_state f f0 f1 f2 c n n0 b b0 with regs updated_by f3 =
    asm_state (f3 f) f0 f1 f2 c n n0 b b0 -/
def regs_fupd (f : (Nat → word α) → Nat → word α) (s : asm_state α) :=
  { s with regs := f s.regs }

/- HOL4: asm_state f f0 f1 f2 c n n0 b b0 with fp_regs updated_by f3 =
    asm_state f (f3 f0) f1 f2 c n n0 b b0 -/
def fp_regs_fupd (f : (Nat → word64) → Nat → word64) (s : asm_state α) :=
  { s with fp_regs := f s.fp_regs }

/- HOL4: asm_state f f0 f1 f2 c n n0 b b0 with mem updated_by f3 =
    asm_state f f0 (f3 f1) f2 c n n0 b b0 -/
def mem_fupd (f : (word α → word8) → word α → word8) (s : asm_state α) :=
  { s with mem := f s.mem }

/- HOL4: asm_state f f0 f1 f2 c n n0 b b0 with mem_domain updated_by f3 =
    asm_state f f0 f1 (f3 f2) c n n0 b b0 -/
def mem_domain_fupd (f : set (word α) → set (word α)) (s : asm_state α) :=
  { s with mem_domain := f s.mem_domain }

/- HOL4: asm_state f f0 f1 f2 c n n0 b b0 with pc updated_by f3 =
    asm_state f f0 f1 f2 (f3 c) n n0 b b0 -/
def pc_fupd (f : word α → word α) (s : asm_state α) :=
  { s with pc := f s.pc }

/- HOL4: asm_state f f0 f1 f2 c n n0 b b0 with lr updated_by f3 =
    asm_state f f0 f1 f2 c (f3 n) n0 b b0 -/
def lr_fupd (f : asm.reg → asm.reg) (s : asm_state α) :=
  { s with lr := f s.lr }

/- HOL4: asm_state f f0 f1 f2 c n n0 b b0 with align updated_by f3 =
    asm_state f f0 f1 f2 c n (f3 n0) b b0 -/
def align_fupd (f : Nat → Nat) (s : asm_state α) :=
  { s with align := f s.align }

/- HOL4: asm_state f f0 f1 f2 c n n0 b b0 with be updated_by f3 =
    asm_state f f0 f1 f2 c n n0 (f3 b) b0 -/
def be_fupd (f : Prop → Prop) (s : asm_state α) :=
  { s with be := f s.be }

/- HOL4: asm_state f f0 f1 f2 c n n0 b b0 with failed updated_by f3 =
    asm_state f f0 f1 f2 c n n0 b (f3 b0) -/
def failed_fupd (f : Prop → Prop) (s : asm_state α) :=
  { s with failed := f s.failed }

end asm_state

/- HOL4: upd_pc pc s = s with pc := pc -/
def upd_pc (pc : word α) (s : asm_state α) : asm_state α := { s with pc := pc }

/- HOL4: upd_reg r v s = s with regs := (r =+ v) s.regs -/
def upd_reg (r : asm.reg) (v : word α) (s : asm_state α) : asm_state α :=
  { s with regs := UPDATE r v s.regs }

/- HOL4: upd_fp_reg r v s = s with fp_regs := (r =+ v) s.fp_regs -/
def upd_fp_reg (r : asm.fp_reg) (v : word64) (s : asm_state α) : asm_state α :=
  { s with fp_regs := UPDATE r v s.fp_regs }

/- HOL4: upd_mem a b s = s with mem := (a =+ b) s.mem -/
def upd_mem (a : word α) (b : word8) (s : asm_state α) : asm_state α :=
  { s with mem := UPDATE a b s.mem }

/- HOL4: read_reg r s = s.regs r -/
def read_reg (r : asm.reg) (s : asm_state α) : word α := s.regs r

/- HOL4: read_fp_reg r s = s.fp_regs r -/
def read_fp_reg (r : asm.fp_reg) (s : asm_state α) : word64 := s.fp_regs r

/- HOL4: read_mem a s = s.mem a -/
def read_mem (a : word α) (s : asm_state α) : word8 := s.mem a

/- HOL4: assert b s = s with failed := (~b \/ s.failed) -/
def «assert» (b : Prop) (s : asm_state α) : asm_state α :=
  { s with failed := ¬b ∨ s.failed }

/- HOL4: (reg_imm (Reg r) s = read_reg r s) /\
  (reg_imm (Imm i) s = i2w i) -/
def reg_imm : asm.reg_imm → asm_state α → word α
  | .Reg r, s => read_reg r s
  | .Imm i, _ => i2w i

/- HOL4: (binop_upd r Add w1 w2 = upd_reg r (w1 + w2)) /\
  (binop_upd r Sub w1 w2 = upd_reg r (w1 - w2)) /\
  (binop_upd r And w1 w2 = upd_reg r (word_and w1 w2)) /\
  (binop_upd r Or w1 w2  = upd_reg r (word_or w1 w2)) /\
  (binop_upd r Xor w1 w2 = upd_reg r (word_xor w1 w2)) -/
def binop_upd (r : asm.reg) : asm.binop → word α → word α → asm_state α → asm_state α
  | .Add, w1, w2 => upd_reg r (w1 + w2)
  | .Sub, w1, w2 => upd_reg r (w1 - w2)
  | .And, w1, w2 => upd_reg r (word_and w1 w2)
  | .Or, w1, w2 => upd_reg r (word_or w1 w2)
  | .Xor, w1, w2 => upd_reg r (word_xor w1 w2)

/- HOL4: is_test c <=> (c = Test) \/ (c = NotTest) -/
def is_test (c : asm.cmp) : Prop := c = .Test ∨ c = .NotTest

/- HOL4: (word_shift Lsl w n = w << n) /\
  (word_shift Lsr w n = w >>> n) /\
  (word_shift Asr w n = w >> n) /\
  (word_shift Ror w n = word_ror w n) -/
def word_shift : ast.shift → word α → Nat → word α
  | .Lsl, w, n => word_lsl w n
  | .Lsr, w, n => word_lsr w n
  | .Asr, w, n => word_asr w n
  | .Ror, w, n => word_ror w n

/- HOL4:
  (arith_upd (Binop b r1 r2 (ri:reg_imm)) s =
     binop_upd r1 b (read_reg r2 s) (reg_imm ri s) s) /\
  (arith_upd (Shift l r1 r2 ri) s =
     assert (case ri of Reg r => w2n (read_reg r s) < dimindex (:'a) | _ => T) $
       upd_reg r1 (word_shift l (read_reg r2 s) (w2n (reg_imm ri s))) s) /\
  (arith_upd (Div r1 r2 r3) s =
     let q = read_reg r3 s in
       assert (q <> 0w) (upd_reg r1 (read_reg r2 s / q) s)) /\
  (arith_upd (LongMul r1 r2 r3 r4) (s : 'a asm_state) =
     let r = w2n (read_reg r3 s) * w2n (read_reg r4 s)
     in
       upd_reg r2 (n2w r) (upd_reg r1 (n2w (r DIV dimword (:'a))) s)) /\
  (arith_upd (LongDiv r1 r2 r3 r4 r5) (s : 'a asm_state) =
     let n = w2n (read_reg r3 s) * dimword (:'a) + w2n (read_reg r4 s) in
     let d = w2n (read_reg r5 s) in
     let q = n DIV d
     in
       assert (d <> 0 /\ q < dimword (:'a))
         (upd_reg r1 (n2w q) (upd_reg r2 (n2w (n MOD d)) s))) /\
  (arith_upd (AddCarry r1 r2 r3 r4) (s : 'a asm_state) =
     let r = w2n (read_reg r2 s) + w2n (read_reg r3 s) +
             (if read_reg r4 s = 0w then 0 else 1)
     in
       upd_reg r4 (if dimword (:'a) <= r then 1w else 0w)
         (upd_reg r1 (n2w r) s)) /\
  (arith_upd (AddOverflow r1 r2 r3 r4) (s : 'a asm_state) =
     let w2 = read_reg r2 s in
     let w3 = read_reg r3 s
     in
       upd_reg r4 (if w2i (w2 + w3) <> w2i w2 + w2i w3 then 1w else 0w)
         (upd_reg r1 (w2 + w3) s)) /\
  (arith_upd (SubOverflow r1 r2 r3 r4) (s : 'a asm_state) =
     let w2 = read_reg r2 s in
     let w3 = read_reg r3 s
     in
       upd_reg r4 (if w2i (w2 - w3) <> w2i w2 - w2i w3 then 1w else 0w)
         (upd_reg r1 (w2 - w3) s)) /\
  (arith_upd (IMul rd ra rb ro) (s : 'a asm_state) =
     let a = read_reg ra s in
     let b = read_reg rb s in
       upd_reg ro (if w2i (a * b) <> w2i a * w2i b then 1w else 0w)
         (upd_reg rd (a * b) s)) /\
  (arith_upd (IDiv rq rr ra rb) (s : 'a asm_state) =
     let a = w2i (read_reg ra s) in
     let b = w2i (read_reg rb s) in
     let q = a quot b in
     let wq = i2w q : 'a word in
       assert (b <> 0 /\ w2i wq = q)
         (upd_reg rq wq (upd_reg rr (i2w (a rem b)) s))) -/
def arith_upd : asm.arith → asm_state α → asm_state α
  | .Binop b r1 r2 ri, s =>
      binop_upd r1 b (read_reg r2 s) (reg_imm ri s) s
  | .Shift l r1 r2 ri, s =>
      «assert» (match ri with | .Reg r => w2n (read_reg r s) < dimindex α | .Imm _ => True)
        (upd_reg r1 (word_shift l (read_reg r2 s) (w2n (reg_imm ri s))) s)
  | .Div r1 r2 r3, s =>
      let q := read_reg r3 s
      «assert» (q ≠ 0) (upd_reg r1 (word_quot (read_reg r2 s) q) s)
  | .LongMul r1 r2 r3 r4, s =>
      let r := w2n (read_reg r3 s) * w2n (read_reg r4 s)
      upd_reg r2 (n2w r) (upd_reg r1 (n2w (r / dimword α)) s)
  | .LongDiv r1 r2 r3 r4 r5, s =>
      let n := w2n (read_reg r3 s) * dimword α + w2n (read_reg r4 s)
      let d := w2n (read_reg r5 s)
      let q := n / d
      «assert» (d ≠ 0 ∧ q < dimword α)
        (upd_reg r1 (n2w q) (upd_reg r2 (n2w (n % d)) s))
  | .AddCarry r1 r2 r3 r4, s =>
      let r := w2n (read_reg r2 s) + w2n (read_reg r3 s) +
        (if read_reg r4 s = 0 then 0 else 1)
      upd_reg r4 (if dimword α ≤ r then 1 else 0) (upd_reg r1 (n2w r) s)
  | .AddOverflow r1 r2 r3 r4, s =>
      let w2 := read_reg r2 s
      let w3 := read_reg r3 s
      upd_reg r4 (if w2i (w2 + w3) ≠ w2i w2 + w2i w3 then 1 else 0)
        (upd_reg r1 (w2 + w3) s)
  | .SubOverflow r1 r2 r3 r4, s =>
      let w2 := read_reg r2 s
      let w3 := read_reg r3 s
      upd_reg r4 (if w2i (w2 - w3) ≠ w2i w2 - w2i w3 then 1 else 0)
        (upd_reg r1 (w2 - w3) s)
  | .IMul rd ra rb ro, s =>
      let a := read_reg ra s
      let b := read_reg rb s
      upd_reg ro (if w2i (a * b) ≠ w2i a * w2i b then 1 else 0)
        (upd_reg rd (a * b) s)
  | .IDiv rq rr ra rb, s =>
      let a := w2i (read_reg ra s)
      let b := w2i (read_reg rb s)
      let q := int_quot a b
      let wq : word α := i2w q
      «assert» (b ≠ 0 ∧ w2i wq = q)
        (upd_reg rq wq (upd_reg rr (i2w (int_rem a b)) s))

/- HOL4:
  (fp_upd (FPLess r d1 d2) s =
     upd_reg r (if fp64_lessThan (read_fp_reg d1 s) (read_fp_reg d2 s)
                  then 1w
                else 0w) s) /\
  (fp_upd (FPLessEqual r d1 d2) s =
     upd_reg r (if fp64_lessEqual (read_fp_reg d1 s) (read_fp_reg d2 s)
                  then 1w
                else 0w) s) /\
  (fp_upd (FPEqual r d1 d2) s =
     upd_reg r (if fp64_equal (read_fp_reg d1 s) (read_fp_reg d2 s)
                  then 1w
                else 0w) s) /\
  (fp_upd (FPMov d1 d2) s = upd_fp_reg d1 (read_fp_reg d2 s) s) /\
  (fp_upd (FPAbs d1 d2) s = upd_fp_reg d1 (fp64_abs (read_fp_reg d2 s)) s) /\
  (fp_upd (FPNeg d1 d2) s = upd_fp_reg d1 (fp64_negate (read_fp_reg d2 s)) s) /\
  (fp_upd (FPSqrt d1 d2) s =
     upd_fp_reg d1 (fix_NaN (fp64_sqrt roundTiesToEven (read_fp_reg d2 s))) s) /\
  (fp_upd (FPAdd d1 d2 d3) s =
     upd_fp_reg d1
       (fix_NaN (fp64_add roundTiesToEven (read_fp_reg d2 s) (read_fp_reg d3 s))) s) /\
  (fp_upd (FPSub d1 d2 d3) s =
     upd_fp_reg d1
       (fix_NaN (fp64_sub roundTiesToEven (read_fp_reg d2 s) (read_fp_reg d3 s))) s) /\
  (fp_upd (FPMul d1 d2 d3) s =
     upd_fp_reg d1
       (fix_NaN (fp64_mul roundTiesToEven (read_fp_reg d2 s) (read_fp_reg d3 s))) s) /\
  (fp_upd (FPDiv d1 d2 d3) s =
     upd_fp_reg d1
       (fix_NaN (fp64_div roundTiesToEven (read_fp_reg d2 s) (read_fp_reg d3 s))) s) /\
  (fp_upd (FPFma d1 d2 d3) s =
     upd_fp_reg d1
       (fix_NaN (fp64_mul_add roundTiesToEven (read_fp_reg d2 s) (read_fp_reg d3 s) (read_fp_reg d1 s))) s) /\
  (fp_upd (FPMovToReg r1 r2 d) (s : 'a asm_state) =
     if dimindex(:'a) = 64 then
       upd_reg r1 (w2w (read_fp_reg d s)) s
     else let v = read_fp_reg d s in
       upd_reg r2 ((63 >< 32) v) (upd_reg r1 ((31 >< 0) v) s)) /\
  (fp_upd (FPMovFromReg d r1 r2) (s : 'a asm_state) =
     upd_fp_reg d
       (if dimindex(:'a) = 64 then
          w2w (read_reg r1 s)
        else
          read_reg r2 s @@ read_reg r1 s) s) /\
  (fp_upd (FPToInt d1 d2) (s : 'a asm_state) =
     case fp64_to_int roundTiesToEven (read_fp_reg d2 s) of
         SOME i =>
           let w = i2w i : word32 in
             (if dimindex(:'a) = 64 then
                upd_fp_reg d1 (w2w w)
              else let (h, l) = if ODD d1 then (63, 32) else (31, 0) in
                     upd_fp_reg (d1 DIV 2)
                       (bit_field_insert h l w (read_fp_reg (d1 DIV 2) s)))
                (assert (w2i w = i) s)
      | _ => assert F s) /\
  (fp_upd (FPFromInt d1 d2) (s : 'a asm_state) =
     let i = if dimindex(:'a) = 64 then
               w2i ((31 >< 0) (read_fp_reg d2 s) : word32)
             else let v = read_fp_reg (d2 DIV 2) s in
               w2i (if ODD d2 then (63 >< 32) v else (31 >< 0) v : 'a word)
     in
       upd_fp_reg d1 (int_to_fp64 roundTiesToEven i) s) -/
def fp_upd : asm.fp → asm_state α → asm_state α
  | .FPLess r d1 d2, s =>
      upd_reg r (if fp64_lessThan (read_fp_reg d1 s) (read_fp_reg d2 s) then 1 else 0) s
  | .FPLessEqual r d1 d2, s =>
      upd_reg r (if fp64_lessEqual (read_fp_reg d1 s) (read_fp_reg d2 s) then 1 else 0) s
  | .FPEqual r d1 d2, s =>
      upd_reg r (if fp64_equal (read_fp_reg d1 s) (read_fp_reg d2 s) then 1 else 0) s
  | .FPMov d1 d2, s => upd_fp_reg d1 (read_fp_reg d2 s) s
  | .FPAbs d1 d2, s => upd_fp_reg d1 (fp64_abs (read_fp_reg d2 s)) s
  | .FPNeg d1 d2, s => upd_fp_reg d1 (fp64_negate (read_fp_reg d2 s)) s
  | .FPSqrt d1 d2, s =>
      upd_fp_reg d1 (fpSem.fix_NaN (fp64_sqrt roundTiesToEven (read_fp_reg d2 s))) s
  | .FPAdd d1 d2 d3, s =>
      upd_fp_reg d1
        (fpSem.fix_NaN (fp64_add roundTiesToEven (read_fp_reg d2 s) (read_fp_reg d3 s))) s
  | .FPSub d1 d2 d3, s =>
      upd_fp_reg d1
        (fpSem.fix_NaN (fp64_sub roundTiesToEven (read_fp_reg d2 s) (read_fp_reg d3 s))) s
  | .FPMul d1 d2 d3, s =>
      upd_fp_reg d1
        (fpSem.fix_NaN (fp64_mul roundTiesToEven (read_fp_reg d2 s) (read_fp_reg d3 s))) s
  | .FPDiv d1 d2 d3, s =>
      upd_fp_reg d1
        (fpSem.fix_NaN (fp64_div roundTiesToEven (read_fp_reg d2 s) (read_fp_reg d3 s))) s
  | .FPFma d1 d2 d3, s =>
      upd_fp_reg d1 (fpSem.fix_NaN (fp64_mul_add roundTiesToEven
        (read_fp_reg d2 s) (read_fp_reg d3 s) (read_fp_reg d1 s))) s
  | .FPMovToReg r1 r2 d, s =>
      if dimindex α = 64 then upd_reg r1 (w2w (read_fp_reg d s)) s
      else
        let v := read_fp_reg d s
        upd_reg r2 (word_extract 63 32 v) (upd_reg r1 (word_extract 31 0 v) s)
  | .FPMovFromReg d r1 r2, s =>
      upd_fp_reg d
        (if dimindex α = 64 then w2w (read_reg r1 s)
         else
           -- HOL4 word_join uses the sum width, which is one for infinite α.
           let hi : word (Sum α α) := w2w (read_reg r2 s)
           let lo : word (Sum α α) := w2w (read_reg r1 s)
           w2w (word_or (word_lsl hi (dimindex α)) lo)) s
  | .FPToInt d1 d2, s =>
      match fp64_to_int roundTiesToEven (read_fp_reg d2 s) with
      | some i =>
          let w : word32 := i2w i
          let checked := «assert» (w2i w = i) s
          if dimindex α = 64 then upd_fp_reg d1 (w2w w) checked
          else
            let (h, l) := if ODD d1 then (63, 32) else (31, 0)
            upd_fp_reg (d1 / 2) (bit_field_insert h l w (read_fp_reg (d1 / 2) s)) checked
      | none => «assert» False s
  | .FPFromInt d1 d2, s =>
      let i :=
        if dimindex α = 64 then w2i (word_extract 31 0 (read_fp_reg d2 s) : word32)
        else
          let v := read_fp_reg (d2 / 2) s
          w2i (if ODD d2 then word_extract 63 32 v else word_extract 31 0 v : word α)
      upd_fp_reg d1 (int_to_fp64 roundTiesToEven i) s

/- HOL4: addr (Addr r offset) s = read_reg r s + i2w offset -/
def addr : asm.addr → asm_state α → word α
  | .Addr r offset, s => read_reg r s + i2w offset

/- HOL4: (read_mem_word a 0 s = (0w:'a word,s)) /\
  (read_mem_word a (SUC n) s =
     let (w,s1) = read_mem_word (if s.be then a - 1w else a + 1w) n s in
       (word_or (w << 8) (w2w (read_mem a s1)),
          assert (a IN s1.mem_domain) s1)) -/
def read_mem_word : word β → Nat → asm_state β → word α × asm_state β
  | _, 0, s => (0, s)
  | a, n + 1, s =>
      let (w, s1) := read_mem_word (if s.be then a - 1 else a + 1) n s
      (word_or (word_lsl w 8) (w2w (read_mem a s1)), «assert» (a ∈ s1.mem_domain) s1)

/- HOL4: mem_load n r a s =
    let a = addr a s in
    let (w,s) = read_mem_word (if s.be then a + n2w (n - 1) else a) n s in
    let s = upd_reg r w s in
      assert (aligned (LOG2 n) a) s -/
def mem_load (n : Nat) (r : asm.reg) (a : asm.addr) (s : asm_state α) : asm_state α :=
  let a := addr a s
  let (w, s) := read_mem_word (α := α) (if s.be then a + n2w (n - 1) else a) n s
  let s := upd_reg r w s
  «assert» (aligned (LOG2 n) a) s

/- HOL4: (write_mem_word a 0 w s = s) /\
  (write_mem_word a (SUC n) w s =
     let s1 = write_mem_word (if s.be then a - 1w else a + 1w) n (w >>> 8) s in
       assert (a IN s1.mem_domain) (upd_mem a (w2w w) s1)) -/
def write_mem_word : word α → Nat → word β → asm_state α → asm_state α
  | _, 0, _, s => s
  | a, n + 1, w, s =>
      let s1 := write_mem_word (if s.be then a - 1 else a + 1) n (word_lsr w 8) s
      «assert» (a ∈ s1.mem_domain) (upd_mem a (w2w w) s1)

/- HOL4: mem_store n r a s =
    let a = addr a s in
    let w = read_reg r s in
    let s = write_mem_word (if s.be then a + n2w (n - 1) else a) n w s in
      assert (aligned (LOG2 n) a) s -/
def mem_store (n : Nat) (r : asm.reg) (a : asm.addr) (s : asm_state α) : asm_state α :=
  let a := addr a s
  let w := read_reg r s
  let s := write_mem_word (if s.be then a + n2w (n - 1) else a) n w s
  «assert» (aligned (LOG2 n) a) s

/- HOL4: (mem_op Load r a = mem_load (dimindex (:'a) DIV 8) r a) /\
  (mem_op Store r a = mem_store (dimindex (:'a) DIV 8) r a) /\
  (mem_op Load8 r a = mem_load 1 r a) /\
  (mem_op Store8 r a = mem_store 1 r a) /\
  (mem_op Load16 r a = mem_load 2 r a) /\
  (mem_op Store16 r a = mem_store 2 r a) /\
  (mem_op Load32 r a = (mem_load 4 r a) :'a asm_state -> 'a asm_state) /\
  (mem_op Store32 r a = mem_store 4 r a) -/
def mem_op : asm.memop → asm.reg → asm.addr → asm_state α → asm_state α
  | .Load, r, a => mem_load (dimindex α / 8) r a
  | .Store, r, a => mem_store (dimindex α / 8) r a
  | .Load8, r, a => mem_load 1 r a
  | .Store8, r, a => mem_store 1 r a
  | .Load16, r, a => mem_load 2 r a
  | .Store16, r, a => mem_store 2 r a
  | .Load32, r, a => mem_load 4 r a
  | .Store32, r, a => mem_store 4 r a

/- HOL4: (inst Skip s = s) /\
  (inst (Const r imm) s = upd_reg r (i2w imm) s) /\
  (inst (Arith x) s = arith_upd x s) /\
  (inst (Mem m r a) s = mem_op m r a s) /\
  (inst (FP fp) s = fp_upd fp s) -/
def inst : asm.inst → asm_state α → asm_state α
  | .Skip, s => s
  | .Const r imm, s => upd_reg r (i2w imm) s
  | .Arith x, s => arith_upd x s
  | .Mem m r a, s => mem_op m r a s
  | .FP fp, s => fp_upd fp s

/- HOL4: jump_to_offset w s = upd_pc (s.pc + i2w w) s -/
def jump_to_offset (w : Int) (s : asm_state α) : asm_state α :=
  upd_pc (s.pc + i2w w) s

/- HOL4: (asm (Inst i) pc s = upd_pc pc (inst i s)) /\
  (asm (Jump l) pc s = jump_to_offset l s) /\
  (asm (JumpCmp cmp r ri l) pc s =
     if word_cmp cmp (read_reg r s) (reg_imm ri s)
     then jump_to_offset l s
     else upd_pc pc s) /\
  (asm (Call l) pc s = jump_to_offset l (upd_reg s.lr pc s)) /\
  (asm (JumpReg r) pc s =
     let a = read_reg r s in upd_pc a (assert (aligned s.align a) s)) /\
  (asm (Loc r l) pc s = upd_pc pc (upd_reg r (s.pc + i2w l) s)) -/
def asm : asm.asm → word α → asm_state α → asm_state α
  | .Inst i, pc, s => upd_pc pc (inst i s)
  | .Jump l, _, s => jump_to_offset l s
  | .JumpCmp cmp r ri l, pc, s =>
      if asm.word_cmp cmp (read_reg r s) (reg_imm ri s) then jump_to_offset l s
      else upd_pc pc s
  | .Call l, pc, s => jump_to_offset l (upd_reg s.lr pc s)
  | .JumpReg r, _, s =>
      let a := read_reg r s
      upd_pc a («assert» (aligned s.align a) s)
  | .Loc r l, pc, s => upd_pc pc (upd_reg r (s.pc + i2w l) s)

/- HOL4: asm_step c s1 i s2 <=>
    bytes_in_memory s1.pc (c.encode i) s1.mem s1.mem_domain /\
    (case c.link_reg of SOME r => s1.lr = r | NONE => T) /\
    (s1.be = c.big_endian) /\
    (s1.align = c.code_alignment) /\
    (asm i (s1.pc + n2w (LENGTH (c.encode i))) s1 = s2) /\
    ~s2.failed /\ asm_ok i c -/
def asm_step (c : asm.asm_config) (s1 : asm_state α) (i : asm.asm) (s2 : asm_state α) : Prop :=
  misc.bytes_in_memory s1.pc (c.encode i) s1.mem s1.mem_domain ∧
  (match c.link_reg with | some r => s1.lr = r | none => True) ∧
  (s1.be ↔ c.big_endian) ∧ s1.align = c.code_alignment ∧
  asm i (s1.pc + n2w (c.encode i).length) s1 = s2 ∧
  ¬s2.failed ∧ asm.asm_ok i c

end asmSem
end
