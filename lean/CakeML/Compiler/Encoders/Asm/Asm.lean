import CakeML.Semantics.Ast
import CakeML.Prelude.Words
import CakeML.Prelude.RatBasis

open Classical
noncomputable section
namespace asm
open HOL 

/- HOL4: Type reg = ``:num`` -/
abbrev reg := Nat
/- HOL4: Type fp_reg = ``:num`` -/
abbrev fp_reg := Nat

/- HOL4: reg_imm = Reg reg | Imm int -/
inductive reg_imm where
  | Reg : reg → reg_imm
  | Imm : Int → reg_imm
  deriving Inhabited
export reg_imm (Reg Imm)

/- HOL4: binop = Add | Sub | And | Or | Xor -/
inductive binop where
  | Add
  | Sub
  | And
  | Or
  | Xor
  deriving Inhabited
export binop (Add Sub And Or Xor)

/- HOL4: cmp = Equal | Lower | Less | Test | NotEqual | NotLower | NotLess | NotTest -/
inductive cmp where
  | Equal
  | Lower
  | Less
  | Test
  | NotEqual
  | NotLower
  | NotLess
  | NotTest
  deriving Inhabited
export cmp (Equal Lower Less Test NotEqual NotLower NotLess NotTest)

/- HOL4: arith = Binop binop reg reg reg_imm
        | Shift shift reg reg reg_imm
        | Div reg reg reg
        | LongMul reg reg reg reg
        | LongDiv reg reg reg reg reg
        | AddCarry reg reg reg reg
        | AddOverflow reg reg reg reg
        | SubOverflow reg reg reg reg
        | IMul reg reg reg reg (* product, operands, signed overflow flag *)
        | IDiv reg reg reg reg (* quotient, remainder, dividend, divisor *) -/
inductive arith where
  | Binop : binop → reg → reg → reg_imm → arith
  | Shift : ast.shift → reg → reg → reg_imm → arith
  | Div : reg → reg → reg → arith
  | LongMul : reg → reg → reg → reg → arith
  | LongDiv : reg → reg → reg → reg → reg → arith
  | AddCarry : reg → reg → reg → reg → arith
  | AddOverflow : reg → reg → reg → reg → arith
  | SubOverflow : reg → reg → reg → reg → arith
  | IMul : reg → reg → reg → reg → arith
  | IDiv : reg → reg → reg → reg → arith
  deriving Inhabited
export arith (Binop Shift Div LongMul LongDiv AddCarry AddOverflow SubOverflow IMul IDiv)

/- HOL4: fp = (* orderings *)
       FPLess reg fp_reg fp_reg
     | FPLessEqual reg fp_reg fp_reg
     | FPEqual reg fp_reg fp_reg
       (* unary ops *)
     | FPAbs fp_reg fp_reg (* IEEE754:2008 *)
     | FPNeg fp_reg fp_reg (* IEEE754:2008 *)
     | FPSqrt fp_reg fp_reg
       (* binary ops *)
     | FPAdd fp_reg fp_reg fp_reg
     | FPSub fp_reg fp_reg fp_reg
     | FPMul fp_reg fp_reg fp_reg
     | FPDiv fp_reg fp_reg fp_reg
       (* Ternary ops *)
     | FPFma fp_reg fp_reg fp_reg
       (* moves and converts *)
     | FPMov fp_reg fp_reg
     | FPMovToReg reg reg fp_reg
     | FPMovFromReg fp_reg reg reg
     | FPToInt fp_reg fp_reg
     | FPFromInt fp_reg fp_reg -/
inductive fp where
  | FPLess : reg → fp_reg → fp_reg → fp
  | FPLessEqual : reg → fp_reg → fp_reg → fp
  | FPEqual : reg → fp_reg → fp_reg → fp
  | FPAbs : fp_reg → fp_reg → fp
  | FPNeg : fp_reg → fp_reg → fp
  | FPSqrt : fp_reg → fp_reg → fp
  | FPAdd : fp_reg → fp_reg → fp_reg → fp
  | FPSub : fp_reg → fp_reg → fp_reg → fp
  | FPMul : fp_reg → fp_reg → fp_reg → fp
  | FPDiv : fp_reg → fp_reg → fp_reg → fp
  | FPFma : fp_reg → fp_reg → fp_reg → fp
  | FPMov : fp_reg → fp_reg → fp
  | FPMovToReg : reg → reg → fp_reg → fp
  | FPMovFromReg : fp_reg → reg → reg → fp
  | FPToInt : fp_reg → fp_reg → fp
  | FPFromInt : fp_reg → fp_reg → fp
  deriving Inhabited
export fp (FPLess FPLessEqual FPEqual FPAbs FPNeg FPSqrt FPAdd FPSub FPMul FPDiv FPFma FPMov FPMovToReg FPMovFromReg FPToInt FPFromInt)

/- HOL4: addr = Addr reg int -/
inductive addr where
  | Addr : reg → Int → addr
  deriving Inhabited
export addr (Addr)

/- HOL4: memop = Load  | Load8  | Load16  | Load32
        | Store | Store8 | Store16 | Store32 -/
inductive memop where
  | Load
  | Load8
  | Load16
  | Load32
  | Store
  | Store8
  | Store16
  | Store32
  deriving Inhabited
export memop (Load Load8 Load16 Load32 Store Store8 Store16 Store32)

/- HOL4: inst = Skip
       | Const reg int
       | Arith arith
       | Mem memop reg addr
       | FP fp -/
inductive inst where
  | Skip
  | Const : reg → Int → inst
  | Arith : arith → inst
  | Mem : memop → reg → addr → inst
  | FP : fp → inst
  deriving Inhabited
export inst (Skip Const Arith Mem FP)

/- HOL4: asm = Inst inst
      | Jump int
      | JumpCmp cmp reg reg_imm int
      | Call int
      | JumpReg reg
      | Loc reg int -/
inductive asm where
  | Inst : inst → asm
  | Jump : Int → asm
  | JumpCmp : cmp → reg → reg_imm → Int → asm
  | Call : Int → asm
  | JumpReg : reg → asm
  | Loc : reg → Int → asm
  deriving Inhabited
export asm (Inst Jump JumpCmp Call JumpReg Loc)

/- HOL4: arch_width = Arch32 | Arch64 -/
inductive arch_width where
  | Arch32
  | Arch64
  deriving Inhabited
export arch_width (Arch32 Arch64)

/- HOL4: arch_width_bits Arch32 = 32n /\
  arch_width_bits Arch64 = 64n -/
def arch_width_bits : arch_width → Nat
  | .Arch32 => 32
  | .Arch64 => 64

/- HOL4: arch_bytes Arch32 = 4n /\
  arch_bytes Arch64 = 8n -/
def arch_bytes : arch_width → Nat
  | .Arch32 => 4
  | .Arch64 => 8

/- HOL4: arch_shift Arch32 = 2n /\
  arch_shift Arch64 = 3n -/
def arch_shift : arch_width → Nat
  | .Arch32 => 2
  | .Arch64 => 3

/- HOL4: architecture = ARMv7 | ARMv8 | MIPS | RISC_V | Ag32 | x86_64 -/
inductive architecture where
  | ARMv7
  | ARMv8
  | MIPS
  | RISC_V
  | Ag32
  | x86_64
  deriving Inhabited
export architecture (ARMv7 ARMv8 MIPS RISC_V Ag32 x86_64)

/- HOL4: arch_wordsize ARMv7  = Arch32 /\
  arch_wordsize Ag32   = Arch32 /\
  arch_wordsize ARMv8  = Arch64 /\
  arch_wordsize MIPS   = Arch64 /\
  arch_wordsize RISC_V = Arch64 /\
  arch_wordsize x86_64 = Arch64 -/
def arch_wordsize : architecture → arch_width
  | .ARMv7 | .Ag32 => Arch32
  | .ARMv8 | .MIPS | .RISC_V | .x86_64 => Arch64

/- HOL4: asm_config =
    <| ISA            : architecture
     ; encode         : asm -> word8 list
     ; big_endian     : bool
     ; code_alignment : num
     ; link_reg       : num option
     ; avoid_regs     : num list
     ; reg_count      : num
     ; fp_reg_count   : num  (* set to 0 if float not available *)
     ; two_reg_arith  : bool
     ; valid_imm      : (binop + cmp) -> int -> bool
     ; addr_offset    : int # int
     ; hw_offset      : int # int
     ; byte_offset    : int # int
     ; jump_offset    : int # int
     ; cjump_offset   : int # int
     ; loc_offset     : int # int
     |> -/
structure asm_config where
  ISA : architecture
  encode : asm → List word8
  big_endian : Prop
  code_alignment : Nat
  link_reg : Option Nat
  avoid_regs : List Nat
  reg_count : Nat
  fp_reg_count : Nat
  two_reg_arith : Prop
  valid_imm : Sum binop cmp → Int → Prop
  addr_offset : Int × Int
  hw_offset : Int × Int
  byte_offset : Int × Int
  jump_offset : Int × Int
  cjump_offset : Int × Int
  loc_offset : Int × Int
  deriving Inhabited

/- HOL4: Overload isa_bits = “λc. arch_width_bits (arch_wordsize c.ISA)” -/
abbrev isa_bits (c : asm_config) := arch_width_bits (arch_wordsize c.ISA)

/- HOL4: reg_ok r c <=> r < c.reg_count /\ ~MEM r c.avoid_regs -/
def reg_ok (r : reg) (c : asm_config) : Prop := r < c.reg_count ∧ ¬MEM r c.avoid_regs

/- HOL4: fp_reg_ok d c <=> d < c.fp_reg_count -/
def fp_reg_ok (d : fp_reg) (c : asm_config) : Prop := d < c.fp_reg_count

/- HOL4: (reg_imm_ok b (Reg r) c = reg_ok r c) /\
  (reg_imm_ok b (Imm w) c =
     (* Always permit Xor by -1 in order to provide 1's complement *)
     ((b = INL Xor) /\ (w = -1) \/ c.valid_imm b w)) -/
def reg_imm_ok (b : Sum binop cmp) : reg_imm → asm_config → Prop
  | .Reg r, c => reg_ok r c
  | .Imm w, c => (b = .inl .Xor ∧ w = -1) ∨ c.valid_imm b w

/- HOL4: (arith_ok (Binop b r1 r2 ri) c <=>
     (* note: register to register moves can be implmented with
              "Or" on "two_reg_arith" architectures. *)
     (c.two_reg_arith ==> (r1 = r2) \/ (b = Or) /\ (ri = Reg r2)) /\
     reg_ok r1 c /\ reg_ok r2 c /\ reg_imm_ok (INL b) ri c) /\
  (arith_ok (Shift l r1 r2 ri) c <=>
     (c.two_reg_arith ==> (r1 = r2)) /\
     reg_ok r1 c /\ reg_ok r2 c /\
     (case ri of
      | Imm i => (((i = 0) ==> (l = Lsl)) /\ 0 ≤ i /\ i < & isa_bits c)
      | Reg r =>
        reg_ok r c ∧
        (c.ISA = x86_64 ⇒ r = 1)
      )) /\
  (arith_ok (Div r1 r2 r3) c <=>
     reg_ok r1 c /\ reg_ok r2 c /\ reg_ok r3 c /\
     c.ISA IN {ARMv8; MIPS; RISC_V}) /\
  (arith_ok (LongMul r1 r2 r3 r4) c <=>
     reg_ok r1 c /\ reg_ok r2 c /\ reg_ok r3 c /\ reg_ok r4 c /\
     ((c.ISA = x86_64) ==> (r1 = 2) /\ (r2 = 0) /\ (r3 = 0)) /\
     ((c.ISA = ARMv7) ==> r1 <> r2) /\
     (c.ISA IN {ARMv8; RISC_V; Ag32} ==> r1 <> r3 /\ r1 <> r4)) /\
  (arith_ok (LongDiv r1 r2 r3 r4 r5) c <=>
     (c.ISA = x86_64) /\ (r1 = 0) /\ (r2 = 2) /\ (r3 = 2) /\ (r4 = 0) /\
     reg_ok r5 c) /\
  (arith_ok (AddCarry r1 r2 r3 r4) c <=>
     (c.two_reg_arith ==> (r1 = r2)) /\
     reg_ok r1 c /\ reg_ok r2 c /\ reg_ok r3 c /\ reg_ok r4 c /\
     (((c.ISA = MIPS) \/ (c.ISA = RISC_V)) ==> r1 <> r3 /\ r1 <> r4)) /\
  (arith_ok (AddOverflow r1 r2 r3 r4) c <=>
     (c.two_reg_arith ==> (r1 = r2)) /\
     reg_ok r1 c /\ reg_ok r2 c /\ reg_ok r3 c /\ reg_ok r4 c /\
     (((c.ISA = MIPS) \/ (c.ISA = RISC_V)) ==> r1 <> r3)) /\
  (arith_ok (SubOverflow r1 r2 r3 r4) c <=>
     (c.two_reg_arith ==> (r1 = r2)) /\
     reg_ok r1 c /\ reg_ok r2 c /\ reg_ok r3 c /\ reg_ok r4 c /\
     (((c.ISA = MIPS) \/ (c.ISA = RISC_V)) ==> r1 <> r3)) /\
  (arith_ok (IMul rd ra rb ro) c <=>
     c.ISA IN {x86_64; ARMv7; ARMv8; MIPS; RISC_V} /\
     reg_ok rd c /\ reg_ok ra c /\ reg_ok rb c /\ reg_ok ro c /\
     rd <> ro /\ (c.two_reg_arith ==> rd = ra)) /\
  (arith_ok (IDiv rq rr ra rb) c <=>
     c.ISA IN {x86_64; ARMv8; MIPS; RISC_V} /\
     reg_ok rq c /\ reg_ok rr c /\ reg_ok ra c /\ reg_ok rb c /\
     rq <> rr /\
     (c.ISA = x86_64 ==> rq = 0 /\ rr = 2 /\ ra = 0 /\ rb <> 2)) -/
def arith_ok : arith → asm_config → Prop
  | .Binop b r1 r2 ri, c =>
      (c.two_reg_arith → r1 = r2 ∨ b = .Or ∧ ri = Reg r2) ∧
      reg_ok r1 c ∧ reg_ok r2 c ∧ reg_imm_ok (.inl b) ri c
  | .Shift l r1 r2 ri, c =>
      (c.two_reg_arith → r1 = r2) ∧ reg_ok r1 c ∧ reg_ok r2 c ∧
      match ri with
      | .Imm i => (i = 0 → l = .Lsl) ∧ 0 ≤ i ∧ i < (isa_bits c : Int)
      | .Reg r => reg_ok r c ∧ (c.ISA = x86_64 → r = 1)
  | .Div r1 r2 r3, c =>
      reg_ok r1 c ∧ reg_ok r2 c ∧ reg_ok r3 c ∧ c.ISA ∈ [ARMv8, MIPS, RISC_V]
  | .LongMul r1 r2 r3 r4, c =>
      reg_ok r1 c ∧ reg_ok r2 c ∧ reg_ok r3 c ∧ reg_ok r4 c ∧
      (c.ISA = x86_64 → r1 = 2 ∧ r2 = 0 ∧ r3 = 0) ∧
      (c.ISA = ARMv7 → r1 ≠ r2) ∧ (c.ISA ∈ [ARMv8, RISC_V, Ag32] → r1 ≠ r3 ∧ r1 ≠ r4)
  | .LongDiv r1 r2 r3 r4 r5, c =>
      c.ISA = x86_64 ∧ r1 = 0 ∧ r2 = 2 ∧ r3 = 2 ∧ r4 = 0 ∧ reg_ok r5 c
  | .AddCarry r1 r2 r3 r4, c =>
      (c.two_reg_arith → r1 = r2) ∧ reg_ok r1 c ∧ reg_ok r2 c ∧ reg_ok r3 c ∧ reg_ok r4 c ∧
      (c.ISA = MIPS ∨ c.ISA = RISC_V → r1 ≠ r3 ∧ r1 ≠ r4)
  | .AddOverflow r1 r2 r3 r4, c | .SubOverflow r1 r2 r3 r4, c =>
      (c.two_reg_arith → r1 = r2) ∧ reg_ok r1 c ∧ reg_ok r2 c ∧ reg_ok r3 c ∧ reg_ok r4 c ∧
      (c.ISA = MIPS ∨ c.ISA = RISC_V → r1 ≠ r3)
  | .IMul rd ra rb ro, c =>
      c.ISA ∈ [x86_64, ARMv7, ARMv8, MIPS, RISC_V] ∧
      reg_ok rd c ∧ reg_ok ra c ∧ reg_ok rb c ∧ reg_ok ro c ∧ rd ≠ ro ∧
      (c.two_reg_arith → rd = ra)
  | .IDiv rq rr ra rb, c =>
      c.ISA ∈ [x86_64, ARMv8, MIPS, RISC_V] ∧
      reg_ok rq c ∧ reg_ok rr c ∧ reg_ok ra c ∧ reg_ok rb c ∧ rq ≠ rr ∧
      (c.ISA = x86_64 → rq = 0 ∧ rr = 2 ∧ ra = 0 ∧ rb ≠ 2)

/- HOL4: (fp_ok (FPLess r d1 d2) c <=>
      reg_ok r c /\ fp_reg_ok d1 c /\ fp_reg_ok d2 c) /\
  (fp_ok (FPLessEqual r d1 d2) c <=>
      reg_ok r c /\ fp_reg_ok d1 c /\ fp_reg_ok d2 c) /\
  (fp_ok (FPEqual r d1 d2) c <=>
      reg_ok r c /\ fp_reg_ok d1 c /\ fp_reg_ok d2 c) /\
  (fp_ok (FPAbs d1 d2) c <=>
      (c.two_reg_arith ==> (d1 <> d2)) /\ fp_reg_ok d1 c /\ fp_reg_ok d2 c) /\
  (fp_ok (FPNeg d1 d2) c <=>
      (c.two_reg_arith ==> (d1 <> d2)) /\ fp_reg_ok d1 c /\ fp_reg_ok d2 c) /\
  (fp_ok (FPSqrt d1 d2) c <=> fp_reg_ok d1 c /\ fp_reg_ok d2 c) /\
  (fp_ok (FPAdd d1 d2 d3) c <=>
      (c.two_reg_arith ==> (d1 = d2)) /\
      fp_reg_ok d1 c /\ fp_reg_ok d2 c /\ fp_reg_ok d3 c) /\
  (fp_ok (FPSub d1 d2 d3) c <=>
      (c.two_reg_arith ==> (d1 = d2)) /\
      fp_reg_ok d1 c /\ fp_reg_ok d2 c /\ fp_reg_ok d3 c) /\
  (fp_ok (FPMul d1 d2 d3) c <=>
      (c.two_reg_arith ==> (d1 = d2)) /\
      fp_reg_ok d1 c /\ fp_reg_ok d2 c /\ fp_reg_ok d3 c) /\
  (fp_ok (FPDiv d1 d2 d3) c <=>
      (c.two_reg_arith ==> (d1 = d2)) /\
      fp_reg_ok d1 c /\ fp_reg_ok d2 c /\ fp_reg_ok d3 c) /\
  (fp_ok (FPFma d1 d2 d3) c <=>
      (c.ISA = ARMv7) /\
      2 < c.fp_reg_count /\
      fp_reg_ok d1 c /\ fp_reg_ok d2 c /\ fp_reg_ok d3 c) /\
  (fp_ok (FPMov d1 d2) c <=> fp_reg_ok d1 c /\ fp_reg_ok d2 c) /\
  (fp_ok (FPMovToReg r1 r2 d) c <=>
      reg_ok r1 c /\ ((isa_bits c = 32) ==> r1 <> r2 /\ reg_ok r2 c) /\
      fp_reg_ok d c) /\
  (fp_ok (FPMovFromReg d r1 r2) c <=>
      reg_ok r1 c /\ ((isa_bits c = 32) ==> r1 <> r2 /\ reg_ok r2 c) /\
      fp_reg_ok d c) /\
  (fp_ok (FPToInt r d) c <=> fp_reg_ok r c /\ fp_reg_ok d c) /\
  (fp_ok (FPFromInt d r) c <=> fp_reg_ok r c /\ fp_reg_ok d c) -/
def fp_ok : fp → asm_config → Prop
  | .FPLess r d1 d2, c => reg_ok r c ∧ fp_reg_ok d1 c ∧ fp_reg_ok d2 c
  | .FPLessEqual r d1 d2, c => reg_ok r c ∧ fp_reg_ok d1 c ∧ fp_reg_ok d2 c
  | .FPEqual r d1 d2, c => reg_ok r c ∧ fp_reg_ok d1 c ∧ fp_reg_ok d2 c
  | .FPAbs d1 d2, c => (c.two_reg_arith → (d1 ≠ d2)) ∧ fp_reg_ok d1 c ∧ fp_reg_ok d2 c
  | .FPNeg d1 d2, c => (c.two_reg_arith → (d1 ≠ d2)) ∧ fp_reg_ok d1 c ∧ fp_reg_ok d2 c
  | .FPSqrt d1 d2, c => fp_reg_ok d1 c ∧ fp_reg_ok d2 c
  | .FPAdd d1 d2 d3, c => (c.two_reg_arith → (d1 = d2)) ∧
      fp_reg_ok d1 c ∧ fp_reg_ok d2 c ∧ fp_reg_ok d3 c
  | .FPSub d1 d2 d3, c => (c.two_reg_arith → (d1 = d2)) ∧
      fp_reg_ok d1 c ∧ fp_reg_ok d2 c ∧ fp_reg_ok d3 c
  | .FPMul d1 d2 d3, c => (c.two_reg_arith → (d1 = d2)) ∧
      fp_reg_ok d1 c ∧ fp_reg_ok d2 c ∧ fp_reg_ok d3 c
  | .FPDiv d1 d2 d3, c => (c.two_reg_arith → (d1 = d2)) ∧
      fp_reg_ok d1 c ∧ fp_reg_ok d2 c ∧ fp_reg_ok d3 c
  | .FPFma d1 d2 d3, c => (c.ISA = ARMv7) ∧
      2 < c.fp_reg_count ∧
      fp_reg_ok d1 c ∧ fp_reg_ok d2 c ∧ fp_reg_ok d3 c
  | .FPMov d1 d2, c => fp_reg_ok d1 c ∧ fp_reg_ok d2 c
  | .FPMovToReg r1 r2 d, c => reg_ok r1 c ∧ ((isa_bits c = 32) → r1 ≠ r2 ∧ reg_ok r2 c) ∧
      fp_reg_ok d c
  | .FPMovFromReg d r1 r2, c => reg_ok r1 c ∧ ((isa_bits c = 32) → r1 ≠ r2 ∧ reg_ok r2 c) ∧
      fp_reg_ok d c
  | .FPToInt r d, c => fp_reg_ok r c ∧ fp_reg_ok d c
  | .FPFromInt d r, c => fp_reg_ok r c ∧ fp_reg_ok d c

/- HOL4: cmp_ok (cmp: cmp) r ri c <=> reg_ok r c /\ reg_imm_ok (INR cmp) ri c -/
def cmp_ok (b : cmp) (r : reg) (ri : reg_imm) (c : asm_config) : Prop :=
  reg_ok r c ∧ reg_imm_ok (.inr b) ri c

/- HOL4: int_offset_ok offset w =
  let (min, max) = offset in min:int <= w /\ w <= max:int -/
def int_offset_ok (offset : Int × Int) (w : Int) : Prop := offset.1 ≤ w ∧ w ≤ offset.2

/- HOL4: offset_ok a offset (i:int) =
  let (min, max) = offset in
    min <= i /\ i <= max /\ (&(2 ** a) : int) int_divides i -/
def offset_ok (a : Nat) (offset : Int × Int) (i : Int) : Prop :=
  offset.1 ≤ i ∧ i ≤ offset.2 ∧ int_divides ((2 ^ a : Nat) : Int) i

/- HOL4: Overload addr_offset_ok  = “λc. int_offset_ok c.addr_offset” -/
abbrev addr_offset_ok (c : asm_config) := int_offset_ok c.addr_offset

/- HOL4: Overload hw_offset_ok    = “λc. int_offset_ok c.hw_offset” -/
abbrev hw_offset_ok (c : asm_config) := int_offset_ok c.hw_offset

/- HOL4: Overload byte_offset_ok  = “λc. int_offset_ok c.byte_offset” -/
abbrev byte_offset_ok (c : asm_config) := int_offset_ok c.byte_offset

/- HOL4: Overload jump_offset_ok  = “λc. offset_ok c.code_alignment c.jump_offset” -/
abbrev jump_offset_ok (c : asm_config) := offset_ok c.code_alignment c.jump_offset

/- HOL4: Overload cjump_offset_ok = “λc. offset_ok c.code_alignment c.cjump_offset” -/
abbrev cjump_offset_ok (c : asm_config) := offset_ok c.code_alignment c.cjump_offset

/- HOL4: Overload loc_offset_ok   = “λc. offset_ok c.code_alignment c.loc_offset” -/
abbrev loc_offset_ok (c : asm_config) := offset_ok c.code_alignment c.loc_offset

/- HOL4: (inst_ok Skip c = T) /\
  (inst_ok (Const r w) c = reg_ok r c) /\
  (inst_ok (Arith x) c = arith_ok x c) /\
  (inst_ok (FP x) c = fp_ok x c) /\
  (inst_ok (Mem m r1 (Addr r2 w)) c <=>
     reg_ok r1 c /\ reg_ok r2 c /\
     (if m IN {Load; Store; Load32; Store32} then
        addr_offset_ok c w
      else if m IN {Load16; Store16} then
        hw_offset_ok c w ∧ c.ISA ≠ Ag32
      else
        byte_offset_ok c w)) -/
def inst_ok : inst → asm_config → Prop
  | .Skip, _ => True
  | .Const r _, c => reg_ok r c
  | .Arith x, c => arith_ok x c
  | .FP x, c => fp_ok x c
  | .Mem m r1 (.Addr r2 w), c =>
      reg_ok r1 c ∧ reg_ok r2 c ∧
      (if m ∈ [Load, Store, Load32, Store32] then addr_offset_ok c w
       else if m ∈ [Load16, Store16] then hw_offset_ok c w ∧ c.ISA ≠ Ag32
       else byte_offset_ok c w)

/- HOL4: (asm_ok (Inst i) c <=> inst_ok i c) /\
  (asm_ok (Jump w) c <=> jump_offset_ok c w) /\
  (asm_ok (JumpCmp cmp r ri w) c <=>
     cjump_offset_ok c w /\ cmp_ok cmp r ri c) /\
  (asm_ok (Call w) c <=>
     (case c.link_reg of SOME r => reg_ok r c | NONE => F) /\
     jump_offset_ok c w) /\
  (asm_ok (JumpReg r) c <=> reg_ok r c) /\
  (asm_ok (Loc r w) c <=> reg_ok r c /\ loc_offset_ok c w) -/
def asm_ok : asm → asm_config → Prop
  | .Inst i, c => inst_ok i c
  | .Jump w, c => jump_offset_ok c w
  | .JumpCmp b r ri w, c => cjump_offset_ok c w ∧ cmp_ok b r ri c
  | .Call w, c => (match c.link_reg with | some r => reg_ok r c | none => False) ∧ jump_offset_ok c w
  | .JumpReg r, c => reg_ok r c
  | .Loc r w, c => reg_ok r c ∧ loc_offset_ok c w

/- HOL4: (word_cmp Equal w1 w2 = (w1 = w2)) /\
  (word_cmp Less w1 w2  = (w1 < w2)) /\
  (word_cmp Lower w1 w2 = (w1 <+ w2)) /\
  (word_cmp Test w1 w2  = ((w1 && w2) = 0w)) /\
  (word_cmp NotEqual w1 w2 = (w1 <> w2)) /\
  (word_cmp NotLess w1 w2  = ~(w1 < w2)) /\
  (word_cmp NotLower w1 w2 = ~(w1 <+ w2)) /\
  (word_cmp NotTest w1 w2  = ((w1 && w2) <> 0w)) -/
def word_cmp {α : Type} (b : cmp) (w1 w2 : word α) : Prop :=
  match b with
  | .Equal => w1 = w2
  | .Less => word_lt w1 w2
  | .Lower => word_lo w1 w2
  | .Test => word_and w1 w2 = 0
  | .NotEqual => w1 ≠ w2
  | .NotLess => ¬word_lt w1 w2
  | .NotLower => ¬word_lo w1 w2
  | .NotTest => word_and w1 w2 ≠ 0

/- HOL4: (is_load Load = T) ∧
  (is_load Load8 = T) ∧
  (is_load Load16 = T) ∧
  (is_load Load32 = T) ∧
  (is_load _ = F) -/
def is_load : memop → Prop
  | .Load | .Load8 | .Load16 | .Load32 => True
  | _ => False

/- HOL4: !a b x:'a y. a /\ (a ==> ~b) ==> ((if b then x else y) = y) -/
theorem asm_if_lemma {α : Type} :
    ∀ (a b : Prop) (x y : α), a ∧ (a → ¬b) → (if b then x else y) = y := by
  intro a b x y h
  exact if_neg (h.2 h.1)

end asm
