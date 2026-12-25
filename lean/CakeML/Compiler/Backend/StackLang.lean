import CakeML.Compiler.Encoders.Asm.Asm
import CakeML.Compiler.Backend.BackendCommon
import CakeML.Prelude.WordLangSizes
import CakeML.Prelude.ParserSizes

open Classical
noncomputable section
namespace stackLang
open HOL asm backend_common

/- HOL4:
  store_name =
    NextFree | EndOfHeap | TriggerGC | HeapLength | ProgStart | BitmapBase |
    CurrHeap | OtherHeap | AllocSize | Globals | GlobReal | Handler | GenStart |
    CodeBuffer | CodeBufferEnd | BitmapBuffer | BitmapBufferEnd |
    Temp (5 word)
-/
inductive store_name where
  | NextFree | EndOfHeap | TriggerGC | HeapLength | ProgStart | BitmapBase
  | CurrHeap | OtherHeap | AllocSize | Globals | GlobReal | Handler | GenStart
  | CodeBuffer | CodeBufferEnd | BitmapBuffer | BitmapBufferEnd
  | Temp : word (Fin 5) → store_name
  deriving Inhabited
export store_name (NextFree EndOfHeap TriggerGC HeapLength ProgStart BitmapBase CurrHeap
  OtherHeap AllocSize Globals GlobReal Handler GenStart CodeBuffer CodeBufferEnd BitmapBuffer
  BitmapBufferEnd Temp)

/- HOL4:
  prog = Skip
       | Inst inst
       | Get num store_name
       | Set store_name num
       | OpCurrHeap binop num num
       | Call ((stackLang$prog # num # num # num) option)
              (num + num) ((stackLang$prog # num # num) option)
       | Seq stackLang$prog stackLang$prog
       | If cmp num reg_imm stackLang$prog stackLang$prog
       | Loop stackLang$prog
       | JumpLower num num num
       | Alloc num
       | StoreConsts num num (num option)
       | Raise num
       | Return num
       | Break num
       | Continue num
       | FFI mlstring num num num num num
       | Tick
       | LocValue num num num
       | Install num num num num num num
       | ShMemOp memop num (addr)
       | DataBufferWrite num num
       | RawCall num
       | StackAlloc num
       | StackFree num
       | StackStore num num
       | StackStoreAny num num
       | StackLoad num num
       | StackLoadAny num num
       | StackGetSize num
       | StackSetSize num
       | BitmapLoad num num
       | Halt num
-/
inductive prog where
  | Skip
  | Inst : inst → prog
  | Get : Nat → store_name → prog
  | Set : store_name → Nat → prog
  | OpCurrHeap : binop → Nat → Nat → prog
  | Call : Option (prog × Nat × Nat × Nat) → Sum Nat Nat → Option (prog × Nat × Nat) → prog
  | Seq : prog → prog → prog
  | If : cmp → Nat → reg_imm → prog → prog → prog
  | Loop : prog → prog
  | JumpLower : Nat → Nat → Nat → prog
  | Alloc : Nat → prog
  | StoreConsts : Nat → Nat → Option Nat → prog
  | Raise : Nat → prog
  | Return : Nat → prog
  | Break : Nat → prog
  | Continue : Nat → prog
  | FFI : mlstring.mlstring → Nat → Nat → Nat → Nat → Nat → prog
  | Tick
  | LocValue : Nat → Nat → Nat → prog
  | Install : Nat → Nat → Nat → Nat → Nat → Nat → prog
  | ShMemOp : memop → Nat → addr → prog
  | DataBufferWrite : Nat → Nat → prog
  | RawCall : Nat → prog
  | StackAlloc : Nat → prog
  | StackFree : Nat → prog
  | StackStore : Nat → Nat → prog
  | StackStoreAny : Nat → Nat → prog
  | StackLoad : Nat → Nat → prog
  | StackLoadAny : Nat → Nat → prog
  | StackGetSize : Nat → prog
  | StackSetSize : Nat → prog
  | BitmapLoad : Nat → Nat → prog
  | Halt : Nat → prog
  deriving Inhabited
export prog (Skip Inst Get Set OpCurrHeap Call Seq If Loop JumpLower Alloc StoreConsts Raise Return
  Break Continue FFI Tick LocValue Install ShMemOp DataBufferWrite RawCall StackAlloc StackFree
  StackStore StackStoreAny StackLoad StackLoadAny StackGetSize StackSetSize BitmapLoad Halt)

/- HOL4: Overload While = “λcmp r ri c. Loop (If cmp r ri c (Break 0))” -/
abbrev While (c : cmp) (r : Nat) (ri : reg_imm) (p : prog) := Loop (If c r ri p (Break 0))
/- HOL4: Overload move = “λdest src. Inst (Arith (Binop Or dest src (Reg src)))” -/
abbrev move (dest src : Nat) := Inst (.Arith (.Binop .Or dest src (.Reg src)))
/- HOL4: Overload sub_1_inst = “λr1. Inst (Arith (Binop Sub r1 r1 (Imm 1)))” -/
abbrev sub_1_inst (r : Nat) := Inst (.Arith (.Binop .Sub r r (.Imm 1)))
/- HOL4: Overload sub_inst = “λr1 r2. Inst (Arith (Binop Sub r1 r1 (Reg r2)))” -/
abbrev sub_inst (r s : Nat) := Inst (.Arith (.Binop .Sub r r (.Reg s)))
/- HOL4: Overload add_inst = “λr1 r2. Inst (Arith (Binop Add r1 r1 (Reg r2)))” -/
abbrev add_inst (r s : Nat) := Inst (.Arith (.Binop .Add r r (.Reg s)))
/- HOL4: Overload and_inst = “λr1 r2. Inst (Arith (Binop And r1 r1 (Reg r2)))” -/
abbrev and_inst (r s : Nat) := Inst (.Arith (.Binop .And r r (.Reg s)))
/- HOL4: Overload xor_inst = “λr1 r2. Inst (Arith (Binop Xor r1 r1 (Reg r2)))” -/
abbrev xor_inst (r s : Nat) := Inst (.Arith (.Binop .Xor r r (.Reg s)))
/- HOL4: Overload add_1_inst = “λr1. Inst (Arith (Binop Add r1 r1 (Imm 1)))” -/
abbrev add_1_inst (r : Nat) := Inst (.Arith (.Binop .Add r r (.Imm 1)))
/- HOL4: Overload or_inst = “λr1 r2. Inst (Arith (Binop Or r1 r1 (Reg r2)))” -/
abbrev or_inst (r s : Nat) := Inst (.Arith (.Binop .Or r r (.Reg s)))
/- HOL4: Overload add_bytes_in_word_inst = “λaw r1. Inst (Arith (Binop Add r1 r1 (Imm (&(arch_bytes aw)))))” -/
abbrev add_bytes_in_word_inst (aw : arch_width) (r : Nat) :=
  Inst (.Arith (.Binop .Add r r (.Imm (Int.ofNat (arch_bytes aw)))))
/- HOL4: Overload div2_inst = “λr. Inst (Arith (Shift Lsr r r (Imm 1)))” -/
abbrev div2_inst (r : Nat) := Inst (.Arith (.Shift .Lsr r r (.Imm 1)))
/- HOL4: Overload left_shift_inst = “λr v. Inst (Arith (Shift Lsl r r (Imm (&v))))” -/
abbrev left_shift_inst (r v : Nat) := Inst (.Arith (.Shift .Lsl r r (.Imm (Int.ofNat v))))
/- HOL4: Overload right_shift_inst = “λr v. Inst (Arith (Shift Lsr r r (Imm (&v))))” -/
abbrev right_shift_inst (r v : Nat) := Inst (.Arith (.Shift .Lsr r r (.Imm (Int.ofNat v))))
/- HOL4: Overload const_inst = “λr w. Inst (Const r w)” -/
abbrev const_inst (r : Nat) (w : Int) := Inst (.Const r w)
/- HOL4: Overload load_inst = “λr a. Inst (Mem Load r (Addr a 0))” -/
abbrev load_inst (r a : Nat) := Inst (.Mem .Load r (.Addr a 0))
/- HOL4: Overload store_inst = “λr a. Inst (Mem Store r (Addr a 0))” -/
abbrev store_inst (r a : Nat) := Inst (.Mem .Store r (.Addr a 0))

/- HOL4:
  (list_Seq [] = Skip) /\
  (list_Seq [x] = x) /\
  (list_Seq (x::y::xs) = Seq x (list_Seq (y::xs)))
-/
def list_Seq : List prog → prog
  | [] => Skip
  | [x] => x
  | x :: y :: xs => Seq x (list_Seq (y :: xs))

/- HOL4: gc_stub_location = stack_num_stubs-1 -/
def gc_stub_location : Nat := stack_num_stubs - 1
/- HOL4: store_consts_stub_location = gc_stub_location-1 -/
def store_consts_stub_location : Nat := gc_stub_location - 1

/- HOL4:
  store_name_size NextFree = 0 ∧ store_name_size EndOfHeap = 0 ∧ store_name_size TriggerGC = 0 ∧
  store_name_size HeapLength = 0 ∧ store_name_size ProgStart = 0 ∧ store_name_size BitmapBase = 0 ∧
  store_name_size CurrHeap = 0 ∧ store_name_size OtherHeap = 0 ∧ store_name_size AllocSize = 0 ∧
  store_name_size Globals = 0 ∧ store_name_size GlobReal = 0 ∧ store_name_size Handler = 0 ∧
  store_name_size GenStart = 0 ∧ store_name_size CodeBuffer = 0 ∧ store_name_size CodeBufferEnd = 0 ∧
  store_name_size BitmapBuffer = 0 ∧ store_name_size BitmapBufferEnd = 0 ∧
  ∀a0. store_name_size (Temp a0) = 1 + w2n a0
-/
def store_name_size : store_name → Nat
  | .Temp w => 1 + w2n w
  | _ => 0

/- HOL4:
  prog_size Skip = 0 ∧ (∀a0. prog_size (Inst a0) = 1 + inst_size a0) ∧
  (∀a0 a1. prog_size (Get a0 a1) = 1 + (a0 + store_name_size a1)) ∧
  (∀a0 a1. prog_size (Set a0 a1) = 1 + (store_name_size a0 + a1)) ∧
  (∀a0 a1 a2. prog_size (OpCurrHeap a0 a1 a2) = 1 + (binop_size a0 + (a1 + a2))) ∧
  (∀a0 a1 a2. prog_size (Call a0 a1 a2) =
    1 + (option_size (pair_size prog_size (pair_size (λx. x) (pair_size (λx. x) (λx. x)))) a0 +
      (full_sum_size (λx. x) (λx. x) a1 + option_size (pair_size prog_size (pair_size (λx. x) (λx. x))) a2))) ∧
  (∀a0 a1. prog_size (Seq a0 a1) = 1 + (prog_size a0 + prog_size a1)) ∧
  (∀a0 a1 a2 a3 a4. prog_size (If a0 a1 a2 a3 a4) =
    1 + (cmp_size a0 + (a1 + (reg_imm_size a2 + (prog_size a3 + prog_size a4))))) ∧
  (∀a0. prog_size (Loop a0) = 1 + prog_size a0) ∧
  (∀a0 a1 a2. prog_size (JumpLower a0 a1 a2) = 1 + (a0 + (a1 + a2))) ∧
  (∀a0. prog_size (Alloc a0) = 1 + a0) ∧
  (∀a0 a1 a2. prog_size (StoreConsts a0 a1 a2) = 1 + (a0 + (a1 + option_size (λx. x) a2))) ∧
  (∀a0. prog_size (Raise a0) = 1 + a0) ∧ (∀a0. prog_size (Return a0) = 1 + a0) ∧
  (∀a0. prog_size (Break a0) = 1 + a0) ∧ (∀a0. prog_size (Continue a0) = 1 + a0) ∧
  (∀a0 a1 a2 a3 a4 a5. prog_size (FFI a0 a1 a2 a3 a4 a5) =
    1 + (mlstring_size a0 + (a1 + (a2 + (a3 + (a4 + a5)))))) ∧
  prog_size Tick = 0 ∧ (∀a0 a1 a2. prog_size (LocValue a0 a1 a2) = 1 + (a0 + (a1 + a2))) ∧
  (∀a0 a1 a2 a3 a4 a5. prog_size (Install a0 a1 a2 a3 a4 a5) =
    1 + (a0 + (a1 + (a2 + (a3 + (a4 + a5)))))) ∧
  (∀a0 a1 a2. prog_size (ShMemOp a0 a1 a2) = 1 + (memop_size a0 + (a1 + addr_size a2))) ∧
  (∀a0 a1. prog_size (DataBufferWrite a0 a1) = 1 + (a0 + a1)) ∧
  (∀a0. prog_size (RawCall a0) = 1 + a0) ∧ (∀a0. prog_size (StackAlloc a0) = 1 + a0) ∧
  (∀a0. prog_size (StackFree a0) = 1 + a0) ∧
  (∀a0 a1. prog_size (StackStore a0 a1) = 1 + (a0 + a1)) ∧
  (∀a0 a1. prog_size (StackStoreAny a0 a1) = 1 + (a0 + a1)) ∧
  (∀a0 a1. prog_size (StackLoad a0 a1) = 1 + (a0 + a1)) ∧
  (∀a0 a1. prog_size (StackLoadAny a0 a1) = 1 + (a0 + a1)) ∧
  (∀a0. prog_size (StackGetSize a0) = 1 + a0) ∧ (∀a0. prog_size (StackSetSize a0) = 1 + a0) ∧
  (∀a0 a1. prog_size (BitmapLoad a0 a1) = 1 + (a0 + a1)) ∧ ∀a0. prog_size (Halt a0) = 1 + a0
-/
def prog_size : prog → Nat
  | .Skip | .Tick => 0
  | .Inst i => 1 + asm.inst_size i
  | .Get v s => 1 + (v + store_name_size s)
  | .Set s v => 1 + (store_name_size s + v)
  | .OpCurrHeap b r s => 1 + (binop_size b + (r + s))
  | .Call r d h =>
    let rs := match r with
      | none => 0
      | some (p, a, b, c) => 1 + (1 + (prog_size p + (1 + (a + (1 + (b + c))))))
    let hs := match h with
      | none => 0
      | some (p, a, b) => 1 + (1 + (prog_size p + (1 + (a + b))))
    1 + (rs + (HOL.full_sum_size id id d + hs))
  | .Seq p q => 1 + (prog_size p + prog_size q)
  | .If c r i p q => 1 + (cmp_size c + (r + (reg_imm_size i + (prog_size p + prog_size q))))
  | .Loop p => 1 + prog_size p
  | .JumpLower a b c | .LocValue a b c => 1 + (a + (b + c))
  | .Alloc a | .Raise a | .Return a | .Break a | .Continue a | .RawCall a
  | .StackAlloc a | .StackFree a | .StackGetSize a | .StackSetSize a | .Halt a => 1 + a
  | .StoreConsts a b c => 1 + (a + (b + option_size id c))
  | .FFI s a b c d e => 1 + (mlstring.mlstring_size s + (a + (b + (c + (d + e)))))
  | .Install a b c d e f => 1 + (a + (b + (c + (d + (e + f)))))
  | .ShMemOp m r a => 1 + (memop_size m + (r + addr_size a))
  | .DataBufferWrite a b | .StackStore a b | .StackStoreAny a b
  | .StackLoad a b | .StackLoadAny a b | .BitmapLoad a b => 1 + (a + b)

/- HOL4: store_name_CASE, branches in datatype constructor order -/
def store_name_CASE {α : Type} (s : store_name)
    (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 : α)
    (f : word (Fin 5) → α) : α :=
  match s with
  | .NextFree => v0
  | .EndOfHeap => v1
  | .TriggerGC => v2
  | .HeapLength => v3
  | .ProgStart => v4
  | .BitmapBase => v5
  | .CurrHeap => v6
  | .OtherHeap => v7
  | .AllocSize => v8
  | .Globals => v9
  | .GlobReal => v10
  | .Handler => v11
  | .GenStart => v12
  | .CodeBuffer => v13
  | .CodeBufferEnd => v14
  | .BitmapBuffer => v15
  | .BitmapBufferEnd => v16
  | .Temp w => f w

/- HOL4: prog_CASE, branches in datatype constructor order -/
def prog_CASE {α : Type} (p : prog) (v : α) (f0 : inst → α)
    (f1 : Nat → store_name → α) (f2 : store_name → Nat → α)
    (f3 : binop → Nat → Nat → α)
    (f4 : Option (prog × Nat × Nat × Nat) → Sum Nat Nat → Option (prog × Nat × Nat) → α)
    (f5 : prog → prog → α) (f6 : cmp → Nat → reg_imm → prog → prog → α)
    (f7 : prog → α) (f8 : Nat → Nat → Nat → α) (f9 : Nat → α)
    (f10 : Nat → Nat → Option Nat → α) (f11 f12 f13 f14 : Nat → α)
    (f15 : mlstring.mlstring → Nat → Nat → Nat → Nat → Nat → α) (v0 : α)
    (f16 : Nat → Nat → Nat → α) (f17 : Nat → Nat → Nat → Nat → Nat → Nat → α)
    (f18 : memop → Nat → addr → α) (f19 : Nat → Nat → α) (f20 f21 f22 : Nat → α)
    (f23 f24 f25 f26 : Nat → Nat → α) (f27 f28 : Nat → α)
    (f29 : Nat → Nat → α) (f30 : Nat → α) : α :=
  match p with
  | .Skip => v
  | .Inst a => f0 a
  | .Get a b => f1 a b
  | .Set a b => f2 a b
  | .OpCurrHeap a b c => f3 a b c
  | .Call a b c => f4 a b c
  | .Seq a b => f5 a b
  | .If a b c d e => f6 a b c d e
  | .Loop a => f7 a
  | .JumpLower a b c => f8 a b c
  | .Alloc a => f9 a
  | .StoreConsts a b c => f10 a b c
  | .Raise a => f11 a
  | .Return a => f12 a
  | .Break a => f13 a
  | .Continue a => f14 a
  | .FFI a b c d e f => f15 a b c d e f
  | .Tick => v0
  | .LocValue a b c => f16 a b c
  | .Install a b c d e f => f17 a b c d e f
  | .ShMemOp a b c => f18 a b c
  | .DataBufferWrite a b => f19 a b
  | .RawCall a => f20 a
  | .StackAlloc a => f21 a
  | .StackFree a => f22 a
  | .StackStore a b => f23 a b
  | .StackStoreAny a b => f24 a b
  | .StackLoad a b => f25 a b
  | .StackLoadAny a b => f26 a b
  | .StackGetSize a => f27 a
  | .StackSetSize a => f28 a
  | .BitmapLoad a b => f29 a b
  | .Halt a => f30 a

/- HOL4: gc_stub_location = 4 -/
theorem gc_stub_location_eq : gc_stub_location = 4 := by rfl
/- HOL4: store_consts_stub_location = 3 -/
theorem store_consts_stub_location_eq : store_consts_stub_location = 3 := by rfl

end stackLang
