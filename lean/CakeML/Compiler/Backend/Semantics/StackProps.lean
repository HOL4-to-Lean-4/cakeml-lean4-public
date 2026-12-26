import CakeML.Compiler.Backend.StackLang
import CakeML.Compiler.Backend.WordLang
import CakeML.Compiler.Backend.Semantics.BackendProps
import CakeML.Compiler.Backend.Semantics.StackSem
import CakeML.Compiler.Encoders.Asm.Asm
import CakeML.Prelude.PredSetExtra
import CakeML.Aux.M13PartO.Clock
import CakeML.Aux.M13PartO.Lub

open Classical
noncomputable section

namespace stackProps
open HOL asm stackLang backend_common misc stackSem

/- HOL4: clock_neutral is true for Skip, Inst, LocValue, Halt, conjunction on
   Seq and If, and false for every other stack program constructor. -/
def clock_neutral : stackLang.prog → Prop
  | .Seq p q => clock_neutral p ∧ clock_neutral q
  | .If _ _ _ p q => clock_neutral p ∧ clock_neutral q
  | .LocValue _ _ _ | .Halt _ | .Inst _ | .Skip => True
  | _ => False

/- HOL4: extract_labels (Call ret dest h) collects return and exception labels,
   and extract_labels recurses through Loop, Seq and If. -/
def extract_labels : stackLang.prog → List (Nat × Nat)
  | .Call ret _ h =>
      match ret with
      | none => []
      | some (ret_handler, _, l1, l2) =>
          let ret_rest := extract_labels ret_handler
          match h with
          | none => (l1, l2) :: ret_rest
          | some (hp, hl1, hl2) =>
              (l1, l2) :: (hl1, hl2) :: ret_rest ++ extract_labels hp
  | .Loop p => extract_labels p
  | .Seq p q => extract_labels p ++ extract_labels q
  | .If _ _ _ p q => extract_labels p ++ extract_labels q
  | _ => []

private def memop_word (op : memop) : Prop :=
  op = .Load ∨ op = .Store ∨ op = .Load32 ∨ op = .Store32

private def memop_half (op : memop) : Prop := op = .Load16 ∨ op = .Store16

/- HOL4: addr_ok op (Addr a w) c checks the base register and the offset class
   selected by op. -/
def addr_ok (op : memop) : addr → asm_config → Prop
  | .Addr a w, c =>
      reg_ok a c ∧ if memop_word op then asm.addr_offset_ok c w
        else if memop_half op then asm.hw_offset_ok c w ∧ c.ISA ≠ .Ag32
        else asm.byte_offset_ok c w

/- HOL4: stack_asm_ok checks the target configuration requirements of a
   stack-language program. -/
def stack_asm_ok (c : asm_config) : stackLang.prog → Prop
  | .Inst i => asm.inst_ok i c
  | .ShMemOp op r ad => reg_ok r c ∧ addr_ok op ad c
  | .Seq p q => stack_asm_ok c p ∧ stack_asm_ok c q
  | .If _ _ _ p q => stack_asm_ok c p ∧ stack_asm_ok c q
  | .Loop p => stack_asm_ok c p
  | .Raise n | .Return n => n < c.reg_count ∧ ¬ MEM n c.avoid_regs
  | .Call ret target h =>
      (match target with
       | .inr r => r < c.reg_count ∧ ¬ MEM r c.avoid_regs
       | .inl _ => True) ∧
      (match ret with
       | none => True
       | some (p, _, _, _) => stack_asm_ok c p ∧
           match h with
           | none => True
           | some (hp, _, _) => stack_asm_ok c hp)
  | _ => True

/- HOL4: reg_name r c ⇔ r < c.reg_count - LENGTH c.avoid_regs. -/
def reg_name (r : Nat) (c : asm_config) : Prop := r < c.reg_count - c.avoid_regs.length

/- HOL4: reg_imm_name checks a register with reg_name and an immediate with
   valid_imm. -/
def reg_imm_name (b : Sum binop cmp) : reg_imm → asm_config → Prop
  | .Reg r, c => reg_name r c
  | .Imm w, c => c.valid_imm b w

/- HOL4: arith_name gives the register naming conditions for each arithmetic
   instruction form. -/
def arith_name : arith → asm_config → Prop
  | .Binop b r1 r2 ri, c =>
      (c.two_reg_arith → r1 = r2 ∨ (b = .Or ∧ ri = .Reg r2)) ∧
      reg_name r1 c ∧ reg_name r2 c ∧ reg_imm_name (.inl b) ri c
  | .Shift l r1 r2 (.Imm i), c =>
      (c.two_reg_arith → r1 = r2) ∧ reg_name r1 c ∧ reg_name r2 c ∧
      (i = 0 → l = .Lsl) ∧ 0 ≤ i ∧ i < Int.ofNat (isa_bits c)
  | .Shift _ r1 r2 (.Reg r3), c =>
      (c.two_reg_arith → r1 = r2) ∧ reg_name r1 c ∧ reg_name r2 c ∧
      reg_name r3 c ∧ (c.ISA = .x86_64 → r3 = 4)
  | .Div r1 r2 r3, c => reg_name r1 c ∧ reg_name r2 c ∧ reg_name r3 c ∧
      (c.ISA = .ARMv8 ∨ c.ISA = .MIPS ∨ c.ISA = .RISC_V)
  | .LongMul r1 r2 r3 r4, c =>
      reg_name r1 c ∧ reg_name r2 c ∧ reg_name r3 c ∧ reg_name r4 c ∧
      (c.ISA = .x86_64 → r1 = 3 ∧ r2 = 0 ∧ r3 = 0) ∧
      (c.ISA = .ARMv7 → r1 ≠ r2) ∧
      ((c.ISA = .ARMv8 ∨ c.ISA = .RISC_V ∨ c.ISA = .Ag32) → r1 ≠ r3 ∧ r1 ≠ r4)
  | .LongDiv r1 r2 r3 r4 r5, c =>
      c.ISA = .x86_64 ∧ r1 = 0 ∧ r2 = 3 ∧ r3 = 3 ∧ r4 = 0 ∧ reg_name r5 c
  | .AddCarry r1 r2 r3 r4, c =>
      (c.two_reg_arith → r1 = r2) ∧ reg_name r1 c ∧ reg_name r2 c ∧
      reg_name r3 c ∧ reg_name r4 c ∧
      ((c.ISA = .MIPS ∨ c.ISA = .RISC_V) → r1 ≠ r3 ∧ r1 ≠ r4)
  | .AddOverflow r1 r2 r3 r4, c =>
      (c.two_reg_arith → r1 = r2) ∧ reg_name r1 c ∧ reg_name r2 c ∧
      reg_name r3 c ∧ reg_name r4 c ∧
      ((c.ISA = .MIPS ∨ c.ISA = .RISC_V) → r1 ≠ r3)
  | .SubOverflow r1 r2 r3 r4, c =>
      (c.two_reg_arith → r1 = r2) ∧ reg_name r1 c ∧ reg_name r2 c ∧
      reg_name r3 c ∧ reg_name r4 c ∧
      ((c.ISA = .MIPS ∨ c.ISA = .RISC_V) → r1 ≠ r3)
  | .IMul rd ra rb ro, c =>
      (c.ISA = .x86_64 ∨ c.ISA = .ARMv7 ∨ c.ISA = .ARMv8 ∨
       c.ISA = .MIPS ∨ c.ISA = .RISC_V) ∧ reg_name rd c ∧ reg_name ra c ∧
      reg_name rb c ∧ reg_name ro c ∧ rd ≠ ro ∧ (c.two_reg_arith → rd = ra)
  | .IDiv rq rr ra rb, c =>
      (c.ISA = .x86_64 ∨ c.ISA = .ARMv8 ∨ c.ISA = .MIPS ∨ c.ISA = .RISC_V) ∧
      reg_name rq c ∧ reg_name rr c ∧ reg_name ra c ∧ reg_name rb c ∧ rq ≠ rr ∧
      (c.ISA = .x86_64 → rq = 0 ∧ rr = 3 ∧ ra = 0 ∧ rb ≠ 3)

/- HOL4: fp_name gives the register naming conditions for floating-point
   instructions. -/
def fp_name : fp → asm_config → Prop
  | .FPLess r d1 d2, c | .FPLessEqual r d1 d2, c | .FPEqual r d1 d2, c =>
      reg_name r c ∧ fp_reg_ok d1 c ∧ fp_reg_ok d2 c
  | .FPAbs d1 d2, c | .FPNeg d1 d2, c =>
      (c.two_reg_arith → d1 ≠ d2) ∧ fp_reg_ok d1 c ∧ fp_reg_ok d2 c
  | .FPSqrt d1 d2, c => fp_reg_ok d1 c ∧ fp_reg_ok d2 c
  | .FPAdd d1 d2 d3, c | .FPSub d1 d2 d3, c | .FPMul d1 d2 d3, c
  | .FPDiv d1 d2 d3, c =>
      (c.two_reg_arith → d1 = d2) ∧ fp_reg_ok d1 c ∧ fp_reg_ok d2 c ∧ fp_reg_ok d3 c
  | .FPFma d1 d2 d3, c =>
      c.ISA = .ARMv7 ∧ 2 < c.fp_reg_count ∧ fp_reg_ok d1 c ∧ fp_reg_ok d2 c ∧ fp_reg_ok d3 c
  | .FPMov d1 d2, c => fp_reg_ok d1 c ∧ fp_reg_ok d2 c
  | .FPMovToReg r1 r2 d, c | .FPMovFromReg d r1 r2, c =>
      reg_name r1 c ∧ (isa_bits c = 32 → r1 ≠ r2 ∧ reg_name r2 c) ∧ fp_reg_ok d c
  | .FPToInt d1 d2, c | .FPFromInt d1 d2, c => fp_reg_ok d1 c ∧ fp_reg_ok d2 c

/- HOL4: addr_name checks a named base register and the offset class. -/
def addr_name (m : memop) : addr → asm_config → Prop
  | .Addr r w, c => reg_name r c ∧ if memop_word m then asm.addr_offset_ok c w
      else if memop_half m then asm.hw_offset_ok c w ∧ c.ISA ≠ .Ag32
      else asm.byte_offset_ok c w

/- HOL4: inst_name checks each assembly instruction form. -/
def inst_name (c : asm_config) : inst → Prop
  | .Const r _ => reg_name r c
  | .Mem m r a => reg_name r c ∧ addr_name m a c
  | .Arith x => arith_name x c
  | .FP f => fp_name f c
  | _ => True

/- HOL4: stack_asm_name checks register naming throughout a stack program. -/
def stack_asm_name (c : asm_config) : stackLang.prog → Prop
  | .Inst i => inst_name c i
  | .OpCurrHeap _ r1 r2 => (c.two_reg_arith → r1 = r2) ∧ reg_name r1 c ∧ reg_name r2 c
  | .ShMemOp op r a => reg_name r c ∧ addr_name op a c
  | .DataBufferWrite r1 r2 => reg_name r1 c ∧ reg_name r2 c
  | .Seq p q => stack_asm_name c p ∧ stack_asm_name c q
  | .If _ _ _ p q => stack_asm_name c p ∧ stack_asm_name c q
  | .Loop p => stack_asm_name c p
  | .Raise n | .Return n => reg_name n c
  | .Call ret target h =>
      (match target with | .inr r => reg_name r c | .inl _ => True) ∧
      (match ret with
       | none => True
       | some (p, _, _, _) => stack_asm_name c p ∧
           match h with | none => True | some (hp, _, _) => stack_asm_name c hp)
  | _ => True

/- HOL4: fixed_names enforces the x86_64 fixed register mapping. -/
def fixed_names (names : HOL.num_map Nat) (c : asm_config) : Prop :=
  if c.ISA = .x86_64 then
    misc.tlookup names 3 = 2 ∧ misc.tlookup names 4 = 1 ∧ misc.tlookup names 0 = 0
  else True

/- HOL4: stack_asm_remove checks registers that may remain after stack removal. -/
def stack_asm_remove (c : asm_config) : stackLang.prog → Prop
  | .Get n _ => reg_name n c
  | .OpCurrHeap _ v src => reg_name v c ∧ reg_name src c
  | .Set _ n => reg_name n c
  | .StackStore n _ | .StackLoad n _ | .StackGetSize n | .StackSetSize n => reg_name n c
  | .StackStoreAny n n0 | .StackLoadAny n n0 | .BitmapLoad n n0 => reg_name n c ∧ reg_name n0 c
  | .StoreConsts n n0 _ => reg_name n c ∧ reg_name n0 c
  | .Seq p q => stack_asm_remove c p ∧ stack_asm_remove c q
  | .If _ _ _ p q => stack_asm_remove c p ∧ stack_asm_remove c q
  | .Loop p => stack_asm_remove c p
  | .Call ret _ h =>
      match ret with
      | none => True
      | some (p, _, _, _) => stack_asm_remove c p ∧
          match h with | none => True | some (hp, _, _) => stack_asm_remove c hp
  | _ => True

/- HOL4: alloc_arg requires every Alloc to use register 1. -/
def alloc_arg : stackLang.prog → Prop
  | .Alloc v => v = 1
  | .Seq p q => alloc_arg p ∧ alloc_arg q
  | .If _ _ _ p q => alloc_arg p ∧ alloc_arg q
  | .Loop p => alloc_arg p
  | .Call ret _ h =>
      (match ret with | none => True | some (p, _, _, _) => alloc_arg p) ∧
      (match h with | none => True | some (p, _, _) => alloc_arg p)
  | _ => True

/- HOL4: reg_bound_exp bounds every register in a word expression by k. -/
def reg_bound_exp : wordLang.exp → Nat → Prop
  | .Var n, k => n < k
  | .Load e, k => reg_bound_exp e k
  | .Shift _ e f, k => reg_bound_exp e k ∧ reg_bound_exp f k
  | .Lookup _, _ => False
  | .Op _ es, k => ∀ e ∈ es, reg_bound_exp e k
  | _, _ => True

/- HOL4: reg_bound_inst bounds all register arguments of an instruction by k. -/
def reg_bound_inst : inst → Nat → Prop
  | .Mem _ n (.Addr a _), k => n < k ∧ a < k
  | .Const n _, k => n < k
  | .Arith (.Shift _ n r2 ri), k | .Arith (.Binop _ n r2 ri), k =>
      n < k ∧ r2 < k ∧ match ri with | .Reg r => r < k | .Imm _ => True
  | .Arith (.Div r1 r2 r3), k => r1 < k ∧ r2 < k ∧ r3 < k
  | .Arith (.AddCarry r1 r2 r3 r4), k | .Arith (.AddOverflow r1 r2 r3 r4), k
  | .Arith (.SubOverflow r1 r2 r3 r4), k | .Arith (.LongMul r1 r2 r3 r4), k =>
      r1 < k ∧ r2 < k ∧ r3 < k ∧ r4 < k
  | .Arith (.LongDiv r1 r2 r3 r4 r5), k => r1 < k ∧ r2 < k ∧ r3 < k ∧ r4 < k ∧ r5 < k
  | .Arith (.IMul rd ra rb ro), k => rd < k ∧ ra < k ∧ rb < k ∧ ro < k
  | .Arith (.IDiv rq rr ra rb), k => rq < k ∧ rr < k ∧ ra < k ∧ rb < k
  | .FP (.FPLess r _ _), k => r < k
  | .FP (.FPLessEqual r _ _), k => r < k
  | .FP (.FPEqual r _ _), k => r < k
  | .FP (.FPMovToReg r1 r2 _), k => r1 < k ∧ r2 < k
  | .FP (.FPMovFromReg _ r1 r2), k => r1 < k ∧ r2 < k
  | _, _ => True

/- HOL4: reg_bound bounds every register argument of a stack program by k. -/
def reg_bound : stackLang.prog → Nat → Prop
  | .Halt v, k => v < k
  | .Raise v, k => v < k
  | .Get v _, k => v < k
  | .Return v, k => v < k
  | .StackGetSize v, k => v < k
  | .StackSetSize v, k => v < k
  | .OpCurrHeap _ v1 v2, k => v1 < k ∧ v2 < k
  | .Set s v, k => v < k ∧ s ≠ .BitmapBase
  | .LocValue v _ _, k => v < k
  | .StoreConsts t1 t2 _, k => 3 < k ∧ t1 < k ∧ t2 < k
  | .JumpLower v1 v2 _, k => v1 < k ∧ v2 < k
  | .Seq p q, k => reg_bound p k ∧ reg_bound q k
  | .If _ r ri p q, k => r < k ∧ (match ri with | .Reg n => n < k | .Imm _ => True) ∧ reg_bound p k ∧ reg_bound q k
  | .Loop p, k => reg_bound p k
  | .FFI _ p l p2 l2 ret, k => p < k ∧ l < k ∧ p2 < k ∧ l2 < k ∧ ret < k
  | .Call ret dest h, k =>
      (match dest with | .inr i => i < k | .inl _ => True) ∧
      (match ret with
       | none => True
       | some (p, r, _, _) => reg_bound p k ∧ r < k ∧
           match h with | some (hp, _, _) => reg_bound hp k | none => True)
  | .Install p l cp dp de ret, k => p < k ∧ l < k ∧ cp < k ∧ dp < k ∧ de < k ∧ ret < k
  | .ShMemOp _ r (.Addr a _), k => r < k ∧ a < k
  | .DataBufferWrite r1 r2, k => r1 < k ∧ r2 < k
  | .BitmapLoad r v, k => r < k ∧ v < k
  | .Inst i, k => reg_bound_inst i k
  | .StackStore r _, k => r < k
  | .StackLoad r _, k => r < k
  | .StackLoadAny r r2, k => r < k ∧ r2 < k
  | .StackStoreAny r r2, k => r < k ∧ r2 < k
  | _, _ => True

/- HOL4: call_args checks that FFI/Install/Halt arguments agree with the call
   convention, and recurses through compound programs. -/
def call_args : stackLang.prog → Nat → Nat → Nat → Nat → Nat → Prop
  | .Seq p q, ptr, len, ptr2, len2, ret => call_args p ptr len ptr2 len2 ret ∧ call_args q ptr len ptr2 len2 ret
  | .If _ _ _ p q, ptr, len, ptr2, len2, ret => call_args p ptr len ptr2 len2 ret ∧ call_args q ptr len ptr2 len2 ret
  | .Loop p, ptr, len, ptr2, len2, ret => call_args p ptr len ptr2 len2 ret
  | .Halt n, ptr, _, _, _, _ => n = ptr
  | .FFI _ p l p2 l2 r, ptr, len, ptr2, len2, ret => p = ptr ∧ l = len ∧ p2 = ptr2 ∧ l2 = len2 ∧ r = ret
  | .Call ret _ h, ptr, len, ptr2, len2, r =>
      match ret with
      | none => True
      | some (p, rr, _, _) => call_args p ptr len ptr2 len2 r ∧ rr = r ∧
          match h with | some (hp, _, _) => call_args hp ptr len ptr2 len2 r | none => True
  | .Install p l p2 _ _ r, ptr, len, ptr2, _, ret => p = ptr ∧ l = len ∧ p2 = ptr2 ∧ r = ret
  | _, _, _, _, _, _ => True

/- HOL4: stack_get_handler_labels collects handler labels for a given function. -/
def stack_get_handler_labels (n : Nat) : stackLang.prog → HOL.set (Nat × Nat)
  | .Call ret _ h =>
      match ret with
      | none => HOL.EMPTY
      | some (p, _, _) =>
          HOL.UNION (stack_get_handler_labels n p)
            (match h with
             | some (hp, l1, l2) => HOL.UNION (if l1 = n then HOL.INSERT (l1, l2) HOL.EMPTY else HOL.EMPTY)
                 (stack_get_handler_labels n hp)
             | none => HOL.EMPTY)
  | .Seq p q => HOL.UNION (stack_get_handler_labels n p) (stack_get_handler_labels n q)
  | .If _ _ _ p q => HOL.UNION (stack_get_handler_labels n p) (stack_get_handler_labels n q)
  | .Loop p => stack_get_handler_labels n p
  | _ => HOL.EMPTY

/- HOL4: get_code_labels returns labels referenced by a stack program. -/
def get_code_labels : stackLang.prog → HOL.set (Nat × Nat)
  | .Call ret dest h =>
      HOL.UNION (match dest with | .inl x => HOL.INSERT (x, 0) HOL.EMPTY | .inr _ => HOL.EMPTY)
        (HOL.UNION (match ret with | some (p, _, _) => get_code_labels p | none => HOL.EMPTY)
          (match h with | some (p, _, _) => get_code_labels p | none => HOL.EMPTY))
  | .Seq p q => HOL.UNION (get_code_labels p) (get_code_labels q)
  | .If _ _ _ p q => HOL.UNION (get_code_labels p) (get_code_labels q)
  | .Loop p => get_code_labels p
  | .JumpLower _ _ t => HOL.INSERT (t, 0) HOL.EMPTY
  | .RawCall t => HOL.INSERT (t, 1) HOL.EMPTY
  | .LocValue _ l1 l2 => HOL.INSERT (l1, l2) HOL.EMPTY
  | .StoreConsts _ _ (some l) => HOL.INSERT (l, 0) HOL.EMPTY
  | _ => HOL.EMPTY

private def handler_labels_of {α : Type} (p : List (Nat × stackLang.prog × α)) : HOL.set (Nat × Nat) :=
  HOL.BIGUNION (HOL.LIST_TO_SET (p.map (fun x => stack_get_handler_labels x.1 x.2.1)))

private def program_labels_of {α : Type} (p : List (Nat × stackLang.prog × α)) : HOL.set (Nat × Nat) :=
  HOL.BIGUNION (HOL.IMAGE get_code_labels (HOL.LIST_TO_SET (p.map (fun x => x.2.1))))

/- HOL4: stack_good_code_labels requires all code labels to be provided by
   handlers, code entries, or external labels. -/
def stack_good_code_labels {α : Type} (p : List (Nat × stackLang.prog × α)) (elabs : HOL.set Nat) : Prop :=
  let entries0 := HOL.IMAGE (fun n => (n, 0)) (HOL.LIST_TO_SET (p.map (fun x => x.1)))
  let ext0 := HOL.IMAGE (fun n => (n, 0)) elabs
  let entries1 := HOL.IMAGE (fun n => (n, 1)) (HOL.LIST_TO_SET (p.map (fun x => x.1)))
  let ext1 := HOL.IMAGE (fun n => (n, 1)) elabs
  HOL.SUBSET (program_labels_of p)
    (HOL.UNION (handler_labels_of p) (HOL.UNION entries0 (HOL.UNION ext0 (HOL.UNION entries1 ext1))))

/- HOL4: stack_good_handler_labels requires every nonzero referenced label to
   be a handler or a function entry. -/
def stack_good_handler_labels {α : Type} (p : List (Nat × stackLang.prog × α)) : Prop :=
  HOL.SUBSET (backendProps.restrict_nonzero (program_labels_of p))
    (HOL.UNION (handler_labels_of p) (HOL.IMAGE (fun n => (n, 1)) (HOL.LIST_TO_SET (p.map (fun x => x.1)))))

/- HOL4: no_install is false precisely when an Install occurs. -/
def no_install : stackLang.prog → Prop
  | .Call ret _ h => (match ret with | some (p, _, _) => no_install p | none => True) ∧ (match h with | some (p, _, _) => no_install p | none => True)
  | .Seq p q => no_install p ∧ no_install q
  | .If _ _ _ p q => no_install p ∧ no_install q
  | .Loop p => no_install p
  | .Install _ _ _ _ _ _ => False
  | _ => True

/- HOL4: no_shmemop is false precisely when a ShMemOp occurs. -/
def no_shmemop : stackLang.prog → Prop
  | .Call ret _ h => (match ret with | some (p, _, _) => no_shmemop p | none => True) ∧ (match h with | some (p, _, _) => no_shmemop p | none => True)
  | .Seq p q => no_shmemop p ∧ no_shmemop q
  | .If _ _ _ p q => no_shmemop p ∧ no_shmemop q
  | .Loop p => no_shmemop p
  | .ShMemOp _ _ _ => False
  | _ => True

local notation "state" => stackSem.state
local notation "word_loc" => wordSem.word_loc
local notation "result" => stackSem.result
local notation "ffi_state" => ffi.ffi_state

/- HOL4: (pair_CASE p f = v ⇔ ∃x y. p = (x,y) ∧ f x y = v) ∧
  ((if x then t1 else t2) = v ⇔ (x ⇔ T) ∧ t1 = v ∨ (x ⇔ F) ∧ t2 = v) ∧
  (option_CASE x v f = v' ⇔ x = NONE ∧ v = v' ∨ ∃a. x = SOME a ∧ f a = v') ∧
  (list_CASE x v f = v' ⇔ x = [] ∧ v = v' ∨ ∃a l. x = a::l ∧ f a l = v') ∧
  (word_loc_CASE x f f0 = v ⇔ (∃c. x = Word c ∧ f c = v) ∨ ∃n n0. x = Loc n n0 ∧ f0 n n0 = v) ∧
  (inst_CASE x v f f0 f1 f2 = v' ⇔ x = Skip ∧ v = v' ∨ (∃n i. x = Const n i ∧ f n i = v') ∨
   (∃a. x = Arith a ∧ f0 a = v') ∨ (∃m n a. x = Mem m n a ∧ f1 m n a = v') ∨ ∃f'. x = FP f' ∧ f2 f' = v') ∧
  ((case x of Add => v0 | Sub => v1 | And => v2 | Or => v3 | Xor => v4) = v ⇔
   x = Add ∧ v0 = v ∨ x = Sub ∧ v1 = v ∨ x = And ∧ v2 = v ∨ x = Or ∧ v3 = v ∨ x = Xor ∧ v4 = v) ∧
  (reg_imm_CASE x f f0 = v ⇔ (∃n. x = Reg n ∧ f n = v) ∨ ∃i. x = Imm i ∧ f0 i = v) ∧
  (arith_CASE x f f0 f1 f2 f3 f4 f5 f6 f7 f8 = v ⇔
   (∃b n n0 r. x = Binop b n n0 r ∧ f b n n0 r = v) ∨ (∃s n n0 r. x = Shift s n n0 r ∧ f0 s n n0 r = v) ∨
   (∃n n0 n1. x = Div n n0 n1 ∧ f1 n n0 n1 = v) ∨ (∃n n0 n1 n2. x = LongMul n n0 n1 n2 ∧ f2 n n0 n1 n2 = v) ∨
   (∃n n0 n1 n2 n3. x = LongDiv n n0 n1 n2 n3 ∧ f3 n n0 n1 n2 n3 = v) ∨
   (∃n n0 n1 n2. x = AddCarry n n0 n1 n2 ∧ f4 n n0 n1 n2 = v) ∨
   (∃n n0 n1 n2. x = AddOverflow n n0 n1 n2 ∧ f5 n n0 n1 n2 = v) ∨
   (∃n n0 n1 n2. x = SubOverflow n n0 n1 n2 ∧ f6 n n0 n1 n2 = v) ∨
   (∃n n0 n1 n2. x = IMul n n0 n1 n2 ∧ f7 n n0 n1 n2 = v) ∨ ∃n n0 n1 n2. x = IDiv n n0 n1 n2 ∧ f8 n n0 n1 n2 = v) ∧
  (addr_CASE x f = v ⇔ ∃n i. x = Addr n i ∧ f n i = v) ∧
  ((case x of Load => v0 | Load8 => v1 | Load16 => v2 | Load32 => v3 | Store => v4 | Store8 => v5 | Store16 => v6 | Store32 => v7) = v ⇔
   x = Load ∧ v0 = v ∨ x = Load8 ∧ v1 = v ∨ x = Load16 ∧ v2 = v ∨ x = Load32 ∧ v3 = v ∨ x = Store ∧ v4 = v ∨
   x = Store8 ∧ v5 = v ∨ x = Store16 ∧ v6 = v ∨ x = Store32 ∧ v7 = v) ∧
  (result_CASE x f f0 f1 f2 f3 v f4 v0 = v' ⇔
   (∃w. x = Result w ∧ f w = v') ∨ (∃w. x = Exception w ∧ f0 w = v') ∨ (∃n. x = Break n ∧ f1 n = v') ∨
   (∃n. x = Continue n ∧ f2 n = v') ∨ (∃w. x = Halt w ∧ f3 w = v') ∨ x = TimeOut ∧ v = v' ∨
   (∃f'. x = FinalFFI f' ∧ f4 f' = v') ∨ x = Error ∧ v0 = v') ∧
  (ffi_result_CASE x f f0 = v ⇔ (∃f' l. x = FFI_return f' l ∧ f f' l = v) ∨ ∃f'. x = FFI_final f' ∧ f0 f' = v) -/
theorem case_eq_thms {α β γ φ ω : Type} :
    (∀ (p : β × γ) (f : β → γ → α) v,
      (match p with | (x,y) => f x y) = v ↔ ∃ x y, p = (x,y) ∧ f x y = v) ∧
    (∀ (x : Prop) (t1 t2 v : α),
      (if x then t1 else t2) = v ↔ ((x ↔ True) ∧ t1 = v) ∨ ((x ↔ False) ∧ t2 = v)) ∧
    (∀ (x : Option α) (v : β) (f : α → β) v',
      (match x with | none => v | some a => f a) = v' ↔
        (x = none ∧ v = v') ∨ ∃ a, x = some a ∧ f a = v') ∧
    (∀ (x : List α) (v : β) (f : α → List α → β) v',
      (match x with | [] => v | a::l => f a l) = v' ↔
        (x = [] ∧ v = v') ∨ ∃ a l, x = a::l ∧ f a l = v') ∧
    (∀ (x : word_loc ω) (f : word ω → α) (f0 : Nat → Nat → α) v,
      (match x with | .Word c => f c | .Loc n n0 => f0 n n0) = v ↔
        (∃ c, x = .Word c ∧ f c = v) ∨ ∃ n n0, x = .Loc n n0 ∧ f0 n n0 = v) ∧
    (∀ (x : asm.inst) (v : α) (f : Nat → Int → α) (f0 : asm.arith → α)
        (f1 : asm.memop → Nat → asm.addr → α) (f2 : asm.fp → α) v',
      (match x with
        | .Skip => v
        | .Const n i => f n i
        | .Arith a => f0 a
        | .Mem m n a => f1 m n a
        | .FP f' => f2 f') = v' ↔
      (x = .Skip ∧ v = v') ∨ (∃ n i, x = .Const n i ∧ f n i = v') ∨
        (∃ a, x = .Arith a ∧ f0 a = v') ∨ (∃ m n a, x = .Mem m n a ∧ f1 m n a = v') ∨
        ∃ f', x = .FP f' ∧ f2 f' = v') ∧
    (∀ (x : asm.binop) (v0 v1 v2 v3 v4 v : α),
      (match x with
        | .Add => v0
        | .Sub => v1
        | .And => v2
        | .Or => v3
        | .Xor => v4) = v ↔
      (x = .Add ∧ v0 = v) ∨ (x = .Sub ∧ v1 = v) ∨ (x = .And ∧ v2 = v) ∨
        (x = .Or ∧ v3 = v) ∨ (x = .Xor ∧ v4 = v)) ∧
    (∀ (x : asm.reg_imm) (f : Nat → α) (f0 : Int → α) v,
      (match x with | .Reg n => f n | .Imm i => f0 i) = v ↔
        (∃ n, x = .Reg n ∧ f n = v) ∨ ∃ i, x = .Imm i ∧ f0 i = v) ∧
    (∀ (x : asm.arith) (f : asm.binop → Nat → Nat → asm.reg_imm → α)
        (f0 : ast.shift → Nat → Nat → asm.reg_imm → α) (f1 : Nat → Nat → Nat → α)
        (f2 : Nat → Nat → Nat → Nat → α) (f3 : Nat → Nat → Nat → Nat → Nat → α)
        (f4 f5 f6 f7 f8 : Nat → Nat → Nat → Nat → α) v,
      (match x with
        | .Binop b n n0 r => f b n n0 r
        | .Shift s n n0 r => f0 s n n0 r
        | .Div n n0 n1 => f1 n n0 n1
        | .LongMul n n0 n1 n2 => f2 n n0 n1 n2
        | .LongDiv n n0 n1 n2 n3 => f3 n n0 n1 n2 n3
        | .AddCarry n n0 n1 n2 => f4 n n0 n1 n2
        | .AddOverflow n n0 n1 n2 => f5 n n0 n1 n2
        | .SubOverflow n n0 n1 n2 => f6 n n0 n1 n2
        | .IMul n n0 n1 n2 => f7 n n0 n1 n2
        | .IDiv n n0 n1 n2 => f8 n n0 n1 n2) = v ↔
      (∃ b n n0 r, x = .Binop b n n0 r ∧ f b n n0 r = v) ∨
        (∃ s n n0 r, x = .Shift s n n0 r ∧ f0 s n n0 r = v) ∨
        (∃ n n0 n1, x = .Div n n0 n1 ∧ f1 n n0 n1 = v) ∨
        (∃ n n0 n1 n2, x = .LongMul n n0 n1 n2 ∧ f2 n n0 n1 n2 = v) ∨
        (∃ n n0 n1 n2 n3, x = .LongDiv n n0 n1 n2 n3 ∧ f3 n n0 n1 n2 n3 = v) ∨
        (∃ n n0 n1 n2, x = .AddCarry n n0 n1 n2 ∧ f4 n n0 n1 n2 = v) ∨
        (∃ n n0 n1 n2, x = .AddOverflow n n0 n1 n2 ∧ f5 n n0 n1 n2 = v) ∨
        (∃ n n0 n1 n2, x = .SubOverflow n n0 n1 n2 ∧ f6 n n0 n1 n2 = v) ∨
        (∃ n n0 n1 n2, x = .IMul n n0 n1 n2 ∧ f7 n n0 n1 n2 = v) ∨
        ∃ n n0 n1 n2, x = .IDiv n n0 n1 n2 ∧ f8 n n0 n1 n2 = v) ∧
    (∀ (x : asm.addr) (f : Nat → Int → α) v,
      (match x with | .Addr n i => f n i) = v ↔ ∃ n i, x = .Addr n i ∧ f n i = v) ∧
    (∀ (x : asm.memop) (v0 v1 v2 v3 v4 v5 v6 v7 v : α),
      (match x with
        | .Load => v0
        | .Load8 => v1
        | .Load16 => v2
        | .Load32 => v3
        | .Store => v4
        | .Store8 => v5
        | .Store16 => v6
        | .Store32 => v7) = v ↔
      (x = .Load ∧ v0 = v) ∨ (x = .Load8 ∧ v1 = v) ∨ (x = .Load16 ∧ v2 = v) ∨
        (x = .Load32 ∧ v3 = v) ∨ (x = .Store ∧ v4 = v) ∨ (x = .Store8 ∧ v5 = v) ∨
        (x = .Store16 ∧ v6 = v) ∨ (x = .Store32 ∧ v7 = v)) ∧
    (∀ (x : stackSem.result ω) (f : word_loc ω → α) (f0 : word_loc ω → α)
        (f1 f2 : Nat → α) (f3 : word_loc ω → α) (v v0 : α)
        (f4 : ffi.final_event → α) (v' : α),
        (match x with
        | .Result w => f w
        | .Exception w => f0 w
        | .Break n => f1 n
        | .Continue n => f2 n
        | .Halt w => f3 w
        | .TimeOut => v
        | .FinalFFI f' => f4 f'
        | .Error => v0) = v' ↔
      (∃ w, x = .Result w ∧ f w = v') ∨ (∃ w, x = .Exception w ∧ f0 w = v') ∨
        (∃ n, x = .Break n ∧ f1 n = v') ∨ (∃ n, x = .Continue n ∧ f2 n = v') ∨
        (∃ w, x = .Halt w ∧ f3 w = v') ∨ (x = .TimeOut ∧ v = v') ∨
        (∃ f', x = .FinalFFI f' ∧ f4 f' = v') ∨ (x = .Error ∧ v0 = v')) ∧
    (∀ (x : ffi.ffi_result φ) (f : ffi.ffi_state φ → List word8 → α)
        (f0 : ffi.final_event → α) v,
      (match x with | .FFI_return f' l => f f' l | .FFI_final f' => f0 f') = v ↔
      (∃ f' l, x = .FFI_return f' l ∧ f f' l = v) ∨ ∃ f', x = .FFI_final f' ∧ f0 f' = v) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨a, b⟩ f v; simp [and_assoc]
  · intro x t1 t2 v; by_cases h : x <;> simp [h]
  all_goals intro x; intros; cases x <;> simp [and_assoc]

/- HOL4: (set_store x y z).ffi = z.ffi ∧
   (set_store x y z).clock = z.clock ∧
   (set_store x y z).use_alloc = z.use_alloc ∧
   (set_store x y z).use_store = z.use_store ∧
   (set_store x y z).use_stack = z.use_stack ∧
   (set_store x y z).code = z.code ∧
   (set_store x y z).be = z.be ∧
   (set_store x y z).gc_fun = z.gc_fun ∧
   (set_store x y z).memory = z.memory ∧
   (set_store x y z).mdomain = z.mdomain ∧
   (set_store x y z).sh_mdomain = z.sh_mdomain ∧
   (set_store x y z).bitmaps = z.bitmaps ∧
   (set_store x y z).data_buffer = z.data_buffer ∧
   (set_store x y z).code_buffer = z.code_buffer ∧
   (set_store x y z).compile = z.compile ∧
   (set_store x y z).compile_oracle = z.compile_oracle ∧
   (set_store x y z).stack_space = z.stack_space ∧
   (set_store x y z).stack = z.stack -/
theorem set_store_const {α C F : Type} (x : store_name) (y : word_loc α) (z : state α C F) :
    (set_store x y z).ffi = z.ffi ∧ (set_store x y z).clock = z.clock ∧
    (set_store x y z).use_alloc = z.use_alloc ∧ (set_store x y z).use_store = z.use_store ∧
    (set_store x y z).use_stack = z.use_stack ∧ (set_store x y z).code = z.code ∧
    (set_store x y z).be = z.be ∧ (set_store x y z).gc_fun = z.gc_fun ∧
    (set_store x y z).memory = z.memory ∧ (set_store x y z).mdomain = z.mdomain ∧
    (set_store x y z).sh_mdomain = z.sh_mdomain ∧ (set_store x y z).bitmaps = z.bitmaps ∧
    (set_store x y z).data_buffer = z.data_buffer ∧ (set_store x y z).code_buffer = z.code_buffer ∧
    (set_store x y z).compile = z.compile ∧ (set_store x y z).compile_oracle = z.compile_oracle ∧
    (set_store x y z).stack_space = z.stack_space ∧ (set_store x y z).stack = z.stack := by simp [set_store]

/- HOL4: set_store x y (z with clock := a) = set_store x y z with clock := a -/
theorem set_store_with_const {α C F : Type} (x : store_name) (y : word_loc α) (z : state α C F) (a : Nat) :
    set_store x y ({z with clock := a}) = {set_store x y z with clock := a} := by simp [set_store]

/- HOL4: (set_var x y z).ffi = z.ffi ∧
   (set_var x y z).clock = z.clock ∧
   (set_var x y z).use_alloc = z.use_alloc ∧
   (set_var x y z).use_store = z.use_store ∧
   (set_var x y z).use_stack = z.use_stack ∧
   (set_var x y z).code = z.code ∧
   (set_var x y z).be = z.be ∧
   (set_var x y z).fp_regs = z.fp_regs ∧
   (set_var x y z).data_buffer = z.data_buffer ∧
   (set_var x y z).code_buffer = z.code_buffer ∧
   (set_var x y z).gc_fun = z.gc_fun ∧
   (set_var x y z).memory = z.memory ∧
   (set_var x y z).mdomain = z.mdomain ∧
   (set_var x y z).sh_mdomain = z.sh_mdomain ∧
   (set_var x y z).bitmaps = z.bitmaps ∧
   (set_var x y z).compile = z.compile ∧
   (set_var x y z).compile_oracle = z.compile_oracle ∧
   (set_var x y z).store = z.store ∧
   (set_var x y z).stack = z.stack ∧
   (set_var x y z).stack_space = z.stack_space -/
theorem set_var_const {α C F : Type} (x : Nat) (y : word_loc α) (z : state α C F) :
    (set_var x y z).ffi = z.ffi ∧ (set_var x y z).clock = z.clock ∧
    (set_var x y z).use_alloc = z.use_alloc ∧ (set_var x y z).use_store = z.use_store ∧
    (set_var x y z).use_stack = z.use_stack ∧ (set_var x y z).code = z.code ∧
    (set_var x y z).be = z.be ∧ (set_var x y z).fp_regs = z.fp_regs ∧
    (set_var x y z).data_buffer = z.data_buffer ∧ (set_var x y z).code_buffer = z.code_buffer ∧
    (set_var x y z).gc_fun = z.gc_fun ∧ (set_var x y z).memory = z.memory ∧
    (set_var x y z).mdomain = z.mdomain ∧ (set_var x y z).sh_mdomain = z.sh_mdomain ∧
    (set_var x y z).bitmaps = z.bitmaps ∧ (set_var x y z).compile = z.compile ∧
    (set_var x y z).compile_oracle = z.compile_oracle ∧ (set_var x y z).store = z.store ∧
    (set_var x y z).stack = z.stack ∧ (set_var x y z).stack_space = z.stack_space := by simp [set_var]

/- HOL4: set_var x y (z with clock := clk) = set_var x y z with clock := clk ∧
   set_var x y (z with memory := m) = set_var x y z with memory := m ∧
   set_var x y (z with ffi := ffi) = set_var x y z with ffi := ffi /\
   set_var x y (z with stack := stk) = set_var x y z with stack := stk /\
   set_var x y (z with stack_space := stk_space) = set_var x y z with stack_space := stk_space -/
theorem set_var_with_const {α C F G : Type} (x : Nat) (y : word_loc α) (z : state α C F)
    (clk : Nat) (m : word α → word_loc α) (ffi : ffi_state G) (stk : List (word_loc α)) (stk_space : Nat) :
    set_var x y ({z with clock := clk}) = {(set_var x y z) with clock := clk} ∧
    set_var x y ({z with memory := m}) = {(set_var x y z) with memory := m} ∧
    set_var x y ({z with ffi := ffi}) = {(set_var x y z) with ffi := ffi} ∧
    set_var x y ({z with stack := stk}) = {(set_var x y z) with stack := stk} ∧
    set_var x y ({z with stack_space := stk_space}) = {(set_var x y z) with stack_space := stk_space} := by simp [set_var]

/- HOL4: set_fp_var x y (z with clock := k) = set_fp_var x y z with clock := k -/
theorem set_fp_var_with_const {α C F : Type} (x : Nat) (y : word64) (z : state α C F) (k : Nat) :
    set_fp_var x y ({z with clock := k}) = {(set_fp_var x y z) with clock := k} := by simp [set_fp_var]

/- HOL4: (set_fp_var x y z).ffi = z.ffi ∧
   (set_fp_var x y z).clock = z.clock ∧
   (set_fp_var x y z).use_alloc = z.use_alloc ∧
   (set_fp_var x y z).use_store = z.use_store ∧
   (set_fp_var x y z).use_stack = z.use_stack ∧
   (set_fp_var x y z).code = z.code ∧
   (set_fp_var x y z).be = z.be ∧
   (set_fp_var x y z).gc_fun = z.gc_fun ∧
   (set_fp_var x y z).mdomain = z.mdomain ∧
   (set_fp_var x y z).sh_mdomain = z.sh_mdomain ∧
   (set_fp_var x y z).bitmaps = z.bitmaps ∧
   (set_fp_var x y z).compile = z.compile ∧
   (set_fp_var x y z).compile_oracle = z.compile_oracle ∧
   (set_fp_var x y z).stack = z.stack ∧
   (set_fp_var x y z).stack_space = z.stack_space -/
theorem set_fp_var_const {α C F : Type} (x : Nat) (y : word64) (z : state α C F) :
    (set_fp_var x y z).ffi = z.ffi ∧ (set_fp_var x y z).clock = z.clock ∧
    (set_fp_var x y z).use_alloc = z.use_alloc ∧ (set_fp_var x y z).use_store = z.use_store ∧
    (set_fp_var x y z).use_stack = z.use_stack ∧ (set_fp_var x y z).code = z.code ∧
    (set_fp_var x y z).be = z.be ∧ (set_fp_var x y z).gc_fun = z.gc_fun ∧
    (set_fp_var x y z).mdomain = z.mdomain ∧ (set_fp_var x y z).sh_mdomain = z.sh_mdomain ∧
    (set_fp_var x y z).bitmaps = z.bitmaps ∧ (set_fp_var x y z).compile = z.compile ∧
    (set_fp_var x y z).compile_oracle = z.compile_oracle ∧ (set_fp_var x y z).stack = z.stack ∧
    (set_fp_var x y z).stack_space = z.stack_space := by simp [set_fp_var]

/- HOL4: get_fp_var x (y with clock := k) = get_fp_var x y -/
theorem get_fp_var_with_const {α C F : Type} (x : Nat) (y : state α C F) (k : Nat) :
    get_fp_var x ({y with clock := k}) = get_fp_var x y := by rfl

/- HOL4: get_var r (t with clock := clk) = get_var r t /\ get_var r (t with stack_space := stk_space) = get_var r t -/
theorem get_var_with_const {α C F : Type} (r : Nat) (t : state α C F) (clk stk_space : Nat) :
    get_var r ({t with clock := clk}) = get_var r t ∧ get_var r ({t with stack_space := stk_space}) = get_var r t := by simp [get_var]

/- HOL4: get_vars xs (y with clock := k) = get_vars xs y -/
theorem get_vars_with_const {α C F : Type} (xs : List Nat) (y : state α C F) (k : Nat) :
    get_vars xs ({y with clock := k}) = get_vars xs y := by
  induction xs with
  | nil => rfl
  | cons r xs ih => simp [get_vars, get_var, ih]

/- HOL4: get_var_imm x (y with clock := k) = get_var_imm x y -/
theorem get_var_imm_with_const {α C F : Type} (x : reg_imm) (y : state α C F) (k : Nat) :
    get_var_imm x ({y with clock := k}) = get_var_imm x y := by cases x <;> rfl

/- HOL4: (set_fp_var x y z).stack_space = z.stack_space /\ (set_fp_var x y z).stack = z.stack -/
theorem set_fp_var_const_local {α C F : Type} (x : Nat) (y : word64) (z : state α C F) :
    (set_fp_var x y z).stack_space = z.stack_space ∧ (set_fp_var x y z).stack = z.stack := by simp [set_fp_var]

/- HOL4: (empty_env x).ffi = x.ffi ∧
   (empty_env x).clock = x.clock ∧
   (empty_env z).use_alloc = z.use_alloc ∧
   (empty_env z).use_store = z.use_store ∧
   (empty_env z).use_stack = z.use_stack ∧
   (empty_env z).code = z.code ∧
   (empty_env z).be = z.be ∧
   (empty_env z).gc_fun = z.gc_fun ∧
   (empty_env z).mdomain = z.mdomain ∧
   (empty_env z).sh_mdomain = z.sh_mdomain ∧
   (empty_env z).bitmaps = z.bitmaps ∧
   (empty_env z).data_buffer = z.data_buffer ∧
   (empty_env z).code_buffer = z.code_buffer ∧
   (empty_env z).compile = z.compile ∧
   (empty_env z).compile_oracle = z.compile_oracle -/
theorem empty_env_const {α C F α' C' F' : Type} (x : state α C F) (z : state α' C' F') :
    (empty_env x).ffi = x.ffi ∧ (empty_env x).clock = x.clock ∧
    (empty_env z).use_alloc = z.use_alloc ∧ (empty_env z).use_store = z.use_store ∧
    (empty_env z).use_stack = z.use_stack ∧ (empty_env z).code = z.code ∧
    (empty_env z).be = z.be ∧ (empty_env z).gc_fun = z.gc_fun ∧ (empty_env z).mdomain = z.mdomain ∧
    (empty_env z).sh_mdomain = z.sh_mdomain ∧ (empty_env z).bitmaps = z.bitmaps ∧
    (empty_env z).data_buffer = z.data_buffer ∧ (empty_env z).code_buffer = z.code_buffer ∧
    (empty_env z).compile = z.compile ∧ (empty_env z).compile_oracle = z.compile_oracle := by simp [empty_env]

/- HOL4: empty_env (x with clock := y) = empty_env x with clock := y -/
theorem empty_env_with_const {α C F : Type} (x : state α C F) (y : Nat) :
    empty_env ({x with clock := y}) = {(empty_env x) with clock := y} := by simp [empty_env]

/- HOL4: alloc w s = (r,t) ⇒ t.ffi = s.ffi /\
    t.clock = s.clock /\ t.use_alloc = s.use_alloc /\
    t.use_store = s.use_store /\ t.use_stack = s.use_stack /\
    t.code = s.code /\ t.be = s.be /\ t.gc_fun = s.gc_fun /\
    t.mdomain = s.mdomain /\ t.sh_mdomain = s.sh_mdomain /\
    t.bitmaps = s.bitmaps /\ t.compile = s.compile /\
    t.data_buffer = s.data_buffer /\ t.code_buffer = s.code_buffer /\
    t.compile_oracle = s.compile_oracle -/
theorem alloc_const {α C F : Type} (w : word α) (s : state α C F) (r : Option (result α)) (t : state α C F) :
    alloc w s = (r,t) → t.ffi = s.ffi ∧ t.clock = s.clock ∧ t.use_alloc = s.use_alloc ∧
    t.use_store = s.use_store ∧ t.use_stack = s.use_stack ∧ t.code = s.code ∧ t.be = s.be ∧
    t.gc_fun = s.gc_fun ∧ t.mdomain = s.mdomain ∧ t.sh_mdomain = s.sh_mdomain ∧ t.bitmaps = s.bitmaps ∧
    t.compile = s.compile ∧ t.data_buffer = s.data_buffer ∧ t.code_buffer = s.code_buffer ∧
    t.compile_oracle = s.compile_oracle := by
  intro h
  obtain ⟨_, _, _, _, e⟩ := _root_.Aux.M13PartO.alloc_frame w s
  rw [h] at e
  dsimp only at e
  subst e
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/- HOL4: store_const_sem t1 t2 s = (r,t) ⇒ t.ffi = s.ffi /\
    t.clock = s.clock /\ t.use_alloc = s.use_alloc /\
    t.use_store = s.use_store /\ t.use_stack = s.use_stack /\
    t.code = s.code /\ t.be = s.be /\ t.gc_fun = s.gc_fun /\
    t.mdomain = s.mdomain /\ t.sh_mdomain = s.sh_mdomain /\
    t.bitmaps = s.bitmaps /\ t.compile = s.compile /\ t.store = s.store /\
    t.data_buffer = s.data_buffer /\ t.code_buffer = s.code_buffer /\
    t.compile_oracle = s.compile_oracle -/
theorem store_const_sem_const {α β C F : Type} (t1 t2 : Nat) (s : state α C F) (r : Option (result β)) (t : state α C F) :
    store_const_sem t1 t2 s = (r,t) → t.ffi = s.ffi ∧ t.clock = s.clock ∧ t.use_alloc = s.use_alloc ∧
    t.use_store = s.use_store ∧ t.use_stack = s.use_stack ∧ t.code = s.code ∧ t.be = s.be ∧
    t.gc_fun = s.gc_fun ∧ t.mdomain = s.mdomain ∧ t.sh_mdomain = s.sh_mdomain ∧ t.bitmaps = s.bitmaps ∧
    t.compile = s.compile ∧ t.store = s.store ∧ t.data_buffer = s.data_buffer ∧ t.code_buffer = s.code_buffer ∧
    t.compile_oracle = s.compile_oracle := by
  intro h
  obtain ⟨_, _, e⟩ := _root_.Aux.M13PartO.store_const_frame (β := β) t1 t2 s
  rw [h] at e
  dsimp only at e
  subst e
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/- HOL4: gc (x with clock := k) = OPTION_MAP (λs. s with clock := k) (gc x) -/
theorem gc_with_const {α C F : Type} (x : state α C F) (k : Nat) :
    gc ({x with clock := k}) = (gc x).map (fun s => {s with clock := k}) := by
  exact _root_.Aux.M13PartO.gc_set x k

/- HOL4: alloc x (y with clock := z) = (I ## (λs. s with clock := z))(alloc x y) -/
theorem alloc_with_const {α C F : Type} (x : word α) (y : state α C F) (z : Nat) :
    alloc x ({y with clock := z}) = HOL.PAIR_MAP id (fun s => {s with clock := z}) (alloc x y) := by
  exact _root_.Aux.M13PartO.alloc_set x y z

/- HOL4: store_const_sem t1 t2 (y with clock := z) = (I ## (λs. s with clock := z))(store_const_sem t1 t2 y) -/
theorem store_const_sem_with_const {α β C F : Type} (t1 t2 : Nat) (y : state α C F) (z : Nat) :
    store_const_sem (α := α) (β := β) t1 t2 ({y with clock := z}) =
      HOL.PAIR_MAP id (fun s => {s with clock := z})
        (store_const_sem (α := α) (β := β) t1 t2 y) := by
  exact _root_.Aux.M13PartO.store_const_set t1 t2 y z

/- HOL4: mem_store x y (z with clock := k) = OPTION_MAP (λs. s with clock := k) (mem_store x y z) -/
theorem mem_load_with_const {α C F : Type} (x : word α) (y : word_loc α) (z : state α C F) (k : Nat) :
    mem_store x y ({z with clock := k}) = (mem_store x y z).map (fun s => {s with clock := k}) := by
  simp [mem_store]

/- HOL4: sh_mem_load r x (y with clock := k) = (I ## (λs. s with clock := k)) (sh_mem_load r x y) -/
theorem sh_mem_load_with_const {α C F : Type} (r : Nat) (x : word α) (y : state α C F) (k : Nat) :
    sh_mem_load r x ({y with clock := k}) = HOL.PAIR_MAP id (fun s => {s with clock := k}) (sh_mem_load r x y) := by
  unfold sh_mem_load
  by_cases h : y.sh_mdomain x
  · simp [h]
    cases hffi : ffi.call_FFI y.ffi (ffi.SharedMem ffi.MappedRead) [0] (word_to_bytes x False) <;> simp [hffi, HOL.PAIR_MAP]
  · simp [h, HOL.PAIR_MAP]

/- HOL4: sh_mem_store x y (z with clock := k) = (I ## (λs. s with clock := k)) (sh_mem_store x y z) -/
theorem sh_mem_store_with_const {α C F : Type} (x : Nat) (y : word α) (z : state α C F) (k : Nat) :
    sh_mem_store x y ({z with clock := k}) = HOL.PAIR_MAP id (fun s => {s with clock := k}) (sh_mem_store x y z) := by
  exact _root_.Aux.M13PartO.sh_mem_op_set .Store x y z k

/- HOL4: sh_mem_load32 r x (y with clock := k) = (I ## (λs. s with clock := k)) (sh_mem_load32 r x y) -/
theorem sh_mem_load32_with_const {α C F : Type} (r : Nat) (x : word α) (y : state α C F) (k : Nat) :
    sh_mem_load32 r x ({y with clock := k}) = HOL.PAIR_MAP id (fun s => {s with clock := k}) (sh_mem_load32 r x y) := by
  exact _root_.Aux.M13PartO.sh_mem_op_set .Load32 r x y k
/- HOL4: sh_mem_store32 x y (z with clock := k) = (I ## (λs. s with clock := k)) (sh_mem_store32 x y z) -/
theorem sh_mem_store32_with_const {α C F : Type} (x : Nat) (y : word α) (z : state α C F) (k : Nat) :
    sh_mem_store32 x y ({z with clock := k}) = HOL.PAIR_MAP id (fun s => {s with clock := k}) (sh_mem_store32 x y z) := by
  exact _root_.Aux.M13PartO.sh_mem_op_set .Store32 x y z k
/- HOL4: sh_mem_load16 r x (y with clock := k) = (I ## (λs. s with clock := k)) (sh_mem_load16 r x y) -/
theorem sh_mem_load16_with_const {α C F : Type} (r : Nat) (x : word α) (y : state α C F) (k : Nat) :
    sh_mem_load16 r x ({y with clock := k}) = HOL.PAIR_MAP id (fun s => {s with clock := k}) (sh_mem_load16 r x y) := by
  exact _root_.Aux.M13PartO.sh_mem_op_set .Load16 r x y k
/- HOL4: sh_mem_store16 x y (z with clock := k) = (I ## (λs. s with clock := k)) (sh_mem_store16 x y z) -/
theorem sh_mem_store16_with_const {α C F : Type} (x : Nat) (y : word α) (z : state α C F) (k : Nat) :
    sh_mem_store16 x y ({z with clock := k}) = HOL.PAIR_MAP id (fun s => {s with clock := k}) (sh_mem_store16 x y z) := by
  exact _root_.Aux.M13PartO.sh_mem_op_set .Store16 x y z k
/- HOL4: sh_mem_load_byte r x (y with clock := k) = (I ## (λs. s with clock := k)) (sh_mem_load_byte r x y) -/
theorem sh_mem_load_byte_with_const {α C F : Type} (r : Nat) (x : word α) (y : state α C F) (k : Nat) :
    sh_mem_load_byte r x ({y with clock := k}) = HOL.PAIR_MAP id (fun s => {s with clock := k}) (sh_mem_load_byte r x y) := by
  exact _root_.Aux.M13PartO.sh_mem_op_set .Load8 r x y k
/- HOL4: sh_mem_store_byte x y (z with clock := k) = (I ## (λs. s with clock := k)) (sh_mem_store_byte x y z) -/
theorem sh_mem_store_byte_with_const {α C F : Type} (x : Nat) (y : word α) (z : state α C F) (k : Nat) :
    sh_mem_store_byte x y ({z with clock := k}) = HOL.PAIR_MAP id (fun s => {s with clock := k}) (sh_mem_store_byte x y z) := by
  exact _root_.Aux.M13PartO.sh_mem_op_set .Store8 x y z k

/- HOL4: sh_mem_op op x y (z with clock := k) = (I ## (λs. s with clock := k)) (sh_mem_op op x y z) -/
theorem sh_mem_op_with_const {α C F : Type} (op : memop) (x : Nat) (y : word α) (z : state α C F) (k : Nat) :
    sh_mem_op op x y ({z with clock := k}) = HOL.PAIR_MAP id (fun s => {s with clock := k}) (sh_mem_op op x y z) := by
  exact _root_.Aux.M13PartO.sh_mem_op_set op x y z k

/- HOL4: word_exp (s with clock := k) y = word_exp s y -/
theorem word_exp_with_const {α C F : Type} (s : state α C F) (y : wordLang.exp) (k : Nat) :
    word_exp ({s with clock := k}) y = word_exp s y := by
  exact _root_.Aux.M13PartO.word_exp_set s y k

/- HOL4: assign x y (s with clock := k) = OPTION_MAP (λs. s with clock := k) (assign x y s) -/
theorem assign_with_const {α C F : Type} (x : Nat) (y : wordLang.exp) (s : state α C F) (k : Nat) :
    assign x y ({s with clock := k}) = (assign x y s).map (fun s => {s with clock := k}) := by
  unfold assign
  rw [word_exp_with_const]
  cases word_exp s y <;> rfl

/- HOL4: inst i (s with clock := k) = OPTION_MAP (λs. s with clock := k) (inst i s) -/
theorem inst_with_const {α C F : Type} (i : asm.inst) (s : state α C F) (k : Nat) :
    inst i ({s with clock := k}) = (inst i s).map (fun s => {s with clock := k}) := by
  exact _root_.Aux.M13PartO.inst_upd (fun s : state α C F => {s with clock := k}) i s rfl (fun _ => rfl)

/- HOL4: (dec_clock s).ffi = s.ffi ∧
   (dec_clock z).use_alloc = z.use_alloc ∧
   (dec_clock z).use_store = z.use_store ∧
   (dec_clock z).use_stack = z.use_stack ∧
   (dec_clock z).stack = z.stack ∧
   (dec_clock z).store = z.store ∧
   (dec_clock z).code = z.code ∧
   (dec_clock z).data_buffer = z.data_buffer ∧
   (dec_clock z).code_buffer = z.code_buffer ∧
   (dec_clock z).fp_regs = z.fp_regs ∧
   (dec_clock z).be = z.be ∧
   (dec_clock z).gc_fun = z.gc_fun ∧
   (dec_clock z).memory = z.memory ∧
   (dec_clock z).mdomain = z.mdomain ∧
   (dec_clock z).sh_mdomain = z.sh_mdomain ∧
   (dec_clock z).bitmaps = z.bitmaps ∧
   (dec_clock z).stack_space = z.stack_space ∧
   (dec_clock z).compile = z.compile ∧
   (dec_clock z).compile_oracle = z.compile_oracle -/
theorem dec_clock_const {α C F α' C' F' : Type} (s : state α C F) (z : state α' C' F') :
    (dec_clock s).ffi = s.ffi ∧ (dec_clock z).use_alloc = z.use_alloc ∧ (dec_clock z).use_store = z.use_store ∧
    (dec_clock z).use_stack = z.use_stack ∧ (dec_clock z).stack = z.stack ∧ (dec_clock z).store = z.store ∧
    (dec_clock z).code = z.code ∧ (dec_clock z).data_buffer = z.data_buffer ∧ (dec_clock z).code_buffer = z.code_buffer ∧
    (dec_clock z).fp_regs = z.fp_regs ∧ (dec_clock z).be = z.be ∧ (dec_clock z).gc_fun = z.gc_fun ∧
    (dec_clock z).memory = z.memory ∧ (dec_clock z).mdomain = z.mdomain ∧ (dec_clock z).sh_mdomain = z.sh_mdomain ∧
    (dec_clock z).bitmaps = z.bitmaps ∧ (dec_clock z).stack_space = z.stack_space ∧
    (dec_clock z).compile = z.compile ∧ (dec_clock z).compile_oracle = z.compile_oracle := by simp [dec_clock]

/- HOL4: (f ## g) p = (x,y) <=> ∃q r. p = (q,r) /\ x = f q /\ y = g r -/
theorem pair_map_eq {α β γ δ : Type} (f : α → γ) (g : β → δ) (p : α × β) (x : γ) (y : δ) :
    HOL.PAIR_MAP f g p = (x,y) ↔ ∃q r, p = (q,r) ∧ x = f q ∧ y = g r := by
  cases p with
  | mk q r =>
      constructor
      · intro h
        simp [HOL.PAIR_MAP] at h
        exact ⟨q, r, rfl, h.1.symm, h.2.symm⟩
      · rintro ⟨q', r', hp, hx, hy⟩
        cases hp
        simp [HOL.PAIR_MAP, hx, hy]

/- HOL4: bad_fun_return res ==> res = NONE ∨ ∃n. res = SOME (Break n) ∨ res = SOME (Continue n) -/
theorem bad_fun_return_IMP {α : Type} (res : Option (result α)) :
    bad_fun_return res → res = none ∨ ∃n, res = some (.Break n) ∨ res = some (.Continue n) := by
  cases res with
  | none => simp [bad_fun_return]
  | some r => cases r <;> simp [bad_fun_return]

/- HOL4: cont_loop res ==> res = NONE ∨ res = SOME (Continue 0) -/
theorem cont_loop_IMP {α : Type} (res : Option (result α)) :
    cont_loop res → res = none ∨ res = some (.Continue 0) := by
  cases res with
  | none => simp [cont_loop]
  | some r => cases r <;> simp [cont_loop]

/- HOL4: (s with clock := k).ffi = s.ffi -/
theorem with_clock_ffi {F : Type} (s : semanticPrimitives.state F) (k : Nat) :
    ({s with clock := k}).ffi = s.ffi := by rfl

/- HOL4: ∀a b c x y z. map_bitmap a b c = SOME (x,y,z) ⇒
    LENGTH c = LENGTH x + LENGTH z ∧ LENGTH x = LENGTH a -/
theorem map_bitmap_length {α : Type} (a : List Bool) (b c : List α) (x y z : List α) :
    map_bitmap a b c = some (x,y,z) → c.length = x.length + z.length ∧ x.length = a.length := by
  induction a generalizing b c x with
  | nil => intro h; simp [map_bitmap] at h; simp [h.1, h.2.2]
  | cons a as ih =>
    intro h
    cases c with
    | nil => cases a <;> cases b <;> simp [map_bitmap] at h
    | cons r rs =>
      cases a with
      | false =>
        rw [map_bitmap] at h
        obtain ⟨⟨u,v,w⟩, h', e⟩ := Option.map_eq_some_iff.1 h
        cases e
        have := ih _ _ _ h'
        dsimp only [List.length_cons] at this ⊢
        omega
      | true =>
        cases b with
        | nil => simp [map_bitmap] at h
        | cons t ts =>
          rw [map_bitmap] at h
          obtain ⟨⟨u,v,w⟩, h', e⟩ := Option.map_eq_some_iff.1 h
          cases e
          have := ih _ _ _ h'
          dsimp only [List.length_cons] at this ⊢
          omega

/- HOL4: ∀bs enc orig_stack new_stack. dec_stack bs enc orig_stack = SOME new_stack ⇒
    LENGTH orig_stack = LENGTH new_stack -/
theorem dec_stack_length {α β : Type} (bs : List (word α)) (enc orig_stack new_stack : List (word_loc β)) :
    dec_stack bs enc orig_stack = some new_stack → orig_stack.length = new_stack.length := by
  unfold dec_stack
  generalize orig_stack.length + 1 = n
  induction n generalizing enc orig_stack new_stack with
  | zero => intro h; cases orig_stack <;> simp [dec_stack_fuel] at h
  | succ n ih =>
    intro h
    cases orig_stack with
    | nil => simp [dec_stack_fuel] at h
    | cons w ws =>
      rw [dec_stack_fuel.eq_def] at h
      dsimp only at h
      split at h
      · split at h
        · split at h
          · rename_i h'
            cases h
            rw [h'.2]
            rfl
          · cases h
        · split at h
          · cases h
          · split at h
            · cases h
            · rename_i h'
              obtain ⟨rest, hr, e⟩ := Option.map_eq_some_iff.1 h
              cases e
              have h1 := ih _ _ _ hr
              have h2 := (map_bitmap_length _ _ _ _ _ _ h').1
              simp only [List.length_cons, List.length_append]
              omega
      · cases h

/- HOL4: find_code d r code = SOME e ==> get_labels e SUBSET loc_check code -/
theorem find_code_IMP_get_labels {α β γ : Type} (d : Sum Nat β) (r : HOL.fmap β (word_loc α))
    (code : HOL.num_map (stackLang.prog × γ)) (e : stackLang.prog) :
    stackSem.find_code d r code = some e → HOL.SUBSET (stackSem.get_labels e) (fun ls => stackSem.loc_check code ls) := by
  intro h ls hl
  cases d with
  | inl p => exact Or.inr ⟨p, e, h, hl⟩
  | inr q =>
    unfold find_code at h
    dsimp only at h
    split at h
    · exact Or.inr ⟨_, e, h, hl⟩
    · cases h

/- HOL4: sh_mem_op op a r s = (res,t) ⇒ t.clock = s.clock ∧
    t.use_alloc = s.use_alloc ∧ t.use_store = s.use_store ∧
    t.use_stack = s.use_stack ∧ t.code = s.code ∧ t.be = s.be ∧
    t.gc_fun = s.gc_fun ∧ t.mdomain = s.mdomain ∧
    t.sh_mdomain = s.sh_mdomain ∧ t.bitmaps = s.bitmaps ∧
    t.compile = s.compile ∧ t.compile_oracle = s.compile_oracle -/
theorem sh_mem_op_const {α C F : Type} (op : memop) (a r : Nat) (s : state α C F)
    (res : Option (result α)) (t : state α C F) :
    sh_mem_op op a r s = (res,t) → t.clock = s.clock ∧ t.use_alloc = s.use_alloc ∧
    t.use_store = s.use_store ∧ t.use_stack = s.use_stack ∧ t.code = s.code ∧ t.be = s.be ∧
    t.gc_fun = s.gc_fun ∧ t.mdomain = s.mdomain ∧ t.sh_mdomain = s.sh_mdomain ∧ t.bitmaps = s.bitmaps ∧
    t.compile = s.compile ∧ t.compile_oracle = s.compile_oracle := by
  intro h
  obtain ⟨_, _, e, _⟩ := _root_.Aux.M13PartO.sh_mem_op_frame op a r s
  rw [h] at e
  dsimp only at e
  subst e
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/- HOL4: inst i s = SOME t ⇒ t.ffi = s.ffi ∧ t.clock = s.clock ∧
    t.use_alloc = s.use_alloc ∧ t.use_store = s.use_store ∧
    t.use_stack = s.use_stack ∧ t.code = s.code ∧ t.be = s.be ∧
    t.gc_fun = s.gc_fun ∧ t.mdomain = s.mdomain ∧
    t.sh_mdomain = s.sh_mdomain ∧ t.bitmaps = s.bitmaps ∧
    t.compile = s.compile ∧ t.compile_oracle = s.compile_oracle -/
theorem inst_const {α C F : Type} (i : asm.inst) (s t : state α C F) :
    inst i s = some t → t.ffi = s.ffi ∧ t.clock = s.clock ∧ t.use_alloc = s.use_alloc ∧
    t.use_store = s.use_store ∧ t.use_stack = s.use_stack ∧ t.code = s.code ∧ t.be = s.be ∧
    t.gc_fun = s.gc_fun ∧ t.mdomain = s.mdomain ∧ t.sh_mdomain = s.sh_mdomain ∧
    t.bitmaps = s.bitmaps ∧ t.compile = s.compile ∧ t.compile_oracle = s.compile_oracle := by
  intro h
  obtain ⟨_, _, _, rfl⟩ := _root_.Aux.M13PartO.inst_frame h
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/- HOL4: !c s r s1. evaluate (c,s) = (r,s1) ==> s1.use_alloc = s.use_alloc /\
      s1.use_store = s.use_store /\ s1.use_stack = s.use_stack /\
      s1.be = s.be /\ s1.gc_fun = s.gc_fun /\ s1.mdomain = s.mdomain /\
      s1.sh_mdomain = s.sh_mdomain /\ s1.compile = s.compile -/
theorem evaluate_consts {α C F : Type} (c : stackLang.prog) (s s1 : state α C F) (r : Option (result α)) :
    evaluate (c,s) = (r,s1) → s1.use_alloc = s.use_alloc ∧ s1.use_store = s.use_store ∧
    s1.use_stack = s.use_stack ∧ s1.be = s.be ∧ s1.gc_fun = s.gc_fun ∧ s1.mdomain = s.mdomain ∧
    s1.sh_mdomain = s.sh_mdomain ∧ s1.compile = s.compile := by
  intro h
  have := (_root_.Aux.M13PartO.ev_fr c s).consts
  rw [h] at this
  exact this

/- HOL4: ∀c s r s1. evaluate (c,s) = (r,s1) ⇒ ∃n.
    s1.compile_oracle = shift_seq n s.compile_oracle /\
    s1.code = FOLDL union s.code
      (MAP (fromAList o FST o SND) (GENLIST s.compile_oracle n)) /\
    s1.bitmaps = s.bitmaps ++ FLAT (MAP (SND o SND) (GENLIST s.compile_oracle n)) -/
theorem evaluate_code_bitmaps {α C F : Type} (c : stackLang.prog) (s s1 : state α C F) (r : Option (result α)) :
    evaluate (c,s) = (r,s1) → ∃ n,
      s1.compile_oracle = misc.shift_seq n s.compile_oracle ∧
      s1.code = HOL.FOLDL sptree.union s.code
        (List.map (fun x => sptree.fromAList x.2.1) (HOL.GENLIST s.compile_oracle n)) ∧
      s1.bitmaps = s.bitmaps ++ List.flatten (List.map (fun x => x.2.2) (HOL.GENLIST s.compile_oracle n)) := by
  intro h
  have := (_root_.Aux.M13PartO.ev_fr c s).code
  rw [h] at this
  exact this

/- HOL4: ∀c s r s1. evaluate (c,s) = (r,s1) ⇒
    isPREFIX s.bitmaps s1.bitmaps /\ subspt s.code s1.code -/
theorem evaluate_mono {α C F : Type} (c : stackLang.prog) (s s1 : state α C F) (r : Option (result α)) :
    evaluate (c,s) = (r,s1) → isPREFIX s.bitmaps s1.bitmaps ∧ sptree.subspt s.code s1.code := by
  intro h
  obtain ⟨n, _, hc, hb⟩ := evaluate_code_bitmaps c s s1 r h
  refine ⟨(_root_.Aux.isPREFIX_iff _ _).2 (hb ▸ List.prefix_append _ _), ?_⟩
  apply _root_.Aux.M12PartC.subspt_of
  rw [hc]
  generalize List.map (fun x => sptree.fromAList x.2.1) (HOL.GENLIST s.compile_oracle n) = l
  generalize s.code = t
  intro k v hk
  induction l generalizing t with
  | nil => exact hk
  | cons a l ih =>
    refine ih (sptree.union t a) ?_
    rw [_root_.Aux.lookup_union, hk]

/- HOL4: !exps s1 res s2. evaluate (exps,s1) = (res,s2) ==> s1.ffi.io_events ≼ s2.ffi.io_events -/
theorem evaluate_io_events_mono {α C F : Type} (exps : stackLang.prog) (s1 s2 : state α C F) (res : Option (result α)) :
    evaluate (exps,s1) = (res,s2) → HOL.isPREFIX s1.ffi.io_events s2.ffi.io_events := by
  intro h
  have := (_root_.Aux.M13PartO.ev_fr exps s1).io
  rw [h] at this
  exact (_root_.Aux.isPREFIX_iff _ _).2 this

/- HOL4: ∀p s r s'. evaluate (p,s) = (r,s') /\ r <> SOME TimeOut ⇒
    evaluate (p,s with clock := s.clock + extra) = (r,s' with clock := s'.clock + extra) -/
theorem evaluate_add_clock {α C F : Type} (p : stackLang.prog) (s s' : state α C F)
    (r : Option (result α)) (extra : Nat) :
    evaluate (p,s) = (r,s') → r ≠ some .TimeOut →
    evaluate (p,{s with clock := s.clock + extra}) = (r,{s' with clock := s'.clock + extra}) := by
  exact _root_.Aux.M13PartO.add_clock p s s' r extra

/- HOL4: ∀e s. (SND (evaluate (e,s))).ffi.io_events ≼
    (SND (evaluate (e,s with clock := s.clock + extra))).ffi.io_events -/
theorem evaluate_add_clock_io_events_mono {α C F : Type} (e : stackLang.prog) (s : state α C F) (extra : Nat) :
    HOL.isPREFIX (evaluate (e,s)).2.ffi.io_events (evaluate (e,{s with clock := s.clock + extra})).2.ffi.io_events := by
  exact (_root_.Aux.isPREFIX_iff _ _).2 (_root_.Aux.M13PartO.add_io e s extra)

/-- A change `g` of the state that a clock-neutral program does not notice. -/
structure _root_.Aux.M13PartO.Neu {α C F C' F' : Type} (g : state α C F → state α C' F') : Prop where
  regs : ∀ s, (g s).regs = s.regs
  code : ∀ s, (g s).code = s.code
  inst : ∀ i s, inst i (g s) = (inst i s).map g
  sv : ∀ r x s, set_var r x (g s) = g (set_var r x s)
  ee : ∀ s, empty_env (g s) = g (empty_env s)

theorem _root_.Aux.M13PartO.neutral {α C F C' F' : Type} {g : state α C F → state α C' F'}
    (hg : _root_.Aux.M13PartO.Neu g) (p : stackLang.prog) (s : state α C F) (h : clock_neutral p) :
      evaluate (p,g s) = ((evaluate (p,s)).1, g (evaluate (p,s)).2) :=
  go p s h
where go : ∀ (p : stackLang.prog) (s : state α C F), clock_neutral p →
      evaluate (p,g s) = ((evaluate (p,s)).1, g (evaluate (p,s)).2)
  | .Skip, s, _ => by rw [evaluate_def .Skip s, evaluate_def .Skip (g s)]
  | .Halt v, s, _ => by
      rw [evaluate_def (.Halt v) s, evaluate_def (.Halt v) (g s)]
      dsimp only
      rw [show get_var v (g s) = get_var v s by unfold get_var; rw [hg.regs]]
      cases get_var v s with
      | none => rfl
      | some w => dsimp only; rw [hg.ee]
  | .Inst i, s, _ => by
      rw [evaluate_def (.Inst i) s, evaluate_def (.Inst i) (g s)]
      dsimp only
      rw [hg.inst]
      cases stackSem.inst i s <;> rfl
  | .LocValue r l1 l2, s, _ => by
      rw [evaluate_def (.LocValue r l1 l2) s, evaluate_def (.LocValue r l1 l2) (g s)]
      dsimp only
      rw [hg.code, hg.sv]
      split <;> rfl
  | .Seq p q, s, h => by
      have h1 := go p s h.1
      rw [evaluate_def (.Seq p q) s, evaluate_def (.Seq p q) (g s)]
      dsimp only
      rw [h1]
      dsimp only
      by_cases h0 : (evaluate (p,s)).1 = none
      · simp only [if_pos h0]
        exact go q _ h.2
      · simp only [if_neg h0]
  | .If c r ri p q, s, h => by
      have h1 := go p s h.1
      have h2 := go q s h.2
      rw [evaluate_def (.If c r ri p q) s, evaluate_def (.If c r ri p q) (g s)]
      dsimp only
      have e : ∀ v, get_var v (g s) = get_var v s := fun v => by unfold get_var; rw [hg.regs]
      have e2 : get_var_imm ri (g s) = get_var_imm ri s := by
        cases ri with
        | Reg n => exact e n
        | Imm w => rfl
      rw [e, e2, h1, h2]
      cases get_var r s with
      | none => rfl
      | some x =>
        cases get_var_imm ri s with
        | none => rfl
        | some y =>
          dsimp only
          cases wordSem.word_cmp c x y with
          | none => rfl
          | some b => dsimp only; split <;> rfl
  | .Get _ _, _, h | .Set _ _, _, h | .OpCurrHeap _ _ _, _, h | .Call _ _ _, _, h | .Loop _, _, h
  | .JumpLower _ _ _, _, h | .Alloc _, _, h | .StoreConsts _ _ _, _, h | .Raise _, _, h
  | .Return _, _, h | .Break _, _, h | .Continue _, _, h | .FFI _ _ _ _ _ _, _, h | .Tick, _, h
  | .Install _ _ _ _ _ _, _, h | .ShMemOp _ _ _, _, h | .DataBufferWrite _ _, _, h
  | .RawCall _, _, h | .StackAlloc _, _, h | .StackFree _, _, h | .StackStore _ _, _, h
  | .StackStoreAny _ _, _, h | .StackLoad _ _, _, h | .StackLoadAny _ _, _, h
  | .StackGetSize _, _, h | .StackSetSize _, _, h | .BitmapLoad _ _, _, h => h.elim

/- HOL4: inst i s = SOME t ⇒ inst i (s with clock := k) = SOME (t with clock := k) /\
   inst i s = NONE ⇒ inst i (s with clock := k) = NONE -/
theorem inst_clock_neutral {α C F : Type} (i : asm.inst) (s t : state α C F) (k : Nat) :
    (inst i s = some t → inst i ({s with clock := k}) = some {t with clock := k}) ∧
    (inst i s = none → inst i ({s with clock := k}) = none) := by
  have e := inst_with_const i s k
  rw [e]
  exact ⟨fun h => by rw [h]; rfl, fun h => by rw [h]; rfl⟩

/- HOL4: inst i s = SOME t ⇒ inst i (s with ffi := k) = SOME (t with ffi := k) /\
   inst i s = NONE ⇒ inst i (s with ffi := k) = NONE -/
theorem inst_clock_neutral_ffi {α C F G : Type} (i : asm.inst) (s t : state α C F) (k : ffi_state G) :
    (inst i s = some t → inst i ({s with ffi := k}) = some {t with ffi := k}) ∧
    (inst i s = none → inst i ({s with ffi := k}) = none) := by
  have e : inst i ({s with ffi := k}) = (inst i s).map (fun s => {s with ffi := k}) :=
    _root_.Aux.M13PartO.inst_upd (fun s : state α C F => ({s with ffi := k} : state α C G)) i s rfl (fun _ => rfl)
  rw [e]
  exact ⟨fun h => by rw [h]; rfl, fun h => by rw [h]; rfl⟩

/- HOL4: ∀prog s res t. evaluate (prog,s) = (res,t) /\ clock_neutral prog ⇒
    evaluate (prog,s with clock := c) = (res,t with clock := c) -/
theorem evaluate_clock_neutral {α C F : Type} (prog : stackLang.prog) (s t : state α C F)
    (res : Option (result α)) (c : Nat) :
    evaluate (prog,s) = (res,t) → clock_neutral prog →
    evaluate (prog,{s with clock := c}) = (res,{t with clock := c}) := by
  intro h hn
  have := _root_.Aux.M13PartO.neutral (g := fun s : state α C F => {s with clock := c})
    ⟨fun _ => rfl, fun _ => rfl, fun i s => inst_with_const i s c, fun _ _ _ => rfl, fun _ => rfl⟩ prog s hn
  rw [h] at this
  exact this

/- HOL4: ∀prog s res t. evaluate (prog,s) = (res,t) /\ clock_neutral prog ⇒
    evaluate (prog,s with ffi := c) = (res,t with ffi := c) -/
theorem evaluate_ffi_neutral {α C F G : Type} (prog : stackLang.prog) (s t : state α C F)
    (res : Option (result α)) (c : ffi_state G) :
    evaluate (prog,s) = (res,t) → clock_neutral prog →
    evaluate (prog,{s with ffi := c}) = (res,{t with ffi := c}) := by
  intro h hn
  have := _root_.Aux.M13PartO.neutral (g := fun s : state α C F => ({s with ffi := c} : state α C G))
    ⟨fun _ => rfl, fun _ => rfl,
      fun i s => _root_.Aux.M13PartO.inst_upd (fun s : state α C F => ({s with ffi := c} : state α C G))
        i s rfl (fun _ => rfl), fun _ _ _ => rfl, fun _ => rfl⟩ prog s hn
  rw [h] at this
  exact this

/- HOL4: inst i s = SOME t ⇒
    inst i (s with compile_oracle := k) = SOME (t with compile_oracle := k) /\
    inst i s = NONE ⇒ inst i (s with compile_oracle := k) = NONE -/
theorem inst_clock_neutral_compile_oracle {α C F : Type} (i : asm.inst) (s t : state α C F)
    (k : Nat → C × List (Nat × stackLang.prog × metadata) × List (word α)) :
    (inst i s = some t → inst i ({s with compile_oracle := k}) = some {t with compile_oracle := k}) ∧
    (inst i s = none → inst i ({s with compile_oracle := k}) = none) := by
  have e : inst i ({s with compile_oracle := k}) = (inst i s).map (fun s => {s with compile_oracle := k}) :=
    _root_.Aux.M13PartO.inst_upd (fun s : state α C F => {s with compile_oracle := k}) i s rfl (fun _ => rfl)
  rw [e]
  exact ⟨fun h => by rw [h]; rfl, fun h => by rw [h]; rfl⟩

/- HOL4: ∀prog s res t. evaluate (prog,s) = (res,t) /\ clock_neutral prog ⇒
    evaluate (prog,s with compile_oracle := c) = (res,t with compile_oracle := c) -/
theorem evaluate_compile_oracle_neutral {α C F : Type} (prog : stackLang.prog) (s t : state α C F)
    (res : Option (result α)) (c : Nat → C × List (Nat × stackLang.prog × metadata) × List (word α)) :
    evaluate (prog,s) = (res,t) → clock_neutral prog →
    evaluate (prog,{s with compile_oracle := c}) = (res,{t with compile_oracle := c}) := by
  intro h hn
  have := _root_.Aux.M13PartO.neutral (g := fun s : state α C F => {s with compile_oracle := c})
    ⟨fun _ => rfl, fun _ => rfl,
      fun i s => _root_.Aux.M13PartO.inst_upd (fun s : state α C F => {s with compile_oracle := c})
        i s rfl (fun _ => rfl), fun _ _ _ => rfl, fun _ => rfl⟩ prog s hn
  rw [h] at this
  exact this

/- HOL4: semantics start s1 = Terminate x l ==> isPREFIX s1.ffi.io_events l -/
theorem semantics_Terminate_IMP_PREFIX {α C F : Type} (start : Nat) (s1 : state α C F)
    (x : ffi.outcome) (l : List ffi.io_event) :
    semantics start s1 = .Terminate x l → isPREFIX s1.ffi.io_events l := by
  intro h
  unfold semantics at h
  dsimp only at h
  split at h
  · cases h
  · split at h
    · rename_i res hr
      subst h
      obtain ⟨k, t, r, outcome, he, _, e⟩ := _root_.Aux.M13PartO.option_some_spec hr
      cases e
      exact evaluate_io_events_mono _ ({s1 with clock := k}) _ _ he
    · cases h

/- HOL4: semantics start s1 = Diverge l ==> LPREFIX (fromList s1.ffi.io_events) l -/
theorem semantics_Diverge_IMP_LPREFIX {α C F : Type} (start : Nat) (s1 : state α C F) (l : HOL.llist ffi.io_event) :
    semantics start s1 = .Diverge l → HOL.LPREFIX (HOL.llist.fromList s1.ffi.io_events) l := by
  intro h
  unfold semantics at h
  dsimp only at h
  split at h
  · cases h
  · split at h
    · rename_i res hr
      subst h
      obtain ⟨k, t, r, outcome, he, _, e⟩ := _root_.Aux.M13PartO.option_some_spec hr
      cases e
    · cases h
      refine _root_.Aux.M13PartO.lub_from
        (fun k => (evaluate (stackLang.prog.Call none (.inl start) none,{s1 with clock := k})).2.ffi.io_events)
        ?_ s1.ffi.io_events 0 (_root_.Aux.M13PartO.ev_fr _ ({s1 with clock := 0})).io
      intro i j hij
      have := _root_.Aux.M13PartO.add_io (stackLang.prog.Call none (.inl start) none)
        ({s1 with clock := i}) (j - i)
      dsimp only at this
      rw [Nat.add_sub_cancel' hij] at this
      exact this

end stackProps
