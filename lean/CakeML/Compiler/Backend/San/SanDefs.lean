import CakeML.Prelude.M22Library
import CakeML.Basis.ListProgSaved
import CakeML.Compiler.Backend.Semantics.TargetSem
import CakeML.Compiler.Encoders.Riscv.RiscvTarget
import CakeML.L3MachineCode.Riscv.Model.Riscv
import CakeML.Semantics.Ffi.Ffi
import CakeML.Compiler.Encoders.Asm.AsmProps
import CakeML.Compiler.Encoders.Asm.Asm
import CakeML.Compiler.Backend.LabToTarget

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace San
open HOL
open asm (Addr Arith Binop Const Imm Inst Jump Load Mem Store addr arith asm binop inst memop reg_imm)
open asmProps (target)
open ffi (MappedRead MappedWrite Oracle_return SharedMem ffi_state ffiname io_event oracle_result shmem_op)
open lab_to_target (ffi_offset)
open riscv (MachineCSR TransferControl exception instruction mcpuid mstatus riscv_state)
open riscv_target (riscv_ast riscv_encode riscv_target)
open targetSem (evaluate machine_config machine_result)

/- HOL4: san_prog_asm =
  [(F,Inst (Const 5 0)); (T,Inst (Mem Load 6 (Addr 5 20000))); (F,Inst (Arith (Binop Add 7 6 (Imm 1))));
   (T,Inst (Mem Store 7 (Addr 5 20008))); (F,Jump (-32))] -/
def san_prog_asm : List (Prop × asm) :=
  [(False, Inst (Const 5 (int_of_num 0))), (True, Inst (Mem Load 6 (Addr 5 (int_of_num 20000)))),
    (False, Inst (Arith (Binop asm.Add 7 6 (Imm (int_of_num 1))))),
    (True, Inst (Mem Store 7 (Addr 5 (int_of_num 20008)))), (False, Jump (-int_of_num 32))]

/- HOL4: asm2ast = MAP (λ(b,asm). (b,riscv_ast asm)) -/
def asm2ast {α : Type} : List (α × asm) → List (α × List instruction) :=
  MAP fun (b, asm) => (b, riscv_ast asm)

/- HOL4: asts_encode = MAP (λ(b,ast). (b,FLAT (MAP riscv_encode ast))) -/
def asts_encode {α : Type} : List (α × List instruction) → List (α × List (word (Fin 8))) :=
  MAP fun (b, ast) => (b, FLAT (MAP riscv_encode ast))

/- HOL4: add_halt_and_install = $++ (GENLIST (K (F,GENLIST (K 0w) ffi_offset)) 2) -/
def add_halt_and_install {α : Type} : List (Prop × List (word α)) → List (Prop × List (word α)) :=
  APPEND (GENLIST (K (False, GENLIST (K (n2w 0)) ffi_offset)) 2)

/- HOL4: (∀n. san_flat [] n = ([],[],[])) ∧
  (∀xss xs n. san_flat ((F,xs)::xss) n = (let (pcs,pcs',prog) = san_flat xss (n + LENGTH xs) in (pcs,pcs',xs ++ prog))) ∧
  ∀xss xs n.
    san_flat ((T,xs)::xss) n =
    (let (pcs,pcs',prog) = san_flat xss (n + LENGTH xs) in (n::pcs,n + LENGTH xs::pcs',xs ++ prog)) -/
def san_flat {α : Type} : List (Prop × List α) → Nat → List Nat × List Nat × List α
  | [], n => ([], [], [])
  | (b, xs) :: xss, n =>
    if b then (let (pcs, (pcs', prog)) := san_flat xss (n + LENGTH xs);
    (n :: pcs, (n + LENGTH xs) :: pcs', APPEND xs prog)) else (let (pcs, (pcs', prog)) := san_flat xss (n + LENGTH xs);
    (pcs, pcs', APPEND xs prog))

/- HOL4: san_enc_result = (flip san_flat 0 ∘ add_halt_and_install ∘ asts_encode) (asm2ast san_prog_asm) -/
def san_enc_result : List Nat × List Nat × List (word (Fin 8)) :=
  (C san_flat 0 ∘ add_halt_and_install ∘ asts_encode) (asm2ast san_prog_asm)

/- HOL4: san_ffi_pcs = (MAP n2w ∘ FST) san_enc_result -/
def san_ffi_pcs {α : Type} : List (word α) := (MAP n2w ∘ Prod.fst) san_enc_result

/- HOL4: san_end_ffi_pcs = (MAP n2w ∘ FST ∘ SND) san_enc_result -/
def san_end_ffi_pcs {α : Type} : List (word α) := (MAP n2w ∘ Prod.fst ∘ Prod.snd) san_enc_result

/- HOL4: san_program = (SND ∘ SND) san_enc_result -/
def san_program : List (word (Fin 8)) := (Prod.snd ∘ Prod.snd) san_enc_result

/- HOL4: ∀info_func.
    san_ffi_interfer info_func =
    K
      (λ(n,bytes,state).
         if n = 0 then
           (let
              (nb,ad,reg,new_pc) = THE (ALOOKUP info_func n)
            in
              state with
              <|c_gpr :=
                  (λpid r. if pid = state.procID ∧ r = n2w reg then word_of_bytes F 0w bytes else state.c_gpr pid r);
                c_PC := state.c_PC⦇state.procID ↦ new_pc⦈|>)
         else if n = 1 then
           (let (_0,_1,_2,new_pc) = THE (ALOOKUP info_func n) in state with c_PC := state.c_PC⦇state.procID ↦ new_pc⦈)
         else state) -/
def san_ffi_interfer {α β γ : Type} [Nonempty β] [Nonempty γ] (info_func : List (Nat × β × γ × Nat × word (Fin 64))) : α → Nat × List (word (Fin 8)) × riscv_state → riscv_state :=
  K fun (n, (bytes, state)) =>
    if n = 0 then
      let (_, (_, (reg, new_pc))) := THE (ALOOKUP info_func n);
      { state with
        c_PC := UPDATE (riscv_state.procID state) new_pc (riscv_state.c_PC state),
        c_gpr := fun pid r =>
          if pid = riscv_state.procID state ∧ r = n2w reg then word_of_bytes False (n2w 0) bytes
          else riscv_state.c_gpr state pid r }
    else
      if n = 1 then
        let (_, (_, (_, new_pc))) := THE (ALOOKUP info_func n);
        { state with c_PC := UPDATE (riscv_state.procID state) new_pc (riscv_state.c_PC state) }
      else state

/- HOL4: san_mmio_info = [(0,0w,Addr 5 20000,6,san_end_ffi_pcs❲0❳); (1,0w,Addr 5 20008,7,san_end_ffi_pcs❲1❳)] -/
def san_mmio_info {α : Type} : List (Nat × word (Fin 8) × addr × Nat × word α) :=
  [(0, n2w 0, Addr 5 (int_of_num 20000), 6, EL 0 san_end_ffi_pcs),
    (1, n2w 0, Addr 5 (int_of_num 20008), 7, EL 1 san_end_ffi_pcs)]

/- HOL4: san_config =
  <|prog_addresses := {x | x < 1000w} DELETE 0w DELETE n2w ffi_offset;
    shared_addresses := {a | 20000w ≤ a ∧ a < 20016w}; ffi_entry_pcs := san_ffi_pcs;
    ffi_names := [SharedMem MappedRead; SharedMem MappedWrite]; ptr_reg := ARB; len_reg := ARB; ptr2_reg := ARB;
    len2_reg := ARB; ffi_interfer := san_ffi_interfer san_mmio_info; callee_saved_regs := []; next_interfer := K I;
    halt_pc := n2w ffi_offset; install_pc := 0w; install_interfer := ARB; target := riscv_target;
    mmio_info := san_mmio_info|> -/
def san_config : machine_config (Fin 64) riscv_state
  (word (Fin 5) ×
    word (Fin 2) ×
      Option TransferControl ×
        exception × (word (Fin 5) → word (Fin 64)) × (word (Fin 64) × word (Fin 8) → Prop) × word (Fin 64)) :=
  {
    prog_addresses := DELETE (DELETE (GSPEC fun x => (x, word_lt x (n2w 1000))) (n2w 0)) (n2w ffi_offset),
    shared_addresses := GSPEC fun a => (a, word_le (n2w 20000) a ∧ word_lt a (n2w 20016)), ffi_entry_pcs := san_ffi_pcs,
    ffi_names := [SharedMem MappedRead, SharedMem MappedWrite], ptr_reg := ARB, len_reg := ARB, ptr2_reg := ARB,
    len2_reg := ARB, ffi_interfer := san_ffi_interfer san_mmio_info, callee_saved_regs := [], next_interfer := K I,
    halt_pc := n2w ffi_offset, install_pc := n2w 0, install_interfer := ARB, target := riscv_target,
    mmio_info := san_mmio_info :
    machine_config (Fin 64) riscv_state
      (word (Fin 5) ×
        word (Fin 2) ×
          Option TransferControl ×
            exception × (word (Fin 5) → word (Fin 64)) × (word (Fin 64) × word (Fin 8) → Prop) × word (Fin 64)) }

/- HOL4: ∀s l1 l2.
    san_oracle s () l1 l2 = Oracle_return () (if s = SharedMem MappedRead then PAD_RIGHT 0w (LENGTH l2) [20w] else l2) -/
def san_oracle {α : Type} : ffiname → Unit → α → List (word (Fin 8)) → oracle_result Unit
  | s, (), l1, l2 =>
    Oracle_return () (if s = SharedMem MappedRead then PAD_RIGHT (n2w 0) (LENGTH l2) [n2w 20] else l2)

/- HOL4: san_init_ffi_state = <|oracle := san_oracle; ffi_state := (); io_events := []|> -/
def san_init_ffi_state : ffi_state Unit :=
  { oracle := san_oracle, ffi_state := (), io_events := [] : ffi_state Unit }

/- HOL4: san_init_pc = n2w (ffi_offset * 2) -/
def san_init_pc {α : Type} : word α := n2w (ffi_offset * 2)

/- HOL4: ∀l start w. word_EL l start w = if w2n (w − start) < LENGTH l then l❲w2n (w − start)❳ else 0w -/
def word_EL {α β : Type} (l : List (word α)) (start : word β) (w : word β) : word α :=
  if w2n (word_sub w start) < LENGTH l then EL (w2n (word_sub w start)) l else n2w 0

/- HOL4: san_procID = 0w -/
def san_procID {α : Type} : word α := n2w 0

/- HOL4: san_MCSR = ARB⦇san_procID ↦ <|mstatus := <|VM := 0w|>; mcpuid := <|ArchBase := 2w|> |>⦈ -/
def san_MCSR {α : Type} : word α → MachineCSR :=
  UPDATE san_procID
    { (ARB : MachineCSR) with
      mcpuid := { (ARB : mcpuid) with ArchBase := n2w 2 },
      mstatus := { (ARB : mstatus) with VM := n2w 0 } }
    ARB

/- HOL4: san_init_machine_state =
  <|c_PC := (K 0w)⦇san_procID ↦ san_init_pc⦈; procID := san_procID; MEM8 := word_EL san_program 0w; c_MCSR := san_MCSR;
    exception := NoException; c_NextFetch := ARB⦇san_procID ↦ NONE⦈|> -/
def san_init_machine_state : riscv_state :=
  { (ARB : riscv_state) with
    MEM8 := word_EL san_program (n2w 0), c_MCSR := san_MCSR,
    c_NextFetch := UPDATE san_procID none ARB, c_PC := UPDATE san_procID san_init_pc (K (n2w 0)),
    exception := exception.NoException, procID := san_procID }

/- HOL4: ∀n. san_result n = evaluate san_config san_init_ffi_state n san_init_machine_state -/
def san_result (n : Nat) : machine_result × riscv_state × ffi_state Unit :=
  evaluate san_config san_init_ffi_state n san_init_machine_state

end San
