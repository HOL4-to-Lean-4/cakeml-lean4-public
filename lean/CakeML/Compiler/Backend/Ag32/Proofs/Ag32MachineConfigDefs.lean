import CakeML.Prelude.M22Library
import CakeML.Compiler.Backend.Ag32.Ag32MemoryDefs
import CakeML.Compiler.Backend.Ag32.Proofs.Ag32ConfigProofDefs
import CakeML.Basis.Marshalling
import CakeML.Compiler.Encoders.Ag32.Ag32
import CakeML.Compiler.Encoders.Ag32.Ag32Target
import CakeML.Compiler.Encoders.Asm.Asm
import CakeML.Compiler.Encoders.Asm.AsmProps
import CakeML.Compiler.Encoders.Asm.AsmSem
import CakeML.Semantics.Ffi.Ffi
import CakeML.Compiler.Backend.LabToTarget
import CakeML.Misc.Misc
import CakeML.Basis.Pure.Mlstring
import CakeML.Compiler.Backend.Semantics.TargetSem

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace ag32_machine_config
open HOL
open Marshalling (w22n)
open ag32 (ag32_state)
open ag32_memory (FFI_codes code_start_offset ffi_code_start_offset ffi_exitpcs ffi_jumps_offset get_mem_word heap_size heap_start_offset output_buffer_size output_offset set_mem_word startup_code_size stdin_offset)
open ag32_target (ag32_target)
open asm (addr)
open asmProps (target)
open asmSem (asm_state)
open ffi (ExtCall ffiname)
open lab_to_target (ffi_offset)
open misc (asm_write_bytearray read_bytearray)
open mlstring (implode mlstring)
open targetSem (machine_config)

/- HOL4: ∀mem md.
    ag32_init_asm_state mem md =
    <|be := F; lr := 0; failed := F; align := 2; pc := 0w; mem := mem; mem_domain := md; regs := K 0w|> -/
def ag32_init_asm_state {α : Type} (mem : word α → word (Fin 8)) (md : word α → Prop) : asm_state α :=
  { (ARB : asm_state α) with
    regs := K (n2w 0), mem := mem, mem_domain := md, pc := n2w 0, lr := 0, align := 2,
    be := False, failed := False }

/- HOL4: ∀num_ffis LENGTH_code LENGTH_data.
    ag32_prog_addresses num_ffis LENGTH_code LENGTH_data =
    {w | n2w heap_start_offset ≤₊ w ∧ w <₊ n2w (heap_start_offset + heap_size)} ∪
    {w | n2w (code_start_offset num_ffis) ≤₊ w ∧ w <₊ n2w (code_start_offset num_ffis + LENGTH_code + 4 * LENGTH_data)} -/
def ag32_prog_addresses {α : Type} (num_ffis : Nat) (LENGTH_code : Nat) (LENGTH_data : Nat) : word α → Prop :=
  UNION (GSPEC fun w => (w, word_ls (n2w heap_start_offset) w ∧ word_lo w (n2w (heap_start_offset + heap_size))))
    (GSPEC fun w =>
      (w,
        word_ls (n2w (code_start_offset num_ffis)) w ∧
          word_lo w (n2w (code_start_offset num_ffis + LENGTH_code + 4 * LENGTH_data))))

/- HOL4: ag32_startup_addresses =
  {w | w <₊ n2w startup_code_size} ∪ {w | n2w heap_start_offset ≤₊ w ∧ w <₊ n2w (heap_start_offset + 4 * 5)} -/
def ag32_startup_addresses {α : Type} : word α → Prop :=
  UNION (GSPEC fun w => (w, word_lo w (n2w startup_code_size)))
    (GSPEC fun w => (w, word_ls (n2w heap_start_offset) w ∧ word_lo w (n2w (heap_start_offset + 4 * 5))))

/- HOL4: ∀num_ffis v0 ms.
    ag32_install_interfer num_ffis (v0,ms) =
    ms with <|PC := ms.R 0w; R := ms.R⦇0w ↦ n2w (ffi_jumps_offset + num_ffis * ffi_offset + 8); 1w ↦ ms.R 3w⦈|> -/
def ag32_install_interfer {α : Type} : Nat → α × ag32_state → ag32_state
  | num_ffis, (v0, ms) =>
    { ms with
      PC := ag32_state.R ms (n2w 0),
      R :=
        UPDATE (n2w 0) (n2w (ffi_jumps_offset + num_ffis * ffi_offset + 8))
          (UPDATE (n2w 1) (ag32_state.R ms (n2w 3)) (ag32_state.R ms)) }

/- HOL4: ∀name conf bytes new_bytes mem.
    ag32_ffi_mem_update name conf bytes new_bytes mem =
    if name = «write» then
      if HD new_bytes = 0w then
        case bytes of
          [] => mem
        | [n1] => mem
        | [n1; n0] => mem
        | [n1; n0; off1] => mem
        | n1::n0::off1::off0::tll =>
          if LENGTH conf ≠ 8 then mem
          else
            (let
               k = MIN (w22n [n1; n0]) output_buffer_size;
               written = TAKE k (DROP (w22n [off1; off0]) tll)
             in
               asm_write_bytearray (n2w output_offset) (conf ++ [0w; 0w; n1; n0] ++ written) mem)
      else mem⦇n2w output_offset ↦ 1w⦈
    else if name = «read» then
      case new_bytes of
        [] => mem
      | [zz] => mem
      | [zz; k1] => mem
      | 0w::k1::k0::v11 =>
        set_mem_word (n2w stdin_offset) (get_mem_word mem (n2w stdin_offset) + n2w (w22n [k1; k0])) mem
      | zz::k1::k0::v11 => mem
    else mem -/
def ag32_ffi_mem_update (name : mlstring) (conf : List (word (Fin 8))) (bytes : List (word (Fin 8))) (new_bytes : List (word (Fin 8))) (mem : word (Fin 32) → word (Fin 8)) : word (Fin 32) → word (Fin 8) :=
  if name = implode (lit "write") then
    if HD new_bytes = n2w 0 then
      match bytes with
      | [] => mem
      | n1 :: v3 =>
        match v3 with
        | [] => mem
        | n0 :: v7 =>
          match v7 with
          | [] => mem
          | off1 :: v11 =>
            match v11 with
            | [] => mem
            | off0 :: tll =>
              if ¬LENGTH conf = 8 then mem
              else
                let k := MIN (w22n [n1, n0]) output_buffer_size;
                let written := TAKE k (DROP (w22n [off1, off0]) tll);
                asm_write_bytearray (n2w output_offset) (APPEND (APPEND conf [n2w 0, n2w 0, n1, n0]) written) mem
    else UPDATE (n2w output_offset) (n2w 1) mem
  else
    if name = implode (lit "read") then
      match new_bytes with
      | [] => mem
      | zz :: v3 =>
        match v3 with
        | [] => mem
        | k1 :: v7 =>
          match v7 with
          | [] => mem
          | k0 :: _ =>
            if zz = n2w 0 then
              set_mem_word (n2w stdin_offset) (word_add (get_mem_word mem (n2w stdin_offset)) (n2w (w22n [k1, k0]))) mem
            else mem
    else mem

/- HOL4: ∀ffi_names md index new_bytes ms.
    ag32_ffi_interfer ffi_names md (index,new_bytes,ms) =
    (let
       name = ffi_names❲index❳;
       exitpc = THE (ALOOKUP ffi_exitpcs name)
     in
       if name = «» then
         ms with <|PC := ms.R 0w; R := ms.R⦇0w ↦ n2w exitpc; 5w ↦ 0w⦈; CarryFlag := F; OverflowFlag := F|>
       else
         (let
            new_mem = ms.MEM⦇n2w (ffi_code_start_offset − 1) ↦ n2w (THE (ALOOKUP FFI_codes name))⦈;
            new_mem = asm_write_bytearray (ms.R 3w) new_bytes new_mem;
            new_mem =
              ag32_ffi_mem_update name
                (THE (read_bytearray (ms.R 1w) (w2n (ms.R 2w)) (λa. if a ∈ md then SOME (ms.MEM a) else NONE)))
                (THE (read_bytearray (ms.R 3w) (w2n (ms.R 4w)) (λa. if a ∈ md then SOME (ms.MEM a) else NONE)))
                new_bytes new_mem
          in
            ms with
            <|PC := ms.R 0w;
              R := ms.R⦇0w ↦ n2w exitpc; 1w ↦ 0w; 2w ↦ 0w; 3w ↦ 0w; 4w ↦ 0w; 5w ↦ 0w; 6w ↦ 0w; 7w ↦ 0w; 8w ↦ 0w⦈;
              CarryFlag := F; OverflowFlag := F; io_events := ms.io_events ++ [new_mem]; MEM := new_mem|>)) -/
def ag32_ffi_interfer : List mlstring → (word (Fin 32) → Prop) → Nat × List (word (Fin 8)) × ag32_state → ag32_state
  | ffi_names, md, (index, new_bytes, ms) =>
    let name := EL index ffi_names;
    let exitpc := THE (ALOOKUP ffi_exitpcs name);
    if name = implode [] then
      { ms with
        CarryFlag := False, OverflowFlag := False, PC := ag32_state.R ms (n2w 0),
        R := UPDATE (n2w 0) (n2w exitpc) (UPDATE (n2w 5) (n2w 0) (ag32_state.R ms)) }
    else
      let new_mem := UPDATE (n2w (ffi_code_start_offset - 1)) (n2w (THE (ALOOKUP FFI_codes name))) (ag32_state.MEM ms);
      let new_mem := asm_write_bytearray (ag32_state.R ms (n2w 3)) new_bytes new_mem;
      let new_mem :=
        ag32_ffi_mem_update name
          (THE
            (read_bytearray (ag32_state.R ms (n2w 1)) (w2n (ag32_state.R ms (n2w 2))) fun a =>
              if IN a md then some (ag32_state.MEM ms a) else none))
          (THE
            (read_bytearray (ag32_state.R ms (n2w 3)) (w2n (ag32_state.R ms (n2w 4))) fun a =>
              if IN a md then some (ag32_state.MEM ms a) else none))
          new_bytes new_mem;
      { ms with
        CarryFlag := False, MEM := new_mem, OverflowFlag := False, PC := ag32_state.R ms (n2w 0),
        R :=
          UPDATE (n2w 0) (n2w exitpc)
            (UPDATE (n2w 1) (n2w 0)
              (UPDATE (n2w 2) (n2w 0)
                (UPDATE (n2w 3) (n2w 0)
                  (UPDATE (n2w 4) (n2w 0)
                    (UPDATE (n2w 5) (n2w 0)
                      (UPDATE (n2w 6) (n2w 0) (UPDATE (n2w 7) (n2w 0) (UPDATE (n2w 8) (n2w 0) (ag32_state.R ms))))))))),
        io_events := APPEND (ag32_state.io_events ms) [new_mem] }

/- HOL4: ∀ffi_names LENGTH_code LENGTH_data.
    ag32_machine_config ffi_names LENGTH_code LENGTH_data =
    (let
       num_ffis = LENGTH ffi_names;
       md = ag32_prog_addresses num_ffis LENGTH_code LENGTH_data
     in
       <|target := ag32_target; ptr_reg := 1; len_reg := 2; ptr2_reg := 3; len2_reg := 4;
         callee_saved_regs := [60; 61; 62]; ffi_names := MAP ExtCall ffi_names;
         ffi_entry_pcs := REVERSE (GENLIST (λi. n2w (ffi_jumps_offset + i * ffi_offset)) num_ffis);
         install_pc := n2w (ffi_jumps_offset + (num_ffis + 0) * ffi_offset);
         halt_pc := n2w (ffi_jumps_offset + (num_ffis + 1) * ffi_offset); prog_addresses := md; shared_addresses := ∅;
         mmio_info := []; next_interfer := K I; install_interfer := K (ag32_install_interfer num_ffis);
         ffi_interfer := K (ag32_ffi_interfer ffi_names md)|>) -/
def ag32_machine_config (ffi_names : List mlstring) (LENGTH_code : Nat) (LENGTH_data : Nat) : machine_config (Fin 32) ag32_state
  (word (Fin 32) × (word (Fin 6) → word (Fin 32)) × (word (Fin 32) × word (Fin 8) → Prop) × Prop × Prop) :=
  let num_ffis := LENGTH ffi_names;
  let md := ag32_prog_addresses num_ffis LENGTH_code LENGTH_data;
  {
    prog_addresses := md, shared_addresses := EMPTY,
    ffi_entry_pcs := REVERSE (GENLIST (fun i => n2w (ffi_jumps_offset + i * ffi_offset)) num_ffis),
    ffi_names := MAP ExtCall ffi_names, ptr_reg := 1, len_reg := 2, ptr2_reg := 3, len2_reg := 4,
    ffi_interfer := K (ag32_ffi_interfer ffi_names md), callee_saved_regs := [60, 61, 62], next_interfer := K I,
    halt_pc := n2w (ffi_jumps_offset + (num_ffis + 1) * ffi_offset),
    install_pc := n2w (ffi_jumps_offset + (num_ffis + 0) * ffi_offset),
    install_interfer := K (ag32_install_interfer num_ffis), target := ag32_target, mmio_info := [] :
    machine_config (Fin 32) ag32_state
      (word (Fin 32) × (word (Fin 6) → word (Fin 32)) × (word (Fin 32) × word (Fin 8) → Prop) × Prop × Prop) }

/- HOL4: ag32_ffi_mem_domain = {w | n2w startup_code_size ≤₊ w ∧ w <₊ n2w ffi_code_start_offset} -/
def ag32_ffi_mem_domain : word (Fin 32) → Prop :=
  GSPEC fun w => (w, word_ls (n2w startup_code_size) w ∧ word_lo w (n2w ffi_code_start_offset))

end ag32_machine_config
