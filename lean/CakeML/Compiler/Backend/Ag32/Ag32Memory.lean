import CakeML.Prelude.M22Library
import CakeML.Compiler.Backend.Ag32.Ag32MemoryDefs
import CakeML.Basis.Marshalling
import CakeML.Compiler.Encoders.Ag32.Ag32
import CakeML.Compiler.Encoders.Asm.Asm
import CakeML.Misc.Misc
import CakeML.Basis.Pure.Mlstring
import CakeML.Replay.EncoderProofs2
import CakeML.Replay.LoadProofs
import CakeML.Replay.ReplayedByKernel

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace ag32_memory
set_option autoImplicit false
open HOL
open Marshalling (n2w2 w22n w82n)
open ag32 (ag32_state dfn'Interrupt dfn'Jump dfn'JumpIfNotZero dfn'JumpIfZero dfn'LoadConstant dfn'LoadMEM dfn'LoadMEMByte dfn'Normal dfn'Shift dfn'StoreMEMByte funcT instruction reg_immT shiftT)
open asm (asm)
open misc (asm_write_bytearray bytes_in_memory)
open mlstring (implode mlstring)

/- HOL4: x ≠ k ∧ x + 1w ≠ k ∧ x + 2w ≠ k ∧ x + 3w ≠ k ⇒ set_mem_word x y m k = m k -/
theorem set_mem_word_neq (x : word (Fin 32)) (k : word (Fin 32)) (y : word (Fin 32)) (m : word (Fin 32) → word (Fin 8)) :
    ¬x = k ∧ ¬word_add x (n2w 1) = k ∧ ¬word_add x (n2w 2) = k ∧ ¬word_add x (n2w 3) = k → set_mem_word x y m k = m k := by replayed

/- HOL4: byte_aligned w ⇔ w && 3w = 0w -/
theorem good_dimindex_32 (w : word (Fin 32)) : byte_aligned w = (word_and w (n2w 3) = n2w 0) := by replayed

/- HOL4: byte_aligned a ∧ byte_aligned x ⇒ get_mem_word (set_mem_word a w m) x = if a = x then w else get_mem_word m x -/
theorem get_mem_word_set_mem_word (a : word (Fin 32)) (x : word (Fin 32)) (w : word (Fin 32)) (m : word (Fin 32) → word (Fin 8)) :
    byte_aligned a ∧ byte_aligned x → get_mem_word (set_mem_word a w m) x = if a = x then w else get_mem_word m x := by replayed

/- HOL4: pc <₊ a ∧ pc + 1w <₊ a ∧ pc + 2w <₊ a ∧ pc + 3w <₊ a ∧ w2n a + LENGTH ls < dimword (:32) ⇒
  get_mem_word (asm_write_bytearray a ls m) pc = get_mem_word m pc -/
theorem get_mem_word_asm_write_bytearray_UNCHANGED_LT (pc : word (Fin 32)) (a : word (Fin 32)) (ls : List (word (Fin 8))) (m : word (Fin 32) → word (Fin 8)) :
    word_lo pc a ∧
        word_lo (word_add pc (n2w 1)) a ∧
          word_lo (word_add pc (n2w 2)) a ∧ word_lo (word_add pc (n2w 3)) a ∧ w2n a + LENGTH ls < dimword (Fin 32) →
      get_mem_word (asm_write_bytearray a ls m) pc = get_mem_word m pc := by replayed

/- HOL4: pc ≠ k ∧ pc + 1w ≠ k ∧ pc + 2w ≠ k ∧ pc + 3w ≠ k ⇒ get_mem_word m⦇k ↦ v⦈ pc = get_mem_word m pc -/
theorem get_mem_word_UPDATE (pc : word (Fin 32)) (k : word (Fin 32)) (v : word (Fin 8)) (m : word (Fin 32) → word (Fin 8)) :
    ¬pc = k ∧ ¬word_add pc (n2w 1) = k ∧ ¬word_add pc (n2w 2) = k ∧ ¬word_add pc (n2w 3) = k →
      get_mem_word (UPDATE k v m) pc = get_mem_word m pc := by replayed

/- HOL4: (∀k. k < 4 ⇒ m1 (pc + n2w k) = m2 (pc + n2w k)) ⇒ get_mem_word m1 pc = get_mem_word m2 pc -/
theorem get_mem_word_change_mem (m1 : word (Fin 32) → word (Fin 8)) (pc : word (Fin 32)) (m2 : word (Fin 32) → word (Fin 8)) :
    (∀ (k : Nat), k < 4 → m1 (word_add pc (n2w k)) = m2 (word_add pc (n2w k))) → get_mem_word m1 pc = get_mem_word m2 pc := by replayed

/- HOL4: (dfn'Normal x s).PC = s.PC + 4w -/
theorem dfn'Normal_PC (x : funcT × word (Fin 6) × reg_immT × reg_immT) (s : ag32_state) :
    ag32_state.PC (dfn'Normal x s) = word_add (ag32_state.PC s) (n2w 4) := by replayed

/- HOL4: (dfn'Normal x s).MEM = s.MEM -/
theorem dfn'Normal_MEM (x : funcT × word (Fin 6) × reg_immT × reg_immT) (s : ag32_state) :
    ag32_state.MEM (dfn'Normal x s) = ag32_state.MEM s := by replayed

/- HOL4: (dfn'JumpIfZero (fSnd,Reg i,Imm w,Reg r) s).PC = (if s.R r = 0w then s.PC + s.R i else s.PC + 4w) ∧
  (dfn'JumpIfZero (fSnd,Imm v,Imm w,Reg r) s).PC = (if s.R r = 0w then s.PC + sw2sw v else s.PC + 4w) ∧
  (dfn'JumpIfZero (fSnd,Imm v,Imm w,Imm x) s).PC = if sw2sw x = 0w then s.PC + sw2sw v else s.PC + 4w -/
theorem dfn'JumpIfZero_PC (i : word (Fin 6)) (w : word (Fin 6)) (r : word (Fin 6)) (s : ag32_state) (v : word (Fin 6)) (x : word (Fin 6)) :
    (ag32_state.PC (dfn'JumpIfZero (funcT.fSnd, reg_immT.Reg i, reg_immT.Imm w, reg_immT.Reg r) s) =
        if ag32_state.R s r = n2w 0 then word_add (ag32_state.PC s) (ag32_state.R s i)
        else word_add (ag32_state.PC s) (n2w 4)) ∧
      (ag32_state.PC (dfn'JumpIfZero (funcT.fSnd, reg_immT.Imm v, reg_immT.Imm w, reg_immT.Reg r) s) =
          if ag32_state.R s r = n2w 0 then word_add (ag32_state.PC s) (sw2sw v) else word_add (ag32_state.PC s) (n2w 4)) ∧
        ag32_state.PC (dfn'JumpIfZero (funcT.fSnd, reg_immT.Imm v, reg_immT.Imm w, reg_immT.Imm x) s) =
          if (sw2sw x : word (Fin 32)) = n2w 0 then word_add (ag32_state.PC s) (sw2sw v)
          else word_add (ag32_state.PC s) (n2w 4) := by replayed

/- HOL4: (dfn'JumpIfNotZero (fSnd,Reg i,Imm w,Reg r) s).PC = (if s.R r ≠ 0w then s.PC + s.R i else s.PC + 4w) ∧
  (dfn'JumpIfNotZero (fSnd,Imm v,Imm w,Reg r) s).PC = (if s.R r ≠ 0w then s.PC + sw2sw v else s.PC + 4w) ∧
  (dfn'JumpIfNotZero (fSnd,Imm v,Imm w,Imm x) s).PC = if sw2sw x ≠ 0w then s.PC + sw2sw v else s.PC + 4w -/
theorem dfn'JumpIfNotZero_PC (i : word (Fin 6)) (w : word (Fin 6)) (r : word (Fin 6)) (s : ag32_state) (v : word (Fin 6)) (x : word (Fin 6)) :
    (ag32_state.PC (dfn'JumpIfNotZero (funcT.fSnd, reg_immT.Reg i, reg_immT.Imm w, reg_immT.Reg r) s) =
        if ¬ag32_state.R s r = n2w 0 then word_add (ag32_state.PC s) (ag32_state.R s i)
        else word_add (ag32_state.PC s) (n2w 4)) ∧
      (ag32_state.PC (dfn'JumpIfNotZero (funcT.fSnd, reg_immT.Imm v, reg_immT.Imm w, reg_immT.Reg r) s) =
          if ¬ag32_state.R s r = n2w 0 then word_add (ag32_state.PC s) (sw2sw v)
          else word_add (ag32_state.PC s) (n2w 4)) ∧
        ag32_state.PC (dfn'JumpIfNotZero (funcT.fSnd, reg_immT.Imm v, reg_immT.Imm w, reg_immT.Imm x) s) =
          if ¬(sw2sw x : word (Fin 32)) = n2w 0 then word_add (ag32_state.PC s) (sw2sw v)
          else word_add (ag32_state.PC s) (n2w 4) := by replayed

/- HOL4: (dfn'JumpIfNotZero x s).MEM = s.MEM -/
theorem dfn'JumpIfNotZero_MEM (x : funcT × reg_immT × reg_immT × reg_immT) (s : ag32_state) :
    ag32_state.MEM (dfn'JumpIfNotZero x s) = ag32_state.MEM s := by replayed

/- HOL4: (dfn'Interrupt s).PC = s.PC + 4w -/
theorem dfn'Interrupt_PC (s : ag32_state) :
    ag32_state.PC (dfn'Interrupt s) = word_add (ag32_state.PC s) (n2w 4) := by replayed

/- HOL4: (dfn'Interrupt s).MEM = s.MEM -/
theorem dfn'Interrupt_MEM (s : ag32_state) : ag32_state.MEM (dfn'Interrupt s) = ag32_state.MEM s := by replayed

/- HOL4: (dfn'Jump x s).MEM = s.MEM -/
theorem dfn'Jump_MEM (x : funcT × word (Fin 6) × reg_immT) (s : ag32_state) :
    ag32_state.MEM (dfn'Jump x s) = ag32_state.MEM s := by replayed

/- HOL4: (dfn'LoadMEM x s).PC = s.PC + 4w -/
theorem dfn'LoadMEM_PC (x : word (Fin 6) × reg_immT) (s : ag32_state) :
    ag32_state.PC (dfn'LoadMEM x s) = word_add (ag32_state.PC s) (n2w 4) := by replayed

/- HOL4: (dfn'LoadMEM x s).MEM = s.MEM -/
theorem dfn'LoadMEM_MEM (x : word (Fin 6) × reg_immT) (s : ag32_state) :
    ag32_state.MEM (dfn'LoadMEM x s) = ag32_state.MEM s := by replayed

/- HOL4: (dfn'StoreMEMByte x s).PC = s.PC + 4w -/
theorem dfn'StoreMEMByte_PC (x : reg_immT × reg_immT) (s : ag32_state) :
    ag32_state.PC (dfn'StoreMEMByte x s) = word_add (ag32_state.PC s) (n2w 4) := by replayed

/- HOL4: (dfn'LoadMEMByte x s).PC = s.PC + 4w -/
theorem dfn'LoadMEMByte_PC (x : word (Fin 6) × reg_immT) (s : ag32_state) :
    ag32_state.PC (dfn'LoadMEMByte x s) = word_add (ag32_state.PC s) (n2w 4) := by replayed

/- HOL4: (dfn'LoadMEMByte x s).MEM = s.MEM -/
theorem dfn'LoadMEMByte_MEM (x : word (Fin 6) × reg_immT) (s : ag32_state) :
    ag32_state.MEM (dfn'LoadMEMByte x s) = ag32_state.MEM s := by replayed

/- HOL4: (dfn'Shift x s).PC = s.PC + 4w -/
theorem dfn'Shift_PC (x : shiftT × word (Fin 6) × reg_immT × reg_immT) (s : ag32_state) :
    ag32_state.PC (dfn'Shift x s) = word_add (ag32_state.PC s) (n2w 4) := by replayed

/- HOL4: (dfn'Shift x s).MEM = s.MEM -/
theorem dfn'Shift_MEM (x : shiftT × word (Fin 6) × reg_immT × reg_immT) (s : ag32_state) :
    ag32_state.MEM (dfn'Shift x s) = ag32_state.MEM s := by replayed

/- HOL4: (dfn'LoadConstant x s).PC = s.PC + 4w -/
theorem dfn'LoadConstant_PC (x : word (Fin 6) × Prop × word (Fin 23)) (s : ag32_state) :
    ag32_state.PC (dfn'LoadConstant x s) = word_add (ag32_state.PC s) (n2w 4) := by replayed

/- HOL4: (dfn'LoadConstant x s).MEM = s.MEM -/
theorem dfn'LoadConstant_MEM (x : word (Fin 6) × Prop × word (Fin 23)) (s : ag32_state) :
    ag32_state.MEM (dfn'LoadConstant x s) = ag32_state.MEM s := by replayed

/- HOL4: (dfn'JumpIfZero x s).MEM = s.MEM -/
theorem dfn'JumpIfZero_MEM (x : funcT × reg_immT × reg_immT × reg_immT) (s : ag32_state) :
    ag32_state.MEM (dfn'JumpIfZero x s) = ag32_state.MEM s := by replayed

/- HOL4: ag32_ffi_return s =
  s with
  <|PC := s.R 0w;
    R :=
      s.R⦇
        0w ↦ s.PC + n2w (4 * LENGTH ag32_ffi_return_code); 1w ↦ 0w; 2w ↦ 0w; 3w ↦ 0w; 4w ↦ 0w; 5w ↦ 0w; 6w ↦ 0w;
        7w ↦ 0w; 8w ↦ 0w
      ⦈; io_events := SNOC s.MEM s.io_events; OverflowFlag := F; CarryFlag := F|> -/
theorem ag32_ffi_return_thm (s : ag32_state) :
    ag32_ffi_return s =
      { s with
        CarryFlag := False, OverflowFlag := False, PC := ag32_state.R s (n2w 0),
        R :=
          UPDATE (n2w 0) (word_add (ag32_state.PC s) (n2w (4 * LENGTH ag32_ffi_return_code)))
            (UPDATE (n2w 1) (n2w 0)
              (UPDATE (n2w 2) (n2w 0)
                (UPDATE (n2w 3) (n2w 0)
                  (UPDATE (n2w 4) (n2w 0)
                    (UPDATE (n2w 5) (n2w 0)
                      (UPDATE (n2w 6) (n2w 0) (UPDATE (n2w 7) (n2w 0) (UPDATE (n2w 8) (n2w 0) (ag32_state.R s))))))))),
        io_events := SNOC (ag32_state.MEM s) (ag32_state.io_events s) } := by replayed

/- HOL4: ∀s written.
    bytes_in_memory (s.R 3w) written s.MEM md ∧ w2n (s.R 1w) = LENGTH written ∧
    DISJOINT md {w | s.R 5w ≤₊ w ∧ w <₊ s.R 5w + n2w (LENGTH written)} ∧ w2n (s.R 5w) + LENGTH written < dimword (:32) ∧
    w2n (s.R 3w) + LENGTH written < dimword (:32) ⇒
    ∃r1 r3 r5 r8.
      ag32_ffi_copy s =
      s with
      <|PC := s.PC + s.R 2w; R := s.R⦇1w ↦ r1; 3w ↦ r3; 5w ↦ r5; 8w ↦ r8⦈;
        MEM := asm_write_bytearray (s.R 5w) written s.MEM|> -/
theorem ag32_ffi_copy_thm (md : word (Fin 32) → Prop) (s : ag32_state) (written : List (word (Fin 8))) :
    bytes_in_memory (ag32_state.R s (n2w 3)) written (ag32_state.MEM s) md ∧
        w2n (ag32_state.R s (n2w 1)) = LENGTH written ∧
          DISJOINT md
              (GSPEC fun w =>
                (w,
                  word_ls (ag32_state.R s (n2w 5)) w ∧
                    word_lo w (word_add (ag32_state.R s (n2w 5)) (n2w (LENGTH written))))) ∧
            w2n (ag32_state.R s (n2w 5)) + LENGTH written < dimword (Fin 32) ∧
              w2n (ag32_state.R s (n2w 3)) + LENGTH written < dimword (Fin 32) →
      ∃ r1 r3 r5 r8,
        ag32_ffi_copy s =
          { s with
            MEM := asm_write_bytearray (ag32_state.R s (n2w 5)) written (ag32_state.MEM s),
            PC := word_add (ag32_state.PC s) (ag32_state.R s (n2w 2)),
            R := UPDATE (n2w 1) r1 (UPDATE (n2w 3) r3 (UPDATE (n2w 5) r5 (UPDATE (n2w 8) r8 (ag32_state.R s)))) } := by replayed

/- HOL4: get_mem_word s.MEM (n2w startup_code_size) = n2w len ∧ len < 256 * 256 ⇒
  ∃r3 r5.
    ag32_ffi_get_arg_count_main s =
    s with
    <|PC := s.PC + n2w (4 * LENGTH ag32_ffi_get_arg_count_main_code);
      MEM :=
        asm_write_bytearray (s.R 3w) [n2w len; n2w (len DIV 256)]
          s.MEM⦇n2w (ffi_code_start_offset − 1) ↦ n2w (THE (ALOOKUP FFI_codes «get_arg_count»))⦈;
      R := s.R⦇3w ↦ r3; 5w ↦ r5⦈|> -/
theorem ag32_ffi_get_arg_count_main_thm (s : ag32_state) (len : Nat) :
    get_mem_word (ag32_state.MEM s) (n2w startup_code_size) = n2w len ∧ len < 256 * 256 →
      ∃ r3 r5,
        ag32_ffi_get_arg_count_main s =
          { s with
            MEM :=
              asm_write_bytearray (ag32_state.R s (n2w 3)) [n2w len, n2w (len / 256)]
                (UPDATE (n2w (ffi_code_start_offset - 1)) (n2w (THE (ALOOKUP FFI_codes (implode (lit "get_arg_count")))))
                  (ag32_state.MEM s)),
            PC := word_add (ag32_state.PC s) (n2w (4 * LENGTH ag32_ffi_get_arg_count_main_code)),
            R := UPDATE (n2w 3) r3 (UPDATE (n2w 5) r5 (ag32_state.R s)) } := by replayed

/- HOL4: bytes_in_memory (s.R 3w) [l0; l1] s.MEM md ∧ n2w (ffi_code_start_offset − 1) ∉ md ⇒
  ∃ov cf.
    ag32_ffi_get_arg_length_setup s =
    s with
    <|MEM := s.MEM⦇n2w (ffi_code_start_offset − 1) ↦ n2w (THE (ALOOKUP FFI_codes «get_arg_length»))⦈;
      PC := s.PC + n2w (4 * LENGTH ag32_ffi_get_arg_length_setup_code);
      R := s.R⦇5w ↦ n2w (startup_code_size + 4); 6w ↦ n2w (256 * w2n l1 + w2n l0 + 1); 7w ↦ n2w (4 * 8)⦈;
      CarryFlag := cf; OverflowFlag := ov|> -/
theorem ag32_ffi_get_arg_length_setup_thm (s : ag32_state) (l0 : word (Fin 8)) (l1 : word (Fin 8)) (md : word (Fin 32) → Prop) :
    bytes_in_memory (ag32_state.R s (n2w 3)) [l0, l1] (ag32_state.MEM s) md ∧ ¬IN (n2w (ffi_code_start_offset - 1)) md →
      ∃ ov cf,
        ag32_ffi_get_arg_length_setup s =
          { s with
            CarryFlag := cf,
            MEM :=
              UPDATE (n2w (ffi_code_start_offset - 1)) (n2w (THE (ALOOKUP FFI_codes (implode (lit "get_arg_length")))))
                (ag32_state.MEM s),
            OverflowFlag := ov, PC := word_add (ag32_state.PC s) (n2w (4 * LENGTH ag32_ffi_get_arg_length_setup_code)),
            R :=
              UPDATE (n2w 5) (n2w (startup_code_size + 4))
                (UPDATE (n2w 6) (n2w (256 * w2n l1 + w2n l0 + 1)) (UPDATE (n2w 7) (n2w (4 * 8)) (ag32_state.R s))) } := by replayed

/- HOL4: ag32_ffi_get_arg_length_loop1 s =
  case OLEAST n. s.MEM (s.R 5w + n2w n) = 0w of
    NONE => s
  | SOME n =>
    s with <|PC := s.PC + n2w (4 * 4); R := s.R⦇8w ↦ 0w; 4w ↦ s.R 4w + n2w (n + 1); 5w ↦ s.R 5w + n2w (n + 1)⦈|> -/
theorem ag32_ffi_get_arg_length_loop1_thm (s : ag32_state) :
    ag32_ffi_get_arg_length_loop1 s =
      match OLEAST fun n => ag32_state.MEM s (word_add (ag32_state.R s (n2w 5)) (n2w n)) = n2w 0 with
      | none => s
      | some n =>
        { s with
          PC := word_add (ag32_state.PC s) (n2w (4 * 4)),
          R :=
            UPDATE (n2w 8) (n2w 0)
              (UPDATE (n2w 4) (word_add (ag32_state.R s (n2w 4)) (n2w (n + 1)))
                (UPDATE (n2w 5) (word_add (ag32_state.R s (n2w 5)) (n2w (n + 1))) (ag32_state.R s))) } := by replayed_by_kernel

/- HOL4: ∀m a acc.
    get_next_mem_arg m a acc =
    case OLEAST n. m (a + n2w n) = 0w of
      NONE => (a,REVERSE acc)
    | SOME n => (a + n2w n,REVERSE acc ++ GENLIST (λn. m (a + n2w n)) n) -/
theorem get_next_mem_arg_LEAST (m : word (Fin 32) → word (Fin 8)) (a : word (Fin 32)) (acc : List (word (Fin 8))) :
    get_next_mem_arg m a acc =
      match OLEAST fun n => m (word_add a (n2w n)) = n2w 0 with
      | none => (a, REVERSE acc)
      | some n => (word_add a (n2w n), APPEND (REVERSE acc) (GENLIST (fun n => m (word_add a (n2w n))) n)) := by replayed_by_kernel

/- HOL4: s.R 6w = n2w (index + 1) ∧ index ≤ cline_size ∧ s.R 7w = n2w (4 * 8) ∧ (∃n. s.MEM (s.R 5w + n2w n) = 0w) ⇒
  ∃r8 r6 r5.
    ag32_ffi_get_arg_length_loop s =
    s with
    <|PC := s.PC + n2w (4 * LENGTH ag32_ffi_get_arg_length_loop_code);
      R := s.R⦇8w ↦ r8; 4w ↦ n2w (LENGTH (SND (get_mem_arg s.MEM (s.R 5w) index)) + 1); 6w ↦ r6; 5w ↦ r5⦈|> -/
theorem ag32_ffi_get_arg_length_loop_thm (s : ag32_state) (index : Nat) :
    (ag32_state.R s (n2w 6) = n2w (index + 1) ∧
        index ≤ cline_size ∧
          ag32_state.R s (n2w 7) = n2w (4 * 8) ∧
            ∃ n, ag32_state.MEM s (word_add (ag32_state.R s (n2w 5)) (n2w n)) = n2w 0) →
      ∃ r8 r6 r5,
        ag32_ffi_get_arg_length_loop s =
          { s with
            PC := word_add (ag32_state.PC s) (n2w (4 * LENGTH ag32_ffi_get_arg_length_loop_code)),
            R :=
              UPDATE (n2w 8) r8
                (UPDATE (n2w 4)
                  (n2w (LENGTH (Prod.snd (get_mem_arg (ag32_state.MEM s) (ag32_state.R s (n2w 5)) index)) + 1))
                  (UPDATE (n2w 6) r6 (UPDATE (n2w 5) r5 (ag32_state.R s)))) } := by replayed

/- HOL4: s.R 4w = n2w (n + 1) ∧ n < dimword (:32) ⇒
  ∃r4 r3.
    ag32_ffi_get_arg_length_store s =
    s with
    <|PC := s.PC + n2w (4 * LENGTH ag32_ffi_get_arg_length_store_code); R := s.R⦇4w ↦ r4; 3w ↦ r3⦈;
      MEM := s.MEM⦇s.R 3w ↦ n2w n; s.R 3w + 1w ↦ n2w (n DIV 256)⦈|> -/
theorem ag32_ffi_get_arg_length_store_thm (s : ag32_state) (n : Nat) :
    ag32_state.R s (n2w 4) = n2w (n + 1) ∧ n < dimword (Fin 32) →
      ∃ r4 r3,
        ag32_ffi_get_arg_length_store s =
          { s with
            MEM :=
              UPDATE (ag32_state.R s (n2w 3)) (n2w n)
                (UPDATE (word_add (ag32_state.R s (n2w 3)) (n2w 1)) (n2w (n / 256)) (ag32_state.MEM s)),
            PC := word_add (ag32_state.PC s) (n2w (4 * LENGTH ag32_ffi_get_arg_length_store_code)),
            R := UPDATE (n2w 4) r4 (UPDATE (n2w 3) r3 (ag32_state.R s)) } := by replayed

/- HOL4: bytes_in_memory (s.R 3w) [l0; l1] s.MEM md ∧ n2w (ffi_code_start_offset − 1) ∉ md ⇒
  ∃r7 ov cf.
    ag32_ffi_get_arg_setup s =
    s with
    <|MEM := s.MEM⦇n2w (ffi_code_start_offset − 1) ↦ n2w (THE (ALOOKUP FFI_codes «get_arg»))⦈;
      PC := s.PC + n2w (4 * LENGTH ag32_ffi_get_arg_setup_code);
      R := s.R⦇5w ↦ n2w (startup_code_size + 4); 6w ↦ n2w (256 * w2n l1 + w2n l0); 7w ↦ r7⦈; CarryFlag := cf;
      OverflowFlag := ov|> -/
theorem ag32_ffi_get_arg_setup_thm (s : ag32_state) (l0 : word (Fin 8)) (l1 : word (Fin 8)) (md : word (Fin 32) → Prop) :
    bytes_in_memory (ag32_state.R s (n2w 3)) [l0, l1] (ag32_state.MEM s) md ∧ ¬IN (n2w (ffi_code_start_offset - 1)) md →
      ∃ r7 ov cf,
        ag32_ffi_get_arg_setup s =
          { s with
            CarryFlag := cf,
            MEM :=
              UPDATE (n2w (ffi_code_start_offset - 1)) (n2w (THE (ALOOKUP FFI_codes (implode (lit "get_arg")))))
                (ag32_state.MEM s),
            OverflowFlag := ov, PC := word_add (ag32_state.PC s) (n2w (4 * LENGTH ag32_ffi_get_arg_setup_code)),
            R :=
              UPDATE (n2w 5) (n2w (startup_code_size + 4))
                (UPDATE (n2w 6) (n2w (256 * w2n l1 + w2n l0)) (UPDATE (n2w 7) r7 (ag32_state.R s))) } := by replayed

/- HOL4: ag32_ffi_get_arg_find1 s =
  case OLEAST n. s.MEM (s.R 5w + n2w n) = 0w of
    NONE => s
  | SOME n => s with <|PC := s.PC + n2w (4 * 3); R := s.R⦇8w ↦ 0w; 5w ↦ s.R 5w + n2w (n + 1)⦈|> -/
theorem ag32_ffi_get_arg_find1_thm (s : ag32_state) :
    ag32_ffi_get_arg_find1 s =
      match OLEAST fun n => ag32_state.MEM s (word_add (ag32_state.R s (n2w 5)) (n2w n)) = n2w 0 with
      | none => s
      | some n =>
        { s with
          PC := word_add (ag32_state.PC s) (n2w (4 * 3)),
          R :=
            UPDATE (n2w 8) (n2w 0) (UPDATE (n2w 5) (word_add (ag32_state.R s (n2w 5)) (n2w (n + 1))) (ag32_state.R s)) } := by replayed_by_kernel

/- HOL4: s.R 6w = n2w index ∧ index ≤ cline_size ∧ (∃n. s.MEM (s.R 5w + n2w n) = 0w) ⇒
  ∃r8 r6.
    ag32_ffi_get_arg_find s =
    s with
    <|PC := s.PC + n2w (4 * LENGTH ag32_ffi_get_arg_find_code);
      R := s.R⦇8w ↦ r8; 5w ↦ (if 0 < index then FST (get_mem_arg s.MEM (s.R 5w) (index − 1)) + 1w else s.R 5w); 6w ↦ r6⦈|> -/
theorem ag32_ffi_get_arg_find_thm (s : ag32_state) (index : Nat) :
    (ag32_state.R s (n2w 6) = n2w index ∧
        index ≤ cline_size ∧ ∃ n, ag32_state.MEM s (word_add (ag32_state.R s (n2w 5)) (n2w n)) = n2w 0) →
      ∃ r8 r6,
        ag32_ffi_get_arg_find s =
          { s with
            PC := word_add (ag32_state.PC s) (n2w (4 * LENGTH ag32_ffi_get_arg_find_code)),
            R :=
              UPDATE (n2w 8) r8
                (UPDATE (n2w 5)
                  (if 0 < index then
                    word_add (Prod.fst (get_mem_arg (ag32_state.MEM s) (ag32_state.R s (n2w 5)) (index - 1))) (n2w 1)
                  else ag32_state.R s (n2w 5))
                  (UPDATE (n2w 6) r6 (ag32_state.R s))) } := by replayed

/- HOL4: (OLEAST n. s.MEM (s.R 5w + n2w n) = 0w) = SOME n ∧ (∀i. i ≤ n ⇒ s.R 5w + n2w i ≠ s.R 3w) ∧
  Abbrev (w2n (s.R 3w) + n < dimword (:32)) ⇒
  ∃r8 r5 r3.
    ag32_ffi_get_arg_store s =
    s with
    <|PC := s.PC + n2w (4 * LENGTH ag32_ffi_get_arg_store_code); R := s.R⦇8w ↦ r8; 5w ↦ r5; 3w ↦ r3⦈;
      MEM := asm_write_bytearray (s.R 3w) (GENLIST (λn. s.MEM (s.R 5w + n2w n)) n) s.MEM|> -/
theorem ag32_ffi_get_arg_store_thm (s : ag32_state) (n : Nat) :
    (OLEAST fun n => ag32_state.MEM s (word_add (ag32_state.R s (n2w 5)) (n2w n)) = n2w 0) = some n ∧
        (∀ (i : Nat), i ≤ n → ¬word_add (ag32_state.R s (n2w 5)) (n2w i) = ag32_state.R s (n2w 3)) ∧
          Abbrev (w2n (ag32_state.R s (n2w 3)) + n < dimword (Fin 32)) →
      ∃ r8 r5 r3,
        ag32_ffi_get_arg_store s =
          { s with
            MEM :=
              asm_write_bytearray (ag32_state.R s (n2w 3))
                (GENLIST (fun n => ag32_state.MEM s (word_add (ag32_state.R s (n2w 5)) (n2w n))) n) (ag32_state.MEM s),
            PC := word_add (ag32_state.PC s) (n2w (4 * LENGTH ag32_ffi_get_arg_store_code)),
            R := UPDATE (n2w 8) r8 (UPDATE (n2w 5) r5 (UPDATE (n2w 3) r3 (ag32_state.R s))) } := by replayed

/- HOL4: ag32_ffi_read_set_id s =
  s with
  <|PC := s.PC + 8w; R := s.R⦇5w ↦ n2w (ffi_code_start_offset − 1)⦈;
    MEM := s.MEM⦇n2w (ffi_code_start_offset − 1) ↦ n2w (THE (ALOOKUP FFI_codes «read»))⦈|> -/
theorem ag32_ffi_read_set_id_thm (s : ag32_state) :
    ag32_ffi_read_set_id s =
      { s with
        MEM :=
          UPDATE (n2w (ffi_code_start_offset - 1)) (n2w (THE (ALOOKUP FFI_codes (implode (lit "read")))))
            (ag32_state.MEM s),
        PC := word_add (ag32_state.PC s) (n2w 8), R := UPDATE (n2w 5) (n2w (ffi_code_start_offset - 1)) (ag32_state.R s) } := by replayed

/- HOL4: bytes_in_memory (s.R 1w) conf s.MEM md ∧ w2n (s.R 2w) = LENGTH conf ⇒
  ∃ov cf r1 r2 r7.
    ag32_ffi_read_check_conf s =
    s with
    <|R :=
        s.R⦇
          6w ↦ v2w [LENGTH conf = 8 ∧ w82n conf = 0];
          2w ↦ (if LENGTH conf = 8 ∧ w82n conf = 0 then n2w (w82n conf) else r2); 4w ↦ s.R 4w − 4w; 1w ↦ r1; 7w ↦ r7
        ⦈; PC := s.PC + n2w (4 * LENGTH ag32_ffi_read_check_conf_code); OverflowFlag := ov; CarryFlag := cf|> -/
theorem ag32_ffi_read_check_conf_thm (s : ag32_state) (conf : List (word (Fin 8))) (md : word (Fin 32) → Prop) :
    bytes_in_memory (ag32_state.R s (n2w 1)) conf (ag32_state.MEM s) md ∧ w2n (ag32_state.R s (n2w 2)) = LENGTH conf →
      ∃ ov cf r1 r2 r7,
        ag32_ffi_read_check_conf s =
          { s with
            CarryFlag := cf, OverflowFlag := ov,
            PC := word_add (ag32_state.PC s) (n2w (4 * LENGTH ag32_ffi_read_check_conf_code)),
            R :=
              UPDATE (n2w 6) (v2w [LENGTH conf = 8 ∧ w82n conf = 0])
                (UPDATE (n2w 2) (if LENGTH conf = 8 ∧ w82n conf = 0 then n2w (w82n conf) else r2)
                  (UPDATE (n2w 4) (word_sub (ag32_state.R s (n2w 4)) (n2w 4))
                    (UPDATE (n2w 1) r1 (UPDATE (n2w 7) r7 (ag32_state.R s))))) } := by replayed

/- HOL4: bytes_in_memory (s.R 3w) [n1; n0] s.MEM md ∧ get_mem_word s.MEM (n2w stdin_offset) = n2w off ∧
  get_mem_word s.MEM (n2w (stdin_offset + 4)) = n2w len ∧ off ≤ len ∧ len ≤ stdin_size ⇒
  ∃ov cf r8.
    ag32_ffi_read_load_lengths s =
    s with
    <|R := s.R⦇8w ↦ r8; 5w ↦ n2w off; 7w ↦ n2w (len − off); 1w ↦ n2w (w22n [n1; n0])⦈;
      PC := s.PC + n2w (4 * LENGTH ag32_ffi_read_load_lengths_code); OverflowFlag := ov; CarryFlag := cf|> -/
theorem ag32_ffi_read_load_lengths_thm (s : ag32_state) (n1 : word (Fin 8)) (n0 : word (Fin 8)) (md : word (Fin 32) → Prop) (off : Nat) (len : Nat) :
    bytes_in_memory (ag32_state.R s (n2w 3)) [n1, n0] (ag32_state.MEM s) md ∧
        get_mem_word (ag32_state.MEM s) (n2w stdin_offset) = n2w off ∧
          get_mem_word (ag32_state.MEM s) (n2w (stdin_offset + 4)) = n2w len ∧ off ≤ len ∧ len ≤ stdin_size →
      ∃ ov cf r8,
        ag32_ffi_read_load_lengths s =
          { s with
            CarryFlag := cf, OverflowFlag := ov,
            PC := word_add (ag32_state.PC s) (n2w (4 * LENGTH ag32_ffi_read_load_lengths_code)),
            R :=
              UPDATE (n2w 8) r8
                (UPDATE (n2w 5) (n2w off)
                  (UPDATE (n2w 7) (n2w (len - off)) (UPDATE (n2w 1) (n2w (w22n [n1, n0])) (ag32_state.R s)))) } := by replayed

/- HOL4: s.R 1w = n2w n ∧ s.R 4w = n2w ltll ∧ s.R 6w = v2w [cnd] ∧ ltll < dimword (:32) ∧ n < dimword (:32) ⇒
  ∃r4 r6 r8 cf ov.
    ag32_ffi_read_check_length s =
    s with
    <|PC :=
        if cnd ∧ n ≤ ltll then s.PC + n2w (4 * LENGTH ag32_ffi_read_check_length_code)
        else s.PC + n2w (4 * (LENGTH ag32_ffi_read_check_length_code + 25)); R := s.R⦇8w ↦ r8; 6w ↦ r6; 4w ↦ r4⦈;
      CarryFlag := cf; OverflowFlag := ov|> -/
theorem ag32_ffi_read_check_length_thm (s : ag32_state) (n : Nat) (ltll : Nat) (cnd : Prop) :
    ag32_state.R s (n2w 1) = n2w n ∧
        ag32_state.R s (n2w 4) = n2w ltll ∧
          ag32_state.R s (n2w 6) = v2w [cnd] ∧ ltll < dimword (Fin 32) ∧ n < dimword (Fin 32) →
      ∃ r4 r6 r8 cf ov,
        ag32_ffi_read_check_length s =
          { s with
            CarryFlag := cf, OverflowFlag := ov,
            PC :=
              if cnd ∧ n ≤ ltll then word_add (ag32_state.PC s) (n2w (4 * LENGTH ag32_ffi_read_check_length_code))
              else word_add (ag32_state.PC s) (n2w (4 * (LENGTH ag32_ffi_read_check_length_code + 25))),
            R := UPDATE (n2w 8) r8 (UPDATE (n2w 6) r6 (UPDATE (n2w 4) r4 (ag32_state.R s))) } := by replayed

/- HOL4: bytes_in_memory (s.R 3w) (n1::n0::pad1::pad2::tll) s.MEM md ∧ s.R 1w = n2w n ∧ s.R 5w = n2w off ∧ s.R 7w = n2w lcmo ∧
  k = MIN n (MIN lcmo (output_buffer_size + 1)) ∧ n < dimword (:31) ∧ lcmo < dimword (:31) ⇒
  ∃r8 r4 cf ov.
    ag32_ffi_read_num_written s =
    s with
    <|PC := s.PC + n2w (4 * LENGTH ag32_ffi_read_num_written_code);
      MEM := set_mem_word (n2w stdin_offset) (n2w (off + k)) (asm_write_bytearray (s.R 3w) (0w::n2w2 k) s.MEM);
      R := s.R⦇8w ↦ r8; 4w ↦ r4; 3w ↦ n2w (stdin_offset + 8 + off); 5w ↦ s.R 3w + 4w; 2w ↦ 4w * 8w; 1w ↦ n2w k⦈;
      CarryFlag := cf; OverflowFlag := ov|> -/
theorem ag32_ffi_read_num_written_thm (s : ag32_state) (n1 : word (Fin 8)) (n0 : word (Fin 8)) (pad1 : word (Fin 8)) (pad2 : word (Fin 8)) (tll : List (word (Fin 8))) (md : word (Fin 32) → Prop) (n : Nat) (off : Nat) (lcmo : Nat) (k : Nat) :
    bytes_in_memory (ag32_state.R s (n2w 3)) (n1 :: n0 :: pad1 :: pad2 :: tll) (ag32_state.MEM s) md ∧
        ag32_state.R s (n2w 1) = n2w n ∧
          ag32_state.R s (n2w 5) = n2w off ∧
            ag32_state.R s (n2w 7) = n2w lcmo ∧
              k = MIN n (MIN lcmo (output_buffer_size + 1)) ∧ n < dimword (Fin 31) ∧ lcmo < dimword (Fin 31) →
      ∃ r8 r4 cf ov,
        ag32_ffi_read_num_written s =
          { s with
            CarryFlag := cf,
            MEM :=
              set_mem_word (n2w stdin_offset) (n2w (off + k))
                (asm_write_bytearray (ag32_state.R s (n2w 3)) (n2w 0 :: n2w2 k) (ag32_state.MEM s)),
            OverflowFlag := ov, PC := word_add (ag32_state.PC s) (n2w (4 * LENGTH ag32_ffi_read_num_written_code)),
            R :=
              UPDATE (n2w 8) r8
                (UPDATE (n2w 4) r4
                  (UPDATE (n2w 3) (n2w (stdin_offset + 8 + off))
                    (UPDATE (n2w 5) (word_add (ag32_state.R s (n2w 3)) (n2w 4))
                      (UPDATE (n2w 2) (word_mul (n2w 4) (n2w 8)) (UPDATE (n2w 1) (n2w k) (ag32_state.R s)))))) } := by replayed

/- HOL4: s.PC = n2w (ffi_code_start_offset + ag32_ffi_write_entrypoint) ⇒
  ∃cf ov r6.
    ag32_ffi_write_set_id s =
    s with
    <|PC := s.PC + n2w (4 * LENGTH ag32_ffi_write_set_id_code); R := s.R⦇6w ↦ r6; 5w ↦ n2w (ffi_code_start_offset − 1)⦈;
      CarryFlag := cf; OverflowFlag := ov;
      MEM := s.MEM⦇n2w (ffi_code_start_offset − 1) ↦ n2w (THE (ALOOKUP FFI_codes «write»))⦈|> -/
theorem ag32_ffi_write_set_id_thm (s : ag32_state) :
    ag32_state.PC s = n2w (ffi_code_start_offset + ag32_ffi_write_entrypoint) →
      ∃ cf ov r6,
        ag32_ffi_write_set_id s =
          { s with
            CarryFlag := cf,
            MEM :=
              UPDATE (n2w (ffi_code_start_offset - 1)) (n2w (THE (ALOOKUP FFI_codes (implode (lit "write")))))
                (ag32_state.MEM s),
            OverflowFlag := ov, PC := word_add (ag32_state.PC s) (n2w (4 * LENGTH ag32_ffi_write_set_id_code)),
            R := UPDATE (n2w 6) r6 (UPDATE (n2w 5) (n2w (ffi_code_start_offset - 1)) (ag32_state.R s)) } := by replayed

/- HOL4: bytes_in_memory (s.R 1w) conf s.MEM md ∧ w2n (s.R 2w) = LENGTH conf ⇒
  ∃ov cf r1 r2 r7.
    ag32_ffi_write_check_conf s =
    s with
    <|R :=
        s.R⦇
          6w ↦ v2w [LENGTH conf = 8 ∧ w82n conf < 3 ∧ 0 < w82n conf];
          2w ↦ (if LENGTH conf = 8 ∧ w82n conf < 3 ∧ 0 < w82n conf then n2w (w82n conf) else r2); 4w ↦ s.R 4w − 4w;
          1w ↦ r1; 7w ↦ r7
        ⦈; PC := s.PC + n2w (4 * LENGTH ag32_ffi_write_check_conf_code); OverflowFlag := ov; CarryFlag := cf|> -/
theorem ag32_ffi_write_check_conf_thm (s : ag32_state) (conf : List (word (Fin 8))) (md : word (Fin 32) → Prop) :
    bytes_in_memory (ag32_state.R s (n2w 1)) conf (ag32_state.MEM s) md ∧ w2n (ag32_state.R s (n2w 2)) = LENGTH conf →
      ∃ ov cf r1 r2 r7,
        ag32_ffi_write_check_conf s =
          { s with
            CarryFlag := cf, OverflowFlag := ov,
            PC := word_add (ag32_state.PC s) (n2w (4 * LENGTH ag32_ffi_write_check_conf_code)),
            R :=
              UPDATE (n2w 6) (v2w [LENGTH conf = 8 ∧ w82n conf < 3 ∧ 0 < w82n conf])
                (UPDATE (n2w 2) (if LENGTH conf = 8 ∧ w82n conf < 3 ∧ 0 < w82n conf then n2w (w82n conf) else r2)
                  (UPDATE (n2w 4) (word_sub (ag32_state.R s (n2w 4)) (n2w 4))
                    (UPDATE (n2w 1) r1 (UPDATE (n2w 7) r7 (ag32_state.R s))))) } := by replayed

/- HOL4: (ag32_ffi_write_check_conf s).MEM = s.MEM -/
theorem ag32_ffi_write_check_conf_MEM (s : ag32_state) :
    ag32_state.MEM (ag32_ffi_write_check_conf s) = ag32_state.MEM s := by replayed

/- HOL4: (ag32_ffi_write_check_conf s).PC = s.PC + 140w -/
theorem ag32_ffi_write_check_conf_PC (s : ag32_state) :
    ag32_state.PC (ag32_ffi_write_check_conf s) = word_add (ag32_state.PC s) (n2w 140) := by replayed

/- HOL4: (ag32_ffi_write_check_conf s).R 3w = s.R 3w ∧ (ag32_ffi_write_check_conf s).R 5w = s.R 5w -/
theorem ag32_ffi_write_check_conf_R (s : ag32_state) :
    ag32_state.R (ag32_ffi_write_check_conf s) (n2w 3) = ag32_state.R s (n2w 3) ∧
      ag32_state.R (ag32_ffi_write_check_conf s) (n2w 5) = ag32_state.R s (n2w 5) := by replayed

/- HOL4: bytes_in_memory (s.R 3w) (n1::n0::off1::off0::tll) s.MEM md ⇒
  ∃r8 ov cf.
    ag32_ffi_write_load_noff s =
    s with
    <|PC := s.PC + n2w (4 * LENGTH ag32_ffi_write_load_noff_code); OverflowFlag := ov; CarryFlag := cf;
      R := s.R⦇8w ↦ r8; 1w ↦ n2w (w22n [n1; n0]); 7w ↦ n2w (w22n [off1; off0])⦈|> -/
theorem ag32_ffi_write_load_noff_thm (s : ag32_state) (n1 : word (Fin 8)) (n0 : word (Fin 8)) (off1 : word (Fin 8)) (off0 : word (Fin 8)) (tll : List (word (Fin 8))) (md : word (Fin 32) → Prop) :
    bytes_in_memory (ag32_state.R s (n2w 3)) (n1 :: n0 :: off1 :: off0 :: tll) (ag32_state.MEM s) md →
      ∃ r8 ov cf,
        ag32_ffi_write_load_noff s =
          { s with
            CarryFlag := cf, OverflowFlag := ov,
            PC := word_add (ag32_state.PC s) (n2w (4 * LENGTH ag32_ffi_write_load_noff_code)),
            R :=
              UPDATE (n2w 8) r8
                (UPDATE (n2w 1) (n2w (w22n [n1, n0])) (UPDATE (n2w 7) (n2w (w22n [off1, off0])) (ag32_state.R s))) } := by replayed

/- HOL4: (ag32_ffi_write_load_noff s).MEM = s.MEM -/
theorem ag32_ffi_write_load_noff_MEM (s : ag32_state) :
    ag32_state.MEM (ag32_ffi_write_load_noff s) = ag32_state.MEM s := by replayed

/- HOL4: (ag32_ffi_write_load_noff s).PC = s.PC + 48w -/
theorem ag32_ffi_write_load_noff_PC (s : ag32_state) :
    ag32_state.PC (ag32_ffi_write_load_noff s) = word_add (ag32_state.PC s) (n2w 48) := by replayed

/- HOL4: (ag32_ffi_write_load_noff s).R 3w = s.R 3w ∧ (ag32_ffi_write_load_noff s).R 5w = s.R 5w -/
theorem ag32_ffi_write_load_noff_R (s : ag32_state) :
    ag32_state.R (ag32_ffi_write_load_noff s) (n2w 3) = ag32_state.R s (n2w 3) ∧
      ag32_state.R (ag32_ffi_write_load_noff s) (n2w 5) = ag32_state.R s (n2w 5) := by replayed

/- HOL4: s.R 5w = n2w (ffi_code_start_offset − 1) ∧ s.R 4w = n2w ltll ∧ s.R 7w = n2w off ∧ s.R 1w = n2w n ∧
  s.R 6w = v2w [cnd] ∧ off < dimword (:16) ∧ n < dimword (:16) ∧ ltll < dimword (:32) ⇒
  ∃r4 r6 r8 cf ov.
    ag32_ffi_write_check_lengths s =
    s with
    <|PC :=
        if cnd ∧ off ≤ ltll ∧ n ≤ ltll − off then s.PC + n2w (4 * LENGTH ag32_ffi_write_check_lengths_code)
        else s.PC + n2w (4 * (LENGTH ag32_ffi_write_check_lengths_code + 33));
      R := s.R⦇8w ↦ r8; 4w ↦ r4; 5w ↦ n2w output_offset; 6w ↦ r6⦈; CarryFlag := cf; OverflowFlag := ov|> -/
theorem ag32_ffi_write_check_lengths_thm (s : ag32_state) (ltll : Nat) (off : Nat) (n : Nat) (cnd : Prop) :
    ag32_state.R s (n2w 5) = n2w (ffi_code_start_offset - 1) ∧
        ag32_state.R s (n2w 4) = n2w ltll ∧
          ag32_state.R s (n2w 7) = n2w off ∧
            ag32_state.R s (n2w 1) = n2w n ∧
              ag32_state.R s (n2w 6) = v2w [cnd] ∧
                off < dimword (Fin 16) ∧ n < dimword (Fin 16) ∧ ltll < dimword (Fin 32) →
      ∃ r4 r6 r8 cf ov,
        ag32_ffi_write_check_lengths s =
          { s with
            CarryFlag := cf, OverflowFlag := ov,
            PC :=
              if cnd ∧ off ≤ ltll ∧ n ≤ ltll - off then
                word_add (ag32_state.PC s) (n2w (4 * LENGTH ag32_ffi_write_check_lengths_code))
              else word_add (ag32_state.PC s) (n2w (4 * (LENGTH ag32_ffi_write_check_lengths_code + 33))),
            R :=
              UPDATE (n2w 8) r8
                (UPDATE (n2w 4) r4 (UPDATE (n2w 5) (n2w output_offset) (UPDATE (n2w 6) r6 (ag32_state.R s)))) } := by replayed

/- HOL4: (ag32_ffi_write_check_lengths s).MEM = s.MEM -/
theorem ag32_ffi_write_check_lengths_MEM (s : ag32_state) :
    ag32_state.MEM (ag32_ffi_write_check_lengths s) = ag32_state.MEM s := by replayed

/- HOL4: (ag32_ffi_write_check_lengths s).PC ∈
  {s.PC + n2w (4 * LENGTH ag32_ffi_write_check_lengths_code);
   s.PC + n2w (4 * (LENGTH ag32_ffi_write_check_lengths_code + 33))} -/
theorem ag32_ffi_write_check_lengths_PC (s : ag32_state) :
    IN (ag32_state.PC (ag32_ffi_write_check_lengths s))
      (INSERT (word_add (ag32_state.PC s) (n2w (4 * LENGTH ag32_ffi_write_check_lengths_code)))
        (INSERT (word_add (ag32_state.PC s) (n2w (4 * (LENGTH ag32_ffi_write_check_lengths_code + 33)))) EMPTY)) := by replayed

/- HOL4: (ag32_ffi_write_check_lengths s).R 3w = s.R 3w ∧
  (ag32_ffi_write_check_lengths s).R 5w = s.R 5w − n2w (ffi_code_start_offset − 1 − output_offset) -/
theorem ag32_ffi_write_check_lengths_R (s : ag32_state) :
    ag32_state.R (ag32_ffi_write_check_lengths s) (n2w 3) = ag32_state.R s (n2w 3) ∧
      ag32_state.R (ag32_ffi_write_check_lengths s) (n2w 5) =
        word_sub (ag32_state.R s (n2w 5)) (n2w (ffi_code_start_offset - 1 - output_offset)) := by replayed

/- HOL4: s.R 5w = n2w output_offset ∧ LENGTH conf = 8 ∧ w82n conf < 3 ∧ s.R 2w = n2w (w82n conf) ∧
  s.R 1w = n2w (w22n [n1; n0]) ∧ s.R 3w ≠ n2w output_offset ⇒
  ∃r2 ov cf.
    ag32_ffi_write_write_header s =
    s with
    <|PC := s.PC + n2w (4 * LENGTH ag32_ffi_write_write_header_code); R := s.R⦇5w ↦ n2w (output_offset + 12); 2w ↦ r2⦈;
      MEM := (asm_write_bytearray (n2w output_offset) (conf ++ [0w; 0w; n1; n0]) s.MEM)⦇s.R 3w ↦ 0w⦈;
      OverflowFlag := ov; CarryFlag := cf|> -/
theorem ag32_ffi_write_write_header_thm (s : ag32_state) (conf : List (word (Fin 8))) (n1 : word (Fin 8)) (n0 : word (Fin 8)) :
    ag32_state.R s (n2w 5) = n2w output_offset ∧
        LENGTH conf = 8 ∧
          w82n conf < 3 ∧
            ag32_state.R s (n2w 2) = n2w (w82n conf) ∧
              ag32_state.R s (n2w 1) = n2w (w22n [n1, n0]) ∧ ¬ag32_state.R s (n2w 3) = n2w output_offset →
      ∃ r2 ov cf,
        ag32_ffi_write_write_header s =
          { s with
            CarryFlag := cf,
            MEM :=
              UPDATE (ag32_state.R s (n2w 3)) (n2w 0)
                (asm_write_bytearray (n2w output_offset) (APPEND conf [n2w 0, n2w 0, n1, n0]) (ag32_state.MEM s)),
            OverflowFlag := ov, PC := word_add (ag32_state.PC s) (n2w (4 * LENGTH ag32_ffi_write_write_header_code)),
            R := UPDATE (n2w 5) (n2w (output_offset + 12)) (UPDATE (n2w 2) r2 (ag32_state.R s)) } := by replayed

/- HOL4: (ag32_ffi_write_write_header s).PC = s.PC + n2w (4 * LENGTH ag32_ffi_write_write_header_code) -/
theorem ag32_ffi_write_write_header_PC (s : ag32_state) :
    ag32_state.PC (ag32_ffi_write_write_header s) =
      word_add (ag32_state.PC s) (n2w (4 * LENGTH ag32_ffi_write_write_header_code)) := by replayed

/- HOL4: (ag32_ffi_write_write_header s).R 3w = s.R 3w -/
theorem ag32_ffi_write_write_header_R (s : ag32_state) :
    ag32_state.R (ag32_ffi_write_write_header s) (n2w 3) = ag32_state.R s (n2w 3) := by replayed

/- HOL4: bytes_in_memory (s.R 3w) (0w::n0::off1::off0::tll) s.MEM md ∧ s.R 1w = n2w n ∧ k = MIN n output_buffer_size ∧
  n < dimword (:16) ⇒
  ∃r8 cf ov.
    ag32_ffi_write_num_written s =
    s with
    <|PC := s.PC + n2w (4 * LENGTH ag32_ffi_write_num_written_code);
      MEM := asm_write_bytearray (s.R 3w) (0w::n2w2 k) s.MEM;
      R := s.R⦇8w ↦ r8; 3w ↦ s.R 3w + 4w + s.R 7w; 2w ↦ 4w * 9w; 1w ↦ n2w k⦈; CarryFlag := cf; OverflowFlag := ov|> -/
theorem ag32_ffi_write_num_written_thm (s : ag32_state) (n0 : word (Fin 8)) (off1 : word (Fin 8)) (off0 : word (Fin 8)) (tll : List (word (Fin 8))) (md : word (Fin 32) → Prop) (n : Nat) (k : Nat) :
    bytes_in_memory (ag32_state.R s (n2w 3)) (n2w 0 :: n0 :: off1 :: off0 :: tll) (ag32_state.MEM s) md ∧
        ag32_state.R s (n2w 1) = n2w n ∧ k = MIN n output_buffer_size ∧ n < dimword (Fin 16) →
      ∃ r8 cf ov,
        ag32_ffi_write_num_written s =
          { s with
            CarryFlag := cf,
            MEM := asm_write_bytearray (ag32_state.R s (n2w 3)) (n2w 0 :: n2w2 k) (ag32_state.MEM s), OverflowFlag := ov,
            PC := word_add (ag32_state.PC s) (n2w (4 * LENGTH ag32_ffi_write_num_written_code)),
            R :=
              UPDATE (n2w 8) r8
                (UPDATE (n2w 3) (word_add (word_add (ag32_state.R s (n2w 3)) (n2w 4)) (ag32_state.R s (n2w 7)))
                  (UPDATE (n2w 2) (word_mul (n2w 4) (n2w 9)) (UPDATE (n2w 1) (n2w k) (ag32_state.R s)))) } := by replayed

/- HOL4: ∀ls index.
    INDEX_OF nm ls = SOME index ∧ k < 4 ⇒
    (FLAT (MAP (mk_jump_ag32_code nmns) ls))❲4 * index + k❳ = (mk_jump_ag32_code nmns nm)❲k❳ -/
theorem EL_FLAT_MAP_mk_jump_ag32_code (nm : mlstring) (k : Nat) (nmns : List mlstring) (ls : List mlstring) (index : Nat) :
    INDEX_OF nm ls = some index ∧ k < 4 →
      EL (4 * index + k) (FLAT (MAP (mk_jump_ag32_code nmns) ls)) = EL k (mk_jump_ag32_code nmns nm) := by replayed

/- HOL4: LENGTH (ag32_ffi_jumps nms) = LENGTH nms * 4 + 4 + 4 -/
theorem LENGTH_ag32_ffi_jumps (nms : List mlstring) : LENGTH (ag32_ffi_jumps nms) = LENGTH nms * 4 + 4 + 4 := by replayed

/- HOL4: LENGTH ag32_ffi_code = 318 -/
theorem LENGTH_ag32_ffi_code : LENGTH ag32_ffi_code = 318 := by replayed

/- HOL4: 4 * LENGTH ag32_ffi_code = length_ag32_ffi_code -/
theorem LENGTH_ag32_ffi_code_check : 4 * LENGTH ag32_ffi_code = length_ag32_ffi_code := by replayed

/- HOL4: LENGTH (startup_asm_code n cl bl) = 15 -/
theorem LENGTH_startup_asm_code (n : Nat) (cl : Nat) (bl : Nat) : LENGTH (startup_asm_code n cl bl) = 15 := by replayed

end ag32_memory
