import CakeML.Prelude.M22Library
import CakeML.Compiler.Backend.Ag32.Ag32MemoryDefs
import CakeML.Compiler.Backend.Ag32.Proofs.Ag32MachineConfigDefs
import CakeML.Compiler.Backend.Ag32.Proofs.Ag32FfiCodeProofDefs
import CakeML.Compiler.Backend.Ag32.Proofs.Ag32MemoryProofDefs
import CakeML.Basis.BasisFfi
import CakeML.Basis.Marshalling
import CakeML.Compiler.Encoders.Ag32.Ag32
import CakeML.Compiler.Encoders.Asm.Asm
import CakeML.Compiler.Encoders.Asm.AsmProps
import CakeML.Basis.ClFFI
import CakeML.Semantics.Ffi.Ffi
import CakeML.Basis.FsFFI
import CakeML.Basis.FsFFIProps
import CakeML.Misc.Misc
import CakeML.Basis.Pure.Mlstring
import CakeML.Compiler.Backend.Semantics.TargetSem

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace ag32_basis_ffiProof
open HOL
open Marshalling (w22n w82n)
open ag32 (ag32_state)
open ag32_memory (FFI_codes cline_size ffi_code_start_offset get_mem_word output_buffer_size output_offset startup_code_size stdin_offset stdin_size)
open asm (asm_config)
open asmProps (target)
open basis_ffi (basis_ffi_oracle no_ext)
open clFFI (validArg)
open ffi (ExtCall FFI_return IO_event call_FFI ffi_result ffi_state ffiname io_event oracle_result)
open fsFFI (File IO_fs ReadMode UStream WriteMode inode mode)
open fsFFIProps (STD_streams)
open misc (all_words bytes_in_memory find_index read_bytearray)
open mlstring (explode implode mlstring strlen)
open targetSem (encoded_bytes_in_mem machine_config read_ffi_bytearray read_ffi_bytearrays)

/- HOL4: ∀mc ffi_rel md ms0.
    interference_implemented mc ffi_rel md ms0 ⇔
    ∃next_interfer install_interfer ffi_interfer.
      (∀n. mc.next_interfer n = next_interfer) ∧ (∀n. mc.install_interfer n = install_interfer) ∧
      (∀n. mc.ffi_interfer n = ffi_interfer) ∧
      ∀ms k0.
        ms = nxt mc k0 ms0 ∧ (∀x. x ∉ md ∧ x ∉ mc.prog_addresses ⇒ mc.target.get_byte ms x = mc.target.get_byte ms0 x) ⇒
        (mc.target.get_pc ms ∈ mc.prog_addresses DIFF set mc.ffi_entry_pcs ∧
         encoded_bytes_in_mem mc.target.config (mc.target.get_pc ms) (mc.target.get_byte ms) mc.prog_addresses ∧
         (∀x. x ∉ mc.prog_addresses ⇒ mc.target.get_byte (mc.target.next ms) x = mc.target.get_byte ms x) ∧
         mc.target.state_ok ms ⇒
         ∃k. next_interfer (mc.target.next ms) = nxt mc k (mc.target.next ms) ∧
             ffi_rel ms = ffi_rel (mc.target.next ms) ∧
             ffi_rel (mc.target.next ms) = ffi_rel (nxt mc k (mc.target.next ms)) ∧
             ∀x. x ∉ md ∨ x ∈ mc.prog_addresses DIFF set mc.ffi_entry_pcs ⇒
                 mc.target.get_byte (nxt mc k (mc.target.next ms)) x = mc.target.get_byte (mc.target.next ms) x) ∧
        (mc.target.get_pc ms = mc.install_pc ⇒
         ∀bytes.
           read_ffi_bytearray mc mc.ptr_reg mc.len_reg ms = SOME bytes ⇒
           ∃k. install_interfer (bytes,ms) = nxt mc k ms ∧ ffi_rel ms = ffi_rel (nxt mc k ms) ∧
               ∀x. x ∉ md ∨ x ∈ mc.prog_addresses ⇒ mc.target.get_byte (nxt mc k ms) x = mc.target.get_byte ms x) ∧
        ∀ffi ffi_index bytes bytes2 new_ffi new_bytes.
          mc.target.get_pc ms ∉ mc.prog_addresses DIFF set mc.ffi_entry_pcs ∧
          find_index (mc.target.get_pc ms) mc.ffi_entry_pcs 0 = SOME ffi_index ∧ mc.target.get_pc ms ≠ mc.install_pc ∧
          read_ffi_bytearrays mc ms = (SOME bytes,SOME bytes2) ∧
          call_FFI ffi mc.ffi_names❲ffi_index❳ bytes bytes2 = FFI_return new_ffi new_bytes ∧ ffi_rel ms ffi ⇒
          ∃k. ffi_interfer (ffi_index,new_bytes,ms) = nxt mc k ms ∧ ffi_rel (nxt mc k ms) new_ffi ∧
              ∀x. x ∉ md ∧ x ∉ all_words (mc.target.get_reg ms mc.ptr2_reg) (LENGTH bytes2) ⇒
                  mc.target.get_byte (nxt mc k ms) x = mc.target.get_byte ms x -/
def interference_implemented {α β γ δ : Type} (mc : machine_config α β γ) (ffi_rel : β → ffi_state δ → Prop) (md : word α → Prop) (ms0 : β) : Prop :=
  ∃ next_interfer install_interfer ffi_interfer,
    (∀ (n : Nat), machine_config.next_interfer mc n = next_interfer) ∧
      (∀ (n : Nat), machine_config.install_interfer mc n = install_interfer) ∧
        (∀ (n : Nat), machine_config.ffi_interfer mc n = ffi_interfer) ∧
          ∀ (ms : β) (k0 : Nat),
            (ms = FUNPOW (target.next (machine_config.target mc)) k0 ms0 ∧
                ∀ (x : word α),
                  ¬IN x md ∧ ¬IN x (machine_config.prog_addresses mc) →
                    target.get_byte (machine_config.target mc) ms x =
                      target.get_byte (machine_config.target mc) ms0 x) →
              (IN (target.get_pc (machine_config.target mc) ms)
                      (DIFF (machine_config.prog_addresses mc) (LIST_TO_SET (machine_config.ffi_entry_pcs mc))) ∧
                    encoded_bytes_in_mem (target.config (machine_config.target mc))
                        (target.get_pc (machine_config.target mc) ms) (target.get_byte (machine_config.target mc) ms)
                        (machine_config.prog_addresses mc) ∧
                      (∀ (x : word α),
                          ¬IN x (machine_config.prog_addresses mc) →
                            target.get_byte (machine_config.target mc) (target.next (machine_config.target mc) ms) x =
                              target.get_byte (machine_config.target mc) ms x) ∧
                        target.state_ok (machine_config.target mc) ms →
                  ∃ k,
                    next_interfer (target.next (machine_config.target mc) ms) =
                        FUNPOW (target.next (machine_config.target mc)) k (target.next (machine_config.target mc) ms) ∧
                      ffi_rel ms = ffi_rel (target.next (machine_config.target mc) ms) ∧
                        ffi_rel (target.next (machine_config.target mc) ms) =
                            ffi_rel
                              (FUNPOW (target.next (machine_config.target mc)) k
                                (target.next (machine_config.target mc) ms)) ∧
                          ∀ (x : word α),
                            ¬IN x md ∨
                                IN x
                                  (DIFF (machine_config.prog_addresses mc)
                                    (LIST_TO_SET (machine_config.ffi_entry_pcs mc))) →
                              target.get_byte (machine_config.target mc)
                                  (FUNPOW (target.next (machine_config.target mc)) k
                                    (target.next (machine_config.target mc) ms))
                                  x =
                                target.get_byte (machine_config.target mc) (target.next (machine_config.target mc) ms)
                                  x) ∧
                (target.get_pc (machine_config.target mc) ms = machine_config.install_pc mc →
                    ∀ (bytes : List (word (Fin 8))),
                      read_ffi_bytearray mc (machine_config.ptr_reg mc) (machine_config.len_reg mc) ms = some bytes →
                        ∃ k,
                          install_interfer (bytes, ms) = FUNPOW (target.next (machine_config.target mc)) k ms ∧
                            ffi_rel ms = ffi_rel (FUNPOW (target.next (machine_config.target mc)) k ms) ∧
                              ∀ (x : word α),
                                ¬IN x md ∨ IN x (machine_config.prog_addresses mc) →
                                  target.get_byte (machine_config.target mc)
                                      (FUNPOW (target.next (machine_config.target mc)) k ms) x =
                                    target.get_byte (machine_config.target mc) ms x) ∧
                  ∀ (ffi : ffi_state δ) (ffi_index : Nat) (bytes bytes2 : List (word (Fin 8))) (new_ffi : ffi_state δ)
                    (new_bytes : List (word (Fin 8))),
                    ¬IN (target.get_pc (machine_config.target mc) ms)
                            (DIFF (machine_config.prog_addresses mc) (LIST_TO_SET (machine_config.ffi_entry_pcs mc))) ∧
                        find_index (target.get_pc (machine_config.target mc) ms) (machine_config.ffi_entry_pcs mc) 0 =
                            some ffi_index ∧
                          ¬target.get_pc (machine_config.target mc) ms = machine_config.install_pc mc ∧
                            read_ffi_bytearrays mc ms = (some bytes, some bytes2) ∧
                              call_FFI ffi (EL ffi_index (machine_config.ffi_names mc)) bytes bytes2 =
                                  FFI_return new_ffi new_bytes ∧
                                ffi_rel ms ffi →
                      ∃ k,
                        ffi_interfer (ffi_index, new_bytes, ms) = FUNPOW (target.next (machine_config.target mc)) k ms ∧
                          ffi_rel (FUNPOW (target.next (machine_config.target mc)) k ms) new_ffi ∧
                            ∀ (x : word α),
                              ¬IN x md ∧
                                  ¬IN x
                                      (all_words
                                        (target.get_reg (machine_config.target mc) ms (machine_config.ptr2_reg mc))
                                        (LENGTH bytes2)) →
                                target.get_byte (machine_config.target mc)
                                    (FUNPOW (target.next (machine_config.target mc)) k ms) x =
                                  target.get_byte (machine_config.target mc) ms x

/- HOL4: ∀name conf bs2.
    get_output_io_event (IO_event name conf bs2) =
    if name = ExtCall «write» then
      case MAP FST bs2 of
        [] => NONE
      | [n1] => NONE
      | [n1; n0] => NONE
      | [n1; n0; off1] => NONE
      | n1::n0::off1::off0::tll =>
        (let
           k = MIN (w22n [n1; n0]) output_buffer_size
         in
           if SND (HD bs2) = 0w then
             (let written = TAKE k (DROP (w22n [off1; off0]) tll) in SOME (conf ++ [0w; 0w; n1; n0] ++ written))
           else SOME [])
    else NONE -/
def get_output_io_event : io_event → Option (List (word (Fin 8)))
  | IO_event name conf bs2 =>
    if name = ExtCall (implode (lit "write")) then
      match MAP Prod.fst bs2 with
      | [] => none
      | n1 :: v3 =>
        match v3 with
        | [] => none
        | n0 :: v7 =>
          match v7 with
          | [] => none
          | off1 :: v11 =>
            match v11 with
            | [] => none
            | off0 :: tll =>
              let k := MIN (w22n [n1, n0]) output_buffer_size;
              if Prod.snd (HD bs2) = n2w 0 then
                let written := TAKE k (DROP (w22n [off1, off0]) tll);
                some (APPEND (APPEND conf [n2w 0, n2w 0, n1, n0]) written)
              else some []
    else none

/- HOL4: ∀m. get_ag32_io_event m =
      (let
         call_id = m (n2w (ffi_code_start_offset − 1))
       in
         if call_id = n2w (THE (ALOOKUP FFI_codes «write»)) then
           if m (n2w output_offset) = 0w then
             (let
                n1 = m (n2w (output_offset + 10));
                n0 = m (n2w (output_offset + 11));
                n = MIN (w22n [n1; n0]) output_buffer_size
              in
                read_bytearray (n2w output_offset) (8 + 4 + n) (SOME ∘ m))
           else SOME []
         else NONE) -/
def get_ag32_io_event {α : Type} (m : word α → word (Fin 8)) : Option (List (word (Fin 8))) :=
  let call_id := m (n2w (ffi_code_start_offset - 1));
  if call_id = n2w (THE (ALOOKUP FFI_codes (implode (lit "write")))) then
    if m (n2w output_offset) = n2w 0 then
      let n1 := m (n2w (output_offset + 10));
      let n0 := m (n2w (output_offset + 11));
      let n := MIN (w22n [n1, n0]) output_buffer_size;
      read_bytearray (n2w output_offset) (8 + 4 + n) (some ∘ m)
    else some []
  else none

/- HOL4: ∀inp.
    stdin_fs inp =
    <|inode_tbl := [(UStream «stdout»,""); (UStream «stderr»,""); (UStream «stdin»,inp)];
      infds := [(0,UStream «stdin»,ReadMode,0); (1,UStream «stdout»,WriteMode,0); (2,UStream «stderr»,WriteMode,0)];
      files := []; numchars := rpt_el output_buffer_size; maxFD := 2|> -/
def stdin_fs (inp : List char) : IO_fs :=
  {
    inode_tbl :=
      [(UStream (implode (lit "stdout")), []), (UStream (implode (lit "stderr")), []),
        (UStream (implode (lit "stdin")), inp)],
    files := [],
    infds :=
      [(0, UStream (implode (lit "stdin")), ReadMode, 0), (1, UStream (implode (lit "stdout")), WriteMode, 0),
        (2, UStream (implode (lit "stderr")), WriteMode, 0)],
    numchars := LGENLIST (K output_buffer_size) none, maxFD := 2 : IO_fs }

/- HOL4: ∀fs.
    ag32_fs_ok fs ⇔
    fs.numchars = rpt_el output_buffer_size ∧ (∀fd. IS_SOME (ALOOKUP fs.infds fd) ⇔ fd < 3) ∧
    (∀fd ino md off.
       ALOOKUP fs.infds fd = SOME (ino,md,off) ⇒
       ∃cnt. ALOOKUP fs.inode_tbl ino = SOME cnt ∧ (fd ∈ {1; 2} ⇒ off = STRLEN cnt)) ∧
    (∀fnm. ALOOKUP fs.inode_tbl (File fnm) = NONE) ∧ fs.maxFD ≤ 2 ∧ STD_streams fs -/
def ag32_fs_ok (fs : IO_fs) : Prop :=
  IO_fs.numchars fs = LGENLIST (K output_buffer_size) none ∧
    (∀ (fd : Nat), IS_SOME (ALOOKUP (IO_fs.infds fs) fd) = (fd < 3)) ∧
      (∀ (fd : Nat) (ino : inode) (md : mode) (off : Nat),
          ALOOKUP (IO_fs.infds fs) fd = some (ino, md, off) →
            ∃ cnt,
              ALOOKUP (IO_fs.inode_tbl fs) ino = some cnt ∧ (IN fd (INSERT 1 (INSERT 2 EMPTY)) → off = LENGTH cnt)) ∧
        (∀ (fnm : mlstring), ALOOKUP (IO_fs.inode_tbl fs) (File fnm) = none) ∧ IO_fs.maxFD fs ≤ 2 ∧ STD_streams fs

/- HOL4: ∀fs m.
    ag32_stdin_implemented fs m ⇔
    ∃off inp.
      ALOOKUP fs.infds 0 = SOME (UStream «stdin»,ReadMode,off) ∧ ALOOKUP fs.inode_tbl (UStream «stdin») = SOME inp ∧
      get_mem_word m (n2w stdin_offset) = n2w off ∧ get_mem_word m (n2w (stdin_offset + 4)) = n2w (STRLEN inp) ∧
      off ≤ STRLEN inp ∧ STRLEN inp ≤ stdin_size ∧
      bytes_in_memory (n2w (stdin_offset + 8)) (MAP (n2w ∘ ORD) inp) m (all_words (n2w (stdin_offset + 8)) (STRLEN inp)) -/
def ag32_stdin_implemented (fs : IO_fs) (m : word (Fin 32) → word (Fin 8)) : Prop :=
  ∃ off inp,
    ALOOKUP (IO_fs.infds fs) 0 = some (UStream (implode (lit "stdin")), ReadMode, off) ∧
      ALOOKUP (IO_fs.inode_tbl fs) (UStream (implode (lit "stdin"))) = some inp ∧
        get_mem_word m (n2w stdin_offset) = n2w off ∧
          get_mem_word m (n2w (stdin_offset + 4)) = n2w (LENGTH inp) ∧
            off ≤ LENGTH inp ∧
              LENGTH inp ≤ stdin_size ∧
                bytes_in_memory (n2w (stdin_offset + 8)) (MAP (n2w ∘ ORD) inp) m
                  (all_words (n2w (stdin_offset + 8)) (LENGTH inp))

/- HOL4: ∀cl m.
    ag32_cline_implemented cl m ⇔
    get_mem_word m (n2w startup_code_size) = n2w (LENGTH cl) ∧ SUM (MAP strlen cl) + LENGTH cl ≤ cline_size ∧
    EVERY validArg cl ∧ cl ≠ [] ∧
    bytes_in_memory (n2w (startup_code_size + 4)) (FLAT (MAP (SNOC 0w) (MAP (MAP (n2w ∘ ORD) ∘ explode) cl))) m
      (all_words (n2w (startup_code_size + 4)) (SUM (MAP strlen cl) + LENGTH cl)) -/
def ag32_cline_implemented (cl : List mlstring) (m : word (Fin 32) → word (Fin 8)) : Prop :=
  get_mem_word m (n2w startup_code_size) = n2w (LENGTH cl) ∧
    SUM (MAP strlen cl) + LENGTH cl ≤ cline_size ∧
      EVERY validArg cl ∧
        ¬cl = [] ∧
          bytes_in_memory (n2w (startup_code_size + 4)) (FLAT (MAP (SNOC (n2w 0)) (MAP (MAP (n2w ∘ ORD) ∘ explode) cl)))
            m (all_words (n2w (startup_code_size + 4)) (SUM (MAP strlen cl) + LENGTH cl))

/- HOL4: ∀ms ffi.
    ag32_ffi_rel ms ffi ⇔
    MAP get_ag32_io_event ms.io_events = MAP get_output_io_event ffi.io_events ∧ ffi.oracle = basis_ffi_oracle no_ext ∧
    ag32_fs_ok (SND ffi.ffi_state) ∧ ag32_stdin_implemented (SND ffi.ffi_state) ms.MEM ∧
    ag32_cline_implemented (FST ffi.ffi_state) ms.MEM -/
def ag32_ffi_rel (ms : ag32_state) (ffi : ffi_state (List mlstring × IO_fs)) : Prop :=
  MAP get_ag32_io_event (ag32_state.io_events ms) = MAP get_output_io_event (ffi_state.io_events ffi) ∧
    ffi_state.oracle ffi = basis_ffi_oracle no_ext ∧
      ag32_fs_ok (Prod.snd (ffi_state.ffi_state ffi)) ∧
        ag32_stdin_implemented (Prod.snd (ffi_state.ffi_state ffi)) (ag32_state.MEM ms) ∧
          ag32_cline_implemented (Prod.fst (ffi_state.ffi_state ffi)) (ag32_state.MEM ms)

/- HOL4: ∀fd oevent.
    extract_write fd oevent =
    if NULL oevent then NONE
    else (let conf = TAKE 8 oevent in if w82n conf = fd then SOME (DROP (8 + 4) oevent) else NONE) -/
def extract_write (fd : Nat) (oevent : List (word (Fin 8))) : Option (List (word (Fin 8))) :=
  if NULL oevent then none
  else
    let conf := TAKE 8 oevent;
    if w82n conf = fd then some (DROP (8 + 4) oevent) else none

/- HOL4: ∀fd oevents.
    extract_writes fd oevents =
    CONCAT (MAP (MAP (CHR ∘ w2n) ∘ THE) (FILTER IS_SOME (MAP (flip monad_bind (extract_write fd)) oevents))) -/
def extract_writes (fd : Nat) (oevents : List (Option (List (word (Fin 8))))) : List char :=
  FLAT (MAP (MAP (CHR ∘ w2n) ∘ THE) (FILTER IS_SOME (MAP (C OPTION_BIND (extract_write fd)) oevents)))

end ag32_basis_ffiProof
