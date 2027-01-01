import CakeML.Prelude.M22Library
import CakeML.Compiler.Backend.Ag32.Proofs.Ag32BasisFfiProofDefs
import CakeML.Compiler.Backend.Ag32.Ag32Memory
import CakeML.Compiler.Backend.Ag32.Proofs.Ag32MachineConfig
import CakeML.Compiler.Backend.Ag32.Proofs.Ag32FfiCodeProof
import CakeML.Compiler.Backend.Ag32.Proofs.Ag32MemoryProof
import CakeML.Basis.BasisFfi
import CakeML.Basis.CommandLineProof
import CakeML.Compiler.Encoders.Ag32.Ag32
import CakeML.Compiler.Backend.Ag32.Ag32Config
import CakeML.Compiler.Encoders.Ag32.Ag32Target
import CakeML.Compiler.Encoders.Asm.Asm
import CakeML.Compiler.Encoders.Asm.AsmProps
import CakeML.Compiler.Encoders.Asm.AsmSem
import CakeML.Compiler.Backend.Backend
import CakeML.Compiler.Backend.Proofs.BackendProofDefs
import CakeML.Characteristic.CfHeapsBase
import CakeML.Basis.ClFFI
import CakeML.Semantics.Ffi.Ffi
import CakeML.Basis.FsFFI
import CakeML.Basis.FsFFIProps
import CakeML.Compiler.Backend.LabToTarget
import CakeML.Misc.Misc
import CakeML.Basis.Pure.Mlstring
import CakeML.Semantics.Proofs.SemanticsProps
import CakeML.Compiler.Backend.StackToLab
import CakeML.Compiler.Backend.Semantics.TargetSem
import CakeML.Compiler.Backend.Semantics.WordSem
import CakeML.Replay.EncoderProofsE0
import CakeML.Replay.EncoderProofsH24
import CakeML.Replay.EncoderProofsH25
import CakeML.Replay.EncoderProofsH26
import CakeML.Replay.LoadProofs

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace ag32_basis_ffiProof
set_option autoImplicit false
open HOL
open CommandLineProof (wfcl)
open ag32 (Decode Encode Next ag32_state funcT instruction reg_immT)
open ag32_config (ag32_backend_config)
open ag32_ffi_codeProof (has_n_args)
open ag32_machine_config (ag32_ffi_interfer ag32_ffi_mem_domain ag32_ffi_mem_update ag32_init_asm_state ag32_machine_config ag32_prog_addresses ag32_startup_addresses)
open ag32_memory (FFI_codes ag32_ffi_ ag32_ffi__code ag32_ffi_close ag32_ffi_close_code ag32_ffi_get_arg ag32_ffi_get_arg_code ag32_ffi_get_arg_count ag32_ffi_get_arg_count_code ag32_ffi_get_arg_length ag32_ffi_get_arg_length_code ag32_ffi_jumps ag32_ffi_open_in ag32_ffi_open_in_code ag32_ffi_open_out ag32_ffi_open_out_code ag32_ffi_read ag32_ffi_read_code ag32_ffi_write ag32_ffi_write_code cline_size code_start_offset ffi_code_start_offset ffi_entrypoints ffi_exitpcs ffi_jumps_offset get_mem_arg get_mem_word heap_start_offset init_memory memory_size output_buffer_size set_mem_word startup_asm_code startup_code_size stdin_size)
open ag32_memoryProof (init_asm_state)
open ag32_target (ag32_config ag32_enc ag32_target is_ag32_init_state)
open asm (asm asm_config)
open asmProps (target target_state_rel)
open asmSem (asm_state asm_step)
open backendProof (heap_regs)
open basis_ffi (basis_ffi extract_fs extract_fs_with_numchars no_ext)
open cfHeapsBase (FFIreturn)
open clFFI (ffi_get_arg ffi_get_arg_count ffi_get_arg_length)
open ffi (ExtCall FFI_failed FFI_outcome FFI_return IO_event Oracle_final Success Terminate behaviour call_FFI ffi_outcome ffi_state ffiname final_event io_event oracle_result outcome)
open fsFFI (File IO_fs UStream WriteMode ffi_close ffi_open_in ffi_open_out ffi_read ffi_write inode mode)
open fsFFIProps (STD_streams inFS_fname wfFS)
open lab_to_target (ffi_offset shmem_info_num)
open misc (all_words asm_write_bytearray bytes_in_mem bytes_in_memory read_bytearray word_list)
open mlstring (implode mlstring strlen)
open semanticsProps (extend_with_resource_limit)
open targetSem (evaluate good_init_state installed machine_config machine_result machine_sem read_ffi_bytearrays target_configured)
open wordSem (Word word_loc)

/- HOL4: ∀xs x index. INDEX_OF x xs = SOME index ⇒ xs❲index❳ = x -/
theorem INDEX_OF_IMP_EL {α : Type} [Nonempty α] (xs : List α) (x : α) (index : Nat) :
    INDEX_OF x xs = some index → EL index xs = x := by replayed

/- HOL4: ALL_DISTINCT ls ⇒ INDEX_OF x (REVERSE ls) = OPTION_MAP (λn. LENGTH ls − 1 − n) (INDEX_OF x ls) -/
theorem INDEX_OF_REVERSE {α : Type} [Nonempty α] (ls : List α) (x : α) :
    ALL_DISTINCT ls → INDEX_OF x (REVERSE ls) = OPTION_MAP (fun n => LENGTH ls - 1 - n) (INDEX_OF x ls) := by replayed

/- HOL4: k <₊ pc ∧ LENGTH ls ≤ 2 ** 31 ∧ ¬word_msb pc ∧ bytes_in_memory pc ls m dm ⇒ bytes_in_memory pc ls m⦇k ↦ v⦈ dm -/
theorem bytes_in_memory_UPDATE_GT (k : word (Fin 32)) (pc : word (Fin 32)) (ls : List (word (Fin 8))) (m : word (Fin 32) → word (Fin 8)) (dm : word (Fin 32) → Prop) (v : word (Fin 8)) :
    word_lo k pc ∧ LENGTH ls ≤ 2 ^ 31 ∧ ¬word_msb pc ∧ bytes_in_memory pc ls m dm →
      bytes_in_memory pc ls (UPDATE k v m) dm := by replayed

/- HOL4: w2n pc + LENGTH ls ≤ w2n k ∧ LENGTH ls ≤ 2 ** 31 ∧ ¬word_msb pc ∧ bytes_in_memory pc ls m dm ⇒
  bytes_in_memory pc ls m⦇k ↦ v⦈ dm -/
theorem bytes_in_memory_UPDATE_LT (pc : word (Fin 32)) (ls : List (word (Fin 8))) (k : word (Fin 32)) (m : word (Fin 32) → word (Fin 8)) (dm : word (Fin 32) → Prop) (v : word (Fin 8)) :
    w2n pc + LENGTH ls ≤ w2n k ∧ LENGTH ls ≤ 2 ^ 31 ∧ ¬word_msb pc ∧ bytes_in_memory pc ls m dm →
      bytes_in_memory pc ls (UPDATE k v m) dm := by replayed

/- HOL4: w2n pc + LENGTH ls ≤ w2n k ∧ w2n k + LENGTH bs < dimword (:32) ∧ LENGTH ls ≤ 2 ** 31 ∧ ¬word_msb pc ∧
  bytes_in_memory pc ls m dm ⇒
  bytes_in_memory pc ls (asm_write_bytearray k bs m) dm -/
theorem bytes_in_memory_asm_write_bytearray_LT (pc : word (Fin 32)) (ls : List (word (Fin 8))) (k : word (Fin 32)) (bs : List (word (Fin 8))) (m : word (Fin 32) → word (Fin 8)) (dm : word (Fin 32) → Prop) :
    w2n pc + LENGTH ls ≤ w2n k ∧
        w2n k + LENGTH bs < dimword (Fin 32) ∧ LENGTH ls ≤ 2 ^ 31 ∧ ¬word_msb pc ∧ bytes_in_memory pc ls m dm →
      bytes_in_memory pc ls (asm_write_bytearray k bs m) dm := by replayed

/- HOL4: x ≠ pc ⇒ asm_write_bytearray a ls m⦇pc ↦ v⦈ x = asm_write_bytearray a ls m x -/
theorem asm_write_bytearray_UPDATE {α : Type} [Nonempty α] (x : word α) (pc : word α) (a : word α) (ls : List (word (Fin 8))) (v : word (Fin 8)) (m : word α → word (Fin 8)) :
    ¬x = pc → asm_write_bytearray a ls (UPDATE pc v m) x = asm_write_bytearray a ls m x := by replayed

/- HOL4: pc <₊ a ∧ pc + 1w <₊ a ∧ pc + 2w <₊ a ∧ pc + 3w <₊ a ∧ w2n a + LENGTH ls < dimword (:32) ⇒
  set_mem_word pc w (asm_write_bytearray a ls m) = asm_write_bytearray a ls (set_mem_word pc w m) -/
theorem set_mem_word_asm_write_bytearray_commute_LT (pc : word (Fin 32)) (a : word (Fin 32)) (ls : List (word (Fin 8))) (w : word (Fin 32)) (m : word (Fin 32) → word (Fin 8)) :
    word_lo pc a ∧
        word_lo (word_add pc (n2w 1)) a ∧
          word_lo (word_add pc (n2w 2)) a ∧ word_lo (word_add pc (n2w 3)) a ∧ w2n a + LENGTH ls < dimword (Fin 32) →
      set_mem_word pc w (asm_write_bytearray a ls m) = asm_write_bytearray a ls (set_mem_word pc w m) := by replayed

/- HOL4: ∀a l1 l2 m.
    asm_write_bytearray a (l1 ++ l2) m = asm_write_bytearray a l1 (asm_write_bytearray (a + n2w (LENGTH l1)) l2 m) -/
theorem asm_write_bytearray_append2 (a : word (Fin 32)) (l1 : List (word (Fin 8))) (l2 : List (word (Fin 8))) (m : word (Fin 32) → word (Fin 8)) :
    asm_write_bytearray a (APPEND l1 l2) m =
      asm_write_bytearray a l1 (asm_write_bytearray (word_add a (n2w (LENGTH l1))) l2 m) := by replayed

/- HOL4: ∀mc ffi k ms t ms' ffi'.
    interference_implemented mc ffi_rel md ms ∧ ffi_rel ms ffi ∧ ¬MEM mc.install_pc mc.ffi_entry_pcs ∧
    EVERY (λx. ∃s. x = ExtCall s) mc.ffi_names ∧ LENGTH mc.ffi_entry_pcs ≤ LENGTH mc.ffi_names ∧
    evaluate mc ffi k ms = (Halt t,ms',ffi') ⇒
    ∃k'.
      ms' = nxt mc k' ms ∧ ffi_rel ms' ffi' ∧
      (∀x. x ∉ md ∪ mc.prog_addresses ⇒ mc.target.get_byte ms' x = mc.target.get_byte ms x) ∧
      ((∀x. t ≠ FFI_outcome x) ⇒ mc.target.get_pc ms' = mc.halt_pc) ∧
      (mc.target.get_reg ms' mc.ptr_reg = 0w ∧ (∀x. t ≠ FFI_outcome x) ⇒ t = Success) -/
theorem evaluate_Halt_FUNPOW_next {α β γ ffiT : Type} [Nonempty α] [Nonempty β] [Nonempty γ] [Nonempty ffiT] (ffi_rel : β → ffi_state ffiT → Prop) (md : word α → Prop) (mc : machine_config α β γ) (ffi : ffi_state ffiT) (k : Nat) (ms : β) (t : outcome) (ms' : β) (ffi' : ffi_state ffiT) :
    interference_implemented mc ffi_rel md ms ∧
        ffi_rel ms ffi ∧
          ¬MEM (machine_config.install_pc mc) (machine_config.ffi_entry_pcs mc) ∧
            EVERY (fun x => ∃ s, x = ExtCall s) (machine_config.ffi_names mc) ∧
              LENGTH (machine_config.ffi_entry_pcs mc) ≤ LENGTH (machine_config.ffi_names mc) ∧
                evaluate mc ffi k ms = (machine_result.Halt t, ms', ffi') →
      ∃ k',
        ms' = FUNPOW (target.next (machine_config.target mc)) k' ms ∧
          ffi_rel ms' ffi' ∧
            (∀ (x : word α),
                ¬IN x (UNION md (machine_config.prog_addresses mc)) →
                  target.get_byte (machine_config.target mc) ms' x = target.get_byte (machine_config.target mc) ms x) ∧
              ((∀ (x : final_event), ¬t = FFI_outcome x) →
                  target.get_pc (machine_config.target mc) ms' = machine_config.halt_pc mc) ∧
                ((target.get_reg (machine_config.target mc) ms' (machine_config.ptr_reg mc) = n2w 0 ∧
                    ∀ (x : final_event), ¬t = FFI_outcome x) →
                  t = Success) := by replayed

/- HOL4: interference_implemented mc ffi_rel md ms ∧ ffi_rel ms st ∧ ¬MEM mc.install_pc mc.ffi_entry_pcs ∧
  EVERY (λx. ∃s. x = ExtCall s) mc.ffi_names ∧ LENGTH mc.ffi_entry_pcs ≤ LENGTH mc.ffi_names ∧
  machine_sem mc st ms (Terminate t io_events) ⇒
  ∃k st'.
    ffi_rel (nxt mc k ms) st' ∧ io_events = st'.io_events ∧
    (∀x. x ∉ md ∪ mc.prog_addresses ⇒ mc.target.get_byte (nxt mc k ms) x = mc.target.get_byte ms x) ∧
    ((∀x. t ≠ FFI_outcome x) ⇒ mc.target.get_pc (nxt mc k ms) = mc.halt_pc) ∧
    (mc.target.get_reg (nxt mc k ms) mc.ptr_reg = 0w ∧ (∀x. t ≠ FFI_outcome x) ⇒ t = Success) -/
theorem machine_sem_Terminate_FUNPOW_next {α β γ ffi : Type} [Nonempty α] [Nonempty β] [Nonempty γ] [Nonempty ffi] (mc : machine_config α β γ) (ffi_rel : β → ffi_state ffi → Prop) (md : word α → Prop) (ms : β) (st : ffi_state ffi) (t : outcome) (io_events : List io_event) :
    interference_implemented mc ffi_rel md ms ∧
        ffi_rel ms st ∧
          ¬MEM (machine_config.install_pc mc) (machine_config.ffi_entry_pcs mc) ∧
            EVERY (fun x => ∃ s, x = ExtCall s) (machine_config.ffi_names mc) ∧
              LENGTH (machine_config.ffi_entry_pcs mc) ≤ LENGTH (machine_config.ffi_names mc) ∧
                machine_sem mc st ms (Terminate t io_events) →
      ∃ k st',
        ffi_rel (FUNPOW (target.next (machine_config.target mc)) k ms) st' ∧
          io_events = ffi_state.io_events st' ∧
            (∀ (x : word α),
                ¬IN x (UNION md (machine_config.prog_addresses mc)) →
                  target.get_byte (machine_config.target mc) (FUNPOW (target.next (machine_config.target mc)) k ms) x =
                    target.get_byte (machine_config.target mc) ms x) ∧
              ((∀ (x : final_event), ¬t = FFI_outcome x) →
                  target.get_pc (machine_config.target mc) (FUNPOW (target.next (machine_config.target mc)) k ms) =
                    machine_config.halt_pc mc) ∧
                ((target.get_reg (machine_config.target mc) (FUNPOW (target.next (machine_config.target mc)) k ms)
                        (machine_config.ptr_reg mc) =
                      n2w 0 ∧
                    ∀ (x : final_event), ¬t = FFI_outcome x) →
                  t = Success) := by replayed

/- HOL4: word_of_bytes F 0w [(7 >< 0) w; (15 >< 8) w; (23 >< 16) w; (31 >< 24) w] = w -/
theorem word_of_bytes_extract_bytes_le_32 (w : word (Fin 32)) :
    word_of_bytes False (n2w 0) [word_extract 7 0 w, word_extract 15 8 w, word_extract 23 16 w, word_extract 31 24 w] = w := by replayed

/- HOL4: ∀a bs m md k. bytes_in_mem a bs m md k ⇔ bytes_in_memory a bs m (md DIFF k) -/
theorem bytes_in_mem_bytes_in_memory {α : Type} [Nonempty α] (a : word α) (bs : List (word (Fin 8))) (m : word α → word (Fin 8)) (md : word α → Prop) (k : word α → Prop) :
    bytes_in_mem a bs m md k = bytes_in_memory a bs m (DIFF md k) := by replayed

/- HOL4: ∀p n m ba m' md.
    n = LENGTH ba ∧ w2n p + n < dimword (:α) ∧ (∀k. p ≤₊ k ∧ k <₊ p + n2w n ⇒ k ∈ md ∧ m k = SOME (m' k)) ∧
    read_bytearray p n m = SOME ba ⇒
    bytes_in_memory p ba m' md -/
theorem read_bytearray_IMP_bytes_in_memory_WORD_LOWER {α : Type} [Nonempty α] (p : word α) (n : Nat) (m : word α → Option (word (Fin 8))) (ba : List (word (Fin 8))) (m' : word α → word (Fin 8)) (md : word α → Prop) :
    n = LENGTH ba ∧
        w2n p + n < dimword α ∧
          (∀ (k : word α), word_ls p k ∧ word_lo k (word_add p (n2w n)) → IN k md ∧ m k = some (m' k)) ∧
            read_bytearray p n m = some ba →
      bytes_in_memory p ba m' md := by replayed

/- HOL4: ∀bs a m. bytes_in_memory a bs m md ⇒ asm_write_bytearray a bs m = m -/
theorem bytes_in_memory_IMP_asm_write_bytearray {α : Type} [Nonempty α] (md : word α → Prop) (bs : List (word (Fin 8))) (a : word α) (m : word α → word (Fin 8)) :
    bytes_in_memory a bs m md → asm_write_bytearray a bs m = m := by replayed

/- HOL4: 8 ≤ dimindex (:α) ⇒
  ∀p ls m.
    m = IMAGE (λk. (p + n2w k * bytes_in_word,ls❲k❳)) (count (LENGTH ls)) ∧
    w2n p + LENGTH ls * w2n bytes_in_word < dimword (:α) ⇒
    word_list p ls m -/
theorem IMP_word_list {α β : Type} [Nonempty α] [Nonempty β] :
    8 ≤ dimindex α →
      ∀ (p : word α) (ls : List β) (m : word α × β → Prop),
        m = IMAGE (fun k => (word_add p (word_mul (n2w k) bytes_in_word), EL k ls)) (count (LENGTH ls)) ∧
            w2n p + LENGTH ls * w2n (bytes_in_word : word α) < dimword α →
          word_list p ls m := by replayed

/- HOL4: asm_step c s1 i s2 ∧ target_configured s1 mc ⇒ target_configured s2 mc -/
theorem asm_step_target_configured {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (c : asm_config) (s1 : asm_state α) (i : asm) (s2 : asm_state α) (mc : machine_config α β γ) :
    asm_step c s1 i s2 ∧ target_configured s1 mc → target_configured s2 mc := by replayed

/- HOL4: (λs1 s2. ∃i. asm_step c s1 i s2)꙳ s1 s2 ∧ target_configured s1 mc ⇒ target_configured s2 mc -/
theorem RTC_asm_step_target_configured {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (c : asm_config) (s1 : asm_state α) (s2 : asm_state α) (mc : machine_config α β γ) :
    RTC (fun s1 s2 => ∃ i, asm_step c s1 i s2) s1 s2 ∧ target_configured s1 mc → target_configured s2 mc := by replayed

/- HOL4: Decode (let v = (31 >< 2) ms.PC @@ 0w in ms.MEM (v + 3w) @@ ms.MEM (v + 2w) @@ ms.MEM (v + 1w) @@ ms.MEM (v + 0w)) ≠
  Interrupt ⇒
  (Next ms).io_events = ms.io_events -/
theorem ag32_io_events_unchanged (ms : ag32_state) :
    ¬Decode
            (let v :=
              (word_concat (word_extract 31 2 (ag32_state.PC ms) : word (Fin 30)) (n2w 0 : word (Fin 2)) : word (Fin 32));
            word_concat (ag32_state.MEM ms (word_add v (n2w 3)))
              (word_concat (ag32_state.MEM ms (word_add v (n2w 2)))
                  (word_concat (ag32_state.MEM ms (word_add v (n2w 1))) (ag32_state.MEM ms (word_add v (n2w 0))) :
                    word (Fin 16)) :
                word (Fin 24))) =
          instruction.Interrupt →
      ag32_state.io_events (Next ms) = ag32_state.io_events ms := by replayed

/- HOL4: 4 * k < LENGTH (ag32_enc istr) ⇒
  (let bs = DROP (4 * k) (ag32_enc istr) in Decode (bs❲3❳ @@ bs❲2❳ @@ bs❲1❳ @@ bs❲0❳) ≠ Interrupt) -/
theorem ag32_enc_not_Interrupt (k : Nat) (istr : asm) :
    (4 : Nat) * k < LENGTH (ag32_enc istr) →
      let bs := DROP ((4 : Nat) * k) (ag32_enc istr);
      ¬Decode
            (word_concat (EL 3 bs)
              (word_concat (EL 2 bs) (word_concat (EL 1 bs) (EL 0 bs) : word (Fin 16)) : word (Fin 24))) =
          instruction.Interrupt := by replayed

/- HOL4: target_state_rel ag32_target s1 ms ∧ (λs1 s2. ∃i. asm_step ag32_config s1 i s2)꙳ s1 s2 ⇒
  ∃n. target_state_rel ag32_target s2 (FUNPOW Next n ms) ∧ (FUNPOW Next n ms).io_events = ms.io_events ∧
      ∀x. x ∉ s1.mem_domain ⇒ (FUNPOW Next n ms).MEM x = ms.MEM x -/
theorem RTC_asm_step_ag32_target_state_rel_io_events (s1 : asm_state (Fin 32)) (ms : ag32_state) (s2 : asm_state (Fin 32)) :
    target_state_rel ag32_target s1 ms ∧ RTC (fun s1 s2 => ∃ i, asm_step ag32_config s1 i s2) s1 s2 →
      ∃ n,
        target_state_rel ag32_target s2 (FUNPOW Next n ms) ∧
          ag32_state.io_events (FUNPOW Next n ms) = ag32_state.io_events ms ∧
            ∀ (x : word (Fin 32)),
              ¬IN x (asm_state.mem_domain s1) → ag32_state.MEM (FUNPOW Next n ms) x = ag32_state.MEM ms x := by replayed

/- HOL4: ∀n a xs. read_bytearray a n (λa. if a ∈ md then SOME (m a) else NONE) = SOME xs ⇒ ∀i. i < n ⇒ a + n2w i ∈ md -/
theorem read_bytearray_IMP_domain {α β : Type} [Nonempty α] [Nonempty β] (md : word α → Prop) (m : word α → β) (n : Nat) (a : word α) (xs : List β) :
    (read_bytearray a n fun a => if IN a md then some (m a) else none) = some xs →
      ∀ (i : Nat), i < n → IN (word_add a (n2w i)) md := by replayed

/- HOL4: ∀i. LENGTH (ag32_enc i) * LENGTH (startup_asm_code n cl bl) ≤ startup_code_size -/
theorem startup_asm_code_small_enough (n : Nat) (cl : Nat) (bl : Nat) (i : asm) :
    LENGTH (ag32_enc i) * LENGTH (startup_asm_code n cl bl) ≤ startup_code_size := by replayed

/- HOL4: is_ag32_init_state m ms ⇒ target_state_rel ag32_target (ag32_init_asm_state m md) ms -/
theorem target_state_rel_ag32_init (m : word (Fin 32) → word (Fin 8)) (ms : ag32_state) (md : word (Fin 32) → Prop) :
    is_ag32_init_state m ms → target_state_rel ag32_target (ag32_init_asm_state m md) ms := by replayed

/- HOL4: wfFS (stdin_fs inp) -/
theorem wfFS_stdin_fs (inp : List char) : wfFS (stdin_fs inp) := by replayed

/- HOL4: STD_streams (stdin_fs inp) -/
theorem STD_streams_stdin_fs (inp : List char) : STD_streams (stdin_fs inp) := by replayed

/- HOL4: no_ext nm st conf bs = Oracle_final FFI_failed -/
theorem no_ext_apply {α : Type} [Nonempty α] (nm : ffiname) (st : List mlstring × IO_fs) (conf : List (word (Fin 8))) (bs : List (word (Fin 8))) :
    (no_ext nm st conf bs : oracle_result α) = Oracle_final FFI_failed := by replayed

/- HOL4: ∀ls cls fs cls' fs' fnm. extract_fs_with_numchars no_ext (cls,fs) ls = SOME (cls',fs') ∧ inFS_fname fs fnm ⇒ inFS_fname fs' fnm -/
theorem extract_fs_with_numchars_keeps_files (ls : List io_event) (cls : List mlstring) (fs : IO_fs) (cls' : List mlstring) (fs' : IO_fs) (fnm : mlstring) :
    extract_fs_with_numchars no_ext (cls, fs) ls = some (cls', fs') ∧ inFS_fname fs fnm → inFS_fname fs' fnm := by replayed

/- HOL4: ∀ls fs fs' off off' out rest.
    extract_fs no_ext (cls,fs) ls = SOME fs' ∧ fs.numchars = rpt_el output_buffer_size ∧
    ALOOKUP fs.infds fd = SOME (UStream nam,WriteMode,STRLEN out) ∧ ALOOKUP fs.inode_tbl (UStream nam) = SOME out ∧
    (∀ino. ALOOKUP fs.inode_tbl (File ino) = NONE) ∧ (∀fd fnm md off. ALOOKUP fs'.infds fd ≠ SOME (File fnm,md,off)) ∧
    (∀fd1 nm md1 off1 fd2 md2 off2.
       ALOOKUP fs'.infds fd1 = SOME (UStream nm,md1,off1) ∧ ALOOKUP fs'.infds fd2 = SOME (UStream nm,md2,off2) ⇒
       fd1 = fd2) ∧ (∀x. x ≠ fd ⇒ OPTREL (inv_image $= FST) (ALOOKUP fs'.infds x) (ALOOKUP fs.infds x)) ∧
    (∀fnm. inFS_fname fs' fnm ⇔ inFS_fname fs fnm) ∧
    ALOOKUP fs'.infds fd = SOME (UStream nam,WriteMode,STRLEN out + STRLEN rest) ∧
    ALOOKUP fs'.inode_tbl (UStream nam) = SOME (STRCAT out rest) ⇒
    extract_writes fd (MAP get_output_io_event ls) = rest -/
theorem extract_fs_extract_writes {α β : Type} [Nonempty α] [Nonempty β] (cls : List mlstring) (fd : Nat) (nam : mlstring) (ls : List io_event) (fs : IO_fs) (fs' : IO_fs) (off : α) (off' : β) (out : List char) (rest : List char) :
    extract_fs no_ext (cls, fs) ls = some fs' ∧
        IO_fs.numchars fs = LGENLIST (K output_buffer_size) none ∧
          ALOOKUP (IO_fs.infds fs) fd = some (UStream nam, WriteMode, LENGTH out) ∧
            ALOOKUP (IO_fs.inode_tbl fs) (UStream nam) = some out ∧
              (∀ (ino : mlstring), ALOOKUP (IO_fs.inode_tbl fs) (File ino) = none) ∧
                (∀ (fd : Nat) (fnm : mlstring) (md : mode) (off : Nat),
                    ¬ALOOKUP (IO_fs.infds fs') fd = some (File fnm, md, off)) ∧
                  (∀ (fd1 : Nat) (nm : mlstring) (md1 : mode) (off1 fd2 : Nat) (md2 : mode) (off2 : Nat),
                      ALOOKUP (IO_fs.infds fs') fd1 = some (UStream nm, md1, off1) ∧
                          ALOOKUP (IO_fs.infds fs') fd2 = some (UStream nm, md2, off2) →
                        fd1 = fd2) ∧
                    (∀ (x : Nat),
                        ¬x = fd →
                          OPTREL (inv_image Eq Prod.fst) (ALOOKUP (IO_fs.infds fs') x) (ALOOKUP (IO_fs.infds fs) x)) ∧
                      (∀ (fnm : mlstring), inFS_fname fs' fnm = inFS_fname fs fnm) ∧
                        ALOOKUP (IO_fs.infds fs') fd = some (UStream nam, WriteMode, LENGTH out + LENGTH rest) ∧
                          ALOOKUP (IO_fs.inode_tbl fs') (UStream nam) = some (APPEND out rest) →
      extract_writes fd (MAP get_output_io_event ls) = rest := by replayed

/- HOL4: bytes_in_memory (s.R 1w) conf s.MEM md ∧ bytes_in_memory (s.R 3w) bytes s.MEM md ∧
  Abbrev (md = ag32_prog_addresses (LENGTH ffi_names) lc ld) ∧ LENGTH ffi_names ≤ LENGTH FFI_codes ∧
  code_start_offset (LENGTH ffi_names) + lc + 4 * ld < memory_size ∧ w2n (s.R 2w) = LENGTH conf ∧
  w2n (s.R 4w) = LENGTH bytes ∧ w2n (s.R 3w) + LENGTH bytes < dimword (:32) ∧ INDEX_OF «write» ffi_names = SOME index ∧
  ffi_write conf bytes fs = SOME (FFIreturn new_bytes fs') ∧ ag32_fs_ok fs ∧
  s.PC = n2w (ffi_code_start_offset + THE (ALOOKUP ffi_entrypoints «write»)) ⇒
  ag32_ffi_write s = ag32_ffi_interfer ffi_names md (index,new_bytes,s) -/
theorem ag32_ffi_write_thm (s : ag32_state) (conf : List (word (Fin 8))) (md : word (Fin 32) → Prop) (bytes : List (word (Fin 8))) (ffi_names : List mlstring) (lc : Nat) (ld : Nat) (index : Nat) (fs : IO_fs) (new_bytes : List (word (Fin 8))) (fs' : IO_fs) :
    bytes_in_memory (ag32_state.R s (n2w 1)) conf (ag32_state.MEM s) md ∧
        bytes_in_memory (ag32_state.R s (n2w 3)) bytes (ag32_state.MEM s) md ∧
          Abbrev (md = ag32_prog_addresses (LENGTH ffi_names) lc ld) ∧
            LENGTH ffi_names ≤ LENGTH FFI_codes ∧
              code_start_offset (LENGTH ffi_names) + lc + 4 * ld < memory_size ∧
                w2n (ag32_state.R s (n2w 2)) = LENGTH conf ∧
                  w2n (ag32_state.R s (n2w 4)) = LENGTH bytes ∧
                    w2n (ag32_state.R s (n2w 3)) + LENGTH bytes < dimword (Fin 32) ∧
                      INDEX_OF (implode (lit "write")) ffi_names = some index ∧
                        ffi_write conf bytes fs = some (FFIreturn new_bytes fs') ∧
                          ag32_fs_ok fs ∧
                            ag32_state.PC s =
                              n2w (ffi_code_start_offset + THE (ALOOKUP ffi_entrypoints (implode (lit "write")))) →
      ag32_ffi_write s = ag32_ffi_interfer ffi_names md (index, new_bytes, s) := by replayed

/- HOL4: bytes_in_memory (s.R 1w) conf s.MEM md ∧ bytes_in_memory (s.R 3w) bytes s.MEM md ∧
  Abbrev (md = ag32_prog_addresses (LENGTH ffi_names) lc ld) ∧ LENGTH ffi_names ≤ LENGTH FFI_codes ∧
  code_start_offset (LENGTH ffi_names) + lc + 4 * ld < memory_size ∧ w2n (s.R 2w) = LENGTH conf ∧
  w2n (s.R 4w) = LENGTH bytes ∧ w2n (s.R 3w) + LENGTH bytes < dimword (:32) ∧ INDEX_OF «read» ffi_names = SOME index ∧
  ffi_read conf bytes fs = SOME (FFIreturn new_bytes fs') ∧ ag32_fs_ok fs ∧ ag32_stdin_implemented fs s.MEM ∧
  s.PC = n2w (ffi_code_start_offset + THE (ALOOKUP ffi_entrypoints «read»)) ⇒
  ag32_ffi_read s = ag32_ffi_interfer ffi_names md (index,new_bytes,s) -/
theorem ag32_ffi_read_thm (s : ag32_state) (conf : List (word (Fin 8))) (md : word (Fin 32) → Prop) (bytes : List (word (Fin 8))) (ffi_names : List mlstring) (lc : Nat) (ld : Nat) (index : Nat) (fs : IO_fs) (new_bytes : List (word (Fin 8))) (fs' : IO_fs) :
    bytes_in_memory (ag32_state.R s (n2w 1)) conf (ag32_state.MEM s) md ∧
        bytes_in_memory (ag32_state.R s (n2w 3)) bytes (ag32_state.MEM s) md ∧
          Abbrev (md = ag32_prog_addresses (LENGTH ffi_names) lc ld) ∧
            LENGTH ffi_names ≤ LENGTH FFI_codes ∧
              code_start_offset (LENGTH ffi_names) + lc + 4 * ld < memory_size ∧
                w2n (ag32_state.R s (n2w 2)) = LENGTH conf ∧
                  w2n (ag32_state.R s (n2w 4)) = LENGTH bytes ∧
                    w2n (ag32_state.R s (n2w 3)) + LENGTH bytes < dimword (Fin 32) ∧
                      INDEX_OF (implode (lit "read")) ffi_names = some index ∧
                        ffi_read conf bytes fs = some (FFIreturn new_bytes fs') ∧
                          ag32_fs_ok fs ∧
                            ag32_stdin_implemented fs (ag32_state.MEM s) ∧
                              ag32_state.PC s =
                                n2w (ffi_code_start_offset + THE (ALOOKUP ffi_entrypoints (implode (lit "read")))) →
      ag32_ffi_read s = ag32_ffi_interfer ffi_names md (index, new_bytes, s) := by replayed

/- HOL4: bytes_in_memory (s.R 1w) conf s.MEM md ∧ bytes_in_memory (s.R 3w) bytes s.MEM md ∧
  Abbrev (md = ag32_prog_addresses (LENGTH ffi_names) lc ld) ∧ LENGTH ffi_names ≤ LENGTH FFI_codes ∧
  code_start_offset (LENGTH ffi_names) + lc + 4 * ld < memory_size ∧ w2n (s.R 2w) = LENGTH conf ∧
  w2n (s.R 4w) = LENGTH bytes ∧ w2n (s.R 3w) + LENGTH bytes < dimword (:32) ∧
  INDEX_OF «get_arg_count» ffi_names = SOME index ∧ ffi_get_arg_count conf bytes cl = SOME (FFIreturn new_bytes cl') ∧
  ag32_cline_implemented cl s.MEM ∧ s.PC = n2w (ffi_code_start_offset + THE (ALOOKUP ffi_entrypoints «get_arg_count»)) ⇒
  ag32_ffi_get_arg_count s = ag32_ffi_interfer ffi_names md (index,new_bytes,s) -/
theorem ag32_ffi_get_arg_count_thm (s : ag32_state) (conf : List (word (Fin 8))) (md : word (Fin 32) → Prop) (bytes : List (word (Fin 8))) (ffi_names : List mlstring) (lc : Nat) (ld : Nat) (index : Nat) (cl : List mlstring) (new_bytes : List (word (Fin 8))) (cl' : List mlstring) :
    bytes_in_memory (ag32_state.R s (n2w 1)) conf (ag32_state.MEM s) md ∧
        bytes_in_memory (ag32_state.R s (n2w 3)) bytes (ag32_state.MEM s) md ∧
          Abbrev (md = ag32_prog_addresses (LENGTH ffi_names) lc ld) ∧
            LENGTH ffi_names ≤ LENGTH FFI_codes ∧
              code_start_offset (LENGTH ffi_names) + lc + 4 * ld < memory_size ∧
                w2n (ag32_state.R s (n2w 2)) = LENGTH conf ∧
                  w2n (ag32_state.R s (n2w 4)) = LENGTH bytes ∧
                    w2n (ag32_state.R s (n2w 3)) + LENGTH bytes < dimword (Fin 32) ∧
                      INDEX_OF (implode (lit "get_arg_count")) ffi_names = some index ∧
                        ffi_get_arg_count conf bytes cl = some (FFIreturn new_bytes cl') ∧
                          ag32_cline_implemented cl (ag32_state.MEM s) ∧
                            ag32_state.PC s =
                              n2w
                                (ffi_code_start_offset + THE (ALOOKUP ffi_entrypoints (implode (lit "get_arg_count")))) →
      ag32_ffi_get_arg_count s = ag32_ffi_interfer ffi_names md (index, new_bytes, s) := by replayed

/- HOL4: ∀cl i a.
    bytes_in_memory a (FLAT (MAP (SNOC 0w) cl)) m md ∧ i < LENGTH cl ∧ EVERY (EVERY (λy. 0w ≠ y)) cl ⇒
    get_mem_arg m a i = (a + n2w (SUM (MAP LENGTH (TAKE (i + 1) cl)) + i),cl❲i❳) -/
theorem get_mem_arg_thm (m : word (Fin 32) → word (Fin 8)) (md : word (Fin 32) → Prop) (cl : List (List (word (Fin 8)))) (i : Nat) (a : word (Fin 32)) :
    bytes_in_memory a (FLAT (MAP (SNOC (n2w 0)) cl)) m md ∧ i < LENGTH cl ∧ EVERY (EVERY fun y => ¬n2w 0 = y) cl →
      get_mem_arg m a i = (word_add a (n2w (SUM (MAP LENGTH (TAKE (i + 1) cl)) + i)), EL i cl) := by replayed

/- HOL4: bytes_in_memory (s.R 1w) conf s.MEM md ∧ bytes_in_memory (s.R 3w) bytes s.MEM md ∧
  Abbrev (md = ag32_prog_addresses (LENGTH ffi_names) lc ld) ∧ LENGTH ffi_names ≤ LENGTH FFI_codes ∧
  code_start_offset (LENGTH ffi_names) + lc + 4 * ld < memory_size ∧ w2n (s.R 2w) = LENGTH conf ∧
  w2n (s.R 4w) = LENGTH bytes ∧ w2n (s.R 3w) + LENGTH bytes < dimword (:32) ∧
  INDEX_OF «get_arg_length» ffi_names = SOME index ∧ ffi_get_arg_length conf bytes cl = SOME (FFIreturn new_bytes cl') ∧
  ag32_cline_implemented cl s.MEM ∧ s.PC = n2w (ffi_code_start_offset + THE (ALOOKUP ffi_entrypoints «get_arg_length»)) ⇒
  ag32_ffi_get_arg_length s = ag32_ffi_interfer ffi_names md (index,new_bytes,s) -/
theorem ag32_ffi_get_arg_length_thm (s : ag32_state) (conf : List (word (Fin 8))) (md : word (Fin 32) → Prop) (bytes : List (word (Fin 8))) (ffi_names : List mlstring) (lc : Nat) (ld : Nat) (index : Nat) (cl : List mlstring) (new_bytes : List (word (Fin 8))) (cl' : List mlstring) :
    bytes_in_memory (ag32_state.R s (n2w 1)) conf (ag32_state.MEM s) md ∧
        bytes_in_memory (ag32_state.R s (n2w 3)) bytes (ag32_state.MEM s) md ∧
          Abbrev (md = ag32_prog_addresses (LENGTH ffi_names) lc ld) ∧
            LENGTH ffi_names ≤ LENGTH FFI_codes ∧
              code_start_offset (LENGTH ffi_names) + lc + 4 * ld < memory_size ∧
                w2n (ag32_state.R s (n2w 2)) = LENGTH conf ∧
                  w2n (ag32_state.R s (n2w 4)) = LENGTH bytes ∧
                    w2n (ag32_state.R s (n2w 3)) + LENGTH bytes < dimword (Fin 32) ∧
                      INDEX_OF (implode (lit "get_arg_length")) ffi_names = some index ∧
                        ffi_get_arg_length conf bytes cl = some (FFIreturn new_bytes cl') ∧
                          ag32_cline_implemented cl (ag32_state.MEM s) ∧
                            ag32_state.PC s =
                              n2w
                                (ffi_code_start_offset + THE (ALOOKUP ffi_entrypoints (implode (lit "get_arg_length")))) →
      ag32_ffi_get_arg_length s = ag32_ffi_interfer ffi_names md (index, new_bytes, s) := by replayed

/- HOL4: bytes_in_memory (s.R 1w) conf s.MEM md ∧ bytes_in_memory (s.R 3w) bytes s.MEM md ∧
  Abbrev (md = ag32_prog_addresses (LENGTH ffi_names) lc ld) ∧ LENGTH ffi_names ≤ LENGTH FFI_codes ∧
  code_start_offset (LENGTH ffi_names) + lc + 4 * ld < memory_size ∧ w2n (s.R 2w) = LENGTH conf ∧
  w2n (s.R 4w) = LENGTH bytes ∧ w2n (s.R 3w) + LENGTH bytes < dimword (:32) ∧
  INDEX_OF «get_arg» ffi_names = SOME index ∧ ffi_get_arg conf bytes cl = SOME (FFIreturn new_bytes cl') ∧
  ag32_cline_implemented cl s.MEM ∧ s.PC = n2w (ffi_code_start_offset + THE (ALOOKUP ffi_entrypoints «get_arg»)) ⇒
  ag32_ffi_get_arg s = ag32_ffi_interfer ffi_names md (index,new_bytes,s) -/
theorem ag32_ffi_get_arg_thm (s : ag32_state) (conf : List (word (Fin 8))) (md : word (Fin 32) → Prop) (bytes : List (word (Fin 8))) (ffi_names : List mlstring) (lc : Nat) (ld : Nat) (index : Nat) (cl : List mlstring) (new_bytes : List (word (Fin 8))) (cl' : List mlstring) :
    bytes_in_memory (ag32_state.R s (n2w 1)) conf (ag32_state.MEM s) md ∧
        bytes_in_memory (ag32_state.R s (n2w 3)) bytes (ag32_state.MEM s) md ∧
          Abbrev (md = ag32_prog_addresses (LENGTH ffi_names) lc ld) ∧
            LENGTH ffi_names ≤ LENGTH FFI_codes ∧
              code_start_offset (LENGTH ffi_names) + lc + 4 * ld < memory_size ∧
                w2n (ag32_state.R s (n2w 2)) = LENGTH conf ∧
                  w2n (ag32_state.R s (n2w 4)) = LENGTH bytes ∧
                    w2n (ag32_state.R s (n2w 3)) + LENGTH bytes < dimword (Fin 32) ∧
                      INDEX_OF (implode (lit "get_arg")) ffi_names = some index ∧
                        ffi_get_arg conf bytes cl = some (FFIreturn new_bytes cl') ∧
                          ag32_cline_implemented cl (ag32_state.MEM s) ∧
                            ag32_state.PC s =
                              n2w (ffi_code_start_offset + THE (ALOOKUP ffi_entrypoints (implode (lit "get_arg")))) →
      ag32_ffi_get_arg s = ag32_ffi_interfer ffi_names md (index, new_bytes, s) := by replayed

/- HOL4: bytes_in_memory (s.R 1w) conf s.MEM md ∧ bytes_in_memory (s.R 3w) bytes s.MEM md ∧
  Abbrev (md = ag32_prog_addresses (LENGTH ffi_names) lc ld) ∧ LENGTH ffi_names ≤ LENGTH FFI_codes ∧
  code_start_offset (LENGTH ffi_names) + lc + 4 * ld < memory_size ∧ w2n (s.R 2w) = LENGTH conf ∧
  w2n (s.R 4w) = LENGTH bytes ∧ w2n (s.R 3w) + LENGTH bytes < dimword (:32) ∧
  INDEX_OF «open_in» ffi_names = SOME index ∧ ffi_open_in conf bytes fs = SOME (FFIreturn new_bytes fs') ∧
  ag32_fs_ok fs ∧ s.PC = n2w (ffi_code_start_offset + THE (ALOOKUP ffi_entrypoints «open_in»)) ⇒
  ag32_ffi_open_in s = ag32_ffi_interfer ffi_names md (index,new_bytes,s) -/
theorem ag32_ffi_open_in_thm (s : ag32_state) (conf : List (word (Fin 8))) (md : word (Fin 32) → Prop) (bytes : List (word (Fin 8))) (ffi_names : List mlstring) (lc : Nat) (ld : Nat) (index : Nat) (fs : IO_fs) (new_bytes : List (word (Fin 8))) (fs' : IO_fs) :
    bytes_in_memory (ag32_state.R s (n2w 1)) conf (ag32_state.MEM s) md ∧
        bytes_in_memory (ag32_state.R s (n2w 3)) bytes (ag32_state.MEM s) md ∧
          Abbrev (md = ag32_prog_addresses (LENGTH ffi_names) lc ld) ∧
            LENGTH ffi_names ≤ LENGTH FFI_codes ∧
              code_start_offset (LENGTH ffi_names) + lc + 4 * ld < memory_size ∧
                w2n (ag32_state.R s (n2w 2)) = LENGTH conf ∧
                  w2n (ag32_state.R s (n2w 4)) = LENGTH bytes ∧
                    w2n (ag32_state.R s (n2w 3)) + LENGTH bytes < dimword (Fin 32) ∧
                      INDEX_OF (implode (lit "open_in")) ffi_names = some index ∧
                        ffi_open_in conf bytes fs = some (FFIreturn new_bytes fs') ∧
                          ag32_fs_ok fs ∧
                            ag32_state.PC s =
                              n2w (ffi_code_start_offset + THE (ALOOKUP ffi_entrypoints (implode (lit "open_in")))) →
      ag32_ffi_open_in s = ag32_ffi_interfer ffi_names md (index, new_bytes, s) := by replayed

/- HOL4: bytes_in_memory (s.R 1w) conf s.MEM md ∧ bytes_in_memory (s.R 3w) bytes s.MEM md ∧
  Abbrev (md = ag32_prog_addresses (LENGTH ffi_names) lc ld) ∧ LENGTH ffi_names ≤ LENGTH FFI_codes ∧
  code_start_offset (LENGTH ffi_names) + lc + 4 * ld < memory_size ∧ w2n (s.R 2w) = LENGTH conf ∧
  w2n (s.R 4w) = LENGTH bytes ∧ w2n (s.R 3w) + LENGTH bytes < dimword (:32) ∧
  INDEX_OF «open_out» ffi_names = SOME index ∧ ffi_open_out conf bytes fs = SOME (FFIreturn new_bytes fs') ∧
  ag32_fs_ok fs ∧ s.PC = n2w (ffi_code_start_offset + THE (ALOOKUP ffi_entrypoints «open_out»)) ⇒
  ag32_ffi_open_out s = ag32_ffi_interfer ffi_names md (index,new_bytes,s) -/
theorem ag32_ffi_open_out_thm (s : ag32_state) (conf : List (word (Fin 8))) (md : word (Fin 32) → Prop) (bytes : List (word (Fin 8))) (ffi_names : List mlstring) (lc : Nat) (ld : Nat) (index : Nat) (fs : IO_fs) (new_bytes : List (word (Fin 8))) (fs' : IO_fs) :
    bytes_in_memory (ag32_state.R s (n2w 1)) conf (ag32_state.MEM s) md ∧
        bytes_in_memory (ag32_state.R s (n2w 3)) bytes (ag32_state.MEM s) md ∧
          Abbrev (md = ag32_prog_addresses (LENGTH ffi_names) lc ld) ∧
            LENGTH ffi_names ≤ LENGTH FFI_codes ∧
              code_start_offset (LENGTH ffi_names) + lc + 4 * ld < memory_size ∧
                w2n (ag32_state.R s (n2w 2)) = LENGTH conf ∧
                  w2n (ag32_state.R s (n2w 4)) = LENGTH bytes ∧
                    w2n (ag32_state.R s (n2w 3)) + LENGTH bytes < dimword (Fin 32) ∧
                      INDEX_OF (implode (lit "open_out")) ffi_names = some index ∧
                        ffi_open_out conf bytes fs = some (FFIreturn new_bytes fs') ∧
                          ag32_fs_ok fs ∧
                            ag32_state.PC s =
                              n2w (ffi_code_start_offset + THE (ALOOKUP ffi_entrypoints (implode (lit "open_out")))) →
      ag32_ffi_open_out s = ag32_ffi_interfer ffi_names md (index, new_bytes, s) := by replayed

/- HOL4: bytes_in_memory (s.R 1w) conf s.MEM md ∧ bytes_in_memory (s.R 3w) bytes s.MEM md ∧
  Abbrev (md = ag32_prog_addresses (LENGTH ffi_names) lc ld) ∧ LENGTH ffi_names ≤ LENGTH FFI_codes ∧
  code_start_offset (LENGTH ffi_names) + lc + 4 * ld < memory_size ∧ w2n (s.R 2w) = LENGTH conf ∧
  w2n (s.R 4w) = LENGTH bytes ∧ w2n (s.R 3w) + LENGTH bytes < dimword (:32) ∧ INDEX_OF «close» ffi_names = SOME index ∧
  ffi_close conf bytes fs = SOME (FFIreturn new_bytes fs') ∧ ag32_fs_ok fs ∧
  s.PC = n2w (ffi_code_start_offset + THE (ALOOKUP ffi_entrypoints «close»)) ⇒
  ag32_ffi_close s = ag32_ffi_interfer ffi_names md (index,new_bytes,s) -/
theorem ag32_ffi_close_thm (s : ag32_state) (conf : List (word (Fin 8))) (md : word (Fin 32) → Prop) (bytes : List (word (Fin 8))) (ffi_names : List mlstring) (lc : Nat) (ld : Nat) (index : Nat) (fs : IO_fs) (new_bytes : List (word (Fin 8))) (fs' : IO_fs) :
    bytes_in_memory (ag32_state.R s (n2w 1)) conf (ag32_state.MEM s) md ∧
        bytes_in_memory (ag32_state.R s (n2w 3)) bytes (ag32_state.MEM s) md ∧
          Abbrev (md = ag32_prog_addresses (LENGTH ffi_names) lc ld) ∧
            LENGTH ffi_names ≤ LENGTH FFI_codes ∧
              code_start_offset (LENGTH ffi_names) + lc + 4 * ld < memory_size ∧
                w2n (ag32_state.R s (n2w 2)) = LENGTH conf ∧
                  w2n (ag32_state.R s (n2w 4)) = LENGTH bytes ∧
                    w2n (ag32_state.R s (n2w 3)) + LENGTH bytes < dimword (Fin 32) ∧
                      INDEX_OF (implode (lit "close")) ffi_names = some index ∧
                        ffi_close conf bytes fs = some (FFIreturn new_bytes fs') ∧
                          ag32_fs_ok fs ∧
                            ag32_state.PC s =
                              n2w (ffi_code_start_offset + THE (ALOOKUP ffi_entrypoints (implode (lit "close")))) →
      ag32_ffi_close s = ag32_ffi_interfer ffi_names md (index, new_bytes, s) := by replayed

/- HOL4: bytes_in_memory (s.R 1w) conf s.MEM md ∧ bytes_in_memory (s.R 3w) bytes s.MEM md ∧
  Abbrev (md = ag32_prog_addresses (LENGTH ffi_names) lc ld) ∧ LENGTH ffi_names ≤ LENGTH FFI_codes ∧
  code_start_offset (LENGTH ffi_names) + lc + 4 * ld < memory_size ∧ w2n (s.R 2w) = LENGTH conf ∧
  w2n (s.R 4w) = LENGTH bytes ∧ w2n (s.R 3w) + LENGTH bytes < dimword (:32) ∧ INDEX_OF «» ffi_names = SOME index ∧
  s.PC = n2w (ffi_code_start_offset + THE (ALOOKUP ffi_entrypoints «»)) ⇒
  ag32_ffi_ s = ag32_ffi_interfer ffi_names md (index,bytes,s) -/
theorem ag32_ffi__thm (s : ag32_state) (conf : List (word (Fin 8))) (md : word (Fin 32) → Prop) (bytes : List (word (Fin 8))) (ffi_names : List mlstring) (lc : Nat) (ld : Nat) (index : Nat) :
    bytes_in_memory (ag32_state.R s (n2w 1)) conf (ag32_state.MEM s) md ∧
        bytes_in_memory (ag32_state.R s (n2w 3)) bytes (ag32_state.MEM s) md ∧
          Abbrev (md = ag32_prog_addresses (LENGTH ffi_names) lc ld) ∧
            LENGTH ffi_names ≤ LENGTH FFI_codes ∧
              code_start_offset (LENGTH ffi_names) + lc + 4 * ld < memory_size ∧
                w2n (ag32_state.R s (n2w 2)) = LENGTH conf ∧
                  w2n (ag32_state.R s (n2w 4)) = LENGTH bytes ∧
                    w2n (ag32_state.R s (n2w 3)) + LENGTH bytes < dimword (Fin 32) ∧
                      INDEX_OF (implode []) ffi_names = some index ∧
                        ag32_state.PC s = n2w (ffi_code_start_offset + THE (ALOOKUP ffi_entrypoints (implode []))) →
      ag32_ffi_ s = ag32_ffi_interfer ffi_names md (index, bytes, s) := by replayed

/- HOL4: ag32_fs_ok (stdin_fs inp) -/
theorem ag32_fs_ok_stdin_fs (inp : List char) : ag32_fs_ok (stdin_fs inp) := by replayed

/- HOL4: ffi_write conf bytes fs = SOME (FFIreturn new_bytes fs') ∧
  m (n2w (ffi_code_start_offset − 1)) = n2w (THE (ALOOKUP FFI_codes «write»)) ∧ ag32_fs_ok fs ⇒
  get_ag32_io_event (ag32_ffi_mem_update «write» conf bytes new_bytes m) =
  get_output_io_event (IO_event (ExtCall «write») conf (ZIP (bytes,new_bytes))) -/
theorem ag32_ffi_rel_write_mem_update (conf : List (word (Fin 8))) (bytes : List (word (Fin 8))) (fs : IO_fs) (new_bytes : List (word (Fin 8))) (fs' : IO_fs) (m : word (Fin 32) → word (Fin 8)) :
    ffi_write conf bytes fs = some (FFIreturn new_bytes fs') ∧
        m (n2w (ffi_code_start_offset - 1)) = n2w (THE (ALOOKUP FFI_codes (implode (lit "write")))) ∧ ag32_fs_ok fs →
      get_ag32_io_event (ag32_ffi_mem_update (implode (lit "write")) conf bytes new_bytes m) =
        get_output_io_event (IO_event (ExtCall (implode (lit "write"))) conf (ZIP (bytes, new_bytes))) := by replayed

/- HOL4: ffi_write conf bytes fs = SOME (FFIreturn bytes' fs') ∧ ag32_fs_ok fs ⇒ ag32_fs_ok fs' -/
theorem ag32_fs_ok_ffi_write (conf : List (word (Fin 8))) (bytes : List (word (Fin 8))) (fs : IO_fs) (bytes' : List (word (Fin 8))) (fs' : IO_fs) :
    ffi_write conf bytes fs = some (FFIreturn bytes' fs') ∧ ag32_fs_ok fs → ag32_fs_ok fs' := by replayed

/- HOL4: STD_streams fs ∧ ag32_stdin_implemented fs m ∧ ffi_write conf bytes fs = SOME (FFIreturn bytes' fs') ∧
  w2n (ms.R 3w) + LENGTH bytes' < 4294967296 ∧ n2w heap_start_offset ≤₊ ms.R 3w ⇒
  ag32_stdin_implemented fs'
    (ag32_ffi_mem_update «write» conf bytes bytes'
       (asm_write_bytearray (ms.R 3w) bytes' m⦇n2w (ffi_code_start_offset − 1) ↦ n2w (THE (ALOOKUP FFI_codes «write»))⦈)) -/
theorem ag32_stdin_implemented_ffi_write (fs : IO_fs) (m : word (Fin 32) → word (Fin 8)) (conf : List (word (Fin 8))) (bytes : List (word (Fin 8))) (bytes' : List (word (Fin 8))) (fs' : IO_fs) (ms : ag32_state) :
    STD_streams fs ∧
        ag32_stdin_implemented fs m ∧
          ffi_write conf bytes fs = some (FFIreturn bytes' fs') ∧
            w2n (ag32_state.R ms (n2w 3)) + LENGTH bytes' < 4294967296 ∧
              word_ls (n2w heap_start_offset) (ag32_state.R ms (n2w 3)) →
      ag32_stdin_implemented fs'
        (ag32_ffi_mem_update (implode (lit "write")) conf bytes bytes'
          (asm_write_bytearray (ag32_state.R ms (n2w 3)) bytes'
            (UPDATE (n2w (ffi_code_start_offset - 1)) (n2w (THE (ALOOKUP FFI_codes (implode (lit "write"))))) m))) := by replayed

/- HOL4: ag32_cline_implemented cl m ∧ w2n (ms.R 3w) + LENGTH bytes' < dimword (:32) ∧ n2w heap_start_offset ≤₊ ms.R 3w ∧
  ffi_write conf bytes fs = SOME (FFIreturn bytes' fs') ⇒
  ag32_cline_implemented cl
    (ag32_ffi_mem_update «write» conf bytes bytes'
       (asm_write_bytearray (ms.R 3w) bytes' m⦇n2w (ffi_code_start_offset − 1) ↦ n2w (THE (ALOOKUP FFI_codes «write»))⦈)) -/
theorem ag32_cline_implemented_ffi_write (cl : List mlstring) (m : word (Fin 32) → word (Fin 8)) (ms : ag32_state) (bytes' : List (word (Fin 8))) (conf : List (word (Fin 8))) (bytes : List (word (Fin 8))) (fs : IO_fs) (fs' : IO_fs) :
    ag32_cline_implemented cl m ∧
        w2n (ag32_state.R ms (n2w 3)) + LENGTH bytes' < dimword (Fin 32) ∧
          word_ls (n2w heap_start_offset) (ag32_state.R ms (n2w 3)) ∧
            ffi_write conf bytes fs = some (FFIreturn bytes' fs') →
      ag32_cline_implemented cl
        (ag32_ffi_mem_update (implode (lit "write")) conf bytes bytes'
          (asm_write_bytearray (ag32_state.R ms (n2w 3)) bytes'
            (UPDATE (n2w (ffi_code_start_offset - 1)) (n2w (THE (ALOOKUP FFI_codes (implode (lit "write"))))) m))) := by replayed

/- HOL4: ffi_read conf bytes fs = SOME (FFIreturn new_bytes fs') ∧
  m (n2w (ffi_code_start_offset − 1)) = n2w (THE (ALOOKUP FFI_codes «read»)) ∧ ag32_fs_ok fs ⇒
  get_ag32_io_event (ag32_ffi_mem_update «read» conf bytes new_bytes m) =
  get_output_io_event (IO_event (ExtCall «read») conf (ZIP (bytes,new_bytes))) -/
theorem ag32_ffi_rel_read_mem_update (conf : List (word (Fin 8))) (bytes : List (word (Fin 8))) (fs : IO_fs) (new_bytes : List (word (Fin 8))) (fs' : IO_fs) (m : word (Fin 32) → word (Fin 8)) :
    ffi_read conf bytes fs = some (FFIreturn new_bytes fs') ∧
        m (n2w (ffi_code_start_offset - 1)) = n2w (THE (ALOOKUP FFI_codes (implode (lit "read")))) ∧ ag32_fs_ok fs →
      get_ag32_io_event (ag32_ffi_mem_update (implode (lit "read")) conf bytes new_bytes m) =
        get_output_io_event (IO_event (ExtCall (implode (lit "read"))) conf (ZIP (bytes, new_bytes))) := by replayed

/- HOL4: ffi_read conf bytes fs = SOME (FFIreturn bytes' fs') ∧ ag32_fs_ok fs ⇒ ag32_fs_ok fs' -/
theorem ag32_fs_ok_ffi_read (conf : List (word (Fin 8))) (bytes : List (word (Fin 8))) (fs : IO_fs) (bytes' : List (word (Fin 8))) (fs' : IO_fs) :
    ffi_read conf bytes fs = some (FFIreturn bytes' fs') ∧ ag32_fs_ok fs → ag32_fs_ok fs' := by replayed

/- HOL4: ag32_fs_ok fs ∧ ag32_stdin_implemented fs m ∧ ffi_read conf bytes fs = SOME (FFIreturn bytes' fs') ∧
  w2n (ms.R 3w) + LENGTH bytes' < 4294967296 ∧ n2w heap_start_offset ≤₊ ms.R 3w ⇒
  ag32_stdin_implemented fs'
    (ag32_ffi_mem_update «read» conf bytes bytes'
       (asm_write_bytearray (ms.R 3w) bytes' m⦇n2w (ffi_code_start_offset − 1) ↦ n2w (THE (ALOOKUP FFI_codes «read»))⦈)) -/
theorem ag32_stdin_implemented_ffi_read (fs : IO_fs) (m : word (Fin 32) → word (Fin 8)) (conf : List (word (Fin 8))) (bytes : List (word (Fin 8))) (bytes' : List (word (Fin 8))) (fs' : IO_fs) (ms : ag32_state) :
    ag32_fs_ok fs ∧
        ag32_stdin_implemented fs m ∧
          ffi_read conf bytes fs = some (FFIreturn bytes' fs') ∧
            w2n (ag32_state.R ms (n2w 3)) + LENGTH bytes' < 4294967296 ∧
              word_ls (n2w heap_start_offset) (ag32_state.R ms (n2w 3)) →
      ag32_stdin_implemented fs'
        (ag32_ffi_mem_update (implode (lit "read")) conf bytes bytes'
          (asm_write_bytearray (ag32_state.R ms (n2w 3)) bytes'
            (UPDATE (n2w (ffi_code_start_offset - 1)) (n2w (THE (ALOOKUP FFI_codes (implode (lit "read"))))) m))) := by replayed

/- HOL4: ag32_cline_implemented cl m ∧ w2n (ms.R 3w) + LENGTH bytes' < dimword (:32) ∧ n2w heap_start_offset ≤₊ ms.R 3w ∧
  ffi_read conf bytes fs = SOME (FFIreturn bytes' fs') ⇒
  ag32_cline_implemented cl
    (ag32_ffi_mem_update «read» conf bytes bytes'
       (asm_write_bytearray (ms.R 3w) bytes' m⦇n2w (ffi_code_start_offset − 1) ↦ n2w (THE (ALOOKUP FFI_codes «read»))⦈)) -/
theorem ag32_cline_implemented_ffi_read (cl : List mlstring) (m : word (Fin 32) → word (Fin 8)) (ms : ag32_state) (bytes' : List (word (Fin 8))) (conf : List (word (Fin 8))) (bytes : List (word (Fin 8))) (fs : IO_fs) (fs' : IO_fs) :
    ag32_cline_implemented cl m ∧
        w2n (ag32_state.R ms (n2w 3)) + LENGTH bytes' < dimword (Fin 32) ∧
          word_ls (n2w heap_start_offset) (ag32_state.R ms (n2w 3)) ∧
            ffi_read conf bytes fs = some (FFIreturn bytes' fs') →
      ag32_cline_implemented cl
        (ag32_ffi_mem_update (implode (lit "read")) conf bytes bytes'
          (asm_write_bytearray (ag32_state.R ms (n2w 3)) bytes'
            (UPDATE (n2w (ffi_code_start_offset - 1)) (n2w (THE (ALOOKUP FFI_codes (implode (lit "read"))))) m))) := by replayed

/- HOL4: ffi_open_in conf bytes fs = SOME (FFIreturn bytes' fs') ∧ ag32_fs_ok fs ⇒ ag32_fs_ok fs' -/
theorem ag32_fs_ok_ffi_open_in (conf : List (word (Fin 8))) (bytes : List (word (Fin 8))) (fs : IO_fs) (bytes' : List (word (Fin 8))) (fs' : IO_fs) :
    ffi_open_in conf bytes fs = some (FFIreturn bytes' fs') ∧ ag32_fs_ok fs → ag32_fs_ok fs' := by replayed

/- HOL4: ffi_open_out conf bytes fs = SOME (FFIreturn bytes' fs') ∧ ag32_fs_ok fs ⇒ ag32_fs_ok fs' -/
theorem ag32_fs_ok_ffi_open_out (conf : List (word (Fin 8))) (bytes : List (word (Fin 8))) (fs : IO_fs) (bytes' : List (word (Fin 8))) (fs' : IO_fs) :
    ffi_open_out conf bytes fs = some (FFIreturn bytes' fs') ∧ ag32_fs_ok fs → ag32_fs_ok fs' := by replayed

/- HOL4: ffi_close conf bytes fs = SOME (FFIreturn bytes' fs') ∧ ag32_fs_ok fs ⇒ ag32_fs_ok fs' -/
theorem ag32_fs_ok_ffi_close (conf : List (word (Fin 8))) (bytes : List (word (Fin 8))) (fs : IO_fs) (bytes' : List (word (Fin 8))) (fs' : IO_fs) :
    ffi_close conf bytes fs = some (FFIreturn bytes' fs') ∧ ag32_fs_ok fs → ag32_fs_ok fs' := by replayed

/- HOL4: ag32_fs_ok fs ∧ ag32_stdin_implemented fs m ∧ ffi_open_in conf bytes fs = SOME (FFIreturn bytes' fs') ∧
  w2n (ms.R 3w) + LENGTH bytes' < 4294967296 ∧ n2w heap_start_offset ≤₊ ms.R 3w ⇒
  ag32_stdin_implemented fs'
    (asm_write_bytearray (ms.R 3w) bytes' m⦇n2w (ffi_code_start_offset − 1) ↦ n2w (THE (ALOOKUP FFI_codes «open_in»))⦈) -/
theorem ag32_stdin_implemented_ffi_open_in (fs : IO_fs) (m : word (Fin 32) → word (Fin 8)) (conf : List (word (Fin 8))) (bytes : List (word (Fin 8))) (bytes' : List (word (Fin 8))) (fs' : IO_fs) (ms : ag32_state) :
    ag32_fs_ok fs ∧
        ag32_stdin_implemented fs m ∧
          ffi_open_in conf bytes fs = some (FFIreturn bytes' fs') ∧
            w2n (ag32_state.R ms (n2w 3)) + LENGTH bytes' < 4294967296 ∧
              word_ls (n2w heap_start_offset) (ag32_state.R ms (n2w 3)) →
      ag32_stdin_implemented fs'
        (asm_write_bytearray (ag32_state.R ms (n2w 3)) bytes'
          (UPDATE (n2w (ffi_code_start_offset - 1)) (n2w (THE (ALOOKUP FFI_codes (implode (lit "open_in"))))) m)) := by replayed

/- HOL4: ag32_cline_implemented cl m ∧ w2n (ms.R 3w) + LENGTH bytes' < dimword (:32) ∧ n2w heap_start_offset ≤₊ ms.R 3w ∧
  ffi_open_in conf bytes fs = SOME (FFIreturn bytes' fs') ⇒
  ag32_cline_implemented cl
    (asm_write_bytearray (ms.R 3w) bytes' m⦇n2w (ffi_code_start_offset − 1) ↦ n2w (THE (ALOOKUP FFI_codes «open_in»))⦈) -/
theorem ag32_cline_implemented_ffi_open_in (cl : List mlstring) (m : word (Fin 32) → word (Fin 8)) (ms : ag32_state) (bytes' : List (word (Fin 8))) (conf : List (word (Fin 8))) (bytes : List (word (Fin 8))) (fs : IO_fs) (fs' : IO_fs) :
    ag32_cline_implemented cl m ∧
        w2n (ag32_state.R ms (n2w 3)) + LENGTH bytes' < dimword (Fin 32) ∧
          word_ls (n2w heap_start_offset) (ag32_state.R ms (n2w 3)) ∧
            ffi_open_in conf bytes fs = some (FFIreturn bytes' fs') →
      ag32_cline_implemented cl
        (asm_write_bytearray (ag32_state.R ms (n2w 3)) bytes'
          (UPDATE (n2w (ffi_code_start_offset - 1)) (n2w (THE (ALOOKUP FFI_codes (implode (lit "open_in"))))) m)) := by replayed

/- HOL4: ag32_fs_ok fs ∧ ag32_stdin_implemented fs m ∧ ffi_open_out conf bytes fs = SOME (FFIreturn bytes' fs') ∧
  w2n (ms.R 3w) + LENGTH bytes' < 4294967296 ∧ n2w heap_start_offset ≤₊ ms.R 3w ⇒
  ag32_stdin_implemented fs'
    (asm_write_bytearray (ms.R 3w) bytes' m⦇n2w (ffi_code_start_offset − 1) ↦ n2w (THE (ALOOKUP FFI_codes «open_out»))⦈) -/
theorem ag32_stdin_implemented_ffi_open_out (fs : IO_fs) (m : word (Fin 32) → word (Fin 8)) (conf : List (word (Fin 8))) (bytes : List (word (Fin 8))) (bytes' : List (word (Fin 8))) (fs' : IO_fs) (ms : ag32_state) :
    ag32_fs_ok fs ∧
        ag32_stdin_implemented fs m ∧
          ffi_open_out conf bytes fs = some (FFIreturn bytes' fs') ∧
            w2n (ag32_state.R ms (n2w 3)) + LENGTH bytes' < 4294967296 ∧
              word_ls (n2w heap_start_offset) (ag32_state.R ms (n2w 3)) →
      ag32_stdin_implemented fs'
        (asm_write_bytearray (ag32_state.R ms (n2w 3)) bytes'
          (UPDATE (n2w (ffi_code_start_offset - 1)) (n2w (THE (ALOOKUP FFI_codes (implode (lit "open_out"))))) m)) := by replayed

/- HOL4: ag32_cline_implemented cl m ∧ w2n (ms.R 3w) + LENGTH bytes' < dimword (:32) ∧ n2w heap_start_offset ≤₊ ms.R 3w ∧
  ffi_open_out conf bytes fs = SOME (FFIreturn bytes' fs') ⇒
  ag32_cline_implemented cl
    (asm_write_bytearray (ms.R 3w) bytes' m⦇n2w (ffi_code_start_offset − 1) ↦ n2w (THE (ALOOKUP FFI_codes «open_out»))⦈) -/
theorem ag32_cline_implemented_ffi_open_out (cl : List mlstring) (m : word (Fin 32) → word (Fin 8)) (ms : ag32_state) (bytes' : List (word (Fin 8))) (conf : List (word (Fin 8))) (bytes : List (word (Fin 8))) (fs : IO_fs) (fs' : IO_fs) :
    ag32_cline_implemented cl m ∧
        w2n (ag32_state.R ms (n2w 3)) + LENGTH bytes' < dimword (Fin 32) ∧
          word_ls (n2w heap_start_offset) (ag32_state.R ms (n2w 3)) ∧
            ffi_open_out conf bytes fs = some (FFIreturn bytes' fs') →
      ag32_cline_implemented cl
        (asm_write_bytearray (ag32_state.R ms (n2w 3)) bytes'
          (UPDATE (n2w (ffi_code_start_offset - 1)) (n2w (THE (ALOOKUP FFI_codes (implode (lit "open_out"))))) m)) := by replayed

/- HOL4: ag32_fs_ok fs ∧ ag32_stdin_implemented fs m ∧ ffi_close conf bytes fs = SOME (FFIreturn bytes' fs') ∧
  w2n (ms.R 3w) + LENGTH bytes' < 4294967296 ∧ n2w heap_start_offset ≤₊ ms.R 3w ⇒
  ag32_stdin_implemented fs'
    (asm_write_bytearray (ms.R 3w) bytes' m⦇n2w (ffi_code_start_offset − 1) ↦ n2w (THE (ALOOKUP FFI_codes «close»))⦈) -/
theorem ag32_stdin_implemented_ffi_close (fs : IO_fs) (m : word (Fin 32) → word (Fin 8)) (conf : List (word (Fin 8))) (bytes : List (word (Fin 8))) (bytes' : List (word (Fin 8))) (fs' : IO_fs) (ms : ag32_state) :
    ag32_fs_ok fs ∧
        ag32_stdin_implemented fs m ∧
          ffi_close conf bytes fs = some (FFIreturn bytes' fs') ∧
            w2n (ag32_state.R ms (n2w 3)) + LENGTH bytes' < 4294967296 ∧
              word_ls (n2w heap_start_offset) (ag32_state.R ms (n2w 3)) →
      ag32_stdin_implemented fs'
        (asm_write_bytearray (ag32_state.R ms (n2w 3)) bytes'
          (UPDATE (n2w (ffi_code_start_offset - 1)) (n2w (THE (ALOOKUP FFI_codes (implode (lit "close"))))) m)) := by replayed

/- HOL4: ag32_cline_implemented cl m ∧ w2n (ms.R 3w) + LENGTH bytes' < dimword (:32) ∧ n2w heap_start_offset ≤₊ ms.R 3w ∧
  ffi_close conf bytes fs = SOME (FFIreturn bytes' fs') ⇒
  ag32_cline_implemented cl
    (asm_write_bytearray (ms.R 3w) bytes' m⦇n2w (ffi_code_start_offset − 1) ↦ n2w (THE (ALOOKUP FFI_codes «close»))⦈) -/
theorem ag32_cline_implemented_ffi_close (cl : List mlstring) (m : word (Fin 32) → word (Fin 8)) (ms : ag32_state) (bytes' : List (word (Fin 8))) (conf : List (word (Fin 8))) (bytes : List (word (Fin 8))) (fs : IO_fs) (fs' : IO_fs) :
    ag32_cline_implemented cl m ∧
        w2n (ag32_state.R ms (n2w 3)) + LENGTH bytes' < dimword (Fin 32) ∧
          word_ls (n2w heap_start_offset) (ag32_state.R ms (n2w 3)) ∧
            ffi_close conf bytes fs = some (FFIreturn bytes' fs') →
      ag32_cline_implemented cl
        (asm_write_bytearray (ag32_state.R ms (n2w 3)) bytes'
          (UPDATE (n2w (ffi_code_start_offset - 1)) (n2w (THE (ALOOKUP FFI_codes (implode (lit "close"))))) m)) := by replayed

/- HOL4: ag32_stdin_implemented fs m ∧ ffi_get_arg_count conf bytes cl = SOME (FFIreturn bytes' cl') ∧
  w2n (ms.R 3w) + LENGTH bytes' < 4294967296 ∧ n2w heap_start_offset ≤₊ ms.R 3w ⇒
  ag32_stdin_implemented fs
    (asm_write_bytearray (ms.R 3w) bytes'
       m⦇n2w (ffi_code_start_offset − 1) ↦ n2w (THE (ALOOKUP FFI_codes «get_arg_count»))⦈) -/
theorem ag32_stdin_implemented_ffi_get_arg_count (fs : IO_fs) (m : word (Fin 32) → word (Fin 8)) (conf : List (word (Fin 8))) (bytes : List (word (Fin 8))) (cl : List mlstring) (bytes' : List (word (Fin 8))) (cl' : List mlstring) (ms : ag32_state) :
    ag32_stdin_implemented fs m ∧
        ffi_get_arg_count conf bytes cl = some (FFIreturn bytes' cl') ∧
          w2n (ag32_state.R ms (n2w 3)) + LENGTH bytes' < 4294967296 ∧
            word_ls (n2w heap_start_offset) (ag32_state.R ms (n2w 3)) →
      ag32_stdin_implemented fs
        (asm_write_bytearray (ag32_state.R ms (n2w 3)) bytes'
          (UPDATE (n2w (ffi_code_start_offset - 1)) (n2w (THE (ALOOKUP FFI_codes (implode (lit "get_arg_count"))))) m)) := by replayed

/- HOL4: ag32_cline_implemented cl m ∧ w2n (ms.R 3w) + LENGTH bytes' < dimword (:32) ∧ n2w heap_start_offset ≤₊ ms.R 3w ∧
  ffi_get_arg_count conf bytes cl = SOME (FFIreturn bytes' cl') ⇒
  ag32_cline_implemented cl'
    (asm_write_bytearray (ms.R 3w) bytes'
       m⦇n2w (ffi_code_start_offset − 1) ↦ n2w (THE (ALOOKUP FFI_codes «get_arg_count»))⦈) -/
theorem ag32_cline_implemented_ffi_get_arg_count (cl : List mlstring) (m : word (Fin 32) → word (Fin 8)) (ms : ag32_state) (bytes' : List (word (Fin 8))) (conf : List (word (Fin 8))) (bytes : List (word (Fin 8))) (cl' : List mlstring) :
    ag32_cline_implemented cl m ∧
        w2n (ag32_state.R ms (n2w 3)) + LENGTH bytes' < dimword (Fin 32) ∧
          word_ls (n2w heap_start_offset) (ag32_state.R ms (n2w 3)) ∧
            ffi_get_arg_count conf bytes cl = some (FFIreturn bytes' cl') →
      ag32_cline_implemented cl'
        (asm_write_bytearray (ag32_state.R ms (n2w 3)) bytes'
          (UPDATE (n2w (ffi_code_start_offset - 1)) (n2w (THE (ALOOKUP FFI_codes (implode (lit "get_arg_count"))))) m)) := by replayed

/- HOL4: ag32_stdin_implemented fs m ∧ ffi_get_arg_length conf bytes cl = SOME (FFIreturn bytes' cl') ∧
  w2n (ms.R 3w) + LENGTH bytes' < 4294967296 ∧ n2w heap_start_offset ≤₊ ms.R 3w ⇒
  ag32_stdin_implemented fs
    (asm_write_bytearray (ms.R 3w) bytes'
       m⦇n2w (ffi_code_start_offset − 1) ↦ n2w (THE (ALOOKUP FFI_codes «get_arg_length»))⦈) -/
theorem ag32_stdin_implemented_ffi_get_arg_length (fs : IO_fs) (m : word (Fin 32) → word (Fin 8)) (conf : List (word (Fin 8))) (bytes : List (word (Fin 8))) (cl : List mlstring) (bytes' : List (word (Fin 8))) (cl' : List mlstring) (ms : ag32_state) :
    ag32_stdin_implemented fs m ∧
        ffi_get_arg_length conf bytes cl = some (FFIreturn bytes' cl') ∧
          w2n (ag32_state.R ms (n2w 3)) + LENGTH bytes' < 4294967296 ∧
            word_ls (n2w heap_start_offset) (ag32_state.R ms (n2w 3)) →
      ag32_stdin_implemented fs
        (asm_write_bytearray (ag32_state.R ms (n2w 3)) bytes'
          (UPDATE (n2w (ffi_code_start_offset - 1)) (n2w (THE (ALOOKUP FFI_codes (implode (lit "get_arg_length"))))) m)) := by replayed

/- HOL4: ag32_cline_implemented cl m ∧ w2n (ms.R 3w) + LENGTH bytes' < dimword (:32) ∧ n2w heap_start_offset ≤₊ ms.R 3w ∧
  ffi_get_arg_length conf bytes cl = SOME (FFIreturn bytes' cl') ⇒
  ag32_cline_implemented cl'
    (asm_write_bytearray (ms.R 3w) bytes'
       m⦇n2w (ffi_code_start_offset − 1) ↦ n2w (THE (ALOOKUP FFI_codes «get_arg_length»))⦈) -/
theorem ag32_cline_implemented_ffi_get_arg_length (cl : List mlstring) (m : word (Fin 32) → word (Fin 8)) (ms : ag32_state) (bytes' : List (word (Fin 8))) (conf : List (word (Fin 8))) (bytes : List (word (Fin 8))) (cl' : List mlstring) :
    ag32_cline_implemented cl m ∧
        w2n (ag32_state.R ms (n2w 3)) + LENGTH bytes' < dimword (Fin 32) ∧
          word_ls (n2w heap_start_offset) (ag32_state.R ms (n2w 3)) ∧
            ffi_get_arg_length conf bytes cl = some (FFIreturn bytes' cl') →
      ag32_cline_implemented cl'
        (asm_write_bytearray (ag32_state.R ms (n2w 3)) bytes'
          (UPDATE (n2w (ffi_code_start_offset - 1)) (n2w (THE (ALOOKUP FFI_codes (implode (lit "get_arg_length"))))) m)) := by replayed

/- HOL4: ag32_stdin_implemented fs m ∧ ffi_get_arg conf bytes cl = SOME (FFIreturn bytes' cl') ∧
  w2n (ms.R 3w) + LENGTH bytes' < 4294967296 ∧ n2w heap_start_offset ≤₊ ms.R 3w ⇒
  ag32_stdin_implemented fs
    (asm_write_bytearray (ms.R 3w) bytes' m⦇n2w (ffi_code_start_offset − 1) ↦ n2w (THE (ALOOKUP FFI_codes «get_arg»))⦈) -/
theorem ag32_stdin_implemented_ffi_get_arg (fs : IO_fs) (m : word (Fin 32) → word (Fin 8)) (conf : List (word (Fin 8))) (bytes : List (word (Fin 8))) (cl : List mlstring) (bytes' : List (word (Fin 8))) (cl' : List mlstring) (ms : ag32_state) :
    ag32_stdin_implemented fs m ∧
        ffi_get_arg conf bytes cl = some (FFIreturn bytes' cl') ∧
          w2n (ag32_state.R ms (n2w 3)) + LENGTH bytes' < 4294967296 ∧
            word_ls (n2w heap_start_offset) (ag32_state.R ms (n2w 3)) →
      ag32_stdin_implemented fs
        (asm_write_bytearray (ag32_state.R ms (n2w 3)) bytes'
          (UPDATE (n2w (ffi_code_start_offset - 1)) (n2w (THE (ALOOKUP FFI_codes (implode (lit "get_arg"))))) m)) := by replayed

/- HOL4: ag32_cline_implemented cl m ∧ w2n (ms.R 3w) + LENGTH bytes' < dimword (:32) ∧ n2w heap_start_offset ≤₊ ms.R 3w ∧
  ffi_get_arg conf bytes cl = SOME (FFIreturn bytes' cl') ⇒
  ag32_cline_implemented cl'
    (asm_write_bytearray (ms.R 3w) bytes' m⦇n2w (ffi_code_start_offset − 1) ↦ n2w (THE (ALOOKUP FFI_codes «get_arg»))⦈) -/
theorem ag32_cline_implemented_ffi_get_arg (cl : List mlstring) (m : word (Fin 32) → word (Fin 8)) (ms : ag32_state) (bytes' : List (word (Fin 8))) (conf : List (word (Fin 8))) (bytes : List (word (Fin 8))) (cl' : List mlstring) :
    ag32_cline_implemented cl m ∧
        w2n (ag32_state.R ms (n2w 3)) + LENGTH bytes' < dimword (Fin 32) ∧
          word_ls (n2w heap_start_offset) (ag32_state.R ms (n2w 3)) ∧
            ffi_get_arg conf bytes cl = some (FFIreturn bytes' cl') →
      ag32_cline_implemented cl'
        (asm_write_bytearray (ag32_state.R ms (n2w 3)) bytes'
          (UPDATE (n2w (ffi_code_start_offset - 1)) (n2w (THE (ALOOKUP FFI_codes (implode (lit "get_arg"))))) m)) := by replayed

/- HOL4: ag32_ffi_rel ms ffi ∧ read_ffi_bytearrays (ag32_machine_config ffi_names lc ld) ms = (SOME conf,SOME bytes) ∧
  call_FFI ffi (ExtCall «write») conf bytes = FFI_return ffi' bytes' ∧ INDEX_OF «write» ffi_names = SOME index ∧
  ALL_DISTINCT ffi_names ∧ w2n (ms.R 3w) + LENGTH bytes < dimword (:32) ∧ LENGTH ffi_names ≤ LENGTH FFI_codes ∧
  code_start_offset (LENGTH ffi_names) + lc + 4 * ld < memory_size ∧
  ms.PC = n2w (ffi_jumps_offset + (LENGTH ffi_names − 1 − index) * ffi_offset) ∧
  (∀k. k < LENGTH (ag32_ffi_jumps ffi_names) ⇒
       get_mem_word ms.MEM (n2w (ffi_jumps_offset + 4 * k)) = (ag32_ffi_jumps ffi_names)❲k❳) ∧
  (∀k. k < LENGTH ag32_ffi_write_code ⇒
       get_mem_word ms.MEM (n2w (ffi_code_start_offset + THE (ALOOKUP ffi_entrypoints «write») + 4 * k)) =
       Encode ag32_ffi_write_code❲k❳) ⇒
  ∃k. ag32_ffi_interfer ffi_names (ag32_prog_addresses (LENGTH ffi_names) lc ld) (index,bytes',ms) = FUNPOW Next k ms ∧
      ag32_ffi_rel (FUNPOW Next k ms) ffi' ∧
      ∀x. x ∉ ag32_ffi_mem_domain ∧ x ∉ all_words (ms.R 3w) (LENGTH bytes) ⇒ (FUNPOW Next k ms).MEM x = ms.MEM x -/
theorem ag32_ffi_interfer_write (ms : ag32_state) (ffi : ffi_state (List mlstring × IO_fs)) (ffi_names : List mlstring) (lc : Nat) (ld : Nat) (conf : List (word (Fin 8))) (bytes : List (word (Fin 8))) (ffi' : ffi_state (List mlstring × IO_fs)) (bytes' : List (word (Fin 8))) (index : Nat) :
    (ag32_ffi_rel ms ffi ∧
        read_ffi_bytearrays (ag32_machine_config ffi_names lc ld) ms = (some conf, some bytes) ∧
          call_FFI ffi (ExtCall (implode (lit "write"))) conf bytes = FFI_return ffi' bytes' ∧
            INDEX_OF (implode (lit "write")) ffi_names = some index ∧
              ALL_DISTINCT ffi_names ∧
                w2n (ag32_state.R ms (n2w 3)) + LENGTH bytes < dimword (Fin 32) ∧
                  LENGTH ffi_names ≤ LENGTH FFI_codes ∧
                    code_start_offset (LENGTH ffi_names) + lc + 4 * ld < memory_size ∧
                      ag32_state.PC ms = n2w (ffi_jumps_offset + (LENGTH ffi_names - 1 - index) * ffi_offset) ∧
                        (∀ (k : Nat),
                            k < LENGTH (ag32_ffi_jumps ffi_names) →
                              get_mem_word (ag32_state.MEM ms) (n2w (ffi_jumps_offset + 4 * k)) =
                                EL k (ag32_ffi_jumps ffi_names)) ∧
                          ∀ (k : Nat),
                            k < LENGTH ag32_ffi_write_code →
                              get_mem_word (ag32_state.MEM ms)
                                  (n2w
                                    (ffi_code_start_offset + THE (ALOOKUP ffi_entrypoints (implode (lit "write"))) +
                                      4 * k)) =
                                Encode (EL k ag32_ffi_write_code)) →
      ∃ k,
        ag32_ffi_interfer ffi_names (ag32_prog_addresses (LENGTH ffi_names) lc ld) (index, bytes', ms) =
            FUNPOW Next k ms ∧
          ag32_ffi_rel (FUNPOW Next k ms) ffi' ∧
            ∀ (x : word (Fin 32)),
              ¬IN x ag32_ffi_mem_domain ∧ ¬IN x (all_words (ag32_state.R ms (n2w 3)) (LENGTH bytes)) →
                ag32_state.MEM (FUNPOW Next k ms) x = ag32_state.MEM ms x := by replayed

/- HOL4: ag32_ffi_rel ms ffi ∧ SND ffi.ffi_state = fs ∧
  read_ffi_bytearrays (ag32_machine_config ffi_names lc ld) ms = (SOME conf,SOME bytes) ∧
  call_FFI ffi (ExtCall «read») conf bytes = FFI_return ffi' bytes' ∧ INDEX_OF «read» ffi_names = SOME index ∧
  ALL_DISTINCT ffi_names ∧ w2n (ms.R 3w) + LENGTH bytes < dimword (:32) ∧ LENGTH ffi_names ≤ LENGTH FFI_codes ∧
  code_start_offset (LENGTH ffi_names) + lc + 4 * ld < memory_size ∧
  ms.PC = n2w (ffi_jumps_offset + (LENGTH ffi_names − (index + 1)) * ffi_offset) ∧
  (∀k. k < LENGTH (ag32_ffi_jumps ffi_names) ⇒
       get_mem_word ms.MEM (n2w (ffi_jumps_offset + 4 * k)) = (ag32_ffi_jumps ffi_names)❲k❳) ∧
  (∀k. k < LENGTH ag32_ffi_read_code ⇒
       get_mem_word ms.MEM (n2w (ffi_code_start_offset + THE (ALOOKUP ffi_entrypoints «read») + 4 * k)) =
       Encode ag32_ffi_read_code❲k❳) ⇒
  ∃k. ag32_ffi_interfer ffi_names (ag32_prog_addresses (LENGTH ffi_names) lc ld) (index,bytes',ms) = FUNPOW Next k ms ∧
      ag32_ffi_rel (FUNPOW Next k ms) ffi' ∧
      ∀x. x ∉ ag32_ffi_mem_domain ∧ x ∉ all_words (ms.R 3w) (LENGTH bytes) ⇒ (FUNPOW Next k ms).MEM x = ms.MEM x -/
theorem ag32_ffi_interfer_read (ms : ag32_state) (ffi : ffi_state (List mlstring × IO_fs)) (fs : IO_fs) (ffi_names : List mlstring) (lc : Nat) (ld : Nat) (conf : List (word (Fin 8))) (bytes : List (word (Fin 8))) (ffi' : ffi_state (List mlstring × IO_fs)) (bytes' : List (word (Fin 8))) (index : Nat) :
    (ag32_ffi_rel ms ffi ∧
        Prod.snd (ffi_state.ffi_state ffi) = fs ∧
          read_ffi_bytearrays (ag32_machine_config ffi_names lc ld) ms = (some conf, some bytes) ∧
            call_FFI ffi (ExtCall (implode (lit "read"))) conf bytes = FFI_return ffi' bytes' ∧
              INDEX_OF (implode (lit "read")) ffi_names = some index ∧
                ALL_DISTINCT ffi_names ∧
                  w2n (ag32_state.R ms (n2w 3)) + LENGTH bytes < dimword (Fin 32) ∧
                    LENGTH ffi_names ≤ LENGTH FFI_codes ∧
                      code_start_offset (LENGTH ffi_names) + lc + 4 * ld < memory_size ∧
                        ag32_state.PC ms = n2w (ffi_jumps_offset + (LENGTH ffi_names - (index + 1)) * ffi_offset) ∧
                          (∀ (k : Nat),
                              k < LENGTH (ag32_ffi_jumps ffi_names) →
                                get_mem_word (ag32_state.MEM ms) (n2w (ffi_jumps_offset + 4 * k)) =
                                  EL k (ag32_ffi_jumps ffi_names)) ∧
                            ∀ (k : Nat),
                              k < LENGTH ag32_ffi_read_code →
                                get_mem_word (ag32_state.MEM ms)
                                    (n2w
                                      (ffi_code_start_offset + THE (ALOOKUP ffi_entrypoints (implode (lit "read"))) +
                                        4 * k)) =
                                  Encode (EL k ag32_ffi_read_code)) →
      ∃ k,
        ag32_ffi_interfer ffi_names (ag32_prog_addresses (LENGTH ffi_names) lc ld) (index, bytes', ms) =
            FUNPOW Next k ms ∧
          ag32_ffi_rel (FUNPOW Next k ms) ffi' ∧
            ∀ (x : word (Fin 32)),
              ¬IN x ag32_ffi_mem_domain ∧ ¬IN x (all_words (ag32_state.R ms (n2w 3)) (LENGTH bytes)) →
                ag32_state.MEM (FUNPOW Next k ms) x = ag32_state.MEM ms x := by replayed

/- HOL4: ag32_ffi_rel ms ffi ∧ SND ffi.ffi_state = fs ∧
  read_ffi_bytearrays (ag32_machine_config ffi_names lc ld) ms = (SOME conf,SOME bytes) ∧
  call_FFI ffi (ExtCall «open_in») conf bytes = FFI_return ffi' bytes' ∧ INDEX_OF «open_in» ffi_names = SOME index ∧
  ALL_DISTINCT ffi_names ∧ w2n (ms.R 3w) + LENGTH bytes < dimword (:32) ∧ LENGTH ffi_names ≤ LENGTH FFI_codes ∧
  code_start_offset (LENGTH ffi_names) + lc + 4 * ld < memory_size ∧
  ms.PC = n2w (ffi_jumps_offset + (LENGTH ffi_names − (index + 1)) * ffi_offset) ∧
  (∀k. k < LENGTH (ag32_ffi_jumps ffi_names) ⇒
       get_mem_word ms.MEM (n2w (ffi_jumps_offset + 4 * k)) = (ag32_ffi_jumps ffi_names)❲k❳) ∧
  (∀k. k < LENGTH ag32_ffi_open_in_code ⇒
       get_mem_word ms.MEM (n2w (ffi_code_start_offset + THE (ALOOKUP ffi_entrypoints «open_in») + 4 * k)) =
       Encode ag32_ffi_open_in_code❲k❳) ⇒
  ∃k. ag32_ffi_interfer ffi_names (ag32_prog_addresses (LENGTH ffi_names) lc ld) (index,bytes',ms) = FUNPOW Next k ms ∧
      ag32_ffi_rel (FUNPOW Next k ms) ffi' ∧
      ∀x. x ∉ ag32_ffi_mem_domain ∧ x ∉ all_words (ms.R 3w) (LENGTH bytes) ⇒ (FUNPOW Next k ms).MEM x = ms.MEM x -/
theorem ag32_ffi_interfer_open_in (ms : ag32_state) (ffi : ffi_state (List mlstring × IO_fs)) (fs : IO_fs) (ffi_names : List mlstring) (lc : Nat) (ld : Nat) (conf : List (word (Fin 8))) (bytes : List (word (Fin 8))) (ffi' : ffi_state (List mlstring × IO_fs)) (bytes' : List (word (Fin 8))) (index : Nat) :
    (ag32_ffi_rel ms ffi ∧
        Prod.snd (ffi_state.ffi_state ffi) = fs ∧
          read_ffi_bytearrays (ag32_machine_config ffi_names lc ld) ms = (some conf, some bytes) ∧
            call_FFI ffi (ExtCall (implode (lit "open_in"))) conf bytes = FFI_return ffi' bytes' ∧
              INDEX_OF (implode (lit "open_in")) ffi_names = some index ∧
                ALL_DISTINCT ffi_names ∧
                  w2n (ag32_state.R ms (n2w 3)) + LENGTH bytes < dimword (Fin 32) ∧
                    LENGTH ffi_names ≤ LENGTH FFI_codes ∧
                      code_start_offset (LENGTH ffi_names) + lc + 4 * ld < memory_size ∧
                        ag32_state.PC ms = n2w (ffi_jumps_offset + (LENGTH ffi_names - (index + 1)) * ffi_offset) ∧
                          (∀ (k : Nat),
                              k < LENGTH (ag32_ffi_jumps ffi_names) →
                                get_mem_word (ag32_state.MEM ms) (n2w (ffi_jumps_offset + 4 * k)) =
                                  EL k (ag32_ffi_jumps ffi_names)) ∧
                            ∀ (k : Nat),
                              k < LENGTH ag32_ffi_open_in_code →
                                get_mem_word (ag32_state.MEM ms)
                                    (n2w
                                      (ffi_code_start_offset + THE (ALOOKUP ffi_entrypoints (implode (lit "open_in"))) +
                                        4 * k)) =
                                  Encode (EL k ag32_ffi_open_in_code)) →
      ∃ k,
        ag32_ffi_interfer ffi_names (ag32_prog_addresses (LENGTH ffi_names) lc ld) (index, bytes', ms) =
            FUNPOW Next k ms ∧
          ag32_ffi_rel (FUNPOW Next k ms) ffi' ∧
            ∀ (x : word (Fin 32)),
              ¬IN x ag32_ffi_mem_domain ∧ ¬IN x (all_words (ag32_state.R ms (n2w 3)) (LENGTH bytes)) →
                ag32_state.MEM (FUNPOW Next k ms) x = ag32_state.MEM ms x := by replayed

/- HOL4: ag32_ffi_rel ms ffi ∧ SND ffi.ffi_state = fs ∧
  read_ffi_bytearrays (ag32_machine_config ffi_names lc ld) ms = (SOME conf,SOME bytes) ∧
  call_FFI ffi (ExtCall «open_out») conf bytes = FFI_return ffi' bytes' ∧ INDEX_OF «open_out» ffi_names = SOME index ∧
  ALL_DISTINCT ffi_names ∧ w2n (ms.R 3w) + LENGTH bytes < dimword (:32) ∧ LENGTH ffi_names ≤ LENGTH FFI_codes ∧
  code_start_offset (LENGTH ffi_names) + lc + 4 * ld < memory_size ∧
  ms.PC = n2w (ffi_jumps_offset + (LENGTH ffi_names − (index + 1)) * ffi_offset) ∧
  (∀k. k < LENGTH (ag32_ffi_jumps ffi_names) ⇒
       get_mem_word ms.MEM (n2w (ffi_jumps_offset + 4 * k)) = (ag32_ffi_jumps ffi_names)❲k❳) ∧
  (∀k. k < LENGTH ag32_ffi_open_out_code ⇒
       get_mem_word ms.MEM (n2w (ffi_code_start_offset + THE (ALOOKUP ffi_entrypoints «open_out») + 4 * k)) =
       Encode ag32_ffi_open_out_code❲k❳) ⇒
  ∃k. ag32_ffi_interfer ffi_names (ag32_prog_addresses (LENGTH ffi_names) lc ld) (index,bytes',ms) = FUNPOW Next k ms ∧
      ag32_ffi_rel (FUNPOW Next k ms) ffi' ∧
      ∀x. x ∉ ag32_ffi_mem_domain ∧ x ∉ all_words (ms.R 3w) (LENGTH bytes) ⇒ (FUNPOW Next k ms).MEM x = ms.MEM x -/
theorem ag32_ffi_interfer_open_out (ms : ag32_state) (ffi : ffi_state (List mlstring × IO_fs)) (fs : IO_fs) (ffi_names : List mlstring) (lc : Nat) (ld : Nat) (conf : List (word (Fin 8))) (bytes : List (word (Fin 8))) (ffi' : ffi_state (List mlstring × IO_fs)) (bytes' : List (word (Fin 8))) (index : Nat) :
    (ag32_ffi_rel ms ffi ∧
        Prod.snd (ffi_state.ffi_state ffi) = fs ∧
          read_ffi_bytearrays (ag32_machine_config ffi_names lc ld) ms = (some conf, some bytes) ∧
            call_FFI ffi (ExtCall (implode (lit "open_out"))) conf bytes = FFI_return ffi' bytes' ∧
              INDEX_OF (implode (lit "open_out")) ffi_names = some index ∧
                ALL_DISTINCT ffi_names ∧
                  w2n (ag32_state.R ms (n2w 3)) + LENGTH bytes < dimword (Fin 32) ∧
                    LENGTH ffi_names ≤ LENGTH FFI_codes ∧
                      code_start_offset (LENGTH ffi_names) + lc + 4 * ld < memory_size ∧
                        ag32_state.PC ms = n2w (ffi_jumps_offset + (LENGTH ffi_names - (index + 1)) * ffi_offset) ∧
                          (∀ (k : Nat),
                              k < LENGTH (ag32_ffi_jumps ffi_names) →
                                get_mem_word (ag32_state.MEM ms) (n2w (ffi_jumps_offset + 4 * k)) =
                                  EL k (ag32_ffi_jumps ffi_names)) ∧
                            ∀ (k : Nat),
                              k < LENGTH ag32_ffi_open_out_code →
                                get_mem_word (ag32_state.MEM ms)
                                    (n2w
                                      (ffi_code_start_offset + THE (ALOOKUP ffi_entrypoints (implode (lit "open_out"))) +
                                        4 * k)) =
                                  Encode (EL k ag32_ffi_open_out_code)) →
      ∃ k,
        ag32_ffi_interfer ffi_names (ag32_prog_addresses (LENGTH ffi_names) lc ld) (index, bytes', ms) =
            FUNPOW Next k ms ∧
          ag32_ffi_rel (FUNPOW Next k ms) ffi' ∧
            ∀ (x : word (Fin 32)),
              ¬IN x ag32_ffi_mem_domain ∧ ¬IN x (all_words (ag32_state.R ms (n2w 3)) (LENGTH bytes)) →
                ag32_state.MEM (FUNPOW Next k ms) x = ag32_state.MEM ms x := by replayed

/- HOL4: ag32_ffi_rel ms ffi ∧ SND ffi.ffi_state = fs ∧
  read_ffi_bytearrays (ag32_machine_config ffi_names lc ld) ms = (SOME conf,SOME bytes) ∧
  call_FFI ffi (ExtCall «close») conf bytes = FFI_return ffi' bytes' ∧ INDEX_OF «close» ffi_names = SOME index ∧
  ALL_DISTINCT ffi_names ∧ w2n (ms.R 3w) + LENGTH bytes < dimword (:32) ∧ LENGTH ffi_names ≤ LENGTH FFI_codes ∧
  code_start_offset (LENGTH ffi_names) + lc + 4 * ld < memory_size ∧
  ms.PC = n2w (ffi_jumps_offset + (LENGTH ffi_names − (index + 1)) * ffi_offset) ∧
  (∀k. k < LENGTH (ag32_ffi_jumps ffi_names) ⇒
       get_mem_word ms.MEM (n2w (ffi_jumps_offset + 4 * k)) = (ag32_ffi_jumps ffi_names)❲k❳) ∧
  (∀k. k < LENGTH ag32_ffi_close_code ⇒
       get_mem_word ms.MEM (n2w (ffi_code_start_offset + THE (ALOOKUP ffi_entrypoints «close») + 4 * k)) =
       Encode ag32_ffi_close_code❲k❳) ⇒
  ∃k. ag32_ffi_interfer ffi_names (ag32_prog_addresses (LENGTH ffi_names) lc ld) (index,bytes',ms) = FUNPOW Next k ms ∧
      ag32_ffi_rel (FUNPOW Next k ms) ffi' ∧
      ∀x. x ∉ ag32_ffi_mem_domain ∧ x ∉ all_words (ms.R 3w) (LENGTH bytes) ⇒ (FUNPOW Next k ms).MEM x = ms.MEM x -/
theorem ag32_ffi_interfer_close (ms : ag32_state) (ffi : ffi_state (List mlstring × IO_fs)) (fs : IO_fs) (ffi_names : List mlstring) (lc : Nat) (ld : Nat) (conf : List (word (Fin 8))) (bytes : List (word (Fin 8))) (ffi' : ffi_state (List mlstring × IO_fs)) (bytes' : List (word (Fin 8))) (index : Nat) :
    (ag32_ffi_rel ms ffi ∧
        Prod.snd (ffi_state.ffi_state ffi) = fs ∧
          read_ffi_bytearrays (ag32_machine_config ffi_names lc ld) ms = (some conf, some bytes) ∧
            call_FFI ffi (ExtCall (implode (lit "close"))) conf bytes = FFI_return ffi' bytes' ∧
              INDEX_OF (implode (lit "close")) ffi_names = some index ∧
                ALL_DISTINCT ffi_names ∧
                  w2n (ag32_state.R ms (n2w 3)) + LENGTH bytes < dimword (Fin 32) ∧
                    LENGTH ffi_names ≤ LENGTH FFI_codes ∧
                      code_start_offset (LENGTH ffi_names) + lc + 4 * ld < memory_size ∧
                        ag32_state.PC ms = n2w (ffi_jumps_offset + (LENGTH ffi_names - (index + 1)) * ffi_offset) ∧
                          (∀ (k : Nat),
                              k < LENGTH (ag32_ffi_jumps ffi_names) →
                                get_mem_word (ag32_state.MEM ms) (n2w (ffi_jumps_offset + 4 * k)) =
                                  EL k (ag32_ffi_jumps ffi_names)) ∧
                            ∀ (k : Nat),
                              k < LENGTH ag32_ffi_close_code →
                                get_mem_word (ag32_state.MEM ms)
                                    (n2w
                                      (ffi_code_start_offset + THE (ALOOKUP ffi_entrypoints (implode (lit "close"))) +
                                        4 * k)) =
                                  Encode (EL k ag32_ffi_close_code)) →
      ∃ k,
        ag32_ffi_interfer ffi_names (ag32_prog_addresses (LENGTH ffi_names) lc ld) (index, bytes', ms) =
            FUNPOW Next k ms ∧
          ag32_ffi_rel (FUNPOW Next k ms) ffi' ∧
            ∀ (x : word (Fin 32)),
              ¬IN x ag32_ffi_mem_domain ∧ ¬IN x (all_words (ag32_state.R ms (n2w 3)) (LENGTH bytes)) →
                ag32_state.MEM (FUNPOW Next k ms) x = ag32_state.MEM ms x := by replayed

/- HOL4: ag32_ffi_rel ms ffi ∧ read_ffi_bytearrays (ag32_machine_config ffi_names lc ld) ms = (SOME conf,SOME bytes) ∧
  call_FFI ffi (ExtCall «get_arg_count») conf bytes = FFI_return ffi' bytes' ∧
  INDEX_OF «get_arg_count» ffi_names = SOME index ∧ ALL_DISTINCT ffi_names ∧
  w2n (ms.R 3w) + LENGTH bytes < dimword (:32) ∧ LENGTH ffi_names ≤ LENGTH FFI_codes ∧
  code_start_offset (LENGTH ffi_names) + lc + 4 * ld < memory_size ∧
  ms.PC = n2w (ffi_jumps_offset + (LENGTH ffi_names − (index + 1)) * ffi_offset) ∧
  (∀k. k < LENGTH (ag32_ffi_jumps ffi_names) ⇒
       get_mem_word ms.MEM (n2w (ffi_jumps_offset + 4 * k)) = (ag32_ffi_jumps ffi_names)❲k❳) ∧
  (∀k. k < LENGTH ag32_ffi_get_arg_count_code ⇒
       get_mem_word ms.MEM (n2w (ffi_code_start_offset + THE (ALOOKUP ffi_entrypoints «get_arg_count») + 4 * k)) =
       Encode ag32_ffi_get_arg_count_code❲k❳) ⇒
  ∃k. ag32_ffi_interfer ffi_names (ag32_prog_addresses (LENGTH ffi_names) lc ld) (index,bytes',ms) = FUNPOW Next k ms ∧
      ag32_ffi_rel (FUNPOW Next k ms) ffi' ∧
      ∀x. x ∉ ag32_ffi_mem_domain ∧ x ∉ all_words (ms.R 3w) (LENGTH bytes) ⇒ (FUNPOW Next k ms).MEM x = ms.MEM x -/
theorem ag32_ffi_interfer_get_arg_count (ms : ag32_state) (ffi : ffi_state (List mlstring × IO_fs)) (ffi_names : List mlstring) (lc : Nat) (ld : Nat) (conf : List (word (Fin 8))) (bytes : List (word (Fin 8))) (ffi' : ffi_state (List mlstring × IO_fs)) (bytes' : List (word (Fin 8))) (index : Nat) :
    (ag32_ffi_rel ms ffi ∧
        read_ffi_bytearrays (ag32_machine_config ffi_names lc ld) ms = (some conf, some bytes) ∧
          call_FFI ffi (ExtCall (implode (lit "get_arg_count"))) conf bytes = FFI_return ffi' bytes' ∧
            INDEX_OF (implode (lit "get_arg_count")) ffi_names = some index ∧
              ALL_DISTINCT ffi_names ∧
                w2n (ag32_state.R ms (n2w 3)) + LENGTH bytes < dimword (Fin 32) ∧
                  LENGTH ffi_names ≤ LENGTH FFI_codes ∧
                    code_start_offset (LENGTH ffi_names) + lc + 4 * ld < memory_size ∧
                      ag32_state.PC ms = n2w (ffi_jumps_offset + (LENGTH ffi_names - (index + 1)) * ffi_offset) ∧
                        (∀ (k : Nat),
                            k < LENGTH (ag32_ffi_jumps ffi_names) →
                              get_mem_word (ag32_state.MEM ms) (n2w (ffi_jumps_offset + 4 * k)) =
                                EL k (ag32_ffi_jumps ffi_names)) ∧
                          ∀ (k : Nat),
                            k < LENGTH ag32_ffi_get_arg_count_code →
                              get_mem_word (ag32_state.MEM ms)
                                  (n2w
                                    (ffi_code_start_offset +
                                        THE (ALOOKUP ffi_entrypoints (implode (lit "get_arg_count"))) +
                                      4 * k)) =
                                Encode (EL k ag32_ffi_get_arg_count_code)) →
      ∃ k,
        ag32_ffi_interfer ffi_names (ag32_prog_addresses (LENGTH ffi_names) lc ld) (index, bytes', ms) =
            FUNPOW Next k ms ∧
          ag32_ffi_rel (FUNPOW Next k ms) ffi' ∧
            ∀ (x : word (Fin 32)),
              ¬IN x ag32_ffi_mem_domain ∧ ¬IN x (all_words (ag32_state.R ms (n2w 3)) (LENGTH bytes)) →
                ag32_state.MEM (FUNPOW Next k ms) x = ag32_state.MEM ms x := by replayed

/- HOL4: ∀l cls a.
    bytes_in_memory a (FLAT (MAP (SNOC 0w) cls)) m md ∧ l ≤ LENGTH cls ∧ EVERY (EVERY (λy. 0w ≠ y)) cls ⇒
    has_n_args m a l -/
theorem cline_in_memory_has_n_args (m : word (Fin 32) → word (Fin 8)) (md : word (Fin 32) → Prop) (l : Nat) (cls : List (List (word (Fin 8)))) (a : word (Fin 32)) :
    bytes_in_memory a (FLAT (MAP (SNOC (n2w 0)) cls)) m md ∧ l ≤ LENGTH cls ∧ EVERY (EVERY fun y => ¬n2w 0 = y) cls →
      has_n_args m a l := by replayed

/- HOL4: ag32_ffi_rel ms ffi ∧ read_ffi_bytearrays (ag32_machine_config ffi_names lc ld) ms = (SOME conf,SOME bytes) ∧
  call_FFI ffi (ExtCall «get_arg_length») conf bytes = FFI_return ffi' bytes' ∧
  INDEX_OF «get_arg_length» ffi_names = SOME index ∧ ALL_DISTINCT ffi_names ∧
  w2n (ms.R 3w) + LENGTH bytes < dimword (:32) ∧ LENGTH ffi_names ≤ LENGTH FFI_codes ∧
  code_start_offset (LENGTH ffi_names) + lc + 4 * ld < memory_size ∧
  ms.PC = n2w (ffi_jumps_offset + (LENGTH ffi_names − (index + 1)) * ffi_offset) ∧
  (∀k. k < LENGTH (ag32_ffi_jumps ffi_names) ⇒
       get_mem_word ms.MEM (n2w (ffi_jumps_offset + 4 * k)) = (ag32_ffi_jumps ffi_names)❲k❳) ∧
  (∀k. k < LENGTH ag32_ffi_get_arg_length_code ⇒
       get_mem_word ms.MEM (n2w (ffi_code_start_offset + THE (ALOOKUP ffi_entrypoints «get_arg_length») + 4 * k)) =
       Encode ag32_ffi_get_arg_length_code❲k❳) ⇒
  ∃k. ag32_ffi_interfer ffi_names (ag32_prog_addresses (LENGTH ffi_names) lc ld) (index,bytes',ms) = FUNPOW Next k ms ∧
      ag32_ffi_rel (FUNPOW Next k ms) ffi' ∧
      ∀x. x ∉ ag32_ffi_mem_domain ∧ x ∉ all_words (ms.R 3w) (LENGTH bytes) ⇒ (FUNPOW Next k ms).MEM x = ms.MEM x -/
theorem ag32_ffi_interfer_get_arg_length (ms : ag32_state) (ffi : ffi_state (List mlstring × IO_fs)) (ffi_names : List mlstring) (lc : Nat) (ld : Nat) (conf : List (word (Fin 8))) (bytes : List (word (Fin 8))) (ffi' : ffi_state (List mlstring × IO_fs)) (bytes' : List (word (Fin 8))) (index : Nat) :
    (ag32_ffi_rel ms ffi ∧
        read_ffi_bytearrays (ag32_machine_config ffi_names lc ld) ms = (some conf, some bytes) ∧
          call_FFI ffi (ExtCall (implode (lit "get_arg_length"))) conf bytes = FFI_return ffi' bytes' ∧
            INDEX_OF (implode (lit "get_arg_length")) ffi_names = some index ∧
              ALL_DISTINCT ffi_names ∧
                w2n (ag32_state.R ms (n2w 3)) + LENGTH bytes < dimword (Fin 32) ∧
                  LENGTH ffi_names ≤ LENGTH FFI_codes ∧
                    code_start_offset (LENGTH ffi_names) + lc + 4 * ld < memory_size ∧
                      ag32_state.PC ms = n2w (ffi_jumps_offset + (LENGTH ffi_names - (index + 1)) * ffi_offset) ∧
                        (∀ (k : Nat),
                            k < LENGTH (ag32_ffi_jumps ffi_names) →
                              get_mem_word (ag32_state.MEM ms) (n2w (ffi_jumps_offset + 4 * k)) =
                                EL k (ag32_ffi_jumps ffi_names)) ∧
                          ∀ (k : Nat),
                            k < LENGTH ag32_ffi_get_arg_length_code →
                              get_mem_word (ag32_state.MEM ms)
                                  (n2w
                                    (ffi_code_start_offset +
                                        THE (ALOOKUP ffi_entrypoints (implode (lit "get_arg_length"))) +
                                      4 * k)) =
                                Encode (EL k ag32_ffi_get_arg_length_code)) →
      ∃ k,
        ag32_ffi_interfer ffi_names (ag32_prog_addresses (LENGTH ffi_names) lc ld) (index, bytes', ms) =
            FUNPOW Next k ms ∧
          ag32_ffi_rel (FUNPOW Next k ms) ffi' ∧
            ∀ (x : word (Fin 32)),
              ¬IN x ag32_ffi_mem_domain ∧ ¬IN x (all_words (ag32_state.R ms (n2w 3)) (LENGTH bytes)) →
                ag32_state.MEM (FUNPOW Next k ms) x = ag32_state.MEM ms x := by replayed

/- HOL4: ag32_ffi_rel ms ffi ∧ read_ffi_bytearrays (ag32_machine_config ffi_names lc ld) ms = (SOME conf,SOME bytes) ∧
  call_FFI ffi (ExtCall «get_arg») conf bytes = FFI_return ffi' bytes' ∧ INDEX_OF «get_arg» ffi_names = SOME index ∧
  ALL_DISTINCT ffi_names ∧ w2n (ms.R 3w) + LENGTH bytes < dimword (:32) ∧ LENGTH ffi_names ≤ LENGTH FFI_codes ∧
  code_start_offset (LENGTH ffi_names) + lc + 4 * ld < memory_size ∧
  ms.PC = n2w (ffi_jumps_offset + (LENGTH ffi_names − (index + 1)) * ffi_offset) ∧
  (∀k. k < LENGTH (ag32_ffi_jumps ffi_names) ⇒
       get_mem_word ms.MEM (n2w (ffi_jumps_offset + 4 * k)) = (ag32_ffi_jumps ffi_names)❲k❳) ∧
  (∀k. k < LENGTH ag32_ffi_get_arg_code ⇒
       get_mem_word ms.MEM (n2w (ffi_code_start_offset + THE (ALOOKUP ffi_entrypoints «get_arg») + 4 * k)) =
       Encode ag32_ffi_get_arg_code❲k❳) ⇒
  ∃k. ag32_ffi_interfer ffi_names (ag32_prog_addresses (LENGTH ffi_names) lc ld) (index,bytes',ms) = FUNPOW Next k ms ∧
      ag32_ffi_rel (FUNPOW Next k ms) ffi' ∧
      ∀x. x ∉ ag32_ffi_mem_domain ∧ x ∉ all_words (ms.R 3w) (LENGTH bytes) ⇒ (FUNPOW Next k ms).MEM x = ms.MEM x -/
theorem ag32_ffi_interfer_get_arg (ms : ag32_state) (ffi : ffi_state (List mlstring × IO_fs)) (ffi_names : List mlstring) (lc : Nat) (ld : Nat) (conf : List (word (Fin 8))) (bytes : List (word (Fin 8))) (ffi' : ffi_state (List mlstring × IO_fs)) (bytes' : List (word (Fin 8))) (index : Nat) :
    (ag32_ffi_rel ms ffi ∧
        read_ffi_bytearrays (ag32_machine_config ffi_names lc ld) ms = (some conf, some bytes) ∧
          call_FFI ffi (ExtCall (implode (lit "get_arg"))) conf bytes = FFI_return ffi' bytes' ∧
            INDEX_OF (implode (lit "get_arg")) ffi_names = some index ∧
              ALL_DISTINCT ffi_names ∧
                w2n (ag32_state.R ms (n2w 3)) + LENGTH bytes < dimword (Fin 32) ∧
                  LENGTH ffi_names ≤ LENGTH FFI_codes ∧
                    code_start_offset (LENGTH ffi_names) + lc + 4 * ld < memory_size ∧
                      ag32_state.PC ms = n2w (ffi_jumps_offset + (LENGTH ffi_names - (index + 1)) * ffi_offset) ∧
                        (∀ (k : Nat),
                            k < LENGTH (ag32_ffi_jumps ffi_names) →
                              get_mem_word (ag32_state.MEM ms) (n2w (ffi_jumps_offset + 4 * k)) =
                                EL k (ag32_ffi_jumps ffi_names)) ∧
                          ∀ (k : Nat),
                            k < LENGTH ag32_ffi_get_arg_code →
                              get_mem_word (ag32_state.MEM ms)
                                  (n2w
                                    (ffi_code_start_offset + THE (ALOOKUP ffi_entrypoints (implode (lit "get_arg"))) +
                                      4 * k)) =
                                Encode (EL k ag32_ffi_get_arg_code)) →
      ∃ k,
        ag32_ffi_interfer ffi_names (ag32_prog_addresses (LENGTH ffi_names) lc ld) (index, bytes', ms) =
            FUNPOW Next k ms ∧
          ag32_ffi_rel (FUNPOW Next k ms) ffi' ∧
            ∀ (x : word (Fin 32)),
              ¬IN x ag32_ffi_mem_domain ∧ ¬IN x (all_words (ag32_state.R ms (n2w 3)) (LENGTH bytes)) →
                ag32_state.MEM (FUNPOW Next k ms) x = ag32_state.MEM ms x := by replayed

/- HOL4: ag32_ffi_rel ms ffi ∧ read_ffi_bytearrays (ag32_machine_config ffi_names lc ld) ms = (SOME conf,SOME bytes) ∧
  call_FFI ffi (ExtCall «») conf bytes = FFI_return ffi' bytes' ∧ INDEX_OF «» ffi_names = SOME index ∧
  ALL_DISTINCT ffi_names ∧ w2n (ms.R 3w) + LENGTH bytes < dimword (:32) ∧ LENGTH ffi_names ≤ LENGTH FFI_codes ∧
  code_start_offset (LENGTH ffi_names) + lc + 4 * ld < memory_size ∧
  ms.PC = n2w (ffi_jumps_offset + (LENGTH ffi_names − (index + 1)) * ffi_offset) ∧
  (∀k. k < LENGTH (ag32_ffi_jumps ffi_names) ⇒
       get_mem_word ms.MEM (n2w (ffi_jumps_offset + 4 * k)) = (ag32_ffi_jumps ffi_names)❲k❳) ∧
  (∀k. k < LENGTH ag32_ffi__code ⇒
       get_mem_word ms.MEM (n2w (ffi_code_start_offset + THE (ALOOKUP ffi_entrypoints «») + 4 * k)) =
       Encode ag32_ffi__code❲k❳) ⇒
  ∃k. ag32_ffi_interfer ffi_names (ag32_prog_addresses (LENGTH ffi_names) lc ld) (index,bytes',ms) = FUNPOW Next k ms ∧
      ag32_ffi_rel (FUNPOW Next k ms) ffi' ∧
      ∀x. x ∉ ag32_ffi_mem_domain ∧ x ∉ all_words (ms.R 3w) (LENGTH bytes) ⇒ (FUNPOW Next k ms).MEM x = ms.MEM x -/
theorem ag32_ffi_interfer_ (ms : ag32_state) (ffi : ffi_state (List mlstring × IO_fs)) (ffi_names : List mlstring) (lc : Nat) (ld : Nat) (conf : List (word (Fin 8))) (bytes : List (word (Fin 8))) (ffi' : ffi_state (List mlstring × IO_fs)) (bytes' : List (word (Fin 8))) (index : Nat) :
    (ag32_ffi_rel ms ffi ∧
        read_ffi_bytearrays (ag32_machine_config ffi_names lc ld) ms = (some conf, some bytes) ∧
          call_FFI ffi (ExtCall (implode [])) conf bytes = FFI_return ffi' bytes' ∧
            INDEX_OF (implode []) ffi_names = some index ∧
              ALL_DISTINCT ffi_names ∧
                w2n (ag32_state.R ms (n2w 3)) + LENGTH bytes < dimword (Fin 32) ∧
                  LENGTH ffi_names ≤ LENGTH FFI_codes ∧
                    code_start_offset (LENGTH ffi_names) + lc + 4 * ld < memory_size ∧
                      ag32_state.PC ms = n2w (ffi_jumps_offset + (LENGTH ffi_names - (index + 1)) * ffi_offset) ∧
                        (∀ (k : Nat),
                            k < LENGTH (ag32_ffi_jumps ffi_names) →
                              get_mem_word (ag32_state.MEM ms) (n2w (ffi_jumps_offset + 4 * k)) =
                                EL k (ag32_ffi_jumps ffi_names)) ∧
                          ∀ (k : Nat),
                            k < LENGTH ag32_ffi__code →
                              get_mem_word (ag32_state.MEM ms)
                                  (n2w (ffi_code_start_offset + THE (ALOOKUP ffi_entrypoints (implode [])) + 4 * k)) =
                                Encode (EL k ag32_ffi__code)) →
      ∃ k,
        ag32_ffi_interfer ffi_names (ag32_prog_addresses (LENGTH ffi_names) lc ld) (index, bytes', ms) =
            FUNPOW Next k ms ∧
          ag32_ffi_rel (FUNPOW Next k ms) ffi' ∧
            ∀ (x : word (Fin 32)),
              ¬IN x ag32_ffi_mem_domain ∧ ¬IN x (all_words (ag32_state.R ms (n2w 3)) (LENGTH bytes)) →
                ag32_state.MEM (FUNPOW Next k ms) x = ag32_state.MEM ms x := by replayed

/- HOL4: set ffi_names ⊆ set (MAP FST ffi_exitpcs) ∧ ALL_DISTINCT ffi_names ⇒ LENGTH ffi_names ≤ LENGTH FFI_codes -/
theorem SUBSET_ffi_names_IMP_LENGTH_LESS_EQ (ffi_names : List mlstring) :
    SUBSET (LIST_TO_SET ffi_names) (LIST_TO_SET (MAP Prod.fst ffi_exitpcs)) ∧ ALL_DISTINCT ffi_names →
      LENGTH ffi_names ≤ LENGTH FFI_codes := by replayed

/- HOL4: SUM (MAP strlen cl) + LENGTH cl ≤ cline_size ∧ STRLEN inp ≤ stdin_size ∧ set ffi_names ⊆ set (MAP FST ffi_exitpcs) ∧
  ALL_DISTINCT ffi_names ∧ code_start_offset (LENGTH ffi_names) + LENGTH code + 4 * LENGTH data < memory_size ∧
  byte_aligned (n2w (LENGTH code)) ∧ is_ag32_init_state (init_memory code data ffi_names (cl,inp)) ms0 ∧
  target_state_rel ag32_target (init_asm_state code data ffi_names (cl,inp)) (FUNPOW Next startup_clock ms0) ∧
  (∀x. x ∉ ag32_startup_addresses ⇒ (FUNPOW Next startup_clock ms0).MEM x = ms0.MEM x) ⇒
  good_init_state (ag32_machine_config ffi_names (LENGTH code) (LENGTH data)) (FUNPOW Next startup_clock ms0) code 0
    (init_asm_state code data ffi_names (cl,inp) with
     mem_domain := (ag32_machine_config ffi_names (LENGTH code) (LENGTH data)).prog_addresses)
    (λk. Word (word_of_bytes F 0w (GENLIST (λi. (init_asm_state code data ffi_names (cl,inp)).mem (k + n2w i)) 4)))
    ({w |
      (init_asm_state code data ffi_names (cl,inp)).regs 2 ≤₊ w ∧
      w <₊ (init_asm_state code data ffi_names (cl,inp)).regs 4} ∪
     {w |
      n2w (code_start_offset (LENGTH ffi_names) + LENGTH code) ≤₊ w ∧
      w <₊ n2w (code_start_offset (LENGTH ffi_names) + LENGTH code + 4 * LENGTH data)}) ∅ -/
theorem ag32_good_init_state (cl : List mlstring) (inp : List char) (ffi_names : List mlstring) (code : List (word (Fin 8))) (data : List Nat) (ms0 : ag32_state) (startup_clock : Nat) :
    (SUM (MAP strlen cl) + LENGTH cl ≤ cline_size ∧
        LENGTH inp ≤ stdin_size ∧
          SUBSET (LIST_TO_SET ffi_names) (LIST_TO_SET (MAP Prod.fst ffi_exitpcs)) ∧
            ALL_DISTINCT ffi_names ∧
              code_start_offset (LENGTH ffi_names) + LENGTH code + (4 : Nat) * LENGTH data < memory_size ∧
                byte_aligned (n2w (LENGTH code) : word (Fin 32)) ∧
                  is_ag32_init_state (init_memory code data ffi_names (cl, inp)) ms0 ∧
                    target_state_rel ag32_target (init_asm_state code data ffi_names (cl, inp))
                        (FUNPOW Next startup_clock ms0) ∧
                      ∀ (x : word (Fin 32)),
                        ¬IN x ag32_startup_addresses →
                          ag32_state.MEM (FUNPOW Next startup_clock ms0) x = ag32_state.MEM ms0 x) →
      good_init_state (ag32_machine_config ffi_names (LENGTH code) (LENGTH data)) (FUNPOW Next startup_clock ms0) code 0
        { init_asm_state code data ffi_names (cl, inp) with
          mem_domain := machine_config.prog_addresses (ag32_machine_config ffi_names (LENGTH code) (LENGTH data)) }
        (fun k =>
          Word
            (word_of_bytes False (n2w 0)
              (GENLIST (fun i => asm_state.mem (init_asm_state code data ffi_names (cl, inp)) (word_add k (n2w i))) 4)))
        (UNION
          (GSPEC fun w =>
            (w,
              word_ls (asm_state.regs (init_asm_state code data ffi_names (cl, inp)) 2) w ∧
                word_lo w (asm_state.regs (init_asm_state code data ffi_names (cl, inp)) 4)))
          (GSPEC fun w =>
            (w,
              word_ls (n2w (code_start_offset (LENGTH ffi_names) + LENGTH code)) w ∧
                word_lo w (n2w (code_start_offset (LENGTH ffi_names) + LENGTH code + (4 : Nat) * LENGTH data)))))
        EMPTY := by replayed

/- HOL4: SUM (MAP strlen cl) + LENGTH cl ≤ cline_size ∧ STRLEN inp ≤ stdin_size ∧ set ffi_names ⊆ set (MAP FST ffi_exitpcs) ∧
  ALL_DISTINCT ffi_names ∧ code_start_offset (LENGTH ffi_names) + LENGTH code + 4 * LENGTH data < memory_size ∧
  byte_aligned (n2w (LENGTH code)) ∧ is_ag32_init_state (init_memory code data ffi_names (cl,inp)) ms0 ∧
  target_state_rel ag32_target (init_asm_state code data ffi_names (cl,inp)) (FUNPOW Next startup_clock ms0) ∧
  (∀x. x ∉ ag32_startup_addresses ⇒ (FUNPOW Next startup_clock ms0).MEM x = ms0.MEM x) ⇒
  installed code 0 data 0 (SOME (MAP ExtCall ffi_names)) (heap_regs ag32_backend_config.stack_conf.reg_names)
    (ag32_machine_config ffi_names (LENGTH code) (LENGTH data)) [] (FUNPOW Next startup_clock ms0) -/
theorem ag32_installed (cl : List mlstring) (inp : List char) (ffi_names : List mlstring) (code : List (word (Fin 8))) (data : List Nat) (ms0 : ag32_state) (startup_clock : Nat) :
    (SUM (MAP strlen cl) + LENGTH cl ≤ cline_size ∧
        LENGTH inp ≤ stdin_size ∧
          SUBSET (LIST_TO_SET ffi_names) (LIST_TO_SET (MAP Prod.fst ffi_exitpcs)) ∧
            ALL_DISTINCT ffi_names ∧
              code_start_offset (LENGTH ffi_names) + LENGTH code + (4 : Nat) * LENGTH data < memory_size ∧
                byte_aligned (n2w (LENGTH code) : word (Fin 32)) ∧
                  is_ag32_init_state (init_memory code data ffi_names (cl, inp)) ms0 ∧
                    target_state_rel ag32_target (init_asm_state code data ffi_names (cl, inp))
                        (FUNPOW Next startup_clock ms0) ∧
                      ∀ (x : word (Fin 32)),
                        ¬IN x ag32_startup_addresses →
                          ag32_state.MEM (FUNPOW Next startup_clock ms0) x = ag32_state.MEM ms0 x) →
      installed code 0 data 0 (some (MAP ExtCall ffi_names))
        (heap_regs (stack_to_lab.recordtype.config.seldef.reg_names (backend.config.stack_conf ag32_backend_config)))
        (ag32_machine_config ffi_names (LENGTH code) (LENGTH data)) [] (FUNPOW Next startup_clock ms0) := by replayed

/- HOL4: ∀ms.
    SUM (MAP strlen cl) + LENGTH cl ≤ cline_size ∧ STRLEN inp ≤ stdin_size ∧ LENGTH ffi_names ≤ LENGTH FFI_codes ∧
    mc = ag32_machine_config ffi_names (LENGTH code) (LENGTH data) ∧ ms.PC = mc.halt_pc ∧
    (∀x. mc.halt_pc ≤₊ x ∧ x <₊ mc.halt_pc + 16w ⇒ mc.target.get_byte ms x = init_memory code data ffi_names (cl,inp) x) ⇒
    ∀k. (FUNPOW Next k ms).io_events = ms.io_events ∧ (FUNPOW Next k ms).PC = ms.PC ∧ (FUNPOW Next k ms).MEM = ms.MEM ∧
        ∀w. w ≠ 0w ⇒ (FUNPOW Next k ms).R w = ms.R w -/
theorem ag32_halted (cl : List mlstring) (inp : List char) (ffi_names : List mlstring) (mc : machine_config (Fin 32) ag32_state
  (word (Fin 32) × (word (Fin 6) → word (Fin 32)) × (word (Fin 32) × word (Fin 8) → Prop) × Prop × Prop)) (code : List (word (Fin 8))) (data : List Nat) (ms : ag32_state) :
    (SUM (MAP strlen cl) + LENGTH cl ≤ cline_size ∧
        LENGTH inp ≤ stdin_size ∧
          LENGTH ffi_names ≤ LENGTH FFI_codes ∧
            mc = ag32_machine_config ffi_names (LENGTH code) (LENGTH data) ∧
              ag32_state.PC ms = machine_config.halt_pc mc ∧
                ∀ (x : word (Fin 32)),
                  word_ls (machine_config.halt_pc mc) x ∧ word_lo x (word_add (machine_config.halt_pc mc) (n2w 16)) →
                    target.get_byte (machine_config.target mc) ms x = init_memory code data ffi_names (cl, inp) x) →
      ∀ (k : Nat),
        ag32_state.io_events (FUNPOW Next k ms) = ag32_state.io_events ms ∧
          ag32_state.PC (FUNPOW Next k ms) = ag32_state.PC ms ∧
            ag32_state.MEM (FUNPOW Next k ms) = ag32_state.MEM ms ∧
              ∀ (w : word (Fin 6)), ¬w = n2w 0 → ag32_state.R (FUNPOW Next k ms) w = ag32_state.R ms w := by replayed

/- HOL4: pc = n2w (ffi_jumps_offset + (LENGTH f + 0) * ffi_offset) ∧ LENGTH f ≤ LENGTH FFI_codes ∧ SUM (MAP strlen cl) + LENGTH cl ≤ cline_size ∧
  STRLEN inp ≤ stdin_size ⇒
  get_mem_word (init_memory c d f (cl,inp)) pc = Encode (Normal (fSnd,1w,Imm 0w,Reg 3w)) -/
theorem init_memory_install_0 (pc : word (Fin 32)) (f : List mlstring) (cl : List mlstring) (inp : List char) (c : List (word (Fin 8))) (d : List Nat) :
    pc = n2w (ffi_jumps_offset + (LENGTH f + 0) * ffi_offset) ∧
        LENGTH f ≤ LENGTH FFI_codes ∧ SUM (MAP strlen cl) + LENGTH cl ≤ cline_size ∧ LENGTH inp ≤ stdin_size →
      get_mem_word (init_memory c d f (cl, inp)) pc =
        Encode (instruction.Normal (funcT.fSnd, n2w 1, reg_immT.Imm (n2w 0), reg_immT.Reg (n2w 3))) := by replayed

/- HOL4: pc = n2w (ffi_jumps_offset + (LENGTH f + 0) * ffi_offset) ∧ LENGTH f ≤ LENGTH FFI_codes ∧ SUM (MAP strlen cl) + LENGTH cl ≤ cline_size ∧
  STRLEN inp ≤ stdin_size ⇒
  get_mem_word (init_memory c d f (cl,inp)) (pc + 4w) = Encode (Jump (fSnd,0w,Reg 0w)) -/
theorem init_memory_install_1 (pc : word (Fin 32)) (f : List mlstring) (cl : List mlstring) (inp : List char) (c : List (word (Fin 8))) (d : List Nat) :
    pc = n2w (ffi_jumps_offset + (LENGTH f + 0) * ffi_offset) ∧
        LENGTH f ≤ LENGTH FFI_codes ∧ SUM (MAP strlen cl) + LENGTH cl ≤ cline_size ∧ LENGTH inp ≤ stdin_size →
      get_mem_word (init_memory c d f (cl, inp)) (word_add pc (n2w 4)) =
        Encode (instruction.Jump (funcT.fSnd, n2w 0, reg_immT.Reg (n2w 0))) := by replayed

/- HOL4: (∀j. j < 8 ⇒ m1 (pc + n2w j) = m2 (pc + n2w j)) ⇒ get_mem_word m1 (pc + 4w) = get_mem_word m2 (pc + 4w) -/
theorem get_mem_word_change_mem_4 (m1 : word (Fin 32) → word (Fin 8)) (pc : word (Fin 32)) (m2 : word (Fin 32) → word (Fin 8)) :
    (∀ (j : Nat), j < 8 → m1 (word_add pc (n2w j)) = m2 (word_add pc (n2w j))) →
      get_mem_word m1 (word_add pc (n2w 4)) = get_mem_word m2 (word_add pc (n2w 4)) := by replayed

/- HOL4: (∀x. x ∉ ag32_ffi_mem_domain ∧ x ∉ (ag32_machine_config ffi_names (LENGTH code) (LENGTH data)).prog_addresses ⇒ s.MEM x = ms.MEM x) ∧
  (∀x. x ∉ ag32_startup_addresses ⇒ ms.MEM x = ms0.MEM x) ∧ is_ag32_init_state (init_memory code data ffi_names (cl,inp)) ms0 ∧
  4 * LENGTH data + (LENGTH code + code_start_offset (LENGTH ffi_names)) < memory_size ∧ LENGTH ffi_names ≤ LENGTH FFI_codes ∧
  SUM (MAP strlen cl) + LENGTH cl ≤ cline_size ∧ STRLEN inp ≤ stdin_size ⇒
  get_mem_word s.MEM (ag32_machine_config ffi_names (LENGTH code) (LENGTH data)).install_pc = Encode (Normal (fSnd,1w,Imm 0w,Reg 3w)) ∧
  get_mem_word s.MEM ((ag32_machine_config ffi_names (LENGTH code) (LENGTH data)).install_pc + 4w) = Encode (Jump (fSnd,0w,Reg 0w)) -/
theorem get_mem_word_install_stub (ffi_names : List mlstring) (code : List (word (Fin 8))) (data : List Nat) (s : ag32_state) (ms : ag32_state) (ms0 : ag32_state) (cl : List mlstring) (inp : List char) :
    (∀ (x : word (Fin 32)),
          ¬IN x ag32_ffi_mem_domain ∧
              ¬IN x (machine_config.prog_addresses (ag32_machine_config ffi_names (LENGTH code) (LENGTH data))) →
            ag32_state.MEM s x = ag32_state.MEM ms x) ∧
        (∀ (x : word (Fin 32)), ¬IN x ag32_startup_addresses → ag32_state.MEM ms x = ag32_state.MEM ms0 x) ∧
          is_ag32_init_state (init_memory code data ffi_names (cl, inp)) ms0 ∧
            4 * LENGTH data + (LENGTH code + code_start_offset (LENGTH ffi_names)) < memory_size ∧
              LENGTH ffi_names ≤ LENGTH FFI_codes ∧
                SUM (MAP strlen cl) + LENGTH cl ≤ cline_size ∧ LENGTH inp ≤ stdin_size →
      get_mem_word (ag32_state.MEM s)
            (machine_config.install_pc (ag32_machine_config ffi_names (LENGTH code) (LENGTH data))) =
          Encode (instruction.Normal (funcT.fSnd, n2w 1, reg_immT.Imm (n2w 0), reg_immT.Reg (n2w 3))) ∧
        get_mem_word (ag32_state.MEM s)
            (word_add (machine_config.install_pc (ag32_machine_config ffi_names (LENGTH code) (LENGTH data))) (n2w 4)) =
          Encode (instruction.Jump (funcT.fSnd, n2w 0, reg_immT.Reg (n2w 0))) := by replayed

/- HOL4: aligned 2 s.PC ∧ get_mem_word s.MEM s.PC = Encode (Normal (fSnd,1w,Imm 0w,Reg 3w)) ∧
  get_mem_word s.MEM (s.PC + 4w) = Encode (Jump (fSnd,0w,Reg 0w)) ⇒
  FUNPOW Next 2 s = s with <|PC := s.R 0w; R := s.R⦇0w ↦ s.PC + 8w; 1w ↦ s.R 3w⦈|> -/
theorem install_jump_ag32_code_thm (s : ag32_state) :
    aligned 2 (ag32_state.PC s) ∧
        get_mem_word (ag32_state.MEM s) (ag32_state.PC s) =
            Encode (instruction.Normal (funcT.fSnd, n2w 1, reg_immT.Imm (n2w 0), reg_immT.Reg (n2w 3))) ∧
          get_mem_word (ag32_state.MEM s) (word_add (ag32_state.PC s) (n2w 4)) =
            Encode (instruction.Jump (funcT.fSnd, n2w 0, reg_immT.Reg (n2w 0))) →
      FUNPOW Next 2 s =
        { s with
          PC := ag32_state.R s (n2w 0),
          R :=
            UPDATE (n2w 0) (word_add (ag32_state.PC s) (n2w 8))
              (UPDATE (n2w 1) (ag32_state.R s (n2w 3)) (ag32_state.R s)) } := by replayed

/- HOL4: SUM (MAP strlen cl) + LENGTH cl ≤ cline_size ∧ STRLEN inp ≤ stdin_size ∧ set ffi_names ⊆ set (MAP FST ffi_exitpcs) ∧
  ALL_DISTINCT ffi_names ∧ code_start_offset (LENGTH ffi_names) + LENGTH code + 4 * LENGTH data < memory_size ∧
  is_ag32_init_state (init_memory code data ffi_names (cl,inp)) ms0 ∧ Abbrev (ms = FUNPOW Next startup_clock ms0) ∧
  (∀x. x ∉ ag32_startup_addresses ⇒ ms.MEM x = ms0.MEM x) ⇒
  interference_implemented (ag32_machine_config ffi_names (LENGTH code) (LENGTH data)) ag32_ffi_rel ag32_ffi_mem_domain
    ms -/
theorem ag32_interference_implemented (cl : List mlstring) (inp : List char) (ffi_names : List mlstring) (code : List (word (Fin 8))) (data : List Nat) (ms0 : ag32_state) (ms : ag32_state) (startup_clock : Nat) :
    (SUM (MAP strlen cl) + LENGTH cl ≤ cline_size ∧
        LENGTH inp ≤ stdin_size ∧
          SUBSET (LIST_TO_SET ffi_names) (LIST_TO_SET (MAP Prod.fst ffi_exitpcs)) ∧
            ALL_DISTINCT ffi_names ∧
              code_start_offset (LENGTH ffi_names) + LENGTH code + 4 * LENGTH data < memory_size ∧
                is_ag32_init_state (init_memory code data ffi_names (cl, inp)) ms0 ∧
                  Abbrev (ms = FUNPOW Next startup_clock ms0) ∧
                    ∀ (x : word (Fin 32)), ¬IN x ag32_startup_addresses → ag32_state.MEM ms x = ag32_state.MEM ms0 x) →
      interference_implemented (ag32_machine_config ffi_names (LENGTH code) (LENGTH data)) ag32_ffi_rel
        ag32_ffi_mem_domain ms := by replayed

/- HOL4: SUM (MAP strlen cl) + LENGTH cl ≤ cline_size ∧ wfcl cl ∧ STRLEN inp ≤ stdin_size ∧
  set ffi_names ⊆ set (MAP FST ffi_exitpcs) ∧ ALL_DISTINCT ffi_names ∧
  code_start_offset (LENGTH ffi_names) + LENGTH code + 4 * LENGTH data < memory_size ∧
  is_ag32_init_state (init_memory code data ffi_names (cl,inp)) ms0 ∧ Abbrev (ms = FUNPOW Next startup_clock ms0) ∧
  ms.io_events = ms0.io_events ∧ (∀x. x ∉ ag32_startup_addresses ⇒ ms.MEM x = ms0.MEM x) ∧
  machine_sem (ag32_machine_config ffi_names (LENGTH code) (LENGTH data)) (basis_ffi no_ext cl (stdin_fs inp)) ms ⊆
  extend_with_resource_limit {Terminate Success io_events} ⇒
  ∃k1. ∀k.
    k1 ≤ k ⇒
    (let
       ms = FUNPOW Next k ms0;
       outs = MAP get_ag32_io_event ms.io_events
     in
       ms.PC = (ag32_machine_config ffi_names (LENGTH code) (LENGTH data)).halt_pc ∧
       get_mem_word ms.MEM ms.PC = Encode (Jump (fAdd,0w,Imm 0w)) ∧ outs ≼ MAP get_output_io_event io_events ∧
       (ms.R (n2w (ag32_machine_config ffi_names (LENGTH code) (LENGTH data)).ptr_reg) = 0w ⇒
        outs = MAP get_output_io_event io_events)) -/
theorem ag32_next (cl : List mlstring) (inp : List char) (ffi_names : List mlstring) (code : List (word (Fin 8))) (data : List Nat) (ms0 : ag32_state) (ms : ag32_state) (startup_clock : Nat) (io_events : List io_event) :
    SUM (MAP strlen cl) + LENGTH cl ≤ cline_size ∧
        wfcl cl ∧
          LENGTH inp ≤ stdin_size ∧
            SUBSET (LIST_TO_SET ffi_names) (LIST_TO_SET (MAP Prod.fst ffi_exitpcs)) ∧
              ALL_DISTINCT ffi_names ∧
                code_start_offset (LENGTH ffi_names) + LENGTH code + 4 * LENGTH data < memory_size ∧
                  is_ag32_init_state (init_memory code data ffi_names (cl, inp)) ms0 ∧
                    Abbrev (ms = FUNPOW Next startup_clock ms0) ∧
                      ag32_state.io_events ms = ag32_state.io_events ms0 ∧
                        (∀ (x : word (Fin 32)),
                            ¬IN x ag32_startup_addresses → ag32_state.MEM ms x = ag32_state.MEM ms0 x) ∧
                          SUBSET
                            (machine_sem (ag32_machine_config ffi_names (LENGTH code) (LENGTH data))
                              (basis_ffi no_ext cl (stdin_fs inp)) ms)
                            (extend_with_resource_limit (INSERT (Terminate Success io_events) EMPTY)) →
      ∃ k1,
        ∀ (k : Nat),
          k1 ≤ k →
            let ms := FUNPOW Next k ms0;
            let outs := MAP get_ag32_io_event (ag32_state.io_events ms);
            ag32_state.PC ms = machine_config.halt_pc (ag32_machine_config ffi_names (LENGTH code) (LENGTH data)) ∧
              get_mem_word (ag32_state.MEM ms) (ag32_state.PC ms) =
                  Encode (instruction.Jump (funcT.fAdd, n2w 0, reg_immT.Imm (n2w 0))) ∧
                isPREFIX outs (MAP get_output_io_event io_events) ∧
                  (ag32_state.R ms
                        (n2w (machine_config.ptr_reg (ag32_machine_config ffi_names (LENGTH code) (LENGTH data)))) =
                      n2w 0 →
                    outs = MAP get_output_io_event io_events) := by replayed

end ag32_basis_ffiProof
