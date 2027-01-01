import CakeML.Prelude.M22Library
import CakeML.Compiler.Backend.Ag32.Proofs.Ag32FfiCodeProofDefs
import CakeML.Compiler.Backend.Ag32.Proofs.Ag32Prog
import CakeML.Compiler.Backend.Ag32.Ag32Memory
import CakeML.Compiler.Backend.Ag32.Proofs.Ag32FfiReturnSpec
import CakeML.Compiler.Encoders.Ag32.Proofs.Ag32TargetProof
import CakeML.Basis.Marshalling
import CakeML.Compiler.Encoders.Ag32.Ag32
import CakeML.Compiler.Backend.LabToTarget
import CakeML.Misc.Misc
import CakeML.Basis.Pure.Mlstring
import CakeML.Replay.EncoderProofsD2
import CakeML.Replay.LoadProofs

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace ag32_ffi_codeProof
set_option autoImplicit false
open HOL
open Marshalling (w22n)
open ag32 (Encode Next ag32_state instruction)
open ag32_memory (FFI_codes ag32_ffi_ ag32_ffi__code ag32_ffi_close ag32_ffi_close_code ag32_ffi_close_entrypoint ag32_ffi_copy ag32_ffi_copy_code ag32_ffi_get_arg ag32_ffi_get_arg_code ag32_ffi_get_arg_count ag32_ffi_get_arg_count_code ag32_ffi_get_arg_count_entrypoint ag32_ffi_get_arg_entrypoint ag32_ffi_get_arg_find ag32_ffi_get_arg_find1 ag32_ffi_get_arg_length ag32_ffi_get_arg_length_code ag32_ffi_get_arg_length_entrypoint ag32_ffi_get_arg_length_loop ag32_ffi_get_arg_length_loop1 ag32_ffi_get_arg_length_loop_code ag32_ffi_get_arg_length_setup ag32_ffi_get_arg_length_setup_code ag32_ffi_get_arg_length_store ag32_ffi_get_arg_setup ag32_ffi_get_arg_store ag32_ffi_open_in ag32_ffi_open_in_code ag32_ffi_open_in_entrypoint ag32_ffi_open_out ag32_ffi_open_out_code ag32_ffi_open_out_entrypoint ag32_ffi_read ag32_ffi_read_check_conf ag32_ffi_read_check_conf_code ag32_ffi_read_check_length ag32_ffi_read_check_length_code ag32_ffi_read_code ag32_ffi_read_entrypoint ag32_ffi_read_load_lengths ag32_ffi_read_load_lengths_code ag32_ffi_read_num_written ag32_ffi_read_num_written_code ag32_ffi_read_set_id ag32_ffi_read_set_id_code ag32_ffi_return ag32_ffi_return_code ag32_ffi_write ag32_ffi_write_check_conf ag32_ffi_write_check_conf_code ag32_ffi_write_check_lengths ag32_ffi_write_check_lengths_code ag32_ffi_write_code ag32_ffi_write_entrypoint ag32_ffi_write_load_noff ag32_ffi_write_load_noff_code ag32_ffi_write_num_written ag32_ffi_write_num_written_code ag32_ffi_write_set_id ag32_ffi_write_set_id_code ag32_ffi_write_write_header ag32_ffi_write_write_header_code cline_size ffi_code_start_offset ffi_entrypoints ffi_jumps_offset get_mem_arg get_mem_word heap_start_offset mk_jump_ag32_code output_buffer_size output_offset startup_code_size stdin_offset stdin_size)
open lab_to_target (ffi_offset)
open misc (asm_write_bytearray bytes_in_memory)
open mlstring (implode mlstring)

/- HOL4: byte_aligned x ⇒ (31 >< 2) x @@ 0w = x -/
theorem byte_aligned_imp (x : word (Fin 32)) :
    byte_aligned x → word_concat (word_extract 31 2 x : word (Fin 30)) (n2w 0 : word (Fin 2)) = x := by replayed

/- HOL4: (∀k. k < LENGTH ag32_ffi_return_code ⇒ get_mem_word s.MEM (s.PC + n2w (4 * k)) = Encode ag32_ffi_return_code❲k❳) ∧
  byte_aligned s.PC ⇒
  ∃k. FUNPOW Next k s = ag32_ffi_return s -/
theorem ag32_ffi_return_code_thm (s : ag32_state) :
    (∀ (k : Nat),
          k < LENGTH ag32_ffi_return_code →
            get_mem_word (ag32_state.MEM s) (word_add (ag32_state.PC s) (n2w (4 * k))) =
              Encode (EL k ag32_ffi_return_code)) ∧
        byte_aligned (ag32_state.PC s) →
      ∃ k, FUNPOW Next k s = ag32_ffi_return s := by replayed

/- HOL4: ∀s. (∀k. k < LENGTH ag32_ffi_copy_code ⇒ get_mem_word s.MEM (s.PC + n2w (4 * k)) = Encode ag32_ffi_copy_code❲k❳) ∧
      byte_aligned s.PC ∧ w2n s.PC + 4 * LENGTH ag32_ffi_copy_code < dimword (:32) ∧
      w2n (s.R 5w) + w2n (s.R 1w) < dimword (:32) ∧
      DISJOINT {s.R 5w + n2w k | k | k < w2n (s.R 1w)} {s.PC + n2w k | k DIV 4 < LENGTH ag32_ffi_copy_code} ⇒
      ∃k. FUNPOW Next k s = ag32_ffi_copy s -/
theorem ag32_ffi_copy_code_thm (s : ag32_state) :
    (∀ (k : Nat),
          k < LENGTH ag32_ffi_copy_code →
            get_mem_word (ag32_state.MEM s) (word_add (ag32_state.PC s) (n2w (4 * k))) =
              Encode (EL k ag32_ffi_copy_code)) ∧
        byte_aligned (ag32_state.PC s) ∧
          w2n (ag32_state.PC s) + 4 * LENGTH ag32_ffi_copy_code < dimword (Fin 32) ∧
            w2n (ag32_state.R s (n2w 5)) + w2n (ag32_state.R s (n2w 1)) < dimword (Fin 32) ∧
              DISJOINT (GSPEC fun k => (word_add (ag32_state.R s (n2w 5)) (n2w k), k < w2n (ag32_state.R s (n2w 1))))
                (GSPEC fun k => (word_add (ag32_state.PC s) (n2w k), k / 4 < LENGTH ag32_ffi_copy_code)) →
      ∃ k, FUNPOW Next k s = ag32_ffi_copy s := by replayed

/- HOL4: (x < NUMERAL (BIT2 n) ⇔ x < NUMERAL (BIT1 n) ∨ x = NUMERAL (BIT1 n)) ∧ (x < NUMERAL (BIT1 n) ⇔ x < PRE (NUMERAL (BIT1 n)) ∨ x = PRE (NUMERAL (BIT1 n))) -/
theorem ltNumeral (x : Nat) (n : Nat) :
    (x < NUMERAL (BIT2 n)) = (x < NUMERAL (BIT1 n) ∨ x = NUMERAL (BIT1 n)) ∧
      (x < NUMERAL (BIT1 n)) = (x < PRE (NUMERAL (BIT1 n)) ∨ x = PRE (NUMERAL (BIT1 n))) := by replayed

/- HOL4: u ≤ v ⇒ (x + n2w u = y + n2w v ⇔ x = y + n2w (v − u)) -/
theorem sub_common (u : Nat) (v : Nat) (x : word (Fin 32)) (y : word (Fin 32)) :
    u ≤ v → (word_add x (n2w u) = word_add y (n2w v)) = (x = word_add y (n2w (v - u))) := by replayed

/- HOL4: v2w [b] = 0w ⇔ ¬b -/
theorem v2w_EQ0 (b : Prop) : ((v2w [b] : word (Fin 32)) = n2w 0) = ¬b := by replayed

/- HOL4: s.R 3w ∉ {s.PC + n2w k | k DIV 4 < LENGTH ag32_ffi_read_num_written_code} ∧
  (31 >< 2) (w2w (n2w stdin_offset)) @@ 0w ∉ {s.PC + n2w k | k DIV 4 < LENGTH ag32_ffi_read_num_written_code} ∧
  (∀k. k < LENGTH ag32_ffi_read_num_written_code ⇒
       get_mem_word s.MEM (s.PC + n2w (4 * k)) = Encode ag32_ffi_read_num_written_code❲k❳) ∧ byte_aligned s.PC ⇒
  ∃k. FUNPOW Next k s = ag32_ffi_read_num_written s -/
theorem ag32_ffi_read_num_written_code_thm (s : ag32_state) :
    ¬IN (ag32_state.R s (n2w 3))
            (GSPEC fun k => (word_add (ag32_state.PC s) (n2w k), k / (4 : Nat) < LENGTH ag32_ffi_read_num_written_code)) ∧
        ¬IN
              (word_concat (word_extract 31 2 (w2w (n2w stdin_offset : word (Fin 23)) : word (Fin 32)) : word (Fin 30))
                  (n2w 0 : word (Fin 2)) :
                word (Fin 32))
              (GSPEC fun k =>
                (word_add (ag32_state.PC s) (n2w k), k / (4 : Nat) < LENGTH ag32_ffi_read_num_written_code)) ∧
          (∀ (k : Nat),
              k < LENGTH ag32_ffi_read_num_written_code →
                get_mem_word (ag32_state.MEM s) (word_add (ag32_state.PC s) (n2w ((4 : Nat) * k))) =
                  Encode (EL k ag32_ffi_read_num_written_code)) ∧
            byte_aligned (ag32_state.PC s) →
      ∃ k, FUNPOW Next k s = ag32_ffi_read_num_written s := by replayed

/- HOL4: (∀k. k < LENGTH ag32_ffi_write_set_id_code ⇒
       get_mem_word s.MEM (s.PC + n2w (4 * k)) = Encode ag32_ffi_write_set_id_code❲k❳) ∧ byte_aligned s.PC ⇒
  ∃k. FUNPOW Next k s = ag32_ffi_write_set_id s -/
theorem ag32_ffi_write_set_id_code_thm (s : ag32_state) :
    (∀ (k : Nat),
          k < LENGTH ag32_ffi_write_set_id_code →
            get_mem_word (ag32_state.MEM s) (word_add (ag32_state.PC s) (n2w (4 * k))) =
              Encode (EL k ag32_ffi_write_set_id_code)) ∧
        byte_aligned (ag32_state.PC s) →
      ∃ k, FUNPOW Next k s = ag32_ffi_write_set_id s := by replayed

/- HOL4: (∀k. k < LENGTH ag32_ffi_write_check_conf_code ⇒
       get_mem_word s.MEM (s.PC + n2w (4 * k)) = Encode ag32_ffi_write_check_conf_code❲k❳) ∧ byte_aligned s.PC ⇒
  ∃k. FUNPOW Next k s = ag32_ffi_write_check_conf s -/
theorem ag32_ffi_write_check_conf_code_thm (s : ag32_state) :
    (∀ (k : Nat),
          k < LENGTH ag32_ffi_write_check_conf_code →
            get_mem_word (ag32_state.MEM s) (word_add (ag32_state.PC s) (n2w (4 * k))) =
              Encode (EL k ag32_ffi_write_check_conf_code)) ∧
        byte_aligned (ag32_state.PC s) →
      ∃ k, FUNPOW Next k s = ag32_ffi_write_check_conf s := by replayed

/- HOL4: (∀k. k < LENGTH ag32_ffi_write_load_noff_code ⇒
       get_mem_word s.MEM (s.PC + n2w (4 * k)) = Encode ag32_ffi_write_load_noff_code❲k❳) ∧ byte_aligned s.PC ⇒
  ∃k. FUNPOW Next k s = ag32_ffi_write_load_noff s -/
theorem ag32_ffi_write_load_noff_code_thm (s : ag32_state) :
    (∀ (k : Nat),
          k < LENGTH ag32_ffi_write_load_noff_code →
            get_mem_word (ag32_state.MEM s) (word_add (ag32_state.PC s) (n2w (4 * k))) =
              Encode (EL k ag32_ffi_write_load_noff_code)) ∧
        byte_aligned (ag32_state.PC s) →
      ∃ k, FUNPOW Next k s = ag32_ffi_write_load_noff s := by replayed

/- HOL4: (∀k. k < LENGTH ag32_ffi_write_check_lengths_code ⇒
       get_mem_word s.MEM (s.PC + n2w (4 * k)) = Encode ag32_ffi_write_check_lengths_code❲k❳) ∧ byte_aligned s.PC ⇒
  ∃k. FUNPOW Next k s = ag32_ffi_write_check_lengths s -/
theorem ag32_ffi_write_check_lengths_code_thm (s : ag32_state) :
    (∀ (k : Nat),
          k < LENGTH ag32_ffi_write_check_lengths_code →
            get_mem_word (ag32_state.MEM s) (word_add (ag32_state.PC s) (n2w (4 * k))) =
              Encode (EL k ag32_ffi_write_check_lengths_code)) ∧
        byte_aligned (ag32_state.PC s) →
      ∃ k, FUNPOW Next k s = ag32_ffi_write_check_lengths s := by replayed

/- HOL4: (∀k. k < LENGTH ag32_ffi_write_write_header_code ⇒
       get_mem_word s.MEM (s.PC + n2w (4 * k)) = Encode ag32_ffi_write_write_header_code❲k❳) ∧
  s.PC =
  n2w
    (ffi_code_start_offset + ag32_ffi_write_entrypoint + 4 * LENGTH ag32_ffi_write_set_id_code +
     4 * LENGTH ag32_ffi_write_check_conf_code + 4 * LENGTH ag32_ffi_write_load_noff_code +
     4 * LENGTH ag32_ffi_write_check_lengths_code) ∧ s.R 5w = n2w output_offset ⇒
  ∃k. FUNPOW Next k s = ag32_ffi_write_write_header s -/
theorem ag32_ffi_write_write_header_code_thm (s : ag32_state) :
    (∀ (k : Nat),
          k < LENGTH ag32_ffi_write_write_header_code →
            get_mem_word (ag32_state.MEM s) (word_add (ag32_state.PC s) (n2w (4 * k))) =
              Encode (EL k ag32_ffi_write_write_header_code)) ∧
        ag32_state.PC s =
            n2w
              (ffi_code_start_offset + ag32_ffi_write_entrypoint + 4 * LENGTH ag32_ffi_write_set_id_code +
                    4 * LENGTH ag32_ffi_write_check_conf_code +
                  4 * LENGTH ag32_ffi_write_load_noff_code +
                4 * LENGTH ag32_ffi_write_check_lengths_code) ∧
          ag32_state.R s (n2w 5) = n2w output_offset →
      ∃ k, FUNPOW Next k s = ag32_ffi_write_write_header s := by replayed

/- HOL4: (∀k. k < LENGTH ag32_ffi_write_num_written_code ⇒
       get_mem_word s.MEM (s.PC + n2w (4 * k)) = Encode ag32_ffi_write_num_written_code❲k❳) ∧ byte_aligned s.PC ∧
  w2n s.PC + 4 * LENGTH ag32_ffi_write_num_written_code < dimword (:32) ∧
  (∀k. k DIV 4 < LENGTH ag32_ffi_write_num_written_code ⇒ s.R 3w + 1w ≠ s.PC + n2w k) ∧
  (∀k. k DIV 4 < LENGTH ag32_ffi_write_num_written_code ⇒ s.R 3w + 2w ≠ s.PC + n2w k) ⇒
  ∃k. FUNPOW Next k s = ag32_ffi_write_num_written s -/
theorem ag32_ffi_write_num_written_code_thm (s : ag32_state) :
    ((∀ (k : Nat),
          k < LENGTH ag32_ffi_write_num_written_code →
            get_mem_word (ag32_state.MEM s) (word_add (ag32_state.PC s) (n2w (4 * k))) =
              Encode (EL k ag32_ffi_write_num_written_code)) ∧
        byte_aligned (ag32_state.PC s) ∧
          w2n (ag32_state.PC s) + 4 * LENGTH ag32_ffi_write_num_written_code < dimword (Fin 32) ∧
            (∀ (k : Nat),
                k / 4 < LENGTH ag32_ffi_write_num_written_code →
                  ¬word_add (ag32_state.R s (n2w 3)) (n2w 1) = word_add (ag32_state.PC s) (n2w k)) ∧
              ∀ (k : Nat),
                k / 4 < LENGTH ag32_ffi_write_num_written_code →
                  ¬word_add (ag32_state.R s (n2w 3)) (n2w 2) = word_add (ag32_state.PC s) (n2w k)) →
      ∃ k, FUNPOW Next k s = ag32_ffi_write_num_written s := by replayed

/- HOL4: (∀k. k < LENGTH ag32_ffi_write_code ⇒ get_mem_word s.MEM (s.PC + n2w (4 * k)) = Encode ag32_ffi_write_code❲k❳) ∧
  s.PC = n2w (ffi_code_start_offset + ag32_ffi_write_entrypoint) ∧ bytes_in_memory (s.R 1w) conf s.MEM md ∧
  w2n (s.R 2w) = LENGTH conf ∧ bytes_in_memory (s.R 3w) (n1::n0::off1::off0::tll) s.MEM md ∧
  w2n (s.R 4w) = 4 + LENGTH tll ∧ w2n (s.R 3w) + 4 + LENGTH tll < dimword (:32) ∧
  DISJOINT md {s.PC + n2w k | k DIV 4 < LENGTH ag32_ffi_write_code} ∧
  DISJOINT md {w | n2w startup_code_size ≤₊ w ∧ w <₊ n2w heap_start_offset} ⇒
  ∃k. FUNPOW Next k s = ag32_ffi_write s -/
theorem ag32_ffi_write_code_thm (s : ag32_state) (conf : List (word (Fin 8))) (md : word (Fin 32) → Prop) (n1 : word (Fin 8)) (n0 : word (Fin 8)) (off1 : word (Fin 8)) (off0 : word (Fin 8)) (tll : List (word (Fin 8))) :
    (∀ (k : Nat),
          k < LENGTH ag32_ffi_write_code →
            get_mem_word (ag32_state.MEM s) (word_add (ag32_state.PC s) (n2w (4 * k))) =
              Encode (EL k ag32_ffi_write_code)) ∧
        ag32_state.PC s = n2w (ffi_code_start_offset + ag32_ffi_write_entrypoint) ∧
          bytes_in_memory (ag32_state.R s (n2w 1)) conf (ag32_state.MEM s) md ∧
            w2n (ag32_state.R s (n2w 2)) = LENGTH conf ∧
              bytes_in_memory (ag32_state.R s (n2w 3)) (n1 :: n0 :: off1 :: off0 :: tll) (ag32_state.MEM s) md ∧
                w2n (ag32_state.R s (n2w 4)) = 4 + LENGTH tll ∧
                  w2n (ag32_state.R s (n2w 3)) + 4 + LENGTH tll < dimword (Fin 32) ∧
                    DISJOINT md
                        (GSPEC fun k => (word_add (ag32_state.PC s) (n2w k), k / 4 < LENGTH ag32_ffi_write_code)) ∧
                      DISJOINT md
                        (GSPEC fun w => (w, word_ls (n2w startup_code_size) w ∧ word_lo w (n2w heap_start_offset))) →
      ∃ k, FUNPOW Next k s = ag32_ffi_write s := by replayed

/- HOL4: (∀k. k < LENGTH ag32_ffi_read_set_id_code ⇒
       get_mem_word s.MEM (s.PC + n2w (4 * k)) = Encode ag32_ffi_read_set_id_code❲k❳) ∧ byte_aligned s.PC ⇒
  ∃k. FUNPOW Next k s = ag32_ffi_read_set_id s -/
theorem ag32_ffi_read_set_id_code_thm (s : ag32_state) :
    (∀ (k : Nat),
          k < LENGTH ag32_ffi_read_set_id_code →
            get_mem_word (ag32_state.MEM s) (word_add (ag32_state.PC s) (n2w (4 * k))) =
              Encode (EL k ag32_ffi_read_set_id_code)) ∧
        byte_aligned (ag32_state.PC s) →
      ∃ k, FUNPOW Next k s = ag32_ffi_read_set_id s := by replayed

/- HOL4: (∀k. k < LENGTH ag32_ffi_read_check_conf_code ⇒
       get_mem_word s.MEM (s.PC + n2w (4 * k)) = Encode ag32_ffi_read_check_conf_code❲k❳) ∧ byte_aligned s.PC ⇒
  ∃k. FUNPOW Next k s = ag32_ffi_read_check_conf s -/
theorem ag32_ffi_read_check_conf_code_thm (s : ag32_state) :
    (∀ (k : Nat),
          k < LENGTH ag32_ffi_read_check_conf_code →
            get_mem_word (ag32_state.MEM s) (word_add (ag32_state.PC s) (n2w (4 * k))) =
              Encode (EL k ag32_ffi_read_check_conf_code)) ∧
        byte_aligned (ag32_state.PC s) →
      ∃ k, FUNPOW Next k s = ag32_ffi_read_check_conf s := by replayed

/- HOL4: (∀k. k < LENGTH ag32_ffi_read_load_lengths_code ⇒
       get_mem_word s.MEM (s.PC + n2w (4 * k)) = Encode ag32_ffi_read_load_lengths_code❲k❳) ∧ byte_aligned s.PC ⇒
  ∃k. FUNPOW Next k s = ag32_ffi_read_load_lengths s -/
theorem ag32_ffi_read_load_lengths_code_thm (s : ag32_state) :
    (∀ (k : Nat),
          k < LENGTH ag32_ffi_read_load_lengths_code →
            get_mem_word (ag32_state.MEM s) (word_add (ag32_state.PC s) (n2w (4 * k))) =
              Encode (EL k ag32_ffi_read_load_lengths_code)) ∧
        byte_aligned (ag32_state.PC s) →
      ∃ k, FUNPOW Next k s = ag32_ffi_read_load_lengths s := by replayed

/- HOL4: (∀k. k < LENGTH ag32_ffi_read_check_length_code ⇒
       get_mem_word s.MEM (s.PC + n2w (4 * k)) = Encode ag32_ffi_read_check_length_code❲k❳) ∧ byte_aligned s.PC ⇒
  ∃k. FUNPOW Next k s = ag32_ffi_read_check_length s -/
theorem ag32_ffi_read_check_length_code_thm (s : ag32_state) :
    (∀ (k : Nat),
          k < LENGTH ag32_ffi_read_check_length_code →
            get_mem_word (ag32_state.MEM s) (word_add (ag32_state.PC s) (n2w (4 * k))) =
              Encode (EL k ag32_ffi_read_check_length_code)) ∧
        byte_aligned (ag32_state.PC s) →
      ∃ k, FUNPOW Next k s = ag32_ffi_read_check_length s := by replayed

/- HOL4: ∀bs a. k ∉ md ∧ bytes_in_memory a bs mf md ⇒ bytes_in_memory a bs mf⦇k ↦ v⦈ md -/
theorem bytes_in_memory_update {α : Type} [Nonempty α] (k : word α) (md : word α → Prop) (mf : word α → word (Fin 8)) (v : word (Fin 8)) (bs : List (word (Fin 8))) (a : word α) :
    ¬IN k md ∧ bytes_in_memory a bs mf md → bytes_in_memory a bs (UPDATE k v mf) md := by replayed

/- HOL4: ∀bs sfx a. bytes_in_memory a (bs ++ sfx) mf md ⇒ bytes_in_memory a bs mf md -/
theorem bytes_in_memory_prefix {α : Type} [Nonempty α] (mf : word α → word (Fin 8)) (md : word α → Prop) (bs : List (word (Fin 8))) (sfx : List (word (Fin 8))) (a : word α) :
    bytes_in_memory a (APPEND bs sfx) mf md → bytes_in_memory a bs mf md := by replayed

/- HOL4: ∀a bs. x ∉ {a + n2w i | i < LENGTH bs} ⇒ asm_write_bytearray a bs f x = f x -/
theorem asm_write_bytearray_avoiding {α : Type} [Nonempty α] (x : word α) (f : word α → word (Fin 8)) (a : word α) (bs : List (word (Fin 8))) :
    ¬IN x (GSPEC fun i => (word_add a (n2w i), i < LENGTH bs)) → asm_write_bytearray a bs f x = f x := by replayed

/- HOL4: ∀b1 b2. w22n [b1; b2] < 65536 -/
theorem w22n_bound (b1 : word (Fin 8)) (b2 : word (Fin 8)) : w22n [b1, b2] < 65536 := by replayed

/- HOL4: x < SUC y ⇔ x = 0 ∨ ∃x0. x = SUC x0 ∧ x0 < y -/
theorem ltSUC (x : Nat) (y : Nat) : (x < Nat.succ y) = (x = 0 ∨ ∃ x0, x = Nat.succ x0 ∧ x0 < y) := by replayed

/- HOL4: n2w ∘ SUC = $+ 1w ∘ n2w -/
theorem n2w_o_SUC {α : Type} [Nonempty α] :
    (n2w ∘ Nat.succ : Nat → word α) = (word_add (n2w 1) : word α → word α) ∘ n2w := by replayed

/- HOL4: $+ m ∘ $+ n ∘ f = $+ (m + n) ∘ f -/
theorem word_add_o {β α : Type} [Nonempty β] [Nonempty α] (m : word β) (n : word β) (f : α → word β) :
    word_add m ∘ word_add n ∘ f = word_add (word_add m n) ∘ f := by replayed

/- HOL4: ∀sz base f. bytes_in_memory base (GENLIST (m ∘ $+ base ∘ n2w) sz) m md ⇔ ∀a. a < sz ⇒ base + n2w a ∈ md -/
theorem bytes_in_memory_GENLIST {α β : Type} [Nonempty α] [Nonempty β] (m : word α → word (Fin 8)) (md : word α → Prop) (sz : Nat) (base : word α) (f : β) :
    bytes_in_memory base (GENLIST (m ∘ word_add base ∘ n2w) sz) m md = ∀ (a : Nat), a < sz → IN (word_add base (n2w a)) md := by replayed

/- HOL4: y ≤ x ⇒ (n2w x = n2w y + z ⇔ z = n2w (x − y)) -/
theorem WORD_ADD_CANCEL_LBARE {α : Type} [Nonempty α] (y : Nat) (x : Nat) (z : word α) :
    y ≤ x → (n2w x = word_add (n2w y) z) = (z = n2w (x - y)) := by replayed

/- HOL4: (∀k. k < LENGTH ag32_ffi_read_code ⇒ get_mem_word s.MEM (s.PC + n2w (4 * k)) = Encode ag32_ffi_read_code❲k❳) ∧
  s.PC = n2w (ffi_code_start_offset + ag32_ffi_read_entrypoint) ∧ bytes_in_memory (s.R 1w) conf s.MEM md ∧
  w2n (s.R 2w) = LENGTH conf ∧ bytes_in_memory (s.R 3w) (n1::n0::off1::off0::tll) s.MEM md ∧
  w2n (s.R 4w) = 4 + LENGTH tll ∧ w2n (s.R 3w) + 4 + LENGTH tll < dimword (:32) ∧
  w2n (get_mem_word s.MEM (n2w stdin_offset)) ≤ w2n (get_mem_word s.MEM (n2w (stdin_offset + 4))) ∧
  w2n (get_mem_word s.MEM (n2w (stdin_offset + 4))) ≤ stdin_size ∧
  w2n (s.R 3w + 4w) + output_buffer_size + 1 < 4294967296 ∧
  output_buffer_size + stdin_size + stdin_offset + 8 ≤ w2n (s.R 3w) ∧
  DISJOINT md {s.PC + n2w k | k DIV 4 < LENGTH ag32_ffi_read_code} ∧
  DISJOINT md {w | n2w startup_code_size ≤₊ w ∧ w <₊ n2w heap_start_offset} ⇒
  ∃k. FUNPOW Next k s = ag32_ffi_read s -/
theorem ag32_ffi_read_code_thm (s : ag32_state) (conf : List (word (Fin 8))) (md : word (Fin 32) → Prop) (n1 : word (Fin 8)) (n0 : word (Fin 8)) (off1 : word (Fin 8)) (off0 : word (Fin 8)) (tll : List (word (Fin 8))) :
    (∀ (k : Nat),
          k < LENGTH ag32_ffi_read_code →
            get_mem_word (ag32_state.MEM s) (word_add (ag32_state.PC s) (n2w (4 * k))) =
              Encode (EL k ag32_ffi_read_code)) ∧
        ag32_state.PC s = n2w (ffi_code_start_offset + ag32_ffi_read_entrypoint) ∧
          bytes_in_memory (ag32_state.R s (n2w 1)) conf (ag32_state.MEM s) md ∧
            w2n (ag32_state.R s (n2w 2)) = LENGTH conf ∧
              bytes_in_memory (ag32_state.R s (n2w 3)) (n1 :: n0 :: off1 :: off0 :: tll) (ag32_state.MEM s) md ∧
                w2n (ag32_state.R s (n2w 4)) = 4 + LENGTH tll ∧
                  w2n (ag32_state.R s (n2w 3)) + 4 + LENGTH tll < dimword (Fin 32) ∧
                    w2n (get_mem_word (ag32_state.MEM s) (n2w stdin_offset)) ≤
                        w2n (get_mem_word (ag32_state.MEM s) (n2w (stdin_offset + 4))) ∧
                      w2n (get_mem_word (ag32_state.MEM s) (n2w (stdin_offset + 4))) ≤ stdin_size ∧
                        w2n (word_add (ag32_state.R s (n2w 3)) (n2w 4)) + output_buffer_size + 1 < 4294967296 ∧
                          output_buffer_size + stdin_size + stdin_offset + 8 ≤ w2n (ag32_state.R s (n2w 3)) ∧
                            DISJOINT md
                                (GSPEC fun k => (word_add (ag32_state.PC s) (n2w k), k / 4 < LENGTH ag32_ffi_read_code)) ∧
                              DISJOINT md
                                (GSPEC fun w =>
                                  (w, word_ls (n2w startup_code_size) w ∧ word_lo w (n2w heap_start_offset))) →
      ∃ k, FUNPOW Next k s = ag32_ffi_read s := by replayed

/- HOL4: ag32_ffi_return (LET f v) = LET (ag32_ffi_return ∘ f) v -/
theorem ag32_ffi_return_LET {α : Type} [Nonempty α] (f : α → ag32_state) (v : α) :
    ag32_ffi_return (f v) = (ag32_ffi_return ∘ f) v := by replayed

/- HOL4: 0 < c ⇒ (c * x + y) DIV c = x + y DIV c ∧ c * x DIV c = x -/
theorem div_lemma (c : Nat) (x : Nat) (y : Nat) : 0 < c → (c * x + y) / c = x + y / c ∧ c * x / c = x := by replayed

/- HOL4: s.R 3w ∉ {s.PC + n2w k | k DIV 4 < LENGTH ag32_ffi_get_arg_count_code} ∧
  (∀k. k < LENGTH ag32_ffi_get_arg_count_code ⇒
       get_mem_word s.MEM (s.PC + n2w (4 * k)) = Encode ag32_ffi_get_arg_count_code❲k❳) ∧ byte_aligned s.PC ∧
  s.PC = n2w (ffi_code_start_offset + ag32_ffi_get_arg_count_entrypoint) ⇒
  ∃k. FUNPOW Next k s = ag32_ffi_get_arg_count s -/
theorem ag32_ffi_get_arg_count_code_thm (s : ag32_state) :
    ¬IN (ag32_state.R s (n2w 3))
            (GSPEC fun k => (word_add (ag32_state.PC s) (n2w k), k / 4 < LENGTH ag32_ffi_get_arg_count_code)) ∧
        (∀ (k : Nat),
            k < LENGTH ag32_ffi_get_arg_count_code →
              get_mem_word (ag32_state.MEM s) (word_add (ag32_state.PC s) (n2w (4 * k))) =
                Encode (EL k ag32_ffi_get_arg_count_code)) ∧
          byte_aligned (ag32_state.PC s) ∧
            ag32_state.PC s = n2w (ffi_code_start_offset + ag32_ffi_get_arg_count_entrypoint) →
      ∃ k, FUNPOW Next k s = ag32_ffi_get_arg_count s := by replayed

/- HOL4: w2w (n2w (ffi_code_start_offset − 1)) ∉ {s.PC + n2w k | k DIV 4 < LENGTH ag32_ffi_get_arg_length_setup_code} ∧
  (∀k. k < LENGTH ag32_ffi_get_arg_length_setup_code ⇒
       get_mem_word s.MEM (s.PC + n2w (4 * k)) = Encode ag32_ffi_get_arg_length_setup_code❲k❳) ∧ byte_aligned s.PC ⇒
  ∃k. FUNPOW Next k s = ag32_ffi_get_arg_length_setup s -/
theorem ag32_ffi_get_arg_length_setup_code_thm (s : ag32_state) :
    ¬IN (w2w (n2w (ffi_code_start_offset - (1 : Nat)) : word (Fin 23)) : word (Fin 32))
            (GSPEC fun k =>
              (word_add (ag32_state.PC s) (n2w k), k / (4 : Nat) < LENGTH ag32_ffi_get_arg_length_setup_code)) ∧
        (∀ (k : Nat),
            k < LENGTH ag32_ffi_get_arg_length_setup_code →
              get_mem_word (ag32_state.MEM s) (word_add (ag32_state.PC s) (n2w ((4 : Nat) * k))) =
                Encode (EL k ag32_ffi_get_arg_length_setup_code)) ∧
          byte_aligned (ag32_state.PC s) →
      ∃ k, FUNPOW Next k s = ag32_ffi_get_arg_length_setup s := by replayed

/- HOL4: s.MEM (s.R 5w + n2w zoff) = 0w ∧
  (∀k. k < LENGTH ag32_ffi_get_arg_length_loop1_code ⇒
       get_mem_word s.MEM (s.PC + n2w (4 * k)) = Encode ag32_ffi_get_arg_length_loop1_code❲k❳) ∧ byte_aligned s.PC ⇒
  ∃k. FUNPOW Next k s = ag32_ffi_get_arg_length_loop1 s -/
theorem ag32_ffi_get_arg_length_loop1_code_thm (s : ag32_state) (zoff : Nat) :
    ag32_state.MEM s (word_add (ag32_state.R s (n2w 5)) (n2w zoff)) = n2w 0 ∧
        (∀ (k : Nat),
            k < LENGTH ag32_ffi_get_arg_length_loop1_code →
              get_mem_word (ag32_state.MEM s) (word_add (ag32_state.PC s) (n2w (4 * k))) =
                Encode (EL k ag32_ffi_get_arg_length_loop1_code)) ∧
          byte_aligned (ag32_state.PC s) →
      ∃ k, FUNPOW Next k s = ag32_ffi_get_arg_length_loop1 s := by replayed

/- HOL4: has_n_args s.MEM (s.R 5w) argc ∧ w2n (s.R 6w) ≤ argc ∧
  (∀k. k < LENGTH ag32_ffi_get_arg_length_loop_code ⇒
       get_mem_word s.MEM (s.PC + n2w (4 * k)) = Encode ag32_ffi_get_arg_length_loop_code❲k❳) ∧ byte_aligned s.PC ⇒
  ∃k. FUNPOW Next k s = ag32_ffi_get_arg_length_loop s -/
theorem ag32_ffi_get_arg_length_loop_code_thm (s : ag32_state) (argc : Nat) :
    has_n_args (ag32_state.MEM s) (ag32_state.R s (n2w 5)) argc ∧
        w2n (ag32_state.R s (n2w 6)) ≤ argc ∧
          (∀ (k : Nat),
              k < LENGTH ag32_ffi_get_arg_length_loop_code →
                get_mem_word (ag32_state.MEM s) (word_add (ag32_state.PC s) (n2w (4 * k))) =
                  Encode (EL k ag32_ffi_get_arg_length_loop_code)) ∧
            byte_aligned (ag32_state.PC s) →
      ∃ k, FUNPOW Next k s = ag32_ffi_get_arg_length_loop s := by replayed

/- HOL4: FST (ag32_ffi_get_arg_length_store_decomp (s,md)) = ag32_ffi_get_arg_length_store s -/
theorem ag32_ffi_get_arg_length_store_decomp_thm (s : ag32_state) (md : word (Fin 32) → Prop) :
    Prod.fst (ag32_ffi_get_arg_length_store_decomp (s, md)) = ag32_ffi_get_arg_length_store s := by replayed

/- HOL4: (∀k. k < LENGTH ag32_ffi_get_arg_length_code ⇒
       get_mem_word s.MEM (s.PC + n2w (4 * k)) = Encode ag32_ffi_get_arg_length_code❲k❳) ∧ byte_aligned s.PC ∧
  s.PC = n2w (ffi_code_start_offset + ag32_ffi_get_arg_length_entrypoint) ∧ bytes_in_memory (s.R 3w) [l0; l1] s.MEM md ∧
  n2w (ffi_code_start_offset − 1) ∉ md ∧
  (∀j. j < 4 * LENGTH ag32_ffi_get_arg_length_code ⇒
       n2w (ffi_code_start_offset + ag32_ffi_get_arg_length_entrypoint + j) ∉ md) ∧ w2n l0 + 256 * w2n l1 ≤ cline_size ∧
  LENGTH
    (SND
       (get_mem_arg s.MEM⦇n2w (ffi_code_start_offset − 1) ↦ n2w (THE (ALOOKUP FFI_codes «get_arg_length»))⦈
          (n2w (startup_code_size + 4)) (w2n l0 + 256 * w2n l1))) < dimword (:32) ∧
  has_n_args s.MEM⦇n2w (ffi_code_start_offset − 1) ↦ n2w (THE (ALOOKUP FFI_codes «get_arg_length»))⦈
    (n2w (startup_code_size + 4)) (w2n l0 + 256 * w2n l1 + 1) ⇒
  ∃k. FUNPOW Next k s = ag32_ffi_get_arg_length s -/
theorem ag32_ffi_get_arg_length_code_thm (s : ag32_state) (l0 : word (Fin 8)) (l1 : word (Fin 8)) (md : word (Fin 32) → Prop) :
    (∀ (k : Nat),
          k < LENGTH ag32_ffi_get_arg_length_code →
            get_mem_word (ag32_state.MEM s) (word_add (ag32_state.PC s) (n2w (4 * k))) =
              Encode (EL k ag32_ffi_get_arg_length_code)) ∧
        byte_aligned (ag32_state.PC s) ∧
          ag32_state.PC s = n2w (ffi_code_start_offset + ag32_ffi_get_arg_length_entrypoint) ∧
            bytes_in_memory (ag32_state.R s (n2w 3)) [l0, l1] (ag32_state.MEM s) md ∧
              ¬IN (n2w (ffi_code_start_offset - 1)) md ∧
                (∀ (j : Nat),
                    j < 4 * LENGTH ag32_ffi_get_arg_length_code →
                      ¬IN (n2w (ffi_code_start_offset + ag32_ffi_get_arg_length_entrypoint + j)) md) ∧
                  w2n l0 + 256 * w2n l1 ≤ cline_size ∧
                    LENGTH
                          (Prod.snd
                            (get_mem_arg
                              (UPDATE (n2w (ffi_code_start_offset - 1))
                                (n2w (THE (ALOOKUP FFI_codes (implode (lit "get_arg_length"))))) (ag32_state.MEM s))
                              (n2w (startup_code_size + 4)) (w2n l0 + 256 * w2n l1))) <
                        dimword (Fin 32) ∧
                      has_n_args
                        (UPDATE (n2w (ffi_code_start_offset - 1))
                          (n2w (THE (ALOOKUP FFI_codes (implode (lit "get_arg_length"))))) (ag32_state.MEM s))
                        (n2w (startup_code_size + 4)) (w2n l0 + 256 * w2n l1 + 1) →
      ∃ k, FUNPOW Next k s = ag32_ffi_get_arg_length s := by replayed

/- HOL4: FST (ag32_ffi_get_arg_setup_decomp (s,md)) = ag32_ffi_get_arg_setup s -/
theorem ag32_ffi_get_arg_setup_decomp_thm (s : ag32_state) (md : word (Fin 32) → Prop) :
    Prod.fst (ag32_ffi_get_arg_setup_decomp (s, md)) = ag32_ffi_get_arg_setup s := by replayed

/- HOL4: ∀s. (∃n. s.MEM (s.R 5w + n2w n) = 0w) ⇒ ag32_ffi_get_arg_find_decomp1 s = ag32_ffi_get_arg_find1 s -/
theorem ag32_ffi_get_arg_find_decomp1_thm (s : ag32_state) :
    (∃ n, ag32_state.MEM s (word_add (ag32_state.R s (n2w 5)) (n2w n)) = n2w 0) →
      ag32_ffi_get_arg_find_decomp1 s = ag32_ffi_get_arg_find1 s := by replayed

/- HOL4: ∀s. (∃n. s.MEM (s.R 5w + n2w n) = 0w) ⇒ FST (ag32_ffi_get_arg_find_decomp (s,md)) = ag32_ffi_get_arg_find s -/
theorem ag32_ffi_get_arg_find_decomp_thm (md : word (Fin 32) → Prop) (s : ag32_state) :
    (∃ n, ag32_state.MEM s (word_add (ag32_state.R s (n2w 5)) (n2w n)) = n2w 0) →
      Prod.fst (ag32_ffi_get_arg_find_decomp (s, md)) = ag32_ffi_get_arg_find s := by replayed

/- HOL4: ∀s. (∃n. s.MEM (s.R 5w + n2w n) = 0w ∧ ∀i. i ≤ n ⇒ s.R 3w ≠ s.R 5w + n2w i) ⇒
      FST (ag32_ffi_get_arg_store_decomp (s,md)) = ag32_ffi_get_arg_store s -/
theorem ag32_ffi_get_arg_store_decomp_thm (md : word (Fin 32) → Prop) (s : ag32_state) :
    (∃ n,
        ag32_state.MEM s (word_add (ag32_state.R s (n2w 5)) (n2w n)) = n2w 0 ∧
          ∀ (i : Nat), i ≤ n → ¬ag32_state.R s (n2w 3) = word_add (ag32_state.R s (n2w 5)) (n2w i)) →
      Prod.fst (ag32_ffi_get_arg_store_decomp (s, md)) = ag32_ffi_get_arg_store s := by replayed

/- HOL4: ∀off s. s.MEM (s.R 5w + n2w off) = 0w ⇒ ag32_ffi_get_arg_find_decomp1_pre s -/
theorem ag32_ffi_get_arg_find_decomp1_pre' (off : Nat) (s : ag32_state) :
    ag32_state.MEM s (word_add (ag32_state.R s (n2w 5)) (n2w off)) = n2w 0 → ag32_ffi_get_arg_find_decomp1_pre s := by replayed

/- HOL4: ∀c md s. has_n_args s.MEM (s.R 5w) c ∧ w2n (s.R 6w) ≤ c ⇒ ag32_ffi_get_arg_find_decomp_pre (s,md) -/
theorem ag32_ffi_get_arg_find_decomp_pre' (c : Nat) (md : word (Fin 32) → Prop) (s : ag32_state) :
    has_n_args (ag32_state.MEM s) (ag32_state.R s (n2w 5)) c ∧ w2n (ag32_state.R s (n2w 6)) ≤ c →
      ag32_ffi_get_arg_find_decomp_pre (s, md) := by replayed

/- HOL4: ∀p. (∃n. (FST p).MEM ((FST p).R 5w + n2w n) = 0w) ⇒ SND (ag32_ffi_get_arg_find_decomp p) = SND p -/
theorem SND_ag32_ffi_get_arg_find_decomp (p : ag32_state × (word (Fin 32) → Prop)) :
    (∃ n, ag32_state.MEM (Prod.fst p) (word_add (ag32_state.R (Prod.fst p) (n2w 5)) (n2w n)) = n2w 0) →
      Prod.snd (ag32_ffi_get_arg_find_decomp p) = Prod.snd p := by replayed

/- HOL4: ag32_ffi_get_arg_setup_decomp (s,md) = (ag32_ffi_get_arg_setup s,md) -/
theorem ag32_ffi_get_arg_setup_decomp_thm' (s : ag32_state) (md : word (Fin 32) → Prop) :
    ag32_ffi_get_arg_setup_decomp (s, md) = (ag32_ffi_get_arg_setup s, md) := by replayed

/- HOL4: ∀n md s.
    s.MEM (s.R 5w + n2w n) = 0w ∧ (∀i. i ≤ n ⇒ s.R 3w ≠ s.R 5w + n2w i) ∧ (∀i. i ≤ n ⇒ s.R 3w + n2w i ∈ md) ⇒
    ag32_ffi_get_arg_store_decomp_pre (s,md) -/
theorem ag32_ffi_get_arg_store_decomp_pre' (n : Nat) (md : word (Fin 32) → Prop) (s : ag32_state) :
    (ag32_state.MEM s (word_add (ag32_state.R s (n2w 5)) (n2w n)) = n2w 0 ∧
        (∀ (i : Nat), i ≤ n → ¬ag32_state.R s (n2w 3) = word_add (ag32_state.R s (n2w 5)) (n2w i)) ∧
          ∀ (i : Nat), i ≤ n → IN (word_add (ag32_state.R s (n2w 3)) (n2w i)) md) →
      ag32_ffi_get_arg_store_decomp_pre (s, md) := by replayed

/- HOL4: (∀k. k < LENGTH ag32_ffi_get_arg_code ⇒ get_mem_word s.MEM (s.PC + n2w (4 * k)) = Encode ag32_ffi_get_arg_code❲k❳) ∧
  byte_aligned s.PC ∧ s.PC = n2w (ffi_code_start_offset + ag32_ffi_get_arg_entrypoint) ∧
  bytes_in_memory (s.R 3w) [l0; l1] s.MEM md ∧ n2w (ffi_code_start_offset − 1) ∉ md ∧
  256 * w2n l1 + w2n l0 ≤ cline_size ∧
  (let
     m1 = s.MEM⦇n2w (ffi_code_start_offset − 1) ↦ n2w (THE (ALOOKUP FFI_codes «get_arg»))⦈;
     a = n2w (startup_code_size + 4);
     index = 256 * w2n l1 + w2n l0;
     start = if 0 < index then FST (get_mem_arg m1 a (index − 1)) + 1w else a
   in
     has_n_args m1 a (SUC index) ∧
     ∃n. m1 (start + n2w n) = 0w ∧ (∀i. i ≤ n ⇒ s.R 3w ≠ start + n2w i) ∧
         ∀i. i ≤ n ⇒ s.R 3w + n2w i ∉ {s.PC + n2w k | k < 4 * LENGTH ag32_ffi_get_arg_code}) ⇒
  ∃k. FUNPOW Next k s = ag32_ffi_get_arg s -/
theorem ag32_ffi_get_arg_code_thm (s : ag32_state) (l0 : word (Fin 8)) (l1 : word (Fin 8)) (md : word (Fin 32) → Prop) :
    ((∀ (k : Nat),
          k < LENGTH ag32_ffi_get_arg_code →
            get_mem_word (ag32_state.MEM s) (word_add (ag32_state.PC s) (n2w (4 * k))) =
              Encode (EL k ag32_ffi_get_arg_code)) ∧
        byte_aligned (ag32_state.PC s) ∧
          ag32_state.PC s = n2w (ffi_code_start_offset + ag32_ffi_get_arg_entrypoint) ∧
            bytes_in_memory (ag32_state.R s (n2w 3)) [l0, l1] (ag32_state.MEM s) md ∧
              ¬IN (n2w (ffi_code_start_offset - 1)) md ∧
                256 * w2n l1 + w2n l0 ≤ cline_size ∧
                  let m1 :=
                    UPDATE (n2w (ffi_code_start_offset - 1)) (n2w (THE (ALOOKUP FFI_codes (implode (lit "get_arg")))))
                      (ag32_state.MEM s);
                  let a := n2w (startup_code_size + 4);
                  let index := 256 * w2n l1 + w2n l0;
                  let start := if 0 < index then word_add (Prod.fst (get_mem_arg m1 a (index - 1))) (n2w 1) else a;
                  has_n_args m1 a (Nat.succ index) ∧
                    ∃ n,
                      m1 (word_add start (n2w n)) = n2w 0 ∧
                        (∀ (i : Nat), i ≤ n → ¬ag32_state.R s (n2w 3) = word_add start (n2w i)) ∧
                          ∀ (i : Nat),
                            i ≤ n →
                              ¬IN (word_add (ag32_state.R s (n2w 3)) (n2w i))
                                  (GSPEC fun k =>
                                    (word_add (ag32_state.PC s) (n2w k), k < 4 * LENGTH ag32_ffi_get_arg_code))) →
      ∃ k, FUNPOW Next k s = ag32_ffi_get_arg s := by replayed

/- HOL4: (∀k. k < LENGTH ag32_ffi_open_in_code ⇒ get_mem_word s.MEM (s.PC + n2w (4 * k)) = Encode ag32_ffi_open_in_code❲k❳) ∧
  byte_aligned s.PC ∧ s.PC = n2w (ffi_code_start_offset + ag32_ffi_open_in_entrypoint) ∧
  s.R 3w ∉ {s.PC + n2w n | n < 4 * LENGTH ag32_ffi_open_in_code} ⇒
  ∃k. FUNPOW Next k s = ag32_ffi_open_in s -/
theorem ag32_ffi_open_in_code_thm (s : ag32_state) :
    (∀ (k : Nat),
          k < LENGTH ag32_ffi_open_in_code →
            get_mem_word (ag32_state.MEM s) (word_add (ag32_state.PC s) (n2w (4 * k))) =
              Encode (EL k ag32_ffi_open_in_code)) ∧
        byte_aligned (ag32_state.PC s) ∧
          ag32_state.PC s = n2w (ffi_code_start_offset + ag32_ffi_open_in_entrypoint) ∧
            ¬IN (ag32_state.R s (n2w 3))
                (GSPEC fun n => (word_add (ag32_state.PC s) (n2w n), n < 4 * LENGTH ag32_ffi_open_in_code)) →
      ∃ k, FUNPOW Next k s = ag32_ffi_open_in s := by replayed

/- HOL4: (∀k. k < LENGTH ag32_ffi_open_out_code ⇒ get_mem_word s.MEM (s.PC + n2w (4 * k)) = Encode ag32_ffi_open_out_code❲k❳) ∧
  byte_aligned s.PC ∧ s.PC = n2w (ffi_code_start_offset + ag32_ffi_open_out_entrypoint) ∧
  s.R 3w ∉ {s.PC + n2w n | n < 4 * LENGTH ag32_ffi_open_out_code} ⇒
  ∃k. FUNPOW Next k s = ag32_ffi_open_out s -/
theorem ag32_ffi_open_out_code_thm (s : ag32_state) :
    (∀ (k : Nat),
          k < LENGTH ag32_ffi_open_out_code →
            get_mem_word (ag32_state.MEM s) (word_add (ag32_state.PC s) (n2w (4 * k))) =
              Encode (EL k ag32_ffi_open_out_code)) ∧
        byte_aligned (ag32_state.PC s) ∧
          ag32_state.PC s = n2w (ffi_code_start_offset + ag32_ffi_open_out_entrypoint) ∧
            ¬IN (ag32_state.R s (n2w 3))
                (GSPEC fun n => (word_add (ag32_state.PC s) (n2w n), n < 4 * LENGTH ag32_ffi_open_out_code)) →
      ∃ k, FUNPOW Next k s = ag32_ffi_open_out s := by replayed

/- HOL4: (∀k. k < LENGTH ag32_ffi_close_code ⇒ get_mem_word s.MEM (s.PC + n2w (4 * k)) = Encode ag32_ffi_close_code❲k❳) ∧
  byte_aligned s.PC ∧ s.PC = n2w (ffi_code_start_offset + ag32_ffi_close_entrypoint) ∧
  s.R 3w ∉ {s.PC + n2w n | n < 4 * LENGTH ag32_ffi_close_code} ⇒
  ∃k. FUNPOW Next k s = ag32_ffi_close s -/
theorem ag32_ffi_close_code_thm (s : ag32_state) :
    (∀ (k : Nat),
          k < LENGTH ag32_ffi_close_code →
            get_mem_word (ag32_state.MEM s) (word_add (ag32_state.PC s) (n2w (4 * k))) =
              Encode (EL k ag32_ffi_close_code)) ∧
        byte_aligned (ag32_state.PC s) ∧
          ag32_state.PC s = n2w (ffi_code_start_offset + ag32_ffi_close_entrypoint) ∧
            ¬IN (ag32_state.R s (n2w 3))
                (GSPEC fun n => (word_add (ag32_state.PC s) (n2w n), n < 4 * LENGTH ag32_ffi_close_code)) →
      ∃ k, FUNPOW Next k s = ag32_ffi_close s := by replayed

/- HOL4: (∀k. k < LENGTH ag32_ffi__code ⇒ get_mem_word s.MEM (s.PC + n2w (4 * k)) = Encode ag32_ffi__code❲k❳) ∧
  byte_aligned s.PC ⇒
  ∃k. FUNPOW Next k s = ag32_ffi_ s -/
theorem ag32_ffi__code_thm (s : ag32_state) :
    (∀ (k : Nat),
          k < LENGTH ag32_ffi__code →
            get_mem_word (ag32_state.MEM s) (word_add (ag32_state.PC s) (n2w (4 * k))) = Encode (EL k ag32_ffi__code)) ∧
        byte_aligned (ag32_state.PC s) →
      ∃ k, FUNPOW Next k s = ag32_ffi_ s := by replayed

/- HOL4: s.PC = n2w (ffi_jumps_offset + ffi_offset * (LENGTH ffi_names − (index + 1))) ∧ INDEX_OF nm ffi_names = SOME index ∧
  ALOOKUP ffi_entrypoints nm = SOME epc ∧
  (∀k. k < 4 ⇒ get_mem_word s.MEM (s.PC + n2w (4 * k)) = (mk_jump_ag32_code ffi_names nm)❲k❳) ⇒
  ∃k ov cf r5.
    FUNPOW Next k s =
    s with <|PC := n2w (ffi_code_start_offset + epc); R := s.R⦇5w ↦ r5⦈; CarryFlag := cf; OverflowFlag := ov|> -/
theorem mk_jump_ag32_code_thm (s : ag32_state) (ffi_names : List mlstring) (index : Nat) (nm : mlstring) (epc : Nat) :
    (ag32_state.PC s = n2w (ffi_jumps_offset + ffi_offset * (LENGTH ffi_names - (index + 1))) ∧
        INDEX_OF nm ffi_names = some index ∧
          ALOOKUP ffi_entrypoints nm = some epc ∧
            ∀ (k : Nat),
              k < 4 →
                get_mem_word (ag32_state.MEM s) (word_add (ag32_state.PC s) (n2w (4 * k))) =
                  EL k (mk_jump_ag32_code ffi_names nm)) →
      ∃ k ov cf r5,
        FUNPOW Next k s =
          { s with
            CarryFlag := cf, OverflowFlag := ov, PC := n2w (ffi_code_start_offset + epc),
            R := UPDATE (n2w 5) r5 (ag32_state.R s) } := by replayed

end ag32_ffi_codeProof
