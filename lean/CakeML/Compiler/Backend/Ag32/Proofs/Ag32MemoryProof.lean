import CakeML.Prelude.M22Library
import CakeML.Compiler.Backend.Ag32.Proofs.Ag32MemoryProofDefs
import CakeML.Compiler.Backend.Ag32.Ag32Memory
import CakeML.Compiler.Backend.Proofs.DataToWordMemoryProof
import CakeML.Compiler.Backend.Proofs.BackendProofDefs
import CakeML.Compiler.Backend.Ag32.Proofs.Ag32MachineConfig
import CakeML.Compiler.Encoders.Ag32.Ag32
import CakeML.Compiler.Encoders.Ag32.Ag32Target
import CakeML.Compiler.Encoders.Asm.Asm
import CakeML.Compiler.Encoders.Asm.AsmProps
import CakeML.Compiler.Encoders.Asm.AsmSem
import CakeML.Compiler.Backend.LabToTarget
import CakeML.Misc.Misc
import CakeML.Basis.Pure.Mlstring
import CakeML.Compiler.Backend.Semantics.TargetSem
import CakeML.Replay.EncoderProofsH24
import CakeML.Replay.EncoderProofsH25
import CakeML.Replay.EncoderProofsH26
import CakeML.Replay.LoadProofs

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace ag32_memoryProof
set_option autoImplicit false
open HOL
open ag32 (Encode ag32_state funcT instruction reg_immT)
open ag32_machine_config (ag32_init_asm_state ag32_machine_config ag32_startup_addresses)
open ag32_memory (FFI_codes ag32_ffi_jumps cline_size code_start_offset ffi_jumps_offset get_mem_word heap_size heap_start_offset init_memory init_memory_words install_jump_ag32_code memory_size startup_asm_code startup_code startup_code_size stdin_size)
open ag32_target (ag32_config ag32_enc ag32_target)
open asm (Const Inst asm_config inst)
open asmProps (target)
open asmSem (asm_state asm_step)
open byte (words_of_bytes)
open lab_to_target (ffi_offset)
open misc (all_words bytes_in_memory good_dimindex read_bytearray steps steps_rel)
open mlstring (mlstring strlen)
open targetSem (machine_config)

/- HOL4: good_dimindex (:α) ⇒
  i < LENGTH ls ∧ LENGTH ls ≤ w2n bytes_in_word ⇒
  get_byte (n2w i) (word_of_bytes be 0w ls) be = ls❲i❳ -/
theorem get_byte_word_of_bytes {α : Type} [Nonempty α] (i : Nat) (ls : List (word (Fin 8))) (be : Prop) :
    good_dimindex α →
      i < LENGTH ls ∧ LENGTH ls ≤ w2n (bytes_in_word : word α) →
        get_byte (n2w i : word α) (word_of_bytes be (n2w 0) ls) be = EL i ls := by replayed

/- HOL4: ∀be ls.
    i < LENGTH ls ∧ w2n bytes_in_word * LENGTH ls ≤ dimword (:α) ∧ good_dimindex (:α) ⇒
    get_byte (n2w i) (words_of_bytes be ls)❲w2n (byte_align (n2w i)) DIV w2n bytes_in_word❳ be = ls❲i❳ -/
theorem get_byte_EL_words_of_bytes {α : Type} [Nonempty α] (i : Nat) (be : Prop) (ls : List (word (Fin 8))) :
    i < LENGTH ls ∧ w2n (bytes_in_word : word α) * LENGTH ls ≤ dimword α ∧ good_dimindex α →
      get_byte (n2w i : word α)
          (EL (w2n (byte_align (n2w i) : word α) / w2n (bytes_in_word : word α)) (words_of_bytes be ls)) be =
        EL i ls := by replayed

/- HOL4: (∀x. r0 + n2w (4 * (LENGTH ll + k)) ≤₊ x ∧ x <₊ r0 + n2w (4 * (LENGTH ll + k) + 4) ⇒
       m x = get_byte x (ll ++ ls ++ lr)❲w2n (byte_align x − r0) DIV 4❳ F) ∧ LENGTH ll = off ∧ k < LENGTH ls ∧
  byte_aligned r0 ∧ 4 * (off + k) < dimword (:31) ∧ w2n r0 + (4 * (off + k) + 4) < dimword (:32) ⇒
  get_mem_word m (r0 + n2w (4 * (off + k))) = ls❲k❳ -/
theorem get_mem_word_get_byte_gen (r0 : word (Fin 32)) (ll : List (word (Fin 32))) (k : Nat) (m : word (Fin 32) → word (Fin 8)) (ls : List (word (Fin 32))) (lr : List (word (Fin 32))) (off : Nat) :
    (∀ (x : word (Fin 32)),
          word_ls (word_add r0 (n2w (4 * (LENGTH ll + k)))) x ∧ word_lo x (word_add r0 (n2w (4 * (LENGTH ll + k) + 4))) →
            m x = get_byte x (EL (w2n (word_sub (byte_align x) r0) / 4) (APPEND (APPEND ll ls) lr)) False) ∧
        LENGTH ll = off ∧
          k < LENGTH ls ∧
            byte_aligned r0 ∧ 4 * (off + k) < dimword (Fin 31) ∧ w2n r0 + (4 * (off + k) + 4) < dimword (Fin 32) →
      get_mem_word m (word_add r0 (n2w (4 * (off + k)))) = EL k ls := by replayed

/- HOL4: (∀x. n2w (4 * (LENGTH ll + k)) ≤₊ x ∧ x <₊ n2w (4 * (LENGTH ll + k) + 4) ⇒
       m x = get_byte x (ll ++ ls ++ lr)❲w2n (byte_align x) DIV 4❳ F) ∧ LENGTH ll = off ∧ k < LENGTH ls ∧
  4 * (off + k) < 2147483648 ∧ 4 * (off + k) + 4 < 4294967296 ⇒
  get_mem_word m (n2w (4 * (off + k))) = ls❲k❳ -/
theorem get_mem_word_get_byte (ll : List (word (Fin 32))) (k : Nat) (m : word (Fin 32) → word (Fin 8)) (ls : List (word (Fin 32))) (lr : List (word (Fin 32))) (off : Nat) :
    (∀ (x : word (Fin 32)),
          word_ls (n2w (4 * (LENGTH ll + k))) x ∧ word_lo x (n2w (4 * (LENGTH ll + k) + 4)) →
            m x = get_byte x (EL (w2n (byte_align x) / 4) (APPEND (APPEND ll ls) lr)) False) ∧
        LENGTH ll = off ∧ k < LENGTH ls ∧ 4 * (off + k) < 2147483648 ∧ 4 * (off + k) + 4 < 4294967296 →
      get_mem_word m (n2w (4 * (off + k))) = EL k ls := by replayed

/- HOL4: LENGTH (ag32_enc istr) ∈ {4; 8; 12; 16} -/
theorem ag32_enc_lengths (istr : asm.asm) :
    IN (LENGTH (ag32_enc istr)) (INSERT 4 (INSERT 8 (INSERT 12 (INSERT 16 EMPTY)))) := by replayed

/- HOL4: ∀ls ll a.
    (∀k. k ∈ all_words a (LENGTH ls) ⇒ m k = get_byte k (ll ++ words_of_bytes be ls ++ lr)❲w2n (byte_align k) DIV 4❳ be) ∧
    a = n2w (4 * LENGTH ll) ∧ all_words a (LENGTH ls) ⊆ md ∧ 4 * LENGTH ll < dimword (:31) ∧
    4 * LENGTH ls ≤ dimword (:32) ⇒
    bytes_in_memory a ls m md -/
theorem bytes_in_memory_get_byte_words (m : word (Fin 32) → word (Fin 8)) (be : Prop) (lr : List (word (Fin 32))) (md : word (Fin 32) → Prop) (ls : List (word (Fin 8))) (ll : List (word (Fin 32))) (a : word (Fin 32)) :
    (∀ (k : word (Fin 32)),
          IN k (all_words a (LENGTH ls)) →
            m k = get_byte k (EL (w2n (byte_align k) / 4) (APPEND (APPEND ll (words_of_bytes be ls)) lr)) be) ∧
        a = n2w (4 * LENGTH ll) ∧
          SUBSET (all_words a (LENGTH ls)) md ∧ 4 * LENGTH ll < dimword (Fin 31) ∧ 4 * LENGTH ls ≤ dimword (Fin 32) →
      bytes_in_memory a ls m md := by replayed

/- HOL4: n + m < dimword (:32) ∧ m MOD 4 = 0 ⇒ get_byte (n2w (n + m)) w F = get_byte (n2w n) w F -/
theorem get_byte_repl (n : Nat) (m : Nat) (w : word (Fin 32)) :
    n + m < dimword (Fin 32) ∧ m % 4 = 0 → get_byte (n2w (n + m)) w False = get_byte (n2w n) w False := by replayed

/- HOL4: byte_aligned (n2w (code_start_offset num_ffis)) -/
theorem byte_aligned_code_start_offset (num_ffis : Nat) :
    byte_aligned (n2w (code_start_offset num_ffis) : word (Fin 32)) := by replayed

/- HOL4: LENGTH (startup_code f c d) ≤ startup_code_size -/
theorem LENGTH_startup_code (f : Nat) (c : Nat) (d : Nat) : LENGTH (startup_code f c d) ≤ startup_code_size := by replayed

/- HOL4: LENGTH (ag32_enc i) MOD 4 = 0 -/
theorem LENGTH_ag32_enc_MOD_4 (i : asm.asm) : LENGTH (ag32_enc i) % 4 = 0 := by replayed

/- HOL4: LENGTH (startup_code f c d) MOD 4 = 0 -/
theorem LENGTH_startup_code_MOD_4 (f : Nat) (c : Nat) (d : Nat) : LENGTH (startup_code f c d) % 4 = 0 := by replayed

/- HOL4: SUM (MAP strlen cl) + LENGTH cl ≤ cline_size ∧ STRLEN inp ≤ stdin_size ⇒
  LENGTH (init_memory_words c d f cl inp) =
  LENGTH d + LENGTH (ag32_ffi_jumps f) + LENGTH c DIV 4 + MIN 1 (LENGTH c MOD 4) + 22283649 -/
theorem LENGTH_init_memory_words (cl : List mlstring) (inp : List char) (c : List (word (Fin 8))) (d : List Nat) (f : List mlstring) :
    SUM (MAP strlen cl) + LENGTH cl ≤ cline_size ∧ LENGTH inp ≤ stdin_size →
      LENGTH (init_memory_words c d f cl inp) =
        LENGTH d + LENGTH (ag32_ffi_jumps f) + LENGTH c / 4 + MIN 1 (LENGTH c % 4) + 22283649 := by replayed

/- HOL4: m MOD 4 = 0 ∧ n < m ⇒ n DIV 4 < m DIV 4 -/
theorem lem (m : Nat) (n : Nat) : m % 4 = 0 ∧ n < m → n / 4 < m / 4 := by replayed

/- HOL4: ∀code data ffis n.
    n < LENGTH (startup_code (LENGTH ffis) (LENGTH code) (LENGTH data)) ⇒
    init_memory code data ffis inputs (n2w n) = (startup_code (LENGTH ffis) (LENGTH code) (LENGTH data))❲n❳ -/
theorem init_memory_startup (inputs : List mlstring × List char) (code : List (word (Fin 8))) (data : List Nat) (ffis : List mlstring) (n : Nat) :
    n < LENGTH (startup_code (LENGTH ffis) (LENGTH code) (LENGTH data)) →
      init_memory code data ffis inputs (n2w n) = EL n (startup_code (LENGTH ffis) (LENGTH code) (LENGTH data)) := by replayed

/- HOL4: ∀code data ffis n.
    SUM (MAP strlen cl) + LENGTH cl ≤ cline_size ∧ STRLEN inp ≤ stdin_size ∧
    code_start_offset (LENGTH ffis) + LENGTH code + 4 * LENGTH data < memory_size ∧ n < LENGTH code ⇒
    init_memory code data ffis (cl,inp) (n2w n + n2w (code_start_offset (LENGTH ffis))) = code❲n❳ -/
theorem init_memory_code (cl : List mlstring) (inp : List char) (code : List (word (Fin 8))) (data : List Nat) (ffis : List mlstring) (n : Nat) :
    SUM (MAP strlen cl) + LENGTH cl ≤ cline_size ∧
        LENGTH inp ≤ stdin_size ∧
          code_start_offset (LENGTH ffis) + LENGTH code + 4 * LENGTH data < memory_size ∧ n < LENGTH code →
      init_memory code data ffis (cl, inp) (word_add (n2w n) (n2w (code_start_offset (LENGTH ffis)))) = EL n code := by replayed

/- HOL4: SUM (MAP strlen cl) + LENGTH cl ≤ cline_size ∧ STRLEN inp ≤ stdin_size ∧
  code_start_offset (LENGTH ffis) + LENGTH code + 4 * LENGTH data < memory_size ∧
  low = code_start_offset (LENGTH ffis) + LENGTH code ∧ k < LENGTH data ∧ byte_aligned (n2w (LENGTH code)) ⇒
  word_of_bytes F 0w
    [init_memory code data ffis (cl,inp) (n2w (4 * (k + low DIV 4)));
     init_memory code data ffis (cl,inp) (n2w (4 * (k + low DIV 4)) + 1w);
     init_memory code data ffis (cl,inp) (n2w (4 * (k + low DIV 4)) + 2w);
     init_memory code data ffis (cl,inp) (n2w (4 * (k + low DIV 4)) + 3w)] = n2w data❲k❳ -/
theorem init_memory_data (cl : List mlstring) (inp : List char) (ffis : List mlstring) (code : List (word (Fin 8))) (data : List Nat) (low : Nat) (k : Nat) :
    SUM (MAP strlen cl) + LENGTH cl ≤ cline_size ∧
        LENGTH inp ≤ stdin_size ∧
          code_start_offset (LENGTH ffis) + LENGTH code + (4 : Nat) * LENGTH data < memory_size ∧
            low = code_start_offset (LENGTH ffis) + LENGTH code ∧
              k < LENGTH data ∧ byte_aligned (n2w (LENGTH code) : word (Fin 32)) →
      (word_of_bytes False (n2w 0)
            [init_memory code data ffis (cl, inp) (n2w ((4 : Nat) * (k + low / (4 : Nat)))),
              init_memory code data ffis (cl, inp) (word_add (n2w ((4 : Nat) * (k + low / (4 : Nat)))) (n2w 1)),
              init_memory code data ffis (cl, inp) (word_add (n2w ((4 : Nat) * (k + low / (4 : Nat)))) (n2w 2)),
              init_memory code data ffis (cl, inp) (word_add (n2w ((4 : Nat) * (k + low / (4 : Nat)))) (n2w 3))] :
          word (Fin 32)) =
        n2w (EL k data) := by replayed

/- HOL4: pc = n2w (ffi_jumps_offset + (LENGTH f + 1) * ffi_offset) ∧ LENGTH f ≤ LENGTH FFI_codes ∧
  SUM (MAP strlen cl) + LENGTH cl ≤ cline_size ∧ STRLEN inp ≤ stdin_size ⇒
  get_mem_word (init_memory c d f (cl,inp)) pc = Encode (Jump (fAdd,0w,Imm 0w)) -/
theorem init_memory_halt (pc : word (Fin 32)) (f : List mlstring) (cl : List mlstring) (inp : List char) (c : List (word (Fin 8))) (d : List Nat) :
    pc = n2w (ffi_jumps_offset + (LENGTH f + 1) * ffi_offset) ∧
        LENGTH f ≤ LENGTH FFI_codes ∧ SUM (MAP strlen cl) + LENGTH cl ≤ cline_size ∧ LENGTH inp ≤ stdin_size →
      get_mem_word (init_memory c d f (cl, inp)) pc = Encode (instruction.Jump (funcT.fAdd, n2w 0, reg_immT.Imm (n2w 0))) := by replayed

/- HOL4: pc = n2w (ffi_jumps_offset + (LENGTH f + 0) * ffi_offset) ∧ LENGTH f ≤ LENGTH FFI_codes ∧
  SUM (MAP strlen cl) + LENGTH cl ≤ cline_size ∧ STRLEN inp ≤ stdin_size ∧ k < LENGTH install_jump_ag32_code ⇒
  get_mem_word (init_memory c d f (cl,inp)) (pc + n2w (4 * k)) = install_jump_ag32_code❲k❳ -/
theorem init_memory_install (pc : word (Fin 32)) (f : List mlstring) (cl : List mlstring) (inp : List char) (k : Nat) (c : List (word (Fin 8))) (d : List Nat) :
    pc = n2w (ffi_jumps_offset + (LENGTH f + 0) * ffi_offset) ∧
        LENGTH f ≤ LENGTH FFI_codes ∧
          SUM (MAP strlen cl) + LENGTH cl ≤ cline_size ∧ LENGTH inp ≤ stdin_size ∧ k < LENGTH install_jump_ag32_code →
      get_mem_word (init_memory c d f (cl, inp)) (word_add pc (n2w (4 * k))) = EL k install_jump_ag32_code := by replayed

/- HOL4: i < LENGTH scc ∧ scc = startup_asm_code (LENGTH ffis) (LENGTH code) (4 * LENGTH data) ⇒
  bytes_in_memory (n2w (SUM (MAP (LENGTH ∘ ag32_enc) (TAKE i scc)))) (ag32_enc scc❲i❳)
    (init_memory code data ffis inputs) ag32_startup_addresses -/
theorem init_memory_startup_bytes_in_memory (i : Nat) (scc : List asm.asm) (ffis : List mlstring) (code : List (word (Fin 8))) (data : List Nat) (inputs : List mlstring × List char) :
    i < LENGTH scc ∧ scc = startup_asm_code (LENGTH ffis) (LENGTH code) (4 * LENGTH data) →
      bytes_in_memory (n2w (SUM (MAP (LENGTH ∘ ag32_enc) (TAKE i scc)))) (ag32_enc (EL i scc))
        (init_memory code data ffis inputs) ag32_startup_addresses := by replayed

/- HOL4: ll < 4294967296 ⇒
  ((BIT 0 (ll MOD 256) ⇔ BIT 0 ll) ∧ (BIT 1 (ll MOD 256) ⇔ BIT 1 ll) ∧ (BIT 2 (ll MOD 256) ⇔ BIT 2 ll) ∧ (BIT 3 (ll MOD 256) ⇔ BIT 3 ll) ∧
   (BIT 4 (ll MOD 256) ⇔ BIT 4 ll) ∧ (BIT 5 (ll MOD 256) ⇔ BIT 5 ll) ∧ (BIT 6 (ll MOD 256) ⇔ BIT 6 ll) ∧ (BIT 7 (ll MOD 256) ⇔ BIT 7 ll)) ∧
  ((BIT 0 (BITS 31 8 ll MOD 256) ⇔ BIT 8 ll) ∧ (BIT 1 (BITS 31 8 ll MOD 256) ⇔ BIT 9 ll) ∧ (BIT 2 (BITS 31 8 ll MOD 256) ⇔ BIT 10 ll) ∧
   (BIT 3 (BITS 31 8 ll MOD 256) ⇔ BIT 11 ll) ∧ (BIT 4 (BITS 31 8 ll MOD 256) ⇔ BIT 12 ll) ∧ (BIT 5 (BITS 31 8 ll MOD 256) ⇔ BIT 13 ll) ∧
   (BIT 6 (BITS 31 8 ll MOD 256) ⇔ BIT 14 ll) ∧ (BIT 7 (BITS 31 8 ll MOD 256) ⇔ BIT 15 ll)) ∧
  ((BIT 0 (BITS 31 8 (BITS 31 8 ll) MOD 256) ⇔ BIT 16 ll) ∧ (BIT 1 (BITS 31 8 (BITS 31 8 ll) MOD 256) ⇔ BIT 17 ll) ∧
   (BIT 2 (BITS 31 8 (BITS 31 8 ll) MOD 256) ⇔ BIT 18 ll) ∧ (BIT 3 (BITS 31 8 (BITS 31 8 ll) MOD 256) ⇔ BIT 19 ll) ∧
   (BIT 4 (BITS 31 8 (BITS 31 8 ll) MOD 256) ⇔ BIT 20 ll) ∧ (BIT 5 (BITS 31 8 (BITS 31 8 ll) MOD 256) ⇔ BIT 21 ll) ∧
   (BIT 6 (BITS 31 8 (BITS 31 8 ll) MOD 256) ⇔ BIT 22 ll) ∧ (BIT 7 (BITS 31 8 (BITS 31 8 ll) MOD 256) ⇔ BIT 23 ll)) ∧
  (BIT 0 (BITS 31 8 (BITS 31 8 (BITS 31 8 ll)) MOD 256) ⇔ BIT 24 ll) ∧ (BIT 1 (BITS 31 8 (BITS 31 8 (BITS 31 8 ll)) MOD 256) ⇔ BIT 25 ll) ∧
  (BIT 2 (BITS 31 8 (BITS 31 8 (BITS 31 8 ll)) MOD 256) ⇔ BIT 26 ll) ∧ (BIT 3 (BITS 31 8 (BITS 31 8 (BITS 31 8 ll)) MOD 256) ⇔ BIT 27 ll) ∧
  (BIT 4 (BITS 31 8 (BITS 31 8 (BITS 31 8 ll)) MOD 256) ⇔ BIT 28 ll) ∧ (BIT 5 (BITS 31 8 (BITS 31 8 (BITS 31 8 ll)) MOD 256) ⇔ BIT 29 ll) ∧
  (BIT 6 (BITS 31 8 (BITS 31 8 (BITS 31 8 ll)) MOD 256) ⇔ BIT 30 ll) ∧ (BIT 7 (BITS 31 8 (BITS 31 8 (BITS 31 8 ll)) MOD 256) ⇔ BIT 31 ll) -/
theorem bounded_bits (ll : Nat) :
    ll < 4294967296 →
      (BIT 0 (ll % 256) = BIT 0 ll ∧
          BIT 1 (ll % 256) = BIT 1 ll ∧
            BIT 2 (ll % 256) = BIT 2 ll ∧
              BIT 3 (ll % 256) = BIT 3 ll ∧
                BIT 4 (ll % 256) = BIT 4 ll ∧
                  BIT 5 (ll % 256) = BIT 5 ll ∧ BIT 6 (ll % 256) = BIT 6 ll ∧ BIT 7 (ll % 256) = BIT 7 ll) ∧
        (BIT 0 (BITS 31 8 ll % 256) = BIT 8 ll ∧
            BIT 1 (BITS 31 8 ll % 256) = BIT 9 ll ∧
              BIT 2 (BITS 31 8 ll % 256) = BIT 10 ll ∧
                BIT 3 (BITS 31 8 ll % 256) = BIT 11 ll ∧
                  BIT 4 (BITS 31 8 ll % 256) = BIT 12 ll ∧
                    BIT 5 (BITS 31 8 ll % 256) = BIT 13 ll ∧
                      BIT 6 (BITS 31 8 ll % 256) = BIT 14 ll ∧ BIT 7 (BITS 31 8 ll % 256) = BIT 15 ll) ∧
          (BIT 0 (BITS 31 8 (BITS 31 8 ll) % 256) = BIT 16 ll ∧
              BIT 1 (BITS 31 8 (BITS 31 8 ll) % 256) = BIT 17 ll ∧
                BIT 2 (BITS 31 8 (BITS 31 8 ll) % 256) = BIT 18 ll ∧
                  BIT 3 (BITS 31 8 (BITS 31 8 ll) % 256) = BIT 19 ll ∧
                    BIT 4 (BITS 31 8 (BITS 31 8 ll) % 256) = BIT 20 ll ∧
                      BIT 5 (BITS 31 8 (BITS 31 8 ll) % 256) = BIT 21 ll ∧
                        BIT 6 (BITS 31 8 (BITS 31 8 ll) % 256) = BIT 22 ll ∧
                          BIT 7 (BITS 31 8 (BITS 31 8 ll) % 256) = BIT 23 ll) ∧
            BIT 0 (BITS 31 8 (BITS 31 8 (BITS 31 8 ll)) % 256) = BIT 24 ll ∧
              BIT 1 (BITS 31 8 (BITS 31 8 (BITS 31 8 ll)) % 256) = BIT 25 ll ∧
                BIT 2 (BITS 31 8 (BITS 31 8 (BITS 31 8 ll)) % 256) = BIT 26 ll ∧
                  BIT 3 (BITS 31 8 (BITS 31 8 (BITS 31 8 ll)) % 256) = BIT 27 ll ∧
                    BIT 4 (BITS 31 8 (BITS 31 8 (BITS 31 8 ll)) % 256) = BIT 28 ll ∧
                      BIT 5 (BITS 31 8 (BITS 31 8 (BITS 31 8 ll)) % 256) = BIT 29 ll ∧
                        BIT 6 (BITS 31 8 (BITS 31 8 (BITS 31 8 ll)) % 256) = BIT 30 ll ∧
                          BIT 7 (BITS 31 8 (BITS 31 8 (BITS 31 8 ll)) % 256) = BIT 31 ll := by replayed

/- HOL4: (∃a b c d. ag32_enc (Inst (Const r w)) = [a; b; c; d]) ∨ ∃a b c d e f g h. ag32_enc (Inst (Const r w)) = [a; b; c; d; e; f; g; h] -/
theorem ag32_const_enc (r : Nat) (w : Int) :
    (∃ a b c d, ag32_enc (Inst (Const r w)) = [a, b, c, d]) ∨
      ∃ a b c d e f g h, ag32_enc (Inst (Const r w)) = [a, b, c, d, e, f, g, h] := by replayed

/- HOL4: FLAT (h::t) = h ++ FLAT t -/
theorem FLAT_CONS {α : Type} [Nonempty α] (h : List α) (t : List (List α)) :
    FLAT (h :: t) = APPEND h (FLAT t) := by replayed

/- HOL4: ∀code data ffis cl inp.
    SUM (MAP strlen cl) + LENGTH cl ≤ cline_size ∧ STRLEN inp ≤ stdin_size ∧ LENGTH ffis ≤ LENGTH FFI_codes ∧
    code_start_offset (LENGTH ffis) + LENGTH code + 4 * LENGTH data < memory_size ∧ im = init_memory code data ffis ∧
    asm_state0 = ag32_init_asm_state (im (cl,inp)) ag32_startup_addresses ∧
    mc = ag32_machine_config ffis (LENGTH code) (LENGTH data) ⇒
    (let
       tr =
         steps (λs i. asm i (s.pc + n2w (LENGTH (ag32_enc i))) s) asm_state0
           (startup_asm_code (LENGTH ffis) (LENGTH code) (4 * LENGTH data))
     in
       steps_rel (asm_step ag32_target.config) asm_state0 tr ∧
       (let
          final_st = LAST (asm_state0::MAP SND tr);
          num_ffis = LENGTH ffis
        in
          final_st.pc = n2w (code_start_offset num_ffis) ∧
          read_bytearray final_st.pc (LENGTH code) (λa. if a ∈ mc.prog_addresses then SOME (final_st.mem a) else NONE) =
          SOME code ∧
          (let
             hs = n2w heap_start_offset;
             ds = n2w (code_start_offset num_ffis + LENGTH code)
           in
             final_st.regs 2 = hs ∧ final_st.regs 4 = hs + n2w heap_size ∧
             word_of_bytes F 0w (GENLIST (final_st.mem ∘ $+ (hs + 0w * 4w) ∘ n2w) 4) = ds ∧
             word_of_bytes F 0w (GENLIST (final_st.mem ∘ $+ (hs + 1w * 4w) ∘ n2w) 4) = ds + n2w (4 * LENGTH data) ∧
             word_of_bytes F 0w (GENLIST (final_st.mem ∘ $+ (hs + 2w * 4w) ∘ n2w) 4) = ds + n2w (4 * LENGTH data) ∧
             word_of_bytes F 0w (GENLIST (final_st.mem ∘ $+ (hs + 3w * 4w) ∘ n2w) 4) = ds ∧
             word_of_bytes F 0w (GENLIST (final_st.mem ∘ $+ (hs + 4w * 4w) ∘ n2w) 4) = ds ∧
             ∀k. k < 4 * LENGTH data + 4 ⇒ final_st.mem (ds + n2w k) = im (cl,inp) (ds + n2w k)))) -/
theorem init_asm_state_asm_step (im : List mlstring × List char → word (Fin 32) → word (Fin 8)) (asm_state0 : asm_state (Fin 32)) (mc : machine_config (Fin 32) ag32_state
  (word (Fin 32) × (word (Fin 6) → word (Fin 32)) × (word (Fin 32) × word (Fin 8) → Prop) × Prop × Prop)) (code : List (word (Fin 8))) (data : List Nat) (ffis : List mlstring) (cl : List mlstring) (inp : List char) :
    SUM (MAP strlen cl) + LENGTH cl ≤ cline_size ∧
        LENGTH inp ≤ stdin_size ∧
          LENGTH ffis ≤ LENGTH FFI_codes ∧
            code_start_offset (LENGTH ffis) + LENGTH code + 4 * LENGTH data < memory_size ∧
              im = init_memory code data ffis ∧
                asm_state0 = ag32_init_asm_state (im (cl, inp)) ag32_startup_addresses ∧
                  mc = ag32_machine_config ffis (LENGTH code) (LENGTH data) →
      let tr :=
        steps (fun s i => asmSem.asm i (word_add (asm_state.pc s) (n2w (LENGTH (ag32_enc i)))) s) asm_state0
          (startup_asm_code (LENGTH ffis) (LENGTH code) (4 * LENGTH data));
      steps_rel (asm_step (target.config ag32_target)) asm_state0 tr ∧
        let final_st := LAST (asm_state0 :: MAP Prod.snd tr);
        let num_ffis := LENGTH ffis;
        asm_state.pc final_st = n2w (code_start_offset num_ffis) ∧
          (read_bytearray (asm_state.pc final_st) (LENGTH code) fun a =>
                if IN a (machine_config.prog_addresses mc) then some (asm_state.mem final_st a) else none) =
              some code ∧
            let hs := n2w heap_start_offset;
            let ds := n2w (code_start_offset num_ffis + LENGTH code);
            asm_state.regs final_st 2 = hs ∧
              asm_state.regs final_st 4 = word_add hs (n2w heap_size) ∧
                word_of_bytes False (n2w 0)
                      (GENLIST (asm_state.mem final_st ∘ word_add (word_add hs (word_mul (n2w 0) (n2w 4))) ∘ n2w) 4) =
                    ds ∧
                  word_of_bytes False (n2w 0)
                        (GENLIST (asm_state.mem final_st ∘ word_add (word_add hs (word_mul (n2w 1) (n2w 4))) ∘ n2w) 4) =
                      word_add ds (n2w (4 * LENGTH data)) ∧
                    word_of_bytes False (n2w 0)
                          (GENLIST (asm_state.mem final_st ∘ word_add (word_add hs (word_mul (n2w 2) (n2w 4))) ∘ n2w) 4) =
                        word_add ds (n2w (4 * LENGTH data)) ∧
                      word_of_bytes False (n2w 0)
                            (GENLIST (asm_state.mem final_st ∘ word_add (word_add hs (word_mul (n2w 3) (n2w 4))) ∘ n2w)
                              4) =
                          ds ∧
                        word_of_bytes False (n2w 0)
                              (GENLIST (asm_state.mem final_st ∘ word_add (word_add hs (word_mul (n2w 4) (n2w 4))) ∘ n2w)
                                4) =
                            ds ∧
                          ∀ (k : Nat),
                            k < 4 * LENGTH data + 4 →
                              asm_state.mem final_st (word_add ds (n2w k)) = im (cl, inp) (word_add ds (n2w k)) := by replayed

/- HOL4: ∀code data ffis cl inp.
    SUM (MAP strlen cl) + LENGTH cl ≤ cline_size ∧ STRLEN inp ≤ stdin_size ∧ LENGTH ffis ≤ LENGTH FFI_codes ∧
    code_start_offset (LENGTH ffis) + LENGTH code + 4 * LENGTH data < memory_size ∧ im = init_memory code data ffis ∧
    iasmstate = init_asm_state code data ffis (cl,inp) ∧
    asm_state0 = ag32_init_asm_state (im (cl,inp)) ag32_startup_addresses ∧
    mc = ag32_machine_config ffis (LENGTH code) (LENGTH data) ⇒
    (λx y. ∃i. asm_step ag32_config x i y)꙳ asm_state0 iasmstate ∧
    (let
       num_ffis = LENGTH ffis;
       hs = n2w heap_start_offset;
       ds = n2w (code_start_offset num_ffis + LENGTH code)
     in
       iasmstate.pc = n2w (code_start_offset num_ffis) ∧
       read_bytearray iasmstate.pc (LENGTH code) (λa. if a ∈ mc.prog_addresses then SOME (iasmstate.mem a) else NONE) =
       SOME code ∧ iasmstate.regs 2 = hs ∧ iasmstate.regs 4 = hs + n2w heap_size ∧
       word_of_bytes F 0w (GENLIST (iasmstate.mem ∘ $+ (hs + 0w * 4w) ∘ n2w) 4) = ds ∧
       word_of_bytes F 0w (GENLIST (iasmstate.mem ∘ $+ (hs + 1w * 4w) ∘ n2w) 4) = ds + n2w (4 * LENGTH data) ∧
       word_of_bytes F 0w (GENLIST (iasmstate.mem ∘ $+ (hs + 2w * 4w) ∘ n2w) 4) = ds + n2w (4 * LENGTH data) ∧
       word_of_bytes F 0w (GENLIST (iasmstate.mem ∘ $+ (hs + 3w * 4w) ∘ n2w) 4) = ds ∧
       word_of_bytes F 0w (GENLIST (iasmstate.mem ∘ $+ (hs + 4w * 4w) ∘ n2w) 4) = ds ∧
       ∀k. k < 4 * LENGTH data + 4 ⇒ iasmstate.mem (ds + n2w k) = im (cl,inp) (ds + n2w k)) -/
theorem init_asm_state_RTC_asm_step (im : List mlstring × List char → word (Fin 32) → word (Fin 8)) (iasmstate : asm_state (Fin 32)) (asm_state0 : asm_state (Fin 32)) (mc : machine_config (Fin 32) ag32_state
  (word (Fin 32) × (word (Fin 6) → word (Fin 32)) × (word (Fin 32) × word (Fin 8) → Prop) × Prop × Prop)) (code : List (word (Fin 8))) (data : List Nat) (ffis : List mlstring) (cl : List mlstring) (inp : List char) :
    SUM (MAP strlen cl) + LENGTH cl ≤ cline_size ∧
        LENGTH inp ≤ stdin_size ∧
          LENGTH ffis ≤ LENGTH FFI_codes ∧
            code_start_offset (LENGTH ffis) + LENGTH code + 4 * LENGTH data < memory_size ∧
              im = init_memory code data ffis ∧
                iasmstate = init_asm_state code data ffis (cl, inp) ∧
                  asm_state0 = ag32_init_asm_state (im (cl, inp)) ag32_startup_addresses ∧
                    mc = ag32_machine_config ffis (LENGTH code) (LENGTH data) →
      RTC (fun x y => ∃ i, asm_step ag32_config x i y) asm_state0 iasmstate ∧
        let num_ffis := LENGTH ffis;
        let hs := n2w heap_start_offset;
        let ds := n2w (code_start_offset num_ffis + LENGTH code);
        asm_state.pc iasmstate = n2w (code_start_offset num_ffis) ∧
          (read_bytearray (asm_state.pc iasmstate) (LENGTH code) fun a =>
                if IN a (machine_config.prog_addresses mc) then some (asm_state.mem iasmstate a) else none) =
              some code ∧
            asm_state.regs iasmstate 2 = hs ∧
              asm_state.regs iasmstate 4 = word_add hs (n2w heap_size) ∧
                word_of_bytes False (n2w 0)
                      (GENLIST (asm_state.mem iasmstate ∘ word_add (word_add hs (word_mul (n2w 0) (n2w 4))) ∘ n2w) 4) =
                    ds ∧
                  word_of_bytes False (n2w 0)
                        (GENLIST (asm_state.mem iasmstate ∘ word_add (word_add hs (word_mul (n2w 1) (n2w 4))) ∘ n2w) 4) =
                      word_add ds (n2w (4 * LENGTH data)) ∧
                    word_of_bytes False (n2w 0)
                          (GENLIST (asm_state.mem iasmstate ∘ word_add (word_add hs (word_mul (n2w 2) (n2w 4))) ∘ n2w)
                            4) =
                        word_add ds (n2w (4 * LENGTH data)) ∧
                      word_of_bytes False (n2w 0)
                            (GENLIST (asm_state.mem iasmstate ∘ word_add (word_add hs (word_mul (n2w 3) (n2w 4))) ∘ n2w)
                              4) =
                          ds ∧
                        word_of_bytes False (n2w 0)
                              (GENLIST (asm_state.mem iasmstate ∘ word_add (word_add hs (word_mul (n2w 4) (n2w 4))) ∘ n2w)
                                4) =
                            ds ∧
                          ∀ (k : Nat),
                            k < 4 * LENGTH data + 4 →
                              asm_state.mem iasmstate (word_add ds (n2w k)) = im (cl, inp) (word_add ds (n2w k)) := by replayed

end ag32_memoryProof
