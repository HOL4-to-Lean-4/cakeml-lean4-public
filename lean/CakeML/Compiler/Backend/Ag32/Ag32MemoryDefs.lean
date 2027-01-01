import CakeML.Prelude.M22Library
import CakeML.Basis.ListProgSaved
import CakeML.Compiler.Encoders.Ag32.Ag32
import CakeML.Compiler.Encoders.Ag32.Ag32Target
import CakeML.Compiler.Encoders.Asm.Asm
import CakeML.Compiler.Backend.LabToTarget
import CakeML.Basis.Pure.Mlstring

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace ag32_memory
open HOL
open ag32 (Encode ag32_state dfn'Interrupt dfn'Jump dfn'JumpIfNotZero dfn'JumpIfZero dfn'LoadConstant dfn'LoadMEM dfn'LoadMEMByte dfn'Normal dfn'Shift dfn'StoreMEM dfn'StoreMEMByte funcT instruction reg_immT shiftT)
open ag32_target (ag32_enc)
open asm (Addr Arith Binop Const Inst JumpReg Mem Store addr arith asm binop inst memop reg_imm)
open byte (words_of_bytes)
open lab_to_target (ffi_offset)
open mlstring (explode implode mlstring)

/- HOL4: ∀m pc. get_mem_word m pc = m (pc + 3w) @@ m (pc + 2w) @@ m (pc + 1w) @@ m pc -/
def get_mem_word (m : word (Fin 32) → word (Fin 8)) (pc : word (Fin 32)) : word (Fin 32) :=
  word_concat (m (word_add pc (n2w 3)))
    (word_concat (m (word_add pc (n2w 2))) (word_concat (m (word_add pc (n2w 1))) (m pc) : word (Fin 16)) :
      word (Fin 24))

/- HOL4: ∀a w.
    set_mem_word a w = (a =+ (7 >< 0) w) ∘ (a + 1w =+ (15 >< 8) w) ∘ (a + 2w =+ (23 >< 16) w) ∘ (a + 3w =+ (31 >< 24) w) -/
def set_mem_word (a : word (Fin 32)) (w : word (Fin 32)) : (word (Fin 32) → word (Fin 8)) → word (Fin 32) → word (Fin 8) :=
  UPDATE a (word_extract 7 0 w) ∘
    UPDATE (word_add a (n2w 1)) (word_extract 15 8 w) ∘
      UPDATE (word_add a (n2w 2)) (word_extract 23 16 w) ∘ UPDATE (word_add a (n2w 3)) (word_extract 31 24 w)

/- HOL4: memory_size = 128 * 10 ** 6 -/
def memory_size : Nat := 128 * 10 ^ 6

/- HOL4: cline_size = 2 * 1024 -/
def cline_size : Nat := 2 * 1024

/- HOL4: stdin_size = 5 * 1024 * 1024 -/
def stdin_size : Nat := 5 * 1024 * 1024

/- HOL4: output_buffer_size = 2048 -/
def output_buffer_size : Nat := 2048

/- HOL4: heap_size = 80 * 1024 * 1024 -/
def heap_size : Nat := 80 * 1024 * 1024

/- HOL4: startup_code_size = 240 -/
def startup_code_size : Nat := 240

/- HOL4: FFI_codes =
  [(«»,0); («get_arg_count»,1); («get_arg_length»,2); («get_arg»,3); («read»,4); («write»,5); («open_in»,6);
   («open_out»,7); («close»,8)] -/
def FFI_codes : List (mlstring × Nat) :=
  [(implode [], 0), (implode (lit "get_arg_count"), 1), (implode (lit "get_arg_length"), 2),
    (implode (lit "get_arg"), 3), (implode (lit "read"), 4), (implode (lit "write"), 5), (implode (lit "open_in"), 6),
    (implode (lit "open_out"), 7), (implode (lit "close"), 8)]

/- HOL4: stdin_offset = startup_code_size + 4 + cline_size -/
def stdin_offset : Nat := startup_code_size + 4 + cline_size

/- HOL4: output_offset = stdin_offset + 4 + 4 + stdin_size -/
def output_offset : Nat := stdin_offset + 4 + 4 + stdin_size

/- HOL4: ffi_code_start_offset = output_offset + 8 + 4 + output_buffer_size + 4 -/
def ffi_code_start_offset : Nat := output_offset + 8 + 4 + output_buffer_size + 4

/- HOL4: length_ag32_ffi_code = 1272 -/
def length_ag32_ffi_code : Nat := 1272

/- HOL4: heap_start_offset = ffi_code_start_offset + length_ag32_ffi_code -/
def heap_start_offset : Nat := ffi_code_start_offset + length_ag32_ffi_code

/- HOL4: ffi_jumps_offset = heap_start_offset + heap_size -/
def ffi_jumps_offset : Nat := heap_start_offset + heap_size

/- HOL4: ag32_ffi_return_code =
  [Normal (fAdd,1w,Imm 0w,Imm 0w); Normal (fSnd,2w,Imm 0w,Imm 0w); Normal (fSnd,3w,Imm 0w,Imm 0w);
   Normal (fSnd,4w,Imm 0w,Imm 0w); Normal (fSnd,5w,Imm 0w,Imm 0w); Normal (fSnd,6w,Imm 0w,Imm 0w);
   Normal (fSnd,7w,Imm 0w,Imm 0w); Normal (fSnd,8w,Imm 0w,Imm 0w); Interrupt; Jump (fSnd,0w,Reg 0w)] -/
def ag32_ffi_return_code : List instruction :=
  [instruction.Normal (funcT.fAdd, n2w 1, reg_immT.Imm (n2w 0), reg_immT.Imm (n2w 0)),
    instruction.Normal (funcT.fSnd, n2w 2, reg_immT.Imm (n2w 0), reg_immT.Imm (n2w 0)),
    instruction.Normal (funcT.fSnd, n2w 3, reg_immT.Imm (n2w 0), reg_immT.Imm (n2w 0)),
    instruction.Normal (funcT.fSnd, n2w 4, reg_immT.Imm (n2w 0), reg_immT.Imm (n2w 0)),
    instruction.Normal (funcT.fSnd, n2w 5, reg_immT.Imm (n2w 0), reg_immT.Imm (n2w 0)),
    instruction.Normal (funcT.fSnd, n2w 6, reg_immT.Imm (n2w 0), reg_immT.Imm (n2w 0)),
    instruction.Normal (funcT.fSnd, n2w 7, reg_immT.Imm (n2w 0), reg_immT.Imm (n2w 0)),
    instruction.Normal (funcT.fSnd, n2w 8, reg_immT.Imm (n2w 0), reg_immT.Imm (n2w 0)), instruction.Interrupt,
    instruction.Jump (funcT.fSnd, n2w 0, reg_immT.Reg (n2w 0))]

/- HOL4: ∀s. ag32_ffi_return s =
      (let
         s = dfn'Normal (fAdd,1w,Imm 0w,Imm 0w) s;
         s = dfn'Normal (fSnd,2w,Imm 0w,Imm 0w) s;
         s = dfn'Normal (fSnd,3w,Imm 0w,Imm 0w) s;
         s = dfn'Normal (fSnd,4w,Imm 0w,Imm 0w) s;
         s = dfn'Normal (fSnd,5w,Imm 0w,Imm 0w) s;
         s = dfn'Normal (fSnd,6w,Imm 0w,Imm 0w) s;
         s = dfn'Normal (fSnd,7w,Imm 0w,Imm 0w) s;
         s = dfn'Normal (fSnd,8w,Imm 0w,Imm 0w) s;
         s = dfn'Interrupt s;
         s = dfn'Jump (fSnd,0w,Reg 0w) s
       in
         s) -/
def ag32_ffi_return (s : ag32_state) : ag32_state :=
  let s := dfn'Normal (funcT.fAdd, n2w 1, reg_immT.Imm (n2w 0), reg_immT.Imm (n2w 0)) s;
  let s := dfn'Normal (funcT.fSnd, n2w 2, reg_immT.Imm (n2w 0), reg_immT.Imm (n2w 0)) s;
  let s := dfn'Normal (funcT.fSnd, n2w 3, reg_immT.Imm (n2w 0), reg_immT.Imm (n2w 0)) s;
  let s := dfn'Normal (funcT.fSnd, n2w 4, reg_immT.Imm (n2w 0), reg_immT.Imm (n2w 0)) s;
  let s := dfn'Normal (funcT.fSnd, n2w 5, reg_immT.Imm (n2w 0), reg_immT.Imm (n2w 0)) s;
  let s := dfn'Normal (funcT.fSnd, n2w 6, reg_immT.Imm (n2w 0), reg_immT.Imm (n2w 0)) s;
  let s := dfn'Normal (funcT.fSnd, n2w 7, reg_immT.Imm (n2w 0), reg_immT.Imm (n2w 0)) s;
  let s := dfn'Normal (funcT.fSnd, n2w 8, reg_immT.Imm (n2w 0), reg_immT.Imm (n2w 0)) s;
  let s := dfn'Interrupt s;
  let s := dfn'Jump (funcT.fSnd, n2w 0, reg_immT.Reg (n2w 0)) s;
  s

/- HOL4: ag32_ffi_copy_code =
  [JumpIfZero (fSnd,Reg 2w,Imm 0w,Reg 1w); LoadMEMByte (8w,Reg 3w); StoreMEMByte (Reg 8w,Reg 5w);
   Normal (fInc,3w,Reg 3w,Imm 1w); Normal (fInc,5w,Reg 5w,Imm 1w); Normal (fDec,1w,Reg 1w,Imm 1w);
   JumpIfZero (fSnd,Imm (4w * -6w),Imm 0w,Imm 0w)] -/
def ag32_ffi_copy_code : List instruction :=
  [instruction.JumpIfZero (funcT.fSnd, reg_immT.Reg (n2w 2), reg_immT.Imm (n2w 0), reg_immT.Reg (n2w 1)),
    instruction.LoadMEMByte (n2w 8, reg_immT.Reg (n2w 3)),
    instruction.StoreMEMByte (reg_immT.Reg (n2w 8), reg_immT.Reg (n2w 5)),
    instruction.Normal (funcT.fInc, n2w 3, reg_immT.Reg (n2w 3), reg_immT.Imm (n2w 1)),
    instruction.Normal (funcT.fInc, n2w 5, reg_immT.Reg (n2w 5), reg_immT.Imm (n2w 1)),
    instruction.Normal (funcT.fDec, n2w 1, reg_immT.Reg (n2w 1), reg_immT.Imm (n2w 1)),
    instruction.JumpIfZero
      (funcT.fSnd, reg_immT.Imm (word_mul (n2w 4) (word_2comp (n2w 6))), reg_immT.Imm (n2w 0), reg_immT.Imm (n2w 0))]

/- HOL4: ∀s0.
    ag32_ffi_copy s0 =
    (let
       s = dfn'JumpIfZero (fSnd,Reg 2w,Imm 0w,Reg 1w) s0
     in
       if s0.R 1w = 0w then s
       else
         (let
            s' = dfn'LoadMEMByte (8w,Reg 3w) s;
            s'' = dfn'StoreMEMByte (Reg 8w,Reg 5w) s';
            s'³' = dfn'Normal (fInc,3w,Reg 3w,Imm 1w) s'';
            s'⁴' = dfn'Normal (fInc,5w,Reg 5w,Imm 1w) s'³';
            s0' = dfn'Normal (fDec,1w,Reg 1w,Imm 1w) s'⁴';
            s'⁵' = dfn'JumpIfZero (fSnd,Imm (4w * -6w),Imm 0w,Imm 0w) s0'
          in
            ag32_ffi_copy s'⁵')) -/
theorem Aux.reg_eq (i j : Nat) (hi : i < 64) (hj : j < 64) : ((n2w i : word (Fin 6)) = n2w j) = (i = j) := by
  have h : HOL.dimindex (Fin 6) = 6 := _root_.Aux.dimindex_fin 6 (by omega)
  refine propext ⟨fun e => ?_, fun e => by rw [e]⟩
  have e' := congrArg BitVec.toNat e
  simp only [n2w, BitVec.toNat_ofNat, h] at e'
  omega

noncomputable def Aux.first (P : Nat → Prop) : Nat := Classical.epsilon (fun n => P n ∧ ∀ k, k < n → ¬P k)

theorem Aux.first_spec (P : Nat → Prop) (h : ∃ n, P n) : P (Aux.first P) ∧ ∀ k, k < Aux.first P → ¬P k := by
  have : ∃ n, P n ∧ ∀ k, k < n → ¬P k := by
    obtain ⟨n, hn⟩ := h
    induction n using Nat.strongRecOn with
    | ind n ih =>
      by_cases c : ∃ k, k < n ∧ P k
      · obtain ⟨k, hk, hp⟩ := c
        exact ih k hk hp
      · exact ⟨n, hn, fun k hk hp => c ⟨k, hk, hp⟩⟩
  exact Classical.epsilon_spec this

theorem Aux.first_step (m m' : word (Fin 32) → word (Fin 8)) (a : word (Fin 32)) (h : ∃ n, m (word_add a (n2w n)) = n2w 0)
    (h0 : ¬m a = n2w 0) (hm : ∀ i, i ≤ Aux.first (fun n => m (word_add a (n2w n)) = n2w 0) → m' (word_add a (n2w i)) = m (word_add a (n2w i))) :
    Aux.first (fun n => m' (word_add (word_add a (n2w 1)) (n2w n)) = n2w 0) <
      Aux.first (fun n => m (word_add a (n2w n)) = n2w 0) := by
  have sp := Aux.first_spec (fun n => m (word_add a (n2w n)) = n2w 0) h
  generalize hd : Aux.first (fun n => m (word_add a (n2w n)) = n2w 0) = d at sp hm ⊢
  cases d with
  | zero =>
    refine absurd ?_ h0
    simpa [word_add, n2w] using sp.1
  | succ d =>
    have e : word_add (word_add a (n2w 1)) (n2w d) = word_add a (n2w (d + 1)) := by
      simp only [word_add, n2w, BitVec.ofNat_add]
      rw [BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat _ 1)]
    have z : m' (word_add (word_add a (n2w 1)) (n2w d)) = n2w 0 := by
      rw [e, hm _ (Nat.le_refl _)]; exact sp.1
    have sp' := Aux.first_spec (fun n => m' (word_add (word_add a (n2w 1)) (n2w n)) = n2w 0) ⟨d, z⟩
    refine Nat.lt_succ_of_le (Nat.le_of_not_lt fun c => sp'.2 d c z)

theorem Aux.w2w_byte_ne (b : word (Fin 8)) (h : ¬(w2w b : word (Fin 32)) = n2w 0) : ¬b = n2w 0 := by
  intro e; apply h; subst e; simp [w2w, w2n, n2w]
def ag32_ffi_copy : ag32_state → ag32_state
  | s0 =>
    let s := dfn'JumpIfZero (funcT.fSnd, reg_immT.Reg (n2w 2), reg_immT.Imm (n2w 0), reg_immT.Reg (n2w 1)) s0;
    if ag32_state.R s0 (n2w 1) = n2w 0 then s
    else
      let s' := dfn'LoadMEMByte (n2w 8, reg_immT.Reg (n2w 3)) s;
      let s'' := dfn'StoreMEMByte (reg_immT.Reg (n2w 8), reg_immT.Reg (n2w 5)) s';
      let s''' := dfn'Normal (funcT.fInc, n2w 3, reg_immT.Reg (n2w 3), reg_immT.Imm (n2w 1)) s'';
      let s'''' := dfn'Normal (funcT.fInc, n2w 5, reg_immT.Reg (n2w 5), reg_immT.Imm (n2w 1)) s''';
      let s0' := dfn'Normal (funcT.fDec, n2w 1, reg_immT.Reg (n2w 1), reg_immT.Imm (n2w 1)) s'''';
      let s''''' :=
        dfn'JumpIfZero
          (funcT.fSnd, reg_immT.Imm (word_mul (n2w 4) (word_2comp (n2w 6))), reg_immT.Imm (n2w 0), reg_immT.Imm (n2w 0))
          s0';
      ag32_ffi_copy s'''''
  termination_by s0 => w2n (ag32_state.R s0 (n2w 1))
  decreasing_by
    rename_i h
    refine Nat.lt_of_le_of_lt (Nat.le_of_eq (congrArg w2n ?_)) (w2n_pred_lt _ h)
    simp +zetaDelta [dfn'JumpIfZero, dfn'JumpIfNotZero, dfn'Normal, dfn'LoadMEMByte, dfn'StoreMEMByte, ag32.norm, ag32.ALU, ag32.ri2word, ag32.incPC, UPDATE, Aux.reg_eq, apply_ite ag32_state.R, apply_ite ag32_state.MEM]

/- HOL4: ag32_ffi__entrypoint = 0 -/
def ag32_ffi__entrypoint : Nat := 0

/- HOL4: ∀s. ag32_ffi_ s = (let s = dfn'Normal (fAdd,5w,Imm 0w,Imm 0w) s in dfn'Jump (fSnd,0w,Reg 0w) s) -/
def ag32_ffi_ (s : ag32_state) : ag32_state :=
  let s := dfn'Normal (funcT.fAdd, n2w 5, reg_immT.Imm (n2w 0), reg_immT.Imm (n2w 0)) s;
  dfn'Jump (funcT.fSnd, n2w 0, reg_immT.Reg (n2w 0)) s

/- HOL4: ag32_ffi__code = [Normal (fAdd,5w,Imm 0w,Imm 0w); Jump (fSnd,0w,Reg 0w)] -/
def ag32_ffi__code : List instruction :=
  [instruction.Normal (funcT.fAdd, n2w 5, reg_immT.Imm (n2w 0), reg_immT.Imm (n2w 0)),
    instruction.Jump (funcT.fSnd, n2w 0, reg_immT.Reg (n2w 0))]

/- HOL4: ag32_ffi_get_arg_count_entrypoint = ag32_ffi__entrypoint + 4 * LENGTH ag32_ffi__code -/
def ag32_ffi_get_arg_count_entrypoint : Nat := ag32_ffi__entrypoint + 4 * LENGTH ag32_ffi__code

/- HOL4: ag32_ffi_get_arg_count_main_code =
  [LoadConstant (5w,F,n2w (ffi_code_start_offset − 1));
   StoreMEMByte (Imm (n2w (THE (ALOOKUP FFI_codes «get_arg_count»))),Reg 5w); LoadConstant (5w,F,n2w startup_code_size);
   LoadMEM (5w,Reg 5w); StoreMEMByte (Reg 5w,Reg 3w); Shift (shiftLR,5w,Reg 5w,Imm 8w); Normal (fInc,3w,Reg 3w,Imm 0w);
   StoreMEMByte (Reg 5w,Reg 3w)] -/
def ag32_ffi_get_arg_count_main_code : List instruction :=
  [instruction.LoadConstant (n2w 5, False, n2w (ffi_code_start_offset - 1)),
    instruction.StoreMEMByte
      (reg_immT.Imm (n2w (THE (ALOOKUP FFI_codes (implode (lit "get_arg_count"))))), reg_immT.Reg (n2w 5)),
    instruction.LoadConstant (n2w 5, False, n2w startup_code_size), instruction.LoadMEM (n2w 5, reg_immT.Reg (n2w 5)),
    instruction.StoreMEMByte (reg_immT.Reg (n2w 5), reg_immT.Reg (n2w 3)),
    instruction.Shift (shiftT.shiftLR, n2w 5, reg_immT.Reg (n2w 5), reg_immT.Imm (n2w 8)),
    instruction.Normal (funcT.fInc, n2w 3, reg_immT.Reg (n2w 3), reg_immT.Imm (n2w 0)),
    instruction.StoreMEMByte (reg_immT.Reg (n2w 5), reg_immT.Reg (n2w 3))]

/- HOL4: ag32_ffi_get_arg_count_code = ag32_ffi_get_arg_count_main_code ++ ag32_ffi_return_code -/
def ag32_ffi_get_arg_count_code : List instruction :=
  APPEND ag32_ffi_get_arg_count_main_code ag32_ffi_return_code

/- HOL4: ∀s. ag32_ffi_get_arg_count_main s =
      (let
         s = dfn'LoadConstant (5w,F,n2w (ffi_code_start_offset − 1)) s;
         s = dfn'StoreMEMByte (Imm (n2w (THE (ALOOKUP FFI_codes «get_arg_count»))),Reg 5w) s;
         s = dfn'LoadConstant (5w,F,n2w startup_code_size) s;
         s = dfn'LoadMEM (5w,Reg 5w) s;
         s = dfn'StoreMEMByte (Reg 5w,Reg 3w) s;
         s = dfn'Shift (shiftLR,5w,Reg 5w,Imm 8w) s;
         s = dfn'Normal (fInc,3w,Reg 3w,Imm 0w) s;
         s = dfn'StoreMEMByte (Reg 5w,Reg 3w) s
       in
         s) -/
def ag32_ffi_get_arg_count_main (s : ag32_state) : ag32_state :=
  let s := dfn'LoadConstant (n2w 5, False, n2w (ffi_code_start_offset - 1)) s;
  let s :=
    dfn'StoreMEMByte
      (reg_immT.Imm (n2w (THE (ALOOKUP FFI_codes (implode (lit "get_arg_count"))))), reg_immT.Reg (n2w 5)) s;
  let s := dfn'LoadConstant (n2w 5, False, n2w startup_code_size) s;
  let s := dfn'LoadMEM (n2w 5, reg_immT.Reg (n2w 5)) s;
  let s := dfn'StoreMEMByte (reg_immT.Reg (n2w 5), reg_immT.Reg (n2w 3)) s;
  let s := dfn'Shift (shiftT.shiftLR, n2w 5, reg_immT.Reg (n2w 5), reg_immT.Imm (n2w 8)) s;
  let s := dfn'Normal (funcT.fInc, n2w 3, reg_immT.Reg (n2w 3), reg_immT.Imm (n2w 0)) s;
  let s := dfn'StoreMEMByte (reg_immT.Reg (n2w 5), reg_immT.Reg (n2w 3)) s;
  s

/- HOL4: ∀s. ag32_ffi_get_arg_count s = (let s = ag32_ffi_get_arg_count_main s in ag32_ffi_return s) -/
def ag32_ffi_get_arg_count (s : ag32_state) : ag32_state :=
  let s := ag32_ffi_get_arg_count_main s;
  ag32_ffi_return s

/- HOL4: ag32_ffi_get_arg_length_entrypoint = ag32_ffi_get_arg_count_entrypoint + 4 * LENGTH ag32_ffi_get_arg_count_code -/
def ag32_ffi_get_arg_length_entrypoint : Nat :=
  ag32_ffi_get_arg_count_entrypoint + 4 * LENGTH ag32_ffi_get_arg_count_code

/- HOL4: ag32_ffi_get_arg_length_setup_code =
  [LoadConstant (5w,F,n2w (ffi_code_start_offset − 1));
   StoreMEMByte (Imm (n2w (THE (ALOOKUP FFI_codes «get_arg_length»))),Reg 5w);
   LoadConstant (5w,F,n2w (startup_code_size + 4)); LoadMEMByte (6w,Reg 3w); Normal (fInc,3w,Reg 3w,Imm 1w);
   LoadMEMByte (7w,Reg 3w); Shift (shiftLL,7w,Reg 7w,Imm 8w); Normal (fDec,3w,Reg 3w,Imm 1w);
   Normal (fInc,6w,Reg 6w,Imm 1w); Normal (fAdd,6w,Reg 6w,Reg 7w); LoadConstant (7w,F,n2w (4 * 8))] -/
def ag32_ffi_get_arg_length_setup_code : List instruction :=
  [instruction.LoadConstant (n2w 5, False, n2w (ffi_code_start_offset - 1)),
    instruction.StoreMEMByte
      (reg_immT.Imm (n2w (THE (ALOOKUP FFI_codes (implode (lit "get_arg_length"))))), reg_immT.Reg (n2w 5)),
    instruction.LoadConstant (n2w 5, False, n2w (startup_code_size + 4)),
    instruction.LoadMEMByte (n2w 6, reg_immT.Reg (n2w 3)),
    instruction.Normal (funcT.fInc, n2w 3, reg_immT.Reg (n2w 3), reg_immT.Imm (n2w 1)),
    instruction.LoadMEMByte (n2w 7, reg_immT.Reg (n2w 3)),
    instruction.Shift (shiftT.shiftLL, n2w 7, reg_immT.Reg (n2w 7), reg_immT.Imm (n2w 8)),
    instruction.Normal (funcT.fDec, n2w 3, reg_immT.Reg (n2w 3), reg_immT.Imm (n2w 1)),
    instruction.Normal (funcT.fInc, n2w 6, reg_immT.Reg (n2w 6), reg_immT.Imm (n2w 1)),
    instruction.Normal (funcT.fAdd, n2w 6, reg_immT.Reg (n2w 6), reg_immT.Reg (n2w 7)),
    instruction.LoadConstant (n2w 7, False, n2w (4 * 8))]

/- HOL4: ag32_ffi_get_arg_length_loop_code =
  [JumpIfZero (fSnd,Reg 7w,Imm 0w,Reg 6w); Normal (fSnd,4w,Reg 4w,Imm 0w); LoadMEMByte (8w,Reg 5w);
   Normal (fInc,5w,Reg 5w,Imm 1w); Normal (fInc,4w,Reg 4w,Imm 1w); JumpIfNotZero (fSnd,Imm (4w * -3w),Imm 0w,Reg 8w);
   Normal (fDec,6w,Reg 6w,Imm 1w); JumpIfZero (fSnd,Imm (4w * -7w),Imm 0w,Imm 0w)] -/
def ag32_ffi_get_arg_length_loop_code : List instruction :=
  [instruction.JumpIfZero (funcT.fSnd, reg_immT.Reg (n2w 7), reg_immT.Imm (n2w 0), reg_immT.Reg (n2w 6)),
    instruction.Normal (funcT.fSnd, n2w 4, reg_immT.Reg (n2w 4), reg_immT.Imm (n2w 0)),
    instruction.LoadMEMByte (n2w 8, reg_immT.Reg (n2w 5)),
    instruction.Normal (funcT.fInc, n2w 5, reg_immT.Reg (n2w 5), reg_immT.Imm (n2w 1)),
    instruction.Normal (funcT.fInc, n2w 4, reg_immT.Reg (n2w 4), reg_immT.Imm (n2w 1)),
    instruction.JumpIfNotZero
      (funcT.fSnd, reg_immT.Imm (word_mul (n2w 4) (word_2comp (n2w 3))), reg_immT.Imm (n2w 0), reg_immT.Reg (n2w 8)),
    instruction.Normal (funcT.fDec, n2w 6, reg_immT.Reg (n2w 6), reg_immT.Imm (n2w 1)),
    instruction.JumpIfZero
      (funcT.fSnd, reg_immT.Imm (word_mul (n2w 4) (word_2comp (n2w 7))), reg_immT.Imm (n2w 0), reg_immT.Imm (n2w 0))]

/- HOL4: ag32_ffi_get_arg_length_store_code =
  [Normal (fDec,4w,Reg 4w,Imm 1w); StoreMEMByte (Reg 4w,Reg 3w); Shift (shiftLR,4w,Reg 4w,Imm 8w);
   Normal (fInc,3w,Reg 3w,Imm 1w); StoreMEMByte (Reg 4w,Reg 3w)] -/
def ag32_ffi_get_arg_length_store_code : List instruction :=
  [instruction.Normal (funcT.fDec, n2w 4, reg_immT.Reg (n2w 4), reg_immT.Imm (n2w 1)),
    instruction.StoreMEMByte (reg_immT.Reg (n2w 4), reg_immT.Reg (n2w 3)),
    instruction.Shift (shiftT.shiftLR, n2w 4, reg_immT.Reg (n2w 4), reg_immT.Imm (n2w 8)),
    instruction.Normal (funcT.fInc, n2w 3, reg_immT.Reg (n2w 3), reg_immT.Imm (n2w 1)),
    instruction.StoreMEMByte (reg_immT.Reg (n2w 4), reg_immT.Reg (n2w 3))]

/- HOL4: ag32_ffi_get_arg_length_code =
  ag32_ffi_get_arg_length_setup_code ++ ag32_ffi_get_arg_length_loop_code ++ ag32_ffi_get_arg_length_store_code ++
  ag32_ffi_return_code -/
def ag32_ffi_get_arg_length_code : List instruction :=
  APPEND
    (APPEND (APPEND ag32_ffi_get_arg_length_setup_code ag32_ffi_get_arg_length_loop_code)
      ag32_ffi_get_arg_length_store_code)
    ag32_ffi_return_code

/- HOL4: ∀s. ag32_ffi_get_arg_length_setup s =
      (let
         s = dfn'LoadConstant (5w,F,n2w (ffi_code_start_offset − 1)) s;
         s = dfn'StoreMEMByte (Imm (n2w (THE (ALOOKUP FFI_codes «get_arg_length»))),Reg 5w) s;
         s = dfn'LoadConstant (5w,F,n2w (startup_code_size + 4)) s;
         s = dfn'LoadMEMByte (6w,Reg 3w) s;
         s = dfn'Normal (fInc,3w,Reg 3w,Imm 1w) s;
         s = dfn'LoadMEMByte (7w,Reg 3w) s;
         s = dfn'Shift (shiftLL,7w,Reg 7w,Imm 8w) s;
         s = dfn'Normal (fDec,3w,Reg 3w,Imm 1w) s;
         s = dfn'Normal (fInc,6w,Reg 6w,Imm 1w) s;
         s = dfn'Normal (fAdd,6w,Reg 6w,Reg 7w) s;
         s = dfn'LoadConstant (7w,F,n2w (4 * 8)) s
       in
         s) -/
def ag32_ffi_get_arg_length_setup (s : ag32_state) : ag32_state :=
  let s := dfn'LoadConstant (n2w 5, False, n2w (ffi_code_start_offset - 1)) s;
  let s :=
    dfn'StoreMEMByte
      (reg_immT.Imm (n2w (THE (ALOOKUP FFI_codes (implode (lit "get_arg_length"))))), reg_immT.Reg (n2w 5)) s;
  let s := dfn'LoadConstant (n2w 5, False, n2w (startup_code_size + 4)) s;
  let s := dfn'LoadMEMByte (n2w 6, reg_immT.Reg (n2w 3)) s;
  let s := dfn'Normal (funcT.fInc, n2w 3, reg_immT.Reg (n2w 3), reg_immT.Imm (n2w 1)) s;
  let s := dfn'LoadMEMByte (n2w 7, reg_immT.Reg (n2w 3)) s;
  let s := dfn'Shift (shiftT.shiftLL, n2w 7, reg_immT.Reg (n2w 7), reg_immT.Imm (n2w 8)) s;
  let s := dfn'Normal (funcT.fDec, n2w 3, reg_immT.Reg (n2w 3), reg_immT.Imm (n2w 1)) s;
  let s := dfn'Normal (funcT.fInc, n2w 6, reg_immT.Reg (n2w 6), reg_immT.Imm (n2w 1)) s;
  let s := dfn'Normal (funcT.fAdd, n2w 6, reg_immT.Reg (n2w 6), reg_immT.Reg (n2w 7)) s;
  let s := dfn'LoadConstant (n2w 7, False, n2w (4 * 8)) s;
  s

/- HOL4: ∀s. ag32_ffi_get_arg_length_loop1 s =
      if ∀n. s.MEM (s.R 5w + n2w n) ≠ 0w then s
      else
        (let
           s' = dfn'LoadMEMByte (8w,Reg 5w) s;
           s'' = dfn'Normal (fInc,5w,Reg 5w,Imm 1w) s';
           s0 = dfn'Normal (fInc,4w,Reg 4w,Imm 1w) s'';
           s'³' = dfn'JumpIfNotZero (fSnd,Imm (4w * -3w),Imm 0w,Reg 8w) s0
         in
           if s0.R 8w = 0w then s'³' else ag32_ffi_get_arg_length_loop1 s'³') -/
def ag32_ffi_get_arg_length_loop1 : ag32_state → ag32_state
  | s =>
    if ∀ (n : Nat), ¬ag32_state.MEM s (word_add (ag32_state.R s (n2w 5)) (n2w n)) = n2w 0 then s
    else
      let s' := dfn'LoadMEMByte (n2w 8, reg_immT.Reg (n2w 5)) s;
      let s'' := dfn'Normal (funcT.fInc, n2w 5, reg_immT.Reg (n2w 5), reg_immT.Imm (n2w 1)) s';
      let s0 := dfn'Normal (funcT.fInc, n2w 4, reg_immT.Reg (n2w 4), reg_immT.Imm (n2w 1)) s'';
      let s''' :=
        dfn'JumpIfNotZero
          (funcT.fSnd, reg_immT.Imm (word_mul (n2w 4) (word_2comp (n2w 3))), reg_immT.Imm (n2w 0), reg_immT.Reg (n2w 8))
          s0;
      if ag32_state.R s0 (n2w 8) = n2w 0 then s''' else ag32_ffi_get_arg_length_loop1 s'''
  termination_by s => Aux.first (fun n => ag32_state.MEM s (word_add (ag32_state.R s (n2w 5)) (n2w n)) = n2w 0)
  decreasing_by
    rename_i hz h
    have hz' := Classical.not_forall.mp hz
    simp only [Classical.not_not] at hz'
    have hb : ¬ag32_state.MEM s (ag32_state.R s (n2w 5)) = n2w 0 := by
      refine Aux.w2w_byte_ne _ fun e => h ?_
      simp +zetaDelta [dfn'JumpIfZero, dfn'JumpIfNotZero, dfn'Normal, dfn'LoadMEMByte, dfn'StoreMEMByte, ag32.norm, ag32.ALU, ag32.ri2word, ag32.incPC, UPDATE, Aux.reg_eq, apply_ite ag32_state.R, apply_ite ag32_state.MEM]
      exact e
    refine Nat.lt_of_le_of_lt (Nat.le_of_eq (congrArg Aux.first ?_)) (Aux.first_step _ (ag32_state.MEM s) _ hz' hb (fun _ _ => rfl))
    simp +zetaDelta [dfn'JumpIfZero, dfn'JumpIfNotZero, dfn'Normal, dfn'LoadMEMByte, dfn'StoreMEMByte, ag32.norm, ag32.ALU, ag32.ri2word, ag32.incPC, UPDATE, Aux.reg_eq, apply_ite ag32_state.R, apply_ite ag32_state.MEM]

/- HOL4: ∀s0.
    ag32_ffi_get_arg_length_loop s0 =
    (let
       s = dfn'JumpIfZero (fSnd,Reg 7w,Imm 0w,Reg 6w) s0
     in
       if s0.R 6w = 0w then s
       else
         (let
            s' = dfn'Normal (fSnd,4w,Reg 4w,Imm 0w) s;
            s'' = ag32_ffi_get_arg_length_loop1 s';
            s'³' = dfn'Normal (fDec,6w,Reg 6w,Imm 1w) s'';
            s'⁴' = dfn'JumpIfZero (fSnd,Imm (4w * -7w),Imm 0w,Imm 0w) s'³'
          in
            ag32_ffi_get_arg_length_loop s'⁴')) -/
theorem Aux.loop1_R6 (s : ag32_state) : ag32_state.R (ag32_ffi_get_arg_length_loop1 s) (n2w 6) = ag32_state.R s (n2w 6) := by
  induction s using ag32_ffi_get_arg_length_loop1.induct <;> rw [ag32_ffi_get_arg_length_loop1.eq_def] <;>
    simp_all +zetaDelta [dfn'JumpIfZero, dfn'JumpIfNotZero, dfn'Normal, dfn'LoadMEMByte, dfn'StoreMEMByte, ag32.norm, ag32.ALU, ag32.ri2word, ag32.incPC, UPDATE, Aux.reg_eq, apply_ite ag32_state.R, apply_ite ag32_state.MEM]
  all_goals (split <;> simp_all [UPDATE, Aux.reg_eq])
def ag32_ffi_get_arg_length_loop : ag32_state → ag32_state
  | s0 =>
    let s := dfn'JumpIfZero (funcT.fSnd, reg_immT.Reg (n2w 7), reg_immT.Imm (n2w 0), reg_immT.Reg (n2w 6)) s0;
    if ag32_state.R s0 (n2w 6) = n2w 0 then s
    else
      let s' := dfn'Normal (funcT.fSnd, n2w 4, reg_immT.Reg (n2w 4), reg_immT.Imm (n2w 0)) s;
      let s'' := ag32_ffi_get_arg_length_loop1 s';
      let s''' := dfn'Normal (funcT.fDec, n2w 6, reg_immT.Reg (n2w 6), reg_immT.Imm (n2w 1)) s'';
      let s'''' :=
        dfn'JumpIfZero
          (funcT.fSnd, reg_immT.Imm (word_mul (n2w 4) (word_2comp (n2w 7))), reg_immT.Imm (n2w 0), reg_immT.Imm (n2w 0))
          s''';
      ag32_ffi_get_arg_length_loop s''''
  termination_by s0 => w2n (ag32_state.R s0 (n2w 6))
  decreasing_by
    rename_i h
    refine Nat.lt_of_le_of_lt (Nat.le_of_eq (congrArg w2n ?_)) (w2n_pred_lt _ h)
    simp +zetaDelta [dfn'JumpIfZero, dfn'JumpIfNotZero, dfn'Normal, dfn'LoadMEMByte, dfn'StoreMEMByte, ag32.norm, ag32.ALU, ag32.ri2word, ag32.incPC, UPDATE, Aux.reg_eq, apply_ite ag32_state.R, apply_ite ag32_state.MEM, Aux.loop1_R6]

/- HOL4: ∀m acc a.
    get_next_mem_arg m a acc =
    if m a = 0w ∨ ∀n. m (a + n2w n) ≠ 0w then (a,REVERSE acc) else get_next_mem_arg m (a + 1w) (m a::acc) -/
def get_next_mem_arg : (word (Fin 32) → word (Fin 8)) → word (Fin 32) → List (word (Fin 8)) → word (Fin 32) × List (word (Fin 8))
  | m, a, acc =>
    if m a = n2w 0 ∨ ∀ (n : Nat), ¬m (word_add a (n2w n)) = n2w 0 then (a, REVERSE acc)
    else get_next_mem_arg m (word_add a (n2w 1)) (m a :: acc)
  termination_by m a _ => Aux.first (fun n => m (word_add a (n2w n)) = n2w 0)
  decreasing_by
    rename_i h
    have hz := Classical.not_forall.mp (fun c => h (Or.inr c))
    simp only [Classical.not_not] at hz
    exact Aux.first_step m m a hz (fun c => h (Or.inl c)) (fun _ _ => rfl)

/- HOL4: (∀m a. get_mem_arg m a 0 = get_next_mem_arg m a []) ∧
  ∀m a n. get_mem_arg m a (SUC n) = (let (a,_0) = get_next_mem_arg m a [] in get_mem_arg m (a + 1w) n) -/
def get_mem_arg : (word (Fin 32) → word (Fin 8)) → word (Fin 32) → Nat → word (Fin 32) × List (word (Fin 8))
  | m, a, 0 => get_next_mem_arg m a []
  | m, a, Nat.succ n =>
    let (a, _) := get_next_mem_arg m a [];
    get_mem_arg m (word_add a (n2w 1)) n

/- HOL4: ∀s. ag32_ffi_get_arg_length_store s =
      (let
         s = dfn'Normal (fDec,4w,Reg 4w,Imm 1w) s;
         s = dfn'StoreMEMByte (Reg 4w,Reg 3w) s;
         s = dfn'Shift (shiftLR,4w,Reg 4w,Imm 8w) s;
         s = dfn'Normal (fInc,3w,Reg 3w,Imm 1w) s;
         s = dfn'StoreMEMByte (Reg 4w,Reg 3w) s
       in
         s) -/
def ag32_ffi_get_arg_length_store (s : ag32_state) : ag32_state :=
  let s := dfn'Normal (funcT.fDec, n2w 4, reg_immT.Reg (n2w 4), reg_immT.Imm (n2w 1)) s;
  let s := dfn'StoreMEMByte (reg_immT.Reg (n2w 4), reg_immT.Reg (n2w 3)) s;
  let s := dfn'Shift (shiftT.shiftLR, n2w 4, reg_immT.Reg (n2w 4), reg_immT.Imm (n2w 8)) s;
  let s := dfn'Normal (funcT.fInc, n2w 3, reg_immT.Reg (n2w 3), reg_immT.Imm (n2w 1)) s;
  let s := dfn'StoreMEMByte (reg_immT.Reg (n2w 4), reg_immT.Reg (n2w 3)) s;
  s

/- HOL4: ∀s. ag32_ffi_get_arg_length s =
      (let
         s = ag32_ffi_get_arg_length_setup s;
         s = ag32_ffi_get_arg_length_loop s;
         s = ag32_ffi_get_arg_length_store s
       in
         ag32_ffi_return s) -/
def ag32_ffi_get_arg_length (s : ag32_state) : ag32_state :=
  let s := ag32_ffi_get_arg_length_setup s;
  let s := ag32_ffi_get_arg_length_loop s;
  let s := ag32_ffi_get_arg_length_store s;
  ag32_ffi_return s

/- HOL4: ag32_ffi_get_arg_entrypoint = ag32_ffi_get_arg_length_entrypoint + 4 * LENGTH ag32_ffi_get_arg_length_code -/
def ag32_ffi_get_arg_entrypoint : Nat :=
  ag32_ffi_get_arg_length_entrypoint + 4 * LENGTH ag32_ffi_get_arg_length_code

/- HOL4: ag32_ffi_get_arg_setup_code =
  [LoadConstant (5w,F,n2w (ffi_code_start_offset − 1));
   StoreMEMByte (Imm (n2w (THE (ALOOKUP FFI_codes «get_arg»))),Reg 5w); LoadConstant (5w,F,n2w (startup_code_size + 4));
   LoadMEMByte (6w,Reg 3w); Normal (fInc,3w,Reg 3w,Imm 1w); LoadMEMByte (7w,Reg 3w); Shift (shiftLL,7w,Reg 7w,Imm 8w);
   Normal (fDec,3w,Reg 3w,Imm 1w); Normal (fAdd,6w,Reg 6w,Reg 7w)] -/
def ag32_ffi_get_arg_setup_code : List instruction :=
  [instruction.LoadConstant (n2w 5, False, n2w (ffi_code_start_offset - 1)),
    instruction.StoreMEMByte
      (reg_immT.Imm (n2w (THE (ALOOKUP FFI_codes (implode (lit "get_arg"))))), reg_immT.Reg (n2w 5)),
    instruction.LoadConstant (n2w 5, False, n2w (startup_code_size + 4)),
    instruction.LoadMEMByte (n2w 6, reg_immT.Reg (n2w 3)),
    instruction.Normal (funcT.fInc, n2w 3, reg_immT.Reg (n2w 3), reg_immT.Imm (n2w 1)),
    instruction.LoadMEMByte (n2w 7, reg_immT.Reg (n2w 3)),
    instruction.Shift (shiftT.shiftLL, n2w 7, reg_immT.Reg (n2w 7), reg_immT.Imm (n2w 8)),
    instruction.Normal (funcT.fDec, n2w 3, reg_immT.Reg (n2w 3), reg_immT.Imm (n2w 1)),
    instruction.Normal (funcT.fAdd, n2w 6, reg_immT.Reg (n2w 6), reg_immT.Reg (n2w 7))]

/- HOL4: ag32_ffi_get_arg_find_code =
  [JumpIfZero (fSnd,Imm (4w * 6w),Imm 0w,Reg 6w); LoadMEMByte (8w,Reg 5w); Normal (fInc,5w,Reg 5w,Imm 1w);
   JumpIfNotZero (fSnd,Imm (4w * -2w),Imm 0w,Reg 8w); Normal (fDec,6w,Reg 6w,Imm 1w);
   JumpIfZero (fSnd,Imm (4w * -5w),Imm 0w,Imm 0w)] -/
def ag32_ffi_get_arg_find_code : List instruction :=
  [instruction.JumpIfZero
      (funcT.fSnd, reg_immT.Imm (word_mul (n2w 4) (n2w 6)), reg_immT.Imm (n2w 0), reg_immT.Reg (n2w 6)),
    instruction.LoadMEMByte (n2w 8, reg_immT.Reg (n2w 5)),
    instruction.Normal (funcT.fInc, n2w 5, reg_immT.Reg (n2w 5), reg_immT.Imm (n2w 1)),
    instruction.JumpIfNotZero
      (funcT.fSnd, reg_immT.Imm (word_mul (n2w 4) (word_2comp (n2w 2))), reg_immT.Imm (n2w 0), reg_immT.Reg (n2w 8)),
    instruction.Normal (funcT.fDec, n2w 6, reg_immT.Reg (n2w 6), reg_immT.Imm (n2w 1)),
    instruction.JumpIfZero
      (funcT.fSnd, reg_immT.Imm (word_mul (n2w 4) (word_2comp (n2w 5))), reg_immT.Imm (n2w 0), reg_immT.Imm (n2w 0))]

/- HOL4: ag32_ffi_get_arg_store_code =
  [LoadMEMByte (8w,Reg 5w); JumpIfZero (fSnd,Imm (4w * 5w),Imm 0w,Reg 8w); StoreMEMByte (Reg 8w,Reg 3w);
   Normal (fInc,3w,Reg 3w,Imm 1w); Normal (fInc,5w,Reg 5w,Imm 1w); JumpIfZero (fSnd,Imm (4w * -5w),Imm 0w,Imm 0w)] -/
def ag32_ffi_get_arg_store_code : List instruction :=
  [instruction.LoadMEMByte (n2w 8, reg_immT.Reg (n2w 5)),
    instruction.JumpIfZero
      (funcT.fSnd, reg_immT.Imm (word_mul (n2w 4) (n2w 5)), reg_immT.Imm (n2w 0), reg_immT.Reg (n2w 8)),
    instruction.StoreMEMByte (reg_immT.Reg (n2w 8), reg_immT.Reg (n2w 3)),
    instruction.Normal (funcT.fInc, n2w 3, reg_immT.Reg (n2w 3), reg_immT.Imm (n2w 1)),
    instruction.Normal (funcT.fInc, n2w 5, reg_immT.Reg (n2w 5), reg_immT.Imm (n2w 1)),
    instruction.JumpIfZero
      (funcT.fSnd, reg_immT.Imm (word_mul (n2w 4) (word_2comp (n2w 5))), reg_immT.Imm (n2w 0), reg_immT.Imm (n2w 0))]

/- HOL4: ag32_ffi_get_arg_code =
  ag32_ffi_get_arg_setup_code ++ ag32_ffi_get_arg_find_code ++ ag32_ffi_get_arg_store_code ++ ag32_ffi_return_code -/
def ag32_ffi_get_arg_code : List instruction :=
  APPEND (APPEND (APPEND ag32_ffi_get_arg_setup_code ag32_ffi_get_arg_find_code) ag32_ffi_get_arg_store_code)
    ag32_ffi_return_code

/- HOL4: ∀s. ag32_ffi_get_arg_setup s =
      (let
         s = dfn'LoadConstant (5w,F,n2w (ffi_code_start_offset − 1)) s;
         s = dfn'StoreMEMByte (Imm (n2w (THE (ALOOKUP FFI_codes «get_arg»))),Reg 5w) s;
         s = dfn'LoadConstant (5w,F,n2w (startup_code_size + 4)) s;
         s = dfn'LoadMEMByte (6w,Reg 3w) s;
         s = dfn'Normal (fInc,3w,Reg 3w,Imm 1w) s;
         s = dfn'LoadMEMByte (7w,Reg 3w) s;
         s = dfn'Shift (shiftLL,7w,Reg 7w,Imm 8w) s;
         s = dfn'Normal (fDec,3w,Reg 3w,Imm 1w) s;
         s = dfn'Normal (fAdd,6w,Reg 6w,Reg 7w) s
       in
         s) -/
def ag32_ffi_get_arg_setup (s : ag32_state) : ag32_state :=
  let s := dfn'LoadConstant (n2w 5, False, n2w (ffi_code_start_offset - 1)) s;
  let s :=
    dfn'StoreMEMByte (reg_immT.Imm (n2w (THE (ALOOKUP FFI_codes (implode (lit "get_arg"))))), reg_immT.Reg (n2w 5)) s;
  let s := dfn'LoadConstant (n2w 5, False, n2w (startup_code_size + 4)) s;
  let s := dfn'LoadMEMByte (n2w 6, reg_immT.Reg (n2w 3)) s;
  let s := dfn'Normal (funcT.fInc, n2w 3, reg_immT.Reg (n2w 3), reg_immT.Imm (n2w 1)) s;
  let s := dfn'LoadMEMByte (n2w 7, reg_immT.Reg (n2w 3)) s;
  let s := dfn'Shift (shiftT.shiftLL, n2w 7, reg_immT.Reg (n2w 7), reg_immT.Imm (n2w 8)) s;
  let s := dfn'Normal (funcT.fDec, n2w 3, reg_immT.Reg (n2w 3), reg_immT.Imm (n2w 1)) s;
  let s := dfn'Normal (funcT.fAdd, n2w 6, reg_immT.Reg (n2w 6), reg_immT.Reg (n2w 7)) s;
  s

/- HOL4: ∀s. ag32_ffi_get_arg_find1 s =
      if ∀n. s.MEM (s.R 5w + n2w n) ≠ 0w then s
      else
        (let
           s' = dfn'LoadMEMByte (8w,Reg 5w) s;
           s0 = dfn'Normal (fInc,5w,Reg 5w,Imm 1w) s';
           s'' = dfn'JumpIfNotZero (fSnd,Imm (4w * -2w),Imm 0w,Reg 8w) s0
         in
           if s0.R 8w = 0w then s'' else ag32_ffi_get_arg_find1 s'') -/
def ag32_ffi_get_arg_find1 : ag32_state → ag32_state
  | s =>
    if ∀ (n : Nat), ¬ag32_state.MEM s (word_add (ag32_state.R s (n2w 5)) (n2w n)) = n2w 0 then s
    else
      let s' := dfn'LoadMEMByte (n2w 8, reg_immT.Reg (n2w 5)) s;
      let s0 := dfn'Normal (funcT.fInc, n2w 5, reg_immT.Reg (n2w 5), reg_immT.Imm (n2w 1)) s';
      let s'' :=
        dfn'JumpIfNotZero
          (funcT.fSnd, reg_immT.Imm (word_mul (n2w 4) (word_2comp (n2w 2))), reg_immT.Imm (n2w 0), reg_immT.Reg (n2w 8))
          s0;
      if ag32_state.R s0 (n2w 8) = n2w 0 then s'' else ag32_ffi_get_arg_find1 s''
  termination_by s => Aux.first (fun n => ag32_state.MEM s (word_add (ag32_state.R s (n2w 5)) (n2w n)) = n2w 0)
  decreasing_by
    rename_i hz h
    have hz' := Classical.not_forall.mp hz
    simp only [Classical.not_not] at hz'
    have hb : ¬ag32_state.MEM s (ag32_state.R s (n2w 5)) = n2w 0 := by
      refine Aux.w2w_byte_ne _ fun e => h ?_
      simp +zetaDelta [dfn'JumpIfZero, dfn'JumpIfNotZero, dfn'Normal, dfn'LoadMEMByte, dfn'StoreMEMByte, ag32.norm, ag32.ALU, ag32.ri2word, ag32.incPC, UPDATE, Aux.reg_eq, apply_ite ag32_state.R, apply_ite ag32_state.MEM]
      exact e
    refine Nat.lt_of_le_of_lt (Nat.le_of_eq (congrArg Aux.first ?_)) (Aux.first_step _ (ag32_state.MEM s) _ hz' hb (fun _ _ => rfl))
    simp +zetaDelta [dfn'JumpIfZero, dfn'JumpIfNotZero, dfn'Normal, dfn'LoadMEMByte, dfn'StoreMEMByte, ag32.norm, ag32.ALU, ag32.ri2word, ag32.incPC, UPDATE, Aux.reg_eq, apply_ite ag32_state.R, apply_ite ag32_state.MEM]

/- HOL4: ∀s0.
    ag32_ffi_get_arg_find s0 =
    (let
       s = dfn'JumpIfZero (fSnd,Imm (4w * 6w),Imm 0w,Reg 6w) s0
     in
       if s0.R 6w = 0w then s
       else
         (let
            s' = ag32_ffi_get_arg_find1 s;
            s'' = dfn'Normal (fDec,6w,Reg 6w,Imm 1w) s';
            s'³' = dfn'JumpIfZero (fSnd,Imm (4w * -5w),Imm 0w,Imm 0w) s''
          in
            ag32_ffi_get_arg_find s'³')) -/
theorem Aux.find1_R6 (s : ag32_state) : ag32_state.R (ag32_ffi_get_arg_find1 s) (n2w 6) = ag32_state.R s (n2w 6) := by
  induction s using ag32_ffi_get_arg_find1.induct <;> rw [ag32_ffi_get_arg_find1.eq_def] <;>
    simp_all +zetaDelta [dfn'JumpIfZero, dfn'JumpIfNotZero, dfn'Normal, dfn'LoadMEMByte, dfn'StoreMEMByte, ag32.norm, ag32.ALU, ag32.ri2word, ag32.incPC, UPDATE, Aux.reg_eq, apply_ite ag32_state.R, apply_ite ag32_state.MEM]
  all_goals (split <;> simp_all [UPDATE, Aux.reg_eq])
def ag32_ffi_get_arg_find : ag32_state → ag32_state
  | s0 =>
    let s :=
      dfn'JumpIfZero (funcT.fSnd, reg_immT.Imm (word_mul (n2w 4) (n2w 6)), reg_immT.Imm (n2w 0), reg_immT.Reg (n2w 6)) s0;
    if ag32_state.R s0 (n2w 6) = n2w 0 then s
    else
      let s' := ag32_ffi_get_arg_find1 s;
      let s'' := dfn'Normal (funcT.fDec, n2w 6, reg_immT.Reg (n2w 6), reg_immT.Imm (n2w 1)) s';
      let s''' :=
        dfn'JumpIfZero
          (funcT.fSnd, reg_immT.Imm (word_mul (n2w 4) (word_2comp (n2w 5))), reg_immT.Imm (n2w 0), reg_immT.Imm (n2w 0))
          s'';
      ag32_ffi_get_arg_find s'''
  termination_by s0 => w2n (ag32_state.R s0 (n2w 6))
  decreasing_by
    rename_i h
    refine Nat.lt_of_le_of_lt (Nat.le_of_eq (congrArg w2n ?_)) (w2n_pred_lt _ h)
    simp +zetaDelta [dfn'JumpIfZero, dfn'JumpIfNotZero, dfn'Normal, dfn'LoadMEMByte, dfn'StoreMEMByte, ag32.norm, ag32.ALU, ag32.ri2word, ag32.incPC, UPDATE, Aux.reg_eq, apply_ite ag32_state.R, apply_ite ag32_state.MEM, Aux.find1_R6]

/- HOL4: ∀s. ag32_ffi_get_arg_store s =
      if ¬∃n. s.MEM (s.R 5w + n2w n) = 0w ∧ ∀i. i ≤ n ⇒ s.R 3w ≠ s.R 5w + n2w i then s
      else
        (let
           s0 = dfn'LoadMEMByte (8w,Reg 5w) s;
           s' = dfn'JumpIfZero (fSnd,Imm (4w * 5w),Imm 0w,Reg 8w) s0
         in
           if s0.R 8w = 0w then s'
           else
             (let
                s'' = dfn'StoreMEMByte (Reg 8w,Reg 3w) s';
                s'³' = dfn'Normal (fInc,3w,Reg 3w,Imm 1w) s'';
                s'⁴' = dfn'Normal (fInc,5w,Reg 5w,Imm 1w) s'³';
                s'⁵' = dfn'JumpIfZero (fSnd,Imm (4w * -5w),Imm 0w,Imm 0w) s'⁴'
              in
                ag32_ffi_get_arg_store s'⁵')) -/
def ag32_ffi_get_arg_store : ag32_state → ag32_state
  | s =>
    if
        ¬∃ n,
            ag32_state.MEM s (word_add (ag32_state.R s (n2w 5)) (n2w n)) = n2w 0 ∧
              ∀ (i : Nat), i ≤ n → ¬ag32_state.R s (n2w 3) = word_add (ag32_state.R s (n2w 5)) (n2w i) then
      s
    else
      let s0 := dfn'LoadMEMByte (n2w 8, reg_immT.Reg (n2w 5)) s;
      let s' :=
        dfn'JumpIfZero (funcT.fSnd, reg_immT.Imm (word_mul (n2w 4) (n2w 5)), reg_immT.Imm (n2w 0), reg_immT.Reg (n2w 8))
          s0;
      if ag32_state.R s0 (n2w 8) = n2w 0 then s'
      else
        let s'' := dfn'StoreMEMByte (reg_immT.Reg (n2w 8), reg_immT.Reg (n2w 3)) s';
        let s''' := dfn'Normal (funcT.fInc, n2w 3, reg_immT.Reg (n2w 3), reg_immT.Imm (n2w 1)) s'';
        let s'''' := dfn'Normal (funcT.fInc, n2w 5, reg_immT.Reg (n2w 5), reg_immT.Imm (n2w 1)) s''';
        let s''''' :=
          dfn'JumpIfZero
            (funcT.fSnd, reg_immT.Imm (word_mul (n2w 4) (word_2comp (n2w 5))), reg_immT.Imm (n2w 0), reg_immT.Imm (n2w 0))
            s'''';
        ag32_ffi_get_arg_store s'''''
  termination_by s => Aux.first (fun n => ag32_state.MEM s (word_add (ag32_state.R s (n2w 5)) (n2w n)) = n2w 0)
  decreasing_by
    rename_i hz h
    obtain ⟨k, hk, hne⟩ := Classical.not_not.mp hz
    have hb : ¬ag32_state.MEM s (ag32_state.R s (n2w 5)) = n2w 0 := by
      refine Aux.w2w_byte_ne _ fun e => h ?_
      simp +zetaDelta [dfn'JumpIfZero, dfn'JumpIfNotZero, dfn'Normal, dfn'LoadMEMByte, dfn'StoreMEMByte, ag32.norm, ag32.ALU, ag32.ri2word, ag32.incPC, UPDATE, Aux.reg_eq, apply_ite ag32_state.R, apply_ite ag32_state.MEM]
      exact e
    have le : Aux.first (fun n => ag32_state.MEM s (word_add (ag32_state.R s (n2w 5)) (n2w n)) = n2w 0) ≤ k :=
      Nat.le_of_not_lt fun c => (Aux.first_spec (fun n => ag32_state.MEM s (word_add (ag32_state.R s (n2w 5)) (n2w n)) = n2w 0) ⟨k, hk⟩).2 k c hk
    refine Nat.lt_of_le_of_lt (Nat.le_of_eq (congrArg Aux.first ?_))
      (Aux.first_step _ (UPDATE (ag32_state.R s (n2w 3))
        (word_extract 7 0 (w2w (ag32_state.MEM s (ag32_state.R s (n2w 5))) : word (Fin 32))) (ag32_state.MEM s)) _ ⟨k, hk⟩ hb
        (fun i hi => if_neg (hne i (Nat.le_trans hi le))))
    simp +zetaDelta [dfn'JumpIfZero, dfn'JumpIfNotZero, dfn'Normal, dfn'LoadMEMByte, dfn'StoreMEMByte, ag32.norm, ag32.ALU, ag32.ri2word, ag32.incPC, UPDATE, Aux.reg_eq, apply_ite ag32_state.R, apply_ite ag32_state.MEM]
    all_goals (funext n; congr)

/- HOL4: ∀s. ag32_ffi_get_arg s =
      (let s = ag32_ffi_get_arg_setup s; s = ag32_ffi_get_arg_find s; s = ag32_ffi_get_arg_store s in ag32_ffi_return s) -/
def ag32_ffi_get_arg (s : ag32_state) : ag32_state :=
  let s := ag32_ffi_get_arg_setup s;
  let s := ag32_ffi_get_arg_find s;
  let s := ag32_ffi_get_arg_store s;
  ag32_ffi_return s

/- HOL4: ag32_ffi_read_entrypoint = ag32_ffi_get_arg_entrypoint + 4 * LENGTH ag32_ffi_get_arg_code -/
def ag32_ffi_read_entrypoint : Nat := ag32_ffi_get_arg_entrypoint + 4 * LENGTH ag32_ffi_get_arg_code

/- HOL4: ag32_ffi_read_set_id_code =
  [LoadConstant (5w,F,n2w (ffi_code_start_offset − 1));
   StoreMEMByte (Imm (n2w (THE (ALOOKUP FFI_codes «read»))),Reg 5w)] -/
def ag32_ffi_read_set_id_code : List instruction :=
  [instruction.LoadConstant (n2w 5, False, n2w (ffi_code_start_offset - 1)),
    instruction.StoreMEMByte
      (reg_immT.Imm (n2w (THE (ALOOKUP FFI_codes (implode (lit "read"))))), reg_immT.Reg (n2w 5))]

/- HOL4: ag32_ffi_read_check_conf_code =
  [Normal (fEqual,6w,Reg 2w,Imm 8w); Normal (fSub,4w,Reg 4w,Imm 4w); LoadMEMByte (2w,Reg 1w);
   Normal (fEqual,7w,Reg 2w,Imm 0w); Normal (fAnd,6w,Reg 6w,Reg 7w); Normal (fInc,1w,Reg 1w,Imm 1w);
   LoadMEMByte (2w,Reg 1w); Normal (fEqual,7w,Reg 2w,Imm 0w); Normal (fAnd,6w,Reg 6w,Reg 7w);
   Normal (fInc,1w,Reg 1w,Imm 1w); LoadMEMByte (2w,Reg 1w); Normal (fEqual,7w,Reg 2w,Imm 0w);
   Normal (fAnd,6w,Reg 6w,Reg 7w); Normal (fInc,1w,Reg 1w,Imm 1w); LoadMEMByte (2w,Reg 1w);
   Normal (fEqual,7w,Reg 2w,Imm 0w); Normal (fAnd,6w,Reg 6w,Reg 7w); Normal (fInc,1w,Reg 1w,Imm 1w);
   LoadMEMByte (2w,Reg 1w); Normal (fEqual,7w,Reg 2w,Imm 0w); Normal (fAnd,6w,Reg 6w,Reg 7w);
   Normal (fInc,1w,Reg 1w,Imm 1w); LoadMEMByte (2w,Reg 1w); Normal (fEqual,7w,Reg 2w,Imm 0w);
   Normal (fAnd,6w,Reg 6w,Reg 7w); Normal (fInc,1w,Reg 1w,Imm 1w); LoadMEMByte (2w,Reg 1w);
   Normal (fEqual,7w,Reg 2w,Imm 0w); Normal (fAnd,6w,Reg 6w,Reg 7w); Normal (fInc,1w,Reg 1w,Imm 1w);
   LoadMEMByte (2w,Reg 1w); Normal (fEqual,7w,Reg 2w,Imm 0w); Normal (fAnd,6w,Reg 6w,Reg 7w)] -/
def ag32_ffi_read_check_conf_code : List instruction :=
  [instruction.Normal (funcT.fEqual, n2w 6, reg_immT.Reg (n2w 2), reg_immT.Imm (n2w 8)),
    instruction.Normal (funcT.fSub, n2w 4, reg_immT.Reg (n2w 4), reg_immT.Imm (n2w 4)),
    instruction.LoadMEMByte (n2w 2, reg_immT.Reg (n2w 1)),
    instruction.Normal (funcT.fEqual, n2w 7, reg_immT.Reg (n2w 2), reg_immT.Imm (n2w 0)),
    instruction.Normal (funcT.fAnd, n2w 6, reg_immT.Reg (n2w 6), reg_immT.Reg (n2w 7)),
    instruction.Normal (funcT.fInc, n2w 1, reg_immT.Reg (n2w 1), reg_immT.Imm (n2w 1)),
    instruction.LoadMEMByte (n2w 2, reg_immT.Reg (n2w 1)),
    instruction.Normal (funcT.fEqual, n2w 7, reg_immT.Reg (n2w 2), reg_immT.Imm (n2w 0)),
    instruction.Normal (funcT.fAnd, n2w 6, reg_immT.Reg (n2w 6), reg_immT.Reg (n2w 7)),
    instruction.Normal (funcT.fInc, n2w 1, reg_immT.Reg (n2w 1), reg_immT.Imm (n2w 1)),
    instruction.LoadMEMByte (n2w 2, reg_immT.Reg (n2w 1)),
    instruction.Normal (funcT.fEqual, n2w 7, reg_immT.Reg (n2w 2), reg_immT.Imm (n2w 0)),
    instruction.Normal (funcT.fAnd, n2w 6, reg_immT.Reg (n2w 6), reg_immT.Reg (n2w 7)),
    instruction.Normal (funcT.fInc, n2w 1, reg_immT.Reg (n2w 1), reg_immT.Imm (n2w 1)),
    instruction.LoadMEMByte (n2w 2, reg_immT.Reg (n2w 1)),
    instruction.Normal (funcT.fEqual, n2w 7, reg_immT.Reg (n2w 2), reg_immT.Imm (n2w 0)),
    instruction.Normal (funcT.fAnd, n2w 6, reg_immT.Reg (n2w 6), reg_immT.Reg (n2w 7)),
    instruction.Normal (funcT.fInc, n2w 1, reg_immT.Reg (n2w 1), reg_immT.Imm (n2w 1)),
    instruction.LoadMEMByte (n2w 2, reg_immT.Reg (n2w 1)),
    instruction.Normal (funcT.fEqual, n2w 7, reg_immT.Reg (n2w 2), reg_immT.Imm (n2w 0)),
    instruction.Normal (funcT.fAnd, n2w 6, reg_immT.Reg (n2w 6), reg_immT.Reg (n2w 7)),
    instruction.Normal (funcT.fInc, n2w 1, reg_immT.Reg (n2w 1), reg_immT.Imm (n2w 1)),
    instruction.LoadMEMByte (n2w 2, reg_immT.Reg (n2w 1)),
    instruction.Normal (funcT.fEqual, n2w 7, reg_immT.Reg (n2w 2), reg_immT.Imm (n2w 0)),
    instruction.Normal (funcT.fAnd, n2w 6, reg_immT.Reg (n2w 6), reg_immT.Reg (n2w 7)),
    instruction.Normal (funcT.fInc, n2w 1, reg_immT.Reg (n2w 1), reg_immT.Imm (n2w 1)),
    instruction.LoadMEMByte (n2w 2, reg_immT.Reg (n2w 1)),
    instruction.Normal (funcT.fEqual, n2w 7, reg_immT.Reg (n2w 2), reg_immT.Imm (n2w 0)),
    instruction.Normal (funcT.fAnd, n2w 6, reg_immT.Reg (n2w 6), reg_immT.Reg (n2w 7)),
    instruction.Normal (funcT.fInc, n2w 1, reg_immT.Reg (n2w 1), reg_immT.Imm (n2w 1)),
    instruction.LoadMEMByte (n2w 2, reg_immT.Reg (n2w 1)),
    instruction.Normal (funcT.fEqual, n2w 7, reg_immT.Reg (n2w 2), reg_immT.Imm (n2w 0)),
    instruction.Normal (funcT.fAnd, n2w 6, reg_immT.Reg (n2w 6), reg_immT.Reg (n2w 7))]

/- HOL4: ag32_ffi_read_load_lengths_code =
  [LoadMEMByte (1w,Reg 3w); Shift (shiftLL,1w,Reg 1w,Imm 8w); Normal (fInc,3w,Reg 3w,Imm 1w); LoadMEMByte (8w,Reg 3w);
   Normal (fXor,1w,Reg 1w,Reg 8w); Normal (fDec,3w,Reg 3w,Imm 1w); LoadConstant (8w,F,n2w stdin_offset);
   LoadMEM (5w,Reg 8w); Normal (fAdd,8w,Reg 8w,Imm 4w); LoadMEM (7w,Reg 8w); Normal (fSub,7w,Reg 7w,Reg 5w)] -/
def ag32_ffi_read_load_lengths_code : List instruction :=
  [instruction.LoadMEMByte (n2w 1, reg_immT.Reg (n2w 3)),
    instruction.Shift (shiftT.shiftLL, n2w 1, reg_immT.Reg (n2w 1), reg_immT.Imm (n2w 8)),
    instruction.Normal (funcT.fInc, n2w 3, reg_immT.Reg (n2w 3), reg_immT.Imm (n2w 1)),
    instruction.LoadMEMByte (n2w 8, reg_immT.Reg (n2w 3)),
    instruction.Normal (funcT.fXor, n2w 1, reg_immT.Reg (n2w 1), reg_immT.Reg (n2w 8)),
    instruction.Normal (funcT.fDec, n2w 3, reg_immT.Reg (n2w 3), reg_immT.Imm (n2w 1)),
    instruction.LoadConstant (n2w 8, False, n2w stdin_offset), instruction.LoadMEM (n2w 5, reg_immT.Reg (n2w 8)),
    instruction.Normal (funcT.fAdd, n2w 8, reg_immT.Reg (n2w 8), reg_immT.Imm (n2w 4)),
    instruction.LoadMEM (n2w 7, reg_immT.Reg (n2w 8)),
    instruction.Normal (funcT.fSub, n2w 7, reg_immT.Reg (n2w 7), reg_immT.Reg (n2w 5))]

/- HOL4: ag32_ffi_read_check_length_code =
  [Normal (fLower,8w,Reg 4w,Reg 1w); Normal (fSub,8w,Imm 1w,Reg 8w); Normal (fAnd,6w,Reg 6w,Reg 8w);
   LoadConstant (4w,F,4w * 26w); JumpIfZero (fAnd,Reg 4w,Reg 6w,Reg 8w)] -/
def ag32_ffi_read_check_length_code : List instruction :=
  [instruction.Normal (funcT.fLower, n2w 8, reg_immT.Reg (n2w 4), reg_immT.Reg (n2w 1)),
    instruction.Normal (funcT.fSub, n2w 8, reg_immT.Imm (n2w 1), reg_immT.Reg (n2w 8)),
    instruction.Normal (funcT.fAnd, n2w 6, reg_immT.Reg (n2w 6), reg_immT.Reg (n2w 8)),
    instruction.LoadConstant (n2w 4, False, word_mul (n2w 4) (n2w 26)),
    instruction.JumpIfZero (funcT.fAnd, reg_immT.Reg (n2w 4), reg_immT.Reg (n2w 6), reg_immT.Reg (n2w 8))]

/- HOL4: ag32_ffi_read_num_written_code =
  [StoreMEMByte (Imm 0w,Reg 3w); Normal (fInc,3w,Reg 3w,Imm 1w); LoadConstant (8w,F,n2w (output_buffer_size + 1));
   JumpIfZero (fLess,Imm 8w,Reg 8w,Reg 1w); Normal (fSnd,1w,Reg 1w,Reg 8w); JumpIfZero (fLess,Imm 8w,Reg 7w,Reg 1w);
   Normal (fSnd,1w,Reg 1w,Reg 7w); Shift (shiftLR,8w,Reg 1w,Imm 8w); StoreMEMByte (Reg 8w,Reg 3w);
   Normal (fInc,4w,Reg 3w,Imm 1w); StoreMEMByte (Reg 1w,Reg 4w); Normal (fAdd,8w,Reg 5w,Reg 1w);
   LoadConstant (2w,F,n2w stdin_offset); StoreMEM (Reg 8w,Reg 2w); Normal (fAdd,2w,Reg 2w,Imm 8w);
   Normal (fAdd,3w,Reg 2w,Reg 5w); Normal (fAdd,5w,Reg 4w,Imm 2w); LoadConstant (2w,F,4w * 8w)] -/
def ag32_ffi_read_num_written_code : List instruction :=
  [instruction.StoreMEMByte (reg_immT.Imm (n2w 0), reg_immT.Reg (n2w 3)),
    instruction.Normal (funcT.fInc, n2w 3, reg_immT.Reg (n2w 3), reg_immT.Imm (n2w 1)),
    instruction.LoadConstant (n2w 8, False, n2w (output_buffer_size + 1)),
    instruction.JumpIfZero (funcT.fLess, reg_immT.Imm (n2w 8), reg_immT.Reg (n2w 8), reg_immT.Reg (n2w 1)),
    instruction.Normal (funcT.fSnd, n2w 1, reg_immT.Reg (n2w 1), reg_immT.Reg (n2w 8)),
    instruction.JumpIfZero (funcT.fLess, reg_immT.Imm (n2w 8), reg_immT.Reg (n2w 7), reg_immT.Reg (n2w 1)),
    instruction.Normal (funcT.fSnd, n2w 1, reg_immT.Reg (n2w 1), reg_immT.Reg (n2w 7)),
    instruction.Shift (shiftT.shiftLR, n2w 8, reg_immT.Reg (n2w 1), reg_immT.Imm (n2w 8)),
    instruction.StoreMEMByte (reg_immT.Reg (n2w 8), reg_immT.Reg (n2w 3)),
    instruction.Normal (funcT.fInc, n2w 4, reg_immT.Reg (n2w 3), reg_immT.Imm (n2w 1)),
    instruction.StoreMEMByte (reg_immT.Reg (n2w 1), reg_immT.Reg (n2w 4)),
    instruction.Normal (funcT.fAdd, n2w 8, reg_immT.Reg (n2w 5), reg_immT.Reg (n2w 1)),
    instruction.LoadConstant (n2w 2, False, n2w stdin_offset),
    instruction.StoreMEM (reg_immT.Reg (n2w 8), reg_immT.Reg (n2w 2)),
    instruction.Normal (funcT.fAdd, n2w 2, reg_immT.Reg (n2w 2), reg_immT.Imm (n2w 8)),
    instruction.Normal (funcT.fAdd, n2w 3, reg_immT.Reg (n2w 2), reg_immT.Reg (n2w 5)),
    instruction.Normal (funcT.fAdd, n2w 5, reg_immT.Reg (n2w 4), reg_immT.Imm (n2w 2)),
    instruction.LoadConstant (n2w 2, False, word_mul (n2w 4) (n2w 8))]

/- HOL4: ag32_ffi_read_code =
  ag32_ffi_read_set_id_code ++ ag32_ffi_read_check_conf_code ++ ag32_ffi_read_load_lengths_code ++
  ag32_ffi_read_check_length_code ++ ag32_ffi_read_num_written_code ++ ag32_ffi_copy_code ++
  [StoreMEMByte (Imm 1w,Reg 3w)] ++ ag32_ffi_return_code -/
def ag32_ffi_read_code : List instruction :=
  APPEND
    (APPEND
      (APPEND
        (APPEND
          (APPEND
            (APPEND (APPEND ag32_ffi_read_set_id_code ag32_ffi_read_check_conf_code) ag32_ffi_read_load_lengths_code)
            ag32_ffi_read_check_length_code)
          ag32_ffi_read_num_written_code)
        ag32_ffi_copy_code)
      [instruction.StoreMEMByte (reg_immT.Imm (n2w 1), reg_immT.Reg (n2w 3))])
    ag32_ffi_return_code

/- HOL4: ∀s. ag32_ffi_read_set_id s =
      (let
         s = dfn'LoadConstant (5w,F,n2w (ffi_code_start_offset − 1)) s;
         s = dfn'StoreMEMByte (Imm (n2w (THE (ALOOKUP FFI_codes «read»))),Reg 5w) s
       in
         s) -/
def ag32_ffi_read_set_id (s : ag32_state) : ag32_state :=
  let s := dfn'LoadConstant (n2w 5, False, n2w (ffi_code_start_offset - 1)) s;
  let s :=
    dfn'StoreMEMByte (reg_immT.Imm (n2w (THE (ALOOKUP FFI_codes (implode (lit "read"))))), reg_immT.Reg (n2w 5)) s;
  s

/- HOL4: ∀s. ag32_ffi_read_check_conf s =
      (let
         s = dfn'Normal (fEqual,6w,Reg 2w,Imm 8w) s;
         s = dfn'Normal (fSub,4w,Reg 4w,Imm 4w) s;
         s = dfn'LoadMEMByte (2w,Reg 1w) s;
         s = dfn'Normal (fEqual,7w,Reg 2w,Imm 0w) s;
         s = dfn'Normal (fAnd,6w,Reg 6w,Reg 7w) s;
         s = dfn'Normal (fInc,1w,Reg 1w,Imm 1w) s;
         s = dfn'LoadMEMByte (2w,Reg 1w) s;
         s = dfn'Normal (fEqual,7w,Reg 2w,Imm 0w) s;
         s = dfn'Normal (fAnd,6w,Reg 6w,Reg 7w) s;
         s = dfn'Normal (fInc,1w,Reg 1w,Imm 1w) s;
         s = dfn'LoadMEMByte (2w,Reg 1w) s;
         s = dfn'Normal (fEqual,7w,Reg 2w,Imm 0w) s;
         s = dfn'Normal (fAnd,6w,Reg 6w,Reg 7w) s;
         s = dfn'Normal (fInc,1w,Reg 1w,Imm 1w) s;
         s = dfn'LoadMEMByte (2w,Reg 1w) s;
         s = dfn'Normal (fEqual,7w,Reg 2w,Imm 0w) s;
         s = dfn'Normal (fAnd,6w,Reg 6w,Reg 7w) s;
         s = dfn'Normal (fInc,1w,Reg 1w,Imm 1w) s;
         s = dfn'LoadMEMByte (2w,Reg 1w) s;
         s = dfn'Normal (fEqual,7w,Reg 2w,Imm 0w) s;
         s = dfn'Normal (fAnd,6w,Reg 6w,Reg 7w) s;
         s = dfn'Normal (fInc,1w,Reg 1w,Imm 1w) s;
         s = dfn'LoadMEMByte (2w,Reg 1w) s;
         s = dfn'Normal (fEqual,7w,Reg 2w,Imm 0w) s;
         s = dfn'Normal (fAnd,6w,Reg 6w,Reg 7w) s;
         s = dfn'Normal (fInc,1w,Reg 1w,Imm 1w) s;
         s = dfn'LoadMEMByte (2w,Reg 1w) s;
         s = dfn'Normal (fEqual,7w,Reg 2w,Imm 0w) s;
         s = dfn'Normal (fAnd,6w,Reg 6w,Reg 7w) s;
         s = dfn'Normal (fInc,1w,Reg 1w,Imm 1w) s;
         s = dfn'LoadMEMByte (2w,Reg 1w) s;
         s = dfn'Normal (fEqual,7w,Reg 2w,Imm 0w) s;
         s = dfn'Normal (fAnd,6w,Reg 6w,Reg 7w) s
       in
         s) -/
def ag32_ffi_read_check_conf (s : ag32_state) : ag32_state :=
  let s := dfn'Normal (funcT.fEqual, n2w 6, reg_immT.Reg (n2w 2), reg_immT.Imm (n2w 8)) s;
  let s := dfn'Normal (funcT.fSub, n2w 4, reg_immT.Reg (n2w 4), reg_immT.Imm (n2w 4)) s;
  let s := dfn'LoadMEMByte (n2w 2, reg_immT.Reg (n2w 1)) s;
  let s := dfn'Normal (funcT.fEqual, n2w 7, reg_immT.Reg (n2w 2), reg_immT.Imm (n2w 0)) s;
  let s := dfn'Normal (funcT.fAnd, n2w 6, reg_immT.Reg (n2w 6), reg_immT.Reg (n2w 7)) s;
  let s := dfn'Normal (funcT.fInc, n2w 1, reg_immT.Reg (n2w 1), reg_immT.Imm (n2w 1)) s;
  let s := dfn'LoadMEMByte (n2w 2, reg_immT.Reg (n2w 1)) s;
  let s := dfn'Normal (funcT.fEqual, n2w 7, reg_immT.Reg (n2w 2), reg_immT.Imm (n2w 0)) s;
  let s := dfn'Normal (funcT.fAnd, n2w 6, reg_immT.Reg (n2w 6), reg_immT.Reg (n2w 7)) s;
  let s := dfn'Normal (funcT.fInc, n2w 1, reg_immT.Reg (n2w 1), reg_immT.Imm (n2w 1)) s;
  let s := dfn'LoadMEMByte (n2w 2, reg_immT.Reg (n2w 1)) s;
  let s := dfn'Normal (funcT.fEqual, n2w 7, reg_immT.Reg (n2w 2), reg_immT.Imm (n2w 0)) s;
  let s := dfn'Normal (funcT.fAnd, n2w 6, reg_immT.Reg (n2w 6), reg_immT.Reg (n2w 7)) s;
  let s := dfn'Normal (funcT.fInc, n2w 1, reg_immT.Reg (n2w 1), reg_immT.Imm (n2w 1)) s;
  let s := dfn'LoadMEMByte (n2w 2, reg_immT.Reg (n2w 1)) s;
  let s := dfn'Normal (funcT.fEqual, n2w 7, reg_immT.Reg (n2w 2), reg_immT.Imm (n2w 0)) s;
  let s := dfn'Normal (funcT.fAnd, n2w 6, reg_immT.Reg (n2w 6), reg_immT.Reg (n2w 7)) s;
  let s := dfn'Normal (funcT.fInc, n2w 1, reg_immT.Reg (n2w 1), reg_immT.Imm (n2w 1)) s;
  let s := dfn'LoadMEMByte (n2w 2, reg_immT.Reg (n2w 1)) s;
  let s := dfn'Normal (funcT.fEqual, n2w 7, reg_immT.Reg (n2w 2), reg_immT.Imm (n2w 0)) s;
  let s := dfn'Normal (funcT.fAnd, n2w 6, reg_immT.Reg (n2w 6), reg_immT.Reg (n2w 7)) s;
  let s := dfn'Normal (funcT.fInc, n2w 1, reg_immT.Reg (n2w 1), reg_immT.Imm (n2w 1)) s;
  let s := dfn'LoadMEMByte (n2w 2, reg_immT.Reg (n2w 1)) s;
  let s := dfn'Normal (funcT.fEqual, n2w 7, reg_immT.Reg (n2w 2), reg_immT.Imm (n2w 0)) s;
  let s := dfn'Normal (funcT.fAnd, n2w 6, reg_immT.Reg (n2w 6), reg_immT.Reg (n2w 7)) s;
  let s := dfn'Normal (funcT.fInc, n2w 1, reg_immT.Reg (n2w 1), reg_immT.Imm (n2w 1)) s;
  let s := dfn'LoadMEMByte (n2w 2, reg_immT.Reg (n2w 1)) s;
  let s := dfn'Normal (funcT.fEqual, n2w 7, reg_immT.Reg (n2w 2), reg_immT.Imm (n2w 0)) s;
  let s := dfn'Normal (funcT.fAnd, n2w 6, reg_immT.Reg (n2w 6), reg_immT.Reg (n2w 7)) s;
  let s := dfn'Normal (funcT.fInc, n2w 1, reg_immT.Reg (n2w 1), reg_immT.Imm (n2w 1)) s;
  let s := dfn'LoadMEMByte (n2w 2, reg_immT.Reg (n2w 1)) s;
  let s := dfn'Normal (funcT.fEqual, n2w 7, reg_immT.Reg (n2w 2), reg_immT.Imm (n2w 0)) s;
  let s := dfn'Normal (funcT.fAnd, n2w 6, reg_immT.Reg (n2w 6), reg_immT.Reg (n2w 7)) s;
  s

/- HOL4: ∀s. ag32_ffi_read_load_lengths s =
      (let
         s = dfn'LoadMEMByte (1w,Reg 3w) s;
         s = dfn'Shift (shiftLL,1w,Reg 1w,Imm 8w) s;
         s = dfn'Normal (fInc,3w,Reg 3w,Imm 1w) s;
         s = dfn'LoadMEMByte (8w,Reg 3w) s;
         s = dfn'Normal (fXor,1w,Reg 1w,Reg 8w) s;
         s = dfn'Normal (fDec,3w,Reg 3w,Imm 1w) s;
         s = dfn'LoadConstant (8w,F,n2w stdin_offset) s;
         s = dfn'LoadMEM (5w,Reg 8w) s;
         s = dfn'Normal (fAdd,8w,Reg 8w,Imm 4w) s;
         s = dfn'LoadMEM (7w,Reg 8w) s;
         s = dfn'Normal (fSub,7w,Reg 7w,Reg 5w) s
       in
         s) -/
def ag32_ffi_read_load_lengths (s : ag32_state) : ag32_state :=
  let s := dfn'LoadMEMByte (n2w 1, reg_immT.Reg (n2w 3)) s;
  let s := dfn'Shift (shiftT.shiftLL, n2w 1, reg_immT.Reg (n2w 1), reg_immT.Imm (n2w 8)) s;
  let s := dfn'Normal (funcT.fInc, n2w 3, reg_immT.Reg (n2w 3), reg_immT.Imm (n2w 1)) s;
  let s := dfn'LoadMEMByte (n2w 8, reg_immT.Reg (n2w 3)) s;
  let s := dfn'Normal (funcT.fXor, n2w 1, reg_immT.Reg (n2w 1), reg_immT.Reg (n2w 8)) s;
  let s := dfn'Normal (funcT.fDec, n2w 3, reg_immT.Reg (n2w 3), reg_immT.Imm (n2w 1)) s;
  let s := dfn'LoadConstant (n2w 8, False, n2w stdin_offset) s;
  let s := dfn'LoadMEM (n2w 5, reg_immT.Reg (n2w 8)) s;
  let s := dfn'Normal (funcT.fAdd, n2w 8, reg_immT.Reg (n2w 8), reg_immT.Imm (n2w 4)) s;
  let s := dfn'LoadMEM (n2w 7, reg_immT.Reg (n2w 8)) s;
  let s := dfn'Normal (funcT.fSub, n2w 7, reg_immT.Reg (n2w 7), reg_immT.Reg (n2w 5)) s;
  s

/- HOL4: ∀s. ag32_ffi_read_check_length s =
      (let
         s = dfn'Normal (fLower,8w,Reg 4w,Reg 1w) s;
         s = dfn'Normal (fSub,8w,Imm 1w,Reg 8w) s;
         s = dfn'Normal (fAnd,6w,Reg 6w,Reg 8w) s;
         s = dfn'LoadConstant (4w,F,4w * 26w) s;
         s = dfn'JumpIfZero (fAnd,Reg 4w,Reg 6w,Reg 8w) s
       in
         s) -/
def ag32_ffi_read_check_length (s : ag32_state) : ag32_state :=
  let s := dfn'Normal (funcT.fLower, n2w 8, reg_immT.Reg (n2w 4), reg_immT.Reg (n2w 1)) s;
  let s := dfn'Normal (funcT.fSub, n2w 8, reg_immT.Imm (n2w 1), reg_immT.Reg (n2w 8)) s;
  let s := dfn'Normal (funcT.fAnd, n2w 6, reg_immT.Reg (n2w 6), reg_immT.Reg (n2w 8)) s;
  let s := dfn'LoadConstant (n2w 4, False, word_mul (n2w 4) (n2w 26)) s;
  let s := dfn'JumpIfZero (funcT.fAnd, reg_immT.Reg (n2w 4), reg_immT.Reg (n2w 6), reg_immT.Reg (n2w 8)) s;
  s

/- HOL4: ∀s. ag32_ffi_read_num_written s =
      (let
         s = dfn'StoreMEMByte (Imm 0w,Reg 3w) s;
         s = dfn'Normal (fInc,3w,Reg 3w,Imm 1w) s;
         s0 = dfn'LoadConstant (8w,F,n2w (output_buffer_size + 1)) s;
         s = dfn'JumpIfZero (fLess,Imm 8w,Reg 8w,Reg 1w) s0;
         s0 = if s.PC = s0.PC + 4w then dfn'Normal (fSnd,1w,Reg 1w,Reg 8w) s else s;
         s = dfn'JumpIfZero (fLess,Imm 8w,Reg 7w,Reg 1w) s0;
         s = if s.PC = s0.PC + 4w then dfn'Normal (fSnd,1w,Reg 1w,Reg 7w) s else s;
         s = dfn'Shift (shiftLR,8w,Reg 1w,Imm 8w) s;
         s = dfn'StoreMEMByte (Reg 8w,Reg 3w) s;
         s = dfn'Normal (fInc,4w,Reg 3w,Imm 1w) s;
         s = dfn'StoreMEMByte (Reg 1w,Reg 4w) s;
         s = dfn'Normal (fAdd,8w,Reg 5w,Reg 1w) s;
         s = dfn'LoadConstant (2w,F,n2w stdin_offset) s;
         s = dfn'StoreMEM (Reg 8w,Reg 2w) s;
         s = dfn'Normal (fAdd,2w,Reg 2w,Imm 8w) s;
         s = dfn'Normal (fAdd,3w,Reg 2w,Reg 5w) s;
         s = dfn'Normal (fAdd,5w,Reg 4w,Imm 2w) s;
         s = dfn'LoadConstant (2w,F,4w * 8w) s
       in
         s) -/
def ag32_ffi_read_num_written (s : ag32_state) : ag32_state :=
  let s := dfn'StoreMEMByte (reg_immT.Imm (n2w 0), reg_immT.Reg (n2w 3)) s;
  let s := dfn'Normal (funcT.fInc, n2w 3, reg_immT.Reg (n2w 3), reg_immT.Imm (n2w 1)) s;
  let s0 := dfn'LoadConstant (n2w 8, False, n2w (output_buffer_size + 1)) s;
  let s := dfn'JumpIfZero (funcT.fLess, reg_immT.Imm (n2w 8), reg_immT.Reg (n2w 8), reg_immT.Reg (n2w 1)) s0;
  let s0 :=
    if ag32_state.PC s = word_add (ag32_state.PC s0) (n2w 4) then
      dfn'Normal (funcT.fSnd, n2w 1, reg_immT.Reg (n2w 1), reg_immT.Reg (n2w 8)) s
    else s;
  let s := dfn'JumpIfZero (funcT.fLess, reg_immT.Imm (n2w 8), reg_immT.Reg (n2w 7), reg_immT.Reg (n2w 1)) s0;
  let s :=
    if ag32_state.PC s = word_add (ag32_state.PC s0) (n2w 4) then
      dfn'Normal (funcT.fSnd, n2w 1, reg_immT.Reg (n2w 1), reg_immT.Reg (n2w 7)) s
    else s;
  let s := dfn'Shift (shiftT.shiftLR, n2w 8, reg_immT.Reg (n2w 1), reg_immT.Imm (n2w 8)) s;
  let s := dfn'StoreMEMByte (reg_immT.Reg (n2w 8), reg_immT.Reg (n2w 3)) s;
  let s := dfn'Normal (funcT.fInc, n2w 4, reg_immT.Reg (n2w 3), reg_immT.Imm (n2w 1)) s;
  let s := dfn'StoreMEMByte (reg_immT.Reg (n2w 1), reg_immT.Reg (n2w 4)) s;
  let s := dfn'Normal (funcT.fAdd, n2w 8, reg_immT.Reg (n2w 5), reg_immT.Reg (n2w 1)) s;
  let s := dfn'LoadConstant (n2w 2, False, n2w stdin_offset) s;
  let s := dfn'StoreMEM (reg_immT.Reg (n2w 8), reg_immT.Reg (n2w 2)) s;
  let s := dfn'Normal (funcT.fAdd, n2w 2, reg_immT.Reg (n2w 2), reg_immT.Imm (n2w 8)) s;
  let s := dfn'Normal (funcT.fAdd, n2w 3, reg_immT.Reg (n2w 2), reg_immT.Reg (n2w 5)) s;
  let s := dfn'Normal (funcT.fAdd, n2w 5, reg_immT.Reg (n2w 4), reg_immT.Imm (n2w 2)) s;
  let s := dfn'LoadConstant (n2w 2, False, word_mul (n2w 4) (n2w 8)) s;
  s

/- HOL4: ∀s. ag32_ffi_read s =
      (let
         s = ag32_ffi_read_set_id s;
         s = ag32_ffi_read_check_conf s;
         s0 = ag32_ffi_read_load_lengths s;
         s = ag32_ffi_read_check_length s0;
         s =
           if s.PC = s0.PC + n2w (4 * LENGTH ag32_ffi_read_check_length_code) then
             (let s = ag32_ffi_read_num_written s; s = ag32_ffi_copy s in s)
           else dfn'StoreMEMByte (Imm 1w,Reg 3w) s
       in
         ag32_ffi_return s) -/
def ag32_ffi_read (s : ag32_state) : ag32_state :=
  let s := ag32_ffi_read_set_id s;
  let s := ag32_ffi_read_check_conf s;
  let s0 := ag32_ffi_read_load_lengths s;
  let s := ag32_ffi_read_check_length s0;
  let s :=
    if ag32_state.PC s = word_add (ag32_state.PC s0) (n2w (4 * LENGTH ag32_ffi_read_check_length_code)) then
      let s := ag32_ffi_read_num_written s;
      let s := ag32_ffi_copy s;
      s
    else dfn'StoreMEMByte (reg_immT.Imm (n2w 1), reg_immT.Reg (n2w 3)) s;
  ag32_ffi_return s

/- HOL4: ag32_ffi_write_entrypoint = ag32_ffi_read_entrypoint + 4 * LENGTH ag32_ffi_read_code -/
def ag32_ffi_write_entrypoint : Nat := ag32_ffi_read_entrypoint + 4 * LENGTH ag32_ffi_read_code

/- HOL4: ag32_ffi_write_set_id_code =
  [Jump (fAdd,5w,Imm 4w); LoadConstant (6w,F,n2w (ag32_ffi_write_entrypoint + 4)); Normal (fSub,5w,Reg 5w,Reg 6w);
   Normal (fDec,5w,Reg 5w,Imm 0w); StoreMEMByte (Imm (n2w (THE (ALOOKUP FFI_codes «write»))),Reg 5w)] -/
def ag32_ffi_write_set_id_code : List instruction :=
  [instruction.Jump (funcT.fAdd, n2w 5, reg_immT.Imm (n2w 4)),
    instruction.LoadConstant (n2w 6, False, n2w (ag32_ffi_write_entrypoint + 4)),
    instruction.Normal (funcT.fSub, n2w 5, reg_immT.Reg (n2w 5), reg_immT.Reg (n2w 6)),
    instruction.Normal (funcT.fDec, n2w 5, reg_immT.Reg (n2w 5), reg_immT.Imm (n2w 0)),
    instruction.StoreMEMByte
      (reg_immT.Imm (n2w (THE (ALOOKUP FFI_codes (implode (lit "write"))))), reg_immT.Reg (n2w 5))]

/- HOL4: ag32_ffi_write_check_conf_code =
  [Normal (fEqual,6w,Reg 2w,Imm 8w); Normal (fSub,4w,Reg 4w,Imm 4w); LoadMEMByte (2w,Reg 1w);
   Normal (fEqual,7w,Reg 2w,Imm 0w); Normal (fAnd,6w,Reg 6w,Reg 7w); Normal (fInc,1w,Reg 1w,Imm 1w);
   LoadMEMByte (2w,Reg 1w); Normal (fEqual,7w,Reg 2w,Imm 0w); Normal (fAnd,6w,Reg 6w,Reg 7w);
   Normal (fInc,1w,Reg 1w,Imm 1w); LoadMEMByte (2w,Reg 1w); Normal (fEqual,7w,Reg 2w,Imm 0w);
   Normal (fAnd,6w,Reg 6w,Reg 7w); Normal (fInc,1w,Reg 1w,Imm 1w); LoadMEMByte (2w,Reg 1w);
   Normal (fEqual,7w,Reg 2w,Imm 0w); Normal (fAnd,6w,Reg 6w,Reg 7w); Normal (fInc,1w,Reg 1w,Imm 1w);
   LoadMEMByte (2w,Reg 1w); Normal (fEqual,7w,Reg 2w,Imm 0w); Normal (fAnd,6w,Reg 6w,Reg 7w);
   Normal (fInc,1w,Reg 1w,Imm 1w); LoadMEMByte (2w,Reg 1w); Normal (fEqual,7w,Reg 2w,Imm 0w);
   Normal (fAnd,6w,Reg 6w,Reg 7w); Normal (fInc,1w,Reg 1w,Imm 1w); LoadMEMByte (2w,Reg 1w);
   Normal (fEqual,7w,Reg 2w,Imm 0w); Normal (fAnd,6w,Reg 6w,Reg 7w); Normal (fInc,1w,Reg 1w,Imm 1w);
   LoadMEMByte (2w,Reg 1w); Normal (fLess,7w,Reg 2w,Imm 3w); Normal (fAnd,6w,Reg 6w,Reg 7w);
   Normal (fLess,7w,Imm 0w,Reg 2w); Normal (fAnd,6w,Reg 6w,Reg 7w)] -/
def ag32_ffi_write_check_conf_code : List instruction :=
  [instruction.Normal (funcT.fEqual, n2w 6, reg_immT.Reg (n2w 2), reg_immT.Imm (n2w 8)),
    instruction.Normal (funcT.fSub, n2w 4, reg_immT.Reg (n2w 4), reg_immT.Imm (n2w 4)),
    instruction.LoadMEMByte (n2w 2, reg_immT.Reg (n2w 1)),
    instruction.Normal (funcT.fEqual, n2w 7, reg_immT.Reg (n2w 2), reg_immT.Imm (n2w 0)),
    instruction.Normal (funcT.fAnd, n2w 6, reg_immT.Reg (n2w 6), reg_immT.Reg (n2w 7)),
    instruction.Normal (funcT.fInc, n2w 1, reg_immT.Reg (n2w 1), reg_immT.Imm (n2w 1)),
    instruction.LoadMEMByte (n2w 2, reg_immT.Reg (n2w 1)),
    instruction.Normal (funcT.fEqual, n2w 7, reg_immT.Reg (n2w 2), reg_immT.Imm (n2w 0)),
    instruction.Normal (funcT.fAnd, n2w 6, reg_immT.Reg (n2w 6), reg_immT.Reg (n2w 7)),
    instruction.Normal (funcT.fInc, n2w 1, reg_immT.Reg (n2w 1), reg_immT.Imm (n2w 1)),
    instruction.LoadMEMByte (n2w 2, reg_immT.Reg (n2w 1)),
    instruction.Normal (funcT.fEqual, n2w 7, reg_immT.Reg (n2w 2), reg_immT.Imm (n2w 0)),
    instruction.Normal (funcT.fAnd, n2w 6, reg_immT.Reg (n2w 6), reg_immT.Reg (n2w 7)),
    instruction.Normal (funcT.fInc, n2w 1, reg_immT.Reg (n2w 1), reg_immT.Imm (n2w 1)),
    instruction.LoadMEMByte (n2w 2, reg_immT.Reg (n2w 1)),
    instruction.Normal (funcT.fEqual, n2w 7, reg_immT.Reg (n2w 2), reg_immT.Imm (n2w 0)),
    instruction.Normal (funcT.fAnd, n2w 6, reg_immT.Reg (n2w 6), reg_immT.Reg (n2w 7)),
    instruction.Normal (funcT.fInc, n2w 1, reg_immT.Reg (n2w 1), reg_immT.Imm (n2w 1)),
    instruction.LoadMEMByte (n2w 2, reg_immT.Reg (n2w 1)),
    instruction.Normal (funcT.fEqual, n2w 7, reg_immT.Reg (n2w 2), reg_immT.Imm (n2w 0)),
    instruction.Normal (funcT.fAnd, n2w 6, reg_immT.Reg (n2w 6), reg_immT.Reg (n2w 7)),
    instruction.Normal (funcT.fInc, n2w 1, reg_immT.Reg (n2w 1), reg_immT.Imm (n2w 1)),
    instruction.LoadMEMByte (n2w 2, reg_immT.Reg (n2w 1)),
    instruction.Normal (funcT.fEqual, n2w 7, reg_immT.Reg (n2w 2), reg_immT.Imm (n2w 0)),
    instruction.Normal (funcT.fAnd, n2w 6, reg_immT.Reg (n2w 6), reg_immT.Reg (n2w 7)),
    instruction.Normal (funcT.fInc, n2w 1, reg_immT.Reg (n2w 1), reg_immT.Imm (n2w 1)),
    instruction.LoadMEMByte (n2w 2, reg_immT.Reg (n2w 1)),
    instruction.Normal (funcT.fEqual, n2w 7, reg_immT.Reg (n2w 2), reg_immT.Imm (n2w 0)),
    instruction.Normal (funcT.fAnd, n2w 6, reg_immT.Reg (n2w 6), reg_immT.Reg (n2w 7)),
    instruction.Normal (funcT.fInc, n2w 1, reg_immT.Reg (n2w 1), reg_immT.Imm (n2w 1)),
    instruction.LoadMEMByte (n2w 2, reg_immT.Reg (n2w 1)),
    instruction.Normal (funcT.fLess, n2w 7, reg_immT.Reg (n2w 2), reg_immT.Imm (n2w 3)),
    instruction.Normal (funcT.fAnd, n2w 6, reg_immT.Reg (n2w 6), reg_immT.Reg (n2w 7)),
    instruction.Normal (funcT.fLess, n2w 7, reg_immT.Imm (n2w 0), reg_immT.Reg (n2w 2)),
    instruction.Normal (funcT.fAnd, n2w 6, reg_immT.Reg (n2w 6), reg_immT.Reg (n2w 7))]

/- HOL4: ag32_ffi_write_load_noff_code =
  [LoadMEMByte (1w,Reg 3w); Shift (shiftLL,1w,Reg 1w,Imm 8w); Normal (fInc,3w,Reg 3w,Imm 1w); LoadMEMByte (8w,Reg 3w);
   Normal (fXor,1w,Reg 1w,Reg 8w); Normal (fInc,3w,Reg 3w,Imm 1w); LoadMEMByte (7w,Reg 3w);
   Shift (shiftLL,7w,Reg 7w,Imm 8w); Normal (fInc,3w,Reg 3w,Imm 1w); LoadMEMByte (8w,Reg 3w);
   Normal (fXor,7w,Reg 7w,Reg 8w); Normal (fSub,3w,Reg 3w,Imm 3w)] -/
def ag32_ffi_write_load_noff_code : List instruction :=
  [instruction.LoadMEMByte (n2w 1, reg_immT.Reg (n2w 3)),
    instruction.Shift (shiftT.shiftLL, n2w 1, reg_immT.Reg (n2w 1), reg_immT.Imm (n2w 8)),
    instruction.Normal (funcT.fInc, n2w 3, reg_immT.Reg (n2w 3), reg_immT.Imm (n2w 1)),
    instruction.LoadMEMByte (n2w 8, reg_immT.Reg (n2w 3)),
    instruction.Normal (funcT.fXor, n2w 1, reg_immT.Reg (n2w 1), reg_immT.Reg (n2w 8)),
    instruction.Normal (funcT.fInc, n2w 3, reg_immT.Reg (n2w 3), reg_immT.Imm (n2w 1)),
    instruction.LoadMEMByte (n2w 7, reg_immT.Reg (n2w 3)),
    instruction.Shift (shiftT.shiftLL, n2w 7, reg_immT.Reg (n2w 7), reg_immT.Imm (n2w 8)),
    instruction.Normal (funcT.fInc, n2w 3, reg_immT.Reg (n2w 3), reg_immT.Imm (n2w 1)),
    instruction.LoadMEMByte (n2w 8, reg_immT.Reg (n2w 3)),
    instruction.Normal (funcT.fXor, n2w 7, reg_immT.Reg (n2w 7), reg_immT.Reg (n2w 8)),
    instruction.Normal (funcT.fSub, n2w 3, reg_immT.Reg (n2w 3), reg_immT.Imm (n2w 3))]

/- HOL4: ag32_ffi_write_check_lengths_code =
  [Normal (fLower,8w,Reg 4w,Reg 7w); Normal (fSub,8w,Imm 1w,Reg 8w); Normal (fAnd,6w,Reg 6w,Reg 8w);
   Normal (fSub,4w,Reg 4w,Reg 7w); Normal (fLower,8w,Reg 4w,Reg 1w); Normal (fSub,8w,Imm 1w,Reg 8w);
   LoadConstant (4w,F,n2w (ffi_code_start_offset − 1 − output_offset)); Normal (fSub,5w,Reg 5w,Reg 4w);
   LoadConstant (4w,F,4w * 34w); JumpIfZero (fAnd,Reg 4w,Reg 6w,Reg 8w)] -/
def ag32_ffi_write_check_lengths_code : List instruction :=
  [instruction.Normal (funcT.fLower, n2w 8, reg_immT.Reg (n2w 4), reg_immT.Reg (n2w 7)),
    instruction.Normal (funcT.fSub, n2w 8, reg_immT.Imm (n2w 1), reg_immT.Reg (n2w 8)),
    instruction.Normal (funcT.fAnd, n2w 6, reg_immT.Reg (n2w 6), reg_immT.Reg (n2w 8)),
    instruction.Normal (funcT.fSub, n2w 4, reg_immT.Reg (n2w 4), reg_immT.Reg (n2w 7)),
    instruction.Normal (funcT.fLower, n2w 8, reg_immT.Reg (n2w 4), reg_immT.Reg (n2w 1)),
    instruction.Normal (funcT.fSub, n2w 8, reg_immT.Imm (n2w 1), reg_immT.Reg (n2w 8)),
    instruction.LoadConstant (n2w 4, False, n2w (ffi_code_start_offset - 1 - output_offset)),
    instruction.Normal (funcT.fSub, n2w 5, reg_immT.Reg (n2w 5), reg_immT.Reg (n2w 4)),
    instruction.LoadConstant (n2w 4, False, word_mul (n2w 4) (n2w 34)),
    instruction.JumpIfZero (funcT.fAnd, reg_immT.Reg (n2w 4), reg_immT.Reg (n2w 6), reg_immT.Reg (n2w 8))]

/- HOL4: ag32_ffi_write_write_header_code =
  [StoreMEM (Imm 0w,Reg 5w); Normal (fAdd,5w,Reg 5w,Imm 4w); Shift (shiftLL,2w,Reg 2w,Imm 24w);
   StoreMEM (Reg 2w,Reg 5w); Normal (fAdd,5w,Reg 5w,Imm 4w); StoreMEMByte (Imm 0w,Reg 5w);
   Normal (fInc,5w,Reg 5w,Imm 1w); StoreMEMByte (Imm 0w,Reg 5w); Normal (fInc,5w,Reg 5w,Imm 1w);
   Shift (shiftLR,2w,Reg 1w,Imm 8w); StoreMEMByte (Reg 2w,Reg 5w); Normal (fInc,5w,Reg 5w,Imm 1w);
   StoreMEMByte (Reg 1w,Reg 5w); Normal (fInc,5w,Reg 5w,Imm 1w); StoreMEMByte (Imm 0w,Reg 3w)] -/
def ag32_ffi_write_write_header_code : List instruction :=
  [instruction.StoreMEM (reg_immT.Imm (n2w 0), reg_immT.Reg (n2w 5)),
    instruction.Normal (funcT.fAdd, n2w 5, reg_immT.Reg (n2w 5), reg_immT.Imm (n2w 4)),
    instruction.Shift (shiftT.shiftLL, n2w 2, reg_immT.Reg (n2w 2), reg_immT.Imm (n2w 24)),
    instruction.StoreMEM (reg_immT.Reg (n2w 2), reg_immT.Reg (n2w 5)),
    instruction.Normal (funcT.fAdd, n2w 5, reg_immT.Reg (n2w 5), reg_immT.Imm (n2w 4)),
    instruction.StoreMEMByte (reg_immT.Imm (n2w 0), reg_immT.Reg (n2w 5)),
    instruction.Normal (funcT.fInc, n2w 5, reg_immT.Reg (n2w 5), reg_immT.Imm (n2w 1)),
    instruction.StoreMEMByte (reg_immT.Imm (n2w 0), reg_immT.Reg (n2w 5)),
    instruction.Normal (funcT.fInc, n2w 5, reg_immT.Reg (n2w 5), reg_immT.Imm (n2w 1)),
    instruction.Shift (shiftT.shiftLR, n2w 2, reg_immT.Reg (n2w 1), reg_immT.Imm (n2w 8)),
    instruction.StoreMEMByte (reg_immT.Reg (n2w 2), reg_immT.Reg (n2w 5)),
    instruction.Normal (funcT.fInc, n2w 5, reg_immT.Reg (n2w 5), reg_immT.Imm (n2w 1)),
    instruction.StoreMEMByte (reg_immT.Reg (n2w 1), reg_immT.Reg (n2w 5)),
    instruction.Normal (funcT.fInc, n2w 5, reg_immT.Reg (n2w 5), reg_immT.Imm (n2w 1)),
    instruction.StoreMEMByte (reg_immT.Imm (n2w 0), reg_immT.Reg (n2w 3))]

/- HOL4: ag32_ffi_write_num_written_code =
  [Normal (fInc,3w,Reg 3w,Imm 1w); LoadConstant (8w,F,n2w output_buffer_size); JumpIfZero (fLess,Imm 8w,Reg 8w,Reg 1w);
   Normal (fSnd,1w,Reg 1w,Reg 8w); Shift (shiftLR,8w,Reg 1w,Imm 8w); StoreMEMByte (Reg 8w,Reg 3w);
   Normal (fInc,3w,Reg 3w,Imm 1w); StoreMEMByte (Reg 1w,Reg 3w); Normal (fAdd,3w,Reg 3w,Imm 2w);
   Normal (fAdd,3w,Reg 3w,Reg 7w); LoadConstant (2w,F,4w * 9w)] -/
def ag32_ffi_write_num_written_code : List instruction :=
  [instruction.Normal (funcT.fInc, n2w 3, reg_immT.Reg (n2w 3), reg_immT.Imm (n2w 1)),
    instruction.LoadConstant (n2w 8, False, n2w output_buffer_size),
    instruction.JumpIfZero (funcT.fLess, reg_immT.Imm (n2w 8), reg_immT.Reg (n2w 8), reg_immT.Reg (n2w 1)),
    instruction.Normal (funcT.fSnd, n2w 1, reg_immT.Reg (n2w 1), reg_immT.Reg (n2w 8)),
    instruction.Shift (shiftT.shiftLR, n2w 8, reg_immT.Reg (n2w 1), reg_immT.Imm (n2w 8)),
    instruction.StoreMEMByte (reg_immT.Reg (n2w 8), reg_immT.Reg (n2w 3)),
    instruction.Normal (funcT.fInc, n2w 3, reg_immT.Reg (n2w 3), reg_immT.Imm (n2w 1)),
    instruction.StoreMEMByte (reg_immT.Reg (n2w 1), reg_immT.Reg (n2w 3)),
    instruction.Normal (funcT.fAdd, n2w 3, reg_immT.Reg (n2w 3), reg_immT.Imm (n2w 2)),
    instruction.Normal (funcT.fAdd, n2w 3, reg_immT.Reg (n2w 3), reg_immT.Reg (n2w 7)),
    instruction.LoadConstant (n2w 2, False, word_mul (n2w 4) (n2w 9))]

/- HOL4: ag32_ffi_write_code =
  ag32_ffi_write_set_id_code ++ ag32_ffi_write_check_conf_code ++ ag32_ffi_write_load_noff_code ++
  ag32_ffi_write_check_lengths_code ++ ag32_ffi_write_write_header_code ++ ag32_ffi_write_num_written_code ++
  ag32_ffi_copy_code ++ [StoreMEMByte (Imm 1w,Reg 3w); StoreMEMByte (Imm 1w,Reg 5w)] ++ ag32_ffi_return_code -/
def ag32_ffi_write_code : List instruction :=
  APPEND
    (APPEND
      (APPEND
        (APPEND
          (APPEND
            (APPEND
              (APPEND (APPEND ag32_ffi_write_set_id_code ag32_ffi_write_check_conf_code) ag32_ffi_write_load_noff_code)
              ag32_ffi_write_check_lengths_code)
            ag32_ffi_write_write_header_code)
          ag32_ffi_write_num_written_code)
        ag32_ffi_copy_code)
      [instruction.StoreMEMByte (reg_immT.Imm (n2w 1), reg_immT.Reg (n2w 3)),
        instruction.StoreMEMByte (reg_immT.Imm (n2w 1), reg_immT.Reg (n2w 5))])
    ag32_ffi_return_code

/- HOL4: ∀s. ag32_ffi_write_set_id s =
      (let
         s = dfn'Jump (fAdd,5w,Imm 4w) s;
         s = dfn'LoadConstant (6w,F,n2w (ag32_ffi_write_entrypoint + 4)) s;
         s = dfn'Normal (fSub,5w,Reg 5w,Reg 6w) s;
         s = dfn'Normal (fDec,5w,Reg 5w,Imm 0w) s;
         s = dfn'StoreMEMByte (Imm (n2w (THE (ALOOKUP FFI_codes «write»))),Reg 5w) s
       in
         s) -/
def ag32_ffi_write_set_id (s : ag32_state) : ag32_state :=
  let s := dfn'Jump (funcT.fAdd, n2w 5, reg_immT.Imm (n2w 4)) s;
  let s := dfn'LoadConstant (n2w 6, False, n2w (ag32_ffi_write_entrypoint + 4)) s;
  let s := dfn'Normal (funcT.fSub, n2w 5, reg_immT.Reg (n2w 5), reg_immT.Reg (n2w 6)) s;
  let s := dfn'Normal (funcT.fDec, n2w 5, reg_immT.Reg (n2w 5), reg_immT.Imm (n2w 0)) s;
  let s :=
    dfn'StoreMEMByte (reg_immT.Imm (n2w (THE (ALOOKUP FFI_codes (implode (lit "write"))))), reg_immT.Reg (n2w 5)) s;
  s

/- HOL4: ∀s. ag32_ffi_write_check_conf s =
      (let
         s = dfn'Normal (fEqual,6w,Reg 2w,Imm 8w) s;
         s = dfn'Normal (fSub,4w,Reg 4w,Imm 4w) s;
         s = dfn'LoadMEMByte (2w,Reg 1w) s;
         s = dfn'Normal (fEqual,7w,Reg 2w,Imm 0w) s;
         s = dfn'Normal (fAnd,6w,Reg 6w,Reg 7w) s;
         s = dfn'Normal (fInc,1w,Reg 1w,Imm 1w) s;
         s = dfn'LoadMEMByte (2w,Reg 1w) s;
         s = dfn'Normal (fEqual,7w,Reg 2w,Imm 0w) s;
         s = dfn'Normal (fAnd,6w,Reg 6w,Reg 7w) s;
         s = dfn'Normal (fInc,1w,Reg 1w,Imm 1w) s;
         s = dfn'LoadMEMByte (2w,Reg 1w) s;
         s = dfn'Normal (fEqual,7w,Reg 2w,Imm 0w) s;
         s = dfn'Normal (fAnd,6w,Reg 6w,Reg 7w) s;
         s = dfn'Normal (fInc,1w,Reg 1w,Imm 1w) s;
         s = dfn'LoadMEMByte (2w,Reg 1w) s;
         s = dfn'Normal (fEqual,7w,Reg 2w,Imm 0w) s;
         s = dfn'Normal (fAnd,6w,Reg 6w,Reg 7w) s;
         s = dfn'Normal (fInc,1w,Reg 1w,Imm 1w) s;
         s = dfn'LoadMEMByte (2w,Reg 1w) s;
         s = dfn'Normal (fEqual,7w,Reg 2w,Imm 0w) s;
         s = dfn'Normal (fAnd,6w,Reg 6w,Reg 7w) s;
         s = dfn'Normal (fInc,1w,Reg 1w,Imm 1w) s;
         s = dfn'LoadMEMByte (2w,Reg 1w) s;
         s = dfn'Normal (fEqual,7w,Reg 2w,Imm 0w) s;
         s = dfn'Normal (fAnd,6w,Reg 6w,Reg 7w) s;
         s = dfn'Normal (fInc,1w,Reg 1w,Imm 1w) s;
         s = dfn'LoadMEMByte (2w,Reg 1w) s;
         s = dfn'Normal (fEqual,7w,Reg 2w,Imm 0w) s;
         s = dfn'Normal (fAnd,6w,Reg 6w,Reg 7w) s;
         s = dfn'Normal (fInc,1w,Reg 1w,Imm 1w) s;
         s = dfn'LoadMEMByte (2w,Reg 1w) s;
         s = dfn'Normal (fLess,7w,Reg 2w,Imm 3w) s;
         s = dfn'Normal (fAnd,6w,Reg 6w,Reg 7w) s;
         s = dfn'Normal (fLess,7w,Imm 0w,Reg 2w) s;
         s = dfn'Normal (fAnd,6w,Reg 6w,Reg 7w) s
       in
         s) -/
def ag32_ffi_write_check_conf (s : ag32_state) : ag32_state :=
  let s := dfn'Normal (funcT.fEqual, n2w 6, reg_immT.Reg (n2w 2), reg_immT.Imm (n2w 8)) s;
  let s := dfn'Normal (funcT.fSub, n2w 4, reg_immT.Reg (n2w 4), reg_immT.Imm (n2w 4)) s;
  let s := dfn'LoadMEMByte (n2w 2, reg_immT.Reg (n2w 1)) s;
  let s := dfn'Normal (funcT.fEqual, n2w 7, reg_immT.Reg (n2w 2), reg_immT.Imm (n2w 0)) s;
  let s := dfn'Normal (funcT.fAnd, n2w 6, reg_immT.Reg (n2w 6), reg_immT.Reg (n2w 7)) s;
  let s := dfn'Normal (funcT.fInc, n2w 1, reg_immT.Reg (n2w 1), reg_immT.Imm (n2w 1)) s;
  let s := dfn'LoadMEMByte (n2w 2, reg_immT.Reg (n2w 1)) s;
  let s := dfn'Normal (funcT.fEqual, n2w 7, reg_immT.Reg (n2w 2), reg_immT.Imm (n2w 0)) s;
  let s := dfn'Normal (funcT.fAnd, n2w 6, reg_immT.Reg (n2w 6), reg_immT.Reg (n2w 7)) s;
  let s := dfn'Normal (funcT.fInc, n2w 1, reg_immT.Reg (n2w 1), reg_immT.Imm (n2w 1)) s;
  let s := dfn'LoadMEMByte (n2w 2, reg_immT.Reg (n2w 1)) s;
  let s := dfn'Normal (funcT.fEqual, n2w 7, reg_immT.Reg (n2w 2), reg_immT.Imm (n2w 0)) s;
  let s := dfn'Normal (funcT.fAnd, n2w 6, reg_immT.Reg (n2w 6), reg_immT.Reg (n2w 7)) s;
  let s := dfn'Normal (funcT.fInc, n2w 1, reg_immT.Reg (n2w 1), reg_immT.Imm (n2w 1)) s;
  let s := dfn'LoadMEMByte (n2w 2, reg_immT.Reg (n2w 1)) s;
  let s := dfn'Normal (funcT.fEqual, n2w 7, reg_immT.Reg (n2w 2), reg_immT.Imm (n2w 0)) s;
  let s := dfn'Normal (funcT.fAnd, n2w 6, reg_immT.Reg (n2w 6), reg_immT.Reg (n2w 7)) s;
  let s := dfn'Normal (funcT.fInc, n2w 1, reg_immT.Reg (n2w 1), reg_immT.Imm (n2w 1)) s;
  let s := dfn'LoadMEMByte (n2w 2, reg_immT.Reg (n2w 1)) s;
  let s := dfn'Normal (funcT.fEqual, n2w 7, reg_immT.Reg (n2w 2), reg_immT.Imm (n2w 0)) s;
  let s := dfn'Normal (funcT.fAnd, n2w 6, reg_immT.Reg (n2w 6), reg_immT.Reg (n2w 7)) s;
  let s := dfn'Normal (funcT.fInc, n2w 1, reg_immT.Reg (n2w 1), reg_immT.Imm (n2w 1)) s;
  let s := dfn'LoadMEMByte (n2w 2, reg_immT.Reg (n2w 1)) s;
  let s := dfn'Normal (funcT.fEqual, n2w 7, reg_immT.Reg (n2w 2), reg_immT.Imm (n2w 0)) s;
  let s := dfn'Normal (funcT.fAnd, n2w 6, reg_immT.Reg (n2w 6), reg_immT.Reg (n2w 7)) s;
  let s := dfn'Normal (funcT.fInc, n2w 1, reg_immT.Reg (n2w 1), reg_immT.Imm (n2w 1)) s;
  let s := dfn'LoadMEMByte (n2w 2, reg_immT.Reg (n2w 1)) s;
  let s := dfn'Normal (funcT.fEqual, n2w 7, reg_immT.Reg (n2w 2), reg_immT.Imm (n2w 0)) s;
  let s := dfn'Normal (funcT.fAnd, n2w 6, reg_immT.Reg (n2w 6), reg_immT.Reg (n2w 7)) s;
  let s := dfn'Normal (funcT.fInc, n2w 1, reg_immT.Reg (n2w 1), reg_immT.Imm (n2w 1)) s;
  let s := dfn'LoadMEMByte (n2w 2, reg_immT.Reg (n2w 1)) s;
  let s := dfn'Normal (funcT.fLess, n2w 7, reg_immT.Reg (n2w 2), reg_immT.Imm (n2w 3)) s;
  let s := dfn'Normal (funcT.fAnd, n2w 6, reg_immT.Reg (n2w 6), reg_immT.Reg (n2w 7)) s;
  let s := dfn'Normal (funcT.fLess, n2w 7, reg_immT.Imm (n2w 0), reg_immT.Reg (n2w 2)) s;
  let s := dfn'Normal (funcT.fAnd, n2w 6, reg_immT.Reg (n2w 6), reg_immT.Reg (n2w 7)) s;
  s

/- HOL4: ∀s. ag32_ffi_write_load_noff s =
      (let
         s = dfn'LoadMEMByte (1w,Reg 3w) s;
         s = dfn'Shift (shiftLL,1w,Reg 1w,Imm 8w) s;
         s = dfn'Normal (fInc,3w,Reg 3w,Imm 1w) s;
         s = dfn'LoadMEMByte (8w,Reg 3w) s;
         s = dfn'Normal (fXor,1w,Reg 1w,Reg 8w) s;
         s = dfn'Normal (fInc,3w,Reg 3w,Imm 1w) s;
         s = dfn'LoadMEMByte (7w,Reg 3w) s;
         s = dfn'Shift (shiftLL,7w,Reg 7w,Imm 8w) s;
         s = dfn'Normal (fInc,3w,Reg 3w,Imm 1w) s;
         s = dfn'LoadMEMByte (8w,Reg 3w) s;
         s = dfn'Normal (fXor,7w,Reg 7w,Reg 8w) s;
         s = dfn'Normal (fSub,3w,Reg 3w,Imm 3w) s
       in
         s) -/
def ag32_ffi_write_load_noff (s : ag32_state) : ag32_state :=
  let s := dfn'LoadMEMByte (n2w 1, reg_immT.Reg (n2w 3)) s;
  let s := dfn'Shift (shiftT.shiftLL, n2w 1, reg_immT.Reg (n2w 1), reg_immT.Imm (n2w 8)) s;
  let s := dfn'Normal (funcT.fInc, n2w 3, reg_immT.Reg (n2w 3), reg_immT.Imm (n2w 1)) s;
  let s := dfn'LoadMEMByte (n2w 8, reg_immT.Reg (n2w 3)) s;
  let s := dfn'Normal (funcT.fXor, n2w 1, reg_immT.Reg (n2w 1), reg_immT.Reg (n2w 8)) s;
  let s := dfn'Normal (funcT.fInc, n2w 3, reg_immT.Reg (n2w 3), reg_immT.Imm (n2w 1)) s;
  let s := dfn'LoadMEMByte (n2w 7, reg_immT.Reg (n2w 3)) s;
  let s := dfn'Shift (shiftT.shiftLL, n2w 7, reg_immT.Reg (n2w 7), reg_immT.Imm (n2w 8)) s;
  let s := dfn'Normal (funcT.fInc, n2w 3, reg_immT.Reg (n2w 3), reg_immT.Imm (n2w 1)) s;
  let s := dfn'LoadMEMByte (n2w 8, reg_immT.Reg (n2w 3)) s;
  let s := dfn'Normal (funcT.fXor, n2w 7, reg_immT.Reg (n2w 7), reg_immT.Reg (n2w 8)) s;
  let s := dfn'Normal (funcT.fSub, n2w 3, reg_immT.Reg (n2w 3), reg_immT.Imm (n2w 3)) s;
  s

/- HOL4: ∀s. ag32_ffi_write_check_lengths s =
      (let
         s = dfn'Normal (fLower,8w,Reg 4w,Reg 7w) s;
         s = dfn'Normal (fSub,8w,Imm 1w,Reg 8w) s;
         s = dfn'Normal (fAnd,6w,Reg 6w,Reg 8w) s;
         s = dfn'Normal (fSub,4w,Reg 4w,Reg 7w) s;
         s = dfn'Normal (fLower,8w,Reg 4w,Reg 1w) s;
         s = dfn'Normal (fSub,8w,Imm 1w,Reg 8w) s;
         s = dfn'LoadConstant (4w,F,n2w (ffi_code_start_offset − 1 − output_offset)) s;
         s = dfn'Normal (fSub,5w,Reg 5w,Reg 4w) s;
         s = dfn'LoadConstant (4w,F,4w * 34w) s;
         s = dfn'JumpIfZero (fAnd,Reg 4w,Reg 6w,Reg 8w) s
       in
         s) -/
def ag32_ffi_write_check_lengths (s : ag32_state) : ag32_state :=
  let s := dfn'Normal (funcT.fLower, n2w 8, reg_immT.Reg (n2w 4), reg_immT.Reg (n2w 7)) s;
  let s := dfn'Normal (funcT.fSub, n2w 8, reg_immT.Imm (n2w 1), reg_immT.Reg (n2w 8)) s;
  let s := dfn'Normal (funcT.fAnd, n2w 6, reg_immT.Reg (n2w 6), reg_immT.Reg (n2w 8)) s;
  let s := dfn'Normal (funcT.fSub, n2w 4, reg_immT.Reg (n2w 4), reg_immT.Reg (n2w 7)) s;
  let s := dfn'Normal (funcT.fLower, n2w 8, reg_immT.Reg (n2w 4), reg_immT.Reg (n2w 1)) s;
  let s := dfn'Normal (funcT.fSub, n2w 8, reg_immT.Imm (n2w 1), reg_immT.Reg (n2w 8)) s;
  let s := dfn'LoadConstant (n2w 4, False, n2w (ffi_code_start_offset - 1 - output_offset)) s;
  let s := dfn'Normal (funcT.fSub, n2w 5, reg_immT.Reg (n2w 5), reg_immT.Reg (n2w 4)) s;
  let s := dfn'LoadConstant (n2w 4, False, word_mul (n2w 4) (n2w 34)) s;
  let s := dfn'JumpIfZero (funcT.fAnd, reg_immT.Reg (n2w 4), reg_immT.Reg (n2w 6), reg_immT.Reg (n2w 8)) s;
  s

/- HOL4: ∀s. ag32_ffi_write_write_header s =
      (let
         s = dfn'StoreMEM (Imm 0w,Reg 5w) s;
         s = dfn'Normal (fAdd,5w,Reg 5w,Imm 4w) s;
         s = dfn'Shift (shiftLL,2w,Reg 2w,Imm 24w) s;
         s = dfn'StoreMEM (Reg 2w,Reg 5w) s;
         s = dfn'Normal (fAdd,5w,Reg 5w,Imm 4w) s;
         s = dfn'StoreMEMByte (Imm 0w,Reg 5w) s;
         s = dfn'Normal (fInc,5w,Reg 5w,Imm 1w) s;
         s = dfn'StoreMEMByte (Imm 0w,Reg 5w) s;
         s = dfn'Normal (fInc,5w,Reg 5w,Imm 1w) s;
         s = dfn'Shift (shiftLR,2w,Reg 1w,Imm 8w) s;
         s = dfn'StoreMEMByte (Reg 2w,Reg 5w) s;
         s = dfn'Normal (fInc,5w,Reg 5w,Imm 1w) s;
         s = dfn'StoreMEMByte (Reg 1w,Reg 5w) s;
         s = dfn'Normal (fInc,5w,Reg 5w,Imm 1w) s;
         s = dfn'StoreMEMByte (Imm 0w,Reg 3w) s
       in
         s) -/
def ag32_ffi_write_write_header (s : ag32_state) : ag32_state :=
  let s := dfn'StoreMEM (reg_immT.Imm (n2w 0), reg_immT.Reg (n2w 5)) s;
  let s := dfn'Normal (funcT.fAdd, n2w 5, reg_immT.Reg (n2w 5), reg_immT.Imm (n2w 4)) s;
  let s := dfn'Shift (shiftT.shiftLL, n2w 2, reg_immT.Reg (n2w 2), reg_immT.Imm (n2w 24)) s;
  let s := dfn'StoreMEM (reg_immT.Reg (n2w 2), reg_immT.Reg (n2w 5)) s;
  let s := dfn'Normal (funcT.fAdd, n2w 5, reg_immT.Reg (n2w 5), reg_immT.Imm (n2w 4)) s;
  let s := dfn'StoreMEMByte (reg_immT.Imm (n2w 0), reg_immT.Reg (n2w 5)) s;
  let s := dfn'Normal (funcT.fInc, n2w 5, reg_immT.Reg (n2w 5), reg_immT.Imm (n2w 1)) s;
  let s := dfn'StoreMEMByte (reg_immT.Imm (n2w 0), reg_immT.Reg (n2w 5)) s;
  let s := dfn'Normal (funcT.fInc, n2w 5, reg_immT.Reg (n2w 5), reg_immT.Imm (n2w 1)) s;
  let s := dfn'Shift (shiftT.shiftLR, n2w 2, reg_immT.Reg (n2w 1), reg_immT.Imm (n2w 8)) s;
  let s := dfn'StoreMEMByte (reg_immT.Reg (n2w 2), reg_immT.Reg (n2w 5)) s;
  let s := dfn'Normal (funcT.fInc, n2w 5, reg_immT.Reg (n2w 5), reg_immT.Imm (n2w 1)) s;
  let s := dfn'StoreMEMByte (reg_immT.Reg (n2w 1), reg_immT.Reg (n2w 5)) s;
  let s := dfn'Normal (funcT.fInc, n2w 5, reg_immT.Reg (n2w 5), reg_immT.Imm (n2w 1)) s;
  let s := dfn'StoreMEMByte (reg_immT.Imm (n2w 0), reg_immT.Reg (n2w 3)) s;
  s

/- HOL4: ∀s. ag32_ffi_write_num_written s =
      (let
         s = dfn'Normal (fInc,3w,Reg 3w,Imm 1w) s;
         s0 = dfn'LoadConstant (8w,F,n2w output_buffer_size) s;
         s = dfn'JumpIfZero (fLess,Imm 8w,Reg 8w,Reg 1w) s0;
         s = if s.PC = s0.PC + 4w then dfn'Normal (fSnd,1w,Reg 1w,Reg 8w) s else s;
         s = dfn'Shift (shiftLR,8w,Reg 1w,Imm 8w) s;
         s = dfn'StoreMEMByte (Reg 8w,Reg 3w) s;
         s = dfn'Normal (fInc,3w,Reg 3w,Imm 1w) s;
         s = dfn'StoreMEMByte (Reg 1w,Reg 3w) s;
         s = dfn'Normal (fAdd,3w,Reg 3w,Imm 2w) s;
         s = dfn'Normal (fAdd,3w,Reg 3w,Reg 7w) s;
         s = dfn'LoadConstant (2w,F,4w * 9w) s
       in
         s) -/
def ag32_ffi_write_num_written (s : ag32_state) : ag32_state :=
  let s := dfn'Normal (funcT.fInc, n2w 3, reg_immT.Reg (n2w 3), reg_immT.Imm (n2w 1)) s;
  let s0 := dfn'LoadConstant (n2w 8, False, n2w output_buffer_size) s;
  let s := dfn'JumpIfZero (funcT.fLess, reg_immT.Imm (n2w 8), reg_immT.Reg (n2w 8), reg_immT.Reg (n2w 1)) s0;
  let s :=
    if ag32_state.PC s = word_add (ag32_state.PC s0) (n2w 4) then
      dfn'Normal (funcT.fSnd, n2w 1, reg_immT.Reg (n2w 1), reg_immT.Reg (n2w 8)) s
    else s;
  let s := dfn'Shift (shiftT.shiftLR, n2w 8, reg_immT.Reg (n2w 1), reg_immT.Imm (n2w 8)) s;
  let s := dfn'StoreMEMByte (reg_immT.Reg (n2w 8), reg_immT.Reg (n2w 3)) s;
  let s := dfn'Normal (funcT.fInc, n2w 3, reg_immT.Reg (n2w 3), reg_immT.Imm (n2w 1)) s;
  let s := dfn'StoreMEMByte (reg_immT.Reg (n2w 1), reg_immT.Reg (n2w 3)) s;
  let s := dfn'Normal (funcT.fAdd, n2w 3, reg_immT.Reg (n2w 3), reg_immT.Imm (n2w 2)) s;
  let s := dfn'Normal (funcT.fAdd, n2w 3, reg_immT.Reg (n2w 3), reg_immT.Reg (n2w 7)) s;
  let s := dfn'LoadConstant (n2w 2, False, word_mul (n2w 4) (n2w 9)) s;
  s

/- HOL4: ∀s. ag32_ffi_write s =
      (let
         s = ag32_ffi_write_set_id s;
         s = ag32_ffi_write_check_conf s;
         s0 = ag32_ffi_write_load_noff s;
         s = ag32_ffi_write_check_lengths s0;
         s =
           if s.PC = s0.PC + n2w (4 * LENGTH ag32_ffi_write_check_lengths_code) then
             (let s = ag32_ffi_write_write_header s; s = ag32_ffi_write_num_written s in ag32_ffi_copy s)
           else (let s = dfn'StoreMEMByte (Imm 1w,Reg 3w) s in dfn'StoreMEMByte (Imm 1w,Reg 5w) s)
       in
         ag32_ffi_return s) -/
def ag32_ffi_write (s : ag32_state) : ag32_state :=
  let s := ag32_ffi_write_set_id s;
  let s := ag32_ffi_write_check_conf s;
  let s0 := ag32_ffi_write_load_noff s;
  let s := ag32_ffi_write_check_lengths s0;
  let s :=
    if ag32_state.PC s = word_add (ag32_state.PC s0) (n2w (4 * LENGTH ag32_ffi_write_check_lengths_code)) then
      let s := ag32_ffi_write_write_header s;
      let s := ag32_ffi_write_num_written s;
      ag32_ffi_copy s
    else
      let s := dfn'StoreMEMByte (reg_immT.Imm (n2w 1), reg_immT.Reg (n2w 3)) s;
      dfn'StoreMEMByte (reg_immT.Imm (n2w 1), reg_immT.Reg (n2w 5)) s;
  ag32_ffi_return s

/- HOL4: ∀ffiname s.
    ag32_ffi_fail ffiname s =
    (let
       s = dfn'LoadConstant (5w,F,n2w (ffi_code_start_offset − 1)) s;
       s = dfn'StoreMEMByte (Imm (n2w (THE (ALOOKUP FFI_codes ffiname))),Reg 5w) s;
       s = dfn'StoreMEMByte (Imm 1w,Reg 3w) s
     in
       s) -/
def ag32_ffi_fail (ffiname : mlstring) (s : ag32_state) : ag32_state :=
  let s := dfn'LoadConstant (n2w 5, False, n2w (ffi_code_start_offset - 1)) s;
  let s := dfn'StoreMEMByte (reg_immT.Imm (n2w (THE (ALOOKUP FFI_codes ffiname))), reg_immT.Reg (n2w 5)) s;
  let s := dfn'StoreMEMByte (reg_immT.Imm (n2w 1), reg_immT.Reg (n2w 3)) s;
  s

/- HOL4: ∀ffiname.
    ag32_ffi_fail_code ffiname =
    [LoadConstant (5w,F,n2w (ffi_code_start_offset − 1));
     StoreMEMByte (Imm (n2w (THE (ALOOKUP FFI_codes ffiname))),Reg 5w); StoreMEMByte (Imm 1w,Reg 3w)] -/
def ag32_ffi_fail_code (ffiname : mlstring) : List instruction :=
  [instruction.LoadConstant (n2w 5, False, n2w (ffi_code_start_offset - 1)),
    instruction.StoreMEMByte (reg_immT.Imm (n2w (THE (ALOOKUP FFI_codes ffiname))), reg_immT.Reg (n2w 5)),
    instruction.StoreMEMByte (reg_immT.Imm (n2w 1), reg_immT.Reg (n2w 3))]

/- HOL4: ag32_ffi_open_in_entrypoint = ag32_ffi_write_entrypoint + 4 * LENGTH ag32_ffi_write_code -/
def ag32_ffi_open_in_entrypoint : Nat := ag32_ffi_write_entrypoint + 4 * LENGTH ag32_ffi_write_code

/- HOL4: ∀s. ag32_ffi_open_in s = (let s = ag32_ffi_fail «open_in» s in ag32_ffi_return s) -/
def ag32_ffi_open_in (s : ag32_state) : ag32_state :=
  let s := ag32_ffi_fail (implode (lit "open_in")) s;
  ag32_ffi_return s

/- HOL4: ag32_ffi_open_in_code = ag32_ffi_fail_code «open_in» ++ ag32_ffi_return_code -/
def ag32_ffi_open_in_code : List instruction :=
  APPEND (ag32_ffi_fail_code (implode (lit "open_in"))) ag32_ffi_return_code

/- HOL4: ag32_ffi_open_out_entrypoint = ag32_ffi_open_in_entrypoint + 4 * LENGTH ag32_ffi_open_in_code -/
def ag32_ffi_open_out_entrypoint : Nat := ag32_ffi_open_in_entrypoint + 4 * LENGTH ag32_ffi_open_in_code

/- HOL4: ∀s. ag32_ffi_open_out s = (let s = ag32_ffi_fail «open_out» s in ag32_ffi_return s) -/
def ag32_ffi_open_out (s : ag32_state) : ag32_state :=
  let s := ag32_ffi_fail (implode (lit "open_out")) s;
  ag32_ffi_return s

/- HOL4: ag32_ffi_open_out_code = ag32_ffi_fail_code «open_out» ++ ag32_ffi_return_code -/
def ag32_ffi_open_out_code : List instruction :=
  APPEND (ag32_ffi_fail_code (implode (lit "open_out"))) ag32_ffi_return_code

/- HOL4: ag32_ffi_close_entrypoint = ag32_ffi_open_out_entrypoint + 4 * LENGTH ag32_ffi_open_out_code -/
def ag32_ffi_close_entrypoint : Nat := ag32_ffi_open_out_entrypoint + 4 * LENGTH ag32_ffi_open_out_code

/- HOL4: ∀s. ag32_ffi_close s = (let s = ag32_ffi_fail «close» s in ag32_ffi_return s) -/
def ag32_ffi_close (s : ag32_state) : ag32_state :=
  let s := ag32_ffi_fail (implode (lit "close")) s;
  ag32_ffi_return s

/- HOL4: ag32_ffi_close_code = ag32_ffi_fail_code «close» ++ ag32_ffi_return_code -/
def ag32_ffi_close_code : List instruction :=
  APPEND (ag32_ffi_fail_code (implode (lit "close"))) ag32_ffi_return_code

/- HOL4: ffi_entrypoints =
  [(«»,ag32_ffi__entrypoint); («get_arg_count»,ag32_ffi_get_arg_count_entrypoint);
   («get_arg_length»,ag32_ffi_get_arg_length_entrypoint); («get_arg»,ag32_ffi_get_arg_entrypoint);
   («read»,ag32_ffi_read_entrypoint); («write»,ag32_ffi_write_entrypoint); («open_in»,ag32_ffi_open_in_entrypoint);
   («open_out»,ag32_ffi_open_out_entrypoint); («close»,ag32_ffi_close_entrypoint)] -/
def ffi_entrypoints : List (mlstring × Nat) :=
  [(implode [], ag32_ffi__entrypoint), (implode (lit "get_arg_count"), ag32_ffi_get_arg_count_entrypoint),
    (implode (lit "get_arg_length"), ag32_ffi_get_arg_length_entrypoint),
    (implode (lit "get_arg"), ag32_ffi_get_arg_entrypoint), (implode (lit "read"), ag32_ffi_read_entrypoint),
    (implode (lit "write"), ag32_ffi_write_entrypoint), (implode (lit "open_in"), ag32_ffi_open_in_entrypoint),
    (implode (lit "open_out"), ag32_ffi_open_out_entrypoint), (implode (lit "close"), ag32_ffi_close_entrypoint)]

/- HOL4: ffi_exitpcs =
  [(«»,ffi_code_start_offset + ag32_ffi_get_arg_count_entrypoint);
   («get_arg_count»,ffi_code_start_offset + ag32_ffi_get_arg_length_entrypoint);
   («get_arg_length»,ffi_code_start_offset + ag32_ffi_get_arg_entrypoint);
   («get_arg»,ffi_code_start_offset + ag32_ffi_read_entrypoint);
   («read»,ffi_code_start_offset + ag32_ffi_write_entrypoint);
   («write»,ffi_code_start_offset + ag32_ffi_open_in_entrypoint);
   («open_in»,ffi_code_start_offset + ag32_ffi_open_out_entrypoint);
   («open_out»,ffi_code_start_offset + ag32_ffi_close_entrypoint); («close»,heap_start_offset)] -/
def ffi_exitpcs : List (mlstring × Nat) :=
  [(implode [], ffi_code_start_offset + ag32_ffi_get_arg_count_entrypoint),
    (implode (lit "get_arg_count"), ffi_code_start_offset + ag32_ffi_get_arg_length_entrypoint),
    (implode (lit "get_arg_length"), ffi_code_start_offset + ag32_ffi_get_arg_entrypoint),
    (implode (lit "get_arg"), ffi_code_start_offset + ag32_ffi_read_entrypoint),
    (implode (lit "read"), ffi_code_start_offset + ag32_ffi_write_entrypoint),
    (implode (lit "write"), ffi_code_start_offset + ag32_ffi_open_in_entrypoint),
    (implode (lit "open_in"), ffi_code_start_offset + ag32_ffi_open_out_entrypoint),
    (implode (lit "open_out"), ffi_code_start_offset + ag32_ffi_close_entrypoint),
    (implode (lit "close"), heap_start_offset)]

/- HOL4: ∀ffi_names name.
    mk_jump_ag32_code ffi_names name =
    (let
       index = THE (INDEX_OF name ffi_names);
       entrypoint = THE (ALOOKUP ffi_entrypoints name);
       dist_to_ffi_code =
         8 + ffi_offset * (LENGTH ffi_names − 1 − index) + heap_size + length_ag32_ffi_code − entrypoint
     in
       [Encode (LoadConstant (5w,F,(22 >< 0) (n2w dist_to_ffi_code)));
        Encode (LoadUpperConstant (5w,(31 >< 23) (n2w dist_to_ffi_code))); Encode (Jump (fSub,5w,Reg 5w)); 0w]) -/
def mk_jump_ag32_code (ffi_names : List mlstring) (name : mlstring) : List (word (Fin 32)) :=
  let index := THE (INDEX_OF name ffi_names);
  let entrypoint := THE (ALOOKUP ffi_entrypoints name);
  let dist_to_ffi_code :=
    (8 : Nat) + ffi_offset * (LENGTH ffi_names - (1 : Nat) - index) + heap_size + length_ag32_ffi_code - entrypoint;
  [Encode (instruction.LoadConstant (n2w 5, False, word_extract 22 0 (n2w dist_to_ffi_code : word (Fin 32)))),
    Encode (instruction.LoadUpperConstant (n2w 5, word_extract 31 23 (n2w dist_to_ffi_code : word (Fin 32)))),
    Encode (instruction.Jump (funcT.fSub, n2w 5, reg_immT.Reg (n2w 5))), n2w 0]

/- HOL4: install_jump_ag32_code = [Encode (Normal (fSnd,1w,Imm 0w,Reg 3w)); Encode (Jump (fSnd,0w,Reg 0w)); 0w; 0w] -/
def install_jump_ag32_code : List (word (Fin 32)) :=
  [Encode (instruction.Normal (funcT.fSnd, n2w 1, reg_immT.Imm (n2w 0), reg_immT.Reg (n2w 3))),
    Encode (instruction.Jump (funcT.fSnd, n2w 0, reg_immT.Reg (n2w 0))), n2w 0, n2w 0]

/- HOL4: halt_jump_ag32_code = [Encode (Jump (fAdd,0w,Imm 0w)); 0w; 0w; 0w] -/
def halt_jump_ag32_code : List (word (Fin 32)) :=
  [Encode (instruction.Jump (funcT.fAdd, n2w 0, reg_immT.Imm (n2w 0))), n2w 0, n2w 0, n2w 0]

/- HOL4: ∀ffi_names.
    ag32_ffi_jumps ffi_names =
    FLAT (MAP (mk_jump_ag32_code ffi_names) (REVERSE ffi_names)) ++ install_jump_ag32_code ++ halt_jump_ag32_code -/
def ag32_ffi_jumps (ffi_names : List mlstring) : List (word (Fin 32)) :=
  APPEND (APPEND (FLAT (MAP (mk_jump_ag32_code ffi_names) (REVERSE ffi_names))) install_jump_ag32_code)
    halt_jump_ag32_code

/- HOL4: ag32_ffi_code =
  MAP Encode
    (ag32_ffi__code ++ ag32_ffi_get_arg_count_code ++ ag32_ffi_get_arg_length_code ++ ag32_ffi_get_arg_code ++
     ag32_ffi_read_code ++ ag32_ffi_write_code ++ ag32_ffi_open_in_code ++ ag32_ffi_open_out_code ++ ag32_ffi_close_code) -/
def ag32_ffi_code : List (word (Fin 32)) :=
  MAP Encode
    (APPEND
      (APPEND
        (APPEND
          (APPEND
            (APPEND
              (APPEND (APPEND (APPEND ag32_ffi__code ag32_ffi_get_arg_count_code) ag32_ffi_get_arg_length_code)
                ag32_ffi_get_arg_code)
              ag32_ffi_read_code)
            ag32_ffi_write_code)
          ag32_ffi_open_in_code)
        ag32_ffi_open_out_code)
      ag32_ffi_close_code)

/- HOL4: ∀num_ffis. code_start_offset num_ffis = ffi_jumps_offset + ffi_offset * (2 + num_ffis) -/
def code_start_offset (num_ffis : Nat) : Nat := ffi_jumps_offset + ffi_offset * (2 + num_ffis)

/- HOL4: ∀num_ffis code_length bitmaps_length.
    startup_asm_code num_ffis code_length bitmaps_length =
    [Inst (Const 2 (&heap_start_offset)); Inst (Const 4 (&code_start_offset num_ffis)); Inst (Const 1 (&code_length));
     Inst (Arith (Binop Add 4 4 (Reg 1))); Inst (Mem Store 4 (Addr 2 0)); Inst (Mem Store 4 (Addr 2 12));
     Inst (Mem Store 4 (Addr 2 16)); Inst (Const 1 (&bitmaps_length)); Inst (Arith (Binop Add 4 1 (Reg 4)));
     Inst (Mem Store 4 (Addr 2 4)); Inst (Mem Store 4 (Addr 2 8)); Inst (Const 1 (&heap_size));
     Inst (Arith (Binop Add 4 2 (Reg 1))); Inst (Const 1 (&code_start_offset num_ffis)); JumpReg 1] -/
def startup_asm_code (num_ffis : Nat) (code_length : Nat) (bitmaps_length : Nat) : List asm :=
  [Inst (Const 2 (int_of_num heap_start_offset)), Inst (Const 4 (int_of_num (code_start_offset num_ffis))),
    Inst (Const 1 (int_of_num code_length)), Inst (Arith (Binop asm.Add 4 4 (asm.Reg 1))),
    Inst (Mem Store 4 (Addr 2 (int_of_num 0))), Inst (Mem Store 4 (Addr 2 (int_of_num 12))),
    Inst (Mem Store 4 (Addr 2 (int_of_num 16))), Inst (Const 1 (int_of_num bitmaps_length)),
    Inst (Arith (Binop asm.Add 4 1 (asm.Reg 4))), Inst (Mem Store 4 (Addr 2 (int_of_num 4))),
    Inst (Mem Store 4 (Addr 2 (int_of_num 8))), Inst (Const 1 (int_of_num heap_size)),
    Inst (Arith (Binop asm.Add 4 2 (asm.Reg 1))), Inst (Const 1 (int_of_num (code_start_offset num_ffis))), JumpReg 1]

/- HOL4: ∀ffi_len code_len data_len.
    startup_code ffi_len code_len data_len = FLAT (MAP ag32_enc (startup_asm_code ffi_len code_len (4 * data_len))) -/
def startup_code (ffi_len : Nat) (code_len : Nat) (data_len : Nat) : List (word (Fin 8)) :=
  FLAT (MAP ag32_enc (startup_asm_code ffi_len code_len (4 * data_len)))

/- HOL4: ∀code data ffis cl stdin.
    init_memory_words code data ffis cl stdin =
    (let
       startup = startup_code (LENGTH ffis) (LENGTH code) (LENGTH data)
     in
       words_of_bytes F startup ++ REPLICATE ((startup_code_size − LENGTH startup) DIV 4) 0w ++ [n2w (LENGTH cl)] ++
       words_of_bytes F (PAD_RIGHT 0w cline_size (FLAT (MAP (SNOC 0w) (MAP (MAP (n2w ∘ ORD) ∘ explode) cl)))) ++ [0w] ++
       [n2w (STRLEN stdin)] ++ words_of_bytes F (PAD_RIGHT 0w stdin_size (MAP (n2w ∘ ORD) stdin)) ++
       REPLICATE ((8 + 4 + output_buffer_size + 4) DIV 4) 0w ++ ag32_ffi_code ++ REPLICATE (heap_size DIV 4) 0w ++
       ag32_ffi_jumps ffis ++ words_of_bytes F code ++ MAP n2w data) -/
def init_memory_words (code : List (word (Fin 8))) (data : List Nat) (ffis : List mlstring) (cl : List mlstring) (stdin : List char) : List (word (Fin 32)) :=
  let startup := startup_code (LENGTH ffis) (LENGTH code) (LENGTH data);
  APPEND
    (APPEND
      (APPEND
        (APPEND
          (APPEND
            (APPEND
              (APPEND
                (APPEND
                  (APPEND
                    (APPEND
                      (APPEND
                        (APPEND (words_of_bytes False startup)
                          (REPLICATE ((startup_code_size - LENGTH startup) / 4) (n2w 0)))
                        [n2w (LENGTH cl)])
                      (words_of_bytes False
                        (PAD_RIGHT (n2w 0) cline_size
                          (FLAT (MAP (SNOC (n2w 0)) (MAP (MAP (n2w ∘ ORD) ∘ explode) cl))))))
                    [n2w 0])
                  [n2w (LENGTH stdin)])
                (words_of_bytes False (PAD_RIGHT (n2w 0) stdin_size (MAP (n2w ∘ ORD) stdin))))
              (REPLICATE ((8 + 4 + output_buffer_size + 4) / 4) (n2w 0)))
            ag32_ffi_code)
          (REPLICATE (heap_size / 4) (n2w 0)))
        (ag32_ffi_jumps ffis))
      (words_of_bytes False code))
    (MAP n2w data)

/- HOL4: ∀code data ffis cl stdin k.
    init_memory code data ffis (cl,stdin) k =
    get_byte k (init_memory_words code data ffis cl stdin)❲w2n (byte_align k) DIV 4❳ F -/
def init_memory : List (word (Fin 8)) → List Nat → List mlstring → List mlstring × List char → word (Fin 32) → word (Fin 8)
  | code, data, ffis, (cl, stdin), k =>
    get_byte k (EL (w2n (byte_align k) / 4) (init_memory_words code data ffis cl stdin)) False

end ag32_memory
