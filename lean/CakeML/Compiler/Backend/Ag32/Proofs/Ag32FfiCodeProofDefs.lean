import CakeML.Prelude.M22Library
import CakeML.Prelude.TailrecLibrary
import CakeML.Compiler.Backend.Ag32.Proofs.Ag32ProgDefs
import CakeML.Compiler.Backend.Ag32.Ag32MemoryDefs
import CakeML.Compiler.Encoders.Ag32.Ag32
import CakeML.Basis.Marshalling
import CakeML.Compiler.Encoders.Asm.Asm
import CakeML.Misc.Misc
import CakeML.Basis.Pure.Mlstring
import CakeML.Compiler.Encoders.Ag32.Ag32Target
import CakeML.Compiler.Encoders.Asm.AsmProps
import CakeML.Compiler.Encoders.Asm.AsmSem
import CakeML.Semantics.Ffi.Ffi

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace ag32_ffi_codeProof
open HOL
open ag32 (ag32_state dfn'JumpIfNotZero dfn'JumpIfZero dfn'LoadConstant dfn'LoadMEMByte dfn'Normal dfn'Shift dfn'StoreMEMByte funcT instruction reg_immT shiftT)
open ag32_memory (FFI_codes ag32_ffi_fail_code ag32_ffi_get_arg_length_loop_code ffi_code_start_offset startup_code_size)
open ag32_prog (mem_unchanged)
open ffi (ExtCall SharedMem ffiname shmem_op)
open mlstring (implode mlstring)

/- HOL4: extcalls NONE = [] ∧ extcalls (SOME []) = [] ∧ (∀xs n. extcalls (SOME (ExtCall n::xs)) = n::extcalls (SOME xs)) ∧
  ∀xs v4. extcalls (SOME (SharedMem v4::xs)) = extcalls (SOME xs) -/
def extcalls : Option (List ffiname) → List mlstring
  | none => []
  | some [] => []
  | some (ExtCall n :: xs) => n :: extcalls (some xs)
  | some (SharedMem v4 :: xs) => extcalls (some xs)

/- HOL4: ag32_ffi_get_arg_length_loop1_code = GENLIST (λi. ag32_ffi_get_arg_length_loop_code❲i + 2❳) 4 -/
def ag32_ffi_get_arg_length_loop1_code : List instruction :=
  GENLIST (fun i => EL (i + 2) ag32_ffi_get_arg_length_loop_code) 4

/- HOL4: (∀mem a. has_n_args mem a 0 ⇔ T) ∧
  ∀mem a n.
    has_n_args mem a (SUC n) ⇔
    ∃off. mem (a + n2w off) = 0w ∧ (∀i. i < off ⇒ mem (a + n2w i) ≠ 0w) ∧ has_n_args mem (a + n2w off + 1w) n -/
def has_n_args : (word (Fin 32) → word (Fin 8)) → word (Fin 32) → Nat → Prop
  | mem, a, 0 => True
  | mem, a, Nat.succ n =>
    ∃ off,
      mem (word_add a (n2w off)) = n2w 0 ∧
        (∀ (i : Nat), i < off → ¬mem (word_add a (n2w i)) = n2w 0) ∧
          has_n_args mem (word_add (word_add a (n2w off)) (n2w 1)) n

/- HOL4: ag32_ffi_get_arg_length_store_decomp (s,md) =
  (let
     s = dfn'Normal (fDec,4w,Reg 4w,Imm 1w) s;
     s = dfn'StoreMEMByte (Reg 4w,Reg 3w) s;
     s = dfn'Shift (shiftLR,4w,Reg 4w,Imm 8w) s;
     s = dfn'Normal (fInc,3w,Reg 3w,Imm 1w) s;
     s = dfn'StoreMEMByte (Reg 4w,Reg 3w) s
   in
     (s,md)) -/
def ag32_ffi_get_arg_length_store_decomp : ag32_state × (word (Fin 32) → Prop) → ag32_state × (word (Fin 32) → Prop)
  | (s, md) =>
    let s := dfn'Normal (funcT.fDec, n2w 4, reg_immT.Reg (n2w 4), reg_immT.Imm (n2w 1)) s;
    let s := dfn'StoreMEMByte (reg_immT.Reg (n2w 4), reg_immT.Reg (n2w 3)) s;
    let s := dfn'Shift (shiftT.shiftLR, n2w 4, reg_immT.Reg (n2w 4), reg_immT.Imm (n2w 8)) s;
    let s := dfn'Normal (funcT.fInc, n2w 3, reg_immT.Reg (n2w 3), reg_immT.Imm (n2w 1)) s;
    let s := dfn'StoreMEMByte (reg_immT.Reg (n2w 4), reg_immT.Reg (n2w 3)) s;
    (s, md)

/- HOL4: ag32_ffi_get_arg_setup_decomp (s,md) =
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
     (s,md)) -/
def ag32_ffi_get_arg_setup_decomp : ag32_state × (word (Fin 32) → Prop) → ag32_state × (word (Fin 32) → Prop)
  | (s, md) =>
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
    (s, md)

/- HOL4: ag32_ffi_get_arg_find_decomp1 s =
  (let
     s = dfn'LoadMEMByte (8w,Reg 5w) s;
     s = dfn'Normal (fInc,5w,Reg 5w,Imm 1w) s
   in
     if s.R 8w = 0w then (let s = dfn'JumpIfNotZero (fSnd,Imm 56w,Imm 0w,Reg 8w) s in s)
     else (let s = dfn'JumpIfNotZero (fSnd,Imm 56w,Imm 0w,Reg 8w) s in ag32_ffi_get_arg_find_decomp1 s)) -/
/-- `SHORT_TAILREC` unfolds one step of the loop. -/
theorem Aux.ag32_ffi_short_tailrec_eqn {α β : Type} [Nonempty α] [Nonempty β] (f : α → Sum α β × Prop) (x : α) :
    tailrec.SHORT_TAILREC f x = if HOL.ISL (f x).1 then tailrec.SHORT_TAILREC f (HOL.OUTL (f x).1) else HOL.OUTR (f x).1 := by
  unfold tailrec.SHORT_TAILREC tailrec.TAILREC
  have h := (HOL.Aux.whileModel α).step (fun x => HOL.ISL (f x).1) (fun x => HOL.OUTL (f x).1) x
  change HOL.WHILE (fun x => HOL.ISL (f x).1) (fun x => HOL.OUTL (f x).1) x = _ at h
  rw [h]
  split <;> rfl

/-- `SHORT_TAILREC_PRE` unfolds one step of the loop. -/
theorem Aux.ag32_ffi_short_tailrec_pre_eqn {α β : Type} [Nonempty α] (f : α → Sum α β × Prop) (x : α) :
    tailrec.SHORT_TAILREC_PRE f x = ((f x).2 ∧ (HOL.ISL (f x).1 → tailrec.SHORT_TAILREC_PRE f (HOL.OUTL (f x).1))) := by
  unfold tailrec.SHORT_TAILREC_PRE tailrec.TAILREC_PRE
  apply propext
  constructor
  · rintro ⟨hp, n, hn⟩
    refine ⟨hp 0 (fun m hm => absurd hm (Nat.not_lt_zero m)), fun hl => ⟨fun k hk => ?_, ?_⟩⟩
    · exact hp (k+1) (fun m hm => by
        cases m with
        | zero => exact hl
        | succ m => exact hk m (by omega))
    · cases n with
      | zero => exact absurd hl hn
      | succ n => exact ⟨n, hn⟩
  · rintro ⟨h0, h⟩
    refine ⟨fun k hk => ?_, ?_⟩
    · cases k with
      | zero => exact h0
      | succ k =>
        have hl : HOL.ISL (f x).1 := hk 0 (Nat.succ_pos k)
        exact (h hl).1 k (fun m hm => hk (m+1) (by omega))
    · by_cases hl : HOL.ISL (f x).1
      · obtain ⟨n, hn⟩ := (h hl).2
        exact ⟨n+1, hn⟩
      · exact ⟨0, hl⟩

def ag32_ffi_get_arg_find_decomp1.step (s : ag32_state) : Sum ag32_state ag32_state × Prop :=
  let s := dfn'LoadMEMByte (n2w 8, reg_immT.Reg (n2w 5)) s;
  let s := dfn'Normal (funcT.fInc, n2w 5, reg_immT.Reg (n2w 5), reg_immT.Imm (n2w 1)) s;
  if s.R (n2w 8) = n2w 0 then
    (let s := dfn'JumpIfNotZero (funcT.fSnd, reg_immT.Imm (n2w 56), reg_immT.Imm (n2w 0), reg_immT.Reg (n2w 8)) s;
    (Sum.inr s, True))
  else
    (let s := dfn'JumpIfNotZero (funcT.fSnd, reg_immT.Imm (n2w 56), reg_immT.Imm (n2w 0), reg_immT.Reg (n2w 8)) s;
    (Sum.inl s, True))

def ag32_ffi_get_arg_find_decomp1 : ag32_state → ag32_state :=
  tailrec.SHORT_TAILREC ag32_ffi_get_arg_find_decomp1.step

/- HOL4: ag32_ffi_get_arg_find_decomp (s,md) =
  if s.R 6w = 0w then (let s = dfn'JumpIfZero (fSnd,Imm 24w,Imm 0w,Reg 6w) s in (s,md))
  else
    (let
       s = dfn'JumpIfZero (fSnd,Imm 24w,Imm 0w,Reg 6w) s;
       s = ag32_ffi_get_arg_find_decomp1 s;
       s = dfn'Normal (fDec,6w,Reg 6w,Imm 1w) s;
       s = dfn'JumpIfZero (fSnd,Imm 44w,Imm 0w,Imm 0w) s
     in
       ag32_ffi_get_arg_find_decomp (s,md)) -/
def ag32_ffi_get_arg_find_decomp.step : ag32_state × (word (Fin 32) → Prop) → Sum (ag32_state × (word (Fin 32) → Prop)) (ag32_state × (word (Fin 32) → Prop)) × Prop
  | (s, md) =>
    if s.R (n2w 6) = n2w 0 then
      (let s := dfn'JumpIfZero (funcT.fSnd, reg_immT.Imm (n2w 24), reg_immT.Imm (n2w 0), reg_immT.Reg (n2w 6)) s;
      (Sum.inr (s, md), True))
    else
      (let s := dfn'JumpIfZero (funcT.fSnd, reg_immT.Imm (n2w 24), reg_immT.Imm (n2w 0), reg_immT.Reg (n2w 6)) s;
      let cond := True ∧ tailrec.SHORT_TAILREC_PRE ag32_ffi_get_arg_find_decomp1.step s;
      let s := ag32_ffi_get_arg_find_decomp1 s;
      let s := dfn'Normal (funcT.fDec, n2w 6, reg_immT.Reg (n2w 6), reg_immT.Imm (n2w 1)) s;
      let s := dfn'JumpIfZero (funcT.fSnd, reg_immT.Imm (n2w 44), reg_immT.Imm (n2w 0), reg_immT.Imm (n2w 0)) s;
      (Sum.inl (s, md), cond))

def ag32_ffi_get_arg_find_decomp : ag32_state × (word (Fin 32) → Prop) → ag32_state × (word (Fin 32) → Prop) :=
  tailrec.SHORT_TAILREC ag32_ffi_get_arg_find_decomp.step

/- HOL4: ag32_ffi_get_arg_store_decomp (s,md) =
  (let
     s = dfn'LoadMEMByte (8w,Reg 5w) s
   in
     if s.R 8w = 0w then (let s = dfn'JumpIfZero (fSnd,Imm 20w,Imm 0w,Reg 8w) s in (s,md))
     else
       (let
          s = dfn'JumpIfZero (fSnd,Imm 20w,Imm 0w,Reg 8w) s;
          s = dfn'StoreMEMByte (Reg 8w,Reg 3w) s;
          s = dfn'Normal (fInc,3w,Reg 3w,Imm 1w) s;
          s = dfn'Normal (fInc,5w,Reg 5w,Imm 1w) s;
          s = dfn'JumpIfZero (fSnd,Imm 44w,Imm 0w,Imm 0w) s
        in
          ag32_ffi_get_arg_store_decomp (s,md))) -/
def ag32_ffi_get_arg_store_decomp.step : ag32_state × (word (Fin 32) → Prop) → Sum (ag32_state × (word (Fin 32) → Prop)) (ag32_state × (word (Fin 32) → Prop)) × Prop
  | (s, md) =>
    let s := dfn'LoadMEMByte (n2w 8, reg_immT.Reg (n2w 5)) s;
    if s.R (n2w 8) = n2w 0 then
      (let s := dfn'JumpIfZero (funcT.fSnd, reg_immT.Imm (n2w 20), reg_immT.Imm (n2w 0), reg_immT.Reg (n2w 8)) s;
      (Sum.inr (s, md), True))
    else
      (let s := dfn'JumpIfZero (funcT.fSnd, reg_immT.Imm (n2w 20), reg_immT.Imm (n2w 0), reg_immT.Reg (n2w 8)) s;
      let cond := True ∧ ag32_prog.mem_unchanged md (dfn'StoreMEMByte (reg_immT.Reg (n2w 8), reg_immT.Reg (n2w 3)) s).MEM s.MEM;
      let s := dfn'StoreMEMByte (reg_immT.Reg (n2w 8), reg_immT.Reg (n2w 3)) s;
      let s := dfn'Normal (funcT.fInc, n2w 3, reg_immT.Reg (n2w 3), reg_immT.Imm (n2w 1)) s;
      let s := dfn'Normal (funcT.fInc, n2w 5, reg_immT.Reg (n2w 5), reg_immT.Imm (n2w 1)) s;
      let s := dfn'JumpIfZero (funcT.fSnd, reg_immT.Imm (n2w 44), reg_immT.Imm (n2w 0), reg_immT.Imm (n2w 0)) s;
      (Sum.inl (s, md), cond))

def ag32_ffi_get_arg_store_decomp : ag32_state × (word (Fin 32) → Prop) → ag32_state × (word (Fin 32) → Prop) :=
  tailrec.SHORT_TAILREC ag32_ffi_get_arg_store_decomp.step

/- HOL4: ag32_ffi_get_arg_find_decomp1_pre s ⇔
  (let
     s = dfn'LoadMEMByte (8w,Reg 5w) s;
     s = dfn'Normal (fInc,5w,Reg 5w,Imm 1w) s
   in
     if s.R 8w = 0w then (let s = dfn'JumpIfNotZero (fSnd,Imm 56w,Imm 0w,Reg 8w) s in T)
     else (let s = dfn'JumpIfNotZero (fSnd,Imm 56w,Imm 0w,Reg 8w) s in ag32_ffi_get_arg_find_decomp1_pre s)) -/
def ag32_ffi_get_arg_find_decomp1_pre : ag32_state → Prop :=
  tailrec.SHORT_TAILREC_PRE ag32_ffi_get_arg_find_decomp1.step

/- HOL4: ag32_ffi_get_arg_find_decomp_pre (s,md) ⇔
  if s.R 6w = 0w then (let s = dfn'JumpIfZero (fSnd,Imm 24w,Imm 0w,Reg 6w) s in T)
  else
    (let
       s = dfn'JumpIfZero (fSnd,Imm 24w,Imm 0w,Reg 6w) s;
       cond = ag32_ffi_get_arg_find_decomp1_pre s;
       s = ag32_ffi_get_arg_find_decomp1 s;
       s = dfn'Normal (fDec,6w,Reg 6w,Imm 1w) s;
       s = dfn'JumpIfZero (fSnd,Imm 44w,Imm 0w,Imm 0w) s
     in
       ag32_ffi_get_arg_find_decomp_pre (s,md) ∧ cond) -/
def ag32_ffi_get_arg_find_decomp_pre : ag32_state × (word (Fin 32) → Prop) → Prop :=
  tailrec.SHORT_TAILREC_PRE ag32_ffi_get_arg_find_decomp.step

/- HOL4: ag32_ffi_get_arg_store_decomp_pre (s,md) ⇔
  (let
     s = dfn'LoadMEMByte (8w,Reg 5w) s
   in
     if s.R 8w = 0w then (let s = dfn'JumpIfZero (fSnd,Imm 20w,Imm 0w,Reg 8w) s in T)
     else
       (let
          s = dfn'JumpIfZero (fSnd,Imm 20w,Imm 0w,Reg 8w) s;
          cond = mem_unchanged md (dfn'StoreMEMByte (Reg 8w,Reg 3w) s).MEM s.MEM;
          s = dfn'StoreMEMByte (Reg 8w,Reg 3w) s;
          s = dfn'Normal (fInc,3w,Reg 3w,Imm 1w) s;
          s = dfn'Normal (fInc,5w,Reg 5w,Imm 1w) s;
          s = dfn'JumpIfZero (fSnd,Imm 44w,Imm 0w,Imm 0w) s
        in
          ag32_ffi_get_arg_store_decomp_pre (s,md) ∧ cond)) -/
def ag32_ffi_get_arg_store_decomp_pre : ag32_state × (word (Fin 32) → Prop) → Prop :=
  tailrec.SHORT_TAILREC_PRE ag32_ffi_get_arg_store_decomp.step

/- HOL4: ag32_ffi_open_in_fail_code = ag32_ffi_fail_code «open_in» -/
def ag32_ffi_open_in_fail_code : List instruction := ag32_ffi_fail_code (implode (lit "open_in"))

/- HOL4: ag32_ffi_open_out_fail_code = ag32_ffi_fail_code «open_out» -/
def ag32_ffi_open_out_fail_code : List instruction := ag32_ffi_fail_code (implode (lit "open_out"))

/- HOL4: ag32_ffi_close_fail_code = ag32_ffi_fail_code «close» -/
def ag32_ffi_close_fail_code : List instruction := ag32_ffi_fail_code (implode (lit "close"))

end ag32_ffi_codeProof
