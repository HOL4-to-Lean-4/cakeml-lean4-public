import CakeML.Compiler.Backend.LabToTarget
import CakeML.Compiler.Backend.Semantics.WordSem
import CakeML.Compiler.Encoders.Asm.AsmProps
import CakeML.Prelude.M16Library

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace targetSem
open HOL
open asm (Addr Inst Load Load16 Load32 Load8 Mem Store Store16 Store32 Store8 addr asm asm_config inst memop)
open asmProps (interference_ok target_state_rel)
open asmSem (asm_state)
open ffi (Diverge ExtCall FFI_outcome Fail MappedRead MappedWrite Resource_limit_hit SharedMem Success Terminate behaviour call_FFI ffi_result ffi_state ffiname final_event io_event outcome shmem_op)
open lab_to_target (ffi_offset shmem_info_num)
open misc (asm_write_bytearray bytes_in_mem bytes_in_memory find_index read_bytearray shift_seq word_list word_list_exists)
open mlstring (implode mlstring)
open set_sep (STAR fun2set)
open wordSem (Word word_loc)

/- HOL4: ∀oracle x. apply_oracle oracle x = (oracle 0 x,shift_seq 1 oracle) -/
def apply_oracle {α β : Type} (oracle : Nat → β → α) (x : β) : α × (Nat → β → α) :=
  (oracle 0 x, shift_seq 1 oracle)

/- HOL4: ∀c pc m md.
    encoded_bytes_in_mem c pc m md ⇔
    ∃i k.
      k * 2 ** c.code_alignment < LENGTH (c.encode i) ∧
      bytes_in_memory pc (DROP (k * 2 ** c.code_alignment) (c.encode i)) m md -/
def encoded_bytes_in_mem {α : Type} (c : asm_config) (pc : word α) (m : word α → word (Fin 8)) (md : word α → Prop) : Prop :=
  ∃ i k,
    k * 2 ^ asm_config.code_alignment c < LENGTH (asm_config.encode c i) ∧
      bytes_in_memory pc (DROP (k * 2 ^ asm_config.code_alignment c) (asm_config.encode c i)) m md

structure machine_config (α β γ : Type) where
  prog_addresses : word α → Prop
  shared_addresses : word α → Prop
  ffi_entry_pcs : List (word α)
  ffi_names : List ffiname
  ptr_reg : Nat
  len_reg : Nat
  ptr2_reg : Nat
  len2_reg : Nat
  ffi_interfer : Nat → Nat × List (word (Fin 8)) × β → β
  callee_saved_regs : List Nat
  next_interfer : Nat → β → β
  halt_pc : word α
  install_pc : word α
  install_interfer : Nat → List (word (Fin 8)) × β → β
  target : asmProps.target α β γ
  mmio_info : List (Nat × word (Fin 8) × addr × Nat × word α)
  deriving Inhabited

/- HOL4: ∀mc ptr_reg len_reg ms.
    read_ffi_bytearray mc ptr_reg len_reg ms =
    read_bytearray (mc.target.get_reg ms ptr_reg) (w2n (mc.target.get_reg ms len_reg))
      (λa. if a ∈ mc.prog_addresses then SOME (mc.target.get_byte ms a) else NONE) -/
def read_ffi_bytearray {α β γ : Type} (mc : machine_config α β γ) (ptr_reg : Nat) (len_reg : Nat) (ms : β) : Option (List (word (Fin 8))) :=
  read_bytearray (asmProps.target.get_reg (machine_config.target mc) ms ptr_reg)
    (w2n (asmProps.target.get_reg (machine_config.target mc) ms len_reg)) fun a =>
    if IN a (machine_config.prog_addresses mc) then some (asmProps.target.get_byte (machine_config.target mc) ms a)
    else none

/- HOL4: ∀mc ms.
    read_ffi_bytearrays mc ms =
    (read_ffi_bytearray mc mc.ptr_reg mc.len_reg ms,read_ffi_bytearray mc mc.ptr2_reg mc.len2_reg ms) -/
def read_ffi_bytearrays {α β γ : Type} (mc : machine_config α β γ) (ms : β) : Option (List (word (Fin 8))) × Option (List (word (Fin 8))) :=
  (read_ffi_bytearray mc (machine_config.ptr_reg mc) (machine_config.len_reg mc) ms,
    read_ffi_bytearray mc (machine_config.ptr2_reg mc) (machine_config.len2_reg mc) ms)

/- HOL4: ∀pc nb ad r pc' t ms md.
    is_valid_mapped_read pc nb ad r pc' t ms md ⇔
    if nb = 1w then bytes_in_memory pc (t.config.encode (Inst (Mem Load8 r ad))) (t.get_byte ms) md
    else if nb = 0w then bytes_in_memory pc (t.config.encode (Inst (Mem Load r ad))) (t.get_byte ms) md
    else if nb = 2w then bytes_in_memory pc (t.config.encode (Inst (Mem Load16 r ad))) (t.get_byte ms) md
    else if nb = 4w then bytes_in_memory pc (t.config.encode (Inst (Mem Load32 r ad))) (t.get_byte ms) md
    else F -/
def is_valid_mapped_read {α γ δ : Type} (pc : word α) (nb : word (Fin 8)) (ad : addr) (r : Nat) (pc' : β) (t : asmProps.target α γ δ) (ms : γ) (md : word α → Prop) : Prop :=
  if nb = n2w 1 then
    bytes_in_memory pc (asm_config.encode (asmProps.target.config t) (Inst (Mem Load8 r ad)))
      (asmProps.target.get_byte t ms) md
  else
    if nb = n2w 0 then
      bytes_in_memory pc (asm_config.encode (asmProps.target.config t) (Inst (Mem Load r ad)))
        (asmProps.target.get_byte t ms) md
    else
      if nb = n2w 2 then
        bytes_in_memory pc (asm_config.encode (asmProps.target.config t) (Inst (Mem Load16 r ad)))
          (asmProps.target.get_byte t ms) md
      else
        if nb = n2w 4 then
          bytes_in_memory pc (asm_config.encode (asmProps.target.config t) (Inst (Mem Load32 r ad)))
            (asmProps.target.get_byte t ms) md
        else False

/- HOL4: ∀pc nb ad r pc' t ms md.
    is_valid_mapped_write pc nb ad r pc' t ms md ⇔
    if nb = 1w then bytes_in_memory pc (t.config.encode (Inst (Mem Store8 r ad))) (t.get_byte ms) md
    else if nb = 0w then bytes_in_memory pc (t.config.encode (Inst (Mem Store r ad))) (t.get_byte ms) md
    else if nb = 2w then bytes_in_memory pc (t.config.encode (Inst (Mem Store16 r ad))) (t.get_byte ms) md
    else if nb = 4w then bytes_in_memory pc (t.config.encode (Inst (Mem Store32 r ad))) (t.get_byte ms) md
    else F -/
def is_valid_mapped_write {α γ δ : Type} (pc : word α) (nb : word (Fin 8)) (ad : addr) (r : Nat) (pc' : β) (t : asmProps.target α γ δ) (ms : γ) (md : word α → Prop) : Prop :=
  if nb = n2w 1 then
    bytes_in_memory pc (asm_config.encode (asmProps.target.config t) (Inst (Mem Store8 r ad)))
      (asmProps.target.get_byte t ms) md
  else
    if nb = n2w 0 then
      bytes_in_memory pc (asm_config.encode (asmProps.target.config t) (Inst (Mem Store r ad)))
        (asmProps.target.get_byte t ms) md
    else
      if nb = n2w 2 then
        bytes_in_memory pc (asm_config.encode (asmProps.target.config t) (Inst (Mem Store16 r ad)))
          (asmProps.target.get_byte t ms) md
      else
        if nb = n2w 4 then
          bytes_in_memory pc (asm_config.encode (asmProps.target.config t) (Inst (Mem Store32 r ad)))
            (asmProps.target.get_byte t ms) md
        else False

inductive machine_result where
  | Halt (_ : outcome)
  | Error
  | TimeOut
  deriving Inhabited

/- HOL4: ∀ms mc k ffi.
    evaluate mc ffi k ms =
    if k = 0 then (TimeOut,ms,ffi)
    else if mc.target.get_pc ms ∈ mc.prog_addresses DIFF set mc.ffi_entry_pcs then
      if encoded_bytes_in_mem mc.target.config (mc.target.get_pc ms) (mc.target.get_byte ms) mc.prog_addresses then
        (let
           ms1 = mc.target.next ms;
           (ms2,new_oracle) = apply_oracle mc.next_interfer ms1;
           mc' = mc with next_interfer := new_oracle
         in
           if
             EVERY mc'.target.state_ok [ms; ms1; ms2] ∧
             ∀x. x ∉ mc'.prog_addresses ⇒ mc'.target.get_byte ms1 x = mc'.target.get_byte ms x
           then
             evaluate mc' ffi (k − 1) ms2
           else (Error,ms,ffi))
      else (Error,ms,ffi)
    else if mc.target.get_pc ms = mc.halt_pc then
      (if mc.target.get_reg ms mc.ptr_reg = 0w then Halt Success else Halt Resource_limit_hit,ms,ffi)
    else if mc.target.get_pc ms = mc.install_pc then
      case read_ffi_bytearray mc mc.ptr_reg mc.len_reg ms of
        NONE => (Error,ms,ffi)
      | SOME bytes =>
        (let
           (ms1,new_oracle) = apply_oracle mc.install_interfer (bytes,ms);
           mc' = mc with install_interfer := new_oracle
         in
           evaluate mc' ffi (k − 1) ms1)
    else
      case find_index (mc.target.get_pc ms) mc.ffi_entry_pcs 0 of
        NONE => (Error,ms,ffi)
      | SOME ffi_index =>
        case mc.ffi_names❲ffi_index❳ of
          ExtCall v1 =>
            (case ALOOKUP mc.mmio_info ffi_index of
               NONE =>
                 (case read_ffi_bytearrays mc ms of
                    (NONE,v3) => (Error,ms,ffi)
                  | (SOME bytes,NONE) => (Error,ms,ffi)
                  | (SOME bytes,SOME bytes2) =>
                    case call_FFI ffi mc.ffi_names❲ffi_index❳ bytes bytes2 of
                      FFI_return new_ffi new_bytes =>
                        (let
                           (ms1,new_oracle) = apply_oracle mc.ffi_interfer (ffi_index,new_bytes,ms);
                           mc' = mc with ffi_interfer := new_oracle
                         in
                           evaluate mc' new_ffi (k − 1) ms1)
                    | FFI_final outcome => (Halt (FFI_outcome outcome),ms,ffi))
             | SOME v => (Error,ms,ffi))
        | SharedMem op =>
          case ALOOKUP mc.mmio_info ffi_index of
            NONE => (Error,ms,ffi)
          | SOME (nb,a,reg,pc') =>
            case op of
              MappedRead =>
                (case a of
                   Addr r off =>
                     (let
                        ad = mc.target.get_reg ms r + i2w off
                      in
                        if
                          (if nb = 0w then w2n ad MOD (dimindex (:β) DIV 8) = 0 else T) ∧ ad ∈ mc.shared_addresses ∧
                          is_valid_mapped_read (mc.target.get_pc ms) nb a reg pc' mc.target ms mc.prog_addresses
                        then
                          case call_FFI ffi mc.ffi_names❲ffi_index❳ [nb] (word_to_bytes ad F) of
                            FFI_return new_ffi new_bytes =>
                              (let
                                 (ms1,new_oracle) = apply_oracle mc.ffi_interfer (ffi_index,new_bytes,ms);
                                 mc' = mc with ffi_interfer := new_oracle
                               in
                                 evaluate mc' new_ffi (k − 1) ms1)
                          | FFI_final outcome => (Halt (FFI_outcome outcome),ms,ffi)
                        else (Error,ms,ffi)))
            | MappedWrite =>
              case a of
                Addr r off =>
                  (let
                     ad = mc.target.get_reg ms r + i2w off
                   in
                     if
                       (if nb = 0w then w2n ad MOD (dimindex (:β) DIV 8) = 0 else T) ∧ ad ∈ mc.shared_addresses ∧
                       is_valid_mapped_write (mc.target.get_pc ms) nb a reg pc' mc.target ms mc.prog_addresses
                     then
                       case
                         call_FFI ffi mc.ffi_names❲ffi_index❳ [nb]
                           ((let
                               w = mc.target.get_reg ms reg
                             in
                               if nb = 0w then word_to_bytes w F else word_to_bytes_aux (w2n nb) w F) ++
                            word_to_bytes ad F)
                       of
                         FFI_return new_ffi new_bytes =>
                           (let
                              (ms1,new_oracle) = apply_oracle mc.ffi_interfer (ffi_index,new_bytes,ms);
                              mc' = mc with ffi_interfer := new_oracle
                            in
                              evaluate mc' new_ffi (k − 1) ms1)
                       | FFI_final outcome => (Halt (FFI_outcome outcome),ms,ffi)
                     else (Error,ms,ffi)) -/
def evaluate {α β γ ffiT : Type} (mc : machine_config β α γ) (ffi : ffi_state ffiT) (k : Nat) (ms : α) : machine_result × α × ffi_state ffiT :=
  if k = 0 then (machine_result.TimeOut, ms, ffi)
  else
    if
        IN (asmProps.target.get_pc (machine_config.target mc) ms)
          (DIFF (machine_config.prog_addresses mc) (LIST_TO_SET (machine_config.ffi_entry_pcs mc))) then
      if
          encoded_bytes_in_mem (asmProps.target.config (machine_config.target mc))
            (asmProps.target.get_pc (machine_config.target mc) ms)
            (asmProps.target.get_byte (machine_config.target mc) ms) (machine_config.prog_addresses mc) then
        let ms1 := asmProps.target.next (machine_config.target mc) ms;
        let (ms2, new_oracle) := apply_oracle (machine_config.next_interfer mc) ms1;
        let mc' := { mc with next_interfer := new_oracle };
        if
            EVERY (asmProps.target.state_ok (machine_config.target mc')) [ms, ms1, ms2] ∧
              ∀ (x : word β),
                ¬IN x (machine_config.prog_addresses mc') →
                  asmProps.target.get_byte (machine_config.target mc') ms1 x =
                    asmProps.target.get_byte (machine_config.target mc') ms x then
          evaluate mc' ffi (k - 1) ms2
        else (machine_result.Error, ms, ffi)
      else (machine_result.Error, ms, ffi)
    else
      if asmProps.target.get_pc (machine_config.target mc) ms = machine_config.halt_pc mc then
        (if asmProps.target.get_reg (machine_config.target mc) ms (machine_config.ptr_reg mc) = n2w 0 then
            machine_result.Halt Success
          else machine_result.Halt Resource_limit_hit,
          ms, ffi)
      else
        if asmProps.target.get_pc (machine_config.target mc) ms = machine_config.install_pc mc then
          match read_ffi_bytearray mc (machine_config.ptr_reg mc) (machine_config.len_reg mc) ms with
          | none => (machine_result.Error, ms, ffi)
          | some bytes =>
            let (ms1, new_oracle) := apply_oracle (machine_config.install_interfer mc) (bytes, ms);
            let mc' := { mc with install_interfer := new_oracle };
            evaluate mc' ffi (k - 1) ms1
        else
          match
            find_index (asmProps.target.get_pc (machine_config.target mc) ms) (machine_config.ffi_entry_pcs mc) 0 with
          | none => (machine_result.Error, ms, ffi)
          | some ffi_index =>
            match EL ffi_index (machine_config.ffi_names mc) with
            | .ExtCall _ =>
              (match ALOOKUP (machine_config.mmio_info mc) ffi_index with
              | none =>
                (match read_ffi_bytearrays mc ms with
                | (v2, v3) =>
                  match v2 with
                  | none => (machine_result.Error, ms, ffi)
                  | some bytes =>
                    match v3 with
                    | none => (machine_result.Error, ms, ffi)
                    | some bytes2 =>
                      match call_FFI ffi (EL ffi_index (machine_config.ffi_names mc)) bytes bytes2 with
                      | .FFI_return new_ffi new_bytes =>
                        let (ms1, new_oracle) :=
                          apply_oracle (machine_config.ffi_interfer mc) (ffi_index, new_bytes, ms);
                        let mc' := { mc with ffi_interfer := new_oracle };
                        evaluate mc' new_ffi (k - 1) ms1
                      | .FFI_final outcome => (machine_result.Halt (FFI_outcome outcome), ms, ffi))
              | some _ => (machine_result.Error, ms, ffi))
            | .SharedMem op =>
              match ALOOKUP (machine_config.mmio_info mc) ffi_index with
              | none => (machine_result.Error, ms, ffi)
              | some v =>
                match v with
                | (nb, v2) =>
                  match v2 with
                  | (a, v4) =>
                    match v4 with
                    | (reg, pc') =>
                      match op with
                      | .MappedRead =>
                        (match a with
                        | .Addr r off =>
                          let ad := word_add (asmProps.target.get_reg (machine_config.target mc) ms r) (i2w off);
                          if
                              (if nb = n2w 0 then w2n ad % (dimindex β / 8) = 0 else True) ∧
                                IN ad (machine_config.shared_addresses mc) ∧
                                  is_valid_mapped_read (asmProps.target.get_pc (machine_config.target mc) ms) nb a reg
                                    pc' (machine_config.target mc) ms (machine_config.prog_addresses mc) then
                            match
                              call_FFI ffi (EL ffi_index (machine_config.ffi_names mc)) [nb]
                                (word_to_bytes ad False) with
                            | .FFI_return new_ffi new_bytes =>
                              let (ms1, new_oracle) :=
                                apply_oracle (machine_config.ffi_interfer mc) (ffi_index, new_bytes, ms);
                              let mc' := { mc with ffi_interfer := new_oracle };
                              evaluate mc' new_ffi (k - 1) ms1
                            | .FFI_final outcome => (machine_result.Halt (FFI_outcome outcome), ms, ffi)
                          else (machine_result.Error, ms, ffi))
                      | .MappedWrite =>
                        match a with
                        | .Addr r off =>
                          let ad := word_add (asmProps.target.get_reg (machine_config.target mc) ms r) (i2w off);
                          if
                              (if nb = n2w 0 then w2n ad % (dimindex β / 8) = 0 else True) ∧
                                IN ad (machine_config.shared_addresses mc) ∧
                                  is_valid_mapped_write (asmProps.target.get_pc (machine_config.target mc) ms) nb a reg
                                    pc' (machine_config.target mc) ms (machine_config.prog_addresses mc) then
                            match
                              call_FFI ffi (EL ffi_index (machine_config.ffi_names mc)) [nb]
                                (APPEND
                                  (let w := asmProps.target.get_reg (machine_config.target mc) ms reg;
                                  if nb = n2w 0 then word_to_bytes w False else word_to_bytes_aux (w2n nb) w False)
                                  (word_to_bytes ad False)) with
                            | .FFI_return new_ffi new_bytes =>
                              let (ms1, new_oracle) :=
                                apply_oracle (machine_config.ffi_interfer mc) (ffi_index, new_bytes, ms);
                              let mc' := { mc with ffi_interfer := new_oracle };
                              evaluate mc' new_ffi (k - 1) ms1
                            | .FFI_final outcome => (machine_result.Halt (FFI_outcome outcome), ms, ffi)
                          else (machine_result.Error, ms, ffi)

/- HOL4: (∀mc st ms t io_list.
     machine_sem mc st ms (Terminate t io_list) ⇔
     ∃k ms' st'. evaluate mc st k ms = (Halt t,ms',st') ∧ st'.io_events = io_list) ∧
  (∀mc st ms io_trace.
     machine_sem mc st ms (Diverge io_trace) ⇔
     (∀k. ∃ms' st'. evaluate mc st k ms = (TimeOut,ms',st')) ∧
     lprefix_lub (IMAGE (λk. fromList (SND (SND (evaluate mc st k ms))).io_events) 𝕌(:num)) io_trace) ∧
  ∀mc st ms. machine_sem mc st ms Fail ⇔ ∃k. FST (evaluate mc st k ms) = Error -/
def machine_sem {α β γ δ : Type} : machine_config α β γ → ffi_state δ → β → behaviour → Prop
  | mc, st, ms, Terminate t io_list =>
    ∃ k ms' st', evaluate mc st k ms = (machine_result.Halt t, ms', st') ∧ ffi_state.io_events st' = io_list
  | mc, st, ms, Diverge io_trace =>
    (∀ (k : Nat), ∃ ms' st', evaluate mc st k ms = (machine_result.TimeOut, ms', st')) ∧
      lprefix_lub (IMAGE (fun k => llist.fromList (ffi_state.io_events (Prod.snd (Prod.snd (evaluate mc st k ms))))) UNIV)
        io_trace
  | mc, st, ms, Fail => ∃ k, Prod.fst (evaluate mc st k ms) = machine_result.Error

/- HOL4: ∀bytes mc ms.
    code_loaded bytes mc ms ⇔
    read_bytearray (mc.target.get_pc ms) (LENGTH bytes)
      (λa. if a ∈ mc.prog_addresses then SOME (mc.target.get_byte ms a) else NONE) = SOME bytes -/
def code_loaded {α β γ : Type} (bytes : List (word (Fin 8))) (mc : machine_config α β γ) (ms : β) : Prop :=
  (read_bytearray (asmProps.target.get_pc (machine_config.target mc) ms) (LENGTH bytes) fun a =>
      if IN a (machine_config.prog_addresses mc) then some (asmProps.target.get_byte (machine_config.target mc) ms a)
      else none) =
    some bytes

/- HOL4: ∀t mc_conf.
    target_configured t mc_conf ⇔
    ¬t.failed ∧ (t.be ⇔ mc_conf.target.config.big_endian) ∧ t.align = mc_conf.target.config.code_alignment ∧
    t.mem_domain = mc_conf.prog_addresses ∧ case mc_conf.target.config.link_reg of NONE => T | SOME r => t.lr = r -/
def target_configured {α β γ : Type} (t : asm_state α) (mc_conf : machine_config α β γ) : Prop :=
  ¬asm_state.failed t ∧
    asm_state.be t = asm_config.big_endian (asmProps.target.config (machine_config.target mc_conf)) ∧
      asm_state.align t = asm_config.code_alignment (asmProps.target.config (machine_config.target mc_conf)) ∧
        asm_state.mem_domain t = machine_config.prog_addresses mc_conf ∧
          match asm_config.link_reg (asmProps.target.config (machine_config.target mc_conf)) with
          | none => True
          | some r => asm_state.lr t = r

/- HOL4: (∀w f. get_reg_value NONE w f = w) ∧ ∀v v0 f. get_reg_value (SOME v) v0 f = f v -/
def get_reg_value {α β : Type} : Option β → α → (β → α) → α
  | none, w, f => w
  | some v, v0, f => f v

/- HOL4: ∀ffi_names.
    mmio_pcs_min_index ffi_names =
    some x.
      x ≤ LENGTH ffi_names ∧ (∀j. j < x ⇒ ∃s. ffi_names❲j❳ = ExtCall s) ∧
      ∀j. x ≤ j ∧ j < LENGTH ffi_names ⇒ ∃op. ffi_names❲j❳ = SharedMem op -/
def mmio_pcs_min_index (ffi_names : List ffiname) : Option Nat :=
  option_some fun x =>
    x ≤ LENGTH ffi_names ∧
      (∀ (j : Nat), j < x → ∃ s, EL j ffi_names = ExtCall s) ∧
        ∀ (j : Nat), x ≤ j ∧ j < LENGTH ffi_names → ∃ op, EL j ffi_names = SharedMem op

/- HOL4: ∀mc_conf pc.
    start_pc_ok mc_conf pc ⇔
    mc_conf.halt_pc ∉ mc_conf.prog_addresses ∧ mc_conf.install_pc ∉ mc_conf.prog_addresses ∧
    mc_conf.halt_pc ∉ mc_conf.shared_addresses ∧ mc_conf.install_pc ∉ mc_conf.shared_addresses ∧
    pc − n2w ffi_offset = mc_conf.halt_pc ∧ pc − n2w (2 * ffi_offset) = mc_conf.install_pc ∧ 1w && pc = 0w ∧
    ∃i. mmio_pcs_min_index mc_conf.ffi_names = SOME i ∧
        (∀index.
           index < i ⇒
           pc − n2w ((3 + index) * ffi_offset) ∉ mc_conf.prog_addresses ∧
           pc − n2w ((3 + index) * ffi_offset) ∉ mc_conf.shared_addresses ∧
           pc − n2w ((3 + index) * ffi_offset) ≠ mc_conf.halt_pc ∧
           pc − n2w ((3 + index) * ffi_offset) ≠ mc_conf.install_pc ∧
           find_index (pc − n2w ((3 + index) * ffi_offset)) mc_conf.ffi_entry_pcs 0 = SOME index) ∧
        (∀index.
           index < LENGTH mc_conf.ffi_names ∧ i ≤ index ⇒
           mc_conf.halt_pc ≠ mc_conf.ffi_entry_pcs❲index❳ ∧ mc_conf.install_pc ≠ mc_conf.ffi_entry_pcs❲index❳) ∧
        LENGTH mc_conf.ffi_names = LENGTH mc_conf.ffi_entry_pcs -/
def start_pc_ok {α β γ : Type} (mc_conf : machine_config α β γ) (pc : word α) : Prop :=
  ¬IN (machine_config.halt_pc mc_conf) (machine_config.prog_addresses mc_conf) ∧
    ¬IN (machine_config.install_pc mc_conf) (machine_config.prog_addresses mc_conf) ∧
      ¬IN (machine_config.halt_pc mc_conf) (machine_config.shared_addresses mc_conf) ∧
        ¬IN (machine_config.install_pc mc_conf) (machine_config.shared_addresses mc_conf) ∧
          word_sub pc (n2w ffi_offset) = machine_config.halt_pc mc_conf ∧
            word_sub pc (n2w (2 * ffi_offset)) = machine_config.install_pc mc_conf ∧
              word_and (n2w 1) pc = n2w 0 ∧
                ∃ i,
                  mmio_pcs_min_index (machine_config.ffi_names mc_conf) = some i ∧
                    (∀ (index : Nat),
                        index < i →
                          ¬IN (word_sub pc (n2w ((3 + index) * ffi_offset))) (machine_config.prog_addresses mc_conf) ∧
                            ¬IN (word_sub pc (n2w ((3 + index) * ffi_offset)))
                                  (machine_config.shared_addresses mc_conf) ∧
                              ¬word_sub pc (n2w ((3 + index) * ffi_offset)) = machine_config.halt_pc mc_conf ∧
                                ¬word_sub pc (n2w ((3 + index) * ffi_offset)) = machine_config.install_pc mc_conf ∧
                                  find_index (word_sub pc (n2w ((3 + index) * ffi_offset)))
                                      (machine_config.ffi_entry_pcs mc_conf) 0 =
                                    some index) ∧
                      (∀ (index : Nat),
                          index < LENGTH (machine_config.ffi_names mc_conf) ∧ i ≤ index →
                            ¬machine_config.halt_pc mc_conf = EL index (machine_config.ffi_entry_pcs mc_conf) ∧
                              ¬machine_config.install_pc mc_conf = EL index (machine_config.ffi_entry_pcs mc_conf)) ∧
                        LENGTH (machine_config.ffi_names mc_conf) = LENGTH (machine_config.ffi_entry_pcs mc_conf)

/- HOL4: ∀pc mc_conf.
    ffi_interfer_ok pc mc_conf ⇔
    ∀ms2 k index new_bytes t1 bytes bytes2 i.
      index < LENGTH mc_conf.ffi_names ∧ mmio_pcs_min_index mc_conf.ffi_names = SOME i ∧
      mc_conf.prog_addresses = t1.mem_domain ⇒
      (index < i ⇒
       read_ffi_bytearrays mc_conf ms2 = (SOME bytes,SOME bytes2) ∧ LENGTH new_bytes = LENGTH bytes2 ∧
       (mc_conf.ffi_names❲index❳ = ExtCall «» ⇒ new_bytes = bytes2) ∧
       target_state_rel mc_conf.target (t1 with pc := -n2w ((3 + index) * ffi_offset) + pc) ms2 ∧
       aligned mc_conf.target.config.code_alignment
         (t1.regs (case mc_conf.target.config.link_reg of NONE => 0 | SOME n => n)) ⇒
       (let
          ms' = mc_conf.ffi_interfer k (index,new_bytes,ms2)
        in
          mc_conf.target.state_ok ms' ∧
          mc_conf.target.get_pc ms' = t1.regs (case mc_conf.target.config.link_reg of NONE => 0 | SOME n => n) ∧
          (∀a. a ∈ t1.mem_domain ⇒
               mc_conf.target.get_byte ms' a = asm_write_bytearray (t1.regs mc_conf.ptr2_reg) new_bytes t1.mem a) ∧
          ∀r. MEM r mc_conf.callee_saved_regs ∧ r < mc_conf.target.config.reg_count ∧
              ¬MEM r mc_conf.target.config.avoid_regs ⇒
              mc_conf.target.get_reg ms' r = t1.regs r)) ∧
      (i ≤ index ∧ target_state_rel mc_conf.target (t1 with pc := mc_conf.ffi_entry_pcs❲index❳) ms2 ⇒
       ∃info.
         ALOOKUP mc_conf.mmio_info index = SOME info ∧
         (mc_conf.ffi_names❲index❳ = SharedMem MappedRead ⇒
          ∀new_bytes.
            target_state_rel mc_conf.target
              (t1 with
               <|pc := SND (SND (SND info));
                 regs := (λn. if n = FST (SND (SND info)) then word_of_bytes F 0w new_bytes else t1.regs n)|>)
              (mc_conf.ffi_interfer k (index,new_bytes,ms2))) ∧
         (mc_conf.ffi_names❲index❳ = SharedMem MappedWrite ⇒
          target_state_rel mc_conf.target (t1 with pc := SND (SND (SND info)))
            (mc_conf.ffi_interfer k (index,new_bytes,ms2)))) -/
def ffi_interfer_ok {α β γ : Type} (pc : word α) (mc_conf : machine_config α β γ) : Prop :=
  ∀ (ms2 : β) (k index : Nat) (new_bytes : List (word (Fin 8))) (t1 : asm_state α) (bytes bytes2 : List (word (Fin 8)))
    (i : Nat),
    index < LENGTH (machine_config.ffi_names mc_conf) ∧
        mmio_pcs_min_index (machine_config.ffi_names mc_conf) = some i ∧
          machine_config.prog_addresses mc_conf = asm_state.mem_domain t1 →
      (index < i →
          read_ffi_bytearrays mc_conf ms2 = (some bytes, some bytes2) ∧
              LENGTH new_bytes = LENGTH bytes2 ∧
                (EL index (machine_config.ffi_names mc_conf) = ExtCall (implode []) → new_bytes = bytes2) ∧
                  target_state_rel (machine_config.target mc_conf)
                      { t1 with pc := word_add (word_2comp (n2w ((3 + index) * ffi_offset))) pc } ms2 ∧
                    aligned (asm_config.code_alignment (asmProps.target.config (machine_config.target mc_conf)))
                      (asm_state.regs t1
                        (match asm_config.link_reg (asmProps.target.config (machine_config.target mc_conf)) with
                        | none => 0
                        | some n => n)) →
            let ms' := machine_config.ffi_interfer mc_conf k (index, new_bytes, ms2);
            asmProps.target.state_ok (machine_config.target mc_conf) ms' ∧
              asmProps.target.get_pc (machine_config.target mc_conf) ms' =
                  asm_state.regs t1
                    (match asm_config.link_reg (asmProps.target.config (machine_config.target mc_conf)) with
                    | none => 0
                    | some n => n) ∧
                (∀ (a : word α),
                    IN a (asm_state.mem_domain t1) →
                      asmProps.target.get_byte (machine_config.target mc_conf) ms' a =
                        asm_write_bytearray (asm_state.regs t1 (machine_config.ptr2_reg mc_conf)) new_bytes
                          (asm_state.mem t1) a) ∧
                  ∀ (r : Nat),
                    MEM r (machine_config.callee_saved_regs mc_conf) ∧
                        r < asm_config.reg_count (asmProps.target.config (machine_config.target mc_conf)) ∧
                          ¬IN r
                              (LIST_TO_SET
                                (asm_config.avoid_regs (asmProps.target.config (machine_config.target mc_conf)))) →
                      asmProps.target.get_reg (machine_config.target mc_conf) ms' r = asm_state.regs t1 r) ∧
        (i ≤ index ∧
            target_state_rel (machine_config.target mc_conf)
              { t1 with pc := EL index (machine_config.ffi_entry_pcs mc_conf) } ms2 →
          ∃ info,
            ALOOKUP (machine_config.mmio_info mc_conf) index = some info ∧
              (EL index (machine_config.ffi_names mc_conf) = SharedMem MappedRead →
                  ∀ (new_bytes : List (word (Fin 8))),
                    target_state_rel (machine_config.target mc_conf)
                      { t1 with
                        regs := fun n =>
                          if n = Prod.fst (Prod.snd (Prod.snd info)) then word_of_bytes False (n2w 0) new_bytes
                          else asm_state.regs t1 n,
                        pc := Prod.snd (Prod.snd (Prod.snd info)) }
                      (machine_config.ffi_interfer mc_conf k (index, new_bytes, ms2))) ∧
                (EL index (machine_config.ffi_names mc_conf) = SharedMem MappedWrite →
                  target_state_rel (machine_config.target mc_conf) { t1 with pc := Prod.snd (Prod.snd (Prod.snd info)) }
                    (machine_config.ffi_interfer mc_conf k (index, new_bytes, ms2))))

/- HOL4: ∀pc cbspace mc_conf.
    install_interfer_ok pc cbspace mc_conf ⇔
    ∀ms2 t1 k bytes.
      mc_conf.prog_addresses = t1.mem_domain ∧
      read_ffi_bytearray mc_conf mc_conf.ptr_reg mc_conf.len_reg ms2 = SOME bytes ∧ LENGTH bytes ≤ cbspace ∧
      target_state_rel mc_conf.target (t1 with pc := -n2w (2 * ffi_offset) + pc) ms2 ∧
      aligned mc_conf.target.config.code_alignment
        (t1.regs (case mc_conf.target.config.link_reg of NONE => 0 | SOME n => n)) ⇒
      (let
         ms' = mc_conf.install_interfer k (bytes,ms2)
       in
         mc_conf.target.state_ok ms' ∧
         mc_conf.target.get_pc ms' = t1.regs (case mc_conf.target.config.link_reg of NONE => 0 | SOME n => n) ∧
         (∀a. a ∈ t1.mem_domain ⇒
              mc_conf.target.get_byte ms' a = asm_write_bytearray (t1.regs mc_conf.ptr2_reg) bytes t1.mem a) ∧
         ∀r. (MEM r mc_conf.callee_saved_regs ∨ r = mc_conf.ptr_reg) ∧ r < mc_conf.target.config.reg_count ∧
             ¬MEM r mc_conf.target.config.avoid_regs ⇒
             mc_conf.target.get_reg ms' r = if r = mc_conf.ptr_reg then t1.regs mc_conf.ptr2_reg else t1.regs r) -/
def install_interfer_ok {α β γ : Type} (pc : word α) (cbspace : Nat) (mc_conf : machine_config α β γ) : Prop :=
  ∀ (ms2 : β) (t1 : asm_state α) (k : Nat) (bytes : List (word (Fin 8))),
    machine_config.prog_addresses mc_conf = asm_state.mem_domain t1 ∧
        read_ffi_bytearray mc_conf (machine_config.ptr_reg mc_conf) (machine_config.len_reg mc_conf) ms2 = some bytes ∧
          LENGTH bytes ≤ cbspace ∧
            target_state_rel (machine_config.target mc_conf)
                { t1 with pc := word_add (word_2comp (n2w (2 * ffi_offset))) pc } ms2 ∧
              aligned (asm_config.code_alignment (asmProps.target.config (machine_config.target mc_conf)))
                (asm_state.regs t1
                  (match asm_config.link_reg (asmProps.target.config (machine_config.target mc_conf)) with
                  | none => 0
                  | some n => n)) →
      let ms' := machine_config.install_interfer mc_conf k (bytes, ms2);
      asmProps.target.state_ok (machine_config.target mc_conf) ms' ∧
        asmProps.target.get_pc (machine_config.target mc_conf) ms' =
            asm_state.regs t1
              (match asm_config.link_reg (asmProps.target.config (machine_config.target mc_conf)) with
              | none => 0
              | some n => n) ∧
          (∀ (a : word α),
              IN a (asm_state.mem_domain t1) →
                asmProps.target.get_byte (machine_config.target mc_conf) ms' a =
                  asm_write_bytearray (asm_state.regs t1 (machine_config.ptr2_reg mc_conf)) bytes (asm_state.mem t1)
                    a) ∧
            ∀ (r : Nat),
              (MEM r (machine_config.callee_saved_regs mc_conf) ∨ r = machine_config.ptr_reg mc_conf) ∧
                  r < asm_config.reg_count (asmProps.target.config (machine_config.target mc_conf)) ∧
                    ¬MEM r (asm_config.avoid_regs (asmProps.target.config (machine_config.target mc_conf))) →
                asmProps.target.get_reg (machine_config.target mc_conf) ms' r =
                  if r = machine_config.ptr_reg mc_conf then asm_state.regs t1 (machine_config.ptr2_reg mc_conf)
                  else asm_state.regs t1 r

/- HOL4: ∀mc_conf t1 new_bytes ms'.
    post_ffi_asm mc_conf t1 new_bytes ms' =
    t1 with
    <|regs :=
        (λa.
           if
             MEM a mc_conf.callee_saved_regs ∨ ¬(a < mc_conf.target.config.reg_count) ∨
             MEM a mc_conf.target.config.avoid_regs
           then
             t1.regs a
           else mc_conf.target.get_reg ms' a); fp_regs := (λi. mc_conf.target.get_fp_reg ms' i);
      mem := asm_write_bytearray (t1.regs mc_conf.ptr2_reg) new_bytes t1.mem;
      pc := t1.regs (case mc_conf.target.config.link_reg of NONE => 0 | SOME n => n)|> -/
def post_ffi_asm {α β state : Type} (mc_conf : machine_config α state β) (t1 : asm_state α) (new_bytes : List (word (Fin 8))) (ms' : state) : asm_state α :=
  { t1 with
    regs := fun a =>
      if
          MEM a (machine_config.callee_saved_regs mc_conf) ∨
            ¬a < asm_config.reg_count (asmProps.target.config (machine_config.target mc_conf)) ∨
              MEM a (asm_config.avoid_regs (asmProps.target.config (machine_config.target mc_conf))) then
        asm_state.regs t1 a
      else asmProps.target.get_reg (machine_config.target mc_conf) ms' a,
    fp_regs := fun i => asmProps.target.get_fp_reg (machine_config.target mc_conf) ms' i,
    mem := asm_write_bytearray (asm_state.regs t1 (machine_config.ptr2_reg mc_conf)) new_bytes (asm_state.mem t1),
    pc :=
      asm_state.regs t1
        (match asm_config.link_reg (asmProps.target.config (machine_config.target mc_conf)) with
        | none => 0
        | some n => n) }

/- HOL4: ∀mc_conf t1 new_bytes ms'.
    post_install_asm mc_conf t1 new_bytes ms' =
    (let t = post_ffi_asm mc_conf t1 new_bytes ms' in t with regs := t.regs⦇mc_conf.ptr_reg ↦ t1.regs mc_conf.ptr2_reg⦈) -/
def post_install_asm {α β state : Type} (mc_conf : machine_config α state β) (t1 : asm_state α) (new_bytes : List (word (Fin 8))) (ms' : state) : asm_state α :=
  let t := post_ffi_asm mc_conf t1 new_bytes ms';
  { t with
    regs :=
      UPDATE (machine_config.ptr_reg mc_conf) (asm_state.regs t1 (machine_config.ptr2_reg mc_conf)) (asm_state.regs t) }

/- HOL4: ∀mc_conf ms bytes cbspace t m dm sdm.
    good_init_state mc_conf ms bytes cbspace t m dm sdm ⇔
    target_state_rel mc_conf.target t ms ∧ target_configured t mc_conf ∧ t.pc = mc_conf.target.get_pc ms ∧
    start_pc_ok mc_conf t.pc ∧ n2w (2 ** t.align − 1) && t.pc = 0w ∧
    interference_ok mc_conf.next_interfer (mc_conf.target.proj mc_conf.prog_addresses) ∧ ffi_interfer_ok t.pc mc_conf ∧
    install_interfer_ok t.pc cbspace mc_conf ∧ code_loaded bytes mc_conf ms ∧
    bytes_in_mem t.pc bytes t.mem t.mem_domain dm ∧ dm ⊆ t.mem_domain ∧ (∀a. byte_align a ∈ dm ⇒ a ∈ dm) ∧
    sdm = mc_conf.shared_addresses ∧ (∀a. byte_align a ∈ sdm ⇒ a ∈ sdm) ∧
    DISJOINT mc_conf.prog_addresses mc_conf.shared_addresses ∧
    (∀a. ∃w. t.mem a = get_byte a w mc_conf.target.config.big_endian ∧ m (byte_align a) = Word w) ∧
    (∀n. n < cbspace ⇒ n2w (n + LENGTH bytes) + t.pc ∈ t.mem_domain ∧ n2w (n + LENGTH bytes) + t.pc ∉ dm) ∧
    cbspace + LENGTH bytes < dimword (:α) -/
def good_init_state {α β state : Type} (mc_conf : machine_config α state β) (ms : state) (bytes : List (word (Fin 8))) (cbspace : Nat) (t : asm_state α) (m : word α → word_loc α) (dm : word α → Prop) (sdm : word α → Prop) : Prop :=
  target_state_rel (machine_config.target mc_conf) t ms ∧
    target_configured t mc_conf ∧
      asm_state.pc t = asmProps.target.get_pc (machine_config.target mc_conf) ms ∧
        start_pc_ok mc_conf (asm_state.pc t) ∧
          word_and (n2w (2 ^ asm_state.align t - 1)) (asm_state.pc t) = n2w 0 ∧
            interference_ok (machine_config.next_interfer mc_conf)
                (asmProps.target.proj (machine_config.target mc_conf) (machine_config.prog_addresses mc_conf)) ∧
              ffi_interfer_ok (asm_state.pc t) mc_conf ∧
                install_interfer_ok (asm_state.pc t) cbspace mc_conf ∧
                  code_loaded bytes mc_conf ms ∧
                    bytes_in_mem (asm_state.pc t) bytes (asm_state.mem t) (asm_state.mem_domain t) dm ∧
                      SUBSET dm (asm_state.mem_domain t) ∧
                        (∀ (a : word α), IN (byte_align a) dm → IN a dm) ∧
                          sdm = machine_config.shared_addresses mc_conf ∧
                            (∀ (a : word α), IN (byte_align a) sdm → IN a sdm) ∧
                              DISJOINT (machine_config.prog_addresses mc_conf)
                                  (machine_config.shared_addresses mc_conf) ∧
                                (∀ (a : word α),
                                    ∃ w,
                                      asm_state.mem t a =
                                          get_byte a w
                                            (asm_config.big_endian
                                              (asmProps.target.config (machine_config.target mc_conf))) ∧
                                        m (byte_align a) = Word w) ∧
                                  (∀ (n : Nat),
                                      n < cbspace →
                                        IN (word_add (n2w (n + LENGTH bytes)) (asm_state.pc t))
                                            (asm_state.mem_domain t) ∧
                                          ¬IN (word_add (n2w (n + LENGTH bytes)) (asm_state.pc t)) dm) ∧
                                    cbspace + LENGTH bytes < dimword α

/- HOL4: ∀bytes cbspace bitmaps data_sp ffi_names r1 r2 mc_conf shmem_extra ms.
    installed bytes cbspace bitmaps data_sp ffi_names (r1,r2) mc_conf shmem_extra ms ⇔
    ∃t m bitmap_ptr bitmaps_dm sdm.
      (let
         heap_stack_dm = {w | t.regs r1 ≤₊ w ∧ w <₊ t.regs r2}
       in
         good_init_state mc_conf ms bytes cbspace t m (heap_stack_dm ∪ bitmaps_dm) sdm ∧ byte_aligned (t.regs r1) ∧
         byte_aligned (t.regs r2) ∧ byte_aligned bitmap_ptr ∧ t.regs r1 ≤₊ t.regs r2 ∧
         1024w * bytes_in_word ≤₊ t.regs r2 − t.regs r1 ∧ DISJOINT heap_stack_dm bitmaps_dm ∧
         m (t.regs r1) = Word bitmap_ptr ∧
         m (t.regs r1 + bytes_in_word) = Word (bitmap_ptr + bytes_in_word * n2w (LENGTH bitmaps)) ∧
         m (t.regs r1 + 2w * bytes_in_word) =
         Word (bitmap_ptr + bytes_in_word * n2w data_sp + bytes_in_word * n2w (LENGTH bitmaps)) ∧
         m (t.regs r1 + 3w * bytes_in_word) = Word (mc_conf.target.get_pc ms + n2w (LENGTH bytes)) ∧
         m (t.regs r1 + 4w * bytes_in_word) = Word (mc_conf.target.get_pc ms + n2w cbspace + n2w (LENGTH bytes)) ∧
         (word_list bitmap_ptr (MAP (Word ∘ n2w) bitmaps) *
          word_list_exists (bitmap_ptr + bytes_in_word * n2w (LENGTH bitmaps)) data_sp)
           (fun2set (m,byte_aligned ∩ bitmaps_dm)) ∧ ffi_names = SOME mc_conf.ffi_names ∧
         ∀i. mmio_pcs_min_index mc_conf.ffi_names = SOME i ⇒
             MAP (λrec. w2n (mc_conf.target.get_pc ms) + rec.entry_pc) shmem_extra =
             DROP i (MAP w2n mc_conf.ffi_entry_pcs) ∧
             mc_conf.mmio_info =
             ZIP
               (GENLIST (λindex. index + i) (LENGTH shmem_extra),
                MAP
                  (λrec. (rec.nbytes,Addr rec.addr_reg rec.addr_off,rec.reg,n2w rec.exit_pc + mc_conf.target.get_pc ms))
                  shmem_extra) ∧ cbspace + LENGTH bytes + ffi_offset * (i + 3) < dimword (:α)) -/
def installed {α β state : Type} : List (word (Fin 8)) → Nat → List Nat → Nat → Option (List ffiname) → Nat × Nat → machine_config α state β → List shmem_info_num → state → Prop
  | bytes, cbspace, bitmaps, data_sp, ffi_names, (r1, r2), mc_conf, shmem_extra, ms =>
    ∃ t m bitmap_ptr bitmaps_dm sdm,
      let heap_stack_dm := GSPEC fun w => (w, word_ls (asm_state.regs t r1) w ∧ word_lo w (asm_state.regs t r2));
      good_init_state mc_conf ms bytes cbspace t m (UNION heap_stack_dm bitmaps_dm) sdm ∧
        byte_aligned (asm_state.regs t r1) ∧
          byte_aligned (asm_state.regs t r2) ∧
            byte_aligned bitmap_ptr ∧
              word_ls (asm_state.regs t r1) (asm_state.regs t r2) ∧
                word_ls (word_mul (n2w 1024) bytes_in_word) (word_sub (asm_state.regs t r2) (asm_state.regs t r1)) ∧
                  DISJOINT heap_stack_dm bitmaps_dm ∧
                    m (asm_state.regs t r1) = Word bitmap_ptr ∧
                      m (word_add (asm_state.regs t r1) bytes_in_word) =
                          Word (word_add bitmap_ptr (word_mul bytes_in_word (n2w (LENGTH bitmaps)))) ∧
                        m (word_add (asm_state.regs t r1) (word_mul (n2w 2) bytes_in_word)) =
                            Word
                              (word_add (word_add bitmap_ptr (word_mul bytes_in_word (n2w data_sp)))
                                (word_mul bytes_in_word (n2w (LENGTH bitmaps)))) ∧
                          m (word_add (asm_state.regs t r1) (word_mul (n2w 3) bytes_in_word)) =
                              Word
                                (word_add (asmProps.target.get_pc (machine_config.target mc_conf) ms)
                                  (n2w (LENGTH bytes))) ∧
                            m (word_add (asm_state.regs t r1) (word_mul (n2w 4) bytes_in_word)) =
                                Word
                                  (word_add
                                    (word_add (asmProps.target.get_pc (machine_config.target mc_conf) ms) (n2w cbspace))
                                    (n2w (LENGTH bytes))) ∧
                              STAR (word_list bitmap_ptr (MAP (Word ∘ n2w) bitmaps))
                                  (word_list_exists (word_add bitmap_ptr (word_mul bytes_in_word (n2w (LENGTH bitmaps))))
                                    data_sp)
                                  (fun2set (m, INTER byte_aligned bitmaps_dm)) ∧
                                ffi_names = some (machine_config.ffi_names mc_conf) ∧
                                  ∀ (i : Nat),
                                    mmio_pcs_min_index (machine_config.ffi_names mc_conf) = some i →
                                      MAP
                                            (fun rec =>
                                              w2n (asmProps.target.get_pc (machine_config.target mc_conf) ms) +
                                                shmem_info_num.entry_pc rec)
                                            shmem_extra =
                                          DROP i (MAP w2n (machine_config.ffi_entry_pcs mc_conf)) ∧
                                        machine_config.mmio_info mc_conf =
                                            ZIP
                                              (GENLIST (fun index => index + i) (LENGTH shmem_extra),
                                                MAP
                                                  (fun rec =>
                                                    (shmem_info_num.nbytes rec,
                                                      Addr (shmem_info_num.addr_reg rec) (shmem_info_num.addr_off rec),
                                                      shmem_info_num.reg rec,
                                                      word_add (n2w (shmem_info_num.exit_pc rec))
                                                        (asmProps.target.get_pc (machine_config.target mc_conf) ms)))
                                                  shmem_extra) ∧
                                          cbspace + LENGTH bytes + ffi_offset * (i + 3) < dimword α

end targetSem
