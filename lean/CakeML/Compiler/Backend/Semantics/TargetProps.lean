import CakeML.Compiler.Backend.Semantics.TargetSem

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace targetProps
open HOL
open asm (addr asm_config)
open asmProps (target)
open asmSem (asm_state)
open ffi (call_FFI ffi_result ffi_state ffiname final_event shmem_op)
open misc (find_index shift_seq)
open mlstring (mlstring)
open targetSem (apply_oracle encoded_bytes_in_mem is_valid_mapped_read is_valid_mapped_write machine_config read_ffi_bytearray read_ffi_bytearrays)

/- HOL4: ∀k s. shift_interfer k s = s with next_interfer := shift_seq k s.next_interfer -/
def shift_interfer {α β γ : Type} (k : Nat) (s : machine_config α β γ) : machine_config α β γ :=
  { s with next_interfer := shift_seq k (machine_config.next_interfer s) }

/- HOL4: ∀mc s1 len. ffi_entry_pcs_disjoint mc s1 len ⇔ DISJOINT (set mc.ffi_entry_pcs) {s1.pc + n2w a | a < len} -/
def ffi_entry_pcs_disjoint {α β γ : Type} (mc : machine_config α β γ) (s1 : asm_state α) (len : Nat) : Prop :=
  DISJOINT (LIST_TO_SET (machine_config.ffi_entry_pcs mc))
    (GSPEC fun a => (word_add (asm_state.pc s1) (n2w a), a < len))

inductive interference_app (state : Type) where
  | FfiApp (_ : Nat) (_ : List (word (Fin 8))) (_ : state) (_ : state)
  | InstallApp (_ : List (word (Fin 8))) (_ : state) (_ : state)
  deriving Inhabited

/- HOL4: (∀index new_bytes ms_pre ms_post. is_ffi_app (FfiApp index new_bytes ms_pre ms_post) ⇔ T) ∧
  ∀new_bytes ms_pre ms_post. is_ffi_app (InstallApp new_bytes ms_pre ms_post) ⇔ F -/
def is_ffi_app {α : Type} : interference_app α → Prop
  | interference_app.FfiApp index new_bytes ms_pre ms_post => True
  | interference_app.InstallApp new_bytes ms_pre ms_post => False

/- HOL4: (∀index new_bytes ms_pre ms_post. app_post (FfiApp index new_bytes ms_pre ms_post) = ms_post) ∧
  ∀new_bytes ms_pre ms_post. app_post (InstallApp new_bytes ms_pre ms_post) = ms_post -/
def app_post {α : Type} : interference_app α → α
  | interference_app.FfiApp index new_bytes ms_pre ms_post => ms_post
  | interference_app.InstallApp new_bytes ms_pre ms_post => ms_post

/- HOL4: ∀ms mc k ffi.
    find_next_interference mc ffi k ms =
    if k = 0 then NONE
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
             find_next_interference mc' ffi (k − 1) ms2
           else NONE)
      else NONE
    else if mc.target.get_pc ms = mc.halt_pc then NONE
    else if mc.target.get_pc ms = mc.install_pc then
      case read_ffi_bytearray mc mc.ptr_reg mc.len_reg ms of
        NONE => NONE
      | SOME bytes =>
        (let
           (ms1,new_oracle) = apply_oracle mc.install_interfer (bytes,ms)
         in
           SOME (InstallApp bytes ms ms1,mc with install_interfer := new_oracle,ffi))
    else
      case find_index (mc.target.get_pc ms) mc.ffi_entry_pcs 0 of
        NONE => NONE
      | SOME ffi_index =>
        case mc.ffi_names❲ffi_index❳ of
          ExtCall v1 =>
            (case ALOOKUP mc.mmio_info ffi_index of
               NONE =>
                 (case read_ffi_bytearrays mc ms of
                    (NONE,v3) => NONE
                  | (SOME bytes,NONE) => NONE
                  | (SOME bytes,SOME bytes2) =>
                    case call_FFI ffi mc.ffi_names❲ffi_index❳ bytes bytes2 of
                      FFI_return new_ffi new_bytes =>
                        (let
                           (ms1,new_oracle) = apply_oracle mc.ffi_interfer (ffi_index,new_bytes,ms)
                         in
                           SOME (FfiApp ffi_index new_bytes ms ms1,mc with ffi_interfer := new_oracle,new_ffi))
                    | FFI_final outcome => NONE)
             | SOME v => NONE)
        | SharedMem op =>
          case ALOOKUP mc.mmio_info ffi_index of
            NONE => NONE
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
                                 (ms1,new_oracle) = apply_oracle mc.ffi_interfer (ffi_index,new_bytes,ms)
                               in
                                 SOME (FfiApp ffi_index new_bytes ms ms1,mc with ffi_interfer := new_oracle,new_ffi))
                          | FFI_final outcome => NONE
                        else NONE))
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
                              (ms1,new_oracle) = apply_oracle mc.ffi_interfer (ffi_index,new_bytes,ms)
                            in
                              SOME (FfiApp ffi_index new_bytes ms ms1,mc with ffi_interfer := new_oracle,new_ffi))
                       | FFI_final outcome => NONE
                     else NONE) -/
def find_next_interference {α β γ ffiT : Type} (mc : machine_config β α γ) (ffi : ffi_state ffiT) (k : Nat) (ms : α) : Option (interference_app α × machine_config β α γ × ffi_state ffiT) :=
  if k = 0 then none
  else
    if
        IN (target.get_pc (machine_config.target mc) ms)
          (DIFF (machine_config.prog_addresses mc) (LIST_TO_SET (machine_config.ffi_entry_pcs mc))) then
      if
          encoded_bytes_in_mem (target.config (machine_config.target mc)) (target.get_pc (machine_config.target mc) ms)
            (target.get_byte (machine_config.target mc) ms) (machine_config.prog_addresses mc) then
        let ms1 := target.next (machine_config.target mc) ms;
        let (ms2, new_oracle) := apply_oracle (machine_config.next_interfer mc) ms1;
        let mc' := { mc with next_interfer := new_oracle };
        if
            EVERY (target.state_ok (machine_config.target mc')) [ms, ms1, ms2] ∧
              ∀ (x : word β),
                ¬IN x (machine_config.prog_addresses mc') →
                  target.get_byte (machine_config.target mc') ms1 x =
                    target.get_byte (machine_config.target mc') ms x then
          find_next_interference mc' ffi (k - 1) ms2
        else none
      else none
    else
      if target.get_pc (machine_config.target mc) ms = machine_config.halt_pc mc then none
      else
        if target.get_pc (machine_config.target mc) ms = machine_config.install_pc mc then
          match read_ffi_bytearray mc (machine_config.ptr_reg mc) (machine_config.len_reg mc) ms with
          | none => none
          | some bytes =>
            let (ms1, new_oracle) := apply_oracle (machine_config.install_interfer mc) (bytes, ms);
            some (interference_app.InstallApp bytes ms ms1, { mc with install_interfer := new_oracle }, ffi)
        else
          match find_index (target.get_pc (machine_config.target mc) ms) (machine_config.ffi_entry_pcs mc) 0 with
          | none => none
          | some ffi_index =>
            match EL ffi_index (machine_config.ffi_names mc) with
            | .ExtCall _ =>
              (match ALOOKUP (machine_config.mmio_info mc) ffi_index with
              | none =>
                (match read_ffi_bytearrays mc ms with
                | (v2, v3) =>
                  match v2 with
                  | none => none
                  | some bytes =>
                    match v3 with
                    | none => none
                    | some bytes2 =>
                      match call_FFI ffi (EL ffi_index (machine_config.ffi_names mc)) bytes bytes2 with
                      | .FFI_return new_ffi new_bytes =>
                        let (ms1, new_oracle) :=
                          apply_oracle (machine_config.ffi_interfer mc) (ffi_index, new_bytes, ms);
                        some
                          (interference_app.FfiApp ffi_index new_bytes ms ms1, { mc with ffi_interfer := new_oracle },
                            new_ffi)
                      | .FFI_final _ => none)
              | some _ => none)
            | .SharedMem op =>
              match ALOOKUP (machine_config.mmio_info mc) ffi_index with
              | none => none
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
                          let ad := word_add (target.get_reg (machine_config.target mc) ms r) (i2w off);
                          if
                              (if nb = n2w 0 then w2n ad % (dimindex β / 8) = 0 else True) ∧
                                IN ad (machine_config.shared_addresses mc) ∧
                                  is_valid_mapped_read (target.get_pc (machine_config.target mc) ms) nb a reg pc'
                                    (machine_config.target mc) ms (machine_config.prog_addresses mc) then
                            match
                              call_FFI ffi (EL ffi_index (machine_config.ffi_names mc)) [nb]
                                (word_to_bytes ad False) with
                            | .FFI_return new_ffi new_bytes =>
                              let (ms1, new_oracle) :=
                                apply_oracle (machine_config.ffi_interfer mc) (ffi_index, new_bytes, ms);
                              some
                                (interference_app.FfiApp ffi_index new_bytes ms ms1,
                                  { mc with ffi_interfer := new_oracle }, new_ffi)
                            | .FFI_final _ => none
                          else none)
                      | .MappedWrite =>
                        match a with
                        | .Addr r off =>
                          let ad := word_add (target.get_reg (machine_config.target mc) ms r) (i2w off);
                          if
                              (if nb = n2w 0 then w2n ad % (dimindex β / 8) = 0 else True) ∧
                                IN ad (machine_config.shared_addresses mc) ∧
                                  is_valid_mapped_write (target.get_pc (machine_config.target mc) ms) nb a reg pc'
                                    (machine_config.target mc) ms (machine_config.prog_addresses mc) then
                            match
                              call_FFI ffi (EL ffi_index (machine_config.ffi_names mc)) [nb]
                                (APPEND
                                  (let w := target.get_reg (machine_config.target mc) ms reg;
                                  if nb = n2w 0 then word_to_bytes w False else word_to_bytes_aux (w2n nb) w False)
                                  (word_to_bytes ad False)) with
                            | .FFI_return new_ffi new_bytes =>
                              let (ms1, new_oracle) :=
                                apply_oracle (machine_config.ffi_interfer mc) (ffi_index, new_bytes, ms);
                              some
                                (interference_app.FfiApp ffi_index new_bytes ms ms1,
                                  { mc with ffi_interfer := new_oracle }, new_ffi)
                            | .FFI_final _ => none
                          else none

/- HOL4: ∀mc ffi ms. next_interference mc ffi ms = some res. ∃k. find_next_interference mc ffi k ms = SOME res -/
def next_interference {α β γ δ : Type} (mc : machine_config β α γ) (ffi : ffi_state δ) (ms : α) : Option (interference_app α × machine_config β α γ × ffi_state δ) :=
  option_some fun res => ∃ k, find_next_interference mc ffi k ms = some res

/- HOL4: (∀mc ffi ms. interference_app_seq mc ffi ms 0 = next_interference mc ffi ms) ∧
  ∀mc ffi ms n.
    interference_app_seq mc ffi ms (SUC n) =
    case next_interference mc ffi ms of
      NONE => NONE
    | SOME (app,mc',ffi') => interference_app_seq mc' ffi' (app_post app) n -/
def interference_app_seq {α β γ δ : Type} : machine_config β α γ → ffi_state δ → α → Nat → Option (interference_app α × machine_config β α γ × ffi_state δ)
  | mc, ffi, ms, 0 => next_interference mc ffi ms
  | mc, ffi, ms, Nat.succ n =>
    match next_interference mc ffi ms with
    | none => none
    | some v =>
      match v with
      | (app, v2) =>
        match v2 with
        | (mc', ffi') => interference_app_seq mc' ffi' (app_post app) n

/- HOL4: (∀P mc ffi ms. interference_count P mc ffi ms 0 = 0) ∧
  ∀P mc ffi ms n.
    interference_count P mc ffi ms (SUC n) =
    interference_count P mc ffi ms n +
    case interference_app_seq mc ffi ms n of NONE => 0 | SOME (v1,v2) => if P v1 then 1 else 0 -/
def interference_count {α β γ δ : Type} : (interference_app α → Prop) → machine_config β α γ → ffi_state δ → α → Nat → Nat
  | P, mc, ffi, ms, 0 => 0
  | P, mc, ffi, ms, Nat.succ n =>
    interference_count P mc ffi ms n +
      match interference_app_seq mc ffi ms n with
      | none => 0
      | some v =>
        match v with
        | (v1, _) => if P v1 then 1 else 0

/- HOL4: ∀P mc ffi ms k.
    interference_pos P mc ffi ms k =
    some n.
      interference_count P mc ffi ms n = k ∧
      ∃app mc' ffi'. interference_app_seq mc ffi ms n = SOME (app,mc',ffi') ∧ P app -/
def interference_pos {α β γ δ : Type} (P : interference_app α → Prop) (mc : machine_config β α γ) (ffi : ffi_state δ) (ms : α) (k : Nat) : Option Nat :=
  option_some fun n =>
    interference_count P mc ffi ms n = k ∧
      ∃ app mc' ffi', interference_app_seq mc ffi ms n = some (app, mc', ffi') ∧ P app

/- HOL4: ∀mc ffi ms k name r.
    target_io_regs mc ffi ms k name r =
    case interference_pos is_ffi_app mc ffi ms k of
      NONE => NONE
    | SOME n =>
      case interference_app_seq mc ffi ms n of
        NONE => NONE
      | SOME (FfiApp v17 v18 v19 v20,v5) =>
        if MEM r mc.callee_saved_regs ∨ ¬(r < mc.target.config.reg_count) ∨ MEM r mc.target.config.avoid_regs then NONE
        else SOME (mc.target.get_reg v20 r)
      | SOME (InstallApp v21 v22 v23,v5) => NONE -/
def target_io_regs {α β γ δ : Type} (mc : machine_config α β γ) (ffi : ffi_state δ) (ms : β) (k : Nat) (name : ffiname) (r : Nat) : Option (word α) :=
  match interference_pos is_ffi_app mc ffi ms k with
  | none => none
  | some n =>
    match interference_app_seq mc ffi ms n with
    | none => none
    | some v1 =>
      match v1 with
      | (v4, _) =>
        match v4 with
        | .FfiApp _ _ _ v20 =>
          if
              MEM r (machine_config.callee_saved_regs mc) ∨
                ¬r < asm_config.reg_count (target.config (machine_config.target mc)) ∨
                  MEM r (asm_config.avoid_regs (target.config (machine_config.target mc))) then
            none
          else some (target.get_reg (machine_config.target mc) v20 r)
        | .InstallApp _ _ _ => none

/- HOL4: ∀mc ffi ms k i.
    target_io_fp_regs mc ffi ms k i =
    case interference_pos is_ffi_app mc ffi ms k of
      NONE => 0w
    | SOME n =>
      case interference_app_seq mc ffi ms n of
        NONE => 0w
      | SOME (FfiApp v17 v18 v19 v20,v5) => mc.target.get_fp_reg v20 i
      | SOME (InstallApp v21 v22 v23,v5) => 0w -/
def target_io_fp_regs {α β γ δ : Type} (mc : machine_config α β γ) (ffi : ffi_state δ) (ms : β) (k : Nat) (i : Nat) : word (Fin 64) :=
  match interference_pos is_ffi_app mc ffi ms k with
  | none => n2w 0
  | some n =>
    match interference_app_seq mc ffi ms n with
    | none => n2w 0
    | some v1 =>
      match v1 with
      | (v4, _) =>
        match v4 with
        | .FfiApp _ _ _ v20 => target.get_fp_reg (machine_config.target mc) v20 i
        | .InstallApp _ _ _ => n2w 0

/- HOL4: ∀mc ffi ms k r.
    target_cc_regs mc ffi ms k r =
    case interference_pos (λapp. ¬is_ffi_app app) mc ffi ms k of
      NONE => NONE
    | SOME n =>
      case interference_app_seq mc ffi ms n of
        NONE => NONE
      | SOME (FfiApp v17 v18 v19 v20,v5) => NONE
      | SOME (InstallApp v21 v22 v23,v5) =>
        if
          MEM r mc.callee_saved_regs ∨ r = mc.ptr_reg ∨ ¬(r < mc.target.config.reg_count) ∨
          MEM r mc.target.config.avoid_regs
        then
          NONE
        else SOME (mc.target.get_reg v23 r) -/
def target_cc_regs {α β γ δ : Type} (mc : machine_config α β γ) (ffi : ffi_state δ) (ms : β) (k : Nat) (r : Nat) : Option (word α) :=
  match interference_pos (fun app => ¬is_ffi_app app) mc ffi ms k with
  | none => none
  | some n =>
    match interference_app_seq mc ffi ms n with
    | none => none
    | some v1 =>
      match v1 with
      | (v4, _) =>
        match v4 with
        | .FfiApp _ _ _ _ => none
        | .InstallApp _ _ v23 =>
          if
              MEM r (machine_config.callee_saved_regs mc) ∨
                r = machine_config.ptr_reg mc ∨
                  ¬r < asm_config.reg_count (target.config (machine_config.target mc)) ∨
                    MEM r (asm_config.avoid_regs (target.config (machine_config.target mc))) then
            none
          else some (target.get_reg (machine_config.target mc) v23 r)

/- HOL4: ∀mc ffi ms k i.
    target_cc_fp_regs mc ffi ms k i =
    case interference_pos (λapp. ¬is_ffi_app app) mc ffi ms k of
      NONE => 0w
    | SOME n =>
      case interference_app_seq mc ffi ms n of
        NONE => 0w
      | SOME (FfiApp v17 v18 v19 v20,v5) => 0w
      | SOME (InstallApp v21 v22 v23,v5) => mc.target.get_fp_reg v23 i -/
def target_cc_fp_regs {α β γ δ : Type} (mc : machine_config α β γ) (ffi : ffi_state δ) (ms : β) (k : Nat) (i : Nat) : word (Fin 64) :=
  match interference_pos (fun app => ¬is_ffi_app app) mc ffi ms k with
  | none => n2w 0
  | some n =>
    match interference_app_seq mc ffi ms n with
    | none => n2w 0
    | some v1 =>
      match v1 with
      | (v4, _) =>
        match v4 with
        | .FfiApp _ _ _ _ => n2w 0
        | .InstallApp _ _ v23 => target.get_fp_reg (machine_config.target mc) v23 i

end targetProps

namespace Aux.M17PartC
open HOL

theorem picked {α : Type} {P : α → Prop} {x : α} (h : option_some P = some x) : P x := by
  unfold option_some at h
  split at h
  · cases h
    exact Classical.epsilon_spec (by assumption)
  · contradiction

theorem pick {α : Type} {P : α → Prop} {x : α} (hx : P x) (hu : ∀ y, P y → y = x) :
    option_some P = some x := by
  unfold option_some
  rw [dif_pos (show ∃ y, P y from ⟨x, hx⟩)]
  exact congrArg some (hu _ (Classical.epsilon_spec ⟨x, hx⟩))

theorem pick_succ {P Q : Nat → Prop} (hz : ¬P 0) (hs : ∀ n, P n.succ ↔ Q n)
    (hu : ∀ a b, Q a → Q b → a = b) :
    option_some P = OPTION_MAP Nat.succ (option_some Q) := by
  by_cases ex : ∃ n, Q n
  · obtain ⟨n, hn⟩ := ex
    rw [pick hn (fun y hy => hu _ _ hy hn)]
    apply pick ((hs n).mpr hn)
    rintro (_ | y) hy
    · contradiction
    · exact congrArg Nat.succ (hu _ _ ((hs y).mp hy) hn)
  · have no : ¬∃ n, P n := by
      rintro ⟨(_ | y), hy⟩
      · contradiction
      · exact ex ⟨y, (hs y).mp hy⟩
    simp [option_some, no, ex, OPTION_MAP]

open targetProps targetSem asmProps misc

theorem drop_mem {α : Type} (p : word α) (xs : List word8) (m : word α → word8)
    (d : set (word α)) (j : Nat) (hj : j < xs.length) (h : bytes_in_memory p xs m d) :
    bytes_in_memory (p + n2w j) (xs.drop j) m d := by
  induction j generalizing p xs with
  | zero => simpa only [Aux.n2w_zero', List.drop_zero]
  | succ j ih =>
    cases xs with
    | nil => simp at hj
    | cons x xs =>
      rw [Aux.n2w_succ_add, List.drop_succ_cons]
      exact ih _ xs (Nat.lt_of_succ_lt_succ hj) h.2.2

def ready {α β γ : Type} (c : machine_config β α γ) (s : α) : Prop :=
  c.target.state_ok s ∧ IN (c.target.get_pc s) (DIFF c.prog_addresses (LIST_TO_SET c.ffi_entry_pcs)) ∧
    encoded_bytes_in_mem c.target.config (c.target.get_pc s) (c.target.get_byte s) c.prog_addresses

theorem tick {α β γ δ : Type} (c : machine_config β α γ) (s : α) (io : ffi.ffi_state δ)
    (h : ready c s) (h1 : c.target.state_ok (c.target.next s))
    (h2 : c.target.state_ok (c.next_interfer 0 (c.target.next s)))
    (hout : ∀ x, ¬IN x c.prog_addresses → c.target.get_byte s x = c.target.get_byte (c.target.next s) x)
    (k : Nat) :
    evaluate c io (k+1) s = evaluate (shift_interfer 1 c) io k (c.next_interfer 0 (c.target.next s)) ∧
    find_next_interference c io (k+1) s =
      find_next_interference (shift_interfer 1 c) io k (c.next_interfer 0 (c.target.next s)) := by
  have good : EVERY c.target.state_ok [s, c.target.next s, c.next_interfer 0 (c.target.next s)] ∧
      ∀ x, ¬IN x c.prog_addresses → c.target.get_byte (c.target.next s) x = c.target.get_byte s x :=
    ⟨⟨h.1, h1, h2, trivial⟩, fun x hx => (hout x hx).symm⟩
  constructor
  · rw [evaluate, if_neg (Nat.succ_ne_zero _), if_pos h.2.1, if_pos h.2.2]
    dsimp only [apply_oracle]
    rw [if_pos good, Nat.succ_sub_one]
    rfl
  · rw [find_next_interference, if_neg (Nat.succ_ne_zero _), if_pos h.2.1, if_pos h.2.2]
    dsimp only [apply_oracle]
    rw [if_pos good, Nat.succ_sub_one]
    rfl

theorem run {α β γ δ : Type} (c : machine_config β α γ) (s : α) (io : ffi.ffi_state δ)
    (P Q : α → Prop) (n : Nat) (env fi : Nat → α → α)
    (hp : ∀ x, P x → ready c x) (hq : ∀ x, Q x → c.target.state_ok x)
    (hok : ∀ j x, c.target.state_ok (c.next_interfer j x) → c.target.state_ok x)
    (he : ∀ j, j ≤ n → env j = c.next_interfer (n-j))
    (hf : ∀ j, j ≤ n+1 → fi j = c.next_interfer (n+1-j))
    (hs : ready c s)
    (ha : asserts n (fun k x => env k (c.target.next x)) s P Q)
    (hb : asserts2 (n+1) fi c.target.next s
      (fun x y => ∀ a, ¬IN a c.prog_addresses → c.target.get_byte x a = c.target.get_byte y a)) :
    ∃ y, ∀ k, evaluate c io (k+(n+1)) s = evaluate (shift_interfer (n+1) c) io k y ∧
      find_next_interference c io (k+(n+1)) s = find_next_interference (shift_interfer (n+1) c) io k y ∧ Q y := by
  induction n generalizing c s with
  | zero =>
    simp only [asserts, he 0 (by decide), Nat.sub_self] at ha
    have h2 := hq _ ha
    refine ⟨c.next_interfer 0 (c.target.next s), fun k => ?_⟩
    have ht := tick c s io hs (hok _ _ h2) h2 hb.1 k
    exact ⟨ht.1, ht.2, ha⟩
  | succ n ih =>
    rw [asserts] at ha
    rw [asserts2] at hb
    simp only [he _ (Nat.le_refl _), hf _ (Nat.le_refl _), Nat.sub_self] at ha hb
    have hn := hp _ ha.1
    obtain ⟨y, hy⟩ := ih (shift_interfer 1 c) (c.next_interfer 0 (c.target.next s)) hp hq
      (fun j => hok (j+1)) (by
        intro j hj
        rw [he j (by omega)]
        change c.next_interfer _ = c.next_interfer (n-j+1)
        congr 1
        omega) (by
        intro j hj
        rw [hf j (by omega)]
        change c.next_interfer _ = c.next_interfer (n+1-j+1)
        congr 1
        omega) hn ha.2 hb.2
    refine ⟨y, fun k => ?_⟩
    have ht := tick c s io hs (hok _ _ hn.1) hn.1 hb.1 (k+(n+1))
    have eq : shift_interfer (n+1) (shift_interfer 1 c) = shift_interfer (n.succ+1) c := by
      unfold shift_interfer shift_seq
      simp only [Nat.add_assoc]
    specialize hy k
    rw [eq] at hy
    exact ⟨ht.1.trans hy.1, ht.2.trans hy.2.1, hy.2.2⟩

theorem iter {α : Type} (f : α → α) (P Q : α → Prop) (n : Nat) (x : α)
    (h : asserts n (fun _ => f) x P Q) :
    Q (FUNPOW f (n+1) x) ∧ ∀ j, 0 < j → j ≤ n → P (FUNPOW f j x) := by
  induction n generalizing x with
  | zero => exact ⟨h, by intros; omega⟩
  | succ n ih =>
    obtain ⟨hq, hp⟩ := ih (f x) h.2
    refine ⟨hq, ?_⟩
    rintro (_|j) hj hj'
    · omega
    · cases j with
      | zero => exact h.1
      | succ j => exact hp _ (Nat.succ_pos _) (Nat.le_of_succ_le_succ hj')

theorem iter_eq {α β : Type} (f : α → α) (g : α → β) (n : Nat) (x : α) (P : α → α → Prop)
    (h : asserts2 n (fun _ y => y) f x P) (he : ∀ x y, P x y → g x = g y) :
    ∀ j, j ≤ n → g (FUNPOW f j x) = g x := by
  induction n generalizing x with
  | zero => intro j hj; rw [Nat.eq_zero_of_le_zero hj]; rfl
  | succ n ih =>
    rintro (_|j) hj
    · rfl
    · exact (ih (f x) h.2 j (Nat.le_of_succ_le_succ hj)).trans (he _ _ h.1).symm

theorem iter_add {α : Type} (f : α → α) (x : α) (n m : Nat) :
    FUNPOW f (n+m) x = FUNPOW f m (FUNPOW f n x) := by
  induction n generalizing x with
  | zero => rw [Nat.zero_add]; rfl
  | succ n ih => rw [Nat.succ_add]; exact ih (f x)

open ffi evaluateProps.Aux

theorem call_prefix {δ : Type} {st st' : ffi_state δ} {name : ffiname} {a b bs : List word8}
    (h : call_FFI st name a b = FFI_return st' bs) : isPREFIX st.io_events st'.io_events := by
  unfold call_FFI at h
  split at h
  · split at h
    · split at h
      · cases h
        exact (isPREFIX_iff _ _).mpr ⟨_, rfl⟩
      · contradiction
    · contradiction
  · cases h
    exact isPREFIX_refl _

def linked (β γ : Type) {α δ : Type} (st : ffi_state δ) (k l : Nat)
    (x y : machine_result × α × ffi_state δ) : Prop :=
  (x = y ∧ x.2.2 = st) ∨ ∃ (c' : machine_config β α γ) (st' : ffi_state δ) (s' : α),
    isPREFIX st.io_events st'.io_events ∧ x = evaluate c' st' k s' ∧ y = evaluate c' st' l s'

theorem recur_link {α β γ δ : Type} {st st' : ffi_state δ} {k l : Nat}
    {c' : machine_config β α γ} {s' : α} (h : isPREFIX st.io_events st'.io_events) :
    linked β γ st k l (evaluate c' st' k s') (evaluate c' st' l s') :=
  Or.inr ⟨c', st', s', h, rfl, rfl⟩

theorem eval_link {α β γ δ : Type} (c : machine_config β α γ) (st : ffi_state δ) (s : α) (k l : Nat) :
    linked β γ st k l (evaluate c st (k+1) s) (evaluate c st (l+1) s) := by
  conv => lhs; rw [evaluate, if_neg (Nat.succ_ne_zero _), Nat.succ_sub_one]
  conv => rhs; rw [evaluate, if_neg (Nat.succ_ne_zero _), Nat.succ_sub_one]
  dsimp only
  repeat' split
  all_goals first
    | exact Or.inl ⟨rfl, rfl⟩
    | exact recur_link (isPREFIX_refl _)
    | apply recur_link; apply call_prefix; assumption

theorem lub_unique {α : Type} {s : set (llist α)} {x y : llist α}
    (hx : lprefix_lub s x) (hy : lprefix_lub s y) : x = y := by
  have h := (M5PartC.belowIff _ _).mp (hx.2 y hy.1)
  have g := (M5PartC.belowIff _ _).mp (hy.2 x hx.1)
  apply M5PartC.lext
  intro n
  cases he : x.rep n with
  | some a => exact (h n a he).symm
  | none =>
    cases hf : y.rep n with
    | none => rfl
    | some a => exact he.symm.trans (g n a hf)

end Aux.M17PartC

namespace targetProps
open HOL
open asm (Addr addr asm_config asm_ok)
open asmProps (all_pcs asserts asserts2 enc_ok encoder_correct interference_ok target target_state_rel)
open asmSem (asm_state asm_step)
open ffi (ExtCall FFI_return MappedRead MappedWrite SharedMem behaviour call_FFI ffi_result ffi_state ffiname io_event shmem_op)
open lab_to_target (ffi_offset)
open misc (all_words bytes_in_memory find_index shift_seq)
open mlstring (implode mlstring)
open targetSem (evaluate ffi_interfer_ok install_interfer_ok is_valid_mapped_read is_valid_mapped_write machine_config machine_result machine_sem mmio_pcs_min_index post_ffi_asm post_install_asm read_ffi_bytearray read_ffi_bytearrays)

/- HOL4: shift_interfer k1 (shift_interfer k2 c) = shift_interfer (k1 + k2) c -/
theorem shift_interfer_intro {γ β α : Type} (k1 : Nat) (k2 : Nat) (c : machine_config α β γ) :
    shift_interfer k1 (shift_interfer k2 c) = shift_interfer (k1 + k2) c := by
  unfold shift_interfer shift_seq
  simp only [Nat.add_assoc]

/- HOL4: ∀p. dm ⊆ dm2 ∧ bytes_in_memory p xs m dm ⇒ bytes_in_memory p xs m dm2 -/
theorem bytes_in_memory_SUBSET {α : Type} (dm : word α → Prop) (dm2 : word α → Prop) (xs : List (word (Fin 8))) (m : word α → word (Fin 8)) (p : word α) :
    SUBSET dm dm2 ∧ bytes_in_memory p xs m dm → bytes_in_memory p xs m dm2 := by
  intro h
  induction xs generalizing p with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨sub, hx, hp, ht⟩ := h
    exact ⟨hx, sub p hp, ih _ ⟨sub, ht⟩⟩

/- HOL4: ∀p. dm = dm2 DIFF pcs ∧ bytes_in_memory p xs m dm2 ∧ DISJOINT pcs {p + n2w i | i < LENGTH xs} ⇒
      bytes_in_memory p xs m dm -/
theorem bytes_in_memory_DIFF {α : Type} (dm : word α → Prop) (dm2 : word α → Prop) (pcs : word α → Prop) (xs : List (word (Fin 8))) (m : word α → word (Fin 8)) (p : word α) :
    dm = DIFF dm2 pcs ∧ bytes_in_memory p xs m dm2 ∧ DISJOINT pcs (GSPEC fun i => (word_add p (n2w i), i < LENGTH xs)) →
      bytes_in_memory p xs m dm := by
  rintro ⟨rfl, h, hd⟩
  have avoid : ∀ i, i < xs.length → ¬ pcs (p + n2w i) := by
    intro i hi hp
    have he := congrFun hd (p + n2w i)
    exact he.mp ⟨hp, i, Prod.ext rfl (propext (iff_true_intro hi).symm)⟩
  clear hd
  induction xs generalizing p with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨hx, hp, ht⟩ := h
    refine ⟨hx, ⟨hp, by simpa only [Aux.n2w_zero'] using avoid 0 (by simp)⟩, ih _ ht ?_⟩
    intro i hi
    rw [← Aux.n2w_succ_add]
    exact avoid _ (Nat.succ_lt_succ hi)

/- HOL4: ∀k mc ffi ms res i.
    find_next_interference mc ffi k ms = SOME res ⇒ find_next_interference mc ffi (k + i) ms = SOME res -/
theorem find_next_interference_mono {α β γ δ : Type} (k : Nat) (mc : machine_config α β γ) (ffi : ffi_state δ) (ms : β) (res : interference_app β × machine_config α β γ × ffi_state δ) (i : Nat) :
    find_next_interference mc ffi k ms = some res → find_next_interference mc ffi (k + i) ms = some res := by
  induction k generalizing mc ms with
  | zero => rw [find_next_interference]; simp
  | succ k ih =>
    rw [find_next_interference, find_next_interference]
    simp only [Nat.succ_add, Nat.succ_ne_zero, if_false, Nat.succ_sub_one]
    split
    · split
      · dsimp only
        split
        · exact ih _ _
        · exact id
      · exact id
    · exact id

/- HOL4: find_next_interference mc ffi k1 ms = SOME res1 ∧ find_next_interference mc ffi k2 ms = SOME res2 ⇒ res1 = res2 -/
theorem find_next_interference_unique {α β γ δ : Type} (mc : machine_config β α γ) (ffi : ffi_state δ) (k1 : Nat) (ms : α) (res1 : interference_app α × machine_config β α γ × ffi_state δ) (k2 : Nat) (res2 : interference_app α × machine_config β α γ × ffi_state δ) :
    find_next_interference mc ffi k1 ms = some res1 ∧ find_next_interference mc ffi k2 ms = some res2 → res1 = res2 := by
  rintro ⟨h₁, h₂⟩
  have a := find_next_interference_mono _ _ _ _ _ k2 h₁
  have b := find_next_interference_mono _ _ _ _ _ k1 h₂
  rw [Nat.add_comm] at b
  exact Option.some.inj (a.symm.trans b)

/- HOL4: find_next_interference mc ffi k ms = SOME res ⇒ next_interference mc ffi ms = SOME res -/
theorem next_interference_intro {α β γ δ : Type} (mc : machine_config β α γ) (ffi : ffi_state δ) (k : Nat) (ms : α) (res : interference_app α × machine_config β α γ × ffi_state δ) :
    find_next_interference mc ffi k ms = some res → next_interference mc ffi ms = some res := by
  intro h
  apply Aux.M17PartC.pick ⟨k, h⟩
  rintro y ⟨j, hj⟩
  exact find_next_interference_unique _ _ _ _ _ _ _ ⟨hj, h⟩

/- HOL4: (∀k. find_next_interference mc1 ffi1 (k + l) ms1 = find_next_interference mc2 ffi2 k ms2) ⇒
  next_interference mc1 ffi1 ms1 = next_interference mc2 ffi2 ms2 -/
theorem next_interference_shift {α β γ δ : Type} (mc1 : machine_config β α γ) (ffi1 : ffi_state δ) (l : Nat) (ms1 : α) (mc2 : machine_config β α γ) (ffi2 : ffi_state δ) (ms2 : α) :
    (∀ (k : Nat), find_next_interference mc1 ffi1 (k + l) ms1 = find_next_interference mc2 ffi2 k ms2) →
      next_interference mc1 ffi1 ms1 = next_interference mc2 ffi2 ms2 := by
  intro h
  unfold next_interference
  congr 1
  funext res
  apply propext
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, (h k).symm.trans (find_next_interference_mono _ _ _ _ _ _ hk)⟩
  · rintro ⟨k, hk⟩
    exact ⟨k + l, (h k).trans hk⟩

/- HOL4: ∀k mc ffi ms app mc' ffi'.
    find_next_interference mc ffi k ms = SOME (app,mc',ffi') ⇒
    mc'.target = mc.target ∧ mc'.callee_saved_regs = mc.callee_saved_regs ∧ mc'.ptr_reg = mc.ptr_reg -/
theorem find_next_interference_const {α β γ δ : Type} (k : Nat) (mc : machine_config α β γ) (ffi : ffi_state δ) (ms : β) (app : interference_app β) (mc' : machine_config α β γ) (ffi' : ffi_state δ) :
    find_next_interference mc ffi k ms = some (app, mc', ffi') →
      machine_config.target mc' = machine_config.target mc ∧
        machine_config.callee_saved_regs mc' = machine_config.callee_saved_regs mc ∧
          machine_config.ptr_reg mc' = machine_config.ptr_reg mc := by
  induction k generalizing mc ms with
  | zero => rw [find_next_interference]; simp
  | succ k ih =>
    rw [find_next_interference]
    simp only [Nat.succ_ne_zero, if_false, Nat.succ_sub_one]
    split
    · split
      · dsimp only
        split
        · exact ih _ _
        · simp
      · simp
    · intro h
      repeat' first | contradiction | (split at h) | (cases h; exact ⟨rfl, rfl, rfl⟩)

/- HOL4: next_interference mc ffi ms = SOME (app,mc',ffi') ⇒
  mc'.target = mc.target ∧ mc'.callee_saved_regs = mc.callee_saved_regs ∧ mc'.ptr_reg = mc.ptr_reg -/
theorem next_interference_const {α β γ δ : Type} (mc : machine_config β α γ) (ffi : ffi_state δ) (ms : α) (app : interference_app α) (mc' : machine_config β α γ) (ffi' : ffi_state δ) :
    next_interference mc ffi ms = some (app, mc', ffi') →
      machine_config.target mc' = machine_config.target mc ∧
        machine_config.callee_saved_regs mc' = machine_config.callee_saved_regs mc ∧
          machine_config.ptr_reg mc' = machine_config.ptr_reg mc := by
  intro h
  obtain ⟨k, hk⟩ := Aux.M17PartC.picked h
  exact find_next_interference_const _ _ _ _ _ _ _ hk

/- HOL4: next_interference mc1 ffi1 ms1 = next_interference mc2 ffi2 ms2 ⇒
  ∀n. interference_app_seq mc1 ffi1 ms1 n = interference_app_seq mc2 ffi2 ms2 n -/
theorem interference_app_seq_EQ {α β γ δ : Type} (mc1 : machine_config β α γ) (ffi1 : ffi_state δ) (ms1 : α) (mc2 : machine_config β α γ) (ffi2 : ffi_state δ) (ms2 : α) :
    next_interference mc1 ffi1 ms1 = next_interference mc2 ffi2 ms2 →
      ∀ (n : Nat), interference_app_seq mc1 ffi1 ms1 n = interference_app_seq mc2 ffi2 ms2 n := by
  intro h n
  cases n <;> simp only [interference_app_seq, h]

/- HOL4: next_interference mc ffi ms = SOME (app,mc',ffi') ⇒
  ∀n. interference_app_seq mc ffi ms (SUC n) = interference_app_seq mc' ffi' (app_post app) n -/
theorem interference_app_seq_tail {α β γ δ : Type} (mc : machine_config β α γ) (ffi : ffi_state δ) (ms : α) (app : interference_app α) (mc' : machine_config β α γ) (ffi' : ffi_state δ) :
    next_interference mc ffi ms = some (app, mc', ffi') →
      ∀ (n : Nat), interference_app_seq mc ffi ms (Nat.succ n) = interference_app_seq mc' ffi' (app_post app) n := by
  intro h n
  simp only [interference_app_seq, h]

/- HOL4: ∀i m. interference_count P mc ffi ms m ≤ interference_count P mc ffi ms (m + i) -/
theorem interference_count_mono {α β γ δ : Type} (P : interference_app α → Prop) (mc : machine_config β α γ) (ffi : ffi_state δ) (ms : α) (i : Nat) (m : Nat) :
    interference_count P mc ffi ms m ≤ interference_count P mc ffi ms (m + i) := by
  induction i with
  | zero => exact Nat.le_refl _
  | succ i ih =>
    rw [Nat.add_succ, interference_count]
    exact Nat.le_trans ih (Nat.le_add_right _ _)

/- HOL4: interference_app_seq mc ffi ms n = SOME (app,mc',ffi') ∧ P app ∧ n < n2 ⇒
  interference_count P mc ffi ms n < interference_count P mc ffi ms n2 -/
theorem interference_count_lt {α β γ δ : Type} (mc : machine_config β α γ) (ffi : ffi_state δ) (ms : α) (n : Nat) (app : interference_app α) (mc' : machine_config β α γ) (ffi' : ffi_state δ) (P : interference_app α → Prop) (n2 : Nat) :
    interference_app_seq mc ffi ms n = some (app, mc', ffi') ∧ P app ∧ n < n2 →
      interference_count P mc ffi ms n < interference_count P mc ffi ms n2 := by
  rintro ⟨h, hp, hn⟩
  have hm := interference_count_mono P mc ffi ms (n2 - (n + 1)) (n + 1)
  rw [Nat.add_sub_of_le hn, interference_count, h] at hm
  simpa [hp] using hm

/- HOL4: interference_app_seq mc ffi ms n1 = SOME (app1,mc1',ffi1') ∧ P app1 ∧
  interference_app_seq mc ffi ms n2 = SOME (app2,mc2',ffi2') ∧ P app2 ∧
  interference_count P mc ffi ms n1 = interference_count P mc ffi ms n2 ⇒
  n1 = n2 -/
theorem interference_pos_unique {α β γ δ : Type} (mc : machine_config β α γ) (ffi : ffi_state δ) (ms : α) (n1 : Nat) (app1 : interference_app α) (mc1' : machine_config β α γ) (ffi1' : ffi_state δ) (P : interference_app α → Prop) (n2 : Nat) (app2 : interference_app α) (mc2' : machine_config β α γ) (ffi2' : ffi_state δ) :
    interference_app_seq mc ffi ms n1 = some (app1, mc1', ffi1') ∧
        P app1 ∧
          interference_app_seq mc ffi ms n2 = some (app2, mc2', ffi2') ∧
            P app2 ∧ interference_count P mc ffi ms n1 = interference_count P mc ffi ms n2 →
      n1 = n2 := by
  rintro ⟨h, hp, h', hp', he⟩
  by_cases hl : n1 < n2
  · exact False.elim ((Nat.ne_of_lt (interference_count_lt _ _ _ _ _ _ _ _ _ ⟨h, hp, hl⟩)) he)
  by_cases hg : n2 < n1
  · exact False.elim ((Nat.ne_of_lt (interference_count_lt _ _ _ _ _ _ _ _ _ ⟨h', hp', hg⟩)) he.symm)
  omega

/- HOL4: next_interference mc ffi ms = SOME (app0,mcc,ffic) ⇒
  ∀n. interference_count P mc ffi ms (SUC n) =
      (if P app0 then 1 else 0) + interference_count P mcc ffic (app_post app0) n -/
theorem interference_count_tail {α β γ δ : Type} (mc : machine_config β α γ) (ffi : ffi_state δ) (ms : α) (app0 : interference_app α) (mcc : machine_config β α γ) (ffic : ffi_state δ) (P : interference_app α → Prop) :
    next_interference mc ffi ms = some (app0, mcc, ffic) →
      ∀ (n : Nat),
        interference_count P mc ffi ms (Nat.succ n) =
          (if P app0 then 1 else 0) + interference_count P mcc ffic (app_post app0) n := by
  intro h n
  induction n with
  | zero => simp [interference_count, interference_app_seq, h]
  | succ n ih =>
    rw [interference_count, ih, interference_app_seq_tail _ _ _ _ _ _ h, Nat.add_assoc,
      interference_count]

/- HOL4: next_interference mc ffi ms = SOME (app0,mcc,ffic) ∧ P app0 ⇒ interference_pos P mc ffi ms 0 = SOME 0 -/
theorem interference_pos_head {α β γ δ : Type} (mc : machine_config β α γ) (ffi : ffi_state δ) (ms : α) (app0 : interference_app α) (mcc : machine_config β α γ) (ffic : ffi_state δ) (P : interference_app α → Prop) :
    next_interference mc ffi ms = some (app0, mcc, ffic) ∧ P app0 → interference_pos P mc ffi ms 0 = some 0 := by
  rintro ⟨h, hp⟩
  apply Aux.M17PartC.pick
  · exact ⟨rfl, app0, mcc, ffic, h, hp⟩
  · rintro n ⟨he, a, m, f, ha, pa⟩
    exact interference_pos_unique mc ffi ms n a m f P 0 app0 mcc ffic ⟨ha, pa, h, hp, he⟩

/- HOL4: next_interference mc ffi ms = SOME (app0,mcc,ffic) ∧ P app0 ⇒
  interference_pos P mc ffi ms (SUC k) = OPTION_MAP SUC (interference_pos P mcc ffic (app_post app0) k) -/
theorem interference_pos_tail_hit {α β γ δ : Type} (mc : machine_config β α γ) (ffi : ffi_state δ) (ms : α) (app0 : interference_app α) (mcc : machine_config β α γ) (ffic : ffi_state δ) (P : interference_app α → Prop) (k : Nat) :
    next_interference mc ffi ms = some (app0, mcc, ffic) ∧ P app0 →
      interference_pos P mc ffi ms (Nat.succ k) = OPTION_MAP Nat.succ (interference_pos P mcc ffic (app_post app0) k) := by
  rintro ⟨h, hp⟩
  apply Aux.M17PartC.pick_succ
  · simp [interference_count, interference_app_seq, h, hp]
  · intro n
    simp only [interference_count_tail _ _ _ _ _ _ P h, interference_app_seq_tail _ _ _ _ _ _ h,
      hp, if_true, Nat.add_comm 1, Nat.succ_eq_add_one, Nat.add_right_cancel_iff]
  · rintro a b ⟨ha, x, m, f, hx, px⟩ ⟨hb, y, m', f', hy, py⟩
    exact interference_pos_unique _ _ _ _ _ _ _ _ _ _ _ _ ⟨hx, px, hy, py, ha.trans hb.symm⟩

/- HOL4: next_interference mc ffi ms = SOME (app0,mcc,ffic) ∧ ¬P app0 ⇒
  interference_pos P mc ffi ms k = OPTION_MAP SUC (interference_pos P mcc ffic (app_post app0) k) -/
theorem interference_pos_tail_miss {α β γ δ : Type} (mc : machine_config β α γ) (ffi : ffi_state δ) (ms : α) (app0 : interference_app α) (mcc : machine_config β α γ) (ffic : ffi_state δ) (P : interference_app α → Prop) (k : Nat) :
    next_interference mc ffi ms = some (app0, mcc, ffic) ∧ ¬P app0 →
      interference_pos P mc ffi ms k = OPTION_MAP Nat.succ (interference_pos P mcc ffic (app_post app0) k) := by
  rintro ⟨h, hp⟩
  apply Aux.M17PartC.pick_succ
  · simp [interference_count, interference_app_seq, h, hp]
  · intro n
    simp only [interference_count_tail _ _ _ _ _ _ P h, interference_app_seq_tail _ _ _ _ _ _ h,
      hp, if_false, Nat.zero_add]
  · rintro a b ⟨ha, x, m, f, hx, px⟩ ⟨hb, y, m', f', hy, py⟩
    exact interference_pos_unique _ _ _ _ _ _ _ _ _ _ _ _ ⟨hx, px, hy, py, ha.trans hb.symm⟩

/- HOL4: next_interference mc ffi ms = SOME (FfiApp index new_bytes ms_pre ms_post,mc',ffi') ⇒
  target_io_regs mc ffi ms 0 name r =
  (if MEM r mc.callee_saved_regs ∨ ¬(r < mc.target.config.reg_count) ∨ MEM r mc.target.config.avoid_regs then NONE
   else SOME (mc.target.get_reg ms_post r)) ∧ target_io_fp_regs mc ffi ms 0 i = mc.target.get_fp_reg ms_post i ∧
  target_io_regs mc ffi ms (SUC k) name r = target_io_regs mc' ffi' ms_post k name r ∧
  target_io_fp_regs mc ffi ms (SUC k) i = target_io_fp_regs mc' ffi' ms_post k i ∧
  target_cc_regs mc ffi ms k r = target_cc_regs mc' ffi' ms_post k r ∧
  target_cc_fp_regs mc ffi ms k i = target_cc_fp_regs mc' ffi' ms_post k i -/
theorem constructed_oracles_ffi_step {α β γ δ : Type} (mc : machine_config β α γ) (ffi : ffi_state δ) (ms : α) (index : Nat) (new_bytes : List (word (Fin 8))) (ms_pre : α) (ms_post : α) (mc' : machine_config β α γ) (ffi' : ffi_state δ) (name : ffiname) (r : Nat) (i : Nat) (k : Nat) :
    next_interference mc ffi ms = some (interference_app.FfiApp index new_bytes ms_pre ms_post, mc', ffi') →
      (target_io_regs mc ffi ms 0 name r =
          if
              MEM r (machine_config.callee_saved_regs mc) ∨
                ¬r < asm_config.reg_count (target.config (machine_config.target mc)) ∨
                  MEM r (asm_config.avoid_regs (target.config (machine_config.target mc))) then
            none
          else some (target.get_reg (machine_config.target mc) ms_post r)) ∧
        target_io_fp_regs mc ffi ms 0 i = target.get_fp_reg (machine_config.target mc) ms_post i ∧
          target_io_regs mc ffi ms (Nat.succ k) name r = target_io_regs mc' ffi' ms_post k name r ∧
            target_io_fp_regs mc ffi ms (Nat.succ k) i = target_io_fp_regs mc' ffi' ms_post k i ∧
              target_cc_regs mc ffi ms k r = target_cc_regs mc' ffi' ms_post k r ∧
                target_cc_fp_regs mc ffi ms k i = target_cc_fp_regs mc' ffi' ms_post k i := by
  intro h
  obtain ⟨ht, hc, hr⟩ := next_interference_const _ _ _ _ _ _ h
  have head := interference_pos_head _ _ _ _ _ _ is_ffi_app ⟨h, by simp [is_ffi_app]⟩
  have hit := interference_pos_tail_hit _ _ _ _ _ _ is_ffi_app k ⟨h, by simp [is_ffi_app]⟩
  have miss := interference_pos_tail_miss _ _ _ _ _ _ (fun a => ¬is_ffi_app a) k ⟨h, by simp [is_ffi_app]⟩
  simp only [app_post] at hit miss
  unfold target_io_regs target_io_fp_regs target_cc_regs target_cc_fp_regs
  rw [head, hit, miss]
  cases interference_pos is_ffi_app mc' ffi' ms_post k <;>
    cases interference_pos (fun a => ¬is_ffi_app a) mc' ffi' ms_post k <;>
    simp only [OPTION_MAP, interference_app_seq, app_post, h, ht, hc, hr, and_self]

/- HOL4: next_interference mc ffi ms = SOME (InstallApp bytes ms_pre ms_post,mc',ffi') ⇒
  target_cc_regs mc ffi ms 0 r =
  (if
     MEM r mc.callee_saved_regs ∨ r = mc.ptr_reg ∨ ¬(r < mc.target.config.reg_count) ∨ MEM r mc.target.config.avoid_regs
   then
     NONE
   else SOME (mc.target.get_reg ms_post r)) ∧ target_cc_fp_regs mc ffi ms 0 i = mc.target.get_fp_reg ms_post i ∧
  target_cc_regs mc ffi ms (SUC k) r = target_cc_regs mc' ffi' ms_post k r ∧
  target_cc_fp_regs mc ffi ms (SUC k) i = target_cc_fp_regs mc' ffi' ms_post k i ∧
  target_io_regs mc ffi ms k name r = target_io_regs mc' ffi' ms_post k name r ∧
  target_io_fp_regs mc ffi ms k i = target_io_fp_regs mc' ffi' ms_post k i -/
theorem constructed_oracles_cc_step {α β γ δ : Type} (mc : machine_config β α γ) (ffi : ffi_state δ) (ms : α) (bytes : List (word (Fin 8))) (ms_pre : α) (ms_post : α) (mc' : machine_config β α γ) (ffi' : ffi_state δ) (r : Nat) (i : Nat) (k : Nat) (name : ffiname) :
    next_interference mc ffi ms = some (interference_app.InstallApp bytes ms_pre ms_post, mc', ffi') →
      (target_cc_regs mc ffi ms 0 r =
          if
              MEM r (machine_config.callee_saved_regs mc) ∨
                r = machine_config.ptr_reg mc ∨
                  ¬r < asm_config.reg_count (target.config (machine_config.target mc)) ∨
                    MEM r (asm_config.avoid_regs (target.config (machine_config.target mc))) then
            none
          else some (target.get_reg (machine_config.target mc) ms_post r)) ∧
        target_cc_fp_regs mc ffi ms 0 i = target.get_fp_reg (machine_config.target mc) ms_post i ∧
          target_cc_regs mc ffi ms (Nat.succ k) r = target_cc_regs mc' ffi' ms_post k r ∧
            target_cc_fp_regs mc ffi ms (Nat.succ k) i = target_cc_fp_regs mc' ffi' ms_post k i ∧
              target_io_regs mc ffi ms k name r = target_io_regs mc' ffi' ms_post k name r ∧
                target_io_fp_regs mc ffi ms k i = target_io_fp_regs mc' ffi' ms_post k i := by
  intro h
  obtain ⟨ht, hc, hr⟩ := next_interference_const _ _ _ _ _ _ h
  have head := interference_pos_head _ _ _ _ _ _ (fun a => ¬is_ffi_app a) ⟨h, by simp [is_ffi_app]⟩
  have hit := interference_pos_tail_hit _ _ _ _ _ _ (fun a => ¬is_ffi_app a) k ⟨h, by simp [is_ffi_app]⟩
  have miss := interference_pos_tail_miss _ _ _ _ _ _ is_ffi_app k ⟨h, by simp [is_ffi_app]⟩
  simp only [app_post] at hit miss
  unfold target_io_regs target_io_fp_regs target_cc_regs target_cc_fp_regs
  rw [head, hit, miss]
  cases interference_pos is_ffi_app mc' ffi' ms_post k <;>
    cases interference_pos (fun a => ¬is_ffi_app a) mc' ffi' ms_post k <;>
    simp only [OPTION_MAP, interference_app_seq, app_post, h, ht, hc, hr, and_self]

/- HOL4: next_interference mc1 ffi1 ms1 = next_interference mc2 ffi2 ms2 ⇒
  ∀n. interference_count P mc1 ffi1 ms1 n = interference_count P mc2 ffi2 ms2 n -/
theorem interference_count_EQ {α β γ δ : Type} (mc1 : machine_config β α γ) (ffi1 : ffi_state δ) (ms1 : α) (mc2 : machine_config β α γ) (ffi2 : ffi_state δ) (ms2 : α) (P : interference_app α → Prop) :
    next_interference mc1 ffi1 ms1 = next_interference mc2 ffi2 ms2 →
      ∀ (n : Nat), interference_count P mc1 ffi1 ms1 n = interference_count P mc2 ffi2 ms2 n := by
  intro h n
  induction n with
  | zero => rfl
  | succ n ih => rw [interference_count, interference_count, ih, interference_app_seq_EQ _ _ _ _ _ _ h]

/- HOL4: next_interference mc1 ffi1 ms1 = next_interference mc2 ffi2 ms2 ∧ mc1.target = mc2.target ∧
  mc1.callee_saved_regs = mc2.callee_saved_regs ∧ mc1.ptr_reg = mc2.ptr_reg ⇒
  target_io_regs mc1 ffi1 ms1 = target_io_regs mc2 ffi2 ms2 ∧
  target_io_fp_regs mc1 ffi1 ms1 = target_io_fp_regs mc2 ffi2 ms2 ∧
  target_cc_regs mc1 ffi1 ms1 = target_cc_regs mc2 ffi2 ms2 ∧
  target_cc_fp_regs mc1 ffi1 ms1 = target_cc_fp_regs mc2 ffi2 ms2 -/
theorem constructed_oracles_EQ {α β γ δ : Type} (mc1 : machine_config β α γ) (ffi1 : ffi_state δ) (ms1 : α) (mc2 : machine_config β α γ) (ffi2 : ffi_state δ) (ms2 : α) :
    next_interference mc1 ffi1 ms1 = next_interference mc2 ffi2 ms2 ∧
        machine_config.target mc1 = machine_config.target mc2 ∧
          machine_config.callee_saved_regs mc1 = machine_config.callee_saved_regs mc2 ∧
            machine_config.ptr_reg mc1 = machine_config.ptr_reg mc2 →
      target_io_regs mc1 ffi1 ms1 = target_io_regs mc2 ffi2 ms2 ∧
        target_io_fp_regs mc1 ffi1 ms1 = target_io_fp_regs mc2 ffi2 ms2 ∧
          target_cc_regs mc1 ffi1 ms1 = target_cc_regs mc2 ffi2 ms2 ∧
            target_cc_fp_regs mc1 ffi1 ms1 = target_cc_fp_regs mc2 ffi2 ms2 := by
  rintro ⟨h, ht, hc, hr⟩
  have he := interference_app_seq_EQ _ _ _ _ _ _ h
  have hf (P : interference_app α → Prop) := interference_count_EQ _ _ _ _ _ _ P h
  unfold target_io_regs target_io_fp_regs target_cc_regs target_cc_fp_regs interference_pos
  simp only [he, hf, ht, hc, hr, and_self]

/- HOL4: MEM r mc.callee_saved_regs ⇒ target_io_regs mc ffi ms k name r = NONE -/
theorem target_io_regs_callee_saved {α β γ δ : Type} (r : Nat) (mc : machine_config α β γ) (ffi : ffi_state δ) (ms : β) (k : Nat) (name : ffiname) :
    MEM r (machine_config.callee_saved_regs mc) → target_io_regs mc ffi ms k name r = none := by
  intro h
  unfold target_io_regs
  repeat' first | rfl | exact if_pos (Or.inl h) | split

/- HOL4: MEM r mc.callee_saved_regs ⇒ target_cc_regs mc ffi ms k r = NONE -/
theorem target_cc_regs_callee_saved {α β γ δ : Type} (r : Nat) (mc : machine_config α β γ) (ffi : ffi_state δ) (ms : β) (k : Nat) :
    MEM r (machine_config.callee_saved_regs mc) → target_cc_regs mc ffi ms k r = none := by
  intro h
  unfold target_cc_regs
  repeat' first | rfl | exact if_pos (Or.inl h) | split

/- HOL4: mc.target.get_pc ms ∉ mc.prog_addresses DIFF set mc.ffi_entry_pcs ∧ mc.target.get_pc ms ≠ mc.halt_pc ∧
  mc.target.get_pc ms ≠ mc.install_pc ∧ find_index (mc.target.get_pc ms) mc.ffi_entry_pcs 0 = SOME index ∧
  mc.ffi_names❲index❳ = ExtCall name ∧ ALOOKUP mc.mmio_info index = NONE ∧
  read_ffi_bytearrays mc ms = (SOME bytes,SOME bytes2) ∧
  call_FFI ffi (ExtCall name) bytes bytes2 = FFI_return new_ffi new_bytes ⇒
  next_interference mc ffi ms =
  SOME
    (FfiApp index new_bytes ms (mc.ffi_interfer 0 (index,new_bytes,ms)),
     mc with ffi_interfer := shift_seq 1 mc.ffi_interfer,new_ffi) -/
theorem next_interference_ExtCall {α β γ δ : Type} (mc : machine_config α β γ) (ms : β) (index : Nat) (name : mlstring) (bytes : List (word (Fin 8))) (bytes2 : List (word (Fin 8))) (ffi : ffi_state δ) (new_ffi : ffi_state δ) (new_bytes : List (word (Fin 8))) :
    ¬IN (target.get_pc (machine_config.target mc) ms)
            (DIFF (machine_config.prog_addresses mc) (LIST_TO_SET (machine_config.ffi_entry_pcs mc))) ∧
        ¬target.get_pc (machine_config.target mc) ms = machine_config.halt_pc mc ∧
          ¬target.get_pc (machine_config.target mc) ms = machine_config.install_pc mc ∧
            find_index (target.get_pc (machine_config.target mc) ms) (machine_config.ffi_entry_pcs mc) 0 = some index ∧
              EL index (machine_config.ffi_names mc) = ExtCall name ∧
                ALOOKUP (machine_config.mmio_info mc) index = none ∧
                  read_ffi_bytearrays mc ms = (some bytes, some bytes2) ∧
                    call_FFI ffi (ExtCall name) bytes bytes2 = FFI_return new_ffi new_bytes →
      next_interference mc ffi ms =
        some
          (interference_app.FfiApp index new_bytes ms (machine_config.ffi_interfer mc 0 (index, new_bytes, ms)),
            { mc with ffi_interfer := shift_seq 1 (machine_config.ffi_interfer mc) }, new_ffi) := by
  rintro ⟨hp, hh, hi, hf, he, ha, hb, hc⟩
  apply next_interference_intro _ _ 1
  rw [find_next_interference, if_neg (by decide), if_neg hp, if_neg hh, if_neg hi]
  simp only [hf, he, ha, hb, hc, targetSem.apply_oracle]

/- HOL4: mc.target.get_pc ms ∉ mc.prog_addresses DIFF set mc.ffi_entry_pcs ∧ mc.target.get_pc ms ≠ mc.halt_pc ∧
  mc.target.get_pc ms = mc.install_pc ∧ read_ffi_bytearray mc mc.ptr_reg mc.len_reg ms = SOME bytes ⇒
  next_interference mc ffi ms =
  SOME
    (InstallApp bytes ms (mc.install_interfer 0 (bytes,ms)),mc with install_interfer := shift_seq 1 mc.install_interfer,
     ffi) -/
theorem next_interference_install {α β γ δ : Type} (mc : machine_config α β γ) (ms : β) (bytes : List (word (Fin 8))) (ffi : ffi_state δ) :
    ¬IN (target.get_pc (machine_config.target mc) ms)
            (DIFF (machine_config.prog_addresses mc) (LIST_TO_SET (machine_config.ffi_entry_pcs mc))) ∧
        ¬target.get_pc (machine_config.target mc) ms = machine_config.halt_pc mc ∧
          target.get_pc (machine_config.target mc) ms = machine_config.install_pc mc ∧
            read_ffi_bytearray mc (machine_config.ptr_reg mc) (machine_config.len_reg mc) ms = some bytes →
      next_interference mc ffi ms =
        some
          (interference_app.InstallApp bytes ms (machine_config.install_interfer mc 0 (bytes, ms)),
            { mc with install_interfer := shift_seq 1 (machine_config.install_interfer mc) }, ffi) := by
  rintro ⟨hp, hh, hi, hb⟩
  apply next_interference_intro _ _ 1
  rw [find_next_interference, if_neg (by decide), if_neg hp, if_neg hh, if_pos hi, hb]
  rfl

/- HOL4: mc.target.get_pc ms ∉ mc.prog_addresses DIFF set mc.ffi_entry_pcs ∧ mc.target.get_pc ms ≠ mc.halt_pc ∧
  mc.target.get_pc ms ≠ mc.install_pc ∧ find_index (mc.target.get_pc ms) mc.ffi_entry_pcs 0 = SOME index ∧
  mc.ffi_names❲index❳ = SharedMem MappedRead ∧ ALOOKUP mc.mmio_info index = SOME (nb,Addr r off,reg,pc') ∧
  (nb = 0w ⇒ w2n (mc.target.get_reg ms r + i2w off) MOD (dimindex (:β) DIV 8) = 0) ∧
  mc.target.get_reg ms r + i2w off ∈ mc.shared_addresses ∧
  is_valid_mapped_read (mc.target.get_pc ms) nb (Addr r off) reg pc' mc.target ms mc.prog_addresses ∧
  call_FFI ffi mc.ffi_names❲index❳ [nb] (word_to_bytes (mc.target.get_reg ms r + i2w off) F) =
  FFI_return new_ffi new_bytes ⇒
  next_interference mc ffi ms =
  SOME
    (FfiApp index new_bytes ms (mc.ffi_interfer 0 (index,new_bytes,ms)),
     mc with ffi_interfer := shift_seq 1 mc.ffi_interfer,new_ffi) -/
theorem next_interference_MappedRead {α β γ δ : Type} (mc : machine_config β α γ) (ms : α) (index : Nat) (nb : word (Fin 8)) (r : Nat) (off : Int) (reg : Nat) (pc' : word β) (ffi : ffi_state δ) (new_ffi : ffi_state δ) (new_bytes : List (word (Fin 8))) :
    ¬IN (target.get_pc (machine_config.target mc) ms)
            (DIFF (machine_config.prog_addresses mc) (LIST_TO_SET (machine_config.ffi_entry_pcs mc))) ∧
        ¬target.get_pc (machine_config.target mc) ms = machine_config.halt_pc mc ∧
          ¬target.get_pc (machine_config.target mc) ms = machine_config.install_pc mc ∧
            find_index (target.get_pc (machine_config.target mc) ms) (machine_config.ffi_entry_pcs mc) 0 = some index ∧
              EL index (machine_config.ffi_names mc) = SharedMem MappedRead ∧
                ALOOKUP (machine_config.mmio_info mc) index = some (nb, Addr r off, reg, pc') ∧
                  (nb = n2w 0 →
                      w2n (word_add (target.get_reg (machine_config.target mc) ms r) (i2w off)) % (dimindex β / 8) = 0) ∧
                    IN (word_add (target.get_reg (machine_config.target mc) ms r) (i2w off))
                        (machine_config.shared_addresses mc) ∧
                      is_valid_mapped_read (target.get_pc (machine_config.target mc) ms) nb (Addr r off) reg pc'
                          (machine_config.target mc) ms (machine_config.prog_addresses mc) ∧
                        call_FFI ffi (EL index (machine_config.ffi_names mc)) [nb]
                            (word_to_bytes (word_add (target.get_reg (machine_config.target mc) ms r) (i2w off)) False) =
                          FFI_return new_ffi new_bytes →
      next_interference mc ffi ms =
        some
          (interference_app.FfiApp index new_bytes ms (machine_config.ffi_interfer mc 0 (index, new_bytes, ms)),
            { mc with ffi_interfer := shift_seq 1 (machine_config.ffi_interfer mc) }, new_ffi) := by
  rintro ⟨hp, hh, hi, hf, he, ha, hal, hs, hv, hc⟩
  apply next_interference_intro _ _ 1
  rw [find_next_interference, if_neg (by decide), if_neg hp, if_neg hh, if_neg hi]
  rw [he] at hc
  have hal' : (if nb = n2w 0 then
      w2n (word_add (mc.target.get_reg ms r) (i2w off)) % (dimindex β / 8) = 0 else True) := by
    split
    · exact hal (by assumption)
    · trivial
  simp only [hf, he, ha, if_pos (And.intro hal' (And.intro hs hv)), hc, targetSem.apply_oracle]

/- HOL4: mc.target.get_pc ms ∉ mc.prog_addresses DIFF set mc.ffi_entry_pcs ∧ mc.target.get_pc ms ≠ mc.halt_pc ∧
  mc.target.get_pc ms ≠ mc.install_pc ∧ find_index (mc.target.get_pc ms) mc.ffi_entry_pcs 0 = SOME index ∧
  mc.ffi_names❲index❳ = SharedMem MappedWrite ∧ ALOOKUP mc.mmio_info index = SOME (nb,Addr r off,reg,pc') ∧
  (nb = 0w ⇒ w2n (mc.target.get_reg ms r + i2w off) MOD (dimindex (:β) DIV 8) = 0) ∧
  mc.target.get_reg ms r + i2w off ∈ mc.shared_addresses ∧
  is_valid_mapped_write (mc.target.get_pc ms) nb (Addr r off) reg pc' mc.target ms mc.prog_addresses ∧
  call_FFI ffi mc.ffi_names❲index❳ [nb]
    ((let w = mc.target.get_reg ms reg in if nb = 0w then word_to_bytes w F else word_to_bytes_aux (w2n nb) w F) ++
     word_to_bytes (mc.target.get_reg ms r + i2w off) F) = FFI_return new_ffi new_bytes ⇒
  next_interference mc ffi ms =
  SOME
    (FfiApp index new_bytes ms (mc.ffi_interfer 0 (index,new_bytes,ms)),
     mc with ffi_interfer := shift_seq 1 mc.ffi_interfer,new_ffi) -/
theorem next_interference_MappedWrite {α β γ δ : Type} (mc : machine_config β α γ) (ms : α) (index : Nat) (nb : word (Fin 8)) (r : Nat) (off : Int) (reg : Nat) (pc' : word β) (ffi : ffi_state δ) (new_ffi : ffi_state δ) (new_bytes : List (word (Fin 8))) :
    ¬IN (target.get_pc (machine_config.target mc) ms)
            (DIFF (machine_config.prog_addresses mc) (LIST_TO_SET (machine_config.ffi_entry_pcs mc))) ∧
        ¬target.get_pc (machine_config.target mc) ms = machine_config.halt_pc mc ∧
          ¬target.get_pc (machine_config.target mc) ms = machine_config.install_pc mc ∧
            find_index (target.get_pc (machine_config.target mc) ms) (machine_config.ffi_entry_pcs mc) 0 = some index ∧
              EL index (machine_config.ffi_names mc) = SharedMem MappedWrite ∧
                ALOOKUP (machine_config.mmio_info mc) index = some (nb, Addr r off, reg, pc') ∧
                  (nb = n2w 0 →
                      w2n (word_add (target.get_reg (machine_config.target mc) ms r) (i2w off)) % (dimindex β / 8) = 0) ∧
                    IN (word_add (target.get_reg (machine_config.target mc) ms r) (i2w off))
                        (machine_config.shared_addresses mc) ∧
                      is_valid_mapped_write (target.get_pc (machine_config.target mc) ms) nb (Addr r off) reg pc'
                          (machine_config.target mc) ms (machine_config.prog_addresses mc) ∧
                        call_FFI ffi (EL index (machine_config.ffi_names mc)) [nb]
                            (APPEND
                              (let w := target.get_reg (machine_config.target mc) ms reg;
                              if nb = n2w 0 then word_to_bytes w False else word_to_bytes_aux (w2n nb) w False)
                              (word_to_bytes (word_add (target.get_reg (machine_config.target mc) ms r) (i2w off))
                                False)) =
                          FFI_return new_ffi new_bytes →
      next_interference mc ffi ms =
        some
          (interference_app.FfiApp index new_bytes ms (machine_config.ffi_interfer mc 0 (index, new_bytes, ms)),
            { mc with ffi_interfer := shift_seq 1 (machine_config.ffi_interfer mc) }, new_ffi) := by
  rintro ⟨hp, hh, hi, hf, he, ha, hal, hs, hv, hc⟩
  apply next_interference_intro _ _ 1
  rw [find_next_interference, if_neg (by decide), if_neg hp, if_neg hh, if_neg hi]
  rw [he] at hc
  have hal' : (if nb = n2w 0 then
      w2n (word_add (mc.target.get_reg ms r) (i2w off)) % (dimindex β / 8) = 0 else True) := by
    split
    · exact hal (by assumption)
    · trivial
  simp only [hf, he, ha, if_pos (And.intro hal' (And.intro hs hv)), hc, targetSem.apply_oracle]

/- HOL4: mc.target.get_pc ms ∉ mc.prog_addresses DIFF set mc.ffi_entry_pcs ∧ mc.target.get_pc ms ≠ mc.halt_pc ∧
  mc.target.get_pc ms ≠ mc.install_pc ∧ find_index (mc.target.get_pc ms) mc.ffi_entry_pcs 0 = SOME index ∧
  mc.ffi_names❲index❳ = SharedMem op ∧ ALOOKUP mc.mmio_info index = SOME (nb,Addr r off,reg,pc') ∧
  (nb = 0w ⇒ w2n (mc.target.get_reg ms r + i2w off) MOD (dimindex (:β) DIV 8) = 0) ∧
  mc.target.get_reg ms r + i2w off ∈ mc.shared_addresses ∧
  (op = MappedRead ⇒
   is_valid_mapped_read (mc.target.get_pc ms) nb (Addr r off) reg pc' mc.target ms mc.prog_addresses ∧
   call_FFI ffi mc.ffi_names❲index❳ [nb] (word_to_bytes (mc.target.get_reg ms r + i2w off) F) =
   FFI_return new_ffi new_bytes) ∧
  (op = MappedWrite ⇒
   is_valid_mapped_write (mc.target.get_pc ms) nb (Addr r off) reg pc' mc.target ms mc.prog_addresses ∧
   call_FFI ffi mc.ffi_names❲index❳ [nb]
     ((let w = mc.target.get_reg ms reg in if nb = 0w then word_to_bytes w F else word_to_bytes_aux (w2n nb) w F) ++
      word_to_bytes (mc.target.get_reg ms r + i2w off) F) = FFI_return new_ffi new_bytes) ⇒
  next_interference mc ffi ms =
  SOME
    (FfiApp index new_bytes ms (mc.ffi_interfer 0 (index,new_bytes,ms)),
     mc with ffi_interfer := shift_seq 1 mc.ffi_interfer,new_ffi) -/
theorem next_interference_SharedMem {α β γ δ : Type} (mc : machine_config β α γ) (ms : α) (index : Nat) (op : shmem_op) (nb : word (Fin 8)) (r : Nat) (off : Int) (reg : Nat) (pc' : word β) (ffi : ffi_state δ) (new_ffi : ffi_state δ) (new_bytes : List (word (Fin 8))) :
    ¬IN (target.get_pc (machine_config.target mc) ms)
            (DIFF (machine_config.prog_addresses mc) (LIST_TO_SET (machine_config.ffi_entry_pcs mc))) ∧
        ¬target.get_pc (machine_config.target mc) ms = machine_config.halt_pc mc ∧
          ¬target.get_pc (machine_config.target mc) ms = machine_config.install_pc mc ∧
            find_index (target.get_pc (machine_config.target mc) ms) (machine_config.ffi_entry_pcs mc) 0 = some index ∧
              EL index (machine_config.ffi_names mc) = SharedMem op ∧
                ALOOKUP (machine_config.mmio_info mc) index = some (nb, Addr r off, reg, pc') ∧
                  (nb = n2w 0 →
                      w2n (word_add (target.get_reg (machine_config.target mc) ms r) (i2w off)) % (dimindex β / 8) = 0) ∧
                    IN (word_add (target.get_reg (machine_config.target mc) ms r) (i2w off))
                        (machine_config.shared_addresses mc) ∧
                      (op = MappedRead →
                          is_valid_mapped_read (target.get_pc (machine_config.target mc) ms) nb (Addr r off) reg pc'
                              (machine_config.target mc) ms (machine_config.prog_addresses mc) ∧
                            call_FFI ffi (EL index (machine_config.ffi_names mc)) [nb]
                                (word_to_bytes (word_add (target.get_reg (machine_config.target mc) ms r) (i2w off))
                                  False) =
                              FFI_return new_ffi new_bytes) ∧
                        (op = MappedWrite →
                          is_valid_mapped_write (target.get_pc (machine_config.target mc) ms) nb (Addr r off) reg pc'
                              (machine_config.target mc) ms (machine_config.prog_addresses mc) ∧
                            call_FFI ffi (EL index (machine_config.ffi_names mc)) [nb]
                                (APPEND
                                  (let w := target.get_reg (machine_config.target mc) ms reg;
                                  if nb = n2w 0 then word_to_bytes w False else word_to_bytes_aux (w2n nb) w False)
                                  (word_to_bytes (word_add (target.get_reg (machine_config.target mc) ms r) (i2w off))
                                    False)) =
                              FFI_return new_ffi new_bytes) →
      next_interference mc ffi ms =
        some
          (interference_app.FfiApp index new_bytes ms (machine_config.ffi_interfer mc 0 (index, new_bytes, ms)),
            { mc with ffi_interfer := shift_seq 1 (machine_config.ffi_interfer mc) }, new_ffi) := by
  rintro ⟨hp, hh, hi, hf, he, ha, hal, hs, hr, hw⟩
  cases op with
  | MappedRead =>
    exact next_interference_MappedRead mc ms index nb r off reg pc' ffi new_ffi new_bytes
      ⟨hp, hh, hi, hf, he, ha, hal, hs, hr rfl⟩
  | MappedWrite =>
    exact next_interference_MappedWrite mc ms index nb r off reg pc' ffi new_ffi new_bytes
      ⟨hp, hh, hi, hf, he, ha, hal, hs, hw rfl⟩

/- HOL4: ∀n ms1 c.
    c.target.get_pc ms1 ∈ c.prog_addresses DIFF set c.ffi_entry_pcs ∧ c.target.state_ok ms1 ∧ c.prog_addresses = dm ∧
    interference_ok c.next_interfer (c.target.proj dm) ∧
    (∀s ms. target_state_rel c.target s ms ⇒ c.target.state_ok ms) ∧
    (∀ms1 ms2.
       c.target.proj dm ms1 = c.target.proj dm ms2 ⇒
       (c.target.state_ok ms1 ⇔ c.target.state_ok ms2) ∧ c.target.get_pc ms1 = c.target.get_pc ms2 ∧
       ∀a. a ∈ dm ⇒ c.target.get_byte ms1 a = c.target.get_byte ms2 a) ∧
    (∀env.
       interference_ok env (c.target.proj dm) ⇒
       asserts n (λk s. env k (c.target.next s)) ms1
         (λms'.
            c.target.state_ok ms' ∧
            (∀pc.
               pc ∈ all_pcs (LENGTH (c.target.config.encode i)) init_pc 0 ⇒
               c.target.get_byte ms' pc = c.target.get_byte ms1 pc) ∧
            c.target.get_pc ms' ∈ all_pcs (LENGTH (c.target.config.encode i)) init_pc c.target.config.code_alignment)
         (λms'. target_state_rel c.target s2 ms')) ∧
    asserts2 (n + 1) (λk. c.next_interfer (n + 1 − k)) c.target.next ms1
      (λms1 ms2. ∀x. x ∉ dm ⇒ c.target.get_byte ms1 x = c.target.get_byte ms2 x) ∧
    (∃k. c.target.get_pc ms1 = init_pc + n2w (k * 2 ** c.target.config.code_alignment) ∧
         k * 2 ** c.target.config.code_alignment < LENGTH (c.target.config.encode i) ∧
         bytes_in_memory init_pc (c.target.config.encode i) (c.target.get_byte ms1)
           (c.prog_addresses DIFF set c.ffi_entry_pcs)) ⇒
    ∃ms2. ∀k.
      evaluate c io (k + (n + 1)) ms1 = evaluate (shift_interfer (n + 1) c) io k ms2 ∧
      find_next_interference c io (k + (n + 1)) ms1 = find_next_interference (shift_interfer (n + 1) c) io k ms2 ∧
      target_state_rel c.target s2 ms2 -/
theorem evaluate_EQ_evaluate_lemma {α β γ δ : Type} [Nonempty α] (dm : word β → Prop) (i : asm.asm) (init_pc : word β) (s2 : asm_state β) (io : ffi_state δ) (n : Nat) (ms1 : α) (c : machine_config β α γ) :
    (IN (target.get_pc (machine_config.target c) ms1)
          (DIFF (machine_config.prog_addresses c) (LIST_TO_SET (machine_config.ffi_entry_pcs c))) ∧
        target.state_ok (machine_config.target c) ms1 ∧
          machine_config.prog_addresses c = dm ∧
            interference_ok (machine_config.next_interfer c) (target.proj (machine_config.target c) dm) ∧
              (∀ (s : asm_state β) (ms : α),
                  target_state_rel (machine_config.target c) s ms → target.state_ok (machine_config.target c) ms) ∧
                (∀ (ms1 ms2 : α),
                    target.proj (machine_config.target c) dm ms1 = target.proj (machine_config.target c) dm ms2 →
                      target.state_ok (machine_config.target c) ms1 = target.state_ok (machine_config.target c) ms2 ∧
                        target.get_pc (machine_config.target c) ms1 = target.get_pc (machine_config.target c) ms2 ∧
                          ∀ (a : word β),
                            IN a dm →
                              target.get_byte (machine_config.target c) ms1 a =
                                target.get_byte (machine_config.target c) ms2 a) ∧
                  (∀ (env : Nat → α → α),
                      interference_ok env (target.proj (machine_config.target c) dm) →
                        asserts n (fun k s => env k (target.next (machine_config.target c) s)) ms1
                          (fun ms' =>
                            target.state_ok (machine_config.target c) ms' ∧
                              (∀ (pc : word β),
                                  IN pc
                                      (all_pcs (LENGTH (asm_config.encode (target.config (machine_config.target c)) i))
                                        init_pc 0) →
                                    target.get_byte (machine_config.target c) ms' pc =
                                      target.get_byte (machine_config.target c) ms1 pc) ∧
                                IN (target.get_pc (machine_config.target c) ms')
                                  (all_pcs (LENGTH (asm_config.encode (target.config (machine_config.target c)) i))
                                    init_pc (asm_config.code_alignment (target.config (machine_config.target c)))))
                          fun ms' => target_state_rel (machine_config.target c) s2 ms') ∧
                    (asserts2 (n + 1) (fun k => machine_config.next_interfer c (n + 1 - k))
                        (target.next (machine_config.target c)) ms1 fun ms1 ms2 =>
                        ∀ (x : word β),
                          ¬IN x dm →
                            target.get_byte (machine_config.target c) ms1 x =
                              target.get_byte (machine_config.target c) ms2 x) ∧
                      ∃ k,
                        target.get_pc (machine_config.target c) ms1 =
                            word_add init_pc
                              (n2w (k * 2 ^ asm_config.code_alignment (target.config (machine_config.target c)))) ∧
                          k * 2 ^ asm_config.code_alignment (target.config (machine_config.target c)) <
                              LENGTH (asm_config.encode (target.config (machine_config.target c)) i) ∧
                            bytes_in_memory init_pc (asm_config.encode (target.config (machine_config.target c)) i)
                              (target.get_byte (machine_config.target c) ms1)
                              (DIFF (machine_config.prog_addresses c) (LIST_TO_SET (machine_config.ffi_entry_pcs c)))) →
      ∃ ms2,
        ∀ (k : Nat),
          evaluate c io (k + (n + 1)) ms1 = evaluate (shift_interfer (n + 1) c) io k ms2 ∧
            find_next_interference c io (k + (n + 1)) ms1 = find_next_interference (shift_interfer (n + 1) c) io k ms2 ∧
              target_state_rel (machine_config.target c) s2 ms2 := by
  rintro ⟨hin, hok, rfl, hint, hrel, hproj, ha, hb, j, hj, hlt, hmem⟩
  have hsub : SUBSET (DIFF c.prog_addresses (LIST_TO_SET c.ffi_entry_pcs)) c.prog_addresses :=
    fun _ h => h.1
  have valid := ha (fun k => c.next_interfer (n-k)) (fun k => hint _)
  refine Aux.M17PartC.run c ms1 io _ _ n (fun k => c.next_interfer (n-k))
    (fun k => c.next_interfer (n+1-k)) ?_ (hrel s2) ?_ (fun _ _ => rfl) (fun _ _ => rfl) ?_ valid hb
  · rintro x ⟨hx, he, hp⟩
    refine ⟨hx, asmProps.bytes_in_memory_all_pcs _ _ _ _ _ hmem _ hp, ?_⟩
    rw [asmProps.all_pcs_thm] at hp
    obtain ⟨a, ha, eq⟩ := hp
    refine ⟨i, a, ha, ?_⟩
    rw [eq]
    apply Aux.M17PartC.drop_mem _ _ _ _ _ ha
    apply bytes_in_memory_SUBSET _ _ _ _ _ ⟨hsub, ?_⟩
    apply misc.bytes_in_memory_change_mem _ _ _ _ _ ⟨hmem, ?_⟩
    intro b h
    apply Eq.symm
    apply he
    rw [asmProps.all_pcs_thm]
    exact ⟨b, by simpa using h, by simp⟩
  · intro k x
    exact (hproj _ _ (hint k x)).1.mp
  · refine ⟨hok, hin, i, j, hlt, ?_⟩
    rw [hj]
    exact Aux.M17PartC.drop_mem _ _ _ _ _ hlt (bytes_in_memory_SUBSET _ _ _ _ _ ⟨hsub, hmem⟩)

/- HOL4: enc_ok c ∧ asm_ok w c ⇒ c.encode w ≠ [] -/
theorem enc_ok_not_empty (c : asm_config) (w : asm.asm) :
    enc_ok c ∧ asm_ok w c → ¬asm_config.encode c w = [] := by
  rintro ⟨h, _⟩ he
  exact (h.2.1 w).2 (congrArg List.length he)

/- HOL4: ∀c s1 ms1 io i.
    encoder_correct c.target ∧ c.prog_addresses = s1.mem_domain ∧
    ffi_entry_pcs_disjoint c s1 (LENGTH (c.target.config.encode i)) ∧
    interference_ok c.next_interfer (c.target.proj s1.mem_domain) ∧
    asm_step c.target.config s1 i (asm i (s1.pc + n2w (LENGTH (c.target.config.encode i))) s1) ∧
    target_state_rel c.target s1 ms1 ⇒
    ∃l ms2. ∀k.
      evaluate c io (k + l) ms1 = evaluate (shift_interfer l c) io k ms2 ∧
      find_next_interference c io (k + l) ms1 = find_next_interference (shift_interfer l c) io k ms2 ∧
      target_state_rel c.target (asm i (s1.pc + n2w (LENGTH (c.target.config.encode i))) s1) ms2 ∧ l ≠ 0 -/
theorem asm_step_IMP_evaluate_step_find_next {α β γ state : Type} (c : machine_config α state β) (s1 : asm_state α) (ms1 : state) (io : ffi_state γ) (i : asm.asm) :
    encoder_correct (machine_config.target c) ∧
        machine_config.prog_addresses c = asm_state.mem_domain s1 ∧
          ffi_entry_pcs_disjoint c s1 (LENGTH (asm_config.encode (target.config (machine_config.target c)) i)) ∧
            interference_ok (machine_config.next_interfer c)
                (target.proj (machine_config.target c) (asm_state.mem_domain s1)) ∧
              asm_step (target.config (machine_config.target c)) s1 i
                  (asmSem.asm i
                    (word_add (asm_state.pc s1)
                      (n2w (LENGTH (asm_config.encode (target.config (machine_config.target c)) i))))
                    s1) ∧
                target_state_rel (machine_config.target c) s1 ms1 →
      ∃ l ms2,
        ∀ (k : Nat),
          evaluate c io (k + l) ms1 = evaluate (shift_interfer l c) io k ms2 ∧
            find_next_interference c io (k + l) ms1 = find_next_interference (shift_interfer l c) io k ms2 ∧
              target_state_rel (machine_config.target c)
                  (asmSem.asm i
                    (word_add (asm_state.pc s1)
                      (n2w (LENGTH (asm_config.encode (target.config (machine_config.target c)) i))))
                    s1)
                  ms2 ∧
                ¬l = 0 := by
  rintro ⟨hc, hd, hdis, hint, hstep, hr⟩
  obtain ⟨n, hn⟩ := hc.2 _ _ _ _ ⟨hstep, hr⟩
  have mem := misc.bytes_in_memory_change_mem _ _ _ (c.target.get_byte ms1) _ ⟨hstep.1, by
    intro j hj
    exact (hr.2.2.1 _ (misc.bytes_in_memory_in_domain _ _ _ _ _ ⟨hstep.1, hj⟩)).symm⟩
  have mem' := bytes_in_memory_DIFF _ _ _ _ _ _ ⟨congrArg (fun d => DIFF d (LIST_TO_SET c.ffi_entry_pcs)) hd,
    mem, hdis⟩
  have pos := Nat.pos_of_ne_zero (hc.1.1.2.1 i).2
  have hp : IN (c.target.get_pc ms1) (DIFF c.prog_addresses (LIST_TO_SET c.ffi_entry_pcs)) := by
    rw [hr.2.1, ← Aux.n2w_zero' s1.pc]
    exact misc.bytes_in_memory_in_domain _ _ _ _ _ ⟨mem', pos⟩
  letI : Nonempty state := ⟨ms1⟩
  obtain ⟨ms2, hs⟩ := evaluate_EQ_evaluate_lemma s1.mem_domain i s1.pc _ io n ms1 c
    ⟨hp, hr.1, hd, hint, fun _ _ h => h.1, fun x y h => by
      obtain ⟨_, h1, h2, h3⟩ := hc.1.2 x y s1 h
      exact ⟨propext h1, h2, h3⟩, by
      intro env he
      have h := (hn (fun k => env (n-k)) (fun k => he _)).1
      apply asmProps.asserts_WEAKEN _ _ _ _ _ _ _ _ h
      intro j hj
      exact ⟨by rw [Nat.sub_sub_self hj], id⟩,
      (hn _ hint).2, 0, by simp [hr.2.1, word_add], by simpa using pos, mem'⟩
  exact ⟨n+1, ms2, fun k => ⟨(hs k).1, (hs k).2.1, (hs k).2.2, Nat.succ_ne_zero _⟩⟩

/- HOL4: ∀c s1 ms1 io i.
    encoder_correct c.target ∧ c.prog_addresses = s1.mem_domain ∧
    ffi_entry_pcs_disjoint c s1 (LENGTH (c.target.config.encode i)) ∧
    interference_ok c.next_interfer (c.target.proj s1.mem_domain) ∧
    asm_step c.target.config s1 i (asm i (s1.pc + n2w (LENGTH (c.target.config.encode i))) s1) ∧
    target_state_rel c.target s1 ms1 ⇒
    ∃l ms2.
      (∀k. evaluate c io (k + l) ms1 = evaluate (shift_interfer l c) io k ms2) ∧
      target_state_rel c.target (asm i (s1.pc + n2w (LENGTH (c.target.config.encode i))) s1) ms2 ∧ l ≠ 0 -/
theorem asm_step_IMP_evaluate_step {α β γ state : Type} (c : machine_config α state β) (s1 : asm_state α) (ms1 : state) (io : ffi_state γ) (i : asm.asm) :
    encoder_correct (machine_config.target c) ∧
        machine_config.prog_addresses c = asm_state.mem_domain s1 ∧
          ffi_entry_pcs_disjoint c s1 (LENGTH (asm_config.encode (target.config (machine_config.target c)) i)) ∧
            interference_ok (machine_config.next_interfer c)
                (target.proj (machine_config.target c) (asm_state.mem_domain s1)) ∧
              asm_step (target.config (machine_config.target c)) s1 i
                  (asmSem.asm i
                    (word_add (asm_state.pc s1)
                      (n2w (LENGTH (asm_config.encode (target.config (machine_config.target c)) i))))
                    s1) ∧
                target_state_rel (machine_config.target c) s1 ms1 →
      ∃ l ms2,
        (∀ (k : Nat), evaluate c io (k + l) ms1 = evaluate (shift_interfer l c) io k ms2) ∧
          target_state_rel (machine_config.target c)
              (asmSem.asm i
                (word_add (asm_state.pc s1)
                  (n2w (LENGTH (asm_config.encode (target.config (machine_config.target c)) i))))
                s1)
              ms2 ∧
            ¬l = 0 := by
  intro h
  obtain ⟨l, ms2, hs⟩ := asm_step_IMP_evaluate_step_find_next _ _ _ _ _ h
  exact ⟨l, ms2, fun k => (hs k).1, (hs 0).2.2⟩

/- HOL4: ∀mc_conf ffi k ms k1 r ms1 st1.
    evaluate mc_conf ffi k ms = (r,ms1,st1) ∧ r ≠ TimeOut ⇒ evaluate mc_conf ffi (k + k1) ms = (r,ms1,st1) -/
theorem evaluate_add_clock {α β γ δ : Type} (mc_conf : machine_config α β γ) (ffi : ffi_state δ) (k : Nat) (ms : β) (k1 : Nat) (r : machine_result) (ms1 : β) (st1 : ffi_state δ) :
    evaluate mc_conf ffi k ms = (r, ms1, st1) ∧ ¬r = machine_result.TimeOut →
      evaluate mc_conf ffi (k + k1) ms = (r, ms1, st1) := by
  rintro ⟨h, hn⟩
  induction k generalizing mc_conf ffi ms with
  | zero =>
    rw [evaluate, if_pos rfl] at h
    cases h
    contradiction
  | succ k ih =>
    rw [Nat.succ_add]
    rcases Aux.M17PartC.eval_link mc_conf ffi ms k (k+k1) with
      ⟨he, _⟩ | ⟨c, st, x, _, ha, hb⟩
    · exact he.symm.trans h
    · exact hb.trans (ih c st x (ha.symm.trans h))

/- HOL4: ∀mc_conf ffi k ms. ffi.io_events ≼ (SND (SND (evaluate mc_conf ffi k ms))).io_events -/
theorem evaluate_io_events_mono {α β γ δ : Type} (mc_conf : machine_config α β γ) (ffi : ffi_state δ) (k : Nat) (ms : β) :
    isPREFIX (ffi_state.io_events ffi) (ffi_state.io_events (Prod.snd (Prod.snd (evaluate mc_conf ffi k ms)))) := by
  induction k generalizing mc_conf ffi ms with
  | zero =>
    rw [evaluate, if_pos rfl]
    exact evaluateProps.Aux.isPREFIX_refl _
  | succ k ih =>
    rcases Aux.M17PartC.eval_link mc_conf ffi ms k k with
      ⟨_, he⟩ | ⟨c, st, x, hp, ha, _⟩
    · rw [he]
      exact evaluateProps.Aux.isPREFIX_refl _
    · rw [ha]
      exact evaluateProps.Aux.isPREFIX_trans hp (ih c st x)

/- HOL4: ∀mc_conf ffi k ms k'.
    k ≤ k' ⇒ (SND (SND (evaluate mc_conf ffi k ms))).io_events ≼ (SND (SND (evaluate mc_conf ffi k' ms))).io_events -/
theorem evaluate_add_clock_io_events_mono {α β γ δ : Type} (mc_conf : machine_config α β γ) (ffi : ffi_state δ) (k : Nat) (ms : β) (k' : Nat) :
    k ≤ k' →
      isPREFIX (ffi_state.io_events (Prod.snd (Prod.snd (evaluate mc_conf ffi k ms))))
        (ffi_state.io_events (Prod.snd (Prod.snd (evaluate mc_conf ffi k' ms)))) := by
  intro h
  induction k generalizing mc_conf ffi ms k' with
  | zero =>
    rw [evaluate, if_pos rfl]
    exact evaluate_io_events_mono _ _ _ _
  | succ k ih =>
    cases k' with
    | zero => omega
    | succ l =>
      rcases Aux.M17PartC.eval_link mc_conf ffi ms k l with
        ⟨he, _⟩ | ⟨c, st, x, _, ha, hb⟩
      · rw [he]
        exact evaluateProps.Aux.isPREFIX_refl _
      · rw [ha, hb]
        exact ih c st x l (Nat.le_of_succ_le_succ h)

/- HOL4: ∃b. machine_sem mc st ms b -/
theorem machine_sem_total {α β γ δ : Type} (mc : machine_config α β γ) (st : ffi_state δ) (ms : β) :
    ∃ b, machine_sem mc st ms b := by
  by_cases ht : ∀ k, ∃ x f, evaluate mc st k ms = (machine_result.TimeOut, x, f)
  · let traces := IMAGE (fun k => llist.fromList (evaluate mc st k ms).2.2.io_events) UNIV
    have chain : lprefix_chain traces := by
      rintro _ _ ⟨k, rfl, _⟩ ⟨l, rfl, _⟩
      rcases Nat.le_total k l with h | h
      · exact Or.inl (semanticsProps.isPREFIX_IMP_LPREFIX _ _ (evaluate_add_clock_io_events_mono _ _ _ _ _ h))
      · exact Or.inr (semanticsProps.isPREFIX_IMP_LPREFIX _ _ (evaluate_add_clock_io_events_mono _ _ _ _ _ h))
    obtain ⟨x, hx⟩ := Aux.M5PartC.lubExists traces chain
    exact ⟨.Diverge x, ht, hx⟩
  · obtain ⟨k, hk⟩ := Classical.not_forall.mp ht
    obtain ⟨r, x, f, h⟩ : ∃ r x f, evaluate mc st k ms = (r, x, f) := ⟨_, _, _, rfl⟩
    cases r with
    | TimeOut => exact (hk ⟨x, f, h⟩).elim
    | Halt t => exact ⟨.Terminate t f.io_events, k, x, f, h, rfl⟩
    | Error => exact ⟨.Fail, k, by rw [h]⟩

/- HOL4: machine_sem mc ffi ms b1 ∧ machine_sem mc ffi ms b2 ⇒ b1 = b2 -/
theorem machine_sem_unique {α β γ δ : Type} (mc : machine_config α β γ) (ffi : ffi_state δ) (ms : β) (b1 : behaviour) (b2 : behaviour) :
    machine_sem mc ffi ms b1 ∧ machine_sem mc ffi ms b2 → b1 = b2 := by
  rintro ⟨h1, h2⟩
  have stable (k l : Nat) (h : (evaluate mc ffi k ms).1 ≠ machine_result.TimeOut) :
      evaluate mc ffi (k+l) ms = evaluate mc ffi k ms :=
    evaluate_add_clock _ _ _ _ _ _ _ _ ⟨rfl, h⟩
  have agree (k l : Nat) (h : (evaluate mc ffi k ms).1 ≠ machine_result.TimeOut)
      (g : (evaluate mc ffi l ms).1 ≠ machine_result.TimeOut) :
      evaluate mc ffi k ms = evaluate mc ffi l ms := by
    rw [← stable k l h, Nat.add_comm, stable l k g]
  cases b1 <;> cases b2 <;> simp only [machine_sem] at h1 h2
  · exact congrArg behaviour.Diverge (Aux.M17PartC.lub_unique h1.2 h2.2)
  · obtain ⟨k, x, f, he, _⟩ := h2
    obtain ⟨_, _, ht⟩ := h1.1 k
    rw [he] at ht
    cases ht
  · obtain ⟨k, he⟩ := h2
    obtain ⟨_, _, ht⟩ := h1.1 k
    rw [ht] at he
    contradiction
  · obtain ⟨k, x, f, he, _⟩ := h1
    obtain ⟨_, _, ht⟩ := h2.1 k
    rw [he] at ht
    cases ht
  · obtain ⟨k, x, f, he, rfl⟩ := h1
    obtain ⟨l, y, g, hf, rfl⟩ := h2
    have eq := agree k l (by rw [he]; simp) (by rw [hf]; simp)
    rw [he, hf] at eq
    cases eq
    rfl
  · obtain ⟨k, x, f, he, _⟩ := h1
    obtain ⟨l, hf⟩ := h2
    rw [← agree k l (by rw [he]; simp) (by rw [hf]; simp), he] at hf
    contradiction
  · obtain ⟨k, he⟩ := h1
    obtain ⟨_, _, ht⟩ := h2.1 k
    rw [ht] at he
    contradiction
  · obtain ⟨k, x, f, he, _⟩ := h2
    obtain ⟨l, hf⟩ := h1
    rw [← agree k l (by rw [he]; simp) (by rw [hf]; simp), he] at hf
    contradiction
  · rfl

/- HOL4: ∃b. machine_sem mc st ms = {b} -/
theorem machine_sem_sing {α β γ δ : Type} (mc : machine_config α β γ) (st : ffi_state δ) (ms : β) :
    ∃ b, machine_sem mc st ms = INSERT b EMPTY := by
  obtain ⟨b, hb⟩ := machine_sem_total mc st ms
  refine ⟨b, funext fun a => propext ⟨fun ha => Or.inl (machine_sem_unique _ _ _ _ _ ⟨ha, hb⟩), ?_⟩⟩
  rintro (rfl | h)
  · exact hb
  · exact False.elim h

/- HOL4: read_ffi_bytearray mc a l ms = SOME bytes ⇒ all_words (mc.target.get_reg ms a) (LENGTH bytes) ⊆ mc.prog_addresses -/
theorem read_ffi_bytearray_IMP_SUBSET_prog_addresses {α β γ : Type} (mc : machine_config α β γ) (a : Nat) (l : Nat) (ms : β) (bytes : List (word (Fin 8))) :
    read_ffi_bytearray mc a l ms = some bytes →
      SUBSET (all_words (target.get_reg (machine_config.target mc) ms a) (LENGTH bytes))
        (machine_config.prog_addresses mc) := by
  intro h
  unfold read_ffi_bytearray at h
  rw [misc.read_bytearray_LENGTH _ _ _ _ h]
  intro x hx
  have hm := misc.read_bytearray_IMP_mem_SOME _ _ _ _ h x hx
  split at hm
  · assumption
  · exact False.elim hm

/- HOL4: encoder_correct t ∧ target_state_rel t s1 ms ∧ asm_step t.config s1 i s2 ⇒
  ∃n. target_state_rel t s2 (FUNPOW t.next n ms) ∧
      (∀j. j < n ⇒
           (∀pc.
              pc ∈ all_pcs (LENGTH (t.config.encode i)) s1.pc 0 ⇒ t.get_byte (FUNPOW t.next j ms) pc = t.get_byte ms pc) ∧
           t.get_pc (FUNPOW t.next j ms) ∈ all_pcs (LENGTH (t.config.encode i)) s1.pc t.config.code_alignment ∧
           t.state_ok (FUNPOW t.next j ms)) ∧
      ∀j x. j ≤ n ∧ x ∉ s1.mem_domain ⇒ t.get_byte (FUNPOW t.next j ms) x = t.get_byte ms x -/
theorem encoder_correct_asm_step_target_state_rel {α β γ : Type} (t : target α β γ) (s1 : asm_state α) (ms : β) (i : asm.asm) (s2 : asm_state α) :
    encoder_correct t ∧ target_state_rel t s1 ms ∧ asm_step (target.config t) s1 i s2 →
      ∃ n,
        target_state_rel t s2 (FUNPOW (target.next t) n ms) ∧
          (∀ (j : Nat),
              j < n →
                (∀ (pc : word α),
                    IN pc (all_pcs (LENGTH (asm_config.encode (target.config t) i)) (asm_state.pc s1) 0) →
                      target.get_byte t (FUNPOW (target.next t) j ms) pc = target.get_byte t ms pc) ∧
                  IN (target.get_pc t (FUNPOW (target.next t) j ms))
                      (all_pcs (LENGTH (asm_config.encode (target.config t) i)) (asm_state.pc s1)
                        (asm_config.code_alignment (target.config t))) ∧
                    target.state_ok t (FUNPOW (target.next t) j ms)) ∧
            ∀ (j : Nat) (x : word α),
              j ≤ n ∧ ¬IN x (asm_state.mem_domain s1) →
                target.get_byte t (FUNPOW (target.next t) j ms) x = target.get_byte t ms x := by
  rintro ⟨hc, hr, hs⟩
  obtain ⟨n, hn⟩ := hc.2 _ _ _ _ ⟨hs, hr⟩
  obtain ⟨ha, hb⟩ := hn (fun _ x => x) (fun _ _ => rfl)
  obtain ⟨hq, hp⟩ := Aux.M17PartC.iter t.next _ _ _ _ ha
  refine ⟨n+1, hq, ?_, ?_⟩
  · intro j hj
    by_cases hz : j = 0
    · subst j
      refine ⟨fun _ _ => rfl, ?_, hr.1⟩
      rw [asmProps.all_pcs_thm]
      exact ⟨0, by simpa using Nat.pos_of_ne_zero (hc.1.1.2.1 i).2,
        by simp [FUNPOW, hr.2.1]⟩
    · obtain ⟨ho, hm, hc'⟩ := hp j (by omega) (by omega)
      exact ⟨hm, hc', ho⟩
  · rintro j x ⟨hj, hx⟩
    exact Aux.M17PartC.iter_eq t.next (fun y => t.get_byte y x) _ _ _ hb
      (fun _ _ h => h x hx) j hj

/- HOL4: encoder_correct t ∧ target_state_rel t s1 ms ∧ (λs1 s2. ∃i. asm_step t.config s1 i s2)꙳ s1 s2 ⇒
  ∃n. target_state_rel t s2 (FUNPOW t.next n ms) -/
theorem encoder_correct_RTC_asm_step_target_state_rel {α β γ : Type} (t : target α β γ) (s1 : asm_state α) (ms : β) (s2 : asm_state α) :
    encoder_correct t ∧ target_state_rel t s1 ms ∧ RTC (fun s1 s2 => ∃ i, asm_step (target.config t) s1 i s2) s1 s2 →
      ∃ n, target_state_rel t s2 (FUNPOW (target.next t) n ms) := by
  rintro ⟨hc, hr, h⟩
  induction h generalizing ms with
  | refl => exact ⟨0, hr⟩
  | step x y z h _ ih =>
    obtain ⟨i, hi⟩ := h
    obtain ⟨n, hn, _⟩ := encoder_correct_asm_step_target_state_rel _ _ _ _ _ ⟨hc, hr, hi⟩
    obtain ⟨m, hm⟩ := ih _ hn
    exact ⟨n+m, by rw [Aux.M17PartC.iter_add]; exact hm⟩

/- HOL4: ffi_interfer_ok pc mc_conf ∧ index < LENGTH mc_conf.ffi_names ∧ mmio_pcs_min_index mc_conf.ffi_names = SOME i ∧
  index < i ∧ mc_conf.prog_addresses = t1.mem_domain ∧ read_ffi_bytearrays mc_conf ms2 = (SOME bytes,SOME bytes2) ∧
  LENGTH new_bytes = LENGTH bytes2 ∧ (mc_conf.ffi_names❲index❳ = ExtCall «» ⇒ new_bytes = bytes2) ∧
  target_state_rel mc_conf.target (t1 with pc := -n2w ((3 + index) * ffi_offset) + pc) ms2 ∧
  aligned mc_conf.target.config.code_alignment
    (t1.regs (case mc_conf.target.config.link_reg of NONE => 0 | SOME n => n)) ⇒
  target_state_rel mc_conf.target (post_ffi_asm mc_conf t1 new_bytes (mc_conf.ffi_interfer k (index,new_bytes,ms2)))
    (mc_conf.ffi_interfer k (index,new_bytes,ms2)) -/
theorem ffi_interfer_ok_post_ffi_asm {α β γ : Type} (pc : word α) (mc_conf : machine_config α β γ) (index : Nat) (i : Nat) (t1 : asm_state α) (ms2 : β) (bytes : List (word (Fin 8))) (bytes2 : List (word (Fin 8))) (new_bytes : List (word (Fin 8))) (k : Nat) :
    ffi_interfer_ok pc mc_conf ∧
        index < LENGTH (machine_config.ffi_names mc_conf) ∧
          mmio_pcs_min_index (machine_config.ffi_names mc_conf) = some i ∧
            index < i ∧
              machine_config.prog_addresses mc_conf = asm_state.mem_domain t1 ∧
                read_ffi_bytearrays mc_conf ms2 = (some bytes, some bytes2) ∧
                  LENGTH new_bytes = LENGTH bytes2 ∧
                    (EL index (machine_config.ffi_names mc_conf) = ExtCall (implode []) → new_bytes = bytes2) ∧
                      target_state_rel (machine_config.target mc_conf)
                          { t1 with pc := word_add (word_2comp (n2w ((3 + index) * ffi_offset))) pc } ms2 ∧
                        aligned (asm_config.code_alignment (target.config (machine_config.target mc_conf)))
                          (asm_state.regs t1
                            (match asm_config.link_reg (target.config (machine_config.target mc_conf)) with
                            | none => 0
                            | some n => n)) →
      target_state_rel (machine_config.target mc_conf)
        (post_ffi_asm mc_conf t1 new_bytes (machine_config.ffi_interfer mc_conf k (index, new_bytes, ms2)))
        (machine_config.ffi_interfer mc_conf k (index, new_bytes, ms2)) := by
  rintro ⟨h, hl, hm, hi, hd, rest⟩
  obtain ⟨ho, hp, hb, hr⟩ := (h ms2 k index new_bytes t1 bytes bytes2 i ⟨hl, hm, hd⟩).1 hi rest
  refine ⟨ho, hp, hb, ?_, fun _ _ => rfl⟩
  rintro r ⟨hlt, hn⟩
  by_cases hs : MEM r mc_conf.callee_saved_regs
  · simpa only [post_ffi_asm, if_pos (Or.inl hs)] using hr r ⟨hs, hlt, hn⟩
  · simp [post_ffi_asm, hs, Nat.not_le.mpr hlt, hn]

/- HOL4: install_interfer_ok pc cbspace mc_conf ∧ mc_conf.prog_addresses = t1.mem_domain ∧
  read_ffi_bytearray mc_conf mc_conf.ptr_reg mc_conf.len_reg ms2 = SOME bytes ∧ LENGTH bytes ≤ cbspace ∧
  target_state_rel mc_conf.target (t1 with pc := -n2w (2 * ffi_offset) + pc) ms2 ∧
  aligned mc_conf.target.config.code_alignment
    (t1.regs (case mc_conf.target.config.link_reg of NONE => 0 | SOME n => n)) ⇒
  target_state_rel mc_conf.target (post_install_asm mc_conf t1 bytes (mc_conf.install_interfer k (bytes,ms2)))
    (mc_conf.install_interfer k (bytes,ms2)) -/
theorem install_interfer_ok_post_install_asm {α β γ : Type} (pc : word α) (cbspace : Nat) (mc_conf : machine_config α β γ) (t1 : asm_state α) (ms2 : β) (bytes : List (word (Fin 8))) (k : Nat) :
    install_interfer_ok pc cbspace mc_conf ∧
        machine_config.prog_addresses mc_conf = asm_state.mem_domain t1 ∧
          read_ffi_bytearray mc_conf (machine_config.ptr_reg mc_conf) (machine_config.len_reg mc_conf) ms2 = some bytes ∧
            LENGTH bytes ≤ cbspace ∧
              target_state_rel (machine_config.target mc_conf)
                  { t1 with pc := word_add (word_2comp (n2w (2 * ffi_offset))) pc } ms2 ∧
                aligned (asm_config.code_alignment (target.config (machine_config.target mc_conf)))
                  (asm_state.regs t1
                    (match asm_config.link_reg (target.config (machine_config.target mc_conf)) with
                    | none => 0
                    | some n => n)) →
      target_state_rel (machine_config.target mc_conf)
        (post_install_asm mc_conf t1 bytes (machine_config.install_interfer mc_conf k (bytes, ms2)))
        (machine_config.install_interfer mc_conf k (bytes, ms2)) := by
  rintro ⟨h, rest⟩
  obtain ⟨ho, hp, hb, hr⟩ := h ms2 t1 k bytes rest
  refine ⟨ho, hp, hb, ?_, fun _ _ => rfl⟩
  rintro r ⟨hlt, hn⟩
  by_cases he : r = mc_conf.ptr_reg
  · subst r
    simpa [post_install_asm, UPDATE] using hr _ ⟨Or.inr rfl, hlt, hn⟩
  by_cases hs : MEM r mc_conf.callee_saved_regs
  · simpa [post_install_asm, UPDATE, post_ffi_asm, Ne.symm he, he, hs] using hr r ⟨Or.inl hs, hlt, hn⟩
  · simp [post_install_asm, UPDATE, post_ffi_asm, Ne.symm he, hs, Nat.not_le.mpr hlt, hn]

end targetProps
