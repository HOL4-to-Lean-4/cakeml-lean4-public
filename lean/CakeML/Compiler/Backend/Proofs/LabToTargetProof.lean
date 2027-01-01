import CakeML.Aux.PartA.PrefixLub
import CakeML.Compiler.Backend.Proofs.LabFilterProof
import CakeML.Compiler.Backend.Semantics.BackendProps
import CakeML.Compiler.Backend.Semantics.TargetProps
import CakeML.Aux.M17PartA.Padding
import CakeML.Aux.M17PartD.Instructions
import CakeML.Aux.M17PartE.Basic
import CakeML.Aux.M17PartF.Basic
import CakeML.Aux.M17PartG.Label
import CakeML.Aux.M17PartH.Simulation
import CakeML.Aux.M17PartI.Fetch
import CakeML.Aux.M17PartJ.Lines
import CakeML.Aux.M17PartK.Lengths
import CakeML.Aux.M17PartK.Labels
import CakeML.Aux.M17PartL.Basic
import CakeML.Aux.M17PartM.Lists

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace lab_to_targetProof
open HOL
open asm (Addr Inst Skip addr asm_config asm_ok cmp inst memop reg_imm reg_ok)
open asmProps (enc_ok encoder_correct interference_ok target target_state_rel)
open asmSem (asm_state)
open backendProps (restrict_nonzero)
open backend_common (metadata)
open evaluateProps (call_FFI_rel)
open ffi (ExtCall FFI_return MappedRead MappedWrite SharedMem call_FFI ffi_result ffi_state ffiname shmem_op)
open labLang (Asm CallFFI Halt Install LabAsm Label LocValue Section Section_lines Section_num ShareMem asm_or_shmem asm_with_lab lab line sec)
open labProps (extract_labels get_code_labels get_labels labs_of line_length no_install no_share_mem_inst sec_ends_with_label sec_labels_ok sec_ok_pre)
open labSem (asm_fetch_aux is_Label loc_to_pc state)
open lab_to_target (compile_lab compile_shmem config ffi_offset find_ffi_names find_pos get_ffi_index get_jump_offset get_label get_memop_info lab_inst line_bytes prog_to_bytes sec_length shmem_info_num)
open misc (asm_write_bytearray bytes_in_mem bytes_in_memory find_index good_dimindex list_subset)
open mlstring (mlstring)
open sptree (domain lookup)
open targetProps (target_cc_fp_regs target_cc_regs target_io_fp_regs target_io_regs)
open targetSem (is_valid_mapped_read is_valid_mapped_write machine_config mmio_pcs_min_index read_ffi_bytearray read_ffi_bytearrays)
open wordSem (Word buffer word_loc)

/- HOL4: ∀xs n2.
    sec_loc_to_pc n2 xs =
    if n2 = 0 then SOME 0
    else
      case xs of
        [] => NONE
      | z::zs =>
        if ∃n1 k. z = Label n1 n2 k then SOME 0
        else if is_Label z then sec_loc_to_pc n2 zs
        else OPTION_MAP SUC (sec_loc_to_pc n2 zs) -/
def sec_loc_to_pc (n2 : Nat) (xs : List line) : Option Nat :=
  if n2 = 0 then some 0
  else
    match xs with
    | [] => none
    | z :: zs =>
      if ∃ n1 k, z = Label n1 n2 k then some 0
      else if is_Label z then sec_loc_to_pc n2 zs else OPTION_MAP Nat.succ (sec_loc_to_pc n2 zs)

/- HOL4: ∀enc b bytes.
    enc_with_nop enc b bytes ⇔
    (let
       init = enc b;
       step = enc (Inst Skip)
     in
       if LENGTH step = 0 then bytes = init
       else (let n = (LENGTH bytes − LENGTH init) DIV LENGTH step in bytes = init ++ FLAT (REPLICATE n step))) -/
def enc_with_nop {α : Type} (enc : asm.asm → List α) (b : asm.asm) (bytes : List α) : Prop :=
  let init := enc b;
  let step := enc (Inst Skip);
  if LENGTH step = 0 then bytes = init
  else
    let n := (LENGTH bytes - LENGTH init) / LENGTH step;
    bytes = APPEND init (FLAT (REPLICATE n step))

/- HOL4: ∀bytes c s1 i s2.
    asm_step_nop bytes c s1 i s2 ⇔
    bytes_in_memory s1.pc bytes s1.mem s1.mem_domain ∧ enc_with_nop c.encode i bytes ∧
    (case c.link_reg of NONE => T | SOME r => s1.lr = r) ∧ (s1.be ⇔ c.big_endian) ∧ s1.align = c.code_alignment ∧
    asm i (s1.pc + n2w (LENGTH bytes)) s1 = s2 ∧ ¬s2.failed ∧ asm_ok i c -/
def asm_step_nop {α : Type} (bytes : List (word (Fin 8))) (c : asm_config) (s1 : asm_state α) (i : asm.asm) (s2 : asm_state α) : Prop :=
  bytes_in_memory (asm_state.pc s1) bytes (asm_state.mem s1) (asm_state.mem_domain s1) ∧
    enc_with_nop (asm_config.encode c) i bytes ∧
      (match asm_config.link_reg c with
        | none => True
        | some r => asm_state.lr s1 = r) ∧
        asm_state.be s1 = asm_config.big_endian c ∧
          asm_state.align s1 = asm_config.code_alignment c ∧
            asmSem.asm i (word_add (asm_state.pc s1) (n2w (LENGTH bytes))) s1 = s2 ∧ ¬asm_state.failed s2 ∧ asm_ok i c

/- HOL4: ∀k1 k2 labs. lab_lookup k1 k2 labs = case lookup k1 labs of NONE => NONE | SOME f => lookup k2 f -/
def lab_lookup {α : Type} (k1 : Nat) (k2 : Nat) (labs : spt (spt α)) : Option α :=
  match lookup k1 labs with
  | none => none
  | some f => lookup k2 f

/- HOL4: ∀labs. labs_domain labs = {(n1,n2) | lab_lookup n1 n2 labs ≠ NONE} -/
def labs_domain {α : Type} (labs : spt (spt α)) : Nat × Nat → Prop :=
  GSPEC fun (n1, n2) => ((n1, n2), ¬lab_lookup n1 n2 labs = none)

/- HOL4: (has_odd_inst [] ⇔ F) ∧ (∀xs md k. has_odd_inst (Section k [] md::xs) ⇔ has_odd_inst xs) ∧
  ∀ys y xs md k. has_odd_inst (Section k (y::ys) md::xs) ⇔ ¬EVEN (line_length y) ∨ has_odd_inst (Section k ys md::xs) -/
def has_odd_inst : List sec → Prop
  | [] => False
  | Section k [] md :: xs => has_odd_inst xs
  | Section k (y :: ys) md :: xs => ¬EVEN (line_length y) ∨ has_odd_inst (Section k ys md :: xs)

/- HOL4: (line_similar (Label k1 k2 l) (Label k1' k2' l') ⇔ k1 = k1' ∧ k2 = k2') ∧
  (line_similar (Asm b bytes l) (Asm b' bytes' l') ⇔ b = b') ∧
  (line_similar (LabAsm a w bytes l) (LabAsm a' w' bytes' l') ⇔ a = a') ∧
  (line_similar (Label v3 v4 v5) (Asm v26 v27 v28) ⇔ F) ∧ (line_similar (Label v3 v4 v5) (LabAsm v29 v30 v31 v32) ⇔ F) ∧
  (line_similar (Asm v6 v7 v8) (Label v43 v44 v45) ⇔ F) ∧ (line_similar (Asm v6 v7 v8) (LabAsm v49 v50 v51 v52) ⇔ F) ∧
  (line_similar (LabAsm v9 v10 v11 v12) (Label v63 v64 v65) ⇔ F) ∧
  (line_similar (LabAsm v9 v10 v11 v12) (Asm v66 v67 v68) ⇔ F) -/
def line_similar : line → line → Prop
  | Label k1 k2 l, Label k1' k2' l' => k1 = k1' ∧ k2 = k2'
  | Asm b bytes l, Asm b' bytes' l' => b = b'
  | LabAsm a w bytes l, LabAsm a' w' bytes' l' => a = a'
  | Label v3 v4 v5, Asm v26 v27 v28 => False
  | Label v3 v4 v5, LabAsm v29 v30 v31 v32 => False
  | Asm v6 v7 v8, Label v43 v44 v45 => False
  | Asm v6 v7 v8, LabAsm v49 v50 v51 v52 => False
  | LabAsm v9 v10 v11 v12, Label v63 v64 v65 => False
  | LabAsm v9 v10 v11 v12, Asm v66 v67 v68 => False

/- HOL4: (code_similar [] [] ⇔ T) ∧
  (∀v1 v0 s2 s1 rest2 rest1 lines2 lines1.
     code_similar (Section s1 lines1 v0::rest1) (Section s2 lines2 v1::rest2) ⇔
     code_similar rest1 rest2 ∧ LIST_REL line_similar lines1 lines2 ∧ s1 = s2) ∧
  (∀v9 v10. code_similar [] (v9::v10) ⇔ F) ∧ ∀v6 v5. code_similar (v5::v6) [] ⇔ F -/
def code_similar : List sec → List sec → Prop
  | [], [] => True
  | Section s1 lines1 v0 :: rest1, Section s2 lines2 v1 :: rest2 =>
    code_similar rest1 rest2 ∧ LIST_REL line_similar lines1 lines2 ∧ s1 = s2
  | [], v9 :: v10 => False
  | v5 :: v6, [] => False

/- HOL4: (∀p labs w. word_loc_val p labs (Word w) = SOME w) ∧
  ∀p labs k1 k2.
    word_loc_val p labs (Loc k1 k2) = case lab_lookup k1 k2 labs of NONE => NONE | SOME q => SOME (p + n2w q) -/
def word_loc_val {α : Type} : word α → spt (spt Nat) → word_loc α → Option (word α)
  | p, labs, Word w => some w
  | p, labs, wordSem.Loc k1 k2 =>
    match lab_lookup k1 k2 labs with
    | none => none
    | some q => some (word_add p (n2w q))

/- HOL4: (∀index. has_io_name index [] ⇔ F) ∧
  (∀xs md k index. has_io_name index (Section k [] md::xs) ⇔ has_io_name index xs) ∧
  ∀ys y xs md k index.
    has_io_name index (Section k (y::ys) md::xs) ⇔
    has_io_name index (Section k ys md::xs) ∨
    case y of
      Label v10 v11 v12 => F
    | Asm v13 v14 v15 => F
    | LabAsm (Jump v29) v17 v18 v19 => F
    | LabAsm (JumpCmp v30 v31 v32 v33) v17 v18 v19 => F
    | LabAsm (Call v34) v17 v18 v19 => F
    | LabAsm (LocValue v35 v36) v17 v18 v19 => F
    | LabAsm (CallFFI i) v17 v18 v19 => i = index
    | LabAsm Install v17 v18 v19 => F
    | LabAsm Halt v17 v18 v19 => F -/
def has_io_name : mlstring → List sec → Prop
  | index, [] => False
  | index, Section k [] md :: xs => has_io_name index xs
  | index, Section k (y :: ys) md :: xs =>
    has_io_name index (Section k ys md :: xs) ∨
      match y with
      | .LabAsm v16 _ _ _ =>
        (match v16 with
        | .CallFFI i => i = index
        | _ => False)
      | _ => False

/- HOL4: ∀p labs m a be.
    word_loc_val_byte p labs m a be =
    case word_loc_val p labs (m (byte_align a)) of NONE => NONE | SOME w => SOME (get_byte a w be) -/
def word_loc_val_byte {α : Type} (p : word α) (labs : spt (spt Nat)) (m : word α → word_loc α) (a : word α) (be : Prop) : Option (word (Fin 8)) :=
  match word_loc_val p labs (m (byte_align a)) with
  | none => none
  | some w => some (get_byte a w be)

/- HOL4: (line_ok c labs ffis pos' (Label v0 v1 l) ⇔ EVEN pos' ∧ l = 0) ∧
  (line_ok c labs ffis pos' (Asm b bytes l) ⇔
   enc_with_nop c.encode (compile_shmem b) bytes ∧ LENGTH bytes = l ∧ asm_ok (compile_shmem b) c) ∧
  (line_ok c labs ffis pos' (LabAsm Halt w bytes l) ⇔
   (let w1 = -&(pos' + ffi_offset) in enc_with_nop c.encode (Jump w1) bytes ∧ LENGTH bytes = l ∧ asm_ok (Jump w1) c)) ∧
  (line_ok c labs ffis pos' (LabAsm Install w bytes l) ⇔
   (let w1 = -&(pos' + 2 * ffi_offset) in enc_with_nop c.encode (Jump w1) bytes ∧ LENGTH bytes = l ∧ asm_ok (Jump w1) c)) ∧
  (line_ok c labs ffis pos' (LabAsm (CallFFI index) w bytes l) ⇔
   (let
      w1 = -&(pos' + (3 + get_ffi_index ffis (ExtCall index)) * ffi_offset)
    in
      enc_with_nop c.encode (Jump w1) bytes ∧ LENGTH bytes = l ∧ asm_ok (Jump w1) c)) ∧
  (line_ok c labs ffis pos' (LabAsm (Call v24) w bytes l) ⇔ F) ∧
  (line_ok c labs ffis pos' (LabAsm (Jump v19) w bytes l) ⇔
   case get_label (Jump v19) of
     Lab l1 l2 =>
       case lab_lookup l1 l2 labs of
         NONE => F
       | SOME t =>
         (let
            w1 = &t − &pos'
          in
            enc_with_nop c.encode (lab_inst w1 (Jump v19)) bytes ∧ LENGTH bytes = l ∧ asm_ok (lab_inst w1 (Jump v19)) c)) ∧
  (line_ok c labs ffis pos' (LabAsm (JumpCmp v20 v21 v22 v23) w bytes l) ⇔
   case get_label (JumpCmp v20 v21 v22 v23) of
     Lab l1 l2 =>
       case lab_lookup l1 l2 labs of
         NONE => F
       | SOME t =>
         (let
            w1 = &t − &pos'
          in
            enc_with_nop c.encode (lab_inst w1 (JumpCmp v20 v21 v22 v23)) bytes ∧ LENGTH bytes = l ∧
            asm_ok (lab_inst w1 (JumpCmp v20 v21 v22 v23)) c)) ∧
  (line_ok c labs ffis pos' (LabAsm (LocValue v26 v27) w bytes l) ⇔
   case get_label (LocValue v26 v27) of
     Lab l1 l2 =>
       case lab_lookup l1 l2 labs of
         NONE => F
       | SOME t =>
         (let
            w1 = &t − &pos'
          in
            enc_with_nop c.encode (lab_inst w1 (LocValue v26 v27)) bytes ∧ LENGTH bytes = l ∧
            asm_ok (lab_inst w1 (LocValue v26 v27)) c)) -/
def line_ok : asm_config → spt (spt Nat) → List ffiname → Nat → line → Prop
  | c, labs, ffis, pos', Label v0 v1 l => EVEN pos' ∧ l = 0
  | c, labs, ffis, pos', Asm b bytes l =>
    enc_with_nop (asm_config.encode c) (compile_shmem b) bytes ∧ LENGTH bytes = l ∧ asm_ok (compile_shmem b) c
  | c, labs, ffis, pos', LabAsm Halt w bytes l =>
    let w1 := -int_of_num (pos' + ffi_offset);
    enc_with_nop (asm_config.encode c) (asm.Jump w1) bytes ∧ LENGTH bytes = l ∧ asm_ok (asm.Jump w1) c
  | c, labs, ffis, pos', LabAsm Install w bytes l =>
    let w1 := -int_of_num (pos' + 2 * ffi_offset);
    enc_with_nop (asm_config.encode c) (asm.Jump w1) bytes ∧ LENGTH bytes = l ∧ asm_ok (asm.Jump w1) c
  | c, labs, ffis, pos', LabAsm (CallFFI index) w bytes l =>
    let w1 := -int_of_num (pos' + (3 + get_ffi_index ffis (ExtCall index)) * ffi_offset);
    enc_with_nop (asm_config.encode c) (asm.Jump w1) bytes ∧ LENGTH bytes = l ∧ asm_ok (asm.Jump w1) c
  | c, labs, ffis, pos', LabAsm (labLang.Call v24) w bytes l => False
  | c, labs, ffis, pos', LabAsm (labLang.Jump v19) w bytes l =>
    match get_label (labLang.Jump v19) with
    | .Lab l1 l2 =>
      match lab_lookup l1 l2 labs with
      | none => False
      | some t =>
        let w1 := int_of_num t - int_of_num pos';
        enc_with_nop (asm_config.encode c) (lab_inst w1 (labLang.Jump v19)) bytes ∧
          LENGTH bytes = l ∧ asm_ok (lab_inst w1 (labLang.Jump v19)) c
  | c, labs, ffis, pos', LabAsm (labLang.JumpCmp v20 v21 v22 v23) w bytes l =>
    match get_label (labLang.JumpCmp v20 v21 v22 v23) with
    | .Lab l1 l2 =>
      match lab_lookup l1 l2 labs with
      | none => False
      | some t =>
        let w1 := int_of_num t - int_of_num pos';
        enc_with_nop (asm_config.encode c) (lab_inst w1 (labLang.JumpCmp v20 v21 v22 v23)) bytes ∧
          LENGTH bytes = l ∧ asm_ok (lab_inst w1 (labLang.JumpCmp v20 v21 v22 v23)) c
  | c, labs, ffis, pos', LabAsm (LocValue v26 v27) w bytes l =>
    match get_label (LocValue v26 v27) with
    | .Lab l1 l2 =>
      match lab_lookup l1 l2 labs with
      | none => False
      | some t =>
        let w1 := int_of_num t - int_of_num pos';
        enc_with_nop (asm_config.encode c) (lab_inst w1 (LocValue v26 v27)) bytes ∧
          LENGTH bytes = l ∧ asm_ok (lab_inst w1 (LocValue v26 v27)) c

/- HOL4: (∀c labs ffis pos. lines_ok c labs ffis pos [] ⇔ T) ∧
  ∀c labs ffis pos y ys.
    lines_ok c labs ffis pos (y::ys) ⇔ line_ok c labs ffis pos y ∧ lines_ok c labs ffis (pos + line_length y) ys -/
def lines_ok : asm_config → spt (spt Nat) → List ffiname → Nat → List line → Prop
  | c, labs, ffis, pos, [] => True
  | c, labs, ffis, pos, y :: ys =>
    line_ok c labs ffis pos y ∧ lines_ok c labs ffis (pos + line_length y) ys

/- HOL4: (∀pos labs ffis c. all_enc_ok c labs ffis pos [] ⇔ T) ∧
  (∀xs pos md labs k ffis c. all_enc_ok c labs ffis pos (Section k [] md::xs) ⇔ EVEN pos ∧ all_enc_ok c labs ffis pos xs) ∧
  ∀ys y xs pos md labs k ffis c.
    all_enc_ok c labs ffis pos (Section k (y::ys) md::xs) ⇔
    line_ok c labs ffis pos y ∧ all_enc_ok c labs ffis (pos + line_length y) (Section k ys md::xs) -/
def all_enc_ok : asm_config → spt (spt Nat) → List ffiname → Nat → List sec → Prop
  | c, labs, ffis, pos, [] => True
  | c, labs, ffis, pos, Section k [] md :: xs => EVEN pos ∧ all_enc_ok c labs ffis pos xs
  | c, labs, ffis, pos, Section k (y :: ys) md :: xs =>
    line_ok c labs ffis pos y ∧ all_enc_ok c labs ffis (pos + line_length y) (Section k ys md :: xs)

/- HOL4: (∀pos i. pos_val i pos [] = pos) ∧ (∀xs pos md k i. pos_val i pos (Section k [] md::xs) = pos_val i pos xs) ∧
  ∀ys y xs pos md k i.
    pos_val i pos (Section k (y::ys) md::xs) =
    if is_Label y then pos_val i (pos + line_length y) (Section k ys md::xs)
    else if i = 0 then pos
    else pos_val (i − 1) (pos + line_length y) (Section k ys md::xs) -/
def pos_val : Nat → Nat → List sec → Nat
  | i, pos, [] => pos
  | i, pos, Section k [] md :: xs => pos_val i pos xs
  | i, pos, Section k (y :: ys) md :: xs =>
    if is_Label y then pos_val i (pos + line_length y) (Section k ys md :: xs)
    else if i = 0 then pos else pos_val (i - 1) (pos + line_length y) (Section k ys md :: xs)

/- HOL4: (∀i pos. sec_pos_val i pos [] = NONE) ∧
  ∀i pos y ys.
    sec_pos_val i pos (y::ys) =
    if is_Label y then sec_pos_val i (pos + line_length y) ys
    else if i = 0 then SOME pos
    else sec_pos_val (i − 1) (pos + line_length y) ys -/
def sec_pos_val : Nat → Nat → List line → Option Nat
  | i, pos, [] => none
  | i, pos, y :: ys =>
    if is_Label y then sec_pos_val i (pos + line_length y) ys
    else if i = 0 then some pos else sec_pos_val (i - 1) (pos + line_length y) ys

/- HOL4: ∀c labs code.
    good_code c labs code ⇔
    EVERY sec_ends_with_label code ∧ EVERY sec_labels_ok code ∧ ALL_DISTINCT (MAP Section_num code) ∧
    EVERY (ALL_DISTINCT ∘ extract_labels ∘ Section_lines) code ∧ DISJOINT (domain labs) (set (MAP Section_num code)) ∧
    restrict_nonzero (get_labels code) ⊆ get_code_labels code ∪ labs_domain labs ∧ all_enc_ok_pre c code -/
def good_code {α : Type} (c : asm_config) (labs : spt (spt α)) (code : List sec) : Prop :=
  EVERY sec_ends_with_label code ∧
    EVERY sec_labels_ok code ∧
      ALL_DISTINCT (MAP Section_num code) ∧
        EVERY (ALL_DISTINCT ∘ extract_labels ∘ Section_lines) code ∧
          DISJOINT (domain labs) (LIST_TO_SET (MAP Section_num code)) ∧
            SUBSET (restrict_nonzero (get_labels code)) (UNION (get_code_labels code) (labs_domain labs)) ∧
              EVERY (sec_ok_pre c) code

/- HOL4: num_pcs [] = 0 ∧ (∀v0 rest md. num_pcs (Section v0 [] md::rest) = num_pcs rest) ∧
  ∀xs x rest md k.
    num_pcs (Section k (x::xs) md::rest) =
    if is_Label x then num_pcs (Section k xs md::rest) else 1 + num_pcs (Section k xs md::rest) -/
def num_pcs : List sec → Nat
  | [] => 0
  | Section v0 [] md :: rest => num_pcs rest
  | Section k (x :: xs) md :: rest =>
    if is_Label x then num_pcs (Section k xs md :: rest) else 1 + num_pcs (Section k xs md :: rest)

/- HOL4: ∀mc_conf p code2 s1_shared_mem_domain.
    share_mem_domain_code_rel mc_conf p code2 s1_shared_mem_domain ⇔
    (∀pc op re a inst len i.
       asm_fetch_aux pc code2 = SOME (Asm (ShareMem op re a) inst len) ∧ mmio_pcs_min_index mc_conf.ffi_names = SOME i ⇒
       ∃index.
         i ≤ index ∧ find_index (p + n2w (pos_val pc 0 code2)) mc_conf.ffi_entry_pcs 0 = SOME index ∧
         (let
            (name,nb) = get_memop_info op
          in
            mc_conf.ffi_names❲index❳ = SharedMem name ∧
            ALOOKUP mc_conf.mmio_info index = SOME (nb,a,re,p + n2w (pos_val pc 0 code2 + len)))) ∧
    (∀pc line.
       asm_fetch_aux pc code2 = SOME line ∧ (∀op re a inst len. line ≠ Asm (ShareMem op re a) inst len) ⇒
       DISJOINT (set mc_conf.ffi_entry_pcs) {p + n2w a + n2w (pos_val pc 0 code2) | a < LENGTH (line_bytes line)}) ∧
    (∀a. byte_align a ∈ s1_shared_mem_domain ⇒ a ∈ s1_shared_mem_domain) ∧
    mc_conf.shared_addresses = s1_shared_mem_domain -/
def share_mem_domain_code_rel {α β γ : Type} (mc_conf : machine_config α β γ) (p : word α) (code2 : List sec) (s1_shared_mem_domain : word α → Prop) : Prop :=
  (∀ (pc : Nat) (op : memop) (re : Nat) (a : addr) (inst : List (word (Fin 8))) (len i : Nat),
      asm_fetch_aux pc code2 = some (Asm (ShareMem op re a) inst len) ∧
          mmio_pcs_min_index (machine_config.ffi_names mc_conf) = some i →
        ∃ index,
          i ≤ index ∧
            find_index (word_add p (n2w (pos_val pc 0 code2))) (machine_config.ffi_entry_pcs mc_conf) 0 = some index ∧
              let (name, nb) := get_memop_info op;
              EL index (machine_config.ffi_names mc_conf) = SharedMem name ∧
                ALOOKUP (machine_config.mmio_info mc_conf) index =
                  some (nb, a, re, word_add p (n2w (pos_val pc 0 code2 + len)))) ∧
    (∀ (pc : Nat) (line : line),
        (asm_fetch_aux pc code2 = some line ∧
            ∀ (op : memop) (re : Nat) (a : addr) (inst : List (word (Fin 8))) (len : Nat),
              ¬line = Asm (ShareMem op re a) inst len) →
          DISJOINT (LIST_TO_SET (machine_config.ffi_entry_pcs mc_conf))
            (GSPEC fun a => (word_add (word_add p (n2w a)) (n2w (pos_val pc 0 code2)), a < LENGTH (line_bytes line)))) ∧
      (∀ (a : word α), IN (byte_align a) s1_shared_mem_domain → IN a s1_shared_mem_domain) ∧
        machine_config.shared_addresses mc_conf = s1_shared_mem_domain

/- HOL4: ∀mc_conf s1 t1 ms1.
    share_mem_state_rel mc_conf s1 t1 ms1 ⇔
    (∀ms2 k index new_bytes t1 nb ad offs re pc' ad' st new_st i.
       mmio_pcs_min_index mc_conf.ffi_names = SOME i ∧ i ≤ index ∧ index < LENGTH mc_conf.ffi_names ∧
       call_FFI_rel꙳ s1.ffi st ∧ ALOOKUP mc_conf.mmio_info index = SOME (nb,Addr ad offs,re,pc') ∧
       mc_conf.prog_addresses = t1.mem_domain ∧ ad' = mc_conf.target.get_reg ms2 ad + i2w offs ∧
       target_state_rel mc_conf.target (t1 with pc := mc_conf.ffi_entry_pcs❲index❳) ms2 ⇒
       ∃op.
         mc_conf.ffi_names❲index❳ = SharedMem op ∧
         case op of
           MappedRead =>
             (if nb = 0w then w2n ad' MOD (dimindex (:α) DIV 8) = 0 else T) ∧ ad' ∈ mc_conf.shared_addresses ∧
             is_valid_mapped_read (mc_conf.target.get_pc ms2) nb (Addr ad offs) re pc' mc_conf.target ms2
               mc_conf.prog_addresses ∧
             call_FFI st (SharedMem MappedRead) [nb] (word_to_bytes ad' F) = FFI_return new_st new_bytes ⇒
             target_state_rel mc_conf.target
               (t1 with <|pc := pc'; regs := (λn. if n = re then word_of_bytes F 0w new_bytes else t1.regs n)|>)
               (mc_conf.ffi_interfer k (index,new_bytes,ms2))
         | MappedWrite =>
           (if nb = 0w then w2n ad' MOD (dimindex (:α) DIV 8) = 0 else T) ∧ ad' ∈ mc_conf.shared_addresses ∧
           is_valid_mapped_write (mc_conf.target.get_pc ms2) nb (Addr ad offs) re pc' mc_conf.target ms2
             mc_conf.prog_addresses ∧
           call_FFI st (SharedMem MappedWrite) [nb]
             ((let
                 w = mc_conf.target.get_reg ms2 re
               in
                 if nb = 0w then word_to_bytes w F else word_to_bytes_aux (w2n nb) w F) ++ word_to_bytes ad' F) =
           FFI_return new_st new_bytes ⇒
           target_state_rel mc_conf.target (t1 with pc := pc') (mc_conf.ffi_interfer k (index,new_bytes,ms2))) ∧
    ∀index i.
      mmio_pcs_min_index mc_conf.ffi_names = SOME i ∧ index < LENGTH mc_conf.ffi_names ∧ i ≤ index ⇒
      mc_conf.halt_pc ≠ mc_conf.ffi_entry_pcs❲index❳ ∧ mc_conf.install_pc ≠ mc_conf.ffi_entry_pcs❲index❳ -/
def share_mem_state_rel {α β γ δ ffi : Type} (mc_conf : machine_config β γ δ) (s1 : state α config ffi) (t1 : ε) (ms1 : φ) : Prop :=
  (∀ (ms2 : γ) (k index : Nat) (new_bytes : List (word (Fin 8))) (t1 : asm_state β) (nb : word (Fin 8)) (ad : Nat)
      (offs : Int) (re : Nat) (pc' ad' : word β) (st new_st : ffi_state ffi) (i : Nat),
      mmio_pcs_min_index (machine_config.ffi_names mc_conf) = some i ∧
          i ≤ index ∧
            index < LENGTH (machine_config.ffi_names mc_conf) ∧
              RTC call_FFI_rel (state.ffi s1) st ∧
                ALOOKUP (machine_config.mmio_info mc_conf) index = some (nb, Addr ad offs, re, pc') ∧
                  machine_config.prog_addresses mc_conf = asm_state.mem_domain t1 ∧
                    ad' = word_add (target.get_reg (machine_config.target mc_conf) ms2 ad) (i2w offs) ∧
                      target_state_rel (machine_config.target mc_conf)
                        { t1 with pc := EL index (machine_config.ffi_entry_pcs mc_conf) } ms2 →
        ∃ op,
          EL index (machine_config.ffi_names mc_conf) = SharedMem op ∧
            match op with
            | .MappedRead =>
              (if nb = n2w 0 then w2n ad' % (dimindex α / 8) = 0 else True) ∧
                  IN ad' (machine_config.shared_addresses mc_conf) ∧
                    is_valid_mapped_read (target.get_pc (machine_config.target mc_conf) ms2) nb (Addr ad offs) re pc'
                        (machine_config.target mc_conf) ms2 (machine_config.prog_addresses mc_conf) ∧
                      call_FFI st (SharedMem MappedRead) [nb] (word_to_bytes ad' False) = FFI_return new_st new_bytes →
                target_state_rel (machine_config.target mc_conf)
                  { t1 with
                    regs := fun n => if n = re then word_of_bytes False (n2w 0) new_bytes else asm_state.regs t1 n,
                    pc := pc' }
                  (machine_config.ffi_interfer mc_conf k (index, new_bytes, ms2))
            | .MappedWrite =>
              (if nb = n2w 0 then w2n ad' % (dimindex α / 8) = 0 else True) ∧
                  IN ad' (machine_config.shared_addresses mc_conf) ∧
                    is_valid_mapped_write (target.get_pc (machine_config.target mc_conf) ms2) nb (Addr ad offs) re pc'
                        (machine_config.target mc_conf) ms2 (machine_config.prog_addresses mc_conf) ∧
                      call_FFI st (SharedMem MappedWrite) [nb]
                          (APPEND
                            (let w := target.get_reg (machine_config.target mc_conf) ms2 re;
                            if nb = n2w 0 then word_to_bytes w False else word_to_bytes_aux (w2n nb) w False)
                            (word_to_bytes ad' False)) =
                        FFI_return new_st new_bytes →
                target_state_rel (machine_config.target mc_conf) { t1 with pc := pc' }
                  (machine_config.ffi_interfer mc_conf k (index, new_bytes, ms2))) ∧
    ∀ (index i : Nat),
      mmio_pcs_min_index (machine_config.ffi_names mc_conf) = some i ∧
          index < LENGTH (machine_config.ffi_names mc_conf) ∧ i ≤ index →
        ¬machine_config.halt_pc mc_conf = EL index (machine_config.ffi_entry_pcs mc_conf) ∧
          ¬machine_config.install_pc mc_conf = EL index (machine_config.ffi_entry_pcs mc_conf)

/- HOL4: ∀code ffi_names.
    no_install_or_no_share_mem code ffi_names ⇔
    no_share_mem_inst code ∧ EVERY (λx. ∃s. x = ExtCall s) ffi_names ∨ no_install code -/
def no_install_or_no_share_mem (code : List sec) (ffi_names : List ffiname) : Prop :=
  no_share_mem_inst code ∧ EVERY (fun x => ∃ s, x = ExtCall s) ffi_names ∨ no_install code

/- HOL4: ∀mc_conf ms s1.
    oracle_tie mc_conf ms s1 ⇔
    s1.io_regs = target_io_regs mc_conf s1.ffi ms ∧ s1.io_fp_regs = target_io_fp_regs mc_conf s1.ffi ms ∧
    s1.cc_regs = target_cc_regs mc_conf s1.ffi ms ∧ s1.cc_fp_regs = target_cc_fp_regs mc_conf s1.ffi ms -/
def oracle_tie {α β γ ffi state : Type} (mc_conf : machine_config α state β) (ms : state) (s1 : labSem.state α γ ffi) : Prop :=
  labSem.state.io_regs s1 = target_io_regs mc_conf (labSem.state.ffi s1) ms ∧
    labSem.state.io_fp_regs s1 = target_io_fp_regs mc_conf (labSem.state.ffi s1) ms ∧
      labSem.state.cc_regs s1 = target_cc_regs mc_conf (labSem.state.ffi s1) ms ∧
        labSem.state.cc_fp_regs s1 = target_cc_fp_regs mc_conf (labSem.state.ffi s1) ms

/- HOL4: ∀mc_conf code2 labs p s1 t1 ms1.
    state_rel (mc_conf,code2,labs,p) s1 t1 ms1 ⇔
    target_state_rel mc_conf.target t1 ms1 ∧ good_dimindex (:α) ∧ mc_conf.prog_addresses = t1.mem_domain ∧
    mc_conf.halt_pc ∉ mc_conf.prog_addresses ∧ mc_conf.install_pc ∉ mc_conf.prog_addresses ∧
    reg_ok s1.ptr_reg mc_conf.target.config ∧ mc_conf.ptr_reg = s1.ptr_reg ∧ reg_ok s1.len_reg mc_conf.target.config ∧
    mc_conf.len_reg = s1.len_reg ∧ reg_ok s1.ptr2_reg mc_conf.target.config ∧ mc_conf.ptr2_reg = s1.ptr2_reg ∧
    reg_ok s1.len2_reg mc_conf.target.config ∧ mc_conf.len2_reg = s1.len2_reg ∧
    reg_ok s1.link_reg mc_conf.target.config ∧
    (∃i. mmio_pcs_min_index mc_conf.ffi_names = SOME i ∧
         ∀index.
           if i ≤ index ∧ index < LENGTH mc_conf.ffi_names then ∃info. ALOOKUP mc_conf.mmio_info index = SOME info
           else ALOOKUP mc_conf.mmio_info index = NONE) ∧
    (∀ms2 k index new_bytes t1 bytes bytes2 st new_st i.
       mmio_pcs_min_index mc_conf.ffi_names = SOME i ∧ index < i ∧
       read_ffi_bytearrays mc_conf ms2 = (SOME bytes,SOME bytes2) ∧ call_FFI_rel꙳ s1.ffi st ∧
       call_FFI st mc_conf.ffi_names❲index❳ bytes bytes2 = FFI_return new_st new_bytes ∧
       mc_conf.prog_addresses = t1.mem_domain ∧
       target_state_rel mc_conf.target (t1 with pc := p − n2w ((3 + index) * ffi_offset)) ms2 ∧
       aligned mc_conf.target.config.code_alignment (t1.regs s1.link_reg) ⇒
       (let
          ms' = mc_conf.ffi_interfer k (index,new_bytes,ms2)
        in
          target_state_rel mc_conf.target
            (t1 with
             <|regs :=
                 (λa.
                    if
                      MEM a mc_conf.callee_saved_regs ∨ ¬(a < mc_conf.target.config.reg_count) ∨
                      MEM a mc_conf.target.config.avoid_regs
                    then
                      t1.regs a
                    else mc_conf.target.get_reg ms' a); fp_regs := (λn. mc_conf.target.get_fp_reg ms' n);
               mem := asm_write_bytearray (t1.regs s1.ptr2_reg) new_bytes t1.mem; pc := t1.regs s1.link_reg|>) ms')) ∧
    (∀ms2 t1 k bytes.
       mc_conf.prog_addresses = t1.mem_domain ∧
       read_ffi_bytearray mc_conf mc_conf.ptr_reg mc_conf.len_reg ms2 = SOME bytes ∧
       LENGTH bytes ≤ s1.code_buffer.space_left ∧
       target_state_rel mc_conf.target (t1 with pc := p − n2w (2 * ffi_offset)) ms2 ∧
       aligned mc_conf.target.config.code_alignment (t1.regs s1.link_reg) ⇒
       (let
          ms' = mc_conf.install_interfer k (bytes,ms2)
        in
          target_state_rel mc_conf.target
            (t1 with
             <|regs :=
                 (λa.
                    if
                      MEM a mc_conf.callee_saved_regs ∨ a = s1.ptr_reg ∨ ¬(a < mc_conf.target.config.reg_count) ∨
                      MEM a mc_conf.target.config.avoid_regs
                    then
                      if a = s1.ptr_reg then t1.regs s1.ptr2_reg else t1.regs a
                    else mc_conf.target.get_reg ms' a); fp_regs := (λn. mc_conf.target.get_fp_reg ms' n);
               mem := asm_write_bytearray (t1.regs s1.ptr2_reg) bytes t1.mem; pc := t1.regs s1.link_reg|>) ms')) ∧
    s1.compile = compile_lab mc_conf.target.config ∧
    (no_share_mem_inst code2 ⇒
     ∀k. (let
            (cfg,code) = s1.compile_oracle k
          in
            good_code mc_conf.target.config cfg.labels code ∧ no_share_mem_inst code ∧
            (k = 0 ⇒ cfg.labels = labs ∧ cfg.pos = LENGTH (prog_to_bytes code2) ∧ cfg.ffi_names = SOME mc_conf.ffi_names))) ∧
    (∀l1 l2 x. lab_lookup l1 l2 labs = SOME x ⇒ EVEN x) ∧ 1w && p = 0w ∧
    list_subset (FILTER (λx. ∃s. x = ExtCall s) (find_ffi_names s1.code)) mc_conf.ffi_names ∧
    EVEN (LENGTH (prog_to_bytes code2)) ∧
    (∀name i.
       MEM name mc_conf.ffi_names ∧ mmio_pcs_min_index mc_conf.ffi_names = SOME i ∧
       get_ffi_index mc_conf.ffi_names name < i ⇒
       (∃s. name = ExtCall s) ∧
       p − n2w ((3 + get_ffi_index mc_conf.ffi_names name) * ffi_offset) ∉ mc_conf.prog_addresses ∧
       p − n2w ((3 + get_ffi_index mc_conf.ffi_names name) * ffi_offset) ≠ mc_conf.halt_pc ∧
       p − n2w ((3 + get_ffi_index mc_conf.ffi_names name) * ffi_offset) ≠ mc_conf.install_pc ∧
       find_index (p − n2w ((3 + get_ffi_index mc_conf.ffi_names name) * ffi_offset)) mc_conf.ffi_entry_pcs 0 =
       SOME (get_ffi_index mc_conf.ffi_names name)) ∧ p − n2w ffi_offset = mc_conf.halt_pc ∧
    p − n2w (2 * ffi_offset) = mc_conf.install_pc ∧
    interference_ok mc_conf.next_interfer (mc_conf.target.proj t1.mem_domain) ∧
    (∀l1 l2 x2. loc_to_pc l1 l2 s1.code = SOME x2 ⇒ lab_lookup l1 l2 labs = SOME (pos_val x2 0 code2)) ∧
    (∀r. s1.fp_regs r = t1.fp_regs r) ∧ (∀r. word_loc_val p labs (read_reg r s1) = SOME (t1.regs r)) ∧
    (∀a. byte_align a ∈ s1.mem_domain ⇒
         a ∈ t1.mem_domain ∧ a ∈ s1.mem_domain ∧ word_loc_val_byte p labs s1.mem a s1.be = SOME (t1.mem a)) ∧
    (∀n. n < s1.code_buffer.space_left ⇒
         (let
            addr = s1.code_buffer.position + n2w (LENGTH s1.code_buffer.buffer + n)
          in
            addr ∈ t1.mem_domain ∧ addr ∉ s1.mem_domain)) ∧
    bytes_in_mem p (prog_to_bytes code2) t1.mem t1.mem_domain s1.mem_domain ∧
    s1.code_buffer.position = p + n2w (LENGTH (prog_to_bytes code2)) ∧
    bytes_in_mem s1.code_buffer.position s1.code_buffer.buffer t1.mem t1.mem_domain s1.mem_domain ∧
    LENGTH (prog_to_bytes code2) + LENGTH s1.code_buffer.buffer + s1.code_buffer.space_left < dimword (:α) ∧
    (∀bn.
       bn < LENGTH s1.code_buffer.buffer + s1.code_buffer.space_left ⇒
       ¬MEM (s1.code_buffer.position + n2w bn) mc_conf.ffi_entry_pcs) ∧ ¬s1.failed ∧ ¬t1.failed ∧ (s1.be ⇔ t1.be) ∧
    t1.pc = p + n2w (pos_val s1.pc 0 code2) ∧ p && n2w (2 ** t1.align − 1) = 0w ∧
    (case mc_conf.target.config.link_reg of NONE => T | SOME r => t1.lr = r) ∧
    (t1.be ⇔ mc_conf.target.config.big_endian) ∧ t1.align = mc_conf.target.config.code_alignment ∧
    enc_ok mc_conf.target.config ∧
    all_enc_ok mc_conf.target.config labs (TAKE (THE (mmio_pcs_min_index mc_conf.ffi_names)) mc_conf.ffi_names) 0 code2 ∧
    EVERY sec_labels_ok code2 ∧ code_similar s1.code code2 ∧ share_mem_state_rel mc_conf s1 t1 ms1 ∧
    share_mem_domain_code_rel mc_conf p code2 s1.shared_mem_domain ∧
    LENGTH mc_conf.ffi_names = LENGTH mc_conf.ffi_entry_pcs ∧ no_install_or_no_share_mem code2 mc_conf.ffi_names -/
def state_rel {α β γ ffi : Type} : machine_config α β γ × List sec × spt (spt Nat) × word α → state α config ffi → asm_state α → β → Prop
  | (mc_conf, code2, labs, p), s1, t1, ms1 =>
    target_state_rel (machine_config.target mc_conf) t1 ms1 ∧
      good_dimindex α ∧
        machine_config.prog_addresses mc_conf = asm_state.mem_domain t1 ∧
          ¬IN (machine_config.halt_pc mc_conf) (machine_config.prog_addresses mc_conf) ∧
            ¬IN (machine_config.install_pc mc_conf) (machine_config.prog_addresses mc_conf) ∧
              reg_ok (state.ptr_reg s1) (target.config (machine_config.target mc_conf)) ∧
                machine_config.ptr_reg mc_conf = state.ptr_reg s1 ∧
                  reg_ok (state.len_reg s1) (target.config (machine_config.target mc_conf)) ∧
                    machine_config.len_reg mc_conf = state.len_reg s1 ∧
                      reg_ok (state.ptr2_reg s1) (target.config (machine_config.target mc_conf)) ∧
                        machine_config.ptr2_reg mc_conf = state.ptr2_reg s1 ∧
                          reg_ok (state.len2_reg s1) (target.config (machine_config.target mc_conf)) ∧
                            machine_config.len2_reg mc_conf = state.len2_reg s1 ∧
                              reg_ok (state.link_reg s1) (target.config (machine_config.target mc_conf)) ∧
                                (∃ i,
                                    mmio_pcs_min_index (machine_config.ffi_names mc_conf) = some i ∧
                                      ∀ (index : Nat),
                                        if i ≤ index ∧ index < LENGTH (machine_config.ffi_names mc_conf) then
                                          ∃ info, ALOOKUP (machine_config.mmio_info mc_conf) index = some info
                                        else ALOOKUP (machine_config.mmio_info mc_conf) index = none) ∧
                                  (∀ (ms2 : β) (k index : Nat) (new_bytes : List (word (Fin 8))) (t1 : asm_state α)
                                      (bytes bytes2 : List (word (Fin 8))) (st new_st : ffi_state ffi) (i : Nat),
                                      mmio_pcs_min_index (machine_config.ffi_names mc_conf) = some i ∧
                                          index < i ∧
                                            read_ffi_bytearrays mc_conf ms2 = (some bytes, some bytes2) ∧
                                              RTC call_FFI_rel (state.ffi s1) st ∧
                                                call_FFI st (EL index (machine_config.ffi_names mc_conf)) bytes bytes2 =
                                                    FFI_return new_st new_bytes ∧
                                                  machine_config.prog_addresses mc_conf = asm_state.mem_domain t1 ∧
                                                    target_state_rel (machine_config.target mc_conf)
                                                        { t1 with pc := word_sub p (n2w ((3 + index) * ffi_offset)) }
                                                        ms2 ∧
                                                      aligned
                                                        (asm_config.code_alignment
                                                          (target.config (machine_config.target mc_conf)))
                                                        (asm_state.regs t1 (state.link_reg s1)) →
                                        let ms' := machine_config.ffi_interfer mc_conf k (index, new_bytes, ms2);
                                        target_state_rel (machine_config.target mc_conf)
                                          { t1 with
                                            regs := fun a =>
                                              if
                                                  MEM a (machine_config.callee_saved_regs mc_conf) ∨
                                                    ¬a <
                                                          asm_config.reg_count
                                                            (target.config (machine_config.target mc_conf)) ∨
                                                      IN a
                                                        (LIST_TO_SET
                                                          (asm_config.avoid_regs
                                                            (target.config (machine_config.target mc_conf)))) then
                                                asm_state.regs t1 a
                                              else target.get_reg (machine_config.target mc_conf) ms' a,
                                            fp_regs := fun n => target.get_fp_reg (machine_config.target mc_conf) ms' n,
                                            mem :=
                                              asm_write_bytearray (asm_state.regs t1 (state.ptr2_reg s1)) new_bytes
                                                (asm_state.mem t1),
                                            pc := asm_state.regs t1 (state.link_reg s1) }
                                          ms') ∧
                                    (∀ (ms2 : β) (t1 : asm_state α) (k : Nat) (bytes : List (word (Fin 8))),
                                        machine_config.prog_addresses mc_conf = asm_state.mem_domain t1 ∧
                                            read_ffi_bytearray mc_conf (machine_config.ptr_reg mc_conf)
                                                  (machine_config.len_reg mc_conf) ms2 =
                                                some bytes ∧
                                              LENGTH bytes ≤ buffer.space_left (state.code_buffer s1) ∧
                                                target_state_rel (machine_config.target mc_conf)
                                                    { t1 with pc := word_sub p (n2w (2 * ffi_offset)) } ms2 ∧
                                                  aligned
                                                    (asm_config.code_alignment
                                                      (target.config (machine_config.target mc_conf)))
                                                    (asm_state.regs t1 (state.link_reg s1)) →
                                          let ms' := machine_config.install_interfer mc_conf k (bytes, ms2);
                                          target_state_rel (machine_config.target mc_conf)
                                            { t1 with
                                              regs := fun a =>
                                                if
                                                    MEM a (machine_config.callee_saved_regs mc_conf) ∨
                                                      a = state.ptr_reg s1 ∨
                                                        ¬a <
                                                              asm_config.reg_count
                                                                (target.config (machine_config.target mc_conf)) ∨
                                                          IN a
                                                            (LIST_TO_SET
                                                              (asm_config.avoid_regs
                                                                (target.config (machine_config.target mc_conf)))) then
                                                  if a = state.ptr_reg s1 then asm_state.regs t1 (state.ptr2_reg s1)
                                                  else asm_state.regs t1 a
                                                else target.get_reg (machine_config.target mc_conf) ms' a,
                                              fp_regs := fun n => target.get_fp_reg (machine_config.target mc_conf) ms' n,
                                              mem :=
                                                asm_write_bytearray (asm_state.regs t1 (state.ptr2_reg s1)) bytes
                                                  (asm_state.mem t1),
                                              pc := asm_state.regs t1 (state.link_reg s1) }
                                            ms') ∧
                                      state.compile s1 = compile_lab (target.config (machine_config.target mc_conf)) ∧
                                        (no_share_mem_inst code2 →
                                            ∀ (k : Nat),
                                              let (cfg, code) := state.compile_oracle s1 k;
                                              good_code (target.config (machine_config.target mc_conf))
                                                  (config.labels cfg) code ∧
                                                no_share_mem_inst code ∧
                                                  (k = 0 →
                                                    config.labels cfg = labs ∧
                                                      config.pos cfg = LENGTH (prog_to_bytes code2) ∧
                                                        config.ffi_names cfg = some (machine_config.ffi_names mc_conf))) ∧
                                          (∀ (l1 l2 x : Nat), lab_lookup l1 l2 labs = some x → EVEN x) ∧
                                            word_and (n2w 1) p = n2w 0 ∧
                                              list_subset
                                                  (FILTER (fun x => ∃ s, x = ExtCall s) (find_ffi_names (state.code s1)))
                                                  (machine_config.ffi_names mc_conf) ∧
                                                EVEN (LENGTH (prog_to_bytes code2)) ∧
                                                  (∀ (name : ffiname) (i : Nat),
                                                      MEM name (machine_config.ffi_names mc_conf) ∧
                                                          mmio_pcs_min_index (machine_config.ffi_names mc_conf) = some i ∧
                                                            get_ffi_index (machine_config.ffi_names mc_conf) name < i →
                                                        (∃ s, name = ExtCall s) ∧
                                                          ¬IN
                                                                (word_sub p
                                                                  (n2w
                                                                    ((3 +
                                                                        get_ffi_index (machine_config.ffi_names mc_conf)
                                                                          name) *
                                                                      ffi_offset)))
                                                                (machine_config.prog_addresses mc_conf) ∧
                                                            ¬word_sub p
                                                                    (n2w
                                                                      ((3 +
                                                                          get_ffi_index (machine_config.ffi_names mc_conf)
                                                                            name) *
                                                                        ffi_offset)) =
                                                                  machine_config.halt_pc mc_conf ∧
                                                              ¬word_sub p
                                                                      (n2w
                                                                        ((3 +
                                                                            get_ffi_index
                                                                              (machine_config.ffi_names mc_conf) name) *
                                                                          ffi_offset)) =
                                                                    machine_config.install_pc mc_conf ∧
                                                                find_index
                                                                    (word_sub p
                                                                      (n2w
                                                                        ((3 +
                                                                            get_ffi_index
                                                                              (machine_config.ffi_names mc_conf) name) *
                                                                          ffi_offset)))
                                                                    (machine_config.ffi_entry_pcs mc_conf) 0 =
                                                                  some
                                                                    (get_ffi_index (machine_config.ffi_names mc_conf)
                                                                      name)) ∧
                                                    word_sub p (n2w ffi_offset) = machine_config.halt_pc mc_conf ∧
                                                      word_sub p (n2w (2 * ffi_offset)) =
                                                          machine_config.install_pc mc_conf ∧
                                                        interference_ok (machine_config.next_interfer mc_conf)
                                                            (target.proj (machine_config.target mc_conf)
                                                              (asm_state.mem_domain t1)) ∧
                                                          (∀ (l1 l2 x2 : Nat),
                                                              loc_to_pc l1 l2 (state.code s1) = some x2 →
                                                                lab_lookup l1 l2 labs = some (pos_val x2 0 code2)) ∧
                                                            (∀ (r : Nat), state.fp_regs s1 r = asm_state.fp_regs t1 r) ∧
                                                              (∀ (r : Nat),
                                                                  word_loc_val p labs (state.regs s1 r) =
                                                                    some (asm_state.regs t1 r)) ∧
                                                                (∀ (a : word α),
                                                                    IN (byte_align a) (state.mem_domain s1) →
                                                                      IN a (asm_state.mem_domain t1) ∧
                                                                        IN a (state.mem_domain s1) ∧
                                                                          word_loc_val_byte p labs (state.mem s1) a
                                                                              (state.be s1) =
                                                                            some (asm_state.mem t1 a)) ∧
                                                                  (∀ (n : Nat),
                                                                      n < buffer.space_left (state.code_buffer s1) →
                                                                        let addr :=
                                                                          word_add
                                                                            (buffer.position (state.code_buffer s1))
                                                                            (n2w
                                                                              (LENGTH
                                                                                  (buffer.buffer (state.code_buffer s1)) +
                                                                                n));
                                                                        IN addr (asm_state.mem_domain t1) ∧
                                                                          ¬IN addr (state.mem_domain s1)) ∧
                                                                    bytes_in_mem p (prog_to_bytes code2)
                                                                        (asm_state.mem t1) (asm_state.mem_domain t1)
                                                                        (state.mem_domain s1) ∧
                                                                      buffer.position (state.code_buffer s1) =
                                                                          word_add p
                                                                            (n2w (LENGTH (prog_to_bytes code2))) ∧
                                                                        bytes_in_mem
                                                                            (buffer.position (state.code_buffer s1))
                                                                            (buffer.buffer (state.code_buffer s1))
                                                                            (asm_state.mem t1) (asm_state.mem_domain t1)
                                                                            (state.mem_domain s1) ∧
                                                                          LENGTH (prog_to_bytes code2) +
                                                                                  LENGTH
                                                                                    (buffer.buffer
                                                                                      (state.code_buffer s1)) +
                                                                                buffer.space_left (state.code_buffer s1) <
                                                                              dimword α ∧
                                                                            (∀ (bn : Nat),
                                                                                bn <
                                                                                    LENGTH
                                                                                        (buffer.buffer
                                                                                          (state.code_buffer s1)) +
                                                                                      buffer.space_left
                                                                                        (state.code_buffer s1) →
                                                                                  ¬IN
                                                                                      (word_add
                                                                                        (buffer.position
                                                                                          (state.code_buffer s1))
                                                                                        (n2w bn))
                                                                                      (LIST_TO_SET
                                                                                        (machine_config.ffi_entry_pcs
                                                                                          mc_conf))) ∧
                                                                              ¬state.failed s1 ∧
                                                                                ¬asm_state.failed t1 ∧
                                                                                  state.be s1 = asm_state.be t1 ∧
                                                                                    asm_state.pc t1 =
                                                                                        word_add p
                                                                                          (n2w
                                                                                            (pos_val (state.pc s1) 0
                                                                                              code2)) ∧
                                                                                      word_and p
                                                                                            (n2w
                                                                                              (2 ^ asm_state.align t1 -
                                                                                                1)) =
                                                                                          n2w 0 ∧
                                                                                        (match
                                                                                            asm_config.link_reg
                                                                                              (target.config
                                                                                                (machine_config.target
                                                                                                  mc_conf)) with
                                                                                          | none => True
                                                                                          | some r =>
                                                                                            asm_state.lr t1 = r) ∧
                                                                                          asm_state.be t1 =
                                                                                              asm_config.big_endian
                                                                                                (target.config
                                                                                                  (machine_config.target
                                                                                                    mc_conf)) ∧
                                                                                            asm_state.align t1 =
                                                                                                asm_config.code_alignment
                                                                                                  (target.config
                                                                                                    (machine_config.target
                                                                                                      mc_conf)) ∧
                                                                                              enc_ok
                                                                                                  (target.config
                                                                                                    (machine_config.target
                                                                                                      mc_conf)) ∧
                                                                                                all_enc_ok
                                                                                                    (target.config
                                                                                                      (machine_config.target
                                                                                                        mc_conf))
                                                                                                    labs
                                                                                                    (TAKE
                                                                                                      (THE
                                                                                                        (mmio_pcs_min_index
                                                                                                          (machine_config.ffi_names
                                                                                                            mc_conf)))
                                                                                                      (machine_config.ffi_names
                                                                                                        mc_conf))
                                                                                                    0 code2 ∧
                                                                                                  EVERY sec_labels_ok
                                                                                                      code2 ∧
                                                                                                    code_similar
                                                                                                        (state.code s1)
                                                                                                        code2 ∧
                                                                                                      share_mem_state_rel
                                                                                                          mc_conf s1 t1
                                                                                                          ms1 ∧
                                                                                                        share_mem_domain_code_rel
                                                                                                            mc_conf p
                                                                                                            code2
                                                                                                            (state.shared_mem_domain
                                                                                                              s1) ∧
                                                                                                          LENGTH
                                                                                                                (machine_config.ffi_names
                                                                                                                  mc_conf) =
                                                                                                              LENGTH
                                                                                                                (machine_config.ffi_entry_pcs
                                                                                                                  mc_conf) ∧
                                                                                                            no_install_or_no_share_mem
                                                                                                              code2
                                                                                                              (machine_config.ffi_names
                                                                                                                mc_conf)

/- HOL4: (∀v0 v1 l. line_len (Label v0 v1 l) = l) ∧ (∀v2 v3 l. line_len (Asm v2 v3 l) = l) ∧
  ∀v4 v5 v6 l. line_len (LabAsm v4 v5 v6 l) = l -/
def line_len : line → Nat
  | Label v0 v1 l => l
  | Asm v2 v3 l => l
  | LabAsm v4 v5 v6 l => l

/- HOL4: (∀pos labs ffis enc. enc_lines_again_simp labs ffis pos enc [] = ([],T)) ∧
  (∀xs w pos labs l ffis enc bytes a.
     enc_lines_again_simp labs ffis pos enc (LabAsm a w bytes l::xs) =
     (let
        w1 = get_jump_offset a ffis labs pos
      in
        if w = w1 then
          (let (rest,ok) = enc_lines_again_simp labs ffis (pos + l) enc xs in (LabAsm a w bytes l::rest,ok))
        else
          (let
             bs = enc (lab_inst w1 a);
             l1 = MAX (LENGTH bs) l;
             (rest,ok) = enc_lines_again_simp labs ffis (pos + l1) enc xs
           in
             (LabAsm a w1 bs l1::rest,l1 = l ∧ ok)))) ∧
  (∀xs pos labs l k2 k1 ffis enc.
     enc_lines_again_simp labs ffis pos enc (Label k1 k2 l::xs) =
     (let (rest,ok) = enc_lines_again_simp labs ffis (pos + l) enc xs in (Label k1 k2 l::rest,ok))) ∧
  ∀xs x2 x1 pos labs l ffis enc.
    enc_lines_again_simp labs ffis pos enc (Asm x1 x2 l::xs) =
    (let (rest,ok) = enc_lines_again_simp labs ffis (pos + l) enc xs in (Asm x1 x2 l::rest,ok)) -/
def enc_lines_again_simp : spt (spt Nat) → List ffiname → Nat → (asm.asm → List (word (Fin 8))) → List line → List line × Prop
  | labs, ffis, pos, enc, [] => ([], True)
  | labs, ffis, pos, enc, LabAsm a w bytes l :: xs =>
    let w1 := get_jump_offset a ffis labs pos;
    if w = w1 then
      let (rest, ok) := enc_lines_again_simp labs ffis (pos + l) enc xs;
      (LabAsm a w bytes l :: rest, ok)
    else
      let bs := enc (lab_inst w1 a);
      let l1 := MAX (LENGTH bs) l;
      let (rest, ok) := enc_lines_again_simp labs ffis (pos + l1) enc xs;
      (LabAsm a w1 bs l1 :: rest, l1 = l ∧ ok)
  | labs, ffis, pos, enc, Label k1 k2 l :: xs =>
    let (rest, ok) := enc_lines_again_simp labs ffis (pos + l) enc xs;
    (Label k1 k2 l :: rest, ok)
  | labs, ffis, pos, enc, Asm x1 x2 l :: xs =>
    let (rest, ok) := enc_lines_again_simp labs ffis (pos + l) enc xs;
    (Asm x1 x2 l :: rest, ok)

/- HOL4: (line_encd0 enc (Asm b bytes len) ⇔ enc (compile_shmem b) = bytes ∧ len = LENGTH bytes) ∧
  (line_encd0 enc (LabAsm l w bytes len) ⇔
   enc (lab_inst w l) = bytes ∧ LENGTH bytes ≤ len ∧ ∃w'. len = LENGTH (enc (lab_inst w' l))) ∧
  (line_encd0 enc (Label v2 v3 v4) ⇔ T) -/
def line_encd0 : (asm.asm → List (word (Fin 8))) → line → Prop
  | enc, Asm b bytes len => enc (compile_shmem b) = bytes ∧ len = LENGTH bytes
  | enc, LabAsm l w bytes len =>
    enc (lab_inst w l) = bytes ∧ LENGTH bytes ≤ len ∧ ∃ w', len = LENGTH (enc (lab_inst w' l))
  | enc, Label v2 v3 v4 => True

/- HOL4: ∀enc v0 ls v1. sec_encd0 enc (Section v0 ls v1) ⇔ EVERY (line_encd0 enc) ls -/
def sec_encd0 : (asm.asm → List (word (Fin 8))) → sec → Prop
  | enc, Section v0 ls v1 => EVERY (line_encd0 enc) ls

/- HOL4: (line_length_leq (LabAsm v0 v1 bytes l) ⇔ LENGTH bytes ≤ l) ∧ (line_length_leq (Asm v2 bytes l) ⇔ LENGTH bytes ≤ l) ∧
  (line_length_leq (Label v v4 v5) ⇔ T) -/
def line_length_leq : line → Prop
  | LabAsm v0 v1 bytes l => LENGTH bytes ≤ l
  | Asm v2 bytes l => LENGTH bytes ≤ l
  | Label v v4 v5 => True

/- HOL4: ∀v0 ls v1. sec_length_leq (Section v0 ls v1) ⇔ EVERY line_length_leq ls -/
def sec_length_leq : sec → Prop
  | Section v0 ls v1 => EVERY line_length_leq ls

/- HOL4: (label_one (Label v0 v1 n) ⇔ n ≤ 1) ∧ (label_one (Asm v5 v6 v7) ⇔ T) ∧ (label_one (LabAsm v8 v9 v10 v11) ⇔ T) -/
def label_one : line → Prop
  | Label v0 v1 n => n ≤ 1
  | Asm v5 v6 v7 => True
  | LabAsm v8 v9 v10 v11 => True

/- HOL4: ∀v0 ls v1. sec_label_one (Section v0 ls v1) ⇔ EVERY label_one ls -/
def sec_label_one : sec → Prop
  | Section v0 ls v1 => EVERY label_one ls

/- HOL4: (line_encd enc labs ffis pos' (Asm b' bytes len) ⇔ enc (compile_shmem b') = bytes ∧ len = LENGTH bytes) ∧
  (line_encd enc labs ffis pos' (LabAsm Halt v0 bytes len) ⇔
   enc (Jump (-&(pos' + ffi_offset))) = bytes ∧ LENGTH bytes ≤ len) ∧
  (line_encd enc labs ffis pos' (LabAsm Install v1 bytes len) ⇔
   enc (Jump (-&(pos' + 2 * ffi_offset))) = bytes ∧ LENGTH bytes ≤ len) ∧
  (line_encd enc labs ffis pos' (LabAsm (CallFFI s) v2 bytes len) ⇔
   enc (Jump (-&(pos' + (get_ffi_index ffis (ExtCall s) + 3) * ffi_offset))) = bytes ∧ LENGTH bytes ≤ len) ∧
  (line_encd enc labs ffis pos' (LabAsm (Jump l) v3 bytes len) ⇔
   enc (Jump (&find_pos l labs − &pos')) = bytes ∧ LENGTH bytes ≤ len) ∧
  (line_encd enc labs ffis pos' (LabAsm (JumpCmp a b c l) v4 bytes len) ⇔
   enc (JumpCmp a b c (&find_pos l labs − &pos')) = bytes ∧ LENGTH bytes ≤ len) ∧
  (line_encd enc labs ffis pos' (LabAsm (LocValue k l) v5 bytes len) ⇔
   enc (Loc k (&find_pos l labs − &pos')) = bytes ∧ LENGTH bytes ≤ len) ∧
  (line_encd enc labs ffis pos' (LabAsm (Call l) v6 bytes len) ⇔
   enc (Call (&find_pos l labs − &pos')) = bytes ∧ LENGTH bytes ≤ len) ∧
  (line_encd enc labs ffis pos' (Label v15 v16 v17) ⇔ T) -/
def line_encd : (asm.asm → List (word (Fin 8))) → spt (spt Nat) → List ffiname → Nat → line → Prop
  | enc, labs, ffis, pos', Asm b' bytes len => enc (compile_shmem b') = bytes ∧ len = LENGTH bytes
  | enc, labs, ffis, pos', LabAsm Halt v0 bytes len =>
    enc (asm.Jump (-int_of_num (pos' + ffi_offset))) = bytes ∧ LENGTH bytes ≤ len
  | enc, labs, ffis, pos', LabAsm Install v1 bytes len =>
    enc (asm.Jump (-int_of_num (pos' + 2 * ffi_offset))) = bytes ∧ LENGTH bytes ≤ len
  | enc, labs, ffis, pos', LabAsm (CallFFI s) v2 bytes len =>
    enc (asm.Jump (-int_of_num (pos' + (get_ffi_index ffis (ExtCall s) + 3) * ffi_offset))) = bytes ∧ LENGTH bytes ≤ len
  | enc, labs, ffis, pos', LabAsm (labLang.Jump l) v3 bytes len =>
    enc (asm.Jump (int_of_num (find_pos l labs) - int_of_num pos')) = bytes ∧ LENGTH bytes ≤ len
  | enc, labs, ffis, pos', LabAsm (labLang.JumpCmp a b c l) v4 bytes len =>
    enc (asm.JumpCmp a b c (int_of_num (find_pos l labs) - int_of_num pos')) = bytes ∧ LENGTH bytes ≤ len
  | enc, labs, ffis, pos', LabAsm (LocValue k l) v5 bytes len =>
    enc (asm.Loc k (int_of_num (find_pos l labs) - int_of_num pos')) = bytes ∧ LENGTH bytes ≤ len
  | enc, labs, ffis, pos', LabAsm (labLang.Call l) v6 bytes len =>
    enc (asm.Call (int_of_num (find_pos l labs) - int_of_num pos')) = bytes ∧ LENGTH bytes ≤ len
  | enc, labs, ffis, pos', Label v15 v16 v17 => True

/- HOL4: (∀enc labs ffis pos. lines_encd enc labs ffis pos [] ⇔ T) ∧
  ∀enc labs ffis pos l ls.
    lines_encd enc labs ffis pos (l::ls) ⇔
    line_encd enc labs ffis pos l ∧ lines_encd enc labs ffis (pos + line_len l) ls -/
def lines_encd : (asm.asm → List (word (Fin 8))) → spt (spt Nat) → List ffiname → Nat → List line → Prop
  | enc, labs, ffis, pos, [] => True
  | enc, labs, ffis, pos, l :: ls =>
    line_encd enc labs ffis pos l ∧ lines_encd enc labs ffis (pos + line_len l) ls

/- HOL4: (∀pos labs ffis enc. all_encd enc labs ffis pos [] ⇔ T) ∧
  ∀ss pos md ls labs k ffis enc.
    all_encd enc labs ffis pos (Section k ls md::ss) ⇔
    lines_encd enc labs ffis pos ls ∧ all_encd enc labs ffis (pos + SUM (MAP line_len ls)) ss -/
def all_encd : (asm.asm → List (word (Fin 8))) → spt (spt Nat) → List ffiname → Nat → List sec → Prop
  | enc, labs, ffis, pos, [] => True
  | enc, labs, ffis, pos, Section k ls md :: ss =>
    lines_encd enc labs ffis pos ls ∧ all_encd enc labs ffis (pos + SUM (MAP line_len ls)) ss

/- HOL4: ∀l. line_length_ok l ⇔ LENGTH (line_bytes l) = line_len l -/
def line_length_ok (l : line) : Prop := LENGTH (line_bytes l) = line_len l

/- HOL4: ∀v0 ls v1. sec_length_ok (Section v0 ls v1) ⇔ EVERY line_length_ok ls -/
def sec_length_ok : sec → Prop
  | Section v0 ls v1 => EVERY line_length_ok ls

/- HOL4: (label_zero (Label v0 v1 n) ⇔ n = 0) ∧ (label_zero (Asm v5 v6 v7) ⇔ T) ∧ (label_zero (LabAsm v8 v9 v10 v11) ⇔ T) -/
def label_zero : line → Prop
  | Label v0 v1 n => n = 0
  | Asm v5 v6 v7 => True
  | LabAsm v8 v9 v10 v11 => True

/- HOL4: ∀v0 ls v1. sec_label_zero (Section v0 ls v1) ⇔ EVERY label_zero ls -/
def sec_label_zero : sec → Prop
  | Section v0 ls v1 => EVERY label_zero ls

/- HOL4: ∀m l. line_aligned m l ⇔ line_len l MOD m = 0 ∧ line_length l MOD m = 0 -/
def line_aligned (m : Nat) (l : line) : Prop := line_len l % m = 0 ∧ line_length l % m = 0

/- HOL4: ∀noplen v0 ls v1. sec_aligned noplen (Section v0 ls v1) ⇔ EVERY (line_aligned noplen) ls -/
def sec_aligned : Nat → sec → Prop
  | noplen, Section v0 ls v1 => EVERY (line_aligned noplen) ls

/- HOL4: ∀ls. label_prefix_zero ls ⇔ ∀n. n < LENGTH ls ∧ (∀m. m ≤ n ⇒ is_Label ls❲m❳) ⇒ ∀m. m ≤ n ⇒ line_len ls❲m❳ = 0 -/
def label_prefix_zero (ls : List line) : Prop :=
  ∀ (n : Nat), (n < LENGTH ls ∧ ∀ (m : Nat), m ≤ n → is_Label (EL m ls)) → ∀ (m : Nat), m ≤ n → line_len (EL m ls) = 0

/- HOL4: ∀k ls v0. sec_label_prefix_zero (Section k ls v0) ⇔ label_prefix_zero ls -/
def sec_label_prefix_zero : sec → Prop
  | Section k ls v0 => label_prefix_zero ls

/- HOL4: (line_enc_with_nop enc labs ffis pos' (Asm b' bytes len) ⇔
   enc_with_nop enc (compile_shmem b') bytes ∧ LENGTH bytes = len) ∧
  (line_enc_with_nop enc labs ffis pos' (LabAsm Halt v0 bytes len) ⇔
   enc_with_nop enc (Jump (-&(pos' + ffi_offset))) bytes ∧ LENGTH bytes = len) ∧
  (line_enc_with_nop enc labs ffis pos' (LabAsm Install v1 bytes len) ⇔
   enc_with_nop enc (Jump (-&(pos' + 2 * ffi_offset))) bytes ∧ LENGTH bytes = len) ∧
  (line_enc_with_nop enc labs ffis pos' (LabAsm (CallFFI s) v2 bytes len) ⇔
   enc_with_nop enc (Jump (-&(pos' + (get_ffi_index ffis (ExtCall s) + 3) * ffi_offset))) bytes ∧ LENGTH bytes = len) ∧
  (line_enc_with_nop enc labs ffis pos' (LabAsm (Jump l) v3 bytes len) ⇔
   enc_with_nop enc (Jump (&find_pos l labs − &pos')) bytes ∧ LENGTH bytes = len) ∧
  (line_enc_with_nop enc labs ffis pos' (LabAsm (JumpCmp a b c l) v4 bytes len) ⇔
   enc_with_nop enc (JumpCmp a b c (&find_pos l labs − &pos')) bytes ∧ LENGTH bytes = len) ∧
  (line_enc_with_nop enc labs ffis pos' (LabAsm (LocValue k l) v5 bytes len) ⇔
   enc_with_nop enc (Loc k (&find_pos l labs − &pos')) bytes ∧ LENGTH bytes = len) ∧
  (line_enc_with_nop enc labs ffis pos' (LabAsm (Call v32) v7 bytes len) ⇔ LENGTH bytes = len) ∧
  (line_enc_with_nop enc labs ffis pos' (Label v8 v9 len) ⇔ len = 0) -/
def line_enc_with_nop : (asm.asm → List (word (Fin 8))) → spt (spt Nat) → List ffiname → Nat → line → Prop
  | enc, labs, ffis, pos', Asm b' bytes len =>
    enc_with_nop enc (compile_shmem b') bytes ∧ LENGTH bytes = len
  | enc, labs, ffis, pos', LabAsm Halt v0 bytes len =>
    enc_with_nop enc (asm.Jump (-int_of_num (pos' + ffi_offset))) bytes ∧ LENGTH bytes = len
  | enc, labs, ffis, pos', LabAsm Install v1 bytes len =>
    enc_with_nop enc (asm.Jump (-int_of_num (pos' + 2 * ffi_offset))) bytes ∧ LENGTH bytes = len
  | enc, labs, ffis, pos', LabAsm (CallFFI s) v2 bytes len =>
    enc_with_nop enc (asm.Jump (-int_of_num (pos' + (get_ffi_index ffis (ExtCall s) + 3) * ffi_offset))) bytes ∧
      LENGTH bytes = len
  | enc, labs, ffis, pos', LabAsm (labLang.Jump l) v3 bytes len =>
    enc_with_nop enc (asm.Jump (int_of_num (find_pos l labs) - int_of_num pos')) bytes ∧ LENGTH bytes = len
  | enc, labs, ffis, pos', LabAsm (labLang.JumpCmp a b c l) v4 bytes len =>
    enc_with_nop enc (asm.JumpCmp a b c (int_of_num (find_pos l labs) - int_of_num pos')) bytes ∧ LENGTH bytes = len
  | enc, labs, ffis, pos', LabAsm (LocValue k l) v5 bytes len =>
    enc_with_nop enc (asm.Loc k (int_of_num (find_pos l labs) - int_of_num pos')) bytes ∧ LENGTH bytes = len
  | enc, labs, ffis, pos', LabAsm (labLang.Call v32) v7 bytes len => LENGTH bytes = len
  | enc, labs, ffis, pos', Label v8 v9 len => len = 0

/- HOL4: (∀enc labs ffis pos. lines_enc_with_nop enc labs ffis pos [] ⇔ T) ∧
  ∀enc labs ffis pos l ls.
    lines_enc_with_nop enc labs ffis pos (l::ls) ⇔
    line_enc_with_nop enc labs ffis pos l ∧ lines_enc_with_nop enc labs ffis (pos + line_length l) ls -/
def lines_enc_with_nop : (asm.asm → List (word (Fin 8))) → spt (spt Nat) → List ffiname → Nat → List line → Prop
  | enc, labs, ffis, pos, [] => True
  | enc, labs, ffis, pos, l :: ls =>
    line_enc_with_nop enc labs ffis pos l ∧ lines_enc_with_nop enc labs ffis (pos + line_length l) ls

/- HOL4: (∀pos labs ffis enc. all_enc_with_nop enc labs ffis pos [] ⇔ T) ∧
  (∀xs pos md labs k ffis enc.
     all_enc_with_nop enc labs ffis pos (Section k [] md::xs) ⇔ all_enc_with_nop enc labs ffis pos xs) ∧
  ∀ys y xs pos md labs k ffis enc.
    all_enc_with_nop enc labs ffis pos (Section k (y::ys) md::xs) ⇔
    line_enc_with_nop enc labs ffis pos y ∧ all_enc_with_nop enc labs ffis (pos + line_length y) (Section k ys md::xs) -/
def all_enc_with_nop : (asm.asm → List (word (Fin 8))) → spt (spt Nat) → List ffiname → Nat → List sec → Prop
  | enc, labs, ffis, pos, [] => True
  | enc, labs, ffis, pos, Section k [] md :: xs => all_enc_with_nop enc labs ffis pos xs
  | enc, labs, ffis, pos, Section k (y :: ys) md :: xs =>
    line_enc_with_nop enc labs ffis pos y ∧ all_enc_with_nop enc labs ffis (pos + line_length y) (Section k ys md :: xs)

/- HOL4: (line_lab_len_pos_ok pos' (Label v0 v1 l) ⇔ if EVEN pos' then l = 0 else l = 1) ∧
  (line_lab_len_pos_ok v2 (Asm v8 v9 v10) ⇔ T) ∧ (line_lab_len_pos_ok v2 (LabAsm v11 v12 v13 v14) ⇔ T) -/
def line_lab_len_pos_ok : Nat → line → Prop
  | pos', Label v0 v1 l => if EVEN pos' then l = 0 else l = 1
  | v2, Asm v8 v9 v10 => True
  | v2, LabAsm v11 v12 v13 v14 => True

/- HOL4: (∀pos. lab_len_pos_ok pos [] ⇔ T) ∧
  ∀pos l ls. lab_len_pos_ok pos (l::ls) ⇔ line_lab_len_pos_ok pos l ∧ lab_len_pos_ok (pos + line_len l) ls -/
def lab_len_pos_ok : Nat → List line → Prop
  | pos, [] => True
  | pos, l :: ls => line_lab_len_pos_ok pos l ∧ lab_len_pos_ok (pos + line_len l) ls

/- HOL4: (∀v0. all_lab_len_pos_ok v0 [] ⇔ T) ∧
  ∀ss pos md ls k.
    all_lab_len_pos_ok pos (Section k ls md::ss) ⇔ lab_len_pos_ok pos ls ∧ all_lab_len_pos_ok (pos + sec_length ls 0) ss -/
def all_lab_len_pos_ok : Nat → List sec → Prop
  | v0, [] => True
  | pos, Section k ls md :: ss => lab_len_pos_ok pos ls ∧ all_lab_len_pos_ok (pos + sec_length ls 0) ss

/- HOL4: (line_offset_ok labs ffis pos' (LabAsm a w bytes v0) ⇔ w = get_jump_offset a ffis labs pos') ∧
  (line_offset_ok v1 v2 v3 (Label v10 v11 v12) ⇔ T) ∧ (line_offset_ok v1 v2 v3 (Asm v13 v14 v15) ⇔ T) -/
def line_offset_ok : spt (spt Nat) → List ffiname → Nat → line → Prop
  | labs, ffis, pos', LabAsm a w bytes v0 => w = get_jump_offset a ffis labs pos'
  | v1, v2, v3, Label v10 v11 v12 => True
  | v1, v2, v3, Asm v13 v14 v15 => True

/- HOL4: (∀labs ffis pos. lines_offset_ok labs ffis pos [] ⇔ T) ∧
  ∀labs ffis pos l ls.
    lines_offset_ok labs ffis pos (l::ls) ⇔
    line_offset_ok labs ffis pos l ∧ lines_offset_ok labs ffis (pos + line_len l) ls -/
def lines_offset_ok : spt (spt Nat) → List ffiname → Nat → List line → Prop
  | labs, ffis, pos, [] => True
  | labs, ffis, pos, l :: ls =>
    line_offset_ok labs ffis pos l ∧ lines_offset_ok labs ffis (pos + line_len l) ls

/- HOL4: (∀pos labs ffis. offset_ok labs ffis pos [] ⇔ T) ∧
  ∀ss pos md ls labs k ffis.
    offset_ok labs ffis pos (Section k ls md::ss) ⇔
    lines_offset_ok labs ffis pos ls ∧ offset_ok labs ffis (pos + SUM (MAP line_len ls)) ss -/
def offset_ok : spt (spt Nat) → List ffiname → Nat → List sec → Prop
  | labs, ffis, pos, [] => True
  | labs, ffis, pos, Section k ls md :: ss =>
    lines_offset_ok labs ffis pos ls ∧ offset_ok labs ffis (pos + SUM (MAP line_len ls)) ss

/- HOL4: (line_labs_exist labs (LabAsm a v0 v1 v2) ⇔ ∀n1 n2. (n1,n2) ∈ labs_of a ⇒ lab_lookup n1 n2 labs ≠ NONE) ∧
  (line_labs_exist v3 (Label v6 v7 v8) ⇔ T) ∧ (line_labs_exist v3 (Asm v9 v10 v11) ⇔ T) -/
def line_labs_exist {α : Type} : spt (spt α) → line → Prop
  | labs, LabAsm a v0 v1 v2 => ∀ (n1 n2 : Nat), IN (n1, n2) (labs_of a) → ¬lab_lookup n1 n2 labs = none
  | v3, Label v6 v7 v8 => True
  | v3, Asm v9 v10 v11 => True

/- HOL4: ∀labs v0 ls v1. sec_labs_exist labs (Section v0 ls v1) ⇔ EVERY (line_labs_exist labs) ls -/
def sec_labs_exist {α : Type} : spt (spt α) → sec → Prop
  | labs, Section v0 ls v1 => EVERY (line_labs_exist labs) ls

/- HOL4: (∀pos. even_labels pos [] ⇔ T) ∧ (∀v0 pos md ls. even_labels pos (Section v0 [] md::ls) ⇔ even_labels pos ls) ∧
  ∀ys y pos md ls k.
    even_labels pos (Section k (y::ys) md::ls) ⇔
    (is_Label y ⇒ EVEN pos) ∧ even_labels (pos + line_len y) (Section k ys md::ls) -/
def even_labels : Nat → List sec → Prop
  | pos, [] => True
  | pos, Section v0 [] md :: ls => even_labels pos ls
  | pos, Section k (y :: ys) md :: ls =>
    (is_Label y → EVEN pos) ∧ even_labels (pos + line_len y) (Section k ys md :: ls)

/- HOL4: (∀pos. lines_even_labels pos [] ⇔ T) ∧
  ∀pos y ys. lines_even_labels pos (y::ys) ⇔ (is_Label y ⇒ EVEN pos) ∧ lines_even_labels (pos + line_len y) ys -/
def lines_even_labels : Nat → List line → Prop
  | pos, [] => True
  | pos, y :: ys => (is_Label y → EVEN pos) ∧ lines_even_labels (pos + line_len y) ys

/- HOL4: (∀pos. even_labels_strong pos [] ⇔ T) ∧
  (∀v0 pos md ls. even_labels_strong pos (Section v0 [] md::ls) ⇔ EVEN pos ∧ even_labels_strong pos ls) ∧
  ∀ys y pos md ls k.
    even_labels_strong pos (Section k (y::ys) md::ls) ⇔
    (is_Label y ⇒ EVEN pos) ∧ even_labels_strong (pos + line_len y) (Section k ys md::ls) -/
def even_labels_strong : Nat → List sec → Prop
  | pos, [] => True
  | pos, Section v0 [] md :: ls => EVEN pos ∧ even_labels_strong pos ls
  | pos, Section k (y :: ys) md :: ls =>
    (is_Label y → EVEN pos) ∧ even_labels_strong (pos + line_len y) (Section k ys md :: ls)

/- HOL4: ∀mc_conf p s ms.
    init_ok (mc_conf,p) s ms ⇔ ∃code2 labs t1. state_rel (mc_conf,code2,labs,p) s t1 ms ∧ oracle_tie mc_conf ms s -/
def init_ok {α β γ δ : Type} : machine_config α β γ × word α → state α config δ → β → Prop
  | (mc_conf, p), s, ms =>
    ∃ code2 labs t1, state_rel (mc_conf, code2, labs, p) s t1 ms ∧ oracle_tie mc_conf ms s

/- HOL4: (∀a be. set_bytes a be [] = 0w) ∧ ∀a be b bs. set_bytes a be (b::bs) = set_byte a b (set_bytes (a + 1w) be bs) be -/
def set_bytes {α : Type} : word α → Prop → List (word (Fin 8)) → word α
  | a, be, [] => n2w 0
  | a, be, b :: bs => set_byte a b (set_bytes (word_add a (n2w 1)) be bs) be

/- HOL4: ∀be m a.
    make_word be m a =
    if dimindex (:α) = 32 then Word (set_bytes a be [m a; m (a + 1w); m (a + 2w); m (a + 3w)])
    else Word (set_bytes a be [m a; m (a + 1w); m (a + 2w); m (a + 3w); m (a + 4w); m (a + 5w); m (a + 6w); m (a + 7w)]) -/
def make_word {α : Type} (be : Prop) (m : word α → word (Fin 8)) (a : word α) : word_loc α :=
  if dimindex α = 32 then
    Word (set_bytes a be [m a, m (word_add a (n2w 1)), m (word_add a (n2w 2)), m (word_add a (n2w 3))])
  else
    Word
      (set_bytes a be
        [m a, m (word_add a (n2w 1)), m (word_add a (n2w 2)), m (word_add a (n2w 3)), m (word_add a (n2w 4)),
          m (word_add a (n2w 5)), m (word_add a (n2w 6)), m (word_add a (n2w 7))])

/- HOL4: ∀mc_conf ffi t m dm sdm ms code comp cbpos cbspace coracle.
    make_init mc_conf ffi t m dm sdm ms code comp cbpos cbspace coracle =
    <|regs := (λk. Word (t.regs k)); fp_regs := t.fp_regs; mem := m; mem_domain := dm; shared_mem_domain := sdm;
      pc := 0; be := mc_conf.target.config.big_endian; ffi := ffi; io_regs := target_io_regs mc_conf ffi ms;
      io_fp_regs := target_io_fp_regs mc_conf ffi ms; cc_regs := target_cc_regs mc_conf ffi ms;
      cc_fp_regs := target_cc_fp_regs mc_conf ffi ms; code := code; clock := 0; failed := F; ptr_reg := mc_conf.ptr_reg;
      len_reg := mc_conf.len_reg; ptr2_reg := mc_conf.ptr2_reg; len2_reg := mc_conf.len2_reg;
      link_reg := case mc_conf.target.config.link_reg of NONE => 0 | SOME n => n; compile := comp;
      code_buffer := <|position := cbpos; buffer := []; space_left := cbspace|>; compile_oracle := coracle|> -/
def make_init {α β γ ffiT state : Type} [Nonempty β] [Nonempty ffiT] (mc_conf : machine_config α state γ) (ffi : ffi_state ffiT) (t : asm_state α) (m : word α → word_loc α) (dm : word α → Prop) (sdm : word α → Prop) (ms : state) (code : List sec) (comp : β → List sec → Option (List (word (Fin 8)) × β)) (cbpos : word α) (cbspace : Nat) (coracle : Nat → β × List sec) : labSem.state α β ffiT :=
  {
    regs := fun k => Word (asm_state.regs t k), fp_regs := asm_state.fp_regs t, mem := m, mem_domain := dm,
    shared_mem_domain := sdm, pc := 0, be := asm_config.big_endian (target.config (machine_config.target mc_conf)),
    ffi := ffi, io_regs := target_io_regs mc_conf ffi ms, cc_regs := target_cc_regs mc_conf ffi ms,
    io_fp_regs := target_io_fp_regs mc_conf ffi ms, cc_fp_regs := target_cc_fp_regs mc_conf ffi ms, code := code,
    compile := comp, compile_oracle := coracle,
    code_buffer := { position := cbpos, buffer := [], space_left := cbspace : buffer α (Fin 8) }, clock := 0,
    failed := False, ptr_reg := machine_config.ptr_reg mc_conf, len_reg := machine_config.len_reg mc_conf,
    ptr2_reg := machine_config.ptr2_reg mc_conf, len2_reg := machine_config.len2_reg mc_conf,
    link_reg :=
      match asm_config.link_reg (target.config (machine_config.target mc_conf)) with
      | none => 0
      | some n => n :
    labSem.state α β ffiT }

/- HOL4: ∀coracle init_labs init_pos c ffis.
    compiler_oracle_ok coracle init_labs init_pos c ffis ⇔
    (∀k. (let (cfg,code) = coracle k in good_code c cfg.labels code ∧ no_share_mem_inst code)) ∧
    (let (cfg,code) = coracle 0 in cfg.labels = init_labs ∧ cfg.pos = init_pos ∧ cfg.ffi_names = SOME ffis) -/
def compiler_oracle_ok (coracle : Nat → config × List sec) (init_labs : spt (spt Nat)) (init_pos : Nat) (c : asm_config) (ffis : List ffiname) : Prop :=
  (∀ (k : Nat),
      let (cfg, code) := coracle k;
      good_code c (config.labels cfg) code ∧ no_share_mem_inst code) ∧
    let (cfg, _) := coracle 0;
    config.labels cfg = init_labs ∧ config.pos cfg = init_pos ∧ config.ffi_names cfg = some ffis

/- HOL4: ∀mc_conf.
    mc_conf_ok mc_conf ⇔
    good_dimindex (:α) ∧ encoder_correct mc_conf.target ∧ reg_ok mc_conf.ptr_reg mc_conf.target.config ∧
    reg_ok mc_conf.len_reg mc_conf.target.config ∧ reg_ok mc_conf.ptr2_reg mc_conf.target.config ∧
    reg_ok mc_conf.len2_reg mc_conf.target.config ∧
    reg_ok (case mc_conf.target.config.link_reg of NONE => 0 | SOME n => n) mc_conf.target.config ∧
    enc_ok mc_conf.target.config -/
def mc_conf_ok {α β γ : Type} (mc_conf : machine_config α β γ) : Prop :=
  good_dimindex α ∧
    encoder_correct (machine_config.target mc_conf) ∧
      reg_ok (machine_config.ptr_reg mc_conf) (target.config (machine_config.target mc_conf)) ∧
        reg_ok (machine_config.len_reg mc_conf) (target.config (machine_config.target mc_conf)) ∧
          reg_ok (machine_config.ptr2_reg mc_conf) (target.config (machine_config.target mc_conf)) ∧
            reg_ok (machine_config.len2_reg mc_conf) (target.config (machine_config.target mc_conf)) ∧
              reg_ok
                  (match asm_config.link_reg (target.config (machine_config.target mc_conf)) with
                  | none => 0
                  | some n => n)
                  (target.config (machine_config.target mc_conf)) ∧
                enc_ok (target.config (machine_config.target mc_conf))

/- HOL4: ∀secs p x.
    line_to_info secs p x =
    case SND x of
      NONE => []
    | SOME (Label v12 v13 v14) => []
    | SOME (Asm (Asmi v26) bytes l) => []
    | SOME (Asm (ShareMem m r ad) bytes l) =>
      (let
         (name,nb) = get_memop_info m
       in
         [(SharedMem name,
           <|entry_pc := pos_val (FST x) p secs; nbytes := nb; addr_reg := case ad of Addr r off => r;
             addr_off := case ad of Addr r off => off; reg := r; exit_pc := pos_val (FST x) p secs + LENGTH bytes|>)])
    | SOME (LabAsm v18 v19 v20 v21) => [] -/
def line_to_info (secs : List sec) (p : Nat) (x : Nat × Option line) : List (ffiname × shmem_info_num) :=
  match Prod.snd x with
  | none => []
  | some v1 =>
    match v1 with
    | .Asm v15 bytes _ =>
      (match v15 with
      | .Asmi _ => []
      | .ShareMem m r ad =>
        let (name, nb) := get_memop_info m;
        [(SharedMem name,
            {
              entry_pc := pos_val (Prod.fst x) p secs, nbytes := nb,
              addr_reg :=
                match ad with
                | .Addr r _ => r,
              addr_off :=
                match ad with
                | .Addr _ off => off,
              reg := r, exit_pc := pos_val (Prod.fst x) p secs + LENGTH bytes : shmem_info_num })])
    | _ => []

end lab_to_targetProof

namespace lab_to_targetProof
open HOL
open asm (Addr Inst JumpReg Mem Skip addr arith asm_config asm_ok cmp fp memop)
open asmProps (enc_ok encoder_correct interference_ok target target_state_rel)
open asmSem (asm_state read_reg upd_pc)
open backendProps (restrict_nonzero restrict_zero)
open backend_common (metadata)
open ffi (ExtCall FFI_return Fail SharedMem behaviour call_FFI ffi_result ffi_state ffiname shmem_op)
open labLang (Asm Asmi CallFFI Halt Install Lab LabAsm Label LocValue Section Section_lines Section_num ShareMem asm_or_shmem asm_with_lab lab line sec)
open labProps (extract_labels get_code_labels get_labels labs_of line_get_code_labels line_get_labels line_length line_ok_pre no_install no_share_mem_inst sec_ends_with_label sec_get_labels sec_label_ok sec_labels_ok sec_ok_pre)
open labSem (asm_fetch asm_fetch_aux asm_inst dec_clock inc_pc is_Label loc_to_pc semantics state)
open lab_filter (filter_skip not_skip)
open lab_filterProof (adjust_pc)
open lab_to_target (add_nop compile compile_lab compute_labels_alt config enc_line enc_lines_again enc_sec_list enc_secs_again ffi_offset find_ffi_names find_pos get_ffi_index get_memop_info get_shmem_info line_bytes line_get_zero_labs_acc line_ok_light lines_upd_lab_len list_add_if_fresh pad_bytes pad_code pad_section prog_to_bytes remove_labels remove_labels_loop sec_get_zero_labs_acc sec_length sec_ok_light section_labels shmem_info_num upd_lab_len zero_labs_acc_exist zero_labs_acc_of)
open misc (asm_write_bytearray bytes_in_mem bytes_in_memory find_index good_dimindex list_subset read_bytearray shift_seq)
open mlstring (mlstring)
open semanticsProps (implements')
open sptree (domain insert)
open targetProps (ffi_entry_pcs_disjoint find_next_interference interference_app next_interference shift_interfer target_cc_fp_regs target_cc_regs target_io_fp_regs target_io_regs)
open targetSem (get_reg_value good_init_state machine_config machine_result machine_sem mmio_pcs_min_index read_ffi_bytearray read_ffi_bytearrays)
open wordSem (Word mem_load_byte_aux word_loc write_bytearray)

/- HOL4: evaluate mc_conf ffi k ms = (r1,ms1,st1) ∧ r1 ≠ TimeOut ∧ evaluate mc_conf ffi k' ms = (r2,ms2,st2) ∧ r2 ≠ TimeOut ⇒ (r1,ms1,st1) = (r2,ms2,st2) -/
theorem evaluate_ignore_clocks {δ γ β α : Type} (mc_conf : machine_config γ α δ) (ffi : ffi_state β) (k : Nat) (ms : α) (r1 : machine_result) (ms1 : α) (st1 : ffi_state β) (k' : Nat) (r2 : machine_result) (ms2 : α) (st2 : ffi_state β) :
    targetSem.evaluate mc_conf ffi k ms = (r1, ms1, st1) ∧
        ¬r1 = machine_result.TimeOut ∧
          targetSem.evaluate mc_conf ffi k' ms = (r2, ms2, st2) ∧ ¬r2 = machine_result.TimeOut →
      (r1, ms1, st1) = (r2, ms2, st2) := by
  rintro ⟨h₁, ne₁, h₂, ne₂⟩
  have e := targetProps.evaluate_add_clock mc_conf ffi k ms k' r1 ms1 st1 ⟨h₁, ne₁⟩
  rw [Nat.add_comm] at e
  exact e.symm.trans (targetProps.evaluate_add_clock mc_conf ffi k' ms k r2 ms2 st2 ⟨h₂, ne₂⟩)

/- HOL4: sec_loc_to_pc n2 (l::lines) =
  if n2 = 0 ∨ ∃n1 k. l = Label n1 n2 k then SOME 0
  else OPTION_MAP (if is_Label l then I else SUC) (sec_loc_to_pc n2 lines) -/
theorem sec_loc_to_pc_cons (n2 : Nat) (l : line) (lines : List line) :
    sec_loc_to_pc n2 (l :: lines) =
      if n2 = 0 ∨ ∃ n1 k, l = Label n1 n2 k then some 0
      else OPTION_MAP (if is_Label l then I else Nat.succ) (sec_loc_to_pc n2 lines) := by
  rw [sec_loc_to_pc]
  by_cases h : n2 = 0
  · simp [h]
  simp only [h, if_false, false_or]
  split
  · rfl
  · by_cases hl : is_Label l
    · cases sec_loc_to_pc n2 lines <;> simp [hl, OPTION_MAP, I]
    · simp [hl]

/- HOL4: ∀n1 n2 ls.
    EVERY sec_labels_ok ls ⇒
    loc_to_pc n1 n2 ls =
    case ls of
      [] => NONE
    | Section k xs v5::ys =>
      if n1 = k then
        case sec_loc_to_pc n2 xs of
          NONE => OPTION_MAP ($+ (LENGTH (FILTER ($¬ ∘ is_Label) xs))) (loc_to_pc n1 n2 ys)
        | SOME v1 => SOME v1
      else OPTION_MAP ($+ (LENGTH (FILTER ($¬ ∘ is_Label) xs))) (loc_to_pc n1 n2 ys) -/
theorem loc_to_pc_thm (n1 : Nat) (n2 : Nat) (ls : List sec) :
    EVERY sec_labels_ok ls →
      loc_to_pc n1 n2 ls =
        match ls with
        | [] => none
        | v :: ys =>
          match v with
          | .Section k xs _ =>
            if n1 = k then
              match sec_loc_to_pc n2 xs with
              | none => OPTION_MAP (HAdd.hAdd (LENGTH (FILTER ((fun x => ¬x) ∘ is_Label) xs))) (loc_to_pc n1 n2 ys)
              | some v1 => some v1
            else OPTION_MAP (HAdd.hAdd (LENGTH (FILTER ((fun x => ¬x) ∘ is_Label) xs))) (loc_to_pc n1 n2 ys) := by
  cases ls with
  | nil => simp [loc_to_pc]
  | cons sec ys =>
    cases sec with
    | Section k xs md =>
      intro h
      have ok : EVERY (sec_label_ok k) xs := h.1
      clear h
      induction xs with
      | nil =>
        by_cases e : n1 = k
        · subst k
          by_cases hz : n2 = 0 <;> cases ht : loc_to_pc n1 n2 ys <;>
            simp [loc_to_pc, ht, sec_loc_to_pc, hz, FILTER, LENGTH, OPTION_MAP]
        · cases ht : loc_to_pc n1 n2 ys <;>
            simp [loc_to_pc, ht, e, Ne.symm e, FILTER, LENGTH, OPTION_MAP]
      | cons x xs ih =>
        specialize ih ok.2
        have hx := ok.1
        clear ok
        rw [loc_to_pc, ih]
        cases x with
        | Label a b len =>
          obtain ⟨rfl, hb⟩ := (show a = k ∧ b ≠ 0 from hx)
          by_cases he : n1 = a
          · subst n1
            by_cases hz : n2 = 0
            · simp [hz, sec_loc_to_pc_cons]
            by_cases h' : b = n2 <;>
              simp [sec_loc_to_pc_cons, hz, h', is_Label, FILTER, OPTION_MAP, I]
            cases sec_loc_to_pc n2 xs <;> rfl
          · simp [he, Ne.symm he, is_Label, FILTER]
        | _ =>
          by_cases he : n1 = k
          · subst k
            by_cases hz : n2 = 0
            · simp [hz, sec_loc_to_pc_cons]
            cases hs : sec_loc_to_pc n2 xs <;> cases ht : loc_to_pc n1 n2 ys <;>
              simp [hz, sec_loc_to_pc_cons, is_Label, FILTER, LENGTH, hs, ht, OPTION_MAP, Nat.succ_add]
          · cases ht : loc_to_pc n1 n2 ys <;>
              simp [he, Ne.symm he, is_Label, FILTER, LENGTH, ht, OPTION_MAP, Nat.succ_add]

/- HOL4: enc_with_nop enc b bytes ⇔ ∃n. bytes = enc b ++ FLAT (REPLICATE n (enc (Inst Skip))) -/
theorem enc_with_nop_thm {α : Type} (enc : asm.asm → List α) (b : asm.asm) (bytes : List α) :
    enc_with_nop enc b bytes = ∃ n, bytes = APPEND (enc b) (FLAT (REPLICATE n (enc (Inst Skip)))) := by
  let step := enc (Inst Skip)
  have len (n : Nat) : (FLAT (REPLICATE n step)).length = n * step.length :=
    Aux.M17PartA.padding_length n step
  unfold enc_with_nop
  dsimp only
  apply propext
  constructor
  · split
    · intro h
      exact ⟨0, by simpa [REPLICATE, FLAT, APPEND] using h⟩
    · intro h
      exact ⟨_, h⟩
  · rintro ⟨n, rfl⟩
    split
    · next hz =>
        have he := len n
        change step.length = 0 at hz
        rw [hz, Nat.mul_zero] at he
        change enc b ++ FLAT (REPLICATE n step) = enc b
        rw [List.eq_nil_of_length_eq_zero he, List.append_nil]
    · next hn =>
        change step.length ≠ 0 at hn
        change enc b ++ FLAT (REPLICATE n step) = enc b ++ FLAT (REPLICATE
          (((enc b ++ FLAT (REPLICATE n step)).length - (enc b).length) / step.length) step)
        rw [List.length_append, Nat.add_sub_cancel_left, len, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hn)]

/- HOL4: shift_interfer 0 = I -/
theorem shift_interfer_0 {γ β α : Type} :
    (shift_interfer 0 : machine_config α β γ → machine_config α β γ) = I := by
  rfl

/- HOL4: upd_pc s1.pc s1 = s1 -/
theorem upd_pc_with_pc {α : Type} (s1 : asm_state α) : upd_pc (asm_state.pc s1) s1 = s1 := by
  rfl

/- HOL4: shift_interfer l' (shift_interfer l c) = shift_interfer (l + l') c -/
theorem shift_interfer_twice {α β γ : Type} (l' : Nat) (l : Nat) (c : machine_config α β γ) :
    shift_interfer l' (shift_interfer l c) = shift_interfer (l + l') c := by
  have h : shift_seq l' (shift_seq l c.next_interfer) = shift_seq (l + l') c.next_interfer := by
    funext i
    simp only [shift_seq, Nat.add_assoc, Nat.add_comm l' l]
  simp only [shift_interfer, h]

/- HOL4: ∀n s1 ms1 c.
    encoder_correct c.target ∧ c.prog_addresses = s1.mem_domain ∧ ffi_entry_pcs_disjoint c s1 (n * LENGTH (c.target.config.encode (Inst Skip))) ∧
    interference_ok c.next_interfer (c.target.proj s1.mem_domain) ∧
    bytes_in_memory s1.pc (FLAT (REPLICATE n (c.target.config.encode (Inst Skip)))) s1.mem s1.mem_domain ∧
    (case c.target.config.link_reg of NONE => T | SOME r => s1.lr = r) ∧ (s1.be ⇔ c.target.config.big_endian) ∧ s1.align = c.target.config.code_alignment ∧
    ¬s1.failed ∧ target_state_rel c.target s1 ms1 ⇒
    ∃l ms2. ∀k.
      evaluate c io (k + l) ms1 = evaluate (shift_interfer l c) io k ms2 ∧
      find_next_interference c io (k + l) ms1 = find_next_interference (shift_interfer l c) io k ms2 ∧
      target_state_rel c.target (upd_pc (s1.pc + n2w (n * LENGTH (c.target.config.encode (Inst Skip)))) s1) ms2 -/
theorem evaluate_nop_steps {γ β state α : Type} (io : ffi_state γ) (n : Nat) (s1 : asm_state α) (ms1 : state) (c : machine_config α state β) :
    encoder_correct (machine_config.target c) ∧
        machine_config.prog_addresses c = asm_state.mem_domain s1 ∧
          ffi_entry_pcs_disjoint c s1
              (n * LENGTH (asm_config.encode (target.config (machine_config.target c)) (Inst Skip))) ∧
            interference_ok (machine_config.next_interfer c)
                (target.proj (machine_config.target c) (asm_state.mem_domain s1)) ∧
              bytes_in_memory (asm_state.pc s1)
                  (FLAT (REPLICATE n (asm_config.encode (target.config (machine_config.target c)) (Inst Skip))))
                  (asm_state.mem s1) (asm_state.mem_domain s1) ∧
                (match asm_config.link_reg (target.config (machine_config.target c)) with
                  | none => True
                  | some r => asm_state.lr s1 = r) ∧
                  asm_state.be s1 = asm_config.big_endian (target.config (machine_config.target c)) ∧
                    asm_state.align s1 = asm_config.code_alignment (target.config (machine_config.target c)) ∧
                      ¬asm_state.failed s1 ∧ target_state_rel (machine_config.target c) s1 ms1 →
      ∃ l ms2,
        ∀ (k : Nat),
          targetSem.evaluate c io (k + l) ms1 = targetSem.evaluate (shift_interfer l c) io k ms2 ∧
            find_next_interference c io (k + l) ms1 = find_next_interference (shift_interfer l c) io k ms2 ∧
              target_state_rel (machine_config.target c)
                (upd_pc
                  (word_add (asm_state.pc s1)
                    (n2w (n * LENGTH (asm_config.encode (target.config (machine_config.target c)) (Inst Skip)))))
                  s1)
                ms2 := by
  induction n generalizing s1 ms1 c with
  | zero =>
    rintro ⟨_,_,_,_,_,_,_,_,_,hr⟩
    refine ⟨0, ms1, fun k => ⟨rfl, rfl, ?_⟩⟩
    simpa only [Nat.zero_mul, word_add, Aux.n2w_zero', upd_pc_with_pc] using hr
  | succ n ih =>
    rintro ⟨hc,hd,hdis,hi,hmem,hlr,hbe,hal,hf,hr⟩
    let bs := c.target.config.encode (Inst Skip)
    let len := LENGTH bs
    let t := upd_pc (s1.pc + n2w len) s1
    have hlen : (n + 1) * len = len + n * len := by rw [Nat.succ_mul, Nat.add_comm]
    change ffi_entry_pcs_disjoint c s1 ((n + 1) * len) at hdis
    rw [hlen] at hdis
    rw [REPLICATE, FLAT, misc.bytes_in_memory_APPEND] at hmem
    have hstep : asmSem.asm_step c.target.config s1 (Inst Skip) t :=
      ⟨hmem.1, by cases e : c.target.config.link_reg <;> simp [e] at hlr ⊢ <;> exact hlr,
        Iff.of_eq hbe, hal, rfl, hf, True.intro⟩
    obtain ⟨l,ms,h⟩ := targetProps.asm_step_IMP_evaluate_step_find_next c s1 ms1 io (Inst Skip)
      ⟨hc,hd,Aux.M17PartA.disjoint_prefix c s1 _ len
        ⟨hdis,Nat.le_add_right _ _⟩,hi,hstep,hr⟩
    have ht : target_state_rel c.target t ms := (h 0).2.2.1
    have htail := Aux.M17PartA.disjoint_suffix c s1 t len (n * len) hdis rfl
    obtain ⟨l',ms',h'⟩ := ih t ms (shift_interfer l c)
      ⟨hc,hd,htail,fun j x => hi (j + l) x,hmem.2,hlr,hbe,hal,hf,ht⟩
    refine ⟨l + l',ms',fun k => ?_⟩
    have h₂ := h' k
    rw [shift_interfer_twice] at h₂
    rw [Nat.add_comm l l', ← Nat.add_assoc, Nat.add_comm l' l]
    refine ⟨(h (k + l')).1.trans h₂.1, (h (k + l')).2.1.trans h₂.2.1, ?_⟩
    change target_state_rel c.target (upd_pc (s1.pc + n2w ((n + 1) * len)) s1) ms'
    rw [hlen, ← Aux.n2w_add']
    exact h₂.2.2

/- HOL4: ∀l1 l2. ffi_entry_pcs_disjoint c s1 l1 ∧ l2 ≤ l1 ⇒ ffi_entry_pcs_disjoint c s1 l2 -/
theorem ffi_entry_pcs_disjoint_LENGTH_shorter {α β γ : Type} (c : machine_config α β γ) (s1 : asm_state α) (l1 : Nat) (l2 : Nat) :
    ffi_entry_pcs_disjoint c s1 l1 ∧ l2 ≤ l1 → ffi_entry_pcs_disjoint c s1 l2 := by
  exact Aux.M17PartA.disjoint_prefix c s1 l1 l2

/- HOL4: ∀c s1 ms1 io i s2 bytes.
    encoder_correct c.target ∧ c.prog_addresses = s1.mem_domain ∧ ffi_entry_pcs_disjoint c s1 (LENGTH bytes) ∧
    interference_ok c.next_interfer (c.target.proj s1.mem_domain) ∧ bytes_in_memory s1.pc bytes s2.mem s1.mem_domain ∧
    asm_step_nop bytes c.target.config s1 i s2 ∧ s2 = asm i (s1.pc + n2w (LENGTH bytes)) s1 ∧
    target_state_rel c.target s1 ms1 ∧ (∀x. i ≠ Call x) ⇒
    ∃l ms2. ∀k.
      evaluate c io (k + l) ms1 = evaluate (shift_interfer l c) io k ms2 ∧
      find_next_interference c io (k + l) ms1 = find_next_interference (shift_interfer l c) io k ms2 ∧
      target_state_rel c.target s2 ms2 ∧ l ≠ 0 -/
theorem asm_step_IMP_evaluate_step_nop {α β γ state : Type} (c : machine_config α state β) (s1 : asm_state α) (ms1 : state) (io : ffi_state γ) (i : asm.asm) (s2 : asm_state α) (bytes : List (word (Fin 8))) :
    (encoder_correct (machine_config.target c) ∧
        machine_config.prog_addresses c = asm_state.mem_domain s1 ∧
          ffi_entry_pcs_disjoint c s1 (LENGTH bytes) ∧
            interference_ok (machine_config.next_interfer c)
                (target.proj (machine_config.target c) (asm_state.mem_domain s1)) ∧
              bytes_in_memory (asm_state.pc s1) bytes (asm_state.mem s2) (asm_state.mem_domain s1) ∧
                asm_step_nop bytes (target.config (machine_config.target c)) s1 i s2 ∧
                  s2 = asmSem.asm i (word_add (asm_state.pc s1) (n2w (LENGTH bytes))) s1 ∧
                    target_state_rel (machine_config.target c) s1 ms1 ∧ ∀ (x : Int), ¬i = asm.Call x) →
      ∃ l ms2,
        ∀ (k : Nat),
          targetSem.evaluate c io (k + l) ms1 = targetSem.evaluate (shift_interfer l c) io k ms2 ∧
            find_next_interference c io (k + l) ms1 = find_next_interference (shift_interfer l c) io k ms2 ∧
              target_state_rel (machine_config.target c) s2 ms2 ∧ ¬l = 0 := by
  rintro ⟨hc,hd,hdis,hi,hmem₂,⟨hmem,hen,hlr,hbe,hal,_,hf,hok⟩,hs,hr,hcall⟩
  let cfg := c.target.config
  let len := LENGTH (cfg.encode i)
  let pad := cfg.encode (Inst Skip)
  let pc := s1.pc + n2w len
  let pc' := s1.pc + n2w (LENGTH bytes)
  let t := asmSem.asm i pc s1
  change s2 = asmSem.asm i pc' s1 at hs
  rw [enc_with_nop_thm] at hen
  obtain ⟨n, he⟩ := hen
  have hlen : LENGTH bytes = len + n * LENGTH pad := by
    rw [he]
    exact (List.length_append).trans
      (congrArg (len + ·) (Aux.M17PartA.padding_length n pad))
  rw [he, APPEND, misc.bytes_in_memory_APPEND] at hmem hmem₂
  rw [hlen] at hdis
  have ht_fail : ¬ t.failed := by
    rw [hs] at hf
    exact fun f => hf ((asmProps.asm_failed_ignore_new_pc i pc pc' s1).mpr f)
  have hstep : asmSem.asm_step cfg s1 i t :=
    ⟨hmem.1, by cases e : cfg.link_reg <;>
        change (match cfg.link_reg with | none => True | some r => s1.lr = r) at hlr <;>
        simp [e] at hlr ⊢ <;> exact hlr,
      Iff.of_eq hbe,hal,rfl,ht_fail,hok⟩
  obtain ⟨l,ms,h⟩ := targetProps.asm_step_IMP_evaluate_step_find_next c s1 ms1 io i
    ⟨hc,hd,ffi_entry_pcs_disjoint_LENGTH_shorter c s1 _ len
      ⟨hdis,Nat.le_add_right _ _⟩,hi,hstep,hr⟩
  have ht : target_state_rel c.target t ms := (h 0).2.2.1
  have hl := (h 0).2.2.2
  rw [hs]
  rcases Aux.M17PartA.padding_effect s1 i pc pc' hcall with eq | ⟨hp,eq⟩
  · rw [eq]
    exact ⟨l,ms,h⟩
  · obtain ⟨hb,hlr',ha,hm⟩ := asmProps.asm_consts i pc s1
    have hpad : bytes_in_memory t.pc (FLAT (REPLICATE n pad)) t.mem t.mem_domain := by
      have hm' : t.mem = s2.mem := by
        rw [hs]
        exact asmProps.asm_mem_ignore_new_pc i pc' pc s1
      rw [hm']
      change bytes_in_memory (asmSem.asm i pc s1).pc _ _ (asmSem.asm i pc s1).mem_domain
      rw [hp,hm]
      exact hmem₂.2
    have htail := Aux.M17PartA.disjoint_suffix c s1 t len (n * LENGTH pad) hdis hp
    have hdom : c.prog_addresses = t.mem_domain := hd.trans hm.symm
    have hlink : (match cfg.link_reg with | none => True | some r => t.lr = r) := by
      change (match cfg.link_reg with | none => True | some r => s1.lr = r) at hlr
      have ht' : t.lr = s1.lr := hlr'
      rw [ht']
      exact hlr
    have hint : interference_ok (shift_seq l c.next_interfer) (c.target.proj t.mem_domain) := by
      have e : t.mem_domain = s1.mem_domain := hm
      rw [e]
      exact fun j x => hi (j+l) x
    obtain ⟨l',ms',h'⟩ := evaluate_nop_steps io n t ms (shift_interfer l c)
      ⟨hc,hdom,htail,hint,hpad,hlink,(propext hb).trans hbe,ha.trans hal,ht_fail,ht⟩
    refine ⟨l + l',ms',fun k => ?_⟩
    have h₂ := h' k
    rw [shift_interfer_twice] at h₂
    rw [Nat.add_comm l l', ← Nat.add_assoc, Nat.add_comm l' l]
    refine ⟨(h (k + l')).1.trans h₂.1, (h (k + l')).2.1.trans h₂.2.1, ?_, by omega⟩
    change target_state_rel c.target (asmSem.asm i pc' s1) ms'
    rw [eq]
    have e : pc' = t.pc + n2w (n * LENGTH pad) := by
      change s1.pc + n2w (LENGTH bytes) = (asmSem.asm i pc s1).pc + _
      rw [hp,hlen,← Aux.n2w_add']
    rw [e]
    exact h₂.2.2

/- HOL4: lab_lookup l1 l2 labs = SOME x ⇒ find_pos (Lab l1 l2) labs = x -/
theorem lab_lookup_IMP (l1 : Nat) (l2 : Nat) (labs : spt (spt Nat)) (x : Nat) :
    lab_lookup l1 l2 labs = some x → find_pos (Lab l1 l2) labs = x := by
  unfold lab_lookup
  cases h : sptree.lookup l1 labs with
  | none => simp
  | some s =>
    intro hs
    simp [find_pos, misc.lookup_any, h, hs]

/- HOL4: labs_domain LN = ∅ -/
theorem labs_domain_LN {α : Type} : labs_domain (LN : spt (spt α)) = EMPTY := by
  funext ⟨i,j⟩
  simp [labs_domain, GSPEC, EMPTY, lab_lookup, Aux.lookup_LN]

/- HOL4: k ∉ domain labs ⇒ labs_domain (insert k s labs) = IMAGE (λn2. (k,n2)) (domain s) ∪ labs_domain labs -/
theorem labs_domain_insert {α : Type} (k : Nat) (labs : spt (spt α)) (s : spt α) :
    ¬IN k (domain labs) →
      labs_domain (sptree.insert k s labs) = UNION (IMAGE (fun n2 => (k, n2)) (domain s)) (labs_domain labs) := by
  intro hk
  have hn : sptree.lookup k labs = none := by
    cases e : sptree.lookup k labs with
    | none => rfl
    | some v => exact False.elim (hk ((Aux.domain_iff labs k).mpr ⟨v, e⟩))
  have mem (t : spt (spt α)) (i j : Nat) :
      labs_domain t (i,j) ↔ lab_lookup i j t ≠ none := by
    constructor
    · rintro ⟨⟨a,b⟩, e⟩
      simp at e
      obtain ⟨⟨rfl,rfl⟩, ne⟩ := e
      exact ne
    · exact fun h => ⟨(i,j), Prod.ext rfl (propext (iff_of_true trivial h))⟩
  funext ⟨i,j⟩
  by_cases hi : i = k
  · subst i
    simp [mem, UNION, IMAGE, lab_lookup, Aux.lookup_insert_same, hn, Aux.domain_iff]
    cases sptree.lookup j s <;> simp
  · simp [mem, UNION, IMAGE, lab_lookup, hi, Aux.lookup_insert]

/- HOL4: line_similar l1 l2 ⇒ line_similar l2 l1 -/
theorem line_similar_sym (l1 : line) (l2 : line) : line_similar l1 l2 → line_similar l2 l1 := by
  cases l1 <;> cases l2 <;> simp [line_similar, eq_comm]

/- HOL4: ∀code1 code2. code_similar code1 code2 ⇒ code_similar code2 code1 -/
theorem code_similar_sym (code1 : List sec) (code2 : List sec) :
    code_similar code1 code2 → code_similar code2 code1 := by
  have flipLines (xs ys : List line) :
      LIST_REL line_similar xs ys → LIST_REL line_similar ys xs := by
    induction xs generalizing ys with
    | nil => cases ys <;> simp [LIST_REL]
    | cons x xs ih =>
      cases ys with
      | nil => simp [LIST_REL]
      | cons y ys => exact fun h => ⟨line_similar_sym x y h.1, ih ys h.2⟩
  induction code1 generalizing code2 with
  | nil => cases code2 <;> simp [code_similar]
  | cons a xs ih =>
    cases code2 with
    | nil => simp [code_similar]
    | cons b ys =>
      cases a; cases b
      exact fun h => ⟨ih ys h.1, flipLines _ _ h.2.1, h.2.2.symm⟩

/- HOL4: ∀l. line_similar l l -/
theorem line_similar_refl (l : line) : line_similar l l := by
  cases l <;> simp [line_similar]

/- HOL4: ∀code. code_similar code code -/
theorem code_similar_refl (code : List sec) : code_similar code code := by
  induction code with
  | nil => exact True.intro
  | cons a xs ih =>
    cases a with
    | Section k ls md =>
      refine ⟨ih, ?_, rfl⟩
      induction ls with
      | nil => exact True.intro
      | cons l ls h => exact ⟨line_similar_refl l, h⟩

/- HOL4: line_similar x y ∧ line_similar y z ⇒ line_similar x z -/
theorem line_similar_trans (x : line) (y : line) (z : line) :
    line_similar x y ∧ line_similar y z → line_similar x z := by
  cases x <;> cases y <;> cases z <;> simp [line_similar] <;> grind

/- HOL4: ∀c1 c2 c3. code_similar c1 c2 ∧ code_similar c2 c3 ⇒ code_similar c1 c3 -/
theorem code_similar_trans (c1 : List sec) (c2 : List sec) (c3 : List sec) :
    code_similar c1 c2 ∧ code_similar c2 c3 → code_similar c1 c3 := by
  have chain (xs ys zs : List line) : LIST_REL line_similar xs ys →
      LIST_REL line_similar ys zs → LIST_REL line_similar xs zs := by
    induction xs generalizing ys zs with
    | nil => cases ys <;> cases zs <;> simp [LIST_REL]
    | cons x xs ih =>
      cases ys with
      | nil => simp [LIST_REL]
      | cons y ys =>
        cases zs with
        | nil => simp [LIST_REL]
        | cons z zs =>
          exact fun h g => ⟨line_similar_trans x y z ⟨h.1, g.1⟩, ih ys zs h.2 g.2⟩
  induction c1 generalizing c2 c3 with
  | nil => cases c2 <;> cases c3 <;> simp [code_similar]
  | cons a xs ih =>
    cases c2 with
    | nil => simp [code_similar]
    | cons b ys =>
      cases c3 with
      | nil => simp [code_similar]
      | cons d zs =>
        cases a; cases b; cases d
        rintro ⟨h,g⟩
        exact ⟨ih ys zs ⟨h.1,g.1⟩, chain _ _ _ h.2.1 g.2.1, h.2.2.trans g.2.2⟩

/- HOL4: (code_similar [] l ⇔ l = []) ∧ (code_similar l [] ⇔ l = []) -/
theorem code_similar_nil (l : List sec) : code_similar [] l = (l = []) ∧ code_similar l [] = (l = []) := by
  cases l <;> simp [code_similar]

/- HOL4: ∀l1 l2 r1 r2. code_similar l1 l2 ∧ code_similar r1 r2 ⇒ code_similar (l1 ++ r1) (l2 ++ r2) -/
theorem code_similar_append (l1 : List sec) (l2 : List sec) (r1 : List sec) (r2 : List sec) :
    code_similar l1 l2 ∧ code_similar r1 r2 → code_similar (APPEND l1 r1) (APPEND l2 r2) := by
  induction l1 generalizing l2 with
  | nil => cases l2 <;> simp [code_similar, APPEND]
  | cons a xs ih =>
    cases l2 with
    | nil => simp [code_similar]
    | cons b ys =>
      cases a; cases b
      rintro ⟨h,g⟩
      exact ⟨ih ys ⟨h.1,g⟩, h.2⟩

/- HOL4: ∀l1 l2. EVERY (sec_label_ok s) l1 ∧ LIST_REL line_similar l1 l2 ⇒ EVERY (sec_label_ok s) l2 -/
theorem line_similar_sec_label_ok (s : Nat) (l1 : List line) (l2 : List line) :
    EVERY (sec_label_ok s) l1 ∧ LIST_REL line_similar l1 l2 → EVERY (sec_label_ok s) l2 := by
  induction l1 generalizing l2 with
  | nil => cases l2 <;> simp [LIST_REL, EVERY]
  | cons a xs ih =>
    cases l2 with
    | nil => simp [EVERY]
    | cons b ys =>
      rintro ⟨h,g⟩
      refine ⟨?_, ih ys ⟨h.2,g.2⟩⟩
      have ha := h.1
      have hab := g.1
      cases a <;> cases b <;> simp_all only [line_similar, sec_label_ok] <;> grind

/- HOL4: ∀c1 c2. EVERY sec_labels_ok c1 ∧ code_similar c1 c2 ⇒ EVERY sec_labels_ok c2 -/
theorem code_similar_sec_labels_ok (c1 : List sec) (c2 : List sec) :
    EVERY sec_labels_ok c1 ∧ code_similar c1 c2 → EVERY sec_labels_ok c2 := by
  induction c1 generalizing c2 with
  | nil => cases c2 <;> simp [code_similar, EVERY]
  | cons a xs ih =>
    cases c2 with
    | nil => simp [EVERY]
    | cons b ys =>
      cases a; cases b
      simp only [code_similar, EVERY, sec_labels_ok]
      rintro ⟨⟨ha,hx⟩,hr,hl,rfl⟩
      exact ⟨line_similar_sec_label_ok _ _ _ ⟨ha,hl⟩, ih ys ⟨hx,hr⟩⟩

/- HOL4: ∀l1 l2. LIST_REL line_similar l1 l2 ⇒ LENGTH (FILTER ($¬ ∘ is_Label) l1) = LENGTH (FILTER ($¬ ∘ is_Label) l2) -/
theorem line_similar_len_no_lab (l1 : List line) (l2 : List line) :
    LIST_REL line_similar l1 l2 →
      LENGTH (FILTER ((fun x => ¬x) ∘ is_Label) l1) = LENGTH (FILTER ((fun x => ¬x) ∘ is_Label) l2) := by
  induction l1 generalizing l2 with
  | nil => cases l2 <;> simp [LIST_REL]
  | cons a xs ih =>
    cases l2 with
    | nil => simp [LIST_REL]
    | cons b ys =>
      intro h
      have he : is_Label a = is_Label b := by
        have hab := h.1
        cases a <;> cases b <;> simp [line_similar, is_Label] at hab ⊢
      specialize ih ys h.2
      simp only [FILTER, Function.comp_apply, he, LENGTH] at ih ⊢
      split <;> simp [ih]

/- HOL4: ∀c1 c2.
    code_similar c1 c2 ⇒
    MAP ((λxs. LENGTH (FILTER ($¬ ∘ is_Label) xs)) ∘ Section_lines) c1 =
    MAP ((λxs. LENGTH (FILTER ($¬ ∘ is_Label) xs)) ∘ Section_lines) c2 -/
theorem code_similar_len_no_lab (c1 : List sec) (c2 : List sec) :
    code_similar c1 c2 →
      MAP ((fun xs => LENGTH (FILTER ((fun x => ¬x) ∘ is_Label) xs)) ∘ Section_lines) c1 =
        MAP ((fun xs => LENGTH (FILTER ((fun x => ¬x) ∘ is_Label) xs)) ∘ Section_lines) c2 := by
  induction c1 generalizing c2 with
  | nil => cases c2 <;> simp [code_similar]
  | cons a xs ih =>
    cases c2 with
    | nil => simp [code_similar]
    | cons b ys =>
      cases a; cases b
      intro h
      simp only [MAP, List.map_cons, List.cons.injEq]
      exact ⟨line_similar_len_no_lab _ _ h.2.1, ih ys h.1⟩

/- HOL4: ∀ls pos.
    all_enc_ok c labs ffis pos (Section k ls md::xs) ⇔
    all_enc_ok c labs ffis (pos + SUM (MAP line_length ls)) xs ∧ EVEN (pos + SUM (MAP line_length ls)) ∧
    lines_ok c labs ffis pos ls -/
theorem all_enc_ok_cons (c : asm_config) (labs : spt (spt Nat)) (ffis : List ffiname) (k : Nat) (md : metadata) (xs : List sec) (ls : List line) (pos : Nat) :
    all_enc_ok c labs ffis pos (Section k ls md :: xs) =
      (all_enc_ok c labs ffis (pos + SUM (MAP line_length ls)) xs ∧
        EVEN (pos + SUM (MAP line_length ls)) ∧ lines_ok c labs ffis pos ls) := by
  induction ls generalizing pos with
  | nil => simp [all_enc_ok, SUM, MAP, lines_ok, and_comm]
  | cons x ls ih =>
    rw [all_enc_ok, ih]
    simp only [MAP, List.map_cons, SUM, lines_ok, Nat.add_assoc]
    apply propext
    grind

/- HOL4: ∀xs c enc labs ffis pos. all_enc_ok c labs ffis pos xs ⇒ pos_val 0 pos xs = pos -/
theorem pos_val_0 {α : Type} (xs : List sec) (c : asm_config) (enc : α) (labs : spt (spt Nat)) (ffis : List ffiname) (pos : Nat) :
    all_enc_ok c labs ffis pos xs → pos_val 0 pos xs = pos := by
  induction xs with
  | nil => simp [pos_val]
  | cons sec xs ih =>
    cases sec with
    | Section k ls md =>
      induction ls with
      | nil =>
        rw [all_enc_ok, pos_val]
        exact fun h => ih h.2
      | cons x ls step =>
        rw [all_enc_ok, pos_val]
        rintro ⟨hx, ht⟩
        cases x with
        | Label a b l =>
          have hz : l = 0 := hx.2
          simpa [is_Label, line_length, hz] using step (by simpa [line_length, hz] using ht)
        | _ => simp [is_Label]

/- HOL4: ∀i pos lines. LENGTH (FILTER ($¬ ∘ is_Label) lines) ≤ i ⇒ sec_pos_val i pos lines = NONE -/
theorem sec_pos_val_too_big (i : Nat) (pos : Nat) (lines : List line) :
    LENGTH (FILTER ((fun x => ¬x) ∘ is_Label) lines) ≤ i → sec_pos_val i pos lines = none := by
  induction lines generalizing i pos with
  | nil => simp [sec_pos_val]
  | cons x xs ih =>
    by_cases h : is_Label x
    · simp [FILTER, h, sec_pos_val]
      exact ih i _
    · simp [LENGTH, FILTER, h, sec_pos_val]
      intro hl
      rw [if_neg (by omega)]
      apply ih
      unfold LENGTH
      omega

/- HOL4: ∀n pos lines. EVERY is_Label lines ⇒ sec_pos_val n pos lines = NONE -/
theorem EVERY_is_Label_sec_pos_val (n : Nat) (pos : Nat) (lines : List line) :
    EVERY is_Label lines → sec_pos_val n pos lines = none := by
  induction lines generalizing pos with
  | nil => simp [sec_pos_val]
  | cons x xs ih =>
    intro h
    rw [sec_pos_val, if_pos h.1]
    exact ih _ h.2

/- HOL4: ∀i pos acc.
    pos_val i pos acc =
    case acc of
      [] => pos
    | Section k s v4::ss => case sec_pos_val i pos s of NONE => pos_val (i − len_no_lab s) (pos + SUM (MAP line_length s)) ss | SOME x => x -/
theorem pos_val_thm0 (i : Nat) (pos : Nat) (acc : List sec) :
    pos_val i pos acc =
      match acc with
      | [] => pos
      | v :: ss =>
        match v with
        | .Section _ s _ =>
          match sec_pos_val i pos s with
          | none => pos_val (i - LENGTH (FILTER ((fun x => ¬x) ∘ is_Label) s)) (pos + SUM (MAP line_length s)) ss
          | some x => x := by
  cases acc with
  | nil => rw [pos_val]
  | cons a ss =>
    cases a with
    | Section k s md =>
      induction s generalizing i pos with
      | nil => simp [pos_val, sec_pos_val, FILTER, SUM, LENGTH, MAP]
      | cons x xs ih =>
        rw [pos_val]
        by_cases h : is_Label x
        · simpa [h, sec_pos_val, FILTER, SUM, MAP, Nat.add_assoc] using ih i (pos + line_length x)
        · by_cases hi : i = 0
          · simp [hi, h, sec_pos_val]
          · have sub (n : Nat) : i - 1 - n = i - (n + 1) := by omega
            simpa [h, hi, sec_pos_val, FILTER, LENGTH, SUM, MAP, Nat.add_assoc, sub] using
              ih (i - 1) (pos + line_length x)

/- HOL4: pos_val i pos [] = pos ∧
  pos_val i pos (Section k s md::ss) =
  case sec_pos_val i pos s of
    NONE => pos_val (i − LENGTH (FILTER ($¬ ∘ is_Label) s)) (pos + SUM (MAP line_length s)) ss
  | SOME x => x -/
theorem pos_val_thm (i : Nat) (pos : Nat) (k : Nat) (s : List line) (md : metadata) (ss : List sec) :
    pos_val i pos [] = pos ∧
      pos_val i pos (Section k s md :: ss) =
        match sec_pos_val i pos s with
        | none => pos_val (i - LENGTH (FILTER ((fun x => ¬x) ∘ is_Label) s)) (pos + SUM (MAP line_length s)) ss
        | some x => x := by
  exact ⟨pos_val_thm0 i pos [], pos_val_thm0 i pos (Section k s md :: ss)⟩

/- HOL4: oracle_tie mc_conf ms1 s1 ∧
  (∀k. find_next_interference mc_conf s1.ffi (k + l) ms1 =
       find_next_interference (shift_interfer l mc_conf) s1.ffi k ms2) ⇒
  oracle_tie (shift_interfer l mc_conf) ms2 s1 -/
theorem oracle_tie_shift_interfer {α β γ δ ε : Type} (mc_conf : machine_config α β γ) (ms1 : β) (s1 : state α δ ε) (l : Nat) (ms2 : β) :
    (oracle_tie mc_conf ms1 s1 ∧
        ∀ (k : Nat),
          find_next_interference mc_conf (state.ffi s1) (k + l) ms1 =
            find_next_interference (shift_interfer l mc_conf) (state.ffi s1) k ms2) →
      oracle_tie (shift_interfer l mc_conf) ms2 s1 := by
  rintro ⟨⟨a,b,d,e⟩,h⟩
  unfold oracle_tie
  rw [a,b,d,e]
  exact targetProps.constructed_oracles_EQ _ _ _ _ _ _
    ⟨targetProps.next_interference_shift _ _ l _ _ _ _ h, rfl, rfl, rfl⟩

/- HOL4: oracle_tie mc_conf ms1 s1 ∧
  (∀k. find_next_interference mc_conf s1.ffi (k + l) ms1 =
       find_next_interference (shift_interfer l mc_conf) s1.ffi k ms2) ∧ s2.io_regs = s1.io_regs ∧
  s2.io_fp_regs = s1.io_fp_regs ∧ s2.cc_regs = s1.cc_regs ∧ s2.cc_fp_regs = s1.cc_fp_regs ∧ s2.ffi = s1.ffi ⇒
  oracle_tie (shift_interfer l mc_conf) ms2 s2 -/
theorem oracle_tie_step {α β γ δ ffi : Type} (mc_conf : machine_config α β δ) (ms1 : β) (s1 : state α γ ffi) (l : Nat) (ms2 : β) (s2 : state α γ ffi) :
    oracle_tie mc_conf ms1 s1 ∧
        (∀ (k : Nat),
            find_next_interference mc_conf (state.ffi s1) (k + l) ms1 =
              find_next_interference (shift_interfer l mc_conf) (state.ffi s1) k ms2) ∧
          state.io_regs s2 = state.io_regs s1 ∧
            state.io_fp_regs s2 = state.io_fp_regs s1 ∧
              state.cc_regs s2 = state.cc_regs s1 ∧
                state.cc_fp_regs s2 = state.cc_fp_regs s1 ∧ state.ffi s2 = state.ffi s1 →
      oracle_tie (shift_interfer l mc_conf) ms2 s2 := by
  rintro ⟨ht,h,a,b,d,e,f⟩
  unfold oracle_tie
  rw [a,b,d,e,f]
  exact oracle_tie_shift_interfer mc_conf ms1 s1 l ms2 ⟨ht,h⟩

/- HOL4: oracle_tie mc_conf ms1 s1 ∧
  next_interference mc_conf s1.ffi ms1 = SOME (FfiApp index new_bytes ms_pre ms_post,mc',ffi') ⇒
  (∀name r.
     s1.io_regs 0 name r =
     if
       MEM r mc_conf.callee_saved_regs ∨ ¬(r < mc_conf.target.config.reg_count) ∨ MEM r mc_conf.target.config.avoid_regs
     then
       NONE
     else SOME (mc_conf.target.get_reg ms_post r)) ∧ (∀i. s1.io_fp_regs 0 i = mc_conf.target.get_fp_reg ms_post i) ∧
  target_io_regs mc' ffi' ms_post = shift_seq 1 s1.io_regs ∧
  target_io_fp_regs mc' ffi' ms_post = shift_seq 1 s1.io_fp_regs ∧ target_cc_regs mc' ffi' ms_post = s1.cc_regs ∧
  target_cc_fp_regs mc' ffi' ms_post = s1.cc_fp_regs -/
theorem oracle_tie_ffi_step {α β γ δ ε : Type} (mc_conf : machine_config α β γ) (ms1 : β) (s1 : state α δ ε) (index : Nat) (new_bytes : List (word (Fin 8))) (ms_pre : β) (ms_post : β) (mc' : machine_config α β γ) (ffi' : ffi_state ε) :
    oracle_tie mc_conf ms1 s1 ∧
        next_interference mc_conf (state.ffi s1) ms1 =
          some (interference_app.FfiApp index new_bytes ms_pre ms_post, mc', ffi') →
      (∀ (name : ffiname) (r : Nat),
          state.io_regs s1 0 name r =
            if
                MEM r (machine_config.callee_saved_regs mc_conf) ∨
                  ¬r < asm_config.reg_count (target.config (machine_config.target mc_conf)) ∨
                    MEM r (asm_config.avoid_regs (target.config (machine_config.target mc_conf))) then
              none
            else some (target.get_reg (machine_config.target mc_conf) ms_post r)) ∧
        (∀ (i : Nat), state.io_fp_regs s1 0 i = target.get_fp_reg (machine_config.target mc_conf) ms_post i) ∧
          target_io_regs mc' ffi' ms_post = shift_seq 1 (state.io_regs s1) ∧
            target_io_fp_regs mc' ffi' ms_post = shift_seq 1 (state.io_fp_regs s1) ∧
              target_cc_regs mc' ffi' ms_post = state.cc_regs s1 ∧
                target_cc_fp_regs mc' ffi' ms_post = state.cc_fp_regs s1 := by
  rintro ⟨⟨a,b,d,e⟩,h⟩
  rw [a,b,d,e]
  have step := fun name r i k =>
    targetProps.constructed_oracles_ffi_step mc_conf s1.ffi ms1 index new_bytes
      ms_pre ms_post mc' ffi' name r i k h
  refine ⟨fun name r => (step name r 0 0).1, fun i => (step default 0 i 0).2.1,
    ?_, ?_, ?_, ?_⟩
  · funext k name r
    exact (step name r 0 k).2.2.1.symm
  · funext k i
    exact (step default 0 i k).2.2.2.1.symm
  · funext k r
    exact (step default r 0 k).2.2.2.2.1.symm
  · funext k i
    exact (step default 0 i k).2.2.2.2.2.symm

/- HOL4: oracle_tie mc_conf ms1 s1 ∧ next_interference mc_conf s1.ffi ms1 = SOME (InstallApp bytes ms_pre ms_post,mc',ffi') ⇒
  (∀r. s1.cc_regs 0 r =
       if
         MEM r mc_conf.callee_saved_regs ∨ r = mc_conf.ptr_reg ∨ ¬(r < mc_conf.target.config.reg_count) ∨
         MEM r mc_conf.target.config.avoid_regs
       then
         NONE
       else SOME (mc_conf.target.get_reg ms_post r)) ∧ (∀i. s1.cc_fp_regs 0 i = mc_conf.target.get_fp_reg ms_post i) ∧
  target_cc_regs mc' ffi' ms_post = shift_seq 1 s1.cc_regs ∧
  target_cc_fp_regs mc' ffi' ms_post = shift_seq 1 s1.cc_fp_regs ∧ target_io_regs mc' ffi' ms_post = s1.io_regs ∧
  target_io_fp_regs mc' ffi' ms_post = s1.io_fp_regs -/
theorem oracle_tie_install_step {α β γ δ ε : Type} (mc_conf : machine_config α β γ) (ms1 : β) (s1 : state α δ ε) (bytes : List (word (Fin 8))) (ms_pre : β) (ms_post : β) (mc' : machine_config α β γ) (ffi' : ffi_state ε) :
    oracle_tie mc_conf ms1 s1 ∧
        next_interference mc_conf (state.ffi s1) ms1 =
          some (interference_app.InstallApp bytes ms_pre ms_post, mc', ffi') →
      (∀ (r : Nat),
          state.cc_regs s1 0 r =
            if
                MEM r (machine_config.callee_saved_regs mc_conf) ∨
                  r = machine_config.ptr_reg mc_conf ∨
                    ¬r < asm_config.reg_count (target.config (machine_config.target mc_conf)) ∨
                      MEM r (asm_config.avoid_regs (target.config (machine_config.target mc_conf))) then
              none
            else some (target.get_reg (machine_config.target mc_conf) ms_post r)) ∧
        (∀ (i : Nat), state.cc_fp_regs s1 0 i = target.get_fp_reg (machine_config.target mc_conf) ms_post i) ∧
          target_cc_regs mc' ffi' ms_post = shift_seq 1 (state.cc_regs s1) ∧
            target_cc_fp_regs mc' ffi' ms_post = shift_seq 1 (state.cc_fp_regs s1) ∧
              target_io_regs mc' ffi' ms_post = state.io_regs s1 ∧
                target_io_fp_regs mc' ffi' ms_post = state.io_fp_regs s1 := by
  rintro ⟨⟨a,b,d,e⟩,h⟩
  rw [a,b,d,e]
  have step := fun r i k name =>
    targetProps.constructed_oracles_cc_step mc_conf s1.ffi ms1 bytes
      ms_pre ms_post mc' ffi' r i k name h
  refine ⟨fun r => (step r 0 0 default).1, fun i => (step 0 i 0 default).2.1,
    ?_, ?_, ?_, ?_⟩
  · funext k r
    exact (step r 0 k default).2.2.1.symm
  · funext k i
    exact (step 0 i k default).2.2.2.1.symm
  · funext k name r
    exact (step r 0 k name).2.2.2.2.1.symm
  · funext k i
    exact (step 0 i k default).2.2.2.2.2.symm

/- HOL4: oracle_tie mc_conf ms1 s1 ∧
  next_interference mc_conf s1.ffi ms1 = SOME (FfiApp index new_bytes ms_pre ms_post,mc',ffi') ∧
  s2.io_regs = shift_seq 1 s1.io_regs ∧ s2.io_fp_regs = shift_seq 1 s1.io_fp_regs ∧ s2.cc_regs = s1.cc_regs ∧
  s2.cc_fp_regs = s1.cc_fp_regs ∧ s2.ffi = ffi' ⇒
  oracle_tie mc' ms_post s2 -/
theorem oracle_tie_ffi_next {α β γ δ ffi : Type} (mc_conf : machine_config α β δ) (ms1 : β) (s1 : state α γ ffi) (index : Nat) (new_bytes : List (word (Fin 8))) (ms_pre : β) (ms_post : β) (mc' : machine_config α β δ) (ffi' : ffi_state ffi) (s2 : state α γ ffi) :
    oracle_tie mc_conf ms1 s1 ∧
        next_interference mc_conf (state.ffi s1) ms1 =
            some (interference_app.FfiApp index new_bytes ms_pre ms_post, mc', ffi') ∧
          state.io_regs s2 = shift_seq 1 (state.io_regs s1) ∧
            state.io_fp_regs s2 = shift_seq 1 (state.io_fp_regs s1) ∧
              state.cc_regs s2 = state.cc_regs s1 ∧ state.cc_fp_regs s2 = state.cc_fp_regs s1 ∧ state.ffi s2 = ffi' →
      oracle_tie mc' ms_post s2 := by
  rintro ⟨ht,h,a,b,d,e,f⟩
  obtain ⟨_,_,ha,hb,hd,he⟩ := oracle_tie_ffi_step mc_conf ms1 s1 index new_bytes
    ms_pre ms_post mc' ffi' ⟨ht,h⟩
  unfold oracle_tie
  rw [a,b,d,e,f]
  exact ⟨ha.symm,hb.symm,hd.symm,he.symm⟩

/- HOL4: oracle_tie mc_conf ms1 s1 ∧ next_interference mc_conf s1.ffi ms1 = SOME (InstallApp bytes ms_pre ms_post,mc',ffi') ∧
  s2.cc_regs = shift_seq 1 s1.cc_regs ∧ s2.cc_fp_regs = shift_seq 1 s1.cc_fp_regs ∧ s2.io_regs = s1.io_regs ∧
  s2.io_fp_regs = s1.io_fp_regs ∧ s2.ffi = ffi' ⇒
  oracle_tie mc' ms_post s2 -/
theorem oracle_tie_install_next {α β γ δ ffi : Type} (mc_conf : machine_config α β δ) (ms1 : β) (s1 : state α γ ffi) (bytes : List (word (Fin 8))) (ms_pre : β) (ms_post : β) (mc' : machine_config α β δ) (ffi' : ffi_state ffi) (s2 : state α γ ffi) :
    oracle_tie mc_conf ms1 s1 ∧
        next_interference mc_conf (state.ffi s1) ms1 =
            some (interference_app.InstallApp bytes ms_pre ms_post, mc', ffi') ∧
          state.cc_regs s2 = shift_seq 1 (state.cc_regs s1) ∧
            state.cc_fp_regs s2 = shift_seq 1 (state.cc_fp_regs s1) ∧
              state.io_regs s2 = state.io_regs s1 ∧ state.io_fp_regs s2 = state.io_fp_regs s1 ∧ state.ffi s2 = ffi' →
      oracle_tie mc' ms_post s2 := by
  rintro ⟨ht,h,d,e,a,b,f⟩
  obtain ⟨_,_,hd,he,ha,hb⟩ := oracle_tie_install_step mc_conf ms1 s1 bytes
    ms_pre ms_post mc' ffi' ⟨ht,h⟩
  unfold oracle_tie
  rw [a,b,d,e,f]
  exact ⟨ha.symm,hb.symm,hd.symm,he.symm⟩

/- HOL4: ∀mc_conf ms1 s1 ms2 l index name bytes bytes2 new_ffi new_bytes t1.
    oracle_tie mc_conf ms1 s1 ∧
    (∀k. find_next_interference mc_conf s1.ffi (k + l) ms1 =
         find_next_interference (mc_conf with next_interfer := shift_seq l mc_conf.next_interfer) s1.ffi k ms2) ∧
    mc_conf.target.get_pc ms2 ∉ mc_conf.prog_addresses DIFF set mc_conf.ffi_entry_pcs ∧
    mc_conf.target.get_pc ms2 ≠ mc_conf.halt_pc ∧ mc_conf.target.get_pc ms2 ≠ mc_conf.install_pc ∧
    find_index (mc_conf.target.get_pc ms2) mc_conf.ffi_entry_pcs 0 = SOME index ∧
    mc_conf.ffi_names❲index❳ = ExtCall name ∧ ALOOKUP mc_conf.mmio_info index = NONE ∧
    read_ffi_bytearrays mc_conf ms2 = (SOME bytes,SOME bytes2) ∧
    call_FFI s1.ffi (ExtCall name) bytes bytes2 = FFI_return new_ffi new_bytes ⇒
    (λa. get_reg_value (s1.io_regs 0 (ExtCall name) a) (t1.regs a) I) =
    (λa.
       if
         MEM a mc_conf.callee_saved_regs ∨ ¬(a < mc_conf.target.config.reg_count) ∨
         MEM a mc_conf.target.config.avoid_regs
       then
         t1.regs a
       else mc_conf.target.get_reg (mc_conf.ffi_interfer 0 (index,new_bytes,ms2)) a) ∧
    (λn. s1.io_fp_regs 0 n) = (λn. mc_conf.target.get_fp_reg (mc_conf.ffi_interfer 0 (index,new_bytes,ms2)) n) -/
theorem oracle_tie_ExtCall_residues {α β γ δ ffi : Type} (mc_conf : machine_config α β δ) (ms1 : β) (s1 : state α γ ffi) (ms2 : β) (l : Nat) (index : Nat) (name : mlstring) (bytes : List (word (Fin 8))) (bytes2 : List (word (Fin 8))) (new_ffi : ffi_state ffi) (new_bytes : List (word (Fin 8))) (t1 : asm_state α) :
    oracle_tie mc_conf ms1 s1 ∧
        (∀ (k : Nat),
            find_next_interference mc_conf (state.ffi s1) (k + l) ms1 =
              find_next_interference { mc_conf with next_interfer := shift_seq l (machine_config.next_interfer mc_conf) }
                (state.ffi s1) k ms2) ∧
          ¬IN (target.get_pc (machine_config.target mc_conf) ms2)
                (DIFF (machine_config.prog_addresses mc_conf) (LIST_TO_SET (machine_config.ffi_entry_pcs mc_conf))) ∧
            ¬target.get_pc (machine_config.target mc_conf) ms2 = machine_config.halt_pc mc_conf ∧
              ¬target.get_pc (machine_config.target mc_conf) ms2 = machine_config.install_pc mc_conf ∧
                find_index (target.get_pc (machine_config.target mc_conf) ms2) (machine_config.ffi_entry_pcs mc_conf) 0 =
                    some index ∧
                  EL index (machine_config.ffi_names mc_conf) = ExtCall name ∧
                    ALOOKUP (machine_config.mmio_info mc_conf) index = none ∧
                      read_ffi_bytearrays mc_conf ms2 = (some bytes, some bytes2) ∧
                        call_FFI (state.ffi s1) (ExtCall name) bytes bytes2 = FFI_return new_ffi new_bytes →
      ((fun a => get_reg_value (state.io_regs s1 0 (ExtCall name) a) (asm_state.regs t1 a) I) = fun a =>
          if
              MEM a (machine_config.callee_saved_regs mc_conf) ∨
                ¬a < asm_config.reg_count (target.config (machine_config.target mc_conf)) ∨
                  MEM a (asm_config.avoid_regs (target.config (machine_config.target mc_conf))) then
            asm_state.regs t1 a
          else
            target.get_reg (machine_config.target mc_conf) (machine_config.ffi_interfer mc_conf 0 (index, new_bytes, ms2))
              a) ∧
        (fun n => state.io_fp_regs s1 0 n) = fun n =>
          target.get_fp_reg (machine_config.target mc_conf)
            (machine_config.ffi_interfer mc_conf 0 (index, new_bytes, ms2)) n := by
  rintro ⟨ht,hs,h⟩
  have ht' := oracle_tie_shift_interfer mc_conf ms1 s1 l ms2 ⟨ht,hs⟩
  have hn := targetProps.next_interference_ExtCall (shift_interfer l mc_conf) ms2 index
    name bytes bytes2 s1.ffi new_ffi new_bytes h
  obtain ⟨hr,hfp,_⟩ := oracle_tie_ffi_step (shift_interfer l mc_conf) ms2 s1 index new_bytes
    ms2 _ _ new_ffi ⟨ht',hn⟩
  constructor
  · funext a
    rw [hr]
    simp only [shift_interfer]
    split <;> rfl
  · exact funext hfp

/- HOL4: oracle_tie mc_conf ms s1 ⇒ oracle_tie mc_conf ms (s1 with clock := k) -/
theorem oracle_tie_clock {α β γ δ ε : Type} (mc_conf : machine_config α β γ) (ms : β) (s1 : state α δ ε) (k : Nat) :
    oracle_tie mc_conf ms s1 → oracle_tie mc_conf ms { s1 with clock := k } := by
  exact fun h => h

/- HOL4: state_rel x s1 t1 ms ⇒ state_rel x (s1 with clock := k) t1 ms -/
theorem state_rel_clock {α β γ δ : Type} (x : machine_config α β γ × List sec × spt (spt Nat) × word α) (s1 : state α config δ) (t1 : asm_state α) (ms : β) (k : Nat) :
    state_rel x s1 t1 ms → state_rel x { s1 with clock := k } t1 ms := by
  rcases x with ⟨mc, code, labs, p⟩
  exact fun h => h

/- HOL4: share_mem_state_rel mc_conf s1 t1 x ⇒
  share_mem_state_rel (mc_conf with next_interfer := (λi. mc_conf.next_interfer (i + l))) s1 t1 x -/
theorem share_mem_state_rel_shift_interfer {α β γ δ ε φ ζ : Type} (mc_conf : machine_config α β γ) (s1 : state δ config ε) (t1 : φ) (x : ζ) (l : Nat) :
    share_mem_state_rel mc_conf s1 t1 x →
      share_mem_state_rel { mc_conf with next_interfer := fun i => machine_config.next_interfer mc_conf (i + l) } s1 t1 x := by
  exact fun h => h

/- HOL4: share_mem_domain_code_rel mc_conf p code2 s1.shared_mem_domain ⇒
  share_mem_domain_code_rel (mc_conf with next_interfer := (λi. mc_conf.next_interfer (i + l))) p code2
    s1.shared_mem_domain -/
theorem share_mem_domain_code_rel_shift_interfer {α β γ δ ε : Type} (mc_conf : machine_config α β γ) (p : word α) (code2 : List sec) (s1 : state α δ ε) (l : Nat) :
    share_mem_domain_code_rel mc_conf p code2 (state.shared_mem_domain s1) →
      share_mem_domain_code_rel { mc_conf with next_interfer := fun i => machine_config.next_interfer mc_conf (i + l) } p
        code2 (state.shared_mem_domain s1) := by
  exact fun h => h

/- HOL4: state_rel (mc_conf,code2,labs,p) s1 t1 x ⇒ state_rel (shift_interfer l mc_conf,code2,labs,p) s1 t1 x -/
theorem state_rel_shift_interfer {α β γ δ : Type} (mc_conf : machine_config α β γ) (code2 : List sec) (labs : spt (spt Nat)) (p : word α) (s1 : state α config δ) (t1 : asm_state α) (x : β) (l : Nat) :
    state_rel (mc_conf, code2, labs, p) s1 t1 x → state_rel (shift_interfer l mc_conf, code2, labs, p) s1 t1 x := by
  intro h
  unfold state_rel at *
  repeat' first
    | exact h
    | (rcases h with ⟨a, h⟩
       refine And.intro ?_ ?_
       · first | exact a | exact fun i ms => a (i + l) ms)

/- HOL4: ∀code2 code1 pc i pos.
    code_similar code1 code2 ∧ all_enc_ok mc_conf.target.config labs ffi_names pos code2 ∧ asm_fetch_aux pc code1 = SOME i ⇒
    ∃bs j bs2.
      prog_to_bytes code2 = bs ++ line_bytes j ++ bs2 ∧ LENGTH bs + pos = pos_val pc pos code2 ∧
      LENGTH bs + pos + LENGTH (line_bytes j) = pos_val (pc + 1) pos code2 ∧ line_similar i j ∧
      line_ok mc_conf.target.config labs ffi_names (pos_val pc pos code2) j -/
theorem prog_to_bytes_lemma {β state α : Type} (mc_conf : machine_config α state β) (labs : spt (spt Nat)) (ffi_names : List ffiname) (code2 : List sec) (code1 : List sec) (pc : Nat) (i : line) (pos : Nat) :
    code_similar code1 code2 ∧
        all_enc_ok (target.config (machine_config.target mc_conf)) labs ffi_names pos code2 ∧
          asm_fetch_aux pc code1 = some i →
      ∃ bs j bs2,
        prog_to_bytes code2 = APPEND (APPEND bs (line_bytes j)) bs2 ∧
          LENGTH bs + pos = pos_val pc pos code2 ∧
            LENGTH bs + pos + LENGTH (line_bytes j) = pos_val (pc + 1) pos code2 ∧
              line_similar i j ∧
                line_ok (target.config (machine_config.target mc_conf)) labs ffi_names (pos_val pc pos code2) j := by
  rintro ⟨hs, ha, hf⟩
  have rel := Aux.M17PartI.fetch_pair line_similar code_similar
    (by intro x y h; cases x <;> cases y <;> simp_all only [line_similar, is_Label])
    (by intros; simp [code_similar]) (by intros; simp [code_similar])
    (by intros; rw [code_similar]) pc code1 code2 hs
  rw [hf] at rel
  cases e : asm_fetch_aux pc code2 with
  | none => simp [e, OPTREL] at rel
  | some j =>
    rw [e, OPTREL] at rel
    obtain ⟨bs, tail, he, h1, h2, hj⟩ :=
      Aux.M17PartI.fetch_split
      (line_ok (mc_conf.target.config) labs ffi_names) (all_enc_ok (mc_conf.target.config) labs ffi_names) pos_val
      (by intro n k md xs h; rw [all_enc_ok] at h; exact h.2)
      (by intro n k y ys md xs; rw [all_enc_ok]; exact id)
      (by intro n i j l h; rw [line_ok] at h; exact h.2)
      (by intros; rw [pos_val]) (by intros; rw [pos_val]) (by intros; rw [pos_val])
      pc pos code2 j ha e
    exact ⟨bs, j, tail, he, h1, h2, rel, hj⟩

/- HOL4: ∀xs ys a m md md1. bytes_in_mem a (xs ++ ys) m md md1 ⇔ bytes_in_mem a xs m md md1 ∧ bytes_in_mem (a + n2w (LENGTH xs)) ys m md md1 -/
theorem bytes_in_mem_APPEND {β α : Type} (xs : List α) (ys : List α) (a : word β) (m : word β → α) (md : word β → Prop) (md1 : word β → Prop) :
    bytes_in_mem a (APPEND xs ys) m md md1 =
      (bytes_in_mem a xs m md md1 ∧ bytes_in_mem (word_add a (n2w (LENGTH xs))) ys m md md1) := by
  induction xs generalizing a with
  | nil => simp [APPEND, bytes_in_mem, word_add, n2w, LENGTH]
  | cons x xs ih =>
    have step : word_add (a+1) (n2w (LENGTH xs)) = word_add a (n2w (LENGTH xs + 1)) := by
      rw [show (a+1) = word_add a (n2w 1) from rfl]
      simp only [word_add, n2w, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm 1]
    simp only [APPEND, List.cons_append, bytes_in_mem, LENGTH, List.length_cons] at *
    rw [ih, step]
    simp only [and_assoc]

/- HOL4: ∀ls a m md md2 w1 w2.
    (∀n. n < LENGTH ls ⇒ a + n2w n ≠ w1) ∧ bytes_in_mem a ls m md md2 ⇒ bytes_in_mem a ls m⦇w1 ↦ w2⦈ md md2 -/
theorem bytes_in_mem_UPDATE {α β : Type} (ls : List α) (a : word β) (m : word β → α) (md : word β → Prop) (md2 : word β → Prop) (w1 : word β) (w2 : α) :
    (∀ (n : Nat), n < LENGTH ls → ¬word_add a (n2w n) = w1) ∧ bytes_in_mem a ls m md md2 →
      bytes_in_mem a ls (UPDATE w1 w2 m) md md2 := by
  induction ls generalizing a with
  | nil => simp [bytes_in_mem]
  | cons x xs ih =>
    rintro ⟨h, ha, hk, hx, ht⟩
    have ne : a ≠ w1 := by
      simpa [word_add, n2w] using h 0 (by simp [LENGTH])
    refine ⟨ha, hk, ?_, ih (a+1) ⟨?_, ht⟩⟩
    · simpa [UPDATE, Ne.symm ne] using hx
    · intro n hn
      change word_add (word_add a (n2w 1)) (n2w n) ≠ w1
      simp only [word_add, n2w, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm 1]
      exact h (n+1) (Nat.succ_lt_succ hn)

/- HOL4: ∀a n. a + 1w + n2w n = a + n2w (n + 1) -/
theorem word_add_1w_n2w {α : Type} (a : word α) (n : Nat) :
    word_add (word_add a (n2w 1)) (n2w n) = word_add a (n2w (n + 1)) := by
  simp only [word_add, n2w, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm 1]

/- HOL4: ∀a i j. a + n2w i + n2w j = a + n2w (i + j) -/
theorem word_add_n2w_n2w {α : Type} (a : word α) (i : Nat) (j : Nat) :
    word_add (word_add a (n2w i)) (n2w j) = word_add a (n2w (i + j)) := by
  simp only [word_add, n2w, BitVec.add_assoc, BitVec.ofNat_add]

/- HOL4: ∀a n. n + 1 < dimword (:α) ⇒ a + 1w + n2w n ≠ a -/
theorem word_add_1_n2w_NEQ {α : Type} (a : word α) (n : Nat) :
    n + 1 < dimword α → ¬word_add (word_add a (n2w 1)) (n2w n) = a := by
  intro h he
  rw [word_add_1w_n2w] at he
  have hz : n2w (α := α) (n+1) = 0 := by
    simpa only [word_add, BitVec.add_comm a, BitVec.add_sub_cancel, BitVec.sub_self] using
      congrArg (fun z => z - a) he
  have := congrArg BitVec.toNat hz
  simp [n2w, Nat.mod_eq_of_lt (show n+1 < 2 ^ dimindex α from h)] at this

/- HOL4: ∀a i j. i < dimword (:α) ∧ j < dimword (:α) ∧ i ≠ j ⇒ a + n2w i ≠ a + n2w j -/
theorem word_add_n2w_NEQ {α : Type} (a : word α) (i : Nat) (j : Nat) :
    i < dimword α ∧ j < dimword α ∧ ¬i = j → ¬word_add a (n2w i) = word_add a (n2w j) := by
  rintro ⟨hi, hj, hn⟩ he
  have e : n2w (α := α) i = n2w (α := α) j := by
    simpa only [word_add, BitVec.add_comm a, BitVec.add_sub_cancel] using
      congrArg (fun z => z - a) he
  apply hn
  unfold dimword at hi hj
  simpa [n2w, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using congrArg BitVec.toNat e

/- HOL4: ∀bs a m md k.
    LENGTH bs < dimword (:α) ∧ (∀j. j < LENGTH bs ⇒ a + n2w j ∈ md ∧ a + n2w j ∉ k) ⇒
    bytes_in_mem a bs (asm_write_bytearray a bs m) md k -/
theorem bytes_in_mem_asm_write_bytearray_self {α : Type} (bs : List (word (Fin 8))) (a : word α) (m : word α → word (Fin 8)) (md : word α → Prop) (k : word α → Prop) :
    (LENGTH bs < dimword α ∧ ∀ (j : Nat), j < LENGTH bs → IN (word_add a (n2w j)) md ∧ ¬IN (word_add a (n2w j)) k) →
      bytes_in_mem a bs (asm_write_bytearray a bs m) md k := by
  induction bs generalizing a with
  | nil => simp [bytes_in_mem]
  | cons x xs ih =>
    rintro ⟨bound, h⟩
    have ha : IN a md ∧ ¬IN a k := by
      simpa [word_add, n2w] using h 0 (by simp [LENGTH])
    rw [asm_write_bytearray]
    refine ⟨ha.1, ha.2, by simp [UPDATE], ?_⟩
    apply bytes_in_mem_UPDATE
    simp only [LENGTH, List.length_cons] at bound
    constructor
    · intro n hn
      exact word_add_1_n2w_NEQ a n (Nat.lt_trans (Nat.succ_lt_succ hn) bound)
    · apply ih
      refine ⟨by unfold LENGTH; omega, ?_⟩
      intro j hj
      change IN (word_add (word_add a (n2w 1)) (n2w j)) md ∧ _
      have e : word_add (a+1) (n2w j) = word_add a (n2w (j+1)) := word_add_1w_n2w a j
      rw [word_add_1w_n2w, e]
      exact h (j+1) (Nat.succ_lt_succ hj)

/- HOL4: ∀xs a w bs m md k.
    bytes_in_mem a xs m md k ∧ (∀i j. i < LENGTH xs ∧ j < LENGTH bs ⇒ a + n2w i ≠ w + n2w j) ⇒
    bytes_in_mem a xs (asm_write_bytearray w bs m) md k -/
theorem bytes_in_mem_asm_write_bytearray_disjoint {α : Type} (xs : List (word (Fin 8))) (a : word α) (w : word α) (bs : List (word (Fin 8))) (m : word α → word (Fin 8)) (md : word α → Prop) (k : word α → Prop) :
    (bytes_in_mem a xs m md k ∧ ∀ (i j : Nat), i < LENGTH xs ∧ j < LENGTH bs → ¬word_add a (n2w i) = word_add w (n2w j)) →
      bytes_in_mem a xs (asm_write_bytearray w bs m) md k := by
  induction bs generalizing w with
  | nil => exact fun h => h.1
  | cons b bs ih =>
    rintro ⟨hm, hd⟩
    rw [asm_write_bytearray]
    apply bytes_in_mem_UPDATE
    constructor
    · intro i hi
      simpa [word_add, n2w] using hd i 0 ⟨hi, by simp [LENGTH]⟩
    · apply ih
      refine ⟨hm, ?_⟩
      rintro i j ⟨hi, hj⟩
      change word_add a (n2w i) ≠ word_add (word_add w (n2w 1)) (n2w j)
      rw [word_add_1w_n2w]
      exact hd i (j+1) ⟨hi, Nat.succ_lt_succ hj⟩

/- HOL4: ∀xs bs a m md k.
    LENGTH xs + LENGTH bs < dimword (:α) ∧ bytes_in_mem a xs m md k ∧
    (∀j. j < LENGTH bs ⇒ a + n2w (LENGTH xs + j) ∈ md ∧ a + n2w (LENGTH xs + j) ∉ k) ⇒
    bytes_in_mem a (xs ++ bs) (asm_write_bytearray (a + n2w (LENGTH xs)) bs m) md k -/
theorem bytes_in_mem_APPEND_asm_write_bytearray {α : Type} (xs : List (word (Fin 8))) (bs : List (word (Fin 8))) (a : word α) (m : word α → word (Fin 8)) (md : word α → Prop) (k : word α → Prop) :
    (LENGTH xs + LENGTH bs < dimword α ∧
        bytes_in_mem a xs m md k ∧
          ∀ (j : Nat),
            j < LENGTH bs → IN (word_add a (n2w (LENGTH xs + j))) md ∧ ¬IN (word_add a (n2w (LENGTH xs + j))) k) →
      bytes_in_mem a (APPEND xs bs) (asm_write_bytearray (word_add a (n2w (LENGTH xs))) bs m) md k := by
  rintro ⟨bound, hm, hd⟩
  rw [bytes_in_mem_APPEND]
  constructor
  · apply bytes_in_mem_asm_write_bytearray_disjoint
    refine ⟨hm, ?_⟩
    rintro i j ⟨hi, hj⟩
    rw [word_add_n2w_n2w]
    apply word_add_n2w_NEQ
    omega
  · apply bytes_in_mem_asm_write_bytearray_self
    refine ⟨by omega, ?_⟩
    intro j hj
    rw [word_add_n2w_n2w]
    exact hd j hj

/- HOL4: ∀cs rc ar regs g k v.
    (λa. if MEM a cs ∨ a = k ∨ ¬(a < rc) ∨ MEM a ar then regs a else g a)⦇k ↦ v⦈ =
    (λa. if MEM a cs ∨ a = k ∨ ¬(a < rc) ∨ MEM a ar then if a = k then v else regs a else g a) -/
theorem UPDATE_COND_SELF {α : Type} (cs : List Nat) (rc : Nat) (ar : List Nat) (regs : Nat → word α) (g : Nat → word α) (k : Nat) (v : word α) :
    (UPDATE k v fun a => if MEM a cs ∨ a = k ∨ ¬a < rc ∨ MEM a ar then regs a else g a) =
      fun a =>
      if MEM a cs ∨ a = k ∨ ¬a < rc ∨ MEM a ar then if a = k then v else regs a else g a := by
  funext a
  by_cases h : a = k
  · subst a
    simp [UPDATE]
  · simp [UPDATE, h, Ne.symm h]

/- HOL4: ∀cs rc ar regs g k v.
    (λa. if MEM a cs ∨ ¬(a < rc) ∨ MEM a ar then regs a else g a)⦇k ↦ v⦈ =
    (λa. if MEM a cs ∨ a = k ∨ ¬(a < rc) ∨ MEM a ar then if a = k then v else regs a else g a) -/
theorem UPDATE_COND_PUSH {α : Type} (cs : List Nat) (rc : Nat) (ar : List Nat) (regs : Nat → word α) (g : Nat → word α) (k : Nat) (v : word α) :
    (UPDATE k v fun a => if MEM a cs ∨ ¬a < rc ∨ MEM a ar then regs a else g a) = fun a =>
      if MEM a cs ∨ a = k ∨ ¬a < rc ∨ MEM a ar then if a = k then v else regs a else g a := by
  funext a
  by_cases h : a = k
  · subst a
    simp [UPDATE]
  · simp [UPDATE, h, Ne.symm h]

/- HOL4: (∀l1 l2 x. lab_lookup l1 l2 labs = SOME x ⇒ lab_lookup l1 l2 labs' = SOME x) ∧ word_loc_val_byte p labs m a be = SOME v ⇒
  word_loc_val_byte p labs' m a be = SOME v -/
theorem word_loc_val_byte_labs_mono {α : Type} (labs : spt (spt Nat)) (labs' : spt (spt Nat)) (p : word α) (m : word α → word_loc α) (a : word α) (be : Prop) (v : word (Fin 8)) :
    (∀ (l1 l2 x : Nat), lab_lookup l1 l2 labs = some x → lab_lookup l1 l2 labs' = some x) ∧
        word_loc_val_byte p labs m a be = some v →
      word_loc_val_byte p labs' m a be = some v := by
  rintro ⟨mono, h⟩
  unfold word_loc_val_byte at *
  cases e : m (byte_align a) with
  | Word w => simpa only [e, word_loc_val] using h
  | Loc i j =>
    cases q : lab_lookup i j labs with
    | none => simp [e, word_loc_val, q] at h
    | some x =>
      simp only [e, word_loc_val, q] at h
      simpa only [word_loc_val, mono i j x q] using h

/- HOL4: code_similar code1 code2 ∧ all_enc_ok mc_conf.target.config labs ffi_names 0 code2 ∧ asm_fetch_aux pc code1 = SOME i ∧
  bytes_in_mem p (prog_to_bytes code2) m dm dm1 ⇒
  ∃j. bytes_in_mem (p + n2w (pos_val pc 0 code2)) (line_bytes j) m dm dm1 ∧ line_ok mc_conf.target.config labs ffi_names (pos_val pc 0 code2) j ∧
      pos_val (pc + 1) 0 code2 = pos_val pc 0 code2 + LENGTH (line_bytes j) ∧ line_similar i j -/
theorem IMP_bytes_in_memory {β state α : Type} (code1 : List sec) (code2 : List sec) (mc_conf : machine_config α state β) (labs : spt (spt Nat)) (ffi_names : List ffiname) (pc : Nat) (i : line) (p : word α) (m : word α → word (Fin 8)) (dm : word α → Prop) (dm1 : word α → Prop) :
    code_similar code1 code2 ∧
        all_enc_ok (target.config (machine_config.target mc_conf)) labs ffi_names 0 code2 ∧
          asm_fetch_aux pc code1 = some i ∧ bytes_in_mem p (prog_to_bytes code2) m dm dm1 →
      ∃ j,
        bytes_in_mem (word_add p (n2w (pos_val pc 0 code2))) (line_bytes j) m dm dm1 ∧
          line_ok (target.config (machine_config.target mc_conf)) labs ffi_names (pos_val pc 0 code2) j ∧
            pos_val (pc + 1) 0 code2 = pos_val pc 0 code2 + LENGTH (line_bytes j) ∧ line_similar i j := by
  rintro ⟨hs, ha, hf, hm⟩
  obtain ⟨bs, j, tail, he, h1, h2, hr, hj⟩ :=
    prog_to_bytes_lemma mc_conf labs ffi_names code2 code1 pc i 0 ⟨hs, ha, hf⟩
  rw [he, bytes_in_mem_APPEND, bytes_in_mem_APPEND] at hm
  rw [← h1] at hj ⊢
  exact ⟨j, hm.1.2, hj, h2.symm, hr⟩

/- HOL4: code_similar s1.code code2 ∧ all_enc_ok mc_conf.target.config labs ffi_names 0 code2 ∧
  bytes_in_mem p (prog_to_bytes code2) t1.mem t1.mem_domain s1.mem_domain ∧ asm_fetch s1 = SOME (Asm (Asmi (JumpReg r1)) l n) ⇒
  bytes_in_memory (p + n2w (pos_val s1.pc 0 code2)) (mc_conf.target.config.encode (JumpReg r1)) t1.mem t1.mem_domain ∧ asm_ok (JumpReg r1) mc_conf.target.config -/
theorem IMP_bytes_in_memory_JumpReg {β state δ γ α : Type} (s1 : labSem.state α γ δ) (code2 : List sec) (mc_conf : machine_config α state β) (labs : spt (spt Nat)) (ffi_names : List ffiname) (p : word α) (t1 : asm_state α) (r1 : Nat) (l : List (word (Fin 8))) (n : Nat) :
    code_similar (labSem.state.code s1) code2 ∧
        all_enc_ok (target.config (machine_config.target mc_conf)) labs ffi_names 0 code2 ∧
          bytes_in_mem p (prog_to_bytes code2) (asm_state.mem t1) (asm_state.mem_domain t1) (labSem.state.mem_domain s1) ∧
            asm_fetch s1 = some (Asm (Asmi (JumpReg r1)) l n) →
      bytes_in_memory (word_add p (n2w (pos_val (labSem.state.pc s1) 0 code2)))
          (asm_config.encode (target.config (machine_config.target mc_conf)) (JumpReg r1)) (asm_state.mem t1)
          (asm_state.mem_domain t1) ∧
        asm_ok (JumpReg r1) (target.config (machine_config.target mc_conf)) := by
  rintro ⟨hs, ha, hm, hf⟩
  obtain ⟨j, hmem, hj, hp, hr⟩ :=
    IMP_bytes_in_memory s1.code code2 mc_conf labs ffi_names s1.pc _ p t1.mem
      t1.mem_domain s1.mem_domain ⟨hs, ha, hf, hm⟩
  cases j with
  | Label | LabAsm => simp [line_similar] at hr
  | Asm b bs len' =>
    rw [line_similar] at hr
    subst b
    simp only [line_bytes] at hmem hp
    simp only [line_ok, lab_to_target.compile_shmem] at hj
    exact ⟨Aux.M17PartI.memory_prefix hmem hj.1, hj.2.2⟩

/- HOL4: code_similar s1.code code2 ∧ all_enc_ok mc_conf.target.config labs ffi_names 0 code2 ∧
  bytes_in_mem p (prog_to_bytes code2) t1.mem t1.mem_domain s1.mem_domain ∧ asm_fetch s1 = SOME (LabAsm (Jump jtarget) l bytes n) ⇒
  ∃tt enc.
    tt = &find_pos jtarget labs − &pos_val s1.pc 0 code2 ∧ enc = mc_conf.target.config.encode (Jump tt) ∧
    bytes_in_memory (p + n2w (pos_val s1.pc 0 code2)) enc t1.mem t1.mem_domain ∧ asm_ok (Jump tt) mc_conf.target.config -/
theorem IMP_bytes_in_memory_Jump {β state ffi α : Type} (s1 : labSem.state α config ffi) (code2 : List sec) (mc_conf : machine_config α state β) (labs : spt (spt Nat)) (ffi_names : List ffiname) (p : word α) (t1 : asm_state α) (jtarget : lab) (l : Int) (bytes : List (word (Fin 8))) (n : Nat) :
    code_similar (labSem.state.code s1) code2 ∧
        all_enc_ok (target.config (machine_config.target mc_conf)) labs ffi_names 0 code2 ∧
          bytes_in_mem p (prog_to_bytes code2) (asm_state.mem t1) (asm_state.mem_domain t1) (labSem.state.mem_domain s1) ∧
            asm_fetch s1 = some (LabAsm (labLang.Jump jtarget) l bytes n) →
      ∃ tt enc,
        tt = int_of_num (find_pos jtarget labs) - int_of_num (pos_val (labSem.state.pc s1) 0 code2) ∧
          enc = asm_config.encode (target.config (machine_config.target mc_conf)) (asm.Jump tt) ∧
            bytes_in_memory (word_add p (n2w (pos_val (labSem.state.pc s1) 0 code2))) enc (asm_state.mem t1)
                (asm_state.mem_domain t1) ∧
              asm_ok (asm.Jump tt) (target.config (machine_config.target mc_conf)) := by
  rintro ⟨hs, ha, hm, hf⟩
  obtain ⟨j, hmem, hj, hp, hr⟩ :=
    IMP_bytes_in_memory s1.code code2 mc_conf labs ffi_names s1.pc _ p t1.mem
      t1.mem_domain s1.mem_domain ⟨hs, ha, hf, hm⟩
  cases j with
  | Label | Asm => simp [line_similar] at hr
  | LabAsm b w bs len' =>
    rw [line_similar] at hr
    subst b
    simp only [line_bytes] at hmem hp
    obtain ⟨l1, l2⟩ := jtarget
    cases e : lab_lookup l1 l2 labs with
    | none => simp [line_ok, lab_to_target.get_label, e] at hj
    | some t =>
      simp only [line_ok, lab_to_target.get_label, e, lab_to_target.lab_inst] at hj
      rw [Aux.M17PartI.lookup_pos (i := l1) (j := l2) (labs := labs) (t := t)
        (by unfold lab_lookup at e; cases h : sptree.lookup l1 labs <;> simpa only [h] using e)]
      exact ⟨_, _, rfl, rfl, Aux.M17PartI.memory_prefix hmem hj.1, hj.2.2⟩

/- HOL4: code_similar s1.code code2 ∧ all_enc_ok mc_conf.target.config labs ffi_names 0 code2 ∧
  bytes_in_mem p (prog_to_bytes code2) t1.mem t1.mem_domain s1.mem_domain ∧ asm_fetch s1 = SOME (LabAsm (JumpCmp cmp rr ri jtarget) l bytes n) ⇒
  ∃tt enc.
    tt = &find_pos jtarget labs − &pos_val s1.pc 0 code2 ∧ enc = mc_conf.target.config.encode (JumpCmp cmp rr ri tt) ∧
    bytes_in_memory (p + n2w (pos_val s1.pc 0 code2)) enc t1.mem t1.mem_domain ∧ asm_ok (JumpCmp cmp rr ri tt) mc_conf.target.config -/
theorem IMP_bytes_in_memory_JumpCmp {β state ffi α : Type} (s1 : labSem.state α config ffi) (code2 : List sec) (mc_conf : machine_config α state β) (labs : spt (spt Nat)) (ffi_names : List ffiname) (p : word α) (t1 : asm_state α) (cmp : asm.cmp) (rr : Nat) (ri : asm.reg_imm) (jtarget : lab) (l : Int) (bytes : List (word (Fin 8))) (n : Nat) :
    code_similar (labSem.state.code s1) code2 ∧
        all_enc_ok (target.config (machine_config.target mc_conf)) labs ffi_names 0 code2 ∧
          bytes_in_mem p (prog_to_bytes code2) (asm_state.mem t1) (asm_state.mem_domain t1) (labSem.state.mem_domain s1) ∧
            asm_fetch s1 = some (LabAsm (labLang.JumpCmp cmp rr ri jtarget) l bytes n) →
      ∃ tt enc,
        tt = int_of_num (find_pos jtarget labs) - int_of_num (pos_val (labSem.state.pc s1) 0 code2) ∧
          enc = asm_config.encode (target.config (machine_config.target mc_conf)) (asm.JumpCmp cmp rr ri tt) ∧
            bytes_in_memory (word_add p (n2w (pos_val (labSem.state.pc s1) 0 code2))) enc (asm_state.mem t1)
                (asm_state.mem_domain t1) ∧
              asm_ok (asm.JumpCmp cmp rr ri tt) (target.config (machine_config.target mc_conf)) := by
  rintro ⟨hs, ha, hm, hf⟩
  obtain ⟨j, hmem, hj, hp, hr⟩ :=
    IMP_bytes_in_memory s1.code code2 mc_conf labs ffi_names s1.pc _ p t1.mem
      t1.mem_domain s1.mem_domain ⟨hs, ha, hf, hm⟩
  cases j with
  | Label | Asm => simp [line_similar] at hr
  | LabAsm b w bs len' =>
    rw [line_similar] at hr
    subst b
    simp only [line_bytes] at hmem hp
    obtain ⟨l1, l2⟩ := jtarget
    cases e : lab_lookup l1 l2 labs with
    | none => simp [line_ok, lab_to_target.get_label, e] at hj
    | some t =>
      simp only [line_ok, lab_to_target.get_label, e, lab_to_target.lab_inst] at hj
      rw [Aux.M17PartI.lookup_pos (i := l1) (j := l2) (labs := labs) (t := t)
        (by unfold lab_lookup at e; cases h : sptree.lookup l1 labs <;> simpa only [h] using e)]
      exact ⟨_, _, rfl, rfl, Aux.M17PartI.memory_prefix hmem hj.1, hj.2.2⟩

/- HOL4: code_similar s1.code code2 ∧ all_enc_ok mc_conf.target.config labs ffi_names 0 code2 ∧
  bytes_in_mem p (prog_to_bytes code2) t1.mem t1.mem_domain s1.mem_domain ∧ asm_fetch s1 = SOME (LabAsm (JumpCmp cmp rr ri jtarget) l bytes n) ⇒
  ∃tt bytes.
    tt = &find_pos jtarget labs − &pos_val s1.pc 0 code2 ∧ enc_with_nop mc_conf.target.config.encode (JumpCmp cmp rr ri tt) bytes ∧
    bytes_in_memory (p + n2w (pos_val s1.pc 0 code2)) bytes t1.mem t1.mem_domain ∧ pos_val (s1.pc + 1) 0 code2 = pos_val s1.pc 0 code2 + LENGTH bytes ∧
    asm_ok (JumpCmp cmp rr ri tt) mc_conf.target.config -/
theorem IMP_bytes_in_memory_JumpCmp_1 {β state ffi α : Type} (s1 : labSem.state α config ffi) (code2 : List sec) (mc_conf : machine_config α state β) (labs : spt (spt Nat)) (ffi_names : List ffiname) (p : word α) (t1 : asm_state α) (cmp : asm.cmp) (rr : Nat) (ri : asm.reg_imm) (jtarget : lab) (l : Int) (bytes : List (word (Fin 8))) (n : Nat) :
    code_similar (labSem.state.code s1) code2 ∧
        all_enc_ok (target.config (machine_config.target mc_conf)) labs ffi_names 0 code2 ∧
          bytes_in_mem p (prog_to_bytes code2) (asm_state.mem t1) (asm_state.mem_domain t1) (labSem.state.mem_domain s1) ∧
            asm_fetch s1 = some (LabAsm (labLang.JumpCmp cmp rr ri jtarget) l bytes n) →
      ∃ tt bytes,
        tt = int_of_num (find_pos jtarget labs) - int_of_num (pos_val (labSem.state.pc s1) 0 code2) ∧
          enc_with_nop (asm_config.encode (target.config (machine_config.target mc_conf))) (asm.JumpCmp cmp rr ri tt)
              bytes ∧
            bytes_in_memory (word_add p (n2w (pos_val (labSem.state.pc s1) 0 code2))) bytes (asm_state.mem t1)
                (asm_state.mem_domain t1) ∧
              pos_val (labSem.state.pc s1 + 1) 0 code2 = pos_val (labSem.state.pc s1) 0 code2 + LENGTH bytes ∧
                asm_ok (asm.JumpCmp cmp rr ri tt) (target.config (machine_config.target mc_conf)) := by
  rintro ⟨hs, ha, hm, hf⟩
  obtain ⟨j, hmem, hj, hp, hr⟩ :=
    IMP_bytes_in_memory s1.code code2 mc_conf labs ffi_names s1.pc _ p t1.mem
      t1.mem_domain s1.mem_domain ⟨hs, ha, hf, hm⟩
  cases j with
  | Label | Asm => simp [line_similar] at hr
  | LabAsm b w bs len' =>
    rw [line_similar] at hr
    subst b
    simp only [line_bytes] at hmem hp
    obtain ⟨l1, l2⟩ := jtarget
    cases e : lab_lookup l1 l2 labs with
    | none => simp [line_ok, lab_to_target.get_label, e] at hj
    | some t =>
      simp only [line_ok, lab_to_target.get_label, e, lab_to_target.lab_inst] at hj
      rw [Aux.M17PartI.lookup_pos (i := l1) (j := l2) (labs := labs) (t := t)
        (by unfold lab_lookup at e; cases h : sptree.lookup l1 labs <;> simpa only [h] using e)]
      exact ⟨_, bs, rfl, hj.1, Aux.M17PartI.memory hmem, hp, hj.2.2⟩

/- HOL4: code_similar s1.code code2 ∧ all_enc_ok mc_conf.target.config labs ffi_names 0 code2 ∧
  bytes_in_mem p (prog_to_bytes code2) t1.mem t1.mem_domain s1.mem_domain ∧ asm_fetch s1 = SOME (LabAsm (Call ww) l bytes n) ⇒
  F -/
theorem IMP_bytes_in_memory_Call {β state ffi α : Type} (s1 : labSem.state α config ffi) (code2 : List sec) (mc_conf : machine_config α state β) (labs : spt (spt Nat)) (ffi_names : List ffiname) (p : word α) (t1 : asm_state α) (ww : lab) (l : Int) (bytes : List (word (Fin 8))) (n : Nat) :
    code_similar (labSem.state.code s1) code2 ∧
        all_enc_ok (target.config (machine_config.target mc_conf)) labs ffi_names 0 code2 ∧
          bytes_in_mem p (prog_to_bytes code2) (asm_state.mem t1) (asm_state.mem_domain t1) (labSem.state.mem_domain s1) ∧
            asm_fetch s1 = some (LabAsm (labLang.Call ww) l bytes n) →
      False := by
  rintro ⟨hs, ha, hm, hf⟩
  obtain ⟨j, hmem, hj, hp, hr⟩ :=
    IMP_bytes_in_memory s1.code code2 mc_conf labs ffi_names s1.pc _ p t1.mem
      t1.mem_domain s1.mem_domain ⟨hs, ha, hf, hm⟩
  cases j with
  | Label | Asm => simp [line_similar] at hr
  | LabAsm b w bs len' =>
    rw [line_similar] at hr
    subst b
    exact hj

/- HOL4: code_similar s1.code code2 ∧ all_enc_ok mc_conf.target.config labs ffi_names 0 code2 ∧
  bytes_in_mem p (prog_to_bytes code2) t1.mem t1.mem_domain s1.mem_domain ∧ asm_fetch s1 = SOME (LabAsm (LocValue reg (Lab l1 l2)) l bytes n) ⇒
  ∃tt bytes.
    tt = &find_pos (Lab l1 l2) labs − &pos_val s1.pc 0 code2 ∧ enc_with_nop mc_conf.target.config.encode (Loc reg tt) bytes ∧
    bytes_in_memory (p + n2w (pos_val s1.pc 0 code2)) bytes t1.mem t1.mem_domain ∧ pos_val (s1.pc + 1) 0 code2 = pos_val s1.pc 0 code2 + LENGTH bytes ∧
    asm_ok (Loc reg tt) mc_conf.target.config -/
theorem IMP_bytes_in_memory_LocValue {β state ffi α : Type} (s1 : labSem.state α config ffi) (code2 : List sec) (mc_conf : machine_config α state β) (labs : spt (spt Nat)) (ffi_names : List ffiname) (p : word α) (t1 : asm_state α) (reg : Nat) (l1 : Nat) (l2 : Nat) (l : Int) (bytes : List (word (Fin 8))) (n : Nat) :
    code_similar (labSem.state.code s1) code2 ∧
        all_enc_ok (target.config (machine_config.target mc_conf)) labs ffi_names 0 code2 ∧
          bytes_in_mem p (prog_to_bytes code2) (asm_state.mem t1) (asm_state.mem_domain t1) (labSem.state.mem_domain s1) ∧
            asm_fetch s1 = some (LabAsm (LocValue reg (Lab l1 l2)) l bytes n) →
      ∃ tt bytes,
        tt = int_of_num (find_pos (Lab l1 l2) labs) - int_of_num (pos_val (labSem.state.pc s1) 0 code2) ∧
          enc_with_nop (asm_config.encode (target.config (machine_config.target mc_conf))) (asm.Loc reg tt) bytes ∧
            bytes_in_memory (word_add p (n2w (pos_val (labSem.state.pc s1) 0 code2))) bytes (asm_state.mem t1)
                (asm_state.mem_domain t1) ∧
              pos_val (labSem.state.pc s1 + 1) 0 code2 = pos_val (labSem.state.pc s1) 0 code2 + LENGTH bytes ∧
                asm_ok (asm.Loc reg tt) (target.config (machine_config.target mc_conf)) := by
  rintro ⟨hs, ha, hm, hf⟩
  obtain ⟨j, hmem, hj, hp, hr⟩ :=
    IMP_bytes_in_memory s1.code code2 mc_conf labs ffi_names s1.pc _ p t1.mem
      t1.mem_domain s1.mem_domain ⟨hs, ha, hf, hm⟩
  cases j with
  | Label | Asm => simp [line_similar] at hr
  | LabAsm b w bs len' =>
    rw [line_similar] at hr
    subst b
    simp only [line_bytes] at hmem hp
    cases e : lab_lookup l1 l2 labs with
    | none => simp [line_ok, lab_to_target.get_label, e] at hj
    | some t =>
      simp only [line_ok, lab_to_target.get_label, e, lab_to_target.lab_inst] at hj
      rw [Aux.M17PartI.lookup_pos (i := l1) (j := l2) (labs := labs) (t := t)
        (by unfold lab_lookup at e; cases h : sptree.lookup l1 labs <;> simpa only [h] using e)]
      exact ⟨_, bs, rfl, hj.1, Aux.M17PartI.memory hmem, hp, hj.2.2⟩

/- HOL4: code_similar s1.code code2 ∧ all_enc_ok mc_conf.target.config labs ffi_names 0 code2 ∧
  bytes_in_mem p (prog_to_bytes code2) t1.mem t1.mem_domain s1.mem_domain ∧ asm_fetch s1 = SOME (Asm (Asmi (Inst i)) bytes len) ⇒
  ∃bytes.
    enc_with_nop mc_conf.target.config.encode (Inst i) bytes ∧ bytes_in_memory (p + n2w (pos_val s1.pc 0 code2)) bytes t1.mem t1.mem_domain ∧
    bytes_in_mem (p + n2w (pos_val s1.pc 0 code2)) bytes t1.mem t1.mem_domain s1.mem_domain ∧
    pos_val (s1.pc + 1) 0 code2 = pos_val s1.pc 0 code2 + LENGTH bytes ∧ asm_ok (Inst i) mc_conf.target.config -/
theorem IMP_bytes_in_memory_Inst {β state ffi α : Type} (s1 : labSem.state α config ffi) (code2 : List sec) (mc_conf : machine_config α state β) (labs : spt (spt Nat)) (ffi_names : List ffiname) (p : word α) (t1 : asm_state α) (i : asm.inst) (bytes : List (word (Fin 8))) (len : Nat) :
    code_similar (labSem.state.code s1) code2 ∧
        all_enc_ok (target.config (machine_config.target mc_conf)) labs ffi_names 0 code2 ∧
          bytes_in_mem p (prog_to_bytes code2) (asm_state.mem t1) (asm_state.mem_domain t1) (labSem.state.mem_domain s1) ∧
            asm_fetch s1 = some (Asm (Asmi (Inst i)) bytes len) →
      ∃ bytes,
        enc_with_nop (asm_config.encode (target.config (machine_config.target mc_conf))) (Inst i) bytes ∧
          bytes_in_memory (word_add p (n2w (pos_val (labSem.state.pc s1) 0 code2))) bytes (asm_state.mem t1)
              (asm_state.mem_domain t1) ∧
            bytes_in_mem (word_add p (n2w (pos_val (labSem.state.pc s1) 0 code2))) bytes (asm_state.mem t1)
                (asm_state.mem_domain t1) (labSem.state.mem_domain s1) ∧
              pos_val (labSem.state.pc s1 + 1) 0 code2 = pos_val (labSem.state.pc s1) 0 code2 + LENGTH bytes ∧
                asm_ok (Inst i) (target.config (machine_config.target mc_conf)) := by
  rintro ⟨hs, ha, hm, hf⟩
  obtain ⟨j, hmem, hj, hp, hr⟩ :=
    IMP_bytes_in_memory s1.code code2 mc_conf labs ffi_names s1.pc _ p t1.mem
      t1.mem_domain s1.mem_domain ⟨hs, ha, hf, hm⟩
  cases j with
  | Label | LabAsm => simp [line_similar] at hr
  | Asm b bs len' =>
    rw [line_similar] at hr
    subst b
    simp only [line_bytes] at hmem hp
    simp only [line_ok, lab_to_target.compile_shmem] at hj
    exact ⟨bs, hj.1, Aux.M17PartI.memory hmem, hmem, hp, hj.2.2⟩

/- HOL4: code_similar s1.code code2 ∧ all_enc_ok mc_conf.target.config labs ffi_names 0 code2 ∧
  bytes_in_mem p (prog_to_bytes code2) t1.mem t1.mem_domain s1.mem_domain ∧ asm_fetch s1 = SOME (LabAsm (CallFFI name) l bytes n) ⇒
  ∃tt enc.
    tt = -&(pos_val s1.pc 0 code2 + (3 + get_ffi_index ffi_names (ExtCall name)) * ffi_offset) ∧ enc = mc_conf.target.config.encode (Jump tt) ∧
    bytes_in_memory (p + n2w (pos_val s1.pc 0 code2)) enc t1.mem t1.mem_domain ∧ asm_ok (Jump tt) mc_conf.target.config -/
theorem IMP_bytes_in_memory_CallFFI {β state ffi α : Type} (s1 : labSem.state α config ffi) (code2 : List sec) (mc_conf : machine_config α state β) (labs : spt (spt Nat)) (ffi_names : List ffiname) (p : word α) (t1 : asm_state α) (name : mlstring) (l : Int) (bytes : List (word (Fin 8))) (n : Nat) :
    code_similar (labSem.state.code s1) code2 ∧
        all_enc_ok (target.config (machine_config.target mc_conf)) labs ffi_names 0 code2 ∧
          bytes_in_mem p (prog_to_bytes code2) (asm_state.mem t1) (asm_state.mem_domain t1) (labSem.state.mem_domain s1) ∧
            asm_fetch s1 = some (LabAsm (CallFFI name) l bytes n) →
      ∃ tt enc,
        tt =
            -int_of_num
                (pos_val (labSem.state.pc s1) 0 code2 + (3 + get_ffi_index ffi_names (ExtCall name)) * ffi_offset) ∧
          enc = asm_config.encode (target.config (machine_config.target mc_conf)) (asm.Jump tt) ∧
            bytes_in_memory (word_add p (n2w (pos_val (labSem.state.pc s1) 0 code2))) enc (asm_state.mem t1)
                (asm_state.mem_domain t1) ∧
              asm_ok (asm.Jump tt) (target.config (machine_config.target mc_conf)) := by
  rintro ⟨hs, ha, hm, hf⟩
  obtain ⟨j, hmem, hj, hp, hr⟩ :=
    IMP_bytes_in_memory s1.code code2 mc_conf labs ffi_names s1.pc _ p t1.mem
      t1.mem_domain s1.mem_domain ⟨hs, ha, hf, hm⟩
  cases j with
  | Label | Asm => simp [line_similar] at hr
  | LabAsm b w bs len' =>
    rw [line_similar] at hr
    subst b
    simp only [line_bytes] at hmem hp
    simp only [line_ok] at hj
    exact ⟨_, _, rfl, rfl, Aux.M17PartI.memory_prefix hmem hj.1, hj.2.2⟩

/- HOL4: code_similar s1.code code2 ∧ all_enc_ok mc_conf.target.config labs ffi_names 0 code2 ∧
  bytes_in_mem p (prog_to_bytes code2) t1.mem t1.mem_domain s1.mem_domain ∧ asm_fetch s1 = SOME (LabAsm Halt l bytes n) ⇒
  ∃tt enc.
    tt = -&(pos_val s1.pc 0 code2 + ffi_offset) ∧ enc = mc_conf.target.config.encode (Jump tt) ∧
    bytes_in_memory (p + n2w (pos_val s1.pc 0 code2)) enc t1.mem t1.mem_domain ∧ asm_ok (Jump tt) mc_conf.target.config -/
theorem IMP_bytes_in_memory_Halt {β state ffi α : Type} (s1 : labSem.state α config ffi) (code2 : List sec) (mc_conf : machine_config α state β) (labs : spt (spt Nat)) (ffi_names : List ffiname) (p : word α) (t1 : asm_state α) (l : Int) (bytes : List (word (Fin 8))) (n : Nat) :
    code_similar (labSem.state.code s1) code2 ∧
        all_enc_ok (target.config (machine_config.target mc_conf)) labs ffi_names 0 code2 ∧
          bytes_in_mem p (prog_to_bytes code2) (asm_state.mem t1) (asm_state.mem_domain t1) (labSem.state.mem_domain s1) ∧
            asm_fetch s1 = some (LabAsm Halt l bytes n) →
      ∃ tt enc,
        tt = -int_of_num (pos_val (labSem.state.pc s1) 0 code2 + ffi_offset) ∧
          enc = asm_config.encode (target.config (machine_config.target mc_conf)) (asm.Jump tt) ∧
            bytes_in_memory (word_add p (n2w (pos_val (labSem.state.pc s1) 0 code2))) enc (asm_state.mem t1)
                (asm_state.mem_domain t1) ∧
              asm_ok (asm.Jump tt) (target.config (machine_config.target mc_conf)) := by
  rintro ⟨hs, ha, hm, hf⟩
  obtain ⟨j, hmem, hj, hp, hr⟩ :=
    IMP_bytes_in_memory s1.code code2 mc_conf labs ffi_names s1.pc _ p t1.mem
      t1.mem_domain s1.mem_domain ⟨hs, ha, hf, hm⟩
  cases j with
  | Label | Asm => simp [line_similar] at hr
  | LabAsm b w bs len' =>
    rw [line_similar] at hr
    subst b
    simp only [line_bytes] at hmem hp
    simp only [line_ok] at hj
    exact ⟨_, _, rfl, rfl, Aux.M17PartI.memory_prefix hmem hj.1, hj.2.2⟩

/- HOL4: code_similar s1.code code2 ∧ all_enc_ok mc_conf.target.config labs ffi_names 0 code2 ∧
  bytes_in_mem p (prog_to_bytes code2) t1.mem t1.mem_domain s1.mem_domain ∧ asm_fetch s1 = SOME (LabAsm Install c l n) ⇒
  ∃tt enc.
    tt = -&(pos_val s1.pc 0 code2 + 2 * ffi_offset) ∧ enc = mc_conf.target.config.encode (Jump tt) ∧
    bytes_in_memory (p + n2w (pos_val s1.pc 0 code2)) enc t1.mem t1.mem_domain ∧ asm_ok (Jump tt) mc_conf.target.config -/
theorem IMP_bytes_in_memory_Install {β state ffi α : Type} (s1 : labSem.state α config ffi) (code2 : List sec) (mc_conf : machine_config α state β) (labs : spt (spt Nat)) (ffi_names : List ffiname) (p : word α) (t1 : asm_state α) (c : Int) (l : List (word (Fin 8))) (n : Nat) :
    code_similar (labSem.state.code s1) code2 ∧
        all_enc_ok (target.config (machine_config.target mc_conf)) labs ffi_names 0 code2 ∧
          bytes_in_mem p (prog_to_bytes code2) (asm_state.mem t1) (asm_state.mem_domain t1) (labSem.state.mem_domain s1) ∧
            asm_fetch s1 = some (LabAsm Install c l n) →
      ∃ tt enc,
        tt = -int_of_num (pos_val (labSem.state.pc s1) 0 code2 + 2 * ffi_offset) ∧
          enc = asm_config.encode (target.config (machine_config.target mc_conf)) (asm.Jump tt) ∧
            bytes_in_memory (word_add p (n2w (pos_val (labSem.state.pc s1) 0 code2))) enc (asm_state.mem t1)
                (asm_state.mem_domain t1) ∧
              asm_ok (asm.Jump tt) (target.config (machine_config.target mc_conf)) := by
  rintro ⟨hs, ha, hm, hf⟩
  obtain ⟨j, hmem, hj, hp, hr⟩ :=
    IMP_bytes_in_memory s1.code code2 mc_conf labs ffi_names s1.pc _ p t1.mem
      t1.mem_domain s1.mem_domain ⟨hs, ha, hf, hm⟩
  cases j with
  | Label | Asm => simp [line_similar] at hr
  | LabAsm b w bs len' =>
    rw [line_similar] at hr
    subst b
    simp only [line_bytes] at hmem hp
    simp only [line_ok] at hj
    exact ⟨_, _, rfl, rfl, Aux.M17PartI.memory_prefix hmem hj.1, hj.2.2⟩

/- HOL4: ∀pc n code2.
    all_enc_ok c labs ffis n code2 ∧ asm_fetch_aux pc code2 = SOME line ⇒ line_ok c labs ffis (pos_val pc n code2) line -/
theorem all_enc_ok_asm_fetch_aux_IMP_line_ok (c : asm_config) (labs : spt (spt Nat)) (ffis : List ffiname) (line : labLang.line) (pc : Nat) (n : Nat) (code2 : List sec) :
    all_enc_ok c labs ffis n code2 ∧ asm_fetch_aux pc code2 = some line → line_ok c labs ffis (pos_val pc n code2) line := by
  rintro ⟨ha, hf⟩
  obtain ⟨_, _, _, _, _, h⟩ :=
    Aux.M17PartI.fetch_split
      (line_ok c labs ffis) (all_enc_ok c labs ffis) pos_val
      (by intro n k md xs h; rw [all_enc_ok] at h; exact h.2)
      (by intro n k y ys md xs; rw [all_enc_ok]; exact id)
      (by intro n i j l h; rw [line_ok] at h; exact h.2)
      (by intros; rw [pos_val]) (by intros; rw [pos_val]) (by intros; rw [pos_val])
      pc n code2 line ha hf
  exact h

/- HOL4: ∀pc code1 code2. code_similar code1 code2 ⇒ OPTREL line_similar (asm_fetch_aux pc code1) (asm_fetch_aux pc code2) -/
theorem code_similar_IMP_asm_fetch_aux_line_similar (pc : Nat) (code1 : List sec) (code2 : List sec) :
    code_similar code1 code2 → OPTREL line_similar (asm_fetch_aux pc code1) (asm_fetch_aux pc code2) := by
  intro hs
  exact Aux.M17PartI.fetch_pair line_similar code_similar
    (by intro x y h; cases x <;> cases y <;> simp_all only [line_similar, is_Label])
    (by intros; simp [code_similar]) (by intros; simp [code_similar])
    (by intros; rw [code_similar]) pc code1 code2 hs

/- HOL4: ∀pc n code2 line.
    asm_fetch_aux pc code2 = SOME line ∧ all_enc_ok conf labs ffi_names n code2 ∧
    pos_val (pc + 1) n code2 = LENGTH bytes' + pos_val pc n code2 ⇒
    LENGTH (line_bytes line) = LENGTH bytes' -/
theorem asm_fetch_aux_pos_val_LENGTH_EQ (conf : asm_config) (labs : spt (spt Nat)) (ffi_names : List ffiname) (bytes' : List (word (Fin 8))) (pc : Nat) (n : Nat) (code2 : List sec) (line : labLang.line) :
    asm_fetch_aux pc code2 = some line ∧
        all_enc_ok conf labs ffi_names n code2 ∧ pos_val (pc + 1) n code2 = LENGTH bytes' + pos_val pc n code2 →
      LENGTH (line_bytes line) = LENGTH bytes' := by
  rintro ⟨hf, ha, he⟩
  obtain ⟨bs, _, _, h1, h2, _⟩ :=
    Aux.M17PartI.fetch_split
      (line_ok conf labs ffi_names) (all_enc_ok conf labs ffi_names) pos_val
      (by intro n k md xs h; rw [all_enc_ok] at h; exact h.2)
      (by intro n k y ys md xs; rw [all_enc_ok]; exact id)
      (by intro n i j l h; rw [line_ok] at h; exact h.2)
      (by intros; rw [pos_val]) (by intros; rw [pos_val]) (by intros; rw [pos_val])
      pc n code2 line ha hf
  omega

/- HOL4: asm_fetch_aux s1.pc s1.code = SOME (Asm (ShareMem mop r ad) l n) ∧ code_similar s1.code code2 ∧
  all_enc_ok mc_conf.target.config labs ffi_names 0 code2 ∧
  bytes_in_mem p (prog_to_bytes code2) t1.mem t1.mem_domain s1.mem_domain ⇒
  ∃bytes.
    asm_fetch_aux s1.pc code2 = SOME (Asm (ShareMem mop r ad) bytes (LENGTH bytes)) ∧
    enc_with_nop mc_conf.target.config.encode (Inst (Mem mop r ad)) bytes ∧
    bytes_in_memory (p + n2w (pos_val s1.pc 0 code2)) bytes t1.mem t1.mem_domain ∧
    bytes_in_mem (p + n2w (pos_val s1.pc 0 code2)) bytes t1.mem t1.mem_domain s1.mem_domain ∧
    pos_val (s1.pc + 1) 0 code2 = pos_val s1.pc 0 code2 + LENGTH bytes ∧
    asm_ok (Inst (Mem mop r ad)) mc_conf.target.config -/
theorem IMP_bytes_in_memory_ShareMem {α β ffi state : Type} (s1 : labSem.state α config ffi) (mop : memop) (r : Nat) (ad : addr) (l : List (word (Fin 8))) (n : Nat) (code2 : List sec) (mc_conf : machine_config α state β) (labs : spt (spt Nat)) (ffi_names : List ffiname) (p : word α) (t1 : asm_state α) :
    asm_fetch_aux (labSem.state.pc s1) (labSem.state.code s1) = some (Asm (ShareMem mop r ad) l n) ∧
        code_similar (labSem.state.code s1) code2 ∧
          all_enc_ok (target.config (machine_config.target mc_conf)) labs ffi_names 0 code2 ∧
            bytes_in_mem p (prog_to_bytes code2) (asm_state.mem t1) (asm_state.mem_domain t1)
              (labSem.state.mem_domain s1) →
      ∃ bytes,
        asm_fetch_aux (labSem.state.pc s1) code2 = some (Asm (ShareMem mop r ad) bytes (LENGTH bytes)) ∧
          enc_with_nop (asm_config.encode (target.config (machine_config.target mc_conf))) (Inst (Mem mop r ad)) bytes ∧
            bytes_in_memory (word_add p (n2w (pos_val (labSem.state.pc s1) 0 code2))) bytes (asm_state.mem t1)
                (asm_state.mem_domain t1) ∧
              bytes_in_mem (word_add p (n2w (pos_val (labSem.state.pc s1) 0 code2))) bytes (asm_state.mem t1)
                  (asm_state.mem_domain t1) (labSem.state.mem_domain s1) ∧
                pos_val (labSem.state.pc s1 + 1) 0 code2 = pos_val (labSem.state.pc s1) 0 code2 + LENGTH bytes ∧
                  asm_ok (Inst (Mem mop r ad)) (target.config (machine_config.target mc_conf)) := by
  rintro ⟨hf, hs, ha, hm⟩
  have rel := code_similar_IMP_asm_fetch_aux_line_similar s1.pc s1.code code2 hs
  rw [hf] at rel
  cases e : asm_fetch_aux s1.pc code2 with
  | none => simp [e, OPTREL] at rel
  | some j =>
    rw [e, OPTREL] at rel
    obtain ⟨bs, tail, he, h1, h2, hj⟩ :=
      Aux.M17PartI.fetch_split
      (line_ok mc_conf.target.config labs ffi_names) (all_enc_ok mc_conf.target.config labs ffi_names) pos_val
      (by intro n k md xs h; rw [all_enc_ok] at h; exact h.2)
      (by intro n k y ys md xs; rw [all_enc_ok]; exact id)
      (by intro n i j l h; rw [line_ok] at h; exact h.2)
      (by intros; rw [pos_val]) (by intros; rw [pos_val]) (by intros; rw [pos_val])
      s1.pc 0 code2 j ha e
    rw [he, bytes_in_mem_APPEND, bytes_in_mem_APPEND] at hm
    cases j with
    | Label | LabAsm => simp [line_similar] at rel
    | Asm b bytes len =>
      rw [line_similar] at rel
      subst b
      simp only [line_ok, lab_to_target.compile_shmem] at hj
      obtain ⟨enc, hl, ok⟩ := hj
      subst len
      simp only [line_bytes, Nat.add_zero] at h1 h2 hm
      rw [← h1]
      exact ⟨bytes, rfl, enc, Aux.M17PartI.memory hm.1.2, hm.1.2, h2.symm, ok⟩

/- HOL4: ∀xs a. (∀a. a ∉ dm1 ⇒ m a = m1 a) ⇒ bytes_in_mem a xs m dm dm1 ⇒ bytes_in_memory a xs m1 dm -/
theorem bytes_in_mem_IMP_memory {α : Type} (dm1 : word α → Prop) (m : word α → word (Fin 8)) (m1 : word α → word (Fin 8)) (dm : word α → Prop) (xs : List (word (Fin 8))) (a : word α) :
    (∀ (a : word α), ¬IN a dm1 → m a = m1 a) → bytes_in_mem a xs m dm dm1 → bytes_in_memory a xs m1 dm := by
  intro h
  induction xs generalizing a with
  | nil => simp [bytes_in_memory]
  | cons x xs ih =>
    rintro ⟨ha, hk, hx, ht⟩
    exact ⟨(h a hk).symm.trans hx, ha, ih _ ht⟩

/- HOL4: ∀n a x.
    state_rel (mc_conf,code2,labs,p) s1 t1 ms1 ∧ read_bytearray a n (mem_load_byte_aux s1.mem s1.mem_domain s1.be) = SOME x ⇒
    read_bytearray a n (λa. if a ∈ mc_conf.prog_addresses then SOME (t1.mem a) else NONE) = SOME x -/
theorem read_bytearray_state_rel {δ γ β α : Type} (mc_conf : machine_config α β γ) (code2 : List sec) (labs : spt (spt Nat)) (p : word α) (s1 : state α config δ) (t1 : asm_state α) (ms1 : β) (n : Nat) (a : word α) (x : List (word (Fin 8))) :
    state_rel (mc_conf, code2, labs, p) s1 t1 ms1 ∧
        read_bytearray a n (mem_load_byte_aux (state.mem s1) (state.mem_domain s1) (state.be s1)) = some x →
      (read_bytearray a n fun a =>
          if IN a (machine_config.prog_addresses mc_conf) then some (asm_state.mem t1 a) else none) =
        some x := by
  rintro ⟨hs, hr⟩
  have dom : mc_conf.prog_addresses = t1.mem_domain := hs.2.2.1
  have mem : ∀ a, IN (byte_align a) s1.mem_domain →
      IN a t1.mem_domain ∧ IN a s1.mem_domain ∧
      word_loc_val_byte p labs s1.mem a s1.be = some (t1.mem a) := by
    unfold state_rel at hs
    repeat' first | exact hs.1 | rcases hs with ⟨_, hs⟩
  clear hs
  induction n generalizing a x with
  | zero => simpa only [read_bytearray] using hr
  | succ n ih =>
    obtain ⟨w, ys, hw, hd, ht, rfl⟩ := Aux.M17PartI.read_cons hr
    obtain ⟨ha, _, hb⟩ := mem a hd
    simp only [word_loc_val_byte, hw, word_loc_val, Option.some.injEq] at hb
    have hp : IN a mc_conf.prog_addresses := dom.symm ▸ ha
    rw [read_bytearray, if_pos hp]
    simp only [ih _ _ ht, hb]

/- HOL4: asm_fetch s1 = SOME (LabAsm (CallFFI index) l bytes n) ⇒ has_io_name index s1.code -/
theorem IMP_has_io_name {γ β α : Type} (s1 : state α β γ) (index : mlstring) (l : Int) (bytes : List (word (Fin 8))) (n : Nat) :
    asm_fetch s1 = some (LabAsm (CallFFI index) l bytes n) → has_io_name index (state.code s1) := by
  unfold asm_fetch
  generalize s1.pc = pc
  generalize s1.code = code
  induction code using Aux.M17PartI.sections generalizing pc with
  | nil => simp [asm_fetch_aux]
  | empty k md xs ih =>
    rw [asm_fetch_aux, has_io_name]
    exact ih pc
  | step k y ys md xs ih =>
    cases y with
    | Label => simpa [asm_fetch_aux, is_Label, has_io_name] using ih pc
    | Asm =>
      cases pc with
      | zero => simp [asm_fetch_aux, is_Label]
      | succ pc => simpa [asm_fetch_aux, is_Label, has_io_name] using ih pc
    | LabAsm b w bs len =>
      cases pc with
      | zero =>
        simp only [asm_fetch_aux, is_Label, if_false, if_true]
        intro h
        cases h
        simp [has_io_name]
      | succ pc =>
        simp only [asm_fetch_aux, is_Label, if_false, Nat.succ_ne_zero, Nat.succ_sub_one]
        intro h
        have ht := ih pc h
        cases b <;> simp [has_io_name, ht]

/- HOL4: ∀xs p. (∀a. a ∉ k ⇒ m1 a = m2 a) ⇒ bytes_in_mem p xs m1 d k ⇒ bytes_in_mem p xs m2 d k -/
theorem bytes_in_mem_asm_write_bytearray_lemma {β α : Type} (k : word β → Prop) (m1 : word β → α) (m2 : word β → α) (d : word β → Prop) (xs : List α) (p : word β) :
    (∀ (a : word β), ¬IN a k → m1 a = m2 a) → bytes_in_mem p xs m1 d k → bytes_in_mem p xs m2 d k := by
  intro h
  induction xs generalizing p with
  | nil => simp [bytes_in_mem]
  | cons x xs ih =>
    rintro ⟨ha, hk, hx, ht⟩
    exact ⟨ha, hk, (h p hk).symm.trans hx, ih _ ht⟩

/- HOL4: (∀a. byte_align a ∈ s1.mem_domain ⇒ a ∈ s1.mem_domain) ∧ read_bytearray c1 (LENGTH new_bytes) (mem_load_byte_aux s1.mem s1.mem_domain s1.be) = SOME x ⇒
  bytes_in_mem p xs t1.mem t1.mem_domain s1.mem_domain ⇒
  bytes_in_mem p xs (asm_write_bytearray c1 new_bytes t1.mem) t1.mem_domain s1.mem_domain -/
theorem bytes_in_mem_asm_write_bytearray {γ β α : Type} (s1 : state α β γ) (c1 : word α) (new_bytes : List (word (Fin 8))) (x : List (word (Fin 8))) (p : word α) (xs : List (word (Fin 8))) (t1 : asm_state α) :
    (∀ (a : word α), IN (byte_align a) (state.mem_domain s1) → IN a (state.mem_domain s1)) ∧
        read_bytearray c1 (LENGTH new_bytes) (mem_load_byte_aux (state.mem s1) (state.mem_domain s1) (state.be s1)) =
          some x →
      bytes_in_mem p xs (asm_state.mem t1) (asm_state.mem_domain t1) (state.mem_domain s1) →
        bytes_in_mem p xs (asm_write_bytearray c1 new_bytes (asm_state.mem t1)) (asm_state.mem_domain t1)
          (state.mem_domain s1) := by
  rintro ⟨hd, hr⟩
  apply bytes_in_mem_asm_write_bytearray_lemma
  intro a ha
  induction new_bytes generalizing c1 x with
  | nil => rfl
  | cons b bs ih =>
    obtain ⟨w, ys, hw, hc, ht, _⟩ := Aux.M17PartI.read_cons hr
    have ne : c1 ≠ a := fun e => ha (e ▸ hd c1 hc)
    rw [asm_write_bytearray, UPDATE, if_neg ne]
    exact ih _ _ ht

/- HOL4: ∀xs c1 s1 a c. s1.mem a = Word c ⇒ write_bytearray c1 xs s1.mem s1.mem_domain s1.be a ≠ Loc n n0 -/
theorem write_bytearray_NOT_Loc {γ β α : Type} (n : Nat) (n0 : Nat) (xs : List (word (Fin 8))) (c1 : word α) (s1 : state α β γ) (a : word α) (c : word α) :
    state.mem s1 a = Word c →
      ¬write_bytearray c1 xs (state.mem s1) (state.mem_domain s1) (state.be s1) a = wordSem.Loc n n0 := by
  intro h
  obtain ⟨w, hw⟩ := Aux.M17PartI.write_word c1 xs s1.mem s1.mem_domain s1.be a c h
  rw [hw]
  exact nofun

/- HOL4: byte_align a ∈ s1.mem_domain ∧ good_dimindex (:α) ∧ a ∈ t1.mem_domain ∧ a ∈ s1.mem_domain ∧ (s1.be ⇔ mc_conf.target.config.big_endian) ∧
  read_bytearray c1 (LENGTH new_bytes) (mem_load_byte_aux s1.mem s1.mem_domain s1.be) = SOME x ∧
  word_loc_val_byte p labs s1.mem a mc_conf.target.config.big_endian = SOME (t1.mem a) ⇒
  word_loc_val_byte p labs (write_bytearray c1 new_bytes s1.mem s1.mem_domain s1.be) a mc_conf.target.config.big_endian =
  SOME (asm_write_bytearray c1 new_bytes t1.mem a) -/
theorem CallFFI_bytearray_lemma {φ ε δ γ β α : Type} (a : word α) (s1 : state α β γ) (t1 : asm_state α) (mc_conf : machine_config δ ε φ) (c1 : word α) (new_bytes : List (word (Fin 8))) (x : List (word (Fin 8))) (p : word α) (labs : spt (spt Nat)) :
    IN (byte_align a) (state.mem_domain s1) ∧
        good_dimindex α ∧
          IN a (asm_state.mem_domain t1) ∧
            IN a (state.mem_domain s1) ∧
              state.be s1 = asm_config.big_endian (target.config (machine_config.target mc_conf)) ∧
                read_bytearray c1 (LENGTH new_bytes)
                      (mem_load_byte_aux (state.mem s1) (state.mem_domain s1) (state.be s1)) =
                    some x ∧
                  word_loc_val_byte p labs (state.mem s1) a
                      (asm_config.big_endian (target.config (machine_config.target mc_conf))) =
                    some (asm_state.mem t1 a) →
      word_loc_val_byte p labs (write_bytearray c1 new_bytes (state.mem s1) (state.mem_domain s1) (state.be s1)) a
          (asm_config.big_endian (target.config (machine_config.target mc_conf))) =
        some (asm_write_bytearray c1 new_bytes (asm_state.mem t1) a) := by
  rintro ⟨_, hg, _, _, hbe, hr, hm⟩
  rw [← hbe] at hm ⊢
  induction new_bytes generalizing c1 x with
  | nil => exact hm
  | cons b bs ih =>
    obtain ⟨w, ys, hw, hc, ht, _⟩ := Aux.M17PartI.read_cons hr
    have tail := ih _ _ ht
    obtain ⟨v, hv⟩ := Aux.M17PartI.write_word (c1+1) bs s1.mem s1.mem_domain s1.be
      (byte_align c1) w hw
    rw [write_bytearray, wordSem.mem_store_byte_aux, hv, asm_write_bytearray]
    simp only [hc, if_true]
    by_cases same : c1 = a
    · subst c1
      simp only [word_loc_val_byte, UPDATE, if_true, word_loc_val,
        misc.good_dimindex_get_byte_set_byte _ _ _ _ hg]
    · by_cases align : byte_align c1 = byte_align a
      · rw [align] at hv
        simp only [word_loc_val_byte, hv, word_loc_val] at tail
        simpa only [word_loc_val_byte, UPDATE, align, if_true, same, if_false, word_loc_val,
          misc.get_byte_set_byte_diff a c1 b v s1.be ⟨hg, Ne.symm same, align.symm⟩] using tail
      · simpa only [word_loc_val_byte, UPDATE, align, same, if_false] using tail

/- HOL4: ∀m n k l j. m < l ∧ n < k ∧ j ≤ k ⇒ m * j + n < l * k -/
theorem MULT_ADD_LESS_MULT (m : Nat) (n : Nat) (k : Nat) (l : Nat) (j : Nat) :
    m < l ∧ n < k ∧ j ≤ k → m * j + n < l * k := by
  rintro ⟨hm, hn, hj⟩
  calc
    m * j + n < m * k + k := Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_left m hj) hn
    _ = (m+1) * k := (Nat.succ_mul m k).symm
    _ ≤ _ := Nat.mul_le_mul_right k hm

/- HOL4: aligned k x ∧ k ≤ dimindex (:α) ⇒ w2n x + (2 ** k − 1) < dimword (:α) -/
theorem aligned_IMP_ADD_LESS_dimword {α : Type} (k : Nat) (x : word α) :
    aligned k x ∧ k ≤ dimindex α → w2n x + (2 ^ k - 1) < dimword α := by
  rintro ⟨ha, hk⟩
  rw [Aux.M17PartE.aligned_mod] at ha
  have hx : w2n x < dimword α := x.isLt
  have hd : 2 ^ k ∣ dimword α - w2n x :=
    Nat.dvd_sub (Nat.pow_dvd_pow 2 hk) (Nat.dvd_of_mod_eq_zero ha)
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt hx) hd
  omega

/- HOL4: aligned 2 x ∧ dimindex (:α) = 32 ⇒
  byte_align x = x ∧ byte_align (x + 1w) = x ∧ byte_align (x + 2w) = x ∧ byte_align (x + 3w) = x -/
theorem aligned_2_imp {α : Type} (x : word α) :
    aligned 2 x ∧ dimindex α = 32 →
      byte_align x = x ∧
        byte_align (word_add x (n2w 1)) = x ∧ byte_align (word_add x (n2w 2)) = x ∧ byte_align (word_add x (n2w 3)) = x := by
  rintro ⟨ha, h⟩
  rw [Aux.M17PartE.aligned_mod] at ha
  have hx : w2n x < 2 ^ 32 := h ▸ (show w2n x < 2 ^ dimindex α from x.isLt)
  simp only [Aux.M17PartE.word_eq, Aux.M17PartE.byte32 h, Aux.M17PartE.add_nat, h]
  omega

/- HOL4: aligned 2 x ∧ dimindex (:α) = 32 ∧ x ≠ byte_align a ⇒ x ≠ a ∧ x + 1w ≠ a ∧ x + 2w ≠ a ∧ x + 3w ≠ a -/
theorem aligned_2_not_eq {α : Type} (x : word α) (a : word α) :
    aligned 2 x ∧ dimindex α = 32 ∧ ¬x = byte_align a →
      ¬x = a ∧ ¬word_add x (n2w 1) = a ∧ ¬word_add x (n2w 2) = a ∧ ¬word_add x (n2w 3) = a := by
  rintro ⟨ha, h, hn⟩
  have e := aligned_2_imp x ⟨ha, h⟩
  grind only

/- HOL4: aligned 3 x ∧ dimindex (:α) = 64 ⇒
  byte_align x = x ∧ byte_align (x + 1w) = x ∧ byte_align (x + 2w) = x ∧ byte_align (x + 3w) = x ∧
  byte_align (x + 4w) = x ∧ byte_align (x + 5w) = x ∧ byte_align (x + 6w) = x ∧ byte_align (x + 7w) = x -/
theorem aligned_3_imp {α : Type} (x : word α) :
    aligned 3 x ∧ dimindex α = 64 →
      byte_align x = x ∧
        byte_align (word_add x (n2w 1)) = x ∧
          byte_align (word_add x (n2w 2)) = x ∧
            byte_align (word_add x (n2w 3)) = x ∧
              byte_align (word_add x (n2w 4)) = x ∧
                byte_align (word_add x (n2w 5)) = x ∧
                  byte_align (word_add x (n2w 6)) = x ∧ byte_align (word_add x (n2w 7)) = x := by
  rintro ⟨ha, h⟩
  rw [Aux.M17PartE.aligned_mod] at ha
  have hx : w2n x < 2 ^ 64 := h ▸ (show w2n x < 2 ^ dimindex α from x.isLt)
  simp only [Aux.M17PartE.word_eq, Aux.M17PartE.byte64 h, Aux.M17PartE.add_nat, h]
  omega

/- HOL4: aligned 3 x ∧ dimindex (:α) = 64 ∧ x ≠ byte_align a ⇒
  x ≠ a ∧ x + 1w ≠ a ∧ x + 2w ≠ a ∧ x + 3w ≠ a ∧ x + 4w ≠ a ∧ x + 5w ≠ a ∧ x + 6w ≠ a ∧ x + 7w ≠ a -/
theorem aligned_3_not_eq {α : Type} (x : word α) (a : word α) :
    aligned 3 x ∧ dimindex α = 64 ∧ ¬x = byte_align a →
      ¬x = a ∧
        ¬word_add x (n2w 1) = a ∧
          ¬word_add x (n2w 2) = a ∧
            ¬word_add x (n2w 3) = a ∧
              ¬word_add x (n2w 4) = a ∧ ¬word_add x (n2w 5) = a ∧ ¬word_add x (n2w 6) = a ∧ ¬word_add x (n2w 7) = a := by
  rintro ⟨ha, h, hn⟩
  have e := aligned_3_imp x ⟨ha, h⟩
  grind only

/- HOL4: dimindex (:α) = 32 ⇒ w2w (w2w x) ‖ w2w (w2w (x ⋙ 8)) ≪ 8 ‖ w2w (w2w (x ⋙ 16)) ≪ 16 ‖ w2w (w2w (x ⋙ 24)) ≪ 24 = x -/
theorem dimword_eq_32_imp_or_bytes {α : Type} (x : word α) :
    dimindex α = 32 →
      word_or (w2w (w2w x : word (Fin 8)))
          (word_or (word_lsl (w2w (w2w (word_lsr x 8) : word (Fin 8))) 8)
            (word_or (word_lsl (w2w (w2w (word_lsr x 16) : word (Fin 8))) 16)
              (word_lsl (w2w (w2w (word_lsr x 24) : word (Fin 8))) 24))) =
        x := by
  intro h
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [word_or, BitVec.getLsbD_or, Aux.M17PartE.shifted_byte x _ i hi,
    Aux.M17PartE.low_byte x i hi]
  cases x.getLsbD i <;> simp <;> omega

/- HOL4: dimindex (:α) = 64 ⇒
  w2w (w2w x) ‖ w2w (w2w (x ⋙ 8)) ≪ 8 ‖ w2w (w2w (x ⋙ 16)) ≪ 16 ‖ w2w (w2w (x ⋙ 24)) ≪ 24 ‖ w2w (w2w (x ⋙ 32)) ≪ 32 ‖ w2w (w2w (x ⋙ 40)) ≪ 40 ‖
  w2w (w2w (x ⋙ 48)) ≪ 48 ‖ w2w (w2w (x ⋙ 56)) ≪ 56 = x -/
theorem dimword_eq_64_imp_or_bytes {α : Type} (x : word α) :
    dimindex α = 64 →
      word_or (w2w (w2w x : word (Fin 8)))
          (word_or (word_lsl (w2w (w2w (word_lsr x 8) : word (Fin 8))) 8)
            (word_or (word_lsl (w2w (w2w (word_lsr x 16) : word (Fin 8))) 16)
              (word_or (word_lsl (w2w (w2w (word_lsr x 24) : word (Fin 8))) 24)
                (word_or (word_lsl (w2w (w2w (word_lsr x 32) : word (Fin 8))) 32)
                  (word_or (word_lsl (w2w (w2w (word_lsr x 40) : word (Fin 8))) 40)
                    (word_or (word_lsl (w2w (w2w (word_lsr x 48) : word (Fin 8))) 48)
                      (word_lsl (w2w (w2w (word_lsr x 56) : word (Fin 8))) 56))))))) =
        x := by
  intro h
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [word_or, BitVec.getLsbD_or, Aux.M17PartE.shifted_byte x _ i hi,
    Aux.M17PartE.low_byte x i hi]
  cases x.getLsbD i <;> simp <;> omega

/- HOL4: dimindex (:α) = 32 ⇒ byte_align a + n2w (w2n a MOD 4) = a -/
theorem byte_align_32_eq {α : Type} (a : word α) :
    dimindex α = 32 → word_add (byte_align a) (n2w (w2n a % 4)) = a := by
  intro h
  have ha : w2n a < 2 ^ 32 := h ▸ (show w2n a < 2 ^ dimindex α from a.isLt)
  simp only [Aux.M17PartE.word_eq, Aux.M17PartE.byte32 h, Aux.M17PartE.add_nat, h]
  omega

/- HOL4: dimindex (:α) = 64 ⇒ byte_align a + n2w (w2n a MOD 8) = a -/
theorem byte_align_64_eq {α : Type} (a : word α) :
    dimindex α = 64 → word_add (byte_align a) (n2w (w2n a % 8)) = a := by
  intro h
  have ha : w2n a < 2 ^ 64 := h ▸ (show w2n a < 2 ^ dimindex α from a.isLt)
  simp only [Aux.M17PartE.word_eq, Aux.M17PartE.byte64 h, Aux.M17PartE.add_nat, h]
  omega

/- HOL4: dimindex (:α) = 32 ⇒
  (byte_align a = a ⇒ w2n a MOD 4 = 0) ∧ (byte_align a + 1w = a ⇒ w2n a MOD 4 = 1) ∧ (byte_align a + 2w = a ⇒ w2n a MOD 4 = 2) ∧
  (byte_align a + 3w = a ⇒ w2n a MOD 4 = 3) -/
theorem byte_align_32_IMP {α : Type} (a : word α) :
    dimindex α = 32 →
      (byte_align a = a → w2n a % 4 = 0) ∧
        (word_add (byte_align a) (n2w 1) = a → w2n a % 4 = 1) ∧
          (word_add (byte_align a) (n2w 2) = a → w2n a % 4 = 2) ∧ (word_add (byte_align a) (n2w 3) = a → w2n a % 4 = 3) := by
  intro h
  have ha : w2n a < 2 ^ 32 := h ▸ (show w2n a < 2 ^ dimindex α from a.isLt)
  simp only [Aux.M17PartE.word_eq, Aux.M17PartE.byte32 h, Aux.M17PartE.add_nat, h]
  omega

/- HOL4: ∀n. n MOD 4 = 0 ∨ n MOD 4 = 1 ∨ n MOD 4 = 2 ∨ n MOD 4 = 3 -/
theorem MOD4_CASES (n : Nat) : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by
  omega

/- HOL4: dimindex (:α) = 32 ⇒ byte_align a + 3w = a ∨ byte_align a + 2w = a ∨ byte_align a + 1w = a ∨ byte_align a = a -/
theorem byte_align_32_CASES {α : Type} (a : word α) :
    dimindex α = 32 →
      word_add (byte_align a) (n2w 3) = a ∨
        word_add (byte_align a) (n2w 2) = a ∨ word_add (byte_align a) (n2w 1) = a ∨ byte_align a = a := by
  intro h
  have ha : w2n a < 2 ^ 32 := h ▸ (show w2n a < 2 ^ dimindex α from a.isLt)
  simp only [Aux.M17PartE.word_eq, Aux.M17PartE.byte32 h, Aux.M17PartE.add_nat, h]
  omega

/- HOL4: ∀n. n MOD 8 = 0 ∨ n MOD 8 = 1 ∨ n MOD 8 = 2 ∨ n MOD 8 = 3 ∨ n MOD 8 = 4 ∨ n MOD 8 = 5 ∨ n MOD 8 = 6 ∨ n MOD 8 = 7 -/
theorem MOD8_CASES (n : Nat) :
    n % 8 = 0 ∨ n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3 ∨ n % 8 = 4 ∨ n % 8 = 5 ∨ n % 8 = 6 ∨ n % 8 = 7 := by
  omega

/- HOL4: dimindex (:α) = 64 ⇒
  byte_align a + 7w = a ∨ byte_align a + 6w = a ∨ byte_align a + 5w = a ∨ byte_align a + 4w = a ∨ byte_align a + 3w = a ∨ byte_align a + 2w = a ∨
  byte_align a + 1w = a ∨ byte_align a = a -/
theorem byte_align_64_CASES {α : Type} (a : word α) :
    dimindex α = 64 →
      word_add (byte_align a) (n2w 7) = a ∨
        word_add (byte_align a) (n2w 6) = a ∨
          word_add (byte_align a) (n2w 5) = a ∨
            word_add (byte_align a) (n2w 4) = a ∨
              word_add (byte_align a) (n2w 3) = a ∨
                word_add (byte_align a) (n2w 2) = a ∨ word_add (byte_align a) (n2w 1) = a ∨ byte_align a = a := by
  intro h
  have ha : w2n a < 2 ^ 64 := h ▸ (show w2n a < 2 ^ dimindex α from a.isLt)
  simp only [Aux.M17PartE.word_eq, Aux.M17PartE.byte64 h, Aux.M17PartE.add_nat, h]
  omega

/- HOL4: dimindex (:α) = 64 ⇒
  (byte_align a + 7w = a ⇒ w2n a MOD 8 = 7) ∧ (byte_align a + 6w = a ⇒ w2n a MOD 8 = 6) ∧ (byte_align a + 5w = a ⇒ w2n a MOD 8 = 5) ∧
  (byte_align a + 4w = a ⇒ w2n a MOD 8 = 4) ∧ (byte_align a + 3w = a ⇒ w2n a MOD 8 = 3) ∧ (byte_align a + 2w = a ⇒ w2n a MOD 8 = 2) ∧
  (byte_align a + 1w = a ⇒ w2n a MOD 8 = 1) ∧ (byte_align a = a ⇒ w2n a MOD 8 = 0) -/
theorem byte_align_64_IMP {α : Type} (a : word α) :
    dimindex α = 64 →
      (word_add (byte_align a) (n2w 7) = a → w2n a % 8 = 7) ∧
        (word_add (byte_align a) (n2w 6) = a → w2n a % 8 = 6) ∧
          (word_add (byte_align a) (n2w 5) = a → w2n a % 8 = 5) ∧
            (word_add (byte_align a) (n2w 4) = a → w2n a % 8 = 4) ∧
              (word_add (byte_align a) (n2w 3) = a → w2n a % 8 = 3) ∧
                (word_add (byte_align a) (n2w 2) = a → w2n a % 8 = 2) ∧
                  (word_add (byte_align a) (n2w 1) = a → w2n a % 8 = 1) ∧ (byte_align a = a → w2n a % 8 = 0) := by
  intro h
  have ha : w2n a < 2 ^ 64 := h ▸ (show w2n a < 2 ^ dimindex α from a.isLt)
  simp only [Aux.M17PartE.word_eq, Aux.M17PartE.byte64 h, Aux.M17PartE.add_nat, h]
  omega

/- HOL4: (∀r. word_loc_val p labs (read_reg r s1) = SOME (t1.regs r)) ∧ ¬(arith_upd a s1).failed ⇒
  ∀r. word_loc_val p labs (read_reg r (arith_upd a s1)) = SOME ((arith_upd a t1).regs r) -/
theorem arith_upd_lemma {γ β α : Type} (p : word α) (labs : spt (spt Nat)) (s1 : state α β γ) (t1 : asm_state α) (a : arith) :
    (∀ (r : Nat), word_loc_val p labs (state.regs s1 r) = some (asm_state.regs t1 r)) ∧
        ¬state.failed (labSem.arith_upd a s1) →
      ∀ (r : Nat),
        word_loc_val p labs (state.regs (labSem.arith_upd a s1) r) = some (asm_state.regs (asmSem.arith_upd a t1) r) := by
  rintro ⟨hr, h⟩
  exact (Aux.M17PartD.arith_sim (V := word_loc_val p labs) (t := t1) (fun _ => rfl) hr a h).1

/- HOL4: (arith_upd a s).fp_regs = s.fp_regs ∧ (arith_upd a t).fp_regs = t.fp_regs -/
theorem arith_upd_fp_regs {α β γ δ : Type} (a : arith) (s : state β γ δ) (t : asm_state α) :
    state.fp_regs (labSem.arith_upd a s) = state.fp_regs s ∧
      asm_state.fp_regs (asmSem.arith_upd a t) = asm_state.fp_regs t := by
  have hs := Aux.M17PartD.lab_arith a s
  have ht := Aux.M17PartD.asm_arith a t
  unfold Aux.M17PartD.LabArith at hs
  unfold Aux.M17PartD.AsmArith at ht
  rw [hs, ht]
  exact ⟨rfl, rfl⟩

/- HOL4: (∀r. word_loc_val p labs (read_reg r s1) = SOME (t1.regs r)) ∧ (∀r. s1.fp_regs r = t1.fp_regs r) ∧ ¬(fp_upd f s1).failed ⇒
  (∀r. (fp_upd f s1).fp_regs r = (fp_upd f t1).fp_regs r) ∧ ∀r. word_loc_val p labs (read_reg r (fp_upd f s1)) = SOME ((fp_upd f t1).regs r) -/
theorem fp_upd_lemma {γ β α : Type} (p : word α) (labs : spt (spt Nat)) (s1 : state α β γ) (t1 : asm_state α) (f : fp) :
    (∀ (r : Nat), word_loc_val p labs (state.regs s1 r) = some (asm_state.regs t1 r)) ∧
        (∀ (r : Nat), state.fp_regs s1 r = asm_state.fp_regs t1 r) ∧ ¬state.failed (labSem.fp_upd f s1) →
      (∀ (r : Nat), state.fp_regs (labSem.fp_upd f s1) r = asm_state.fp_regs (asmSem.fp_upd f t1) r) ∧
        ∀ (r : Nat),
          word_loc_val p labs (state.regs (labSem.fp_upd f s1) r) = some (asm_state.regs (asmSem.fp_upd f t1) r) := by
  rintro ⟨hr, hf, h⟩
  obtain ⟨e, r, _⟩ := Aux.M17PartD.fp_sim (V := word_loc_val p labs) (t := t1)
    (s := s1) (fun _ => rfl) hr (funext hf) f h
  exact ⟨congrFun e, r⟩

/- HOL4: share_mem_state_rel mc_conf s1 t1 ms1 ∧ target_state_rel mc_conf.target (t1 with pc := pc') ms2 ⇒
  share_mem_state_rel mc_conf (s1 with <|pc := s1.pc + 1; clock := s1.clock − 1|>) (t1 with pc := pc') ms2 -/
theorem Inst_share_mem_pc_update_helper {α β γ δ ε φ : Type} (mc_conf : machine_config α β γ) (s1 : state δ config ε) (t1 : asm_state α) (ms1 : φ) (pc' : word α) (ms2 : β) :
    share_mem_state_rel mc_conf s1 t1 ms1 ∧ target_state_rel (machine_config.target mc_conf) { t1 with pc := pc' } ms2 →
      share_mem_state_rel mc_conf { s1 with pc := state.pc s1 + 1, clock := state.clock s1 - 1 } { t1 with pc := pc' } ms2 := by
  exact fun h => h.1

/- HOL4: share_mem_state_rel mc_conf s1 t1 ms1 ∧
  target_state_rel mc_conf.target (t1 with <|regs := t1.regs⦇n ↦ c⦈; pc := pc'|>) ms2 ⇒
  share_mem_state_rel mc_conf (s1 with <|regs := s1.regs⦇n ↦ Word c⦈; pc := s1.pc + 1; clock := s1.clock − 1|>)
    (t1 with <|regs := t1.regs⦇n ↦ c⦈; pc := pc'|>) ms2 -/
theorem Inst_share_mem_reg_update_helper {α β γ δ ε : Type} (mc_conf : machine_config α β γ) (s1 : state α config δ) (t1 : asm_state α) (ms1 : ε) (n : Nat) (c : word α) (pc' : word α) (ms2 : β) :
    share_mem_state_rel mc_conf s1 t1 ms1 ∧
        target_state_rel (machine_config.target mc_conf) { t1 with regs := UPDATE n c (asm_state.regs t1), pc := pc' }
          ms2 →
      share_mem_state_rel mc_conf
        { s1 with regs := UPDATE n (Word c) (state.regs s1), pc := state.pc s1 + 1, clock := state.clock s1 - 1 }
        { t1 with regs := UPDATE n c (asm_state.regs t1), pc := pc' } ms2 := by
  exact fun h => h.1

/- HOL4: (arith_upd a s1).shared_mem_domain = s1.shared_mem_domain -/
theorem arith_upd_share_mem_domain_unchange {α β γ : Type} (a : arith) (s1 : state α β γ) :
    state.shared_mem_domain (labSem.arith_upd a s1) = state.shared_mem_domain s1 := by
  have h := Aux.M17PartD.lab_arith a s1
  unfold Aux.M17PartD.LabArith at h
  rw [h]

/- HOL4: (fp_upd f s1).shared_mem_domain = s1.shared_mem_domain -/
theorem fp_upd_share_mem_domain_unchange {α β γ : Type} (f : fp) (s1 : state α β γ) :
    state.shared_mem_domain (labSem.fp_upd f s1) = state.shared_mem_domain s1 := by
  have h := Aux.M17PartD.lab_fp f s1
  unfold Aux.M17PartD.LabFP at h
  rw [h]

/- HOL4: ¬aligned 3 x ∧ aligned 2 x ∧ dimindex (:α) = 64 ⇒
  x = byte_align x + 4w ∧ x + 1w = byte_align x + 5w ∧ x + 2w = byte_align x + 6w ∧ x + 3w = byte_align x + 7w -/
theorem align2_not_align3_4w {α : Type} (x : word α) :
    ¬aligned 3 x ∧ aligned 2 x ∧ dimindex α = 64 →
      x = word_add (byte_align x) (n2w 4) ∧
        word_add x (n2w 1) = word_add (byte_align x) (n2w 5) ∧
          word_add x (n2w 2) = word_add (byte_align x) (n2w 6) ∧ word_add x (n2w 3) = word_add (byte_align x) (n2w 7) := by
  rintro ⟨h3, h2, h⟩
  rw [Aux.M17PartE.aligned_mod] at h2 h3
  have hx : w2n x < 2 ^ 64 := h ▸ (show w2n x < 2 ^ dimindex α from x.isLt)
  simp only [Aux.M17PartE.word_eq, Aux.M17PartE.add_nat, Aux.M17PartE.byte64 h, h]
  omega

/- HOL4: ¬t.failed ∧ (∀r. word_loc_val p labs (read_reg r s) = SOME (t.regs r)) ∧ ¬(arith_upd a s).failed ⇒ ¬(arith_upd a t).failed -/
theorem arith_upd_not_failed {ffi γ α : Type} (t : asm_state α) (p : word α) (labs : spt (spt Nat)) (s : state α γ ffi) (a : arith) :
    ¬asm_state.failed t ∧
        (∀ (r : Nat), word_loc_val p labs (state.regs s r) = some (asm_state.regs t r)) ∧
          ¬state.failed (labSem.arith_upd a s) →
      ¬asm_state.failed (asmSem.arith_upd a t) := by
  rintro ⟨ht, hr, h⟩
  exact (Aux.M17PartD.arith_sim (V := word_loc_val p labs) (t := t) (fun _ => rfl) hr a h).2 ht

/- HOL4: ¬(arith_upd a s1).failed ∧ state_rel (mc_conf,code2,labs,p) s1 t1 ms1 ∧ pos_val (s1.pc + 1) 0 code2 = pos_val s1.pc 0 code2 + LENGTH bytes' ⇒
  ¬(arith_upd a t1).failed ∧
  (target_state_rel mc_conf.target (upd_pc (n2w (LENGTH bytes') + t1.pc) (arith_upd a t1)) ms2 ⇒
   state_rel (mc_conf,code2,labs,p) (inc_pc (dec_clock (arith_upd a s1))) (upd_pc (n2w (LENGTH bytes') + t1.pc) (arith_upd a t1)) ms2) -/
theorem arith_upd_state_rel {ε δ γ β α : Type} (a : arith) (s1 : state α config β) (mc_conf : machine_config α γ δ) (code2 : List sec) (labs : spt (spt Nat)) (p : word α) (t1 : asm_state α) (ms1 : γ) (bytes' : List ε) (ms2 : γ) :
    ¬state.failed (labSem.arith_upd a s1) ∧
        state_rel (mc_conf, code2, labs, p) s1 t1 ms1 ∧
          pos_val (state.pc s1 + 1) 0 code2 = pos_val (state.pc s1) 0 code2 + LENGTH bytes' →
      ¬asm_state.failed (asmSem.arith_upd a t1) ∧
        (target_state_rel (machine_config.target mc_conf)
            (upd_pc (word_add (n2w (LENGTH bytes')) (asm_state.pc t1)) (asmSem.arith_upd a t1)) ms2 →
          state_rel (mc_conf, code2, labs, p) (inc_pc (dec_clock (labSem.arith_upd a s1)))
            (upd_pc (word_add (n2w (LENGTH bytes')) (asm_state.pc t1)) (asmSem.arith_upd a t1)) ms2) := by
  rintro ⟨hs, hrel, hpos⟩
  rw [state_rel] at hrel
  obtain ⟨_, hd, hdom, halt, install, ptr, eptr, len, elen, ptr2, eptr2, len2, elen2,
    link, mmio, ffiStep, installStep, comp, oracle, evenLab, evenP, names, evenCode,
    ffiNames, haltPc, instPc, inter, labels, hfp, hr, hm, space, code, bufPos, buf,
    size, noEntry, _, ht, hbe, pc, mask, lr, be, align, enc, ok, secs, sim, shared,
    sharedCode, lengths, noBoth⟩ := hrel
  have ht' := arith_upd_not_failed t1 p labs s1 a ⟨ht, hr, hs⟩
  have regs' := arith_upd_lemma p labs s1 t1 a ⟨hr, hs⟩
  have ls := Aux.M17PartD.lab_arith a s1
  have lt := Aux.M17PartD.asm_arith a t1
  unfold Aux.M17PartD.LabArith at ls
  unfold Aux.M17PartD.AsmArith at lt
  refine ⟨ht', ?_⟩
  rw [ls, lt]
  intro targetRel
  rw [state_rel]
  refine ⟨targetRel, hd, hdom, halt, install, ptr, eptr, len, elen, ptr2, eptr2, len2,
    elen2, link, mmio, ffiStep, installStep, comp, oracle, evenLab, evenP, names,
    evenCode, ffiNames, haltPc, instPc, inter, labels, hfp, regs', hm, space, code,
    bufPos, buf, size, noEntry, hs, ht', hbe, ?_, mask, lr, be, align, enc, ok, secs,
    sim, shared, sharedCode, lengths, noBoth⟩
  change word_add (n2w (LENGTH bytes')) t1.pc = word_add p (n2w (pos_val (s1.pc + 1) 0 code2))
  rw [hpos, pc, word_add, BitVec.add_comm]
  simp only [word_add, n2w, BitVec.ofNat_add, BitVec.add_assoc]

/- HOL4: ¬(asm_inst i s1).failed ∧ state_rel (mc_conf,code2,labs,p) s1 t1 ms1 ∧
  pos_val (s1.pc + 1) 0 code2 = pos_val s1.pc 0 code2 + LENGTH bytes' ⇒
  ¬(inst i t1).failed ∧ (∀a. a ∉ s1.mem_domain ⇒ (inst i t1).mem a = t1.mem a) ∧
  (target_state_rel mc_conf.target (upd_pc (t1.pc + n2w (LENGTH bytes')) (inst i t1)) ms2 ⇒
   state_rel (mc_conf,code2,labs,p) (inc_pc (dec_clock (asm_inst i s1)))
     (upd_pc (t1.pc + n2w (LENGTH bytes')) (inst i t1)) ms2) -/
theorem Inst_lemma {α β γ state : Type} (i : asm.inst) (s1 : labSem.state α config γ) (mc_conf : machine_config α state β) (code2 : List sec) (labs : spt (spt Nat)) (p : word α) (t1 : asm_state α) (ms1 : state) (bytes' : List (word (Fin 8))) (ms2 : state) :
    ¬labSem.state.failed (asm_inst i s1) ∧
        state_rel (mc_conf, code2, labs, p) s1 t1 ms1 ∧
          pos_val (labSem.state.pc s1 + 1) 0 code2 = pos_val (labSem.state.pc s1) 0 code2 + LENGTH bytes' →
      ¬asm_state.failed (asmSem.inst i t1) ∧
        (∀ (a : word α), ¬IN a (labSem.state.mem_domain s1) → asm_state.mem (asmSem.inst i t1) a = asm_state.mem t1 a) ∧
          (target_state_rel (machine_config.target mc_conf)
              (upd_pc (word_add (asm_state.pc t1) (n2w (LENGTH bytes'))) (asmSem.inst i t1)) ms2 →
            state_rel (mc_conf, code2, labs, p) (inc_pc (dec_clock (asm_inst i s1)))
              (upd_pc (word_add (asm_state.pc t1) (n2w (LENGTH bytes'))) (asmSem.inst i t1)) ms2) := by
  rintro ⟨hs, hrel, hpos⟩
  rw [state_rel] at hrel
  obtain ⟨_, hd, hdom, halt, install, ptr, eptr, len, elen, ptr2, eptr2, len2, elen2,
    link, mmio, ffiStep, installStep, comp, oracle, evenLab, evenP, names, evenCode,
    ffiNames, haltPc, instPc, inter, labels, hfp, hr, hm, space, code, bufPos, buf,
    size, noEntry, _, ht, hbe, pc, mask, lr, be, align, enc, ok, secs, sim, shared,
    sharedCode, lengths, noBoth⟩ := hrel
  have pre : Aux.M17PartD.Pre (word_loc_val p labs) s1 t1 :=
    ⟨hd, fun _ => rfl, funext hfp, hr, hm, ht, hbe⟩
  obtain ⟨ls, lt, ht', fp', regs', mem', outside⟩ := Aux.M17PartD.instruction pre i hs
  refine ⟨ht', outside, ?_⟩
  rw [ls, lt]
  have code' := Aux.M17PartD.bytes_preserved outside code
  have buf' := Aux.M17PartD.bytes_preserved outside buf
  intro targetRel
  rw [state_rel]
  refine ⟨targetRel, hd, hdom, halt, install, ptr, eptr, len, elen, ptr2, eptr2, len2,
    elen2, link, mmio, ffiStep, installStep, comp, oracle, evenLab, evenP, names,
    evenCode, ffiNames, haltPc, instPc, inter, labels, congrFun fp', regs', mem',
    space, code',
    bufPos, buf', size, noEntry, hs, ht', hbe, ?_, mask, lr, be, align, enc, ok, secs,
    sim, shared, sharedCode, lengths, noBoth⟩
  change word_add t1.pc (n2w (LENGTH bytes')) = word_add p (n2w (pos_val (s1.pc + 1) 0 code2))
  rw [hpos, pc]
  simp only [word_add, n2w, BitVec.ofNat_add, BitVec.add_assoc]

/- HOL4: encoder_correct mc_conf.target ∧ (¬EVEN p ⇒ mc_conf.target.config.code_alignment = 0) ∧ line_ok mc_conf.target.config labs ffi_names p h ⇒
  line_length h MOD 2 ** mc_conf.target.config.code_alignment = 0 -/
theorem line_length_MOD_0 {γ β α : Type} (mc_conf : machine_config α β γ) (p : Nat) (labs : spt (spt Nat)) (ffi_names : List ffiname) (h : line) :
    encoder_correct (machine_config.target mc_conf) ∧
        (¬EVEN p → asm_config.code_alignment (target.config (machine_config.target mc_conf)) = 0) ∧
          line_ok (target.config (machine_config.target mc_conf)) labs ffi_names p h →
      line_length h % 2 ^ asm_config.code_alignment (target.config (machine_config.target mc_conf)) = 0 := by
  rintro ⟨hc, _, ho⟩
  let c := mc_conf.target.config
  have he : enc_ok c := hc.1.1
  have hm (b : asm.asm) (bs : List (word (Fin 8))) (hb : enc_with_nop c.encode b bs) :
      LENGTH bs % 2 ^ c.code_alignment = 0 := by
    unfold enc_with_nop at hb
    dsimp only at hb
    split at hb
    · rw [hb]
      exact (he.2.1 b).1
    · rw [hb, show ∀ u v : List (word (Fin 8)), LENGTH (APPEND u v) =
          LENGTH u + LENGTH v from fun _ _ => List.length_append,
        Aux.M17PartE.flat_replicate, ← show 2 ^ c.code_alignment =
          LENGTH (c.encode (Inst Skip)) from he.1, Nat.add_mul_mod_self_right]
      exact (he.2.1 b).1
  cases h with
  | Label _ _ l =>
    simp only [line_ok] at ho
    simp [line_length, ho.2]
  | Asm _ _ _ => exact hm _ _ ho.1
  | LabAsm a w bs l =>
    cases a <;> simp only [line_ok] at ho
    all_goals repeat split at ho
    all_goals first | contradiction | exact hm _ bs ho.1

/- HOL4: 0 MOD 2 ** mc_conf.target.config.code_alignment = 0 -/
theorem pos_val_MOD_0_lemma {γ β α : Type} (mc_conf : machine_config α β γ) :
    0 % 2 ^ asm_config.code_alignment (target.config (machine_config.target mc_conf)) = 0 := by
  exact Nat.zero_mod _

/- HOL4: 1w && p = 0w ∧ EVEN x ⇒ 1w && p + n2w x = 0w -/
theorem EVEN_add_AND {α : Type} (p : word α) (x : Nat) :
    word_and (n2w 1) p = n2w 0 ∧ EVEN x → word_and (n2w 1) (word_add p (n2w x)) = n2w 0 := by
  rw [Aux.M17PartE.low_bit, Aux.M17PartE.low_bit, Aux.EVEN_iff, Aux.M17PartE.add_nat,
    Nat.mod_mod_of_dvd _ (show 2 ∣ 2 ^ dimindex α from
      Nat.pow_dvd_pow 2 (Aux.dimindex_pos α))]
  omega

/- HOL4: state_rel (mc_conf,code2,labs,p) s1 t1 ms1 ∧ word_cmp cmp (read_reg rr s1) (reg_imm ri s1) = SOME x ⇒ (x ⇔ word_cmp cmp (read_reg rr t1) (reg_imm ri t1)) -/
theorem word_cmp_lemma {δ γ β α : Type} (mc_conf : machine_config α β γ) (code2 : List sec) (labs : spt (spt Nat)) (p : word α) (s1 : state α config δ) (t1 : asm_state α) (ms1 : β) (cmp : asm.cmp) (rr : Nat) (ri : asm.reg_imm) (x : Prop) :
    state_rel (mc_conf, code2, labs, p) s1 t1 ms1 ∧
        wordSem.word_cmp cmp (state.regs s1 rr) (labSem.reg_imm ri s1) = some x →
      x = asm.word_cmp cmp (read_reg rr t1) (asmSem.reg_imm ri t1) := by
  rintro ⟨hs, hx⟩
  unfold state_rel at hs
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hl, hp,
    -, -, -, -, -, -, -, -, hr, -⟩ := hs
  have h1 : word_loc_val p labs (s1.regs rr) = some (read_reg rr t1) := hr rr
  have h2 : word_loc_val p labs (labSem.reg_imm ri s1) = some (asmSem.reg_imm ri t1) := by
    cases ri with
    | Reg r => exact hr r
    | Imm _ => rfl
  clear hr
  generalize s1.regs rr = v at h1 hx
  generalize labSem.reg_imm ri s1 = u at h2 hx
  cases u with
  | Loc _ _ => cases v <;> cases cmp <;> simp [wordSem.word_cmp] at hx
  | Word y =>
    have ey := Option.some.inj h2
    rw [← ey]
    clear ey h2
    cases v with
    | Word z =>
      have ez := Option.some.inj h1
      rw [← ez]
      cases cmp <;> exact (Option.some.inj hx).symm
    | Loc k l =>
      simp only [word_loc_val] at h1
      split at h1
      · contradiction
      next q hq =>
        rw [← Option.some.inj h1]
        have hz := EVEN_add_AND p q ⟨hp, hl k l q hq⟩
        cases cmp <;> simp only [wordSem.word_cmp] at hx <;> try contradiction
        all_goals
          split at hx <;> try contradiction
          split at hx <;> try contradiction
          subst y
          rw [← Option.some.inj hx]
          simp only [asm.word_cmp, word_and, BitVec.and_comm _ (n2w 1)]
          first | exact propext ⟨fun _ => hz, fun _ => trivial⟩
                | exact propext ⟨False.elim, fun hn => hn hz⟩

/- HOL4: ∀n s. list_add_if_fresh s l = if find_index s l n = NONE then l ++ [s] else l -/
theorem list_add_if_fresh_simp {α : Type} (l : List α) (n : Nat) (s : α) :
    list_add_if_fresh s l = if find_index s l n = none then APPEND l [s] else l := by
  induction l generalizing n with
  | nil => simp [list_add_if_fresh, find_index, APPEND]
  | cons a l ih =>
    by_cases h : a = s
    · simp [list_add_if_fresh, find_index, h]
    · simp only [list_add_if_fresh, find_index, if_neg h, if_neg (Ne.symm h),
        ih (n + 1), APPEND, List.cons_append]
      split <;> rfl

/- HOL4: list_add_if_fresh s l = if MEM s l then l else l ++ [s] -/
theorem list_add_if_fresh_thm {α : Type} (s : α) (l : List α) :
    list_add_if_fresh s l = if MEM s l then l else APPEND l [s] := by
  induction l with
  | nil => simp [list_add_if_fresh, MEM, APPEND]
  | cons a l ih =>
    by_cases h : s = a
    · simp [list_add_if_fresh, MEM, h]
    · simp [list_add_if_fresh, h, ih, MEM, APPEND]
      split <;> rfl

/- HOL4: ∀n. find_index s (l ++ l') n = case find_index s l n of NONE => find_index s l' (n + LENGTH l) | SOME i => SOME i -/
theorem find_index_append {α : Type} (s : α) (l : List α) (l' : List α) (n : Nat) :
    find_index s (APPEND l l') n =
      match find_index s l n with
      | none => find_index s l' (n + LENGTH l)
      | some i => some i := by
  induction l generalizing n with
  | nil => simp [APPEND, find_index, LENGTH]
  | cons a l ih =>
    by_cases h : a = s
    · simp [APPEND, find_index, h]
    · simp only [APPEND, List.cons_append, find_index, if_neg h, LENGTH,
        List.length_cons] at *
      rw [ih, Nat.add_right_comm n 1, Nat.add_assoc]

/- HOL4: ∀l s. has_io_name s l ⇒ ∃y. find_index (ExtCall s) (find_ffi_names l) 0 = SOME y -/
theorem has_io_name_find_index (l : List sec) (s : mlstring) :
    has_io_name s l → ∃ y, find_index (ExtCall s) (find_ffi_names l) 0 = some y := by
  intro h
  have hm : MEM (ExtCall s) (find_ffi_names l) := by
    induction l with
    | nil => simp [has_io_name] at h
    | cons sec ls ih =>
      cases sec with
      | Section k ys md =>
        induction ys with
        | nil =>
          rw [has_io_name] at h
          rw [find_ffi_names]
          exact ih h
        | cons y ys hy =>
          cases y with
          | LabAsm a w bytes l =>
            cases a <;> simp [has_io_name] at h <;>
              simp [find_ffi_names, list_add_if_fresh_thm] <;> try exact hy h
            rcases h with h | rfl
            · have := hy h
              split
              · exact this
              · exact List.mem_append_left _ this
            · split
              · assumption
              · simp [MEM, APPEND]
          | _ =>
            simp [has_io_name] at h
            simpa [find_ffi_names] using hy h
  obtain ⟨i, _, hi⟩ := Aux.M17PartE.find_mem (ExtCall s) _ hm
  exact ⟨0 + i, hi 0⟩

/- HOL4: ∀n. find_index s l n = SOME x ⇒ x < n + LENGTH l ∧ x ≥ n -/
theorem find_index_in_range {α : Type} (s : α) (l : List α) (x : Nat) (n : Nat) :
    find_index s l n = some x → x < n + LENGTH l ∧ x ≥ n := by
  induction l generalizing n with
  | nil => simp [find_index]
  | cons a l ih =>
    rw [find_index]
    simp only [LENGTH, List.length_cons] at *
    split
    · intro h
      have := Option.some.inj h
      omega
    · intro h
      have := ih (n + 1) h
      omega

/- HOL4: find_index s l 0 = SOME x ⇒ x < LENGTH l ∧ x ≥ 0 -/
theorem find_index_in_range0 {α : Type} (s : α) (l : List α) (x : Nat) :
    find_index s l 0 = some x → x < LENGTH l ∧ x ≥ 0 := by
  intro h
  simpa using find_index_in_range s l x 0 h

/- HOL4: MEM s ls ⇒ ls❲get_ffi_index ls s❳ = s -/
theorem EL_get_ffi_index_MEM {α : Type} [Nonempty α] (s : α) (ls : List α) :
    MEM s ls → EL (get_ffi_index ls s) ls = s := by
  intro h
  obtain ⟨i, hi, hf⟩ := Aux.M17PartE.find_mem s ls h
  rw [get_ffi_index, hf, Nat.zero_add, misc.the, hi]

/- HOL4: ∀name ls.
    has_io_name name ls ⇔
    EXISTS
      (λx.
         case x of
           Label v10 v11 v12 => F
         | Asm v13 v14 v15 => F
         | LabAsm (Jump v29) v17 v18 v19 => F
         | LabAsm (JumpCmp v30 v31 v32 v33) v17 v18 v19 => F
         | LabAsm (Call v34) v17 v18 v19 => F
         | LabAsm (LocValue v35 v36) v17 v18 v19 => F
         | LabAsm (CallFFI i) v17 v18 v19 => i = name
         | LabAsm Install v17 v18 v19 => F
         | LabAsm Halt v17 v18 v19 => F) (FLAT (MAP Section_lines ls)) -/
theorem has_io_name_EXISTS (name : mlstring) (ls : List sec) :
    has_io_name name ls =
      EXISTS
        (fun x =>
          match x with
          | .LabAsm v16 _ _ _ =>
            (match v16 with
            | .CallFFI i => i = name
            | _ => False)
          | _ => False)
        (FLAT (MAP Section_lines ls)) := by
  induction ls with
  | nil => simp [has_io_name, MAP, FLAT, EXISTS]
  | cons sec ls ih =>
    cases sec with
    | Section k ys md =>
      induction ys with
      | nil => simpa [has_io_name, MAP, Section_lines, FLAT, APPEND] using ih
      | cons y ys hy =>
        cases y with
        | LabAsm a w bytes l =>
          cases a <;> simp only [has_io_name, hy, MAP, List.map_cons, Section_lines,
            FLAT, List.cons_append, EXISTS, or_comm]
        | _ =>
          simp only [has_io_name, hy, MAP, List.map_cons, Section_lines,
            FLAT, List.cons_append, EXISTS, or_comm]

/- HOL4: ∀ls n m. sec_length ls (n + m) = sec_length ls n + m -/
theorem sec_length_add (ls : List line) (n : Nat) (m : Nat) : sec_length ls (n + m) = sec_length ls n + m := by
  induction ls generalizing n with
  | nil => rfl
  | cons y ys ih =>
    cases y <;> simp only [sec_length, Nat.add_right_comm n m, ih]

/- HOL4: ∀ls n. sec_length ls n = SUM (MAP line_len ls) + n -/
theorem sec_length_sum_line_len (ls : List line) (n : Nat) : sec_length ls n = SUM (MAP line_len ls) + n := by
  induction ls generalizing n with
  | nil => simp [sec_length, MAP, SUM]
  | cons y ys ih =>
    cases y <;> simp only [sec_length, ih, MAP, List.map_cons, SUM, line_len] <;> omega

/- HOL4: ∀labs ffis pos enc ls acc b.
    (let
       (ls',flag) = enc_lines_again_simp labs ffis pos enc ls
     in
       enc_lines_again labs ffis pos enc ls (acc,b) = (REVERSE acc ++ ls',sec_length ls' pos,b ∧ flag)) -/
theorem enc_lines_again_simp_EQ (labs : spt (spt Nat)) (ffis : List ffiname) (pos : Nat) (enc : asm.asm → List (word (Fin 8))) (ls : List line) (acc : List line) (b : Prop) :
    let (ls', flag) := enc_lines_again_simp labs ffis pos enc ls;
    enc_lines_again labs ffis pos enc ls (acc, b) = (APPEND (REVERSE acc) ls', sec_length ls' pos, b ∧ flag) := by
  induction ls generalizing pos acc b with
  | nil => simp [enc_lines_again_simp, enc_lines_again, APPEND, REVERSE, sec_length]
  | cons y ys ih =>
    cases y with
    | LabAsm a w bytes l =>
      by_cases hw : w = lab_to_target.get_jump_offset a ffis labs pos <;>
        simp [enc_lines_again_simp, enc_lines_again, hw, ih, REVERSE, APPEND,
          LENGTH, sec_length, and_assoc]
    | _ =>
      simp [enc_lines_again_simp, enc_lines_again, ih, REVERSE, APPEND, sec_length]

/- HOL4: ∀labs ffis pos enc lines res.
    enc_lines_again_simp labs ffis pos enc lines = (res,T) ⇒ MAP line_len res = MAP line_len lines -/
theorem enc_lines_again_simp_len (labs : spt (spt Nat)) (ffis : List ffiname) (pos : Nat) (enc : asm.asm → List (word (Fin 8))) (lines : List line) (res : List line) :
    enc_lines_again_simp labs ffis pos enc lines = (res, True) → MAP line_len res = MAP line_len lines := by
  have aux : (enc_lines_again_simp labs ffis pos enc lines).2 →
      MAP line_len (enc_lines_again_simp labs ffis pos enc lines).1 = MAP line_len lines := by
    induction lines generalizing pos with
    | nil => simp [enc_lines_again_simp]
    | cons y ys ih =>
      cases y with
      | LabAsm a w bytes l =>
        by_cases hw : w = lab_to_target.get_jump_offset a ffis labs pos
        · simp only [enc_lines_again_simp, if_pos hw, MAP, List.map_cons, line_len]
          intro h
          exact congrArg (List.cons l) (ih _ h)
        · simp only [enc_lines_again_simp, if_neg hw, MAP, List.map_cons, line_len]
          rintro ⟨he, ht⟩
          exact congr (congrArg List.cons he) (ih _ ht)
      | _ =>
        simp only [enc_lines_again_simp, MAP, List.map_cons]
        intro h
        exact congrArg (List.cons _) (ih _ h)
  intro he
  rw [he] at aux
  exact aux trivial

/- HOL4: 0 < LENGTH nop ∧ LENGTH bytes ≤ l ⇒ LENGTH (pad_bytes bytes l nop) = l -/
theorem LENGTH_pad_bytes {α : Type} (nop : List α) (bytes : List α) (l : Nat) :
    0 < LENGTH nop ∧ LENGTH bytes ≤ l → LENGTH (pad_bytes bytes l nop) = l := by
  rintro ⟨hn, hb⟩
  unfold pad_bytes
  dsimp only
  split
  · unfold LENGTH at *
    omega
  · have h := Nat.mul_le_mul_left l hn
    have hf := Aux.M17PartE.flat_replicate l nop
    simp only [LENGTH, TAKE, List.length_take, List.length_append] at *
    omega

/- HOL4: ∀pos lines acc. FST (section_labels pos lines acc) = sec_length lines pos -/
theorem section_labels_sec_length (pos : Nat) (lines : List line) (acc : List (Nat × Nat)) :
    Prod.fst (section_labels pos lines acc) = sec_length lines pos := by
  induction lines generalizing pos acc with
  | nil => rfl
  | cons y ys ih =>
    cases y <;> simp only [section_labels, sec_length]
    all_goals try split
    all_goals exact ih _ _

/- HOL4: ∀pos l1 labs l2.
    section_labels pos (l1 ++ l2) labs =
    section_labels (pos + SUM (MAP line_len l1)) l2 (SND (section_labels pos l1 labs)) -/
theorem section_labels_append (pos : Nat) (l1 : List line) (labs : List (Nat × Nat)) (l2 : List line) :
    section_labels pos (APPEND l1 l2) labs =
      section_labels (pos + SUM (MAP line_len l1)) l2 (Prod.snd (section_labels pos l1 labs)) := by
  induction l1 generalizing pos labs with
  | nil => simp [APPEND, MAP, SUM, section_labels]
  | cons y ys ih =>
    cases y <;> simp only [APPEND, List.cons_append, MAP, List.map_cons, SUM,
      line_len, section_labels, ← Nat.add_assoc]
    all_goals try split
    all_goals exact ih _ _

/- HOL4: ∀nop ls. ¬EVERY is_Label ls ⇒ SUM (MAP line_length (add_nop nop ls)) = SUM (MAP line_length ls) + LENGTH nop -/
theorem line_length_add_nop1 (nop : List (word (Fin 8))) (ls : List line) :
    ¬EVERY is_Label ls → SUM (MAP line_length (add_nop nop ls)) = SUM (MAP line_length ls) + LENGTH nop := by
  induction ls with
  | nil => simp [EVERY]
  | cons y ys ih =>
    cases y with
    | Label k i l =>
      simp only [EVERY, is_Label, true_and, add_nop, MAP, List.map_cons, SUM]
      intro h
      rw [ih h, Nat.add_assoc]
    | _ =>
      simp [MAP, add_nop, line_length, SUM, LENGTH, Nat.add_right_comm]

/- HOL4: ∀nop ls. EVERY is_Label ls ⇒ SUM (MAP line_length (add_nop nop ls)) = SUM (MAP line_length ls) -/
theorem line_length_add_nop (nop : List (word (Fin 8))) (ls : List line) :
    EVERY is_Label ls → SUM (MAP line_length (add_nop nop ls)) = SUM (MAP line_length ls) := by
  induction ls with
  | nil => simp [add_nop]
  | cons y ys ih =>
    cases y with
    | Label k i l =>
      simp only [EVERY, is_Label, true_and, add_nop, MAP, List.map_cons, SUM]
      intro h
      rw [ih h]
    | _ => simp [EVERY, is_Label]

/- HOL4: ∀nop ls. ¬EVERY is_Label ls ⇒ SUM (MAP line_len (add_nop nop ls)) = SUM (MAP line_len ls) + 1 -/
theorem line_len_add_nop1 (nop : List (word (Fin 8))) (ls : List line) :
    ¬EVERY is_Label ls → SUM (MAP line_len (add_nop nop ls)) = SUM (MAP line_len ls) + 1 := by
  induction ls with
  | nil => simp [EVERY]
  | cons x xs ih =>
    cases x <;> simp [EVERY, is_Label, add_nop, MAP, SUM, line_len] at *
    all_goals intros; first | rw [ih (by assumption)]; omega | omega

/- HOL4: ∀nop ls. EVERY is_Label ls ⇒ SUM (MAP line_len (add_nop nop ls)) = SUM (MAP line_len ls) -/
theorem line_len_add_nop (nop : List (word (Fin 8))) (ls : List line) :
    EVERY is_Label ls → SUM (MAP line_len (add_nop nop ls)) = SUM (MAP line_len ls) := by
  induction ls with
  | nil => simp [add_nop]
  | cons x xs ih =>
    cases x <;> simp [EVERY, is_Label, add_nop, MAP, SUM, line_len] at *
    exact ih

/- HOL4: ∀nop l1 l2. add_nop nop (l1 ++ l2) = if EVERY is_Label l1 then l1 ++ add_nop nop l2 else add_nop nop l1 ++ l2 -/
theorem add_nop_append (nop : List (word (Fin 8))) (l1 : List line) (l2 : List line) :
    add_nop nop (APPEND l1 l2) = if EVERY is_Label l1 then APPEND l1 (add_nop nop l2) else APPEND (add_nop nop l1) l2 := by
  induction l1 with
  | nil => simp [APPEND, EVERY]
  | cons x xs ih =>
    cases x <;> simp [APPEND, add_nop, EVERY, is_Label] at *
    rw [ih]
    split <;> rfl

/- HOL4: ∀nop acc. EXISTS ($¬ ∘ is_Label) (add_nop nop acc) ⇔ EXISTS ($¬ ∘ is_Label) acc -/
theorem EXISTS_not_Label_add_nop (nop : List (word (Fin 8))) (acc : List line) :
    EXISTS ((fun x => ¬x) ∘ is_Label) (add_nop nop acc) = EXISTS ((fun x => ¬x) ∘ is_Label) acc := by
  induction acc with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [add_nop, EXISTS, is_Label, Function.comp_apply] <;> exact Iff.of_eq ih

/- HOL4: ∀nop acc. EVERY is_Label (add_nop nop acc) ⇔ EVERY is_Label acc -/
theorem EVERY_is_Label_add_nop_preserved (nop : List (word (Fin 8))) (acc : List line) :
    EVERY is_Label (add_nop nop acc) = EVERY is_Label acc := by
  induction acc with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [add_nop, EVERY, is_Label, ih]

/- HOL4: ∀nop ls. EVERY is_Label ls ⇒ add_nop nop ls = ls -/
theorem EVERY_is_Label_add_nop (nop : List (word (Fin 8))) (ls : List line) :
    EVERY is_Label ls → add_nop nop ls = ls := by
  induction ls with
  | nil => simp [add_nop]
  | cons x xs ih => cases x <;> simp [add_nop, EVERY, is_Label] <;> exact ih

/- HOL4: ∀pos lines acc.
    SND (lines_upd_lab_len pos lines acc) =
    pos + SUM (MAP line_len (FST (lines_upd_lab_len pos lines acc))) − SUM (MAP line_len acc) -/
theorem SND_lines_upd_lab_len (pos : Nat) (lines : List line) (acc : List line) :
    Prod.snd (lines_upd_lab_len pos lines acc) =
      pos + SUM (MAP line_len (Prod.fst (lines_upd_lab_len pos lines acc))) - SUM (MAP line_len acc) := by
  induction lines generalizing pos acc with
  | nil => simp [lines_upd_lab_len, MAP, List.map_reverse, Aux.M17PartJ.sumRev]
  | cons x xs ih =>
    cases x <;> simp only [lines_upd_lab_len] <;>
      rw [ih] <;> simp only [MAP, List.map_cons, SUM, line_len] <;> omega

/- HOL4: ∀ls ls' h. LIST_REL line_similar ls ls' ⇒ LIST_REL line_similar ls (add_nop h ls') -/
theorem line_similar_add_nop (ls : List line) (ls' : List line) (h : List (word (Fin 8))) :
    LIST_REL line_similar ls ls' → LIST_REL line_similar ls (add_nop h ls') := by
  induction ls' generalizing ls with
  | nil => simp [add_nop]
  | cons x xs ih =>
    cases ls with
    | nil => simp [LIST_REL]
    | cons y ys =>
      cases x <;> cases y <;> simp [LIST_REL, add_nop, line_similar]
      exact fun h₁ h₂ r => ⟨⟨h₁, h₂⟩, ih ys r⟩

/- HOL4: ∀nop l2 aux l1. LIST_REL line_similar l1 (REVERSE aux ++ l2) ⇒ LIST_REL line_similar l1 (pad_section nop l2 aux) -/
theorem line_similar_pad_section (nop : List (word (Fin 8))) (l2 : List line) (aux : List line) (l1 : List line) :
    LIST_REL line_similar l1 (APPEND (REVERSE aux) l2) → LIST_REL line_similar l1 (pad_section nop l2 aux) := by
  have rel := Aux.M17PartJ.shapeRel line_similar (by
    intro x y
    cases x <;> cases y <;> simp [line_similar, Aux.M17PartJ.shape])
  simp only [rel, Aux.M17PartJ.mapPad, APPEND, REVERSE, imp_self]

/- HOL4: ∀code1 code2. code_similar code1 code2 ⇒ code_similar code1 (pad_code nop code2) -/
theorem code_similar_pad_code (nop : List (word (Fin 8))) (code1 : List sec) (code2 : List sec) :
    code_similar code1 code2 → code_similar code1 (pad_code nop code2) := by
  induction code2 generalizing code1 with
  | nil => simp [pad_code]
  | cons y ys ih =>
    cases y with
    | Section k lines md =>
      cases code1 with
      | nil => simp [code_similar]
      | cons x xs =>
        cases x
        simp only [code_similar, pad_code]
        rintro ⟨r, h, e⟩
        exact ⟨ih xs r, line_similar_pad_section nop lines [] _ h, e⟩

/- HOL4: ∀ls ls'. LIST_REL line_similar ls ls' ⇔ LIST_REL line_similar (MAP (enc_line enc len) ls) ls' -/
theorem LIST_REL_enc_line (enc : asm.asm → List (word (Fin 8))) (len : Nat) (ls : List line) (ls' : List line) :
    LIST_REL line_similar ls ls' = LIST_REL line_similar (MAP (enc_line enc len) ls) ls' := by
  induction ls generalizing ls' with
  | nil => rfl
  | cons x xs ih =>
    cases ls' with
    | nil => simp [MAP, LIST_REL]
    | cons y ys =>
      simp only [MAP, List.map_cons, LIST_REL, ← ih]
      cases x <;> cases y <;> rfl

/- HOL4: ∀code1 code2 n. code_similar (enc_sec_list n code1) code2 ⇔ code_similar code1 code2 -/
theorem code_similar_enc_sec_list (code1 : List sec) (code2 : List sec) (n : asm.asm → List (word (Fin 8))) :
    code_similar (enc_sec_list n code1) code2 = code_similar code1 code2 := by
  induction code1 generalizing code2 with
  | nil => rfl
  | cons x xs ih =>
    cases x
    cases code2 with
    | nil => rfl
    | cons y ys =>
      cases y
      simp only [enc_sec_list, MAP, List.map_cons, lab_to_target.enc_sec, code_similar]
      simp only [enc_sec_list, MAP] at ih
      rw [← LIST_REL_enc_line, ih]

/- HOL4: ∀labs ffis pos enc lines acc ok lines' ok' curr.
    enc_lines_again labs ffis pos enc lines (acc,ok) = (lines',ok') ⇒ LIST_REL line_similar curr (REVERSE acc) ⇒ LIST_REL line_similar (curr ++ lines) lines' -/
theorem enc_lines_again_IMP_similar (labs : spt (spt Nat)) (ffis : List ffiname) (pos : Nat) (enc : asm.asm → List (word (Fin 8))) (lines : List line) (acc : List line) (ok : Prop) (lines' : List line) (ok' : Nat × Prop) (curr : List line) :
    enc_lines_again labs ffis pos enc lines (acc, ok) = (lines', ok') →
      LIST_REL line_similar curr (REVERSE acc) → LIST_REL line_similar (APPEND curr lines) lines' := by
  have rel := Aux.M17PartJ.shapeRel line_similar (by
    intro x y
    cases x <;> cases y <;> simp [line_similar, Aux.M17PartJ.shape])
  intro e h
  have hm := Aux.M17PartJ.mapEnc labs ffis pos enc lines acc ok
  rw [e] at hm
  rw [rel] at h ⊢
  simpa only [APPEND, List.map_append, h, REVERSE] using hm.symm

/- HOL4: ∀pos labs ffis enc code code1 ok. enc_secs_again pos labs ffis enc code = (code1,ok) ⇒ code_similar code code1 -/
theorem enc_secs_again_IMP_similar (pos : Nat) (labs : spt (spt Nat)) (ffis : List ffiname) (enc : asm.asm → List (word (Fin 8))) (code : List sec) (code1 : List sec) (ok : Prop) :
    enc_secs_again pos labs ffis enc code = (code1, ok) → code_similar code code1 := by
  induction code generalizing pos code1 ok with
  | nil =>
    simp only [enc_secs_again, Prod.mk.injEq]
    rintro ⟨rfl, rfl⟩
    trivial
  | cons x xs ih =>
    cases x with
    | Section k ls md =>
      rw [enc_secs_again]
      generalize he : enc_lines_again labs ffis pos enc ls ([], True) = t
      obtain ⟨ys, p, b⟩ := t
      dsimp only
      generalize ht : enc_secs_again p labs ffis enc xs = u
      obtain ⟨zs, c⟩ := u
      simp only [Prod.mk.injEq]
      rintro ⟨rfl, rfl⟩
      exact ⟨ih p zs c ht, enc_lines_again_IMP_similar labs ffis pos enc ls [] True ys
        (p, b) [] he (by trivial), rfl⟩

/- HOL4: ∀l aux pos l1. LIST_REL line_similar (FST (lines_upd_lab_len pos l [])) l1 ⇔ LIST_REL line_similar l l1 -/
theorem line_similar_lines_upd_lab_len {α : Type} (l : List line) (aux : α) (pos : Nat) (l1 : List line) :
    LIST_REL line_similar (Prod.fst (lines_upd_lab_len pos l [])) l1 = LIST_REL line_similar l l1 := by
  have rel := Aux.M17PartJ.shapeRel line_similar (by
    intro x y
    cases x <;> cases y <;> simp [line_similar, Aux.M17PartJ.shape])
  simp [rel, Aux.M17PartJ.mapUpd]

/- HOL4: ∀code pos code1. code_similar (upd_lab_len pos code) code1 ⇔ code_similar code code1 -/
theorem code_similar_upd_lab_len (code : List sec) (pos : Nat) (code1 : List sec) :
    code_similar (upd_lab_len pos code) code1 = code_similar code code1 := by
  induction code generalizing pos code1 with
  | nil => rfl
  | cons x xs ih =>
    cases x
    cases code1 with
    | nil => rfl
    | cons y ys =>
      cases y
      simp only [upd_lab_len, code_similar, ih, line_similar_lines_upd_lab_len _ ()]

/- HOL4: ∀pos lines aux. LIST_REL line_similar (FST (lines_upd_lab_len pos lines aux)) (REVERSE aux ++ lines) -/
theorem lines_upd_lab_len_similar (pos : Nat) (lines : List line) (aux : List line) :
    LIST_REL line_similar (Prod.fst (lines_upd_lab_len pos lines aux)) (APPEND (REVERSE aux) lines) := by
  have rel := Aux.M17PartJ.shapeRel line_similar (by
    intro x y
    cases x <;> cases y <;> simp [line_similar, Aux.M17PartJ.shape])
  rw [rel]
  exact Aux.M17PartJ.mapUpd pos lines aux

/- HOL4: ∀c1 c2. code_similar c1 c2 ⇒ MAP Section_num c1 = MAP Section_num c2 -/
theorem code_similar_MAP_Section_num (c1 : List sec) (c2 : List sec) :
    code_similar c1 c2 → MAP Section_num c1 = MAP Section_num c2 := by
  induction c1 generalizing c2 with
  | nil => cases c2 <;> simp [code_similar, MAP]
  | cons x xs ih =>
    cases x
    cases c2 with
    | nil => simp [code_similar]
    | cons y ys =>
      cases y
      simp only [code_similar, MAP, List.map_cons, Section_num]
      rintro ⟨r, _, rfl⟩
      exact congrArg _ (ih ys r)

/- HOL4: ∀code1 code2.
    code_similar code1 code2 ⇒ MAP (extract_labels ∘ Section_lines) code1 = MAP (extract_labels ∘ Section_lines) code2 -/
theorem code_similar_extract_labels (code1 : List sec) (code2 : List sec) :
    code_similar code1 code2 → MAP (extract_labels ∘ Section_lines) code1 = MAP (extract_labels ∘ Section_lines) code2 := by
  have rel := Aux.M17PartJ.shapeRel line_similar (by
    intro x y
    cases x <;> cases y <;> simp [line_similar, Aux.M17PartJ.shape])
  induction code1 generalizing code2 with
  | nil => cases code2 <;> simp [code_similar, MAP]
  | cons x xs ih =>
    cases x with
    | Section k ls md =>
      cases code2 with
      | nil => simp [code_similar]
      | cons y ys =>
        cases y with
        | Section j rs nd =>
          simp only [code_similar, rel, MAP, List.map_cons, Function.comp_apply, Section_lines]
          rintro ⟨ht, hl, _⟩
          rw [← Aux.M17PartJ.extractShape ls, hl, Aux.M17PartJ.extractShape]
          exact congrArg _ (ih ys ht)

/- HOL4: ∀l1 l2 c1 c2. code_similar c1 c2 ⇒ loc_to_pc l1 l2 c1 = loc_to_pc l1 l2 c2 -/
theorem code_similar_loc_to_pc (l1 : Nat) (l2 : Nat) (c1 : List sec) (c2 : List sec) :
    code_similar c1 c2 → loc_to_pc l1 l2 c1 = loc_to_pc l1 l2 c2 := by
  have rel := Aux.M17PartJ.shapeRel line_similar (by
    intro x y
    cases x <;> cases y <;> simp [line_similar, Aux.M17PartJ.shape])
  induction c1 generalizing c2 with
  | nil => cases c2 <;> simp [code_similar]
  | cons x xs ih =>
    cases x with
    | Section k ls md =>
      cases c2 with
      | nil => simp [code_similar]
      | cons y ys =>
        cases y with
        | Section j rs nd =>
          simp only [code_similar, rel]
          rintro ⟨ht, hl, rfl⟩
          rw [← Aux.M17PartJ.locShape l1 l2 k md ls, hl, Aux.M17PartJ.locShape]
          exact Aux.M17PartJ.locTail _ _ _ _ _ _ _ _ (ih ys ht)

/- HOL4: ∀enc code. EVERY sec_labels_ok code ⇒ EVERY sec_labels_ok (enc_sec_list enc code) -/
theorem enc_sec_list_sec_labels_ok (enc : asm.asm → List (word (Fin 8))) (code : List sec) :
    EVERY sec_labels_ok code → EVERY sec_labels_ok (enc_sec_list enc code) := by
  apply Aux.M17PartJ.everyEncSec
  intro k xs md
  simp only [sec_labels_ok]
  induction xs with
  | nil => exact id
  | cons x xs ih =>
    cases x <;> simp only [EVERY, List.map_cons, enc_line, sec_label_ok] <;>
      exact fun h => ⟨h.1, ih h.2⟩

/- HOL4: ∀labs ffis pos enc lines acc ok res ok' k.
    enc_lines_again labs ffis pos enc lines (acc,ok) = (res,ok') ∧ EVERY (sec_label_ok k) acc ∧ EVERY (sec_label_ok k) lines ⇒ EVERY (sec_label_ok k) res -/
theorem enc_lines_again_sec_labels_ok (labs : spt (spt Nat)) (ffis : List ffiname) (pos : Nat) (enc : asm.asm → List (word (Fin 8))) (lines : List line) (acc : List line) (ok : Prop) (res : List line) (ok' : Nat × Prop) (k : Nat) :
    enc_lines_again labs ffis pos enc lines (acc, ok) = (res, ok') ∧
        EVERY (sec_label_ok k) acc ∧ EVERY (sec_label_ok k) lines →
      EVERY (sec_label_ok k) res := by
  rintro ⟨e, ha, hl⟩
  have hm := Aux.M17PartJ.mapEnc labs ffis pos enc lines acc ok
  rw [e] at hm
  rw [← Aux.M17PartJ.labelsShape k res, hm, Aux.M17PartJ.labelsShape,
    Aux.M17PartJ.everyAppend, Aux.M17PartJ.everyRev]
  exact ⟨ha, hl⟩

/- HOL4: ∀pos ffis labs enc ls res ok k.
    enc_secs_again pos ffis labs enc ls = (res,ok) ∧ EVERY sec_labels_ok ls ⇒ EVERY sec_labels_ok res -/
theorem enc_secs_again_sec_labels_ok {α : Type} (pos : Nat) (ffis : spt (spt Nat)) (labs : List ffiname) (enc : asm.asm → List (word (Fin 8))) (ls : List sec) (res : List sec) (ok : Prop) (k : α) :
    enc_secs_again pos ffis labs enc ls = (res, ok) ∧ EVERY sec_labels_ok ls → EVERY sec_labels_ok res := by
  rintro ⟨e, h⟩
  have hp := Aux.M17PartJ.everyAgainSec ffis labs enc sec_labels_ok (by
    intro p j xs md hx
    exact enc_lines_again_sec_labels_ok ffis labs p enc xs [] True _ _ j
      ⟨rfl, by trivial, hx⟩) pos ls h
  rwa [e] at hp

/- HOL4: ∀pos lines acc k. EVERY (sec_label_ok k) lines ∧ EVERY (sec_label_ok k) acc ⇒ EVERY (sec_label_ok k) (FST (lines_upd_lab_len pos lines acc)) -/
theorem lines_upd_lab_len_sec_label_ok (pos : Nat) (lines : List line) (acc : List line) (k : Nat) :
    EVERY (sec_label_ok k) lines ∧ EVERY (sec_label_ok k) acc →
      EVERY (sec_label_ok k) (Prod.fst (lines_upd_lab_len pos lines acc)) := by
  rintro ⟨hl, ha⟩
  rw [← Aux.M17PartJ.labelsShape, Aux.M17PartJ.mapUpd, Aux.M17PartJ.labelsShape,
    Aux.M17PartJ.everyAppend, Aux.M17PartJ.everyRev]
  exact ⟨ha, hl⟩

/- HOL4: ∀n ls. EVERY sec_labels_ok ls ⇒ EVERY sec_labels_ok (upd_lab_len n ls) -/
theorem upd_lab_len_sec_labels_ok (n : Nat) (ls : List sec) :
    EVERY sec_labels_ok ls → EVERY sec_labels_ok (upd_lab_len n ls) := by
  apply Aux.M17PartJ.everyUpdSec
  intro p k xs md hx
  exact lines_upd_lab_len_sec_label_ok p xs [] k ⟨hx, by trivial⟩

/- HOL4: ∀nop aux. EVERY (sec_label_ok k) aux ⇒ EVERY (sec_label_ok k) (add_nop nop aux) -/
theorem add_nop_sec_label_ok (k : Nat) (nop : List (word (Fin 8))) (aux : List line) :
    EVERY (sec_label_ok k) aux → EVERY (sec_label_ok k) (add_nop nop aux) := by
  rw [← Aux.M17PartJ.labelsShape k (add_nop nop aux), Aux.M17PartJ.mapAdd,
    Aux.M17PartJ.labelsShape]
  exact id

/- HOL4: ∀nop xs acc k. EVERY (sec_label_ok k) xs ∧ EVERY (sec_label_ok k) acc ⇒ EVERY (sec_label_ok k) (pad_section nop xs acc) -/
theorem pad_section_sec_label_ok (nop : List (word (Fin 8))) (xs : List line) (acc : List line) (k : Nat) :
    EVERY (sec_label_ok k) xs ∧ EVERY (sec_label_ok k) acc → EVERY (sec_label_ok k) (pad_section nop xs acc) := by
  rintro ⟨hl, ha⟩
  rw [← Aux.M17PartJ.labelsShape, Aux.M17PartJ.mapPad, Aux.M17PartJ.labelsShape,
    Aux.M17PartJ.everyAppend, Aux.M17PartJ.everyRev]
  exact ⟨ha, hl⟩

/- HOL4: ∀nop code. EVERY sec_labels_ok code ⇒ EVERY sec_labels_ok (pad_code nop code) -/
theorem pad_code_sec_labels_ok (nop : List (word (Fin 8))) (code : List sec) :
    EVERY sec_labels_ok code → EVERY sec_labels_ok (pad_code nop code) := by
  induction code with
  | nil => exact id
  | cons x xs ih =>
    cases x with
    | Section k ls md =>
      intro h
      exact ⟨pad_section_sec_label_ok nop ls [] k ⟨h.1, by trivial⟩, ih h.2⟩

/- HOL4: ∀code. EVERY sec_labels_ok (filter_skip code) ⇔ EVERY sec_labels_ok code -/
theorem sec_labels_ok_filter_skip (code : List sec) :
    EVERY sec_labels_ok (filter_skip code) = EVERY sec_labels_ok code := by
  induction code with
  | nil => rfl
  | cons x xs ih =>
    cases x
    simp only [filter_skip, EVERY, sec_labels_ok, Aux.M17PartJ.labelsFilter, ih]

/- HOL4: ∀ls. all_encd0 enc (enc_sec_list enc ls) -/
theorem enc_sec_list_encd0 (enc : asm.asm → List (word (Fin 8))) (ls : List sec) :
    EVERY (sec_encd0 enc) (enc_sec_list enc ls) := by
  unfold enc_sec_list
  dsimp only [MAP]
  induction ls with
  | nil => trivial
  | cons x xs ih =>
    cases x with
    | Section k lines md =>
      refine ⟨?_, ih⟩
      simp only [lab_to_target.enc_sec, sec_encd0, MAP]
      induction lines with
      | nil => trivial
      | cons l ls hl =>
        refine ⟨?_, hl⟩
        cases l <;> simp [enc_line, line_encd0, LENGTH]
        exact ⟨0, rfl⟩

/- HOL4: ∀labs ffis pos enc lines acc ok res ok'.
    enc_lines_again labs ffis pos enc lines (acc,ok) = (res,ok') ∧ EVERY (line_encd0 enc) lines ∧
    EVERY (line_encd0 enc) acc ⇒
    EVERY (line_encd0 enc) res -/
theorem enc_lines_again_encd0 (labs : spt (spt Nat)) (ffis : List ffiname) (pos : Nat) (enc : asm.asm → List (word (Fin 8))) (lines : List line) (acc : List line) (ok : Prop) (res : List line) (ok' : Nat × Prop) :
    enc_lines_again labs ffis pos enc lines (acc, ok) = (res, ok') ∧
        EVERY (line_encd0 enc) lines ∧ EVERY (line_encd0 enc) acc →
      EVERY (line_encd0 enc) res := by
  rintro ⟨e, hl, ha⟩
  have step : ∀ a w bs l w', line_encd0 enc (LabAsm a w bs l) →
      let bs' := enc (lab_to_target.lab_inst w' a)
      line_encd0 enc (LabAsm a w' bs' (MAX bs'.length l)) := by
    simp only [line_encd0, LENGTH, MAX]
    rintro a w bs l w' ⟨_, _, old⟩
    refine ⟨trivial, ?_, ?_⟩
    · split <;> omega
    · split
      · exact old
      · exact ⟨w', rfl⟩
  have hp := Aux.M17PartJ.everyAgainLine labs ffis enc _ step pos lines acc ok hl ha
  rwa [e] at hp

/- HOL4: ∀pos labs ffis enc ls res ok. enc_secs_again pos labs ffis enc ls = (res,ok) ∧ all_encd0 enc ls ⇒ all_encd0 enc res -/
theorem enc_secs_again_encd0 (pos : Nat) (labs : spt (spt Nat)) (ffis : List ffiname) (enc : asm.asm → List (word (Fin 8))) (ls : List sec) (res : List sec) (ok : Prop) :
    enc_secs_again pos labs ffis enc ls = (res, ok) ∧ EVERY (sec_encd0 enc) ls → EVERY (sec_encd0 enc) res := by
  rintro ⟨e, h⟩
  have hp := Aux.M17PartJ.everyAgainSec labs ffis enc (sec_encd0 enc) (by
    intro p k xs md hx
    exact enc_lines_again_encd0 labs ffis p enc xs [] True _ _ ⟨rfl, hx, by trivial⟩)
    pos ls h
  rwa [e] at hp

/- HOL4: ∀pos ls acc.
    EVERY (line_encd0 enc) ls ∧ EVERY (line_encd0 enc) acc ⇒ EVERY (line_encd0 enc) (FST (lines_upd_lab_len pos ls acc)) -/
theorem lines_upd_lab_len_encd0 (enc : asm.asm → List (word (Fin 8))) (pos : Nat) (ls : List line) (acc : List line) :
    EVERY (line_encd0 enc) ls ∧ EVERY (line_encd0 enc) acc →
      EVERY (line_encd0 enc) (Prod.fst (lines_upd_lab_len pos ls acc)) := by
  rintro ⟨hl, ha⟩
  exact Aux.M17PartJ.everyUpdLine (line_encd0 enc) (by simp [line_encd0]) pos ls acc hl ha

/- HOL4: ∀pos ss. all_encd0 enc ss ⇒ all_encd0 enc (upd_lab_len pos ss) -/
theorem upd_lab_len_encd0 (enc : asm.asm → List (word (Fin 8))) (pos : Nat) (ss : List sec) :
    EVERY (sec_encd0 enc) ss → EVERY (sec_encd0 enc) (upd_lab_len pos ss) := by
  apply Aux.M17PartJ.everyUpdSec
  intro p k xs md hx
  exact lines_upd_lab_len_encd0 enc p xs [] ⟨hx, by trivial⟩

/- HOL4: ∀pos ls acc. EVERY label_one acc ⇒ EVERY label_one (FST (lines_upd_lab_len pos ls acc)) -/
theorem lines_upd_lab_len_label_one (pos : Nat) (ls : List line) (acc : List line) :
    EVERY label_one acc → EVERY label_one (Prod.fst (lines_upd_lab_len pos ls acc)) := by
  induction ls generalizing pos acc with
  | nil =>
    intro ha
    exact (Aux.M17PartJ.everyRev label_one acc).mpr ha
  | cons x xs ih =>
    intro ha
    cases x <;> simp only [lines_upd_lab_len] <;> apply ih <;>
      simp [EVERY, label_one, ha]
    split <;> decide

/- HOL4: ∀pos ss. EVERY sec_label_one (upd_lab_len pos ss) -/
theorem upd_lab_len_label_one (pos : Nat) (ss : List sec) : EVERY sec_label_one (upd_lab_len pos ss) := by
  induction ss generalizing pos with
  | nil => trivial
  | cons x xs ih =>
    cases x with
    | Section k ls md =>
      exact ⟨lines_upd_lab_len_label_one pos ls [] (by trivial),
        ih (lines_upd_lab_len pos ls []).2⟩

/- HOL4: ∀labs ffis pos enc ls res ok.
    enc_lines_again_simp labs ffis pos enc ls = (res,ok) ∧ EVERY label_one ls ⇒ EVERY label_one res -/
theorem enc_lines_again_simp_label_one (labs : spt (spt Nat)) (ffis : List ffiname) (pos : Nat) (enc : asm.asm → List (word (Fin 8))) (ls : List line) (res : List line) (ok : Prop) :
    enc_lines_again_simp labs ffis pos enc ls = (res, ok) ∧ EVERY label_one ls → EVERY label_one res := by
  rintro ⟨e, hl⟩
  suffices h : EVERY label_one (enc_lines_again_simp labs ffis pos enc ls).1 by
    rwa [e] at h
  clear e
  induction ls generalizing pos with
  | nil => trivial
  | cons x xs ih =>
    cases x with
    | Label _ _ l | Asm _ _ l => exact ⟨hl.1, ih (pos + l) hl.2⟩
    | LabAsm a w bs l =>
      simp only [enc_lines_again_simp]
      split <;> exact ⟨by trivial, ih _ hl.2⟩

/- HOL4: ∀pos labs ffis enc lines res ok.
    enc_secs_again pos labs ffis enc lines = (res,ok) ∧ EVERY sec_label_one lines ⇒ EVERY sec_label_one res -/
theorem enc_secs_again_label_one (pos : Nat) (labs : spt (spt Nat)) (ffis : List ffiname) (enc : asm.asm → List (word (Fin 8))) (lines : List sec) (res : List sec) (ok : Prop) :
    enc_secs_again pos labs ffis enc lines = (res, ok) ∧ EVERY sec_label_one lines → EVERY sec_label_one res := by
  rintro ⟨e, hl⟩
  have hp := Aux.M17PartJ.everyAgainSec labs ffis enc sec_label_one (by
    intro p k xs md hx
    exact Aux.M17PartJ.everyAgainLine labs ffis enc label_one (by simp [label_one])
      p xs [] True hx (by trivial)) pos lines hl
  rwa [e] at hp

/- HOL4: ∀nop ls acc.
    LENGTH nop = 1 ∧ EVERY label_one ls ∧ EVERY line_length_leq ls ∧ ¬EVERY is_Label acc ∧
    SUM (MAP line_length acc) = SUM (MAP line_len acc) ⇒
    SUM (MAP line_length (pad_section nop ls acc)) = SUM (MAP line_len ls) + SUM (MAP line_len acc) -/
theorem line_length_pad_section1 (nop : List (word (Fin 8))) (ls : List line) (acc : List line) :
    LENGTH nop = 1 ∧
        EVERY label_one ls ∧
          EVERY line_length_leq ls ∧ ¬EVERY is_Label acc ∧ SUM (MAP line_length acc) = SUM (MAP line_len acc) →
      SUM (MAP line_length (pad_section nop ls acc)) = SUM (MAP line_len ls) + SUM (MAP line_len acc) := by
  induction ls generalizing acc with
  | nil =>
    rintro ⟨_, _, _, _, he⟩
    simpa [pad_section, MAP, List.map_reverse, Aux.M17PartJ.sumRev, SUM] using he
  | cons x xs ih =>
    rintro ⟨hn, ⟨hx, ho⟩, ⟨hb, hl⟩, ha, he⟩
    cases x with
    | Label k i l =>
      rw [pad_section]
      split
      · subst l
        rw [ih _ ⟨hn, ho, hl, by simpa [EVERY, is_Label] using ha,
          by simpa [MAP, SUM, line_length, line_len] using he⟩]
        simp [MAP, SUM, line_len]
      · have hl1 : l = 1 := by simp only [label_one] at hx; omega
        have he' : SUM (MAP line_length (add_nop nop acc)) =
            SUM (MAP line_len (add_nop nop acc)) := by
          rw [Aux.M17PartJ.lengthAdd nop acc hn ha, line_len_add_nop1 nop acc ha, he]
        rw [ih _ ⟨hn, ho, hl, by simpa [EVERY, is_Label, EVERY_is_Label_add_nop_preserved] using ha,
          by simpa [MAP, SUM, line_length, line_len] using he'⟩]
        simp only [MAP, List.map_cons, SUM, line_len, line_len_add_nop1 nop acc ha]
        omega
    | Asm a bs l | LabAsm a w bs l =>
      have hp := Aux.M17PartJ.paddedLength nop bs l hn hb
      rw [pad_section, ih _ ⟨hn, ho, hl, by simp [EVERY, is_Label],
        by simp only [MAP, List.map_cons, SUM, line_length, line_len, hp]; rw [he]⟩]
      simp only [MAP, List.map_cons, SUM, line_len]
      omega

/- HOL4: ∀nop xs aux.
    LENGTH nop = 1 ∧ EVERY label_one xs ∧ ¬EVERY is_Label aux ⇒
    SUM (MAP line_len (pad_section nop xs aux)) = SUM (MAP line_len xs) + SUM (MAP line_len aux) -/
theorem line_len_pad_section1 (nop : List (word (Fin 8))) (xs : List line) (aux : List line) :
    LENGTH nop = 1 ∧ EVERY label_one xs ∧ ¬EVERY is_Label aux →
      SUM (MAP line_len (pad_section nop xs aux)) = SUM (MAP line_len xs) + SUM (MAP line_len aux) := by
  induction xs generalizing aux with
  | nil =>
    simp [pad_section, MAP, List.map_reverse, Aux.M17PartJ.sumRev, SUM]
  | cons x xs ih =>
    rintro ⟨hn, ⟨hx, hl⟩, ha⟩
    cases x with
    | Label k i l =>
      rw [pad_section]
      split
      · subst l
        rw [ih _ ⟨hn, hl, by simpa [EVERY, is_Label] using ha⟩]
        simp [MAP, SUM, line_len]
      · have hl1 : l = 1 := by simp only [label_one] at hx; omega
        rw [ih _ ⟨hn, hl, by simpa [EVERY, is_Label, EVERY_is_Label_add_nop_preserved] using ha⟩]
        simp only [MAP, List.map_cons, SUM, line_len, line_len_add_nop1 nop aux ha]
        omega
    | Asm _ _ _ | LabAsm _ _ _ _ =>
      rw [pad_section, ih _ ⟨hn, hl, by simp [EVERY, is_Label]⟩]
      simp only [MAP, List.map_cons, SUM, line_len]
      omega

/- HOL4: ∀enc labs ffis pos l. line_encd enc labs ffis pos l ⇒ line_length_leq l -/
theorem line_encd_length_leq (enc : asm.asm → List (word (Fin 8))) (labs : spt (spt Nat)) (ffis : List ffiname) (pos : Nat) (l : line) :
    line_encd enc labs ffis pos l → line_length_leq l := by
  cases l with
  | Label => exact fun _ => trivial
  | Asm => exact fun h => Nat.le_of_eq h.2.symm
  | LabAsm a => cases a <;> exact fun h => h.2

/- HOL4: ∀enc labs ffis pos ls. lines_encd enc labs ffis pos ls ⇒ EVERY line_length_leq ls -/
theorem lines_encd_length_leq (enc : asm.asm → List (word (Fin 8))) (labs : spt (spt Nat)) (ffis : List ffiname) (pos : Nat) (ls : List line) :
    lines_encd enc labs ffis pos ls → EVERY line_length_leq ls := by
  induction ls generalizing pos with
  | nil => exact fun _ => trivial
  | cons l ls ih =>
    intro h
    exact ⟨line_encd_length_leq _ _ _ _ _ h.1, ih _ h.2⟩

/- HOL4: ∀enc labs ffis pos ls. all_encd enc labs ffis pos ls ⇒ all_length_leq ls -/
theorem all_encd_length_leq (enc : asm.asm → List (word (Fin 8))) (labs : spt (spt Nat)) (ffis : List ffiname) (pos : Nat) (ls : List sec) :
    all_encd enc labs ffis pos ls → EVERY sec_length_leq ls := by
  induction ls generalizing pos with
  | nil => exact fun _ => trivial
  | cons s ss ih =>
    cases s
    intro h
    exact ⟨lines_encd_length_leq _ _ _ _ _ h.1, ih _ h.2⟩

/- HOL4: ∀labs ffis pos enc lines res.
    enc_lines_again_simp labs ffis pos enc lines = (res,T) ∧ EVERY label_one lines ∧ EVERY (line_encd0 enc) lines ⇒
    lines_encd enc labs ffis pos res -/
theorem enc_lines_again_simp_encd (labs : spt (spt Nat)) (ffis : List ffiname) (pos : Nat) (enc : asm.asm → List (word (Fin 8))) (lines : List line) (res : List line) :
    enc_lines_again_simp labs ffis pos enc lines = (res, True) ∧ EVERY label_one lines ∧ EVERY (line_encd0 enc) lines →
      lines_encd enc labs ffis pos res := by
  have lab (p : Nat) (a : asm_with_lab) (w : Int) (bs : List (word (Fin 8))) (n : Nat)
      (he : enc (lab_to_target.lab_inst (lab_to_target.get_jump_offset a ffis labs p) a) = bs)
      (hl : LENGTH bs ≤ n) : line_encd enc labs ffis p (LabAsm a w bs n) := by
    cases a <;> simp [line_encd, lab_to_target.lab_inst, lab_to_target.get_jump_offset,
      lab_to_target.get_label, int_of_num, Nat.add_comm 3, hl] at he ⊢ <;> exact he
  induction lines generalizing pos res with
  | nil =>
    rintro ⟨h, _⟩
    have e : [] = res := congrArg Prod.fst h
    subst res
    trivial
  | cons x xs ih =>
    rintro ⟨h, h1, h0⟩
    rw [EVERY] at h1 h0
    cases x with
    | Label | Asm =>
      simp only [enc_lines_again_simp, Prod.mk.injEq] at h
      rw [← h.1]
      exact ⟨h0.1, ih _ _ ⟨Prod.ext rfl h.2, h1.2, h0.2⟩⟩
    | LabAsm a w bs n =>
      simp only [enc_lines_again_simp] at h
      split at h
      · rename_i eq
        subst w
        simp only [Prod.mk.injEq] at h
        rw [← h.1]
        exact ⟨lab _ _ _ _ _ h0.1.1 h0.1.2.1, ih _ _ ⟨Prod.ext rfl h.2, h1.2, h0.2⟩⟩
      · simp only [Prod.mk.injEq, eq_iff_iff, iff_true] at h
        rw [← h.1]
        exact ⟨lab _ _ _ _ _ rfl (by unfold MAX; split <;> omega),
          ih _ _ ⟨Prod.ext rfl (eq_true h.2.2), h1.2, h0.2⟩⟩

/- HOL4: ∀pos labs ffis enc ls res.
    enc_secs_again pos labs ffis enc ls = (res,T) ∧ EVERY sec_label_one ls ∧ all_encd0 enc ls ⇒
    all_encd enc labs ffis pos res -/
theorem enc_secs_again_encd (pos : Nat) (labs : spt (spt Nat)) (ffis : List ffiname) (enc : asm.asm → List (word (Fin 8))) (ls : List sec) (res : List sec) :
    enc_secs_again pos labs ffis enc ls = (res, True) ∧ EVERY sec_label_one ls ∧ EVERY (sec_encd0 enc) ls →
      all_encd enc labs ffis pos res := by
  induction ls generalizing pos res with
  | nil =>
    rintro ⟨h, _⟩
    have e : [] = res := congrArg Prod.fst h
    subst res
    trivial
  | cons s ss ih =>
    cases s with
    | Section k xs md =>
      rintro ⟨h, h1, h0⟩
      have eq := Aux.M17PartF.again_from_steps labs ffis enc
        (fun p => enc_lines_again_simp labs ffis p enc) (by intro; rfl) (by
          intro p x ys
          cases x <;> simp [enc_lines_again_simp, enc_lines_again]
          split <;> simp) pos xs
      simp only [enc_secs_again, eq, Prod.mk.injEq, eq_iff_iff, iff_true] at h
      rw [← h.1]
      rw [all_encd]
      refine ⟨enc_lines_again_simp_encd _ _ _ _ _ _ ⟨Prod.ext rfl (eq_true h.2.1), h1.1, h0.1⟩, ?_⟩
      have length_eq (ys : List line) (p : Nat) : sec_length ys p = p + SUM (MAP line_len ys) := by
        induction ys generalizing p with
        | nil => simp [sec_length, SUM, MAP]
        | cons y ys hy => cases y <;> simp [sec_length, hy, SUM, MAP, line_len, Nat.add_assoc]
      rw [← length_eq]
      exact ih _ _ ⟨Prod.ext rfl (eq_true h.2.2), h1.2, h0.2⟩

/- HOL4: ∀ls n. EVERY line_length_ok ls ⇒ sec_length ls n = SUM (MAP line_length ls) + n -/
theorem sec_length_sum_line_length (ls : List line) (n : Nat) :
    EVERY line_length_ok ls → sec_length ls n = SUM (MAP line_length ls) + n := by
  induction ls generalizing n with
  | nil => simp [sec_length, MAP, SUM]
  | cons x xs ih =>
    intro h
    have hx := h.1
    cases x <;> simp [line_length_ok, line_bytes, line_len, LENGTH] at hx <;>
      simp [sec_length, ih _ h.2, SUM, MAP, line_length, hx, LENGTH] <;> omega

/- HOL4: ∀xs. EVERY label_zero (add_nop nop xs) ⇔ EVERY label_zero xs -/
theorem EVERY_label_zero_add_nop (nop : List (word (Fin 8))) (xs : List line) :
    EVERY label_zero (add_nop nop xs) = EVERY label_zero xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [add_nop, EVERY, label_zero, ih]

/- HOL4: ∀nop xs aux. EVERY label_zero aux ⇒ EVERY label_zero (pad_section nop xs aux) -/
theorem EVERY_label_zero_pad_section (nop : List (word (Fin 8))) (xs : List line) (aux : List line) :
    EVERY label_zero aux → EVERY label_zero (pad_section nop xs aux) := by
  induction xs generalizing aux with
  | nil => simp [pad_section, Aux.M17PartF.every_reverse]
  | cons x xs ih =>
    intro h
    cases x <;> rw [pad_section] <;> apply ih <;>
      simp [EVERY, label_zero, h] <;> split <;> simp [EVERY_label_zero_add_nop, h]

/- HOL4: ∀nop ls. EVERY sec_label_zero (pad_code nop ls) -/
theorem EVERY_sec_label_zero_pad_code (nop : List (word (Fin 8))) (ls : List sec) :
    EVERY sec_label_zero (pad_code nop ls) := by
  induction ls with
  | nil => trivial
  | cons s ss ih =>
    cases s
    rw [pad_code]
    exact ⟨EVERY_label_zero_pad_section _ _ _ trivial, ih⟩

/- HOL4: ∀labs ffis pos enc ls res ok.
    enc_lines_again_simp labs ffis pos enc ls = (res,ok) ∧ EVERY label_zero ls ⇒ EVERY label_zero res -/
theorem enc_lines_again_simp_label_zero (labs : spt (spt Nat)) (ffis : List ffiname) (pos : Nat) (enc : asm.asm → List (word (Fin 8))) (ls : List line) (res : List line) (ok : Prop) :
    enc_lines_again_simp labs ffis pos enc ls = (res, ok) ∧ EVERY label_zero ls → EVERY label_zero res := by
  induction ls generalizing pos res ok with
  | nil =>
    rintro ⟨h, _⟩
    have e : [] = res := congrArg Prod.fst h
    subst res
    trivial
  | cons x xs ih =>
    rintro ⟨h, hz⟩
    cases x <;> simp only [enc_lines_again_simp] at h
    all_goals
      try split at h
    all_goals
      have e := congrArg Prod.fst h
      simp only at e
      subst res
      exact ⟨hz.1, ih _ _ _ ⟨rfl, hz.2⟩⟩

/- HOL4: ∀pos labs ffis enc lines res ok.
    enc_secs_again pos labs ffis enc lines = (res,ok) ∧ EVERY sec_label_zero lines ⇒ EVERY sec_label_zero res -/
theorem enc_secs_again_label_zero (pos : Nat) (labs : spt (spt Nat)) (ffis : List ffiname) (enc : asm.asm → List (word (Fin 8))) (lines : List sec) (res : List sec) (ok : Prop) :
    enc_secs_again pos labs ffis enc lines = (res, ok) ∧ EVERY sec_label_zero lines → EVERY sec_label_zero res := by
  induction lines generalizing pos res ok with
  | nil =>
    rintro ⟨h, _⟩
    have e : [] = res := congrArg Prod.fst h
    subst res
    trivial
  | cons s ss ih =>
    cases s with
    | Section k xs md =>
      rintro ⟨h, hz⟩
      have eq := Aux.M17PartF.again_from_steps labs ffis enc
        (fun p => enc_lines_again_simp labs ffis p enc) (by intro; rfl) (by
          intro p x ys
          cases x <;> simp [enc_lines_again_simp, enc_lines_again]
          split <;> simp) pos xs
      simp only [enc_secs_again, eq, Prod.mk.injEq] at h
      rw [← h.1]
      exact ⟨enc_lines_again_simp_label_zero _ _ _ _ _ _ _ ⟨rfl, hz.1⟩, ih _ _ _ ⟨rfl, hz.2⟩⟩

/- HOL4: ∀pos lines aux.
    enc_ok c ∧ enc = c.encode ∧ c.code_alignment ≠ 0 ∧ EVERY (line_encd0 enc) lines ∧ EVEN pos ∧ EVERY label_zero aux ⇒
    EVERY label_zero (FST (lines_upd_lab_len pos lines aux)) -/
theorem lines_upd_lab_len_encd0_label_zero (c : asm_config) (enc : asm.asm → List (word (Fin 8))) (pos : Nat) (lines : List line) (aux : List line) :
    enc_ok c ∧
        enc = asm_config.encode c ∧
          ¬asm_config.code_alignment c = 0 ∧ EVERY (line_encd0 enc) lines ∧ EVEN pos ∧ EVERY label_zero aux →
      EVERY label_zero (Prod.fst (lines_upd_lab_len pos lines aux)) := by
  rintro ⟨hc, rfl, ha, h, hp, hz⟩
  have add (a : asm.asm) (p : Nat) (he : EVEN p) : EVEN (p + (c.encode a).length) := by
    have := Aux.M17PartF.even_encode c hc ha a
    rw [Aux.M17PartF.even_iff] at he this ⊢
    omega
  induction lines generalizing pos aux with
  | nil => simpa only [lines_upd_lab_len, Aux.M17PartF.every_reverse] using hz
  | cons x xs ih =>
    have hx := h.1
    cases x with
    | Label =>
      simp only [lines_upd_lab_len, if_pos hp, Nat.add_zero]
      exact ih _ _ h.2 hp ⟨rfl, hz⟩
    | Asm b bs n =>
      rw [lines_upd_lab_len]
      refine ih _ _ h.2 ?_ ⟨trivial, hz⟩
      rw [hx.2, ← hx.1]
      exact add _ _ hp
    | LabAsm a w bs n =>
      rw [lines_upd_lab_len]
      refine ih _ _ h.2 ?_ ⟨trivial, hz⟩
      obtain ⟨w', hw⟩ := hx.2.2
      rw [hw]
      exact add _ _ hp

/- HOL4: ∀pos lines acc.
    (if NULL lines then EVEN pos ∧ EVEN (SUM (MAP line_len acc))
     else is_Label (LAST lines) ∧ EVEN (pos + SUM (MAP line_len acc))) ⇒
    EVEN (SUM (MAP line_len (FST (lines_upd_lab_len pos lines acc)))) -/
theorem EVEN_sec_length_lines_upd_lab_len (pos : Nat) (lines : List line) (acc : List line) :
    (if NULL lines then EVEN pos ∧ EVEN (SUM (MAP line_len acc))
      else is_Label (LAST lines) ∧ EVEN (pos + SUM (MAP line_len acc))) →
      EVEN (SUM (MAP line_len (Prod.fst (lines_upd_lab_len pos lines acc)))) := by
  have balance (xs acc : List line) (p : Nat) :
      p + SUM (MAP line_len (lines_upd_lab_len p xs acc).1) =
        (lines_upd_lab_len p xs acc).2 + SUM (MAP line_len acc) := by
    induction xs generalizing acc p with
    | nil => simp [lines_upd_lab_len, MAP, List.map_reverse, Aux.M17PartF.sum_reverse]
    | cons x xs ih =>
      cases x with
      | Label k l n =>
        let d := if EVEN p then 0 else 1
        have e := ih (Label k l d :: acc) (p + d)
        simp only [MAP, List.map_cons, SUM, line_len] at e
        rw [lines_upd_lab_len]
        unfold MAP
        dsimp [d] at e
        omega
      | Asm b bs n =>
        have e := ih (Asm b bs n :: acc) (p + n)
        simp only [MAP, List.map_cons, SUM, line_len] at e
        rw [lines_upd_lab_len]
        unfold MAP
        omega
      | LabAsm a w bs n =>
        have e := ih (LabAsm a w bs n :: acc) (p + n)
        simp only [MAP, List.map_cons, SUM, line_len] at e
        rw [lines_upd_lab_len]
        unfold MAP
        omega
  intro h
  split at h
  · rename_i hn
    cases lines with
    | nil => simpa [lines_upd_lab_len, MAP, List.map_reverse, Aux.M17PartF.sum_reverse] using h.2
    | cons => contradiction
  · rename_i hn
    have e := Aux.M17PartF.end_even lines acc pos hn h.1
    have b := balance lines acc pos
    have a := h.2
    rw [Aux.M17PartF.even_iff] at e a ⊢
    omega

/- HOL4: ∀pos code.
    enc_ok c ∧ enc = c.encode ∧ c.code_alignment ≠ 0 ∧ all_encd0 enc code ∧ EVEN pos ∧ EVERY sec_ends_with_label code ⇒
    EVERY sec_label_zero (upd_lab_len pos code) -/
theorem upd_lab_len_encd0_label_zero (c : asm_config) (enc : asm.asm → List (word (Fin 8))) (pos : Nat) (code : List sec) :
    enc_ok c ∧
        enc = asm_config.encode c ∧
          ¬asm_config.code_alignment c = 0 ∧ EVERY (sec_encd0 enc) code ∧ EVEN pos ∧ EVERY sec_ends_with_label code →
      EVERY sec_label_zero (upd_lab_len pos code) := by
  induction code generalizing pos with
  | nil => exact fun _ => trivial
  | cons s ss ih =>
    cases s with
    | Section k xs md =>
      rintro ⟨hc, he, ha, h, hp, hl⟩
      rw [upd_lab_len]
      exact ⟨lines_upd_lab_len_encd0_label_zero c enc pos xs [] ⟨hc, he, ha, h.1, hp, trivial⟩,
        ih _ ⟨hc, he, ha, h.2, Aux.M17PartF.end_even xs [] pos hl.1.1 hl.1.2, hl.2⟩⟩

/- HOL4: ∀pos lines. ¬EVERY is_Label lines ∧ EVERY label_zero lines ⇒ sec_pos_val 0 pos lines = SOME pos -/
theorem sec_pos_val_0 (pos : Nat) (lines : List line) :
    ¬EVERY is_Label lines ∧ EVERY label_zero lines → sec_pos_val 0 pos lines = some pos := by
  induction lines with
  | nil => simp [EVERY]
  | cons x xs ih =>
    cases x <;> simp [EVERY, label_zero, is_Label, sec_pos_val, line_length]
    rintro hn rfl hz
    exact ih ⟨hn, hz⟩

/- HOL4: ∀nop ls aux.
    EVERY label_zero ls ⇒ SUM (MAP line_len (pad_section nop ls aux)) = SUM (MAP line_len ls) + SUM (MAP line_len aux) -/
theorem line_len_pad_section0 (nop : List (word (Fin 8))) (ls : List line) (aux : List line) :
    EVERY label_zero ls → SUM (MAP line_len (pad_section nop ls aux)) = SUM (MAP line_len ls) + SUM (MAP line_len aux) := by
  induction ls generalizing aux with
  | nil => simp [pad_section, MAP, SUM, List.map_reverse, Aux.M17PartF.sum_reverse]
  | cons x xs ih =>
    intro h
    have hx := h.1
    cases x <;> simp only [label_zero] at hx <;>
      simp [pad_section, hx, ih _ h.2, MAP, SUM, line_len] <;> omega

/- HOL4: ∀xs pos. EVERY sec_label_zero xs ⇒ pos_val 0 pos xs = pos -/
theorem sec_label_zero_pos_val_0 (xs : List sec) (pos : Nat) :
    EVERY sec_label_zero xs → pos_val 0 pos xs = pos := by
  induction xs with
  | nil => simp [pos_val]
  | cons s ss ih =>
    cases s with
    | Section k ls md =>
      rintro h
      have hz := h.1
      have tail := ih h.2
      clear h
      induction ls with
      | nil => simpa only [pos_val] using tail
      | cons x xs step =>
        have hx := hz.1
        cases x <;> simp only [label_zero] at hx <;>
          simp [pos_val, is_Label, line_length, hx, step hz.2]

/- HOL4: ∀conf labs ffis n code. all_enc_ok conf labs ffis n code ⇒ EVERY sec_label_zero code -/
theorem all_enc_ok_imp_sec_label_zero (conf : asm_config) (labs : spt (spt Nat)) (ffis : List ffiname) (n : Nat) (code : List sec) :
    all_enc_ok conf labs ffis n code → EVERY sec_label_zero code := by
  induction code generalizing n with
  | nil => exact fun _ => trivial
  | cons s ss ih =>
    cases s with
    | Section k ls md =>
      induction ls generalizing n with
      | nil =>
        intro h
        rw [all_enc_ok] at h
        exact ⟨trivial, ih _ h.2⟩
      | cons x xs step =>
        intro h
        rw [all_enc_ok] at h
        have ht := step _ h.2
        refine ⟨⟨?_, ht.1⟩, ht.2⟩
        cases x with
        | Label => exact h.1.2
        | _ => trivial

/- HOL4: ∀c enc code.
    enc_ok c ∧ enc = c.encode ∧ all_encd0 enc code ∧ EVERY sec_label_zero code ⇒
    EVERY (sec_aligned (LENGTH (enc (Inst Skip)))) code -/
theorem all_encd0_aligned (c : asm_config) (enc : asm.asm → List (word (Fin 8))) (code : List sec) :
    enc_ok c ∧ enc = asm_config.encode c ∧ EVERY (sec_encd0 enc) code ∧ EVERY sec_label_zero code →
      EVERY (sec_aligned (LENGTH (enc (Inst Skip)))) code := by
  rintro ⟨hc, rfl, h, hz⟩
  have aligned (a : asm.asm) : LENGTH (c.encode a) % LENGTH (c.encode (Inst Skip)) = 0 := by
    rw [LENGTH, LENGTH, ← hc.1]
    exact (hc.2.1 a).1
  induction code with
  | nil => trivial
  | cons s ss ih =>
    cases s with
    | Section k ls md =>
      refine ⟨?_, ih h.2 hz.2⟩
      have he := h.1
      have hl := hz.1
      clear h hz
      induction ls with
      | nil => trivial
      | cons x xs step =>
        refine ⟨?_, step he.2 hl.2⟩
        have hx := he.1
        have z := hl.1
        cases x with
        | Label => simp [line_aligned, line_len, line_length, show _ = 0 from z]
        | Asm =>
          rw [line_encd0] at hx
          simp only [line_aligned, line_len, line_length, hx.2, ← hx.1, aligned, and_self]
        | LabAsm =>
          rw [line_encd0] at hx
          obtain ⟨w, hw⟩ := hx.2.2
          simp only [line_aligned, line_len, line_length, hw, ← hx.1, aligned, and_self]

/- HOL4: ∀labs ffis pos enc ls res ok.
    (∀a. LENGTH (enc a) MOD len = 0) ∧ enc_lines_again_simp labs ffis pos enc ls = (res,ok) ∧
    EVERY (line_aligned len) ls ⇒
    EVERY (line_aligned len) res -/
theorem enc_lines_again_simp_aligned (len : Nat) (labs : spt (spt Nat)) (ffis : List ffiname) (pos : Nat) (enc : asm.asm → List (word (Fin 8))) (ls : List line) (res : List line) (ok : Prop) :
    (∀ (a : asm.asm), LENGTH (enc a) % len = 0) ∧
        enc_lines_again_simp labs ffis pos enc ls = (res, ok) ∧ EVERY (line_aligned len) ls →
      EVERY (line_aligned len) res := by
  induction ls generalizing pos res ok with
  | nil =>
    rintro ⟨_, h, _⟩
    have e : [] = res := congrArg Prod.fst h
    subst res
    trivial
  | cons x xs ih =>
    rintro ⟨ha, h, hz⟩
    cases x <;> simp only [enc_lines_again_simp] at h
    all_goals
      try split at h
    all_goals
      have e := congrArg Prod.fst h
      simp only at e
      subst res
      refine ⟨?_, ih _ _ _ ⟨ha, rfl, hz.2⟩⟩
    all_goals try exact hz.1
    have hx := hz.1.1
    simp only [line_len] at hx
    simp only [line_aligned, line_len, line_length, ha, and_true, MAX]
    split <;> first | exact hx | apply ha

/- HOL4: ∀pos labs ffis enc lines res ok.
    (∀a. LENGTH (enc a) MOD len = 0) ∧ enc_secs_again pos labs ffis enc lines = (res,ok) ∧ EVERY (sec_aligned len) lines ⇒
    EVERY (sec_aligned len) res -/
theorem enc_secs_again_aligned (len : Nat) (pos : Nat) (labs : spt (spt Nat)) (ffis : List ffiname) (enc : asm.asm → List (word (Fin 8))) (lines : List sec) (res : List sec) (ok : Prop) :
    (∀ (a : asm.asm), LENGTH (enc a) % len = 0) ∧
        enc_secs_again pos labs ffis enc lines = (res, ok) ∧ EVERY (sec_aligned len) lines →
      EVERY (sec_aligned len) res := by
  induction lines generalizing pos res ok with
  | nil =>
    rintro ⟨_, h, _⟩
    have e : [] = res := congrArg Prod.fst h
    subst res
    trivial
  | cons s ss ih =>
    cases s with
    | Section k xs md =>
      rintro ⟨ha, h, hz⟩
      have eq := Aux.M17PartF.again_from_steps labs ffis enc
        (fun p => enc_lines_again_simp labs ffis p enc) (by intro; rfl) (by
          intro p x ys
          cases x <;> simp [enc_lines_again_simp, enc_lines_again]
          split <;> simp) pos xs
      simp only [enc_secs_again, eq, Prod.mk.injEq] at h
      rw [← h.1]
      exact ⟨enc_lines_again_simp_aligned _ _ _ _ _ _ _ _ ⟨ha, rfl, hz.1⟩, ih _ _ _ ⟨ha, rfl, hz.2⟩⟩

/- HOL4: (label_prefix_zero (Label l1 l2 len::ls) ⇔ len = 0 ∧ label_prefix_zero ls) ∧ (label_prefix_zero (Asm a b c::ls) ⇔ T) ∧
  (label_prefix_zero (LabAsm d e f g::ls) ⇔ T) -/
theorem label_prefix_zero_cons (l1 : Nat) (l2 : Nat) (len : Nat) (ls : List line) (a : asm_or_shmem) (b : List (word (Fin 8))) (c : Nat) (d : asm_with_lab) (e : Int) (f : List (word (Fin 8))) (g : Nat) :
    label_prefix_zero (Label l1 l2 len :: ls) = (len = 0 ∧ label_prefix_zero ls) ∧
      label_prefix_zero (Asm a b c :: ls) = True ∧ label_prefix_zero (LabAsm d e f g :: ls) = True := by
  have cons (x : line) (xs : List line) :
      label_prefix_zero (x :: xs) = (is_Label x → line_len x = 0 ∧ label_prefix_zero xs) :=
    Aux.M17PartF.prefix_cons line_len x xs
  simp [cons, is_Label, line_len]

/- HOL4: ∀l1 l2. label_prefix_zero l1 ∧ label_prefix_zero l2 ⇒ label_prefix_zero (l1 ++ l2) -/
theorem label_prefix_zero_append_suff (l1 : List line) (l2 : List line) :
    label_prefix_zero l1 ∧ label_prefix_zero l2 → label_prefix_zero (APPEND l1 l2) := by
  have cons (x : line) (xs : List line) :
      label_prefix_zero (x :: xs) = (is_Label x → line_len x = 0 ∧ label_prefix_zero xs) :=
    Aux.M17PartF.prefix_cons line_len x xs
  induction l1 with
  | nil => exact fun h => h.2
  | cons x xs ih =>
    rintro ⟨hx, hy⟩
    rw [cons] at hx
    rw [APPEND, List.cons_append, cons]
    intro h
    exact ⟨(hx h).1, ih ⟨(hx h).2, hy⟩⟩

/- HOL4: ∀l1 l2. label_prefix_zero l1 ∧ EXISTS ($¬ ∘ is_Label) l1 ⇒ label_prefix_zero (l1 ++ l2) -/
theorem label_prefix_zero_append_suff2 (l1 : List line) (l2 : List line) :
    label_prefix_zero l1 ∧ EXISTS ((fun x => ¬x) ∘ is_Label) l1 → label_prefix_zero (APPEND l1 l2) := by
  have cons (x : line) (xs : List line) :
      label_prefix_zero (x :: xs) = (is_Label x → line_len x = 0 ∧ label_prefix_zero xs) :=
    Aux.M17PartF.prefix_cons line_len x xs
  induction l1 with
  | nil => simp [EXISTS]
  | cons x xs ih =>
    rintro ⟨hx, hy⟩
    rw [cons] at hx
    rw [APPEND, List.cons_append, cons]
    intro h
    exact ⟨(hx h).1, ih ⟨(hx h).2, Or.resolve_left hy (fun hn => hn h)⟩⟩

/- HOL4: ∀pos ls acc.
    (EVERY is_Label acc ⇒ EVEN pos) ∧ label_prefix_zero (REVERSE acc) ⇒
    label_prefix_zero (FST (lines_upd_lab_len pos ls acc)) -/
theorem lines_upd_lab_len_label_prefix_zero (pos : Nat) (ls : List line) (acc : List line) :
    (EVERY is_Label acc → EVEN pos) ∧ label_prefix_zero (REVERSE acc) →
      label_prefix_zero (Prod.fst (lines_upd_lab_len pos ls acc)) := by
  have cons (x : line) (xs : List line) :
      label_prefix_zero (x :: xs) = (is_Label x → line_len x = 0 ∧ label_prefix_zero xs) :=
    Aux.M17PartF.prefix_cons line_len x xs
  have push (x : line) (acc : List line) (hz : label_prefix_zero (REVERSE acc))
      (h : EVERY is_Label acc → is_Label x → line_len x = 0) :
      label_prefix_zero (REVERSE (x :: acc)) := by
    rw [REVERSE, List.reverse_cons]
    by_cases ha : EVERY is_Label acc
    · apply label_prefix_zero_append_suff _ _ ⟨hz, ?_⟩
      rw [cons]
      exact fun hx => ⟨h ha hx, by simp [label_prefix_zero, LENGTH]⟩
    · apply label_prefix_zero_append_suff2 _ _ ⟨hz, ?_⟩
      apply Aux.M17PartF.exists_nonlabel
      rwa [Aux.M17PartF.every_reverse]
  induction ls generalizing pos acc with
  | nil => exact fun h => h.2
  | cons x xs ih =>
    rintro ⟨he, hz⟩
    cases x with
    | Label =>
      rw [lines_upd_lab_len]
      refine ih _ _ ⟨fun _ => Aux.M17PartF.even_round pos, push _ _ hz ?_⟩
      intro ha _
      simp [line_len, he ha]
    | Asm | LabAsm =>
      rw [lines_upd_lab_len]
      refine ih _ _ ⟨?_, push _ _ hz ?_⟩ <;> simp [EVERY, is_Label]

/- HOL4: ∀pos ss. EVEN pos ∧ EVERY sec_ends_with_label ss ⇒ EVERY sec_label_prefix_zero (upd_lab_len pos ss) -/
theorem upd_lab_len_label_prefix_zero (pos : Nat) (ss : List sec) :
    EVEN pos ∧ EVERY sec_ends_with_label ss → EVERY sec_label_prefix_zero (upd_lab_len pos ss) := by
  induction ss generalizing pos with
  | nil => exact fun _ => trivial
  | cons s ss ih =>
    cases s with
    | Section k xs md =>
      rintro ⟨hp, hl⟩
      rw [upd_lab_len]
      exact ⟨lines_upd_lab_len_label_prefix_zero pos xs []
        ⟨fun _ => hp, by simp [label_prefix_zero, REVERSE, LENGTH]⟩,
        ih _ ⟨Aux.M17PartF.end_even xs [] pos hl.1.1 hl.1.2, hl.2⟩⟩

/- HOL4: ∀labs ffis pos enc ls res ok.
    enc_lines_again_simp labs ffis pos enc ls = (res,ok) ∧ label_prefix_zero ls ⇒ label_prefix_zero res -/
theorem enc_lines_again_simp_label_prefix_zero (labs : spt (spt Nat)) (ffis : List ffiname) (pos : Nat) (enc : asm.asm → List (word (Fin 8))) (ls : List line) (res : List line) (ok : Prop) :
    enc_lines_again_simp labs ffis pos enc ls = (res, ok) ∧ label_prefix_zero ls → label_prefix_zero res := by
  have cons (x : line) (xs : List line) :
      label_prefix_zero (x :: xs) = (is_Label x → line_len x = 0 ∧ label_prefix_zero xs) :=
    Aux.M17PartF.prefix_cons line_len x xs
  induction ls generalizing pos res ok with
  | nil =>
    rintro ⟨h, _⟩
    have e : [] = res := congrArg Prod.fst h
    subst res
    exact fun n hn => False.elim (Nat.not_lt_zero n hn.1)
  | cons x xs ih =>
    rintro ⟨h, hz⟩
    cases x <;> simp only [enc_lines_again_simp] at h
    all_goals
      try split at h
    all_goals
      have e := congrArg Prod.fst h
      simp only at e
      subst res
      simp only [cons, is_Label, line_len, true_implies, false_implies] at hz ⊢
    exact ⟨hz.1, ih _ _ _ ⟨rfl, hz.2⟩⟩

/- HOL4: ∀pos labs ffis enc lines res ok.
    enc_secs_again pos labs ffis enc lines = (res,ok) ∧ EVERY sec_label_prefix_zero lines ⇒
    EVERY sec_label_prefix_zero res -/
theorem enc_secs_again_label_prefix_zero (pos : Nat) (labs : spt (spt Nat)) (ffis : List ffiname) (enc : asm.asm → List (word (Fin 8))) (lines : List sec) (res : List sec) (ok : Prop) :
    enc_secs_again pos labs ffis enc lines = (res, ok) ∧ EVERY sec_label_prefix_zero lines →
      EVERY sec_label_prefix_zero res := by
  induction lines generalizing pos res ok with
  | nil =>
    rintro ⟨h, _⟩
    have e : [] = res := congrArg Prod.fst h
    subst res
    trivial
  | cons s ss ih =>
    cases s with
    | Section k xs md =>
      rintro ⟨h, hz⟩
      have eq := Aux.M17PartF.again_from_steps labs ffis enc
        (fun p => enc_lines_again_simp labs ffis p enc) (by intro; rfl) (by
          intro p x ys
          cases x <;> simp [enc_lines_again_simp, enc_lines_again]
          split <;> simp) pos xs
      simp only [enc_secs_again, eq, Prod.mk.injEq] at h
      rw [← h.1]
      exact ⟨enc_lines_again_simp_label_prefix_zero _ _ _ _ _ _ _ ⟨rfl, hz.1⟩, ih _ _ _ ⟨rfl, hz.2⟩⟩

/- HOL4: ∀nop ls acc.
    LENGTH nop = 1 ∧ EVERY label_one ls ∧ EVERY line_length_leq ls ∧
    SUM (MAP line_length acc) = SUM (MAP line_len acc) ∧ EVERY is_Label acc ∧ label_prefix_zero ls ⇒
    SUM (MAP line_length (pad_section nop ls acc)) = SUM (MAP line_len ls) + SUM (MAP line_len acc) -/
theorem line_length_pad_section (nop : List (word (Fin 8))) (ls : List line) (acc : List line) :
    LENGTH nop = 1 ∧
        EVERY label_one ls ∧
          EVERY line_length_leq ls ∧
            SUM (MAP line_length acc) = SUM (MAP line_len acc) ∧ EVERY is_Label acc ∧ label_prefix_zero ls →
      SUM (MAP line_length (pad_section nop ls acc)) = SUM (MAP line_len ls) + SUM (MAP line_len acc) := by
  have cons (x : line) (xs : List line) :
      label_prefix_zero (x :: xs) = (is_Label x → line_len x = 0 ∧ label_prefix_zero xs) :=
    Aux.M17PartF.prefix_cons line_len x xs
  rintro ⟨hn, h1, hle, he, ha, hp⟩
  have add (ys : List line) (hy : ¬ EVERY is_Label ys) :
      (¬ EVERY is_Label (add_nop nop ys)) ∧
      SUM (MAP line_length (add_nop nop ys)) = SUM (MAP line_length ys) + 1 := by
    induction ys with
    | nil => exact False.elim (hy trivial)
    | cons y ys ih =>
      cases y with
      | Label =>
        obtain ⟨h, e⟩ := ih (fun h => hy ⟨trivial, h⟩)
        simp [add_nop, EVERY, is_Label, h, MAP, SUM, Nat.add_assoc] at e ⊢
        omega
      | Asm | LabAsm =>
        unfold LENGTH at hn
        simp [add_nop, EVERY, is_Label, MAP, SUM, line_length, LENGTH, hn] <;> omega
  have pad (xs ys : List line) (ho : EVERY label_one xs) (hl : EVERY line_length_leq xs)
      (pre : EVERY is_Label ys → label_prefix_zero xs) :
      SUM (MAP line_length (pad_section nop xs ys)) =
        SUM (MAP line_len xs) + SUM (MAP line_length ys) := by
    induction xs generalizing ys with
    | nil => simp [pad_section, MAP, List.map_reverse, Aux.M17PartF.sum_reverse, SUM]
    | cons x xs ih =>
      cases x with
      | Label k l n =>
        have bound : n ≤ 1 := ho.1
        simp only [cons, is_Label, line_len, true_implies] at pre
        by_cases hz : n = 0
        · subst n
          simp only [pad_section, if_true]
          rw [ih (Label k l 0 :: ys) ho.2 hl.2 (fun h => (pre h.2).2)]
          simp [MAP, SUM, line_length, line_len]
        · have bad : ¬ EVERY is_Label ys := fun h => hz (pre h).1
          obtain ⟨hb, e⟩ := add ys bad
          simp only [pad_section, if_neg hz]
          rw [ih (Label k l 0 :: add_nop nop ys) ho.2 hl.2 (fun h => False.elim (hb h.2))]
          simp only [MAP, List.map_cons, SUM, line_length, line_len, if_true] at e ⊢
          omega
      | Asm b bs n | LabAsm b _ bs n =>
        have len := Aux.M17PartF.pad_length nop bs n (by omega) hl.1
        rw [pad_section, ih _ ho.2 hl.2 (by simp [EVERY, is_Label])]
        simp only [MAP, List.map_cons, SUM, line_length, line_len, len]
        omega
  rw [pad ls acc h1 hle (fun _ => hp), he]

/- HOL4: ∀nop ls acc.
    0 < LENGTH nop ∧ EVERY label_zero ls ∧ MAP line_length acc = MAP line_len acc ∧ EVERY line_length_leq ls ⇒
    MAP line_length (pad_section nop ls acc) = MAP line_len (REVERSE acc ++ ls) -/
theorem label_zero_line_length_pad_section (nop : List (word (Fin 8))) (ls : List line) (acc : List line) :
    0 < LENGTH nop ∧ EVERY label_zero ls ∧ MAP line_length acc = MAP line_len acc ∧ EVERY line_length_leq ls →
      MAP line_length (pad_section nop ls acc) = MAP line_len (APPEND (REVERSE acc) ls) := by
  rintro ⟨hn, hz, he, hl⟩
  induction ls generalizing acc with
  | nil =>
    simp only [pad_section, APPEND, REVERSE, List.append_nil, MAP, List.map_reverse]
    exact congrArg List.reverse he
  | cons x xs ih =>
    have step (y : line) (hy : line_length y = line_len x)
        (ey : line_len y = line_len x) :
        MAP line_length (pad_section nop xs (y :: acc)) =
          MAP line_len (APPEND (REVERSE acc) (x :: xs)) := by
      rw [ih _ hz.2 (by simp only [MAP, List.map_cons, hy, ey]; exact congrArg _ he) hl.2]
      simp [APPEND, REVERSE, MAP, ey]
    cases x with
    | Label k l n =>
      have h : n = 0 := hz.1
      subst n
      simp only [pad_section, if_true]
      exact step _ rfl rfl
    | Asm b bs n | LabAsm b _ bs n =>
      rw [pad_section]
      exact step _ (Aux.M17PartF.pad_length nop bs n hn hl.1) rfl

/- HOL4: ∀enc labs ffis pos l1 l2.
    lines_enc_with_nop enc labs ffis pos (l1 ++ l2) ⇔
    lines_enc_with_nop enc labs ffis pos l1 ∧ lines_enc_with_nop enc labs ffis (pos + SUM (MAP line_length l1)) l2 -/
theorem lines_enc_with_nop_append (enc : asm.asm → List (word (Fin 8))) (labs : spt (spt Nat)) (ffis : List ffiname) (pos : Nat) (l1 : List line) (l2 : List line) :
    lines_enc_with_nop enc labs ffis pos (APPEND l1 l2) =
      (lines_enc_with_nop enc labs ffis pos l1 ∧ lines_enc_with_nop enc labs ffis (pos + SUM (MAP line_length l1)) l2) := by
  induction l1 generalizing pos with
  | nil => simp [APPEND, lines_enc_with_nop, MAP, SUM]
  | cons x xs ih =>
    simp only [APPEND, List.cons_append, lines_enc_with_nop, MAP, List.map_cons, SUM,
      Nat.add_assoc, and_assoc, ih]

/- HOL4: (all_enc_with_nop enc labs ffis pos [] ⇔ T) ∧
  (all_enc_with_nop enc labs ffis pos (Section k ls md::ss) ⇔
   lines_enc_with_nop enc labs ffis pos ls ∧ all_enc_with_nop enc labs ffis (pos + SUM (MAP line_length ls)) ss) -/
theorem all_enc_with_nop_alt (enc : asm.asm → List (word (Fin 8))) (labs : spt (spt Nat)) (ffis : List ffiname) (pos : Nat) (k : Nat) (ls : List line) (md : metadata) (ss : List sec) :
    all_enc_with_nop enc labs ffis pos [] = True ∧
      all_enc_with_nop enc labs ffis pos (Section k ls md :: ss) =
        (lines_enc_with_nop enc labs ffis pos ls ∧ all_enc_with_nop enc labs ffis (pos + SUM (MAP line_length ls)) ss) := by
  refine ⟨by rw [all_enc_with_nop], ?_⟩
  induction ls generalizing pos with
  | nil => simp [all_enc_with_nop, lines_enc_with_nop, MAP, SUM]
  | cons x xs ih =>
    rw [all_enc_with_nop, ih, lines_enc_with_nop]
    simp only [MAP, List.map_cons, SUM, Nat.add_assoc, and_assoc]

/- HOL4: ∀enc labs ffis pos line. line_enc_with_nop enc labs ffis pos line ⇒ line_length_ok line -/
theorem line_enc_with_nop_length_ok (enc : asm.asm → List (word (Fin 8))) (labs : spt (spt Nat)) (ffis : List ffiname) (pos : Nat) (line : labLang.line) :
    line_enc_with_nop enc labs ffis pos line → line_length_ok line := by
  cases line with
  | Label => simp [line_enc_with_nop, line_length_ok, line_bytes, line_len, LENGTH, eq_comm]
  | Asm => exact fun h => h.2
  | LabAsm a => cases a <;> intro h <;> first | exact h | exact h.2

/- HOL4: ∀enc labs ffis pos ls. lines_enc_with_nop enc labs ffis pos ls ⇒ EVERY line_length_ok ls -/
theorem lines_enc_with_nop_length_ok (enc : asm.asm → List (word (Fin 8))) (labs : spt (spt Nat)) (ffis : List ffiname) (pos : Nat) (ls : List line) :
    lines_enc_with_nop enc labs ffis pos ls → EVERY line_length_ok ls := by
  induction ls generalizing pos with
  | nil => exact fun _ => trivial
  | cons l ls ih =>
    intro h
    exact ⟨line_enc_with_nop_length_ok _ _ _ _ _ h.1, ih _ h.2⟩

/- HOL4: ∀enc labs ffis pos line. line_enc_with_nop enc labs ffis pos line ⇒ label_zero line -/
theorem line_enc_with_nop_label_zero (enc : asm.asm → List (word (Fin 8))) (labs : spt (spt Nat)) (ffis : List ffiname) (pos : Nat) (line : labLang.line) :
    line_enc_with_nop enc labs ffis pos line → label_zero line := by
  cases line with
  | Label => exact fun h => h
  | Asm | LabAsm => exact fun _ => trivial

/- HOL4: ∀enc labs ffis pos lines. lines_enc_with_nop enc labs ffis pos lines ⇒ EVERY label_zero lines -/
theorem lines_enc_with_nop_label_zero (enc : asm.asm → List (word (Fin 8))) (labs : spt (spt Nat)) (ffis : List ffiname) (pos : Nat) (lines : List line) :
    lines_enc_with_nop enc labs ffis pos lines → EVERY label_zero lines := by
  induction lines generalizing pos with
  | nil => exact fun _ => trivial
  | cons l ls ih =>
    intro h
    exact ⟨line_enc_with_nop_label_zero _ _ _ _ _ h.1, ih _ h.2⟩

/- HOL4: ∀enc labs ffis pos ls. all_enc_with_nop enc labs ffis pos ls ⇒ EVERY sec_label_zero ls -/
theorem all_enc_with_nop_label_zero (enc : asm.asm → List (word (Fin 8))) (labs : spt (spt Nat)) (ffis : List ffiname) (pos : Nat) (ls : List sec) :
    all_enc_with_nop enc labs ffis pos ls → EVERY sec_label_zero ls := by
  induction ls generalizing pos with
  | nil => exact fun _ => trivial
  | cons s ss ih =>
    cases s with
    | Section k xs md =>
      rw [(all_enc_with_nop_alt enc labs ffis pos k xs md ss).2]
      intro h
      exact ⟨lines_enc_with_nop_label_zero _ _ _ _ _ h.1, ih _ h.2⟩

/- HOL4: ∀c labs ffis pos line. line_ok c labs ffis pos line ⇒ line_enc_with_nop c.encode labs ffis pos line -/
theorem line_ok_line_enc_with_nop (c : asm_config) (labs : spt (spt Nat)) (ffis : List ffiname) (pos : Nat) (line : labLang.line) :
    line_ok c labs ffis pos line → line_enc_with_nop (asm_config.encode c) labs ffis pos line := by
  have lookup_pos (k l t : Nat) (h : lab_lookup k l labs = some t) :
      lab_to_target.find_pos (Lab k l) labs = t := by
    unfold lab_lookup at h
    simp only [lab_to_target.find_pos, misc.lookup_any]
    cases hk : sptree.lookup k labs with
    | none => simp [hk] at h
    | some m =>
      simp only [hk] at h
      simp [h]
  cases line with
  | Label => exact fun h => h.2
  | Asm => exact fun h => ⟨h.1, h.2.1⟩
  | LabAsm a w bs n =>
    cases a with
    | Halt | Install => exact fun h => ⟨h.1, h.2.1⟩
    | CallFFI =>
      simp only [line_ok, line_enc_with_nop, Nat.add_comm 3]
      exact fun h => ⟨h.1, h.2.1⟩
    | Call => exact fun h => False.elim h
    | Jump l | JumpCmp _ _ _ l | LocValue _ l =>
      cases l with
      | Lab k l =>
        simp only [line_ok, line_enc_with_nop, lab_to_target.get_label, lab_to_target.lab_inst]
        cases h : lab_lookup k l labs with
        | none => exact fun e => False.elim e
        | some t =>
          rw [lookup_pos k l t h]
          exact fun e => ⟨e.1, e.2.1⟩

/- HOL4: ∀c labs ffis pos lines. lines_ok c labs ffis pos lines ⇒ lines_enc_with_nop c.encode labs ffis pos lines -/
theorem lines_ok_lines_enc_with_nop (c : asm_config) (labs : spt (spt Nat)) (ffis : List ffiname) (pos : Nat) (lines : List line) :
    lines_ok c labs ffis pos lines → lines_enc_with_nop (asm_config.encode c) labs ffis pos lines := by
  induction lines generalizing pos with
  | nil => exact fun _ => trivial
  | cons l ls ih =>
    intro h
    exact ⟨line_ok_line_enc_with_nop _ _ _ _ _ h.1, ih _ h.2⟩

/- HOL4: enc_with_nop enc x (pad_bytes (enc x) (LENGTH (enc x)) (enc (Inst Skip))) -/
theorem enc_with_nop_pad_bytes_length {α : Type} (enc : asm.asm → List α) (x : asm.asm) :
    enc_with_nop enc x (pad_bytes (enc x) (LENGTH (enc x)) (enc (Inst Skip))) := by
  simp [enc_with_nop, pad_bytes, LENGTH, APPEND, REPLICATE, FLAT]

/- HOL4: nop = enc (Inst Skip) ∧ LENGTH (enc x) ≤ len ∧ LENGTH (enc x) MOD LENGTH nop = 0 ∧ len MOD LENGTH nop = 0 ∧
  0 < LENGTH nop ⇒
  enc_with_nop enc x (pad_bytes (enc x) len nop) -/
theorem enc_with_nop_pad_bytes {α : Type} (nop : List α) (enc : asm.asm → List α) (x : asm.asm) (len : Nat) :
    nop = enc (Inst Skip) ∧
        LENGTH (enc x) ≤ len ∧ LENGTH (enc x) % LENGTH nop = 0 ∧ len % LENGTH nop = 0 ∧ 0 < LENGTH nop →
      enc_with_nop enc x (pad_bytes (enc x) len nop) := by
  rintro ⟨rfl, hle, hx, hl, hp⟩
  obtain ⟨h, hs⟩ := Aux.M17PartK.pad_exact (enc x) _ len hle hx hl hp
  simp only [enc_with_nop, LENGTH, hs, if_neg (Nat.ne_of_gt hp)]
  exact h

/- HOL4: ∀enc labs ffis pos ls.
    LENGTH (enc (Inst Skip)) = 1 ∧ lines_enc_with_nop enc labs ffis pos (REVERSE ls) ⇒
    lines_enc_with_nop enc labs ffis pos (REVERSE (add_nop (enc (Inst Skip)) ls)) -/
theorem lines_enc_with_nop_add_nop (enc : asm.asm → List (word (Fin 8))) (labs : spt (spt Nat)) (ffis : List ffiname) (pos : Nat) (ls : List line) :
    LENGTH (enc (Inst Skip)) = 1 ∧ lines_enc_with_nop enc labs ffis pos (REVERSE ls) →
      lines_enc_with_nop enc labs ffis pos (REVERSE (add_nop (enc (Inst Skip)) ls)) := by
  rintro ⟨hlen, h⟩
  have snoc (xs : List line) (y : line) :
      lines_enc_with_nop enc labs ffis pos (xs ++ [y]) =
        (lines_enc_with_nop enc labs ffis pos xs ∧
          line_enc_with_nop enc labs ffis (pos + SUM (MAP line_length xs)) y) := by
    clear h
    induction xs generalizing pos with
    | nil => simp [lines_enc_with_nop, MAP, SUM]
    | cons l xs ih =>
      simp only [List.cons_append, lines_enc_with_nop, ih, MAP, List.map_cons, SUM,
        Nat.add_assoc, and_assoc]
  have more (x : asm.asm) (bs : List (word (Fin 8))) (n : Nat)
      (he : enc_with_nop enc x bs) (hn : LENGTH bs = n) :
      enc_with_nop enc x (bs ++ enc (Inst Skip)) ∧ LENGTH (bs ++ enc (Inst Skip)) = n + 1 := by
    constructor
    · simp only [enc_with_nop, hlen, Nat.one_ne_zero, if_false, Nat.div_one] at he ⊢
      have hle : LENGTH (enc x) ≤ LENGTH bs := by
        have e := congrArg List.length he
        simp only [APPEND, List.length_append, LENGTH] at e ⊢
        omega
      have heq : LENGTH (bs ++ enc (Inst Skip)) - LENGTH (enc x) =
          LENGTH bs - LENGTH (enc x) + 1 := by
        unfold LENGTH at *
        rw [List.length_append, hlen]
        omega
      rw [heq, Aux.M17PartK.flat_succ, APPEND, ← List.append_assoc]
      exact congrArg (· ++ enc (Inst Skip)) he
    · unfold LENGTH at *
      rw [List.length_append, hn, hlen]
  induction ls with
  | nil => exact h
  | cons x xs ih =>
    cases x with
    | Label a b n =>
      simp only [add_nop, REVERSE, List.reverse_cons, snoc, line_enc_with_nop] at h ⊢
      exact ⟨ih h.1, h.2⟩
    | Asm a bs n =>
      simp only [add_nop, REVERSE, List.reverse_cons, snoc, line_enc_with_nop] at h ⊢
      exact ⟨h.1, more _ _ _ h.2.1 h.2.2⟩
    | LabAsm a w bs n =>
      cases a <;> simp only [add_nop, REVERSE, List.reverse_cons, snoc, line_enc_with_nop] at h ⊢
      all_goals first
        | exact ⟨h.1, more _ _ _ h.2.1 h.2.2⟩
        | exact ⟨h.1, by unfold LENGTH at *; rw [List.length_append, h.2, hlen]⟩

/- HOL4: ∀nop code aux pos.
    nop = enc (Inst Skip) ∧ LENGTH nop = 1 ∧ lines_encd enc labs ffis (pos + SUM (MAP line_len aux)) code ∧
    lines_enc_with_nop enc labs ffis pos (REVERSE aux) ∧ ¬EVERY is_Label aux ∧ EVERY label_one code ⇒
    lines_enc_with_nop enc labs ffis pos (pad_section nop code aux) -/
theorem lines_enc_with_nop_pad_section1 (enc : asm.asm → List (word (Fin 8))) (labs : spt (spt Nat)) (ffis : List ffiname) (nop : List (word (Fin 8))) (code : List line) (aux : List line) (pos : Nat) :
    nop = enc (Inst Skip) ∧
        LENGTH nop = 1 ∧
          lines_encd enc labs ffis (pos + SUM (MAP line_len aux)) code ∧
            lines_enc_with_nop enc labs ffis pos (REVERSE aux) ∧ ¬EVERY is_Label aux ∧ EVERY label_one code →
      lines_enc_with_nop enc labs ffis pos (pad_section nop code aux) := by
  rintro ⟨he, hn, hc, ha, haux, hz⟩
  have actual (p : Nat) (l : line) (h : line_enc_with_nop enc labs ffis p l) :
      line_length l = line_len l := by
    cases l with
    | Label i j n =>
      rw [line_enc_with_nop] at h
      simp [line_length, line_len, h]
    | Asm => exact h.2
    | LabAsm a =>
      cases a <;> simp only [line_enc_with_nop] at h <;> first | exact h.2 | exact h
  have push := Aux.M17PartK.push_line line_len (lines_enc_with_nop enc labs ffis)
    (line_enc_with_nop enc labs ffis) (fun _ => True.intro) (fun _ _ _ => rfl) actual pos
  have pad (x : asm.asm) (bs : List (word (Fin 8))) (len : Nat)
      (hb : enc x = bs) (hle : LENGTH bs ≤ len) :
      enc_with_nop enc x (pad_bytes bs len nop) ∧ LENGTH (pad_bytes bs len nop) = len := by
    subst bs
    have hp : 0 < LENGTH nop := by omega
    have hd : len % LENGTH nop = 0 ∧ LENGTH (enc x) % LENGTH nop = 0 := by simp [hn, Nat.mod_one]
    exact ⟨enc_with_nop_pad_bytes _ _ _ _ ⟨he, hle, hd.2, hd.1, hp⟩,
      (Aux.M17PartK.pad_exact _ _ _ hle hd.2 hd.1 hp).2⟩
  induction code generalizing aux with
  | nil => exact ha
  | cons l ls ih =>
    rw [lines_encd] at hc
    rw [EVERY] at hz
    cases l with
    | Label i j n =>
      rw [pad_section]
      have hle : n ≤ 1 := hz.1
      by_cases h : n = 0
      · subst n
        rw [if_pos rfl]
        apply ih _ _ (push _ (Label i j 0) ha rfl) (by simpa [EVERY, is_Label] using haux) hz.2
        simpa [MAP, SUM, line_len] using hc.2
      · rw [if_neg h]
        have hn' : n = 1 := by omega
        have ha' : lines_enc_with_nop enc labs ffis pos (REVERSE (add_nop nop aux)) := by
          rw [he] at hn ⊢
          exact lines_enc_with_nop_add_nop _ _ _ _ _ ⟨hn, ha⟩
        apply ih _ _ (push _ (Label i j 0) ha' rfl) _ hz.2
        · simp only [MAP, List.map_cons, SUM, line_len, Nat.zero_add]
          have hs := Aux.M17PartK.add_size line_len (by intro l; cases l <;> simp [sec_length, line_len]) nop aux haux
          unfold MAP at hs
          rw [hs, ← Nat.add_assoc]
          simpa [line_len, hn'] using hc.2
        · exact fun hh => Aux.M17PartK.add_retains_instruction nop aux haux hh.2
    | Asm a bs n =>
      rw [pad_section]
      apply ih _ _ (push _ _ ha _) (by simp [EVERY, is_Label]) hz.2
      · simpa [MAP, SUM, line_len, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hc.2
      · rw [line_encd] at hc
        exact pad _ _ _ hc.1.1 (Nat.le_of_eq hc.1.2.symm)
    | LabAsm a w bs n =>
      rw [pad_section]
      apply ih _ _ (push _ _ ha _) (by simp [EVERY, is_Label]) hz.2
      · simpa [MAP, SUM, line_len, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hc.2
      · cases a <;> simp only [line_encd, line_enc_with_nop] at hc ⊢
        all_goals first
          | exact pad _ _ _ hc.1.1 hc.1.2
          | exact (pad _ _ _ hc.1.1 hc.1.2).2

/- HOL4: ∀nop code aux pos.
    nop = enc (Inst Skip) ∧ 0 < LENGTH nop ∧ EVERY (line_aligned (LENGTH nop)) code ∧
    lines_encd enc labs ffis (pos + SUM (MAP line_len aux)) code ∧ lines_enc_with_nop enc labs ffis pos (REVERSE aux) ∧
    ¬EVERY is_Label aux ∧ EVERY label_zero code ⇒
    lines_enc_with_nop enc labs ffis pos (pad_section nop code aux) -/
theorem lines_enc_with_nop_pad_section01 (enc : asm.asm → List (word (Fin 8))) (labs : spt (spt Nat)) (ffis : List ffiname) (nop : List (word (Fin 8))) (code : List line) (aux : List line) (pos : Nat) :
    nop = enc (Inst Skip) ∧
        0 < LENGTH nop ∧
          EVERY (line_aligned (LENGTH nop)) code ∧
            lines_encd enc labs ffis (pos + SUM (MAP line_len aux)) code ∧
              lines_enc_with_nop enc labs ffis pos (REVERSE aux) ∧ ¬EVERY is_Label aux ∧ EVERY label_zero code →
      lines_enc_with_nop enc labs ffis pos (pad_section nop code aux) := by
  rintro ⟨he, hn, hal, hc, ha, haux, hz⟩
  clear haux
  have actual (p : Nat) (l : line) (h : line_enc_with_nop enc labs ffis p l) :
      line_length l = line_len l := by
    cases l with
    | Label i j n =>
      rw [line_enc_with_nop] at h
      simp [line_length, line_len, h]
    | Asm => exact h.2
    | LabAsm a =>
      cases a <;> simp only [line_enc_with_nop] at h <;> first | exact h.2 | exact h
  have push := Aux.M17PartK.push_line line_len (lines_enc_with_nop enc labs ffis)
    (line_enc_with_nop enc labs ffis) (fun _ => True.intro) (fun _ _ _ => rfl) actual pos
  have pad (x : asm.asm) (bs : List (word (Fin 8))) (len : Nat)
      (hb : enc x = bs) (hle : LENGTH bs ≤ len)
      (hd : len % LENGTH nop = 0 ∧ LENGTH bs % LENGTH nop = 0) :
      enc_with_nop enc x (pad_bytes bs len nop) ∧ LENGTH (pad_bytes bs len nop) = len := by
    subst bs
    have hp := hn
    exact ⟨enc_with_nop_pad_bytes _ _ _ _ ⟨he, hle, hd.2, hd.1, hp⟩,
      (Aux.M17PartK.pad_exact _ _ _ hle hd.2 hd.1 hp).2⟩
  induction code generalizing aux with
  | nil => exact ha
  | cons l ls ih =>
    rw [lines_encd] at hc
    rw [EVERY] at hz
    rw [EVERY] at hal
    cases l with
    | Label i j n =>
      rw [pad_section]
      have h : n = 0 := hz.1
      subst n
      rw [if_pos rfl]
      apply ih _ hal.2 _ (push _ (Label i j 0) ha rfl) hz.2
      simpa [MAP, SUM, line_len] using hc.2
    | Asm a bs n =>
      rw [pad_section]
      apply ih _ hal.2 _ (push _ _ ha _) hz.2
      · simpa [MAP, SUM, line_len, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hc.2
      · rw [line_encd] at hc
        exact pad _ _ _ hc.1.1 (Nat.le_of_eq hc.1.2.symm) hal.1
    | LabAsm a w bs n =>
      rw [pad_section]
      apply ih _ hal.2 _ (push _ _ ha _) hz.2
      · simpa [MAP, SUM, line_len, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hc.2
      · cases a <;> simp only [line_encd, line_enc_with_nop] at hc ⊢
        all_goals first
          | exact pad _ _ _ hc.1.1 hc.1.2 hal.1
          | exact (pad _ _ _ hc.1.1 hc.1.2 hal.1).2

/- HOL4: ∀nop code aux pos.
    nop = enc (Inst Skip) ∧ 0 < LENGTH nop ∧ EVERY (line_aligned (LENGTH nop)) code ∧
    lines_encd enc labs ffis (pos + SUM (MAP line_len aux)) code ∧ lines_enc_with_nop enc labs ffis pos (REVERSE aux) ∧
    EVERY is_Label aux ∧ EVERY label_zero code ⇒
    lines_enc_with_nop enc labs ffis pos (pad_section nop code aux) -/
theorem lines_enc_with_nop_pad_section0 (enc : asm.asm → List (word (Fin 8))) (labs : spt (spt Nat)) (ffis : List ffiname) (nop : List (word (Fin 8))) (code : List line) (aux : List line) (pos : Nat) :
    nop = enc (Inst Skip) ∧
        0 < LENGTH nop ∧
          EVERY (line_aligned (LENGTH nop)) code ∧
            lines_encd enc labs ffis (pos + SUM (MAP line_len aux)) code ∧
              lines_enc_with_nop enc labs ffis pos (REVERSE aux) ∧ EVERY is_Label aux ∧ EVERY label_zero code →
      lines_enc_with_nop enc labs ffis pos (pad_section nop code aux) := by
  rintro ⟨he, hn, hal, hc, ha, haux, hz⟩
  clear haux
  have actual (p : Nat) (l : line) (h : line_enc_with_nop enc labs ffis p l) :
      line_length l = line_len l := by
    cases l with
    | Label i j n =>
      rw [line_enc_with_nop] at h
      simp [line_length, line_len, h]
    | Asm => exact h.2
    | LabAsm a =>
      cases a <;> simp only [line_enc_with_nop] at h <;> first | exact h.2 | exact h
  have push := Aux.M17PartK.push_line line_len (lines_enc_with_nop enc labs ffis)
    (line_enc_with_nop enc labs ffis) (fun _ => True.intro) (fun _ _ _ => rfl) actual pos
  have pad (x : asm.asm) (bs : List (word (Fin 8))) (len : Nat)
      (hb : enc x = bs) (hle : LENGTH bs ≤ len)
      (hd : len % LENGTH nop = 0 ∧ LENGTH bs % LENGTH nop = 0) :
      enc_with_nop enc x (pad_bytes bs len nop) ∧ LENGTH (pad_bytes bs len nop) = len := by
    subst bs
    have hp := hn
    exact ⟨enc_with_nop_pad_bytes _ _ _ _ ⟨he, hle, hd.2, hd.1, hp⟩,
      (Aux.M17PartK.pad_exact _ _ _ hle hd.2 hd.1 hp).2⟩
  induction code generalizing aux with
  | nil => exact ha
  | cons l ls ih =>
    rw [lines_encd] at hc
    rw [EVERY] at hz
    rw [EVERY] at hal
    cases l with
    | Label i j n =>
      rw [pad_section]
      have h : n = 0 := hz.1
      subst n
      rw [if_pos rfl]
      apply ih _ hal.2 _ (push _ (Label i j 0) ha rfl) hz.2
      simpa [MAP, SUM, line_len] using hc.2
    | Asm a bs n =>
      rw [pad_section]
      apply ih _ hal.2 _ (push _ _ ha _) hz.2
      · simpa [MAP, SUM, line_len, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hc.2
      · rw [line_encd] at hc
        exact pad _ _ _ hc.1.1 (Nat.le_of_eq hc.1.2.symm) hal.1
    | LabAsm a w bs n =>
      rw [pad_section]
      apply ih _ hal.2 _ (push _ _ ha _) hz.2
      · simpa [MAP, SUM, line_len, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hc.2
      · cases a <;> simp only [line_encd, line_enc_with_nop] at hc ⊢
        all_goals first
          | exact pad _ _ _ hc.1.1 hc.1.2 hal.1
          | exact (pad _ _ _ hc.1.1 hc.1.2 hal.1).2

/- HOL4: ∀nop code aux pos.
    nop = enc (Inst Skip) ∧ LENGTH nop = 1 ∧ lines_encd enc labs ffis (pos + SUM (MAP line_len aux)) code ∧
    lines_enc_with_nop enc labs ffis pos (REVERSE aux) ∧ EVERY is_Label aux ∧ EVERY label_one code ∧
    label_prefix_zero code ⇒
    lines_enc_with_nop enc labs ffis pos (pad_section nop code aux) -/
theorem lines_enc_with_nop_pad_section (enc : asm.asm → List (word (Fin 8))) (labs : spt (spt Nat)) (ffis : List ffiname) (nop : List (word (Fin 8))) (code : List line) (aux : List line) (pos : Nat) :
    nop = enc (Inst Skip) ∧
        LENGTH nop = 1 ∧
          lines_encd enc labs ffis (pos + SUM (MAP line_len aux)) code ∧
            lines_enc_with_nop enc labs ffis pos (REVERSE aux) ∧
              EVERY is_Label aux ∧ EVERY label_one code ∧ label_prefix_zero code →
      lines_enc_with_nop enc labs ffis pos (pad_section nop code aux) := by
  rintro ⟨he, hn, hc, ha, haux, hz, hpref⟩
  have actual (p : Nat) (l : line) (h : line_enc_with_nop enc labs ffis p l) :
      line_length l = line_len l := by
    cases l with
    | Label i j n =>
      rw [line_enc_with_nop] at h
      simp [line_length, line_len, h]
    | Asm => exact h.2
    | LabAsm a =>
      cases a <;> simp only [line_enc_with_nop] at h <;> first | exact h.2 | exact h
  have push := Aux.M17PartK.push_line line_len (lines_enc_with_nop enc labs ffis)
    (line_enc_with_nop enc labs ffis) (fun _ => True.intro) (fun _ _ _ => rfl) actual pos
  have pad (x : asm.asm) (bs : List (word (Fin 8))) (len : Nat)
      (hb : enc x = bs) (hle : LENGTH bs ≤ len) :
      enc_with_nop enc x (pad_bytes bs len nop) ∧ LENGTH (pad_bytes bs len nop) = len := by
    subst bs
    have hp : 0 < LENGTH nop := by omega
    have hd : len % LENGTH nop = 0 ∧ LENGTH (enc x) % LENGTH nop = 0 := by simp [hn, Nat.mod_one]
    exact ⟨enc_with_nop_pad_bytes _ _ _ _ ⟨he, hle, hd.2, hd.1, hp⟩,
      (Aux.M17PartK.pad_exact _ _ _ hle hd.2 hd.1 hp).2⟩
  induction code generalizing aux with
  | nil => exact ha
  | cons l ls ih =>
    rw [lines_encd] at hc
    rw [EVERY] at hz
    cases l with
    | Label i j n =>
      rw [pad_section]
      rw [Aux.M17PartK.prefix_cons line_len label_prefix_zero (fun _ => rfl)] at hpref
      have hpref : n = 0 ∧ label_prefix_zero ls := hpref True.intro
      rw [if_pos hpref.1]
      apply ih _ _ (push _ (Label i j 0) ha rfl) (by simpa [EVERY, is_Label] using haux) hz.2 hpref.2
      simpa [MAP, SUM, line_len, hpref.1] using hc.2
    | Asm a bs n =>
      rw [pad_section]
      refine lines_enc_with_nop_pad_section1 _ _ _ _ _ _ _ ⟨he, hn, ?_, push _ _ ha ?_, by simp [EVERY, is_Label], hz.2⟩
      · simpa [MAP, SUM, line_len, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hc.2
      · rw [line_encd] at hc
        exact pad _ _ _ hc.1.1 (Nat.le_of_eq hc.1.2.symm)
    | LabAsm a w bs n =>
      rw [pad_section]
      refine lines_enc_with_nop_pad_section1 _ _ _ _ _ _ _ ⟨he, hn, ?_, push _ _ ha ?_, by simp [EVERY, is_Label], hz.2⟩
      · simpa [MAP, SUM, line_len, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hc.2
      · cases a <;> simp only [line_encd, line_enc_with_nop] at hc ⊢
        all_goals first
          | exact pad _ _ _ hc.1.1 hc.1.2
          | exact (pad _ _ _ hc.1.1 hc.1.2).2

/- HOL4: ∀nop code pos.
    0 < LENGTH nop ∧ nop = enc (Inst Skip) ∧
    (LENGTH nop ≠ 1 ⇒ EVERY (sec_aligned (LENGTH nop)) code ∧ EVERY sec_label_zero code) ∧ EVERY sec_label_one code ∧
    all_length_leq code ∧ EVERY sec_label_prefix_zero code ∧ all_encd enc labs ffis pos code ⇒
    all_enc_with_nop enc labs ffis pos (pad_code nop code) -/
theorem all_enc_with_nop_pad_code (enc : asm.asm → List (word (Fin 8))) (labs : spt (spt Nat)) (ffis : List ffiname) (nop : List (word (Fin 8))) (code : List sec) (pos : Nat) :
    0 < LENGTH nop ∧
        nop = enc (Inst Skip) ∧
          (¬LENGTH nop = 1 → EVERY (sec_aligned (LENGTH nop)) code ∧ EVERY sec_label_zero code) ∧
            EVERY sec_label_one code ∧
              EVERY sec_length_leq code ∧ EVERY sec_label_prefix_zero code ∧ all_encd enc labs ffis pos code →
      all_enc_with_nop enc labs ffis pos (pad_code nop code) := by
  rintro ⟨hp, he, hal, ho, -, hz, hc⟩
  have actual (p : Nat) (l : line) (h : line_enc_with_nop enc labs ffis p l) :
      line_length l = line_len l := by
    cases l with
    | Label i j n =>
      rw [line_enc_with_nop] at h
      simp [line_length, line_len, h]
    | Asm => exact h.2
    | LabAsm a =>
      cases a <;> simp only [line_enc_with_nop] at h <;> first | exact h.2 | exact h
  induction code generalizing pos with
  | nil => simp [pad_code, all_enc_with_nop]
  | cons s ss ih =>
    obtain ⟨k, ls, md⟩ := s
    simp only [EVERY, sec_label_one, sec_label_prefix_zero, sec_label_zero,
      sec_aligned, all_encd] at ho hz hc hal
    have tail := ih (pos + SUM (MAP line_len ls)) (fun h => ⟨(hal h).1.2, (hal h).2.2⟩)
      ho.2 hz.2 hc.2
    have glue (xs : List line) (p : Nat) (hx : lines_enc_with_nop enc labs ffis p xs)
        (ht : all_enc_with_nop enc labs ffis (p + SUM (MAP line_len xs)) (pad_code nop ss)) :
        all_enc_with_nop enc labs ffis p (Section k xs md :: pad_code nop ss) := by
      induction xs generalizing p with
      | nil => simpa [all_enc_with_nop, MAP, SUM] using ht
      | cons l xs step =>
        rw [lines_enc_with_nop] at hx
        rw [all_enc_with_nop]
        refine ⟨hx.1, step _ hx.2 ?_⟩
        rw [actual p l hx.1, Nat.add_assoc]
        exact ht
    rw [pad_code]
    apply glue
    · by_cases h : LENGTH nop = 1
      · exact lines_enc_with_nop_pad_section enc labs ffis nop ls [] pos
          ⟨he, h, by simpa [MAP, SUM] using hc.1, True.intro, True.intro, ho.1, hz.1⟩
      · exact lines_enc_with_nop_pad_section0 enc labs ffis nop ls [] pos
          ⟨he, hp, (hal h).1.1, by simpa [MAP, SUM] using hc.1, True.intro, True.intro, (hal h).2.1⟩
    · rw [Aux.M17PartK.pad_size line_len (by intro l; cases l <;> simp [sec_length, line_len])
        label_prefix_zero (fun _ => rfl) nop ls []
        (fun i j n hm => (Aux.M17PartK.every_iff _ _).mp ho.1 _ hm) (fun _ => hz.1)]
      simpa [MAP, SUM] using tail

/- HOL4: ∀l1 pos l2. lab_len_pos_ok pos (l1 ++ l2) ⇔ lab_len_pos_ok pos l1 ∧ lab_len_pos_ok (pos + SUM (MAP line_len l1)) l2 -/
theorem lab_len_pos_ok_append (l1 : List line) (pos : Nat) (l2 : List line) :
    lab_len_pos_ok pos (APPEND l1 l2) = (lab_len_pos_ok pos l1 ∧ lab_len_pos_ok (pos + SUM (MAP line_len l1)) l2) := by
  induction l1 generalizing pos with
  | nil => simp [APPEND, MAP, SUM, lab_len_pos_ok]
  | cons x xs ih =>
    simp only [APPEND, List.cons_append, lab_len_pos_ok, MAP, List.map_cons, SUM] at *
    rw [ih, Nat.add_assoc, and_assoc]

/- HOL4: ∀pos lines. lab_len_pos_ok pos (FST (lines_upd_lab_len pos lines [])) -/
theorem lines_upd_lab_len_pos_ok (pos : Nat) (lines : List line) :
    lab_len_pos_ok pos (Prod.fst (lines_upd_lab_len pos lines [])) := by
  suffices h : ∀ (ls acc : List line) (p : Nat), lab_len_pos_ok pos (REVERSE acc) →
      p = pos + SUM (MAP line_len acc) →
      lab_len_pos_ok pos (lines_upd_lab_len p ls acc).1 from
    h lines [] pos True.intro (by simp [MAP, SUM])
  intro ls
  induction ls with
  | nil => exact fun _ _ h _ => h
  | cons x xs ih =>
    rintro acc p ha rfl
    have push (y : line) (hy : line_lab_len_pos_ok (pos + SUM (MAP line_len acc)) y) :
        lab_len_pos_ok pos (REVERSE (y :: acc)) := by
      rw [REVERSE, List.reverse_cons]
      change lab_len_pos_ok pos (APPEND (REVERSE acc) [y])
      rw [lab_len_pos_ok_append, Aux.M17PartK.sum_map_reverse]
      exact ⟨ha, hy, True.intro⟩
    cases x <;> rw [lines_upd_lab_len] <;> apply ih
    all_goals first
      | apply push
        simp only [line_lab_len_pos_ok]
        <;> split <;> rfl
      | simp [MAP, SUM, line_len, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]

/- HOL4: ∀pos code. all_lab_len_pos_ok pos (upd_lab_len pos code) -/
theorem upd_lab_len_pos_ok (pos : Nat) (code : List sec) : all_lab_len_pos_ok pos (upd_lab_len pos code) := by
  induction code generalizing pos with
  | nil => exact True.intro
  | cons s ss ih =>
    obtain ⟨k, ls, md⟩ := s
    rw [upd_lab_len]
    dsimp only
    rw [all_lab_len_pos_ok]
    refine ⟨lines_upd_lab_len_pos_ok _ _, ?_⟩
    have he := Aux.M17PartK.update_end line_len (by intro l; cases l <;> simp [sec_length, line_len]) ls [] pos
    simp only [MAP, List.map_nil, SUM, Nat.add_zero] at he
    have size := Aux.M17PartK.section_size line_len (by intro l; cases l <;> simp [sec_length, line_len])
    rw [size, Nat.add_zero, he]
    exact ih _

/- HOL4: ∀labs ffis pos enc lines res.
    enc_lines_again_simp labs ffis pos enc lines = (res,T) ∧ lab_len_pos_ok pos lines ⇒ lab_len_pos_ok pos res -/
theorem enc_lines_again_simp_pos_ok (labs : spt (spt Nat)) (ffis : List ffiname) (pos : Nat) (enc : asm.asm → List (word (Fin 8))) (lines : List line) (res : List line) :
    enc_lines_again_simp labs ffis pos enc lines = (res, True) ∧ lab_len_pos_ok pos lines → lab_len_pos_ok pos res := by
  induction lines generalizing pos res with
  | nil =>
    rintro ⟨h, _⟩
    rw [enc_lines_again_simp] at h
    cases h
    exact True.intro
  | cons l ls ih =>
    rintro ⟨h, hp⟩
    rw [lab_len_pos_ok] at hp
    cases l <;> rw [enc_lines_again_simp] at h
    all_goals
      dsimp only at h
      try split at h
    all_goals
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, hf⟩ := h
      rw [lab_len_pos_ok]
      first
      | exact ⟨hp.1, ih _ _ ⟨Prod.ext rfl hf, hp.2⟩⟩
      | have hh := hf.mpr True.intro
        refine ⟨True.intro, ih _ _ ⟨Prod.ext rfl (eq_true hh.2), ?_⟩⟩
        rw [hh.1]
        exact hp.2

/- HOL4: ∀pos labs ffis enc code res.
    enc_secs_again pos labs ffis enc code = (res,T) ∧ all_lab_len_pos_ok pos code ⇒ all_lab_len_pos_ok pos res -/
theorem enc_secs_again_pos_ok (pos : Nat) (labs : spt (spt Nat)) (ffis : List ffiname) (enc : asm.asm → List (word (Fin 8))) (code : List sec) (res : List sec) :
    enc_secs_again pos labs ffis enc code = (res, True) ∧ all_lab_len_pos_ok pos code → all_lab_len_pos_ok pos res := by
  induction code generalizing pos res with
  | nil =>
    rintro ⟨h, _⟩
    rw [enc_secs_again] at h
    cases h
    exact True.intro
  | cons s ss ih =>
    obtain ⟨k, ls, md⟩ := s
    rintro ⟨h, hp⟩
    rw [all_lab_len_pos_ok] at hp
    generalize he : enc_lines_again labs ffis pos enc ls ([], True) = result
    obtain ⟨ys, q, flag⟩ := result
    rw [enc_secs_again, he] at h
    dsimp only at h
    obtain ⟨rfl, hf⟩ := Prod.mk.inj h
    rw [all_lab_len_pos_ok]
    obtain ⟨hflag, hrest⟩ := hf.mpr True.intro
    have go (xs acc : List line) (p : Nat) (b : Prop)
        (e : enc_lines_again labs ffis p enc xs (acc, b) = (ys, q, flag)) :
        b ∧ q = sec_length xs p ∧
          (lab_len_pos_ok p xs → lab_len_pos_ok pos (REVERSE acc) →
            p = pos + SUM (MAP line_len acc) →
            lab_len_pos_ok pos ys ∧ q = pos + SUM (MAP line_len ys)) := by
      induction xs generalizing acc p b with
      | nil =>
        rw [enc_lines_again] at e
        obtain ⟨rfl, e'⟩ := Prod.mk.inj e
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj e'
        refine ⟨hflag, rfl, ?_⟩
        intro _ ha hp
        exact ⟨ha, by rw [← show REVERSE acc = acc.reverse from rfl, Aux.M17PartK.sum_map_reverse]; exact hp⟩
      | cons x xs step =>
        cases x <;> rw [enc_lines_again] at e
        all_goals try split at e
        all_goals
          obtain ⟨hb, hq, hs⟩ := step _ _ _ e
          try obtain ⟨hb, hl⟩ := hb; rw [hl] at hs hq
          refine ⟨hb, hq, ?_⟩
          intro hx ha hp
          rw [lab_len_pos_ok] at hx
          apply hs hx.2
          · rw [REVERSE, List.reverse_cons]
            change lab_len_pos_ok pos (APPEND (REVERSE acc) [_])
            rw [lab_len_pos_ok_append, Aux.M17PartK.sum_map_reverse, ← hp]
            refine ⟨ha, ?_, True.intro⟩
            exact hx.1
          · simp [hp, MAP, SUM, line_len, Nat.add_comm, Nat.add_left_comm]
    obtain ⟨_, hq, hs⟩ := go _ _ _ _ he
    obtain ⟨hy, hyq⟩ := hs hp.1 True.intro (by simp [MAP, SUM])
    have size := Aux.M17PartK.section_size line_len (by intro l; cases l <;> simp [sec_length, line_len])
    rw [size, Nat.add_zero, ← hyq]
    refine ⟨hy, ih q _ ⟨Prod.ext rfl (eq_true hrest), ?_⟩⟩
    rw [hq, size, Nat.add_comm]
    simpa [size] using hp.2

/- HOL4: ∀pos ls. EVEN pos ∧ lab_len_pos_ok pos ls ⇒ label_prefix_zero ls -/
theorem lab_len_pos_ok_even_prefix_zero (pos : Nat) (ls : List line) :
    EVEN pos ∧ lab_len_pos_ok pos ls → label_prefix_zero ls := by
  have pref := Aux.M17PartK.prefix_cons line_len label_prefix_zero (fun _ => rfl)
  induction ls generalizing pos with
  | nil => simp [label_prefix_zero, LENGTH]
  | cons x xs ih =>
    rintro ⟨he, h⟩
    rw [lab_len_pos_ok] at h
    cases x with
    | Label i j n =>
      simp only [pref, is_Label, line_len, true_implies]
      simp only [line_lab_len_pos_ok, he, if_true, line_len] at h
      exact ⟨h.1, ih pos ⟨he, by simpa [h.1] using h.2⟩⟩
    | Asm a bs n =>
      simp [pref, is_Label]
    | LabAsm a w bs n =>
      simp [pref, is_Label]

/- HOL4: ∀nop lines aux pos.
    lab_len_pos_ok (pos + SUM (MAP line_len aux)) lines ∧ lab_len_pos_ok pos (REVERSE aux) ∧ EVERY label_zero aux ∧
    (NULL aux ∨ is_Label (HD aux) ⇒ label_prefix_zero lines) ⇒
    lab_len_pos_ok pos (pad_section nop lines aux) -/
theorem pad_section_pos_ok (nop : List (word (Fin 8))) (lines : List line) (aux : List line) (pos : Nat) :
    lab_len_pos_ok (pos + SUM (MAP line_len aux)) lines ∧
        lab_len_pos_ok pos (REVERSE aux) ∧
          EVERY label_zero aux ∧ (NULL aux ∨ is_Label (HD aux) → label_prefix_zero lines) →
      lab_len_pos_ok pos (pad_section nop lines aux) := by
  have pref := Aux.M17PartK.prefix_cons line_len label_prefix_zero (fun _ => rfl)
  rintro ⟨hl, ha, hz, hg⟩
  clear hz
  have push (xs : List line) (y : line)
      (hx : lab_len_pos_ok pos (REVERSE xs))
      (hy : line_lab_len_pos_ok (pos + SUM (MAP line_len xs)) y) :
      lab_len_pos_ok pos (REVERSE (y :: xs)) := by
    rw [REVERSE, List.reverse_cons]
    change lab_len_pos_ok pos (APPEND (REVERSE xs) [y])
    rw [lab_len_pos_ok_append, Aux.M17PartK.sum_map_reverse]
    exact ⟨hx, hy, True.intro⟩
  induction lines generalizing aux with
  | nil => exact ha
  | cons x xs ih =>
    rw [lab_len_pos_ok] at hl
    cases x with
    | Label i j n =>
      rw [pad_section]
      simp only [line_lab_len_pos_ok, line_len] at hl
      have hn : n = 0 ∨ n = 1 := by
        have h := hl.1
        split at h <;> simp [h]
      have he : EVEN (pos + SUM (MAP line_len aux) + n) := by
        have h := hl.1
        split at h
        · rw [h, Nat.add_zero]; assumption
        · rw [h, EVEN]; assumption
      let acc := if n = 0 then aux else add_nop nop aux
      have hs : SUM (MAP line_len acc) = SUM (MAP line_len aux) + n ∧
          lab_len_pos_ok pos (REVERSE acc) := by
        rcases hn with h | h
        · simp only [acc, h, if_true, Nat.add_zero]
          exact ⟨True.intro, ha⟩
        · have hne : ¬NULL aux ∧ ¬is_Label (HD aux) := by
            have bad (hh : NULL aux ∨ is_Label (HD aux)) : False := by
              have hp := hg hh
              simp only [pref, is_Label, line_len, true_implies] at hp
              exact Nat.one_ne_zero (h.symm.trans hp.1)
            exact ⟨fun hh => bad (.inl hh), fun hh => bad (.inr hh)⟩
          simp only [acc, h, Nat.one_ne_zero, if_false]
          constructor
          · apply Aux.M17PartK.add_size line_len (by intro l; cases l <;> simp [sec_length, line_len])
            cases aux with
            | nil => exact False.elim (hne.1 True.intro)
            | cons => exact fun hh => hne.2 hh.1
          · cases aux with
            | nil => exact False.elim (hne.1 True.intro)
            | cons y ys =>
              cases y with
              | Label => exact False.elim (hne.2 True.intro)
              | _ =>
                rw [add_nop]
                rw [REVERSE, List.reverse_cons] at ha
                change lab_len_pos_ok pos (APPEND (REVERSE ys) [_]) at ha
                rw [lab_len_pos_ok_append, Aux.M17PartK.sum_map_reverse] at ha
                apply push _ _ ha.1
                exact ha.2.1
      have hnew : pos + SUM (MAP line_len (Label i j 0 :: acc)) =
          pos + SUM (MAP line_len aux) + n := by
        change pos + (0 + SUM (MAP line_len acc)) = _
        rw [Nat.zero_add, hs.1, Nat.add_assoc]
      apply ih (Label i j 0 :: acc)
      · rw [hnew]
        exact hl.2
      · apply push _ _ hs.2
        rw [line_lab_len_pos_ok, hs.1, ← Nat.add_assoc, if_pos he]
      · exact fun _ => lab_len_pos_ok_even_prefix_zero _ _ ⟨he, hl.2⟩
    | _ =>
      rw [pad_section]
      apply ih
      · simpa [MAP, SUM, line_len, Nat.add_comm, Nat.add_assoc, Nat.add_left_comm] using hl.2
      · apply push _ _ ha
        exact True.intro
      · simp [NULL, HD, is_Label]

/- HOL4: ∀nop xs aux.
    LENGTH nop = 1 ∧ EVERY label_one xs ∧ (EVERY is_Label aux ⇒ label_prefix_zero xs) ⇒
    SUM (MAP line_len (pad_section nop xs aux)) = SUM (MAP line_len xs) + SUM (MAP line_len aux) -/
theorem line_len_pad_section (nop : List (word (Fin 8))) (xs : List line) (aux : List line) :
    LENGTH nop = 1 ∧ EVERY label_one xs ∧ (EVERY is_Label aux → label_prefix_zero xs) →
      SUM (MAP line_len (pad_section nop xs aux)) = SUM (MAP line_len xs) + SUM (MAP line_len aux) := by
  rintro ⟨_, ho, hp⟩
  apply Aux.M17PartK.pad_size line_len (by intro l; cases l <;> simp [sec_length, line_len])
    label_prefix_zero (fun _ => rfl) nop xs aux _ hp
  intro i j n hm
  exact (Aux.M17PartK.every_iff _ _).mp ho _ hm

/- HOL4: ∀nop code pos.
    all_lab_len_pos_ok pos code ∧ (LENGTH nop ≠ 1 ⇒ EVERY sec_label_zero code) ∧ EVERY sec_label_one code ∧
    EVERY sec_label_prefix_zero code ⇒
    all_lab_len_pos_ok pos (pad_code nop code) -/
theorem all_lab_len_pos_ok_pad_code (nop : List (word (Fin 8))) (code : List sec) (pos : Nat) :
    all_lab_len_pos_ok pos code ∧
        (¬LENGTH nop = 1 → EVERY sec_label_zero code) ∧ EVERY sec_label_one code ∧ EVERY sec_label_prefix_zero code →
      all_lab_len_pos_ok pos (pad_code nop code) := by
  rintro ⟨hl, hz, ho, hp⟩
  induction code generalizing pos with
  | nil => exact True.intro
  | cons s ss ih =>
    obtain ⟨k, ls, md⟩ := s
    simp only [EVERY, sec_label_one, sec_label_prefix_zero, sec_label_zero,
      all_lab_len_pos_ok] at hz ho hp hl
    have hs : SUM (MAP line_len (pad_section nop ls [])) = SUM (MAP line_len ls) := by
      have hs := Aux.M17PartK.pad_size line_len (by intro l; cases l <;> simp [sec_length, line_len])
        label_prefix_zero (fun _ => rfl) nop ls []
        (fun i j n hm => (Aux.M17PartK.every_iff _ _).mp ho.1 _ hm) (fun _ => hp.1)
      simpa [MAP, SUM] using hs
    rw [pad_code, all_lab_len_pos_ok]
    have size := Aux.M17PartK.section_size line_len (by intro l; cases l <;> simp [sec_length, line_len])
    rw [size, hs, ← size]
    exact ⟨pad_section_pos_ok nop ls [] pos
      ⟨by simpa [MAP, SUM] using hl.1, True.intro, True.intro, fun _ => hp.1⟩,
      ih _ hl.2 (fun h => (hz h).2) ho.2 hp.2⟩

/- HOL4: ∀labs ffis pos l1 l2.
    lines_offset_ok labs ffis pos (l1 ++ l2) ⇔
    lines_offset_ok labs ffis pos l1 ∧ lines_offset_ok labs ffis (pos + SUM (MAP line_len l1)) l2 -/
theorem lines_offset_ok_append (labs : spt (spt Nat)) (ffis : List ffiname) (pos : Nat) (l1 : List line) (l2 : List line) :
    lines_offset_ok labs ffis pos (APPEND l1 l2) =
      (lines_offset_ok labs ffis pos l1 ∧ lines_offset_ok labs ffis (pos + SUM (MAP line_len l1)) l2) := by
  induction l1 generalizing pos with
  | nil => simp [APPEND, MAP, SUM, lines_offset_ok]
  | cons x xs ih =>
    simp only [APPEND, List.cons_append, lines_offset_ok, MAP, List.map_cons, SUM] at *
    rw [ih, Nat.add_assoc, and_assoc]

/- HOL4: ∀labs ffis pos enc lines res ok.
    enc_lines_again_simp labs ffis pos enc lines = (res,ok) ⇒ lines_offset_ok labs ffis pos res -/
theorem enc_lines_again_simp_offset_ok (labs : spt (spt Nat)) (ffis : List ffiname) (pos : Nat) (enc : asm.asm → List (word (Fin 8))) (lines : List line) (res : List line) (ok : Prop) :
    enc_lines_again_simp labs ffis pos enc lines = (res, ok) → lines_offset_ok labs ffis pos res := by
  induction lines generalizing pos res ok with
  | nil =>
    intro h
    rw [enc_lines_again_simp] at h
    cases h
    exact True.intro
  | cons l ls ih =>
    intro h
    cases l <;> rw [enc_lines_again_simp] at h
    all_goals
      dsimp only at h
      try split at h
    all_goals
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, hf⟩ := h
      rw [lines_offset_ok]
      constructor
      · simp only [line_offset_ok] <;> first | assumption | rfl | exact True.intro
      · exact ih _ _ _ rfl

/- HOL4: ∀pos labs ffis enc ls res ok. enc_secs_again pos labs ffis enc ls = (res,ok) ⇒ offset_ok labs ffis pos res -/
theorem enc_secs_again_offset_ok (pos : Nat) (labs : spt (spt Nat)) (ffis : List ffiname) (enc : asm.asm → List (word (Fin 8))) (ls : List sec) (res : List sec) (ok : Prop) :
    enc_secs_again pos labs ffis enc ls = (res, ok) → offset_ok labs ffis pos res := by
  induction ls generalizing pos res ok with
  | nil =>
    intro h
    rw [enc_secs_again] at h
    cases h
    exact True.intro
  | cons s ss ih =>
    obtain ⟨k, ls, md⟩ := s
    intro h
    generalize he : enc_lines_again labs ffis pos enc ls ([], True) = result
    obtain ⟨ys, q, flag⟩ := result
    rw [enc_secs_again, he] at h
    dsimp only at h
    obtain ⟨rfl, hf⟩ := Prod.mk.inj h
    rw [offset_ok]
    have go (xs acc : List line) (p : Nat) (b : Prop)
        (e : enc_lines_again labs ffis p enc xs (acc, b) = (ys, q, flag))
        (ha : lines_offset_ok labs ffis pos (REVERSE acc))
        (hp : p = pos + SUM (MAP line_len acc)) :
        lines_offset_ok labs ffis pos ys ∧ q = pos + SUM (MAP line_len ys) := by
      induction xs generalizing acc p b with
      | nil =>
        rw [enc_lines_again] at e
        obtain ⟨rfl, e'⟩ := Prod.mk.inj e
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj e'
        exact ⟨ha, by rw [← show REVERSE acc = acc.reverse from rfl, Aux.M17PartK.sum_map_reverse]; exact hp⟩
      | cons x xs step =>
        cases x <;> rw [enc_lines_again] at e
        all_goals try split at e
        all_goals
          apply step _ _ _ e
          · rw [REVERSE, List.reverse_cons]
            change lines_offset_ok labs ffis pos (APPEND (REVERSE acc) [_])
            rw [lines_offset_ok_append, Aux.M17PartK.sum_map_reverse, ← hp]
            refine ⟨ha, ?_, True.intro⟩
            simp only [line_offset_ok] <;> assumption
          · simp [hp, MAP, SUM, line_len, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    obtain ⟨hy, hyq⟩ := go _ _ _ _ he True.intro (by simp [MAP, SUM])
    rw [← hyq]
    exact ⟨hy, ih _ _ _ rfl⟩

/- HOL4: ∀nop lines aux labs ffis pos.
    lab_len_pos_ok (pos + SUM (MAP line_len aux)) lines ∧ lab_len_pos_ok pos (REVERSE aux) ∧ EVERY label_zero aux ∧
    (¬NULL lines ∧ is_Label (HD lines) ∧ line_len (HD lines) = 1 ⇒ ¬NULL aux ∧ ¬is_Label (HD aux)) ∧
    lines_offset_ok labs ffis pos (REVERSE aux ++ lines) ⇒
    lines_offset_ok labs ffis pos (pad_section nop lines aux) -/
theorem lines_offset_ok_pad_section (nop : List (word (Fin 8))) (lines : List line) (aux : List line) (labs : spt (spt Nat)) (ffis : List ffiname) (pos : Nat) :
    lab_len_pos_ok (pos + SUM (MAP line_len aux)) lines ∧
        lab_len_pos_ok pos (REVERSE aux) ∧
          EVERY label_zero aux ∧
            (¬NULL lines ∧ is_Label (HD lines) ∧ line_len (HD lines) = 1 → ¬NULL aux ∧ ¬is_Label (HD aux)) ∧
              lines_offset_ok labs ffis pos (APPEND (REVERSE aux) lines) →
      lines_offset_ok labs ffis pos (pad_section nop lines aux) := by
  have pref := Aux.M17PartK.prefix_cons line_len label_prefix_zero (fun _ => rfl)
  rintro ⟨hl, ha, hz, hg, ho⟩
  clear ha hz
  rw [lines_offset_ok_append, Aux.M17PartK.sum_map_reverse] at ho
  obtain ⟨ha, ho⟩ := ho
  have push (xs : List line) (y : line)
      (hx : lines_offset_ok labs ffis pos (REVERSE xs))
      (hy : line_offset_ok labs ffis (pos + SUM (MAP line_len xs)) y) :
      lines_offset_ok labs ffis pos (REVERSE (y :: xs)) := by
    rw [REVERSE, List.reverse_cons]
    change lines_offset_ok labs ffis pos (APPEND (REVERSE xs) [y])
    rw [lines_offset_ok_append, Aux.M17PartK.sum_map_reverse]
    exact ⟨hx, hy, True.intro⟩
  induction lines generalizing aux with
  | nil => exact ha
  | cons x xs ih =>
    rw [lab_len_pos_ok] at hl
    rw [lines_offset_ok] at ho
    cases x with
    | Label i j n =>
      rw [pad_section]
      simp only [line_lab_len_pos_ok, line_len] at hl
      have hn : n = 0 ∨ n = 1 := by
        have h := hl.1
        split at h <;> simp [h]
      have he : EVEN (pos + SUM (MAP line_len aux) + n) := by
        have h := hl.1
        split at h
        · rw [h, Nat.add_zero]; assumption
        · rw [h, EVEN]; assumption
      let acc := if n = 0 then aux else add_nop nop aux
      have hs : SUM (MAP line_len acc) = SUM (MAP line_len aux) + n ∧
          lines_offset_ok labs ffis pos (REVERSE acc) := by
        rcases hn with h | h
        · simp only [acc, h, if_true, Nat.add_zero]
          exact ⟨True.intro, ha⟩
        · have hne : ¬NULL aux ∧ ¬is_Label (HD aux) := by
            apply hg
            simp [NULL, HD, is_Label, line_len, h]
          simp only [acc, h, Nat.one_ne_zero, if_false]
          constructor
          · apply Aux.M17PartK.add_size line_len (by intro l; cases l <;> simp [sec_length, line_len])
            cases aux with
            | nil => exact False.elim (hne.1 True.intro)
            | cons => exact fun hh => hne.2 hh.1
          · cases aux with
            | nil => exact False.elim (hne.1 True.intro)
            | cons y ys =>
              cases y with
              | Label => exact False.elim (hne.2 True.intro)
              | _ =>
                rw [add_nop]
                rw [REVERSE, List.reverse_cons] at ha
                change lines_offset_ok labs ffis pos (APPEND (REVERSE ys) [_]) at ha
                rw [lines_offset_ok_append, Aux.M17PartK.sum_map_reverse] at ha
                apply push _ _ ha.1
                exact ha.2.1
      have hnew : pos + SUM (MAP line_len (Label i j 0 :: acc)) =
          pos + SUM (MAP line_len aux) + n := by
        change pos + (0 + SUM (MAP line_len acc)) = _
        rw [Nat.zero_add, hs.1, Nat.add_assoc]
      apply ih (Label i j 0 :: acc)
      · rw [hnew]
        exact hl.2
      · intro h
        have hp := lab_len_pos_ok_even_prefix_zero _ _ ⟨he, hl.2⟩
        cases xs with
        | nil => exact False.elim (h.1 True.intro)
        | cons y ys =>
          cases y with
          | Label a b m =>
            simp only [pref, is_Label, line_len, true_implies] at hp
            exact False.elim (Nat.one_ne_zero (h.2.2.symm.trans hp.1))
          | _ => exact False.elim h.2.1
      · exact push _ _ hs.2 True.intro
      · rw [hnew]
        exact ho.2
    | _ =>
      rw [pad_section]
      apply ih
      · simpa [MAP, SUM, line_len, Nat.add_comm, Nat.add_assoc, Nat.add_left_comm] using hl.2
      · simp [NULL, HD, is_Label]
      · apply push _ _ ha
        exact ho.1
      · simpa [MAP, SUM, line_len, Nat.add_comm, Nat.add_assoc, Nat.add_left_comm] using ho.2

/- HOL4: ∀labs ffis pos code.
    (LENGTH nop ≠ 1 ⇒ EVERY sec_label_zero code) ∧ EVERY sec_label_one code ∧ EVERY sec_label_prefix_zero code ∧
    all_lab_len_pos_ok pos code ∧ offset_ok labs ffis pos code ⇒
    offset_ok labs ffis pos (pad_code nop code) -/
theorem offset_ok_pad_code (nop : List (word (Fin 8))) (labs : spt (spt Nat)) (ffis : List ffiname) (pos : Nat) (code : List sec) :
    (¬LENGTH nop = 1 → EVERY sec_label_zero code) ∧
        EVERY sec_label_one code ∧
          EVERY sec_label_prefix_zero code ∧ all_lab_len_pos_ok pos code ∧ offset_ok labs ffis pos code →
      offset_ok labs ffis pos (pad_code nop code) := by
  have pref := Aux.M17PartK.prefix_cons line_len label_prefix_zero (fun _ => rfl)
  rintro ⟨hz, ho, hp, hl, hf⟩
  induction code generalizing pos with
  | nil => exact True.intro
  | cons s ss ih =>
    obtain ⟨k, ls, md⟩ := s
    simp only [EVERY, sec_label_one, sec_label_prefix_zero, sec_label_zero,
      all_lab_len_pos_ok, offset_ok] at hz ho hp hl hf
    have hs : SUM (MAP line_len (pad_section nop ls [])) = SUM (MAP line_len ls) := by
      have hs := Aux.M17PartK.pad_size line_len (by intro l; cases l <;> simp [sec_length, line_len])
        label_prefix_zero (fun _ => rfl) nop ls []
        (fun i j n hm => (Aux.M17PartK.every_iff _ _).mp ho.1 _ hm) (fun _ => hp.1)
      simpa [MAP, SUM] using hs
    rw [pad_code, offset_ok]
    have size := Aux.M17PartK.section_size line_len (by intro l; cases l <;> simp [sec_length, line_len])
    rw [size, Nat.add_zero] at hl
    rw [hs]
    refine ⟨lines_offset_ok_pad_section nop ls [] labs ffis pos
      ⟨by simpa [MAP, SUM] using hl.1, True.intro, True.intro, ?_, hf.1⟩,
      ih _ (fun h => (hz h).2) ho.2 hp.2 hl.2 hf.2⟩
    intro h
    have start := hp.1
    cases ls with
    | nil => exact False.elim (h.1 True.intro)
    | cons y ys =>
      cases y with
      | Label a b m =>
        simp only [pref, is_Label, line_len, true_implies] at start
        exact False.elim (Nat.one_ne_zero (h.2.2.symm.trans start.1))
      | _ => exact False.elim h.2.1

/- HOL4: domain (zero_labs_acc_of l acc) = IMAGE FST (restrict_zero (labs_of l)) ∪ domain acc -/
theorem zero_labs_acc_of_eq_zero_labs_of (l : asm_with_lab) (acc : spt Unit) :
    domain (zero_labs_acc_of l acc) = UNION (IMAGE Prod.fst (restrict_zero (labs_of l))) (domain acc) := by
  funext n
  rw [UNION, Aux.M17PartK.image_zero]
  cases l <;> try (rename_i a; cases a)
  all_goals
    simp only [zero_labs_acc_of, labs_of, INSERT, EMPTY, Prod.mk.injEq, or_false,
      false_or]
    <;> split <;> simp_all [Aux.M17PartK.domain_insert, eq_comm]

/- HOL4: domain (line_get_zero_labs_acc l acc) = IMAGE FST (restrict_zero (line_get_labels l)) ∪ domain acc -/
theorem line_get_zero_labs_acc_eq_line_get_zero_labels (l : line) (acc : spt Unit) :
    domain (line_get_zero_labs_acc l acc) = UNION (IMAGE Prod.fst (restrict_zero (line_get_labels l))) (domain acc) := by
  cases l with
  | LabAsm => exact zero_labs_acc_of_eq_zero_labs_of _ _
  | _ =>
    funext k
    simp [line_get_zero_labs_acc, line_get_labels, UNION, Aux.M17PartK.image_zero, EMPTY]

/- HOL4: domain (sec_get_zero_labs_acc sec acc) = IMAGE FST (restrict_zero (sec_get_labels sec)) ∪ domain acc -/
theorem sec_get_zero_labs_acc_eq_sec_get_zero_labels (sec : labLang.sec) (acc : spt Unit) :
    domain (sec_get_zero_labs_acc sec acc) = UNION (IMAGE Prod.fst (restrict_zero (sec_get_labels sec))) (domain acc) := by
  obtain ⟨k, ls, md⟩ := sec
  exact Aux.M17PartK.fold_zero line_get_zero_labs_acc_eq_line_get_zero_labels ls acc

/- HOL4: domain (FOLDR sec_get_zero_labs_acc acc code) = IMAGE FST (restrict_zero (get_labels code)) ∪ domain acc -/
theorem get_zero_labs_acc_eq_get_zero_labels (acc : spt Unit) (code : List sec) :
    domain (FOLDR sec_get_zero_labs_acc acc code) = UNION (IMAGE Prod.fst (restrict_zero (get_labels code))) (domain acc) := by
  exact Aux.M17PartK.fold_zero sec_get_zero_labs_acc_eq_sec_get_zero_labels code acc

/- HOL4: zero_labs_acc_exist labs code ⇔ restrict_zero (get_labels code) ⊆ labs_domain labs -/
theorem zero_labs_acc_exist_eq {α : Type} (labs : spt (spt α)) (code : List sec) :
    zero_labs_acc_exist labs code = SUBSET (restrict_zero (get_labels code)) (labs_domain labs) := by
  let t := lab_to_target.get_zero_labs_acc code
  have hd (n : Nat) : n ∈ MAP Prod.fst (sptree.toAList t) ↔ get_labels code (n, 0) := by
    rw [← show MEM n (MAP Prod.fst (sptree.toAList t)) = (n ∈ MAP Prod.fst (sptree.toAList t)) from rfl,
      misc.toAList_domain]
    change domain (FOLDR sec_get_zero_labs_acc LN code) n ↔ _
    rw [get_zero_labs_acc_eq_get_zero_labels]
    simp [UNION, Aux.M17PartK.image_zero, domain, EMPTY]
  have hlookup (n : Nat) :
      (match sptree.lookup n labs with
        | none => False
        | some l => sptree.lookup 0 l ≠ none) ↔ labs_domain labs (n, 0) := by
    have hdom : labs_domain labs (n, 0) ↔ lab_lookup n 0 labs ≠ none := by
      constructor
      · rintro ⟨⟨i, j⟩, h⟩
        change ((n, 0), True) = ((i, j), _) at h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Prod.mk.inj h).1
        exact (Prod.mk.inj h).2.mp True.intro
      · intro h
        exact ⟨(n, 0), Prod.ext rfl (eq_true h).symm⟩
    rw [hdom, lab_lookup]
    cases sptree.lookup n labs <;> simp
  apply propext
  unfold zero_labs_acc_exist
  rw [Aux.M17PartK.every_iff]
  constructor
  · rintro he ⟨i, j⟩ ⟨hm, hj⟩
    change j = 0 at hj
    subst j
    obtain ⟨⟨a, u⟩, hu, rfl⟩ := List.mem_map.mp ((hd i).mpr hm)
    exact (hlookup a).mp (he (a, u) hu)
  · rintro hs ⟨i, u⟩ hu
    exact (hlookup i).mpr (hs (i, 0) ⟨(hd i).mp (List.mem_map.mpr ⟨(i, u), hu, rfl⟩), rfl⟩)

/- HOL4: ∀l1 l2. line_similar l1 l2 ⇒ (line_labs_exist labs l1 ⇔ line_labs_exist labs l2) -/
theorem line_similar_line_labs_exist {α : Type} (labs : spt (spt α)) (l1 : line) (l2 : line) :
    line_similar l1 l2 → line_labs_exist labs l1 = line_labs_exist labs l2 := by
  cases l1 <;> cases l2 <;> simp [line_similar, line_labs_exist] <;> grind

/- HOL4: ∀c1 c2. code_similar c1 c2 ⇒ (all_labs_exist labs c1 ⇔ all_labs_exist labs c2) -/
theorem code_similar_all_labs_exist {α : Type} (labs : spt (spt α)) (c1 : List sec) (c2 : List sec) :
    code_similar c1 c2 → EVERY (sec_labs_exist labs) c1 = EVERY (sec_labs_exist labs) c2 := by
  induction c1 generalizing c2 with
  | nil => cases c2 <;> simp [code_similar]
  | cons s ss ih =>
    obtain ⟨k, ls, md⟩ := s
    cases c2 with
    | nil => simp [code_similar]
    | cons s' ss' =>
      obtain ⟨k', ls', md'⟩ := s'
      rw [code_similar]
      rintro ⟨hr, hl, _⟩
      rw [EVERY, EVERY, sec_labs_exist, sec_labs_exist, ih _ hr,
        Aux.M17PartK.every_rel (line_similar_line_labs_exist labs) hl]

/- HOL4: ∀nop code. all_labs_exist labs (pad_code nop code) ⇔ all_labs_exist labs code -/
theorem all_labs_exist_pad_code {α : Type} (labs : spt (spt α)) (nop : List (word (Fin 8))) (code : List sec) :
    EVERY (sec_labs_exist labs) (pad_code nop code) = EVERY (sec_labs_exist labs) code := by
  have hadd (ls : List line) :
      EVERY (line_labs_exist labs) (add_nop nop ls) = EVERY (line_labs_exist labs) ls := by
    induction ls with
    | nil => rfl
    | cons x xs ih => cases x <;> simp [add_nop, EVERY, line_labs_exist, ih]
  have hsec (ls acc : List line) :
      EVERY (line_labs_exist labs) (pad_section nop ls acc) =
        (EVERY (line_labs_exist labs) acc ∧ EVERY (line_labs_exist labs) ls) := by
    induction ls generalizing acc with
    | nil => simp [pad_section, EVERY, Aux.M17PartK.every_iff]
    | cons x xs ih =>
      cases x <;> simp [pad_section, ih, EVERY, line_labs_exist, and_assoc, and_left_comm]
      split <;> simp [hadd]
  induction code with
  | nil => rfl
  | cons s ss ih =>
    cases s
    simp [pad_code, EVERY, sec_labs_exist, hsec, ih]

/- HOL4: ∀labs ffis pos enc lines acc ok res ok' k.
    enc_lines_again labs ffis pos enc lines (acc,ok) = (res,ok') ∧ EVERY (line_labs_exist labs') acc ∧
    EVERY (line_labs_exist labs') lines ⇒
    EVERY (line_labs_exist labs') res -/
theorem enc_lines_again_line_labs_exist {α β : Type} (labs' : spt (spt β)) (labs : spt (spt Nat)) (ffis : List ffiname) (pos : Nat) (enc : asm.asm → List (word (Fin 8))) (lines : List line) (acc : List line) (ok : Prop) (res : List line) (ok' : Nat × Prop) (k : α) :
    enc_lines_again labs ffis pos enc lines (acc, ok) = (res, ok') ∧
        EVERY (line_labs_exist labs') acc ∧ EVERY (line_labs_exist labs') lines →
      EVERY (line_labs_exist labs') res := by
  induction lines generalizing pos acc ok with
  | nil =>
    rintro ⟨h, ha, _⟩
    rw [enc_lines_again] at h
    obtain ⟨rfl, _⟩ := Prod.mk.inj h
    simpa [Aux.M17PartK.every_iff] using ha
  | cons x xs ih =>
    rintro ⟨h, ha, hl⟩
    rw [EVERY] at hl
    cases x <;> rw [enc_lines_again] at h
    all_goals
      try split at h
    all_goals exact ih _ _ _ ⟨h, ⟨hl.1, ha⟩, hl.2⟩

/- HOL4: ∀pos ffis labs enc ls res ok k.
    enc_secs_again pos ffis labs enc ls = (res,ok) ∧ all_labs_exist labs' ls ⇒ all_labs_exist labs' res -/
theorem enc_secs_again_all_labs_exist {α β : Type} (labs' : spt (spt β)) (pos : Nat) (ffis : spt (spt Nat)) (labs : List ffiname) (enc : asm.asm → List (word (Fin 8))) (ls : List sec) (res : List sec) (ok : Prop) (k : α) :
    enc_secs_again pos ffis labs enc ls = (res, ok) ∧ EVERY (sec_labs_exist labs') ls → EVERY (sec_labs_exist labs') res := by
  induction ls generalizing pos res ok with
  | nil =>
    rintro ⟨h, _⟩
    rw [enc_secs_again] at h
    cases h
    exact True.intro
  | cons s ss ih =>
    obtain ⟨i, xs, md⟩ := s
    rintro ⟨h, hl⟩
    rw [EVERY, sec_labs_exist] at hl
    rw [enc_secs_again] at h
    dsimp only at h
    obtain ⟨rfl, _⟩ := Prod.mk.inj h
    rw [EVERY, sec_labs_exist]
    exact ⟨enc_lines_again_line_labs_exist labs' ffis labs pos enc xs [] True _ _ k
      ⟨rfl, True.intro, hl.1⟩, ih _ _ _ ⟨rfl, hl.2⟩⟩

/- HOL4: ∀pos code. all_labs_exist labs (upd_lab_len pos code) ⇔ all_labs_exist labs code -/
theorem upd_lab_len_all_labs_exist {α : Type} (labs : spt (spt α)) (pos : Nat) (code : List sec) :
    EVERY (sec_labs_exist labs) (upd_lab_len pos code) = EVERY (sec_labs_exist labs) code := by
  have hsec (xs acc : List line) (p : Nat) :
      EVERY (line_labs_exist labs) (lines_upd_lab_len p xs acc).1 =
        (EVERY (line_labs_exist labs) acc ∧ EVERY (line_labs_exist labs) xs) := by
    induction xs generalizing acc p with
    | nil => simp [lines_upd_lab_len, EVERY, Aux.M17PartK.every_iff]
    | cons x xs ih =>
      cases x <;> simp [lines_upd_lab_len, ih, EVERY, line_labs_exist, and_assoc, and_left_comm]
  induction code generalizing pos with
  | nil => rfl
  | cons s ss ih =>
    cases s
    simp [upd_lab_len, EVERY, sec_labs_exist, hsec, ih]

/- HOL4: ∀l1 l2. line_similar l1 l2 ⇒ line_get_code_labels l1 = line_get_code_labels l2 -/
theorem line_similar_line_get_code_labels (l1 : line) (l2 : line) :
    line_similar l1 l2 → line_get_code_labels l1 = line_get_code_labels l2 := by
  cases l1 <;> cases l2 <;> simp [line_similar, line_get_code_labels] <;> grind

/- HOL4: ∀c1 c2. code_similar c1 c2 ⇒ get_code_labels c1 = get_code_labels c2 -/
theorem code_similar_get_code_labels (c1 : List sec) (c2 : List sec) :
    code_similar c1 c2 → get_code_labels c1 = get_code_labels c2 := by
  induction c1 generalizing c2 with
  | nil => cases c2 <;> simp [code_similar]
  | cons s ss ih =>
    obtain ⟨k, ls, md⟩ := s
    cases c2 with
    | nil => simp [code_similar]
    | cons s' ss' =>
      obtain ⟨k', ls', md'⟩ := s'
      rw [code_similar]
      rintro ⟨hr, hl, rfl⟩
      have ht := ih _ hr
      unfold get_code_labels at ht ⊢
      rw [Aux.M17PartK.labels_cons, Aux.M17PartK.labels_cons labProps.sec_get_code_labels (Section k ls' md'),
        labProps.sec_get_code_labels, labProps.sec_get_code_labels, ht,
        Aux.M17PartK.labels_rel line_similar_line_get_code_labels hl]

/- HOL4: ∀labs line. line_labs_exist labs line ⇔ line_get_labels line ⊆ labs_domain labs -/
theorem line_labs_exist_get_labels {α : Type} (labs : spt (spt α)) (line : labLang.line) :
    line_labs_exist labs line = SUBSET (line_get_labels line) (labs_domain labs) := by
  cases line with
  | LabAsm a w bs n =>
    rw [line_labs_exist, line_get_labels]
    apply propext
    constructor
    · rintro h ⟨i, j⟩ hij
      exact ⟨(i, j), Prod.ext rfl (eq_true (h i j hij)).symm⟩
    · intro h i j hij
      obtain ⟨⟨k, l⟩, he⟩ := h (i, j) hij
      change ((i, j), True) = ((k, l), _) at he
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Prod.mk.inj he).1
      exact (Prod.mk.inj he).2.mp True.intro
  | _ => simp [line_labs_exist, line_get_labels, SUBSET, EMPTY]

/- HOL4: ∀labs sec. sec_labs_exist labs sec ⇔ sec_get_labels sec ⊆ labs_domain labs -/
theorem sec_labs_exist_get_labels {α : Type} (labs : spt (spt α)) (sec : labLang.sec) :
    sec_labs_exist labs sec = SUBSET (sec_get_labels sec) (labs_domain labs) := by
  obtain ⟨k, ls, md⟩ := sec
  exact Aux.M17PartK.every_subset (line_labs_exist_get_labels labs) ls

/- HOL4: all_labs_exist labs code ⇔ get_labels code ⊆ labs_domain labs -/
theorem all_labs_exist_get_labels {α : Type} (labs : spt (spt α)) (code : List sec) :
    EVERY (sec_labs_exist labs) code = SUBSET (get_labels code) (labs_domain labs) := by
  exact Aux.M17PartK.every_subset (sec_labs_exist_get_labels labs) code

/- HOL4: ∀l1 l2. line_similar l1 l2 ⇒ line_get_labels l1 = line_get_labels l2 -/
theorem line_similar_line_get_labels (l1 : line) (l2 : line) :
    line_similar l1 l2 → line_get_labels l1 = line_get_labels l2 := by
  cases l1 <;> cases l2 <;> simp [line_similar, line_get_labels] <;> grind

/- HOL4: ∀c1 c2. code_similar c1 c2 ⇒ get_labels c1 = get_labels c2 -/
theorem code_similar_get_labels (c1 : List sec) (c2 : List sec) :
    code_similar c1 c2 → get_labels c1 = get_labels c2 := by
  induction c1 generalizing c2 with
  | nil => cases c2 <;> simp [code_similar]
  | cons s ss ih =>
    obtain ⟨k, ls, md⟩ := s
    cases c2 with
    | nil => simp [code_similar]
    | cons s' ss' =>
      obtain ⟨k', ls', md'⟩ := s'
      rw [code_similar]
      rintro ⟨hr, hl, rfl⟩
      have ht := ih _ hr
      unfold get_labels at ht ⊢
      rw [Aux.M17PartK.labels_cons, Aux.M17PartK.labels_cons labProps.sec_get_labels (Section k ls' md'),
        labProps.sec_get_labels, labProps.sec_get_labels, ht,
        Aux.M17PartK.labels_rel line_similar_line_get_labels hl]

/- HOL4: get_labels (upd_lab_len pos code) = get_labels code -/
theorem get_labels_upd_lab_len (pos : Nat) (code : List sec) :
    get_labels (upd_lab_len pos code) = get_labels code := by
  apply code_similar_get_labels
  rw [code_similar_upd_lab_len]
  exact code_similar_refl _

/- HOL4: ∀pos lines aux new_pos labs.
    section_labels pos lines aux = (new_pos,labs) ⇒
    0 INSERT set (MAP FST labs) = 0 INSERT set (MAP FST aux) ∪ BIGUNION (IMAGE line_get_code_labels (set lines)) -/
theorem section_labels_line_get_code_labels (pos : Nat) (lines : List line) (aux : List (Nat × Nat)) (new_pos : Nat) (labs : List (Nat × Nat)) :
    section_labels pos lines aux = (new_pos, labs) →
      INSERT 0 (LIST_TO_SET (MAP Prod.fst labs)) =
        INSERT 0 (UNION (LIST_TO_SET (MAP Prod.fst aux)) (BIGUNION (IMAGE line_get_code_labels (LIST_TO_SET lines)))) := by
  induction lines generalizing pos aux with
  | nil =>
    simp only [section_labels, Prod.mk.injEq]
    rintro ⟨_, rfl⟩
    funext x
    simp [INSERT, UNION, BIGUNION, IMAGE, LIST_TO_SET]
  | cons a xs ih =>
    intro h
    funext x
    cases a <;> simp only [section_labels] at h
    all_goals try split at h
    all_goals
      rw [ih _ _ h]
      simp only [INSERT, UNION, Aux.M17PartG.union_cons, line_get_code_labels, EMPTY,
        MAP, List.map_cons, LIST_TO_SET, List.mem_cons]
      grind

/- HOL4: ∀pos code labs.
    ALL_DISTINCT (MAP Section_num code) ∧ DISJOINT (domain labs) (set (MAP Section_num code)) ⇒
    labs_domain (compute_labels_alt pos code labs) = get_code_labels code ∪ labs_domain labs -/
theorem labs_domain_compute_labels_alt (pos : Nat) (code : List sec) (labs : spt (spt Nat)) :
    ALL_DISTINCT (MAP Section_num code) ∧ DISJOINT (domain labs) (LIST_TO_SET (MAP Section_num code)) →
      labs_domain (compute_labels_alt pos code labs) = UNION (get_code_labels code) (labs_domain labs) := by
  have dom (t : spt (spt Nat)) (i j : Nat) :
      labs_domain t (i,j) ↔ lab_lookup i j t ≠ none := by
    simp [labs_domain, GSPEC]
    grind
  induction code generalizing pos labs with
  | nil =>
    intro _
    funext p
    simp [compute_labels_alt, UNION, get_code_labels, BIGUNION, IMAGE, LIST_TO_SET]
  | cons s ss ih =>
    obtain ⟨k, ls, md⟩ := s
    simp only [MAP, List.map_cons, Section_num, ALL_DISTINCT, Aux.DISJOINT_iff, LIST_TO_SET,
      List.mem_cons]
    rintro ⟨⟨hf, hd⟩, hdis⟩
    have hn : sptree.lookup k labs = none := by
      cases e : sptree.lookup k labs with
      | none => rfl
      | some v => exact False.elim (hdis k ⟨(Aux.domain_iff _ _).2 ⟨v, e⟩, .inl rfl⟩)
    rw [compute_labels_alt]
    dsimp only
    rw [ih _ _ ⟨hd, ?_⟩]
    · funext ⟨i,j⟩
      simp only [UNION, dom, get_code_labels, Aux.M17PartG.union_cons,
        labProps.sec_get_code_labels, lab_lookup, Aux.lookup_insert]
      by_cases hi : i = k
      · subst i
        have hm := congrFun (section_labels_line_get_code_labels pos ls []
          (section_labels pos ls []).1 (section_labels pos ls []).2 rfl) j
        simp only [INSERT, UNION, LIST_TO_SET, MAP, List.map_nil, List.not_mem_nil,
          false_or, eq_iff_iff] at hm
        simp only [if_true, Aux.lookup_fromAList, Aux.ALOOKUP_none_iff, List.map_cons,
          List.mem_cons, not_not, hn, ne_eq, INSERT, Prod.mk.injEq, true_and, hm]
        simp [IMAGE, or_comm, or_assoc]
      · simp [hi, INSERT, IMAGE]
    · rw [Aux.DISJOINT_iff]
      rintro i ⟨hi, ht⟩
      have hik : i ≠ k := by rintro rfl; exact hf ht
      rw [Aux.domain_iff] at hi
      simp only [Aux.lookup_insert, if_neg hik] at hi
      exact hdis i ⟨(Aux.domain_iff _ _).2 hi, .inr ht⟩

/- HOL4: (even_labels pos [] ⇔ T) ∧
  (even_labels pos (Section _0 ls md::ss) ⇔ lines_even_labels pos ls ∧ even_labels (pos + SUM (MAP line_len ls)) ss) -/
theorem even_labels_alt (pos : Nat) (_0 : Nat) (ls : List line) (md : metadata) (ss : List sec) :
    even_labels pos [] = True ∧
      even_labels pos (Section _0 ls md :: ss) = (lines_even_labels pos ls ∧ even_labels (pos + SUM (MAP line_len ls)) ss) := by
  constructor
  · simp [even_labels]
  induction ls generalizing pos <;>
    simp [even_labels, lines_even_labels, MAP, SUM, *, Nat.add_assoc, and_assoc]

/- HOL4: ∀pos code.
    even_labels pos code ∧ EVERY sec_ends_with_label code ∧ EVERY sec_label_zero code ⇒ even_labels_strong pos code -/
theorem even_labels_ends_imp_strong (pos : Nat) (code : List sec) :
    even_labels pos code ∧ EVERY sec_ends_with_label code ∧ EVERY sec_label_zero code → even_labels_strong pos code := by
  induction code generalizing pos with
  | nil => simp [even_labels_strong]
  | cons s ss ih =>
    obtain ⟨k, ls, md⟩ := s
    simp only [EVERY, sec_ends_with_label, sec_label_zero]
    rintro ⟨he, ⟨⟨hn, hl⟩, ht⟩, hz, hs⟩
    induction ls generalizing pos with
    | nil => exact False.elim (hn (by simp [NULL]))
    | cons a xs step =>
      rw [even_labels] at he
      rw [even_labels_strong]
      refine ⟨he.1, ?_⟩
      rw [EVERY] at hz
      cases xs with
      | cons b ys => exact step _ he.2 (by simp [NULL]) hl hz.2
      | nil =>
        rw [LAST] at hl
        have h := he.1 hl
        have ha := hz.1
        cases a <;> simp [is_Label, label_zero] at hl ha
        simp only [line_len, ha, Nat.add_zero, even_labels] at he ⊢
        rw [even_labels_strong]
        exact ⟨h, ih _ ⟨he.2, ht, hs⟩⟩

/- HOL4: ∀pos lines acc.
    ¬MEM n2 (MAP SND (extract_labels lines)) ⇒ ALOOKUP (SND (section_labels pos lines acc)) n2 = ALOOKUP acc n2 -/
theorem ALOOKUP_section_labels_ignore (n2 : Nat) (pos : Nat) (lines : List line) (acc : List (Nat × Nat)) :
    ¬MEM n2 (MAP Prod.snd (extract_labels lines)) →
      ALOOKUP (Prod.snd (section_labels pos lines acc)) n2 = ALOOKUP acc n2 := by
  induction lines generalizing pos acc with
  | nil => simp [section_labels]
  | cons a xs ih =>
    cases a with
    | Label k j n =>
      simp only [extract_labels, MAP, List.map_cons, MEM, List.mem_cons, not_or, section_labels]
      rintro ⟨hn, ht⟩
      split <;> rw [ih _ _ ht]
      simp [ALOOKUP, Ne.symm hn]
    | _ => simp only [section_labels, extract_labels]; exact ih _ _

/- HOL4: ∀pos lines acc.
    lines_ok c labs ffis pos lines ∧ (∀l2 x. ALOOKUP acc l2 = SOME x ⇒ EVEN x) ∧
    ALOOKUP (SND (section_labels pos lines acc)) l2 = SOME x ⇒
    EVEN x -/
theorem lines_ok_section_lab_lookup_even (c : asm_config) (labs : spt (spt Nat)) (ffis : List ffiname) (l2 : Nat) (x : Nat) (pos : Nat) (lines : List line) (acc : List (Nat × Nat)) :
    lines_ok c labs ffis pos lines ∧
        (∀ (l2 x : Nat), ALOOKUP acc l2 = some x → EVEN x) ∧
          ALOOKUP (Prod.snd (section_labels pos lines acc)) l2 = some x →
      EVEN x := by
  induction lines generalizing pos acc with
  | nil => simp only [section_labels]; exact fun h => h.2.1 _ _ h.2.2
  | cons a xs ih =>
    rw [lines_ok]
    rintro ⟨⟨h, ht⟩, ha, he⟩
    have hl := line_enc_with_nop_length_ok _ _ _ _ _ (line_ok_line_enc_with_nop _ _ _ _ _ h)
    cases a with
    | Label k j n =>
      simp only [line_ok] at h
      simp only [line_length, h.2, if_true, Nat.add_zero] at ht
      simp only [section_labels, h.2, Nat.add_zero] at he
      split at he
      · exact ih _ _ ⟨ht, ha, he⟩
      refine ih _ _ ⟨ht, ?_, he⟩
      intro l y hy
      rw [ALOOKUP] at hy
      split at hy
      · exact Option.some.inj hy ▸ h.1
      exact ha _ _ hy
    | _ =>
      simp only [line_length_ok, line_bytes, line_len] at hl
      simp only [section_labels] at he
      simp only [line_length, hl] at ht
      exact ih _ _ ⟨ht, ha, he⟩

/- HOL4: ∀c labs ffis pos k lines md xs.
    all_enc_ok c labs ffis pos (Section k lines md::xs) ⇒ all_enc_ok c labs ffis pos [Section k lines md] ∧ all_enc_ok c labs ffis (pos + sec_length lines 0) xs -/
theorem all_enc_ok_split (c : asm_config) (labs : spt (spt Nat)) (ffis : List ffiname) (pos : Nat) (k : Nat) (lines : List line) (md : metadata) (xs : List sec) :
    all_enc_ok c labs ffis pos (Section k lines md :: xs) →
      all_enc_ok c labs ffis pos [Section k lines md] ∧ all_enc_ok c labs ffis (pos + sec_length lines 0) xs := by
  rw [all_enc_ok_cons, all_enc_ok_cons]
  rintro ⟨ht, he, hl⟩
  have h := lines_enc_with_nop_length_ok _ _ _ _ _ (lines_ok_lines_enc_with_nop _ _ _ _ _ hl)
  rw [sec_length_sum_line_length _ _ h, Nat.add_zero]
  exact ⟨⟨by simp [all_enc_ok], he, hl⟩, ht⟩

/- HOL4: ∀lines pos. all_enc_ok c labs ffis pos [Section k lines md] ⇒ EVEN (sec_length lines pos) -/
theorem all_enc_ok_even (c : asm_config) (labs : spt (spt Nat)) (ffis : List ffiname) (k : Nat) (md : metadata) (lines : List line) (pos : Nat) :
    all_enc_ok c labs ffis pos [Section k lines md] → EVEN (sec_length lines pos) := by
  rw [all_enc_ok_cons]
  rintro ⟨_, he, hl⟩
  have h := lines_enc_with_nop_length_ok _ _ _ _ _ (lines_ok_lines_enc_with_nop _ _ _ _ _ hl)
  rw [sec_length_sum_line_length _ _ h, Nat.add_comm]
  exact he

/- HOL4: ∀c labs ffis pos sec_list l1 l2 acc x.
    all_enc_ok c labs ffis pos sec_list ∧ lab_lookup l1 l2 (compute_labels_alt pos sec_list acc) = SOME x ∧ (∀x. lab_lookup l1 l2 acc = SOME x ⇒ EVEN x) ∧
    EVEN pos ⇒
    EVEN x -/
theorem all_enc_ok_lab_lookup_even (c : asm_config) (labs : spt (spt Nat)) (ffis : List ffiname) (pos : Nat) (sec_list : List sec) (l1 : Nat) (l2 : Nat) (acc : spt (spt Nat)) (x : Nat) :
    all_enc_ok c labs ffis pos sec_list ∧
        lab_lookup l1 l2 (compute_labels_alt pos sec_list acc) = some x ∧
          (∀ (x : Nat), lab_lookup l1 l2 acc = some x → EVEN x) ∧ EVEN pos →
      EVEN x := by
  induction sec_list generalizing pos acc with
  | nil =>
    simp only [compute_labels_alt]
    exact fun h => h.2.2.1 _ h.2.1
  | cons s ss ih =>
    obtain ⟨k, ls, md⟩ := s
    rintro ⟨ho, he, ha, hp⟩
    have ⟨h1, h2⟩ := all_enc_ok_split _ _ _ _ _ _ _ _ ho
    have hend := all_enc_ok_even _ _ _ _ _ _ _ h1
    rw [sec_length_sum_line_len, Nat.add_comm] at hend
    rw [all_enc_ok_cons] at h1
    simp only [compute_labels_alt, section_labels_sec_length, sec_length_sum_line_len] at he
    rw [Nat.add_comm _ pos] at he
    rw [sec_length_sum_line_len, Nat.add_zero] at h2
    refine ih _ _ ⟨h2, he, ?_, hend⟩
    intro y hy
    by_cases hl : l1 = k
    · simp only [lab_lookup, Aux.lookup_insert, hl, if_true, Aux.lookup_fromAList, ALOOKUP] at hy
      split at hy
      · exact Option.some.inj hy ▸ hp
      exact lines_ok_section_lab_lookup_even _ _ _ _ _ _ _ [] ⟨h1.2.2, by simp [ALOOKUP], hy⟩
    apply ha
    simpa only [lab_lookup, Aux.lookup_insert, if_neg hl] using hy

/- HOL4: ∀c labs ffis pos line.
    line_ok_pre c line ∧ line_enc_with_nop c.encode labs ffis pos line ∧ line_offset_ok labs ffis pos line ∧
    line_labs_exist labs line ∧ line_ok_light c line ∧ (is_Label line ⇒ EVEN pos) ⇒
    line_ok c labs ffis pos line -/
theorem line_ok_pre_light_imp_line_ok (c : asm_config) (labs : spt (spt Nat)) (ffis : List ffiname) (pos : Nat) (line : labLang.line) :
    line_ok_pre c line ∧
        line_enc_with_nop (asm_config.encode c) labs ffis pos line ∧
          line_offset_ok labs ffis pos line ∧
            line_labs_exist labs line ∧ line_ok_light c line ∧ (is_Label line → EVEN pos) →
      line_ok c labs ffis pos line := by
  rintro ⟨hp, he, ho, hx, hl, hv⟩
  cases line with
  | Label k j n => exact ⟨hv (by simp [is_Label]), he⟩
  | Asm b bs n => exact ⟨he.1, he.2, hp⟩
  | LabAsm a w bs n =>
    rw [line_offset_ok] at ho
    subst w
    have hf : ∀ i j, lab_lookup i j labs ≠ none →
        lab_lookup i j labs = some (find_pos (.Lab i j) labs) := by
      intro i j
      unfold lab_lookup
      cases hi : sptree.lookup i labs with
      | none => simp
      | some t =>
        cases hj : sptree.lookup j t <;> simp [find_pos, misc.lookup_any, hi, hj]
    cases a with
    | Call l => exact False.elim hl
    | Halt | Install => exact ⟨he.1, he.2, hl⟩
    | CallFFI s =>
      rw [line_enc_with_nop, Nat.add_comm (get_ffi_index ffis (ExtCall s)) 3] at he
      exact ⟨he.1, he.2, hl⟩
    | Jump l | JumpCmp _ _ _ l | LocValue _ l =>
      obtain ⟨i, j⟩ := l
      rw [line_labs_exist] at hx
      have ht := hf i j (hx i j (by simp [IN, labs_of, INSERT]))
      simp only [line_ok, lab_to_target.get_label, ht]
      exact ⟨he.1, he.2, hl⟩

/- HOL4: ∀c labs ffis pos code.
    all_enc_with_nop c.encode labs ffis pos code ∧ all_enc_ok_pre c code ∧ all_enc_ok_light c code ∧
    even_labels_strong pos code ∧ all_labs_exist labs code ∧ offset_ok labs ffis pos code ⇒
    all_enc_ok c labs ffis pos code -/
theorem all_enc_ok_pre_light_imp_all_enc_ok (c : asm_config) (labs : spt (spt Nat)) (ffis : List ffiname) (pos : Nat) (code : List sec) :
    all_enc_with_nop (asm_config.encode c) labs ffis pos code ∧
        EVERY (sec_ok_pre c) code ∧
          EVERY (sec_ok_light c) code ∧
            even_labels_strong pos code ∧ EVERY (sec_labs_exist labs) code ∧ offset_ok labs ffis pos code →
      all_enc_ok c labs ffis pos code := by
  induction code generalizing pos with
  | nil => simp [all_enc_ok]
  | cons s ss ih =>
    obtain ⟨k, ls, md⟩ := s
    induction ls generalizing pos with
    | nil =>
      simp only [all_enc_with_nop, EVERY, sec_ok_pre, sec_ok_light, even_labels_strong,
        sec_labs_exist, offset_ok, lines_offset_ok, MAP, List.map_nil, SUM, Nat.add_zero, all_enc_ok]
      rintro ⟨he, ⟨_, hp⟩, ⟨_, hl⟩, ⟨hv, ht⟩, ⟨_, hx⟩, _, ho⟩
      exact ⟨hv, ih _ ⟨he, hp, hl, ht, hx, ho⟩⟩
    | cons a xs step =>
      simp only [all_enc_with_nop, EVERY, sec_ok_pre, sec_ok_light, even_labels_strong,
        sec_labs_exist, offset_ok, lines_offset_ok, MAP, List.map_cons, SUM, all_enc_ok]
      rintro ⟨⟨he, et⟩, ⟨⟨hp, pt⟩, ps⟩, ⟨⟨hl, lt⟩, ls⟩, ⟨hv, vt⟩,
        ⟨⟨hx, xt⟩, xss⟩, ⟨ho, ot⟩, os⟩
      have hn : line_length a = line_len a := by
        have hh := line_enc_with_nop_length_ok _ _ _ _ _ he
        cases a <;> simp [line_length_ok, line_bytes, line_len, line_length] at hh ⊢ <;> simp [hh]
      refine ⟨line_ok_pre_light_imp_line_ok _ _ _ _ _ ⟨hp, he, ho, hx, hl, hv⟩, step _ ?_⟩
      simp only [EVERY, sec_ok_pre, sec_ok_light, sec_labs_exist, offset_ok, hn, Nat.add_assoc] at et ⊢
      exact ⟨et, ⟨pt, ps⟩, ⟨lt, ls⟩, vt, ⟨xt, xss⟩, ot, os⟩

/- HOL4: ∀pos ss. EVERY sec_ends_with_label ss ⇒ EVERY sec_ends_with_label (upd_lab_len pos ss) -/
theorem upd_lab_len_ends_with_label (pos : Nat) (ss : List sec) :
    EVERY sec_ends_with_label ss → EVERY sec_ends_with_label (upd_lab_len pos ss) := by
  intro he
  have hs : code_similar ss (upd_lab_len pos ss) := by
    rw [← code_similar_upd_lab_len ss pos]
    exact code_similar_refl _
  refine Aux.M17PartG.ends_code line_similar code_similar ?_ ?_ ?_ _ _ hs he
  · intro a b
    cases a <;> cases b <;> simp [line_similar, is_Label]
  · intro xs
    cases xs <;> simp [code_similar]
  · intro k ls md ss ys h
    rcases ys with _ | ⟨⟨l, ts, m⟩, us⟩
    · simp [code_similar] at h
    rw [code_similar] at h
    exact ⟨_, _, _, _, rfl, h.1, h.2.1⟩

/- HOL4: ∀pos secs acc.
    ¬MEM n1 (MAP Section_num secs) ⇒ lab_lookup n1 n2 (compute_labels_alt pos secs acc) = lab_lookup n1 n2 acc -/
theorem lab_lookup_compute_labels_alt_ignore (n1 : Nat) (n2 : Nat) (pos : Nat) (secs : List sec) (acc : spt (spt Nat)) :
    ¬MEM n1 (MAP Section_num secs) →
      lab_lookup n1 n2 (compute_labels_alt pos secs acc) = lab_lookup n1 n2 acc := by
  induction secs generalizing pos acc with
  | nil => simp [compute_labels_alt]
  | cons s ss ih =>
    obtain ⟨k, ls, md⟩ := s
    simp only [MAP, List.map_cons, Section_num, MEM, List.mem_cons, not_or]
    rintro ⟨hn, ht⟩
    rw [compute_labels_alt]
    rw [ih _ _ ht]
    simp only [lab_lookup, Aux.lookup_insert, if_neg hn]

/- HOL4: ∀pos lines acc pc.
    EVERY (sec_label_ok n1) lines ∧ EVERY line_length_ok lines ∧ EVERY label_zero lines ∧
    ALL_DISTINCT (extract_labels lines) ∧ sec_loc_to_pc n2 lines = SOME pc ∧ n2 ≠ 0 ⇒
    ∃i. ALOOKUP (SND (section_labels pos lines acc)) n2 = SOME i ∧
        (sec_pos_val pc pos lines = NONE ∧ i = pos + SUM (MAP line_length lines) ∧
         pc = LENGTH (FILTER ($¬ ∘ is_Label) lines) ∨ sec_pos_val pc pos lines = SOME i) -/
theorem ALOOKUP_section_labels (n1 : Nat) (n2 : Nat) (pos : Nat) (lines : List line) (acc : List (Nat × Nat)) (pc : Nat) :
    EVERY (sec_label_ok n1) lines ∧
        EVERY line_length_ok lines ∧
          EVERY label_zero lines ∧ ALL_DISTINCT (extract_labels lines) ∧ sec_loc_to_pc n2 lines = some pc ∧ ¬n2 = 0 →
      ∃ i,
        ALOOKUP (Prod.snd (section_labels pos lines acc)) n2 = some i ∧
          (sec_pos_val pc pos lines = none ∧
              i = pos + SUM (MAP line_length lines) ∧ pc = LENGTH (FILTER ((fun x => ¬x) ∘ is_Label) lines) ∨
            sec_pos_val pc pos lines = some i) := by
  have start (xs : List line) (p : Nat) (hz : EVERY label_zero xs) :
      (sec_pos_val 0 p xs = none ∧ p = p + SUM (MAP line_length xs) ∧
        0 = LENGTH (FILTER ((fun x => ¬x) ∘ is_Label) xs)) ∨ sec_pos_val 0 p xs = some p := by
    induction xs with
    | nil => simp [sec_pos_val, MAP, SUM, LENGTH, FILTER]
    | cons a xs ih =>
      cases a <;> simp [EVERY, label_zero] at hz <;>
        simp [sec_pos_val, is_Label, MAP, SUM, FILTER, line_length, hz]
      simpa [MAP] using ih hz.2
  induction lines generalizing pos acc pc with
  | nil =>
    rintro ⟨_, _, _, _, h, hn⟩
    simp [sec_loc_to_pc, hn] at h
  | cons a xs ih =>
    simp only [EVERY]
    rintro ⟨⟨ha, ht⟩, ⟨hl, hs⟩, ⟨hz, hu⟩, hd, he, hn⟩
    rw [sec_loc_to_pc] at he
    cases a with
    | Label k j n =>
      simp only [sec_label_ok] at ha
      simp only [label_zero] at hz
      subst n
      obtain ⟨rfl, hj⟩ := ha
      simp only [extract_labels, ALL_DISTINCT] at hd
      simp [hn, is_Label] at he
      simp only [section_labels, if_neg hj, Nat.add_zero, sec_pos_val, is_Label, if_true,
        MAP, List.map_cons, SUM, line_length, Nat.zero_add, FILTER, Function.comp_apply,
        not_true_eq_false, if_false]
      by_cases h : j = n2
      · subst j
        simp at he
        subst pc
        refine ⟨pos, ?_, start xs pos hu⟩
        rw [ALOOKUP_section_labels_ignore _ _ _ _ (Aux.M17PartG.fresh_extract _ _ _ ht hd.1)]
        simp [ALOOKUP]
      · simp [h] at he
        exact ih _ _ _ ⟨ht, hs, hu, hd.2, he, hn⟩
    | Asm _ bs n | LabAsm _ _ bs n =>
      simp only [line_length_ok, line_bytes, line_len] at hl
      subst n
      cases hp : sec_loc_to_pc n2 xs with
      | none => simp [hn, is_Label, hp, OPTION_MAP] at he
      | some i =>
        simp [hn, is_Label, hp, OPTION_MAP] at he
        subst pc
        obtain ⟨v, hv, hvp⟩ := ih (pos + LENGTH bs) acc i ⟨ht, hs, hu, hd, hp, hn⟩
        refine ⟨v, hv, ?_⟩
        simpa [sec_pos_val, is_Label, MAP, SUM, line_length, FILTER, LENGTH,
          Nat.add_assoc] using hvp

/- HOL4: ∀pos sec_list acc l1 l2 x2 c labs ffis nop.
    EVERY sec_labels_ok sec_list ∧ ALL_DISTINCT (MAP Section_num sec_list) ∧ EVERY (ALL_DISTINCT ∘ extract_labels ∘ Section_lines) sec_list ∧
    EVERY sec_label_zero sec_list ∧ all_enc_ok c labs ffis pos sec_list ∧ loc_to_pc l1 l2 sec_list = SOME x2 ⇒
    lab_lookup l1 l2 (compute_labels_alt pos sec_list acc) = SOME (pos_val x2 pos sec_list) -/
theorem lab_lookup_compute_labels_test {α : Type} (pos : Nat) (sec_list : List sec) (acc : spt (spt Nat)) (l1 : Nat) (l2 : Nat) (x2 : Nat) (c : asm_config) (labs : spt (spt Nat)) (ffis : List ffiname) (nop : α) :
    EVERY sec_labels_ok sec_list ∧
        ALL_DISTINCT (MAP Section_num sec_list) ∧
          EVERY (ALL_DISTINCT ∘ extract_labels ∘ Section_lines) sec_list ∧
            EVERY sec_label_zero sec_list ∧ all_enc_ok c labs ffis pos sec_list ∧ loc_to_pc l1 l2 sec_list = some x2 →
      lab_lookup l1 l2 (compute_labels_alt pos sec_list acc) = some (pos_val x2 pos sec_list) := by
  have absent (ss : List sec) (hl : EVERY sec_labels_ok ss) (hn : ¬MEM l1 (MAP Section_num ss)) :
      loc_to_pc l1 l2 ss = none := by
    induction ss with
    | nil => rw [loc_to_pc_thm _ _ _ hl]
    | cons s ss ih =>
      obtain ⟨k, ls, md⟩ := s
      simp only [MEM, MAP, List.map_cons, Section_num, List.mem_cons, not_or] at hn
      rw [loc_to_pc_thm _ _ _ hl]
      rw [EVERY] at hl
      simp [hn.1, ih hl.2 hn.2, OPTION_MAP]
  induction sec_list generalizing pos acc x2 with
  | nil =>
    rintro ⟨hl, _, _, _, _, h⟩
    rw [loc_to_pc_thm _ _ _ hl] at h
    contradiction
  | cons s ss ih =>
    obtain ⟨k, ls, md⟩ := s
    rintro ⟨hl, hd, he, hz, ho, hp⟩
    rw [loc_to_pc_thm _ _ _ hl] at hp
    simp only [EVERY, sec_labels_ok, sec_label_zero, Function.comp_apply, Section_lines,
      ALL_DISTINCT, MAP, List.map_cons, Section_num] at hl hd he hz
    rw [all_enc_ok_cons] at ho
    have hlen := lines_enc_with_nop_length_ok _ _ _ _ _ (lines_ok_lines_enc_with_nop _ _ _ _ _ ho.2.2)
    simp only [compute_labels_alt, section_labels_sec_length, sec_length_sum_line_length _ _ hlen]
    rw [Nat.add_comm _ pos]
    by_cases h : l1 = k
    · subst k
      simp only [if_true, absent ss hl.2 hd.1, OPTION_MAP] at hp
      rw [lab_lookup_compute_labels_alt_ignore _ _ _ _ _ hd.1]
      simp only [lab_lookup, Aux.lookup_insert, if_true, Aux.lookup_fromAList, ALOOKUP]
      by_cases hn : l2 = 0
      · subst l2
        have heq : sec_loc_to_pc 0 ls = some 0 := by unfold sec_loc_to_pc; simp
        simp [heq] at hp
        subst x2
        have hz' : EVERY sec_label_zero (Section l1 ls md :: ss) := by
          simp only [EVERY, sec_label_zero]; exact hz
        simp [sec_label_zero_pos_val_0 _ pos hz']
      rw [if_neg (Ne.symm hn)]
      cases hh : sec_loc_to_pc l2 ls with
      | none => simp [hh] at hp
      | some i =>
        simp [hh] at hp
        subst x2
        obtain ⟨v, hv, hs⟩ := ALOOKUP_section_labels _ _ pos _ [] _ ⟨hl.1, hlen, hz.1, he.1, hh, hn⟩
        rw [hv, (pos_val_thm _ _ _ _ _ _).2]
        rcases hs with ⟨hs, rfl, hi⟩ | hs
        · rw [hs]
          simp only [hi, Nat.sub_self, sec_label_zero_pos_val_0 ss _ hz.2]
        simp [hs]
    · cases hh : loc_to_pc l1 l2 ss with
      | none => simp [h, hh, OPTION_MAP] at hp
      | some i =>
        simp [h, hh, OPTION_MAP] at hp
        subst x2
        rw [(pos_val_thm _ _ _ _ _ _).2, sec_pos_val_too_big _ _ _ (by omega)]
        simp only [Nat.add_sub_cancel_left]
        exact ih _ _ _ ⟨hl.2, hd.2, he.2, hz.2, ho.1, hh⟩

/- HOL4: ∀labs ffis pos enc ls res ok.
    enc_lines_again_simp labs ffis pos enc ls = (res,ok) ∧ ¬NULL ls ∧ is_Label (LAST ls) ⇒
    ¬NULL res ∧ is_Label (LAST res) -/
theorem enc_lines_again_simp_ends_with_label (labs : spt (spt Nat)) (ffis : List ffiname) (pos : Nat) (enc : asm.asm → List (word (Fin 8))) (ls : List line) (res : List line) (ok : Prop) :
    enc_lines_again_simp labs ffis pos enc ls = (res, ok) ∧ ¬NULL ls ∧ is_Label (LAST ls) →
      ¬NULL res ∧ is_Label (LAST res) := by
  rintro ⟨he, hend⟩
  have h := enc_lines_again_simp_EQ labs ffis pos enc ls [] True
  rw [he] at h
  simp only [REVERSE, List.reverse_nil, APPEND, List.nil_append] at h
  have hr := enc_lines_again_IMP_similar _ _ _ _ _ _ _ _ _ [] h (by simp [LIST_REL, REVERSE])
  simp only [APPEND, List.nil_append] at hr
  refine Aux.M17PartG.ends_lines _ ?_ _ _ hr hend
  intro a b
  cases a <;> cases b <;> simp [line_similar, is_Label]

/- HOL4: ∀pos labs ffis enc lines res ok.
    enc_secs_again pos labs ffis enc lines = (res,ok) ∧ EVERY sec_ends_with_label lines ⇒ EVERY sec_ends_with_label res -/
theorem enc_secs_again_ends_with_label (pos : Nat) (labs : spt (spt Nat)) (ffis : List ffiname) (enc : asm.asm → List (word (Fin 8))) (lines : List sec) (res : List sec) (ok : Prop) :
    enc_secs_again pos labs ffis enc lines = (res, ok) ∧ EVERY sec_ends_with_label lines → EVERY sec_ends_with_label res := by
  rintro ⟨h, he⟩
  have hs := enc_secs_again_IMP_similar _ _ _ _ _ _ _ h
  refine Aux.M17PartG.ends_code line_similar code_similar ?_ ?_ ?_ _ _ hs he
  · intro a b
    cases a <;> cases b <;> simp [line_similar, is_Label]
  · intro xs
    cases xs <;> simp [code_similar]
  · intro k ls md ss ys h
    rcases ys with _ | ⟨⟨l, ts, m⟩, us⟩
    · simp [code_similar] at h
    rw [code_similar] at h
    exact ⟨_, _, _, _, rfl, h.1, h.2.1⟩

/- HOL4: ∀enc code. EVERY sec_ends_with_label code ⇒ EVERY sec_ends_with_label (enc_sec_list enc code) -/
theorem enc_sec_list_ends_with_label (enc : asm.asm → List (word (Fin 8))) (code : List sec) :
    EVERY sec_ends_with_label code → EVERY sec_ends_with_label (enc_sec_list enc code) := by
  intro he
  have hs : code_similar code (enc_sec_list enc code) := by
    rw [← code_similar_enc_sec_list code _ enc]
    exact code_similar_refl _
  refine Aux.M17PartG.ends_code line_similar code_similar ?_ ?_ ?_ _ _ hs he
  · intro a b
    cases a <;> cases b <;> simp [line_similar, is_Label]
  · intro xs
    cases xs <;> simp [code_similar]
  · intro k ls md ss ys h
    rcases ys with _ | ⟨⟨l, ts, m⟩, us⟩
    · simp [code_similar] at h
    rw [code_similar] at h
    exact ⟨_, _, _, _, rfl, h.1, h.2.1⟩

/- HOL4: ∀l1 l2 pos.
    lines_even_labels pos (l1 ++ l2) ⇔ lines_even_labels pos l1 ∧ lines_even_labels (pos + SUM (MAP line_len l1)) l2 -/
theorem lines_even_labels_append (l1 : List line) (l2 : List line) (pos : Nat) :
    lines_even_labels pos (APPEND l1 l2) = (lines_even_labels pos l1 ∧ lines_even_labels (pos + SUM (MAP line_len l1)) l2) := by
  induction l1 generalizing pos <;>
    simp [APPEND, lines_even_labels, MAP, SUM, *, Nat.add_assoc, and_assoc]

/- HOL4: ∀pos ls. EVERY label_zero ls ∧ lab_len_pos_ok pos ls ⇒ lines_even_labels pos ls -/
theorem label_zero_pos_ok_lines_even_labels (pos : Nat) (ls : List line) :
    EVERY label_zero ls ∧ lab_len_pos_ok pos ls → lines_even_labels pos ls := by
  induction ls generalizing pos with
  | nil => simp [lines_even_labels]
  | cons a xs ih =>
    simp only [EVERY, lab_len_pos_ok, lines_even_labels]
    rintro ⟨⟨ha, ht⟩, hp, hs⟩
    refine ⟨?_, ih _ ⟨ht, hs⟩⟩
    cases a <;> simp [is_Label, line_lab_len_pos_ok, label_zero] at ha hp ⊢
    apply Classical.byContradiction
    intro hn
    simp [hn, ha] at hp

/- HOL4: ∀pos code. EVERY sec_label_zero code ∧ all_lab_len_pos_ok pos code ⇒ even_labels pos code -/
theorem label_zero_pos_ok_even_labels (pos : Nat) (code : List sec) :
    EVERY sec_label_zero code ∧ all_lab_len_pos_ok pos code → even_labels pos code := by
  induction code generalizing pos with
  | nil => simp [even_labels]
  | cons s ss ih =>
    obtain ⟨k, ls, md⟩ := s
    rw [(even_labels_alt pos k ls md ss).2]
    simp only [EVERY, sec_label_zero, all_lab_len_pos_ok, sec_length_sum_line_len, Nat.add_zero]
    rintro ⟨⟨h, hs⟩, hl, ht⟩
    exact ⟨label_zero_pos_ok_lines_even_labels _ _ ⟨h, hl⟩, ih _ ⟨hs, ht⟩⟩

/- HOL4: ∀nop ls. EVERY sec_ends_with_label ls ⇒ EVERY sec_ends_with_label (pad_code nop ls) -/
theorem pad_code_ends_with_label (nop : List (word (Fin 8))) (ls : List sec) :
    EVERY sec_ends_with_label ls → EVERY sec_ends_with_label (pad_code nop ls) := by
  intro he
  have hs := code_similar_pad_code nop ls ls (code_similar_refl _)
  refine Aux.M17PartG.ends_code line_similar code_similar ?_ ?_ ?_ _ _ hs he
  · intro a b
    cases a <;> cases b <;> simp [line_similar, is_Label]
  · intro xs
    cases xs <;> simp [code_similar]
  · intro k ls md ss ys h
    rcases ys with _ | ⟨⟨l, ts, m⟩, us⟩
    · simp [code_similar] at h
    rw [code_similar] at h
    exact ⟨_, _, _, _, rfl, h.1, h.2.1⟩

/- HOL4: ∀labs ffis pos enc lines res acc.
    enc_lines_again_simp labs ffis pos enc lines = (res,T) ⇒ section_labels pos lines acc = section_labels pos res acc -/
theorem enc_lines_again_section_labels (labs : spt (spt Nat)) (ffis : List ffiname) (pos : Nat) (enc : asm.asm → List (word (Fin 8))) (lines : List line) (res : List line) (acc : List (Nat × Nat)) :
    enc_lines_again_simp labs ffis pos enc lines = (res, True) → section_labels pos lines acc = section_labels pos res acc := by
  induction lines generalizing pos res acc with
  | nil =>
    simp only [enc_lines_again_simp, Prod.mk.injEq]
    rintro ⟨rfl, _⟩
    rfl
  | cons a xs ih =>
    cases a <;> simp only [enc_lines_again_simp]
    all_goals try split
    all_goals
      simp only [Prod.mk.injEq, eq_iff_iff, iff_true]
      rintro ⟨rfl, ht⟩
      simp only [section_labels]
    all_goals try split
    all_goals
      first
      | apply ih; exact Prod.ext rfl (propext (iff_true_intro ht))
      | rw [ht.1]; apply ih; rw [← ht.1]; exact Prod.ext rfl (propext (iff_true_intro ht.2))

/- HOL4: ∀pos labs ffis enc secs res acc.
    enc_secs_again pos labs ffis enc secs = (res,T) ⇒ compute_labels_alt pos res acc = compute_labels_alt pos secs acc -/
theorem enc_secs_again_compute_labels (pos : Nat) (labs : spt (spt Nat)) (ffis : List ffiname) (enc : asm.asm → List (word (Fin 8))) (secs : List sec) (res : List sec) (acc : spt (spt Nat)) :
    enc_secs_again pos labs ffis enc secs = (res, True) → compute_labels_alt pos res acc = compute_labels_alt pos secs acc := by
  induction secs generalizing pos acc res with
  | nil =>
    simp only [enc_secs_again, Prod.mk.injEq]
    rintro ⟨rfl, _⟩
    rfl
  | cons s ss ih =>
    obtain ⟨k, ls, md⟩ := s
    have he := enc_lines_again_simp_EQ labs ffis pos enc ls [] True
    generalize hb : enc_lines_again_simp labs ffis pos enc ls = pair
    obtain ⟨ys, b⟩ := pair
    rw [hb] at he
    simp only [APPEND, REVERSE, List.reverse_nil, List.nil_append, true_and] at he
    simp only [enc_secs_again, he, Prod.mk.injEq, eq_iff_iff, iff_true]
    rintro ⟨rfl, h, ht⟩
    have heq := propext (iff_true_intro h)
    rw [heq] at hb
    have hs := enc_lines_again_section_labels _ _ _ _ _ _ [] hb
    simp only [compute_labels_alt, hs, section_labels_sec_length]
    apply ih
    exact Prod.ext rfl (propext (iff_true_intro ht))

/- HOL4: ∀nop lines aux pos labs.
    lab_len_pos_ok (pos + SUM (MAP line_len aux)) lines ∧ lab_len_pos_ok pos (REVERSE aux) ∧ EVERY label_zero aux ∧
    (¬NULL lines ∧ is_Label (HD lines) ∧ line_len (HD lines) = 1 ⇒ ¬NULL aux ∧ ¬is_Label (HD aux)) ⇒
    section_labels pos (pad_section nop lines aux) labs = section_labels pos (REVERSE aux ++ lines) labs -/
theorem pad_section_labels (nop : List (word (Fin 8))) (lines : List line) (aux : List line) (pos : Nat) (labs : List (Nat × Nat)) :
    lab_len_pos_ok (pos + SUM (MAP line_len aux)) lines ∧
        lab_len_pos_ok pos (REVERSE aux) ∧
          EVERY label_zero aux ∧
            (¬NULL lines ∧ is_Label (HD lines) ∧ line_len (HD lines) = 1 → ¬NULL aux ∧ ¬is_Label (HD aux)) →
      section_labels pos (pad_section nop lines aux) labs = section_labels pos (APPEND (REVERSE aux) lines) labs := by
  induction lines generalizing aux with
  | nil => simp [pad_section, REVERSE, APPEND]
  | cons a xs ih =>
    rw [lab_len_pos_ok]
    rintro ⟨⟨hl, ht⟩, ha, hz, hg⟩
    have next (p : Nat) (hp : EVEN p) (hx : lab_len_pos_ok p xs) :
        ¬ (¬NULL xs ∧ is_Label (HD xs) ∧ line_len (HD xs) = 1) := by
      cases xs with
      | nil => simp [NULL]
      | cons y ys =>
        rw [lab_len_pos_ok] at hx
        have h := hx.1
        cases y <;> simp [HD, is_Label, line_len, line_lab_len_pos_ok, hp] at h ⊢
        omega
    cases a with
    | Asm b bs n | LabAsm b _ bs n =>
      rw [pad_section, ih _ ⟨?_, ?_, ?_, ?_⟩]
      · simp only [REVERSE, List.reverse_cons, APPEND, List.append_assoc, List.cons_append, List.nil_append]
        rw [section_labels_append, section_labels_append pos (List.reverse aux) labs (_ :: xs)]
        simp only [section_labels]
      · simp only [MAP, List.map_cons, SUM, line_len] at ht ⊢
        rwa [Nat.add_comm n, ← Nat.add_assoc]
      · simp only [REVERSE, List.reverse_cons]
        rw [lab_len_pos_ok_append, Aux.M17PartG.sum_reverse]
        exact ⟨ha, by simp [lab_len_pos_ok, line_lab_len_pos_ok]⟩
      · exact ⟨by simp [label_zero], hz⟩
      · simp [NULL, HD, is_Label]
    | Label k j n =>
      simp only [line_lab_len_pos_ok] at hl
      simp only [line_len] at ht
      have he : EVEN (pos + SUM (MAP line_len aux) + n) := by
        split at hl
        · simpa [hl] using (by assumption : EVEN (pos + SUM (MAP line_len aux)))
        · simp [hl, EVEN, *]
      have hnext := next _ he ht
      split at hl
      · subst n
        simp only [pad_section, if_true]
        rw [ih _ ⟨?_, ?_, ?_, ?_⟩]
        · simp [REVERSE, APPEND]
        · simpa [MAP, SUM, line_len] using ht
        · simp only [REVERSE, List.reverse_cons]
          rw [lab_len_pos_ok_append, Aux.M17PartG.sum_reverse]
          exact ⟨ha, by simp [lab_len_pos_ok, line_lab_len_pos_ok, *]⟩
        · exact ⟨rfl, hz⟩
        · exact fun h => False.elim (hnext h)
      · subst n
        have hn := hg ⟨by simp [NULL], by simp [is_Label, HD], rfl⟩
        cases aux with
        | nil => simp [NULL] at hn
        | cons b ys =>
          rw [EVERY] at hz
          simp only [REVERSE, List.reverse_cons] at ha
          rw [lab_len_pos_ok_append] at ha
          cases b with
          | Label => simp [HD, is_Label] at hn
          | Asm _ _ m | LabAsm _ _ _ m =>
            simp only [pad_section, Nat.one_ne_zero, if_false, add_nop]
            rw [ih _ ⟨?_, ?_, ?_, ?_⟩]
            · simp only [REVERSE, List.reverse_cons, APPEND, List.append_assoc, List.cons_append, List.nil_append]
              rw [section_labels_append, section_labels_append pos (List.reverse ys) labs (_ :: _)]
              simp [section_labels, Nat.add_assoc]
            · simp only [MAP, List.map_cons, SUM, line_len] at ht ⊢
              rw [show pos + (0 + (m + 1 + SUM (List.map line_len ys))) =
                pos + (m + SUM (List.map line_len ys)) + 1 by omega]
              exact ht
            · simp only [REVERSE, List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append]
              rw [lab_len_pos_ok_append, Aux.M17PartG.sum_reverse]
              simp only [MAP, List.map_cons, SUM, line_len] at he
              refine ⟨ha.1, ?_⟩
              simp only [lab_len_pos_ok, line_lab_len_pos_ok, line_len]
              have hp : EVEN (pos + SUM (MAP line_len ys) + (m + 1)) := by
                rw [show pos + SUM (MAP line_len ys) + (m + 1) =
                  pos + (m + SUM (MAP line_len ys)) + 1 by omega]
                exact he
              simp [hp]
            · exact ⟨rfl, by simp [label_zero], hz.2⟩
            · exact fun h => False.elim (hnext h)

/- HOL4: ∀pos code acc.
    EVERY sec_label_one code ∧ (LENGTH nop ≠ 1 ⇒ EVERY sec_label_zero code) ∧ EVERY sec_label_prefix_zero code ∧
    all_lab_len_pos_ok pos code ⇒
    compute_labels_alt pos (pad_code nop code) acc = compute_labels_alt pos code acc -/
theorem pad_code_compute_labels (nop : List (word (Fin 8))) (pos : Nat) (code : List sec) (acc : spt (spt Nat)) :
    EVERY sec_label_one code ∧
        (¬LENGTH nop = 1 → EVERY sec_label_zero code) ∧ EVERY sec_label_prefix_zero code ∧ all_lab_len_pos_ok pos code →
      compute_labels_alt pos (pad_code nop code) acc = compute_labels_alt pos code acc := by
  induction code generalizing pos acc with
  | nil => simp [compute_labels_alt, pad_code]
  | cons s ss ih =>
    obtain ⟨k, ls, md⟩ := s
    simp only [EVERY, sec_label_prefix_zero, all_lab_len_pos_ok]
    rintro ⟨⟨_, ho⟩, hz, ⟨hp, ht⟩, hl, hs⟩
    have he : section_labels pos (pad_section nop ls []) [] = section_labels pos ls [] := by
      have h := pad_section_labels nop ls [] pos []
      simp only [REVERSE, List.reverse_nil, APPEND, List.nil_append, MAP, List.map_nil, SUM, Nat.add_zero] at h
      refine h ⟨hl, by simp [lab_len_pos_ok], by simp [EVERY], ?_⟩
      rintro ⟨hn, hb, hu⟩
      cases ls with
      | nil => simp [NULL] at hn
      | cons a xs =>
        have h0 := hp 0 ⟨by simp [LENGTH], by
          intro m hm
          have : m = 0 := by omega
          subst m
          exact hb⟩ 0 (by omega)
        simp [EL, HD] at hu h0
        omega
    simp only [pad_code, compute_labels_alt, he]
    apply ih
    rw [section_labels_sec_length, sec_length_sum_line_len, Nat.add_comm _ pos]
    rw [sec_length_sum_line_len, Nat.add_zero] at hs
    exact ⟨ho, fun h => (hz h).2, ht, hs⟩

/- HOL4: ∀labs ffis pos enc lines acc ok res ok' c.
    enc_lines_again labs ffis pos enc lines (acc,ok) = (res,ok') ∧ EVERY (line_ok_pre c) lines ∧ EVERY (line_ok_pre c) acc ⇒ EVERY (line_ok_pre c) res -/
theorem enc_lines_again_all_enc_ok_pre (labs : spt (spt Nat)) (ffis : List ffiname) (pos : Nat) (enc : asm.asm → List (word (Fin 8))) (lines : List line) (acc : List line) (ok : Prop) (res : List line) (ok' : Nat × Prop) (c : asm_config) :
    enc_lines_again labs ffis pos enc lines (acc, ok) = (res, ok') ∧
        EVERY (line_ok_pre c) lines ∧ EVERY (line_ok_pre c) acc →
      EVERY (line_ok_pre c) res := by
  induction lines generalizing pos acc ok with
  | nil =>
    simp only [enc_lines_again, Prod.mk.injEq]
    rintro ⟨⟨rfl, _⟩, _, ha⟩
    exact (Aux.M17PartG.every_rev _ _).2 ha
  | cons a xs ih =>
    simp only [EVERY]
    rintro ⟨he, ⟨h, ht⟩, ha⟩
    cases a <;> simp only [enc_lines_again] at he
    all_goals try split at he
    all_goals exact ih _ _ _ ⟨he, ht, h, ha⟩

/- HOL4: ∀pos labs ffis enc ls res ok c. enc_secs_again pos labs ffis enc ls = (res,ok) ∧ all_enc_ok_pre c ls ⇒ all_enc_ok_pre c res -/
theorem enc_secs_again_all_enc_ok_pre (pos : Nat) (labs : spt (spt Nat)) (ffis : List ffiname) (enc : asm.asm → List (word (Fin 8))) (ls : List sec) (res : List sec) (ok : Prop) (c : asm_config) :
    enc_secs_again pos labs ffis enc ls = (res, ok) ∧ EVERY (sec_ok_pre c) ls → EVERY (sec_ok_pre c) res := by
  induction ls generalizing pos res ok with
  | nil =>
           simp only [enc_secs_again, Prod.mk.injEq]
           rintro ⟨⟨rfl, _⟩, _⟩
           simp [EVERY]
  | cons s ss ih =>
    obtain ⟨k, ls, md⟩ := s
    simp only [enc_secs_again, Prod.mk.injEq, EVERY, sec_ok_pre]
    rintro ⟨⟨rfl, rfl⟩, hl, hs⟩
    exact ⟨enc_lines_again_all_enc_ok_pre labs ffis pos enc ls [] True _ _ c
      ⟨rfl, hl, by simp [EVERY]⟩, ih _ _ _ ⟨rfl, hs⟩⟩

/- HOL4: EVERY (line_ok_pre c) xs ⇒ EVERY (line_ok_pre c) (add_nop nop xs) -/
theorem line_ok_pre_add_nop (c : asm_config) (xs : List line) (nop : List (word (Fin 8))) :
    EVERY (line_ok_pre c) xs → EVERY (line_ok_pre c) (add_nop nop xs) := by
  induction xs with
  | nil => simp [add_nop, EVERY]
  | cons a xs ih =>
    cases a <;> simp [EVERY, add_nop, line_ok_pre]
    exact ih

/- HOL4: ∀nop xs acc c. EVERY (line_ok_pre c) xs ∧ EVERY (line_ok_pre c) acc ⇒ EVERY (line_ok_pre c) (pad_section nop xs acc) -/
theorem line_ok_pre_pad_section (nop : List (word (Fin 8))) (xs : List line) (acc : List line) (c : asm_config) :
    EVERY (line_ok_pre c) xs ∧ EVERY (line_ok_pre c) acc → EVERY (line_ok_pre c) (pad_section nop xs acc) := by
  induction xs generalizing acc with
  | nil => simp [pad_section, Aux.M17PartG.every_rev]
  | cons a xs ih =>
    simp only [EVERY]
    rintro ⟨⟨h, ht⟩, ha⟩
    cases a <;> rw [pad_section] <;> apply ih <;> refine ⟨ht, h, ?_⟩
    all_goals first | exact ha | split <;> first | exact ha | exact line_ok_pre_add_nop c acc nop ha

/- HOL4: ∀nop code c. all_enc_ok_pre c code ⇒ all_enc_ok_pre c (pad_code nop code) -/
theorem all_enc_ok_pre_pad_code (nop : List (word (Fin 8))) (code : List sec) (c : asm_config) :
    EVERY (sec_ok_pre c) code → EVERY (sec_ok_pre c) (pad_code nop code) := by
  induction code with
  | nil => simp [pad_code, EVERY]
  | cons s ss ih =>
    cases s
    simp only [EVERY, pad_code, sec_ok_pre]
    rintro ⟨hl, hs⟩
    exact ⟨line_ok_pre_pad_section _ _ _ _ ⟨hl, by simp [EVERY]⟩, ih hs⟩

/- HOL4: ∀n lines acc. EVERY (line_ok_pre c) lines ∧ EVERY (line_ok_pre c) acc ⇒ EVERY (line_ok_pre c) (FST (lines_upd_lab_len n lines acc)) -/
theorem all_enc_ok_pre_lines_upd_lab_len (c : asm_config) (n : Nat) (lines : List line) (acc : List line) :
    EVERY (line_ok_pre c) lines ∧ EVERY (line_ok_pre c) acc →
      EVERY (line_ok_pre c) (Prod.fst (lines_upd_lab_len n lines acc)) := by
  induction lines generalizing n acc with
  | nil => simp [lines_upd_lab_len, Aux.M17PartG.every_rev]
  | cons a xs ih =>
    simp only [EVERY]
    rintro ⟨⟨h, ht⟩, ha⟩
    cases a <;> rw [lines_upd_lab_len] <;> apply ih <;> exact ⟨ht, h, ha⟩

/- HOL4: ∀n code. all_enc_ok_pre c code ⇒ all_enc_ok_pre c (upd_lab_len n code) -/
theorem all_enc_ok_pre_upd_lab_len (c : asm_config) (n : Nat) (code : List sec) :
    EVERY (sec_ok_pre c) code → EVERY (sec_ok_pre c) (upd_lab_len n code) := by
  induction code generalizing n with
  | nil => simp [upd_lab_len, EVERY]
  | cons s ss ih =>
    cases s
    simp only [EVERY, upd_lab_len, sec_ok_pre]
    rintro ⟨hl, hs⟩
    exact ⟨all_enc_ok_pre_lines_upd_lab_len _ _ _ _ ⟨hl, by simp [EVERY]⟩, ih _ hs⟩

/- HOL4: 2 ** y = x ⇒ 0 < x -/
theorem EXP_IMP_ZERO_LT (y : Nat) (x : Nat) : 2 ^ y = x → 0 < x := by
  rintro rfl
  exact Nat.pow_pos (by decide)

/- HOL4: ∀c labs ffis pos line. enc_ok c ∧ line_ok c labs ffis pos line ∧ ODD (line_length line) ⇒ c.code_alignment = 0 -/
theorem line_ok_alignment (c : asm_config) (labs : spt (spt Nat)) (ffis : List ffiname) (pos : Nat) (line : labLang.line) :
    enc_ok c ∧ line_ok c labs ffis pos line ∧ ODD (line_length line) → asm_config.code_alignment c = 0 := by
  rintro ⟨hc, ho, hd⟩
  have ht : ∀ b bytes, enc_with_nop c.encode b bytes → ODD (LENGTH bytes) → c.code_alignment = 0 := by
    intro b bytes hb hd'
    obtain ⟨n, rfl⟩ := (enc_with_nop_thm _ _ _).mp hb
    rw [Aux.ODD_iff] at hd'
    cases ha : c.code_alignment with
    | zero => rfl
    | succ m =>
      have hev (a : asm.asm) : (c.encode a).length % 2 = 0 := by
        apply Nat.mod_eq_zero_of_dvd
        apply Nat.dvd_trans _ (Nat.dvd_of_mod_eq_zero (hc.2.1 a).1)
        rw [ha, Nat.pow_succ]
        exact Nat.dvd_mul_left _ _
      have hpad : (FLAT (REPLICATE n (c.encode (Inst Skip)))).length % 2 = 0 := by
        clear hb hd'
        induction n with
        | zero => simp [REPLICATE, FLAT]
        | succ n ih =>
          simp only [REPLICATE, FLAT, List.length_append]
          rw [Nat.add_mod, hev, ih]
      simp only [APPEND, LENGTH, List.length_append] at hd'
      rw [Nat.add_mod, hev, hpad] at hd'
      contradiction
  cases line with
  | Label k l n => simp [line_ok, line_length, ODD] at ho hd; simp [ho.2, ODD] at hd
  | Asm b bs n => exact ht _ _ ho.1 hd
  | LabAsm a w bs n =>
    cases a <;> simp only [line_ok] at ho
    all_goals repeat split at ho
    all_goals first | contradiction | exact ht _ _ ho.1 hd

/- HOL4: ∀c labs ffis pos code. enc_ok c ∧ all_enc_ok c labs ffis pos code ∧ has_odd_inst code ⇒ c.code_alignment = 0 -/
theorem has_odd_inst_alignment (c : asm_config) (labs : spt (spt Nat)) (ffis : List ffiname) (pos : Nat) (code : List sec) :
    enc_ok c ∧ all_enc_ok c labs ffis pos code ∧ has_odd_inst code → asm_config.code_alignment c = 0 := by
  rintro ⟨hc, ho, he⟩
  induction code generalizing pos with
  | nil => simp [has_odd_inst] at he
  | cons s ss ih =>
    obtain ⟨k, ls, md⟩ := s
    induction ls generalizing pos with
    | nil =>
      rw [all_enc_ok] at ho
      exact ih _ ho.2 (by simpa [has_odd_inst] using he)
    | cons a xs step =>
      rw [all_enc_ok] at ho
      rw [has_odd_inst] at he
      rcases he with h | h
      · exact line_ok_alignment _ _ _ _ _ ⟨hc, ho.1, by
          rw [Aux.EVEN_iff] at h
          rw [Aux.ODD_iff]
          omega⟩
      · exact step _ ho.2 h

/- HOL4: ∀n c init_pos init_labs ffis code code2 labs.
    remove_labels_loop n c init_pos init_labs ffis code = SOME (code2,labs) ∧ EVERY sec_ends_with_label code ∧ EVERY sec_labels_ok code ∧
    ALL_DISTINCT (MAP Section_num code) ∧ EVERY (ALL_DISTINCT ∘ extract_labels ∘ Section_lines) code ∧
    DISJOINT (domain init_labs) (set (MAP Section_num code)) ∧ restrict_nonzero (get_labels code) ⊆ get_code_labels code ∪ labs_domain init_labs ∧
    all_enc_ok_pre c code ∧ all_encd0 c.encode code ∧ enc_ok c ∧ EVEN init_pos ∧ (∀l1 l2. OPTION_ALL EVEN (lab_lookup l1 l2 init_labs)) ⇒
    all_enc_ok_pre c code2 ∧ EVERY sec_labels_ok code2 ∧ all_enc_ok c labs ffis init_pos code2 ∧ code_similar code code2 ∧
    (has_odd_inst code2 ⇒ c.code_alignment = 0) ∧ (∀l1 l2 x. lab_lookup l1 l2 labs = SOME x ⇒ EVEN x) ∧
    (∀l1 l2 x. lab_lookup l1 l2 init_labs = SOME x ⇒ lab_lookup l1 l2 labs = SOME x) ∧
    ∀l1 l2 x2. loc_to_pc l1 l2 code = SOME x2 ⇒ lab_lookup l1 l2 labs = SOME (pos_val x2 init_pos code2) -/
theorem remove_labels_loop_thm (n : Nat) (c : asm_config) (init_pos : Nat) (init_labs : spt (spt Nat)) (ffis : List ffiname) (code : List sec) (code2 : List sec) (labs : spt (spt Nat)) :
    (remove_labels_loop n c init_pos init_labs ffis code = some (code2, labs) ∧
        EVERY sec_ends_with_label code ∧
          EVERY sec_labels_ok code ∧
            ALL_DISTINCT (MAP Section_num code) ∧
              EVERY (ALL_DISTINCT ∘ extract_labels ∘ Section_lines) code ∧
                DISJOINT (domain init_labs) (LIST_TO_SET (MAP Section_num code)) ∧
                  SUBSET (restrict_nonzero (get_labels code)) (UNION (get_code_labels code) (labs_domain init_labs)) ∧
                    EVERY (sec_ok_pre c) code ∧
                      EVERY (sec_encd0 (asm_config.encode c)) code ∧
                        enc_ok c ∧ EVEN init_pos ∧ ∀ (l1 l2 : Nat), OPTION_ALL EVEN (lab_lookup l1 l2 init_labs)) →
      EVERY (sec_ok_pre c) code2 ∧
        EVERY sec_labels_ok code2 ∧
          all_enc_ok c labs ffis init_pos code2 ∧
            code_similar code code2 ∧
              (has_odd_inst code2 → asm_config.code_alignment c = 0) ∧
                (∀ (l1 l2 x : Nat), lab_lookup l1 l2 labs = some x → EVEN x) ∧
                  (∀ (l1 l2 x : Nat), lab_lookup l1 l2 init_labs = some x → lab_lookup l1 l2 labs = some x) ∧
                    ∀ (l1 l2 x2 : Nat),
                      loc_to_pc l1 l2 code = some x2 → lab_lookup l1 l2 labs = some (pos_val x2 init_pos code2) := by
  have transfer (xs ys : List sec) (h : code_similar xs ys)
      (hd : EVERY (ALL_DISTINCT ∘ extract_labels ∘ Section_lines) xs) :
      EVERY (ALL_DISTINCT ∘ extract_labels ∘ Section_lines) ys := by
    have hm := code_similar_extract_labels _ _ h
    rw [Aux.M17PartG.every_mem] at hd ⊢
    intro s hs
    have hm' : (extract_labels ∘ Section_lines) s ∈ MAP (extract_labels ∘ Section_lines) xs := by
      rw [hm]
      exact List.mem_map_of_mem hs
    obtain ⟨t, ht, he⟩ := List.mem_map.mp hm'
    change ALL_DISTINCT ((extract_labels ∘ Section_lines) s)
    rw [← he]
    exact hd t ht
  induction n using Nat.strongRecOn generalizing code with
  | ind n ih =>
    rintro ⟨hr, hend, hl, hd, he, hj, hsub, hp, hc, hok, hpos, hi⟩
    rw [remove_labels_loop] at hr
    dsimp only at hr
    generalize h1 : enc_secs_again init_pos (compute_labels_alt init_pos code init_labs)
      ffis c.encode code = pair at hr
    obtain ⟨xs, b⟩ := pair
    have sx := enc_secs_again_IMP_similar _ _ _ _ _ _ _ h1
    have ex := enc_secs_again_ends_with_label _ _ _ _ _ _ _ ⟨h1, hend⟩
    have px := enc_secs_again_all_enc_ok_pre _ _ _ _ _ _ _ _ ⟨h1, hp⟩
    have cx := enc_secs_again_encd0 _ _ _ _ _ _ _ ⟨h1, hc⟩
    by_cases hb : b
    case neg =>
      rw [if_neg hb] at hr
      cases n with
      | zero => contradiction
      | succ n =>
        have hm := code_similar_MAP_Section_num _ _ sx
        rw [hm] at hd hj
        rw [code_similar_get_labels _ _ sx, code_similar_get_code_labels _ _ sx] at hsub
        obtain ⟨p, l, ok, s, a, e, keep, pc⟩ := ih n (Nat.lt_succ_self _) xs
          ⟨hr, ex, code_similar_sec_labels_ok _ _ ⟨hl, sx⟩, hd, transfer _ _ sx he,
            hj, hsub, px, cx, hok, hpos, hi⟩
        refine ⟨p, l, ok, code_similar_trans _ _ _ ⟨sx, s⟩, a, e, keep, ?_⟩
        intro i j v hv
        exact pc i j v ((code_similar_loc_to_pc i j _ _ sx) ▸ hv)
    rw [if_pos hb] at hr
    generalize hu : upd_lab_len init_pos xs = us at hr
    generalize hm : compute_labels_alt init_pos us init_labs = m at hr
    generalize h2 : enc_secs_again init_pos m ffis c.encode us = pair at hr
    obtain ⟨ys, d⟩ := pair
    split at hr
    next h =>
      obtain ⟨hdone, hlight, hzero⟩ := h
      change d at hdone
      rw [propext (iff_true_intro hdone)] at h2
      obtain ⟨hcode, hlabs⟩ := Prod.mk.inj (Option.some.inj hr)
      subst code2
      subst labs
      let nop := c.encode (Inst Skip)
      have su : code_similar code us := by
        rw [← hu]
        apply code_similar_sym
        rw [code_similar_upd_lab_len]
        exact code_similar_sym _ _ sx
      have sy := code_similar_trans _ _ _ ⟨su, enc_secs_again_IMP_similar _ _ _ _ _ _ _ h2⟩
      have sf := code_similar_pad_code nop _ _ sy
      have lf := code_similar_sec_labels_ok _ _ ⟨hl, sf⟩
      have ef := pad_code_ends_with_label nop _ (enc_secs_again_ends_with_label _ _ _ _ _ _ _
        ⟨h2, hu ▸ upd_lab_len_ends_with_label init_pos _ ex⟩)
      have pf := all_enc_ok_pre_pad_code nop _ c (enc_secs_again_all_enc_ok_pre _ _ _ _ _ _ _ _
        ⟨h2, hu ▸ all_enc_ok_pre_upd_lab_len _ init_pos _ px⟩)
      have cu := upd_lab_len_encd0 _ init_pos _ cx
      have ou := upd_lab_len_label_one init_pos xs
      have tu := upd_lab_len_label_prefix_zero init_pos xs ⟨hpos, ex⟩
      have lu := upd_lab_len_pos_ok init_pos xs
      rw [hu] at cu ou tu lu
      have oy := enc_secs_again_label_one _ _ _ _ _ _ _ ⟨h2, ou⟩
      have ty := enc_secs_again_label_prefix_zero _ _ _ _ _ _ _ ⟨h2, tu⟩
      have ly := enc_secs_again_pos_ok _ _ _ _ _ _ ⟨h2, lu⟩
      have cy := enc_secs_again_encd _ _ _ _ _ _ ⟨h2, ou, cu⟩
      have zy (hn : ¬LENGTH nop = 1) : EVERY sec_label_zero ys := by
        have ha : ¬c.code_alignment = 0 := by
          intro ha
          apply hn
          change (c.encode (Inst Skip)).length = 1
          rw [← hok.1, ha, Nat.pow_zero]
        have h := upd_lab_len_encd0_label_zero c c.encode init_pos xs ⟨hok, rfl, ha, cx, hpos, ex⟩
        rw [hu] at h
        exact enc_secs_again_label_zero _ _ _ _ _ _ _ ⟨h2, h⟩
      have hy (hn : ¬LENGTH nop = 1) :
          EVERY (sec_aligned (LENGTH nop)) ys ∧ EVERY sec_label_zero ys :=
        ⟨all_encd0_aligned c _ _ ⟨hok, rfl, enc_secs_again_encd0 _ _ _ _ _ _ _ ⟨h2, cu⟩, zy hn⟩, zy hn⟩
      have henc := all_enc_with_nop_pad_code c.encode m ffis nop ys init_pos
        ⟨EXP_IMP_ZERO_LT _ _ hok.1, rfl, hy, oy, all_encd_length_leq _ _ _ _ _ cy, ty, cy⟩
      have zf := EVERY_sec_label_zero_pad_code nop ys
      have evenf := even_labels_ends_imp_strong init_pos _ ⟨label_zero_pos_ok_even_labels _ _
        ⟨zf, all_lab_len_pos_ok_pad_code nop _ _ ⟨ly, zy, oy, ty⟩⟩, ef, zf⟩
      have off := offset_ok_pad_code nop m ffis init_pos ys
        ⟨zy, oy, ty, ly, enc_secs_again_offset_ok _ _ _ _ _ _ _ h2⟩
      have hmf : compute_labels_alt init_pos (pad_code nop ys) init_labs = m := by
        rw [pad_code_compute_labels _ _ _ _ ⟨oy, zy, ty, ly⟩,
          enc_secs_again_compute_labels _ _ _ _ _ _ _ h2, hm]
      have hnums := code_similar_MAP_Section_num _ _ sf
      rw [hnums] at hd hj
      have hf : EVERY (sec_labs_exist m) (pad_code nop ys) := by
        rw [all_labs_exist_get_labels]
        rw [zero_labs_acc_exist_eq] at hzero
        rw [code_similar_get_labels _ _ sf, code_similar_get_code_labels _ _ sf] at hsub
        rw [← labs_domain_compute_labels_alt init_pos _ _ ⟨hd, hj⟩, hmf] at hsub
        intro x hx
        by_cases hz : x.2 = 0
        · exact hzero x ⟨hx, hz⟩
        exact hsub x ⟨hx, hz⟩
      have ok := all_enc_ok_pre_light_imp_all_enc_ok c m ffis init_pos (pad_code nop ys)
        ⟨henc, pf, hlight, evenf, hf, off⟩
      refine ⟨pf, lf, ok, sf, fun h => has_odd_inst_alignment _ _ _ _ _ ⟨hok, ok, h⟩, ?_, ?_, ?_⟩
      · intro i j v hv
        rw [← hmf] at hv
        refine all_enc_ok_lab_lookup_even _ _ _ _ _ _ _ _ _ ⟨ok, hv, ?_, hpos⟩
        intro w hw
        have h := hi i j
        rw [hw] at h
        exact h
      · intro i j v hv
        have hdom : domain init_labs i := by
          rw [Aux.domain_iff]
          unfold lab_lookup at hv
          cases e : sptree.lookup i init_labs with
          | none => simp [e] at hv
          | some t => exact ⟨t, rfl⟩
        have hn : ¬MEM i (MAP Section_num (pad_code nop ys)) :=
          fun h => (Aux.DISJOINT_iff _ _).1 hj i ⟨hdom, h⟩
        rw [← hmf, lab_lookup_compute_labels_alt_ignore _ _ _ _ _ hn]
        exact hv
      · intro i j v hv
        rw [code_similar_loc_to_pc i j _ _ sf] at hv
        rw [← hmf]
        exact lab_lookup_compute_labels_test _ _ _ _ _ _ _ _ _ () ⟨lf, hd, transfer _ _ sf he, zf, ok, hv⟩
    next => contradiction

/- HOL4: ∀l1 l2 code. loc_to_pc l1 l2 (enc_sec_list e code) = loc_to_pc l1 l2 code -/
theorem loc_to_pc_enc_sec_list (e : asm.asm → List (word (Fin 8))) (l1 : Nat) (l2 : Nat) (code : List sec) :
    loc_to_pc l1 l2 (enc_sec_list e code) = loc_to_pc l1 l2 code := by
  apply code_similar_loc_to_pc
  rw [code_similar_enc_sec_list]
  exact code_similar_refl _

/- HOL4: ∀code enc c. all_enc_ok_pre c code ⇒ all_enc_ok_pre c (enc_sec_list enc code) -/
theorem all_enc_ok_pre_enc_sec_list (code : List sec) (enc : asm.asm → List (word (Fin 8))) (c : asm_config) :
    EVERY (sec_ok_pre c) code → EVERY (sec_ok_pre c) (enc_sec_list enc code) := by
  induction code with
  | nil => simp [EVERY, enc_sec_list, MAP]
  | cons s rest ih =>
    obtain ⟨k, ls, md⟩ := s
    simp only [enc_sec_list, MAP, List.map_cons, EVERY, lab_to_target.enc_sec, sec_ok_pre] at *
    rintro ⟨h, ht⟩
    refine ⟨?_, ih ht⟩
    clear ih ht
    induction ls with
    | nil => trivial
    | cons l ls ih =>
      rw [EVERY] at h
      rw [List.map_cons, EVERY]
      exact ⟨by cases l <;> exact h.1, ih h.2⟩

/- HOL4: remove_labels clock conf init_pos init_labs ffi_names code = SOME (code2,labs) ∧ enc_ok conf ∧
  EVERY sec_ends_with_label code ∧ EVERY sec_labels_ok code ∧ ALL_DISTINCT (MAP Section_num code) ∧
  EVERY (ALL_DISTINCT ∘ extract_labels ∘ Section_lines) code ∧
  DISJOINT (domain init_labs) (set (MAP Section_num code)) ∧
  restrict_nonzero (get_labels code) ⊆ get_code_labels code ∪ labs_domain init_labs ∧ all_enc_ok_pre conf code ∧
  EVEN init_pos ∧ (∀l1 l2. OPTION_ALL EVEN (lab_lookup l1 l2 init_labs)) ⇒
  all_enc_ok conf labs ffi_names init_pos code2 ∧ code_similar code code2 ∧
  (has_odd_inst code2 ⇒ conf.code_alignment = 0) ∧ (∀l1 l2 x. lab_lookup l1 l2 labs = SOME x ⇒ EVEN x) ∧
  (∀l1 l2 x. lab_lookup l1 l2 init_labs = SOME x ⇒ lab_lookup l1 l2 labs = SOME x) ∧
  ∀l1 l2 x2. loc_to_pc l1 l2 code = SOME x2 ⇒ lab_lookup l1 l2 labs = SOME (pos_val x2 init_pos code2) -/
theorem remove_labels_thm (clock : Nat) (conf : asm_config) (init_pos : Nat) (init_labs : spt (spt Nat)) (ffi_names : List ffiname) (code : List sec) (code2 : List sec) (labs : spt (spt Nat)) :
    (remove_labels clock conf init_pos init_labs ffi_names code = some (code2, labs) ∧
        enc_ok conf ∧
          EVERY sec_ends_with_label code ∧
            EVERY sec_labels_ok code ∧
              ALL_DISTINCT (MAP Section_num code) ∧
                EVERY (ALL_DISTINCT ∘ extract_labels ∘ Section_lines) code ∧
                  DISJOINT (domain init_labs) (LIST_TO_SET (MAP Section_num code)) ∧
                    SUBSET (restrict_nonzero (get_labels code)) (UNION (get_code_labels code) (labs_domain init_labs)) ∧
                      EVERY (sec_ok_pre conf) code ∧
                        EVEN init_pos ∧ ∀ (l1 l2 : Nat), OPTION_ALL EVEN (lab_lookup l1 l2 init_labs)) →
      all_enc_ok conf labs ffi_names init_pos code2 ∧
        code_similar code code2 ∧
          (has_odd_inst code2 → asm_config.code_alignment conf = 0) ∧
            (∀ (l1 l2 x : Nat), lab_lookup l1 l2 labs = some x → EVEN x) ∧
              (∀ (l1 l2 x : Nat), lab_lookup l1 l2 init_labs = some x → lab_lookup l1 l2 labs = some x) ∧
                ∀ (l1 l2 x2 : Nat),
                  loc_to_pc l1 l2 code = some x2 → lab_lookup l1 l2 labs = some (pos_val x2 init_pos code2) := by
  rintro ⟨hr, he, hend, hok, hnum, hd, hdis, hsub, hpre, hp, hl⟩
  let enc := conf.encode
  let es := enc_sec_list enc code
  have sim : code_similar es code := by
    rw [show es = enc_sec_list enc code from rfl, code_similar_enc_sec_list]
    exact code_similar_refl _
  have hn := code_similar_MAP_Section_num _ _ sim
  have distinct : EVERY (ALL_DISTINCT ∘ extract_labels ∘ Section_lines) es := by
    have eq := code_similar_extract_labels _ _ sim
    rw [Aux.EVERY_iff] at hd ⊢
    intro s hs
    have hmem := List.mem_map_of_mem (f := extract_labels ∘ Section_lines) hs
    change MEM _ (MAP (extract_labels ∘ Section_lines) es) at hmem
    rw [eq] at hmem
    obtain ⟨s', hs', e⟩ := List.mem_map.mp hmem
    change ALL_DISTINCT ((extract_labels ∘ Section_lines) s)
    rw [← e]
    exact hd s' hs'
  have subset : SUBSET (restrict_nonzero (get_labels es))
      (UNION (get_code_labels es) (labs_domain init_labs)) := by
    rw [code_similar_get_labels _ _ sim, code_similar_get_code_labels _ _ sim]
    exact hsub
  obtain ⟨_, _, henc, hsim, ho, hev, hkeep, hloc⟩ :=
    remove_labels_loop_thm clock conf init_pos init_labs ffi_names es code2 labs
      ⟨hr, enc_sec_list_ends_with_label _ _ hend, enc_sec_list_sec_labels_ok _ _ hok,
        hn.symm ▸ hnum, distinct, by rw [hn]; exact hdis, subset,
        all_enc_ok_pre_enc_sec_list _ _ _ hpre, enc_sec_list_encd0 _ _, he, hp, hl⟩
  refine ⟨henc, ?_, ho, hev, hkeep, ?_⟩
  · exact (code_similar_enc_sec_list code code2 enc) ▸ hsim
  · intro l1 l2 x hx
    apply hloc
    rw [code_similar_loc_to_pc _ _ _ _ sim]
    exact hx

/- HOL4: ∀pos code labs. domain (compute_labels_alt pos code labs) = IMAGE FST (get_code_labels code) ∪ domain labs -/
theorem compute_labels_alt_domain_labs (pos : Nat) (code : List sec) (labs : spt (spt Nat)) :
    domain (compute_labels_alt pos code labs) = UNION (IMAGE Prod.fst (get_code_labels code)) (domain labs) := by
  rw [Aux.M17PartL.labelSections]
  induction code generalizing pos labs with
  | nil =>
    funext n
    simp [compute_labels_alt, UNION, LIST_TO_SET, MAP]
  | cons s rest ih =>
    obtain ⟨k, ls, md⟩ := s
    simp only [compute_labels_alt, ih, Aux.M17PartL.insertDomain]
    funext n
    simp [UNION, INSERT, LIST_TO_SET, MAP, Section_num, or_assoc, or_left_comm]

/- HOL4: ∀a b c d e f g h. remove_labels_loop a b c d e f = SOME (g,h) ⇒ domain h = IMAGE FST (get_code_labels f) ∪ domain d -/
theorem remove_labels_loop_domain_labs (a : Nat) (b : asm_config) (c : Nat) (d : spt (spt Nat)) (e : List ffiname) (f : List sec) (g : List sec) (h : spt (spt Nat)) :
    remove_labels_loop a b c d e f = some (g, h) → domain h = UNION (IMAGE Prod.fst (get_code_labels f)) (domain d) := by
  rw [Aux.M17PartL.labelSections]
  induction a generalizing f with
  | zero =>
    intro hx
    rw [remove_labels_loop] at hx
    dsimp only at hx
    split at hx
    · split at hx
      · simp only [Option.some.injEq, Prod.mk.injEq] at hx
        rw [← hx.2, compute_labels_alt_domain_labs, Aux.M17PartL.labelSections,
          Aux.M17PartL.updateNums, Aux.M17PartL.againNums]
      · contradiction
    · contradiction
  | succ a ih =>
    intro hx
    rw [remove_labels_loop] at hx
    dsimp only at hx
    split at hx
    · split at hx
      · simp only [Option.some.injEq, Prod.mk.injEq] at hx
        rw [← hx.2, compute_labels_alt_domain_labs, Aux.M17PartL.labelSections,
          Aux.M17PartL.updateNums, Aux.M17PartL.againNums]
      · contradiction
    · have eq := ih _ hx
      rwa [Aux.M17PartL.againNums] at eq

/- HOL4: remove_labels c t k init_labs f p = SOME (q,labs) ⇒ domain labs = IMAGE FST (get_code_labels p) ∪ domain init_labs -/
theorem remove_labels_domain_labs (c : Nat) (t : asm_config) (k : Nat) (init_labs : spt (spt Nat)) (f : List ffiname) (p : List sec) (q : List sec) (labs : spt (spt Nat)) :
    remove_labels c t k init_labs f p = some (q, labs) →
      domain labs = UNION (IMAGE Prod.fst (get_code_labels p)) (domain init_labs) := by
  intro h
  unfold remove_labels at h
  rw [remove_labels_loop_domain_labs _ _ _ _ _ _ _ _ h,
    Aux.M17PartL.labelSections, Aux.M17PartL.labelSections, Aux.M17PartL.encodeNums]

/- HOL4: ∀code n c labs ffi pos.
    all_enc_ok c labs ffi pos code ⇒
    FOLDL (λpos sec. sec_length (Section_lines sec) pos) n code = LENGTH (prog_to_bytes code) + n -/
theorem LENGTH_prog_to_bytes (code : List sec) (n : Nat) (c : asm_config) (labs : spt (spt Nat)) (ffi : List ffiname) (pos : Nat) :
    all_enc_ok c labs ffi pos code →
      FOLDL (fun pos sec => sec_length (Section_lines sec) pos) n code = LENGTH (prog_to_bytes code) + n := by
  have step (l : line) (p n : Nat) (ls : List line) (h : line_ok c labs ffi p l) :
      sec_length (l :: ls) n = sec_length ls (n + LENGTH (line_bytes l)) := by
    cases l with
    | Label => simp [line_ok] at h; simp [sec_length, line_bytes, h.2, LENGTH]
    | Asm => simp only [line_ok] at h; rw [sec_length, ← h.2.1]; rfl
    | LabAsm a w bs len =>
      suffices LENGTH bs = len by rw [sec_length, ← this]; rfl
      cases a <;> simp only [line_ok] at h <;> repeat' first | split at h | contradiction | exact h.2.1
  induction code using Aux.M17PartL.sections generalizing n pos with
  | case1 => simp [FOLDL, prog_to_bytes, LENGTH]
  | case2 k md rest ih =>
    rw [all_enc_ok]
    intro h
    simpa [FOLDL, Section_lines, sec_length, prog_to_bytes] using ih n pos h.2
  | case3 k a xs md rest ih =>
    rw [all_enc_ok]
    intro h
    have e := ih (n + LENGTH (line_bytes a)) _ h.2
    simp only [FOLDL, List.foldl_cons, Section_lines, prog_to_bytes, step a pos n xs h.1] at e ⊢
    rw [e]
    simp [LENGTH, Nat.add_assoc, Nat.add_comm]

/- HOL4: ∀code n c labs ffi pos.
    all_enc_ok c labs ffi pos code ⇒
    SUM (MAP (SUM ∘ MAP line_length ∘ Section_lines) code) = LENGTH (prog_to_bytes code) -/
theorem LENGTH_prog_to_bytes2 {α : Type} (code : List sec) (n : α) (c : asm_config) (labs : spt (spt Nat)) (ffi : List ffiname) (pos : Nat) :
    all_enc_ok c labs ffi pos code → SUM (MAP (SUM ∘ MAP line_length ∘ Section_lines) code) = LENGTH (prog_to_bytes code) := by
  induction code using Aux.M17PartL.sections generalizing pos with
  | case1 => simp [SUM, MAP, LENGTH, prog_to_bytes]
  | case2 k md rest ih =>
    rw [all_enc_ok]
    intro h
    simpa [MAP, Section_lines, SUM, prog_to_bytes] using ih pos h.2
  | case3 k a xs md rest ih =>
    rw [all_enc_ok]
    intro h
    have e := ih _ h.2
    have ha : LENGTH (line_bytes a) = line_length a := by
      cases a with
      | Label => simp [line_ok] at h; simp [line_bytes, line_length, h.1.2, LENGTH]
      | _ => rfl
    simp only [MAP, List.map_cons, Function.comp_apply, Section_lines, SUM, prog_to_bytes,
      LENGTH, List.length_append, Nat.add_assoc] at e ha ⊢
    rw [ha, e]

/- HOL4: prog_to_bytes (c1 ++ c2) = prog_to_bytes c1 ++ prog_to_bytes c2 -/
theorem prog_to_bytes_APPEND (c1 : List sec) (c2 : List sec) :
    prog_to_bytes (APPEND c1 c2) = APPEND (prog_to_bytes c1) (prog_to_bytes c2) := by
  induction c1 using Aux.M17PartL.sections with
  | case1 => simp [APPEND, prog_to_bytes]
  | case2 k md rest ih => simpa only [APPEND, List.cons_append, prog_to_bytes] using ih
  | case3 k a xs md rest ih =>
    simp only [APPEND, List.cons_append, prog_to_bytes, List.append_assoc] at ih ⊢
    rw [ih]

/- HOL4: line_ok c labs ffi n l ⇒ LENGTH (line_bytes l) = line_length l -/
theorem line_ok_line_byte_length (c : asm_config) (labs : spt (spt Nat)) (ffi : List ffiname) (n : Nat) (l : line) :
    line_ok c labs ffi n l → LENGTH (line_bytes l) = line_length l := by
  intro h
  cases l with
  | Label => simp [line_ok] at h; simp [line_bytes, line_length, h.2, LENGTH]
  | _ => rfl

/- HOL4: ∀ls c labs ffi n. lines_ok c labs ffi n ls ⇒ MAP LENGTH (MAP line_bytes ls) = MAP line_length ls -/
theorem lines_ok_MAP_line_byte_length (ls : List line) (c : asm_config) (labs : spt (spt Nat)) (ffi : List ffiname) (n : Nat) :
    lines_ok c labs ffi n ls → MAP LENGTH (MAP line_bytes ls) = MAP line_length ls := by
  induction ls generalizing n with
  | nil => intro; rfl
  | cons l ls ih =>
    rw [lines_ok]
    intro h
    simp only [MAP, List.map_cons] at ih ⊢
    rw [line_ok_line_byte_length _ _ _ _ _ h.1, ih _ h.2]

/- HOL4: ∀code n c labs ffi pos. EVEN pos ∧ all_enc_ok c labs ffi pos code ⇒ EVEN (LENGTH (prog_to_bytes code)) -/
theorem all_enc_ok_prog_to_bytes_EVEN {α : Type} (code : List sec) (n : α) (c : asm_config) (labs : spt (spt Nat)) (ffi : List ffiname) (pos : Nat) :
    EVEN pos ∧ all_enc_ok c labs ffi pos code → EVEN (LENGTH (prog_to_bytes code)) := by
  rintro ⟨hp, h⟩
  have endEven : ∀ (xs : List sec) (p : Nat), all_enc_ok c labs ffi p xs →
      xs ≠ [] → EVEN (p + LENGTH (prog_to_bytes xs)) := by
    intro xs
    induction xs using Aux.M17PartL.sections with
    | case1 => simp
    | case2 k md rest ih =>
      intro p ok _
      rw [all_enc_ok] at ok
      rw [prog_to_bytes]
      by_cases e : rest = []
      · simpa [e, prog_to_bytes, LENGTH] using ok.1
      · exact ih _ ok.2 e
    | case3 k a xs md rest ih =>
      intro p ok _
      rw [all_enc_ok] at ok
      have e := line_ok_line_byte_length _ _ _ _ _ ok.1
      simpa only [prog_to_bytes, LENGTH, List.length_append, e, Nat.add_assoc]
        using ih _ ok.2 (by simp)
  by_cases hn : code = []
  · simp [hn, prog_to_bytes, LENGTH, EVEN]
  · have he := endEven _ _ h hn
    rw [Aux.EVEN_iff] at hp he ⊢
    omega

/- HOL4: ∀l1 l2 c1 c2 conf labs ffis pos.
    EVERY sec_labels_ok (c1 ++ c2) ⇒
    loc_to_pc l1 l2 (c1 ++ c2) =
    case loc_to_pc l1 l2 c1 of
      NONE => (case loc_to_pc l1 l2 c2 of NONE => NONE | SOME x => SOME (x + SUM (MAP ((λxs. len_no_lab xs) ∘ Section_lines) c1)))
    | SOME x => SOME x -/
theorem loc_to_pc_append {δ γ β α : Type} (l1 : Nat) (l2 : Nat) (c1 : List sec) (c2 : List sec) (conf : α) (labs : β) (ffis : γ) (pos : δ) :
    EVERY sec_labels_ok (APPEND c1 c2) →
      loc_to_pc l1 l2 (APPEND c1 c2) =
        match loc_to_pc l1 l2 c1 with
        | none =>
          (match loc_to_pc l1 l2 c2 with
          | none => none
          | some x => some (x + SUM (MAP ((fun xs => LENGTH (FILTER ((fun x => ¬x) ∘ is_Label) xs)) ∘ Section_lines) c1)))
        | some x => some x := by
  intro h
  clear h
  induction c1 using Aux.M17PartL.sections with
  | case1 =>
    cases e : loc_to_pc l1 l2 c2 <;> simp [APPEND, loc_to_pc, MAP, SUM, e]
  | case2 k md rest ih =>
    simp only [APPEND, List.cons_append] at ih ⊢
    conv => rhs; rw [loc_to_pc]
    rw [loc_to_pc]
    split
    · rfl
    · simpa [MAP, List.map_cons, Function.comp_apply, Section_lines, SUM, LENGTH, FILTER] using ih
  | case3 k a xs md rest ih =>
    simp only [APPEND, List.cons_append, MAP, List.map_cons, Function.comp_apply, Section_lines, SUM, LENGTH, FILTER] at ih ⊢
    conv => rhs; rw [loc_to_pc]
    rw [loc_to_pc]
    split
    · rfl
    · split
      · rfl
      · split
        · rename_i h
          simpa [h] using ih
        · rename_i h
          rw [ih]
          cases loc_to_pc l1 l2 (Section k xs md :: rest) <;>
            cases loc_to_pc l1 l2 c2 <;> simp [Nat.succ_add, Nat.add_assoc]

/- HOL4: ∀conf labs ffi n c1 c2.
    all_enc_ok conf labs ffi n c1 ∧ all_enc_ok conf labs ffi (n + LENGTH (prog_to_bytes c1)) c2 ⇒
    all_enc_ok conf labs ffi n (c1 ++ c2) -/
theorem all_enc_ok_append (conf : asm_config) (labs : spt (spt Nat)) (ffi : List ffiname) (n : Nat) (c1 : List sec) (c2 : List sec) :
    all_enc_ok conf labs ffi n c1 ∧ all_enc_ok conf labs ffi (n + LENGTH (prog_to_bytes c1)) c2 →
      all_enc_ok conf labs ffi n (APPEND c1 c2) := by
  induction c1 using Aux.M17PartL.sections generalizing n with
  | case1 => simp [APPEND, LENGTH, prog_to_bytes]
  | case2 k md rest ih =>
    simp only [APPEND, List.cons_append, all_enc_ok, prog_to_bytes]
    exact fun h => ⟨h.1.1, ih _ ⟨h.1.2, h.2⟩⟩
  | case3 k a xs md rest ih =>
    simp only [APPEND, List.cons_append, all_enc_ok, prog_to_bytes]
    rintro ⟨⟨ha, ht⟩, h⟩
    refine ⟨ha, ih _ ⟨ht, ?_⟩⟩
    have e := line_ok_line_byte_length _ _ _ _ _ ha
    simpa only [LENGTH, List.length_append, e, Nat.add_assoc] using h

/- HOL4: ∀l1 l2 code.
    EVERY sec_labels_ok code ∧ MEM (l1,l2) (FLAT (MAP (extract_labels ∘ Section_lines) code)) ⇒
    ∃y. loc_to_pc l1 l2 code = SOME y -/
theorem extract_labels_loc_to_pc (l1 : Nat) (l2 : Nat) (code : List sec) :
    EVERY sec_labels_ok code ∧ MEM (l1, l2) (FLAT (MAP (extract_labels ∘ Section_lines) code)) →
      ∃ y, loc_to_pc l1 l2 code = some y := by
  induction code using Aux.M17PartL.sections with
  | case1 => simp [MAP, FLAT, MEM]
  | case2 k md rest ih =>
    simp [EVERY, sec_labels_ok, MAP, Section_lines, FLAT, MEM, extract_labels]
    intro h hm
    rw [loc_to_pc]
    split
    · exact ⟨_, rfl⟩
    · exact ih ⟨h, hm⟩
  | case3 k a xs md rest ih =>
    simp only [EVERY, sec_labels_ok, MAP, List.map_cons, Function.comp_apply, Section_lines,
      FLAT, MEM, List.mem_append] at ih ⊢
    rintro ⟨⟨⟨ha, hs⟩, ht⟩, hm⟩
    rw [loc_to_pc]
    split
    · exact ⟨_, rfl⟩
    · split
      · exact ⟨_, rfl⟩
      · rename_i hn
        have mem : (l1, l2) ∈ extract_labels xs ∨ (l1, l2) ∈ FLAT (List.map (extract_labels ∘ Section_lines) rest) := by
          cases a <;> simp [extract_labels, sec_label_ok] at hm ha hn <;> grind
        obtain ⟨y, e⟩ := ih ⟨⟨hs, ht⟩, mem⟩
        rw [e]
        split <;> exact ⟨_, rfl⟩

/- HOL4: ∀conf labs ffi n c labs2.
    (∀l1 l2 x. lab_lookup l1 l2 labs = SOME x ⇒ lab_lookup l1 l2 labs2 = SOME x) ∧ all_enc_ok conf labs ffi n c ⇒
    all_enc_ok conf labs2 ffi n c -/
theorem all_enc_ok_labs_mono (conf : asm_config) (labs : spt (spt Nat)) (ffi : List ffiname) (n : Nat) (c : List sec) (labs2 : spt (spt Nat)) :
    (∀ (l1 l2 x : Nat), lab_lookup l1 l2 labs = some x → lab_lookup l1 l2 labs2 = some x) ∧ all_enc_ok conf labs ffi n c →
      all_enc_ok conf labs2 ffi n c := by
  rintro ⟨ext, h⟩
  induction c using Aux.M17PartL.sections generalizing n with
  | case1 => simp [all_enc_ok]
  | case2 k md rest ih =>
    rw [all_enc_ok] at h ⊢
    exact ⟨h.1, ih _ h.2⟩
  | case3 k a xs md rest ih =>
    rw [all_enc_ok] at h ⊢
    refine ⟨?_, ih _ h.2⟩
    have ha := h.1
    cases a with
    | Label | Asm => exact ha
    | LabAsm i w bs len =>
      cases i <;> simp only [line_ok] at ha ⊢ <;> first | exact ha | skip
      all_goals
        split at ha
        · exact False.elim ha
        · rename_i t ht
          rw [ext _ _ _ ht]
          exact ha

/- HOL4: ∀c1 i pos c2.
    EVERY sec_label_zero c2 ⇒
    pos_val i pos (c1 ++ c2) =
    if i ≤ SUM (MAP ((λxs. LENGTH (FILTER ($¬ ∘ is_Label) xs)) ∘ Section_lines) c1) then pos_val i pos c1
    else
      pos_val (i − SUM (MAP ((λxs. LENGTH (FILTER ($¬ ∘ is_Label) xs)) ∘ Section_lines) c1))
        (pos + SUM (MAP (SUM ∘ MAP line_length ∘ Section_lines) c1)) c2 -/
theorem pos_val_append (c1 : List sec) (i : Nat) (pos : Nat) (c2 : List sec) :
    EVERY sec_label_zero c2 →
      pos_val i pos (APPEND c1 c2) =
        if i ≤ SUM (MAP ((fun xs => LENGTH (FILTER ((fun x => ¬x) ∘ is_Label) xs)) ∘ Section_lines) c1) then
          pos_val i pos c1
        else
          pos_val (i - SUM (MAP ((fun xs => LENGTH (FILTER ((fun x => ¬x) ∘ is_Label) xs)) ∘ Section_lines) c1))
            (pos + SUM (MAP (SUM ∘ MAP line_length ∘ Section_lines) c1)) c2 := by
  intro hz
  induction c1 using Aux.M17PartL.sections generalizing i pos with
  | case1 =>
    have zero : pos_val 0 pos c2 = pos := by
      clear i
      induction c2 using Aux.M17PartL.sections generalizing pos with
      | case1 => simp [pos_val]
      | case2 k md rest ih => rw [pos_val]; exact ih hz.2 _
      | case3 k a xs md rest ih =>
        simp only [EVERY, sec_label_zero] at hz
        rw [pos_val]
        split
        · rename_i ha
          have e : line_length a = 0 := by
            cases a <;> simp [is_Label, label_zero, line_length] at ha hz ⊢
            simp [hz.1.1]
          rw [e, Nat.add_zero]
          exact ih ⟨hz.1.2, hz.2⟩ _
        · simp
    cases i <;> simp [APPEND, pos_val, MAP, SUM, zero]
  | case2 k md rest ih => simpa [APPEND, pos_val, MAP, List.map_cons, Function.comp_apply, Section_lines, SUM, LENGTH, FILTER] using ih i pos
  | case3 k a xs md rest ih =>
    by_cases h : is_Label a
    · simpa [APPEND, pos_val, MAP, List.map_cons, Function.comp_apply, Section_lines, SUM, LENGTH, FILTER, h, Nat.add_assoc] using ih i (pos + line_length a)
    · cases i with
      | zero => simp [APPEND, pos_val, h]
      | succ i =>
        simpa [APPEND, pos_val, MAP, List.map_cons, Function.comp_apply, Section_lines, SUM, LENGTH, FILTER, h, ← Nat.add_assoc, Nat.succ_add] using ih i (pos + line_length a)

/- HOL4: ∀l n i. LENGTH (FILTER ($¬ ∘ is_Label) l) ≤ i ⇒ sec_pos_val i n l = NONE -/
theorem sec_pos_val_acc (l : List line) (n : Nat) (i : Nat) :
    LENGTH (FILTER ((fun x => ¬x) ∘ is_Label) l) ≤ i → sec_pos_val i n l = none := by
  induction l generalizing n i with
  | nil => simp [sec_pos_val]
  | cons a xs ih =>
    by_cases h : is_Label a
    · simp [FILTER, h, sec_pos_val]
      exact ih _ _
    · simp [FILTER, h, LENGTH, sec_pos_val]
      intro hi
      rw [if_neg (by omega)]
      apply ih
      unfold LENGTH
      omega

/- HOL4: ∀ls n.
    pos_val (SUM (MAP ((λxs. LENGTH (FILTER ($¬ ∘ is_Label) xs)) ∘ Section_lines) ls)) n ls =
    n + SUM (MAP (SUM ∘ MAP line_length ∘ Section_lines) ls) -/
theorem pos_val_acc (ls : List sec) (n : Nat) :
    pos_val (SUM (MAP ((fun xs => LENGTH (FILTER ((fun x => ¬x) ∘ is_Label) xs)) ∘ Section_lines) ls)) n ls =
      n + SUM (MAP (SUM ∘ MAP line_length ∘ Section_lines) ls) := by
  induction ls using Aux.M17PartL.sections generalizing n with
  | case1 => simp [pos_val, SUM, MAP]
  | case2 k md rest ih =>
    simpa [pos_val, MAP, List.map_cons, Function.comp_apply, Section_lines, SUM, LENGTH, FILTER] using ih n
  | case3 k a xs md rest ih =>
    by_cases h : is_Label a <;>
      simpa [pos_val, MAP, List.map_cons, Function.comp_apply, Section_lines, SUM, LENGTH, FILTER, h, Nat.succ_add, Nat.add_assoc] using ih (n + line_length a)

/- HOL4: ∀i pos code conf labs ffi n. all_enc_ok conf labs ffi n code ⇒ pos_val i pos code ≤ pos + LENGTH (prog_to_bytes code) -/
theorem pos_val_bound (i : Nat) (pos : Nat) (code : List sec) (conf : asm_config) (labs : spt (spt Nat)) (ffi : List ffiname) (n : Nat) :
    all_enc_ok conf labs ffi n code → pos_val i pos code ≤ pos + LENGTH (prog_to_bytes code) := by
  induction code using Aux.M17PartL.sections generalizing i pos n with
  | case1 => simp [pos_val]
  | case2 k md rest ih =>
    rw [all_enc_ok, pos_val, prog_to_bytes]
    exact fun h => ih _ _ _ h.2
  | case3 k a xs md rest ih =>
    rw [all_enc_ok, pos_val, prog_to_bytes]
    intro h
    have e := line_ok_line_byte_length _ _ _ _ _ h.1
    simp only [LENGTH, List.length_append, e, ← Nat.add_assoc]
    split
    · exact ih _ _ _ h.2
    · split
      · omega
      · exact ih _ _ _ h.2

/- HOL4: ∀n xs x. sec_loc_to_pc n xs = SOME x ⇒ x ≤ LENGTH (FILTER ($¬ ∘ is_Label) xs) -/
theorem sec_loc_to_pc_bound (n : Nat) (xs : List line) (x : Nat) :
    sec_loc_to_pc n xs = some x → x ≤ LENGTH (FILTER ((fun x => ¬x) ∘ is_Label) xs) := by
  induction xs generalizing x with
  | nil =>
    rw [sec_loc_to_pc]
    split <;> simp <;> omega
  | cons a xs ih =>
    rw [sec_loc_to_pc]
    split
    · simp; omega
    · split
      · simp; omega
      · split
        · rename_i h
          simpa [FILTER, h] using ih x
        · rename_i h
          cases e : sec_loc_to_pc n xs with
          | none => simp [OPTION_MAP]
          | some y =>
            have := ih y e
            unfold LENGTH at this
            simp [OPTION_MAP, FILTER, h, LENGTH]
            omega

/- HOL4: ∀code l1 l2 x.
    EVERY sec_labels_ok code ∧ loc_to_pc l1 l2 code = SOME x ⇒
    x ≤ SUM (MAP ((λxs. LENGTH (FILTER ($¬ ∘ is_Label) xs)) ∘ Section_lines) code) -/
theorem loc_to_pc_bound (code : List sec) (l1 : Nat) (l2 : Nat) (x : Nat) :
    EVERY sec_labels_ok code ∧ loc_to_pc l1 l2 code = some x →
      x ≤ SUM (MAP ((fun xs => LENGTH (FILTER ((fun x => ¬x) ∘ is_Label) xs)) ∘ Section_lines) code) := by
  rintro ⟨hok, he⟩
  clear hok
  induction code using Aux.M17PartL.sections generalizing x with
  | case1 => simp [loc_to_pc] at he
  | case2 k md rest ih =>
    simp [MAP, List.map_cons, Function.comp_apply, Section_lines, SUM, LENGTH, FILTER]
    rw [loc_to_pc] at he
    split at he
    · simp at he; omega
    · exact ih _ he
  | case3 k a xs md rest ih =>
    simp only [MAP, List.map_cons, Function.comp_apply, Section_lines, SUM, LENGTH, FILTER] at ih ⊢
    rw [loc_to_pc] at he
    split at he
    · simp at he; omega
    · split at he
      · simp at he; omega
      · split at he
        · rename_i hl
          simp [hl]
          exact ih _ he
        · rename_i hl
          simp [hl]
          split at he
          · contradiction
          · rename_i y hy
            have := ih y hy
            simp at he
            omega

/- HOL4: ∀l1 l2. find_ffi_names (l1 ++ l2) = find_ffi_names l2 ++ FILTER (λn. ¬MEM n (find_ffi_names l2)) (find_ffi_names l1) -/
theorem find_ffi_names_append (l1 : List sec) (l2 : List sec) :
    find_ffi_names (APPEND l1 l2) =
      APPEND (find_ffi_names l2) (FILTER (fun n => ¬MEM n (find_ffi_names l2)) (find_ffi_names l1)) := by
  induction l1 using Aux.M17PartL.sections with
  | case1 => simp [APPEND, find_ffi_names, FILTER]
  | case2 k md rest ih => simpa only [APPEND, List.cons_append, find_ffi_names] using ih
  | case3 k a xs md rest ih =>
    simp only [APPEND, List.cons_append] at ih ⊢
    cases a with
    | Label | Asm => simp only [find_ffi_names, ih]
    | LabAsm i w bs len =>
      cases i <;> simp only [find_ffi_names, ih]
      exact Aux.M17PartL.freshAppend _ _ _

/- HOL4: ∀mc_conf labs code2 pc ffi_names.
    all_enc_ok mc_conf.target.config labs ffi_names 0 code2 ∧
    (has_odd_inst code2 ⇒ mc_conf.target.config.code_alignment = 0) ∧ encoder_correct mc_conf.target ⇒
    aligned mc_conf.target.config.code_alignment (n2w (pos_val pc 0 code2)) -/
theorem all_enc_ok_aligned_pos_val {α β γ : Type} (mc_conf : machine_config α β γ) (labs : spt (spt Nat)) (code2 : List sec) (pc : Nat) (ffi_names : List ffiname) :
    all_enc_ok (target.config (machine_config.target mc_conf)) labs ffi_names 0 code2 ∧
        (has_odd_inst code2 → asm_config.code_alignment (target.config (machine_config.target mc_conf)) = 0) ∧
          encoder_correct (machine_config.target mc_conf) →
      aligned (asm_config.code_alignment (target.config (machine_config.target mc_conf)))
        (n2w (pos_val pc 0 code2) : word α) := by
  rintro ⟨ok, _, correct⟩
  let c := mc_conf.target.config
  have enc : enc_ok c := correct.1.1
  let m := 2 ^ c.code_alignment
  have padded (a : asm.asm) (bs : List word8) (h : enc_with_nop c.encode a bs) :
      m ∣ LENGTH bs := by
    have ha : m ∣ LENGTH (c.encode a) := Nat.dvd_of_mod_eq_zero (enc.2.1 a).1
    have hn : m ∣ LENGTH (c.encode (Inst Skip)) := by
      unfold LENGTH
      rw [← enc.1]
      exact Nat.dvd_refl _
    have pads (n : Nat) : m ∣ LENGTH (FLAT (REPLICATE n (c.encode (Inst Skip)))) := by
      induction n with
      | zero => simp [REPLICATE, LENGTH, FLAT]
      | succ n ih =>
        simp only [REPLICATE, FLAT, LENGTH, List.length_append]
        exact Nat.dvd_add hn ih
    unfold enc_with_nop at h
    dsimp only at h
    split at h
    · rw [h]; exact ha
    · rw [h]
      simp only [APPEND, LENGTH, List.length_append]
      exact Nat.dvd_add ha (pads _)
  have lineDiv (p : Nat) (l : line) (h : line_ok c labs ffi_names p l) : m ∣ line_length l := by
    rw [← line_ok_line_byte_length _ _ _ _ _ h]
    cases l with
    | Label => simp [line_bytes, LENGTH]
    | Asm => exact padded _ _ h.1
    | LabAsm a w bs len =>
      cases a <;> simp only [line_ok, line_bytes] at h ⊢ <;>
        repeat' first | split at h | contradiction | exact padded _ _ h.1
  have div (xs : List sec) (p i : Nat) (hp : m ∣ p) (h : all_enc_ok c labs ffi_names p xs) :
      m ∣ pos_val i p xs := by
    induction xs using Aux.M17PartL.sections generalizing p i with
    | case1 => rw [pos_val]; exact hp
    | case2 k md rest ih =>
      rw [all_enc_ok] at h
      rw [pos_val]
      exact ih _ _ hp h.2
    | case3 k a xs md rest ih =>
      rw [all_enc_ok] at h
      have step := ih _ (hp := Nat.dvd_add hp (lineDiv _ _ h.1)) (h := h.2)
      rw [pos_val]
      split
      · exact step _
      · split
        · exact hp
        · exact step _
  exact Aux.M17PartL.alignedNat _ _ (div code2 0 pc (Nat.dvd_zero _) ok)

/- HOL4: read_ffi_bytearrays (mc with next_interfer := foo) = read_ffi_bytearrays mc -/
theorem read_ffi_bytearrays_with_next_interfer {α β γ : Type} (foo : Nat → α → α) (mc : machine_config β α γ) :
    read_ffi_bytearrays { mc with next_interfer := foo } = read_ffi_bytearrays mc := by
  rfl

/- HOL4: read_ffi_bytearrays (shift_interfer x y) = read_ffi_bytearrays y -/
theorem read_ffi_bytearrays_shift_interfer {α β γ : Type} (x : Nat) (y : machine_config β α γ) :
    read_ffi_bytearrays (shift_interfer x y) = read_ffi_bytearrays y := by
  rfl

/- HOL4: read_ffi_bytearrays (mc with ffi_interfer := ffi) = read_ffi_bytearrays mc -/
theorem read_ffi_bytearrays_ffi_interfer {α β γ : Type} (ffi : Nat → Nat × List (word (Fin 8)) × α → α) (mc : machine_config β α γ) :
    read_ffi_bytearrays { mc with ffi_interfer := ffi } = read_ffi_bytearrays mc := by
  rfl

/- HOL4: read_ffi_bytearray (mc with next_interfer := foo) = read_ffi_bytearray mc -/
theorem read_ffi_bytearray_with_next_interfer {α β γ : Type} (foo : Nat → α → α) (mc : machine_config β α γ) :
    read_ffi_bytearray { mc with next_interfer := foo } = read_ffi_bytearray mc := by
  rfl

/- HOL4: read_ffi_bytearray (shift_interfer x y) = read_ffi_bytearray y -/
theorem read_ffi_bytearray_shift_interfer {α β γ : Type} (x : Nat) (y : machine_config β α γ) :
    read_ffi_bytearray (shift_interfer x y) = read_ffi_bytearray y := by
  rfl

/- HOL4: read_ffi_bytearray (mc with ffi_interfer := ffi) = read_ffi_bytearray mc -/
theorem read_ffi_bytearray_ffi_interfer {α β γ : Type} (ffi : Nat → Nat × List (word (Fin 8)) × α → α) (mc : machine_config β α γ) :
    read_ffi_bytearray { mc with ffi_interfer := ffi } = read_ffi_bytearray mc := by
  rfl

/- HOL4: read_ffi_bytearray (mc with install_interfer := i) = read_ffi_bytearray mc -/
theorem read_ffi_bytearray_install_interfer {α β γ : Type} (i : Nat → List (word (Fin 8)) × α → α) (mc : machine_config β α γ) :
    read_ffi_bytearray { mc with install_interfer := i } = read_ffi_bytearray mc := by
  rfl

/- HOL4: read_ffi_bytearrays (mc with install_interfer := i) = read_ffi_bytearrays mc -/
theorem read_ffi_bytearrays_install_interfer {α β γ : Type} (i : Nat → List (word (Fin 8)) × α → α) (mc : machine_config β α γ) :
    read_ffi_bytearrays { mc with install_interfer := i } = read_ffi_bytearrays mc := by
  rfl

/- HOL4: ∀s1 mc_conf.
    code_similar s1.code code2 ∧ all_enc_ok mc_conf.target.config labs ffi_names 0 code2 ∧
    asm_fetch_aux s1.pc s1.code = SOME (Asm instr _bytes _len) ∧ (∀op re a. instr ≠ ShareMem op re a) ∧
    share_mem_domain_code_rel mc_conf p code2 s1.shared_mem_domain ∧
    bytes_in_mem (p + n2w (pos_val s1.pc 0 code2)) bytes' t1.mem t1.mem_domain s1.mem_domain ∧
    pos_val (s1.pc + 1) 0 code2 = LENGTH bytes' + pos_val s1.pc 0 code2 ∧ t1.pc = p + n2w (pos_val s1.pc 0 code2) ⇒
    ffi_entry_pcs_disjoint mc_conf t1 (LENGTH bytes') -/
theorem IMP_ffi_entry_pcs_disjoint_Asm {α β ffi state : Type} (code2 : List sec) (labs : spt (spt Nat)) (ffi_names : List ffiname) (instr : asm_or_shmem) (_bytes : List (word (Fin 8))) (_len : Nat) (p : word α) (bytes' : List (word (Fin 8))) (t1 : asm_state α) (s1 : labSem.state α config ffi) (mc_conf : machine_config α state β) :
    code_similar (labSem.state.code s1) code2 ∧
        all_enc_ok (target.config (machine_config.target mc_conf)) labs ffi_names 0 code2 ∧
          asm_fetch_aux (labSem.state.pc s1) (labSem.state.code s1) = some (Asm instr _bytes _len) ∧
            (∀ (op : memop) (re : Nat) (a : addr), ¬instr = ShareMem op re a) ∧
              share_mem_domain_code_rel mc_conf p code2 (labSem.state.shared_mem_domain s1) ∧
                bytes_in_mem (word_add p (n2w (pos_val (labSem.state.pc s1) 0 code2))) bytes' (asm_state.mem t1)
                    (asm_state.mem_domain t1) (labSem.state.mem_domain s1) ∧
                  pos_val (labSem.state.pc s1 + 1) 0 code2 = LENGTH bytes' + pos_val (labSem.state.pc s1) 0 code2 ∧
                    asm_state.pc t1 = word_add p (n2w (pos_val (labSem.state.pc s1) 0 code2)) →
      ffi_entry_pcs_disjoint mc_conf t1 (LENGTH bytes') := by
  rintro ⟨hs, ok, hf, hn, hdom, _, he, hpc⟩
  obtain ⟨y, hy, hr⟩ := Aux.M17PartL.similarFetch code_similar line_similar
    (by
      intro k xs md rest dst h
      cases dst with
      | nil => simp [code_similar] at h
      | cons s tail =>
        obtain ⟨j, ys, md'⟩ := s
        rw [code_similar] at h
        exact ⟨ys, md', tail, by rw [h.2.2], h.2.1, h.1⟩)
    (by
      intro k xs ys md md' rest tail hl ht
      rw [code_similar]
      exact ⟨ht, hl, rfl⟩)
    (by intro x y h; cases x <;> cases y <;> simp [line_similar, is_Label] at h ⊢)
    _ _ _ _ hs hf
  have hd := hdom.2.1 _ _ ⟨hy, by
    intro op re a bs len eq
    subst y
    exact hn _ _ _ hr⟩
  have step := (Aux.M17PartL.spanLength pos_val
    (all_enc_ok mc_conf.target.config labs ffi_names)
    (by intro p; rw [pos_val])
    (by
      intro p k md rest h
      rw [all_enc_ok] at h
      exact ⟨h.2, fun i => by rw [pos_val]⟩)
    (by
      intro p k a xs md rest h
      rw [all_enc_ok] at h
      exact ⟨(line_ok_line_byte_length _ _ _ _ _ h.1).symm, h.2, fun i => by rw [pos_val]⟩)
    code2 0 ok).2 _ _ hy
  have len := Nat.add_right_cancel (step.symm.trans he)
  rw [len] at hd
  exact Aux.M17PartL.disjointSpan _ _ _ _ _ hpc hd

/- HOL4: ∀s1 mc_conf.
    code_similar s1.code code2 ∧ all_enc_ok mc_conf.target.config labs ffi_names 0 code2 ∧
    asm_fetch_aux s1.pc s1.code = SOME (LabAsm instr _pos _bytes _len) ∧
    share_mem_domain_code_rel mc_conf p code2 s1.shared_mem_domain ∧
    bytes_in_mem (p + n2w (pos_val s1.pc 0 code2)) bytes' t1.mem t1.mem_domain s1.mem_domain ∧
    pos_val (s1.pc + 1) 0 code2 = LENGTH bytes' + pos_val s1.pc 0 code2 ∧ t1.pc = p + n2w (pos_val s1.pc 0 code2) ⇒
    ffi_entry_pcs_disjoint mc_conf t1 (LENGTH bytes') -/
theorem IMP_ffi_entry_pcs_disjoint_LabAsm {α β ffi state : Type} (code2 : List sec) (labs : spt (spt Nat)) (ffi_names : List ffiname) (instr : asm_with_lab) (_pos : Int) (_bytes : List (word (Fin 8))) (_len : Nat) (p : word α) (bytes' : List (word (Fin 8))) (t1 : asm_state α) (s1 : labSem.state α config ffi) (mc_conf : machine_config α state β) :
    code_similar (labSem.state.code s1) code2 ∧
        all_enc_ok (target.config (machine_config.target mc_conf)) labs ffi_names 0 code2 ∧
          asm_fetch_aux (labSem.state.pc s1) (labSem.state.code s1) = some (LabAsm instr _pos _bytes _len) ∧
            share_mem_domain_code_rel mc_conf p code2 (labSem.state.shared_mem_domain s1) ∧
              bytes_in_mem (word_add p (n2w (pos_val (labSem.state.pc s1) 0 code2))) bytes' (asm_state.mem t1)
                  (asm_state.mem_domain t1) (labSem.state.mem_domain s1) ∧
                pos_val (labSem.state.pc s1 + 1) 0 code2 = LENGTH bytes' + pos_val (labSem.state.pc s1) 0 code2 ∧
                  asm_state.pc t1 = word_add p (n2w (pos_val (labSem.state.pc s1) 0 code2)) →
      ffi_entry_pcs_disjoint mc_conf t1 (LENGTH bytes') := by
  rintro ⟨hs, ok, hf, hdom, _, he, hpc⟩
  obtain ⟨y, hy, hr⟩ := Aux.M17PartL.similarFetch code_similar line_similar
    (by
      intro k xs md rest dst h
      cases dst with
      | nil => simp [code_similar] at h
      | cons s tail =>
        obtain ⟨j, ys, md'⟩ := s
        rw [code_similar] at h
        exact ⟨ys, md', tail, by rw [h.2.2], h.2.1, h.1⟩)
    (by
      intro k xs ys md md' rest tail hl ht
      rw [code_similar]
      exact ⟨ht, hl, rfl⟩)
    (by intro x y h; cases x <;> cases y <;> simp [line_similar, is_Label] at h ⊢)
    _ _ _ _ hs hf
  have hd := hdom.2.1 _ _ ⟨hy, by
    intro op re a bs len eq
    subst y
    simp [line_similar] at hr⟩
  have step := (Aux.M17PartL.spanLength pos_val
    (all_enc_ok mc_conf.target.config labs ffi_names)
    (by intro p; rw [pos_val])
    (by
      intro p k md rest h
      rw [all_enc_ok] at h
      exact ⟨h.2, fun i => by rw [pos_val]⟩)
    (by
      intro p k a xs md rest h
      rw [all_enc_ok] at h
      exact ⟨(line_ok_line_byte_length _ _ _ _ _ h.1).symm, h.2, fun i => by rw [pos_val]⟩)
    code2 0 ok).2 _ _ hy
  have len := Nat.add_right_cancel (step.symm.trans he)
  rw [len] at hd
  exact Aux.M17PartL.disjointSpan _ _ _ _ _ hpc hd

/- HOL4: ∀pc secs x. asm_fetch_aux pc secs = SOME x ⇒ pc < num_pcs secs -/
theorem asm_fetch_SOME_IMP_LESS_num_pcs (pc : Nat) (secs : List sec) (x : line) :
    asm_fetch_aux pc secs = some x → pc < num_pcs secs := by
  induction secs using Aux.M17PartL.sections generalizing pc with
  | case1 => simp [asm_fetch_aux]
  | case2 k md rest ih => simpa only [asm_fetch_aux, num_pcs] using ih pc
  | case3 k a xs md rest ih =>
    rw [asm_fetch_aux, num_pcs]
    split
    · exact ih pc
    · split
      · omega
      · intro h
        have := ih _ h
        omega

/- HOL4: ¬is_Label x ⇒
  GENLIST (λi. (i,asm_fetch_aux i (Section k (x::xs) md::rest))) (n + 1) =
  (0,SOME x)::GENLIST (λi. (i + 1,asm_fetch_aux i (Section k xs md::rest))) n -/
theorem GENLIST_asm_fetch_aux_next (x : line) (k : Nat) (xs : List line) (md : metadata) (rest : List sec) (n : Nat) :
    ¬is_Label x →
      GENLIST (fun i => (i, asm_fetch_aux i (Section k (x :: xs) md :: rest))) (n + 1) =
        (0, some x) :: GENLIST (fun i => (i + 1, asm_fetch_aux i (Section k xs md :: rest))) n := by
  intro h
  induction n with
  | zero => simp [GENLIST, SNOC, asm_fetch_aux, h]
  | succ n ih =>
    rw [GENLIST, ih, GENLIST]
    simp [SNOC, asm_fetch_aux, h]

/- HOL4: ∀i pos secs x y. x + y = pos ⇒ x + pos_val i y secs = pos_val i pos secs -/
theorem pos_val_acc_sum (i : Nat) (pos : Nat) (secs : List sec) (x : Nat) (y : Nat) :
    x + y = pos → x + pos_val i y secs = pos_val i pos secs := by
  intro h
  subst pos
  induction secs using Aux.M17PartL.sections generalizing i y with
  | case1 => simp [pos_val]
  | case2 k md rest ih => simpa only [pos_val] using ih i y
  | case3 k a xs md rest ih =>
    simp only [pos_val, Nat.add_assoc]
    split
    · exact ih _ _
    · split
      · rfl
      · exact ih _ _

/- HOL4: ∀i pos secs. pos + pos_val i 0 secs = pos_val i pos secs -/
theorem pos_val_acc_0 (i : Nat) (pos : Nat) (secs : List sec) : pos + pos_val i 0 secs = pos_val i pos secs := by
  exact pos_val_acc_sum i pos secs pos 0 rfl

/- HOL4: EVERY (λx. ∃op. x = SharedMem op) l ⇒
  mmio_pcs_min_index (FILTER (λx. ∃s. x = ExtCall s) ffis ++ l) = SOME (LENGTH (FILTER (λx. ∃s. x = ExtCall s) ffis)) -/
theorem FILTER_mmio_pcs_min_index (l : List ffiname) (ffis : List ffiname) :
    EVERY (fun x => ∃ op, x = SharedMem op) l →
      mmio_pcs_min_index (APPEND (FILTER (fun x => ∃ s, x = ExtCall s) ffis) l) =
        some (LENGTH (FILTER (fun x => ∃ s, x = ExtCall s) ffis)) := by
  intro h
  apply Aux.M17PartL.minIndex
  · intro x hx
    rw [Aux.FILTER_eq, List.mem_filter] at hx
    exact of_decide_eq_true hx.2
  · exact (Aux.EVERY_iff _ _).mp h

/- HOL4: ∀i p code2. p ≤ pos_val i p code2 -/
theorem pos_val_GE_pc (i : Nat) (p : Nat) (code2 : List sec) : p ≤ pos_val i p code2 := by
  induction code2 using Aux.M17PartL.sections generalizing i p with
  | case1 => simp [pos_val]
  | case2 k md rest ih => simpa only [pos_val] using ih i p
  | case3 k a xs md rest ih =>
    rw [pos_val]
    split
    · exact Nat.le_trans (Nat.le_add_right ..) (ih ..)
    · split
      · exact Nat.le_refl _
      · exact Nat.le_trans (Nat.le_add_right ..) (ih ..)

/- HOL4: enc_ok c ⇒ 0 < LENGTH (c.encode l) -/
theorem enc_ok_LENGTH_GT_0 (c : asm_config) (l : asm.asm) : enc_ok c → 0 < LENGTH (asm_config.encode c l) := by
  exact fun h => Nat.pos_of_ne_zero (h.2.1 l).2

/- HOL4: ∀i p code2 j p'.
    i < j ∧ j ≤ num_pcs code2 ∧ all_enc_ok c labs ffis p' code2 ∧ enc_ok c ⇒ pos_val i p code2 < pos_val j p code2 -/
theorem pos_val_mono (c : asm_config) (labs : spt (spt Nat)) (ffis : List ffiname) (i : Nat) (p : Nat) (code2 : List sec) (j : Nat) (p' : Nat) :
    i < j ∧ j ≤ num_pcs code2 ∧ all_enc_ok c labs ffis p' code2 ∧ enc_ok c → pos_val i p code2 < pos_val j p code2 := by
  rintro ⟨hlt, hle, hok, he⟩
  have positive (a : asm.asm) (bs : List (word (Fin 8))) (h : enc_with_nop c.encode a bs) :
      0 < LENGTH bs := by
    have hn := (he.2.1 a).2
    simp only [enc_with_nop] at h
    split at h <;> rw [h] <;> simp only [APPEND, LENGTH, List.length_append] <;> omega
  have size (x : line) (n : Nat) (hx : ¬is_Label x) (h : line_ok c labs ffis n x) :
      0 < line_length x := by
    cases x with
    | Label => simp [is_Label] at hx
    | Asm => rw [line_ok] at h; exact positive _ _ h.1
    | LabAsm a w bs len =>
      cases a <;> simp only [line_ok] at h
      all_goals repeat' split at h
      all_goals first | contradiction | exact positive _ _ h.1
  have lower (ls : List sec) (idx base : Nat) : base ≤ pos_val idx base ls := by
    induction ls using num_pcs.induct generalizing idx base with
    | case1 => simp [pos_val]
    | case2 _ _ _ ih => rw [pos_val]; exact ih _ _
    | case3 k x xs md rest hx ih =>
      rw [pos_val, if_pos hx]
      exact Nat.le_trans (Nat.le_add_right _ _) (ih _ _)
    | case4 k x xs md rest hx ih =>
      rw [pos_val, if_neg hx]
      split
      · exact Nat.le_refl _
      · exact Nat.le_trans (Nat.le_add_right _ _) (ih _ _)
  induction code2 using num_pcs.induct generalizing i j p p' with
  | case1 => simp [num_pcs] at hle; omega
  | case2 _ _ _ ih =>
    rw [all_enc_ok] at hok
    rw [num_pcs] at hle
    rw [pos_val, pos_val]
    exact ih _ _ _ _ hlt hle hok.2
  | case3 k x xs md rest hx ih =>
    rw [all_enc_ok] at hok
    simp only [num_pcs, pos_val, hx, if_true] at hle ⊢
    exact ih _ _ _ _ hlt hle hok.2
  | case4 k x xs md rest hx ih =>
    rw [all_enc_ok] at hok
    simp only [num_pcs, pos_val, hx, if_false] at hle ⊢
    rw [if_neg (show j ≠ 0 by omega)]
    split
    · exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (size x _ hx hok.1)) (lower _ _ _)
    · apply ih _ _ _ _ _ _ hok.2 <;> omega

/- HOL4: ∀i p code2 j.
    pos_val i p code2 < pos_val j p code2 ∧ i ≤ num_pcs code2 ∧ all_enc_ok c labs ffis p' code2 ∧ enc_ok c ⇒ i < j -/
theorem pos_val_mono_inv (c : asm_config) (labs : spt (spt Nat)) (ffis : List ffiname) (p' : Nat) (i : Nat) (p : Nat) (code2 : List sec) (j : Nat) :
    pos_val i p code2 < pos_val j p code2 ∧ i ≤ num_pcs code2 ∧ all_enc_ok c labs ffis p' code2 ∧ enc_ok c → i < j := by
  rintro ⟨hlt, hi, hok, he⟩
  by_cases h : j < i
  · exact False.elim (Nat.lt_asymm hlt (pos_val_mono c labs ffis j p code2 i p' ⟨h, hi, hok, he⟩))
  have : i ≠ j := by rintro rfl; omega
  omega

/- HOL4: ∀p code2 j.
    pos_val i p code2 = pos_val j p code2 ∧ i ≤ num_pcs code2 ∧ j ≤ num_pcs code2 ∧ all_enc_ok c labs ffis p' code2 ∧
    enc_ok c ⇒
    i = j -/
theorem pos_val_inj (i : Nat) (c : asm_config) (labs : spt (spt Nat)) (ffis : List ffiname) (p' : Nat) (p : Nat) (code2 : List sec) (j : Nat) :
    pos_val i p code2 = pos_val j p code2 ∧
        i ≤ num_pcs code2 ∧ j ≤ num_pcs code2 ∧ all_enc_ok c labs ffis p' code2 ∧ enc_ok c →
      i = j := by
  rintro ⟨heq, hi, hj, hok, he⟩
  by_cases h : i < j
  · have := pos_val_mono c labs ffis i p code2 j p' ⟨h, hj, hok, he⟩
    omega
  by_cases h' : j < i
  · have := pos_val_mono c labs ffis j p code2 i p' ⟨h', hi, hok, he⟩
    omega
  omega

/- HOL4: ∀c labs ffis p' code2.
    all_enc_ok c labs ffis p' code2 ⇒ pos_val (num_pcs code2) p code2 = p + LENGTH (prog_to_bytes code2) -/
theorem pos_val_num_pcs (p : Nat) (c : asm_config) (labs : spt (spt Nat)) (ffis : List ffiname) (p' : Nat) (code2 : List sec) :
    all_enc_ok c labs ffis p' code2 → pos_val (num_pcs code2) p code2 = p + LENGTH (prog_to_bytes code2) := by
  induction code2 using num_pcs.induct generalizing p p' with
  | case1 => simp [pos_val, num_pcs, prog_to_bytes, LENGTH]
  | case2 _ _ _ ih =>
    simp only [num_pcs, pos_val, all_enc_ok, prog_to_bytes]
    exact fun h => ih p p' h.2
  | case3 k x xs md rest hx ih | case4 k x xs md rest hx ih =>
    rw [num_pcs, pos_val, prog_to_bytes, all_enc_ok]
    intro h
    have hl : LENGTH (line_bytes x) = line_length x := by
      cases x with
      | Asm | LabAsm => rfl
      | Label =>
        rw [line_ok] at h
        simp [line_bytes, line_length, h.1.2]
    have ht := ih (p + line_length x) _ h.2
    simp only [LENGTH, List.length_append] at *
    simp only [hx, if_true, Nat.one_add, Nat.succ_ne_zero, if_false, Nat.succ_sub_one, Nat.add_assoc] at *
    omega

/- HOL4: ∀pc p code2. num_pcs code2 ≤ pc ⇒ pos_val (num_pcs code2) p code2 = pos_val pc p code2 -/
theorem pos_val_GE_num_pcs (pc : Nat) (p : Nat) (code2 : List sec) :
    num_pcs code2 ≤ pc → pos_val (num_pcs code2) p code2 = pos_val pc p code2 := by
  induction code2 using num_pcs.induct generalizing pc p with
  | case1 => simp [pos_val]
  | case2 _ _ _ ih => simpa only [num_pcs, pos_val] using ih pc p
  | case3 k x xs md rest hx ih =>
    simp only [num_pcs, pos_val, hx, if_true]
    exact ih pc _
  | case4 k x xs md rest hx ih =>
    simp only [num_pcs, pos_val, hx, if_false]
    intro hle
    rw [if_neg (by omega), if_neg (by omega), Nat.one_add, Nat.succ_sub_one]
    exact ih _ _ (by omega)

/- HOL4: ∀c labs ffis p xs pos. all_enc_ok c labs ffis p xs ⇒ pos_val 0 pos xs = pos -/
theorem pos_val_0_aux (c : asm_config) (labs : spt (spt Nat)) (ffis : List ffiname) (p : Nat) (xs : List sec) (pos : Nat) :
    all_enc_ok c labs ffis p xs → pos_val 0 pos xs = pos := by
  induction xs using num_pcs.induct generalizing p pos with
  | case1 => simp [pos_val]
  | case2 _ _ _ ih =>
    rw [all_enc_ok, pos_val]
    exact fun h => ih p pos h.2
  | case3 k x xs md rest hx ih =>
    rw [all_enc_ok, pos_val, if_pos hx]
    intro h
    have hz : line_length x = 0 := by
      cases x <;> simp [is_Label] at hx
      rw [line_ok] at h
      simp [line_length, h.1.2]
    rw [hz, Nat.add_zero]
    exact ih _ pos h.2
  | case4 k x xs md rest hx ih => simp [pos_val, hx]

/- HOL4: ∀pc p code2 p'.
    all_enc_ok c labs ffi p' code2 ∧ asm_fetch_aux pc code2 = SOME line ⇒
    LENGTH (line_bytes line) + pos_val pc p code2 = pos_val (pc + 1) p code2 -/
theorem asm_fetch_aux_pos_val_SUC (c : asm_config) (labs : spt (spt Nat)) (ffi : List ffiname) (line : labLang.line) (pc : Nat) (p : Nat) (code2 : List sec) (p' : Nat) :
    all_enc_ok c labs ffi p' code2 ∧ asm_fetch_aux pc code2 = some line →
      LENGTH (line_bytes line) + pos_val pc p code2 = pos_val (pc + 1) p code2 := by
  induction code2 using num_pcs.induct generalizing pc p p' with
  | case1 => simp [asm_fetch_aux]
  | case2 _ _ _ ih =>
    simp only [asm_fetch_aux, pos_val, all_enc_ok]
    exact fun h => ih _ _ _ ⟨h.1.2, h.2⟩
  | case3 k x xs md rest hx ih =>
    simp only [asm_fetch_aux, pos_val, all_enc_ok, hx, if_true]
    exact fun h => ih _ _ _ ⟨h.1.2, h.2⟩
  | case4 k x xs md rest hx ih =>
    cases pc <;> simp only [asm_fetch_aux, pos_val, all_enc_ok, hx, if_false, if_true,
      Nat.succ_ne_zero, Nat.succ_sub_one, Option.some.injEq]
    · rintro ⟨⟨h, ht⟩, rfl⟩
      rw [pos_val_0_aux _ _ _ _ _ _ ht, Nat.add_comm]
      cases x <;> simp_all only [is_Label, not_true_eq_false, line_bytes, line_length]
    · exact fun h => ih _ _ _ ⟨h.1.2, h.2⟩

/- HOL4: all_enc_ok c labs ffis p' code2 ∧ enc_ok c ∧ asm_fetch_aux pc code2 = SOME line ∧ a < LENGTH (line_bytes line) ∧
  LENGTH (prog_to_bytes code2) < dimword (:α) ∧ pc' ≠ pc ⇒
  a + pos_val pc p code2 ≠ pos_val pc' p code2 -/
theorem pos_val_asm_fetch_aux_distinct {α : Type} (c : asm_config) (labs : spt (spt Nat)) (ffis : List ffiname) (p' : Nat) (code2 : List sec) (pc : Nat) (line : labLang.line) (a : Nat) (pc' : Nat) (p : Nat) :
    all_enc_ok c labs ffis p' code2 ∧
        enc_ok c ∧
          asm_fetch_aux pc code2 = some line ∧
            a < LENGTH (line_bytes line) ∧ LENGTH (prog_to_bytes code2) < dimword α ∧ ¬pc' = pc →
      ¬a + pos_val pc p code2 = pos_val pc' p code2 := by
  rintro ⟨hok, he, hf, ha, _, hne⟩ eq
  have hs := asm_fetch_aux_pos_val_SUC c labs ffis line pc p code2 p' ⟨hok, hf⟩
  have hpc : pc < num_pcs code2 := by
    apply Classical.byContradiction
    intro h
    rw [← pos_val_GE_num_pcs pc p code2 (by omega),
      ← pos_val_GE_num_pcs (pc + 1) p code2 (by omega)] at hs
    omega
  by_cases h : pc' < pc
  · have := pos_val_mono c labs ffis pc' p code2 pc p' ⟨h, by omega, hok, he⟩
    omega
  have lt : pos_val pc' p code2 < pos_val (pc + 1) p code2 := by omega
  by_cases h' : pc' ≤ num_pcs code2
  · have := pos_val_mono_inv c labs ffis p' pc' p code2 (pc + 1) ⟨lt, h', hok, he⟩
    omega
  rw [← pos_val_GE_num_pcs pc' p code2 (by omega)] at lt
  have := pos_val_mono_inv c labs ffis p' _ p code2 (pc + 1) ⟨lt, Nat.le_refl _, hok, he⟩
  omega

/- HOL4: ∀pc bytes.
    (∀a. a ∈ t1.mem_domain ⇒ mc_conf.target.get_byte ms1 a = t1.mem a) ∧ bytes_in_memory pc bytes t1.mem t1.mem_domain ⇒
    bytes_in_memory pc bytes (mc_conf.target.get_byte ms1) t1.mem_domain -/
theorem bytes_in_memory_eq_mem {α β γ : Type} (t1 : asm_state α) (mc_conf : machine_config α β γ) (ms1 : β) (pc : word α) (bytes : List (word (Fin 8))) :
    (∀ (a : word α),
          IN a (asm_state.mem_domain t1) → target.get_byte (machine_config.target mc_conf) ms1 a = asm_state.mem t1 a) ∧
        bytes_in_memory pc bytes (asm_state.mem t1) (asm_state.mem_domain t1) →
      bytes_in_memory pc bytes (target.get_byte (machine_config.target mc_conf) ms1) (asm_state.mem_domain t1) := by
  rintro ⟨eq, h⟩
  induction bytes generalizing pc with
  | nil => trivial
  | cons b bs ih =>
    rw [bytes_in_memory] at h ⊢
    exact ⟨(eq pc h.2.1).trans h.1, h.2.1, ih _ h.2.2⟩

/- HOL4: find_index pc mc_conf.ffi_entry_pcs 0 = SOME index ∧ mc_conf.halt_pc ≠ mc_conf.ffi_entry_pcs❲index❳ ∧
  mc_conf.install_pc ≠ mc_conf.ffi_entry_pcs❲index❳ ⇒
  pc ≠ mc_conf.install_pc ∧ pc ≠ mc_conf.halt_pc -/
theorem ffi_entry_pcs_NOT_install_OR_halt_pc {α β γ : Type} (pc : word α) (mc_conf : machine_config α β γ) (index : Nat) :
    find_index pc (machine_config.ffi_entry_pcs mc_conf) 0 = some index ∧
        ¬machine_config.halt_pc mc_conf = EL index (machine_config.ffi_entry_pcs mc_conf) ∧
          ¬machine_config.install_pc mc_conf = EL index (machine_config.ffi_entry_pcs mc_conf) →
      ¬pc = machine_config.install_pc mc_conf ∧ ¬pc = machine_config.halt_pc mc_conf := by
  rintro ⟨hf, hh, hi⟩
  have hx := misc.find_index_is_MEM _ _ _ _ hf
  obtain ⟨j, hj, _, he⟩ := misc.find_index_MEM _ _ 0 hx
  rw [hf, Nat.zero_add, Option.some.injEq] at hj
  subst j
  rw [he] at hh hi
  exact ⟨Ne.symm hi, Ne.symm hh⟩

/- HOL4: mmio_pcs_min_index ffi_names = SOME i ∧ (∃str. s = ExtCall str) ∧ MEM s ffi_names ⇒ get_ffi_index ffi_names s < i -/
theorem ffi_name_NOT_Mapped (ffi_names : List ffiname) (i : Nat) (s : ffiname) :
    mmio_pcs_min_index ffi_names = some i ∧ (∃ str, s = ExtCall str) ∧ MEM s ffi_names →
      get_ffi_index ffi_names s < i := by
  rintro ⟨hm, ⟨str, rfl⟩, hmem⟩
  obtain ⟨j, hf, hj, he⟩ := misc.find_index_MEM ffi_names (ExtCall str) 0 hmem
  have hi : get_ffi_index ffi_names (ExtCall str) = j := by simp [get_ffi_index, hf, misc.the]
  rw [hi]
  apply Classical.byContradiction
  intro hn
  unfold mmio_pcs_min_index option_some at hm
  split at hm <;> try contradiction
  rename_i h
  cases hm
  obtain ⟨op, hp⟩ := (Classical.epsilon_spec h).2.2 j ⟨Nat.le_of_not_gt hn, hj⟩
  rw [he] at hp
  cases hp

/- HOL4: ∀ffi_names.
    mmio_pcs_min_index ffi_names = SOME i ⇒
    i ≤ LENGTH ffi_names ∧ (∀j. j < i ⇒ ∃s. ffi_names❲j❳ = ExtCall s) ∧
    ∀j. i ≤ j ∧ j < LENGTH ffi_names ⇒ ∃op. ffi_names❲j❳ = SharedMem op -/
theorem mmio_pcs_min_index_is_SOME (i : Nat) (ffi_names : List ffiname) :
    mmio_pcs_min_index ffi_names = some i →
      i ≤ LENGTH ffi_names ∧
        (∀ (j : Nat), j < i → ∃ s, EL j ffi_names = ExtCall s) ∧
          ∀ (j : Nat), i ≤ j ∧ j < LENGTH ffi_names → ∃ op, EL j ffi_names = SharedMem op := by
  unfold mmio_pcs_min_index option_some
  split
  · rename_i h
    intro he
    cases he
    exact Classical.epsilon_spec h
  · simp

/- HOL4: mmio_pcs_min_index ffi_names = SOME i ∧ asm_fetch_aux pc code = SOME (LabAsm Install c l n) ∧
  no_install_or_no_share_mem code ffi_names ⇒
  i = LENGTH ffi_names -/
theorem no_share_mem_lemma (ffi_names : List ffiname) (i : Nat) (pc : Nat) (code : List sec) (c : Int) (l : List (word (Fin 8))) (n : Nat) :
    mmio_pcs_min_index ffi_names = some i ∧
        asm_fetch_aux pc code = some (LabAsm Install c l n) ∧ no_install_or_no_share_mem code ffi_names →
      i = LENGTH ffi_names := by
  rintro ⟨hm, hf, hn⟩
  obtain hs | hn := hn
  · have spec := mmio_pcs_min_index_is_SOME i ffi_names hm
    apply Classical.byContradiction
    intro hne
    have hlt : i < LENGTH ffi_names := by have := spec.1; omega
    obtain ⟨op, hop⟩ := spec.2.2 i ⟨Nat.le_refl _, hlt⟩
    have ev : ∀ (xs : List ffiname) (j : Nat), EVERY (fun x => ∃ s, x = ExtCall s) xs →
        j < xs.length → ∃ s, EL j xs = ExtCall s := by
      intro xs
      induction xs with
      | nil => simp
      | cons x xs ih =>
        intro j hh hj
        cases j
        · exact hh.1
        · exact ih _ hh.2 (by simpa using hj)
    obtain ⟨s, he⟩ := ev ffi_names i hs.2 hlt
    rw [hop] at he
    cases he
  · exact False.elim (hn pc c l n hf)

/- HOL4: ∀pc code. pc < num_pcs code ⇒ asm_fetch_aux pc (code ++ sec_list) = asm_fetch_aux pc code -/
theorem asm_fetch_aux_APPEND1 (sec_list : List sec) (pc : Nat) (code : List sec) :
    pc < num_pcs code → asm_fetch_aux pc (APPEND code sec_list) = asm_fetch_aux pc code := by
  induction code using num_pcs.induct generalizing pc with
  | case1 => simp [num_pcs]
  | case2 _ _ _ ih => simpa only [num_pcs, APPEND, List.cons_append, asm_fetch_aux] using ih pc
  | case3 k x xs md rest hx ih =>
    simpa only [num_pcs, APPEND, List.cons_append, asm_fetch_aux, hx, if_true] using ih pc
  | case4 k x xs md rest hx ih =>
    simp only [num_pcs, APPEND, List.cons_append, asm_fetch_aux, hx, if_false]
    intro h
    split
    · rfl
    · exact ih _ (by omega)

/- HOL4: ∀pc code. pc < num_pcs code ⇒ pos_val pc 0 (code ++ sec_list) = pos_val pc 0 code -/
theorem pos_val_APPEND1 (sec_list : List sec) (pc : Nat) (code : List sec) :
    pc < num_pcs code → pos_val pc 0 (APPEND code sec_list) = pos_val pc 0 code := by
  generalize (0 : Nat) = base
  induction code using num_pcs.induct generalizing pc base with
  | case1 => simp [num_pcs]
  | case2 _ _ _ ih =>
    simpa only [num_pcs, APPEND, List.cons_append, pos_val] using ih pc base
  | case3 k x xs md rest hx ih =>
    simp only [num_pcs, APPEND, List.cons_append, pos_val, hx, if_true]
    exact ih _ _
  | case4 k x xs md rest hx ih =>
    simp only [num_pcs, APPEND, List.cons_append, pos_val, hx, if_false]
    intro h
    split
    · rfl
    · exact ih _ _ (by omega)

/- HOL4: ∀code. asm_fetch_aux (pc + num_pcs code) (code ++ sec_list) = asm_fetch_aux pc sec_list -/
theorem asm_fetch_aux_APPEND2 (pc : Nat) (sec_list : List sec) (code : List sec) :
    asm_fetch_aux (pc + num_pcs code) (APPEND code sec_list) = asm_fetch_aux pc sec_list := by
  induction code using num_pcs.induct generalizing pc with
  | case1 => simp [num_pcs]
  | case2 _ _ _ ih => simpa only [num_pcs, APPEND, List.cons_append, asm_fetch_aux] using ih pc
  | case3 k x xs md rest hx ih =>
    simpa only [num_pcs, APPEND, List.cons_append, asm_fetch_aux, hx, if_true] using ih pc
  | case4 k x xs md rest hx ih =>
    simp only [num_pcs, APPEND, List.cons_append, asm_fetch_aux, hx, if_false]
    rw [if_neg (by omega)]
    rw [show pc + (1 + num_pcs (Section k xs md :: rest)) - 1 = pc + num_pcs (Section k xs md :: rest) by omega]
    exact ih pc

/- HOL4: ∀c labs ffis p code.
    all_enc_ok c labs ffis p code ⇒
    pos_val (pc + num_pcs code) 0 (code ++ sec_list) = LENGTH (prog_to_bytes code) + pos_val pc 0 sec_list -/
theorem pos_val_APPEND2 (pc : Nat) (sec_list : List sec) (c : asm_config) (labs : spt (spt Nat)) (ffis : List ffiname) (p : Nat) (code : List sec) :
    all_enc_ok c labs ffis p code →
      pos_val (pc + num_pcs code) 0 (APPEND code sec_list) = LENGTH (prog_to_bytes code) + pos_val pc 0 sec_list := by
  have shift (ls : List sec) (idx base : Nat) : pos_val idx base ls = base + pos_val idx 0 ls := by
    induction ls using num_pcs.induct generalizing idx base with
    | case1 => simp [pos_val]
    | case2 _ _ _ ih => rw [pos_val, pos_val]; exact ih _ _
    | case3 k x xs md rest hx ih =>
      simp only [pos_val, hx, if_true, Nat.zero_add]
      rw [ih idx (base + _), ih idx (line_length x), Nat.add_assoc]
    | case4 k x xs md rest hx ih =>
      simp only [pos_val, hx, if_false, Nat.zero_add]
      split
      · simp
      · rw [ih _ (base + _), ih _ (line_length x), Nat.add_assoc]
  induction code using num_pcs.induct generalizing pc p with
  | case1 => simp [num_pcs, prog_to_bytes, LENGTH]
  | case2 _ _ _ ih =>
    simp only [num_pcs, APPEND, List.cons_append, pos_val, all_enc_ok, prog_to_bytes]
    exact fun h => ih pc p h.2
  | case3 k x xs md rest hx ih =>
    intro h
    rw [all_enc_ok] at h
    have ht := ih pc _ h.2
    have hz : line_length x = 0 ∧ line_bytes x = [] := by
      cases x <;> simp [is_Label] at hx
      rw [line_ok] at h
      exact ⟨by simp [line_length, h.1.2], rfl⟩
    simpa only [APPEND, List.cons_append, num_pcs, pos_val, hx, if_true,
      prog_to_bytes, hz.1, hz.2, Nat.zero_add, List.nil_append] using ht
  | case4 k x xs md rest hx ih =>
    intro h
    rw [all_enc_ok] at h
    have ht := ih pc _ h.2
    simp only [APPEND, List.cons_append, num_pcs, pos_val, hx, if_false]
    rw [if_neg (by omega)]
    have hi : pc + (1 + num_pcs (Section k xs md :: rest)) - 1 =
        pc + num_pcs (Section k xs md :: rest) := by omega
    rw [hi, shift, Nat.zero_add, prog_to_bytes, LENGTH, List.length_append]
    simp only [APPEND, List.cons_append] at ht
    rw [ht]
    have len : line_length x = (line_bytes x).length := by
      cases x <;> first | rfl | exact False.elim (hx trivial)
    rw [len, LENGTH, Nat.add_assoc]

/- HOL4: ∀sec pos ffi_names info new_ffi_names new_info.
    get_shmem_info sec pos ffi_names info = (new_ffi_names,new_info) ⇒
    ∃l. new_ffi_names = ffi_names ++ l ∧ EVERY (λx. ∃op. x = SharedMem op) l -/
theorem get_shmem_info_MappedRead_or_MappedWrite (sec : List labLang.sec) (pos : Nat) (ffi_names : List ffiname) (info : List shmem_info_num) (new_ffi_names : List ffiname) (new_info : List shmem_info_num) :
    get_shmem_info sec pos ffi_names info = (new_ffi_names, new_info) →
      ∃ l, new_ffi_names = APPEND ffi_names l ∧ EVERY (fun x => ∃ op, x = SharedMem op) l := by
  induction sec using num_pcs.induct generalizing pos ffi_names info with
  | case1 =>
    simp only [get_shmem_info, Prod.mk.injEq]
    rintro ⟨rfl, rfl⟩
    exact ⟨[], by simp, trivial⟩
  | case2 _ _ _ ih => rw [get_shmem_info]; exact ih _ _ _
  | case3 k x xs md rest hx ih | case4 k x xs md rest hx ih =>
    cases x with
    | Label => rw [get_shmem_info]; exact ih _ _ _
    | LabAsm => rw [get_shmem_info]; exact ih _ _ _
    | Asm inst bs len =>
      cases inst with
      | Asmi => rw [get_shmem_info]; exact ih _ _ _
      | ShareMem m r a =>
        cases a
        simp only [get_shmem_info]
        intro h
        obtain ⟨l, hl, he⟩ := ih _ _ _ h
        exact ⟨SharedMem (get_memop_info m).1 :: l, by simpa [APPEND] using hl, ⟨_, rfl⟩, he⟩

/- HOL4: no_share_mem_inst code ∧ no_share_mem_inst secs ⇒ no_share_mem_inst (code ++ secs) -/
theorem no_share_mem_APPEND (code : List sec) (secs : List sec) :
    no_share_mem_inst code ∧ no_share_mem_inst secs → no_share_mem_inst (APPEND code secs) := by
  rintro ⟨hc, hs⟩ pc op re a inst len hf
  by_cases h : pc < num_pcs code
  · rw [asm_fetch_aux_APPEND1 secs pc code h] at hf
    exact hc pc op re a inst len hf
  · have he : pc = (pc - num_pcs code) + num_pcs code := by omega
    rw [he, asm_fetch_aux_APPEND2] at hf
    exact hs _ op re a inst len hf

/- HOL4: no_install (code ++ secs) ⇒ no_install code ∧ no_install secs -/
theorem no_install_APPEND_IMP (code : List sec) (secs : List sec) :
    no_install (APPEND code secs) → no_install code ∧ no_install secs := by
  intro h
  constructor
  · intro pc w bs len hf
    exact h pc w bs len (Aux.M17PartH.fetch_append hf secs)
  · intro pc w bs len hf
    apply h (pc + num_pcs code) w bs len
    rwa [asm_fetch_aux_APPEND2]

/- HOL4: code_similar code sec_list ∧ no_share_mem_inst code ⇒ no_share_mem_inst sec_list -/
theorem code_similar_IMP_both_no_share_mem (code : List sec) (sec_list : List sec) :
    code_similar code sec_list ∧ no_share_mem_inst code → no_share_mem_inst sec_list := by
  rintro ⟨hc, hn⟩ pc op re a bs len hf
  have ho := code_similar_IMP_asm_fetch_aux_line_similar pc code sec_list hc
  rw [hf] at ho
  cases he : asm_fetch_aux pc code with
  | none => simp [he, OPTREL] at ho
  | some x =>
    simp only [he, OPTREL] at ho
    cases x with
    | Label => exact ho.elim
    | LabAsm => exact ho.elim
    | Asm inst bs' len' =>
      simp only [line_similar] at ho
      subst inst
      exact hn pc op re a bs' len' he

/- HOL4: code_similar code sec_list ∧ no_install_or_no_share_mem code ffi_names ⇒ no_install_or_no_share_mem sec_list ffi_names -/
theorem code_similar_IMP_both_no_install_or_no_share_mem (code : List sec) (sec_list : List sec) (ffi_names : List ffiname) :
    code_similar code sec_list ∧ no_install_or_no_share_mem code ffi_names → no_install_or_no_share_mem sec_list ffi_names := by
  rintro ⟨hc, (hs | hn)⟩
  · exact Or.inl ⟨code_similar_IMP_both_no_share_mem _ _ ⟨hc, hs.1⟩, hs.2⟩
  · right
    intro pc w bs len hf
    have ho := code_similar_IMP_asm_fetch_aux_line_similar pc code sec_list hc
    rw [hf] at ho
    cases he : asm_fetch_aux pc code with
    | none => simp [he, OPTREL] at ho
    | some x =>
      simp only [he, OPTREL] at ho
      cases x with
      | Label => exact ho.elim
      | Asm => exact ho.elim
      | LabAsm inst w' bs' len' =>
        simp only [line_similar] at ho
        subst inst
        exact hn pc w' bs' len' he

/- HOL4: ∀code p ffi_names shmem_info.
    no_share_mem_inst code ⇒ get_shmem_info code p ffi_names shmem_info = (ffi_names,shmem_info) -/
theorem no_share_mem_IMP_get_shmem_info (code : List sec) (p : Nat) (ffi_names : List ffiname) (shmem_info : List shmem_info_num) :
    no_share_mem_inst code → get_shmem_info code p ffi_names shmem_info = (ffi_names, shmem_info) := by
  induction code using num_pcs.induct generalizing p with
  | case1 => simp [get_shmem_info]
  | case2 _ _ _ ih =>
    rw [get_shmem_info]
    intro h
    apply ih
    intro pc op re a inst len hf
    exact h pc op re a inst len (by rwa [asm_fetch_aux])
  | case3 k x xs md rest hx ih =>
    cases x <;> simp [is_Label] at hx
    rw [get_shmem_info]
    intro h
    apply ih
    intro pc op re a inst len hf
    exact h pc op re a inst len (by simpa [asm_fetch_aux, is_Label] using hf)
  | case4 k x xs md rest hx ih =>
    intro h
    have hn : no_share_mem_inst (Section k xs md :: rest) := by
      intro pc op re a inst len hf
      apply h (pc + 1) op re a inst len
      simpa only [asm_fetch_aux, hx, if_false, Nat.succ_ne_zero, Nat.succ_sub_one] using hf
    cases x with
    | Label => simp [is_Label] at hx
    | LabAsm => rw [get_shmem_info]; exact ih _ hn
    | Asm inst bs len =>
      cases inst with
      | Asmi => rw [get_shmem_info]; exact ih _ hn
      | ShareMem m r a => exact False.elim (h 0 m r a bs len (by simp [asm_fetch_aux, is_Label]))

/- HOL4: (∃s. x = SharedMem s) ⇔ ∀s. x ≠ ExtCall s -/
theorem Sh_not_Ext (x : ffiname) : (∃ s, x = SharedMem s) = ∀ (s : mlstring), ¬x = ExtCall s := by
  cases x <;> simp

/- HOL4: (∀s. x ≠ SharedMem s) ⇔ ∃s. x = ExtCall s -/
theorem not_Sh_Ext (x : ffiname) : (∀ (s : shmem_op), ¬x = SharedMem s) = ∃ s, x = ExtCall s := by
  cases x <;> simp

/- HOL4: ∀mc_conf mc2 ms1 s1 ms2 l.
    oracle_tie mc_conf ms1 s1 ∧
    (∀k. find_next_interference mc_conf s1.ffi (k + l) ms1 = find_next_interference mc2 s1.ffi k ms2) ∧
    mc2.target = mc_conf.target ∧ mc2.callee_saved_regs = mc_conf.callee_saved_regs ∧ mc2.ptr_reg = mc_conf.ptr_reg ⇒
    oracle_tie mc2 ms2 s1 -/
theorem oracle_tie_shift_gen {α β γ δ ffi : Type} (mc_conf : machine_config α β δ) (mc2 : machine_config α β δ) (ms1 : β) (s1 : state α γ ffi) (ms2 : β) (l : Nat) :
    oracle_tie mc_conf ms1 s1 ∧
        (∀ (k : Nat),
            find_next_interference mc_conf (state.ffi s1) (k + l) ms1 = find_next_interference mc2 (state.ffi s1) k ms2) ∧
          machine_config.target mc2 = machine_config.target mc_conf ∧
            machine_config.callee_saved_regs mc2 = machine_config.callee_saved_regs mc_conf ∧
              machine_config.ptr_reg mc2 = machine_config.ptr_reg mc_conf →
      oracle_tie mc2 ms2 s1 := by
  rintro ⟨⟨a, b, c, d⟩, hs, ht, hc, hp⟩
  have hn := targetProps.next_interference_shift _ _ l _ _ _ _ hs
  obtain ⟨a', b', c', d'⟩ := targetProps.constructed_oracles_EQ _ _ _ _ _ _
    ⟨hn, ht.symm, hc.symm, hp.symm⟩
  exact ⟨a.trans a', b.trans b', c.trans c', d.trans d'⟩

/- HOL4: ∀mc_conf mc2 ms1 s1 ms2 l t1 bytes.
    oracle_tie mc_conf ms1 s1 ∧
    (∀k. find_next_interference mc_conf s1.ffi (k + l) ms1 = find_next_interference mc2 s1.ffi k ms2) ∧
    mc2.target = mc_conf.target ∧ mc2.ptr_reg = mc_conf.ptr_reg ∧ mc2.len_reg = mc_conf.len_reg ∧
    mc2.install_interfer = mc_conf.install_interfer ∧ read_ffi_bytearray mc2 mc2.ptr_reg mc2.len_reg ms2 = SOME bytes ∧
    mc2.target.get_pc ms2 ∉ mc2.prog_addresses DIFF set mc2.ffi_entry_pcs ∧ mc2.target.get_pc ms2 ≠ mc2.halt_pc ∧
    mc2.target.get_pc ms2 = mc2.install_pc ⇒
    (λa. get_reg_value (s1.cc_regs 0 a) (t1.regs a) I) =
    (λa.
       if
         MEM a mc_conf.callee_saved_regs ∨ a = mc_conf.ptr_reg ∨ ¬(a < mc_conf.target.config.reg_count) ∨
         MEM a mc_conf.target.config.avoid_regs
       then
         t1.regs a
       else mc_conf.target.get_reg (mc_conf.install_interfer 0 (bytes,ms2)) a) ∧
    (λn. s1.cc_fp_regs 0 n) = (λn. mc_conf.target.get_fp_reg (mc_conf.install_interfer 0 (bytes,ms2)) n) -/
theorem oracle_tie_install_residues {α β γ δ ffi : Type} (mc_conf : machine_config α β δ) (mc2 : machine_config α β δ) (ms1 : β) (s1 : state α γ ffi) (ms2 : β) (l : Nat) (t1 : asm_state α) (bytes : List (word (Fin 8))) :
    oracle_tie mc_conf ms1 s1 ∧
        (∀ (k : Nat),
            find_next_interference mc_conf (state.ffi s1) (k + l) ms1 = find_next_interference mc2 (state.ffi s1) k ms2) ∧
          machine_config.target mc2 = machine_config.target mc_conf ∧
            machine_config.ptr_reg mc2 = machine_config.ptr_reg mc_conf ∧
              machine_config.len_reg mc2 = machine_config.len_reg mc_conf ∧
                machine_config.install_interfer mc2 = machine_config.install_interfer mc_conf ∧
                  read_ffi_bytearray mc2 (machine_config.ptr_reg mc2) (machine_config.len_reg mc2) ms2 = some bytes ∧
                    ¬IN (target.get_pc (machine_config.target mc2) ms2)
                          (DIFF (machine_config.prog_addresses mc2) (LIST_TO_SET (machine_config.ffi_entry_pcs mc2))) ∧
                      ¬target.get_pc (machine_config.target mc2) ms2 = machine_config.halt_pc mc2 ∧
                        target.get_pc (machine_config.target mc2) ms2 = machine_config.install_pc mc2 →
      ((fun a => get_reg_value (state.cc_regs s1 0 a) (asm_state.regs t1 a) I) = fun a =>
          if
              MEM a (machine_config.callee_saved_regs mc_conf) ∨
                a = machine_config.ptr_reg mc_conf ∨
                  ¬a < asm_config.reg_count (target.config (machine_config.target mc_conf)) ∨
                    MEM a (asm_config.avoid_regs (target.config (machine_config.target mc_conf))) then
            asm_state.regs t1 a
          else
            target.get_reg (machine_config.target mc_conf) (machine_config.install_interfer mc_conf 0 (bytes, ms2)) a) ∧
        (fun n => state.cc_fp_regs s1 0 n) = fun n =>
          target.get_fp_reg (machine_config.target mc_conf) (machine_config.install_interfer mc_conf 0 (bytes, ms2)) n := by
  rintro ⟨⟨_, _, hr, hf⟩, hs, _, _, _, hi, hb, hn, hh, hp⟩
  have h := (targetProps.next_interference_shift _ _ l _ _ _ _ hs).trans
    (targetProps.next_interference_install _ _ _ _ ⟨hn, hh, hp, hb⟩)
  rw [hi] at h
  have step := fun r => targetProps.constructed_oracles_cc_step _ _ _ _ _ _ _ _ r r 0
    (SharedMem .MappedRead) h
  constructor
  · funext a
    rw [hr, (step a).1]
    split <;> rfl
  · funext n
    rw [hf, (step n).2.1]

/- HOL4: ∀s1 res mc_conf s2 code2 labs t1 ms1.
    oracle_tie mc_conf ms1 s1 ∧ evaluate s1 = (res,s2) ∧ res ≠ Error ∧ encoder_correct mc_conf.target ∧
    state_rel (mc_conf,code2,labs,p) s1 t1 ms1 ⇒
    ∃k t2 ms2. evaluate mc_conf s1.ffi (s1.clock + k) ms1 = (res,ms2,s2.ffi) -/
theorem compile_correct {α β γ ffi state : Type} [Nonempty γ] (p : word α) (s1 : labSem.state α config ffi) (res : machine_result) (mc_conf : machine_config α state β) (s2 : labSem.state α config ffi) (code2 : List sec) (labs : spt (spt Nat)) (t1 : asm_state α) (ms1 : state) :
    oracle_tie mc_conf ms1 s1 ∧
        labSem.evaluate s1 = (res, s2) ∧
          ¬res = machine_result.Error ∧
            encoder_correct (machine_config.target mc_conf) ∧ state_rel (mc_conf, code2, labs, p) s1 t1 ms1 →
      ∃ (k : Nat),
        ∃ (t2 : γ),
          ∃ (ms2 : state),
            targetSem.evaluate mc_conf (labSem.state.ffi s1) (labSem.state.clock s1 + k) ms1 =
              (res, ms2, labSem.state.ffi s2) := by
  generalize hc : s1.clock = n
  induction n generalizing s1 mc_conf ms1 t1 code2 labs with
  | zero =>
    rintro ⟨_, hev, _⟩
    rw [labSem.evaluate, if_pos hc] at hev
    cases hev
    exact ⟨0, Classical.choice inferInstance, ms1, by rw [targetSem.evaluate, if_pos rfl]⟩
  | succ n ih =>
    rintro ⟨ho, hev, hn, he, hr⟩
    have original := hev
    have h := hr
    rw [state_rel] at h
    obtain ⟨ht, hdim, hd, hhalt, hinst, hptr, eptr, hlen, elen, hp2, ep2, hl2, el2, hlink,
      hm, hffi, hi, hcomp, hgood, heven, hp, hsub, hbytes, hext, eh, ei, hinter, hlabs, hfp, hregs,
      hmem, hspace, hprog, hpos, hbuf, hbound, hfree, hs, hf, hbe, hpc, halign, hlr, hbig, ha, henc,
      hall, hsec, hsim, hshare, hdom, hnames, hno⟩ := h
    rw [labSem.evaluate, if_neg (show s1.clock ≠ 0 by omega)] at hev
    have resume (u : labSem.state α config ffi) (t : asm_state α) (m : state) (l : Nat)
        (step : ∀ k, targetSem.evaluate mc_conf s1.ffi (k + l) ms1 =
            targetSem.evaluate (shift_interfer l mc_conf) s1.ffi k m ∧
          find_next_interference mc_conf s1.ffi (k + l) ms1 =
            find_next_interference (shift_interfer l mc_conf) s1.ffi k m ∧
          target_state_rel mc_conf.target t m ∧ l ≠ 0)
        (rel : target_state_rel mc_conf.target t m → state_rel (mc_conf, code2, labs, p) u t m)
        (unchanged : u.io_regs = s1.io_regs ∧ u.io_fp_regs = s1.io_fp_regs ∧
          u.cc_regs = s1.cc_regs ∧ u.cc_fp_regs = s1.cc_fp_regs ∧ u.ffi = s1.ffi)
        (clk : u.clock = n) (ev : labSem.evaluate u = (res, s2)) :
        ∃ (k : Nat) (_ : γ) (m' : state), targetSem.evaluate mc_conf s1.ffi (n + 1 + k) ms1 =
          (res, m', s2.ffi) := by
      have tied := oracle_tie_step mc_conf ms1 s1 l m u ⟨ho, fun k => (step k).2.1, unchanged⟩
      have related := state_rel_shift_interfer _ _ _ _ _ _ _ l (rel (step 0).2.2.1)
      obtain ⟨k, z, m', run⟩ := ih u _ _ _ _ _ clk ⟨tied, ev, hn, he, related⟩
      have ne := (step 0).2.2.2
      refine ⟨k + l - 1, z, m', ?_⟩
      rw [show n + 1 + (k + l - 1) = n + k + l by omega, (step _).1, ← unchanged.2.2.2.2]
      exact run
    have aligned_pc (j : Nat) : aligned t1.align (word_add p (n2w (pos_val j 0 code2))) := by
      apply Aux.M17PartH.add_aligned _ _ _ halign
      rw [ha]
      exact all_enc_ok_aligned_pos_val mc_conf labs code2 j _
        ⟨hall, fun h => has_odd_inst_alignment _ _ _ _ _ ⟨henc, hall, h⟩, he⟩
    have io_frame (st : ffi_state ffi) (call : evaluateProps.call_FFI_rel s1.ffi st)
        (j : Nat) (rs : Nat → word_loc α) (fs : Nat → word (Fin 64)) (mem : word α → word_loc α)
        (rt : Nat → word α) (mt : word α → word (Fin 8)) (m : state)
        (regs : ∀ r, word_loc_val p labs (rs r) = some (rt r))
        (mems : ∀ a, IN (byte_align a) s1.mem_domain → word_loc_val_byte p labs mem a s1.be = some (mt a))
        (prog : bytes_in_mem p (prog_to_bytes code2) mt t1.mem_domain s1.mem_domain)
        (buf : bytes_in_mem s1.code_buffer.position s1.code_buffer.buffer mt t1.mem_domain s1.mem_domain)
        (tr : target_state_rel mc_conf.target
            {t1 with regs := rt, fp_regs := fs, pc := word_add p (n2w (pos_val j 0 code2)), mem := mt} m) :
        state_rel ({mc_conf with ffi_interfer := shift_seq 1 mc_conf.ffi_interfer}, code2, labs, p)
          {s1 with regs := rs, fp_regs := fs, pc := j, clock := s1.clock - 1, ffi := st, mem := mem, io_regs := shift_seq 1 s1.io_regs, io_fp_regs := shift_seq 1 s1.io_fp_regs}
          {t1 with regs := rt, fp_regs := fs, pc := word_add p (n2w (pos_val j 0 code2)), mem := mt} m := by
      rw [state_rel]
      refine ⟨tr, hdim, hd, hhalt, hinst, hptr, eptr, hlen, elen, hp2, ep2, hl2, el2, hlink,
        hm, ?_, hi, hcomp, hgood, heven, hp, hsub, hbytes, hext, eh, ei, hinter, hlabs, fun _ => rfl, regs,
        fun a h => ⟨(hmem a h).1, (hmem a h).2.1, mems a h⟩, hspace, prog, hpos, buf, hbound, hfree, hs, hf,
        hbe, rfl, halign, hlr, hbig, ha, henc, hall, hsec, hsim, ⟨?_, hshare.2⟩, hdom, hnames, hno⟩
      · rintro x k i b t u v f g y ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
        exact hffi x (k + 1) i b t u v f g y ⟨h1, h2, h3, RTC.step _ _ _ call h4, h5, h6, h7, h8⟩
      · rintro x k i b t nb ad off r pc a f g y ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
        exact hshare.1 x (k + 1) i b t nb ad off r pc a f g y ⟨h1, h2, h3, RTC.step _ _ _ call h4, h5, h6, h7, h8⟩
    have regWord (r : Nat) (x : word α) (h : s1.regs r = Word x) : t1.regs r = x := by
      have e := hregs r
      simp only [h, word_loc_val, Option.some.injEq] at e
      exact e.symm
    have regLoc (r a b j : Nat) (h : s1.regs r = wordSem.Loc a b)
        (loc : loc_to_pc a b s1.code = some j) : t1.regs r = word_add p (n2w (pos_val j 0 code2)) := by
      have e := hregs r
      simp only [h, word_loc_val, hlabs _ _ _ loc, Option.some.injEq] at e
      exact e.symm
    have read (r l : Nat) (x y pc : word α) (m : state) (bs : List (word (Fin 8)))
        (tr : target_state_rel mc_conf.target (upd_pc pc t1) m)
        (pr : asm.reg_ok r mc_conf.target.config) (pl : asm.reg_ok l mc_conf.target.config)
        (rx : s1.regs r = Word x) (ly : s1.regs l = Word y)
        (rd : read_bytearray x (w2n y) (mem_load_byte_aux s1.mem s1.mem_domain s1.be) = some bs) :
        read_ffi_bytearray mc_conf r l m = some bs := by
      rw [Aux.M17PartH.byte_read _ _ _ tr hd _ _ pr pl]
      simp only [upd_pc, regWord _ _ rx, regWord _ _ ly]
      exact read_bytearray_state_rel _ _ _ _ _ _ _ _ _ _ ⟨hr, rd⟩
    have frame (j : Nat) (rs : Nat → word_loc α) (rt : Nat → word α) (m : state)
        (regs : ∀ r, word_loc_val p labs (rs r) = some (rt r))
        (tr : target_state_rel mc_conf.target
          {t1 with regs := rt, pc := word_add p (n2w (pos_val j 0 code2))} m) :
        state_rel (mc_conf, code2, labs, p) {s1 with regs := rs, pc := j, clock := n}
          {t1 with regs := rt, pc := word_add p (n2w (pos_val j 0 code2))} m := by
      rw [state_rel]
      exact ⟨tr, hdim, hd, hhalt, hinst, hptr, eptr, hlen, elen, hp2, ep2, hl2, el2, hlink,
        hm, hffi, hi, hcomp, hgood, heven, hp, hsub, hbytes, hext, eh, ei, hinter, hlabs, hfp, regs,
        hmem, hspace, hprog, hpos, hbuf, hbound, hfree, hs, hf, hbe, rfl, halign, hlr, hbig, ha, henc,
        hall, hsec, hsim, hshare, hdom, hnames, hno⟩
    have move (j : Nat) (inst : asm.asm) (bs : List (word (Fin 8)))
        (enc : enc_with_nop mc_conf.target.config.encode inst bs)
        (bm : bytes_in_memory t1.pc bs t1.mem t1.mem_domain)
        (ok : asm_ok inst mc_conf.target.config) (sep : ffi_entry_pcs_disjoint mc_conf t1 (LENGTH bs))
        (nocall : ∀ i, inst ≠ asm.Call i)
        (exec : asmSem.asm inst (word_add t1.pc (n2w (LENGTH bs))) t1 =
          upd_pc (word_add p (n2w (pos_val j 0 code2))) t1)
        (ev : labSem.evaluate (labSem.upd_pc j (dec_clock s1)) = (res, s2)) :
        ∃ (k : Nat) (_ : γ) (m' : state), targetSem.evaluate mc_conf s1.ffi (n + 1 + k) ms1 =
          (res, m', s2.ffi) := by
      obtain ⟨l, m, step⟩ := asm_step_IMP_evaluate_step_nop mc_conf t1 ms1 s1.ffi inst
        (upd_pc (word_add p (n2w (pos_val j 0 code2))) t1) bs
        ⟨he, hd, sep, hinter, bm, ⟨bm, enc, hlr, hbig, ha, exec, hf, ok⟩, exec.symm, ht, nocall⟩
      simp only [labSem.upd_pc, dec_clock, hc, Nat.succ_sub_one] at ev
      exact resume _ _ m l step (frame j _ _ _ hregs) ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl ev
    have dest (a b j : Nat) (h : loc_to_pc a b s1.code = some j) :
        word_add t1.pc (i2w (int_of_num (pos_val j 0 code2) - int_of_num (pos_val s1.pc 0 code2))) =
          word_add p (n2w (pos_val j 0 code2)) := by
      rw [hpc, Aux.M17PartH.offset]
    have jumpReg (r : Nat) (bs : List (word (Fin 8))) (len : Nat)
        (fetch : asm_fetch s1 = some (Asm (Asmi (JumpReg r)) bs len))
        (a b j : Nat) (reg : s1.regs r = wordSem.Loc a b) (loc : loc_to_pc a b s1.code = some j)
        (ev : labSem.evaluate (labSem.upd_pc j (dec_clock s1)) = (res, s2)) :
        ∃ (k : Nat) (_ : γ) (m' : state), targetSem.evaluate mc_conf s1.ffi (n + 1 + k) ms1 =
          (res, m', s2.ffi) := by
      obtain ⟨x, bi, ok, next, sim⟩ := IMP_bytes_in_memory s1.code code2 mc_conf labs _ s1.pc _ p
        t1.mem t1.mem_domain s1.mem_domain ⟨hsim, hall, fetch, hprog⟩
      cases x with
      | Label | LabAsm => exact False.elim sim
      | Asm inst bytes ln =>
        rw [line_similar] at sim
        subst inst
        rw [line_ok] at ok
        have val := hregs r
        simp only [reg, word_loc_val, hlabs _ _ _ loc, Option.some.injEq] at val
        have ali : aligned t1.align (read_reg r t1) := by rw [read_reg, ← val]; exact aligned_pc j
        have sep := IMP_ffi_entry_pcs_disjoint_Asm code2 labs _ (Asmi (JumpReg r)) bs len p bytes t1 s1 mc_conf
          ⟨hsim, hall, fetch, by simp, hdom, bi, next.trans (Nat.add_comm ..), hpc⟩
        have bm : bytes_in_memory t1.pc bytes t1.mem t1.mem_domain := by
          rw [hpc]
          exact bytes_in_mem_IMP_memory _ _ _ _ _ _ (by intros; rfl) bi
        refine move j (JumpReg r) bytes ok.1 bm ok.2.2 sep (by simp) ?_ ev
        have safe : asmSem.«assert» (aligned t1.align (read_reg r t1)) t1 = t1 := by
          simp [asmSem.«assert», ali]
        rw [asmSem.asm]
        rw [safe]
        exact congrArg (fun pc => upd_pc pc t1) val.symm
    cases fetch : asm_fetch s1 with
    | none => simp only [fetch, Prod.mk.injEq] at hev; exact (hn hev.1.symm).elim
    | some x =>
      rw [fetch] at hev
      cases x with
      | Label => exact (hn (congrArg Prod.fst hev).symm).elim
      | Asm instr bs len =>
        cases instr with
        | ShareMem op r a =>
          cases a with
          | Addr b off =>
            obtain ⟨bytes, fetched, enc, bm, bi, next, ok⟩ := IMP_bytes_in_memory_ShareMem s1 op r
              (Addr b off) bs len code2 mc_conf labs _ p t1 ⟨fetch, hsim, hall, hprog⟩
            obtain ⟨i, mmio, info⟩ := hm
            obtain ⟨q, qi, found, data⟩ := hdom.1 _ _ _ _ _ _ i ⟨fetched, mmio⟩
            have here : mc_conf.target.get_pc ms1 = word_add p (n2w (pos_val s1.pc 0 code2)) := ht.2.1.trans hpc
            rw [← here] at found bm
            have mem := misc.find_index_is_MEM _ _ _ _ found
            have outside : ¬IN (mc_conf.target.get_pc ms1)
                (DIFF mc_conf.prog_addresses (LIST_TO_SET mc_conf.ffi_entry_pcs)) := fun h => h.2 mem
            have qlen : q < LENGTH mc_conf.ffi_names := by
              rw [hnames]
              simpa using (misc.find_index_LESS_LENGTH _ _ _ _ found).2
            obtain ⟨noti, noth⟩ := ffi_entry_pcs_NOT_install_OR_halt_pc _ mc_conf q
              ⟨found, hshare.2 q i ⟨mmio, qlen, qi⟩⟩
            let pc := word_add p (n2w (pos_val (s1.pc + 1) 0 code2))
            let x := mc_conf.target.get_reg ms1 b
            let y := mc_conf.target.get_reg ms1 r
            let ad := word_add x (i2w off)
            rw [asm_ok, asm.inst_ok] at ok
            have valid := Aux.M17PartH.valid_code mc_conf ms1 op r (Addr b off) pc (by
              have full := bytes_in_memory_eq_mem t1 mc_conf ms1 _ _ ⟨ht.2.2.1, bm⟩
              rw [← hd] at full
              rw [enc_with_nop_thm] at enc
              obtain ⟨d, eq⟩ := enc
              rw [eq] at full
              exact Aux.M17PartH.bytes_prefix _ _ _ _ _ full)
            have src := Aux.M17PartH.shared_cases s1 op r b off bs len res s2 (by omega) fetch original hn
              hdim hdom.2.2.1 x y (fun w h => (ht.2.2.2.1 _ ok.2.1).trans (regWord _ _ h))
              (fun w h => (ht.2.2.2.1 _ ok.1).trans (regWord _ _ h))
            generalize eop : get_memop_info op = pair at valid src data
            obtain ⟨kind, nb⟩ := pair
            obtain ⟨el, look⟩ := data
            rw [← next] at look
            obtain ⟨al, domain, result⟩ := src
            rw [← hdom.2.2.2] at domain
            have aligned' : (if nb = n2w 0 then w2n ad % (dimindex α / 8) = 0 else True) := by
              split
              · exact al (by assumption)
              · trivial
            let post := fun out => mc_conf.ffi_interfer 0 (q, out, ms1)
            let mc' := {mc_conf with ffi_interfer := shift_seq 1 mc_conf.ffi_interfer}
            let payload := Aux.M17PartH.payload kind nb y ad
            have run (k : Nat) : targetSem.evaluate mc_conf s1.ffi (k + 1) ms1 =
                match call_FFI s1.ffi (SharedMem kind) [nb] payload with
                | .FFI_final f => (machine_result.Halt (.FFI_outcome f), ms1, s1.ffi)
                | .FFI_return st out => targetSem.evaluate mc' st k (post out) := by
              rw [targetSem.evaluate, if_neg (by omega), if_neg outside, if_neg noth, if_neg noti]
              unfold payload
              cases kind
              · have good := And.intro aligned' (And.intro domain (valid.1 rfl))
                simp only [found, el, look, Aux.M17PartH.payload, if_true]
                rw [if_pos good]
                simp only [ad, x]
                split <;> rename_i eq <;> rw [eq] <;> rfl
              · have good := And.intro aligned' (And.intro domain (valid.2 rfl))
                simp only [found, el, look, Aux.M17PartH.payload, reduceCtorEq, if_false]
                rw [if_pos good]
                simp only [ad, x, y, APPEND]
                split <;> rename_i eq <;> rw [eq] <;> rfl
            cases call : call_FFI s1.ffi (SharedMem kind) [nb] payload with
            | FFI_final f =>
              change (match call_FFI s1.ffi (SharedMem kind) [nb] payload with
                | .FFI_final v => (machine_result.Halt (.FFI_outcome v), s1) = (res, s2)
                | .FFI_return st d => labSem.evaluate (Aux.M17PartH.after_shared s1 kind r st d) = (res,s2)) at result
              rw [call] at result
              cases result
              refine ⟨0, Classical.choice inferInstance, ms1, ?_⟩
              rw [Nat.add_zero, run, call]
            | FFI_return st out =>
              change (match call_FFI s1.ffi (SharedMem kind) [nb] payload with
                | .FFI_final v => (machine_result.Halt (.FFI_outcome v), s1) = (res, s2)
                | .FFI_return st d => labSem.evaluate (Aux.M17PartH.after_shared s1 kind r st d) = (res,s2)) at result
              rw [call] at result
              let s := Aux.M17PartH.after_shared s1 kind r st out
              have nex := targetProps.next_interference_SharedMem mc_conf ms1 q kind nb b off r pc s1.ffi st out
                ⟨outside, noth, noti, found, el, look, al, domain,
                  fun eq => ⟨valid.1 eq, by rw [el]; subst kind; exact call⟩,
                  fun eq => ⟨valid.2 eq, by rw [el]; subst kind; exact call⟩⟩
              have tie : oracle_tie mc' (post out) s :=
                oracle_tie_ffi_next _ _ _ _ _ _ _ _ _ _ ⟨ho, nex, rfl, rfl, rfl, rfl, rfl⟩
              have tr : target_state_rel mc_conf.target (upd_pc (EL q mc_conf.ffi_entry_pcs) t1) ms1 := by
                obtain ⟨j, heq, _, he⟩ := misc.find_index_MEM _ _ 0 mem
                rw [found, Nat.zero_add, Option.some.injEq] at heq
                subst j
                rw [he, ht.2.1, upd_pc_with_pc]
                exact ht
              obtain ⟨op', el', sh⟩ := hshare.1 ms1 0 q out t1 nb b off r pc ad s1.ffi st i
                ⟨mmio, qi, qlen, RTC.refl _, look, hd, rfl, tr⟩
              rw [el, ffiname.SharedMem.injEq] at el'
              subst op'
              let regs := if kind = shmem_op.MappedRead then
                  fun a => if a = r then word_of_bytes False (n2w 0) out else t1.regs a
                else t1.regs
              let t := {t1 with regs := regs, pc := pc}
              have tr' : target_state_rel mc_conf.target t (post out) := by
                unfold t regs
                cases kind
                · exact sh ⟨aligned', domain, valid.1 rfl, call⟩
                · exact sh ⟨aligned', domain, valid.2 rfl, call⟩
              have rel : state_rel (mc', code2, labs, p) s t (post out) := by
                have eqfp : s1.fp_regs = t1.fp_regs := funext hfp
                have es : s = {s with fp_regs := t1.fp_regs} := by rw [← eqfp]; rfl
                rw [es]
                refine io_frame _ ⟨_,_,_,_,call⟩ (s1.pc + 1) s.regs t1.fp_regs s1.mem regs t1.mem (post out)
                  ?_ (fun a h => (hmem a h).2.2) hprog hbuf tr'
                intro a
                by_cases eq : a = r
                · subst a
                  cases kind
                  · simp [s, Aux.M17PartH.after_shared, regs, UPDATE, word_loc_val]
                  · exact hregs _
                · cases kind <;> simp [s, Aux.M17PartH.after_shared, regs, UPDATE, eq, Ne.symm eq, hregs]
              obtain ⟨k, γ', m', eq⟩ := ih s _ _ _ _ _ (by simp [s, Aux.M17PartH.after_shared, hc])
                ⟨tie, result, hn, he, rel⟩
              refine ⟨k, γ', m', ?_⟩
              rw [Nat.add_right_comm, run, call]
              exact eq
        | Asmi a =>
          cases a with
          | Inst i =>
            simp only at hev
            split at hev
            · exact (hn (congrArg Prod.fst hev).symm).elim
            rename_i hok
            obtain ⟨bs', hec, hbm, hbi, hnext, ok⟩ :=
              IMP_bytes_in_memory_Inst s1 code2 mc_conf labs _ p t1 i bs len ⟨hsim, hall, hprog, fetch⟩
            have sep := IMP_ffi_entry_pcs_disjoint_Asm code2 labs _ (Asmi (Inst i)) bs len p bs' t1 s1 mc_conf
              ⟨hsim, hall, fetch, by simp, hdom, hbi, hnext.trans (Nat.add_comm ..), hpc⟩
            let t := upd_pc (word_add t1.pc (n2w (LENGTH bs'))) (asmSem.inst i t1)
            have post := fun m => Inst_lemma i s1 mc_conf code2 labs p t1 ms1 bs' m ⟨hok, hr, hnext⟩
            have bm : bytes_in_memory t1.pc bs' t.mem t1.mem_domain := by
              rw [hpc]
              exact bytes_in_mem_IMP_memory _ _ _ _ _ _ (fun a ha => ((post ms1).2.1 a ha).symm) hbi
            rw [← hpc] at hbm
            obtain ⟨l, m, step⟩ := asm_step_IMP_evaluate_step_nop mc_conf t1 ms1 s1.ffi (Inst i) t bs'
              ⟨he, hd, sep, hinter, bm, ⟨hbm, hec, hlr, hbig, ha, rfl, (post ms1).1, ok⟩, rfl, ht, by simp⟩
            exact resume _ t m l step (post m).2.2 (Aux.M17PartH.asm_inst_oracles i s1)
              (by simp [inc_pc, dec_clock, labSem.asm_inst_clock, hc]) hev
          | JumpReg r =>
            simp only at hev
            split at hev
            · exact (hn (congrArg Prod.fst hev).symm).elim
            rename_i a b hreg
            split at hev
            · exact (hn (congrArg Prod.fst hev).symm).elim
            rename_i j hj
            exact jumpReg _ _ _ fetch _ _ _ hreg hj hev
          | _ => exact (hn (congrArg Prod.fst hev).symm).elim
      | LabAsm instr off bs len =>
        obtain ⟨x, bi, ok, next, sim⟩ := IMP_bytes_in_memory s1.code code2 mc_conf labs _ s1.pc _ p
          t1.mem t1.mem_domain s1.mem_domain ⟨hsim, hall, fetch, hprog⟩
        cases x with
        | Label | Asm => exact False.elim sim
        | LabAsm y o bytes ln =>
          rw [line_similar] at sim
          subst y
          have sep := IMP_ffi_entry_pcs_disjoint_LabAsm code2 labs _ instr off bs len p bytes t1 s1 mc_conf
            ⟨hsim, hall, fetch, hdom, bi, next.trans (Nat.add_comm ..), hpc⟩
          have bm : bytes_in_memory t1.pc bytes t1.mem t1.mem_domain := by
            rw [hpc]
            exact bytes_in_mem_IMP_memory _ _ _ _ _ _ (by intros; rfl) bi
          rw [line_bytes] at next
          have adv : word_add t1.pc (n2w (LENGTH bytes)) =
              word_add p (n2w (pos_val (s1.pc + 1) 0 code2)) := by
            rw [hpc, next, word_add_n2w_n2w]
          have special (d : Nat)
              (enc : enc_with_nop mc_conf.target.config.encode
                (asm.Jump (-int_of_num (pos_val s1.pc 0 code2 + d))) bytes)
              (legal : asm_ok (asm.Jump (-int_of_num (pos_val s1.pc 0 code2 + d))) mc_conf.target.config) :
              ∃ l m, ∀ k, targetSem.evaluate mc_conf s1.ffi (k + l) ms1 =
                targetSem.evaluate (shift_interfer l mc_conf) s1.ffi k m ∧
                find_next_interference mc_conf s1.ffi (k + l) ms1 =
                  find_next_interference (shift_interfer l mc_conf) s1.ffi k m ∧
                target_state_rel mc_conf.target (upd_pc (word_sub p (n2w d)) t1) m ∧ l ≠ 0 := by
            have ex : asmSem.asm (asm.Jump (-int_of_num (pos_val s1.pc 0 code2 + d)))
                (word_add t1.pc (n2w (LENGTH bytes))) t1 = upd_pc (word_sub p (n2w d)) t1 := by
              rw [asmSem.asm, asmSem.jump_to_offset]
              congr 1
              rw [hpc]
              exact Aux.M17PartH.back _ _ _
            exact asm_step_IMP_evaluate_step_nop mc_conf t1 ms1 s1.ffi _ _ bytes
              ⟨he, hd, sep, hinter, bm, ⟨bm, enc, hlr, hbig, ha, ex, hf, legal⟩, ex.symm, ht, by simp⟩
          cases instr with
          | Call => exact False.elim ok
          | Jump lab =>
            cases lab with
            | Lab a b =>
              simp only [labSem.get_pc_value] at hev
              split at hev
              · exact (hn (congrArg Prod.fst hev).symm).elim
              rename_i j loc
              simp only [line_ok, lab_to_target.get_label, hlabs _ _ _ loc, lab_to_target.lab_inst] at ok
              refine move j _ bytes ok.1 bm ok.2.2 sep (by simp) ?_ hev
              rw [asmSem.asm, asmSem.jump_to_offset]
              exact congrArg (fun pc => upd_pc pc t1) (dest _ _ _ loc)
          | JumpCmp cmp r ri lab =>
            cases lab with
            | Lab a b =>
              simp only [labSem.get_pc_value] at hev
              split at hev
              · exact (hn (congrArg Prod.fst hev).symm).elim
              rename_i v hv
              have eq := word_cmp_lemma _ _ _ _ _ _ _ _ _ _ _ ⟨hr, hv⟩
              split at hev
              · rename_i yes
                split at hev
                · exact (hn (congrArg Prod.fst hev).symm).elim
                rename_i j loc
                simp only [line_ok, lab_to_target.get_label, hlabs _ _ _ loc, lab_to_target.lab_inst] at ok
                refine move j _ bytes ok.1 bm ok.2.2 sep (by simp) ?_ hev
                rw [asmSem.asm, ← eq, if_pos yes, asmSem.jump_to_offset]
                exact congrArg (fun pc => upd_pc pc t1) (dest _ _ _ loc)
              · rename_i no
                simp only [line_ok, lab_to_target.get_label, lab_to_target.lab_inst] at ok
                split at ok
                · contradiction
                refine move (s1.pc + 1) _ bytes ok.1 bm ok.2.2 sep (by simp) ?_ hev
                rw [asmSem.asm, ← eq, if_neg no, adv]
          | LocValue r lab =>
            cases lab with
            | Lab a b =>
              simp only [labSem.get_pc_value] at hev
              cases loc : loc_to_pc a b s1.code with
              | none => simp [loc] at hev; exact (hn hev.1.symm).elim
              | some j =>
                simp only [loc, reduceCtorEq, if_false, labSem.upd_reg, labSem.lab_to_loc, inc_pc,
                  dec_clock, hc, Nat.succ_sub_one] at hev
                simp only [line_ok, lab_to_target.get_label, hlabs _ _ _ loc, lab_to_target.lab_inst] at ok
                let v := word_add p (n2w (pos_val j 0 code2))
                let t := upd_pc (word_add p (n2w (pos_val (s1.pc + 1) 0 code2))) (asmSem.upd_reg r v t1)
                have ex : asmSem.asm (asm.Loc r (int_of_num (pos_val j 0 code2) - int_of_num (pos_val s1.pc 0 code2)))
                    (word_add t1.pc (n2w (LENGTH bytes))) t1 = t := by
                  rw [asmSem.asm, adv]
                  exact congrArg (fun w => upd_pc _ (asmSem.upd_reg r w t1)) (dest _ _ _ loc)
                obtain ⟨l, m, step⟩ := asm_step_IMP_evaluate_step_nop mc_conf t1 ms1 s1.ffi _ t bytes
                  ⟨he, hd, sep, hinter, bm, ⟨bm, ok.1, hlr, hbig, ha, ex, hf, ok.2.2⟩, ex.symm, ht, by simp⟩
                have regs : ∀ i, word_loc_val p labs (UPDATE r (wordSem.Loc a b) s1.regs i) =
                    some ((asmSem.upd_reg r v t1).regs i) := by
                  intro i
                  by_cases eq : r = i
                  · subst i
                    simp [UPDATE, asmSem.upd_reg, word_loc_val, hlabs _ _ _ loc, v]
                  · simp [UPDATE, asmSem.upd_reg, eq, hregs]
                exact resume _ t m l step (frame _ _ _ _ regs) ⟨rfl,rfl,rfl,rfl,rfl⟩ rfl hev
          | Halt =>
            rw [line_ok] at ok
            obtain ⟨l, m, step⟩ := special ffi_offset ok.1 ok.2.2
            have tr := (step 0).2.2.1
            have here : mc_conf.target.get_pc m = mc_conf.halt_pc := tr.2.1.trans eh
            have reg := tr.2.2.2.1 s1.ptr_reg hptr
            simp only [upd_pc] at reg
            simp only at hev
            split at hev
            · rename_i w hw
              have val := hregs s1.ptr_reg
              simp only [hw, word_loc_val, Option.some.injEq] at val
              refine ⟨l, Classical.choice inferInstance, m, ?_⟩
              rw [Nat.add_assoc, Nat.add_comm 1, ← Nat.add_assoc, Nat.add_right_comm, (step _).1]
              have outside : ¬ IN mc_conf.halt_pc (DIFF mc_conf.prog_addresses (LIST_TO_SET mc_conf.ffi_entry_pcs)) :=
                fun h => hhalt h.1
              rw [targetSem.evaluate, if_neg (by omega)]
              simp only [shift_interfer, here, outside, if_false, if_true, eptr, reg, ← val]
              split at hev <;> rename_i h <;> cases hev <;> simp [h]
            · exact (hn (congrArg Prod.fst hev).symm).elim
          | Install =>
            obtain ⟨u,v,w,a,b,j,buf,cfg,k,ls,md,rest,cfg',ru,rv,rw',rl,loc,rd,empty,pos,space,
              oracle,comp,nextcfg,ev⟩ := Aux.M17PartH.install_cases _ _ _ _ _ _ (by omega) fetch original hn
            have no := code_similar_IMP_both_no_install_or_no_share_mem _ _ _
              ⟨code_similar_sym _ _ hsim, hno⟩
            obtain ⟨i, mmio, im⟩ := hm
            have full := no_share_mem_lemma _ _ _ _ _ _ _ ⟨mmio, fetch, no⟩
            subst i
            obtain ⟨ns, names⟩ : no_share_mem_inst code2 ∧
                EVERY (fun x => ∃ str, x = ExtCall str) mc_conf.ffi_names := by
              rcases no with h | h
              · exact ⟨code_similar_IMP_both_no_share_mem _ _ ⟨hsim, h.1⟩, h.2⟩
              · exact (h _ _ _ _ fetch).elim
            have good := hgood ns 0
            rw [oracle] at good
            obtain ⟨⟨g1,g2,g3,g4,g5,g6,g7⟩, noNew, first⟩ := good
            obtain ⟨labs0, pos0, names0⟩ := first rfl
            let prog := Section k ls md :: rest
            let size := LENGTH (prog_to_bytes code2)
            change s1.compile cfg prog = some (buf, cfg') at comp
            rw [hcomp, compile_lab, names0] at comp
            simp only at comp
            split at comp
            case isFalse => contradiction
            rename_i sub
            split at comp
            case h_2 => contradiction
            rename_i extra labs' rm
            rw [labs0, pos0] at rm
            rw [labs0] at g5 g6
            have opt : ∀ l1 l2, OPTION_ALL EVEN (lab_lookup l1 l2 labs) := by
              intro l1 l2
              cases hx : lab_lookup l1 l2 labs with
              | none => trivial
              | some x => exact heven l1 l2 x hx
            obtain ⟨enc', sim', _, even', mono, lookup⟩ := remove_labels_thm _ _ _ _ _ _ _ _
              ⟨rm, henc, g1,g2,g3,g4,g5,g6,g7,hbytes,opt⟩
            have ns' := code_similar_IMP_both_no_share_mem _ _ ⟨sim', noNew⟩
            simp only [no_share_mem_IMP_get_shmem_info _ _ _ _ ns', Option.some.injEq, Prod.mk.injEq, List.append_nil] at comp
            obtain ⟨bufeq, cfgeq⟩ := comp
            subst buf
            let more := LENGTH (prog_to_bytes extra)
            let code := APPEND code2 extra
            let source := APPEND s1.code prog
            have length : LENGTH (prog_to_bytes code) = size + more := by
              rw [prog_to_bytes_APPEND, LENGTH, APPEND, List.length_append]
            have enc0 := hall
            simp only [mmio, THE, LENGTH, TAKE, List.take_length] at enc0
            have encAll : all_enc_ok mc_conf.target.config labs' mc_conf.ffi_names 0 code := by
              apply all_enc_ok_append
              exact ⟨all_enc_ok_labs_mono _ _ _ _ _ _ ⟨mono, enc0⟩, by rw [Nat.zero_add]; exact enc'⟩
            have sec0 := code_similar_sec_labels_ok _ _ ⟨hsec, code_similar_sym _ _ hsim⟩
            have simAll := code_similar_append _ _ _ _ ⟨hsim, sim'⟩
            have secAll : EVERY sec_labels_ok source := Aux.M17PartH.all_append sec0 g2
            have sum : ∀ c : List sec, SUM (MAP ((fun xs => LENGTH (FILTER ((fun x => ¬x) ∘ is_Label) xs)) ∘
                Section_lines) c) = num_pcs c := by
              intro c
              induction c using num_pcs.induct with
              | case1 => simp [num_pcs, MAP, SUM]
              | case2 _ _ _ ih =>
                simpa only [MAP, List.map_cons, Function.comp_apply, Section_lines, FILTER, LENGTH,
                  List.length_nil, SUM, Nat.zero_add, num_pcs] using ih
              | case3 k x xs md rest hx ih | case4 k x xs md rest hx ih =>
                simp only [MAP, List.map_cons, Function.comp_apply, Section_lines, FILTER, hx, not_true_eq_false,
                  not_false_eq_true, if_false, if_true, LENGTH, List.length_cons, SUM, num_pcs] at ih ⊢
                omega
            have sumEq := (congrArg SUM (code_similar_len_no_lab _ _ hsim)).trans (sum _)
            have keep (l1 l2 x : Nat) (old : loc_to_pc l1 l2 s1.code = some x) :
                pos_val x 0 code = pos_val x 0 code2 := by
              have bound := loc_to_pc_bound _ _ _ _ ⟨sec0, old⟩
              rw [sumEq] at bound
              by_cases lt : x < num_pcs code2
              · exact pos_val_APPEND1 _ _ _ lt
              have eq : x = num_pcs code2 := by omega
              rw [eq, pos_val_num_pcs _ _ _ _ _ _ enc0]
              have hx := pos_val_APPEND2 0 extra _ _ _ _ _ enc0
              rw [Nat.zero_add, pos_val_0_aux _ _ _ _ _ _ enc', Nat.add_zero] at hx
              simpa only [Nat.zero_add] using hx
            have labels : ∀ l1 l2 x, loc_to_pc l1 l2 source = some x →
                lab_lookup l1 l2 labs' = some (pos_val x 0 code) := by
              intro l1 l2 x h
              rw [loc_to_pc_append _ _ _ _ () () () () secAll, sumEq] at h
              cases e : loc_to_pc l1 l2 s1.code with
              | some y =>
                rw [e] at h
                cases h
                rw [keep _ _ _ e]
                exact mono _ _ _ (hlabs _ _ _ e)
              | none =>
                rw [e] at h
                cases e' : loc_to_pc l1 l2 prog with
                | none => rw [e'] at h; contradiction
                | some y =>
                  rw [e'] at h
                  cases h
                  rw [pos_val_APPEND2 _ _ _ _ _ _ _ enc0, pos_val_acc_0]
                  exact lookup _ _ _ e'
            have start : lab_lookup k 0 labs' = some size := by
              have entry : loc_to_pc k 0 prog = some 0 := by unfold prog; rw [loc_to_pc.eq_def]; simp
              have eq := lookup _ _ _ entry
              rwa [pos_val_0_aux _ _ _ _ _ _ enc'] at eq
            have goodNext : (s1.compile_oracle 1).1.labels = labs' ∧
                (s1.compile_oracle 1).1.pos = LENGTH (prog_to_bytes code) ∧
                (s1.compile_oracle 1).1.ffi_names = some mc_conf.ffi_names := by
              rw [nextcfg, ← cfgeq, length]
              simp [pos0, size, more, LENGTH, Nat.add_comm]
            have lenEq : more = w2n v := misc.read_bytearray_LENGTH _ _ _ _ rd
            have vEq : v = n2w more := by
              rw [lenEq]
              apply BitVec.eq_of_toNat_eq
              simp only [w2n, n2w, BitVec.toNat_ofNat, Nat.mod_eq_of_lt v.isLt]
            have wEq : w = word_add p (n2w size) := pos.symm.trans hpos
            simp only [empty, LENGTH, List.length_nil, Nat.zero_add, Nat.add_zero] at hbound hspace hfree
            change more ≤ s1.code_buffer.space_left at space
            change size + s1.code_buffer.space_left < dimword α at hbound
            have nsAll := no_share_mem_APPEND _ _ ⟨ns, ns'⟩
            have dom : share_mem_domain_code_rel mc_conf p code s1.shared_mem_domain := by
              refine ⟨fun pc op re addr inst len _ h => (nsAll pc op re addr inst len h.1).elim,
                ?_, hdom.2.2⟩
              rintro pc x ⟨fetch', other⟩
              by_cases lt : pc < num_pcs code2
              · rw [asm_fetch_aux_APPEND1 _ _ _ lt] at fetch'
                rw [pos_val_APPEND1 _ _ _ lt]
                exact hdom.2.1 _ _ ⟨fetch', other⟩
              obtain ⟨j, rfl⟩ : ∃ j, pc = j + num_pcs code2 := ⟨pc - num_pcs code2, by omega⟩
              rw [asm_fetch_aux_APPEND2] at fetch'
              rw [pos_val_APPEND2 _ _ _ _ _ _ _ enc0]
              have suc := asm_fetch_aux_pos_val_SUC _ _ _ _ _ 0 _ _ ⟨enc', fetch'⟩
              have bound := pos_val_bound (j + 1) 0 _ _ _ _ _ enc'
              change _ ≤ 0 + more at bound
              apply funext
              intro addr
              apply propext
              refine ⟨?_, fun h => False.elim h⟩
              rintro ⟨mem, a, eq⟩
              obtain ⟨rfl, h⟩ := Prod.mk.inj eq
              have la : a < LENGTH (line_bytes x) := h.mp trivial
              have non := hfree (a + pos_val j 0 extra) (by omega)
              rw [hpos, word_add_n2w_n2w] at non
              rw [word_add_n2w_n2w, show a + (size + pos_val j 0 extra) = size + (a + pos_val j 0 extra) by omega] at mem
              exact non mem
            rw [line_ok] at ok
            obtain ⟨l, m, step⟩ := special (2 * ffi_offset) ok.1 ok.2.2
            have tr := (step 0).2.2.1
            have here : mc_conf.target.get_pc m = mc_conf.install_pc := tr.2.1.trans ei
            have outside : ¬ IN (mc_conf.target.get_pc m)
                (DIFF mc_conf.prog_addresses (LIST_TO_SET mc_conf.ffi_entry_pcs)) :=
              fun h => hinst (here ▸ h.1)
            have nothalt : mc_conf.target.get_pc m ≠ mc_conf.halt_pc := by
              rw [here, ← ei, ← eh]
              intro eq
              have bounds : 2 * ffi_offset < dimword α := by
                rcases hdim with dim | dim <;> rw [dimword, dim] <;> decide
              apply word_add_n2w_NEQ (word_sub p (n2w (2 * ffi_offset))) (2 * ffi_offset) ffi_offset
                ⟨bounds, by unfold ffi_offset at bounds ⊢; omega, by decide⟩
              unfold word_add
              rw [show word_sub p (n2w (2 * ffi_offset)) + n2w (2 * ffi_offset) = p from BitVec.sub_add_cancel _ _,
                eq]
              exact (BitVec.sub_add_cancel _ _).symm
            have readBuf : read_ffi_bytearray mc_conf mc_conf.ptr_reg mc_conf.len_reg m =
                some (prog_to_bytes extra) := by
              rw [eptr, elen]
              exact read _ _ _ _ _ _ _ tr hptr hlen ru rv rd
            let data := prog_to_bytes extra
            let post := mc_conf.install_interfer 0 (data, m)
            let mc' := {mc_conf with install_interfer := shift_seq 1 mc_conf.install_interfer}
            let s := Aux.M17PartH.after_install s1 k j prog w v
            have nex := (targetProps.next_interference_shift _ _ _ _ _ _ _
              (fun k => (step k).2.1)).trans
              (targetProps.next_interference_install (shift_interfer l mc_conf) m data s1.ffi
                ⟨outside, nothalt, here, readBuf⟩)
            have tie : oracle_tie (shift_interfer l mc') post s :=
              oracle_tie_install_next _ _ _ _ _ _ _ _ _ ⟨ho, nex, rfl, rfl, rfl, rfl, rfl⟩
            obtain ⟨regsEq, fpEq⟩ := oracle_tie_install_residues mc_conf (shift_interfer l mc_conf) ms1 s1 m l t1 data
              ⟨ho, fun k => (step k).2.1, rfl, rfl, rfl, rfl, readBuf, outside, nothalt, here⟩
            have link := regLoc _ _ _ _ rl loc
            have aligned : aligned mc_conf.target.config.code_alignment (t1.regs s1.link_reg) := by
              rw [link, ← ha]
              exact aligned_pc _
            have tr' := hi m t1 0 data ⟨hd, readBuf, space, tr, aligned⟩
            let regs := UPDATE s1.ptr_reg (t1.regs s1.ptr2_reg)
              (fun r => get_reg_value (s1.cc_regs 0 r) (t1.regs r) I)
            let mem' := asm_write_bytearray w data t1.mem
            let t := {t1 with regs := regs, fp_regs := s1.cc_fp_regs 0, mem := mem', pc := t1.regs s1.link_reg}
            have tr'' : target_state_rel mc_conf.target t post := by
              change s1.cc_fp_regs 0 = _ at fpEq
              have alt : regs = fun a =>
                  if MEM a mc_conf.callee_saved_regs ∨ a = s1.ptr_reg ∨ ¬a < mc_conf.target.config.reg_count ∨
                      IN a (LIST_TO_SET mc_conf.target.config.avoid_regs) then
                    if a = s1.ptr_reg then t1.regs s1.ptr2_reg else t1.regs a
                  else mc_conf.target.get_reg post a := by
                unfold regs
                rw [regsEq, eptr, UPDATE_COND_SELF]
                funext r
                by_cases h : MEM r mc_conf.callee_saved_regs ∨ r = s1.ptr_reg ∨
                    ¬r < mc_conf.target.config.reg_count ∨ MEM r mc_conf.target.config.avoid_regs
                · rw [if_pos h]
                  symm
                  split <;> first | rfl | contradiction
                · rw [if_neg h]
                  symm
                  split <;> first | rfl | contradiction
              unfold t mem'
              rw [alt, fpEq, ← regWord _ _ rw']
              exact tr'
            have locReg : ∀ r, word_loc_val p labs' (s.regs r) = some (t.regs r) := by
              intro r
              change word_loc_val p labs' (UPDATE s1.ptr_reg (wordSem.Loc k 0)
                (fun a => get_reg_value (s1.cc_regs 0 a) (s1.regs a) Word) r) = some (regs r)
              unfold regs UPDATE
              split
              · rw [regWord _ _ rw', wEq, word_loc_val, start]
              · dsimp only
                cases hcc : s1.cc_regs 0 r with
                | some v => rfl
                | none =>
                  change word_loc_val p labs' (s1.regs r) = some (t1.regs r)
                  have he := hregs r
                  cases hsr : s1.regs r with
                  | Word => rw [hsr] at he; exact he
                  | Loc a b =>
                    rw [hsr, word_loc_val] at he
                    split at he
                    · contradiction
                    rename_i x hx
                    rw [word_loc_val, mono _ _ _ hx]
                    exact he
            have hspace' (n : Nat) (hn : n < s1.code_buffer.space_left) :
                IN (word_add w (n2w n)) t1.mem_domain ∧ ¬ IN (word_add w (n2w n)) s1.mem_domain := by
              rw [← pos]
              exact hspace _ hn
            have memRel : ∀ a, IN (byte_align a) s1.mem_domain →
                IN a t1.mem_domain ∧ IN a s1.mem_domain ∧
                  word_loc_val_byte p labs' s1.mem a s1.be = some (mem' a) := by
              intro x h
              obtain ⟨h1,h2,h3⟩ := hmem x h
              refine ⟨h1,h2,?_⟩
              have keepMem : mem' x = t1.mem x := by
                apply misc.asm_write_bytearray_unchanged_alt
                refine ⟨rfl, ?_⟩
                rintro ⟨idx, rfl, hib⟩
                exact (hspace' idx (Nat.lt_of_lt_of_le hib space)).2 h2
              rw [keepMem]
              exact word_loc_val_byte_labs_mono _ _ _ _ _ _ _ ⟨mono, h3⟩
            have newProg : bytes_in_mem p (prog_to_bytes code) mem' t1.mem_domain s1.mem_domain := by
              unfold mem' data
              rw [prog_to_bytes_APPEND, wEq]
              apply bytes_in_mem_APPEND_asm_write_bytearray
              refine ⟨show size + more < dimword α by omega, hprog, ?_⟩
              intro idx hi
              rw [← word_add_n2w_n2w, ← wEq]
              exact hspace' idx (Nat.lt_of_lt_of_le hi space)
            have pcEq : t.pc = word_add p (n2w (pos_val s.pc 0 code)) := by
              change t1.regs s1.link_reg = word_add p (n2w (pos_val j 0 code))
              rw [link, keep _ _ _ loc]
            have startNext : s.code_buffer.position = word_add p (n2w (LENGTH (prog_to_bytes code))) := by
              change word_add w v = _
              rw [vEq, wEq, word_add_n2w_n2w, length]
            have advBuf (idx : Nat) : word_add s.code_buffer.position (n2w idx) =
                word_add w (n2w (more + idx)) := by
              change word_add (word_add w v) _ = _
              rw [vEq, word_add_n2w_n2w]
            have left : s.code_buffer.space_left = s1.code_buffer.space_left - more := by
              change s1.code_buffer.space_left - w2n v = _
              rw [lenEq]
            have oldFree (idx : Nat) (hlt : idx < s1.code_buffer.space_left) :
                ¬IN (word_add w (n2w idx)) (LIST_TO_SET mc_conf.ffi_entry_pcs) := by
              rw [← pos]
              exact hfree _ hlt
            have rel : state_rel (mc', code, labs', p) s t post := by
              rw [state_rel]
              refine ⟨tr'', hdim, hd, hhalt, hinst, hptr, eptr, hlen, elen, hp2, ep2, hl2, el2, hlink,
                ⟨_,mmio,im⟩, hffi, ?_, hcomp, ?_, even', hp, ?_, ?_, hext, eh, ei, hinter, labels,
                fun r => rfl, locReg, memRel, ?_, newProg, startNext, ?_, ?_, ?_, hs, hf,
                hbe, pcEq, halign, hlr, hbig, ha, henc, ?_, code_similar_sec_labels_ok _ _ ⟨secAll, simAll⟩,
                simAll, hshare, dom, hnames, Or.inl ⟨nsAll, names⟩⟩
              · rintro m2 t2 k2 bs2 ⟨d1, d2, d3, d4, d5⟩
                rw [left] at d3
                exact hi m2 t2 (k2 + 1) bs2 ⟨d1, d2, by omega, d4, d5⟩
              · intro _ idx
                have g := hgood ns (idx + 1)
                simp only [s, Aux.M17PartH.after_install, shift_seq, mc']
                exact ⟨g.1, g.2.1, fun eq => by subst idx; exact goodNext⟩
              · change list_subset (FILTER _ (find_ffi_names (APPEND s1.code prog))) mc_conf.ffi_names
                rw [find_ffi_names_append]
                exact Aux.M17PartH.subset_union _ _ _ hsub sub
              · exact all_enc_ok_prog_to_bytes_EVEN _ () _ _ _ _ ⟨by simp [EVEN], encAll⟩
              · intro idx lt
                rw [left] at lt
                change IN (word_add s.code_buffer.position (n2w (0 + idx))) t1.mem_domain ∧
                  ¬ IN (word_add s.code_buffer.position (n2w (0 + idx))) s1.mem_domain
                rw [Nat.zero_add, advBuf]
                exact hspace' _ (by omega)
              · exact True.intro
              · rw [length, left]
                change size + more + 0 + (s1.code_buffer.space_left - more) < dimword α
                omega
              · intro idx lt
                change idx < 0 + s.code_buffer.space_left at lt
                rw [left] at lt
                rw [advBuf]
                exact oldFree _ (by omega)
              · simp only [mc',mmio,THE,TAKE,LENGTH,List.take_length]
                exact encAll
            obtain ⟨d, γ', m', run⟩ := ih s _ _ _ _ _ (by simp [s, Aux.M17PartH.after_install, hc])
              ⟨tie, ev, hn, he, state_rel_shift_interfer _ _ _ _ _ _ _ l rel⟩
            refine ⟨d + l, γ', m', ?_⟩
            rw [show n + 1 + (d + l) = n + d + 1 + l by omega, (step _).1, targetSem.evaluate, if_neg (by omega)]
            simp only [shift_interfer, outside, nothalt, if_false]
            rw [if_pos here]
            simp only [read_ffi_bytearray_with_next_interfer,
              readBuf, targetSem.apply_oracle, Nat.succ_sub_one]
            exact run
          | CallFFI name =>
            obtain ⟨u, v, w, z, a, b, j, xs, ys, ru, rv, rw', rz, rl, loc, rx, ry, outcome⟩ :=
              Aux.M17PartH.ext_cases _ _ _ _ _ _ _ (by omega) fetch original hn
            obtain ⟨i, mmio, info⟩ := hm
            obtain ⟨idx, ix⟩ := has_io_name_find_index _ _ (IMP_has_io_name s1 _ _ _ _ fetch)
            have mem := Aux.M17PartH.subset_ext name _ _ hsub (misc.find_index_is_MEM _ _ _ _ ix)
            let q := get_ffi_index mc_conf.ffi_names (ExtCall name)
            have qi : q < i := ffi_name_NOT_Mapped _ _ _ ⟨mmio, ⟨name, rfl⟩, mem⟩
            have ext := hext _ _ ⟨mem, mmio, qi⟩
            have look : ALOOKUP mc_conf.mmio_info q = none := by
              have e := info q
              rw [if_neg (fun h => Nat.not_le_of_lt qi h.1)] at e
              exact e
            have el : EL q mc_conf.ffi_names = ExtCall name := EL_get_ffi_index_MEM _ _ mem
            simp only [line_ok, mmio, THE, Aux.M17PartH.prefix_index _ _ _ mem qi] at ok
            obtain ⟨l, m, step⟩ := special ((3 + q) * ffi_offset) ok.1 ok.2.2
            have tr := (step 0).2.2.1
            have here : mc_conf.target.get_pc m = word_sub p (n2w ((3 + q) * ffi_offset)) := tr.2.1
            obtain ⟨_, outside, nothalt, notinst, found⟩ := ext
            have out : ¬IN (mc_conf.target.get_pc m) (DIFF mc_conf.prog_addresses
                (LIST_TO_SET mc_conf.ffi_entry_pcs)) := fun h => outside (here ▸ h.1)
            rw [← here] at nothalt notinst found
            change find_index (mc_conf.target.get_pc m) mc_conf.ffi_entry_pcs 0 = some q at found
            have reads : read_ffi_bytearrays mc_conf m = (some xs, some ys) := by
              rw [read_ffi_bytearrays, eptr, elen, ep2, el2,
                read _ _ _ _ _ _ _ tr hptr hlen rv ru rx, read _ _ _ _ _ _ _ tr hp2 hl2 rz rw' ry]
            let post := fun out => mc_conf.ffi_interfer 0 (q, out, m)
            let mc' := {mc_conf with ffi_interfer := shift_seq 1 mc_conf.ffi_interfer}
            have run (k : Nat) : targetSem.evaluate mc_conf s1.ffi (k + 1 + l) ms1 =
                match call_FFI s1.ffi (ExtCall name) xs ys with
                | .FFI_final f => (machine_result.Halt (.FFI_outcome f), m, s1.ffi)
                | .FFI_return st data => targetSem.evaluate (shift_interfer l mc') st k (post data) := by
              rw [(step _).1, targetSem.evaluate, if_neg (by omega)]
              simp only [shift_interfer, out, nothalt, notinst, if_false, found, el, look,
                read_ffi_bytearrays_with_next_interfer, reads, targetSem.apply_oracle, Nat.succ_sub_one]
              cases call_FFI s1.ffi (ExtCall name) xs ys <;> rfl
            cases call : call_FFI s1.ffi (ExtCall name) xs ys with
            | FFI_final f =>
              rw [call] at outcome
              cases outcome
              refine ⟨l, Classical.choice inferInstance, m, ?_⟩
              rw [run, call]
            | FFI_return st data =>
              rw [call] at outcome
              let s := Aux.M17PartH.after_call s1 name z j st data
              have nex := (targetProps.next_interference_shift _ _ _ _ _ _ _
                (fun k => (step k).2.1)).trans
                (targetProps.next_interference_ExtCall (shift_interfer l mc_conf) m q name xs ys s1.ffi st data
                  ⟨out, nothalt, notinst, found, el, look, reads, call⟩)
              have tie : oracle_tie (shift_interfer l mc') (post data) s :=
                oracle_tie_ffi_next _ _ _ _ _ _ _ _ _ _ ⟨ho, nex, rfl, rfl, rfl, rfl, rfl⟩
              obtain ⟨rr, fr⟩ := oracle_tie_ExtCall_residues mc_conf ms1 s1 m l q name xs ys st data t1
                ⟨ho, fun k => (step k).2.1, out, nothalt, notinst, found, el, look, reads, call⟩
              have link := regLoc _ _ _ _ rl loc
              have aligned : aligned mc_conf.target.config.code_alignment (t1.regs s1.link_reg) := by
                rw [link, ← ha]
                exact aligned_pc _
              have tr' := hffi m 0 q data t1 xs ys s1.ffi st i
                ⟨mmio, qi, reads, RTC.refl _, by rwa [el], hd, tr, aligned⟩
              let regs := fun r => get_reg_value (s1.io_regs 0 (ExtCall name) r) (t1.regs r) I
              let mem' := asm_write_bytearray z data t1.mem
              let t := {t1 with regs := regs, fp_regs := s1.io_fp_regs 0, mem := mem', pc := t1.regs s1.link_reg}
              have tr'' : target_state_rel mc_conf.target t (post data) := by
                unfold t regs mem'
                change s1.io_fp_regs 0 = _ at fr
                have alt : regs = fun a =>
                    if MEM a mc_conf.callee_saved_regs ∨ ¬a < mc_conf.target.config.reg_count ∨
                        IN a (LIST_TO_SET mc_conf.target.config.avoid_regs) then t1.regs a
                    else mc_conf.target.get_reg (post data) a := by
                  unfold regs
                  rw [rr]
                  funext r
                  split <;> split <;> first | rfl | contradiction
                rw [← regWord _ _ rz, fr, rr]
                unfold regs at alt
                rw [rr] at alt
                rw [alt]
                exact tr'
              have len' : LENGTH data = w2n w :=
                (evaluateProps.call_FFI_LENGTH _ _ _ _ _ _ call).symm.trans (misc.read_bytearray_LENGTH _ _ _ _ ry)
              have ry' := ry
              rw [← len'] at ry'
              have preserve := fun addr bytes => bytes_in_mem_asm_write_bytearray s1 z data ys addr bytes t1
                ⟨fun x h => (hmem x h).2.1, ry'⟩
              have rel : state_rel (mc', code2, labs, p) s t (post data) := by
                unfold t at tr'' ⊢
                rw [link] at tr'' ⊢
                apply io_frame st ⟨_, _, _, _, call⟩ j s.regs s.fp_regs s.mem regs mem' (post data)
                  _ _ (preserve _ _ hprog) (preserve _ _ hbuf) tr''
                · intro r
                  change word_loc_val p labs (get_reg_value _ (s1.regs r) Word) = some (regs r)
                  simp only [regs]
                  cases s1.io_regs 0 (ExtCall name) r with
                  | none => exact hregs r
                  | some => rfl
                · intro addr h
                  have e := hbe.trans hbig
                  have v := hmem addr h
                  rw [e] at v ⊢
                  exact CallFFI_bytearray_lemma _ _ _ mc_conf _ _ _ _ _
                    ⟨h, hdim, v.1, v.2.1, e, ry', v.2.2⟩
              obtain ⟨k, γ', m', eq⟩ := ih s _ _ _ _ _ (by simp [s, Aux.M17PartH.after_call, hc])
                ⟨tie, outcome, hn, he, state_rel_shift_interfer _ _ _ _ _ _ _ l rel⟩
              refine ⟨k + l, γ', m', ?_⟩
              rw [show n + 1 + (k + l) = n + k + 1 + l by omega, run, call]
              exact eq

/- HOL4: i2w (&m − &n) = n2w m − n2w n -/
theorem i2w_sub_nat {α : Type} (m : Nat) (n : Nat) :
    (i2w (int_of_num m - int_of_num n) : word α) = word_sub (n2w m) (n2w n) := by
  exact Aux.M17PartH.cast_sub m n

/- HOL4: i2w (-&n) = -n2w n -/
theorem i2w_neg_nat {α : Type} (n : Nat) : (i2w (-int_of_num n) : word α) = word_2comp (n2w n) := by
  simpa [int_of_num, word_2comp, n2w, word_sub] using i2w_sub_nat (α := α) 0 n

/- HOL4: ∀mc_conf p ms s1.
    encoder_correct mc_conf.target ∧ init_ok (mc_conf,p) s1 ms ∧ semantics s1 ≠ Fail ⇒
    machine_sem mc_conf s1.ffi ms = {semantics s1} -/
theorem machine_sem_EQ_sem {α β ffi state : Type} (mc_conf : machine_config α state β) (p : word α) (ms : state) (s1 : labSem.state α config ffi) :
    encoder_correct (machine_config.target mc_conf) ∧ init_ok (mc_conf, p) s1 ms ∧ ¬semantics s1 = Fail →
      machine_sem mc_conf (labSem.state.ffi s1) ms = INSERT (semantics s1) EMPTY := by
  rintro ⟨he, ⟨code, labs, t, hr, ho⟩, hn⟩
  have run (k : Nat) (r : machine_result) (s : labSem.state α config ffi)
      (hev : labSem.evaluate {s1 with clock := k} = (r, s)) (ne : r ≠ .Error) :
      ∃ d m, targetSem.evaluate mc_conf s1.ffi (k + d) ms = (r, m, s.ffi) := by
    obtain ⟨d, _, m, h⟩ := compile_correct (γ := Unit) p {s1 with clock := k} r mc_conf s code labs t ms
      ⟨oracle_tie_clock _ _ _ _ ho, hev, ne, he, state_rel_clock _ _ _ _ _ hr⟩
    exact ⟨d, m, h⟩
  suffices ok : machine_sem mc_conf s1.ffi ms (semantics s1) by
    funext b
    apply propext
    exact ⟨fun hb => Or.inl (targetProps.machine_sem_unique _ _ _ _ _ ⟨hb, ok⟩),
      fun hb => Or.elim hb (fun eq => eq.symm ▸ ok) (fun h => False.elim h)⟩
  unfold semantics at hn ⊢
  split
  · rename_i h
    exact (hn (if_pos h)).elim
  rename_i herr
  unfold option_some
  by_cases h : ∃ res k t out, labSem.evaluate {s1 with clock := k} = (machine_result.Halt out, t) ∧
      res = behaviour.Terminate out t.ffi.io_events
  · rw [dif_pos h]
    obtain ⟨k, s, out, hev, eq⟩ := Classical.epsilon_spec h
    obtain ⟨d, m, hm⟩ := run k _ s hev (by simp)
    dsimp only
    rw [eq, machine_sem]
    exact ⟨k + d, m, s.ffi, hm, rfl⟩
  rw [dif_neg h]
  dsimp only
  have hhalt := h
  let src := fun k => llist.fromList (labSem.evaluate {s1 with clock := k}).2.ffi.io_events
  let dst := fun k => llist.fromList (targetSem.evaluate mc_conf s1.ffi k ms).2.2.io_events
  have matchRun (k : Nat) : ∃ d m, targetSem.evaluate mc_conf s1.ffi (k + d) ms =
      (.TimeOut, m, (labSem.evaluate {s1 with clock := k}).2.ffi) := by
    cases hev : labSem.evaluate {s1 with clock := k} with
    | mk r s =>
      cases r with
      | Error => exact (herr ⟨k, by rw [hev]⟩).elim
      | Halt out => exact (hhalt ⟨_, k, s, out, hev, rfl⟩).elim
      | TimeOut => exact run k _ s hev (by simp)
  have cover (k : Nat) : ∃ d, dst (k + d) = src k := by
    obtain ⟨d, m, hm⟩ := matchRun k
    exact ⟨d, by simp only [dst, hm, src]⟩
  have mono (i j : Nat) (hle : i ≤ j) : LPREFIX (dst i) (dst j) :=
    (Aux.M5PartC.belowIff _ _).mpr ((Aux.M5PartC.belowList _ _).mpr
      (targetProps.evaluate_add_clock_io_events_mono _ _ _ _ _ hle))
  have trans {α : Type} {a b c : llist α} (hab : LPREFIX a b) (hbc : LPREFIX b c) : LPREFIX a c :=
    (Aux.M5PartC.belowIff _ _).mpr fun i x hx =>
      (Aux.M5PartC.belowIff _ _).mp hbc i x ((Aux.M5PartC.belowIff _ _).mp hab i x hx)
  have chain : lprefix_chain (IMAGE src UNIV) := by
    rintro _ _ ⟨i, rfl, _⟩ ⟨j, rfl, _⟩
    obtain ⟨a, ha⟩ := cover i
    obtain ⟨b, hb⟩ := cover j
    rw [← ha, ← hb]
    exact (Nat.le_total _ _).imp (mono _ _) (mono _ _)
  have lub : lprefix_lub (IMAGE src UNIV) (build_lprefix_lub (IMAGE src UNIV)) :=
    _root_.Aux.PrefixLub.build_lprefix_lub_thm chain
  rw [machine_sem]
  constructor
  · intro k
    obtain ⟨d, m, hm⟩ := matchRun k
    cases hev : targetSem.evaluate mc_conf s1.ffi k ms with
    | mk r t =>
      by_cases ht : r = machine_result.TimeOut
      · exact ⟨t.1, t.2, by rw [ht]⟩
      have eq := targetProps.evaluate_add_clock _ _ _ _ d _ t.1 t.2 ⟨hev, ht⟩
      rw [hm] at eq
      exact (ht (congrArg Prod.fst eq.symm)).elim
  · change lprefix_lub (IMAGE dst UNIV) (build_lprefix_lub (IMAGE src UNIV))
    constructor
    · rintro _ ⟨k, rfl, _⟩
      obtain ⟨d, hd⟩ := cover k
      exact trans (mono k (k + d) (by omega)) (lub.1 _ ⟨k, hd, trivial⟩)
    · intro ub hu
      apply lub.2
      rintro _ ⟨k, rfl, _⟩
      obtain ⟨d, hd⟩ := cover k
      exact hu _ ⟨k + d, hd.symm, trivial⟩

/- HOL4: make_init mc_conf ffi t m dm sdm ms code cmp cbpos cbspace coracle =
  make_init mc_conf ffi t m dm sdm ms code cmp cbpos cbspace coracle' with compile_oracle := coracle -/
theorem make_init_compile_oracle {α β γ δ ε : Type} [Nonempty β] [Nonempty γ] (mc_conf : machine_config α δ ε) (ffi : ffi_state γ) (t : asm_state α) (m : word α → word_loc α) (dm : word α → Prop) (sdm : word α → Prop) (ms : δ) (code : List sec) (cmp : β → List sec → Option (List (word (Fin 8)) × β)) (cbpos : word α) (cbspace : Nat) (coracle : Nat → β × List sec) (coracle' : Nat → β × List sec) :
    make_init mc_conf ffi t m dm sdm ms code cmp cbpos cbspace coracle =
      { make_init mc_conf ffi t m dm sdm ms code cmp cbpos cbspace coracle' with compile_oracle := coracle } := by
  rfl

/- HOL4: oracle_tie mc_conf ms (make_init mc_conf ffi t m dm sdm ms code cmp cbpos cbspace coracle) -/
theorem oracle_tie_make_init {α β γ δ ε : Type} [Nonempty δ] [Nonempty ε] (mc_conf : machine_config α β γ) (ms : β) (ffi : ffi_state ε) (t : asm_state α) (m : word α → word_loc α) (dm : word α → Prop) (sdm : word α → Prop) (code : List sec) (cmp : δ → List sec → Option (List (word (Fin 8)) × δ)) (cbpos : word α) (cbspace : Nat) (coracle : Nat → δ × List sec) :
    oracle_tie mc_conf ms (make_init mc_conf ffi t m dm sdm ms code cmp cbpos cbspace coracle) := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/- HOL4: ∀secs pos ffi_names shmem_info ffis1 ffis2 info1 info2 new_ffi_names new_shmem_info.
    get_shmem_info secs pos ffi_names shmem_info = (new_ffi_names,new_shmem_info) ∧ ffi_names = ffis1 ++ ffis2 ∧
    shmem_info = info1 ++ info2 ⇒
    new_ffi_names = ffis1 ++ FST (get_shmem_info secs pos ffis2 info2) ∧
    new_shmem_info = info1 ++ SND (get_shmem_info secs pos ffis2 info2) -/
theorem get_shmem_info_APPEND (secs : List sec) (pos : Nat) (ffi_names : List ffiname) (shmem_info : List shmem_info_num) (ffis1 : List ffiname) (ffis2 : List ffiname) (info1 : List shmem_info_num) (info2 : List shmem_info_num) (new_ffi_names : List ffiname) (new_shmem_info : List shmem_info_num) :
    get_shmem_info secs pos ffi_names shmem_info = (new_ffi_names, new_shmem_info) ∧
        ffi_names = APPEND ffis1 ffis2 ∧ shmem_info = APPEND info1 info2 →
      new_ffi_names = APPEND ffis1 (Prod.fst (get_shmem_info secs pos ffis2 info2)) ∧
        new_shmem_info = APPEND info1 (Prod.snd (get_shmem_info secs pos ffis2 info2)) := by
  rintro ⟨h, rfl, rfl⟩
  induction secs using num_pcs.induct generalizing pos ffis2 info2 with
  | case1 =>
    simp only [get_shmem_info, Prod.mk.injEq] at h ⊢
    exact ⟨h.1.symm, h.2.symm⟩
  | case2 _ _ _ ih =>
    rw [get_shmem_info] at h ⊢
    exact ih _ _ _ h
  | case3 k x xs md rest hx ih | case4 k x xs md rest hx ih =>
    cases x with
    | Label => rw [get_shmem_info] at h ⊢; exact ih _ _ _ h
    | LabAsm => rw [get_shmem_info] at h ⊢; exact ih _ _ _ h
    | Asm inst bs len =>
      cases inst with
      | Asmi => rw [get_shmem_info] at h ⊢; exact ih _ _ _ h
      | ShareMem m r a =>
        cases a
        simp only [APPEND, get_shmem_info, List.append_assoc] at h ⊢
        exact ih _ _ _ h

/- HOL4: get_shmem_info secs pos ffi_names shmem_info = (new_ffi_names,new_shmem_info) ⇒
  new_ffi_names = ffi_names ++ FST (get_shmem_info secs pos [] []) ∧
  new_shmem_info = shmem_info ++ SND (get_shmem_info secs pos [] []) -/
theorem get_shmem_info_PREPEND (secs : List sec) (pos : Nat) (ffi_names : List ffiname) (shmem_info : List shmem_info_num) (new_ffi_names : List ffiname) (new_shmem_info : List shmem_info_num) :
    get_shmem_info secs pos ffi_names shmem_info = (new_ffi_names, new_shmem_info) →
      new_ffi_names = APPEND ffi_names (Prod.fst (get_shmem_info secs pos [] [])) ∧
        new_shmem_info = APPEND shmem_info (Prod.snd (get_shmem_info secs pos [] [])) := by
  intro h
  exact get_shmem_info_APPEND secs pos ffi_names shmem_info ffi_names [] shmem_info []
    new_ffi_names new_shmem_info ⟨h, by simp, by simp⟩

/- HOL4: line_to_info (Section k1 (LabAsm a b bytes1 len1::xs1) md1::rest1) p1 (i1 + 1,l1) =
  line_to_info (Section k1 xs1 md1::rest1) (p1 + LENGTH bytes1) (i1,l1) ∧
  line_to_info (Section k2 (Asm c2 bytes2 len2::xs2) md2::rest2) p2 (i2 + 1,l2) =
  line_to_info (Section k2 xs2 md2::rest2) (p2 + LENGTH bytes2) (i2,l2) -/
theorem line_to_info_next (k1 : Nat) (a : asm_with_lab) (b : Int) (bytes1 : List (word (Fin 8))) (len1 : Nat) (xs1 : List line) (md1 : metadata) (rest1 : List sec) (p1 : Nat) (i1 : Nat) (l1 : Option line) (k2 : Nat) (c2 : asm_or_shmem) (bytes2 : List (word (Fin 8))) (len2 : Nat) (xs2 : List line) (md2 : metadata) (rest2 : List sec) (p2 : Nat) (i2 : Nat) (l2 : Option line) :
    line_to_info (Section k1 (LabAsm a b bytes1 len1 :: xs1) md1 :: rest1) p1 (i1 + 1, l1) =
        line_to_info (Section k1 xs1 md1 :: rest1) (p1 + LENGTH bytes1) (i1, l1) ∧
      line_to_info (Section k2 (Asm c2 bytes2 len2 :: xs2) md2 :: rest2) p2 (i2 + 1, l2) =
        line_to_info (Section k2 xs2 md2 :: rest2) (p2 + LENGTH bytes2) (i2, l2) := by
  have step (x : line) (hx : ¬ is_Label x) (k : Nat) (xs : List line) (md : metadata)
      (rest : List sec) (p i : Nat) (l : Option line) :
      line_to_info (Section k (x :: xs) md :: rest) p (i + 1, l) =
      line_to_info (Section k xs md :: rest) (p + line_length x) (i, l) := by
    cases l with
    | none => rfl
    | some v =>
      cases v with
      | Label => rfl
      | LabAsm => rfl
      | Asm inst bs len =>
        cases inst <;> simp [line_to_info, pos_val, hx]
  exact ⟨step _ (by simp [is_Label]) _ _ _ _ _ _ _,
    by simpa only [line_length] using step (Asm c2 bytes2 len2) (by simp [is_Label]) k2 xs2 md2 rest2 p2 i2 l2⟩

/- HOL4: line_to_info (Section k [] md::rest) p t = line_to_info rest p t -/
theorem line_to_info_hd_empty (k : Nat) (md : metadata) (rest : List sec) (p : Nat) (t : Nat × Option line) :
    line_to_info (Section k [] md :: rest) p t = line_to_info rest p t := by
  cases t with
  | mk i l =>
    cases l with
    | none => rfl
    | some x =>
      cases x with
      | Label | LabAsm => rfl
      | Asm inst bs len => cases inst <;> simp [line_to_info, pos_val]

/- HOL4: line_to_info (Section k (Label a b 0::xs) md::rest) p t = line_to_info (Section k xs md::rest) p t -/
theorem line_to_info_hd_Label (k : Nat) (a : Nat) (b : Nat) (xs : List line) (md : metadata) (rest : List sec) (p : Nat) (t : Nat × Option line) :
    line_to_info (Section k (Label a b 0 :: xs) md :: rest) p t = line_to_info (Section k xs md :: rest) p t := by
  cases t with
  | mk i l =>
    cases l with
    | none => rfl
    | some x =>
      cases x with
      | Label | LabAsm => rfl
      | Asm inst bs len => cases inst <;> simp [line_to_info, pos_val, is_Label, line_length]

/- HOL4: ∀secs p ffi_names shmem_info p'.
    all_enc_ok c labs ffis p' secs ⇒
    get_shmem_info secs p ffi_names shmem_info =
    (let
       (new_ffis,new_info) =
         UNZIP (FLAT (MAP (line_to_info secs p) (GENLIST (λi. (i,asm_fetch_aux i secs)) (num_pcs secs))))
     in
       (ffi_names ++ new_ffis,shmem_info ++ new_info)) -/
theorem get_shmem_info_thm (c : asm_config) (labs : spt (spt Nat)) (ffis : List ffiname) (secs : List sec) (p : Nat) (ffi_names : List ffiname) (shmem_info : List shmem_info_num) (p' : Nat) :
    all_enc_ok c labs ffis p' secs →
      get_shmem_info secs p ffi_names shmem_info =
        let (new_ffis, new_info) :=
          UNZIP (FLAT (MAP (line_to_info secs p) (GENLIST (fun i => (i, asm_fetch_aux i secs)) (num_pcs secs))));
        (APPEND ffi_names new_ffis, APPEND shmem_info new_info) := by
  have map_gen (f g : Nat → Nat × Option line) (u v : Nat × Option line → List (ffiname × shmem_info_num))
      (eq : ∀ i, u (f i) = v (g i)) (n : Nat) :
      MAP u (GENLIST f n) = MAP v (GENLIST g n) := by
    have snoc (x : Nat × Option line) (l : List (Nat × Option line)) : SNOC x l = l ++ [x] := by
      induction l <;> simp_all only [SNOC, List.cons_append, List.nil_append]
    induction n with
    | zero => rfl
    | succ n ih => simp only [MAP, GENLIST, snoc, List.map_append, List.map_cons, List.map_nil, eq] at *; rw [ih]
  induction secs using num_pcs.induct generalizing p ffi_names shmem_info p' with
  | case1 => simp [num_pcs, get_shmem_info, GENLIST, MAP, FLAT, UNZIP]
  | case2 k md rest ih =>
    rw [all_enc_ok, num_pcs, get_shmem_info]
    intro h
    have he := funext (line_to_info_hd_empty k md rest p)
    simp only [he, asm_fetch_aux]
    exact ih _ _ _ _ h.2
  | case3 k x xs md rest hx ih =>
    cases x <;> simp [is_Label] at hx
    rename_i a b n
    rw [all_enc_ok, line_ok]
    rintro ⟨⟨_, rfl⟩, ht⟩
    have he := funext (line_to_info_hd_Label k a b xs md rest p)
    simp only [num_pcs, he, asm_fetch_aux, is_Label, if_true, get_shmem_info]
    exact ih _ _ _ _ ht
  | case4 k x xs md rest hx ih =>
    rw [all_enc_ok]
    intro h
    let tail := Section k xs md :: rest
    let full := Section k (x :: xs) md :: rest
    have he : ∀ i, line_to_info full p (i + 1, asm_fetch_aux i tail) =
        line_to_info tail (p + line_length x) (i, asm_fetch_aux i tail) := by
      intro i
      unfold full tail
      cases asm_fetch_aux i (Section k xs md :: rest) with
      | none => rfl
      | some y =>
        cases y with
        | Label => rfl
        | LabAsm => rfl
        | Asm inst bs len => cases inst <;> simp [line_to_info, pos_val, hx]
    have hm := map_gen (fun i => (i + 1, asm_fetch_aux i tail))
      (fun i => (i, asm_fetch_aux i tail)) _ _ he (num_pcs tail)
    rw [num_pcs, if_neg hx, Nat.one_add, Aux.M17PartH.gen_cons]
    simp only [asm_fetch_aux, hx, if_false, if_true, Nat.succ_ne_zero, Nat.succ_sub_one]
    simp only [MAP, List.map_cons, FLAT] at hm ⊢
    rw [hm]
    unfold tail
    have ht := fun (a : Nat) (f : List ffiname) (s : List shmem_info_num) => ih a f s _ h.2
    cases x with
    | Label => simp [is_Label] at hx
    | LabAsm => simp only [get_shmem_info, line_to_info, line_length, List.nil_append, ht, LENGTH, MAP]
    | Asm inst bs len =>
      cases inst with
      | Asmi => simp only [get_shmem_info, line_to_info, line_length, List.nil_append, ht, LENGTH, MAP]
      | ShareMem m r a =>
        cases a
        simp only [get_shmem_info, ht, line_to_info, pos_val, is_Label, if_false, if_true,
          line_length, APPEND, LENGTH, List.cons_append, List.nil_append, List.append_assoc, UNZIP, MAP]

/- HOL4: ¬MEM "MappedRead" (FILTER (λx. x ≠ "MappedRead" ∧ x ≠ "MappedWrite") l) ∧ ¬MEM "MappedWrite" (FILTER (λx. x ≠ "MappedRead" ∧ x ≠ "MappedWrite") l) -/
theorem FILTER_NOT_MEM_Mapped (l : List (List char)) :
    ¬MEM (lit "MappedRead") (FILTER (fun x => ¬x = lit "MappedRead" ∧ ¬x = lit "MappedWrite") l) ∧
      ¬MEM (lit "MappedWrite") (FILTER (fun x => ¬x = lit "MappedRead" ∧ ¬x = lit "MappedWrite") l) := by
  induction l with
  | nil => simp [FILTER, MEM]
  | cons x l ih =>
    rw [FILTER]
    split
    · simp [MEM, ih.1, ih.2] at *
      grind
    · exact ih

/- HOL4: EVERY (λx. ∀s. x ≠ ExtCall s) l ∧ EVERY (λx. ∃s. x = ExtCall s) ffis ⇒
  mmio_pcs_min_index (ffis ++ l) = SOME (LENGTH ffis) -/
theorem mmio_pcs_min_index_APPEND_thm (l : List ffiname) (ffis : List ffiname) :
    EVERY (fun x => ∀ (s : mlstring), ¬x = ExtCall s) l ∧ EVERY (fun x => ∃ s, x = ExtCall s) ffis →
      mmio_pcs_min_index (APPEND ffis l) = some (LENGTH ffis) := by
  exact fun ⟨hl,hf⟩ => Aux.M17PartM.boundary ffis l hf hl

/- HOL4: all_enc_ok c labs ffis p' code2 ∧ asm_fetch_aux pc code2 = SOME (Asm (ShareMem op re a) inst' len) ∧
  get_memop_info op = (q,r) ⇒
  MEM
    (SharedMem q,
     <|entry_pc := pos_val pc p code2; nbytes := r; addr_reg := case a of Addr r off => r;
       addr_off := case a of Addr r off => off; reg := re; exit_pc := pos_val pc (p + LENGTH inst') code2|>)
    (ZIP (get_shmem_info code2 p [] [])) -/
theorem MEM_get_shmem_info (c : asm_config) (labs : spt (spt Nat)) (ffis : List ffiname) (p' : Nat) (code2 : List sec) (pc : Nat) (op : memop) (re : Nat) (a : addr) (inst' : List (word (Fin 8))) (len : Nat) (q : shmem_op) (r : word (Fin 8)) (p : Nat) :
    all_enc_ok c labs ffis p' code2 ∧
        asm_fetch_aux pc code2 = some (Asm (ShareMem op re a) inst' len) ∧ get_memop_info op = (q, r) →
      IN
        (SharedMem q,
          {
            entry_pc := pos_val pc p code2, nbytes := r,
            addr_reg :=
              match a with
              | .Addr r _ => r,
            addr_off :=
              match a with
              | .Addr _ off => off,
            reg := re, exit_pc := pos_val pc (p + LENGTH inst') code2 : shmem_info_num })
        (LIST_TO_SET (ZIP (get_shmem_info code2 p [] []))) := by
  rintro ⟨he,hf,hm⟩
  have hp := asm_fetch_SOME_IMP_LESS_num_pcs pc code2 _ hf
  rw [get_shmem_info_thm c labs ffis _ _ _ _ p' he, Aux.M17PartM.unzip]
  simp only [IN, LIST_TO_SET, APPEND, List.nil_append, Aux.M17PartM.zip,
    Aux.M17PartM.flat, Aux.M17PartM.gen, MAP, List.mem_flatten, List.mem_map]
  refine ⟨_, ⟨_, ⟨pc, List.mem_range.mpr hp, rfl⟩, rfl⟩, ?_⟩
  rw [hf, ← pos_val_acc_0 pc (p + LENGTH inst') code2, ← pos_val_acc_0 pc p code2]
  simp [line_to_info, hm, ← pos_val_acc_0 pc p code2, Nat.add_right_comm]

/- HOL4: LENGTH (prog_to_bytes code2) < dimword (:α) ∧ enc_ok c ∧ all_enc_ok c labs ffis p' code2 ⇒
  ALL_DISTINCT (MAP (λrec. rec.entry_pc) (SND (get_shmem_info code2 p [] []))) -/
theorem get_shmem_info_ALL_DISTINCT {α : Type} (code2 : List sec) (c : asm_config) (labs : spt (spt Nat)) (ffis : List ffiname) (p' : Nat) (p : Nat) :
    LENGTH (prog_to_bytes code2) < dimword α ∧ enc_ok c ∧ all_enc_ok c labs ffis p' code2 →
      ALL_DISTINCT (MAP (fun rec => shmem_info_num.entry_pc rec) (Prod.snd (get_shmem_info code2 p [] []))) := by
  rintro ⟨_,hc,he⟩
  simp only [get_shmem_info_thm c labs ffis _ _ _ _ p' he, Aux.M17PartM.unzip,
    APPEND, List.nil_append, Aux.M17PartM.distinct, MAP, List.map_map,
    Aux.M17PartM.flat, Aux.M17PartM.gen]
  apply Aux.M17PartM.sparse _ _ (fun i => pos_val i p code2)
  · exact fun i j hi hj h => pos_val_inj i c labs ffis p' p code2 j
      ⟨h,Nat.le_of_lt hi,Nat.le_of_lt hj,he,hc⟩
  intro i
  simp only [Function.comp_apply, line_to_info]
  split
  · exact Or.inl rfl
  split
  · split
    · exact Or.inl rfl
    · exact Or.inr rfl
  · exact Or.inl rfl

/- HOL4: all_enc_ok c labs ffis p' code2 ⇒
  LENGTH (FST (get_shmem_info code2 p [] [])) = LENGTH (SND (get_shmem_info code2 p [] [])) -/
theorem get_shmem_info_EMPTY_LENGTH_EQ (c : asm_config) (labs : spt (spt Nat)) (ffis : List ffiname) (p' : Nat) (code2 : List sec) (p : Nat) :
    all_enc_ok c labs ffis p' code2 →
      LENGTH (Prod.fst (get_shmem_info code2 p [] [])) = LENGTH (Prod.snd (get_shmem_info code2 p [] [])) := by
  intro _
  obtain ⟨l,h,_,hl⟩ := Aux.M17PartM.info_suffix code2 p [] []
  simp [LENGTH,h,hl]

/- HOL4: MAP FST (line_to_info code p accum) = MAP FST (line_to_info code 0 accum) -/
theorem line_to_info_offset_FST_eq (code : List sec) (p : Nat) (accum : Nat × Option line) :
    MAP Prod.fst (line_to_info code p accum) = MAP Prod.fst (line_to_info code 0 accum) := by
  rcases accum with ⟨i, _ | l⟩
  · rfl
  cases l with
  | Asm a bs n =>
    cases a <;> rfl
  | _ => rfl

/- HOL4: MAP SND (line_to_info code p accum) =
  MAP (λx. SND x with <|entry_pc := p + (SND x).entry_pc; exit_pc := p + (SND x).exit_pc|>) (line_to_info code 0 accum) -/
theorem line_to_info_offset_SND_eq (code : List sec) (p : Nat) (accum : Nat × Option line) :
    MAP Prod.snd (line_to_info code p accum) =
      MAP
        (fun x =>
          { Prod.snd x with
            entry_pc := p + shmem_info_num.entry_pc (Prod.snd x),
            exit_pc := p + shmem_info_num.exit_pc (Prod.snd x) })
        (line_to_info code 0 accum) := by
  have shift (i k : Nat) (xs : List sec) :
      pos_val i (p+k) xs = p + pos_val i k xs := by
    induction xs generalizing i k with
    | nil => simp [pos_val]
    | cons s ss ih =>
      cases s with
      | Section n ys md =>
        induction ys generalizing i k with
        | nil => simp only [pos_val,ih]
        | cons y ys ih' =>
          rw [pos_val,pos_val]
          by_cases h : is_Label y <;> by_cases hi : i = 0 <;> simp [h,hi,Nat.add_assoc,ih']
  rcases accum with ⟨i, _ | l⟩
  · rfl
  have eq := shift i 0 code
  rw [Nat.add_zero] at eq
  cases l with
  | Asm a bs n =>
    cases a <;> simp [line_to_info, MAP, eq, Nat.add_assoc]
  | _ => rfl

/- HOL4: all_enc_ok c labs ffis p' code ⇒
  FST (get_shmem_info code 0 [] []) = FST (get_shmem_info code p [] []) ∧
  MAP (λrec. rec with <|entry_pc := p + rec.entry_pc; exit_pc := p + rec.exit_pc|>) (SND (get_shmem_info code 0 [] [])) =
  SND (get_shmem_info code p [] []) -/
theorem get_shmem_info_init_pc_offset (c : asm_config) (labs : spt (spt Nat)) (ffis : List ffiname) (p' : Nat) (code : List sec) (p : Nat) :
    all_enc_ok c labs ffis p' code →
      Prod.fst (get_shmem_info code 0 [] []) = Prod.fst (get_shmem_info code p [] []) ∧
        MAP
            (fun rec =>
              { rec with entry_pc := p + shmem_info_num.entry_pc rec, exit_pc := p + shmem_info_num.exit_pc rec })
            (Prod.snd (get_shmem_info code 0 [] [])) =
          Prod.snd (get_shmem_info code p [] []) := by
  intro h
  simp only [get_shmem_info_thm c labs ffis code _ [] [] p' h, Aux.M17PartM.unzip,
    APPEND, List.nil_append, MAP, Aux.M17PartM.flat, List.map_flatten, List.map_map]
  constructor <;> apply congrArg List.flatten <;> apply List.map_congr_left <;> intro x _
  · exact (line_to_info_offset_FST_eq code p x).symm
  · simpa only [Function.comp_apply, MAP, List.map_map] using (line_to_info_offset_SND_eq code p x).symm

/- HOL4: all_enc_ok c labs ffis' p' code2 ∧ enc_ok c ∧ EVERY (λx. ∃s. x = ExtCall s) ffis ∧
  get_shmem_info code2 p ffis [] = (new_ffi_names,new_shmem_info) ⇒
  mmio_pcs_min_index new_ffi_names = SOME (LENGTH ffis) -/
theorem mmio_pcs_min_index_get_shmem_info_ok (c : asm_config) (labs : spt (spt Nat)) (ffis' : List ffiname) (p' : Nat) (code2 : List sec) (ffis : List ffiname) (p : Nat) (new_ffi_names : List ffiname) (new_shmem_info : List shmem_info_num) :
    all_enc_ok c labs ffis' p' code2 ∧
        enc_ok c ∧
          EVERY (fun x => ∃ s, x = ExtCall s) ffis ∧ get_shmem_info code2 p ffis [] = (new_ffi_names, new_shmem_info) →
      mmio_pcs_min_index new_ffi_names = some (LENGTH ffis) := by
  rintro ⟨_,_,h,hg⟩
  obtain ⟨l,he,hl,_⟩ := Aux.M17PartM.info_suffix code2 p ffis []
  rw [hg] at he
  change new_ffi_names = _ at he
  rw [he]
  exact mmio_pcs_min_index_APPEND_thm l ffis ⟨hl,h⟩

/- HOL4: all_enc_ok c labs ffis' p' code2 ∧ enc_ok c ∧ LENGTH (prog_to_bytes code2) < dimword (:α) ∧
  EVERY (λx. ∃s. x = ExtCall s) ffis ∧ get_shmem_info code2 p ffis [] = (new_ffi_names,new_shmem_info) ⇒
  (∀pc op re a inst len i.
     asm_fetch_aux pc code2 = SOME (Asm (ShareMem op re a) inst len) ∧ mmio_pcs_min_index new_ffi_names = SOME i ⇒
     ∃index.
       find_index (p + pos_val pc 0 code2) (MAP (λrec. rec.entry_pc) new_shmem_info) 0 = SOME index ∧
       (let
          (name,nb) = get_memop_info op
        in
          new_ffi_names❲index + i❳ = SharedMem name ∧
          new_shmem_info❲index❳ =
          <|entry_pc := new_shmem_info❲index❳.entry_pc; nbytes := nb; addr_reg := case a of Addr r off => r;
            addr_off := case a of Addr r off => off; reg := re; exit_pc := p + (pos_val pc 0 code2 + len)|>)) ∧
  ∀pc line.
    asm_fetch_aux pc code2 = SOME line ∧ (∀op re a inst len. line ≠ Asm (ShareMem op re a) inst len) ⇒
    DISJOINT (set (MAP (λrec. rec.entry_pc) new_shmem_info)) {p + a + pos_val pc 0 code2 | a < LENGTH (line_bytes line)} -/
theorem get_shmem_info_ok_lemma {α : Type} (c : asm_config) (labs : spt (spt Nat)) (ffis' : List ffiname) (p' : Nat) (code2 : List sec) (ffis : List ffiname) (p : Nat) (new_ffi_names : List ffiname) (new_shmem_info : List shmem_info_num) :
    all_enc_ok c labs ffis' p' code2 ∧
        enc_ok c ∧
          LENGTH (prog_to_bytes code2) < dimword α ∧
            EVERY (fun x => ∃ s, x = ExtCall s) ffis ∧ get_shmem_info code2 p ffis [] = (new_ffi_names, new_shmem_info) →
      (∀ (pc : Nat) (op : memop) (re : Nat) (a : addr) (inst : List (word (Fin 8))) (len i : Nat),
          asm_fetch_aux pc code2 = some (Asm (ShareMem op re a) inst len) ∧ mmio_pcs_min_index new_ffi_names = some i →
            ∃ index,
              find_index (p + pos_val pc 0 code2) (MAP (fun rec => shmem_info_num.entry_pc rec) new_shmem_info) 0 =
                  some index ∧
                let (name, nb) := get_memop_info op;
                EL (index + i) new_ffi_names = SharedMem name ∧
                  EL index new_shmem_info =
                    {
                      entry_pc := shmem_info_num.entry_pc (EL index new_shmem_info), nbytes := nb,
                      addr_reg :=
                        match a with
                        | .Addr r _ => r,
                      addr_off :=
                        match a with
                        | .Addr _ off => off,
                      reg := re, exit_pc := p + (pos_val pc 0 code2 + len) : shmem_info_num }) ∧
        ∀ (pc : Nat) (line : line),
          (asm_fetch_aux pc code2 = some line ∧
              ∀ (op : memop) (re : Nat) (a : addr) (inst : List (word (Fin 8))) (len : Nat),
                ¬line = Asm (ShareMem op re a) inst len) →
            DISJOINT (LIST_TO_SET (MAP (fun rec => shmem_info_num.entry_pc rec) new_shmem_info))
              (GSPEC fun a => (p + a + pos_val pc 0 code2, a < LENGTH (line_bytes line))) := by
  rintro ⟨he,hc,hl,hf,hg⟩
  have hi := mmio_pcs_min_index_get_shmem_info_ok _ _ _ _ _ _ _ _ _ ⟨he,hc,hf,hg⟩
  obtain ⟨hn,hs⟩ := get_shmem_info_PREPEND _ _ _ _ _ _ hg
  simp only [APPEND, List.nil_append] at hn hs
  subst new_shmem_info
  constructor
  · rintro pc op re a inst len i ⟨ha,hmi⟩
    have e := Option.some.inj (hmi.symm.trans hi)
    subst i
    have hok := all_enc_ok_asm_fetch_aux_IMP_line_ok c labs ffis' _ pc p' code2 ⟨he,ha⟩
    rw [line_ok] at hok
    have hlen := hok.2.1
    have hd := get_shmem_info_ALL_DISTINCT (α := α) code2 c labs ffis' p' p ⟨hl,hc,he⟩
    rw [Aux.M17PartM.distinct] at hd
    cases hm : get_memop_info op with
    | mk q r =>
      have hmem := MEM_get_shmem_info c labs ffis' p' code2 pc op re a inst len q r p ⟨he,ha,hm⟩
      obtain ⟨j,hj,hname,hrec⟩ := Aux.M17PartM.zip_find shmem_info_num.entry_pc _ _ _ _ 0 hd hmem
      refine ⟨j, ?_, ?_⟩
      · rw [pos_val_acc_0]
        simpa only [Nat.zero_add] using hj
      · dsimp only
        rw [hn, Aux.M17PartM.el_append, hname, hrec]
        rw [← pos_val_acc_0 pc (p + LENGTH inst) code2, hlen, Nat.add_assoc, Nat.add_comm len]
        exact ⟨rfl,rfl⟩
  · rintro pc l ⟨ha,hnot⟩
    funext v
    apply propext
    refine iff_false_intro ?_
    rintro ⟨hmem, a, hpair⟩
    simp at hpair
    obtain ⟨rfl,hlt⟩ := hpair
    simp only [LIST_TO_SET, MAP, get_shmem_info_thm c labs ffis' _ _ _ _ p' he,
      Aux.M17PartM.unzip, APPEND, List.nil_append, Aux.M17PartM.flat, Aux.M17PartM.gen,
      List.mem_map, List.mem_flatten] at hmem
    obtain ⟨r,⟨x,⟨_,⟨_,⟨j,_,rfl⟩,rfl⟩,hx⟩,rfl⟩,hr⟩ := hmem
    cases hj : asm_fetch_aux j code2 with
    | none => simp [line_to_info,hj] at hx
    | some w =>
      cases w with
      | Asm b bs n =>
        cases b with
        | Asmi => simp [line_to_info,hj] at hx
        | ShareMem op re ad =>
          have ne : j ≠ pc := by
            rintro rfl
            exact hnot _ _ _ _ _ (Option.some.inj (ha.symm.trans hj))
          have hne := pos_val_asm_fetch_aux_distinct (α := α) c labs ffis' p' code2 pc l a j p
            ⟨he,hc,ha,hlt,hl,ne⟩
          simp [line_to_info,hj] at hx
          subst x
          dsimp at hr
          rw [← pos_val_acc_0 pc p code2] at hne
          omega
      | _ => simp [line_to_info,hj] at hx

/- HOL4: LENGTH (prog_to_bytes code2) < dimword (:α) ∧ mmio_pcs_min_index mc_conf.ffi_names = SOME i ∧
  LENGTH mc_conf.ffi_names = LENGTH mc_conf.ffi_entry_pcs ∧ all_enc_ok mc_conf.target.config labs ffi_names 0 code2 ∧
  enc_ok mc_conf.target.config ∧
  (∀index.
     index < i ⇒
     -n2w (ffi_offset * (index + 3)) + mc_conf.target.get_pc ms ∉ mc_conf.prog_addresses ∧
     -n2w (ffi_offset * (index + 3)) + mc_conf.target.get_pc ms ∉ mc_conf.shared_addresses ∧
     -n2w (ffi_offset * (index + 3)) + mc_conf.target.get_pc ms ≠ mc_conf.halt_pc ∧
     -n2w (ffi_offset * (index + 3)) + mc_conf.target.get_pc ms ≠ mc_conf.install_pc ∧
     find_index (-n2w (ffi_offset * (index + 3)) + mc_conf.target.get_pc ms) mc_conf.ffi_entry_pcs 0 = SOME index) ∧
  bytes_in_mem (mc_conf.target.get_pc ms) (prog_to_bytes code2) t.mem mc_conf.prog_addresses dm ∧
  asm_fetch_aux pos code2 = SOME line ∧ a < LENGTH (line_bytes line) ⇒
  ¬MEM (mc_conf.target.get_pc ms + n2w a + n2w (pos_val pos 0 code2)) (TAKE i mc_conf.ffi_entry_pcs) -/
theorem asm_fetch_NOT_ffi_entry_pcs {α β state : Type} (code2 : List sec) (mc_conf : machine_config α state β) (i : Nat) (labs : spt (spt Nat)) (ffi_names : List ffiname) (ms : state) (t : asm_state α) (dm : word α → Prop) (pos : Nat) (line : labLang.line) (a : Nat) :
    LENGTH (prog_to_bytes code2) < dimword α ∧
        mmio_pcs_min_index (machine_config.ffi_names mc_conf) = some i ∧
          LENGTH (machine_config.ffi_names mc_conf) = LENGTH (machine_config.ffi_entry_pcs mc_conf) ∧
            all_enc_ok (target.config (machine_config.target mc_conf)) labs ffi_names 0 code2 ∧
              enc_ok (target.config (machine_config.target mc_conf)) ∧
                (∀ (index : Nat),
                    index < i →
                      ¬IN
                            (word_add (word_2comp (n2w (ffi_offset * (index + 3))))
                              (target.get_pc (machine_config.target mc_conf) ms))
                            (machine_config.prog_addresses mc_conf) ∧
                        ¬IN
                              (word_add (word_2comp (n2w (ffi_offset * (index + 3))))
                                (target.get_pc (machine_config.target mc_conf) ms))
                              (machine_config.shared_addresses mc_conf) ∧
                          ¬word_add (word_2comp (n2w (ffi_offset * (index + 3))))
                                  (target.get_pc (machine_config.target mc_conf) ms) =
                                machine_config.halt_pc mc_conf ∧
                            ¬word_add (word_2comp (n2w (ffi_offset * (index + 3))))
                                    (target.get_pc (machine_config.target mc_conf) ms) =
                                  machine_config.install_pc mc_conf ∧
                              find_index
                                  (word_add (word_2comp (n2w (ffi_offset * (index + 3))))
                                    (target.get_pc (machine_config.target mc_conf) ms))
                                  (machine_config.ffi_entry_pcs mc_conf) 0 =
                                some index) ∧
                  bytes_in_mem (target.get_pc (machine_config.target mc_conf) ms) (prog_to_bytes code2) (asm_state.mem t)
                      (machine_config.prog_addresses mc_conf) dm ∧
                    asm_fetch_aux pos code2 = some line ∧ a < LENGTH (line_bytes line) →
      ¬MEM (word_add (word_add (target.get_pc (machine_config.target mc_conf) ms) (n2w a)) (n2w (pos_val pos 0 code2))) (TAKE i (machine_config.ffi_entry_pcs mc_conf)) := by
  rintro ⟨_,_,_,he,_,hf,hb,ha,hl⟩ hm
  have hpos := asm_fetch_aux_pos_val_SUC _ _ _ _ _ 0 _ _ ⟨he,ha⟩
  have hbound := pos_val_bound (pos+1) 0 _ _ _ _ _ he
  have haddr := Aux.M17PartM.bytes_addr _ _ _ _ _ hb (a + pos_val pos 0 code2)
    (by change _ < LENGTH (prog_to_bytes code2); omega)
  rw [word_add_n2w_n2w] at hm
  obtain ⟨j,hj,heq⟩ := List.getElem_of_mem hm
  rw [List.length_take] at hj
  rw [List.getElem_take] at heq
  obtain ⟨hnot,_,_,_,hind⟩ := hf j (by omega)
  have hel := Aux.M17PartM.find_el (word_add (word_2comp (n2w (ffi_offset * (j + 3)))) (target.get_pc (machine_config.target mc_conf) ms)) (machine_config.ffi_entry_pcs mc_conf) 0 j (by rw [Nat.zero_add]; exact hind)
  have el (xs : List (word α)) (k : Nat) (hk : k < xs.length) : EL k xs = xs[k] := by
    induction xs generalizing k with
    | nil => simp at hk
    | cons x xs ih =>
      cases k with
      | zero => rfl
      | succ k => exact ih k (by simpa using hk)
  rw [el _ j (by omega), heq] at hel
  exact hnot (hel ▸ haddr)

/- HOL4: ∀xs. list_subset xs xs -/
theorem list_subset_refl {α : Type} (xs : List α) : list_subset xs xs := by
  simp [list_subset, Aux.M17PartM.every, MEM]

/- HOL4: ∀i xs. list_subset (TAKE i xs) xs -/
theorem list_subset_TAKE {α : Type} (i : Nat) (xs : List α) : list_subset (TAKE i xs) xs := by
  rw [list_subset, Aux.M17PartM.every]
  exact fun _ h => List.mem_of_mem_take h

/- HOL4: list_subset a b ∧ list_subset b c ⇒ list_subset a c -/
theorem list_subset_trans {α : Type} (a : List α) (b : List α) (c : List α) :
    list_subset a b ∧ list_subset b c → list_subset a c := by
  simp only [list_subset, Aux.M17PartM.every, MEM]
  exact fun ⟨h,k⟩ x hx => k x (h x hx)

/- HOL4: all_enc_ok c labs ffis p' code2 ∧ enc_ok c ⇒
  EVERY (λx. (SND x).entry_pc < pos_val (num_pcs code2) 0 code2)
    (FLAT (GENLIST (λi. line_to_info code2 0 (i,asm_fetch_aux i code2)) (num_pcs code2))) -/
theorem genlist_line_to_info_entry_pc_max (c : asm_config) (labs : spt (spt Nat)) (ffis : List ffiname) (p' : Nat) (code2 : List sec) :
    all_enc_ok c labs ffis p' code2 ∧ enc_ok c →
      EVERY (fun x => shmem_info_num.entry_pc (Prod.snd x) < pos_val (num_pcs code2) 0 code2)
        (FLAT (GENLIST (fun i => line_to_info code2 0 (i, asm_fetch_aux i code2)) (num_pcs code2))) := by
  rintro ⟨he,hc⟩
  simp only [Aux.M17PartM.every, Aux.M17PartM.flat, Aux.M17PartM.gen,
    List.mem_flatten, List.mem_map, List.mem_range]
  rintro x ⟨_, ⟨i, hi, rfl⟩, hx⟩
  have hm := pos_val_mono c labs ffis i 0 code2 _ p' ⟨hi,Nat.le_refl _,he,hc⟩
  unfold line_to_info at hx
  split at hx <;> simp_all only [List.not_mem_nil] <;>
    first | contradiction | skip
  split at hx <;> try contradiction
  split at hx <;> try contradiction
  simp at hx
  subst x
  exact hm

/- HOL4: ∀l x n. find_index (w2n x) (MAP w2n l) n = find_index x l n -/
theorem find_index_MAP_w2n {α : Type} (l : List (word α)) (x : word α) (n : Nat) :
    find_index (w2n x) (MAP w2n l) n = find_index x l n := by
  induction l generalizing n with
  | nil => rfl
  | cons y l ih =>
    simp only [MAP, List.map_cons, find_index, w2n, BitVec.toNat_inj, ih]
    split <;> simp_all

/- HOL4: good_code mc_conf.target.config LN code ∧ mc_conf_ok mc_conf ∧
  (no_share_mem_inst code ⇒ compiler_oracle_ok coracle labs (LENGTH (prog_to_bytes code2)) mc_conf.target.config mc_conf.ffi_names) ∧
  list_subset (FILTER (λx. ∃s. x = ExtCall s) (find_ffi_names code)) (TAKE i mc_conf.ffi_names) ∧
  remove_labels clock mc_conf.target.config 0 LN (TAKE i mc_conf.ffi_names) code = SOME (code2,labs) ∧
  good_init_state mc_conf ms (prog_to_bytes code2) cbspace t m dm sdm ∧ get_shmem_info code2 0 [] [] = (new_ffi_names,shmem_info) ∧
  new_shmem_info =
  MAP (λrec. rec with <|entry_pc := w2n (mc_conf.target.get_pc ms) + rec.entry_pc; exit_pc := w2n (mc_conf.target.get_pc ms) + rec.exit_pc|>) shmem_info ∧
  DROP i mc_conf.ffi_names = new_ffi_names ∧ mmio_pcs_min_index mc_conf.ffi_names = SOME i ∧
  MAP (λrec. rec.entry_pc) new_shmem_info = DROP i (MAP w2n mc_conf.ffi_entry_pcs) ∧
  mc_conf.mmio_info =
  ZIP (GENLIST (λindex. index + i) (LENGTH new_shmem_info),MAP (λrec. (rec.nbytes,Addr rec.addr_reg rec.addr_off,rec.reg,n2w rec.exit_pc)) new_shmem_info) ∧
  no_install_or_no_share_mem code mc_conf.ffi_names ∧
  (∀bn. bn < cbspace ⇒ ¬MEM (n2w bn + n2w (LENGTH (prog_to_bytes code2)) + mc_conf.target.get_pc ms) (TAKE i mc_conf.ffi_entry_pcs)) ⇒
  state_rel (mc_conf,code2,labs,mc_conf.target.get_pc ms)
    (make_init mc_conf ffi t m dm sdm ms code (compile_lab mc_conf.target.config) (mc_conf.target.get_pc ms + n2w (LENGTH (prog_to_bytes code2))) cbspace
       coracle) t ms -/
theorem IMP_state_rel_make_init {ffiT β state α γ : Type} [Nonempty ffiT] (mc_conf : machine_config α state β) (code : List sec) (coracle : Nat → config × List sec) (labs : spt (spt Nat)) (code2 : List sec) (i : Nat) (clock : Nat) (ms : state) (cbspace : Nat) (t : asm_state α) (m : word α → word_loc α) (dm : word α → Prop) (sdm : word α → Prop) (new_ffi_names : List ffiname) (shmem_info : List shmem_info_num) (new_shmem_info : List shmem_info_num) (ffi : ffi_state ffiT) :
    (good_code (target.config (machine_config.target mc_conf)) (LN : spt (spt γ)) code ∧
        mc_conf_ok mc_conf ∧
          (no_share_mem_inst code →
              compiler_oracle_ok coracle labs (LENGTH (prog_to_bytes code2))
                (target.config (machine_config.target mc_conf)) (machine_config.ffi_names mc_conf)) ∧
            list_subset (FILTER (fun x => ∃ s, x = ExtCall s) (find_ffi_names code))
                (TAKE i (machine_config.ffi_names mc_conf)) ∧
              remove_labels clock (target.config (machine_config.target mc_conf)) 0 LN
                    (TAKE i (machine_config.ffi_names mc_conf)) code =
                  some (code2, labs) ∧
                good_init_state mc_conf ms (prog_to_bytes code2) cbspace t m dm sdm ∧
                  get_shmem_info code2 0 [] [] = (new_ffi_names, shmem_info) ∧
                    new_shmem_info =
                        MAP
                          (fun rec =>
                            { rec with
                              entry_pc :=
                                w2n (target.get_pc (machine_config.target mc_conf) ms) + shmem_info_num.entry_pc rec,
                              exit_pc :=
                                w2n (target.get_pc (machine_config.target mc_conf) ms) + shmem_info_num.exit_pc rec })
                          shmem_info ∧
                      DROP i (machine_config.ffi_names mc_conf) = new_ffi_names ∧
                        mmio_pcs_min_index (machine_config.ffi_names mc_conf) = some i ∧
                          (MAP (fun rec => shmem_info_num.entry_pc rec) new_shmem_info : List Nat) =
                              DROP i (MAP w2n (machine_config.ffi_entry_pcs mc_conf)) ∧
                            machine_config.mmio_info mc_conf =
                                ZIP
                                  (GENLIST (fun index => index + i) (LENGTH new_shmem_info),
                                    MAP
                                      (fun rec =>
                                        (shmem_info_num.nbytes rec,
                                          Addr (shmem_info_num.addr_reg rec) (shmem_info_num.addr_off rec),
                                          shmem_info_num.reg rec, n2w (shmem_info_num.exit_pc rec)))
                                      new_shmem_info) ∧
                              no_install_or_no_share_mem code (machine_config.ffi_names mc_conf) ∧
                                ∀ (bn : Nat),
                                  bn < cbspace →
                                    ¬IN
                                        (word_add (word_add (n2w bn) (n2w (LENGTH (prog_to_bytes code2))))
                                          (target.get_pc (machine_config.target mc_conf) ms))
                                        (LIST_TO_SET (TAKE i (machine_config.ffi_entry_pcs mc_conf)))) →
      state_rel (mc_conf, code2, labs, target.get_pc (machine_config.target mc_conf) ms)
        (make_init mc_conf ffi t m dm sdm ms code (compile_lab (target.config (machine_config.target mc_conf)))
          (word_add (target.get_pc (machine_config.target mc_conf) ms) (n2w (LENGTH (prog_to_bytes code2)))) cbspace
          coracle)
        t ms := by
  rintro ⟨hg,hc,ho,hsub,hrem,hinit,hget,hshift,hdrop,hmin,hentries,hmm,hno,hbuf⟩
  let pc := mc_conf.target.get_pc ms
  let fs := TAKE i mc_conf.ffi_names
  let sz := LENGTH (prog_to_bytes code2)
  obtain ⟨hd,_,hr1,hr2,hr3,hr4,hlr,henc⟩ := hc
  obtain ⟨hrel,hconf,hpc,hstart,halign,hint,hffi,hinstall,_,hbytes,hdom,hclose,
    hsdm,hsclose,_,hmem,hspace,hsize⟩ := hinit
  obtain ⟨htf,hbe,hal,hmd,hlreg⟩ := hconf
  rw [hpc] at hstart halign hffi hinstall hbytes hspace
  obtain ⟨hh,hi,_,_,hhalt,hinst,heven,j,hj,hpre,hsuffix,hlength⟩ := hstart
  have je := Option.some.inj (hj.symm.trans hmin)
  subst j
  have hlen : sz < dimword α := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hsize
  obtain ⟨hili,hext,hshared⟩ := mmio_pcs_min_index_is_SOME _ _ hmin
  have hile : i ≤ LENGTH mc_conf.ffi_entry_pcs := hlength ▸ hili
  have hfs : EVERY (fun x => ∃ s, x = ExtCall s) fs :=
    Aux.M17PartM.every_take _ _ _ hext
  obtain ⟨hg1,hg2,hg3,hg4,hg5,hg6,hg7⟩ := hg
  have hrem' := remove_labels_thm _ _ _ _ _ _ _ _ ⟨hrem,henc,hg1,hg2,hg3,hg4,
    by simpa only [domain] using hg5,
    by simpa only [labs_domain_LN] using hg6,hg7,by trivial,
    by intros; simp [lab_lookup, sptree.lookup, OPTION_ALL]⟩
  obtain ⟨he,hsim,_,hevl,_,hloc⟩ := hrem'
  have hbound (r : shmem_info_num) (hr : r ∈ new_shmem_info) :
      ∃ a, a < sz ∧ r.entry_pc = w2n pc + a := by
    rw [hshift] at hr
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hr
    refine ⟨v.entry_pc,?_,rfl⟩
    have hb := genlist_line_to_info_entry_pc_max _ _ _ _ _ ⟨he,henc⟩
    rw [Aux.M17PartM.every, pos_val_num_pcs _ _ _ _ _ _ he, Nat.zero_add] at hb
    have hv' : v ∈ (get_shmem_info code2 0 [] []).2 := by rwa [hget]
    rw [get_shmem_info_thm _ _ _ _ _ _ _ _ he, Aux.M17PartM.unzip] at hv'
    simp only [APPEND,List.nil_append,MAP,Aux.M17PartM.gen,List.map_map,
      Function.comp_def,List.mem_map] at hv'
    obtain ⟨x,hx,rfl⟩ := hv'
    rw [Aux.M17PartM.gen] at hb
    exact hb x hx
  have hlen' : new_shmem_info.length + i = LENGTH mc_conf.ffi_names := by
    have hy := congrArg List.length hentries
    simp only [MAP,DROP,List.length_drop,List.length_map] at hy
    unfold LENGTH at hili hlength ⊢
    omega
  have hloaded : bytes_in_mem pc (prog_to_bytes code2) t.mem mc_conf.prog_addresses dm :=
    by rw [← hmd]; exact hbytes
  have hprefix (j : Nat) (hlt : j < i) := hpre j hlt
  simp only [Aux.M17PartM.sub_eq, Nat.add_comm 3, Nat.mul_comm _ ffi_offset] at hprefix
  have havoid (k : Nat) (l : line) (a : Nat) (hk : asm_fetch_aux k code2 = some l)
      (ha : a < LENGTH (line_bytes l)) :
      word_add pc (n2w (a + pos_val k 0 code2)) ∉ TAKE i mc_conf.ffi_entry_pcs := by
    rw [← word_add_n2w_n2w]
    exact asm_fetch_NOT_ffi_entry_pcs code2 mc_conf i labs fs ms t dm k l a
      ⟨hlen,hmin,hlength,he,henc,hprefix,hloaded,hk,ha⟩
  have hinc (k : Nat) (l : line) (a : Nat) (hk : asm_fetch_aux k code2 = some l)
      (ha : a < LENGTH (line_bytes l)) : a + pos_val k 0 code2 < sz := by
    have e := asm_fetch_aux_pos_val_SUC _ _ _ _ _ 0 _ _ ⟨he,hk⟩
    have b := pos_val_bound (k+1) 0 _ _ _ _ _ he
    unfold sz
    omega
  have hget' : get_shmem_info code2 (w2n pc) fs [] = (mc_conf.ffi_names,new_shmem_info) := by
    obtain ⟨hf,hs⟩ := get_shmem_info_init_pc_offset _ _ _ _ _ (w2n pc) he
    rw [hget] at hf hs
    have haux := get_shmem_info_PREPEND code2 (w2n pc) fs []
      (get_shmem_info code2 (w2n pc) fs []).1 (get_shmem_info code2 (w2n pc) fs []).2 rfl
    apply Prod.ext
    · rw [haux.1, ← hf]
      change fs ++ new_ffi_names = mc_conf.ffi_names
      rw [← hdrop]
      exact List.take_append_drop _ _
    · rw [haux.2, ← hs]
      exact hshift.symm
  obtain ⟨hlookup,hdisj⟩ := get_shmem_info_ok_lemma (α := α) _ _ _ _ _ _ _ _ _
    ⟨he,henc,hlen,hfs,hget'⟩
  let pack := fun r : shmem_info_num =>
    (r.nbytes,Addr r.addr_reg r.addr_off,r.reg,(n2w r.exit_pc : word α))
  have hmm' (j : Nat) : ALOOKUP mc_conf.mmio_info j =
      if i ≤ j ∧ j < LENGTH mc_conf.ffi_names then
        some (pack (EL (j-i) new_shmem_info)) else none := by
    rw [hmm, Aux.M17PartM.mmio_lookup, hlen']
  rw [state_rel]
  refine ⟨hrel,hd,hmd.symm,hh,hi,hr1,rfl,hr2,rfl,hr3,rfl,hr4,rfl,hlr,
    ⟨i,hmin,?_⟩,?_,?_,rfl,?_,hevl,heven,
    list_subset_trans _ _ _ ⟨hsub,list_subset_TAKE _ _⟩,
    all_enc_ok_prog_to_bytes_EVEN _ 0 _ _ _ _ ⟨by trivial,he⟩,?_,hhalt,hinst,
    by rw [hmd]; exact hint,hloc,fun _ => rfl,fun _ => rfl,?_,?_,hbytes,rfl,
    by trivial,?_,?_,id,htf,hbe.symm,?_,?_,hlreg,hbe,hal,henc,?_,
    code_similar_sec_labels_ok _ _ ⟨hg2,hsim⟩,hsim,?_,?_,hlength,
    code_similar_IMP_both_no_install_or_no_share_mem _ _ _ ⟨hsim,hno⟩⟩
  · intro j
    rw [hmm']
    split
    · exact ⟨_,rfl⟩
    · rfl
  · rintro ms2 k idx bs t1 xs ys st st' j ⟨hj,hlt,hread,_,hcall,hm,ht,ha⟩
    have eq := Option.some.inj (hj.symm.trans hmin)
    subst j
    rw [Aux.M17PartM.sub_eq] at ht
    have hret := (hffi ms2 k idx bs t1 xs ys i ⟨Nat.lt_of_lt_of_le hlt hili,hmin,hm⟩).1 hlt
      ⟨hread,(evaluateProps.call_FFI_LENGTH _ _ _ _ _ _ hcall).symm,by
        intro e
        rw [e] at hcall
        simp [call_FFI] at hcall
        exact hcall.2.symm,ht,ha⟩
    obtain ⟨hs,hp,hm',hr⟩ := hret
    refine ⟨hs,hp,hm',?_,fun _ _ => rfl⟩
    rintro r ⟨hlt',havoid'⟩
    dsimp only
    split
    · rename_i h
      exact hr r ⟨h.resolve_right (fun h' => h'.elim (fun z => z hlt') havoid'),hlt',havoid'⟩
    · rfl
  · rintro ms2 t1 k bs ⟨hm,hread,hle,ht,ha⟩
    rw [Aux.M17PartM.sub_eq] at ht
    obtain ⟨hs,hp,hm',hr⟩ := hinstall ms2 t1 k bs ⟨hm,hread,hle,ht,ha⟩
    refine ⟨hs,hp,hm',?_,fun _ _ => rfl⟩
    rintro r ⟨hlt',havoid'⟩
    dsimp only
    split
    · rename_i h
      apply hr
      refine ⟨?_,hlt',havoid'⟩
      rcases h with h | h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact (h hlt').elim
      · exact (havoid' h).elim
    · rfl
  · intro hns k
    have hor := ho (code_similar_IMP_both_no_share_mem _ _ ⟨code_similar_sym _ _ hsim,hns⟩)
    refine ⟨(hor.1 k).1,(hor.1 k).2,?_⟩
    rintro rfl
    exact hor.2
  · rintro name j ⟨hm,hj,hlt⟩
    have eq := Option.some.inj (hj.symm.trans hmin)
    subst j
    obtain ⟨ha,_,hb,hc',hd'⟩ := hpre _ hlt
    refine ⟨?_,ha,hb,hc',hd'⟩
    simpa only [EL_get_ffi_index_MEM _ _ hm] using hext _ hlt
  · intro a ha
    have ham := hclose a ha
    obtain ⟨w,hw,hm⟩ := hmem a
    refine ⟨hdom _ ham,ham,?_⟩
    simp only [make_init,word_loc_val_byte,hm,word_loc_val,hw]
  · intro n hn
    change IN (word_add (word_add pc (n2w sz)) (n2w (0+n))) t.mem_domain ∧
      ¬IN (word_add (word_add pc (n2w sz)) (n2w (0+n))) dm
    rw [Nat.zero_add,word_add_n2w_n2w,Nat.add_comm sz,word_add,BitVec.add_comm]
    exact hspace n hn
  · change sz + 0 + cbspace < dimword α
    omega
  · intro bn hb
    change bn < 0 + cbspace at hb
    rw [Nat.zero_add] at hb
    change word_add (word_add pc (n2w sz)) (n2w bn) ∉ mc_conf.ffi_entry_pcs
    rw [word_add_n2w_n2w]
    apply Aux.M17PartM.entry_exclude pc _ new_shmem_info i _ sz _ hlen _ hentries hbound
    · intro hm
      obtain ⟨r,hr,eq⟩ := List.mem_map.mp hm
      obtain ⟨a,ha,heq⟩ := hbound r hr
      omega
    · change cbspace + sz < dimword α at hsize
      omega
    · rw [Nat.add_comm sz,word_add,BitVec.add_comm,n2w,BitVec.ofNat_add]
      exact hbuf bn hb
  · change t.pc = word_add pc (n2w (pos_val 0 0 code2))
    rw [pos_val_0 _ _ 0 _ _ _ he]
    simpa [word_add,n2w] using hpc
  · rw [word_and,BitVec.and_comm]
    exact halign
  · rw [hmin]
    exact he
  · constructor
    · rintro ms2 k idx bs t1 nb ad off re pc' ad' st st' j ⟨hj,hlo,hhi,_,hlook,hm,_,ht⟩
      have eq := Option.some.inj (hj.symm.trans hmin)
      subst j
      obtain ⟨info,hinfo,hr,hw⟩ := (hffi ms2 k idx bs t1 [] [] i ⟨hhi,hmin,hm⟩).2 ⟨hlo,ht⟩
      have eq' := Option.some.inj (hinfo.symm.trans hlook)
      subst info
      obtain ⟨op,hop⟩ := hshared _ ⟨hlo,hhi⟩
      refine ⟨op,hop,?_⟩
      cases op with
      | MappedRead => exact fun _ => hr hop bs
      | MappedWrite => exact fun _ => hw hop
    · rintro idx j ⟨hj,hhi,hlo⟩
      have eq := Option.some.inj (hj.symm.trans hmin)
      subst j
      exact hsuffix idx ⟨hhi,hlo⟩
  · refine ⟨?_,?_,hsclose,hsdm.symm⟩
    · rintro k op re a bs len j ⟨hk,hj⟩
      have eq := Option.some.inj (hj.symm.trans hmin)
      subst j
      obtain ⟨idx,hidx,hrec⟩ := hlookup k op re a bs len i ⟨hk,hmin⟩
      have hi' := (find_index_in_range0 _ _ _ hidx).1
      simp only [LENGTH,MAP,List.length_map] at hi'
      have hb : 0 < LENGTH (line_bytes (Asm (ShareMem op re a) bs len)) := by
        have hlt := asm_fetch_SOME_IMP_LESS_num_pcs _ _ _ hk
        have hm := pos_val_mono _ _ _ k 0 code2 (k+1) _ ⟨Nat.lt_succ_self _,hlt,he,henc⟩
        rw [← asm_fetch_aux_pos_val_SUC _ _ _ _ _ _ _ _ ⟨he,hk⟩] at hm
        omega
      have hnp := havoid k _ 0 hk hb
      rw [Nat.zero_add] at hnp
      rw [hentries] at hidx
      refine ⟨idx+i,by omega,Aux.M17PartM.entry_tail _ _ _ _ _ hile hnp hidx,?_⟩
      cases a with
      | Addr r off =>
        obtain ⟨hname,hrec⟩ := hrec
        refine ⟨hname,?_⟩
        rw [hmm', if_pos (by omega), Nat.add_sub_cancel]
        unfold pack
        rw [hrec]
        dsimp only
        rw [Aux.M17PartM.add_nat,word_add,BitVec.add_comm]
    · rintro k l ⟨hk,hns⟩
      have hn := hdisj k l ⟨hk,hns⟩
      funext x
      apply propext
      refine iff_false_intro ?_
      rintro ⟨hm,a,ha⟩
      simp at ha
      obtain ⟨rfl,ha⟩ := ha
      rw [word_add_n2w_n2w] at hm
      apply Aux.M17PartM.entry_exclude pc _ new_shmem_info i _ sz
        (Nat.lt_trans (hinc k l a hk ha) hlen) hlen (havoid k l a hk ha) hentries hbound _ hm
      intro hm'
      have hfalse := congrFun hn (w2n pc + (a + pos_val k 0 code2))
      exact (show False from hfalse.mp ⟨hm',a,Prod.ext (Nat.add_assoc _ _ _).symm (propext (iff_true_intro ha).symm)⟩)

/- HOL4: (make_init a b f g h i j k l m n p).ffi = b ∧ (make_init a b f g h i j k l m n p).pc = 0 ∧
  (make_init a b f g h i j k l m n p).code = k -/
theorem make_init_simp {α β γ δ ε : Type} [Nonempty α] [Nonempty γ] (a : machine_config β δ ε) (b : ffi_state α) (f : asm_state β) (g : word β → word_loc β) (h : word β → Prop) (i : word β → Prop) (j : δ) (k : List sec) (l : γ → List sec → Option (List (word (Fin 8)) × γ)) (m : word β) (n : Nat) (p : Nat → γ × List sec) :
    state.ffi (make_init a b f g h i j k l m n p) = b ∧
      state.pc (make_init a b f g h i j k l m n p) = 0 ∧ state.code (make_init a b f g h i j k l m n p) = k := by
  exact ⟨rfl,rfl,rfl⟩

/- HOL4: encoder_correct mc_conf.target ∧ good_code mc_conf.target.config LN code ∧ mc_conf_ok mc_conf ∧
  (no_share_mem_inst code ⇒
   compiler_oracle_ok coracle labs (LENGTH (prog_to_bytes code2)) mc_conf.target.config mc_conf.ffi_names) ∧
  list_subset (FILTER (λx. ∃s. x = ExtCall s) (find_ffi_names code)) (TAKE i mc_conf.ffi_names) ∧
  remove_labels clock mc_conf.target.config 0 LN (TAKE i mc_conf.ffi_names) code = SOME (code2,labs) ∧
  good_init_state mc_conf ms (prog_to_bytes code2) cbspace t m dm sdm ∧
  get_shmem_info code2 0 [] [] = (new_ffi_names,shmem_info) ∧
  new_shmem_info =
  MAP
    (λrec.
       rec with
       <|entry_pc := w2n (mc_conf.target.get_pc ms) + rec.entry_pc;
         exit_pc := w2n (mc_conf.target.get_pc ms) + rec.exit_pc|>) shmem_info ∧
  DROP i mc_conf.ffi_names = new_ffi_names ∧ mmio_pcs_min_index mc_conf.ffi_names = SOME i ∧
  MAP (λrec. rec.entry_pc) new_shmem_info = DROP i (MAP w2n mc_conf.ffi_entry_pcs) ∧
  mc_conf.mmio_info =
  ZIP
    (GENLIST (λindex. index + i) (LENGTH new_shmem_info),
     MAP (λrec. (rec.nbytes,Addr rec.addr_reg rec.addr_off,rec.reg,n2w rec.exit_pc)) new_shmem_info) ∧
  no_install_or_no_share_mem code mc_conf.ffi_names ∧
  (∀bn.
     bn < cbspace ⇒
     ¬MEM (n2w bn + n2w (LENGTH (prog_to_bytes code2)) + mc_conf.target.get_pc ms) (TAKE i mc_conf.ffi_entry_pcs)) ∧
  semantics
    (make_init mc_conf ffi t m dm sdm ms code (compile_lab mc_conf.target.config)
       (mc_conf.target.get_pc ms + n2w (LENGTH (prog_to_bytes code2))) cbspace coracle) ≠ Fail ⇒
  machine_sem mc_conf ffi ms =
  {semantics
     (make_init mc_conf ffi t m dm sdm ms code (compile_lab mc_conf.target.config)
        (mc_conf.target.get_pc ms + n2w (LENGTH (prog_to_bytes code2))) cbspace coracle)} -/
theorem semantics_make_init {α β γ ffiT state : Type} [Nonempty ffiT] (mc_conf : machine_config α state β) (code : List sec) (coracle : Nat → config × List sec) (labs : spt (spt Nat)) (code2 : List sec) (i : Nat) (clock : Nat) (ms : state) (cbspace : Nat) (t : asm_state α) (m : word α → word_loc α) (dm : word α → Prop) (sdm : word α → Prop) (new_ffi_names : List ffiname) (shmem_info : List shmem_info_num) (new_shmem_info : List shmem_info_num) (ffi : ffi_state ffiT) :
    encoder_correct (machine_config.target mc_conf) ∧
        good_code (target.config (machine_config.target mc_conf)) (LN : spt (spt γ)) code ∧
          mc_conf_ok mc_conf ∧
            (no_share_mem_inst code →
                compiler_oracle_ok coracle labs (LENGTH (prog_to_bytes code2))
                  (target.config (machine_config.target mc_conf)) (machine_config.ffi_names mc_conf)) ∧
              list_subset (FILTER (fun x => ∃ s, x = ExtCall s) (find_ffi_names code))
                  (TAKE i (machine_config.ffi_names mc_conf)) ∧
                remove_labels clock (target.config (machine_config.target mc_conf)) 0 LN
                      (TAKE i (machine_config.ffi_names mc_conf)) code =
                    some (code2, labs) ∧
                  good_init_state mc_conf ms (prog_to_bytes code2) cbspace t m dm sdm ∧
                    get_shmem_info code2 0 [] [] = (new_ffi_names, shmem_info) ∧
                      new_shmem_info =
                          MAP
                            (fun rec =>
                              { rec with
                                entry_pc :=
                                  w2n (target.get_pc (machine_config.target mc_conf) ms) + shmem_info_num.entry_pc rec,
                                exit_pc :=
                                  w2n (target.get_pc (machine_config.target mc_conf) ms) + shmem_info_num.exit_pc rec })
                            shmem_info ∧
                        DROP i (machine_config.ffi_names mc_conf) = new_ffi_names ∧
                          mmio_pcs_min_index (machine_config.ffi_names mc_conf) = some i ∧
                            (MAP (fun rec => shmem_info_num.entry_pc rec) new_shmem_info : List Nat) =
                                DROP i (MAP w2n (machine_config.ffi_entry_pcs mc_conf)) ∧
                              machine_config.mmio_info mc_conf =
                                  ZIP
                                    (GENLIST (fun index => index + i) (LENGTH new_shmem_info),
                                      MAP
                                        (fun rec =>
                                          (shmem_info_num.nbytes rec,
                                            Addr (shmem_info_num.addr_reg rec) (shmem_info_num.addr_off rec),
                                            shmem_info_num.reg rec, n2w (shmem_info_num.exit_pc rec)))
                                        new_shmem_info) ∧
                                no_install_or_no_share_mem code (machine_config.ffi_names mc_conf) ∧
                                  (∀ (bn : Nat),
                                      bn < cbspace →
                                        ¬IN
                                            (word_add (word_add (n2w bn) (n2w (LENGTH (prog_to_bytes code2))))
                                              (target.get_pc (machine_config.target mc_conf) ms))
                                            (LIST_TO_SET (TAKE i (machine_config.ffi_entry_pcs mc_conf)))) ∧
                                    ¬semantics
                                          (make_init mc_conf ffi t m dm sdm ms code
                                            (compile_lab (target.config (machine_config.target mc_conf)))
                                            (word_add (target.get_pc (machine_config.target mc_conf) ms)
                                              (n2w (LENGTH (prog_to_bytes code2))))
                                            cbspace coracle) =
                                        Fail →
      machine_sem mc_conf ffi ms =
        INSERT
          (semantics
            (make_init mc_conf ffi t m dm sdm ms code (compile_lab (target.config (machine_config.target mc_conf)))
              (word_add (target.get_pc (machine_config.target mc_conf) ms) (n2w (LENGTH (prog_to_bytes code2)))) cbspace
              coracle))
          EMPTY := by
  intro h
  rcases h with ⟨he,hrest⟩
  have hs := IMP_state_rel_make_init (γ := γ) mc_conf code coracle labs code2 i clock ms cbspace t m dm sdm
    new_ffi_names shmem_info new_shmem_info ffi
  have hpre := hrest
  rcases hpre with ⟨a,b,c,d,e,f,g,h,i,j,k,l,m,n,o⟩
  have hsr := hs ⟨a,b,c,d,e,f,g,h,i,j,k,l,m,n⟩
  exact machine_sem_EQ_sem mc_conf _ ms _
    ⟨he, ⟨code2,labs,t,hsr,oracle_tie_make_init _ _ _ _ _ _ _ _ _ _ _ _⟩,o⟩

/- HOL4: semantics
    (make_init mc_conf ffi t m dm sdm ms (filter_skip code) (compile_lab mc_conf.target.config) cbpos cbspace
       ((λ(a,b). (a,filter_skip b)) ∘ coracle)) =
  semantics
    (make_init mc_conf ffi t m dm sdm ms code (λc p. compile_lab mc_conf.target.config c (filter_skip p)) cbpos cbspace
       coracle) -/
theorem make_init_filter_skip {α β γ δ : Type} [Nonempty β] (mc_conf : machine_config α γ δ) (ffi : ffi_state β) (t : asm_state α) (m : word α → word_loc α) (dm : word α → Prop) (sdm : word α → Prop) (ms : γ) (code : List sec) (cbpos : word α) (cbspace : Nat) (coracle : Nat → config × List sec) :
    semantics
        (make_init mc_conf ffi t m dm sdm ms (filter_skip code)
          (compile_lab (target.config (machine_config.target mc_conf))) cbpos cbspace
          ((fun (a, b) => (a, filter_skip b)) ∘ coracle)) =
      semantics
        (make_init mc_conf ffi t m dm sdm ms code
          (fun c p => compile_lab (target.config (machine_config.target mc_conf)) c (filter_skip p)) cbpos cbspace
          coracle) := by
  apply lab_filterProof.filter_skip_semantics
  exact ⟨rfl,id,⟨compile_lab (target.config (machine_config.target mc_conf)),rfl,rfl⟩,id⟩

/- HOL4: ∀code. find_ffi_names (filter_skip code) = find_ffi_names code -/
theorem find_ffi_names_filter_skip (code : List sec) :
    find_ffi_names (filter_skip code) = find_ffi_names code := by
  induction code with
  | nil => rfl
  | cons s ss ih =>
    cases s with
    | Section k xs md =>
      induction xs with
      | nil => simpa [filter_skip,FILTER,find_ffi_names] using ih
      | cons x xs ih' =>
        rw [filter_skip] at ih' ⊢
        rw [FILTER]
        cases x with
        | LabAsm a w bs n => cases a <;> simp [not_skip, find_ffi_names, ih']
        | Label => simp [not_skip, find_ffi_names, ih']
        | Asm => split <;> simp [find_ffi_names,ih']

/- HOL4: ∀code c. all_enc_ok_pre c code ⇒ all_enc_ok_pre c (filter_skip code) -/
theorem all_enc_ok_pre_filter_skip (code : List sec) (c : asm_config) :
    EVERY (sec_ok_pre c) code → EVERY (sec_ok_pre c) (filter_skip code) := by
  induction code with
  | nil => exact id
  | cons s ss ih =>
    cases s
    rw [filter_skip, EVERY, EVERY, sec_ok_pre, sec_ok_pre]
    exact fun ⟨h,k⟩ => ⟨Aux.M17PartM.every_filter _ _ h,ih k⟩

/- HOL4: ∀code. MAP Section_num (filter_skip code) = MAP Section_num code -/
theorem MAP_Section_num_filter_skip (code : List sec) :
    MAP Section_num (filter_skip code) = MAP Section_num code := by
  exact Aux.M17PartM.map_filter _ (by intros; rfl) _

/- HOL4: ∀code. MAP (extract_labels ∘ Section_lines) (filter_skip code) = MAP (extract_labels ∘ Section_lines) code -/
theorem filter_skip_extract_labels (code : List sec) :
    MAP (extract_labels ∘ Section_lines) (filter_skip code) = MAP (extract_labels ∘ Section_lines) code := by
  apply Aux.M17PartM.map_filter
  intro k xs md
  simp only [Function.comp_apply, Section_lines]
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [FILTER]
    cases x with
    | Asm => split <;> simp [extract_labels, ih]
    | _ => simp [not_skip, extract_labels, ih]

/- HOL4: ∀code. get_code_labels (filter_skip code) = get_code_labels code -/
theorem get_code_labels_filter_skip (code : List sec) :
    get_code_labels (filter_skip code) = get_code_labels code := by
  apply Aux.M17PartM.big_filter labProps.sec_get_code_labels
  intro k xs md
  simp only [labProps.sec_get_code_labels]
  rw [Aux.M17PartM.lines_filter]
  intro y hy
  cases y <;> simp [not_skip,line_get_code_labels] at *

/- HOL4: ∀code. get_labels (filter_skip code) = get_labels code -/
theorem get_labels_filter_skip (code : List sec) : get_labels (filter_skip code) = get_labels code := by
  apply Aux.M17PartM.big_filter sec_get_labels
  intro k xs md
  simp only [sec_get_labels]
  apply Aux.M17PartM.lines_filter
  intro y hy
  cases y <;> simp [not_skip,line_get_labels] at *

/- HOL4: (b ∧ x ≠ Fail ⇒ y = {x}) ⇒ b ⇒ implements' T y {x} -/
theorem implements_intro_gen (b : Prop) (x : behaviour) (y : behaviour → Prop) :
    (b ∧ ¬x = Fail → y = INSERT x EMPTY) → b → implements' True y (INSERT x EMPTY) := by
  intro h hb hfail
  have hx : x ≠ Fail := by
    rintro rfl
    exact hfail (Or.inl rfl)
  rw [h ⟨hb,hx⟩, semanticsProps.extend_with_resource_limit', if_pos trivial]
  exact fun _ h => h

/- HOL4: ∀code. ALL_DISTINCT (find_ffi_names code) -/
theorem find_ffi_names_ALL_DISTINCT (code : List sec) : ALL_DISTINCT (find_ffi_names code) := by
  exact (Aux.M17PartM.distinct _).mpr (Aux.M17PartM.names code).1

/- HOL4: ¬not_skip inst' ⇒ ∃l n. inst' = Asm (Asmi (Inst Skip)) l n -/
theorem not_not_skip_IMP_Skip (inst' : line) : ¬not_skip inst' → ∃ l n, inst' = Asm (Asmi (Inst Skip)) l n := by
  intro h
  unfold not_skip at h
  split at h
  · exact ⟨_,_,rfl⟩
  · exact (h trivial).elim

/- HOL4: ∀code p. asm_fetch_aux p (filter_skip code) = SOME inst' ∧ not_skip inst' ⇒ ∃p'. asm_fetch_aux p' code = SOME inst' -/
theorem asm_fetch_aux_filter_skip (inst' : line) (code : List sec) (p : Nat) :
    asm_fetch_aux p (filter_skip code) = some inst' ∧ not_skip inst' → ∃ p', asm_fetch_aux p' code = some inst' := by
  rintro ⟨hf,hns⟩
  induction code generalizing p with
  | nil => simp [filter_skip,asm_fetch_aux] at hf
  | cons s ss ih =>
    cases s with
    | Section k xs md =>
      induction xs generalizing p with
      | nil =>
        rw [filter_skip,FILTER,asm_fetch_aux] at hf
        obtain ⟨j,hj⟩ := ih p hf
        exact ⟨j,by rwa [asm_fetch_aux]⟩
      | cons x xs ih' =>
        rw [filter_skip,FILTER] at hf
        have liftTail (ht : ∃ j, asm_fetch_aux j (Section k xs md :: ss) = some inst') :
            ∃ j, asm_fetch_aux j (Section k (x::xs) md :: ss) = some inst' := by
          obtain ⟨j,hj⟩ := ht
          by_cases h : is_Label x
          · exact ⟨j,by simp [asm_fetch_aux,h,hj]⟩
          · exact ⟨j+1,by simp [asm_fetch_aux,h,hj]⟩
        split at hf
        · rw [asm_fetch_aux] at hf
          split at hf
          · exact liftTail (ih' p (by rwa [filter_skip]))
          split at hf
          · exact ⟨p,by rw [asm_fetch_aux]; simp_all⟩
          · apply liftTail
            apply ih' (p-1)
            rwa [filter_skip]
        · apply liftTail
          apply ih' p
          rwa [filter_skip]

/- HOL4: ∀p code i. asm_fetch_aux p code = SOME i ∧ not_skip i ⇒ ∃p'. asm_fetch_aux p' (filter_skip code) = SOME i -/
theorem IMP_asm_fetch_aux_filter_skip (p : Nat) (code : List sec) (i : line) :
    asm_fetch_aux p code = some i ∧ not_skip i → ∃ p', asm_fetch_aux p' (filter_skip code) = some i := by
  rintro ⟨hf,hn⟩
  induction code generalizing p with
  | nil => simp [asm_fetch_aux] at hf
  | cons s ss ih =>
    cases s with
    | Section k xs md =>
      induction xs generalizing p with
      | nil =>
        rw [asm_fetch_aux] at hf
        obtain ⟨j,hj⟩ := ih p hf
        exact ⟨j,by rwa [filter_skip,FILTER,asm_fetch_aux]⟩
      | cons x xs ih' =>
        have liftTail (j : Nat) (hj : asm_fetch_aux j (filter_skip (Section k xs md :: ss)) = some i) :
            ∃ q, asm_fetch_aux q (filter_skip (Section k (x::xs) md :: ss)) = some i := by
          rw [filter_skip] at hj ⊢
          rw [FILTER]
          split
          · by_cases h : is_Label x
            · exact ⟨j,by simp [asm_fetch_aux,h,hj]⟩
            · exact ⟨j+1,by simp [asm_fetch_aux,h,hj]⟩
          · exact ⟨j,hj⟩
        rw [asm_fetch_aux] at hf
        split at hf
        · exact (ih' _ hf).elim liftTail
        rename_i h
        split at hf
        · cases hf
          exact ⟨0,by simp [filter_skip,FILTER,hn,asm_fetch_aux,h]⟩
        · exact (ih' _ hf).elim liftTail

/- HOL4: no_share_mem_inst (filter_skip code) ⇔ no_share_mem_inst code -/
theorem no_share_mem_filter_skip (code : List sec) :
    no_share_mem_inst (filter_skip code) = no_share_mem_inst code := by
  apply propext
  constructor
  · intro h p op re a inst len hf
    obtain ⟨j,hj⟩ := IMP_asm_fetch_aux_filter_skip _ _ _ ⟨hf, by simp [not_skip]⟩
    exact h j op re a inst len hj
  · intro h p op re a inst len hf
    obtain ⟨j,hj⟩ := asm_fetch_aux_filter_skip _ _ _ ⟨hf, by simp [not_skip]⟩
    exact h j op re a inst len hj

/- HOL4: ∀code p. p < num_pcs (filter_skip code) ⇒ ∃k. adjust_pc k code = p -/
theorem all_pc_adjust_pc (code : List sec) (p : Nat) :
    p < num_pcs (filter_skip code) → ∃ k, adjust_pc k code = p := by
  intro hp
  induction code generalizing p with
  | nil => simp [num_pcs,filter_skip] at hp
  | cons s ss ih =>
    cases s with
    | Section k xs md =>
      induction xs generalizing p with
      | nil =>
        simp only [filter_skip,FILTER,num_pcs] at hp
        obtain ⟨j,hj⟩ := ih p hp
        refine ⟨j, ?_⟩
        cases j with
        | zero => unfold adjust_pc at hj ⊢; simpa using hj
        | succ => simpa [adjust_pc] using hj
      | cons x xs ih' =>
        cases p with
        | zero => exact ⟨0,by rw [adjust_pc]; rfl⟩
        | succ p =>
          rw [filter_skip,FILTER] at hp
          by_cases h : is_Label x
          · have hn : not_skip x := by cases x <;> simp [is_Label,not_skip] at *
            simp [hn,num_pcs,h] at hp
            obtain ⟨j,hj⟩ := ih' (p+1) (by rwa [filter_skip])
            refine ⟨j, ?_⟩
            cases j with
            | zero => unfold adjust_pc at hj; simp at hj
            | succ => simpa [adjust_pc,h] using hj
          by_cases hn : not_skip x
          · simp only [hn,if_true,num_pcs,h,if_false] at hp
            obtain ⟨j,hj⟩ := ih' p (by rw [filter_skip]; omega)
            exact ⟨j+1,by rw [adjust_pc]; simp [h,hn,hj]⟩
          · simp only [hn,if_false] at hp
            obtain ⟨j,hj⟩ := ih' (p+1) (by rwa [filter_skip])
            exact ⟨j+1,by rw [adjust_pc]; simp [h,hn,hj]⟩

/- HOL4: no_install_or_no_share_mem code ffi_names ⇒ no_install_or_no_share_mem (filter_skip code) ffi_names -/
theorem no_install_or_no_share_mem_filter_skip (code : List sec) (ffi_names : List ffiname) :
    no_install_or_no_share_mem code ffi_names → no_install_or_no_share_mem (filter_skip code) ffi_names := by
  unfold no_install_or_no_share_mem
  rw [no_share_mem_filter_skip]
  rintro (h | h)
  · exact Or.inl h
  right
  intro p w bs l hf
  obtain ⟨j,hj⟩ := asm_fetch_aux_filter_skip _ _ _ ⟨hf, by simp [not_skip]⟩
  exact h j w bs l hj

/- HOL4: MEM x l ∧ ¬is_Label x ⇒ ∃p. asm_fetch_aux p [Section n l md] = SOME x -/
theorem asm_fetch_aux_MEM (x : line) (l : List line) (n : Nat) (md : metadata) :
    MEM x l ∧ ¬is_Label x → ∃ p, asm_fetch_aux p [Section n l md] = some x := by
  rintro ⟨hm,hx⟩
  induction l with
  | nil => contradiction
  | cons y ys ih =>
    rcases List.mem_cons.mp hm with rfl | hm
    · exact ⟨0,by simp [asm_fetch_aux,hx]⟩
    obtain ⟨j,hj⟩ := ih hm
    by_cases hy : is_Label y
    · exact ⟨j,by simp [asm_fetch_aux,hy,hj]⟩
    · exact ⟨j+1,by simp [asm_fetch_aux,hy,hj]⟩

/- HOL4: ∀code ls. find_ffi_names code = ls ⇒ EVERY (λx. ∃s. x = ExtCall s) ls -/
theorem find_ffi_names_EVERY (code : List sec) (ls : List ffiname) :
    find_ffi_names code = ls → EVERY (fun x => ∃ s, x = ExtCall s) ls := by
  rintro rfl
  exact (Aux.M17PartM.every _ _).mpr (Aux.M17PartM.names code).2

/- HOL4: mc_conf_ok mc_conf ∧ (no_share_mem_inst code ⇒ compiler_oracle_ok coracle c'.labels (LENGTH bytes) asm_conf mc_conf.ffi_names) ∧
  good_code mc_conf.target.config LN code ∧ asm_conf = mc_conf.target.config ∧ isEmpty c.labels ∧ c.pos = 0 ∧ compile asm_conf c code = SOME (bytes,c') ∧
  c'.ffi_names = SOME mc_conf.ffi_names ∧ good_init_state mc_conf ms bytes cbspace t m dm sdm ∧
  MAP (λrec. w2n (mc_conf.target.get_pc ms) + rec.entry_pc) c'.shmem_extra = DROP i (MAP w2n mc_conf.ffi_entry_pcs) ∧
  mc_conf.mmio_info =
  ZIP
    (GENLIST (λindex. index + i) (LENGTH c'.shmem_extra),
     MAP (λrec. (rec.nbytes,Addr rec.addr_reg rec.addr_off,rec.reg,n2w rec.exit_pc + mc_conf.target.get_pc ms)) c'.shmem_extra) ∧
  no_install_or_no_share_mem code mc_conf.ffi_names ∧ mmio_pcs_min_index mc_conf.ffi_names = SOME i ∧
  cbspace + LENGTH bytes + ffi_offset * (i + 3) < dimword (:α) ∧ (∀ffis. c.ffi_names = SOME ffis ⇒ EVERY (λx. ∃s. x = ExtCall s) ffis) ∧
  semantics (make_init mc_conf ffi t m dm sdm ms code (compile asm_conf) (mc_conf.target.get_pc ms + n2w (LENGTH bytes)) cbspace coracle) ≠ Fail ⇒
  machine_sem mc_conf ffi ms =
  {semantics (make_init mc_conf ffi t m dm sdm ms code (compile asm_conf) (mc_conf.target.get_pc ms + n2w (LENGTH bytes)) cbspace coracle)} -/
theorem semantics_compile_lemma' {δ γ β state α : Type} [Nonempty δ] (mc_conf : machine_config α state β) (code : List sec) (coracle : Nat → config × List sec) (c' : config) (bytes : List (word (Fin 8))) (asm_conf : asm_config) (c : config) (ms : state) (cbspace : Nat) (t : asm_state α) (m : word α → word_loc α) (dm : word α → Prop) (sdm : word α → Prop) (i : Nat) (ffi : ffi_state δ) :
    mc_conf_ok mc_conf ∧
        (no_share_mem_inst code →
            compiler_oracle_ok coracle (config.labels c') (LENGTH bytes) asm_conf (machine_config.ffi_names mc_conf)) ∧
          good_code (target.config (machine_config.target mc_conf)) (LN : spt (spt γ)) code ∧
            asm_conf = target.config (machine_config.target mc_conf) ∧
              config.labels c = LN ∧
                config.pos c = 0 ∧
                  compile asm_conf c code = some (bytes, c') ∧
                    config.ffi_names c' = some (machine_config.ffi_names mc_conf) ∧
                      good_init_state mc_conf ms bytes cbspace t m dm sdm ∧
                        (MAP
                                (fun rec =>
                                  w2n (target.get_pc (machine_config.target mc_conf) ms) + shmem_info_num.entry_pc rec)
                                (config.shmem_extra c') :
                              List Nat) =
                            DROP i (MAP w2n (machine_config.ffi_entry_pcs mc_conf)) ∧
                          machine_config.mmio_info mc_conf =
                              ZIP
                                (GENLIST (fun index => index + i) (LENGTH (config.shmem_extra c')),
                                  MAP
                                    (fun rec =>
                                      (shmem_info_num.nbytes rec,
                                        Addr (shmem_info_num.addr_reg rec) (shmem_info_num.addr_off rec),
                                        shmem_info_num.reg rec,
                                        word_add (n2w (shmem_info_num.exit_pc rec))
                                          (target.get_pc (machine_config.target mc_conf) ms)))
                                    (config.shmem_extra c')) ∧
                            no_install_or_no_share_mem code (machine_config.ffi_names mc_conf) ∧
                              mmio_pcs_min_index (machine_config.ffi_names mc_conf) = some i ∧
                                cbspace + LENGTH bytes + ffi_offset * (i + (3 : Nat)) < dimword α ∧
                                  (∀ (ffis : List ffiname),
                                      config.ffi_names c = some ffis → EVERY (fun x => ∃ s, x = ExtCall s) ffis) ∧
                                    ¬semantics
                                          (make_init mc_conf ffi t m dm sdm ms code (compile asm_conf)
                                            (word_add (target.get_pc (machine_config.target mc_conf) ms)
                                              (n2w (LENGTH bytes)))
                                            cbspace coracle) =
                                        Fail →
      machine_sem mc_conf ffi ms =
        INSERT
          (semantics
            (make_init mc_conf ffi t m dm sdm ms code (compile asm_conf)
              (word_add (target.get_pc (machine_config.target mc_conf) ms) (n2w (LENGTH bytes))) cbspace coracle))
          EMPTY := by
  rintro ⟨hc,ho,hg,hconf,hl,hp,hcomp,hff,hinit,hmap,hmm,hno,hmin,hsize,hnames,hnf⟩
  subst asm_conf
  have hnames' := find_ffi_names_EVERY (filter_skip code) _ rfl
  obtain ⟨fs,code2,extra,hfs,hsub,hrem,rfl,hinfo,hn⟩ :=
    Aux.M17PartM.compiled _ _ _ _ _ (show compile_lab _ c (filter_skip code) = _ from hcomp) hnames hnames'
  rw [hl,hp] at hrem
  rw [hp] at hinfo
  have hsplit := Option.some.inj (hff.symm.trans hn)
  obtain ⟨l,he,hex⟩ := get_shmem_info_MappedRead_or_MappedWrite _ _ _ _ _ _ hinfo
  simp only [APPEND,List.nil_append] at he
  subst l
  have hi : i = fs.length := by
    rw [hsplit] at hmin
    exact Option.some.inj (hmin.symm.trans (mmio_pcs_min_index_APPEND_thm _ _ ⟨by
      rw [Aux.M17PartM.every] at hex ⊢
      intro x hx
      obtain ⟨op,rfl⟩ := hex x hx
      simp,hfs⟩))
  have htake : TAKE i mc_conf.ffi_names = fs := by simp [TAKE,hsplit,hi]
  have hdrop : DROP i mc_conf.ffi_names = extra := by simp [DROP,hsplit,hi]
  let p := mc_conf.target.get_pc ms
  let shift := fun r : shmem_info_num =>
    { r with entry_pc := w2n p + r.entry_pc, exit_pc := w2n p + r.exit_pc }
  let oracle := (fun (a,b) => (a,filter_skip b)) ∘ coracle
  have hfilt {τ : Type} (ls : spt (spt τ)) (xs : List sec)
      (h : good_code mc_conf.target.config ls xs) :
      good_code mc_conf.target.config ls (filter_skip xs) := by
    rcases h with ⟨h1,h2,h3,h4,h5,h6,h7⟩
    refine ⟨lab_filterProof.sec_ends_with_label_filter_skip _ h1,?_,?_,?_,?_,?_,
      all_enc_ok_pre_filter_skip _ _ h7⟩
    · rwa [sec_labels_ok_filter_skip]
    · rwa [MAP_Section_num_filter_skip]
    · rw [Aux.M17PartM.every] at h4 ⊢
      intro s hs
      have hm := List.mem_map_of_mem (f := extract_labels ∘ Section_lines) hs
      change _ ∈ MAP (extract_labels ∘ Section_lines) (filter_skip xs) at hm
      rw [filter_skip_extract_labels] at hm
      obtain ⟨y,hy,eq⟩ := List.mem_map.mp hm
      exact (congrArg ALL_DISTINCT eq).mp (h4 y hy)
    · rwa [MAP_Section_num_filter_skip]
    · rwa [get_labels_filter_skip,get_code_labels_filter_skip]
  have hsem := make_init_filter_skip mc_conf ffi t m dm sdm ms code
    (word_add p (n2w (LENGTH (prog_to_bytes code2)))) cbspace coracle
  unfold compile at hnf ⊢
  rw [← hsem] at hnf ⊢
  apply semantics_make_init (γ := γ) mc_conf (filter_skip code) oracle c'.labels code2 i c.init_clock
    ms cbspace t m dm sdm extra c'.shmem_extra (MAP shift c'.shmem_extra) ffi
  refine ⟨hc.2.1,hfilt _ _ hg,hc,?_,?_,by rwa [htake],hinit,hinfo,rfl,hdrop,hmin,?_,?_,
    no_install_or_no_share_mem_filter_skip _ _ hno,?_,hnf⟩
  · intro hs
    rw [no_share_mem_filter_skip] at hs
    obtain ⟨h1,h2⟩ := ho hs
    constructor
    · intro k
      exact ⟨hfilt _ _ (h1 k).1, (no_share_mem_filter_skip _).mpr (h1 k).2⟩
    · exact h2
  · rwa [Aux.M17PartM.filter_eq _ _ hnames',htake]
  · simpa only [MAP,List.map_map,Function.comp_def,shift,p] using hmap
  · simpa only [MAP,LENGTH,List.length_map,List.map_map,Function.comp_def,shift,p,Aux.M17PartM.add_nat] using hmm
  · intro bn hb hin
    obtain ⟨j,hj,hel⟩ := Aux.M17PartM.take_entry _ _ _ hin
    obtain ⟨_,_,hpc,hstart,_⟩ := hinit
    rw [hpc] at hstart
    obtain ⟨_,_,_,_,_,_,_,k,hk,hprefix,_⟩ := hstart
    have eq := Option.some.inj (hk.symm.trans hmin)
    subst k
    have hind := (hprefix j hj).2.2.2.2
    have hj' := Aux.M17PartM.find_el _ _ 0 j (hind.trans (congrArg some (Nat.zero_add j).symm))
    exact Aux.M17PartM.before _ _ _ _ _ _ hb hj hsize (hj'.symm.trans hel)

/- HOL4: mc_conf_ok mc_conf ∧ (no_share_mem_inst code ⇒ compiler_oracle_ok coracle c'.labels (LENGTH bytes) asm_conf mc_conf.ffi_names) ∧
  good_code mc_conf.target.config LN code ∧ asm_conf = mc_conf.target.config ∧ isEmpty c.labels ∧ c.pos = 0 ∧ compile asm_conf c code = SOME (bytes,c') ∧
  c'.ffi_names = SOME mc_conf.ffi_names ∧ good_init_state mc_conf ms bytes cbspace t m dm sdm ∧
  MAP (λrec. w2n (mc_conf.target.get_pc ms) + rec.entry_pc) c'.shmem_extra = DROP i (MAP w2n mc_conf.ffi_entry_pcs) ∧
  mc_conf.mmio_info =
  ZIP
    (GENLIST (λindex. index + i) (LENGTH c'.shmem_extra),
     MAP (λrec. (rec.nbytes,Addr rec.addr_reg rec.addr_off,rec.reg,n2w rec.exit_pc + mc_conf.target.get_pc ms)) c'.shmem_extra) ∧
  no_install_or_no_share_mem code mc_conf.ffi_names ∧ mmio_pcs_min_index mc_conf.ffi_names = SOME i ∧
  cbspace + LENGTH bytes + ffi_offset * (i + 3) < dimword (:α) ∧ (∀ffis. c.ffi_names = SOME ffis ⇒ EVERY (λx. ∃s. x = ExtCall s) ffis) ⇒
  implements' T (machine_sem mc_conf ffi ms)
    {semantics (make_init mc_conf ffi t m dm sdm ms code (compile asm_conf) (mc_conf.target.get_pc ms + n2w (LENGTH bytes)) cbspace coracle)} -/
theorem semantics_compile_lemma {δ γ β state α : Type} [Nonempty δ] (mc_conf : machine_config α state β) (code : List sec) (coracle : Nat → config × List sec) (c' : config) (bytes : List (word (Fin 8))) (asm_conf : asm_config) (c : config) (ms : state) (cbspace : Nat) (t : asm_state α) (m : word α → word_loc α) (dm : word α → Prop) (sdm : word α → Prop) (i : Nat) (ffi : ffi_state δ) :
    (mc_conf_ok mc_conf ∧
        (no_share_mem_inst code →
            compiler_oracle_ok coracle (config.labels c') (LENGTH bytes) asm_conf (machine_config.ffi_names mc_conf)) ∧
          good_code (target.config (machine_config.target mc_conf)) (LN : spt (spt γ)) code ∧
            asm_conf = target.config (machine_config.target mc_conf) ∧
              config.labels c = LN ∧
                config.pos c = 0 ∧
                  compile asm_conf c code = some (bytes, c') ∧
                    config.ffi_names c' = some (machine_config.ffi_names mc_conf) ∧
                      good_init_state mc_conf ms bytes cbspace t m dm sdm ∧
                        (MAP
                                (fun rec =>
                                  w2n (target.get_pc (machine_config.target mc_conf) ms) + shmem_info_num.entry_pc rec)
                                (config.shmem_extra c') :
                              List Nat) =
                            DROP i (MAP w2n (machine_config.ffi_entry_pcs mc_conf)) ∧
                          machine_config.mmio_info mc_conf =
                              ZIP
                                (GENLIST (fun index => index + i) (LENGTH (config.shmem_extra c')),
                                  MAP
                                    (fun rec =>
                                      (shmem_info_num.nbytes rec,
                                        Addr (shmem_info_num.addr_reg rec) (shmem_info_num.addr_off rec),
                                        shmem_info_num.reg rec,
                                        word_add (n2w (shmem_info_num.exit_pc rec))
                                          (target.get_pc (machine_config.target mc_conf) ms)))
                                    (config.shmem_extra c')) ∧
                            no_install_or_no_share_mem code (machine_config.ffi_names mc_conf) ∧
                              mmio_pcs_min_index (machine_config.ffi_names mc_conf) = some i ∧
                                cbspace + LENGTH bytes + ffi_offset * (i + (3 : Nat)) < dimword α ∧
                                  ∀ (ffis : List ffiname),
                                    config.ffi_names c = some ffis → EVERY (fun x => ∃ s, x = ExtCall s) ffis) →
      implements' True (machine_sem mc_conf ffi ms)
        (INSERT
          (semantics
            (make_init mc_conf ffi t m dm sdm ms code (compile asm_conf)
              (word_add (target.get_pc (machine_config.target mc_conf) ms) (n2w (LENGTH bytes))) cbspace coracle))
          EMPTY) := by
  intro h
  apply implements_intro_gen _ _ _ (fun hh => ?_) h
  rcases hh with ⟨⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15⟩,hne⟩
  exact semantics_compile_lemma' (γ := γ) mc_conf code coracle c' bytes asm_conf c ms cbspace t m dm sdm i ffi
    ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,hne⟩

/- HOL4: mc_conf_ok mc_conf ∧
  (no_share_mem_inst code ⇒ compiler_oracle_ok coracle c'.labels (LENGTH bytes) asm_conf mc_conf.ffi_names) ∧
  good_code asm_conf c.labels code ∧ asm_conf = mc_conf.target.config ∧ isEmpty c.labels ∧ c.pos = 0 ∧
  compile asm_conf c code = SOME (bytes,c') ∧ c'.ffi_names = SOME mc_conf.ffi_names ∧
  good_init_state mc_conf ms bytes cbspace t m dm sdm ∧ mmio_pcs_min_index mc_conf.ffi_names = SOME i ∧
  MAP (λrec. w2n (mc_conf.target.get_pc ms) + rec.entry_pc) c'.shmem_extra = DROP i (MAP w2n mc_conf.ffi_entry_pcs) ∧
  mc_conf.mmio_info =
  ZIP
    (GENLIST (λindex. index + i) (LENGTH c'.shmem_extra),
     MAP (λrec. (rec.nbytes,Addr rec.addr_reg rec.addr_off,rec.reg,n2w rec.exit_pc + mc_conf.target.get_pc ms))
       c'.shmem_extra) ∧ no_install_or_no_share_mem code mc_conf.ffi_names ∧
  cbspace + LENGTH bytes + ffi_offset * (i + 3) < dimword (:α) ∧
  (∀ffis. c.ffi_names = SOME ffis ⇒ EVERY (λx. ∃s. x = ExtCall s) ffis) ⇒
  implements' T (machine_sem mc_conf ffi ms)
    {semantics
       (make_init mc_conf ffi t m (dm ∩ byte_aligned) (sdm ∩ byte_aligned) ms code (compile asm_conf)
          (mc_conf.target.get_pc ms + n2w (LENGTH bytes)) cbspace coracle)} -/
theorem semantics_compile {α β γ state : Type} [Nonempty γ] (mc_conf : machine_config α state β) (code : List sec) (coracle : Nat → config × List sec) (c' : config) (bytes : List (word (Fin 8))) (asm_conf : asm_config) (c : config) (ms : state) (cbspace : Nat) (t : asm_state α) (m : word α → word_loc α) (dm : word α → Prop) (sdm : word α → Prop) (i : Nat) (ffi : ffi_state γ) :
    (mc_conf_ok mc_conf ∧
        (no_share_mem_inst code →
            compiler_oracle_ok coracle (config.labels c') (LENGTH bytes) asm_conf (machine_config.ffi_names mc_conf)) ∧
          good_code asm_conf (config.labels c) code ∧
            asm_conf = target.config (machine_config.target mc_conf) ∧
              config.labels c = LN ∧
                config.pos c = 0 ∧
                  compile asm_conf c code = some (bytes, c') ∧
                    config.ffi_names c' = some (machine_config.ffi_names mc_conf) ∧
                      good_init_state mc_conf ms bytes cbspace t m dm sdm ∧
                        mmio_pcs_min_index (machine_config.ffi_names mc_conf) = some i ∧
                          MAP
                                (fun rec =>
                                  w2n (target.get_pc (machine_config.target mc_conf) ms) + shmem_info_num.entry_pc rec)
                                (config.shmem_extra c') =
                              DROP i (MAP w2n (machine_config.ffi_entry_pcs mc_conf)) ∧
                            machine_config.mmio_info mc_conf =
                                ZIP
                                  (GENLIST (fun index => index + i) (LENGTH (config.shmem_extra c')),
                                    MAP
                                      (fun rec =>
                                        (shmem_info_num.nbytes rec,
                                          Addr (shmem_info_num.addr_reg rec) (shmem_info_num.addr_off rec),
                                          shmem_info_num.reg rec,
                                          word_add (n2w (shmem_info_num.exit_pc rec))
                                            (target.get_pc (machine_config.target mc_conf) ms)))
                                      (config.shmem_extra c')) ∧
                              no_install_or_no_share_mem code (machine_config.ffi_names mc_conf) ∧
                                cbspace + LENGTH bytes + ffi_offset * (i + 3) < dimword α ∧
                                  ∀ (ffis : List ffiname),
                                    config.ffi_names c = some ffis → EVERY (fun x => ∃ s, x = ExtCall s) ffis) →
      implements' True (machine_sem mc_conf ffi ms)
        (INSERT
          (semantics
            (make_init mc_conf ffi t m (INTER dm byte_aligned) (INTER sdm byte_aligned) ms code (compile asm_conf)
              (word_add (target.get_pc (machine_config.target mc_conf) ms) (n2w (LENGTH bytes))) cbspace coracle))
          EMPTY) := by
  intro h
  rcases h with ⟨hc,ho,hg,he,hl,hp,hcomp,hff,hinit,hmin,hmap,hmm,hno,hsize,hnames⟩
  have hbase := semantics_compile_lemma (γ := Nat) mc_conf code coracle c' bytes asm_conf c ms cbspace t m dm sdm i ffi
    ⟨hc,ho,by simpa [he,hl] using hg,he,hl,hp,hcomp,hff,hinit,hmap,hmm,hno,hmin,hsize,hnames⟩
  have hd := hc.1
  have ha := labProps.implements_align_dm
    (make_init mc_conf ffi t m dm sdm ms code (compile asm_conf)
      (word_add (target.get_pc (machine_config.target mc_conf) ms) (n2w (LENGTH bytes))) cbspace coracle) hd
  have hb := labProps.implements_align_sdm
    (labProps.align_dm (make_init mc_conf ffi t m dm sdm ms code (compile asm_conf)
      (word_add (target.get_pc (machine_config.target mc_conf) ms) (n2w (LENGTH bytes))) cbspace coracle)) hd
  exact semanticsProps.implements'_trans _ _ _ _ ⟨hb,semanticsProps.implements'_trans _ _ _ _ ⟨ha,hbase⟩⟩

end lab_to_targetProof
