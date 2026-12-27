import CakeML.Aux.M20Hand.Step
import CakeML.Compiler.Backend.Semantics.LabSem
import CakeML.Aux.M20PartB.Simulation
import CakeML.Aux.M20PartC.Alignment
import CakeML.Aux.M20PartC.Labels

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace labProps
open HOL
open asm (addr asm asm_config asm_ok cmp memop reg_imm)
open backend_common (metadata)
open labLang (Asm Call CallFFI Halt Install Jump JumpCmp Lab LabAsm Label LocValue Section ShareMem asm_or_shmem asm_with_lab lab line sec)
open labSem (asm_fetch_aux is_Label state)
open lab_to_target (compile_shmem)
open mlstring (mlstring)

/- HOL4: extract_labels [] = [] ∧ (∀xs v0 l2 l1. extract_labels (Label l1 l2 v0::xs) = (l1,l2)::extract_labels xs) ∧
  (∀xs v7 v6 v5. extract_labels (Asm v5 v6 v7::xs) = extract_labels xs) ∧
  ∀xs v9 v8 v11 v10. extract_labels (LabAsm v8 v9 v10 v11::xs) = extract_labels xs -/
def extract_labels : List line → List (Nat × Nat)
  | [] => []
  | Label l1 l2 v0 :: xs => (l1, l2) :: extract_labels xs
  | Asm v5 v6 v7 :: xs => extract_labels xs
  | LabAsm v8 v9 v10 v11 :: xs => extract_labels xs

/- HOL4: labs_of (LocValue v0 (Lab n1 n2)) = {(n1,n2)} ∧ labs_of (Jump (Lab n1 n2)) = {(n1,n2)} ∧
  labs_of (JumpCmp v1 v2 v3 (Lab n1 n2)) = {(n1,n2)} ∧ labs_of (Call v9) = ∅ ∧ labs_of (CallFFI v12) = ∅ ∧
  labs_of Install = ∅ ∧ labs_of Halt = ∅ -/
def labs_of : asm_with_lab → Nat × Nat → Prop
  | LocValue v0 (Lab n1 n2) => INSERT (n1, n2) EMPTY
  | Jump (Lab n1 n2) => INSERT (n1, n2) EMPTY
  | JumpCmp v1 v2 v3 (Lab n1 n2) => INSERT (n1, n2) EMPTY
  | Call v9 => EMPTY
  | CallFFI v12 => EMPTY
  | Install => EMPTY
  | Halt => EMPTY

/- HOL4: line_get_labels (LabAsm a v0 v1 v2) = labs_of a ∧ line_get_labels (Label v v4 v5) = ∅ ∧
  line_get_labels (Asm v6 v7 v8) = ∅ -/
def line_get_labels : line → Nat × Nat → Prop
  | LabAsm a v0 v1 v2 => labs_of a
  | Label v v4 v5 => EMPTY
  | Asm v6 v7 v8 => EMPTY

/- HOL4: ∀v0 lines v1. sec_get_labels (Section v0 lines v1) = BIGUNION (IMAGE line_get_labels (set lines)) -/
def sec_get_labels : sec → Nat × Nat → Prop
  | Section v0 lines v1 => BIGUNION (IMAGE line_get_labels (LIST_TO_SET lines))

/- HOL4: ∀code. get_labels code = BIGUNION (IMAGE sec_get_labels (set code)) -/
def get_labels (code : List sec) : Nat × Nat → Prop := BIGUNION (IMAGE sec_get_labels (LIST_TO_SET code))

/- HOL4: line_get_code_labels (Label v0 l v1) = {l} ∧ line_get_code_labels (Asm v5 v6 v7) = ∅ ∧
  line_get_code_labels (LabAsm v8 v9 v10 v11) = ∅ -/
def line_get_code_labels : line → Nat → Prop
  | Label v0 l v1 => INSERT l EMPTY
  | Asm v5 v6 v7 => EMPTY
  | LabAsm v8 v9 v10 v11 => EMPTY

/- HOL4: ∀n1 lines v0.
    sec_get_code_labels (Section n1 lines v0) =
    (n1,0) INSERT IMAGE (λn2. (n1,n2)) (BIGUNION (IMAGE line_get_code_labels (set lines))) -/
def sec_get_code_labels : sec → Nat × Nat → Prop
  | Section n1 lines v0 =>
    INSERT (n1, 0) (IMAGE (fun n2 => (n1, n2)) (BIGUNION (IMAGE line_get_code_labels (LIST_TO_SET lines))))

/- HOL4: ∀code. get_code_labels code = BIGUNION (IMAGE sec_get_code_labels (set code)) -/
def get_code_labels (code : List sec) : Nat × Nat → Prop :=
  BIGUNION (IMAGE sec_get_code_labels (LIST_TO_SET code))

/- HOL4: ∀v0 ls v1. sec_ends_with_label (Section v0 ls v1) ⇔ ¬NULL ls ∧ is_Label (LAST ls) -/
def sec_ends_with_label : sec → Prop
  | Section v0 ls v1 => ¬NULL ls ∧ is_Label (LAST ls)

/- HOL4: (∀k1 k2 l. line_length (Label k1 k2 l) = if l = 0 then 0 else 1) ∧
  (∀b bytes l. line_length (Asm b bytes l) = LENGTH bytes) ∧
  ∀a w bytes l. line_length (LabAsm a w bytes l) = LENGTH bytes -/
def line_length : line → Nat
  | Label k1 k2 l => if l = 0 then 0 else 1
  | Asm b bytes l => LENGTH bytes
  | LabAsm a w bytes l => LENGTH bytes

/- HOL4: ∀s. align_dm s = s with mem_domain := s.mem_domain ∩ byte_aligned -/
def align_dm {α γ ffi : Type} (s : state α γ ffi) : state α γ ffi :=
  { s with mem_domain := INTER (state.mem_domain s) byte_aligned }

/- HOL4: ∀s. align_sdm s = s with shared_mem_domain := s.shared_mem_domain ∩ byte_aligned -/
def align_sdm {α γ ffi : Type} (s : state α γ ffi) : state α γ ffi :=
  { s with shared_mem_domain := INTER (state.shared_mem_domain s) byte_aligned }

/- HOL4: (line_ok_pre c (Asm b bytes l) ⇔ asm_ok (compile_shmem b) c) ∧ (line_ok_pre c (Label v2 v3 v4) ⇔ T) ∧
  (line_ok_pre c (LabAsm v8 v9 v10 v11) ⇔ T) -/
def line_ok_pre : asm_config → line → Prop
  | c, Asm b bytes l => asm_ok (compile_shmem b) c
  | c, Label v2 v3 v4 => True
  | c, LabAsm v8 v9 v10 v11 => True

/- HOL4: ∀c k ls v0. sec_ok_pre c (Section k ls v0) ⇔ EVERY (line_ok_pre c) ls -/
def sec_ok_pre : asm_config → sec → Prop
  | c, Section k ls v0 => EVERY (line_ok_pre c) ls

/- HOL4: (sec_label_ok k (Label l1 l2 len) ⇔ l1 = k ∧ l2 ≠ 0) ∧ (sec_label_ok v0 (Asm v6 v7 v8) ⇔ T) ∧
  (sec_label_ok v0 (LabAsm v9 v10 v11 v12) ⇔ T) -/
def sec_label_ok : Nat → line → Prop
  | k, Label l1 l2 len => l1 = k ∧ ¬l2 = 0
  | v0, Asm v6 v7 v8 => True
  | v0, LabAsm v9 v10 v11 v12 => True

/- HOL4: ∀k ls v0. sec_labels_ok (Section k ls v0) ⇔ EVERY (sec_label_ok k) ls -/
def sec_labels_ok : sec → Prop
  | Section k ls v0 => EVERY (sec_label_ok k) ls

/- HOL4: ∀code. no_install code ⇔ ∀p w bytes l. asm_fetch_aux p code ≠ SOME (LabAsm Install w bytes l) -/
def no_install (code : List sec) : Prop :=
  ∀ (p : Nat) (w : Int) (bytes : List (word (Fin 8))) (l : Nat), ¬asm_fetch_aux p code = some (LabAsm Install w bytes l)

/- HOL4: ∀code. no_share_mem_inst code ⇔ ∀p op re a inst len. asm_fetch_aux p code ≠ SOME (Asm (ShareMem op re a) inst len) -/
def no_share_mem_inst (code : List sec) : Prop :=
  ∀ (p : Nat) (op : memop) (re : Nat) (a : addr) (inst : List (word (Fin 8))) (len : Nat),
    ¬asm_fetch_aux p code = some (Asm (ShareMem op re a) inst len)

end labProps

namespace labProps
open HOL
open asm (Inst JumpReg arith asm binop cmp fp inst memop)
open backend_common (metadata)
open ffi (FFI_final FFI_return behaviour ffi_result ffi_state ffiname final_event io_event)
open labLang (Asm Asmi CallFFI Halt Install LabAsm Label LocValue Section Section_lines Section_num ShareMem asm_or_shmem asm_with_lab lab line sec)
open labSem (arith_upd asm_fetch asm_inst assert binop_upd dec_clock evaluate fp_upd get_pc_value get_ret_Loc inc_pc is_Label mem_load mem_load32 mem_load_byte mem_op mem_store mem_store32 mem_store_byte semantics share_mem_load share_mem_op share_mem_store state upd_mem upd_pc upd_reg)
open lab_to_target (line_bytes)
open misc (good_dimindex read_bytearray)
open mlstring (mlstring)
open semanticsProps (implements')
open targetSem (machine_result)
open wordSem (Word buffer code_buffer_install mem_load_32 mem_load_byte_aux mem_store_32 mem_store_byte_aux word_loc write_bytearray)

/- HOL4: ∀A B. extract_labels (A ++ B) = extract_labels A ++ extract_labels B -/
theorem extract_labels_append (A : List line) (B : List line) :
    extract_labels (APPEND A B) = APPEND (extract_labels A) (extract_labels B) := by
  induction A with
  | nil => rfl
  | cons a xs ih => cases a <;> simp [extract_labels, ih]

/- HOL4: get_labels (x::xs) = sec_get_labels x ∪ get_labels xs -/
theorem get_labels_cons (x : sec) (xs : List sec) :
    get_labels (x :: xs) = UNION (sec_get_labels x) (get_labels xs) := by
  ext y
  simp [get_labels, BIGUNION, IMAGE, LIST_TO_SET, UNION, exists_or, and_or_left]

/- HOL4: get_code_labels [] = ∅ -/
theorem get_code_labels_nil : get_code_labels [] = EMPTY := by
  ext x
  simp [get_code_labels, BIGUNION, IMAGE, LIST_TO_SET, EMPTY]

/- HOL4: get_code_labels (s::secs) = sec_get_code_labels s ∪ get_code_labels secs -/
theorem get_code_labels_cons (s : sec) (secs : List sec) :
    get_code_labels (s :: secs) = UNION (sec_get_code_labels s) (get_code_labels secs) := by
  ext y
  simp [get_code_labels, BIGUNION, IMAGE, LIST_TO_SET, UNION, exists_or, and_or_left]

/- HOL4: reg_imm r (s with clock := z) = reg_imm r s -/
theorem reg_imm_with_clock {α β γ : Type} (r : asm.reg_imm) (z : Nat) (s : state α β γ) :
    labSem.reg_imm r { s with clock := z } = labSem.reg_imm r s := by
  cases r <;> rfl

/- HOL4: asm_inst i (s with clock := z) = asm_inst i s with clock := z -/
theorem asm_inst_with_clock {α β γ : Type} (i : asm.inst) (z : Nat) (s : state α β γ) :
    asm_inst i { s with clock := z } = { asm_inst i s with clock := z } := by
  have arith_clock (a : arith) (t : state α β γ) :
      arith_upd a { t with clock := z } = { arith_upd a t with clock := z } := by
    cases a <;> (simp only [arith_upd, reg_imm_with_clock] <;>
      repeat' (first | split | simp_all [binop_upd, upd_reg, assert,
        mem_op, mem_load, mem_store, mem_load_byte, mem_store_byte,
        mem_load32, mem_store32]))
  have fp_clock (f : fp) (t : state α β γ) :
      fp_upd f { t with clock := z } = { fp_upd f t with clock := z } := by
    cases f <;> (simp [fp_upd, labSem.upd_fp_reg, labSem.read_fp_reg, upd_reg, assert] <;>
      repeat' (first | split | simp_all [labSem.upd_fp_reg, upd_reg, assert]))
  have mem_clock (m : memop) (n : Nat) (a : asm.addr) (t : state α β γ) :
      mem_op m n a { t with clock := z } = { mem_op m n a t with clock := z } := by
    cases m <;> (simp [mem_op, labSem.addr, mem_load, mem_store, mem_load_byte, mem_store_byte,
      mem_load32, mem_store32, upd_reg, upd_mem, assert] <;>
      repeat' (first | split | simp_all [upd_reg, upd_mem, assert]))
  cases i <;> simp [labSem.asm_inst, arith_clock, fp_clock, mem_clock, upd_reg]

/- HOL4: read_reg r (inc_pc s) = read_reg r s -/
theorem read_reg_inc_pc {α β γ : Type} (s : state α β γ) (r : Nat) :
    state.regs (inc_pc s) r = state.regs s r := by
  rfl

/- HOL4: s with clock := s.clock = s -/
theorem with_same_clock {α β γ : Type} (s : state α β γ) : { s with clock := state.clock s } = s := by
  cases s <;> rfl

/- HOL4: inc_pc (dec_clock x) = dec_clock (inc_pc x) -/
theorem inc_pc_dec_clock {α β γ : Type} (x : state α β γ) : inc_pc (dec_clock x) = dec_clock (inc_pc x) := by
  rfl

/- HOL4: (upd_pc x s).ffi = s.ffi ∧ (dec_clock s).ffi = s.ffi ∧ (upd_pc x s).pc = x ∧ (dec_clock s).pc = s.pc ∧
  (upd_pc x s).clock = s.clock ∧ (upd_pc x s).ffi = s.ffi ∧ (dec_clock s).clock = s.clock − 1 ∧
  (dec_clock s).len_reg = s.len_reg ∧ (dec_clock s).len2_reg = s.len2_reg ∧ (dec_clock s).link_reg = s.link_reg ∧
  (dec_clock s).code = s.code ∧ (dec_clock s).ptr_reg = s.ptr_reg ∧ (dec_clock s).ptr2_reg = s.ptr2_reg ∧
  (dec_clock s).ffi = s.ffi ∧ (upd_pc x s).len_reg = s.len_reg ∧ (upd_pc x s).len2_reg = s.len2_reg ∧
  (upd_pc x s).link_reg = s.link_reg ∧ (upd_pc x s).code = s.code ∧ (upd_pc x s).ptr_reg = s.ptr_reg ∧
  (upd_pc x s).ptr2_reg = s.ptr2_reg ∧ (upd_pc x s).mem_domain = s.mem_domain ∧
  (upd_pc x s).shared_mem_domain = s.shared_mem_domain ∧ ((upd_pc x s).failed ⇔ s.failed) ∧ ((upd_pc x s).be ⇔ s.be) ∧
  (upd_pc x s).mem = s.mem ∧ (upd_pc x s).regs = s.regs ∧ (upd_pc x s).fp_regs = s.fp_regs ∧ (upd_pc x s).ffi = s.ffi ∧
  (inc_pc s).ptr_reg = s.ptr_reg ∧ (inc_pc s).ptr2_reg = s.ptr2_reg ∧ (inc_pc s).len_reg = s.len_reg ∧
  (inc_pc s).len2_reg = s.len2_reg ∧ (inc_pc s).link_reg = s.link_reg ∧ (inc_pc s).code = s.code ∧
  ((inc_pc s).be ⇔ s.be) ∧ ((inc_pc s).failed ⇔ s.failed) ∧ (inc_pc s).mem_domain = s.mem_domain ∧
  (inc_pc s).shared_mem_domain = s.shared_mem_domain ∧ (inc_pc s).io_regs = s.io_regs ∧
  (inc_pc s).io_fp_regs = s.io_fp_regs ∧ (inc_pc s).cc_regs = s.cc_regs ∧ (inc_pc s).cc_fp_regs = s.cc_fp_regs ∧
  (inc_pc s).compile = s.compile ∧ (inc_pc s).compile_oracle = s.compile_oracle ∧
  (inc_pc s).code_buffer = s.code_buffer ∧ (inc_pc s).mem = s.mem ∧ (inc_pc s).regs = s.regs ∧
  (inc_pc s).fp_regs = s.fp_regs ∧ (inc_pc s).pc = s.pc + 1 ∧ (inc_pc s).ffi = s.ffi -/
theorem update_simps {α β γ : Type} (x : Nat) (s : state β γ α) :
    state.ffi (upd_pc x s) = state.ffi s ∧
      state.ffi (dec_clock s) = state.ffi s ∧
        state.pc (upd_pc x s) = x ∧
          state.pc (dec_clock s) = state.pc s ∧
            state.clock (upd_pc x s) = state.clock s ∧
              state.ffi (upd_pc x s) = state.ffi s ∧
                state.clock (dec_clock s) = state.clock s - 1 ∧
                  state.len_reg (dec_clock s) = state.len_reg s ∧
                    state.len2_reg (dec_clock s) = state.len2_reg s ∧
                      state.link_reg (dec_clock s) = state.link_reg s ∧
                        state.code (dec_clock s) = state.code s ∧
                          state.ptr_reg (dec_clock s) = state.ptr_reg s ∧
                            state.ptr2_reg (dec_clock s) = state.ptr2_reg s ∧
                              state.ffi (dec_clock s) = state.ffi s ∧
                                state.len_reg (upd_pc x s) = state.len_reg s ∧
                                  state.len2_reg (upd_pc x s) = state.len2_reg s ∧
                                    state.link_reg (upd_pc x s) = state.link_reg s ∧
                                      state.code (upd_pc x s) = state.code s ∧
                                        state.ptr_reg (upd_pc x s) = state.ptr_reg s ∧
                                          state.ptr2_reg (upd_pc x s) = state.ptr2_reg s ∧
                                            state.mem_domain (upd_pc x s) = state.mem_domain s ∧
                                              state.shared_mem_domain (upd_pc x s) = state.shared_mem_domain s ∧
                                                state.failed (upd_pc x s) = state.failed s ∧
                                                  state.be (upd_pc x s) = state.be s ∧
                                                    state.mem (upd_pc x s) = state.mem s ∧
                                                      state.regs (upd_pc x s) = state.regs s ∧
                                                        state.fp_regs (upd_pc x s) = state.fp_regs s ∧
                                                          state.ffi (upd_pc x s) = state.ffi s ∧
                                                            state.ptr_reg (inc_pc s) = state.ptr_reg s ∧
                                                              state.ptr2_reg (inc_pc s) = state.ptr2_reg s ∧
                                                                state.len_reg (inc_pc s) = state.len_reg s ∧
                                                                  state.len2_reg (inc_pc s) = state.len2_reg s ∧
                                                                    state.link_reg (inc_pc s) = state.link_reg s ∧
                                                                      state.code (inc_pc s) = state.code s ∧
                                                                        state.be (inc_pc s) = state.be s ∧
                                                                          state.failed (inc_pc s) = state.failed s ∧
                                                                            state.mem_domain (inc_pc s) =
                                                                                state.mem_domain s ∧
                                                                              state.shared_mem_domain (inc_pc s) =
                                                                                  state.shared_mem_domain s ∧
                                                                                state.io_regs (inc_pc s) =
                                                                                    state.io_regs s ∧
                                                                                  state.io_fp_regs (inc_pc s) =
                                                                                      state.io_fp_regs s ∧
                                                                                    state.cc_regs (inc_pc s) =
                                                                                        state.cc_regs s ∧
                                                                                      state.cc_fp_regs (inc_pc s) =
                                                                                          state.cc_fp_regs s ∧
                                                                                        state.compile (inc_pc s) =
                                                                                            state.compile s ∧
                                                                                          state.compile_oracle
                                                                                                (inc_pc s) =
                                                                                              state.compile_oracle s ∧
                                                                                            state.code_buffer (inc_pc s) =
                                                                                                state.code_buffer s ∧
                                                                                              state.mem (inc_pc s) =
                                                                                                  state.mem s ∧
                                                                                                state.regs (inc_pc s) =
                                                                                                    state.regs s ∧
                                                                                                  state.fp_regs
                                                                                                        (inc_pc s) =
                                                                                                      state.fp_regs s ∧
                                                                                                    state.pc (inc_pc s) =
                                                                                                        state.pc s + 1 ∧
                                                                                                      state.ffi
                                                                                                          (inc_pc s) =
                                                                                                        state.ffi s := by
  simp [upd_pc, dec_clock, inc_pc]

/- HOL4: (binop_upd a b c d x).mem_domain = x.mem_domain ∧ (binop_upd a b c d x).shared_mem_domain = x.shared_mem_domain ∧
  (binop_upd a b c d x).ptr_reg = x.ptr_reg ∧ (binop_upd a b c d x).ptr2_reg = x.ptr2_reg ∧
  (binop_upd a b c d x).len_reg = x.len_reg ∧ (binop_upd a b c d x).len2_reg = x.len2_reg ∧
  (binop_upd a b c d x).link_reg = x.link_reg ∧ (binop_upd a b c d x).code = x.code ∧
  ((binop_upd a b c d x).be ⇔ x.be) ∧ (binop_upd a b c d x).mem = x.mem ∧ (binop_upd a b c d x).io_regs = x.io_regs ∧
  (binop_upd a b c d x).io_fp_regs = x.io_fp_regs ∧ (binop_upd a b c d x).cc_regs = x.cc_regs ∧
  (binop_upd a b c d x).cc_fp_regs = x.cc_fp_regs ∧ (binop_upd a b c d x).compile = x.compile ∧
  (binop_upd a b c d x).compile_oracle = x.compile_oracle ∧ (binop_upd a b c d x).code_buffer = x.code_buffer ∧
  (binop_upd a b c d x).pc = x.pc ∧ (binop_upd a b c d x).ffi = x.ffi -/
theorem binop_upd_consts {α β γ : Type} (a : Nat) (b : binop) (c : word α) (d : word α) (x : state α β γ) :
    state.mem_domain (binop_upd a b c d x) = state.mem_domain x ∧
      state.shared_mem_domain (binop_upd a b c d x) = state.shared_mem_domain x ∧
        state.ptr_reg (binop_upd a b c d x) = state.ptr_reg x ∧
          state.ptr2_reg (binop_upd a b c d x) = state.ptr2_reg x ∧
            state.len_reg (binop_upd a b c d x) = state.len_reg x ∧
              state.len2_reg (binop_upd a b c d x) = state.len2_reg x ∧
                state.link_reg (binop_upd a b c d x) = state.link_reg x ∧
                  state.code (binop_upd a b c d x) = state.code x ∧
                    state.be (binop_upd a b c d x) = state.be x ∧
                      state.mem (binop_upd a b c d x) = state.mem x ∧
                        state.io_regs (binop_upd a b c d x) = state.io_regs x ∧
                          state.io_fp_regs (binop_upd a b c d x) = state.io_fp_regs x ∧
                            state.cc_regs (binop_upd a b c d x) = state.cc_regs x ∧
                              state.cc_fp_regs (binop_upd a b c d x) = state.cc_fp_regs x ∧
                                state.compile (binop_upd a b c d x) = state.compile x ∧
                                  state.compile_oracle (binop_upd a b c d x) = state.compile_oracle x ∧
                                    state.code_buffer (binop_upd a b c d x) = state.code_buffer x ∧
                                      state.pc (binop_upd a b c d x) = state.pc x ∧
                                        state.ffi (binop_upd a b c d x) = state.ffi x := by
  cases b <;> simp [binop_upd, upd_reg]

/- HOL4: (arith_upd a x).mem_domain = x.mem_domain ∧ (arith_upd a x).shared_mem_domain = x.shared_mem_domain ∧
  (arith_upd a x).ptr_reg = x.ptr_reg ∧ (arith_upd a x).ptr2_reg = x.ptr2_reg ∧ (arith_upd a x).len_reg = x.len_reg ∧
  (arith_upd a x).len2_reg = x.len2_reg ∧ (arith_upd a x).link_reg = x.link_reg ∧ (arith_upd a x).code = x.code ∧
  ((arith_upd a x).be ⇔ x.be) ∧ (arith_upd a x).mem = x.mem ∧ (arith_upd a x).io_regs = x.io_regs ∧
  (arith_upd a x).io_fp_regs = x.io_fp_regs ∧ (arith_upd a x).cc_regs = x.cc_regs ∧
  (arith_upd a x).cc_fp_regs = x.cc_fp_regs ∧ (arith_upd a x).compile = x.compile ∧
  (arith_upd a x).compile_oracle = x.compile_oracle ∧ (arith_upd a x).code_buffer = x.code_buffer ∧
  (arith_upd a x).pc = x.pc ∧ (arith_upd a x).ffi = x.ffi -/
theorem arith_upd_consts {α β γ : Type} (a : arith) (x : state α β γ) :
    state.mem_domain (arith_upd a x) = state.mem_domain x ∧
      state.shared_mem_domain (arith_upd a x) = state.shared_mem_domain x ∧
        state.ptr_reg (arith_upd a x) = state.ptr_reg x ∧
          state.ptr2_reg (arith_upd a x) = state.ptr2_reg x ∧
            state.len_reg (arith_upd a x) = state.len_reg x ∧
              state.len2_reg (arith_upd a x) = state.len2_reg x ∧
                state.link_reg (arith_upd a x) = state.link_reg x ∧
                  state.code (arith_upd a x) = state.code x ∧
                    state.be (arith_upd a x) = state.be x ∧
                      state.mem (arith_upd a x) = state.mem x ∧
                        state.io_regs (arith_upd a x) = state.io_regs x ∧
                          state.io_fp_regs (arith_upd a x) = state.io_fp_regs x ∧
                            state.cc_regs (arith_upd a x) = state.cc_regs x ∧
                              state.cc_fp_regs (arith_upd a x) = state.cc_fp_regs x ∧
                                state.compile (arith_upd a x) = state.compile x ∧
                                  state.compile_oracle (arith_upd a x) = state.compile_oracle x ∧
                                    state.code_buffer (arith_upd a x) = state.code_buffer x ∧
                                      state.pc (arith_upd a x) = state.pc x ∧ state.ffi (arith_upd a x) = state.ffi x := by
  cases a <;> (repeat' (first | split | simp [arith_upd, binop_upd, upd_reg, assert,
    mem_op, mem_load, mem_store, mem_load_byte, mem_store_byte, mem_load32, mem_store32, dec_clock]))

/- HOL4: (fp_upd f x).mem_domain = x.mem_domain ∧ (fp_upd f x).shared_mem_domain = x.shared_mem_domain ∧
  (fp_upd f x).ptr_reg = x.ptr_reg ∧ (fp_upd f x).len_reg = x.len_reg ∧ (fp_upd f x).ptr2_reg = x.ptr2_reg ∧
  (fp_upd f x).len2_reg = x.len2_reg ∧ (fp_upd f x).link_reg = x.link_reg ∧ (fp_upd f x).code = x.code ∧
  (fp_upd f x).cc_regs = x.cc_regs ∧ (fp_upd f x).cc_fp_regs = x.cc_fp_regs ∧ (fp_upd f x).code_buffer = x.code_buffer ∧
  (fp_upd f x).compile = x.compile ∧ (fp_upd f x).compile_oracle = x.compile_oracle ∧ ((fp_upd f x).be ⇔ x.be) ∧
  (fp_upd f x).mem = x.mem ∧ (fp_upd f x).io_regs = x.io_regs ∧ (fp_upd f x).io_fp_regs = x.io_fp_regs ∧
  (fp_upd f x).pc = x.pc ∧ (fp_upd f x).ffi = x.ffi -/
theorem fp_upd_consts {α β γ : Type} (f : fp) (x : state α β γ) :
    state.mem_domain (fp_upd f x) = state.mem_domain x ∧
      state.shared_mem_domain (fp_upd f x) = state.shared_mem_domain x ∧
        state.ptr_reg (fp_upd f x) = state.ptr_reg x ∧
          state.len_reg (fp_upd f x) = state.len_reg x ∧
            state.ptr2_reg (fp_upd f x) = state.ptr2_reg x ∧
              state.len2_reg (fp_upd f x) = state.len2_reg x ∧
                state.link_reg (fp_upd f x) = state.link_reg x ∧
                  state.code (fp_upd f x) = state.code x ∧
                    state.cc_regs (fp_upd f x) = state.cc_regs x ∧
                      state.cc_fp_regs (fp_upd f x) = state.cc_fp_regs x ∧
                        state.code_buffer (fp_upd f x) = state.code_buffer x ∧
                          state.compile (fp_upd f x) = state.compile x ∧
                            state.compile_oracle (fp_upd f x) = state.compile_oracle x ∧
                              state.be (fp_upd f x) = state.be x ∧
                                state.mem (fp_upd f x) = state.mem x ∧
                                  state.io_regs (fp_upd f x) = state.io_regs x ∧
                                    state.io_fp_regs (fp_upd f x) = state.io_fp_regs x ∧
                                      state.pc (fp_upd f x) = state.pc x ∧ state.ffi (fp_upd f x) = state.ffi x := by
  cases f <;> (repeat' (first | split | simp [fp_upd, upd_reg, labSem.upd_fp_reg, assert, dec_clock]))

/- HOL4: ∀x2. ¬is_Label x2 ⇒ LENGTH (line_bytes x2) = line_length x2 -/
theorem LENGTH_line_bytes (x2 : line) : ¬is_Label x2 → LENGTH (line_bytes x2) = line_length x2 := by
  cases x2 <;> simp [is_Label, line_bytes, line_length]

/- HOL4: (pair_CASE p f = v ⇔ ∃x y. p = (x,y) ∧ f x y = v) ∧
  ((if x then t1 else t2) = v ⇔ (x ⇔ T) ∧ t1 = v ∨ (x ⇔ F) ∧ t2 = v) ∧
  (line_CASE x f f0 f1 = v ⇔
   (∃n n0 n1. x = Label n n0 n1 ∧ f n n0 n1 = v) ∨ (∃a l n. x = Asm a l n ∧ f0 a l n = v) ∨
   ∃a i l n. x = LabAsm a i l n ∧ f1 a i l n = v) ∧
  (option_CASE x v f = v' ⇔ x = NONE ∧ v = v' ∨ ∃a. x = SOME a ∧ f a = v') ∧
  (asm_with_lab_CASE x f f0 f1 f2 f3 v v0 = v' ⇔
   (∃l. x = Jump l ∧ f l = v') ∨ (∃c n r l. x = JumpCmp c n r l ∧ f0 c n r l = v') ∨ (∃l. x = Call l ∧ f1 l = v') ∨
   (∃n l. x = LocValue n l ∧ f2 n l = v') ∨ (∃m. x = CallFFI m ∧ f3 m = v') ∨ x = Install ∧ v = v' ∨ x = Halt ∧ v0 = v') ∧
  (asm_or_shmem_CASE x f f0 = v ⇔ (∃a. x = Asmi a ∧ f a = v) ∨ ∃m n a. x = ShareMem m n a ∧ f0 m n a = v) ∧
  (asm_CASE x f f0 f1 f2 f3 f4 = v ⇔
   (∃i. x = Inst i ∧ f i = v) ∨ (∃i. x = Jump i ∧ f0 i = v) ∨ (∃c n r i. x = JumpCmp c n r i ∧ f1 c n r i = v) ∨
   (∃i. x = Call i ∧ f2 i = v) ∨ (∃n. x = JumpReg n ∧ f3 n = v) ∨ ∃n i. x = Loc n i ∧ f4 n i = v) ∧
  (word_loc_CASE x f f0 = v ⇔ (∃c. x = Word c ∧ f c = v) ∨ ∃n n0. x = Loc n n0 ∧ f0 n n0 = v) ∧
  (list_CASE x v f = v' ⇔ x = [] ∧ v = v' ∨ ∃a l. x = a::l ∧ f a l = v') ∧
  (sec_CASE x f = v ⇔ ∃n l m. x = Section n l m ∧ f n l m = v) ∧
  (ffi_result_CASE x f f0 = v ⇔ (∃f' l. x = FFI_return f' l ∧ f f' l = v) ∨ ∃f'. x = FFI_final f' ∧ f0 f' = v) -/
theorem case_eq_thms {α β γ ffi : Type} (p : β × γ) (f : β → γ → α) (v : α) (x : Prop) (t1 : α) (t2 : α) :
    ∀ (x_1 : line) (f_1 : Nat → Nat → Nat → α) (f0 : asm_or_shmem → List (word (Fin 8)) → Nat → α)
      (f1 : asm_with_lab → Int → List (word (Fin 8)) → Nat → α) (x_2 : Option α) (v_1 : β) (f_2 : α → β) (v' : β)
      (x_3 : asm_with_lab) (f_3 : lab → α) (f0_1 : cmp → Nat → asm.reg_imm → lab → α) (f1_1 : lab → α)
      (f2 : Nat → lab → α) (f3 : mlstring → α) (v0 v'_1 : α) (x_4 : asm_or_shmem) (f_4 : asm → α)
      (f0_2 : memop → Nat → asm.addr → α) (x_5 : asm) (f_5 : asm.inst → α) (f0_3 : Int → α)
      (f1_2 : cmp → Nat → asm.reg_imm → Int → α) (f2_1 : Int → α) (f3_1 : Nat → α) (f4 : Nat → Int → α) (x_6 : word_loc α)
      (f_6 : word α → β) (f0_4 : Nat → Nat → β) (x_7 : List α) (f_7 : α → List α → β) (x_8 : sec)
      (f_8 : Nat → List line → metadata → α) (x_9 : ffi_result ffi) (f_9 : ffi_state ffi → List (word (Fin 8)) → α)
      (f0_5 : final_event → α),
      (((match p with
            | (x, x_10) => f x x_10) =
            v) =
          ∃ x y, p = (x, y) ∧ f x y = v) ∧
        ((if x then t1 else t2) = v) = (x = True ∧ t1 = v ∨ x = False ∧ t2 = v) ∧
          ((match x_1 with
                | .Label x x_10 x_11 => f_1 x x_10 x_11
                | .Asm x x_10 x_11 => f0 x x_10 x_11
                | .LabAsm x x_10 x_11 x_12 => f1 x x_10 x_11 x_12) =
                v) =
              ((∃ n n0 n1, x_1 = Label n n0 n1 ∧ f_1 n n0 n1 = v) ∨
                (∃ a l n, x_1 = Asm a l n ∧ f0 a l n = v) ∨ ∃ a i l n, x_1 = LabAsm a i l n ∧ f1 a i l n = v) ∧
            ((match x_2 with
                  | none => v_1
                  | some x => f_2 x) =
                  v') =
                (x_2 = none ∧ v_1 = v' ∨ ∃ a, x_2 = some a ∧ f_2 a = v') ∧
              ((match x_3 with
                    | .Jump x => f_3 x
                    | .JumpCmp x x_10 x_11 x_12 => f0_1 x x_10 x_11 x_12
                    | .Call x => f1_1 x
                    | .LocValue x x_10 => f2 x x_10
                    | .CallFFI x => f3 x
                    | .Install => v
                    | .Halt => v0) =
                    v'_1) =
                  ((∃ l, x_3 = labLang.Jump l ∧ f_3 l = v'_1) ∨
                    (∃ c n r l, x_3 = labLang.JumpCmp c n r l ∧ f0_1 c n r l = v'_1) ∨
                      (∃ l, x_3 = labLang.Call l ∧ f1_1 l = v'_1) ∨
                        (∃ n l, x_3 = LocValue n l ∧ f2 n l = v'_1) ∨
                          (∃ m, x_3 = CallFFI m ∧ f3 m = v'_1) ∨ x_3 = Install ∧ v = v'_1 ∨ x_3 = Halt ∧ v0 = v'_1) ∧
                ((match x_4 with
                      | .Asmi x => f_4 x
                      | .ShareMem x x_10 x_11 => f0_2 x x_10 x_11) =
                      v) =
                    ((∃ a, x_4 = Asmi a ∧ f_4 a = v) ∨ ∃ m n a, x_4 = ShareMem m n a ∧ f0_2 m n a = v) ∧
                  ((match x_5 with
                        | .Inst x => f_5 x
                        | .Jump x => f0_3 x
                        | .JumpCmp x x_10 x_11 x_12 => f1_2 x x_10 x_11 x_12
                        | .Call x => f2_1 x
                        | .JumpReg x => f3_1 x
                        | .Loc x x_10 => f4 x x_10) =
                        v) =
                      ((∃ i, x_5 = Inst i ∧ f_5 i = v) ∨
                        (∃ i, x_5 = asm.Jump i ∧ f0_3 i = v) ∨
                          (∃ c n r i, x_5 = asm.JumpCmp c n r i ∧ f1_2 c n r i = v) ∨
                            (∃ i, x_5 = asm.Call i ∧ f2_1 i = v) ∨
                              (∃ n, x_5 = JumpReg n ∧ f3_1 n = v) ∨ ∃ n i, x_5 = asm.Loc n i ∧ f4 n i = v) ∧
                    ((match x_6 with
                          | .Word x => f_6 x
                          | .Loc x x_10 => f0_4 x x_10) =
                          v_1) =
                        ((∃ c, x_6 = Word c ∧ f_6 c = v_1) ∨ ∃ n n0, x_6 = wordSem.Loc n n0 ∧ f0_4 n n0 = v_1) ∧
                      ((match x_7 with
                            | [] => v_1
                            | x :: x_10 => f_7 x x_10) =
                            v') =
                          (x_7 = [] ∧ v_1 = v' ∨ ∃ a l, x_7 = a :: l ∧ f_7 a l = v') ∧
                        (((match x_8 with
                              | .Section x x_10 x_11 => f_8 x x_10 x_11) =
                              v) =
                            ∃ n l m, x_8 = Section n l m ∧ f_8 n l m = v) ∧
                          ((match x_9 with
                              | .FFI_return x x_10 => f_9 x x_10
                              | .FFI_final x => f0_5 x) =
                              v) =
                            ((∃ f' l, x_9 = FFI_return f' l ∧ f_9 f' l = v) ∨ ∃ f', x_9 = FFI_final f' ∧ f0_5 f' = v) := by
  intro x₁ _ _ _ x₂ _ _ _ x₃ _ _ _ _ _ _ _ x₄ _ _ x₅ _ _ _ _ _ _ x₆ _ _ x₇ _ x₈ _ x₉ _ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · cases p <;> simp [and_assoc, exists_and_left]
  · by_cases h : x <;> simp [h]
  · cases x₁ <;> simp [and_assoc, exists_and_left]
  · cases x₂ <;> simp
  · cases x₃ <;> simp [and_assoc, exists_and_left]
  · cases x₄ <;> simp [and_assoc, exists_and_left]
  · cases x₅ <;> simp [and_assoc, exists_and_left]
  · cases x₆ <;> simp [and_assoc, exists_and_left]
  · cases x₇ <;> simp [and_assoc, exists_and_left]
  · cases x₈ <;> simp [and_assoc, exists_and_left]
  · cases x₉ <;> simp [and_assoc, exists_and_left]

/- HOL4: ∀s1 r s2. evaluate s1 = (r,s2) ⇒ s1.ffi.io_events ≼ s2.ffi.io_events -/
theorem evaluate_io_events_mono {α β γ : Type} (s1 : state α β γ) (r : machine_result) (s2 : state α β γ) :
    evaluate s1 = (r, s2) → isPREFIX (ffi_state.io_events (state.ffi s1)) (ffi_state.io_events (state.ffi s2)) := by
  intro h
  obtain ⟨xs, hx⟩ := Aux.M20Hand.evaluate_grows s1
  rw [h] at hx
  rw [hx]; exact Aux.M20Hand.prefix_append _ xs

/- HOL4: ∀s res r k.
    evaluate s = (res,r) ∧ res ≠ TimeOut ⇒ evaluate (s with clock := s.clock + k) = (res,r with clock := r.clock + k) -/
theorem evaluate_ADD_clock {α β γ : Type} (s : state α β γ) (res : machine_result) (r : state α β γ) (k : Nat) :
    evaluate s = (res, r) ∧ ¬res = machine_result.TimeOut →
      evaluate { s with clock := state.clock s + k } = (res, { r with clock := state.clock r + k }) := by
  rintro ⟨h, hr⟩
  have := Aux.M20Hand.evaluate_extend k s (by rw [h]; exact hr)
  rw [h] at this
  exact this

/- HOL4: addr a (s with clock := extra + s.clock) = addr a s -/
theorem addr_add_clock_eq {α β γ : Type} (a : asm.addr) (extra : Nat) (s : state α β γ) :
    labSem.addr a { s with clock := extra + state.clock s } = labSem.addr a s := by
  cases a <;> rfl

/- HOL4: (s.clock ≠ 0 ∧ share_mem_op m n a s = NONE ⇒ share_mem_op m n a (s with clock := extra + s.clock) = NONE) ∧
  (s.clock ≠ 0 ∧ share_mem_op m n a s = SOME (FFI_return f l',r) ⇒
   share_mem_op m n a (s with clock := extra + s.clock) = SOME (FFI_return f l',r with clock := extra + r.clock)) ∧
  (s.clock ≠ 0 ∧ share_mem_op m n a s = SOME (FFI_final f2,r2) ⇒
   share_mem_op m n a (s with clock := extra + s.clock) = SOME (FFI_final f2,r2 with clock := extra + r2.clock)) -/
theorem share_mem_op_add_clock_same {α β γ : Type} (s : state α β γ) (m : memop) (n : Nat) (a : asm.addr) (extra : Nat) (f : ffi_state γ) (l' : List (word (Fin 8))) (r : state α β γ) (f2 : final_event) (r2 : state α β γ) :
    (¬state.clock s = 0 ∧ share_mem_op m n a s = none →
        share_mem_op m n a { s with clock := extra + state.clock s } = none) ∧
      (¬state.clock s = 0 ∧ share_mem_op m n a s = some (FFI_return f l', r) →
          share_mem_op m n a { s with clock := extra + state.clock s } =
            some (FFI_return f l', { r with clock := extra + state.clock r })) ∧
        (¬state.clock s = 0 ∧ share_mem_op m n a s = some (FFI_final f2, r2) →
          share_mem_op m n a { s with clock := extra + state.clock s } =
            some (FFI_final f2, { r2 with clock := extra + state.clock r2 })) := by
  have hl : ∀ (q : Nat), ¬state.clock s = 0 →
      share_mem_load n a { s with clock := extra + state.clock s } q =
        (share_mem_load n a s q).map (fun p => (p.1, { p.2 with clock := extra + state.clock p.2 })) := by
    intro q h0
    have h1 : extra + state.clock s - 1 = extra + (state.clock s - 1) := by omega
    have ha : labSem.addr a { s with clock := extra + state.clock s } = labSem.addr a s := by cases a <;> rfl
    unfold share_mem_load
    rw [ha]
    repeat' split
    all_goals simp_all
  have hs : ∀ (q : Nat), ¬state.clock s = 0 →
      share_mem_store n a { s with clock := extra + state.clock s } q =
        (share_mem_store n a s q).map (fun p => (p.1, { p.2 with clock := extra + state.clock p.2 })) := by
    intro q h0
    have h1 : extra + state.clock s - 1 = extra + (state.clock s - 1) := by omega
    have ha : labSem.addr a { s with clock := extra + state.clock s } = labSem.addr a s := by cases a <;> rfl
    unfold share_mem_store
    rw [ha]
    repeat' split
    all_goals simp_all [inc_pc, dec_clock]
  have hm : ¬state.clock s = 0 →
      share_mem_op m n a { s with clock := extra + state.clock s } =
        (share_mem_op m n a s).map (fun p => (p.1, { p.2 with clock := extra + state.clock p.2 })) := by
    intro h0
    cases m <;> simp only [share_mem_op] <;> first | exact hl _ h0 | exact hs _ h0
  refine ⟨?_, ?_, ?_⟩ <;> rintro ⟨h0, h⟩ <;> rw [hm h0, h] <;> rfl

/- HOL4: ∀s. (SND (evaluate s)).ffi.io_events ≼ (SND (evaluate (s with clock := s.clock + extra))).ffi.io_events -/
theorem evaluate_add_clock_io_events_mono {α β γ : Type} (extra : Nat) (s : state α β γ) :
    isPREFIX (ffi_state.io_events (state.ffi (Prod.snd (evaluate s))))
      (ffi_state.io_events (state.ffi (Prod.snd (evaluate { s with clock := state.clock s + extra })))) := by
  obtain ⟨xs, hx⟩ := Aux.M20Hand.evaluate_extend_grows extra s
  exact Eq.mpr (congrArg (HOL.isPREFIX _) hx) (Aux.M20Hand.prefix_append _ xs)

/- HOL4: (align_dm s).clock = s.clock ∧ (align_dm s).pc = s.pc ∧ (align_dm s).code = s.code ∧ (align_dm s).mem = s.mem ∧
  (align_dm s).shared_mem_domain = s.shared_mem_domain ∧ ((align_dm s).be ⇔ s.be) ∧ (align_dm s).len_reg = s.len_reg ∧
  (align_dm s).link_reg = s.link_reg ∧ (align_dm s).ptr_reg = s.ptr_reg ∧ (align_dm s).ptr2_reg = s.ptr2_reg ∧
  (align_dm s).len2_reg = s.len2_reg ∧ (align_dm s).io_regs = s.io_regs ∧ (align_dm s).io_fp_regs = s.io_fp_regs ∧
  (align_dm s).code_buffer = s.code_buffer ∧ (align_dm s).compile = s.compile ∧
  (align_dm s).compile_oracle = s.compile_oracle ∧ (align_dm s).ffi = s.ffi ∧ ((align_dm s).failed ⇔ s.failed) -/
theorem align_dm_const {α β γ : Type} (s : state α β γ) :
    state.clock (align_dm s) = state.clock s ∧
      state.pc (align_dm s) = state.pc s ∧
        state.code (align_dm s) = state.code s ∧
          state.mem (align_dm s) = state.mem s ∧
            state.shared_mem_domain (align_dm s) = state.shared_mem_domain s ∧
              state.be (align_dm s) = state.be s ∧
                state.len_reg (align_dm s) = state.len_reg s ∧
                  state.link_reg (align_dm s) = state.link_reg s ∧
                    state.ptr_reg (align_dm s) = state.ptr_reg s ∧
                      state.ptr2_reg (align_dm s) = state.ptr2_reg s ∧
                        state.len2_reg (align_dm s) = state.len2_reg s ∧
                          state.io_regs (align_dm s) = state.io_regs s ∧
                            state.io_fp_regs (align_dm s) = state.io_fp_regs s ∧
                              state.code_buffer (align_dm s) = state.code_buffer s ∧
                                state.compile (align_dm s) = state.compile s ∧
                                  state.compile_oracle (align_dm s) = state.compile_oracle s ∧
                                    state.ffi (align_dm s) = state.ffi s ∧ state.failed (align_dm s) = state.failed s := by
  simp [align_dm]

/- HOL4: align_dm (s with clock := k) = align_dm s with clock := k -/
theorem align_dm_with_clock {α β γ : Type} (k : Nat) (s : state α β γ) :
    align_dm { s with clock := k } = { align_dm s with clock := k } := by
  rfl

/- HOL4: asm_fetch (align_dm s) = asm_fetch s -/
theorem asm_fetch_align_dm {α β γ : Type} (s : state α β γ) : asm_fetch (align_dm s) = asm_fetch s := by
  rfl

/- HOL4: read_reg n (align_dm s) = read_reg n s -/
theorem read_reg_align_dm {α β γ : Type} (s : state α β γ) (n : Nat) :
    state.regs (align_dm s) n = state.regs s n := by
  rfl

/- HOL4: upd_reg x y (align_dm s) = align_dm (upd_reg x y s) -/
theorem upd_reg_align_dm {α β γ : Type} (x : Nat) (y : word_loc α) (s : state α β γ) :
    upd_reg x y (align_dm s) = align_dm (upd_reg x y s) := by
  simp [upd_reg, align_dm]

/- HOL4: upd_mem x y (align_dm s) = align_dm (upd_mem x y s) -/
theorem upd_mem_align_dm {α β γ : Type} (x : word α) (y : word_loc α) (s : state α β γ) :
    upd_mem x y (align_dm s) = align_dm (upd_mem x y s) := by
  simp [upd_mem, align_dm]

/- HOL4: binop_upd x y z w (align_dm s) = align_dm (binop_upd x y z w s) -/
theorem binop_upd_align_dm {α β γ : Type} (x : Nat) (y : binop) (z : word α) (w : word α) (s : state α β γ) :
    binop_upd x y z w (align_dm s) = align_dm (binop_upd x y z w s) := by
  cases y <;> simp [binop_upd, upd_reg, align_dm]

/- HOL4: reg_imm r (align_dm s) = reg_imm r s -/
theorem reg_imm_align_dm {α β γ : Type} (r : asm.reg_imm) (s : state α β γ) :
    labSem.reg_imm r (align_dm s) = labSem.reg_imm r s := by
  cases r <;> rfl

/- HOL4: assert b (align_dm s) = align_dm (assert b s) -/
theorem assert_align_dm {α β γ : Type} (b : Prop) (s : state α β γ) :
    assert b (align_dm s) = align_dm (assert b s) := by
  simp [assert, align_dm]

/- HOL4: arith_upd x (align_dm s) = align_dm (arith_upd x s) -/
theorem arith_upd_align_dm {α β γ : Type} (x : arith) (s : state α β γ) :
    arith_upd x (align_dm s) = align_dm (arith_upd x s) := by
  cases x <;> (simp only [arith_upd, reg_imm_align_dm, read_reg_align_dm] <;>
    repeat' (first | split | simp_all [binop_upd, upd_reg, assert, align_dm,
      mem_op, mem_load, mem_store,
      mem_load_byte, mem_store_byte, mem_load32, mem_store32]))

/- HOL4: fp_upd f (align_dm s) = align_dm (fp_upd f s) -/
theorem fp_upd_align_dm {α β γ : Type} (f : fp) (s : state α β γ) :
    fp_upd f (align_dm s) = align_dm (fp_upd f s) := by
  cases f <;> (repeat' (first | split | simp [fp_upd, labSem.upd_fp_reg,
    labSem.read_fp_reg, upd_reg, assert, align_dm]))

/- HOL4: addr a (align_dm s) = addr a s -/
theorem addr_align_dm {α β γ : Type} (a : asm.addr) (s : state α β γ) :
    labSem.addr a (align_dm s) = labSem.addr a s := by
  cases a <;> rfl

/- HOL4: good_dimindex (:α) ⇒ mem_load n a (align_dm s) = align_dm (mem_load n a s) -/
theorem mem_load_align_dm {α γ ffi : Type} (n : Nat) (a : asm.addr) (s : state α γ ffi) :
    good_dimindex α → mem_load n a (align_dm s) = align_dm (mem_load n a s) := by
  intro h
  unfold mem_load
  rw [addr_align_dm]
  simp only [align_dm, Aux.M20PartB.word_domain h]
  split <;> rfl

/- HOL4: mem_load_32 s.mem s.mem_domain be x = SOME y ⇒ mem_load_32 s.mem (align_dm s).mem_domain be x = SOME y -/
theorem mem_load_32_align_dm {α β γ : Type} (s : state α β γ) (be : Prop) (x : word α) (y : word (Fin 32)) :
    mem_load_32 (state.mem s) (state.mem_domain s) be x = some y →
      mem_load_32 (state.mem s) (state.mem_domain (align_dm s)) be x = some y := by
  simp only [align_dm, Aux.M20PartB.load32, imp_self]

/- HOL4: good_dimindex (:α) ⇒ mem_load32 n a (align_dm s) = align_dm (mem_load32 n a s) -/
theorem mem_load32_align_dm {α γ ffi : Type} (n : Nat) (a : asm.addr) (s : state α γ ffi) :
    good_dimindex α → mem_load32 n a (align_dm s) = align_dm (mem_load32 n a s) := by
  intro _
  unfold mem_load32
  rw [addr_align_dm]
  simp only [align_dm, Aux.M20PartB.load32]
  split <;> first | rfl | (split <;> first | rfl | (split <;> rfl))

/- HOL4: mem_load_byte_aux s.mem s.mem_domain be x = SOME y ⇒ mem_load_byte_aux s.mem (align_dm s).mem_domain be x = SOME y -/
theorem mem_load_byte_aux_align_dm {α β γ : Type} (s : state α β γ) (be : Prop) (x : word α) (y : word (Fin 8)) :
    mem_load_byte_aux (state.mem s) (state.mem_domain s) be x = some y →
      mem_load_byte_aux (state.mem s) (state.mem_domain (align_dm s)) be x = some y := by
  simp only [align_dm, Aux.M20PartB.load8, imp_self]

/- HOL4: good_dimindex (:α) ⇒ mem_load_byte n a (align_dm s) = align_dm (mem_load_byte n a s) -/
theorem mem_load_byte_align_dm {α γ ffi : Type} (n : Nat) (a : asm.addr) (s : state α γ ffi) :
    good_dimindex α → mem_load_byte n a (align_dm s) = align_dm (mem_load_byte n a s) := by
  intro _
  unfold mem_load_byte
  rw [addr_align_dm]
  simp only [align_dm, Aux.M20PartB.load8]
  split <;> first | rfl | (split <;> first | rfl | (split <;> rfl))

/- HOL4: good_dimindex (:α) ⇒ mem_store n a (align_dm s) = align_dm (mem_store n a s) -/
theorem mem_store_align_dm {α γ ffi : Type} (n : Nat) (a : asm.addr) (s : state α γ ffi) :
    good_dimindex α → mem_store n a (align_dm s) = align_dm (mem_store n a s) := by
  intro h
  unfold mem_store
  rw [addr_align_dm]
  simp only [align_dm, Aux.M20PartB.word_domain h]
  split <;> rfl

/- HOL4: mem_store_32 mem s.mem_domain be x c = SOME y ⇒ mem_store_32 mem (align_dm s).mem_domain be x c = SOME y -/
theorem mem_store_32_align_dm {α β γ : Type} (mem : word α → word_loc α) (s : state α β γ) (be : Prop) (x : word α) (c : word (Fin 32)) (y : word α → word_loc α) :
    mem_store_32 mem (state.mem_domain s) be x c = some y →
      mem_store_32 mem (state.mem_domain (align_dm s)) be x c = some y := by
  simp only [align_dm, Aux.M20PartB.store32, imp_self]

/- HOL4: good_dimindex (:α) ⇒ mem_store32 n a (align_dm s) = align_dm (mem_store32 n a s) -/
theorem mem_store32_align_dm {α γ ffi : Type} (n : Nat) (a : asm.addr) (s : state α γ ffi) :
    good_dimindex α → mem_store32 n a (align_dm s) = align_dm (mem_store32 n a s) := by
  intro _
  unfold mem_store32
  rw [addr_align_dm]
  simp only [align_dm, Aux.M20PartB.store32]
  split <;> first | rfl | (split <;> first | rfl | (split <;> rfl))

/- HOL4: mem_store_byte_aux mem s.mem_domain be x c = SOME y ⇒ mem_store_byte_aux mem (align_dm s).mem_domain be x c = SOME y -/
theorem mem_store_byte_aux_align_dm {α β γ : Type} (mem : word α → word_loc α) (s : state α β γ) (be : Prop) (x : word α) (c : word (Fin 8)) (y : word α → word_loc α) :
    mem_store_byte_aux mem (state.mem_domain s) be x c = some y →
      mem_store_byte_aux mem (state.mem_domain (align_dm s)) be x c = some y := by
  simp only [align_dm, Aux.M20PartB.store8, imp_self]

/- HOL4: good_dimindex (:α) ⇒ mem_store_byte n a (align_dm s) = align_dm (mem_store_byte n a s) -/
theorem mem_store_byte_align_dm {α γ ffi : Type} (n : Nat) (a : asm.addr) (s : state α γ ffi) :
    good_dimindex α → mem_store_byte n a (align_dm s) = align_dm (mem_store_byte n a s) := by
  intro _
  unfold mem_store_byte
  rw [addr_align_dm]
  simp only [align_dm, Aux.M20PartB.store8]
  split <;> first | rfl | (split <;> first | rfl | (split <;> rfl))

/- HOL4: good_dimindex (:α) ⇒ mem_op m n a (align_dm s) = align_dm (mem_op m n a s) -/
theorem mem_op_align_dm {α γ ffi : Type} (m : memop) (n : Nat) (a : asm.addr) (s : state α γ ffi) :
    good_dimindex α → mem_op m n a (align_dm s) = align_dm (mem_op m n a s) := by
  intro h
  cases m <;> simp only [mem_op, mem_load_align_dm _ _ _ h, mem_store_align_dm _ _ _ h,
    mem_load32_align_dm _ _ _ h, mem_store32_align_dm _ _ _ h,
    mem_load_byte_align_dm _ _ _ h, mem_store_byte_align_dm _ _ _ h] <;> rfl

/- HOL4: good_dimindex (:α) ⇒ asm_inst i (align_dm s) = align_dm (asm_inst i s) -/
theorem asm_inst_align_dm {α γ ffi : Type} (i : asm.inst) (s : state α γ ffi) :
    good_dimindex α → asm_inst i (align_dm s) = align_dm (asm_inst i s) := by
  intro h
  cases i with
  | Arith x => exact Aux.M20PartB.arith x s
  | FP x => exact Aux.M20PartB.float x s
  | Mem m r a => exact mem_op_align_dm m r a s h
  | _ => rfl

/- HOL4: dec_clock (align_dm s) = align_dm (dec_clock s) -/
theorem dec_clock_align_dm {α β γ : Type} (s : state α β γ) :
    dec_clock (align_dm s) = align_dm (dec_clock s) := by
  rfl

/- HOL4: inc_pc (align_dm s) = align_dm (inc_pc s) -/
theorem inc_pc_align_dm {α β γ : Type} (s : state α β γ) : inc_pc (align_dm s) = align_dm (inc_pc s) := by
  rfl

/- HOL4: upd_pc p (align_dm s) = align_dm (upd_pc p s) -/
theorem upd_pc_align_dm {α β γ : Type} (p : Nat) (s : state α β γ) :
    upd_pc p (align_dm s) = align_dm (upd_pc p s) := by
  rfl

/- HOL4: get_pc_value x (align_dm s) = get_pc_value x s -/
theorem get_pc_value_align_dm {α β γ : Type} (x : lab) (s : state α β γ) :
    get_pc_value x (align_dm s) = get_pc_value x s := by
  rfl

/- HOL4: get_ret_Loc (align_dm s) = get_ret_Loc s -/
theorem get_ret_Loc_align_dm {α β γ δ : Type} (s : state β γ δ) :
    (get_ret_Loc (align_dm s) : Option (word_loc α)) = get_ret_Loc s := by
  rfl

/- HOL4: ∀y x.
    read_bytearray x y (mem_load_byte_aux s.mem (align_dm s).mem_domain s.be) =
    read_bytearray x y (mem_load_byte_aux s.mem s.mem_domain s.be) -/
theorem read_bytearray_mem_load_byte_aux_align_dm {α β γ : Type} (s : state α β γ) (y : Nat) (x : word α) :
    read_bytearray x y (mem_load_byte_aux (state.mem s) (state.mem_domain (align_dm s)) (state.be s)) =
      read_bytearray x y (mem_load_byte_aux (state.mem s) (state.mem_domain s) (state.be s)) := by
  simp only [align_dm, Aux.M20PartB.load8]

/- HOL4: code_buffer_install ptr len cptr (mem_load_byte_aux s.mem (align_dm s).mem_domain s.be) cb =
  code_buffer_install ptr len cptr (mem_load_byte_aux s.mem s.mem_domain s.be) cb -/
theorem code_buffer_install_align_dm {α β γ δ ε φ : Type} (ptr : Option (word_loc γ)) (len : Option (word_loc α)) (cptr : Option (word_loc α)) (s : state γ ε φ) (cb : buffer α δ) :
    (code_buffer_install ptr len cptr (mem_load_byte_aux (state.mem s) (state.mem_domain (align_dm s)) (state.be s)) cb :
        Option (List (word (Fin 8)) × buffer α β)) =
      code_buffer_install ptr len cptr (mem_load_byte_aux (state.mem s) (state.mem_domain s) (state.be s)) cb := by
  simp only [align_dm, Aux.M20PartB.load8]

/- HOL4: ∀y x. write_bytearray x y s.mem (align_dm s).mem_domain s.be = write_bytearray x y s.mem s.mem_domain s.be -/
theorem write_bytearray_align_dm {α β γ : Type} (s : state α β γ) (y : List (word (Fin 8))) (x : word α) :
    write_bytearray x y (state.mem s) (state.mem_domain (align_dm s)) (state.be s) =
      write_bytearray x y (state.mem s) (state.mem_domain s) (state.be s) := by
  exact Aux.M20PartB.write _ _ _ y x

/- HOL4: (share_mem_op m r a s = NONE ⇒ share_mem_op m r a (align_dm s) = NONE) ∧
  (share_mem_op m r a s = SOME (FFI_final f,s') ⇒ share_mem_op m r a (align_dm s) = SOME (FFI_final f,align_dm s')) ∧
  (share_mem_op m r a s = SOME (FFI_return fs l,s') ⇒
   share_mem_op m r a (align_dm s) = SOME (FFI_return fs l,align_dm s')) -/
theorem share_mem_op_align_dm_simp {α β γ : Type} (m : memop) (r : Nat) (a : asm.addr) (s : state β γ α) (f : final_event) (s' : state β γ α) (fs : ffi_state α) (l : List (word (Fin 8))) :
    (share_mem_op m r a s = none → share_mem_op m r a (align_dm s) = none) ∧
      (share_mem_op m r a s = some (FFI_final f, s') →
          share_mem_op m r a (align_dm s) = some (FFI_final f, align_dm s')) ∧
        (share_mem_op m r a s = some (FFI_return fs l, s') →
          share_mem_op m r a (align_dm s) = some (FFI_return fs l, align_dm s')) := by
  have hm : share_mem_op m r a (align_dm s) =
      (share_mem_op m r a s).map (fun p => (p.1, align_dm p.2)) :=
    Aux.M20PartB.share m r a s
  refine ⟨?_, ?_, ?_⟩ <;> intro h <;> rw [hm, h] <;> rfl

/- HOL4: good_dimindex (:α) ⇒ ∀s. evaluate (align_dm s) = (let (r,s') = evaluate s in (r,align_dm s')) -/
theorem evaluate_align_dm {α γ ffi : Type} :
    good_dimindex α →
      ∀ (s : state α γ ffi),
        evaluate (align_dm s) =
          let (r, s') := evaluate s;
          (r, align_dm s') := by
  intro h s
  change evaluate (Aux.M20PartB.restrict s) = _
  rw [Aux.M20PartB.eval (fun i t => asm_inst_align_dm i t h)]
  cases evaluate s
  rfl

/- HOL4: good_dimindex (:α) ⇒ implements' T {semantics s} {semantics (align_dm s)} -/
theorem implements_align_dm {α γ ffi : Type} (s : state α γ ffi) :
    good_dimindex α → implements' True (INSERT (semantics s) EMPTY) (INSERT (semantics (align_dm s)) EMPTY) := by
  intro h
  have hs : semantics (align_dm s) = semantics s := by
    apply Aux.M20PartB.sem _ s
    intro t
    change evaluate (align_dm t) = _
    rw [evaluate_align_dm h]
    cases evaluate t
    rfl
  rw [hs]
  intro _
  simp only [semanticsProps.extend_with_resource_limit', if_true]
  exact fun _ hx => hx

/- HOL4: (align_sdm s).clock = s.clock ∧ (align_sdm s).pc = s.pc ∧ (align_sdm s).code = s.code ∧ (align_sdm s).mem = s.mem ∧
  (align_sdm s).mem_domain = s.mem_domain ∧ ((align_sdm s).be ⇔ s.be) ∧ (align_sdm s).len_reg = s.len_reg ∧
  (align_sdm s).link_reg = s.link_reg ∧ (align_sdm s).ptr_reg = s.ptr_reg ∧ (align_sdm s).ptr2_reg = s.ptr2_reg ∧
  (align_sdm s).len2_reg = s.len2_reg ∧ (align_sdm s).io_regs = s.io_regs ∧ (align_sdm s).io_fp_regs = s.io_fp_regs ∧
  (align_sdm s).code_buffer = s.code_buffer ∧ (align_sdm s).compile = s.compile ∧
  (align_sdm s).compile_oracle = s.compile_oracle ∧ (align_sdm s).ffi = s.ffi ∧ ((align_sdm s).failed ⇔ s.failed) -/
theorem align_sdm_const {α β γ : Type} (s : state α β γ) :
    state.clock (align_sdm s) = state.clock s ∧
      state.pc (align_sdm s) = state.pc s ∧
        state.code (align_sdm s) = state.code s ∧
          state.mem (align_sdm s) = state.mem s ∧
            state.mem_domain (align_sdm s) = state.mem_domain s ∧
              state.be (align_sdm s) = state.be s ∧
                state.len_reg (align_sdm s) = state.len_reg s ∧
                  state.link_reg (align_sdm s) = state.link_reg s ∧
                    state.ptr_reg (align_sdm s) = state.ptr_reg s ∧
                      state.ptr2_reg (align_sdm s) = state.ptr2_reg s ∧
                        state.len2_reg (align_sdm s) = state.len2_reg s ∧
                          state.io_regs (align_sdm s) = state.io_regs s ∧
                            state.io_fp_regs (align_sdm s) = state.io_fp_regs s ∧
                              state.code_buffer (align_sdm s) = state.code_buffer s ∧
                                state.compile (align_sdm s) = state.compile s ∧
                                  state.compile_oracle (align_sdm s) = state.compile_oracle s ∧
                                    state.ffi (align_sdm s) = state.ffi s ∧ state.failed (align_sdm s) = state.failed s := by
  simp only [align_sdm, and_self]

/- HOL4: align_sdm (s with clock := k) = align_sdm s with clock := k -/
theorem align_sdm_with_clock {α β γ : Type} (k : Nat) (s : state α β γ) :
    align_sdm { s with clock := k } = { align_sdm s with clock := k } := by
  rfl

/- HOL4: asm_fetch (align_sdm s) = asm_fetch s -/
theorem asm_fetch_align_sdm {α β γ : Type} (s : state α β γ) : asm_fetch (align_sdm s) = asm_fetch s := by
  rfl

/- HOL4: read_reg n (align_sdm s) = read_reg n s -/
theorem read_reg_align_sdm {α β γ : Type} (s : state α β γ) (n : Nat) :
    state.regs (align_sdm s) n = state.regs s n := by
  rfl

/- HOL4: upd_reg x y (align_sdm s) = align_sdm (upd_reg x y s) -/
theorem upd_reg_align_sdm {α β γ : Type} (x : Nat) (y : word_loc α) (s : state α β γ) :
    upd_reg x y (align_sdm s) = align_sdm (upd_reg x y s) := by
  rfl

/- HOL4: upd_mem x y (align_sdm s) = align_sdm (upd_mem x y s) -/
theorem upd_mem_align_sdm {α β γ : Type} (x : word α) (y : word_loc α) (s : state α β γ) :
    upd_mem x y (align_sdm s) = align_sdm (upd_mem x y s) := by
  rfl

/- HOL4: binop_upd x y z w (align_sdm s) = align_sdm (binop_upd x y z w s) -/
theorem binop_upd_align_sdm {α β γ : Type} (x : Nat) (y : binop) (z : word α) (w : word α) (s : state α β γ) :
    binop_upd x y z w (align_sdm s) = align_sdm (binop_upd x y z w s) := by
  cases y <;> rfl

/- HOL4: reg_imm r (align_sdm s) = reg_imm r s -/
theorem reg_imm_align_sdm {α β γ : Type} (r : asm.reg_imm) (s : state α β γ) :
    labSem.reg_imm r (align_sdm s) = labSem.reg_imm r s := by
  cases r <;> rfl

/- HOL4: assert b (align_sdm s) = align_sdm (assert b s) -/
theorem assert_align_sdm {α β γ : Type} (b : Prop) (s : state α β γ) :
    assert b (align_sdm s) = align_sdm (assert b s) := by
  rfl

/- HOL4: arith_upd x (align_sdm s) = align_sdm (arith_upd x s) -/
theorem arith_upd_align_sdm {α β γ : Type} (x : arith) (s : state α β γ) :
    arith_upd x (align_sdm s) = align_sdm (arith_upd x s) := by
  have regs : (align_sdm s).regs = s.regs := rfl
  have bin : ∀ (r : Nat) (b : binop) (u v : word α),
      binop_upd r b u v (align_sdm s) = align_sdm (binop_upd r b u v s) := by
    intro r b u v
    cases b <;> rfl
  cases x <;> simp only [arith_upd, reg_imm_align_sdm, regs]
  all_goals repeat' first | rfl | apply bin | split

/- HOL4: fp_upd f (align_sdm s) = align_sdm (fp_upd f s) -/
theorem fp_upd_align_sdm {α β γ : Type} (f : fp) (s : state α β γ) :
    fp_upd f (align_sdm s) = align_sdm (fp_upd f s) := by
  have regs : (align_sdm s).regs = s.regs := rfl
  have fpregs : (align_sdm s).fp_regs = s.fp_regs := rfl
  cases f <;> simp only [fp_upd, labSem.read_fp_reg, regs, fpregs]
  all_goals repeat' first | rfl | split

/- HOL4: addr a (align_sdm s) = addr a s -/
theorem addr_align_sdm {α β γ : Type} (a : asm.addr) (s : state α β γ) :
    labSem.addr a (align_sdm s) = labSem.addr a s := by
  cases a <;> rfl

/- HOL4: mem_load n a (align_sdm s) = align_sdm (mem_load n a s) -/
theorem mem_load_align_sdm {α β γ : Type} (n : Nat) (a : asm.addr) (s : state α β γ) :
    mem_load n a (align_sdm s) = align_sdm (mem_load n a s) := by
  simp only [mem_load, addr_align_sdm]
  split <;> rfl

/- HOL4: mem_load32 n a (align_sdm s) = align_sdm (mem_load32 n a s) -/
theorem mem_load32_align_sdm {α β γ : Type} (n : Nat) (a : asm.addr) (s : state α β γ) :
    mem_load32 n a (align_sdm s) = align_sdm (mem_load32 n a s) := by
  simp only [mem_load32, addr_align_sdm]
  have mem : (align_sdm s).mem = s.mem := rfl
  have dom : (align_sdm s).mem_domain = s.mem_domain := rfl
  have be : (align_sdm s).be = s.be := rfl
  simp only [mem, dom, be]
  repeat' first | rfl | split

/- HOL4: mem_load_byte n a (align_sdm s) = align_sdm (mem_load_byte n a s) -/
theorem mem_load_byte_align_sdm {α β γ : Type} (n : Nat) (a : asm.addr) (s : state α β γ) :
    mem_load_byte n a (align_sdm s) = align_sdm (mem_load_byte n a s) := by
  simp only [mem_load_byte, addr_align_sdm]
  have mem : (align_sdm s).mem = s.mem := rfl
  have dom : (align_sdm s).mem_domain = s.mem_domain := rfl
  have be : (align_sdm s).be = s.be := rfl
  simp only [mem, dom, be]
  repeat' first | rfl | split

/- HOL4: mem_store n a (align_sdm s) = align_sdm (mem_store n a s) -/
theorem mem_store_align_sdm {α β γ : Type} (n : Nat) (a : asm.addr) (s : state α β γ) :
    mem_store n a (align_sdm s) = align_sdm (mem_store n a s) := by
  simp only [mem_store, addr_align_sdm]
  split <;> rfl

/- HOL4: mem_store32 n a (align_sdm s) = align_sdm (mem_store32 n a s) -/
theorem mem_store32_align_sdm {α β γ : Type} (n : Nat) (a : asm.addr) (s : state α β γ) :
    mem_store32 n a (align_sdm s) = align_sdm (mem_store32 n a s) := by
  simp only [mem_store32, addr_align_sdm]
  have mem : (align_sdm s).mem = s.mem := rfl
  have dom : (align_sdm s).mem_domain = s.mem_domain := rfl
  have be : (align_sdm s).be = s.be := rfl
  have regs : (align_sdm s).regs = s.regs := rfl
  simp only [mem, dom, be, regs]
  repeat' first | rfl | split

/- HOL4: mem_store_byte n a (align_sdm s) = align_sdm (mem_store_byte n a s) -/
theorem mem_store_byte_align_sdm {α β γ : Type} (n : Nat) (a : asm.addr) (s : state α β γ) :
    mem_store_byte n a (align_sdm s) = align_sdm (mem_store_byte n a s) := by
  simp only [mem_store_byte, addr_align_sdm]
  have mem : (align_sdm s).mem = s.mem := rfl
  have dom : (align_sdm s).mem_domain = s.mem_domain := rfl
  have be : (align_sdm s).be = s.be := rfl
  have regs : (align_sdm s).regs = s.regs := rfl
  simp only [mem, dom, be, regs]
  repeat' first | rfl | split

/- HOL4: mem_op m n a (align_sdm s) = align_sdm (mem_op m n a s) -/
theorem mem_op_align_sdm {α β γ : Type} (m : memop) (n : Nat) (a : asm.addr) (s : state α β γ) :
    mem_op m n a (align_sdm s) = align_sdm (mem_op m n a s) := by
  cases m <;> simp only [mem_op, mem_load_align_sdm, mem_store_align_sdm,
    mem_load32_align_sdm, mem_store32_align_sdm, mem_load_byte_align_sdm,
    mem_store_byte_align_sdm, assert_align_sdm]

/- HOL4: asm_inst i (align_sdm s) = align_sdm (asm_inst i s) -/
theorem asm_inst_align_sdm {α β γ : Type} (i : asm.inst) (s : state α β γ) :
    asm_inst i (align_sdm s) = align_sdm (asm_inst i s) := by
  cases i <;> simp only [asm_inst, arith_upd_align_sdm, fp_upd_align_sdm,
    mem_op_align_sdm] <;> rfl

/- HOL4: dec_clock (align_sdm s) = align_sdm (dec_clock s) -/
theorem dec_clock_align_sdm {α β γ : Type} (s : state α β γ) :
    dec_clock (align_sdm s) = align_sdm (dec_clock s) := by
  rfl

/- HOL4: inc_pc (align_sdm s) = align_sdm (inc_pc s) -/
theorem inc_pc_align_sdm {α β γ : Type} (s : state α β γ) : inc_pc (align_sdm s) = align_sdm (inc_pc s) := by
  rfl

/- HOL4: upd_pc p (align_sdm s) = align_sdm (upd_pc p s) -/
theorem upd_pc_align_sdm {α β γ : Type} (p : Nat) (s : state α β γ) :
    upd_pc p (align_sdm s) = align_sdm (upd_pc p s) := by
  rfl

/- HOL4: get_pc_value x (align_sdm s) = get_pc_value x s -/
theorem get_pc_value_align_sdm {α β γ : Type} (x : lab) (s : state α β γ) :
    get_pc_value x (align_sdm s) = get_pc_value x s := by
  rfl

/- HOL4: get_ret_Loc (align_sdm s) = get_ret_Loc s -/
theorem get_ret_Loc_align_sdm {α β γ δ : Type} (s : state β γ δ) :
    (get_ret_Loc (align_sdm s) : Option (word_loc α)) = get_ret_Loc s := by
  rfl

/- HOL4: ∀y x.
    read_bytearray x y (mem_load_byte_aux s.mem (align_sdm s).mem_domain s.be) =
    read_bytearray x y (mem_load_byte_aux s.mem s.mem_domain s.be) -/
theorem read_bytearray_mem_load_byte_aux_align_sdm {α β γ : Type} (s : state α β γ) (y : Nat) (x : word α) :
    read_bytearray x y (mem_load_byte_aux (state.mem s) (state.mem_domain (align_sdm s)) (state.be s)) =
      read_bytearray x y (mem_load_byte_aux (state.mem s) (state.mem_domain s) (state.be s)) := by
  rfl

/- HOL4: ∀y x. write_bytearray x y s.mem (align_sdm s).mem_domain s.be = write_bytearray x y s.mem s.mem_domain s.be -/
theorem write_bytearray_align_sdm {α β γ : Type} (s : state α β γ) (y : List (word (Fin 8))) (x : word α) :
    write_bytearray x y (state.mem s) (state.mem_domain (align_sdm s)) (state.be s) =
      write_bytearray x y (state.mem s) (state.mem_domain s) (state.be s) := by
  rfl

/- HOL4: good_dimindex (:α) ⇒
  (x ∈ s.shared_mem_domain ∧ w2n x MOD (dimindex (:α) DIV 8) = 0 ⇔ x ∈ (align_sdm s).shared_mem_domain) -/
theorem align_sdm_aligned {α β γ : Type} (x : word α) (s : state α β γ) :
    good_dimindex α →
      (IN x (state.shared_mem_domain s) ∧ w2n x % (dimindex α / 8) = 0) = IN x (state.shared_mem_domain (align_sdm s)) := by
  intro h
  change (_ ∧ _) = (IN x s.shared_mem_domain ∧ byte_aligned x)
  rw [Aux.M20PartC.alignedIff x h]

/- HOL4: good_dimindex (:α) ⇒
  (share_mem_load r ad (align_sdm s) n = NONE ⇔ share_mem_load r ad s n = NONE) ∧
  (share_mem_load r ad s n = SOME (res,s') ⇒ share_mem_load r ad (align_sdm s) n = SOME (res,align_sdm s')) -/
theorem share_mem_load_align_sdm {α γ ffi : Type} (r : Nat) (ad : asm.addr) (s : state α γ ffi) (n : Nat) (res : ffi_result ffi) (s' : state α γ ffi) :
    good_dimindex α →
      (share_mem_load r ad (align_sdm s) n = none) = (share_mem_load r ad s n = none) ∧
        (share_mem_load r ad s n = some (res, s') → share_mem_load r ad (align_sdm s) n = some (res, align_sdm s')) := by
  intro h
  have guard := Aux.M20PartC.accessTest h (fun x => align_sdm_aligned x s h) n
  have hf : (align_sdm s).ffi = s.ffi := rfl
  simp only [share_mem_load, addr_align_sdm, guard, hf]
  repeat' split
  all_goals simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq, false_implies,
    true_and, and_true]
  all_goals rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩

/- HOL4: good_dimindex (:α) ⇒
  (share_mem_store r ad (align_sdm s) n = NONE ⇔ share_mem_store r ad s n = NONE) ∧
  (share_mem_store r ad s n = SOME (res,s') ⇒ share_mem_store r ad (align_sdm s) n = SOME (res,align_sdm s')) -/
theorem share_mem_store_align_sdm {α γ ffi : Type} (r : Nat) (ad : asm.addr) (s : state α γ ffi) (n : Nat) (res : ffi_result ffi) (s' : state α γ ffi) :
    good_dimindex α →
      (share_mem_store r ad (align_sdm s) n = none) = (share_mem_store r ad s n = none) ∧
        (share_mem_store r ad s n = some (res, s') → share_mem_store r ad (align_sdm s) n = some (res, align_sdm s')) := by
  intro h
  have guard := Aux.M20PartC.accessTest h (fun x => align_sdm_aligned x s h) n
  have hf : (align_sdm s).ffi = s.ffi := rfl
  have hr : (align_sdm s).regs = s.regs := rfl
  simp only [share_mem_store, hr, addr_align_sdm, guard, hf]
  repeat' split
  all_goals simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq, false_implies,
    true_and, and_true]
  all_goals rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩

/- HOL4: good_dimindex (:α) ⇒
  (share_mem_op m r a s = NONE ⇔ share_mem_op m r a (align_sdm s) = NONE) ∧
  (share_mem_op m r a s = SOME (res,s') ⇒ share_mem_op m r a (align_sdm s) = SOME (res,align_sdm s')) -/
theorem share_mem_op_align_sdm_simp {α γ ffi : Type} (m : memop) (r : Nat) (a : asm.addr) (s : state α γ ffi) (res : ffi_result ffi) (s' : state α γ ffi) :
    good_dimindex α →
      (share_mem_op m r a s = none) = (share_mem_op m r a (align_sdm s) = none) ∧
        (share_mem_op m r a s = some (res, s') → share_mem_op m r a (align_sdm s) = some (res, align_sdm s')) := by
  intro h
  have load := fun n => share_mem_load_align_sdm r a s n res s' h
  have store := fun n => share_mem_store_align_sdm r a s n res s' h
  cases m <;> simp only [share_mem_op] <;>
    first
    | exact ⟨(load _).1.symm, (load _).2⟩
    | exact ⟨(store _).1.symm, (store _).2⟩

/- HOL4: good_dimindex (:α) ⇒ ∀s. evaluate (align_sdm s) = (let (r,s') = evaluate s in (r,align_sdm s')) -/
theorem evaluate_align_sdm {α γ ffi : Type} :
    good_dimindex α →
      ∀ (s : state α γ ffi),
        evaluate (align_sdm s) =
          let (r, s') := evaluate s;
          (r, align_sdm s') := by
  intro h s
  induction s using (_root_.measure (fun t : state α γ ffi => t.clock)).wf.induction with
  | h s ih =>
    have fetch : asm_fetch (align_sdm s) = asm_fetch s := rfl
    have clk : (align_sdm s).clock = s.clock := rfl
    rw [evaluate, evaluate.eq_1 s, clk, fetch]
    by_cases hz : s.clock = 0
    · simp only [if_pos hz]
    rw [if_neg hz, if_neg hz]
    have step (t : state α γ ffi) (ht : t.clock = s.clock - 1)
        {u : state α γ ffi} (hu : u = align_sdm t) :
        evaluate u = ((evaluate t).1, align_sdm (evaluate t).2) := by
      rw [hu]
      apply ih
      change t.clock < s.clock
      omega
    have failed (u : state α γ ffi) : (align_sdm u).failed = u.failed := rfl
    have regs : (align_sdm s).regs = s.regs := rfl
    have code : (align_sdm s).code = s.code := rfl
    simp only [asm_inst_align_sdm, failed, regs, code, get_pc_value_align_sdm,
      get_ret_Loc_align_sdm, reg_imm_align_sdm]
    split
    · rfl
    split
    · rfl
    · split
      · repeat' first | rfl | refine step _ ?_ rfl | split
        all_goals simp only [inc_pc, dec_clock, labSem.asm_inst_clock]
      · rename_i m r a _
        cases e : share_mem_op m r a s with
        | none =>
          have ee := Eq.mp (share_mem_op_align_sdm_simp m r a s (FFI_return s.ffi []) s h).1 e
          split <;> rename_i e' <;> rw [ee] at e' <;> cases e'
        | some p =>
          obtain ⟨res, t⟩ := p
          have ee := (share_mem_op_align_sdm_simp m r a s res t h).2 e
          cases res
          · split <;> rename_i e' <;> rw [ee] at e' <;> cases e'
            refine step _ ?_ rfl
            have ht := labSem.share_mem_op_clock e
            exact ht
          · split <;> rename_i e' <;> rw [ee] at e' <;> cases e'
            rfl
    · cases s
      simp only [align_sdm]
      repeat' first | rfl | refine step _ ?_ rfl | split

/- HOL4: good_dimindex (:α) ⇒ implements' T {semantics s} {semantics (align_sdm s)} -/
theorem implements_align_sdm {α γ ffi : Type} (s : state α γ ffi) :
    good_dimindex α → implements' True (INSERT (semantics s) EMPTY) (INSERT (semantics (align_sdm s)) EMPTY) := by
  intro h
  have he (k : Nat) : evaluate { align_sdm s with clock := k } =
      ((evaluate { s with clock := k }).1, align_sdm (evaluate { s with clock := k }).2) :=
    evaluate_align_sdm h { s with clock := k }
  have eq : semantics (align_sdm s) = semantics s := by
    unfold semantics
    have hf (t : state α γ ffi) : (align_sdm t).ffi = t.ffi := rfl
    have halt (p : machine_result × state α γ ffi) (res : behaviour) :
        (∃ t outcome, (p.1, align_sdm p.2) = (machine_result.Halt outcome, t) ∧
          res = behaviour.Terminate outcome t.ffi.io_events) =
        (∃ t outcome, p = (machine_result.Halt outcome, t) ∧
          res = behaviour.Terminate outcome t.ffi.io_events) := by
      obtain ⟨r, u⟩ := p
      simp only [Prod.mk.injEq]
      apply propext
      constructor <;> rintro ⟨_, o, ⟨rfl, rfl⟩, ho⟩ <;>
        exact ⟨_, o, ⟨rfl, rfl⟩, ho⟩
    dsimp only at he
    simp only [he, halt]
    simp only [hf]
  rw [eq]
  intro _
  rw [semanticsProps.extend_with_resource_limit', if_pos trivial]
  exact fun _ hx => hx

/- HOL4: EVERY (sec_label_ok n1) lines ∧ MEM (n1',n2) (extract_labels lines) ⇒ n1' = n1 ∧ n2 ≠ 0 -/
theorem sec_label_ok_extract_labels (n1 : Nat) (lines : List line) (n1' : Nat) (n2 : Nat) :
    EVERY (sec_label_ok n1) lines ∧ MEM (n1', n2) (extract_labels lines) → n1' = n1 ∧ ¬n2 = 0 := by
  induction lines with
  | nil => simp [extract_labels, MEM]
  | cons x xs ih =>
    cases x <;> simp only [EVERY, sec_label_ok, extract_labels, MEM, List.mem_cons,
      Prod.mk.injEq] at * <;> grind

/- HOL4: EVERY (λ(l1,l2). l1 = n ∧ l2 ≠ 0) (extract_labels l) ⇔ EVERY (sec_label_ok n) l -/
theorem EVERY_sec_label_ok (n : Nat) (l : List line) :
    EVERY (fun (l1, l2) => l1 = n ∧ ¬l2 = 0) (extract_labels l) = EVERY (sec_label_ok n) l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> simp only [EVERY, extract_labels, sec_label_ok, ih, true_and]

/- HOL4: ∀l. BIGUNION (IMAGE line_get_code_labels (set l)) = IMAGE SND (set (extract_labels l)) -/
theorem line_get_code_labels_extract_labels (l : List line) :
    BIGUNION (IMAGE line_get_code_labels (LIST_TO_SET l)) = IMAGE Prod.snd (LIST_TO_SET (extract_labels l)) := by
  funext y
  apply propext
  rw [Aux.M20PartC.bigImage]
  induction l with
  | nil => simp [IMAGE, LIST_TO_SET, extract_labels]
  | cons x xs ih =>
    rw [show (∃ z ∈ x :: xs, line_get_code_labels z y) ↔
        line_get_code_labels x y ∨ ∃ z ∈ xs, line_get_code_labels z y from by
          simp [or_and_right, exists_or], ih]
    cases x <;> simp [line_get_code_labels, extract_labels, INSERT, EMPTY, IMAGE,
      LIST_TO_SET, and_or_left, exists_or]

/- HOL4: ∀code.
    EVERY sec_labels_ok code ⇒
    get_code_labels code =
    IMAGE (λs. (Section_num s,0)) (set code) ∪ set (FLAT (MAP (extract_labels ∘ Section_lines) code)) -/
theorem get_code_labels_extract_labels (code : List sec) :
    EVERY sec_labels_ok code →
      get_code_labels code =
        UNION (IMAGE (fun s => (Section_num s, 0)) (LIST_TO_SET code))
          (LIST_TO_SET (FLAT (MAP (extract_labels ∘ Section_lines) code))) := by
  intro h
  funext y
  apply propext
  unfold get_code_labels UNION
  rw [Aux.M20PartC.bigImage]
  change _ ↔ _ ∨ y ∈ FLAT _
  rw [Aux.M20PartC.flatImage]
  constructor
  · rintro ⟨⟨n, ls, len⟩, hs, hy⟩
    rw [sec_get_code_labels, line_get_code_labels_extract_labels] at hy
    rcases hy with eq | ⟨j, eq, ⟨⟨i, k⟩, hj, hk⟩⟩
    · exact Or.inl ⟨Section n ls len, eq, hs⟩
    · subst j
      have ok := Aux.M20PartC.everyMem h hs
      have hn := (sec_label_ok_extract_labels n ls i k ⟨ok, hk⟩).1
      subst i
      subst y
      exact Or.inr ⟨Section n ls len, hs, hk⟩
  · rintro (⟨⟨n, ls, len⟩, rfl, hs⟩ | ⟨⟨n, ls, len⟩, hs, hy⟩)
    · exact ⟨_, hs, Or.inl rfl⟩
    · obtain ⟨i, j⟩ := y
      have ok := Aux.M20PartC.everyMem h hs
      have hn := (sec_label_ok_extract_labels n ls i j ⟨ok, hy⟩).1
      subst i
      refine ⟨_, hs, ?_⟩
      rw [sec_get_code_labels, line_get_code_labels_extract_labels]
      exact Or.inr ⟨j, rfl, (n, j), rfl, hy⟩

end labProps
