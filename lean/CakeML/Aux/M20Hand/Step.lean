import CakeML.Compiler.Backend.Semantics.LabSem
noncomputable section
open Classical
set_option linter.unusedVariables false
/-! `labSem.evaluate` taken apart: `step` is one step of it, and `evaluate` runs steps until one gives a result. So the three theorems about the clock and the events need only facts about one step. -/
namespace Aux.M20Hand
open HOL
open asm (AddCarry AddOverflow Addr Arith Binop Const FP FPAbs FPAdd FPDiv FPEqual FPFma FPFromInt FPLess FPLessEqual FPMov FPMovFromReg FPMovToReg FPMul FPNeg FPSqrt FPSub FPToInt IDiv IMul Imm Load Load16 Load32 Load8 LongDiv LongMul Mem Reg Shift Skip Store Store16 Store32 Store8 SubOverflow Xor arith asm binop cmp fp inst memop)
open asmSem (word_shift)
open ast (exp shift)
open backend_common (metadata)
open ffi (Diverge ExtCall FFI_final FFI_outcome FFI_return Fail MappedRead MappedWrite Resource_limit_hit SharedMem Success Terminate behaviour call_FFI ffi_result ffi_state ffiname final_event io_event outcome shmem_op)
open fpSem (fix_NaN fpfma)
open labLang (Asm Lab LabAsm Label Section asm_or_shmem asm_with_lab lab line sec)
open misc (read_bytearray shift_seq)
open mlstring (mlstring)
open semanticPrimitives (Closure Conv Env Litv Recclosure Vectorv sem_env stamp v)
open targetSem (get_reg_value machine_result)
open wordSem (Word buffer code_buffer_install mem_load_32 mem_load_byte_aux mem_store_32 mem_store_byte_aux word_cmp word_loc write_bytearray)
open labSem
def stepG {α γ ffi : Type} {R : Type} (F : state α γ ffi → R) (E : machine_result × state α γ ffi → R) (s : state α γ ffi) : R :=
      match asm_fetch s with
      | none => E (machine_result.Error, s)
      | some v11 =>
        match v11 with
        | .Label _ _ _ => E (machine_result.Error, s)
        | .Asm v43 _ _ =>
          (match v43 with
          | .Asmi v56 =>
            (match v56 with
            | .Inst i =>
              let s1 := asm_inst i s;
              if state.failed s1 then E (machine_result.Error, s) else F (inc_pc (dec_clock s1))
            | .JumpReg r =>
              (match state.regs s r with
              | .Word _ => E (machine_result.Error, s)
              | .Loc n1 n2 =>
                match loc_to_pc n1 n2 (state.code s) with
                | none => E (machine_result.Error, s)
                | some p => F (upd_pc p (dec_clock s)))
            | _ => E (machine_result.Error, s))
          | .ShareMem m r ad =>
            match share_mem_op m r ad s with
            | none => E (machine_result.Error, s)
            | some (.FFI_return _ _, s') =>
              F
                { s' with io_regs := shift_seq 1 (state.io_regs s'), io_fp_regs := shift_seq 1 (state.io_fp_regs s') }
            | some (.FFI_final outcome, s') => E (machine_result.Halt (FFI_outcome outcome), s'))
        | .LabAsm v46 _ _ _ =>
          match v46 with
          | .Jump l =>
            (match get_pc_value l s with
            | none => E (machine_result.Error, s)
            | some p => F (upd_pc p (dec_clock s)))
          | .JumpCmp c r'' ri l' =>
            (match word_cmp c (state.regs s r'') (reg_imm ri s) with
            | none => E (machine_result.Error, s)
            | some v =>
              if v then
                match get_pc_value l' s with
                | none => E (machine_result.Error, s)
                | some p => F (upd_pc p (dec_clock s))
              else F (inc_pc (dec_clock s)))
          | .Call l'' =>
            (match get_pc_value l'' s with
            | none => E (machine_result.Error, s)
            | some p =>
              match (get_ret_Loc s : Option (word_loc α)) with
              | none => E (machine_result.Error, s)
              | some k =>
                let s1 := upd_reg (state.link_reg s) k s;
                F (upd_pc p (dec_clock s1)))
          | .LocValue r' lab =>
            if get_pc_value lab s = none then E (machine_result.Error, s)
            else
              let s1 := upd_reg r' (lab_to_loc lab) s;
              F (inc_pc (dec_clock s1))
          | .CallFFI ffi_index =>
            (match
              (state.regs s (state.len_reg s), state.regs s (state.ptr_reg s), state.regs s (state.len2_reg s),
                state.regs s (state.ptr2_reg s), state.regs s (state.link_reg s)) with
            | (v4, v5) =>
              match v4 with
              | .Word w =>
                (match v5 with
                | (v16, v17) =>
                  match v16 with
                  | .Word w2 =>
                    (match v17 with
                    | (v26, v27) =>
                      match v26 with
                      | .Word w3 =>
                        (match v27 with
                        | (v36, v37) =>
                          match v37 with
                          | .Word _ => E (machine_result.Error, s)
                          | .Loc n1 n2 =>
                            match v36 with
                            | .Word w4 =>
                              (match
                                (read_bytearray w2 (w2n w)
                                    (mem_load_byte_aux (state.mem s) (state.mem_domain s) (state.be s)),
                                  read_bytearray w4 (w2n w3)
                                    (mem_load_byte_aux (state.mem s) (state.mem_domain s) (state.be s)),
                                  loc_to_pc n1 n2 (state.code s)) with
                              | (v2, v3) =>
                                match v2 with
                                | none => E (machine_result.Error, s)
                                | some bytes =>
                                  match v3 with
                                  | (v8, v9) =>
                                    match v8 with
                                    | none => E (machine_result.Error, s)
                                    | some bytes2 =>
                                      match v9 with
                                      | none => E (machine_result.Error, s)
                                      | some new_pc =>
                                        match call_FFI (state.ffi s) (ExtCall ffi_index) bytes bytes2 with
                                        | .FFI_return new_ffi new_bytes =>
                                          let new_io_regs := shift_seq 1 (state.io_regs s);
                                          let new_io_fp_regs := shift_seq 1 (state.io_fp_regs s);
                                          let new_m :=
                                            write_bytearray w4 new_bytes (state.mem s) (state.mem_domain s) (state.be s);
                                          F
                                            { s with
                                              regs := fun a =>
                                                get_reg_value (state.io_regs s 0 (ExtCall ffi_index) a) (state.regs s a)
                                                  Word,
                                              fp_regs := fun n => state.io_fp_regs s 0 n, mem := new_m, pc := new_pc,
                                              ffi := new_ffi, io_regs := new_io_regs, io_fp_regs := new_io_fp_regs,
                                              clock := state.clock s - (1 : Nat) }
                                        | .FFI_final outcome => E (machine_result.Halt (FFI_outcome outcome), s))
                            | .Loc _ _ => E (machine_result.Error, s))
                      | .Loc _ _ => E (machine_result.Error, s))
                  | .Loc _ _ => E (machine_result.Error, s))
              | .Loc _ _ => E (machine_result.Error, s))
          | .Install =>
            (match
              ((code_buffer_install (some (state.regs s (state.ptr_reg s))) (some (state.regs s (state.len_reg s)))
                    (some (state.regs s (state.ptr2_reg s)))
                    (mem_load_byte_aux (state.mem s) (state.mem_domain s) (state.be s)) (state.code_buffer s),
                  state.regs s (state.link_reg s)) :
                Option (List (word (Fin 8)) × buffer α (Fin 8)) × word_loc α) with
            | (v4, v5) =>
              match v5 with
              | .Word _ => E (machine_result.Error, s)
              | .Loc n1 n2 =>
                match v4 with
                | none => E (machine_result.Error, s)
                | some v18 =>
                  match v18 with
                  | (bytes, cb) =>
                    match loc_to_pc n1 n2 (state.code s) with
                    | none => E (machine_result.Error, s)
                    | some new_pc =>
                      let (cfg, prog) := state.compile_oracle s 0;
                      let new_oracle := shift_seq 1 (state.compile_oracle s);
                      match (state.compile s cfg prog, prog) with
                      | (v2, v3) =>
                        match v3 with
                        | [] => E (machine_result.Error, s)
                        | v6 :: _ =>
                          match v2 with
                          | none => E (machine_result.Error, s)
                          | some v9 =>
                            match v6 with
                            | .Section k _ _ =>
                              match v9 with
                              | (bytes', cfg') =>
                                if bytes = bytes' ∧ Prod.fst (new_oracle 0) = cfg' then
                                  F
                                    { s with
                                      regs :=
                                        UPDATE (state.ptr_reg s) (wordSem.Loc k 0) fun a =>
                                          get_reg_value (state.cc_regs s 0 a) (state.regs s a) Word,
                                      fp_regs := fun n => state.cc_fp_regs s 0 n, pc := new_pc,
                                      cc_regs := shift_seq 1 (state.cc_regs s),
                                      cc_fp_regs := shift_seq 1 (state.cc_fp_regs s), code := APPEND (state.code s) prog,
                                      compile_oracle := new_oracle, code_buffer := cb,
                                      clock := state.clock s - (1 : Nat) }
                                else E (machine_result.Error, s))
          | .Halt =>
            match state.regs s (state.ptr_reg s) with
            | .Word v3 =>
              if v3 = n2w 0 then E (machine_result.Halt Success, s) else E (machine_result.Halt Resource_limit_hit, s)
            | .Loc _ _ => E (machine_result.Error, s)

def step {α γ ffi : Type} (s : state α γ ffi) : (machine_result × state α γ ffi) ⊕ state α γ ffi := stepG .inr .inl s

theorem stepG_nat {α γ ffi R S : Type} (g : R → S) (F : state α γ ffi → R) (E : machine_result × state α γ ffi → R) (s : state α γ ffi) :
    g (stepG F E s) = stepG (fun x => g (F x)) (fun x => g (E x)) s := by
  unfold stepG
  repeat' (first | split | (dsimp only; split))
  all_goals rfl

theorem evaluate_step {α γ ffi : Type} (s : state α γ ffi) (h : state.clock s ≠ 0) :
    evaluate s = Sum.elim id evaluate (step s) := by
  show _ = Sum.elim id evaluate (stepG Sum.inr Sum.inl s)
  rw [stepG_nat (Sum.elim id evaluate) Sum.inr Sum.inl s, evaluate, if_neg h]
  unfold stepG
  repeat' (first | split | (dsimp only; split))
  all_goals first | rfl | (simp_all; done) | grind

variable {α β γ : Type}
def extend (k : Nat) (s : state α β γ) : state α β γ :=
  { s with clock := s.clock + k }

theorem addr_extend (a : asm.addr) (k : Nat) (s : state α β γ) :
    addr a (extend k s) = addr a s := by
  cases a <;> rfl

theorem share_extend (m : asm.memop) (r : Nat) (a : asm.addr) (k : Nat)
    (s : state α β γ) (h : s.clock ≠ 0) :
    share_mem_op m r a (extend k s) =
      (share_mem_op m r a s).map (fun p => (p.1, extend k p.2)) := by
  have sub : s.clock + k - 1 = s.clock - 1 + k := by omega
  cases m <;> simp only [share_mem_op, share_mem_load, share_mem_store, addr_extend]
  all_goals
    simp only [extend, inc_pc, dec_clock, sub]
    repeat' (first | split | (dsimp only; split))
    all_goals rfl

def grows (f g : ffi.ffi_state γ) : Prop :=
  ∃ xs, g.io_events = f.io_events ++ xs

theorem prefix_append {δ : Type} (l xs : List δ) : HOL.isPREFIX l (l ++ xs) := by
  induction l with
  | nil => cases xs <;> simp [HOL.isPREFIX]
  | cons a l ih => simp [HOL.isPREFIX, ih]

theorem grows_refl (f : ffi.ffi_state γ) : grows f f :=
  ⟨[], (List.append_nil _).symm⟩

theorem call_grows {f g : ffi.ffi_state γ} {name : ffi.ffiname}
    {conf input output : List (word (Fin 8))}
    (h : call_FFI f name conf input = FFI_return g output) : grows f g := by
  unfold call_FFI at h
  split at h
  · split at h
    · split at h
      · cases h
        exact ⟨_, rfl⟩
      · contradiction
    · contradiction
  · cases h
    exact grows_refl _

theorem share_grows {m : asm.memop} {r : Nat} {a : asm.addr}
    {s t : state α β γ} {res : ffi_result γ}
    (h : share_mem_op m r a s = some (res, t)) : grows s.ffi t.ffi := by
  cases m <;> simp only [share_mem_op, share_mem_load, share_mem_store] at h
  all_goals
    repeat' split at h
    all_goals
      cases h <;> first | exact grows_refl _ | exact call_grows (by assumption)

theorem inst_ffi (i : asm.inst) (s : state α β γ) : (asm_inst i s).ffi = s.ffi := by
  have ha : ∀ (b : Prop) (s : state α β γ), (assert b s).ffi = s.ffi := fun _ _ => rfl
  have hr : ∀ r w (s : state α β γ), (upd_reg r w s).ffi = s.ffi := fun _ _ _ => rfl
  have hm : ∀ r w (s : state α β γ), (upd_mem r w s).ffi = s.ffi := fun _ _ _ => rfl
  have hf : ∀ r w (s : state α β γ), (upd_fp_reg r w s).ffi = s.ffi := fun _ _ _ => rfl
  have hb : ∀ r b w1 w2 (s : state α β γ), (binop_upd r b w1 w2 s).ffi = s.ffi := by
    intro r b _ _ _
    cases b <;> rfl
  cases i with
  | Skip | Const => rfl
  | Arith x =>
    cases x <;> simp only [asm_inst, arith_upd] <;> (repeat' split) <;> simp only [ha, hr, hb]
  | Mem m r a =>
    cases m <;> simp only [asm_inst, mem_op, mem_load, mem_store, mem_load32, mem_store32,
      mem_load_byte, mem_store_byte] <;> (repeat' split) <;> simp only [ha, hr, hm] <;> rfl
  | FP x =>
    cases x <;> simp only [asm_inst, fp_upd] <;> (repeat' split) <;> simp only [ha, hr, hf]

theorem imm_extend (ri : asm.reg_imm) (k : Nat) (s : state α β γ) :
    reg_imm ri (extend k s) = reg_imm ri s := by
  cases ri <;> rfl

theorem pc_extend (l : labLang.lab) (k : Nat) (s : state α β γ) :
    get_pc_value l (extend k s) = get_pc_value l s := by
  cases l <;> rfl




section
open asm
theorem reg_imm_with_clock {α β γ : Type} (r : asm.reg_imm) (z : Nat) (s : state α β γ) :
    labSem.reg_imm r { s with clock := z } = labSem.reg_imm r s := by
  cases r <;> rfl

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
end

theorem inst_extend (i : asm.inst) (k : Nat) (s : state α β γ) : asm_inst i (extend k s) = extend k (asm_inst i s) := by
  have := asm_inst_with_clock i (s.clock + k) s
  have hc : (asm_inst i s).clock = s.clock := asm_inst_clock i s
  unfold extend; rw [this, hc]

theorem step_extend (k : Nat) (s : state α β γ) (h : s.clock ≠ 0) :
    step (extend k s) = Sum.map (fun p => (p.1, extend k p.2)) (extend k) (step s) := by
  have sub : s.clock + k - 1 = s.clock - 1 + k := by omega
  have sub2 : ∀ i, (asm_inst i s).clock + k - 1 = (asm_inst i s).clock - 1 + k := by intro i; rw [asm_inst_clock]; exact sub
  have hsh := fun m r a => share_extend m r a k s h
  unfold step stepG
  simp only [show asm_fetch (extend k s) = asm_fetch s from rfl, show get_ret_Loc (extend k s) = get_ret_Loc s from rfl, inst_extend, hsh, imm_extend, pc_extend]
  repeat' (first | split | (dsimp only; split))
  all_goals first | rfl | (simp_all [extend, Sum.map, sub2, inc_pc, dec_clock, upd_pc, upd_reg]; done) | (rename_i h1 _ _ _ _ h2; rw [h2] at h1; cases h1; rfl) | (rename_i h2; rw [h2] at *; simp_all; done) | skip

def Good (s : state α β γ) : (machine_result × state α β γ) ⊕ state α β γ → Prop
  | .inl x => grows s.ffi x.2.ffi
  | .inr s' => grows s.ffi s'.ffi ∧ (s.clock ≠ 0 → s'.clock < s.clock)

theorem step_good (s : state α β γ) : Good s (step s) := by
  unfold step stepG
  repeat' (first | split | (dsimp only; split))
  all_goals first
    | exact grows_refl _
    | exact ⟨grows_refl _, fun h => Nat.sub_lt (Nat.pos_of_ne_zero h) Nat.one_pos⟩
    | exact ⟨call_grows (by assumption), fun h => Nat.sub_lt (Nat.pos_of_ne_zero h) Nat.one_pos⟩
    | exact share_grows (by assumption)
    | exact ⟨by show grows s.ffi (asm_inst _ s).ffi; rw [inst_ffi]; exact grows_refl _, fun h => by
        show (asm_inst _ s).clock - 1 < s.clock; rw [asm_inst_clock]; exact Nat.sub_lt (Nat.pos_of_ne_zero h) Nat.one_pos⟩
    | skip
  rename_i hq
  have hgr := share_grows hq
  have hcl := share_mem_op_clock hq
  refine ⟨hgr, fun h => ?_⟩
  exact Nat.lt_of_le_of_lt (Nat.le_of_eq hcl) (Nat.sub_lt (Nat.pos_of_ne_zero h) Nat.one_pos)

theorem evaluate_grows (s : state α β γ) : grows s.ffi (evaluate s).2.ffi := by
  induction hn : s.clock using Nat.strongRecOn generalizing s with
  | ind n ih =>
    by_cases h : s.clock = 0
    · rw [evaluate, if_pos h]; exact grows_refl _
    · rw [evaluate_step s h]
      have hg := step_good s
      cases hs : step s with
      | inl x => rw [hs] at hg; exact hg
      | inr s' =>
        rw [hs] at hg
        obtain ⟨⟨xs, hx⟩, hc⟩ := hg
        obtain ⟨ys, hy⟩ := ih s'.clock (hn ▸ hc h) s' rfl
        exact ⟨xs ++ ys, by rw [← List.append_assoc, ← hx]; exact hy⟩

theorem evaluate_extend (k : Nat) (s : state α β γ) (h : (evaluate s).1 ≠ machine_result.TimeOut) :
    evaluate (extend k s) = ((evaluate s).1, extend k (evaluate s).2) := by
  induction hn : s.clock using Nat.strongRecOn generalizing s with
  | ind n ih =>
    by_cases h0 : s.clock = 0
    · rw [evaluate, if_pos h0] at h; exact absurd rfl h
    · have h1 : (extend k s).clock ≠ 0 := by show s.clock + k ≠ 0; omega
      have hg := step_good s
      rw [evaluate_step s h0] at h ⊢
      rw [evaluate_step _ h1, step_extend k s h0]
      cases hs : step s with
      | inl x => rfl
      | inr s' =>
        rw [hs] at hg h
        exact ih s'.clock (hn ▸ hg.2 h0) s' h rfl

theorem evaluate_extend_grows (k : Nat) (s : state α β γ) : grows (evaluate s).2.ffi (evaluate (extend k s)).2.ffi := by
  induction hn : s.clock using Nat.strongRecOn generalizing s with
  | ind n ih =>
    by_cases h0 : s.clock = 0
    · rw [evaluate, if_pos h0]; exact evaluate_grows (extend k s)
    · have h1 : (extend k s).clock ≠ 0 := by show s.clock + k ≠ 0; omega
      have hg := step_good s
      rw [evaluate_step s h0, evaluate_step _ h1, step_extend k s h0]
      cases hs : step s with
      | inl x => exact grows_refl _
      | inr s' =>
        rw [hs] at hg
        exact ih s'.clock (hn ▸ hg.2 h0) s' rfl
end Aux.M20Hand
