import CakeML.Aux.M20PartB.Alignment

namespace Aux.M20PartB
open HOL labSem
open Classical
noncomputable section

variable {α γ φ : Type}

def restrict (s : state α γ φ) : state α γ φ :=
  { s with mem_domain := INTER s.mem_domain byte_aligned }

theorem imm (i : asm.reg_imm) (s : state α γ φ) :
    reg_imm i (restrict s) = reg_imm i s := by
  cases i <;> rfl

theorem binop (r : Nat) (b : asm.binop) (x y : word α) (s : state α γ φ) :
    binop_upd r b x y (restrict s) = restrict (binop_upd r b x y s) := by
  cases b <;> rfl

set_option maxHeartbeats 800000 in
theorem arith (i : asm.arith) (s : state α γ φ) :
    arith_upd i (restrict s) = restrict (arith_upd i s) := by
  have hr : (restrict s).regs = s.regs := rfl
  cases i <;> simp only [arith_upd, imm, hr] <;>
    (repeat' split) <;> first | rfl | apply binop

theorem float (i : asm.fp) (s : state α γ φ) :
    fp_upd i (restrict s) = restrict (fp_upd i s) := by
  cases i <;> simp only [fp_upd, read_fp_reg, restrict] <;> (repeat' split) <;> rfl

theorem share (m : asm.memop) (r : Nat) (a : asm.addr) (s : state α γ φ) :
    share_mem_op m r a (restrict s) =
      (share_mem_op m r a s).map (fun p => (p.1, restrict p.2)) := by
  have ha : addr a (restrict s) = addr a s := by cases a <;> rfl
  have hl (n : Nat) : share_mem_load r a (restrict s) n =
      (share_mem_load r a s n).map (fun p => (p.1, restrict p.2)) := by
    simp only [share_mem_load, ha]
    simp only [restrict]
    repeat' split
    all_goals rfl
  have hs (n : Nat) : share_mem_store r a (restrict s) n =
      (share_mem_store r a s n).map (fun p => (p.1, restrict p.2)) := by
    simp only [share_mem_store, ha]
    simp only [restrict]
    repeat' split
    all_goals rfl
  cases m <;> first | apply hl | apply hs

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem eval (hi : ∀ (i : asm.inst) (s : state α γ φ),
    asm_inst i (restrict s) = restrict (asm_inst i s)) (s : state α γ φ) :
    evaluate (restrict s) = Prod.map id restrict (evaluate s) := by
  induction s using (_root_.measure (state.clock (α := α) (γ := γ) (ffi := φ))).wf.induction with
  | h s ih =>
    have hf : asm_fetch (restrict s) = asm_fetch s := rfl
    have hp (l : labLang.lab) : get_pc_value l (restrict s) = get_pc_value l s := rfl
    have hr : (get_ret_Loc (restrict s) : Option (wordSem.word_loc α)) = get_ret_Loc s := rfl
    rw [evaluate, evaluate.eq_1 s]
    simp only [hf, hp, hr, imm, hi]
    simp only [restrict, load8, write]
    split
    · rfl
    next hc =>
      have hlt : s.clock - 1 < s.clock := Nat.sub_lt (Nat.pos_of_ne_zero hc) Nat.one_pos
      split
      · rfl
      split
      · rfl
      · split
        · repeat' split
          all_goals first | rfl | rw [← ih]
          all_goals first
            | rfl
            | exact hlt
            | (apply Nat.lt_of_le_of_lt _ hlt
               simp only [inc_pc, dec_clock, asm_inst_clock, Nat.le_refl])
        · rename_i m r ad _
          have hmap := share m r ad s
          unfold restrict at hmap
          rw [hmap]
          cases he : share_mem_op m r ad s with
          | none => rfl
          | some p =>
            rcases p with ⟨v,t⟩
            cases v with
            | FFI_final => rfl
            | FFI_return =>
              simp only [Option.map]
              rw [← ih]
              · rfl
              · have ht := share_mem_op_clock he
                exact Nat.lt_of_le_of_lt (Nat.le_of_eq ht) hlt
      · cases s
        dsimp only
        repeat' split
        all_goals first | rfl | (rw [← ih] <;> first | rfl | exact hlt)

theorem sem (he : ∀ s : state α γ φ,
    evaluate (restrict s) = Prod.map id restrict (evaluate s)) (s : state α γ φ) :
    semantics (restrict s) = semantics s := by
  have hk (k : Nat) : evaluate { restrict s with clock := k } =
      Prod.map id restrict (evaluate { s with clock := k }) := he { s with clock := k }
  have term (p : targetSem.machine_result × state α γ φ) (res : ffi.behaviour) :
      (∃ t out, Prod.map id restrict p = (targetSem.machine_result.Halt out, t) ∧
        res = ffi.Terminate out t.ffi.io_events) =
      (∃ t out, p = (targetSem.machine_result.Halt out, t) ∧
        res = ffi.Terminate out t.ffi.io_events) := by
    rcases p with ⟨r,t⟩
    apply propext
    constructor
    · rintro ⟨u, out, h, e⟩
      change (r, restrict t) = (_, u) at h
      cases h
      exact ⟨t, out, rfl, e⟩
    · rintro ⟨u, out, h, e⟩
      cases h
      exact ⟨restrict t, out, rfl, e⟩
  unfold semantics
  simp only [hk, term]
  rfl

end
end Aux.M20PartB
