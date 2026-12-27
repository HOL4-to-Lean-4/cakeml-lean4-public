import CakeML.Aux.M20PartL.Run

open Classical HOL
open backend_common (metadata)
open ffi (ffiname)
open labLang (Section_num line sec Label LabAsm Lab Jump)
open labProps (sec_labels_ok)
open labSem (loc_to_pc asm_fetch_aux is_Label upd_pc upd_reg inc_pc)
open misc (good_dimindex app_list append)
open sptree (domain lookup)
open stackLang (prog)
open stackProps (call_args)
open stackSem (result evaluate)
open stack_alloc (next_lab)
open stack_to_lab (flatten find_lab compile_jump prog_to_section)
open targetSem (machine_result)
open wordSem (word_loc Word Loc)
namespace Aux.M20PartL
variable {α β γ : Type} {I : Layout} {s u : stackSem.state α β γ}
    {t v w : labSem.state α β γ} {p q : prog} {n l pc : Nat} {cs bs : List Nat}
    {r : Option (result α)} {top : Prop} {ls : List line} {code : List sec}

theorem fetch (L : Rules I) {x : line} (h : I pc (x::ls) code) (hn : ¬is_Label x) :
    asm_fetch_aux pc code = some x ∧ I (pc+1) ls code := by
  rw [L.cons,if_neg hn] at h
  exact h

theorem label (L : Rules I) (h : I pc (Label n l 0 :: ls) code) :
    loc_to_pc n l code = some pc ∧ I pc ls code := by
  rw [L.cons,if_pos (by exact True.intro)] at h
  exact h

theorem writeRel (h : Rel I s t) (a : Nat) (x : word_loc α) :
    Rel I (stackSem.set_var a x s) (upd_reg a x t) := by
  refine ⟨?_,h.2⟩
  intro r y hy
  by_cases hr : r = a
  · subst r
    simpa [stackSem.set_var,FLOOKUP,FUPDATE,upd_reg,UPDATE] using hy
  · simp only [stackSem.set_var,FLOOKUP,FUPDATE,if_neg hr] at hy
    simpa [upd_reg,UPDATE,Ne.symm hr] using h.1 r y hy

theorem stepOne (h : Frame t v)
    (he : ∀ j, labSem.evaluate (more t (1+j)) = labSem.evaluate (more v j)) :
    Path t v := ⟨h,1,he⟩

theorem clockStep (hz : t.clock ≠ 0)
    (he : ∀ j, labSem.evaluate (more t j) = labSem.evaluate (upd_pc pc (labSem.dec_clock (more t j)))) :
    Path t (upd_pc pc (labSem.dec_clock t)) := by
  refine ⟨frameRefl t,0,fun j => ?_⟩
  rw [Nat.zero_add,he]
  unfold more upd_pc labSem.dec_clock
  simp only [show t.clock+j-1 = t.clock-1+j by omega]

theorem instStep (i : asm.inst)
    (hf : asm_fetch_aux t.pc t.code = some (.Asm (.Asmi (.Inst i)) [] 0))
    (ha : Frame t (labSem.asm_inst i t)) (hn : ¬(labSem.asm_inst i t).failed) :
    Path t (inc_pc (labSem.asm_inst i t)) := by
  apply stepOne
  · exact ha
  intro j
  have hk : (more t (1+j)).clock ≠ 0 := by change t.clock + (1+j) ≠ 0; omega
  have hx : labSem.asm_fetch (more t (1+j)) = _ := hf
  rw [labSem.evaluate,if_neg hk,hx]
  simp only
  have he : labSem.asm_inst i (more t (1+j)) = more (labSem.asm_inst i t) (1+j) := by
    unfold more
    rw [labSem.asm_inst_clock,labProps.asm_inst_with_clock]
  rw [he]
  simp only [more,hn,if_false]
  unfold inc_pc labSem.dec_clock
  simp only [hn,show (labSem.asm_inst i t).clock+(1+j)-1 = (labSem.asm_inst i t).clock+j by omega]

theorem jumpStep (hf : asm_fetch_aux t.pc t.code = some (.LabAsm (.Jump (.Lab n l)) 0 [] 0))
    (hp : loc_to_pc n l t.code = some pc) : Path t (upd_pc pc t) := by
  apply stepOne
  · exact frameRefl t
  intro j
  have hk : (more t (1+j)).clock ≠ 0 := by change t.clock+(1+j) ≠ 0; omega
  have hx : labSem.asm_fetch (more t (1+j)) = _ := hf
  have hl : labSem.get_pc_value (.Lab n l) (more t (1+j)) = some pc := hp
  rw [labSem.evaluate,if_neg hk,hx]
  simp only [hl]
  unfold upd_pc labSem.dec_clock more
  simp only [show t.clock+(1+j)-1 = t.clock+j by omega]

theorem regStep {a : Nat} (hf : asm_fetch_aux t.pc t.code = some (.Asm (.Asmi (.JumpReg a)) [] 0))
    (hr : t.regs a = Loc n l) (hp : loc_to_pc n l t.code = some pc) : Path t (upd_pc pc t) := by
  apply stepOne
  · exact frameRefl t
  intro j
  have hk : (more t (1+j)).clock ≠ 0 := by change t.clock+(1+j) ≠ 0; omega
  have hx : labSem.asm_fetch (more t (1+j)) = _ := hf
  rw [labSem.evaluate,if_neg hk,hx]
  simp only [more,hr,hp]
  unfold upd_pc labSem.dec_clock
  simp only [show t.clock+(1+j)-1 = t.clock+j by omega]

theorem locStep {a : Nat} (hf : asm_fetch_aux t.pc t.code = some (.LabAsm (.LocValue a (.Lab n l)) 0 [] 0))
    (hp : loc_to_pc n l t.code = some pc) : Path t (inc_pc (upd_reg a (Loc n l) t)) := by
  apply stepOne
  · exact frameRefl t
  intro j
  have hk : (more t (1+j)).clock ≠ 0 := by change t.clock+(1+j) ≠ 0; omega
  have hx : labSem.asm_fetch (more t (1+j)) = _ := hf
  have hl : labSem.get_pc_value (.Lab n l) (more t (1+j)) = some pc := hp
  rw [labSem.evaluate,if_neg hk,hx]
  simp only [hl,reduceCtorEq,if_false,labSem.lab_to_loc]
  unfold inc_pc upd_reg labSem.dec_clock more
  simp only [show t.clock+(1+j)-1 = t.clock+j by omega]

theorem cmpStep {c : asm.cmp} {a : Nat} {b : asm.reg_imm} {z : Prop}
    (hf : asm_fetch_aux t.pc t.code = some (.LabAsm (.JumpCmp c a b (.Lab n l)) 0 [] 0))
    (hc : wordSem.word_cmp c (t.regs a) (labSem.reg_imm b t) = some z)
    (hp : loc_to_pc n l t.code = some pc) :
    Path t (upd_pc (if z then pc else t.pc+1) t) := by
  apply stepOne
  · exact frameRefl t
  intro j
  have hk : (more t (1+j)).clock ≠ 0 := by change t.clock+(1+j) ≠ 0; omega
  have hx : labSem.asm_fetch (more t (1+j)) = _ := hf
  rw [labSem.evaluate,if_neg hk,hx]
  simp only [more,labProps.reg_imm_with_clock,hc,labSem.get_pc_value,hp]
  split <;> simp [inc_pc,upd_pc,labSem.dec_clock,show t.clock+(1+j)-1 = t.clock+j by omega]

theorem tickStep (hz : t.clock ≠ 0) (hn : ¬t.failed)
    (hf : asm_fetch_aux t.pc t.code = some (.Asm (.Asmi (.Inst .Skip)) [] 0)) :
    Path t (inc_pc (labSem.dec_clock t)) := by
  apply clockStep (pc := t.pc+1) hz
  intro j
  have hk : (more t j).clock ≠ 0 := by change t.clock+j ≠ 0; omega
  have hx : labSem.asm_fetch (more t j) = _ := hf
  rw [labSem.evaluate,if_neg hk,hx]
  simp only [labSem.asm_inst,more,hn,if_false]
  rfl

theorem targetStep {d : Nat ⊕ Nat}
    (hz : t.clock ≠ 0) (hf : asm_fetch_aux t.pc t.code = some (compile_jump d))
    (hd : (∀ m, d = .inl m → loc_to_pc m 0 t.code = some pc) ∧
      (∀ r, d = .inr r → ∃ m, t.regs r = Loc m 0 ∧ loc_to_pc m 0 t.code = some pc)) :
    Path t (upd_pc pc (labSem.dec_clock t)) := by
  apply clockStep hz
  intro j
  have hk : (more t j).clock ≠ 0 := by change t.clock+j ≠ 0; omega
  have hx : labSem.asm_fetch (more t j) = _ := hf
  rw [labSem.evaluate,if_neg hk,hx]
  cases d with
  | inl m => simp only [compile_jump,more,labSem.get_pc_value,hd.1 m rfl]
  | inr r =>
    obtain ⟨m,hr,hp⟩ := hd.2 r rfl
    simp only [compile_jump,more,hr,hp]

end Aux.M20PartL
